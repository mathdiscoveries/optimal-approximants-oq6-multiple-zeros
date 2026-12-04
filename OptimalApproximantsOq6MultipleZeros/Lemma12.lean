/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Proof of the supporting Lemma 12 (dyadic blocks), formalized by `lemma12_dyadic_blocks`. As
printed, Lemma 12 takes the conclusion of Lemma 11 (`BlockGramBound`) as its input. -/

public section

open Filter Polynomial
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros

namespace Lemma12Proof

theorem icc_eq_ico (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-- The blocks partition `{0,…,M}`. -/
theorem sum_blocks (L0 : ℕ) (g : ℕ → ℝ) : ∀ fuel M : ℕ,
    ((dyadicBlocksAux L0 fuel M).map fun I => ∑ k ∈ Finset.Icc I.1 I.2, g k).sum =
      ∑ k ∈ Finset.range (M + 1), g k
  | 0, M => by
    simp only [dyadicBlocksAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, icc_eq_ico, Finset.range_eq_Ico]
  | fuel + 1, M => by
    rw [dyadicBlocksAux]
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, sum_blocks L0 g fuel (M / 2), icc_eq_ico, add_comm,
        Finset.sum_range_add_sum_Ico _ (by omega)]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        icc_eq_ico, Finset.range_eq_Ico]

/-- A block of the procedure: long enough, starting at most twice its length, and either the
last block inside `[0, 2L_0)` or inside `[j + 1, 2j + 1]` for some `j`. -/
def Good (L0 : ℕ) (I : ℕ × ℕ) : Prop :=
  I.1 ≤ I.2 ∧ L0 ≤ I.2 + 1 - I.1 ∧ I.1 ≤ 2 * (I.2 + 1 - I.1) ∧
    ((I.1 = 0 ∧ I.2 < 2 * L0) ∨ ∃ j, I.1 = j + 1 ∧ I.2 ≤ 2 * j + 1)

theorem good_blocks (L0 : ℕ) (hL0 : 1 ≤ L0) : ∀ fuel M : ℕ, M ≤ fuel → L0 ≤ M →
    ∀ I ∈ dyadicBlocksAux L0 fuel M, Good L0 I
  | 0, M, h1, h2, _, _ => by omega
  | fuel + 1, M, h1, h2, I, hI => by
    rw [dyadicBlocksAux] at hI
    split_ifs at hI with h
    · rcases List.mem_cons.1 hI with rfl | hI
      · exact ⟨by omega, by omega, by omega, Or.inr ⟨M / 2, rfl, by omega⟩⟩
      · exact good_blocks L0 hL0 fuel (M / 2) (by omega) (by omega) I hI
    · rw [List.mem_singleton] at hI
      subst hI
      exact ⟨by omega, by omega, by omega, Or.inl ⟨rfl, by omega⟩⟩

/-- Inside a block the reciprocal weights agree within a fixed factor `K`. -/
theorem weight_cmp {ω : Weight} (hpos : ∀ k, 0 < ω k) {C : ℝ} (hC : DoublingConst ω C)
    (L0 : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ I : ℕ × ℕ, Good L0 I →
      ∀ k ∈ Finset.Icc I.1 I.2, ∀ k' ∈ Finset.Icc I.1 I.2,
        recipWeight ω k' ≤ K * recipWeight ω k := by
  set A := ∑ i ∈ Finset.range (2 * L0), ω i
  set B := ∑ i ∈ Finset.range (2 * L0), (ω i)⁻¹
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC.1
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (hpos i).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => (inv_pos.2 (hpos i)).le
  refine ⟨C ^ 2 + A * B, by positivity, fun I hI k hk k' hk' => ?_⟩
  rw [Finset.mem_Icc] at hk hk'
  have hωk := hpos k
  have hωk' := hpos k'
  unfold recipWeight
  rcases hI.2.2.2 with ⟨h0, h1⟩ | ⟨j, hj, h2⟩
  · -- the last block lies in the prefix `[0, 2L_0)`
    have hk2 : k ∈ Finset.range (2 * L0) := Finset.mem_range.2 (by omega)
    have hk2' : k' ∈ Finset.range (2 * L0) := Finset.mem_range.2 (by omega)
    have h1' : (ω k')⁻¹ ≤ B :=
      Finset.single_le_sum (f := fun i => (ω i)⁻¹) (fun i _ => (inv_pos.2 (hpos i)).le) hk2'
    have h2' : ω k ≤ A := Finset.single_le_sum (f := ω) (fun i _ => (hpos i).le) hk2
    have h3 : 1 ≤ A * (ω k)⁻¹ := by
      rw [le_mul_inv_iff₀ hωk, one_mul]; exact h2'
    calc (ω k')⁻¹ ≤ B := h1'
      _ ≤ B * (A * (ω k)⁻¹) := le_mul_of_one_le_right hB h3
      _ = A * B * (ω k)⁻¹ := by ring
      _ ≤ (C ^ 2 + A * B) * (ω k)⁻¹ := by
        gcongr; nlinarith [sq_nonneg C]
  · -- a removed block lies in `[j + 1, 2j + 1]`
    obtain ⟨hjk, hkj⟩ := hC.2 j k (by omega) (by omega)
    obtain ⟨hjk', -⟩ := hC.2 j k' (by omega) (by omega)
    have hωj := hpos j
    have e1 : (ω k')⁻¹ ≤ C * (ω j)⁻¹ := by
      calc (ω k')⁻¹ ≤ (ω j / C)⁻¹ :=
            inv_anti₀ (by positivity) (by rw [div_le_iff₀ hC0]; linarith)
        _ = C * (ω j)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have e2 : (ω j)⁻¹ ≤ C * (ω k)⁻¹ := by
      calc (ω j)⁻¹ ≤ (ω k / C)⁻¹ :=
            inv_anti₀ (by positivity) (by rw [div_le_iff₀ hC0]; linarith)
        _ = C * (ω k)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    calc (ω k')⁻¹ ≤ C * (ω j)⁻¹ := e1
      _ ≤ C * (C * (ω k)⁻¹) := by gcongr
      _ = C ^ 2 * (ω k)⁻¹ := by ring
      _ ≤ (C ^ 2 + A * B) * (ω k)⁻¹ := by
          gcongr; nlinarith [mul_nonneg hA hB]

/-- A bound on a supremum over a finite set of naturals taken in `NNReal`. -/
theorem coe_sup_le {s : Finset ℕ} {g : ℕ → NNReal} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k ∈ s, (g k : ℝ) ≤ r) : ((s.sup g : NNReal) : ℝ) ≤ r := by
  have : s.sup g ≤ (⟨r, hr⟩ : NNReal) := Finset.sup_le fun k hk =>
    (NNReal.coe_le_coe (r₁ := g k) (r₂ := ⟨r, hr⟩)).1 (h k hk)
  exact (NNReal.coe_le_coe (r₂ := ⟨r, hr⟩)).2 this

/-- On one block, a quantity bounded by `B σ(u, I)` gives `μ(I) Q² ≤ B² K Σ_I W_k |u(k)|²`. -/
theorem block_bound {ω : Weight} (hpos : ∀ k, 0 < ω k) {K : ℝ} (hK0 : 0 < K)
    {I : ℕ × ℕ} (hI1 : I.1 ≤ I.2)
    (hK : ∀ k ∈ Finset.Icc I.1 I.2, ∀ k' ∈ Finset.Icc I.1 I.2,
      recipWeight ω k' ≤ K * recipWeight ω k)
    (u : ℕ → ℂ) {B Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ B * blockRms u I.1 (I.2 + 1 - I.1)) :
    blockMass ω I * Q ^ 2 ≤
      B ^ 2 * K * ∑ k ∈ Finset.Icc I.1 I.2, recipWeight ω k * ‖u k‖ ^ 2 := by
  set L := I.2 + 1 - I.1 with hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hIco : Finset.Icc I.1 I.2 = Finset.Ico I.1 (I.1 + L) := by
    rw [icc_eq_ico]; congr 1; omega
  have hcard : ((Finset.Icc I.1 I.2).card : ℝ) = L := by
    rw [Nat.card_Icc]
  set T := ∑ k ∈ Finset.Icc I.1 I.2, ‖u k‖ ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hσ : blockRms u I.1 L ^ 2 = (L : ℝ)⁻¹ * T := by
    rw [blockRms, Real.sq_sqrt (by positivity), ← hIco]
  have hQ2 : Q ^ 2 ≤ B ^ 2 * ((L : ℝ)⁻¹ * T) := by
    rw [← hσ, ← mul_pow]
    exact pow_le_pow_left₀ hQ0 hQ 2
  -- `μ(I) ≤ K L W_k` for every `k` in the block
  have hμ : ∀ k ∈ Finset.Icc I.1 I.2, blockMass ω I ≤ K * L * recipWeight ω k := by
    intro k hk
    calc blockMass ω I = ∑ k' ∈ Finset.Icc I.1 I.2, recipWeight ω k' := rfl
      _ ≤ ∑ _k' ∈ Finset.Icc I.1 I.2, K * recipWeight ω k :=
          Finset.sum_le_sum fun k' hk' => hK k hk k' hk'
      _ = K * L * recipWeight ω k := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hμ0 : 0 ≤ blockMass ω I :=
    Finset.sum_nonneg fun k _ => (inv_pos.2 (hpos k)).le
  calc blockMass ω I * Q ^ 2 ≤ blockMass ω I * (B ^ 2 * ((L : ℝ)⁻¹ * T)) :=
        mul_le_mul_of_nonneg_left hQ2 hμ0
    _ = B ^ 2 * ∑ k ∈ Finset.Icc I.1 I.2, blockMass ω I * (L : ℝ)⁻¹ * ‖u k‖ ^ 2 := by
        simp only [hT, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ B ^ 2 * ∑ k ∈ Finset.Icc I.1 I.2, K * (recipWeight ω k * ‖u k‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (sq_nonneg B)
        have h1 := hμ k hk
        have hu := sq_nonneg ‖u k‖
        have hLi : 0 < (L : ℝ)⁻¹ := inv_pos.2 hLpos
        calc blockMass ω I * (L : ℝ)⁻¹ * ‖u k‖ ^ 2
            ≤ K * L * recipWeight ω k * (L : ℝ)⁻¹ * ‖u k‖ ^ 2 := by gcongr
          _ = K * (recipWeight ω k * ‖u k‖ ^ 2) := by field_simp
    _ = B ^ 2 * K * ∑ k ∈ Finset.Icc I.1 I.2, recipWeight ω k * ‖u k‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-- `Σ_I μ(I) H(I) ≤ S^{1/2} (B² K Σ W |u|²)^{1/2}` from the block bounds `μ H² ≤ B² K ·`. -/
theorem sum_mul_le_sqrt {l : List (ℕ × ℕ)} {μ H V : ℕ × ℕ → ℝ} {S Q : ℝ}
    (hμ : ∀ I ∈ l, 0 ≤ μ I) (hS : (l.map μ).sum = S) (hS0 : 0 < S)
    (hV : ∀ I ∈ l, μ I * H I ^ 2 ≤ V I) (hQ : (l.map V).sum ≤ Q ^ 2) (hQ0 : 0 ≤ Q) :
    (l.map fun I => μ I * H I).sum ≤ S ^ (1 / 2 : ℝ) * Q := by
  -- AM-GM with a free parameter `t > 0`
  have key : ∀ t : ℝ, 0 < t →
      (l.map fun I => μ I * H I).sum ≤ t / 2 * S + 1 / (2 * t) * Q ^ 2 := by
    intro t ht
    have h1 : ∀ I ∈ l, μ I * H I ≤ t / 2 * μ I + 1 / (2 * t) * V I := by
      intro I hI
      have h2 : μ I * H I ≤ (t * μ I + μ I * H I ^ 2 / t) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have : 0 ≤ μ I * (t - H I) ^ 2 / t := by
          have := hμ I hI; positivity
        have e : (t * μ I + μ I * H I ^ 2 / t) - μ I * H I * 2 = μ I * (t - H I) ^ 2 / t := by
          field_simp; ring
        linarith
      have h3 : μ I * H I ^ 2 / t ≤ V I / t := div_le_div_of_nonneg_right (hV I hI) ht.le
      have e3 : t / 2 * μ I + 1 / (2 * t) * V I = (t * μ I + V I / t) / 2 := by
        field_simp
      rw [e3]
      linarith
    calc (l.map fun I => μ I * H I).sum
        ≤ (l.map fun I => t / 2 * μ I + 1 / (2 * t) * V I).sum :=
          List.sum_le_sum fun I hI => h1 I hI
      _ = t / 2 * (l.map μ).sum + 1 / (2 * t) * (l.map V).sum := by
          rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
      _ ≤ t / 2 * S + 1 / (2 * t) * Q ^ 2 := by
          rw [hS]; gcongr
  have hsq : S ^ (1 / 2 : ℝ) = Real.sqrt S := by rw [Real.sqrt_eq_rpow]
  rw [hsq]
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 hS0
  rcases hQ0.lt_or_eq with hQp | hQz
  · have := key (Q / Real.sqrt S) (by positivity)
    calc _ ≤ _ := this
      _ = Real.sqrt S * Q := by
          have : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0.le
          field_simp
          nlinarith [this]
  · rw [← hQz, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (2 * ε / S) (by positivity)
    rw [← hQz] at this
    calc _ ≤ _ := this
      _ = 0 + ε := by field_simp; ring

end Lemma12Proof

open Lemma12Proof in
theorem lemma12_dyadic_blocks (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (hS : ReciprocalDiverges ω) :
    ∀ L0 : ℕ, 2 ≤ L0 → (∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ BlockGramBound f L0 c C₁) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, L0 ≤ N → ∀ pj : ℂ → Poly, CircleFamily f pj →
        partialSum ω N * ‖circlePart f pj 0‖ ^ 2 ≤
          C * gramNorm ω N (restrictN N (circlePart f pj)) ^ 2 ∧
        ∀ ζ ∈ circleZeros f,
          ((dyadicBlocks L0 N).map fun I => blockMass ω I * blockSupAbs (pj ζ) I).sum ≤
            C * partialSum ω N ^ (1 / 2 : ℝ) * gramNorm ω N (restrictN N (circlePart f pj)) ∧
          ((dyadicBlocks L0 N).map fun I =>
              blockMass ω I * (blockLength I * blockSupDiff (pj ζ) I)).sum ≤
            C * partialSum ω N ^ (1 / 2 : ℝ) *
              gramNorm ω N (restrictN N (circlePart f pj)) := by
  have _ := ha
  have _ := hf
  have _ := hi
  have _ := hζ
  have _ := hS
  intro L0 hL0 ⟨c, C₁, _, hC₁, hGB⟩
  have hpos := hω.2
  obtain ⟨D, hD1, hD⟩ := hd
  obtain ⟨K, hK0, hK⟩ := weight_cmp hpos ⟨hD1, hD⟩ L0
  set P : ℝ := ((circleZeros f).card : ℝ)
  have hP : 0 ≤ P := Nat.cast_nonneg _
  set B0 := P * C₁
  set C := B0 ^ 2 * K + C₁ * Real.sqrt K + 1
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun N hN pj hpj => ?_⟩
  set u := circlePart f pj
  set blocks := dyadicBlocks L0 N
  have hgood : ∀ I ∈ blocks, Good L0 I :=
    good_blocks L0 (by omega) N N le_rfl hN
  -- the facts on one block
  have hblock : ∀ I ∈ blocks, I.1 ≤ I.2 ∧ L0 ≤ I.2 + 1 - I.1 ∧ I.1 ≤ 2 * (I.2 + 1 - I.1) :=
    fun I hI => ⟨(hgood I hI).1, (hgood I hI).2.1, (hgood I hI).2.2.1⟩
  have hfull (I : ℕ × ℕ) (hI : I ∈ blocks) := (hGB (I.2 + 1 - I.1) (hblock I hI).2.1 I.1 pj
    hpj).2 (hblock I hI).2.2
  have hIco (I : ℕ × ℕ) (hI : I ∈ blocks) :
      Finset.Icc I.1 I.2 = Finset.Ico I.1 (I.1 + (I.2 + 1 - I.1)) := by
    rw [icc_eq_ico]; congr 1; have := (hblock I hI).1; omega
  -- the Gram norm and `S_N` as sums over the blocks
  have hW0 : 0 ≤ ∑ k : Fin (N + 1), recipWeight ω k.val * ‖restrictN N u k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (inv_pos.2 (hpos _)).le (sq_nonneg _)
  have hnorm : gramNorm ω N (restrictN N u) ^ 2 =
      (blocks.map fun I => ∑ k ∈ Finset.Icc I.1 I.2, recipWeight ω k * ‖u k‖ ^ 2).sum := by
    rw [gramNorm, Real.sq_sqrt hW0, show blocks = dyadicBlocksAux L0 N N from rfl, sum_blocks]
    exact Fin.sum_univ_eq_sum_range (fun k => recipWeight ω k * ‖u k‖ ^ 2) (N + 1)
  have hSN : (blocks.map fun I => blockMass ω I).sum = partialSum ω N := sum_blocks _ _ _ _
  have hSpos : 0 < partialSum ω N :=
    Finset.sum_pos (fun k _ => inv_pos.2 (hpos k)) ⟨0, by simp⟩
  have hμ0 : ∀ I, 0 ≤ blockMass ω I := fun I =>
    Finset.sum_nonneg fun k _ => (inv_pos.2 (hpos k)).le
  have hσ0 : ∀ I : ℕ × ℕ, 0 ≤ blockRms u I.1 (I.2 + 1 - I.1) := fun I => Real.sqrt_nonneg _
  have hg0 : 0 ≤ gramNorm ω N (restrictN N u) := Real.sqrt_nonneg _
  -- the bound for a quantity controlled by `B σ(u, I)` on every block
  have hsumB : ∀ (Qf : ℕ × ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ I ∈ blocks, 0 ≤ Qf I) →
      (∀ I ∈ blocks, Qf I ≤ B * blockRms u I.1 (I.2 + 1 - I.1)) →
      (blocks.map fun I => blockMass ω I * Qf I ^ 2).sum ≤
        B ^ 2 * K * gramNorm ω N (restrictN N u) ^ 2 := by
    intro Qf B hB hQf0 hQf
    rw [hnorm, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun I hI =>
      block_bound hpos hK0 (hblock I hI).1 (hK I (hgood I hI)) u (hQf0 I hI) (hQf I hI)
  refine ⟨?_, fun ζ hζc => ⟨?_, ?_⟩⟩
  · -- `S_N |u(0)|² ≤ C ‖u‖²`
    have hu0 : ∀ I ∈ blocks, ‖u 0‖ ≤ B0 * blockRms u I.1 (I.2 + 1 - I.1) := by
      intro I hI
      have : u 0 = ∑ z ∈ circleZeros f, (pj z).eval 0 := by
        simp [u, circlePart]
      rw [this]
      calc ‖∑ z ∈ circleZeros f, (pj z).eval 0‖ ≤ ∑ z ∈ circleZeros f, ‖(pj z).eval 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _z ∈ circleZeros f, C₁ * blockRms u I.1 (I.2 + 1 - I.1) :=
            Finset.sum_le_sum fun z hz => (hfull I hI z hz).1
        _ = B0 * blockRms u I.1 (I.2 + 1 - I.1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h1 := hsumB (fun _ => ‖u 0‖) B0 (by positivity) (fun _ _ => norm_nonneg _) hu0
    rw [List.sum_map_mul_right, hSN] at h1
    calc partialSum ω N * ‖u 0‖ ^ 2 ≤ B0 ^ 2 * K * gramNorm ω N (restrictN N u) ^ 2 := h1
      _ ≤ C * gramNorm ω N (restrictN N u) ^ 2 := by
          gcongr
          have : 0 ≤ C₁ * Real.sqrt K := by positivity
          linarith
  · -- the sup of `|p_j|`
    have hH : ∀ I ∈ blocks, blockSupAbs (pj ζ) I ≤ C₁ * blockRms u I.1 (I.2 + 1 - I.1) := by
      intro I hI
      refine coe_sup_le (mul_nonneg hC₁.le (hσ0 I)) fun k hk => ?_
      rw [coe_nnnorm]
      exact (hfull I hI ζ hζc).2.1 k (by rw [← hIco I hI]; exact hk)
    have h1 := hsumB (fun I => blockSupAbs (pj ζ) I) C₁ hC₁.le
      (fun I _ => NNReal.coe_nonneg _) hH
    have h2 := sum_mul_le_sqrt (l := blocks) (μ := fun I => blockMass ω I)
      (H := fun I => blockSupAbs (pj ζ) I) (fun I _ => hμ0 I)
      hSN hSpos (fun I _ => le_rfl)
      (Q := C₁ * Real.sqrt K * gramNorm ω N (restrictN N u))
      (by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0.le]
        calc _ ≤ C₁ ^ 2 * K * gramNorm ω N (restrictN N u) ^ 2 := h1
          _ = _ := by ring)
      (by positivity)
    calc _ ≤ partialSum ω N ^ (1 / 2 : ℝ) * (C₁ * Real.sqrt K * gramNorm ω N (restrictN N u)) :=
          h2
      _ ≤ C * partialSum ω N ^ (1 / 2 : ℝ) * gramNorm ω N (restrictN N u) := by
          have hs : 0 ≤ partialSum ω N ^ (1 / 2 : ℝ) := by positivity
          have : C₁ * Real.sqrt K ≤ C := by
            have : 0 ≤ B0 ^ 2 * K := by positivity
            linarith
          nlinarith [mul_nonneg hs hg0]
  · -- `L(I)` times the sup of `|p_j(k+1) - p_j(k)|`
    have hH : ∀ I ∈ blocks, blockLength I * blockSupDiff (pj ζ) I ≤
        C₁ * blockRms u I.1 (I.2 + 1 - I.1) := by
      intro I hI
      have hL : (0 : ℝ) < blockLength I := by
        rw [blockLength]; exact_mod_cast (show 0 < I.2 + 1 - I.1 by
          have := (hblock I hI).1; omega)
      rw [← le_div_iff₀' hL]
      refine coe_sup_le (by have := hσ0 I; positivity) fun k hk => ?_
      rw [coe_nnnorm, le_div_iff₀' hL]
      exact (hfull I hI ζ hζc).2.2 k (by rw [← hIco I hI]; exact hk)
    have hH0 : ∀ I ∈ blocks, 0 ≤ blockLength I * blockSupDiff (pj ζ) I := fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
    have h1 := hsumB (fun I => blockLength I * blockSupDiff (pj ζ) I) C₁ hC₁.le hH0 hH
    have h2 := sum_mul_le_sqrt (l := blocks) (μ := fun I => blockMass ω I)
      (H := fun I => blockLength I * blockSupDiff (pj ζ) I) (fun I _ => hμ0 I)
      hSN hSpos (fun I _ => le_rfl)
      (Q := C₁ * Real.sqrt K * gramNorm ω N (restrictN N u))
      (by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0.le]
        calc _ ≤ C₁ ^ 2 * K * gramNorm ω N (restrictN N u) ^ 2 := h1
          _ = _ := by ring)
      (by positivity)
    calc _ ≤ partialSum ω N ^ (1 / 2 : ℝ) * (C₁ * Real.sqrt K * gramNorm ω N (restrictN N u)) :=
          h2
      _ ≤ C * partialSum ω N ^ (1 / 2 : ℝ) * gramNorm ω N (restrictN N u) := by
          have hs : 0 ≤ partialSum ω N ^ (1 / 2 : ℝ) := by positivity
          have : C₁ * Real.sqrt K ≤ C := by
            have : 0 ≤ B0 ^ 2 * K := by positivity
            linarith
          nlinarith [mul_nonneg hs hg0]

end OptimalApproximantsOq6MultipleZeros
