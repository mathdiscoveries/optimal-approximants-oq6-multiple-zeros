/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.ThmB.Expansion
public import OptimalApproximantsOq6MultipleZeros.ThmB.Kernel
public import OptimalApproximantsOq6MultipleZeros.ThmB.Laguerre
public import OptimalApproximantsOq6MultipleZeros.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Assembly of Theorem B

From the kernel representation (`ThmB/Kernel.lean`), the moment expansion
`M_q = q! − (1−α)(q+2)!/(2U) + O(ε)`, the alternating sums `T_l = δ_(l0)/2 + O(ε)` and the
Laguerre entries, with `ε = U⁻² + L⁻¹`:

  `(−1)^N r_n(−1) = lead · (1 + c₁/U) + O(lead · ε)`.

The moment and alternating-sum inputs enter as hypotheses in the exact form of the frozen
statements `moments` and `alternating`; `Main.lean` discharges them with the proved lemmas.
-/

@[expose] public section

open Filter Asymptotics Polynomial
open scoped Topology Matrix

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

/-- The moment matrix `A = (M_(i+l))`. -/
noncomputable def momMat (α : ℝ) (s N : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun i l => topMoment α N (i.val + l.val)

/-- The right-hand side `v = (U^i)`. -/
noncomputable def momRhs (α : ℝ) (s N : ℕ) : Fin (s + 1) → ℝ := fun i => scaleU α N ^ i.val

/-- The endpoint value predicted by the kernel: `L⁻¹ Σ_l (A⁻¹ v)_l T_l`. -/
noncomputable def endpointMain (α : ℝ) (s N : ℕ) : ℝ :=
  (scaleL α N)⁻¹ *
    ∑ l : Fin (s + 1), ((momMat α s N)⁻¹ *ᵥ momRhs α s N) l * topAlternating α N l

/-- The third clause of the frozen `moments`, for every `q`. -/
def MomentHyp (α : ℝ) : Prop :=
  ∀ q : ℕ, (fun N : ℕ => topMoment α N q -
        ((q.factorial : ℝ) - (1 - α) * ((q + 2).factorial : ℝ) / (2 * scaleU α N))) =O[atTop]
      (fun N : ℕ => (scaleU α N ^ 2)⁻¹ + (scaleL α N)⁻¹)

/-- The frozen `alternating`, for every `l`. -/
def AlternatingHyp (α : ℝ) : Prop :=
  ∀ l : ℕ,
    (∀ N : ℕ, 20 ≤ N → 1 ≤ scaleU α N → ∀ B : ℝ,
      (∀ x : ℝ, scaleU α N / 2 - 1 ≤ x → x ^ l * Real.exp (-x) ≤ B) →
      |topAlternating α N l - (if l = 0 then 1 / 2 else 0)| ≤
        (2 + 37 * (l.factorial : ℝ)) / (4 * scaleL α N) + ((N : ℝ) + 2) * B) ∧
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, scaleU α N / 2 - 1 ≤ x →
      ((N : ℝ) + 2) * (x ^ l * Real.exp (-x)) ≤ C * Real.exp (-(scaleU α N / 3))

variable {α : ℝ} (hα : 0 < α) (hα' : α < 1)
include hα hα'

theorem tendsto_errEps : Tendsto (errEps α) atTop (𝓝 0) :=
  (errEps_isBigO_errDel hα hα').trans_tendsto (tendsto_errDel hα hα')

/-- `T_l = δ_(l0)/2 + O(ε)`. -/
theorem alternating_isBigO (hT : AlternatingHyp α) (l : ℕ) :
    (fun N : ℕ => topAlternating α N l - (if l = 0 then 1 / 2 else 0)) =O[atTop] errEps α := by
  obtain ⟨h1, C, hC⟩ := hT l
  have hb : (fun N : ℕ => (2 + 37 * (l.factorial : ℝ)) / (4 * scaleL α N) +
      C * Real.exp (-(scaleU α N / 3))) =O[atTop] errEps α := by
    refine IsBigO.add ?_ ((exp_isBigO_errEps hα hα').const_mul_left C)
    have : (fun N : ℕ => (2 + 37 * (l.factorial : ℝ)) / (4 * scaleL α N)) =
        fun N => (2 + 37 * (l.factorial : ℝ)) / 4 * (scaleL α N)⁻¹ := by
      funext N; ring
    rw [this]
    exact (inv_scaleL_isBigO_errEps hα hα').const_mul_left _
  refine IsBigO.trans ?_ hb
  refine IsBigO.of_bound' ?_
  filter_upwards [hC, eventually_ge_atTop 20, eventually_one_le_scaleU hα] with N hN h20 hU
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hB := h1 N h20 hU (C * Real.exp (-(scaleU α N / 3)) / ((N : ℝ) + 2)) fun x hx => by
    rw [le_div_iff₀ hN2, mul_comm]
    exact hN x hx
  rw [mul_div_cancel₀ _ hN2.ne'] at hB
  have hL : 0 < scaleL α N := scaleL_pos hα (by omega)
  have hnn : 0 ≤ (2 + 37 * (l.factorial : ℝ)) / (4 * scaleL α N) +
      C * Real.exp (-(scaleU α N / 3)) := (abs_nonneg _).trans hB
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact hB

omit hα hα' in
/-- The moment matrix converges to `G` and its error from the first-order model is `O(ε)`. -/
theorem momMat_sub_isBigO (hM : MomentHyp α) {s : ℕ} (i l : Fin (s + 1)) :
    (fun N : ℕ => (factorialHankel s 0 - momMat α s N -
        ((1 - α) / (2 * scaleU α N)) • factorialHankel s 2) i l) =O[atTop] errEps α := by
  have h := (hM (i.val + l.val)).neg_left
  refine h.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards with N
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, factorialHankel, momMat,
    Matrix.of_apply, Nat.add_zero]
  ring

theorem tendsto_momMat (hM : MomentHyp α) (s : ℕ) :
    Tendsto (momMat α s) atTop (𝓝 (factorialHankel s 0)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => ?_
  have hE := (momMat_sub_isBigO hM i l).trans_tendsto (tendsto_errEps hα hα')
  have hU : Tendsto (fun N : ℕ => (1 - α) / (2 * scaleU α N) * factorialHankel s 2 i l)
      atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => (1 - α) / 2 * (scaleU α N)⁻¹ * factorialHankel s 2 i l)
        atTop (𝓝 ((1 - α) / 2 * 0 * factorialHankel s 2 i l)) :=
      ((tendsto_inv_scaleU hα).const_mul _).mul_const _
    rw [mul_zero, zero_mul] at this
    refine this.congr fun N => ?_
    ring
  have hsum := tendsto_const_nhds (x := factorialHankel s 0 i l) |>.sub (hE.add hU)
  rw [add_zero, sub_zero] at hsum
  refine hsum.congr fun N => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `S = G⁻¹ G⁺ G⁻¹`. -/
noncomputable def sandwich (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  (factorialHankel s 0)⁻¹ * factorialHankel s 2 * (factorialHankel s 0)⁻¹

/-- The inverse moment matrix: `A⁻¹ = G⁻¹ + ((1−α)/(2U)) S + O(ε)` entrywise, `A` is
eventually invertible and `A⁻¹` is bounded. -/
theorem inv_momMat_expansion (hM : MomentHyp α) (s : ℕ) :
    (∀ᶠ N : ℕ in atTop, IsUnit (momMat α s N).det) ∧
    (∀ i l : Fin (s + 1), (fun N : ℕ => (momMat α s N)⁻¹ i l) =O[atTop] (fun _ => (1 : ℝ))) ∧
    ∀ i l : Fin (s + 1), (fun N : ℕ => ((momMat α s N)⁻¹ - (factorialHankel s 0)⁻¹ -
      ((1 - α) / (2 * scaleU α N)) • sandwich s) i l) =O[atTop] errEps α := by
  set G := factorialHankel s 0 with hG
  set Gp := factorialHankel s 2 with hGp
  have hGu : IsUnit G.det := factorialHankel_isUnit_det s
  obtain ⟨hinvT, hunit⟩ := tendsto_inv_of_tendsto (tendsto_momMat hα hα' hM s) hGu
  have hAinv : ∀ i l : Fin (s + 1),
      (fun N : ℕ => (momMat α s N)⁻¹ i l) =O[atTop] (fun _ => (1 : ℝ)) := fun i l =>
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hinvT i) l).isBigO_one ℝ
  refine ⟨hunit, hAinv, fun i l => ?_⟩
  set D : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := fun N => G - momMat α s N with hD
  set Dm : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    fun N => ((1 - α) / (2 * scaleU α N)) • Gp with hDm
  have hGc : ∀ i l : Fin (s + 1), (fun _ : ℕ => G⁻¹ i l) =O[atTop] (fun _ => (1 : ℝ)) :=
    fun i l => isBigO_const_one _ _ _
  have hDE : ∀ i l : Fin (s + 1), (fun N => (D N - Dm N) i l) =O[atTop] errEps α :=
    fun i l => momMat_sub_isBigO hM i l
  have hDmO : ∀ i l : Fin (s + 1), (fun N => Dm N i l) =O[atTop] errDel α := by
    intro i l
    have := (inv_scaleU_isBigO_errDel hα hα').const_mul_left ((1 - α) / 2 * Gp i l)
    refine this.congr' (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
    simp only [hDm, Matrix.smul_apply, smul_eq_mul]
    ring
  have hDO : ∀ i l : Fin (s + 1), (fun N => D N i l) =O[atTop] errDel α := by
    intro i l
    refine (((hDE i l).trans (errEps_isBigO_errDel hα hα')).add (hDmO i l)).congr'
      (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
    simp only [Matrix.sub_apply]
    ring
  have hP1 : (fun N => ((momMat α s N)⁻¹ * D N * G⁻¹ * D N * G⁻¹) i l) =O[atTop]
      errEps α := by
    have h := isBigO_matrix_mul (Y := fun _ => G⁻¹)
      (isBigO_matrix_mul (X := fun N => (momMat α s N)⁻¹ * D N * G⁻¹)
        (isBigO_matrix_mul (Y := fun _ => G⁻¹)
          (isBigO_matrix_mul hAinv hDO) hGc) hDO) hGc i l
    refine h.trans ?_
    simpa only [one_mul, mul_one] using errDel_sq_isBigO_errEps hα hα'
  have hP2 : (fun N => (G⁻¹ * (D N - Dm N) * G⁻¹) i l) =O[atTop] errEps α := by
    have h := isBigO_matrix_mul (Y := fun _ => G⁻¹)
      (isBigO_matrix_mul (X := fun _ => G⁻¹) hGc hDE) hGc i l
    simpa only [one_mul, mul_one] using h
  refine (hP1.add hP2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hunit] with N hN
  have h := inv_sub_inv_sub (momMat α s N) G hN hGu
  have key : G⁻¹ * (G - momMat α s N) * G⁻¹ =
      G⁻¹ * (D N - Dm N) * G⁻¹ + ((1 - α) / (2 * scaleU α N)) • sandwich s := by
    simp only [hD, hDm, sandwich, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← hG, ← hGp]
    abel
  have h2 : (momMat α s N)⁻¹ - G⁻¹ - ((1 - α) / (2 * scaleU α N)) • sandwich s =
      (momMat α s N)⁻¹ * D N * G⁻¹ * D N * G⁻¹ + G⁻¹ * (D N - Dm N) * G⁻¹ := by
    rw [hD]; simp only; rw [← h, key]; abel
  rw [h2, Matrix.add_apply]

/-! ## The scalar expansion -/

/-- The normalized kernel coefficients `κ̃_l = Σ_i (A⁻¹)_(li) U^(i−s)`. -/
noncomputable def kernelCoeff (α : ℝ) (s : ℕ) (l : Fin (s + 1)) (N : ℕ) : ℝ :=
  ∑ i : Fin (s + 1), (momMat α s N)⁻¹ l i * (scaleU α N)⁻¹ ^ (s - i.val)

/-- The terms of the predicted expansion of `κ̃_0`. -/
noncomputable def expectedTerm (α : ℝ) (s : ℕ) (i : Fin (s + 1)) (x : ℝ) : ℝ :=
  if i.val = s then (factorialHankel s 0)⁻¹ 0 i + (1 - α) / 2 * sandwich s 0 i * x
  else if i.val + 1 = s then (factorialHankel s 0)⁻¹ 0 i * x else 0

omit hα hα' in
theorem sum_expectedTerm (s : ℕ) (x : ℝ) :
    ∑ i : Fin (s + 1), expectedTerm α s i x =
      (-1) ^ s / (s.factorial : ℝ) * (1 + endpointSecond (s + 1) α * x) := by
  obtain ⟨_, h2, h3, h4⟩ := laguerre_entries' s
  rcases s with _ | t
  · have h2' : (factorialHankel 0 0)⁻¹ 0 0 = (-1) ^ 0 / ((0 : ℕ).factorial : ℝ) := h2
    have h4' : sandwich 0 0 0 = (-1) ^ 0 * (((0 : ℕ) : ℝ) + 1) * (3 * ((0 : ℕ) : ℝ) + 2) /
        ((0 : ℕ).factorial : ℝ) := h4
    have he : expectedTerm α 0 0 x =
        (factorialHankel 0 0)⁻¹ 0 0 + (1 - α) / 2 * sandwich 0 0 0 * x := if_pos rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, he, h2', h4', endpointSecond]
    norm_num
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hz : ∀ i : Fin t, expectedTerm α (t + 1) i.castSucc.castSucc x = 0 := by
      intro i
      have := i.isLt
      simp only [expectedTerm, Fin.val_castSucc]
      rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
    simp only [hz, Finset.sum_const_zero, zero_add]
    have hlast : expectedTerm α (t + 1) (Fin.last (t + 1)) x =
        (-1) ^ (t + 1) / ((t + 1).factorial : ℝ) +
          (1 - α) / 2 * ((-1) ^ (t + 1) * (((t + 1 : ℕ) : ℝ) + 1) *
            (3 * ((t + 1 : ℕ) : ℝ) + 2) / ((t + 1).factorial : ℝ)) * x := by
      simp only [expectedTerm, Fin.val_last, ite_true]
      rw [h2, sandwich, h4]
    have hprev : expectedTerm α (t + 1) (Fin.last t).castSucc x =
        (-1) ^ t * (((t + 1 : ℕ) : ℝ) + 1) / (t.factorial : ℝ) * x := by
      simp only [expectedTerm, Fin.val_castSucc, Fin.val_last, ite_true]
      rw [h3 (Fin.last t).castSucc (by simp)]
      simp
    rw [hlast, hprev, endpointSecond, Nat.factorial_succ]
    push_cast
    have hf : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
    field_simp
    ring

theorem pow_inv_scaleU_isBigO_errEps {k : ℕ} (hk : 2 ≤ k) :
    (fun N : ℕ => (scaleU α N)⁻¹ ^ k) =O[atTop] errEps α := by
  refine IsBigO.trans ?_ (inv_sq_isBigO_errEps hα hα')
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_one_le_scaleU hα] with N hU
  have h0 : 0 ≤ (scaleU α N)⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : (scaleU α N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hU
  rw [Real.norm_of_nonneg (pow_nonneg h0 _), Real.norm_of_nonneg (by positivity), ← inv_pow]
  exact pow_le_pow_of_le_one h0 h1 hk

omit hα' in
theorem pow_inv_scaleU_isBigO_one (k : ℕ) :
    (fun N : ℕ => (scaleU α N)⁻¹ ^ k) =O[atTop] (fun _ => (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_one_le_scaleU hα] with N hU
  have h0 : 0 ≤ (scaleU α N)⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : (scaleU α N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hU
  rw [Real.norm_of_nonneg (pow_nonneg h0 _), norm_one, one_mul]
  exact pow_le_one₀ h0 h1

/-- `κ̃_l = O(1)` and `κ̃_0 = (−1)^s/s! (1 + c₁/U) + O(ε)`. -/
theorem kernelCoeff_expansion (hM : MomentHyp α) (s : ℕ) :
    (∀ l : Fin (s + 1), (fun N => kernelCoeff α s l N) =O[atTop] (fun _ => (1 : ℝ))) ∧
    (fun N => kernelCoeff α s 0 N - (-1) ^ s / (s.factorial : ℝ) *
      (1 + endpointSecond (s + 1) α * (scaleU α N)⁻¹)) =O[atTop] errEps α := by
  obtain ⟨_, hbdd, hR⟩ := inv_momMat_expansion hα hα' hM s
  refine ⟨fun l => ?_, ?_⟩
  · refine IsBigO.fun_sum fun i _ => ?_
    simpa only [mul_one] using (hbdd l i).mul (pow_inv_scaleU_isBigO_one hα (s - i.val))
  · have hterm : ∀ i : Fin (s + 1), (fun N => (momMat α s N)⁻¹ 0 i *
        (scaleU α N)⁻¹ ^ (s - i.val) - expectedTerm α s i (scaleU α N)⁻¹) =O[atTop]
        errEps α := by
      intro i
      set G := factorialHankel s 0
      have hsplit : ∀ N : ℕ, (momMat α s N)⁻¹ 0 i * (scaleU α N)⁻¹ ^ (s - i.val) -
          expectedTerm α s i (scaleU α N)⁻¹ =
          ((momMat α s N)⁻¹ - G⁻¹ - ((1 - α) / (2 * scaleU α N)) • sandwich s) 0 i *
              (scaleU α N)⁻¹ ^ (s - i.val) +
            (G⁻¹ 0 i * (scaleU α N)⁻¹ ^ (s - i.val) +
              (1 - α) / 2 * sandwich s 0 i * (scaleU α N)⁻¹ ^ (s - i.val + 1) -
              expectedTerm α s i (scaleU α N)⁻¹) := by
        intro N
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        rw [pow_succ]
        ring
      simp_rw [hsplit]
      refine IsBigO.add ?_ ?_
      · simpa only [mul_one] using (hR 0 i).mul (pow_inv_scaleU_isBigO_one hα (s - i.val))
      · have hi := i.isLt
        by_cases h1 : i.val = s
        · have : ∀ N : ℕ, G⁻¹ 0 i * (scaleU α N)⁻¹ ^ (s - i.val) +
              (1 - α) / 2 * sandwich s 0 i * (scaleU α N)⁻¹ ^ (s - i.val + 1) -
              expectedTerm α s i (scaleU α N)⁻¹ = 0 := by
            intro N
            rw [expectedTerm, if_pos h1, h1, Nat.sub_self, pow_zero, zero_add, pow_one]
            ring
          simp_rw [this]
          exact isBigO_zero _ _
        by_cases h2 : i.val + 1 = s
        · have : ∀ N : ℕ, G⁻¹ 0 i * (scaleU α N)⁻¹ ^ (s - i.val) +
              (1 - α) / 2 * sandwich s 0 i * (scaleU α N)⁻¹ ^ (s - i.val + 1) -
              expectedTerm α s i (scaleU α N)⁻¹ =
              (1 - α) / 2 * sandwich s 0 i * (scaleU α N)⁻¹ ^ 2 := by
            intro N
            have hs : s - i.val = 1 := by omega
            rw [expectedTerm, if_neg h1, if_pos h2, hs, pow_one]
            ring
          simp_rw [this]
          exact (pow_inv_scaleU_isBigO_errEps hα hα' le_rfl).const_mul_left _
        · have : ∀ N : ℕ, G⁻¹ 0 i * (scaleU α N)⁻¹ ^ (s - i.val) +
              (1 - α) / 2 * sandwich s 0 i * (scaleU α N)⁻¹ ^ (s - i.val + 1) -
              expectedTerm α s i (scaleU α N)⁻¹ =
              G⁻¹ 0 i * (scaleU α N)⁻¹ ^ (s - i.val) +
                (1 - α) / 2 * sandwich s 0 i * (scaleU α N)⁻¹ ^ (s - i.val + 1) := by
            intro N
            rw [expectedTerm, if_neg h1, if_neg h2, sub_zero]
          simp_rw [this]
          exact ((pow_inv_scaleU_isBigO_errEps hα hα' (by omega)).const_mul_left _).add
            ((pow_inv_scaleU_isBigO_errEps hα hα' (by omega)).const_mul_left _)
    refine (IsBigO.fun_sum
      fun i (_ : i ∈ (Finset.univ : Finset (Fin (s + 1)))) => hterm i).congr' (Eventually.of_forall fun N => ?_)
      EventuallyEq.rfl
    simp only
    rw [Finset.sum_sub_distrib, sum_expectedTerm, kernelCoeff]

/-! ## The endpoint value -/

omit hα hα' in
theorem mulVec_momRhs {s N : ℕ} (hU : scaleU α N ≠ 0) (l : Fin (s + 1)) :
    ((momMat α s N)⁻¹ *ᵥ momRhs α s N) l = scaleU α N ^ s * kernelCoeff α s l N := by
  simp only [Matrix.mulVec, dotProduct, momRhs, kernelCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val ≤ s := Nat.lt_succ_iff.mp i.isLt
  rw [inv_pow, pow_sub₀ _ hU hi]
  field_simp

/-- `Σ_l κ̃_l T_l = (−1)^s/(2 s!) (1 + c₁/U) + O(ε)`. -/
theorem bracket_isBigO (hM : MomentHyp α) (hT : AlternatingHyp α) (s : ℕ) :
    (fun N => ∑ l : Fin (s + 1), kernelCoeff α s l N * topAlternating α N l -
      (-1) ^ s / (2 * (s.factorial : ℝ)) *
        (1 + endpointSecond (s + 1) α * (scaleU α N)⁻¹)) =O[atTop] errEps α := by
  obtain ⟨hk, hk0⟩ := kernelCoeff_expansion hα hα' hM s
  have h1 : (fun N => ∑ l : Fin (s + 1), kernelCoeff α s l N *
      (topAlternating α N l - if (l : ℕ) = 0 then 1 / 2 else 0)) =O[atTop] errEps α := by
    refine IsBigO.fun_sum fun l _ => ?_
    simpa only [one_mul] using (hk l).mul (alternating_isBigO hα hα' hT l)
  refine (h1.add (hk0.const_mul_left (1 / 2))).congr' (Eventually.of_forall fun N => ?_)
    EventuallyEq.rfl
  have hτ : ∑ l : Fin (s + 1), kernelCoeff α s l N * (if (l : ℕ) = 0 then (1 : ℝ) / 2 else 0) =
      kernelCoeff α s 0 N * (1 / 2) := by
    rw [Fin.sum_univ_succ]
    simp
  simp only [mul_sub, Finset.sum_sub_distrib, hτ]
  ring

omit hα hα' in
/-- `lead = L⁻¹ U^s (−1)^s/(2 s!)`. -/
theorem endpointLead_eq {s N : ℕ} (hN : 1 ≤ N) :
    endpointLead (s + 1) α N =
      (scaleL α N)⁻¹ * scaleU α N ^ s * ((-1) ^ s / (2 * (s.factorial : ℝ))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have he : ((s + 1 : ℕ) : ℝ) * α - 1 = (α - 1) + α * (s : ℝ) := by push_cast; ring
  rw [endpointLead, Nat.add_sub_cancel, he, Real.rpow_add hN0, Real.rpow_mul_natCast hN0.le,
    scaleL_inv hN, scaleU]
  ring

/-- Theorem B for the kernel's endpoint value, as a function of `N`. -/
theorem endpointMain_expansion (hM : MomentHyp α) (hT : AlternatingHyp α) (s : ℕ) :
    (fun N => endpointMain α s N -
        endpointLead (s + 1) α N * (1 + endpointSecond (s + 1) α / scaleU α N)) =O[atTop]
      (fun N => endpointLead (s + 1) α N * errEps α N) := by
  set c : ℝ := (-1) ^ s / (2 * (s.factorial : ℝ)) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    have : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have h := ((isBigO_refl (fun N => (scaleL α N)⁻¹ * scaleU α N ^ s) atTop).mul
    (bracket_isBigO hα hα' hM hT s)).const_mul_right hc0
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hU : scaleU α N ≠ 0 := (scaleU_pos hα hN).ne'
    simp only [endpointMain, mulVec_momRhs hU, endpointLead_eq hN, ← hc]
    rw [div_eq_mul_inv (endpointSecond (s + 1) α)]
    simp only [Finset.mul_sum]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · ring
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [endpointLead_eq hN]
    ring

omit hα' in
/-- The signed endpoint value of the optimal residual is the kernel's endpoint value once the
moment matrix is invertible. -/
theorem endpoint_residual {s n : ℕ} {q : Poly}
    (h : IsOptimal (stretchedWeight α) (onePow (s + 1)) n q)
    (hdet : IsUnit (momMat α s (n + (s + 1))).det) :
    (-1 : ℂ) ^ (n + (s + 1)) * (residual (onePow (s + 1)) q).eval (-1) =
      ((endpointMain α s (n + (s + 1)) : ℝ) : ℂ) := by
  obtain ⟨κ, hc, hsys⟩ := exists_kernel hα h
  have hdeg : (residual (onePow (s + 1)) q).natDegree ≤ n + (s + 1) := by
    have := natDegree_residual_le (onePow (s + 1)) q n h.1
    rwa [natDegree_onePow] at this
  rw [endpoint_eq hdeg κ hc]
  set N := n + (s + 1)
  set A := momMat α s N
  set w := A⁻¹ *ᵥ momRhs α s N
  set A' := Complex.ofRealHom.mapMatrix A
  have h1 : A' *ᵥ κ = fun i => ((momRhs α s N i : ℝ) : ℂ) := by
    funext i
    simp only [momRhs, Complex.ofReal_pow]
    rw [← hsys i]
    simp [A', A, Matrix.mulVec, dotProduct, momMat]
  have hw : A *ᵥ w = momRhs α s N := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h2 : A' *ᵥ (fun l => ((w l : ℝ) : ℂ)) = fun i => ((momRhs α s N i : ℝ) : ℂ) := by
    funext i
    rw [← hw]
    simp [A', Matrix.mulVec, dotProduct]
  have hdet' : A'.det ≠ 0 := by
    rw [show A'.det = Complex.ofRealHom A.det from (RingHom.map_det _ _).symm]
    exact Complex.ofReal_ne_zero.mpr hdet.ne_zero
  have hκ : κ = fun l => ((w l : ℝ) : ℂ) := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet'
      (v := κ - fun l => ((w l : ℝ) : ℂ)) (by rw [Matrix.mulVec_sub, h1, h2, sub_self])
    exact sub_eq_zero.mp this
  rw [hκ, endpointMain]
  push_cast
  rfl

/-- **Theorem B** with the moment and alternating-sum inputs as hypotheses. -/
theorem endpoint_two_term_of (hM : MomentHyp α) (hT : AlternatingHyp α) (m : ℕ) (hm : 1 ≤ m) :
    ForOptimal (stretchedWeight α) (onePow m) fun q =>
      (fun n : ℕ => (-1 : ℂ) ^ (n + m) * (residual (onePow m) (q n)).eval (-1) -
          ((endpointLead m α (n + m) * (1 + endpointSecond m α / scaleU α (n + m)) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ => endpointLead m α (n + m) *
          ((scaleU α (n + m) ^ 2)⁻¹ + (scaleL α (n + m))⁻¹) := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  refine ⟨exists_optimalSequence _ (fun k => (stretchedWeight_pos α k).le) _, fun q hq => ?_⟩
  have ht := tendsto_add_atTop_nat (s + 1)
  have hmain := (endpointMain_expansion hα hα' hM hT s).comp_tendsto ht
  obtain ⟨hunit, -, -⟩ := inv_momMat_expansion hα hα' hM s
  refine isBigO_norm_left.mp ((hmain.norm_left).congr' ?_ (Eventually.of_forall fun _ => rfl))
  filter_upwards [ht.eventually hunit] with n hn
  simp only [Function.comp]
  rw [endpoint_residual hα (hq n) hn, ← Complex.ofReal_sub, Complex.norm_real]

end OptimalApproximantsOq6MultipleZeros.ThmBProof
