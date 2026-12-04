module

public import PaperLib.Optimization.Control.MatrixGeodesicEnergy

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Continuity and First-Order Variation of Minimum Geodesic Energy

Coordinate Jacobian matrices, total directional matrix derivatives (including the inverse-metric
formula), continuity of the minimum geodesic energy value function along continuous curves in a
time-varying smooth uniformly bounded metric, and first-order Euler comparison-curve upper-right
Dini slope bounds under standard Lean axioms.

## Main declarations

- **Coordinate Jacobians and directional matrix derivatives**:
  `Dynamics.coordJacobian`, `Dynamics.coordJacobian_def`, `Dynamics.coordJacobian_mulVec_ofLp`,
  `Dynamics.matrixTotalDeriv`, `Dynamics.matrixTotalDeriv_def`, `Dynamics.matrixTotalDeriv_inv`,
  `Dynamics.continuousOn_matrixTotalDeriv_comp`.
- **Continuity and first-order variation of minimum geodesic energy**:
  `Dynamics.continuousOn_minGeodesicEnergy`, `Dynamics.eventually_slope_minGeodesicEnergy_lt`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Matrix MatrixOrder Topology

namespace Dynamics

private lemma continuousOn_finsetSum {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {T : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a r ha ih =>
    exact ((hf a (Finset.mem_insert_self a r)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma dotProduct_mulVec_ofLp_eq_sum {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = ∑ i : Fin n, ∑ j : Fin n, M i j * v i * w j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_ofLp_self_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ (sq (v.ofLp i)).symm

private lemma quad_sum_bounds {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a₁ a₂ : ℝ} (hM : IsUniformlyBoundedMatrixField M Set.univ a₁ a₂)
    (x v : EuclideanSpace ℝ (Fin n)) :
    a₁ * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, M x i j * v i * v j ∧
      ∑ i : Fin n, ∑ j : Fin n, M x i j * v i * v j ≤ a₂ * ‖v‖ ^ 2 := by
  rw [← dotProduct_ofLp_self_eq_norm_sq, ← dotProduct_mulVec_ofLp_eq_sum]
  exact ⟨hM.lower (mem_univ x) v.ofLp, hM.upper (mem_univ x) v.ofLp⟩

private lemma intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable_of_Icc (μ := volume) hab

private lemma ftc_subinterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c : ℝ → E} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ s in a..b, derivWithin c (Icc 0 1) s = c b - c a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hc.continuousOn.mono (Icc_subset_Icc ha hb))
    (fun s hs ↦ ((hc.differentiableOn one_ne_zero s
      ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt ha hs.1) (lt_of_lt_of_le hs.2 hb)))
    (intervalIntegrable_Icc hab
      ((hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono
        (Icc_subset_Icc ha hb)))

private lemma continuousOn_quad_form {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ}
    (hM : ∀ i j, ContinuousOn (fun s ↦ M s i j) S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s ↦ (v s).ofLp ⬝ᵥ (M s *ᵥ (v s).ofLp)) S :=
  (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((hM i j).mul ((EuclideanSpace.proj i).continuous.comp_continuousOn hv)).mul
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hv)).congr
    fun _ _ ↦ dotProduct_mulVec_ofLp_eq_sum _ _ _

private lemma clampedIcc_continuous {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [TopologicalSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    Continuous (fun u : ℝ ↦ f (max a (min b u))) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampedIcc_eq_self {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : max 0 (min 1 s) = s := by
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- Coordinate Jacobian matrix of `f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)` at
`x`, whose `(i, j)` entry is `(fderiv ℝ f x (EuclideanSpace.single j 1)) i`. -/
def coordJacobian {k l : ℕ} (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin k)) : Matrix (Fin l) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) i

/-- Definitional unfolding of `Dynamics.coordJacobian`. -/
theorem coordJacobian_def {k l : ℕ} (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin k)) :
    coordJacobian f x =
      Matrix.of fun i j ↦ (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) i := by
  rw [coordJacobian]

/-- Multiplying `coordJacobian f x` by `v.ofLp` recovers `(fderiv ℝ f x v).ofLp`. -/
theorem coordJacobian_mulVec_ofLp {k l : ℕ}
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)) (x v : EuclideanSpace ℝ (Fin k)) :
    coordJacobian f x *ᵥ v.ofLp = (fderiv ℝ f x v).ofLp := by
  have hv : v = ∑ j : Fin k, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]; simp
  ext i; conv_rhs => rw [hv]
  rw [map_sum]
  simp only [coordJacobian_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Entrywise directional derivative of `M` at `(t, x)` in direction `(1, v)`. -/
def matrixTotalDeriv {n : ℕ}
    (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) (t, x) (1, v)

/-- Definitional unfolding of `Dynamics.matrixTotalDeriv`. -/
theorem matrixTotalDeriv_def {n : ℕ}
    (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    matrixTotalDeriv M t x v =
      Matrix.of fun i j ↦
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) (t, x) (1, v) := by
  rw [matrixTotalDeriv]

private lemma contDiffOn_matrix_inv_entry_det_ne_zero {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞ω} {g : E → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)) :
    IsOpen {x : E | (g x).det ≠ 0} ∧
      ∀ i j, ContDiffOn ℝ m (fun x ↦ (g x)⁻¹ i j) {x : E | (g x).det ≠ 0} := by
  have hdet := ContDiff.matrix_det hg
  refine ⟨isOpen_ne.preimage hdet.continuous, fun i j ↦ ?_⟩
  have hadj : ContDiff ℝ m (fun x ↦ (g x).adjugate i j) := by
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det fun k l ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne hk] using hg k l
  rw [show (fun x ↦ (g x)⁻¹ i j) = fun x ↦ ((g x).det)⁻¹ * (g x).adjugate i j from
    funext fun x ↦ by simp [Matrix.inv_def]]
  exact (hdet.contDiffOn.inv fun _ hx ↦ hx).mul hadj.contDiffOn

/-- Directional derivative identity for the inverse matrix field `M t x = (W t x)⁻¹`. -/
theorem matrixTotalDeriv_inv {n : ℕ}
    {W : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hW_c1 : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W p.1 p.2 i j))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hW_pos : (W t x).PosDef)
    (v : EuclideanSpace ℝ (Fin n)) :
    matrixTotalDeriv (fun s z ↦ (W s z)⁻¹) t x v =
      -((W t x)⁻¹ * matrixTotalDeriv W t x v * (W t x)⁻¹) := by
  let path : ℝ → ℝ × EuclideanSpace ℝ (Fin n) := fun h ↦ (t + h, x + h • v)
  have hpath0 : (t, x) = path 0 := by simp [path]
  have hpath : HasDerivAt path (1, v) 0 :=
    (by simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add t :
      HasDerivAt (fun h : ℝ ↦ t + h) 1 0).prodMk
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x :
        HasDerivAt (fun h : ℝ ↦ x + h • v) v 0)
  have hW_entry : ∀ i j, HasDerivAt (fun h ↦ W (t + h) (x + h • v) i j)
      (matrixTotalDeriv W t x v i j) 0 := fun i j ↦ by
    simpa only [Function.comp_def, path, matrixTotalDeriv_def, Matrix.of_apply] using
      ((hW_c1 i j).differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hpath hpath0
  obtain ⟨hΩ_open, hM_on⟩ := contDiffOn_matrix_inv_entry_det_ne_zero
    (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W p.1 p.2) hW_c1
  ext i j
  have hM_lhs : HasDerivAt (fun h ↦ (W (t + h) (x + h • v))⁻¹ i j)
      (matrixTotalDeriv (fun s z ↦ (W s z)⁻¹) t x v i j) 0 := by
    simpa only [Function.comp_def, path, matrixTotalDeriv_def, Matrix.of_apply] using
      ((hM_on i j).differentiableOn one_ne_zero).differentiableAt
        (hΩ_open.mem_nhds hW_pos.det_pos.ne') |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath hpath0
  simpa only [add_zero, zero_smul, Matrix.neg_apply] using
    hM_lhs.unique (hasDerivAt_matrix_inv_apply_of_posDef hW_entry
      (by simpa only [add_zero, zero_smul] using hW_pos) i j)

/-- Continuity of `s ↦ matrixTotalDeriv M t₀ (γ s) (v s) i j` along continuous curves
`γ, v` on `[0, 1]` staying inside an open domain `Ω` on which `M` is `C¹`. -/
theorem continuousOn_matrixTotalDeriv_comp {n : ℕ}
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hM_c1 : ∀ i j, ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) Ω)
    {t₀ : ℝ} {γ v : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hmem : ∀ s ∈ Icc (0 : ℝ) 1, (t₀, γ s) ∈ Ω) (i j : Fin n) :
    ContinuousOn (fun s ↦ matrixTotalDeriv M t₀ (γ s) (v s) i j) (Icc 0 1) := by
  have hfd := ((hM_c1 i j).continuousOn_fderiv_of_isOpen hΩ_open le_rfl).comp
    (continuousOn_const.prodMk hγ) fun s hs ↦ hmem s hs
  exact (hfd.clm_apply (continuousOn_const (c := (1 : ℝ)).prodMk hv)).congr fun _ _ ↦ by
    simp [matrixTotalDeriv_def]

private lemma geodesic_mem_closedBall_of_bounded {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a₁ a₂ : ℝ}
    (hM : IsUniformlyBoundedMatrixField M Set.univ a₁ a₂)
    {p q : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsMinimizingMatrixGeodesic M p q γ) (hE_le : matrixPathEnergy M γ ≤ a₂ * ‖q - p‖ ^ 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    γ s ∈ Metric.closedBall p (Real.sqrt (a₂ / a₁) * ‖q - p‖) := by
  obtain ⟨hγ2, hγ0, _, _, hspeed⟩ := isMinimizingMatrixGeodesic_iff.mp hγ
  have hγ1 := hγ2.of_le one_le_two
  have hd_cont := hγ1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hvel_le : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖derivWithin γ (Icc 0 1) τ‖ ≤ Real.sqrt (a₂ / a₁) * ‖q - p‖ := fun τ hτ ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have hlo := hM.lower (mem_univ (γ τ)) (derivWithin γ (Icc 0 1) τ).ofLp
    rw [dotProduct_ofLp_self_eq_norm_sq, hspeed τ hτ] at hlo
    rw [mul_pow, Real.sq_sqrt (div_pos hM.a₂_pos hM.a₁_pos).le, div_mul_eq_mul_div,
      le_div_iff₀ hM.a₁_pos]; linarith [hlo.trans hE_le]
  rw [Metric.mem_closedBall, dist_eq_norm,
    show γ s - p = ∫ τ in (0 : ℝ)..s, derivWithin γ (Icc 0 1) τ from
      hγ0 ▸ (ftc_subinterval hγ1 le_rfl hs.1 hs.2).symm]
  exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans <|
    (intervalIntegral.integral_mono_on hs.1
      (intervalIntegrable_Icc hs.1 (hd_cont.norm.mono (Icc_subset_Icc le_rfl hs.2)))
      intervalIntegrable_const fun τ hτ ↦ hvel_le τ ⟨hτ.1, hτ.2.trans hs.2⟩).trans <| by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s] using
        mul_le_of_le_one_left (by positivity : 0 ≤ Real.sqrt (a₂ / a₁) * ‖q - p‖) hs.2

private lemma abs_quad_sub_le_of_entry_bound {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hAB : ∀ i j, |A i j - B i j| ≤ δ) (v : EuclideanSpace ℝ (Fin n)) :
    |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) - v.ofLp ⬝ᵥ (B *ᵥ v.ofLp)| ≤ (n : ℝ) * δ * ‖v‖ ^ 2 := by
  have hdiff : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) - v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) =
      ∑ i : Fin n, ∑ j : Fin n, (A i j - B i j) * v i * v j := by
    simp only [dotProduct_mulVec_ofLp_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_abs : |∑ i : Fin n, ∑ j : Fin n, (A i j - B i j) * v i * v j| ≤
      δ * (∑ i : Fin n, |v i|) ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun _ _ ↦
      Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum (g := fun j ↦ δ * (|v j| * |v i|)) fun j _ ↦ by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAB i j)
            (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)).trans_eq
        (by simp only [sq, Finset.sum_mul, Finset.mul_sum])
  have hcs : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    have h2 : ∑ i : Fin n, |v i| ^ 2 = ‖v‖ ^ 2 := by
      rw [← dotProduct_ofLp_self_eq_norm_sq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq]
    simpa only [Finset.card_univ, Fintype.card_fin, h2] using
      _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ |v i|)
  exact hdiff ▸ hsum_abs.trans ((mul_le_mul_of_nonneg_left hcs hδ).trans_eq (by ring))

private lemma continuousWithinAt_minGeodesicEnergy_fixed {n : ℕ}
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a₁ a₂ : ℝ}
    (hM_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ M t x i j))
    (hM_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) (Ici 0 ×ˢ univ))
    (hM_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (M t) Set.univ a₁ a₂)
    (p q : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ici (0 : ℝ)) :
    ContinuousWithinAt (fun t ↦ minGeodesicEnergy (M t) p q) (Ici 0) t₀ := by
  have ha₁ := (hM_bdd 0 le_rfl).a₁_pos; have ha₂ := (hM_bdd 0 le_rfl).a₂_pos
  have hM_clamped : ∀ i j, Continuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M (max 0 p.1) p.2 i j) := fun i j ↦
    (hM_cont i j).comp_continuous ((continuous_const.max continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨le_max_left 0 p.1, mem_univ p.2⟩
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  let K := Metric.closedBall p (Real.sqrt (a₂ / a₁) * ‖q - p‖)
  let C := ((n : ℝ) + 1) * (a₂ * ‖q - p‖ ^ 2 + 1) / a₁
  have hC_pos : 0 < C := by positivity
  let δ := ε / (2 * C); have hδ_pos : 0 < δ := by positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp
    ((isCompact_closedBall p _).eventually_forall_of_forall_eventually fun x _ ↦
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
        have hc1 : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
            |M (max 0 z.1) z.2 i j - M (max 0 t₀) z.2 i j|) :=
          ((hM_clamped i j).sub ((hM_clamped i j).comp
            (continuous_const.prodMk continuous_snd))).abs
        simpa only [max_eq_right (mem_Ici.mp ht₀)] using hc1.continuousAt.eventually_lt
          continuousAt_const (by simpa only [sub_self, abs_zero] using hδ_pos) :
      ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ∀ i j : Fin n, |M (max 0 t) x i j - M t₀ x i j| < δ)
  refine ⟨η, hη_pos, fun t ht hdist ↦ ?_⟩
  have hclose : ∀ x ∈ K, ∀ i j : Fin n, |M t x i j - M t₀ x i j| ≤ δ := fun x hx i j ↦ by
    simpa only [max_eq_right (mem_Ici.mp ht)] using (hη hdist x hx i j).le
  have hcomp_bound : ∀ t₁ t₂, t₁ ∈ Ici (0 : ℝ) → t₂ ∈ Ici (0 : ℝ) →
      (∀ x ∈ K, ∀ i j : Fin n, |M t₁ x i j - M t₂ x i j| ≤ δ) →
      minGeodesicEnergy (M t₁) p q - minGeodesicEnergy (M t₂) p q ≤
        (n : ℝ) * δ / a₁ * (a₂ * ‖q - p‖ ^ 2) := fun t₁ t₂ ht₁ ht₂ hAB ↦ by
    obtain ⟨γ, hgeo, _, _, hhi⟩ :=
      exists_isMinimizingMatrixGeodesic (hM_smooth t₂ ht₂) (hM_bdd t₂ ht₂) p q
    have hγ1 := ((isMinimizingMatrixGeodesic_iff.mp hgeo).1).of_le one_le_two
    have hd_cont := hγ1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hint_t : ∀ r ∈ Ici (0 : ℝ), IntervalIntegrable (fun s ↦
        (derivWithin γ (Icc 0 1) s).ofLp ⬝ᵥ (M r (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp))
        volume 0 1 := fun r hr ↦ intervalIntegrable_Icc zero_le_one (continuousOn_quad_form
      (fun i j ↦ (hM_cont i j).comp (continuousOn_const.prodMk hγ1.continuousOn)
        fun _ _ ↦ ⟨hr, mem_univ _⟩) hd_cont)
    have hdiff_le : matrixPathEnergy (M t₁) γ - matrixPathEnergy (M t₂) γ ≤
        (n : ℝ) * δ / a₁ * matrixPathEnergy (M t₂) γ := by
      rw [matrixPathEnergy_def, matrixPathEnergy_def,
        ← intervalIntegral.integral_sub (hint_t t₁ ht₁) (hint_t t₂ ht₂),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hint_t t₁ ht₁).sub (hint_t t₂ ht₂)) ((hint_t t₂ ht₂).const_mul _) fun s hs ↦ ?_
      have hlo := (hM_bdd t₂ ht₂).lower (mem_univ (γ s)) (derivWithin γ (Icc 0 1) s).ofLp
      rw [dotProduct_ofLp_self_eq_norm_sq] at hlo
      exact ((le_abs_self _).trans (abs_quad_sub_le_of_entry_bound hδ_pos.le
        (hAB (γ s) (geodesic_mem_closedBall_of_bounded (hM_bdd t₂ ht₂) hgeo hhi hs))
        (derivWithin γ (Icc 0 1) s))).trans <| (mul_le_mul_of_nonneg_left
          ((le_div_iff₀ ha₁).mpr (by linarith)) (by positivity)).trans_eq (by ring)
    rw [hgeo.minGeodesicEnergy_eq]
    exact (sub_le_sub_right (minGeodesicEnergy_le_matrixPathEnergy
      (fun x ↦ ((hM_bdd t₁ ht₁).posDef (mem_univ x)).posSemidef) hγ1
      (isMinimizingMatrixGeodesic_iff.mp hgeo).2.1
      (isMinimizingMatrixGeodesic_iff.mp hgeo).2.2.1) _).trans
      (hdiff_le.trans (mul_le_mul_of_nonneg_left hhi (by positivity)))
  have h1 := hcomp_bound t t₀ ht ht₀ hclose
  have h2 := hcomp_bound t₀ t ht₀ ht fun x hx i j ↦ abs_sub_comm (M t x i j) _ ▸ hclose x hx i j
  have hsmall : (n : ℝ) * δ / a₁ * (a₂ * ‖q - p‖ ^ 2) < ε := by
    have hmul_le := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg ha₂.le (sq_nonneg ‖q - p‖)]) ha₁.le :
      (n : ℝ) * (a₂ * ‖q - p‖ ^ 2) / a₁ ≤ C) hδ_pos.le
    have hδC : δ * C = ε / 2 := by dsimp only [δ]; field_simp [hC_pos.ne']
    linarith [half_lt_self hε, show (n : ℝ) * δ / a₁ * (a₂ * ‖q - p‖ ^ 2) =
      δ * ((n : ℝ) * (a₂ * ‖q - p‖ ^ 2) / a₁) from by ring]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Continuity of the Minimum Geodesic Energy Value Function**: for a smooth uniformly bounded
matrix field `M` continuous on `Ici 0 ×ˢ univ` and continuous curves `χStar, χ` on `[0, ∞)`,
`t ↦ minGeodesicEnergy (M t) (χStar t) (χ t)` is continuous on `[0, ∞)`. -/
theorem continuousOn_minGeodesicEnergy {n : ℕ}
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a₁ a₂ : ℝ}
    (hM_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ M t x i j))
    (hM_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) (Ici 0 ×ˢ univ))
    (hM_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (M t) Set.univ a₁ a₂)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hχStar : ContinuousOn χStar (Ici 0)) (hχ : ContinuousOn χ (Ici 0)) :
    ContinuousOn (fun t ↦ minGeodesicEnergy (M t) (χStar t) (χ t)) (Ici 0) := by
  have ha₂ := (hM_bdd 0 le_rfl).a₂_pos; intro t₀ ht₀
  have hsqrt_fixed := Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_minGeodesicEnergy_fixed hM_smooth hM_cont hM_bdd (χStar t₀) (χ t₀) ht₀)
  have hsqrt_tendsto : Tendsto (fun t ↦ Real.sqrt (minGeodesicEnergy (M t) (χStar t) (χ t)))
      (𝓝[Ici 0] t₀) (𝓝 (Real.sqrt (minGeodesicEnergy (M t₀) (χStar t₀) (χ t₀)))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 := ((Metric.tendsto_nhds.mp hsqrt_fixed.tendsto) (ε / 3) (by positivity)).mono
      fun t ht ↦ by simpa only [Real.dist_eq] using ht
    have hlim : ∀ {g : ℝ → EuclideanSpace ℝ (Fin n)}, ContinuousWithinAt g (Ici 0) t₀ →
        ∀ᶠ t in 𝓝[Ici 0] t₀, Real.sqrt a₂ * ‖g t - g t₀‖ < ε / 3 := fun hg ↦
      ((hg.sub continuousWithinAt_const).norm.const_mul (Real.sqrt a₂)).eventually_lt
        continuousWithinAt_const (by simpa using (by positivity : 0 < ε / 3))
    filter_upwards [self_mem_nhdsWithin, h1, hlim (hχStar t₀ ht₀), hlim (hχ t₀ ht₀)] with
      t ht ht1 ht2 ht3
    have ht_ge : 0 ≤ t := mem_Ici.mp ht
    let gM := TauCeti.Manifold.matrixRiemannianMetric (M t) (hM_smooth t ht_ge)
      (fun x ↦ (hM_bdd t ht_ge).posDef (mem_univ x))
    have heq_d : ∀ p q, Real.sqrt (minGeodesicEnergy (M t) p q) =
        dist (TauCeti.WithMetric.toWithMetric gM p) (TauCeti.WithMetric.toWithMetric gM q) :=
      fun p q ↦ by rw [minGeodesicEnergy_eq_dist_sq (hM_smooth t ht_ge) (hM_bdd t ht_ge),
        Real.sqrt_sq dist_nonneg]
    have hle := fun p q ↦ TauCeti.Manifold.dist_matrixRiemannianMetric_le
      (hg_smooth := hM_smooth t ht_ge) (hg_pos := fun x ↦ (hM_bdd t ht_ge).posDef (mem_univ x))
      ha₂.le (fun x v ↦ (quad_sum_bounds (hM_bdd t ht_ge) x v).2) p q
    have h4 := abs_dist_sub_le (TauCeti.WithMetric.toWithMetric gM (χStar t))
      (TauCeti.WithMetric.toWithMetric gM (χStar t₀)) (TauCeti.WithMetric.toWithMetric gM (χ t))
    have h5 := abs_dist_sub_le (TauCeti.WithMetric.toWithMetric gM (χ t))
      (TauCeti.WithMetric.toWithMetric gM (χ t₀)) (TauCeti.WithMetric.toWithMetric gM (χStar t₀))
    rw [dist_comm (TauCeti.WithMetric.toWithMetric gM (χStar t₀)) _] at h4
    rw [dist_comm (TauCeti.WithMetric.toWithMetric gM (χ t₀)) _] at h5
    rw [Real.dist_eq]; rw [abs_le] at h4 h5
    have htri : |Real.sqrt (minGeodesicEnergy (M t) (χStar t) (χ t)) -
        Real.sqrt (minGeodesicEnergy (M t) (χStar t₀) (χ t₀))| ≤
        Real.sqrt a₂ * ‖χStar t - χStar t₀‖ + Real.sqrt a₂ * ‖χ t - χ t₀‖ := by
      rw [heq_d, heq_d, abs_le]
      exact ⟨by linarith [h4.1, h5.1, hle (χStar t) (χStar t₀), hle (χ t) (χ t₀)],
        by linarith [h4.2, h5.2, hle (χStar t) (χStar t₀), hle (χ t) (χ t₀)]⟩
    dsimp only [Function.comp_def] at ht1
    linarith [abs_sub_le (Real.sqrt (minGeodesicEnergy (M t) (χStar t) (χ t)))
      (Real.sqrt (minGeodesicEnergy (M t) (χStar t₀) (χ t₀)))
      (Real.sqrt (minGeodesicEnergy (M t₀) (χStar t₀) (χ t₀)))]
  have hsq := hsqrt_tendsto.pow 2
  rw [Real.sq_sqrt (minGeodesicEnergy_nonneg
    (fun x ↦ ((hM_bdd t₀ ht₀).posDef (mem_univ x)).posSemidef) _ _)] at hsq
  exact hsq.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ Real.sq_sqrt
    (minGeodesicEnergy_nonneg (fun x ↦ ((hM_bdd t (mem_Ici.mp ht)).posDef
      (mem_univ x)).posSemidef) _ _))

private lemma hasDerivWithinAt_taylor_rem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {df : E} {t₀ : ℝ} (hf : HasDerivWithinAt f df (Ici 0) t₀) :
    HasDerivWithinAt (fun t ↦ f t - f t₀ - (t - t₀) • df) 0 (Ici 0) t₀ :=
  ((hf.hasFDerivWithinAt.sub_const (f t₀)).fun_sub
    (((hasFDerivWithinAt_id t₀ (Ici 0)).sub_const t₀).smul_const df)).hasDerivWithinAt.congr_deriv
      (by simp [sub_apply])

private lemma variation_curve_deriv {n : ℕ} {γ₀ v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ₁ : ContDiffOn ℝ 1 γ₀ (Icc 0 1)) (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (h : ℝ) (r₀ r₁ : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun u ↦ γ₀ u + h • v u + (1 - u) • r₀ + u • r₁) (Icc 0 1) s =
      derivWithin γ₀ (Icc 0 1) s + h • derivWithin v (Icc 0 1) s + (r₁ - r₀) := by
  have hd1 := ((hγ₁.differentiableOn one_ne_zero s hs).hasDerivWithinAt).hasFDerivWithinAt
  have hd2 :=
    (((hv.differentiableOn one_ne_zero s hs).hasDerivWithinAt).hasFDerivWithinAt).const_smul h
  have hd3 : HasFDerivWithinAt (fun u : ℝ ↦ (1 - u) • r₀ + u • r₁)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (r₁ - r₀)) (Icc 0 1) s := by
    rw [show (fun u : ℝ ↦ (1 - u) • r₀ + u • r₁) = fun u ↦ r₀ + u • (r₁ - r₀) from
      funext fun u ↦ by ext i; simp; ring]
    exact ((hasFDerivWithinAt_id s (Icc 0 1)).smul_const (r₁ - r₀)).const_add _
  exact ((((hd1.fun_add hd2).fun_add hd3).hasDerivWithinAt.congr_of_mem
    (fun u _ ↦ by simp only [Pi.smul_apply]; abel) hs).congr_deriv
    (by simp [add_apply, smul_apply])).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

private lemma sum_quad_symm_add {n : ℕ} (M A : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ = M)
    (u w : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, (u.ofLp i * u.ofLp j * A i j +
      M i j * u.ofLp j * w.ofLp i + M i j * u.ofLp i * w.ofLp j)) =
      2 * (u.ofLp ⬝ᵥ (M *ᵥ w.ofLp)) + u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  have hsym : ∑ i : Fin n, ∑ j : Fin n, M i j * u.ofLp j * w.ofLp i =
      ∑ i : Fin n, ∑ j : Fin n, M i j * u.ofLp i * w.ofLp j :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [show M i j = M j i from (congrFun (congrFun hM i) j).symm]
  simp only [Finset.sum_add_distrib, hsym]
  rw [show ∑ i : Fin n, ∑ j : Fin n, u.ofLp i * u.ofLp j * A i j = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) from
    by rw [dotProduct_mulVec_ofLp_eq_sum]
       exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
    ← dotProduct_mulVec_ofLp_eq_sum M u w]; ring

/-- **First-Order Euler Comparison-Curve Upper-Right-Derivative Lemma**:
at `t₀ ≥ 0`, given `C¹` entries of `M` on an open `Ω` containing `{t₀} ×ˢ univ`, positive-definite
values `M t x` for `t ≥ 0`, right-differentiable curves `χStar, χ` on `[0, ∞)`, a minimizing
geodesic `γ₀` for `M t₀` joining `χStar t₀` to `χ t₀`, and any `C¹` velocity field `v` on `[0, 1]`
matching `v 0 = dχStar` and `v 1 = dχ`, the right difference quotient of
`t ↦ minGeodesicEnergy (M t) (χStar t) (χ t)` at `t₀` is eventually strictly below every `r > E'`.
-/
theorem eventually_slope_minGeodesicEnergy_lt {n : ℕ}
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hM_c1 : ∀ i j, ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) Ω)
    (hM_pos : ∀ t ≥ 0, ∀ x, (M t x).PosDef)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)} {dχStar dχ : EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hΩ_mem : ∀ x, (t₀, x) ∈ Ω)
    (hχStar : HasDerivWithinAt χStar dχStar (Ici 0) t₀)
    (hχ : HasDerivWithinAt χ dχ (Ici 0) t₀)
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ₀ : IsMinimizingMatrixGeodesic (M t₀) (χStar t₀) (χ t₀) γ₀)
    {v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (hv0 : v 0 = dχStar) (hv1 : v 1 = dχ)
    {r : ℝ}
    (hr : ∫ s in (0 : ℝ)..1,
      (2 * ((derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
          (M t₀ (γ₀ s) *ᵥ (derivWithin v (Icc 0 1) s).ofLp)) +
        (derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
          (matrixTotalDeriv M t₀ (γ₀ s) (v s) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp)) < r) :
    ∀ᶠ t in 𝓝[>] t₀,
      (t - t₀)⁻¹ *
        (minGeodesicEnergy (M t) (χStar t) (χ t) -
          minGeodesicEnergy (M t₀) (χStar t₀) (χ t₀)) < r := by
  have hE₀ := hγ₀.minGeodesicEnergy_eq
  obtain ⟨hγ₂, hγ0_eq, hγ1_eq, _, _⟩ := isMinimizingMatrixGeodesic_iff.mp hγ₀
  have hγ₁ := hγ₂.of_le one_le_two
  let dγ₀ := derivWithin γ₀ (Icc 0 1); let dv := derivWithin v (Icc 0 1)
  have hvc := clampedIcc_continuous zero_le_one hv.continuousOn
  have hdγc := clampedIcc_continuous zero_le_one
    (hγ₁.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  have hdvc := clampedIcc_continuous zero_le_one
    (hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  let γc := fun s ↦ γ₀ (max 0 (min 1 s)); let vc := fun s ↦ v (max 0 (min 1 s))
  let dγc := fun s ↦ dγ₀ (max 0 (min 1 s)); let dvc := fun s ↦ dv (max 0 (min 1 s))
  let P := ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); let p₀ : P := (t₀, 0, 0)
  let ψ : P → ℝ → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun p s ↦ (p.1, γc s + (p.1 - t₀) • vc s + (1 - s) • p.2.1 + s • p.2.2)
  let vel : P → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p s ↦ dγc s + (p.1 - t₀) • dvc s + (p.2.2 - p.2.1)
  have hψ_cont : Continuous ψ.uncurry := (continuous_fst.comp continuous_fst).prodMk
    ((((clampedIcc_continuous zero_le_one hγ₁.continuousOn).comp continuous_snd |>.add
      (((continuous_fst.comp continuous_fst).sub continuous_const).smul
        (hvc.comp continuous_snd))).add ((continuous_const.sub continuous_snd).smul
      (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add
      (continuous_snd.smul (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  have hvel_cont : Continuous vel.uncurry :=
    (((hdγc.comp continuous_snd).add (((continuous_fst.comp continuous_fst).sub
      continuous_const).smul (hdvc.comp continuous_snd))).add
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_fst.comp (continuous_snd.comp continuous_fst))))
  obtain ⟨δ, hδ_pos, hδ_Ω⟩ := Metric.eventually_nhds_iff.mp
    (isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦
      hψ_cont.continuousAt.eventually (hΩ_open.mem_nhds (by
        change (t₀, γc s + (t₀ - t₀) • vc s + (1 - s) • 0 + s • 0) ∈ Ω
        simpa only [sub_self, zero_smul, smul_zero, add_zero] using hΩ_mem (γc s))) :
      ∀ᶠ p in 𝓝 p₀, ∀ s ∈ Icc (0 : ℝ) 1, ψ p s ∈ Ω)
  let U := Metric.ball p₀ δ
  have hU_sub : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ψ p s ∈ Ω :=
    fun p hp s hs ↦ hδ_Ω (Metric.mem_ball.mp hp) s hs
  let fstP : P →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let snd1 : P →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let snd2 : P →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let dψ_lin : ℝ → P →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) := fun s ↦
    fstP.prod ((fstP.smulRight (vc s) + (1 - s) • snd1) + s • snd2)
  let dvel_lin : ℝ → P →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ fstP.smulRight (dvc s) + (snd2 - snd1)
  let g : P → ℝ → ℝ := fun p s ↦
    ∑ i : Fin n, ∑ j : Fin n, M (ψ p s).1 (ψ p s).2 i j * vel p s i * vel p s j
  let dg_exp : P → ℝ → P →L[ℝ] ℝ := fun p s ↦ ∑ i : Fin n, ∑ j : Fin n,
    ((vel p s i * vel p s j) • ((fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        M q.1 q.2 i j) (ψ p s)).comp (dψ_lin s)) +
      (M (ψ p s).1 (ψ p s).2 i j * vel p s j) • ((EuclideanSpace.proj i).comp (dvel_lin s)) +
      (M (ψ p s).1 (ψ p s).2 i j * vel p s i) • ((EuclideanSpace.proj j).comp (dvel_lin s)))
  have hg_fderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      HasFDerivAt (fun q ↦ g q s) (dg_exp p s) p := fun s hs p hp ↦ by
    have hψ_fd : HasFDerivAt (fun q ↦ ψ q s) (dψ_lin s) p :=
      hasFDerivAt_fst.prodMk ((((by simpa only [sub_zero] using
        ((hasFDerivAt_fst.sub_const t₀).smul_const (vc s)).const_add _ :
          HasFDerivAt (fun q : P ↦ γc s + (q.1 - t₀) • vc s) (fstP.smulRight (vc s)) p).add
        ((hasFDerivAt_fst.comp p hasFDerivAt_snd).const_smul (1 - s))).add
        ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_smul s)))
    have hvel_fd : HasFDerivAt (fun q ↦ vel q s) (dvel_lin s) p :=
      (by simpa only [sub_zero] using
        ((hasFDerivAt_fst.sub_const t₀).smul_const (dvc s)).const_add _ :
          HasFDerivAt (fun q : P ↦ dγc s + (q.1 - t₀) • dvc s) (fstP.smulRight (dvc s)) p).add
        ((hasFDerivAt_snd.comp p hasFDerivAt_snd).sub (hasFDerivAt_fst.comp p hasFDerivAt_snd))
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hM_fd := (((hM_c1 i j).differentiableOn one_ne_zero).differentiableAt
      (hΩ_open.mem_nhds (hU_sub p hp s hs))).hasFDerivAt.comp p hψ_fd
    refine ((hM_fd.fun_mul ((EuclideanSpace.proj i).hasFDerivAt.comp p hvel_fd)).fun_mul
      ((EuclideanSpace.proj j).hasFDerivAt.comp p hvel_fd)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [Function.comp_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, smul_eq_mul]; ring
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hM_comp : ∀ i j, ContinuousOn
      (fun ps : P × ℝ ↦ M (ψ ps.1 ps.2).1 (ψ ps.1 ps.2).2 i j) (U ×ˢ Icc 0 1) := fun i j ↦
    (hM_c1 i j).continuousOn.comp hψ_cont.continuousOn fun ps hps ↦ hU_sub ps.1 hps.1 ps.2 hps.2
  have hg_cont : ContinuousOn g.uncurry (U ×ˢ uIcc (0 : ℝ) 1) := huIcc ▸
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
      ((hM_comp i j).mul ((EuclideanSpace.proj i).continuous.comp hvel_cont).continuousOn).mul
        ((EuclideanSpace.proj j).continuous.comp hvel_cont).continuousOn
  have hdg_cont : ContinuousOn (fun ps : P × ℝ ↦ fderiv ℝ (fun q ↦ g q ps.2) ps.1)
      (U ×ˢ uIcc (0 : ℝ) 1) := by
    rw [huIcc]
    have hdψ_cont : Continuous dψ_lin := (ContinuousLinearMap.prodL ℝ (E := P) (F := ℝ)
      (G := EuclideanSpace ℝ (Fin n))).continuous.comp (continuous_const.prodMk
      ((((ContinuousLinearMap.smulRightL ℝ P (EuclideanSpace ℝ (Fin n)) fstP).continuous.comp
        hvc).add ((continuous_const.sub continuous_id).smul continuous_const)).add
        (continuous_id.smul continuous_const)))
    have hdvel_cont : Continuous dvel_lin :=
      ((ContinuousLinearMap.smulRightL ℝ P (EuclideanSpace ℝ (Fin n)) fstP).continuous.comp
        hdvc).add continuous_const
    refine (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).congr
        fun ps hps ↦ (hg_fderiv ps.2 hps.2 ps.1 hps.1).fderiv
    have hfdM : ContinuousOn (fun ps : P × ℝ ↦
          fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ M q.1 q.2 i j) (ψ ps.1 ps.2))
        (U ×ˢ Icc 0 1) := ((hM_c1 i j).continuousOn_fderiv_of_isOpen hΩ_open le_rfl).comp
      hψ_cont.continuousOn fun ps hps ↦ hU_sub ps.1 hps.1 ps.2 hps.2
    have hcomp_clm := (ContinuousLinearMap.compL ℝ P (ℝ × EuclideanSpace ℝ (Fin n))
      ℝ).continuous₂.comp_continuousOn (hfdM.prodMk (hdψ_cont.comp continuous_snd).continuousOn)
    have hv_c : ∀ k, ContinuousOn (fun ps : P × ℝ ↦ vel ps.1 ps.2 k) (U ×ˢ Icc 0 1) := fun k ↦
      ((EuclideanSpace.proj k).continuous.comp hvel_cont).continuousOn
    have hvel_clm : ∀ k, ContinuousOn (fun ps : P × ℝ ↦ (EuclideanSpace.proj k).comp
        (dvel_lin ps.2)) (U ×ˢ Icc 0 1) := fun k ↦
      (((ContinuousLinearMap.compL ℝ P (EuclideanSpace ℝ (Fin n)) ℝ)
        (EuclideanSpace.proj k)).continuous.comp hdvel_cont).comp continuous_snd |>.continuousOn
    exact (((hv_c i |>.mul (hv_c j)).smul hcomp_clm).add
      (((hM_comp i j).mul (hv_c j)).smul (hvel_clm i))).add
      (((hM_comp i j).mul (hv_c i)).smul (hvel_clm j))
  let r₀ := fun t ↦ χStar t - χStar t₀ - (t - t₀) • dχStar
  let r₁ := fun t ↦ χ t - χ t₀ - (t - t₀) • dχ; let α_curve : ℝ → P := fun t ↦ (t, r₀ t, r₁ t)
  have hcomp_d : HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..1, g (α_curve t) s)
      ((∫ s in (0 : ℝ)..1, dg_exp p₀ s) (1, 0, 0)) (Ici 0) t₀ := by
    have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
      (Metric.ball_mem_nhds p₀ hδ_pos) hg_cont
      (fun s hs p hp ↦ (hg_fderiv s (huIcc ▸ hs) p hp).differentiableAt.differentiableWithinAt)
      hdg_cont
    rw [intervalIntegral.integral_congr fun s hs ↦
      (hg_fderiv s (huIcc ▸ hs) p₀ (Metric.mem_ball_self hδ_pos)).fderiv] at hfd
    exact hfd.comp_hasDerivWithinAt_of_eq t₀
      ((hasDerivWithinAt_id t₀ (Ici 0)).prodMk
        ((hasDerivWithinAt_taylor_rem hχStar).prodMk (hasDerivWithinAt_taylor_rem hχ)))
      (by simp [α_curve, r₀, r₁, p₀])
  have hval_eq : (∫ s in (0 : ℝ)..1, dg_exp p₀ s) (1, 0, 0) =
      ∫ s in (0 : ℝ)..1,
        (2 * ((dγ₀ s).ofLp ⬝ᵥ (M t₀ (γ₀ s) *ᵥ (dv s).ofLp)) +
          (dγ₀ s).ofLp ⬝ᵥ (matrixTotalDeriv M t₀ (γ₀ s) (v s) *ᵥ (dγ₀ s).ofLp)) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ
      ((1 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))))
    have hcomm := ev.intervalIntegral_comp_comm <| intervalIntegrable_Icc zero_le_one
      ((hdg_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨Metric.mem_ball_self hδ_pos, huIcc.symm ▸ hs⟩).congr fun s hs ↦
          ((hg_fderiv s hs p₀ (Metric.mem_ball_self hδ_pos)).fderiv).symm)
    dsimp only [ev, Function.comp_def, ContinuousLinearMap.apply_apply] at hcomm
    rw [← hcomm]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [huIcc] at hs; have hc := clampedIcc_eq_self hs; dsimp only [ev, dg_exp]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      smul_eq_mul, show ψ p₀ s = (t₀, γ₀ s) from by simp [ψ, p₀, γc, hc],
      show vel p₀ s = dγ₀ s from by simp [vel, p₀, dγc, hc],
      show dψ_lin s (1, 0, 0) = (1, v s) from Prod.ext rfl (by
        change (1 : ℝ) • vc s + (1 - s) • 0 + s • 0 = v s; simp [vc, hc]),
      show dvel_lin s (1, 0, 0) = dv s from by
        change (1 : ℝ) • dvc s + (0 - 0) = dv s; simp [dvc, hc]]
    simpa only [matrixTotalDeriv_def, Matrix.of_apply] using
      sum_quad_symm_add (M t₀ (γ₀ s)) (matrixTotalDeriv M t₀ (γ₀ s) (v s))
        ((hM_pos t₀ ht₀ (γ₀ s)).isHermitian.eq) (dγ₀ s) (dv s)
  have hev_lt := ((hasDerivWithinAt_iff_tendsto_slope'
    (fun h : t₀ ∈ Ioi t₀ ↦ lt_irrefl t₀ h)).mp
      ((hval_eq ▸ hcomp_d).mono fun t ht ↦ ht₀.trans (mem_Ioi.mp ht).le)).eventually
      (gt_mem_nhds hr)
  have h0_val : (∫ s in (0 : ℝ)..1, g (α_curve t₀) s) =
      minGeodesicEnergy (M t₀) (χStar t₀) (χ t₀) := by
    rw [hE₀, matrixPathEnergy_def]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [huIcc] at hs; dsimp only [g, ψ, vel, α_curve, r₀, r₁, γc, dγc]
    simp only [clampedIcc_eq_self hs, sub_self, zero_smul, smul_zero, add_zero]
    exact (dotProduct_mulVec_ofLp_eq_sum _ _ _).symm
  filter_upwards [self_mem_nhdsWithin, hev_lt] with t ht hlt
  have ht_ge : 0 ≤ t := ht₀.trans (mem_Ioi.mp ht).le
  let c_t := fun u ↦ γ₀ u + (t - t₀) • v u + (1 - u) • r₀ t + u • r₁ t
  have hc_c1 : ContDiffOn ℝ 1 c_t (Icc 0 1) := ((hγ₁.add (hv.const_smul (t - t₀))).add
    ((contDiffOn_const.sub contDiffOn_id).smul contDiffOn_const)).add
    (contDiffOn_id.smul contDiffOn_const)
  have hmin_le :
      minGeodesicEnergy (M t) (χStar t) (χ t) ≤ ∫ s in (0 : ℝ)..1, g (α_curve t) s :=
    (minGeodesicEnergy_le_matrixPathEnergy (fun x ↦ (hM_pos t ht_ge x).posSemidef) hc_c1
      (by dsimp only [c_t, r₀]; rw [hγ0_eq, hv0, sub_zero, one_smul, zero_smul, add_zero]; abel)
      (by dsimp only [c_t, r₁]; rw [hγ1_eq, hv1, sub_self, zero_smul, one_smul, add_zero]; abel)
      ).trans_eq <| matrixPathEnergy_def _ _ ▸ intervalIntegral.integral_congr fun s hs ↦ by
        rw [huIcc] at hs
        rw [variation_curve_deriv hγ₁ hv (t - t₀) (r₀ t) (r₁ t) hs, dotProduct_mulVec_ofLp_eq_sum]
        dsimp only [g, ψ, vel, α_curve, γc, vc, dγc, dvc, dγ₀, dv, c_t]
        simp [clampedIcc_eq_self hs]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hmin_le _)
    (inv_pos.mpr (sub_pos.mpr (mem_Ioi.mp ht))).le).trans_lt
    (by simpa only [slope_def_module, smul_eq_mul, h0_val] using hlt)

end Dynamics

end
