module

public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.CompactConvergence

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Nyström Quadrature Convergence and Atkinson Stability Theory

Operator-theoretic Nyström convergence and uniform inverse stability on `C(Set.Icc a b, E)` for
continuous kernels under standard Lean axioms: Fredholm/Nyström operators, collective compactness
and strong convergence, piecewise-linear interpolation and Steklov–Pólya weight bounds, discrete
matrix `ℓ_∞` bridges, Atkinson's stability and solution convergence theorems, and a `[0, 1]`
composite midpoint base-case witness.

## Main declarations

* `fredholmIntegralOp`, `nystromApproxOp`, `isCompactOperator_fredholmIntegralOp`,
  `isCollectivelyCompact_nystromApproxOp`: integral/quadrature operators and collective compactness.
* `piecewiseLinearInterpCLM`, `exists_sum_abs_weights_le_of_tendsto`: piecewise-linear
  interpolation and the Steklov–Pólya uniform `L¹` weight bound.
* `nystromMatrixOp`, `nystromMatrix`, `nystromBlockEquiv`, `nystromBlockMatrix`: matrix bridges.
* `eventually_isUnit_and_norm_inv_le_nystromApproxOp`,
  `eventually_invertible_and_norm_inv_le_nystrom`, `nystromInterpolant`,
  `nystrom_solution_convergence`, `nystrom_base_case_witness`: Atkinson stability, convergence,
  and the `[0, 1]` composite midpoint witness.
-/

public section
noncomputable section
open Filter Metric Set Topology TauCeti
open scoped BigOperators BoundedContinuousFunction Matrix
namespace NumericalAnalysis

/-! ### 1. Continuous-Kernel Fredholm Integral Operator and Nyström Operators -/

section FredholmAndNystrom

private lemma continuous_sum_finset {ι X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_finset {ι α Y : Type*} {l : Filter α} [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) {f : ι → α → Y} {g : ι → Y}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_bound_continuous_on_compact {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [NormedAddCommGroup Y] {g : X → Y} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : X, ‖g p‖ ≤ M := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact ⟨0, le_rfl, fun p ↦ (hE.false p).elim⟩
  · obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.norm.continuousOn
    exact ⟨‖g p₀‖, norm_nonneg _, fun p ↦ hp₀ (Set.mem_univ p)⟩

private lemma exists_delta_kernel_uniform {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (hK : Continuous K)
    {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ x₁ x₂ : Set.Icc a b,
      dist x₁ x₂ < δ → ∀ t : Set.Icc a b, ‖K (x₁, t) - K (x₂, t)‖ < η := by
  obtain ⟨δ, hδ, hd⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hK) η hη
  exact ⟨δ, hδ, fun x₁ x₂ hx t ↦ by
    simpa [dist_eq_norm] using hd (by rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg])⟩

private lemma continuous_kernel_slice_eval {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)}
    (hK : Continuous K) (f : C(Set.Icc a b, E)) (x : Set.Icc a b) :
    Continuous fun t : ℝ ↦ K (x, Set.projIcc a b hab t) (f (Set.projIcc a b hab t)) :=
  (hK.comp (continuous_const.prodMk continuous_projIcc)).clm_apply
    (f.continuous.comp continuous_projIcc)

private lemma continuous_nystrom_kernel_sum {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℕ} {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (hK : Continuous K)
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (u : Fin ν → E) :
    Continuous fun x : Set.Icc a b ↦ ∑ j : Fin ν, w j • K (x, s j) (u j) :=
  continuous_sum_finset Finset.univ fun _ _ ↦ continuous_const.smul
    ((hK.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const)

private lemma norm_fredholm_slice_sub_le {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (hK : Continuous K)
    (f : C(Set.Icc a b, E)) {x₁ x₂ : Set.Icc a b} {η : ℝ}
    (hη : ∀ t : Set.Icc a b, ‖K (x₁, t) - K (x₂, t)‖ ≤ η) :
    ‖(∫ t in a..b, K (x₁, Set.projIcc a b hab t) (f (Set.projIcc a b hab t))) -
        (∫ t in a..b, K (x₂, Set.projIcc a b hab t) (f (Set.projIcc a b hab t)))‖ ≤
      η * ‖f‖ * (b - a) := by
  rw [← intervalIntegral.integral_sub
    ((continuous_kernel_slice_eval hab hK f x₁).intervalIntegrable a b)
    ((continuous_kernel_slice_eval hab hK f x₂).intervalIntegrable a b)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
  have hpt := hη (Set.projIcc a b hab t); rw [← sub_apply]
  exact ((K (x₁, Set.projIcc a b hab t) - K (x₂, Set.projIcc a b hab t)).le_opNorm _).trans
    (mul_le_mul hpt (f.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans hpt))

private lemma norm_fredholm_slice_le {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (f : C(Set.Icc a b, E))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p, ‖K p‖ ≤ M) (x : Set.Icc a b) :
    ‖∫ t in a..b, K (x, Set.projIcc a b hab t) (f (Set.projIcc a b hab t))‖ ≤
      M * (b - a) * ‖f‖ :=
  (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
    ((K (x, Set.projIcc a b hab t)).le_opNorm _).trans
      (mul_le_mul (hM _) (f.norm_coe_le_norm _) (norm_nonneg _) hM0)).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring)

private lemma continuous_fredholm_apply {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (hK : Continuous K)
    (f : C(Set.Icc a b, E)) : Continuous fun x : Set.Icc a b ↦
      ∫ t in a..b, K (x, Set.projIcc a b hab t) (f (Set.projIcc a b hab t)) := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  set B : ℝ := ‖f‖ * (b - a) + 1; have hB : 0 < B := by have := sub_nonneg.mpr hab; positivity
  obtain ⟨δ, hδ, hKδ⟩ := exists_delta_kernel_uniform hK (div_pos hε hB)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩; rw [dist_eq_norm]
  calc ‖(∫ t in a..b, K (x, Set.projIcc a b hab t) (f (Set.projIcc a b hab t))) -
          (∫ t in a..b, K (x₀, Set.projIcc a b hab t) (f (Set.projIcc a b hab t)))‖
      ≤ (ε / B) * ‖f‖ * (b - a) := norm_fredholm_slice_sub_le hab hK f fun t ↦ (hKδ x x₀ hx t).le
    _ < (ε / B) * B := by rw [mul_assoc]; gcongr; linarith
    _ = ε := div_mul_cancel₀ ε hB.ne'

section FredholmDef

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous-kernel Fredholm integral operator on `C(Set.Icc a b, E)` defined by
`(fredholmIntegralOp a b hab K hK f) x = ∫ t in a..b, K (x, t) (f t)`. -/
def fredholmIntegralOp (a b : ℝ) (hab : a ≤ b)
    (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)) (hK : Continuous K) :
    C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) :=
  let hbd := exists_bound_continuous_on_compact hK
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun x ↦ ∫ t in a..b, K (x, Set.projIcc a b hab t) (f (Set.projIcc a b hab t)),
          continuous_fredholm_apply hab hK f⟩
      map_add' := fun f g ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add]
        exact intervalIntegral.integral_add
          ((continuous_kernel_slice_eval hab hK f x).intervalIntegrable a b)
          ((continuous_kernel_slice_eval hab hK g x).intervalIntegrable a b)
      map_smul' := fun c f ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul,
          RingHom.id_apply]; exact intervalIntegral.integral_smul c _ }
    (hbd.choose * (b - a))
    (fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hbd.choose_spec.1
      (sub_nonneg.mpr hab)) (norm_nonneg f))).mpr fun x ↦ by
        simpa using norm_fredholm_slice_le hab f hbd.choose_spec.1 hbd.choose_spec.2 x)

/-- Definitional formula for `NumericalAnalysis.fredholmIntegralOp`. -/
theorem fredholmIntegralOp_def (a b : ℝ) (hab : a ≤ b)
    (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)) (hK : Continuous K) (f : C(Set.Icc a b, E)) :
    (fredholmIntegralOp a b hab K hK f : Set.Icc a b → E) =
      fun x ↦ ∫ t in a..b, K (x, Set.projIcc a b hab t) (f (Set.projIcc a b hab t)) := by rfl

/-- Pointwise evaluation of `NumericalAnalysis.fredholmIntegralOp`. -/
@[simp] theorem fredholmIntegralOp_apply (a b : ℝ) (hab : a ≤ b)
    (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)) (hK : Continuous K)
    (f : C(Set.Icc a b, E)) (x : Set.Icc a b) :
    fredholmIntegralOp a b hab K hK f x =
      ∫ t in a..b, K (x, Set.projIcc a b hab t) (f (Set.projIcc a b hab t)) := by rfl

/-- Rewrites `fredholmIntegralOp` via any extension agreeing with `K (x, t) (f t)` on `[a, b]`. -/
theorem fredholmIntegralOp_apply_eq_integral (hab : a ≤ b)
    {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (hK : Continuous K)
    (f : C(Set.Icc a b, E)) (x : Set.Icc a b) {g : ℝ → E}
    (hg : ∀ (t : ℝ) (ht : t ∈ Set.Icc a b), g t = K (x, ⟨t, ht⟩) (f ⟨t, ht⟩)) :
    fredholmIntegralOp a b hab K hK f x = ∫ t in a..b, g t := by
  rw [fredholmIntegralOp_apply]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have htI : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
  rw [Set.projIcc_of_mem hab htI, hg t htI]

/-- Operator norm bound for `NumericalAnalysis.fredholmIntegralOp` from a uniform bound on `K`. -/
theorem norm_fredholmIntegralOp_le (hab : a ≤ b)
    {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (hK : Continuous K)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p, ‖K p‖ ≤ M) :
    ‖fredholmIntegralOp a b hab K hK‖ ≤ M * (b - a) :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 (sub_nonneg.mpr hab)) fun f ↦
    (ContinuousMap.norm_le _ (by have := sub_nonneg.mpr hab; positivity)).mpr fun x ↦ by
      rw [fredholmIntegralOp_apply]; exact norm_fredholm_slice_le hab f hM0 hM x
end FredholmDef

/-- **Compactness of the Fredholm operator**: for finite-dimensional `E` and continuous `K`,
`fredholmIntegralOp a b hab K hK` is compact on `C(Set.Icc a b, E)` via Arzelà–Ascoli. -/
theorem isCompactOperator_fredholmIntegralOp {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)) (hK : Continuous K) :
    IsCompactOperator (fredholmIntegralOp a b hab K hK) := by
  let T := fredholmIntegralOp a b hab K hK
  change IsCompactOperator (T : C(Set.Icc a b, E) →ₗ[ℝ] C(Set.Icc a b, E))
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  let e : C(Set.Icc a b, E) ≃ₜ (Set.Icc a b →ᵇ E) :=
    (ContinuousMap.linearIsometryBoundedOfCompact (Set.Icc a b) E ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  obtain ⟨M, hM0, hM⟩ := exists_bound_continuous_on_compact hK
  refine BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : E) (M * (b - a))) (isCompact_closedBall 0 _) _ ?_ ?_
  · rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fredholm_slice_le hab f hM0 hM x).trans
      ((mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hf)
        (mul_nonneg hM0 (sub_nonneg.mpr hab))).trans_eq (mul_one _))
  · intro x₀; refine Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ?_
    set B : ℝ := (b - a) + 1; have hB : 0 < B := by have := sub_nonneg.mpr hab; positivity
    obtain ⟨δ, hδ, hKδ⟩ := exists_delta_kernel_uniform hK (div_pos hε hB)
    refine ⟨δ, hδ, fun x hx ⟨_, _, ⟨f, hf, rfl⟩, rfl⟩ ↦ ?_⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    change dist (T f x₀) (T f x) < ε; rw [dist_eq_norm]
    calc ‖T f x₀ - T f x‖ ≤ (ε / B) * ‖f‖ * (b - a) :=
          norm_fredholm_slice_sub_le hab hK f fun t ↦ (hKδ x₀ x (dist_comm x₀ x ▸ hx) t).le
      _ ≤ (ε / B) * 1 * (b - a) := by gcongr
      _ < (ε / B) * B := by rw [mul_one]; gcongr; linarith
      _ = ε := div_mul_cancel₀ ε hB.ne'

private lemma norm_nystrom_slice_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℕ} {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)}
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (f : C(Set.Icc a b, E))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p, ‖K p‖ ≤ M) (x : Set.Icc a b) :
    ‖∑ j : Fin ν, w j • K (x, s j) (f (s j))‖ ≤ (∑ j : Fin ν, |w j|) * M * ‖f‖ :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦ |w j| * (M * ‖f‖)) fun j _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (((K (x, s j)).le_opNorm _).trans
      (mul_le_mul (hM _) (f.norm_coe_le_norm _) (norm_nonneg _) hM0))
      (abs_nonneg _)).trans_eq (by rw [← Finset.sum_mul]; ring))

section NystromDef
variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nyström discretization `(nystromApproxOp K s w hK f) x = ∑ j, w j • K (x, s j) (f (s j))`. -/
def nystromApproxOp {ν : ℕ} (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hK : Continuous K) :
    C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) :=
  let hbd := exists_bound_continuous_on_compact hK
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∑ j : Fin ν, w j • K (x, s j) (f (s j)),
        continuous_nystrom_kernel_sum hK s w fun j ↦ f (s j)⟩
      map_add' := fun f g ↦ by ext x; simp [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by ext x; simp [map_smul, smul_comm _ c, Finset.smul_sum] }
    ((∑ j : Fin ν, |w j|) * hbd.choose)
    (fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hbd.choose_spec.1) (norm_nonneg f))).mpr
      fun x ↦ norm_nystrom_slice_le s w f hbd.choose_spec.1 hbd.choose_spec.2 x)

/-- Definitional formula for `NumericalAnalysis.nystromApproxOp`. -/
theorem nystromApproxOp_def {ν : ℕ} (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hK : Continuous K) (f : C(Set.Icc a b, E)) :
    (nystromApproxOp K s w hK f : Set.Icc a b → E) =
      fun x ↦ ∑ j : Fin ν, w j • K (x, s j) (f (s j)) := by rfl

/-- Pointwise evaluation of `NumericalAnalysis.nystromApproxOp`. -/
@[simp] theorem nystromApproxOp_apply {ν : ℕ} (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hK : Continuous K)
    (f : C(Set.Icc a b, E)) (x : Set.Icc a b) :
    nystromApproxOp K s w hK f x = ∑ j : Fin ν, w j • K (x, s j) (f (s j)) := by rfl

/-- Operator norm bound for `NumericalAnalysis.nystromApproxOp`. -/
theorem norm_nystromApproxOp_le {ν : ℕ} (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hK : Continuous K)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p, ‖K p‖ ≤ M) :
    ‖nystromApproxOp K s w hK‖ ≤ (∑ j : Fin ν, |w j|) * M :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
      rw [nystromApproxOp_apply]; exact norm_nystrom_slice_le s w f hM0 hM x

end NystromDef

private lemma norm_nystrom_sub_apply_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℕ} {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)}
    {s : Fin ν → Set.Icc a b} {w : Fin ν → ℝ} (hK : Continuous K)
    (f : C(Set.Icc a b, E)) {x₁ x₂ : Set.Icc a b} {η : ℝ}
    (hη : ∀ t : Set.Icc a b, ‖K (x₁, t) - K (x₂, t)‖ ≤ η) :
    ‖nystromApproxOp K s w hK f x₁ - nystromApproxOp K s w hK f x₂‖ ≤
      (∑ j : Fin ν, |w j|) * η * ‖f‖ := by
  simp only [nystromApproxOp_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦ |w j| * (η * ‖f‖))
    fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, ← sub_apply]
      exact mul_le_mul_of_nonneg_left (((K (x₁, s j) - K (x₂, s j)).le_opNorm _).trans
        (mul_le_mul (hη (s j)) (f.norm_coe_le_norm (s j)) (norm_nonneg _)
          ((norm_nonneg _).trans (hη (s j))))) (abs_nonneg _)).trans_eq
    (by rw [← Finset.sum_mul]; ring))

private lemma tendsto_vector_quadrature {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν : ℕ → ℕ} {s : ∀ n, Fin (ν n) → Set.Icc a b} {w : ∀ n, Fin (ν n) → ℝ}
    (hquad : ∀ φ : C(Set.Icc a b, ℝ), Tendsto (fun n ↦ ∑ j : Fin (ν n), w n j * φ (s n j))
      atTop (𝓝 (∫ t in a..b, φ (Set.projIcc a b hab t))))
    {W : ℝ} (hW0 : 0 ≤ W) (hW : ∀ n, ∑ j : Fin (ν n), |w n j| ≤ W)
    (g : C(Set.Icc a b, E)) : Tendsto (fun n ↦ ∑ j : Fin (ν n), w n j • g (s n j)) atTop
      (𝓝 (∫ t in a..b, g (Set.projIcc a b hab t))) := by
  have : Nonempty (Set.Icc a b) := (Set.nonempty_Icc.mpr hab).to_subtype
  rw [Metric.tendsto_nhds]; intro ε hε
  set C : ℝ := W + (b - a) + 1; have hC : 0 < C := by have := sub_nonneg.mpr hab; positivity
  set η : ℝ := ε / (3 * C); have hη : 0 < η := by positivity
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Set.Icc a b ↦ g ⁻¹' Metric.ball (g y) η)
    (fun _ ↦ Metric.isOpen_ball.preimage g.continuous)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, by simp [hη]⟩)
  let ψ : Set.Icc a b → Set.Icc a b → ℝ := fun y x ↦ max 0 (η - dist (g x) (g y))
  let denom : Set.Icc a b → ℝ := fun x ↦ ∑ y ∈ t, ψ y x
  have hdenom_pos : ∀ x : Set.Icc a b, 0 < denom x := fun x ↦ by
    obtain ⟨y₀, hy₀, hxy₀⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Finset.sum_pos' (fun y _ ↦ le_max_left _ _)
      ⟨y₀, hy₀, lt_of_lt_of_le (sub_pos.mpr (by simpa using hxy₀)) (le_max_right _ _)⟩
  let φ : Set.Icc a b → C(Set.Icc a b, ℝ) := fun y ↦ ⟨fun x ↦ ψ y x / denom x,
    (by fun_prop : Continuous (ψ y)).div (continuous_sum_finset t fun z _ ↦ by fun_prop)
      fun x ↦ (hdenom_pos x).ne'⟩
  have hφ_nn : ∀ y x, 0 ≤ φ y x := fun y x ↦ div_nonneg (le_max_left _ _) (hdenom_pos x).le
  have hφ_sum : ∀ x : Set.Icc a b, ∑ y ∈ t, φ y x = 1 := fun x ↦ by
    simp only [φ, ContinuousMap.coe_mk, ← Finset.sum_div]; exact div_self (hdenom_pos x).ne'
  let g_approx : ℝ → E := fun r ↦ ∑ y ∈ t, φ y (Set.projIcc a b hab r) • g y
  have hg_close : ∀ x : Set.Icc a b, ‖g x - ∑ y ∈ t, φ y x • g y‖ ≤ η := fun x ↦ by
    rw [show g x - ∑ y ∈ t, φ y x • g y = ∑ y ∈ t, φ y x • (g x - g y) by
      simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hφ_sum x]]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun y ↦ φ y x * η) fun y _ ↦ ?_
      ).trans_eq (by rw [← Finset.sum_mul, hφ_sum x, one_mul]))
    rw [norm_smul, Real.norm_of_nonneg (hφ_nn y x)]
    rcases eq_or_lt_of_le (hφ_nn y x) with h0 | hpos
    · rw [← h0]; simp
    · have hψ_pos : 0 < ψ y x := pos_of_mul_pos_left
        (by simpa [φ, div_eq_mul_inv] using hpos) (inv_nonneg.mpr (hdenom_pos x).le)
      have hlt : 0 < η - dist (g x) (g y) := by
        by_contra hle
        simp only [ψ, max_eq_left (not_lt.mp hle)] at hψ_pos; exact lt_irrefl _ hψ_pos
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (sub_pos.mp hlt).le)
        (hφ_nn y x)
  have hquad_approx : Tendsto (fun n ↦ ∑ j : Fin (ν n), w n j • g_approx (s n j)) atTop
      (𝓝 (∫ r in a..b, g_approx r)) := by
    rw [show (fun n ↦ ∑ j : Fin (ν n), w n j • g_approx (s n j)) = fun n ↦
        ∑ y ∈ t, (∑ j : Fin (ν n), w n j * φ y (s n j)) • g y by
      ext n; simp only [g_approx, Set.projIcc_of_mem hab (s n _).2, Finset.smul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _,
      show (∫ r in a..b, g_approx r) = ∑ y ∈ t, (∫ r in a..b, φ y (Set.projIcc a b hab r)) • g y
      by simp only [g_approx]
         rw [intervalIntegral.integral_finsetSum (f := fun y r ↦
           (φ y) (Set.projIcc a b hab r) • g y) fun y _ ↦ (((φ y).continuous.comp
             continuous_projIcc).smul continuous_const).intervalIntegrable a b]
         exact Finset.sum_congr rfl fun y _ ↦ intervalIntegral.integral_smul_const _ _]
    exact tendsto_sum_finset t fun y _ ↦ (hquad (φ y)).smul_const (g y)
  filter_upwards [(Metric.tendsto_nhds.mp hquad_approx) (ε / 3) (by positivity)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have hq_err : ‖(∑ j : Fin (ν n), w n j • g (s n j)) -
      (∑ j : Fin (ν n), w n j • g_approx (s n j))‖ ≤ W * η := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦ |w n j| * η) fun j _ ↦ ?_
      ).trans ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hW n) hη.le)))
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa [g_approx, Set.projIcc_of_mem hab (s n j).2] using hg_close (s n j))
      (abs_nonneg _)
  have hi_err : ‖(∫ r in a..b, g_approx r) - (∫ r in a..b, g (Set.projIcc a b hab r))‖ ≤
      (b - a) * η := by
    rw [← intervalIntegral.integral_sub (f := g_approx) (g := fun r ↦ g (Set.projIcc a b hab r))
      ((continuous_sum_finset t fun y _ ↦ ((φ y).continuous.comp continuous_projIcc).smul
        continuous_const).intervalIntegrable a b)
      ((g.continuous.comp continuous_projIcc).intervalIntegrable a b)]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ by
      rw [norm_sub_rev]; exact hg_close (Set.projIcc a b hab r)).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])
  have hCη : C * η = ε / 3 := by dsimp [η]; field_simp [hC.ne']
  linarith [norm_sub_le_norm_sub_add_norm_sub (∑ j, w n j • g (s n j))
    (∑ j, w n j • g_approx (s n j)) (∫ r in a..b, g (Set.projIcc a b hab r)),
    norm_sub_le_norm_sub_add_norm_sub (∑ j, w n j • g_approx (s n j))
      (∫ r in a..b, g_approx r) (∫ r in a..b, g (Set.projIcc a b hab r)),
    show (W + (b - a)) * η < C * η by gcongr; linarith]

/-- **Strong convergence of Nyström operators**: scalar quadrature convergence on
`C(Set.Icc a b, ℝ)` with bounded `L¹` weights implies `nystromApproxOp` converges strongly. -/
theorem tendsto_nystromApproxOp_apply {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (hK : Continuous K)
    {ν : ℕ → ℕ} {s : ∀ n, Fin (ν n) → Set.Icc a b} {w : ∀ n, Fin (ν n) → ℝ}
    (hquad : ∀ φ : C(Set.Icc a b, ℝ), Tendsto (fun n ↦ ∑ j : Fin (ν n), w n j * φ (s n j))
      atTop (𝓝 (∫ t in a..b, φ (Set.projIcc a b hab t))))
    (hW : ∃ W : ℝ, ∀ n, ∑ j : Fin (ν n), |w n j| ≤ W) (f : C(Set.Icc a b, E)) :
    Tendsto (fun n ↦ nystromApproxOp K (s n) (w n) hK f) atTop
      (𝓝 (fredholmIntegralOp a b hab K hK f)) := by
  have : Nonempty (Set.Icc a b) := (Set.nonempty_Icc.mpr hab).to_subtype
  obtain ⟨W_raw, hW_raw⟩ := hW
  set W : ℝ := max W_raw 0; have hW0 : 0 ≤ W := le_max_right _ _
  have hWn : ∀ n, ∑ j : Fin (ν n), |w n j| ≤ W := fun n ↦ (hW_raw n).trans (le_max_left _ _)
  rw [Metric.tendsto_nhds]; intro ε hε
  set B : ℝ := (W + (b - a)) * ‖f‖ + 1
  have hB : 0 < B := by have := sub_nonneg.mpr hab; positivity
  obtain ⟨δ, hδ, hKδ⟩ := exists_delta_kernel_uniform hK (div_pos (by positivity : 0 < ε / 4) hB)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : Set.Icc a b ↦ Metric.ball c δ) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  have hev : ∀ᶠ n in atTop, ∀ c ∈ t,
      ‖nystromApproxOp K (s n) (w n) hK f c - fredholmIntegralOp a b hab K hK f c‖ < ε / 4 :=
    ((Filter.eventually_all_finset t).mpr fun c _ ↦ (Metric.tendsto_nhds.mp (by
      let g : C(Set.Icc a b, E) := ⟨fun y ↦ K (c, y) (f y),
        (hK.comp (continuous_const.prodMk continuous_id)).clm_apply f.continuous⟩
      simpa [nystromApproxOp_apply, fredholmIntegralOp_apply, g] using
        tendsto_vector_quadrature hab hquad hW0 hWn g)) (ε / 4) (by positivity)).mono
      fun n hn c hc ↦ by simpa [dist_eq_norm] using hn c hc
  filter_upwards [hev] with n hn
  rw [ContinuousMap.dist_lt_iff hε]; intro x
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x)); rw [Metric.mem_ball] at hxc
  have h1 : ‖nystromApproxOp K (s n) (w n) hK f x - nystromApproxOp K (s n) (w n) hK f c‖ ≤
      W * ((ε / 4) / B) * ‖f‖ :=
    (norm_nystrom_sub_apply_le hK f fun y ↦ (hKδ x c hxc y).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hWn n) (by positivity))
        (norm_nonneg f))
  have h2 : ‖fredholmIntegralOp a b hab K hK f c - fredholmIntegralOp a b hab K hK f x‖ ≤
      ((ε / 4) / B) * ‖f‖ * (b - a) := norm_sub_rev (fredholmIntegralOp a b hab K hK f c) _ ▸
        norm_fredholm_slice_sub_le hab hK f fun y ↦ (hKδ x c hxc y).le
  have h12 : W * ((ε / 4) / B) * ‖f‖ + ((ε / 4) / B) * ‖f‖ * (b - a) < ε / 4 := by
    calc _ = ((ε / 4) / B) * ((W + (b - a)) * ‖f‖) := by ring
      _ < ((ε / 4) / B) * B := by gcongr; linarith
      _ = ε / 4 := div_mul_cancel₀ (ε / 4) hB.ne'
  rw [dist_eq_norm]
  linarith [hn c hc, norm_sub_le_norm_sub_add_norm_sub (nystromApproxOp K (s n) (w n) hK f x)
    (nystromApproxOp K (s n) (w n) hK f c) (fredholmIntegralOp a b hab K hK f x),
    norm_sub_le_norm_sub_add_norm_sub (nystromApproxOp K (s n) (w n) hK f c)
      (fredholmIntegralOp a b hab K hK f c) (fredholmIntegralOp a b hab K hK f x)]

/-- **Collective compactness of Nyström operators**: for finite-dimensional `E`, continuous `K`,
and bounded `L¹` weights, `{nystromApproxOp K (s n) (w n) hK}` is collectively compact. -/
theorem isCollectivelyCompact_nystromApproxOp {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)) (hK : Continuous K)
    {ν : ℕ → ℕ} (s : ∀ n, Fin (ν n) → Set.Icc a b) (w : ∀ n, Fin (ν n) → ℝ)
    (hW : ∃ W : ℝ, ∀ n, ∑ j : Fin (ν n), |w n j| ≤ W) :
    ContinuousLinearMap.IsCollectivelyCompact
      (Set.range fun n ↦ nystromApproxOp K (s n) (w n) hK) := by
  obtain ⟨W_raw, hW_raw⟩ := hW
  set W : ℝ := max W_raw 0; have hW0 : 0 ≤ W := le_max_right _ _
  have hWn : ∀ n, ∑ j : Fin (ν n), |w n j| ≤ W := fun n ↦ (hW_raw n).trans (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := exists_bound_continuous_on_compact hK
  rw [ContinuousLinearMap.isCollectivelyCompact_iff]
  refine IsCompact.totallyBounded ?_ |>.subset subset_closure
  let e : C(Set.Icc a b, E) ≃ₜ (Set.Icc a b →ᵇ E) :=
    (ContinuousMap.linearIsometryBoundedOfCompact (Set.Icc a b) E ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  refine BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : E) (W * M)) (isCompact_closedBall 0 _) _ ?_ ?_
  · rintro _ x ⟨_, hw₀, rfl⟩; rcases Set.mem_iUnion₂.mp hw₀ with ⟨T, ⟨n, rfl⟩, f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((nystromApproxOp K (s n) (w n) hK f).norm_coe_le_norm x).trans <|
      ((nystromApproxOp K (s n) (w n) hK).le_opNorm f).trans <|
        (mul_le_mul ((norm_nystromApproxOp_le K (s n) (w n) hK hM0 hM).trans
          (mul_le_mul_of_nonneg_right (hWn n) hM0))
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hf) (norm_nonneg _)
          (mul_nonneg hW0 hM0)).trans_eq (mul_one _)
  · intro x₀; refine Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ?_
    set B : ℝ := W + 1; have hB : 0 < B := by positivity
    obtain ⟨δ, hδ, hKδ⟩ := exists_delta_kernel_uniform hK (div_pos hε hB)
    refine ⟨δ, hδ, fun x hx ⟨_, _, hw₁, rfl⟩ ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hw₁ with ⟨T, ⟨n, rfl⟩, f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    change dist (nystromApproxOp K (s n) (w n) hK f x₀)
      (nystromApproxOp K (s n) (w n) hK f x) < ε; rw [dist_eq_norm]
    exact (norm_nystrom_sub_apply_le hK f fun t ↦ (hKδ x₀ x (dist_comm x₀ x ▸ hx) t).le).trans_lt
      (by calc _ ≤ W * (ε / B) * 1 := by gcongr; exact hWn n
            _ < (ε / B) * B := by rw [mul_one, mul_comm]; gcongr; linarith
            _ = ε := div_mul_cancel₀ ε hB.ne')

end FredholmAndNystrom

/-! ### 2. Continuous Piecewise-Linear Interpolation and Uniform Weight Bound -/

section PiecewiseLinear

private def leftHatRamp {ν : ℕ} (t : Fin ν → ℝ) (j : Fin ν) (x : ℝ) : ℝ :=
  if 0 < (j : ℕ) then
    (x - t ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) /
      (t j - t ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩)
  else 1

private def rightHatRamp {ν : ℕ} (t : Fin ν → ℝ) (j : Fin ν) (x : ℝ) : ℝ :=
  if h1 : (j : ℕ) + 1 < ν then (t ⟨(j : ℕ) + 1, h1⟩ - x) / (t ⟨(j : ℕ) + 1, h1⟩ - t j) else 1

private def hatBasis {ν : ℕ} (t : Fin ν → ℝ) (j : Fin ν) (x : ℝ) : ℝ :=
  max 0 (min (leftHatRamp t j x) (rightHatRamp t j x))

private lemma continuous_hatBasis {ν : ℕ} (t : Fin ν → ℝ) (j : Fin ν) :
    Continuous (hatBasis t j) :=
  continuous_const.max
    ((by change Continuous fun x ↦ leftHatRamp t j x; simp only [leftHatRamp]; split_ifs <;>
        fun_prop : Continuous (leftHatRamp t j)).min
     (by change Continuous fun x ↦ rightHatRamp t j x; simp only [rightHatRamp]; split_ifs <;>
        fun_prop : Continuous (rightHatRamp t j)))

private lemma leftHatRamp_le_zero {ν : ℕ} {t : Fin ν → ℝ} (ht : StrictMono t) {j : Fin ν} {x : ℝ}
    (h0 : 0 < (j : ℕ)) (hx : x ≤ t ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) :
    leftHatRamp t j x ≤ 0 := by
  rw [leftHatRamp, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_pos.mpr (ht (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 one_pos)))).le

private lemma one_le_leftHatRamp {ν : ℕ} {t : Fin ν → ℝ} (ht : StrictMono t) (j : Fin ν)
    {x : ℝ} (hx : t j ≤ x) : 1 ≤ leftHatRamp t j x := by
  rw [leftHatRamp]; split_ifs with h0
  · rw [one_le_div (sub_pos.mpr (ht (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 one_pos))))]; linarith
  · exact le_rfl

private lemma rightHatRamp_le_zero {ν : ℕ} {t : Fin ν → ℝ} (ht : StrictMono t) {j : Fin ν} {x : ℝ}
    (h1 : (j : ℕ) + 1 < ν) (hx : t ⟨(j : ℕ) + 1, h1⟩ ≤ x) : rightHatRamp t j x ≤ 0 := by
  rw [rightHatRamp]; split_ifs
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_pos.mpr (ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))).le

private lemma one_le_rightHatRamp {ν : ℕ} {t : Fin ν → ℝ} (ht : StrictMono t) (j : Fin ν)
    {x : ℝ} (hx : x ≤ t j) : 1 ≤ rightHatRamp t j x := by
  rw [rightHatRamp]; split_ifs with h1
  · rw [one_le_div (sub_pos.mpr (ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))))]; linarith
  · exact le_rfl

private lemma hatBasis_self {ν : ℕ} {t : Fin ν → ℝ} (ht : StrictMono t) (i : Fin ν) :
    hatBasis t i (t i) = 1 := by
  have hL : leftHatRamp t i (t i) = 1 := by
    rw [leftHatRamp]; split_ifs with h0 <;>
      [exact div_self (sub_pos.mpr (ht (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 one_pos)))).ne'; rfl]
  have hR : rightHatRamp t i (t i) = 1 := by
    rw [rightHatRamp]; split_ifs with h1 <;>
      [exact div_self (sub_pos.mpr (ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))).ne'; rfl]
  simp [hatBasis, hL, hR]

private lemma hatBasis_ne {ν : ℕ} {t : Fin ν → ℝ} (ht : StrictMono t)
    {i j : Fin ν} (hij : i ≠ j) : hatBasis t j (t i) = 0 := by
  have hi := i.isLt; have hj := j.isLt
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact max_eq_left ((min_le_left _ _).trans (leftHatRamp_le_zero ht (by omega)
      (ht.monotone (Fin.mk_le_mk.mpr (by omega)))))
  · exact max_eq_left ((min_le_right _ _).trans (rightHatRamp_le_zero ht (by omega)
      (ht.monotone (Fin.mk_le_mk.mpr (by omega)))))

private lemma sum_hatBasis_eq_one {ν : ℕ} (hν : 0 < ν) {t : Fin ν → ℝ}
    (ht : StrictMono t) (x : ℝ) : ∑ j : Fin ν, hatBasis t j x = 1 := by
  let j0 : Fin ν := ⟨0, hν⟩; let j1 : Fin ν := ⟨ν - 1, Nat.sub_lt hν one_pos⟩
  by_cases hx0 : x ≤ t j0
  · refine (Finset.sum_eq_single j0 (fun j _ hj ↦ max_eq_left ((min_le_left _ _).trans
      (leftHatRamp_le_zero ht (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))
        (hx0.trans (ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))))) (by simp)).trans ?_
    have hL : leftHatRamp t j0 x = 1 := by rw [leftHatRamp]; split_ifs <;> simp [j0] at *
    simp [hL, min_eq_left (one_le_rightHatRamp ht j0 hx0)]
  · by_cases hx1 : t j1 ≤ x
    · refine (Finset.sum_eq_single j1 (fun j _ hj ↦ ?_) (by simp)).trans ?_
      · have hj' := j.isLt; have hne : (j : ℕ) ≠ ν - 1 := fun h ↦ hj (Fin.ext (by simp [j1, h]))
        exact max_eq_left ((min_le_right _ _).trans (rightHatRamp_le_zero ht (by omega)
          ((ht.monotone (Fin.mk_le_mk.mpr (by omega))).trans hx1)))
      · have hR : rightHatRamp t j1 x = 1 := by
          rw [rightHatRamp]; split_ifs with h <;> [simp [j1] at h; rfl]; omega
        simp [hatBasis, hR, min_eq_right (one_le_leftHatRamp ht j1 hx1)]
    · have hx0' : t j0 < x := lt_of_not_ge hx0; have hx1' : x < t j1 := lt_of_not_ge hx1
      let S := Finset.univ.filter fun i : Fin ν ↦ t i ≤ x
      have hS_ne : S.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0'.le⟩⟩
      let k : Fin ν := S.max' hS_ne
      have hk_mem : t k ≤ x := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
      have hk_lt : (k : ℕ) < ν - 1 := lt_of_le_of_ne (Nat.le_pred_of_lt k.2) fun heq ↦
        (not_le_of_gt hx1') ((Fin.ext heq : k = j1) ▸ hk_mem)
      have hk1_lt : (k : ℕ) + 1 < ν := by omega
      let k1 : Fin ν := ⟨(k : ℕ) + 1, hk1_lt⟩
      have hk1_gt : x < t k1 := by
        by_contra hle; exact Nat.not_succ_le_self k (Fin.mk_le_mk.mp (S.le_max' k1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)))
      have hsum : ∑ j : Fin ν, hatBasis t j x = hatBasis t k x + hatBasis t k1 x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.succ_ne_self k.1), Finset.mem_univ k1⟩)]
        have hzero : ∑ j ∈ (Finset.univ.erase k).erase k1, hatBasis t j x = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjk1 : (j : ℕ) ≠ (k1 : ℕ) := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
            have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hkj := k.isLt; have hjj := j.isLt
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
            · exact max_eq_left ((min_le_right _ _).trans (rightHatRamp_le_zero ht
                (lt_of_le_of_lt hlt hkj) ((ht.monotone (Fin.mk_le_mk.mpr hlt)).trans hk_mem)))
            · have hk1_val : (k1 : ℕ) = (k : ℕ) + 1 := rfl
              exact max_eq_left ((min_le_left _ _).trans (leftHatRamp_le_zero ht (by omega)
                (hk1_gt.le.trans (ht.monotone (Fin.mk_le_mk.mpr (by omega))))))
        linarith
      have hden : 0 < t k1 - t k := sub_pos.mpr (ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
      have hk_R : rightHatRamp t k x = (t k1 - x) / (t k1 - t k) := by
        rw [rightHatRamp]; split_ifs; rfl
      have hk1_L : leftHatRamp t k1 x = (x - t k) / (t k1 - t k) := by
        rw [leftHatRamp, ite_eq_left_iff.mpr fun h ↦ absurd (by simp [k1] : 0 < (k1 : ℕ)) h]
        congr 2
      rw [hsum, show hatBasis t k x = (t k1 - x) / (t k1 - t k) by
          rw [hatBasis, min_eq_right (hk_R.symm ▸ (div_le_one hden).mpr (by linarith) |>.trans
            (one_le_leftHatRamp ht k hk_mem)),
            max_eq_right (hk_R.symm ▸ div_nonneg (sub_nonneg.mpr hk1_gt.le) hden.le), hk_R],
        show hatBasis t k1 x = (x - t k) / (t k1 - t k) by
          rw [hatBasis, min_eq_left ((hk1_L.symm ▸ (div_le_one hden).mpr (by linarith)).trans
            (one_le_rightHatRamp ht k1 hk1_gt.le)),
            max_eq_right (hk1_L.symm ▸ div_nonneg (sub_nonneg.mpr hk_mem) hden.le), hk1_L],
        ← add_div, show (t k1 - x) + (x - t k) = t k1 - t k by ring, div_self hden.ne']

private lemma norm_hat_sum_le {ν : ℕ} (hν : 0 < ν) {t : Fin ν → ℝ} (ht : StrictMono t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Fin ν → E) (x : ℝ) :
    ‖∑ j : Fin ν, hatBasis t j x • u j‖ ≤ ‖u‖ :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (le_max_left _ _)).trans_eq
    ((Finset.sum_mul _ _ _).symm.trans (by rw [sum_hatBasis_eq_one hν ht, one_mul])))

/-- Continuous piecewise-linear interpolation operator `(Fin ν → E) →L[ℝ] C(Set.Icc a b, E)`
at strictly increasing nodes `s : Fin ν → Set.Icc a b` (`0 < ν`), extending constantly outside
`[s 0, s (ν - 1)]`. -/
def piecewiseLinearInterpCLM {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : ℕ} (hν : 0 < ν) (s : Fin ν → Set.Icc a b) (hs : StrictMono s) :
    (Fin ν → E) →L[ℝ] C(Set.Icc a b, E) :=
  let t : Fin ν → ℝ := fun j ↦ (s j : ℝ)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x ↦ ∑ j : Fin ν, hatBasis t j (x : ℝ) • u j,
        continuous_sum_finset Finset.univ fun j _ ↦
          ((continuous_hatBasis t j).comp continuous_subtype_val).smul continuous_const⟩
      map_add' := fun u v ↦ by ext x; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by ext x; simp [Finset.smul_sum, smul_comm _ c] }
    1 (fun u ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
      exact fun x ↦ norm_hat_sum_le hν (fun _ _ h ↦ hs h) u x)

/-- Interpolation property of `NumericalAnalysis.piecewiseLinearInterpCLM` at every node `s i`. -/
@[simp]
theorem piecewiseLinearInterpCLM_node {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℕ} (hν : 0 < ν) (s : Fin ν → Set.Icc a b) (hs : StrictMono s)
    (u : Fin ν → E) (i : Fin ν) :
    piecewiseLinearInterpCLM hν s hs u (s i) = u i := by
  have ht : StrictMono (fun k ↦ (s k : ℝ)) := fun _ _ h ↦ hs h
  change (∑ j : Fin ν, hatBasis (fun k ↦ (s k : ℝ)) j (s i : ℝ) • u j) = u i
  refine (Finset.sum_eq_single i (fun j _ hij ↦ ?_) (by simp)).trans ?_
  · rw [hatBasis_ne ht hij.symm, zero_smul]
  · rw [hatBasis_self ht i, one_smul]

/-- `NumericalAnalysis.piecewiseLinearInterpCLM` preserves the supremum norm:
`‖piecewiseLinearInterpCLM hν s hs u‖ = ‖u‖`. -/
theorem norm_piecewiseLinearInterpCLM {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℕ} (hν : 0 < ν) (s : Fin ν → Set.Icc a b) (hs : StrictMono s)
    (u : Fin ν → E) :
    ‖piecewiseLinearInterpCLM hν s hs u‖ = ‖u‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg u)).mpr
      fun x ↦ norm_hat_sum_le hν (fun _ _ h ↦ hs h) u x)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
      simpa [piecewiseLinearInterpCLM_node] using
        (piecewiseLinearInterpCLM hν s hs u).norm_coe_le_norm (s i))

/-- Operator norm bound `‖piecewiseLinearInterpCLM hν s hs‖ ≤ 1`. -/
theorem opNorm_piecewiseLinearInterpCLM_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℕ} (hν : 0 < ν) (s : Fin ν → Set.Icc a b) (hs : StrictMono s) :
    ‖piecewiseLinearInterpCLM (E := E) hν s hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [norm_piecewiseLinearInterpCLM, one_mul]

/-- **Steklov–Pólya uniform weight `L¹` bound**: if quadrature rules `(s n, w n)` with strictly
increasing nodes converge on every continuous real function `φ ∈ C(Set.Icc a b, ℝ)`, then their
weights have uniformly bounded `L¹` sum `∑ j, |w n j| ≤ W`. -/
theorem exists_sum_abs_weights_le_of_tendsto {a b : ℝ} (hab : a ≤ b)
    {ν : ℕ → ℕ} (s : ∀ n, Fin (ν n) → Set.Icc a b) (w : ∀ n, Fin (ν n) → ℝ)
    (hs : ∀ n, StrictMono (s n))
    (hquad : ∀ φ : C(Set.Icc a b, ℝ),
      Tendsto (fun n ↦ ∑ j : Fin (ν n), w n j * φ (s n j)) atTop
        (𝓝 (∫ t in a..b, φ (Set.projIcc a b hab t)))) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ n, ∑ j : Fin (ν n), |w n j| ≤ W := by
  let Q : ℕ → C(Set.Icc a b, ℝ) →L[ℝ] ℝ := fun n ↦ LinearMap.mkContinuous
    { toFun := fun φ ↦ ∑ j : Fin (ν n), w n j * φ (s n j)
      map_add' := fun φ ψ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by simp [Finset.mul_sum, mul_left_comm] }
    (∑ j : Fin (ν n), |w n j|) fun φ ↦ by
      change ‖∑ j : Fin (ν n), w n j * φ (s n j)‖ ≤ (∑ j : Fin (ν n), |w n j|) * ‖φ‖
      refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum (g := fun j ↦ |w n j| * ‖φ‖)
        fun j _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm (s n j))
            (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
  let I₀ : C(Set.Icc a b, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ t in a..b, φ (Set.projIcc a b hab t)
      map_add' := fun φ ψ ↦ intervalIntegral.integral_add
        ((φ.continuous.comp continuous_projIcc).intervalIntegrable a b)
        ((ψ.continuous.comp continuous_projIcc).intervalIntegrable a b)
      map_smul' := fun c φ ↦ intervalIntegral.integral_smul c _ }
    (b - a) (fun φ ↦ (intervalIntegral.norm_integral_le_of_norm_le_const
      fun t _ ↦ φ.norm_coe_le_norm _).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]))
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨W, hW0, hQW⟩ :=
    ContinuousLinearMap.uniformBounded_of_tendsto_atTop (A := Q) (A₀ := I₀) hquad
  refine ⟨W, hW0, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (ν n) with h0 | hpos
  · have : IsEmpty (Fin (ν n)) := by rw [h0]; infer_instance
    simp [hW0]
  · let u : Fin (ν n) → ℝ := fun j ↦ if 0 ≤ w n j then 1 else -1
    have hu_norm : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      dsimp [u]; split_ifs <;> norm_num
    let φ := piecewiseLinearInterpCLM hpos (s n) (hs n) u
    rw [show ∑ j : Fin (ν n), |w n j| = Q n φ from Finset.sum_congr rfl fun j _ ↦ by
      change |w n j| = w n j * φ (s n j)
      rw [piecewiseLinearInterpCLM_node hpos (s n) (hs n) u j]; dsimp [u]
      split_ifs with hw <;> [rw [abs_of_nonneg hw, mul_one];
        rw [abs_of_neg (not_le.mp hw), mul_neg_one]]]
    exact (le_abs_self _).trans (((Q n).le_opNorm φ).trans ((mul_le_mul (hQW n)
      ((norm_piecewiseLinearInterpCLM hpos (s n) (hs n) u).le.trans hu_norm)
      (norm_nonneg _) hW0).trans_eq (mul_one W)))

end PiecewiseLinear

/-! ### 3. Discrete Nyström Operator, Matrix `ℓ_∞` Bridges, and Atkinson Equivalence -/

section DiscreteNystrom

section MatrixOpDef

variable {a b : ℝ} {ν : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite-dimensional discrete Nyström linear operator on `Fin ν → E` given by
`(nystromMatrixOp α K s w u) i = α • u i + ∑ j, w j • K (s i, s j) (u j)`. -/
def nystromMatrixOp (α : ℝ) (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) : (Fin ν → E) →L[ℝ] (Fin ν → E) :=
  LinearMap.mkContinuous
    { toFun := fun u i ↦ α • u i + ∑ j : Fin ν, w j • K (s i, s j) (u j)
      map_add' := fun u v ↦ by ext i; simp [smul_add, map_add, Finset.sum_add_distrib]; abel
      map_smul' := fun c u ↦ by ext i; simp [smul_add, smul_comm _ c, Finset.smul_sum] }
    (|α| + ∑ j : Fin ν, |w j| * ∑ i : Fin ν, ‖K (s i, s j)‖)
    (fun u ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      have h1 : ‖α • u i‖ ≤ |α| * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs]; gcongr; exact norm_le_pi_norm u i
      have h2 : ‖∑ j : Fin ν, w j • K (s i, s j) (u j)‖ ≤
          (∑ j : Fin ν, |w j| * ∑ k : Fin ν, ‖K (s k, s j)‖) * ‖u‖ :=
        (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum (g := fun j ↦
          |w j| * (∑ k : Fin ν, ‖K (s k, s j)‖) * ‖u‖) fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          have hk := Finset.single_le_sum (fun k _ ↦ norm_nonneg (K (s k, s j)))
            (Finset.mem_univ i)
          exact (mul_le_mul_of_nonneg_left (((K (s i, s j)).le_opNorm _).trans
            (mul_le_mul hk (norm_le_pi_norm u j) (norm_nonneg _) (by positivity)))
            (abs_nonneg _)).trans_eq (by ring)).trans_eq (Finset.sum_mul _ _ _).symm)
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))

/-- Definitional formula for `NumericalAnalysis.nystromMatrixOp`. -/
theorem nystromMatrixOp_def (α : ℝ) (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (u : Fin ν → E) :
    (nystromMatrixOp α K s w u : Fin ν → E) =
      fun i ↦ α • u i + ∑ j : Fin ν, w j • K (s i, s j) (u j) := by rfl

/-- Coordinate evaluation of `NumericalAnalysis.nystromMatrixOp`. -/
@[simp]
theorem nystromMatrixOp_apply (α : ℝ) (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (u : Fin ν → E) (i : Fin ν) :
    nystromMatrixOp α K s w u i = α • u i + ∑ j : Fin ν, w j • K (s i, s j) (u j) := by rfl

end MatrixOpDef

section MatrixBridge

open scoped Matrix.Norms.Operator

private lemma toMatrix'_eq_of_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : (κ → ℝ) →L[ℝ] (κ → ℝ)) (A : Matrix κ κ ℝ) (h : ∀ v, A *ᵥ v = T v) :
    LinearMap.toMatrix' (T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) = A := by
  apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply, h v]; rfl

private lemma toMatrix'_mul_inverse {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : (κ → ℝ) →L[ℝ] (κ → ℝ)} {A : Matrix κ κ ℝ}
    (hmat : LinearMap.toMatrix' (T : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) = A) (hu : IsUnit T) :
    A * LinearMap.toMatrix' ((Ring.inverse T : (κ → ℝ) →L[ℝ] (κ → ℝ)) :
      (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) = 1 := by
  rw [← hmat, ← LinearMap.toMatrix'_mul]
  change LinearMap.toMatrix' ((T * Ring.inverse T : (κ → ℝ) →L[ℝ] (κ → ℝ)) :
    (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) = 1
  rw [Ring.mul_inverse_cancel T hu]; simp

private lemma isUnit_clm_iff_isUnit_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : (κ → ℝ) →L[ℝ] (κ → ℝ)) (A : Matrix κ κ ℝ) (h : ∀ v, A *ᵥ v = T v) :
    IsUnit T ↔ IsUnit A := by
  have hmat := toMatrix'_eq_of_mulVec T A h
  constructor
  · intro hu; refine ⟨⟨A, LinearMap.toMatrix' ((Ring.inverse T : (κ → ℝ) →L[ℝ] (κ → ℝ)) :
      (κ → ℝ) →ₗ[ℝ] (κ → ℝ)), toMatrix'_mul_inverse hmat hu, ?_⟩, rfl⟩
    rw [← hmat, ← LinearMap.toMatrix'_mul]
    change LinearMap.toMatrix' ((Ring.inverse T * T : (κ → ℝ) →L[ℝ] (κ → ℝ)) :
      (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) = 1
    rw [Ring.inverse_mul_cancel T hu]; simp
  · intro hu; let A_inv : Matrix κ κ ℝ := ↑(hu.unit⁻¹)
    let B : (κ → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.mkContinuous (Matrix.toLin' A_inv) ‖A_inv‖
      fun v ↦ by simpa [Matrix.toLin'_apply] using Matrix.linfty_opNorm_mulVec A_inv v
    refine ⟨⟨T, B, ?_, ?_⟩, rfl⟩ <;>
    · ext v i; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      first
      | (change T (A_inv *ᵥ v) i = v i
         rw [← h, Matrix.mulVec_mulVec, hu.mul_val_inv, Matrix.one_mulVec])
      | (change (A_inv *ᵥ T v) i = v i
         rw [← h, Matrix.mulVec_mulVec, hu.val_inv_mul, Matrix.one_mulVec])

private lemma linftyOpNorm_matrix_inv_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : (κ → ℝ) →L[ℝ] (κ → ℝ)) (A : Matrix κ κ ℝ) (h : ∀ v, A *ᵥ v = T v)
    (hu : IsUnit T) : Matrix.linftyOpNorm A⁻¹ = ‖Ring.inverse T‖ := by
  rw [Matrix.inv_eq_right_inv (toMatrix'_mul_inverse (toMatrix'_eq_of_mulVec T A h) hu),
    Matrix.linftyOpNorm_eq_norm, Matrix.linfty_opNorm_toMatrix]

/-- Explicit scalar Nyström matrix `α I + K_n` in `Matrix (Fin ν) (Fin ν) ℝ`. -/
def nystromMatrix {a b : ℝ} {ν : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → (ℝ →L[ℝ] ℝ))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) : Matrix (Fin ν) (Fin ν) ℝ :=
  Matrix.of fun i j ↦ (if i = j then α else 0) + w j * K (s i, s j) 1

/-- Definitional formula for `NumericalAnalysis.nystromMatrix`. -/
theorem nystromMatrix_def {a b : ℝ} {ν : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → (ℝ →L[ℝ] ℝ)) (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) :
    nystromMatrix α K s w =
      Matrix.of fun i j ↦ (if i = j then α else 0) + w j * K (s i, s j) 1 := by rfl

/-- Entry formula for `NumericalAnalysis.nystromMatrix`. -/
@[simp]
theorem nystromMatrix_apply {a b : ℝ} {ν : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → (ℝ →L[ℝ] ℝ))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (i j : Fin ν) :
    nystromMatrix α K s w i j = (if i = j then α else 0) + w j * K (s i, s j) 1 := by rfl

private lemma nystromMatrix_mulVec {a b : ℝ} {ν : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → (ℝ →L[ℝ] ℝ))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (u : Fin ν → ℝ) :
    nystromMatrix α K s w *ᵥ u = nystromMatrixOp α K s w u := by
  ext i; simp only [Matrix.mulVec, dotProduct, nystromMatrix_apply, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    nystromMatrixOp_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hk : K (s i, s j) (u j) = K (s i, s j) (u j • (1 : ℝ)) := by simp
  rw [hk, map_smul, smul_eq_mul]; ring

/-- Exact `ℓ_∞` matrix operator norm bridge for scalar `NumericalAnalysis.nystromMatrix`. -/
theorem linftyOpNorm_nystromMatrix {a b : ℝ} {ν : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → (ℝ →L[ℝ] ℝ)) (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) :
    Matrix.linftyOpNorm (nystromMatrix α K s w) = ‖nystromMatrixOp α K s w‖ := by
  rw [Matrix.linftyOpNorm_eq_norm,
    ← toMatrix'_eq_of_mulVec _ _ (nystromMatrix_mulVec α K s w), Matrix.linfty_opNorm_toMatrix]

/-- Invertibility equivalence between `nystromMatrixOp` and `nystromMatrix` (scalar case). -/
theorem isUnit_nystromMatrixOp_iff_isUnit_nystromMatrix {a b : ℝ} {ν : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → (ℝ →L[ℝ] ℝ)) (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) :
    IsUnit (nystromMatrixOp α K s w) ↔ IsUnit (nystromMatrix α K s w) :=
  isUnit_clm_iff_isUnit_matrix _ _ (nystromMatrix_mulVec α K s w)

/-- Exact `ℓ_∞` inverse matrix norm bridge for scalar `NumericalAnalysis.nystromMatrix`. -/
theorem linftyOpNorm_nystromMatrix_inv {a b : ℝ} {ν : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → (ℝ →L[ℝ] ℝ))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hu : IsUnit (nystromMatrixOp α K s w)) :
    Matrix.linftyOpNorm (nystromMatrix α K s w)⁻¹ = ‖Ring.inverse (nystromMatrixOp α K s w)‖ :=
  linftyOpNorm_matrix_inv_eq _ _ (nystromMatrix_mulVec α K s w) hu

/-- Canonical linear isometry flattening `(Fin ν → Fin m → ℝ) ≃ₗᵢ[ℝ] (Fin (ν * m) → ℝ)`. -/
def nystromBlockEquiv (ν m : ℕ) : (Fin ν → Fin m → ℝ) ≃ₗᵢ[ℝ] (Fin (ν * m) → ℝ) where
  toFun u k := u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i r := v (finProdFinEquiv (i, r))
  left_inv u := by ext i r; simp
  right_inv v := by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun k ↦
      (norm_le_pi_norm (u _) _).trans (norm_le_pi_norm u _))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r ↦ by
        simpa [finProdFinEquiv.symm_apply_apply] using norm_le_pi_norm (fun k ↦
          u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (finProdFinEquiv (i, r)))

/-- Pointwise evaluation of `NumericalAnalysis.nystromBlockEquiv`. -/
@[simp]
theorem nystromBlockEquiv_apply (ν m : ℕ) (u : Fin ν → Fin m → ℝ) (k : Fin (ν * m)) :
    nystromBlockEquiv ν m u k =
      u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Inverse evaluation of `NumericalAnalysis.nystromBlockEquiv`. -/
@[simp]
theorem nystromBlockEquiv_symm_apply (ν m : ℕ) (v : Fin (ν * m) → ℝ) (i : Fin ν) (r : Fin m) :
    (nystromBlockEquiv ν m).symm v i r = v (finProdFinEquiv (i, r)) := by rfl

/-- Block Nyström matrix in `Matrix (Fin (ν * m)) (Fin (ν * m)) ℝ` representing
`nystromMatrixOp α K s w` on `Fin ν → Fin m → ℝ`. -/
def nystromBlockMatrix {a b : ℝ} {ν m : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) : Matrix (Fin (ν * m)) (Fin (ν * m)) ℝ :=
  Matrix.of fun k₁ k₂ ↦
    let p₁ := finProdFinEquiv.symm k₁; let p₂ := finProdFinEquiv.symm k₂
    (if k₁ = k₂ then α else 0) +
      w p₂.1 * LinearMap.toMatrix' ((K (s p₁.1, s p₂.1) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))
        p₁.2 p₂.2

/-- Definitional formula for `NumericalAnalysis.nystromBlockMatrix`. -/
theorem nystromBlockMatrix_def {a b : ℝ} {ν m : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) :
    nystromBlockMatrix α K s w =
      Matrix.of fun k₁ k₂ ↦
        let p₁ := finProdFinEquiv.symm k₁; let p₂ := finProdFinEquiv.symm k₂
        (if k₁ = k₂ then α else 0) +
          w p₂.1 * LinearMap.toMatrix' ((K (s p₁.1, s p₂.1) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))
            p₁.2 p₂.2 := by rfl

/-- Entry formula for `NumericalAnalysis.nystromBlockMatrix`. -/
@[simp]
theorem nystromBlockMatrix_apply {a b : ℝ} {ν m : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (k₁ k₂ : Fin (ν * m)) :
    nystromBlockMatrix α K s w k₁ k₂ =
      (if k₁ = k₂ then α else 0) +
        w (finProdFinEquiv.symm k₂).1 *
          LinearMap.toMatrix' ((K (s (finProdFinEquiv.symm k₁).1,
            s (finProdFinEquiv.symm k₂).1) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))
            (finProdFinEquiv.symm k₁).2 (finProdFinEquiv.symm k₂).2 := by rfl

private def conjRingEquiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) :
    (X →L[ℝ] X) ≃+* (Y →L[ℝ] Y) where
  toFun T := (e.toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun S := (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp S).comp
    e.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv T := by ext x; simp
  right_inv S := by ext y; simp
  map_mul' _ _ := by ext y; simp [ContinuousLinearMap.mul_def]
  map_add' _ _ := by ext y; simp

private lemma isUnit_conjRingEquiv_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    IsUnit (conjRingEquiv e T) ↔ IsUnit T :=
  ⟨fun h ↦ by simpa using h.map (conjRingEquiv e).symm.toMonoidHom,
   fun h ↦ h.map (conjRingEquiv e).toMonoidHom⟩

private lemma norm_conjRingEquiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    ‖conjRingEquiv e T‖ = ‖T‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ by
    change ‖e (T (e.symm v))‖ ≤ ‖T‖ * ‖v‖
    rw [e.norm_map]; exact (T.le_opNorm _).trans (by rw [e.symm.norm_map]))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
      have h := (conjRingEquiv e T).le_opNorm (e u)
      change ‖e (T (e.symm (e u)))‖ ≤ _ at h
      rwa [e.norm_map, e.symm_apply_apply, e.norm_map] at h)

private lemma conjRingEquiv_inverse {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X)
    (hT : IsUnit T) : Ring.inverse (conjRingEquiv e T) = conjRingEquiv e (Ring.inverse T) := by
  have hU := (isUnit_conjRingEquiv_iff e T).mpr hT
  rw [← mul_one (Ring.inverse (conjRingEquiv e T)),
    ← show conjRingEquiv e T * conjRingEquiv e (Ring.inverse T) = 1 by
      rw [← map_mul, Ring.mul_inverse_cancel T hT, map_one],
    ← mul_assoc, Ring.inverse_mul_cancel _ hU, one_mul]

private lemma nystromBlockMatrix_mulVec {a b : ℝ} {ν m : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (v : Fin (ν * m) → ℝ) :
    nystromBlockMatrix α K s w *ᵥ v =
      conjRingEquiv (nystromBlockEquiv ν m) (nystromMatrixOp α K s w) v := by
  ext k₁; obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective k₁
  change (∑ k₂ : Fin (ν * m), nystromBlockMatrix α K s w (finProdFinEquiv (i, r)) k₂ * v k₂) =
    (nystromBlockEquiv ν m (nystromMatrixOp α K s w ((nystromBlockEquiv ν m).symm v)))
      (finProdFinEquiv (i, r))
  rw [nystromBlockEquiv_apply, finProdFinEquiv.symm_apply_apply, nystromMatrixOp_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Equiv.sum_comp finProdFinEquiv]
  simp only [nystromBlockMatrix_apply, finProdFinEquiv.symm_apply_apply, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · simp [finProdFinEquiv.injective.eq_iff, ite_mul, zero_mul, nystromBlockEquiv_symm_apply]
  · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, show (K (s i, s j) ((nystromBlockEquiv ν m).symm v j)) r =
        (Matrix.toLin' (LinearMap.toMatrix' ((K (s i, s j) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))))
          ((nystromBlockEquiv ν m).symm v j)) r from by rw [Matrix.toLin'_toMatrix']; rfl]
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      nystromBlockEquiv_symm_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Exact `ℓ_∞` matrix norm bridge between `nystromBlockMatrix` and `nystromMatrixOp`. -/
theorem linftyOpNorm_nystromBlockMatrix {a b : ℝ} {ν m : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) :
    Matrix.linftyOpNorm (nystromBlockMatrix α K s w) = ‖nystromMatrixOp α K s w‖ := by
  rw [Matrix.linftyOpNorm_eq_norm,
    ← toMatrix'_eq_of_mulVec _ _ (nystromBlockMatrix_mulVec α K s w),
    Matrix.linfty_opNorm_toMatrix]
  exact norm_conjRingEquiv (nystromBlockEquiv ν m) (nystromMatrixOp α K s w)

/-- Invertibility equivalence between `nystromMatrixOp` and block `nystromBlockMatrix`. -/
theorem isUnit_nystromMatrixOp_iff_isUnit_nystromBlockMatrix {a b : ℝ} {ν m : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) :
    IsUnit (nystromMatrixOp α K s w) ↔ IsUnit (nystromBlockMatrix α K s w) :=
  (isUnit_conjRingEquiv_iff (nystromBlockEquiv ν m) (nystromMatrixOp α K s w)).symm.trans
    (isUnit_clm_iff_isUnit_matrix _ _ (nystromBlockMatrix_mulVec α K s w))

/-- Exact `ℓ_∞` inverse matrix norm bridge for block Nyström matrices. -/
theorem linftyOpNorm_nystromBlockMatrix_inv {a b : ℝ} {ν m : ℕ} (α : ℝ)
    (K : Set.Icc a b × Set.Icc a b → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hu : IsUnit (nystromMatrixOp α K s w)) :
    Matrix.linftyOpNorm (nystromBlockMatrix α K s w)⁻¹ =
      ‖Ring.inverse (nystromMatrixOp α K s w)‖ := by
  rw [linftyOpNorm_matrix_inv_eq _ _ (nystromBlockMatrix_mulVec α K s w)
      ((isUnit_conjRingEquiv_iff (nystromBlockEquiv ν m) _).mpr hu),
    conjRingEquiv_inverse (nystromBlockEquiv ν m) (nystromMatrixOp α K s w) hu,
    norm_conjRingEquiv]

end MatrixBridge

/-- **Atkinson's discrete-continuous equivalence**: for `α ≠ 0` and strictly increasing `s`,
invertibility of `α • 1 + nystromApproxOp K s w hK` implies invertibility of `nystromMatrixOp`
with `‖Ring.inverse (nystromMatrixOp α K s w)‖ ≤ ‖Ring.inverse (α • 1 + nystromApproxOp ...)‖`. -/
theorem nystromMatrixOp_isUnit_of_op_isUnit {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ℕ}
    {α : ℝ} (hα : α ≠ 0) {K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)} (hK : Continuous K)
    {s : Fin ν → Set.Icc a b} (hs : StrictMono s) (w : Fin ν → ℝ)
    (hunit : IsUnit (α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) +
      nystromApproxOp K s w hK)) :
    IsUnit (nystromMatrixOp α K s w) ∧
      ‖Ring.inverse (nystromMatrixOp α K s w)‖ ≤
        ‖Ring.inverse (α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) +
          nystromApproxOp K s w hK)‖ := by
  let A := α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) + nystromApproxOp K s w hK
  let A_inv := Ring.inverse A; let M := nystromMatrixOp α K s w
  rcases Nat.eq_zero_or_pos ν with h0 | hpos
  · have : IsEmpty (Fin ν) := by rw [h0]; infer_instance
    have hM1 : M = 1 := by ext u i; exact (IsEmpty.false i).elim
    have hinv0 : Ring.inverse M = 0 := by ext u i; exact (IsEmpty.false i).elim
    exact ⟨by change IsUnit M; rw [hM1]; exact isUnit_one,
      by change ‖Ring.inverse M‖ ≤ _; rw [hinv0, norm_zero]; exact norm_nonneg _⟩
  · let R : C(Set.Icc a b, E) →L[ℝ] (Fin ν → E) := LinearMap.mkContinuous
      { toFun := fun f i ↦ f (s i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun f ↦ (one_mul ‖f‖).symm ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
        fun i ↦ f.norm_coe_le_norm (s i))
    let I_lin := piecewiseLinearInterpCLM (E := E) hpos s hs
    let L : (Fin ν → E) →L[ℝ] (Fin ν → E) := R.comp (A_inv.comp I_lin)
    have hML : M * L = 1 := by
      ext y i
      have hRA : R (A (A_inv (I_lin y))) = M (R (A_inv (I_lin y))) := by ext j; simp [R, A, M]
      have hAA : A (A_inv (I_lin y)) = I_lin y := by
        simpa [ContinuousLinearMap.mul_def] using
          DFunLike.congr_fun (Ring.mul_inverse_cancel A hunit) (I_lin y)
      change (M (R (A_inv (I_lin y)))) i = y i
      rw [← hRA, hAA]; exact piecewiseLinearInterpCLM_node hpos s hs y i
    have hLM : L * M = 1 := by
      ext u i; change (R (A_inv (I_lin (M u)))) i = u i
      let f_tilde : C(Set.Icc a b, E) :=
        ⟨fun x ↦ α⁻¹ • (I_lin (M u) x - ∑ j : Fin ν, w j • K (x, s j) (u j)),
          continuous_const.smul ((I_lin (M u)).continuous.sub
            (continuous_nystrom_kernel_sum hK s w u))⟩
      have hf_node : ∀ j : Fin ν, f_tilde (s j) = u j := fun j ↦ by
        simp only [f_tilde, ContinuousMap.coe_mk,
          show I_lin (M u) (s j) = M u j from
            piecewiseLinearInterpCLM_node hpos s hs (M u) j,
          M, nystromMatrixOp_apply, add_sub_cancel_right, inv_smul_smul₀ hα]
      have hAf : A f_tilde = I_lin (M u) := by
        ext x; simp only [A, add_apply, smul_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          nystromApproxOp_apply]; simp_rw [hf_node]; simp [f_tilde, smul_inv_smul₀ hα]
      have hAA : A_inv (A f_tilde) = f_tilde := by
        simpa [ContinuousLinearMap.mul_def] using
          DFunLike.congr_fun (Ring.inverse_mul_cancel A hunit) f_tilde
      rw [← hAf, hAA]; exact hf_node i
    have hM_unit : IsUnit M := ⟨⟨M, L, hML, hLM⟩, rfl⟩
    refine ⟨hM_unit, ?_⟩
    rw [show nystromMatrixOp α K s w = M from rfl, show Ring.inverse M = L by
      rw [← one_mul L, ← Ring.inverse_mul_cancel M hM_unit, mul_assoc, hML, mul_one]]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hR : ‖R‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hI : ‖I_lin‖ ≤ 1 := opNorm_piecewiseLinearInterpCLM_le hpos s hs
    exact (R.le_opNorm _).trans ((mul_le_mul hR ((A_inv.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((I_lin.le_opNorm y).trans
        (by simpa using mul_le_mul_of_nonneg_right hI (norm_nonneg y))) (norm_nonneg _)))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

end DiscreteNystrom

/-! ### 4. Atkinson's Nyström Convergence Theorem and Solution Convergence -/

section Convergence

private lemma mem_resolventSet_complexify_neg_of_injective {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : X →L[ℝ] X} (hT : IsCompactOperator T) {α : ℝ} (hα : α ≠ 0)
    (hinj : Function.Injective (α • (1 : X →L[ℝ] X) + T)) :
    -(α : ℂ) ∈ resolventSet ℂ T.complexify := by
  have hTc : IsCompactOperator T.complexify :=
    (ContinuousLinearMap.isCollectivelyCompact_singleton_iff _).mp (by
      simpa using ((ContinuousLinearMap.isCollectivelyCompact_singleton_iff T).mpr hT).complexify)
  refine (hTc.hasEigenvalue_or_mem_resolventSet
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα))).resolve_left fun heig ↦ ?_
  change Module.End.eigenspace (T.complexify : Module.End ℂ (Complexification X))
    (-(α : ℂ)) ≠ ⊥ at heig
  obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  have h1 : T.complexify z = (-(α : ℂ)) • z := Module.End.mem_eigenspace_iff.mp hz_mem
  have hsum : T.complexify z + (α : ℂ) • z = 0 := by rw [h1, neg_smul, neg_add_cancel]
  have hre : (α • (1 : X →L[ℝ] X) + T) z.re = 0 := by
    simpa [Complexification.add_re, ContinuousLinearMap.complexify_apply_re,
      Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im, add_comm] using
      congrArg Complexification.re hsum
  have him : (α • (1 : X →L[ℝ] X) + T) z.im = 0 := by
    simpa [Complexification.add_im, ContinuousLinearMap.complexify_apply_im,
      Complexification.smul_im, Complex.ofReal_im, Complex.ofReal_re, add_comm] using
      congrArg Complexification.im hsum
  exact hz0 (Complexification.ext (by simpa using hinj (by simpa using hre))
    (by simpa using hinj (by simpa using him)))

private lemma isUnit_add_of_mem_resolventSet_complexify {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X →L[ℝ] X} {α : ℝ}
    (hres : -(α : ℂ) ∈ resolventSet ℂ T.complexify) :
    IsUnit (α • (1 : X →L[ℝ] X) + T) ∧
      ‖Ring.inverse (α • (1 : X →L[ℝ] X) + T)‖ ≤ ‖resolvent T.complexify (-(α : ℂ))‖ := by
  let S : X →L[ℝ] X := α • (1 : X →L[ℝ] X) + T
  let R : Complexification X →L[ℂ] Complexification X := resolvent T.complexify (-(α : ℂ))
  have hneg_eq : algebraMap ℂ (Complexification X →L[ℂ] Complexification X) (-(α : ℂ)) -
      T.complexify = -S.complexify := by
    rw [Algebra.algebraMap_eq_smul_one]; ext z <;>
      simp [Complexification.sub_re, Complexification.sub_im,
        ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im, S] <;>
      abel
  have hSR : S.complexify * (-R) = 1 := by
    rw [mul_neg, ← neg_mul, ← hneg_eq]; dsimp [R]
    rw [spectrum.resolvent_eq hres]; exact hres.mul_val_inv
  have hRS : (-R) * S.complexify = 1 := by
    rw [neg_mul, ← mul_neg, ← hneg_eq]; dsimp [R]
    rw [spectrum.resolvent_eq hres]; exact hres.val_inv_mul
  let Q : X →L[ℝ] X := -((Complexification.reCLM X).comp
    ((R.restrictScalars ℝ).comp (Complexification.ofRealLI X).toContinuousLinearMap))
  have hSQ : S * Q = 1 := by
    ext x
    have hc := congrArg Complexification.re (DFunLike.congr_fun hSR (Complexification.ofReal x))
    simpa [Q, S, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.complexify_apply_re, Complexification.reCLM_apply] using hc
  have hQS : Q * S = 1 := by
    ext x
    have hc := congrArg Complexification.re (DFunLike.congr_fun hRS (Complexification.ofReal x))
    simpa [Q, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.complexify_ofReal, Complexification.reCLM_apply] using hc
  have hS_unit : IsUnit S := ⟨⟨S, Q, hSQ, hQS⟩, rfl⟩
  have hS_inv : Ring.inverse S = Q := by
    rw [← one_mul Q, ← Ring.inverse_mul_cancel S hS_unit, mul_assoc, hSQ, mul_one]
  refine ⟨hS_unit, hS_inv ▸ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_⟩
  simpa [Q, Complexification.reCLM_apply, Complexification.norm_ofReal] using
    (Complexification.norm_re_le _).trans (R.le_opNorm (Complexification.ofReal x))

/-- **Continuous Nyström operator stability**: when `α ≠ 0`, `α • 1 + fredholmIntegralOp` is
injective, and `(s n, w n)` converges on `C(Set.Icc a b, ℝ)` with bounded `L¹` weights,
`α • 1 + nystromApproxOp K (s n) (w n) hK` is eventually invertible with bounded inverse norm. -/
theorem eventually_isUnit_and_norm_inv_le_nystromApproxOp {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)) (hK : Continuous K)
    {α : ℝ} (hα : α ≠ 0)
    (hinj : Function.Injective (α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) +
      fredholmIntegralOp a b hab K hK))
    {ν : ℕ → ℕ} (s : ∀ n, Fin (ν n) → Set.Icc a b) (w : ∀ n, Fin (ν n) → ℝ)
    (hquad : ∀ φ : C(Set.Icc a b, ℝ), Tendsto (fun n ↦ ∑ j : Fin (ν n), w n j * φ (s n j))
      atTop (𝓝 (∫ t in a..b, φ (Set.projIcc a b hab t))))
    (hW : ∃ W : ℝ, ∀ n, ∑ j : Fin (ν n), |w n j| ≤ W) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N : ℕ, ∀ n ≥ N,
      IsUnit (α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) +
        nystromApproxOp K (s n) (w n) hK) ∧
      ‖Ring.inverse (α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) +
        nystromApproxOp K (s n) (w n) hK)‖ ≤ C₁ := by
  let X := C(Set.Icc a b, E); let A₀ := fredholmIntegralOp a b hab K hK
  let A : ℕ → X →L[ℝ] X := fun n ↦ nystromApproxOp K (s n) (w n) hK
  have hA₀_comp := isCompactOperator_fredholmIntegralOp hab K hK
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hAc_coll : ContinuousLinearMap.IsCollectivelyCompact
      ((fun n ↦ (A n).complexify) '' Set.univ) := by
    rw [Set.image_univ, show Set.range (fun n ↦ (A n).complexify) =
        ContinuousLinearMap.complexify '' Set.range A by ext; simp]
    exact (isCollectivelyCompact_nystromApproxOp K hK s w hW).complexify
  obtain ⟨M, hM, hev⟩ :=
    ContinuousLinearMap.eventually_subset_resolventSet_and_norm_resolvent_le_of_mem
      Filter.univ_mem hAc_coll ((ContinuousLinearMap.isCollectivelyCompact_singleton_iff _).mp
        (by simpa using ((ContinuousLinearMap.isCollectivelyCompact_singleton_iff A₀).mpr
          hA₀_comp).complexify))
      (fun z ↦ by
        rw [show (fun n ↦ (A n).complexify z) = fun n ↦ (Complexification.equivProd X).symm
            (A n z.re, A n z.im) from funext fun n ↦ Complexification.ext (by simp) (by simp),
          show A₀.complexify z = (Complexification.equivProd X).symm (A₀ z.re, A₀ z.im) from
            Complexification.ext (by simp) (by simp)]
        exact ((Complexification.equivProd X).symm.continuous.tendsto _).comp
          ((tendsto_nystromApproxOp_apply hab hK hquad hW z.re).prodMk_nhds
            (tendsto_nystromApproxOp_apply hab hK hquad hW z.im)))
      isCompact_singleton (Set.singleton_subset_iff.mpr
        (mem_resolventSet_complexify_neg_of_injective hA₀_comp hα hinj))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev; refine ⟨M, hM, N, fun n hn ↦ ?_⟩
  obtain ⟨hu, hle⟩ := isUnit_add_of_mem_resolventSet_complexify ((hN n hn).1 (Set.mem_singleton _))
  exact ⟨hu, hle.trans ((hN n hn).2 _ (Set.mem_singleton _))⟩

/-- **Atkinson's Nyström Convergence Theorem (Theorem 12.4.4)**: when `a < b`, `K` is continuous,
`α ≠ 0`, `α • 1 + fredholmIntegralOp K` is injective, and `(s n, w n)` has strictly increasing
nodes and converges on `C(Set.Icc a b, ℝ)`, `nystromMatrixOp α K (s n) (w n)` is eventually
invertible with uniformly bounded inverse norm `≤ C₁`. -/
theorem eventually_invertible_and_norm_inv_le_nystrom {a b : ℝ} (hab : a < b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)) (hK : Continuous K)
    {α : ℝ} (hα : α ≠ 0)
    (hinj : Function.Injective (α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) +
      fredholmIntegralOp a b hab.le K hK))
    {ν : ℕ → ℕ} (s : ∀ n, Fin (ν n) → Set.Icc a b) (w : ∀ n, Fin (ν n) → ℝ)
    (hs : ∀ n, StrictMono (s n))
    (hquad : ∀ φ : C(Set.Icc a b, ℝ), Tendsto (fun n ↦ ∑ j : Fin (ν n), w n j * φ (s n j))
      atTop (𝓝 (∫ t in a..b, φ (Set.projIcc a b hab.le t)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N : ℕ, ∀ n ≥ N,
      IsUnit (nystromMatrixOp α K (s n) (w n)) ∧
      ‖Ring.inverse (nystromMatrixOp α K (s n) (w n))‖ ≤ C₁ := by
  obtain ⟨W, _, hW⟩ := exists_sum_abs_weights_le_of_tendsto hab.le s w hs hquad
  obtain ⟨C₁, hC₁, N, hN⟩ := eventually_isUnit_and_norm_inv_le_nystromApproxOp hab.le K hK hα
    hinj s w hquad ⟨W, hW⟩
  refine ⟨C₁, hC₁, N, fun n hn ↦ ?_⟩
  obtain ⟨hu, hle⟩ := nystromMatrixOp_isUnit_of_op_isUnit hα hK (hs n) (w n) (hN n hn).1
  exact ⟨hu, hle.trans (hN n hn).2⟩

/-- Continuous Nyström interpolant `f̃(x) = α⁻¹ (y(x) - ∑ j, w j • K (x, s j) (u j))`. -/
def nystromInterpolant {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : ℕ} (α : ℝ) (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hK : Continuous K)
    (y : C(Set.Icc a b, E)) (u : Fin ν → E) : C(Set.Icc a b, E) where
  toFun x := α⁻¹ • (y x - ∑ j : Fin ν, w j • K (x, s j) (u j))
  continuous_toFun :=
    continuous_const.smul (y.continuous.sub (continuous_nystrom_kernel_sum hK s w u))

/-- Definitional formula for `NumericalAnalysis.nystromInterpolant`. -/
theorem nystromInterpolant_def {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : ℕ} (α : ℝ) (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hK : Continuous K)
    (y : C(Set.Icc a b, E)) (u : Fin ν → E) :
    (nystromInterpolant α K s w hK y u : Set.Icc a b → E) =
      fun x ↦ α⁻¹ • (y x - ∑ j : Fin ν, w j • K (x, s j) (u j)) := by rfl

/-- Pointwise evaluation of `NumericalAnalysis.nystromInterpolant`. -/
@[simp] theorem nystromInterpolant_apply {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℕ} (α : ℝ) (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hK : Continuous K)
    (y : C(Set.Icc a b, E)) (u : Fin ν → E) (x : Set.Icc a b) :
    nystromInterpolant α K s w hK y u x =
      α⁻¹ • (y x - ∑ j : Fin ν, w j • K (x, s j) (u j)) := by rfl

/-- Nodal agreement `nystromInterpolant α K s w hK y u (s i) = u i` for Nyström solutions. -/
theorem nystromInterpolant_node {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : ℕ} {α : ℝ} (hα : α ≠ 0) (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E))
    (s : Fin ν → Set.Icc a b) (w : Fin ν → ℝ) (hK : Continuous K)
    (y : C(Set.Icc a b, E)) {u : Fin ν → E}
    (hu : nystromMatrixOp α K s w u = fun i ↦ y (s i)) (i : Fin ν) :
    nystromInterpolant α K s w hK y u (s i) = u i := by
  have hi := congr_fun hu i; simp only [nystromMatrixOp_apply] at hi
  simp only [nystromInterpolant_apply, ← hi, add_sub_cancel_right, inv_smul_smul₀ hα]

/-- **Nyström solution convergence and truncation bound**: for
`(α • 1 + fredholmIntegralOp a b hab.le K hK) f = y` under Atkinson's hypotheses,
`‖f (s n ·) - u_n‖ ≤ C₁ * ‖τ_n‖`, nodal errors tend to `0`, and Nyström interpolants converge
uniformly in `C(Set.Icc a b, E)` to `f`. -/
theorem nystrom_solution_convergence {a b : ℝ} (hab : a < b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set.Icc a b × Set.Icc a b → (E →L[ℝ] E)) (hK : Continuous K)
    {α : ℝ} (hα : α ≠ 0)
    (hinj : Function.Injective (α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) +
      fredholmIntegralOp a b hab.le K hK))
    {ν : ℕ → ℕ} (s : ∀ n, Fin (ν n) → Set.Icc a b) (w : ∀ n, Fin (ν n) → ℝ)
    (hs : ∀ n, StrictMono (s n))
    (hquad : ∀ φ : C(Set.Icc a b, ℝ), Tendsto (fun n ↦ ∑ j : Fin (ν n), w n j * φ (s n j))
      atTop (𝓝 (∫ t in a..b, φ (Set.projIcc a b hab.le t))))
    {f y : C(Set.Icc a b, E)}
    (hsol : (α • (1 : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E)) +
      fredholmIntegralOp a b hab.le K hK) f = y) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N : ℕ,
      (∀ n ≥ N, IsUnit (nystromMatrixOp α K (s n) (w n))) ∧
      (∀ n ≥ N, ∀ u_n : Fin (ν n) → E,
        nystromMatrixOp α K (s n) (w n) u_n = (fun i ↦ y (s n i)) →
          ‖fun i ↦ f (s n i) - u_n i‖ ≤
            C₁ * ‖fun i ↦ (fredholmIntegralOp a b hab.le K hK f -
              nystromApproxOp K (s n) (w n) hK f) (s n i)‖) ∧
      Tendsto (fun n ↦ ‖(fun i ↦ f (s n i)) -
        Ring.inverse (nystromMatrixOp α K (s n) (w n)) (fun i ↦ y (s n i))‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ nystromInterpolant α K (s n) (w n) hK y
        (Ring.inverse (nystromMatrixOp α K (s n) (w n)) (fun i ↦ y (s n i)))) atTop (𝓝 f) := by
  obtain ⟨W, _, hW⟩ := exists_sum_abs_weights_le_of_tendsto hab.le s w hs hquad
  obtain ⟨C₁, hC₁, N, hN⟩ :=
    eventually_invertible_and_norm_inv_le_nystrom hab K hK hα hinj s w hs hquad
  let f_n : ∀ n, Fin (ν n) → E := fun n ↦
    Ring.inverse (nystromMatrixOp α K (s n) (w n)) (fun i ↦ y (s n i))
  have herr_bound : ∀ n ≥ N, ∀ u_n : Fin (ν n) → E,
      nystromMatrixOp α K (s n) (w n) u_n = (fun i ↦ y (s n i)) →
        ‖fun i ↦ f (s n i) - u_n i‖ ≤
          C₁ * ‖fun i ↦ (fredholmIntegralOp a b hab.le K hK f -
            nystromApproxOp K (s n) (w n) hK f) (s n i)‖ := fun n hn u_n hu_n ↦ by
    let M_n := nystromMatrixOp α K (s n) (w n)
    let e_n : Fin (ν n) → E := fun i ↦ f (s n i) - u_n i
    let τ_n : Fin (ν n) → E := fun i ↦
      (fredholmIntegralOp a b hab.le K hK f - nystromApproxOp K (s n) (w n) hK f) (s n i)
    have hMe : M_n e_n = -τ_n := by
      ext i; have hsol_i := congrArg (fun g : C(Set.Icc a b, E) ↦ g (s n i)) hsol
      simp only [add_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply] at hsol_i
      have h1 := congr_fun hu_n i
      simp only [M_n, nystromMatrixOp_apply, e_n, smul_sub, map_sub,
        Finset.sum_sub_distrib] at h1 ⊢
      rw [sub_add_sub_comm, h1, ← hsol_i]; simp [τ_n, nystromApproxOp_apply]
    have he_eq : e_n = Ring.inverse M_n (-τ_n) := by
      rw [← hMe]; simpa [ContinuousLinearMap.mul_def] using
        (DFunLike.congr_fun (Ring.inverse_mul_cancel M_n (hN n hn).1) e_n).symm
    change ‖e_n‖ ≤ C₁ * ‖τ_n‖; rw [he_eq]
    exact ((Ring.inverse M_n).le_opNorm _).trans
      (by rw [norm_neg]; exact mul_le_mul (hN n hn).2 le_rfl (norm_nonneg _) hC₁.le)
  have hnorm_lim : Tendsto (fun n ↦ ‖fredholmIntegralOp a b hab.le K hK f -
      nystromApproxOp K (s n) (w n) hK f‖) atTop (𝓝 0) := by
    simp_rw [norm_sub_rev (fredholmIntegralOp a b hab.le K hK f)]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_nystromApproxOp_apply hab.le hK hquad ⟨W, hW⟩ f)
  have hτ_tend : Tendsto (fun n ↦ ‖fun i ↦ (fredholmIntegralOp a b hab.le K hK f -
      nystromApproxOp K (s n) (w n) hK f) (s n i)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i ↦ (fredholmIntegralOp a b hab.le K hK f -
        nystromApproxOp K (s n) (w n) hK f).norm_coe_le_norm (s n i)) hnorm_lim
  have he_tend : Tendsto (fun n ↦ ‖(fun i ↦ f (s n i)) - f_n n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hτ_tend.const_mul C₁) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_ge_atTop N |>.mono fun n hn ↦ herr_bound n hn (f_n n) (by
        simpa [f_n, ContinuousLinearMap.mul_def] using DFunLike.congr_fun
          (Ring.mul_inverse_cancel (nystromMatrixOp α K (s n) (w n)) (hN n hn).1)
          (fun i ↦ y (s n i))))
  have hinterp_tend : Tendsto
      (fun n ↦ nystromInterpolant α K (s n) (w n) hK y (f_n n)) atTop (𝓝 f) := by
    obtain ⟨M_K, hMK0, hMK⟩ := exists_bound_continuous_on_compact hK
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n ↦ W * M_K * ‖(fun i ↦ f (s n i)) - f_n n‖) atTop (𝓝 0) := by
      simpa using he_tend.const_mul (W * M_K)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_nystromApproxOp_apply hab.le hK hquad ⟨W, hW⟩ f)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (h1.add h2).const_mul |α|⁻¹)
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    have hsol_x := congrArg (fun g : C(Set.Icc a b, E) ↦ g x) hsol
    simp only [add_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      ContinuousMap.add_apply, ContinuousMap.smul_apply] at hsol_x
    rw [ContinuousMap.sub_apply, show nystromInterpolant α K (s n) (w n) hK y (f_n n) x - f x =
        α⁻¹ • ((∑ j : Fin (ν n), w n j • K (x, s n j) (f (s n j) - f_n n j)) +
          (fredholmIntegralOp a b hab.le K hK f x - nystromApproxOp K (s n) (w n) hK f x)) by
      rw [nystromInterpolant_apply, ← hsol_x,
        show ∑ j : Fin (ν n), w n j • K (x, s n j) (f (s n j) - f_n n j) =
          nystromApproxOp K (s n) (w n) hK f x -
            ∑ j : Fin (ν n), w n j • K (x, s n j) (f_n n j) by
          simp [map_sub, smul_sub, Finset.sum_sub_distrib, nystromApproxOp_apply]]
      nth_rw 2 [← inv_smul_smul₀ hα (f x)]; rw [← smul_sub α⁻¹]; congr 1; abel,
      norm_smul, Real.norm_eq_abs, abs_inv]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦
          |w n j| * (M_K * ‖(fun i ↦ f (s n i)) - f_n n‖)) fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (((K (x, s n j)).le_opNorm _).trans (mul_le_mul (hMK _)
          (norm_le_pi_norm ((fun i ↦ f (s n i)) - f_n n) j) (norm_nonneg _) hMK0))
          (abs_nonneg _)).trans (by rw [← Finset.sum_mul, ← mul_assoc]; gcongr; exact hW n))
    · rw [norm_sub_rev]
      exact (nystromApproxOp K (s n) (w n) hK f -
        fredholmIntegralOp a b hab.le K hK f).norm_coe_le_norm x
  exact ⟨C₁, hC₁, N, fun n hn ↦ (hN n hn).1, herr_bound, he_tend, hinterp_tend⟩

end Convergence

/-! ### 5. Composite Midpoint Quadrature and Base-Case Non-Vacuity Witness -/
section Witness

/-- Midpoint nodes `((j : ℝ) + 1 / 2) / ((n : ℝ) + 1)` on `[0, 1]`. -/
def unitMidpointNode (n : ℕ) (j : Fin (n + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨((j : ℝ) + 1 / 2) / ((n : ℝ) + 1), by
    have hj : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast j.isLt
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩

/-- Midpoint weights `1 / ((n : ℝ) + 1)` on `[0, 1]`. -/
def unitMidpointWeight (n : ℕ) (_ : Fin (n + 1)) : ℝ := 1 / ((n : ℝ) + 1)

/-- Strict monotonicity of `NumericalAnalysis.unitMidpointNode`. -/
theorem strictMono_unitMidpointNode (n : ℕ) : StrictMono (unitMidpointNode n) := fun i j hij ↦ by
  change (((i : ℝ) + 1 / 2) / ((n : ℝ) + 1)) < (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; gcongr

/-- Total `L¹` weight of `NumericalAnalysis.unitMidpointWeight` is `1`. -/
@[simp] theorem sum_abs_unitMidpointWeight (n : ℕ) :
    ∑ j : Fin (n + 1), |unitMidpointWeight n j| = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [unitMidpointWeight, abs_of_pos (div_pos one_pos hn), Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]; push_cast; exact mul_one_div_cancel hn.ne'

/-- Composite midpoint quadrature converges to `∫ t in 0..1, φ t` for every `φ ∈ C([0, 1], ℝ)`. -/
theorem tendsto_unitMidpoint_quadrature (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Tendsto (fun n ↦ ∑ j : Fin (n + 1), unitMidpointWeight n j * φ (unitMidpointNode n j))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, φ (Set.projIcc 0 1 zero_le_one t))) := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hφ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ; refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  let h : ℝ := 1 / ((n : ℝ) + 1); let g : ℝ → ℝ := fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)
  have hh_lt : h < δ := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN
  have hg_cont : Continuous g := φ.continuous.comp continuous_projIcc
  let p : ℕ → ℝ := fun k ↦ (k : ℝ) / ((n : ℝ) + 1)
  have hstep : ∀ j : Fin (n + 1), p (j + 1) - p j = h := fun j ↦ by dsimp [p, h]; push_cast; ring
  have hint_sum : ∑ j : Fin (n + 1), ∫ t in p j..p (j + 1), g t = ∫ t in (0 : ℝ)..1, g t := by
    rw [← (by simp [p] : p 0 = 0),
      ← (by dsimp [p]; push_cast; exact div_self (by positivity) : p (n + 1) = 1),
      Fin.sum_univ_eq_sum_range (fun j ↦ ∫ t in p j..p (j + 1), g t)]
    exact intervalIntegral.sum_integral_adjacent_intervals
      fun k _ ↦ hg_cont.intervalIntegrable (p k) (p (k + 1))
  have hq_sum : ∑ j : Fin (n + 1), unitMidpointWeight n j * φ (unitMidpointNode n j) =
      ∑ j : Fin (n + 1), ∫ _ in p j..p (j + 1), φ (unitMidpointNode n j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, unitMidpointWeight, hstep j, mul_comm]
  rw [hq_sum, ← hint_sum, dist_eq_norm, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  have hsub : ∀ j : Fin (n + 1), (∫ _ in p j..p (j + 1), φ (unitMidpointNode n j)) -
      (∫ t in p j..p (j + 1), g t) = ∫ t in p j..p (j + 1), (φ (unitMidpointNode n j) - g t) :=
    fun j ↦ (intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  simp_rw [hsub]
  calc |∑ j : Fin (n + 1), ∫ t in p j..p (j + 1), (φ (unitMidpointNode n j) - g t)|
      ≤ ∑ j : Fin (n + 1), |∫ t in p j..p (j + 1), (φ (unitMidpointNode n j) - g t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (n + 1), (ε / 2) * h := Finset.sum_le_sum fun j _ ↦ by
        have hple : p j ≤ p (j + 1) := by dsimp [p]; gcongr; exact Nat.le_succ _
        have hI : Set.Ioc (p j) (p (j + 1)) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
          ⟨(by dsimp [p]; positivity : 0 ≤ p j).trans ht.1.le,
            ht.2.trans (by dsimp [p]; rw [div_le_one (by positivity)]; exact_mod_cast j.isLt)⟩
        have hbd : ∀ t ∈ Set.uIoc (p j) (p (j + 1)),
            ‖φ (unitMidpointNode n j) - g t‖ ≤ ε / 2 := fun t ht ↦ by
          rw [Set.uIoc_of_le hple] at ht
          have hmid_lo : p j ≤ (unitMidpointNode n j : ℝ) := by
            dsimp [p, unitMidpointNode]; gcongr; linarith
          have hmid_hi : (unitMidpointNode n j : ℝ) ≤ p (j + 1) := by
            dsimp [p, unitMidpointNode]; push_cast; gcongr; linarith
          have hdt : dist (unitMidpointNode n j) (Set.projIcc 0 1 zero_le_one t) < δ := by
            rw [Set.projIcc_of_mem zero_le_one (hI ht)]
            exact (abs_le.mpr
              ⟨by linarith [ht.2, hstep j], by linarith [ht.1, hstep j]⟩).trans_lt hh_lt
          simpa [g, dist_eq_norm] using (hφ hdt).le
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hple), hstep j] at hint; exact hint
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [h]; push_cast
        field_simp [(show (0 : ℝ) < (n : ℝ) + 1 by positivity).ne']
    _ < ε := half_lt_self hε

/-- **Base-case non-vacuity witness**: on `[0, 1]` with `K = 0`, `α = 1`, and composite midpoint
quadrature, `1 • 1 + fredholmIntegralOp 0 1 zero_le_one 0` is injective and every
`nystromMatrixOp 1 0 ...` is invertible with exact inverse and `ℓ_∞` norm `1`. -/
theorem nystrom_base_case_witness :
    let K : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → (ℝ →L[ℝ] ℝ) := fun _ ↦ 0
    let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    Function.Injective ((1 : ℝ) • (1 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) +
        fredholmIntegralOp 0 1 zero_le_one K continuous_const) ∧
      (∀ n, IsUnit (nystromMatrixOp 1 K (unitMidpointNode n) (unitMidpointWeight n))) ∧
      (∀ n, ‖Ring.inverse
        (nystromMatrixOp 1 K (unitMidpointNode n) (unitMidpointWeight n))‖ = 1) ∧
      (∀ n, Matrix.linftyOpNorm
        (nystromMatrix 1 K (unitMidpointNode n) (unitMidpointWeight n))⁻¹ = 1) ∧
      (∀ n, Ring.inverse (nystromMatrixOp 1 K (unitMidpointNode n) (unitMidpointWeight n))
        (fun i ↦ f (unitMidpointNode n i)) = fun i ↦ f (unitMidpointNode n i)) := by
  intro K f; have hM1 : ∀ n, nystromMatrixOp 1 K (unitMidpointNode n) (unitMidpointWeight n) = 1 :=
    fun n ↦ by ext u i; simp [K]
  exact ⟨by rw [show fredholmIntegralOp 0 1 zero_le_one K continuous_const = 0 by
      ext g x; simp [K], add_zero, one_smul]; exact fun _ _ h ↦ h,
    fun n ↦ by rw [hM1 n]; exact isUnit_one,
    fun n ↦ by rw [hM1 n, Ring.inverse_one]; exact ContinuousLinearMap.norm_id,
    fun n ↦ by rw [linftyOpNorm_nystromMatrix_inv _ _ _ _ (by rw [hM1 n]; exact isUnit_one),
      hM1 n, Ring.inverse_one]; exact ContinuousLinearMap.norm_id,
    fun n ↦ by rw [hM1 n, Ring.inverse_one]; rfl⟩

end Witness
end NumericalAnalysis
end
