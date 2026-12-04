module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef

/-!
# Occupation Functionals and Occupation Kernels in Reproducing Kernel Hilbert Spaces

This module develops occupation functionals and occupation kernels for continuous trajectories in
real scalar reproducing kernel Hilbert spaces (RKHSs) of continuous functions, together with the
pointwise integral representation, time-reversal invariance, variable-interval double-integral Gram
pairing, positive semidefiniteness of occupation-kernel Gram matrices, and concrete witnesses.

## Main declarations

* `PaperLib.ContinuousMap.timeReverse`: time reversal $t \mapsto \gamma(a + b - t)$ on
  `C(Set.Icc a b, X)`.
* `PaperLib.RKHS.continuous_comp_projIcc`, `PaperLib.RKHS.intervalIntegrable_comp_projIcc`:
  continuity and interval integrability of $t \mapsto g(\gamma(\mathrm{proj}_{[a,b]}(t)))$ for
  $g \in H$.
* `PaperLib.RKHS.occupationFunctional`, `PaperLib.RKHS.occupationFunctional_apply`,
  `PaperLib.RKHS.occupationFunctional_apply_eqOn`,
  `PaperLib.RKHS.norm_occupationFunctional_le_of_norm_eval_le`,
  `PaperLib.RKHS.occupationFunctional_self`, `PaperLib.RKHS.occupationFunctional_timeReverse`: the
  bounded linear occupation functional $L_\gamma(g) = \int_a^b g(\gamma(t))\,dt$ via
  Banach--Steinhaus.
* `PaperLib.RKHS.occupationKernel`, `PaperLib.RKHS.norm_occupationKernel`,
  `PaperLib.RKHS.inner_occupationKernel`, `PaperLib.RKHS.occupationKernel_inner`,
  `PaperLib.RKHS.eq_occupationKernel_of_forall_inner_eq`, `PaperLib.RKHS.occupationKernel_self`:
  the Riesz representative $\Gamma_\gamma \in H$.
* `PaperLib.RKHS.kernel_one_symm`, `PaperLib.RKHS.occupationKernel_apply`,
  `PaperLib.RKHS.occupationKernel_apply_eqOn`, `PaperLib.RKHS.occupationKernel_timeReverse`,
  `PaperLib.RKHS.inner_occupationKernel_occupationKernel`,
  `PaperLib.RKHS.occupationKernel_inner_occupationKernel_zero`,
  `PaperLib.RKHS.norm_sq_occupationKernel`: integral representation
  $\Gamma_\gamma(x) = \int_a^b K(x, \gamma(t))\,dt$, time-reversal invariance, and double-integral
  Gram pairing on variable-length and symmetric intervals.
* `PaperLib.RKHS.occupationFunctionalOfContinuous`, `PaperLib.RKHS.occupationKernelOfContinuous`:
  convenience wrappers when the kernel $K : X \times X \to \mathrm{End}(\mathbb{R})$ is jointly
  continuous.
* `PaperLib.RKHS.isHermitian_gram_occupationKernel`,
  `PaperLib.RKHS.posSemidef_gram_occupationKernel`,
  `PaperLib.RKHS.posSemidef_gram_occupationKernel_fixed`,
  `PaperLib.RKHS.posSemidef_occupationKernel_iteratedIntegral`: symmetry and positive
  semidefiniteness of occupation-kernel Gram matrices for arbitrary trajectory families.
* `PaperLib.RKHS.affineLinearKernel`, `PaperLib.RKHS.affineLinearFeature`,
  `PaperLib.RKHS.posSemidef_positiveDefiniteKernelOperator_affineLinearKernel`,
  `PaperLib.RKHS.AffineLinearRKHS`, `PaperLib.RKHS.unitIntervalIdPath`,
  `PaperLib.RKHS.affineLinearUnitOccupationKernel`,
  `PaperLib.RKHS.affineLinearUnitOccupationKernel_apply`,
  `PaperLib.RKHS.affineLinearUnitOccupationKernel_ne_zero`,
  `PaperLib.RKHS.norm_sq_affineLinearUnitOccupationKernel`,
  `PaperLib.RKHS.norm_affineLinearUnitOccupationKernel_pos`: nontrivial affine-linear RKHS witness
  on $\mathbb{R}$ with $K(x, y) = x y + 1$ and $\gamma(t) = t$ on $[0, 1]$.

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, https://doi.org/10.1007/978-1-4419-9096-9.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  https://doi.org/10.1007/978-1-4757-3828-5.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, https://doi.org/10.1017/cbo9781316219232.
* J. A. Rosenfeld, R. Kamalapurkar, L. F. Gruss, and T. T. Johnson, *Dynamic Mode Decomposition
  for Continuous Time Systems with the Liouville Operator*, Journal of Nonlinear Science 32
  (2021), no. 1, https://doi.org/10.1007/s00332-021-09746-w.
* J. A. Rosenfeld, B. P. Russo, R. Kamalapurkar, and T. T. Johnson, *The Occupation Kernel Method
  for Nonlinear System Identification*, SIAM Journal on Control and Optimization 62 (2024), no. 3,
  1643–1668, https://doi.org/10.1137/19m127029x.
* B. Schölkopf, A. Smola, and K.-R. Müller, *Nonlinear Component Analysis as a Kernel Eigenvalue
  Problem*, Neural Computation 10 (1998), no. 5, 1299–1319,
  https://doi.org/10.1162/089976698300017467.
-/

public section

open scoped Real InnerProductSpace ComplexOrder

namespace PaperLib.ContinuousMap

/-- Time reversal of a continuous trajectory `γ : C(Set.Icc a b, X)`, sending `t` to
`γ (a + b - t)`. -/
def timeReverse {X : Type*} [TopologicalSpace X] {a b : ℝ} (γ : C(Set.Icc a b, X)) :
    C(Set.Icc a b, X) where
  toFun t := γ ⟨a + b - t.1, by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩
  continuous_toFun :=
    γ.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)

/-- Unfolding equation for `PaperLib.ContinuousMap.timeReverse`. -/
theorem timeReverse_def {X : Type*} [TopologicalSpace X] {a b : ℝ} (γ : C(Set.Icc a b, X)) :
    timeReverse γ =
      ⟨fun t ↦ γ ⟨a + b - t.1, by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩,
        γ.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.ContinuousMap.timeReverse`. -/
@[simp, grind =]
theorem timeReverse_apply {X : Type*} [TopologicalSpace X] {a b : ℝ} (γ : C(Set.Icc a b, X))
    (t : Set.Icc a b) :
    timeReverse γ t =
      γ ⟨a + b - t.1, by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩ := by
  rfl

/-- Time reversal is an involution on `C(Set.Icc a b, X)`. -/
@[simp]
theorem timeReverse_timeReverse {X : Type*} [TopologicalSpace X] {a b : ℝ}
    (γ : C(Set.Icc a b, X)) :
    timeReverse (timeReverse γ) = γ := by
  ext t
  simp only [timeReverse_apply]
  congr 1
  ext
  ring

end PaperLib.ContinuousMap

namespace PaperLib.RKHS

/-! ### Continuity and interval integrability along trajectories -/

section TrajectoryIntegrability

variable {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [_root_.RKHS ℝ H X ℝ]

/-- For an RKHS `H` of continuous functions on `X`, composing any `g : H` with a continuous
trajectory `γ : C(Set.Icc a b, X)` and interval projection `Set.projIcc a b hab` yields a
continuous real-valued function on `ℝ`. -/
lemma continuous_comp_projIcc (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (g : H) :
    Continuous (fun t : ℝ ↦ g (γ (Set.projIcc a b hab t))) :=
  (hc g).comp (γ.continuous.comp continuous_projIcc)

/-- For an RKHS `H` of continuous functions on `X`, the real-valued function
`t ↦ g (γ (Set.projIcc a b hab t))` is interval integrable on `a..b`. -/
lemma intervalIntegrable_comp_projIcc (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (g : H) :
    IntervalIntegrable (fun t : ℝ ↦ g (γ (Set.projIcc a b hab t))) MeasureTheory.volume a b :=
  (continuous_comp_projIcc hc hab γ g).intervalIntegrable a b

end TrajectoryIntegrability

/-! ### Occupation functionals and occupation kernels -/

section OccupationFunctional

variable {X : Type*} [TopologicalSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [_root_.RKHS ℝ H X ℝ]

private lemma norm_eval_bounded_on_path (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Set.Icc a b, ‖_root_.RKHS.eval H (γ t)‖ ≤ C := by
  have hpt : ∀ g : H, ∃ M : ℝ, ∀ t : Set.Icc a b, ‖_root_.RKHS.eval H (γ t) g‖ ≤ M := by
    intro g
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      (continuous_comp_projIcc hc hab γ g).abs.continuousOn
    refine ⟨M, fun t ↦ ?_⟩
    have hmem : |g (γ (Set.projIcc a b hab t.1))| ∈
        (fun s : ℝ ↦ |g (γ (Set.projIcc a b hab s))|) '' Set.Icc a b :=
      ⟨t.1, t.2, rfl⟩
    have hle := hM hmem
    rw [Set.projIcc_val hab t] at hle
    simpa [_root_.RKHS.eval_apply, Real.norm_eq_abs] using hle
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun t : Set.Icc a b ↦ _root_.RKHS.eval H (γ t)) hpt
  exact ⟨C, (norm_nonneg _).trans (hC ⟨a, Set.left_mem_Icc.mpr hab⟩), hC⟩

omit [CompleteSpace H] in
private lemma norm_integral_comp_projIcc_le {a b C : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (hC : ∀ t : Set.Icc a b, ‖_root_.RKHS.eval H (γ t)‖ ≤ C) (g : H) :
    ‖∫ t in a..b, g (γ (Set.projIcc a b hab t))‖ ≤ C * (b - a) * ‖g‖ := by
  have hle : ∀ t ∈ Set.uIoc a b, ‖g (γ (Set.projIcc a b hab t))‖ ≤ C * ‖g‖ := fun t _ ↦ by
    calc
      ‖g (γ (Set.projIcc a b hab t))‖
          = ‖_root_.RKHS.eval H (γ (Set.projIcc a b hab t)) g‖ := by
            simp [_root_.RKHS.eval_apply]
      _ ≤ ‖_root_.RKHS.eval H (γ (Set.projIcc a b hab t))‖ * ‖g‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖g‖ := mul_le_mul_of_nonneg_right (hC _) (norm_nonneg g)
  calc
    ‖∫ t in a..b, g (γ (Set.projIcc a b hab t))‖
        ≤ (C * ‖g‖) * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hle
    _ = C * (b - a) * ‖g‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      ring

/-- The bounded linear occupation functional `g ↦ ∫ t in a..b, g (γ (Set.projIcc a b hab t))`
on an RKHS `H` of continuous functions over `X`. -/
noncomputable def occupationFunctional (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) : H →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t in a..b, g (γ (Set.projIcc a b hab t))
      map_add' := fun g₁ g₂ ↦ by
        simp only [_root_.RKHS.coe_add, Pi.add_apply]
        exact intervalIntegral.integral_add
          (intervalIntegrable_comp_projIcc hc hab γ g₁)
          (intervalIntegrable_comp_projIcc hc hab γ g₂)
      map_smul' := fun c g ↦ by
        simp only [_root_.RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c _ }
    ((norm_eval_bounded_on_path H hc hab γ).choose * (b - a))
    (norm_integral_comp_projIcc_le H hab γ (norm_eval_bounded_on_path H hc hab γ).choose_spec.2)

/-- Unfolding equation for the underlying function of `PaperLib.RKHS.occupationFunctional`. -/
theorem occupationFunctional_def (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    (occupationFunctional H hc hab γ : H → ℝ) =
      fun g ↦ ∫ t in a..b, g (γ (Set.projIcc a b hab t)) := by
  rfl

variable {H} in
/-- Evaluation formula for `PaperLib.RKHS.occupationFunctional`. -/
@[simp, grind =]
theorem occupationFunctional_apply (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (g : H) :
    occupationFunctional H hc hab γ g = ∫ t in a..b, g (γ (Set.projIcc a b hab t)) := by
  rfl

variable {H} in
/-- Evaluation of `PaperLib.RKHS.occupationFunctional` using a curve `γ₀ : ℝ → X` agreeing with
`γ` on `Set.Icc a b`. -/
theorem occupationFunctional_apply_eqOn (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) {γ₀ : ℝ → X}
    (hγ : ∀ t (ht : t ∈ Set.Icc a b), γ₀ t = γ ⟨t, ht⟩) (g : H) :
    occupationFunctional H hc hab γ g = ∫ t in a..b, g (γ₀ t) := by
  rw [occupationFunctional_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  rw [Set.projIcc_of_mem hab ht, hγ t ht]

variable {H} in
/-- Operator-norm bound for `PaperLib.RKHS.occupationFunctional` when
`‖_root_.RKHS.eval H (γ t)‖ ≤ C` on `Set.Icc a b` (`0 ≤ C`). -/
theorem norm_occupationFunctional_le_of_norm_eval_le (hc : ∀ g : H, Continuous g)
    {a b C : ℝ} (hab : a ≤ b) (hC0 : 0 ≤ C) (γ : C(Set.Icc a b, X))
    (hC : ∀ t : Set.Icc a b, ‖_root_.RKHS.eval H (γ t)‖ ≤ C) :
    ‖occupationFunctional H hc hab γ‖ ≤ C * (b - a) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (sub_nonneg.mpr hab)) fun g ↦ ?_
  simpa only [occupationFunctional_apply] using norm_integral_comp_projIcc_le H hab γ hC g

variable {H} in
/-- On a zero-length interval `[a, a]`, the occupation functional vanishes. -/
@[simp]
theorem occupationFunctional_self (hc : ∀ g : H, Continuous g) {a : ℝ} (haa : a ≤ a)
    (γ : C(Set.Icc a a, X)) :
    occupationFunctional H hc haa γ = 0 := by
  ext g
  simp

/-- The occupation kernel `Γ_γ ∈ H` of a continuous trajectory `γ : C(Set.Icc a b, X)`, defined as
the Riesz representative of `occupationFunctional H hc hab γ`. -/
noncomputable def occupationKernel (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) : H :=
  (InnerProductSpace.toDual ℝ H).symm (occupationFunctional H hc hab γ)

/-- Unfolding equation for `PaperLib.RKHS.occupationKernel`. -/
theorem occupationKernel_def (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    occupationKernel H hc hab γ =
      (InnerProductSpace.toDual ℝ H).symm (occupationFunctional H hc hab γ) := by
  rfl

variable {H} in
/-- Norm equality between the occupation kernel and the occupation functional. -/
@[simp]
theorem norm_occupationKernel (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    ‖occupationKernel H hc hab γ‖ = ‖occupationFunctional H hc hab γ‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map _

variable {H} in
/-- Left Riesz pairing for `PaperLib.RKHS.occupationKernel`. -/
@[simp, grind =]
theorem occupationKernel_inner (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (g : H) :
    ⟪occupationKernel H hc hab γ, g⟫_ℝ = ∫ t in a..b, g (γ (Set.projIcc a b hab t)) := by
  rw [occupationKernel_def, InnerProductSpace.toDual_symm_apply, occupationFunctional_apply]

variable {H} in
/-- Right Riesz pairing for `PaperLib.RKHS.occupationKernel`. -/
@[simp, grind =]
theorem inner_occupationKernel (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (g : H) :
    ⟪g, occupationKernel H hc hab γ⟫_ℝ = ∫ t in a..b, g (γ (Set.projIcc a b hab t)) := by
  rw [real_inner_comm, occupationKernel_inner]

variable {H} in
/-- Uniqueness of the occupation kernel via its inner product with all elements of `H`. -/
theorem eq_occupationKernel_of_forall_inner_eq (hc : ∀ g : H, Continuous g) {a b : ℝ}
    (hab : a ≤ b) (γ : C(Set.Icc a b, X)) {u : H}
    (hu : ∀ g : H, ⟪g, u⟫_ℝ = ∫ t in a..b, g (γ (Set.projIcc a b hab t))) :
    u = occupationKernel H hc hab γ := by
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [hu g, inner_occupationKernel]

variable {H} in
/-- On a zero-length interval `[a, a]`, the occupation kernel vanishes. -/
@[simp]
theorem occupationKernel_self (hc : ∀ g : H, Continuous g) {a : ℝ} (haa : a ≤ a)
    (γ : C(Set.Icc a a, X)) :
    occupationKernel H hc haa γ = 0 := by
  refine (eq_occupationKernel_of_forall_inner_eq hc haa γ fun g ↦ ?_).symm
  simp

end OccupationFunctional

/-! ### Kernel symmetry, integral representation, time reversal, and Gram pairing -/

section KernelProperties

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [_root_.RKHS ℝ H X ℝ]

/-- Symmetry of a real scalar reproducing kernel:
`_root_.RKHS.kernel H x y 1 = _root_.RKHS.kernel H y x 1`. -/
theorem kernel_one_symm (x y : X) :
    _root_.RKHS.kernel H x y 1 = _root_.RKHS.kernel H y x 1 := by
  have h1 : _root_.RKHS.kernel H x y 1 =
      ⟪_root_.RKHS.kerFun H y 1, _root_.RKHS.kerFun H x 1⟫_ℝ := by
    simp
  have h2 : _root_.RKHS.kernel H y x 1 =
      ⟪_root_.RKHS.kerFun H x 1, _root_.RKHS.kerFun H y 1⟫_ℝ := by
    simp
  rw [h1, h2, real_inner_comm]

end KernelProperties

section IntegralRepresentation

variable {X : Type*} [TopologicalSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [_root_.RKHS ℝ H X ℝ]

/-- Pointwise integral representation of the occupation kernel:
`occupationKernel H hc hab γ x = ∫ t in a..b, _root_.RKHS.kernel H x (γ (Set.projIcc a b hab t)) 1`.
-/
theorem occupationKernel_apply (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (x : X) :
    occupationKernel H hc hab γ x =
      ∫ t in a..b, _root_.RKHS.kernel H x (γ (Set.projIcc a b hab t)) 1 := by
  have hL : ⟪_root_.RKHS.kerFun H x 1, occupationKernel H hc hab γ⟫_ℝ =
      occupationKernel H hc hab γ x := by
    simp [_root_.RKHS.kerFun_inner]
  rw [← hL, inner_occupationKernel]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [_root_.RKHS.kerFun_apply, kernel_one_symm H]

/-- Pointwise integral representation of the occupation kernel along a curve `γ₀ : ℝ → X`
agreeing with `γ` on `Set.Icc a b`. -/
theorem occupationKernel_apply_eqOn (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) {γ₀ : ℝ → X}
    (hγ : ∀ t (ht : t ∈ Set.Icc a b), γ₀ t = γ ⟨t, ht⟩) (x : X) :
    occupationKernel H hc hab γ x = ∫ t in a..b, _root_.RKHS.kernel H x (γ₀ t) 1 := by
  rw [occupationKernel_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  rw [Set.projIcc_of_mem hab ht, hγ t ht]

/-- Time-reversal invariance of the occupation functional. -/
theorem occupationFunctional_timeReverse (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    occupationFunctional H hc hab (PaperLib.ContinuousMap.timeReverse γ) =
      occupationFunctional H hc hab γ := by
  ext g
  simp only [occupationFunctional_apply]
  have hcongr :
      ∫ t in a..b, g (PaperLib.ContinuousMap.timeReverse γ (Set.projIcc a b hab t)) =
        ∫ t in a..b, g (γ (Set.projIcc a b hab (a + b - t))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have hmem : a + b - t ∈ Set.Icc a b := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    rw [Set.projIcc_of_mem hab ht, PaperLib.ContinuousMap.timeReverse_apply,
      Set.projIcc_of_mem hab hmem]
  rw [hcongr, intervalIntegral.integral_comp_sub_left
    (fun s ↦ g (γ (Set.projIcc a b hab s))) (a + b)]
  simp only [add_sub_cancel_right, add_sub_cancel_left]

/-- Time-reversal invariance of the occupation kernel: reversing `γ` on `[a, b]` leaves
`occupationKernel` unchanged. -/
theorem occupationKernel_timeReverse (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    occupationKernel H hc hab (PaperLib.ContinuousMap.timeReverse γ) =
      occupationKernel H hc hab γ := by
  simp only [occupationKernel_def, occupationFunctional_timeReverse]

/-- Double-integral Gram pairing between occupation kernels of trajectories on possibly distinct
intervals `[a₁, b₁]` and `[a₂, b₂]`. -/
theorem inner_occupationKernel_occupationKernel (hc : ∀ g : H, Continuous g)
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (γ₁ : C(Set.Icc a₁ b₁, X)) (γ₂ : C(Set.Icc a₂ b₂, X)) :
    ⟪occupationKernel H hc h₁ γ₁, occupationKernel H hc h₂ γ₂⟫_ℝ =
      ∫ t₂ in a₂..b₂, ∫ t₁ in a₁..b₁,
        _root_.RKHS.kernel H (γ₁ (Set.projIcc a₁ b₁ h₁ t₁)) (γ₂ (Set.projIcc a₂ b₂ h₂ t₂)) 1 := by
  rw [inner_occupationKernel]
  refine intervalIntegral.integral_congr fun t₂ _ ↦ ?_
  rw [occupationKernel_apply]
  refine intervalIntegral.integral_congr fun t₁ _ ↦ ?_
  exact kernel_one_symm H _ _

/-- Symmetric `[0, T]` specialization of the double-integral Gram pairing between two occupation
kernels. -/
theorem occupationKernel_inner_occupationKernel_zero (hc : ∀ g : H, Continuous g)
    {T : ℝ} (hT : 0 ≤ T) (γ₁ γ₂ : C(Set.Icc (0 : ℝ) T, X)) :
    ⟪occupationKernel H hc hT γ₁, occupationKernel H hc hT γ₂⟫_ℝ =
      ∫ t₂ in (0 : ℝ)..T, ∫ t₁ in (0 : ℝ)..T,
        _root_.RKHS.kernel H (γ₁ (Set.projIcc 0 T hT t₁)) (γ₂ (Set.projIcc 0 T hT t₂)) 1 :=
  inner_occupationKernel_occupationKernel hc hT hT γ₁ γ₂

/-- Squared norm of an occupation kernel as a double integral of the scalar reproducing kernel. -/
theorem norm_sq_occupationKernel (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    ‖occupationKernel H hc hab γ‖ ^ 2 =
      ∫ t₂ in a..b, ∫ t₁ in a..b,
        _root_.RKHS.kernel H (γ (Set.projIcc a b hab t₁)) (γ (Set.projIcc a b hab t₂)) 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_occupationKernel_occupationKernel]

/-- Squared norm of an occupation kernel along a curve `γ₀ : ℝ → X` agreeing with `γ` on
`Set.Icc a b`. -/
theorem norm_sq_occupationKernel_eqOn (hc : ∀ g : H, Continuous g) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) {γ₀ : ℝ → X}
    (hγ : ∀ t (ht : t ∈ Set.Icc a b), γ₀ t = γ ⟨t, ht⟩) :
    ‖occupationKernel H hc hab γ‖ ^ 2 =
      ∫ t₂ in a..b, ∫ t₁ in a..b, _root_.RKHS.kernel H (γ₀ t₁) (γ₀ t₂) 1 := by
  rw [norm_sq_occupationKernel]
  refine intervalIntegral.integral_congr fun t₂ ht₂ ↦ ?_
  rw [Set.uIcc_of_le hab] at ht₂
  refine intervalIntegral.integral_congr fun t₁ ht₁ ↦ ?_
  rw [Set.uIcc_of_le hab] at ht₁
  rw [Set.projIcc_of_mem hab ht₁, Set.projIcc_of_mem hab ht₂, hγ t₁ ht₁, hγ t₂ ht₂]

end IntegralRepresentation

/-! ### Continuous-kernel convenience wrappers -/

section ContinuousKernel

variable {X : Type*} [TopologicalSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [_root_.RKHS ℝ H X ℝ]

/-- Occupation functional constructed from joint continuity of `_root_.RKHS.kernel H`. -/
noncomputable def occupationFunctionalOfContinuous
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) : H →L[ℝ] ℝ :=
  occupationFunctional H (_root_.RKHS.continuous_of_continuous_kernel hk) hab γ

/-- Unfolding equation for `PaperLib.RKHS.occupationFunctionalOfContinuous`. -/
theorem occupationFunctionalOfContinuous_def
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    occupationFunctionalOfContinuous H hk hab γ =
      occupationFunctional H (_root_.RKHS.continuous_of_continuous_kernel hk) hab γ := by
  rfl

variable {H} in
/-- Evaluation formula for `PaperLib.RKHS.occupationFunctionalOfContinuous`. -/
@[simp, grind =]
theorem occupationFunctionalOfContinuous_apply
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (g : H) :
    occupationFunctionalOfContinuous H hk hab γ g =
      ∫ t in a..b, g (γ (Set.projIcc a b hab t)) := by
  rfl

/-- Occupation kernel constructed from joint continuity of `_root_.RKHS.kernel H`. -/
noncomputable def occupationKernelOfContinuous
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) : H :=
  occupationKernel H (_root_.RKHS.continuous_of_continuous_kernel hk) hab γ

/-- Unfolding equation for `PaperLib.RKHS.occupationKernelOfContinuous`. -/
theorem occupationKernelOfContinuous_def
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    occupationKernelOfContinuous H hk hab γ =
      occupationKernel H (_root_.RKHS.continuous_of_continuous_kernel hk) hab γ := by
  rfl

variable {H} in
/-- Left Riesz pairing for `PaperLib.RKHS.occupationKernelOfContinuous`. -/
@[simp, grind =]
theorem occupationKernelOfContinuous_inner
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (g : H) :
    ⟪occupationKernelOfContinuous H hk hab γ, g⟫_ℝ =
      ∫ t in a..b, g (γ (Set.projIcc a b hab t)) :=
  occupationKernel_inner (_root_.RKHS.continuous_of_continuous_kernel hk) hab γ g

variable {H} in
/-- Right Riesz pairing for `PaperLib.RKHS.occupationKernelOfContinuous`. -/
@[simp, grind =]
theorem inner_occupationKernelOfContinuous
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (g : H) :
    ⟪g, occupationKernelOfContinuous H hk hab γ⟫_ℝ =
      ∫ t in a..b, g (γ (Set.projIcc a b hab t)) :=
  inner_occupationKernel (_root_.RKHS.continuous_of_continuous_kernel hk) hab γ g

variable {H} in
/-- Integral representation for `PaperLib.RKHS.occupationKernelOfContinuous`. -/
theorem occupationKernelOfContinuous_apply
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) (x : X) :
    occupationKernelOfContinuous H hk hab γ x =
      ∫ t in a..b, _root_.RKHS.kernel H x (γ (Set.projIcc a b hab t)) 1 :=
  occupationKernel_apply (_root_.RKHS.continuous_of_continuous_kernel hk) hab γ x

variable {H} in
/-- Time-reversal invariance for `PaperLib.RKHS.occupationKernelOfContinuous`. -/
theorem occupationKernelOfContinuous_timeReverse
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2)) {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, X)) :
    occupationKernelOfContinuous H hk hab (PaperLib.ContinuousMap.timeReverse γ) =
      occupationKernelOfContinuous H hk hab γ :=
  occupationKernel_timeReverse (_root_.RKHS.continuous_of_continuous_kernel hk) hab γ

variable {H} in
/-- Double-integral Gram pairing for `PaperLib.RKHS.occupationKernelOfContinuous`. -/
theorem inner_occupationKernelOfContinuous_occupationKernelOfContinuous
    (hk : Continuous (fun p : X × X ↦ _root_.RKHS.kernel H p.1 p.2))
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (γ₁ : C(Set.Icc a₁ b₁, X)) (γ₂ : C(Set.Icc a₂ b₂, X)) :
    ⟪occupationKernelOfContinuous H hk h₁ γ₁, occupationKernelOfContinuous H hk h₂ γ₂⟫_ℝ =
      ∫ t₂ in a₂..b₂, ∫ t₁ in a₁..b₁,
        _root_.RKHS.kernel H (γ₁ (Set.projIcc a₁ b₁ h₁ t₁)) (γ₂ (Set.projIcc a₂ b₂ h₂ t₂)) 1 :=
  inner_occupationKernel_occupationKernel (_root_.RKHS.continuous_of_continuous_kernel hk)
    h₁ h₂ γ₁ γ₂

end ContinuousKernel

/-! ### Positive semidefiniteness of occupation-kernel Gram matrices -/

section GramPosSemidef

variable {X : Type*} [TopologicalSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [_root_.RKHS ℝ H X ℝ]

/-- The Gram matrix of any variable-interval family of occupation kernels is Hermitian
(symmetric). -/
theorem isHermitian_gram_occupationKernel {ι : Type*} (hc : ∀ g : H, Continuous g)
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) (γ : ∀ i, C(Set.Icc (a i) (b i), X)) :
    (Matrix.gram ℝ fun i ↦ occupationKernel H hc (hab i) (γ i)).IsHermitian :=
  Matrix.isHermitian_gram ℝ fun i ↦ occupationKernel H hc (hab i) (γ i)

/-- The Gram matrix of any variable-interval family of occupation kernels indexed by an arbitrary
type `ι` (in particular, any finite family) is positive semidefinite. -/
theorem posSemidef_gram_occupationKernel {ι : Type*} (hc : ∀ g : H, Continuous g)
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) (γ : ∀ i, C(Set.Icc (a i) (b i), X)) :
    (Matrix.gram ℝ fun i ↦ occupationKernel H hc (hab i) (γ i)).PosSemidef :=
  TauCeti.posSemidef_gram ℝ fun i ↦ occupationKernel H hc (hab i) (γ i)

/-- The Gram matrix of a family of occupation kernels on a fixed interval `[a, b]` indexed by an
arbitrary type `ι` is positive semidefinite. -/
theorem posSemidef_gram_occupationKernel_fixed {ι : Type*} (hc : ∀ g : H, Continuous g)
    {a b : ℝ} (hab : a ≤ b) (γ : ι → C(Set.Icc a b, X)) :
    (Matrix.gram ℝ fun i ↦ occupationKernel H hc hab (γ i)).PosSemidef :=
  posSemidef_gram_occupationKernel hc (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ hab) γ

/-- The iterated double-integral matrix with `(i, j)` entry
`∫ t₂ in a j..b j, ∫ t₁ in a i..b i, _root_.RKHS.kernel H (γ i (... t₁)) (γ j (... t₂)) 1` is
positive semidefinite. -/
theorem posSemidef_occupationKernel_iteratedIntegral {ι : Type*} (hc : ∀ g : H, Continuous g)
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) (γ : ∀ i, C(Set.Icc (a i) (b i), X)) :
    (Matrix.of fun i j : ι ↦
      ∫ t₂ in a j..b j, ∫ t₁ in a i..b i,
        _root_.RKHS.kernel H (γ i (Set.projIcc (a i) (b i) (hab i) t₁))
          (γ j (Set.projIcc (a j) (b j) (hab j) t₂)) 1).PosSemidef := by
  have heq : (Matrix.of fun i j : ι ↦
      ∫ t₂ in a j..b j, ∫ t₁ in a i..b i,
        _root_.RKHS.kernel H (γ i (Set.projIcc (a i) (b i) (hab i) t₁))
          (γ j (Set.projIcc (a j) (b j) (hab j) t₂)) 1) =
      Matrix.gram ℝ fun i ↦ occupationKernel H hc (hab i) (γ i) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.gram_apply]
    exact (inner_occupationKernel_occupationKernel hc (hab i) (hab j) (γ i) (γ j)).symm
  rw [heq]
  exact posSemidef_gram_occupationKernel hc a b hab γ

end GramPosSemidef

/-! ### Concrete affine-linear RKHS witness on `ℝ` -/

section Witness

/-- The affine-linear scalar kernel `K(x, y) = x * y + 1` on `ℝ`. -/
def affineLinearKernel (x y : ℝ) : ℝ := x * y + 1

/-- Unfolding equation for `PaperLib.RKHS.affineLinearKernel`. -/
theorem affineLinearKernel_def (x y : ℝ) : affineLinearKernel x y = x * y + 1 := by rfl

/-- Explicit `ℝ²` feature map `x ↦ (x, 1)` realizing `affineLinearKernel`. -/
noncomputable def affineLinearFeature (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, 1]

/-- Unfolding equation for `PaperLib.RKHS.affineLinearFeature`. -/
theorem affineLinearFeature_def (x : ℝ) : affineLinearFeature x = WithLp.toLp 2 ![x, 1] := by
  rfl

/-- Inner products of `affineLinearFeature` recover `affineLinearKernel`. -/
@[simp]
theorem inner_affineLinearFeature (x y : ℝ) :
    ⟪affineLinearFeature x, affineLinearFeature y⟫_ℝ = affineLinearKernel x y := by
  simp only [affineLinearFeature, affineLinearKernel, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_one]
  ring

/-- The affine-linear scalar kernel `K(x, y) = x * y + 1` is positive semidefinite. -/
theorem posSemidef_affineLinearKernel : Matrix.PosSemidef affineLinearKernel := by
  rw [show affineLinearKernel = Matrix.gram ℝ affineLinearFeature from
    Matrix.ext fun x y ↦ (inner_affineLinearFeature x y).symm]
  exact TauCeti.posSemidef_gram ℝ affineLinearFeature

/-- Operator-kernel positivity theorem for `affineLinearKernel`. -/
theorem posSemidef_positiveDefiniteKernelOperator_affineLinearKernel :
    (TauCeti.positiveDefiniteKernelOperator affineLinearKernel).PosSemidef :=
  TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_affineLinearKernel

/-- Canonical RKHS on `ℝ` with reproducing kernel `K(x, y) = x * y + 1`. -/
@[expose] noncomputable def AffineLinearRKHS : Type :=
  @_root_.RKHS.OfKernel ℝ _ ℝ ℝ _ _ _
    (TauCeti.positiveDefiniteKernelOperator affineLinearKernel)
    ⟨posSemidef_positiveDefiniteKernelOperator_affineLinearKernel⟩

noncomputable instance instNormedAddCommGroupAffineLinearRKHS :
    NormedAddCommGroup AffineLinearRKHS := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator affineLinearKernel).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator_affineLinearKernel⟩
  exact inferInstanceAs
    (NormedAddCommGroup
      (_root_.RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator affineLinearKernel)))

noncomputable instance instInnerProductSpaceAffineLinearRKHS :
    InnerProductSpace ℝ AffineLinearRKHS := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator affineLinearKernel).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator_affineLinearKernel⟩
  exact inferInstanceAs
    (InnerProductSpace ℝ
      (_root_.RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator affineLinearKernel)))

noncomputable instance instCompleteSpaceAffineLinearRKHS :
    CompleteSpace AffineLinearRKHS := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator affineLinearKernel).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator_affineLinearKernel⟩
  exact inferInstanceAs
    (CompleteSpace
      (_root_.RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator affineLinearKernel)))

noncomputable instance instRKHSAffineLinearRKHS :
    _root_.RKHS ℝ AffineLinearRKHS ℝ ℝ := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator affineLinearKernel).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator_affineLinearKernel⟩
  exact inferInstanceAs
    (_root_.RKHS ℝ
      (_root_.RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator affineLinearKernel)) ℝ ℝ)

/-- Pointwise evaluation of the scalar kernel of `AffineLinearRKHS`. -/
theorem kernel_affineLinearRKHS_apply (x y : ℝ) :
    _root_.RKHS.kernel AffineLinearRKHS x y 1 = x * y + 1 := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator affineLinearKernel).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator_affineLinearKernel⟩
  have hk : _root_.RKHS.kernel AffineLinearRKHS =
      TauCeti.positiveDefiniteKernelOperator affineLinearKernel :=
    _root_.RKHS.OfKernel.kernel_ofKernel
  rw [hk, TauCeti.positiveDefiniteKernelOperator_apply, mul_one, affineLinearKernel_def]

/-- Joint continuity of the operator-valued kernel of `AffineLinearRKHS`. -/
theorem continuous_kernel_affineLinearRKHS :
    Continuous (fun p : ℝ × ℝ ↦ _root_.RKHS.kernel AffineLinearRKHS p.1 p.2) := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator affineLinearKernel).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator_affineLinearKernel⟩
  have hk : _root_.RKHS.kernel AffineLinearRKHS =
      TauCeti.positiveDefiniteKernelOperator affineLinearKernel :=
    _root_.RKHS.OfKernel.kernel_ofKernel
  have heq : (fun p : ℝ × ℝ ↦ _root_.RKHS.kernel AffineLinearRKHS p.1 p.2) =
      fun p : ℝ × ℝ ↦ ContinuousLinearMap.mul ℝ ℝ (p.1 * p.2 + 1) := by
    funext p
    rw [hk]
    exact ContinuousLinearMap.ext fun z ↦ by
      simp [affineLinearKernel_def]
      ring
  rw [heq]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp
    ((continuous_fst.mul continuous_snd).add continuous_const)

/-- The identity trajectory `γ(t) = t` on `[0, 1]`. -/
def unitIntervalIdPath : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Evaluation of `unitIntervalIdPath`. -/
@[simp, grind =]
theorem unitIntervalIdPath_apply (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalIdPath t = t.1 := by rfl

/-- The occupation kernel of `γ(t) = t` on `[0, 1]` in `AffineLinearRKHS`. -/
noncomputable def affineLinearUnitOccupationKernel : AffineLinearRKHS :=
  occupationKernel AffineLinearRKHS
    (_root_.RKHS.continuous_of_continuous_kernel continuous_kernel_affineLinearRKHS)
    zero_le_one unitIntervalIdPath

/-- Unfolding equation for `PaperLib.RKHS.affineLinearUnitOccupationKernel`. -/
theorem affineLinearUnitOccupationKernel_def :
    affineLinearUnitOccupationKernel =
      occupationKernel AffineLinearRKHS
        (_root_.RKHS.continuous_of_continuous_kernel continuous_kernel_affineLinearRKHS)
        zero_le_one unitIntervalIdPath := by
  rfl

private lemma integral_unit_affine (c : ℝ) :
    ∫ t in (0 : ℝ)..1, (c * t + 1) = 1 / 2 * c + 1 := by
  have hc : IntervalIntegrable (fun t : ℝ ↦ c * t) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c * t).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hc (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul c (fun t : ℝ ↦ t), integral_id,
    intervalIntegral.integral_const]
  norm_num
  ring

/-- Closed-form pointwise value `Γ_γ(x) = (1 / 2) * x + 1` of the occupation kernel of
`γ(t) = t` on `[0, 1]` in `AffineLinearRKHS`. -/
theorem affineLinearUnitOccupationKernel_apply (x : ℝ) :
    affineLinearUnitOccupationKernel x = 1 / 2 * x + 1 := by
  rw [affineLinearUnitOccupationKernel_def,
    occupationKernel_apply_eqOn
      (_root_.RKHS.continuous_of_continuous_kernel continuous_kernel_affineLinearRKHS)
      zero_le_one unitIntervalIdPath (fun _ _ ↦ rfl)]
  have hcongr :
      ∫ t in (0 : ℝ)..1, _root_.RKHS.kernel AffineLinearRKHS x t 1 =
        ∫ t in (0 : ℝ)..1, (x * t + 1) :=
    intervalIntegral.integral_congr fun t _ ↦ kernel_affineLinearRKHS_apply x t
  rw [hcongr, integral_unit_affine]

/-- The occupation kernel `affineLinearUnitOccupationKernel` is nonzero. -/
theorem affineLinearUnitOccupationKernel_ne_zero :
    affineLinearUnitOccupationKernel ≠ 0 := by
  intro hzero
  have h0 : affineLinearUnitOccupationKernel 0 = 0 := by simp [hzero]
  rw [affineLinearUnitOccupationKernel_apply] at h0
  norm_num at h0

/-- Exact squared norm `‖Γ_γ‖^2 = 5 / 4` of `affineLinearUnitOccupationKernel`. -/
theorem norm_sq_affineLinearUnitOccupationKernel :
    ‖affineLinearUnitOccupationKernel‖ ^ 2 = 5 / 4 := by
  rw [affineLinearUnitOccupationKernel_def,
    norm_sq_occupationKernel_eqOn
      (_root_.RKHS.continuous_of_continuous_kernel continuous_kernel_affineLinearRKHS)
      zero_le_one unitIntervalIdPath (fun _ _ ↦ rfl)]
  have hinner (t₂ : ℝ) :
      ∫ t₁ in (0 : ℝ)..1, _root_.RKHS.kernel AffineLinearRKHS t₁ t₂ 1 = 1 / 2 * t₂ + 1 := by
    have hcongr :
        ∫ t₁ in (0 : ℝ)..1, _root_.RKHS.kernel AffineLinearRKHS t₁ t₂ 1 =
          ∫ t₁ in (0 : ℝ)..1, (t₂ * t₁ + 1) :=
      intervalIntegral.integral_congr fun t₁ _ ↦ by
        rw [kernel_affineLinearRKHS_apply, mul_comm]
    rw [hcongr, integral_unit_affine]
  have houter :
      ∫ t₂ in (0 : ℝ)..1, ∫ t₁ in (0 : ℝ)..1, _root_.RKHS.kernel AffineLinearRKHS t₁ t₂ 1 =
        ∫ t₂ in (0 : ℝ)..1, (1 / 2 * t₂ + 1) :=
    intervalIntegral.integral_congr fun t₂ _ ↦ hinner t₂
  rw [houter, integral_unit_affine]
  norm_num

/-- Strict positivity `0 < ‖Γ_γ‖` of `affineLinearUnitOccupationKernel`. -/
theorem norm_affineLinearUnitOccupationKernel_pos :
    0 < ‖affineLinearUnitOccupationKernel‖ :=
  norm_pos_iff.mpr affineLinearUnitOccupationKernel_ne_zero

end Witness

end PaperLib.RKHS
