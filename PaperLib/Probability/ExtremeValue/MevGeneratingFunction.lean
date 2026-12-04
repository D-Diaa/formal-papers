module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multivariate Extreme Value Generating Functions

This module develops McFadden's (1978) Multivariate Extreme Value (MEV) generating function
framework over finite choice sets `R : Type*` under standard Lean axioms. Given a homogeneity
degree `μ > 0` and a generating function `G : (R → ℝ) → ℝ` satisfying McFadden's regularity,
homogeneity, growth, and alternating-sign conditions, any positive generating vector `y : R → ℝ`
determines closed-form choice probabilities `y r * mevPartialDeriv G r y / (μ * G y)`.

## Main declarations

* `ProbabilityTheory.mevPosOrthant`, `ProbabilityTheory.mevNonnegOrthant`: strictly positive and
  nonnegative orthants in `R → ℝ`.
* `ProbabilityTheory.mevPartialDeriv`, `ProbabilityTheory.mevIteratedDeriv`: first-order and
  iterated mixed coordinate partial derivatives on `R → ℝ`.
* `ProbabilityTheory.IsMevGenerator`: McFadden's MEV generating function predicate (`μ > 0`,
  continuity on `mevNonnegOrthant R`, `C¹` smoothness on `mevPosOrthant R`, nonnegativity and
  positivity, positive `μ`-homogeneity, coordinate divergence at infinity, and alternating signs
  of mixed partial derivatives).
* `ProbabilityTheory.mevPartialDeriv_smul`, `ProbabilityTheory.sum_mul_mevPartialDeriv_eq`:
  positive `(μ - 1)`-homogeneity of coordinate partial derivatives and Euler's homogeneous
  function theorem on `mevPosOrthant R`.
* `ProbabilityTheory.mevChoiceProb`: closed-form MEV choice probabilities, together with their
  Euler sum-ratio form, `[0, 1]` bounds, unit sum, positive-scaling invariance, and continuity.
-/

public section

noncomputable section

open Filter Set Topology

namespace ProbabilityTheory

/-! ### Orthants, Coordinate Partial Derivatives, and Generating Function Axioms -/

/-- The strictly positive orthant `{z : R → ℝ | ∀ r, 0 < z r}` of generating vectors. -/
@[expose]
def mevPosOrthant (R : Type*) : Set (R → ℝ) := {z | ∀ r, 0 < z r}

/-- Definitional unfolding of `mevPosOrthant`. -/
theorem mevPosOrthant_def (R : Type*) : mevPosOrthant R = {z | ∀ r, 0 < z r} := by rfl

/-- Membership in `mevPosOrthant R` means every coordinate is strictly positive. -/
@[simp, grind =]
theorem mem_mevPosOrthant_iff {R : Type*} {z : R → ℝ} :
    z ∈ mevPosOrthant R ↔ ∀ r, 0 < z r := by
  rfl

/-- The nonnegative orthant `{z : R → ℝ | ∀ r, 0 ≤ z r}` of generating vectors. -/
@[expose]
def mevNonnegOrthant (R : Type*) : Set (R → ℝ) := {z | ∀ r, 0 ≤ z r}

/-- Definitional unfolding of `mevNonnegOrthant`. -/
theorem mevNonnegOrthant_def (R : Type*) : mevNonnegOrthant R = {z | ∀ r, 0 ≤ z r} := by rfl

/-- Membership in `mevNonnegOrthant R` means every coordinate is nonnegative. -/
@[simp, grind =]
theorem mem_mevNonnegOrthant_iff {R : Type*} {z : R → ℝ} :
    z ∈ mevNonnegOrthant R ↔ ∀ r, 0 ≤ z r := by
  rfl

/-- Every vector in the strictly positive orthant belongs to the nonnegative orthant. -/
theorem mem_mevNonnegOrthant_of_mem_mevPosOrthant {R : Type*} {z : R → ℝ}
    (hz : z ∈ mevPosOrthant R) : z ∈ mevNonnegOrthant R := fun r ↦ (hz r).le

/-- The zero vector belongs to the nonnegative orthant. -/
theorem zero_mem_mevNonnegOrthant (R : Type*) : (0 : R → ℝ) ∈ mevNonnegOrthant R := fun _ ↦ le_rfl

/-- Positive scalar multiples preserve the strictly positive orthant. -/
theorem smul_mem_mevPosOrthant {R : Type*} {a : ℝ} {z : R → ℝ} (ha : 0 < a)
    (hz : z ∈ mevPosOrthant R) : a • z ∈ mevPosOrthant R := fun r ↦ mul_pos ha (hz r)

/-- Nonnegative scalar multiples preserve the nonnegative orthant. -/
theorem smul_mem_mevNonnegOrthant {R : Type*} {a : ℝ} {z : R → ℝ} (ha : 0 ≤ a)
    (hz : z ∈ mevNonnegOrthant R) : a • z ∈ mevNonnegOrthant R := fun r ↦ mul_nonneg ha (hz r)

/-- Over a finite index set `R`, the strictly positive orthant is open in `R → ℝ`. -/
theorem isOpen_mevPosOrthant (R : Type*) [Finite R] : IsOpen (mevPosOrthant R) := by
  have hEq : mevPosOrthant R = ⋂ r : R, {z : R → ℝ | 0 < z r} := by ext z; simp
  rw [hEq]
  exact isOpen_iInter_of_finite fun r ↦ isOpen_lt continuous_const (continuous_apply r)

/-- First-order partial derivative $\partial G / \partial z_r$ of `G : (R → ℝ) → ℝ` with respect to
coordinate `r` evaluated at `z`. -/
@[expose]
def mevPartialDeriv {R : Type*} (G : (R → ℝ) → ℝ) (r : R) (z : R → ℝ) : ℝ :=
  deriv (fun t ↦ G (by classical exact Function.update z r t)) (z r)

/-- Definitional unfolding of `mevPartialDeriv`. -/
theorem mevPartialDeriv_def {R : Type*} (G : (R → ℝ) → ℝ) (r : R) (z : R → ℝ) :
    mevPartialDeriv G r z =
      deriv (fun t ↦ G (by classical exact Function.update z r t)) (z r) := by
  rfl

/-- Representation of `mevPartialDeriv` using a given `DecidableEq R` instance. -/
theorem mevPartialDeriv_eq_deriv_update {R : Type*} [DecidableEq R] (G : (R → ℝ) → ℝ) (r : R)
    (z : R → ℝ) :
    mevPartialDeriv G r z = deriv (fun t ↦ G (Function.update z r t)) (z r) := by
  rw [mevPartialDeriv_def]
  congr 1
  ext t
  congr 1
  ext p
  by_cases hp : p = r <;> simp [hp]

/-- If `G` is Fréchet differentiable at `z`, then `mevPartialDeriv G r z` agrees with the Fréchet
derivative `fderiv ℝ G z` applied to the `r`-th unit basis vector. -/
theorem mevPartialDeriv_eq_fderiv {R : Type*} [Finite R] {G : (R → ℝ) → ℝ} {z : R → ℝ} (r : R)
    (hG : DifferentiableAt ℝ G z) :
    mevPartialDeriv G r z = fderiv ℝ G z (by classical exact Pi.single r 1) := by
  classical
  let _ := Fintype.ofFinite R
  rw [mevPartialDeriv_eq_deriv_update]
  have hupd : Function.update z r (z r) = z := Function.update_eq_self r z
  have hf : HasFDerivAt G (fderiv ℝ G z) (Function.update z r (z r)) := by
    simpa [hupd] using hG.hasFDerivAt
  exact (hf.comp_hasDerivAt (z r) (hasDerivAt_update z r (z r))).deriv

/-- Coordinate partial derivative of a constant function is zero. -/
@[simp]
theorem mevPartialDeriv_const {R : Type*} (c : ℝ) (r : R) (z : R → ℝ) :
    mevPartialDeriv (fun _ : R → ℝ ↦ c) r z = 0 := by
  simp [mevPartialDeriv_def]

/-- Evaluation of `mevPartialDeriv` from a one-dimensional `HasDerivAt` certificate. -/
theorem mevPartialDeriv_of_hasDerivAt {R : Type*} [DecidableEq R] {G : (R → ℝ) → ℝ} {r : R}
    {z : R → ℝ} {d : ℝ} (h : HasDerivAt (fun t ↦ G (Function.update z r t)) d (z r)) :
    mevPartialDeriv G r z = d := by
  rw [mevPartialDeriv_eq_deriv_update, h.deriv]

/-- Iterated coordinate partial derivative along a list of coordinate indices. -/
@[expose]
def mevIteratedDeriv {R : Type*} (G : (R → ℝ) → ℝ) : List R → (R → ℝ) → ℝ
  | [] => G
  | r :: rs => mevPartialDeriv (mevIteratedDeriv G rs) r

/-- Definitional unfolding of `mevIteratedDeriv` as a right fold of `mevPartialDeriv`. -/
theorem mevIteratedDeriv_def {R : Type*} (G : (R → ℝ) → ℝ) (L : List R) :
    mevIteratedDeriv G L = List.foldr (fun r H ↦ mevPartialDeriv H r) G L := by
  induction L with
  | nil => rfl
  | cons r rs ih => simp [mevIteratedDeriv, ih]

/-- Iterated partial derivative along the empty list is `G` itself. -/
@[simp, grind =]
theorem mevIteratedDeriv_nil {R : Type*} (G : (R → ℝ) → ℝ) : mevIteratedDeriv G [] = G := by
  rfl

/-- Iterated partial derivative along `r :: rs` differentiates in coordinate `r`. -/
@[simp, grind =]
theorem mevIteratedDeriv_cons {R : Type*} (G : (R → ℝ) → ℝ) (r : R) (rs : List R) :
    mevIteratedDeriv G (r :: rs) = mevPartialDeriv (mevIteratedDeriv G rs) r := by
  rfl

/-- Iterated partial derivative along `[r]` is `mevPartialDeriv G r`. -/
theorem mevIteratedDeriv_singleton {R : Type*} (G : (R → ℝ) → ℝ) (r : R) :
    mevIteratedDeriv G [r] = mevPartialDeriv G r := by
  rfl

/-- McFadden's Multivariate Extreme Value generating function axioms on `R → ℝ` with homogeneity
degree `μ > 0`. -/
structure IsMevGenerator {R : Type*} [Fintype R] (μ : ℝ) (G : (R → ℝ) → ℝ) : Prop where
  /-- Scale / homogeneity parameter `μ` is strictly positive. -/
  mu_pos : 0 < μ
  /-- Continuity on the closed nonnegative orthant. -/
  continuousOn_nonnegOrthant : ContinuousOn G (mevNonnegOrthant R)
  /-- Continuous Fréchet differentiability of order `max 1 (Fintype.card R)` on the open strictly
  positive orthant, ensuring all distinct-coordinate mixed partials up to order `|R|` exist and
  are continuous. -/
  contDiffOn_posOrthant : ContDiffOn ℝ (max 1 (Fintype.card R)) G (mevPosOrthant R)
  /-- Nonnegativity on the nonnegative orthant. -/
  nonneg_of_nonnegOrthant : ∀ ⦃z : R → ℝ⦄, z ∈ mevNonnegOrthant R → 0 ≤ G z
  /-- Strict positivity on the strictly positive orthant when the choice set is nonempty. -/
  pos_of_posOrthant : ∀ [Nonempty R] ⦃z : R → ℝ⦄, z ∈ mevPosOrthant R → 0 < G z
  /-- Positive `μ`-homogeneity on the nonnegative orthant. -/
  homog :
    ∀ ⦃a : ℝ⦄, 0 < a → ∀ ⦃z : R → ℝ⦄, z ∈ mevNonnegOrthant R → G (a • z) = a ^ μ * G z
  /-- Unbounded growth as any single coordinate tends to `+∞` from the positive orthant. -/
  tendsto_atTop : ∀ (r : R) ⦃z : R → ℝ⦄, z ∈ mevPosOrthant R →
    Tendsto (fun t ↦ G (by classical exact Function.update z r t)) atTop atTop
  /-- Alternating signs of mixed partial derivatives with respect to distinct coordinates. -/
  alternating_signs : ∀ ⦃L : List R⦄, L.Nodup → L ≠ [] → ∀ ⦃z : R → ℝ⦄, z ∈ mevPosOrthant R →
    0 ≤ (-1 : ℝ) ^ (L.length - 1) * mevIteratedDeriv G L z

/-- Explicit conjunction characterization of `IsMevGenerator`. -/
theorem isMevGenerator_def {R : Type*} [Fintype R] (μ : ℝ) (G : (R → ℝ) → ℝ) :
    IsMevGenerator μ G ↔
      0 < μ ∧ ContinuousOn G (mevNonnegOrthant R) ∧
      ContDiffOn ℝ (max 1 (Fintype.card R)) G (mevPosOrthant R) ∧
      (∀ z ∈ mevNonnegOrthant R, 0 ≤ G z) ∧
      (Nonempty R → ∀ z ∈ mevPosOrthant R, 0 < G z) ∧
      (∀ a > 0, ∀ z ∈ mevNonnegOrthant R, G (a • z) = a ^ μ * G z) ∧
      (∀ (r : R) (z : R → ℝ), z ∈ mevPosOrthant R →
        Tendsto (fun t ↦ G (by classical exact Function.update z r t)) atTop atTop) ∧
      (∀ (L : List R), L.Nodup → L ≠ [] → ∀ z ∈ mevPosOrthant R,
        0 ≤ (-1 : ℝ) ^ (L.length - 1) * mevIteratedDeriv G L z) := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, fun z hz ↦ h4 hz,
    fun hne z hz ↦ @h5 hne z hz, fun a ha z hz ↦ h6 ha hz, fun r z hz ↦ h7 r hz,
    fun L hnd hne z hz ↦ h8 hnd hne hz⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
    ⟨h1, h2, h3, fun z hz ↦ h4 z hz, fun [hne : Nonempty R] {z} hz ↦ h5 hne z hz,
      fun {a} ha z hz ↦ h6 a ha z hz, fun r z hz ↦ h7 r z hz,
      fun {L} hnd hne z hz ↦ h8 L hnd hne z hz⟩⟩

/-- Simp and grind characterization of `IsMevGenerator`. -/
@[simp, grind =]
theorem isMevGenerator_iff {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ} :
    IsMevGenerator μ G ↔
      0 < μ ∧ ContinuousOn G (mevNonnegOrthant R) ∧
      ContDiffOn ℝ (max 1 (Fintype.card R)) G (mevPosOrthant R) ∧
      (∀ z ∈ mevNonnegOrthant R, 0 ≤ G z) ∧
      (Nonempty R → ∀ z ∈ mevPosOrthant R, 0 < G z) ∧
      (∀ a > 0, ∀ z ∈ mevNonnegOrthant R, G (a • z) = a ^ μ * G z) ∧
      (∀ (r : R) (z : R → ℝ), z ∈ mevPosOrthant R →
        Tendsto (fun t ↦ G (by classical exact Function.update z r t)) atTop atTop) ∧
      (∀ (L : List R), L.Nodup → L ≠ [] → ∀ z ∈ mevPosOrthant R,
        0 ≤ (-1 : ℝ) ^ (L.length - 1) * mevIteratedDeriv G L z) :=
  isMevGenerator_def μ G

/-- Strict positivity of `G z` at `z ∈ mevPosOrthant R` witnessed by any coordinate `r : R`. -/
theorem IsMevGenerator.pos_of_mem_mevPosOrthant {R : Type*} [Fintype R] {μ : ℝ}
    {G : (R → ℝ) → ℝ} (hG : IsMevGenerator μ G) (r : R) {z : R → ℝ}
    (hz : z ∈ mevPosOrthant R) : 0 < G z :=
  let _ : Nonempty R := ⟨r⟩
  hG.pos_of_posOrthant hz

/-- Positive `μ`-homogeneity forces `G 0 = 0` for every MEV generating function. -/
theorem IsMevGenerator.zero_at_zero {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ}
    (hG : IsMevGenerator μ G) : G 0 = 0 := by
  have h2 : G ((2 : ℝ) • (0 : R → ℝ)) = (2 : ℝ) ^ μ * G 0 :=
    hG.homog two_pos (zero_mem_mevNonnegOrthant R)
  rw [smul_zero] at h2
  have hgt : (1 : ℝ) < (2 : ℝ) ^ μ := Real.one_lt_rpow (by norm_num) hG.mu_pos
  exact (mul_eq_zero.mp (show ((2 : ℝ) ^ μ - 1) * G 0 = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hgt.ne')

/-- First-order partial derivatives of an MEV generating function are nonnegative on the positive
orthant, corresponding to singleton lists in the alternating-signs condition. -/
theorem IsMevGenerator.mevPartialDeriv_nonneg {R : Type*} [Fintype R] {μ : ℝ}
    {G : (R → ℝ) → ℝ} (hG : IsMevGenerator μ G) (r : R) {z : R → ℝ}
    (hz : z ∈ mevPosOrthant R) : 0 ≤ mevPartialDeriv G r z := by
  simpa using hG.alternating_signs (List.nodup_singleton r) (List.cons_ne_nil r []) hz

/-- Every MEV generating function is Fréchet differentiable on the positive orthant. -/
theorem IsMevGenerator.differentiableAt {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ}
    (hG : IsMevGenerator μ G) {z : R → ℝ} (hz : z ∈ mevPosOrthant R) :
    DifferentiableAt ℝ G z :=
  (hG.contDiffOn_posOrthant.contDiffAt
    ((isOpen_mevPosOrthant R).mem_nhds hz)).differentiableAt (by simp)

/-- Along coordinate `r` from `z ∈ mevPosOrthant R`, `t ↦ G (Function.update z r t)` has
derivative `mevPartialDeriv G r z` at `z r`. -/
theorem IsMevGenerator.hasDerivAt_update {R : Type*} [Fintype R] [DecidableEq R] {μ : ℝ}
    {G : (R → ℝ) → ℝ} (hG : IsMevGenerator μ G) (r : R) {z : R → ℝ}
    (hz : z ∈ mevPosOrthant R) :
    HasDerivAt (fun t ↦ G (Function.update z r t)) (mevPartialDeriv G r z) (z r) := by
  have hdiff := hG.differentiableAt hz
  have hf : HasFDerivAt G (fderiv ℝ G z) (Function.update z r (z r)) := by
    simpa [Function.update_eq_self r z] using hdiff.hasFDerivAt
  have heq : mevPartialDeriv G r z = fderiv ℝ G z (Pi.single r 1) := by
    rw [mevPartialDeriv_eq_fderiv r hdiff]
    refine congr_arg (fderiv ℝ G z) ?_
    ext p
    by_cases hp : p = r <;> simp [hp]
  have hcomp := hf.comp_hasDerivAt (z r) (_root_.hasDerivAt_update z r (z r))
  exact heq.symm ▸ hcomp

/-- Every coordinate partial derivative `mevPartialDeriv G r` of an MEV generating function is
continuous on the positive orthant. -/
theorem IsMevGenerator.continuousOn_mevPartialDeriv {R : Type*} [Fintype R] {μ : ℝ}
    {G : (R → ℝ) → ℝ} (hG : IsMevGenerator μ G) (r : R) :
    ContinuousOn (mevPartialDeriv G r) (mevPosOrthant R) := by
  classical
  have hfderiv := hG.contDiffOn_posOrthant.continuousOn_fderiv_of_isOpen (isOpen_mevPosOrthant R)
    (le_max_left _ _)
  let ev : ((R → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))
  refine (ev.continuous.comp_continuousOn hfderiv).congr fun z hz ↦ ?_
  rw [mevPartialDeriv_eq_fderiv r (hG.differentiableAt hz)]
  rfl

/-! ### Euler's Homogeneous Function Theorem and MEV Choice Probabilities -/

/-- Coordinate partial derivatives of a `μ`-homogeneous MEV generating function are positively
`(μ - 1)`-homogeneous on the positive orthant. -/
theorem mevPartialDeriv_smul {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ}
    (hG : IsMevGenerator μ G) {a : ℝ} (ha : 0 < a) {y : R → ℝ}
    (hy : y ∈ mevPosOrthant R) (r : R) :
    mevPartialDeriv G r (a • y) = a ^ (μ - 1) * mevPartialDeriv G r y := by
  classical
  have hev : (fun t : ℝ ↦ G (Function.update (a • y) r t)) =ᶠ[𝓝 (a * y r)]
      fun t : ℝ ↦ a ^ μ * G (Function.update y r (t * a⁻¹)) := by
    filter_upwards [Ioi_mem_nhds (mul_pos ha (hy r))] with t ht
    have hmem : Function.update y r (t * a⁻¹) ∈ mevNonnegOrthant R := fun p ↦ by
      by_cases hpr : p = r
      · subst hpr; simpa using (mul_pos ht (inv_pos.mpr ha)).le
      · simpa [hpr] using (hy p).le
    have hupd : Function.update (a • y) r t = a • Function.update y r (t * a⁻¹) := by
      ext p
      by_cases hpr : p = r
      · subst hpr
        simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
        field_simp [ha.ne']
      · simp [hpr]
    rw [hupd, hG.homog ha hmem]
  have hinner : HasDerivAt (fun t : ℝ ↦ t * a⁻¹) a⁻¹ (a * y r) := by
    simpa using (hasDerivAt_id (a * y r)).mul_const a⁻¹
  have hpt : a * y r * a⁻¹ = y r := by field_simp [ha.ne']
  have hbase : HasDerivAt (fun u : ℝ ↦ G (Function.update y r u)) (mevPartialDeriv G r y)
      (a * y r * a⁻¹) := hpt.symm ▸ hG.hasDerivAt_update r hy
  have hderiv : HasDerivAt (fun t : ℝ ↦ G (Function.update (a • y) r t))
      (a ^ μ * (mevPartialDeriv G r y * a⁻¹)) ((a • y) r) := by
    simpa using ((hbase.comp (a * y r) hinner).const_mul (a ^ μ)).congr_of_eventuallyEq hev
  rw [mevPartialDeriv_of_hasDerivAt hderiv, Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv]
  ring

/-- **Euler's homogeneous function theorem** for MEV generating functions: for every `y` in the
strictly positive orthant, $\sum_{p \in R} y_p \, G_p(y) = \mu \, G(y)$. -/
theorem sum_mul_mevPartialDeriv_eq {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ}
    (hG : IsMevGenerator μ G) {y : R → ℝ} (hy : y ∈ mevPosOrthant R) :
    ∑ p : R, y p * mevPartialDeriv G p y = μ * G y := by
  classical
  have hdiff : DifferentiableAt ℝ G y := hG.differentiableAt hy
  have hlhs : HasDerivAt (fun t : ℝ ↦ G (t • y)) (fderiv ℝ G y y) 1 :=
    (show HasFDerivAt G (fderiv ℝ G y) ((1 : ℝ) • y) by simpa using hdiff.hasFDerivAt)
      |>.comp_hasDerivAt 1 (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const y)
  have hev : (fun t : ℝ ↦ G (t • y)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t ^ μ * G y := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact hG.homog ht (mem_mevNonnegOrthant_of_mem_mevPosOrthant hy)
  have hrhs : HasDerivAt (fun t : ℝ ↦ t ^ μ * G y) (μ * G y) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := μ) (Or.inl one_ne_zero)).mul_const (G y)
  have heq : fderiv ℝ G y y = μ * G y := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  have hbasis : y = ∑ p : R, y p • Pi.single p (1 : ℝ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ∑ p : R, y p * mevPartialDeriv G p y
        = ∑ p : R, y p * fderiv ℝ G y (Pi.single p 1) :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [mevPartialDeriv_eq_fderiv p hdiff]
    _ = fderiv ℝ G y (∑ p : R, y p • Pi.single p (1 : ℝ)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by simp
    _ = μ * G y := by rw [← hbasis, heq]

/-- Closed-form Multivariate Extreme Value (MEV) choice probability
$P_r(G; y) = \frac{y_r G_r(y)}{\mu G(y)}$. -/
@[expose]
def mevChoiceProb {R : Type*} (μ : ℝ) (G : (R → ℝ) → ℝ) (y : R → ℝ) (r : R) : ℝ :=
  y r * mevPartialDeriv G r y / (μ * G y)

/-- Definitional unfolding of `mevChoiceProb` as a function of the coordinate `r`. -/
theorem mevChoiceProb_def {R : Type*} (μ : ℝ) (G : (R → ℝ) → ℝ) (y : R → ℝ) :
    mevChoiceProb μ G y = fun r ↦ y r * mevPartialDeriv G r y / (μ * G y) := by
  rfl

/-- Pointwise evaluation of `mevChoiceProb`. -/
@[simp, grind =]
theorem mevChoiceProb_apply {R : Type*} (μ : ℝ) (G : (R → ℝ) → ℝ) (y : R → ℝ) (r : R) :
    mevChoiceProb μ G y r = y r * mevPartialDeriv G r y / (μ * G y) := by
  rfl

/-- Euler ratio representation of MEV choice probabilities:
$P_r(G; y) = \frac{y_r G_r(y)}{\sum_{p \in R} y_p G_p(y)}$. -/
theorem mevChoiceProb_eq_sum_div {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ}
    (hG : IsMevGenerator μ G) {y : R → ℝ} (hy : y ∈ mevPosOrthant R) (r : R) :
    mevChoiceProb μ G y r = y r * mevPartialDeriv G r y / ∑ p : R, y p * mevPartialDeriv G p y := by
  rw [mevChoiceProb_apply, sum_mul_mevPartialDeriv_eq hG hy]

/-- MEV choice probabilities are nonnegative on the positive orthant. -/
theorem mevChoiceProb_nonneg {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ}
    (hG : IsMevGenerator μ G) {y : R → ℝ} (hy : y ∈ mevPosOrthant R) (r : R) :
    0 ≤ mevChoiceProb μ G y r :=
  div_nonneg (mul_nonneg (hy r).le (hG.mevPartialDeriv_nonneg r hy))
    (mul_pos hG.mu_pos (hG.pos_of_mem_mevPosOrthant r hy)).le

/-- MEV choice probabilities are at most `1` on the positive orthant. -/
theorem mevChoiceProb_le_one {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ}
    (hG : IsMevGenerator μ G) {y : R → ℝ} (hy : y ∈ mevPosOrthant R) (r : R) :
    mevChoiceProb μ G y r ≤ 1 := by
  rw [mevChoiceProb_apply, div_le_one (mul_pos hG.mu_pos (hG.pos_of_mem_mevPosOrthant r hy)),
    ← sum_mul_mevPartialDeriv_eq hG hy]
  exact Finset.single_le_sum (fun p _ ↦ mul_nonneg (hy p).le (hG.mevPartialDeriv_nonneg p hy))
    (Finset.mem_univ r)

/-- Over a nonempty finite choice set, MEV choice probabilities sum to `1`. -/
theorem sum_mevChoiceProb_eq_one {R : Type*} [Fintype R] [Nonempty R] {μ : ℝ}
    {G : (R → ℝ) → ℝ} (hG : IsMevGenerator μ G) {y : R → ℝ} (hy : y ∈ mevPosOrthant R) :
    ∑ r : R, mevChoiceProb μ G y r = 1 := by
  simp only [mevChoiceProb_apply, div_eq_mul_inv, ← Finset.sum_mul,
    sum_mul_mevPartialDeriv_eq hG hy,
    mul_inv_cancel₀ (mul_pos hG.mu_pos (hG.pos_of_posOrthant hy)).ne']

/-- Positive-scaling invariance of MEV choice probabilities: scaling the generating vector `y` by
`a > 0` leaves all choice probabilities unchanged. -/
theorem mevChoiceProb_smul {R : Type*} [Fintype R] {μ : ℝ} {G : (R → ℝ) → ℝ}
    (hG : IsMevGenerator μ G) {a : ℝ} (ha : 0 < a) {y : R → ℝ}
    (hy : y ∈ mevPosOrthant R) (r : R) :
    mevChoiceProb μ G (a • y) r = mevChoiceProb μ G y r := by
  have ha1 : a * a ^ (μ - 1) = a ^ μ := by
    rw [Real.rpow_sub ha, Real.rpow_one, mul_div_cancel₀ _ ha.ne']
  rw [mevChoiceProb_apply, Pi.smul_apply, smul_eq_mul, mevPartialDeriv_smul hG ha hy r,
    hG.homog ha (mem_mevNonnegOrthant_of_mem_mevPosOrthant hy)]
  calc
    a * y r * (a ^ (μ - 1) * mevPartialDeriv G r y) / (μ * (a ^ μ * G y))
        = (a ^ μ * (y r * mevPartialDeriv G r y)) / (a ^ μ * (μ * G y)) := by rw [← ha1]; ring
    _ = mevChoiceProb μ G y r := by
          rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos ha μ).ne', mevChoiceProb_apply]

/-- Continuity of `y ↦ mevChoiceProb μ G y r` on the positive orthant. -/
theorem IsMevGenerator.continuousOn_mevChoiceProb {R : Type*} [Fintype R] {μ : ℝ}
    {G : (R → ℝ) → ℝ} (hG : IsMevGenerator μ G) (r : R) :
    ContinuousOn (fun y ↦ mevChoiceProb μ G y r) (mevPosOrthant R) :=
  ((continuous_apply r).continuousOn.mul (hG.continuousOn_mevPartialDeriv r)).div
    (continuousOn_const.mul
      (hG.continuousOn_nonnegOrthant.mono fun _ hz ↦
        mem_mevNonnegOrthant_of_mem_mevPosOrthant hz))
    fun _ hy ↦ (mul_pos hG.mu_pos (hG.pos_of_mem_mevPosOrthant r hy)).ne'

end ProbabilityTheory

end

end
