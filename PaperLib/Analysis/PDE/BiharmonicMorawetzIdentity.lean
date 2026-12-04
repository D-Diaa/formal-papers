module

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Biharmonic Virial Functional, Skew-Symmetry, and Morawetz Identities

This module defines the smooth localized virial functional and skew-symmetric Morawetz action
operator on `EuclideanSpace ℝ (Fin N)`, establishes reusable coordinate partial-derivative,
Laplacian, and compact-support integration-by-parts identities on
`PaperLib.Analysis.PDE.partialDeriv` and `Δ`, proves skew-symmetry and the virial-to-Morawetz
representation, and proves the inhomogeneous nonlinearity Morawetz identity.

## Main declarations

- `BiharmonicSchrodinger.smoothVirial`, `BiharmonicSchrodinger.smoothVirial_def`,
  `BiharmonicSchrodinger.smoothVirial_apply`: smooth localized Morawetz virial functional.
- `BiharmonicSchrodinger.morawetzAction`, `BiharmonicSchrodinger.morawetzAction_def`,
  `BiharmonicSchrodinger.morawetzAction_apply`: differential Morawetz action
  $D_\phi u = 2 \nabla \phi \cdot \nabla u + (\Delta \phi) u$.
- `BiharmonicSchrodinger.hasCompactSupport_partialDeriv`,
  `BiharmonicSchrodinger.hasCompactSupport_partialDeriv_of_gradient`,
  `BiharmonicSchrodinger.hasCompactSupport_laplacian_of_gradient`,
  `BiharmonicSchrodinger.hasCompactSupport_morawetzAction`: compact-support propagation for
  coordinate derivatives, Laplacians, and $D_\phi u$.
- `BiharmonicSchrodinger.partialDeriv_complex_mul`, `BiharmonicSchrodinger.partialDeriv_conj`,
  `BiharmonicSchrodinger.partialDeriv_ofReal`, `BiharmonicSchrodinger.partialDeriv_ofReal_mul`,
  `BiharmonicSchrodinger.partialDeriv_norm_sq_complex`,
  `BiharmonicSchrodinger.partialDeriv_three_comm`,
  `BiharmonicSchrodinger.partialDeriv_three_comm_right`,
  `BiharmonicSchrodinger.laplacian_conj`, `BiharmonicSchrodinger.laplacian_ofReal`,
  `BiharmonicSchrodinger.laplacian_complex_mul`, `BiharmonicSchrodinger.laplacian_ofReal_mul`,
  `BiharmonicSchrodinger.integral_partialDeriv_eq_zero`,
  `BiharmonicSchrodinger.integral_partialDeriv_mul_eq_neg_of_hasCompactSupport`,
  `BiharmonicSchrodinger.integral_conj_laplacian_mul_hasCompactSupport`: coordinate calculus
  and compact-support integration by parts.
- `BiharmonicSchrodinger.integral_conj_mul_morawetzAction_add`,
  `BiharmonicSchrodinger.re_integral_conj_mul_morawetzAction_eq_zero`: skew-symmetry of $D_\phi$.
- `BiharmonicSchrodinger.smoothVirial_eq_neg_re_morawetzAction`: virial-to-Morawetz identity.
- `BiharmonicSchrodinger.inhomogeneous_morawetz_re_eq`: inhomogeneous nonlinearity Morawetz
  identity.
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter Function InnerProductSpace MeasureTheory Metric PaperLib.Analysis.PDE Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### Smooth Virial Functional and Morawetz Action Operator -/

/-- Smooth localized virial functional
$-2\,\mathrm{Im} \int_{\mathbb{R}^N} (\nabla\phi(x) \cdot \nabla u(x))\,\overline{u(x)}\,dx$. -/
def smoothVirial (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) : ℝ :=
  -2 * (∫ x, (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
    fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x)).im

/-- Definitional expansion of `BiharmonicSchrodinger.smoothVirial`. -/
theorem smoothVirial_def (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    smoothVirial N φ u = -2 * (∫ x, (∑ j : Fin N,
      Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
      fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x)).im := by
  rw [smoothVirial]

/-- Pointwise evaluation formula for `BiharmonicSchrodinger.smoothVirial`. -/
@[simp]
theorem smoothVirial_apply (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    smoothVirial N φ u = -2 * (∫ x, (∑ j : Fin N,
      Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
      fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x)).im := by
  rw [smoothVirial_def]

/-- Differential Morawetz action operator
$D_\phi u(x) = 2 \nabla\phi(x) \cdot \nabla u(x) + (\Delta\phi(x)) u(x)$. -/
def morawetzAction (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  2 * (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
    fderiv ℝ u x (EuclideanSpace.single j 1)) + Complex.ofReal (Δ φ x) * u x

/-- Definitional expansion of `BiharmonicSchrodinger.morawetzAction`. -/
theorem morawetzAction_def (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    morawetzAction N φ u = fun x ↦
      2 * (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        fderiv ℝ u x (EuclideanSpace.single j 1)) + Complex.ofReal (Δ φ x) * u x := by
  funext x
  rw [morawetzAction]

/-- Pointwise evaluation formula for `BiharmonicSchrodinger.morawetzAction`. -/
@[simp, grind =]
theorem morawetzAction_apply (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) (x : EuclideanSpace ℝ (Fin N)) :
    morawetzAction N φ u x =
      2 * (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        fderiv ℝ u x (EuclideanSpace.single j 1)) + Complex.ofReal (Δ φ x) * u x := by
  rw [morawetzAction_def]

private lemma tsupport_fderiv_subset_tsupport_gradient {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    tsupport (fderiv ℝ φ) ⊆ tsupport (∇ φ) := by
  refine closure_minimal (fun y hy ↦ subset_tsupport _ ?_) (isClosed_tsupport _)
  simpa only [Function.mem_support, ne_eq, TauCeti.gradient_eq_zero_iff] using hy

private lemma hasCompactSupport_fderiv_of_gradient {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hsupp : HasCompactSupport (∇ φ)) :
    HasCompactSupport (fderiv ℝ φ) :=
  .of_support_subset_isCompact hsupp (fun _ hy ↦
    tsupport_fderiv_subset_tsupport_gradient φ (subset_tsupport _ hy))

private lemma tsupport_partialDeriv_subset {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j : Fin N) (f : EuclideanSpace ℝ (Fin N) → F) :
    tsupport (partialDeriv j f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hnx
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnx
  exact hx (by rw [partialDeriv_apply, hev.fderiv_eq]; simp)

private lemma continuous_finset_sum {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert i s, f k x) =
        fun x ↦ f i x + ∑ k ∈ s, f k x := by
      funext x; exact Finset.sum_insert his
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasCompactSupport_finset_sum {ι α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : α ↦ ∑ i ∈ (∅ : Finset ι), f i x) = (0 : α → M) := by
      funext x; simp
    rw [h0]
    exact HasCompactSupport.zero
  | @insert i s his ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert i s, f k x) =
        fun x ↦ f i x + ∑ k ∈ s, f k x := by
      funext x; exact Finset.sum_insert his
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasCompactSupport_ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ Complex.ofReal (f x)) :=
  hf.comp_left Complex.ofReal_zero

private lemma hasCompactSupport_conj {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ starRingEnd ℂ (f x)) :=
  hf.comp_left (map_zero _)

/-! ### Coordinate Calculus and Compact-Support Integration by Parts -/

/-- Coordinate partial derivatives preserve compact support. -/
theorem hasCompactSupport_partialDeriv {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j : Fin N) {f : EuclideanSpace ℝ (Fin N) → F}
    (hf : HasCompactSupport f) : HasCompactSupport (partialDeriv j f) :=
  hf.mono' (fun _ hx ↦ tsupport_partialDeriv_subset j f (subset_tsupport _ hx))

/-- If `∇ φ` has compact support, then every coordinate partial derivative `partialDeriv j φ`
has compact support. -/
theorem hasCompactSupport_partialDeriv_of_gradient {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hsupp : HasCompactSupport (∇ φ)) (j : Fin N) :
    HasCompactSupport (partialDeriv j φ) :=
  (hasCompactSupport_fderiv_of_gradient hsupp).comp_left
    (g := fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) (by simp)

/-- If `∇ φ` has compact support, then `Δ φ` has compact support. -/
theorem hasCompactSupport_laplacian_of_gradient {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hsupp : HasCompactSupport (∇ φ)) :
    HasCompactSupport (Δ φ) := by
  refine .of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnx
  have hev : fderiv ℝ φ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
      hnx (tsupport_fderiv_subset_tsupport_gradient φ hm)
  apply hx
  rw [TauCeti.laplacian_eq_traceL, hev.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]

/-- If `∇ φ` has compact support, then `morawetzAction N φ u` has compact support for any `u`. -/
theorem hasCompactSupport_morawetzAction {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hsupp : HasCompactSupport (∇ φ))
    (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    HasCompactSupport (morawetzAction N φ u) := by
  refine .of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnx
  have hgrad : ∇ φ x = 0 := image_eq_zero_of_notMem_tsupport hnx
  have hf : fderiv ℝ φ x = 0 := TauCeti.gradient_eq_zero_iff.1 hgrad
  have hΔ : Δ φ x = 0 := by
    have hev : fderiv ℝ φ =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
        hnx (tsupport_fderiv_subset_tsupport_gradient φ hm)
    rw [TauCeti.laplacian_eq_traceL, hev.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]
  apply hx
  simp [morawetzAction_apply, hf, hΔ]

/-- Product rule for coordinate partial derivatives of complex-valued functions. -/
theorem partialDeriv_complex_mul {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℂ}
    {x : EuclideanSpace ℝ (Fin N)} (j : Fin N)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv j (fun y ↦ f y * g y) x =
      partialDeriv j f x * g x + f x * partialDeriv j g x := by
  have hd := fderiv_fun_mul hf hg
  rw [partialDeriv_apply, hd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← partialDeriv_apply, ← partialDeriv_apply]
  ring

/-- Coordinate partial derivatives commute with complex conjugation. -/
theorem partialDeriv_conj {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {x : EuclideanSpace ℝ (Fin N)} (j : Fin N) (hf : DifferentiableAt ℝ f x) :
    partialDeriv j (fun y ↦ starRingEnd ℂ (f y)) x =
      starRingEnd ℂ (partialDeriv j f x) :=
  partialDeriv_comp_clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) j hf

/-- Coordinate partial derivatives commute with coercion `ℝ → ℂ`. -/
theorem partialDeriv_ofReal {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (j : Fin N) (hf : DifferentiableAt ℝ f x) :
    partialDeriv j (fun y ↦ Complex.ofReal (f y)) x =
      Complex.ofReal (partialDeriv j f x) :=
  partialDeriv_comp_clm Complex.ofRealCLM j hf

/-- Product rule for coordinate partial derivatives of a real function times a complex
function. -/
theorem partialDeriv_ofReal_mul {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} {x : EuclideanSpace ℝ (Fin N)} (j : Fin N)
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    partialDeriv j (fun y ↦ Complex.ofReal (φ y) * u y) x =
      Complex.ofReal (partialDeriv j φ x) * u x +
        Complex.ofReal (φ x) * partialDeriv j u x := by
  have hφc : DifferentiableAt ℝ (fun y ↦ Complex.ofReal (φ y)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hφ
  rw [partialDeriv_complex_mul j hφc hu, partialDeriv_ofReal j hφ]

/-- Coordinate partial derivative of `‖u ·‖ ^ 2` for complex-valued `u`. -/
theorem partialDeriv_norm_sq_complex {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    {x : EuclideanSpace ℝ (Fin N)} (j : Fin N) (hu : DifferentiableAt ℝ u x) :
    partialDeriv j (fun y ↦ ‖u y‖ ^ 2) x =
      2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re := by
  rw [partialDeriv_apply, (hu.hasFDerivAt.norm_sq).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Complex.inner, mul_comm, ← partialDeriv_apply]

/-- Symmetry of the outer two derivatives in a third-order partial derivative of a `C³` map. -/
theorem partialDeriv_three_comm {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin N) → F} (hf : ContDiff ℝ 3 f)
    (a b c : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    partialDeriv a (partialDeriv b (partialDeriv c f)) x =
      partialDeriv b (partialDeriv a (partialDeriv c f)) x :=
  partialDeriv_comm ((ContDiff.partialDeriv hf (m := 2) (by norm_num) c).contDiffAt) a b

/-- Symmetry of the inner two derivatives in a third-order partial derivative of a `C³` map. -/
theorem partialDeriv_three_comm_right {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin N) → F} (hf : ContDiff ℝ 3 f)
    (a b c : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    partialDeriv a (partialDeriv b (partialDeriv c f)) x =
      partialDeriv a (partialDeriv c (partialDeriv b f)) x :=
  partialDeriv_congr_nhds a (Filter.Eventually.of_forall fun _ ↦
    partialDeriv_comm (hf.contDiffAt.of_le (by norm_num)) b c)

/-- The Laplacian commutes with complex conjugation at `C²` points. -/
theorem laplacian_conj {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (Δ f x) :=
  hf.laplacian_CLM_comp_left (l := (Complex.conjCLE : ℂ →L[ℝ] ℂ))

/-- The Laplacian commutes with coercion `ℝ → ℂ` at `C²` points. -/
theorem laplacian_ofReal {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hφ : ContDiffAt ℝ 2 φ x) :
    Δ (fun y ↦ Complex.ofReal (φ y)) x = Complex.ofReal (Δ φ x) :=
  hφ.laplacian_CLM_comp_left (l := Complex.ofRealCLM)

/-- Leibniz product rule for the Laplacian of a product of `C²` complex-valued functions. -/
theorem laplacian_complex_mul {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℂ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x =
      f x * Δ g x + 2 * ∑ j : Fin N, partialDeriv j f x * partialDeriv j g x + Δ f x * g x := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact ⟨hfy.differentiableAt (by norm_num), hgy.differentiableAt (by norm_num)⟩
  have h1 : ∀ j : Fin N, partialDeriv j (fun y ↦ f y * g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv j f y * g y + f y * partialDeriv j g y := fun j ↦ by
    filter_upwards [hev] with y ⟨hfy, hgy⟩
    exact partialDeriv_complex_mul j hfy hgy
  have hfx := hf.differentiableAt (by norm_num)
  have hgx := hg.differentiableAt (by norm_num)
  have hfj : ∀ j : Fin N, DifferentiableAt ℝ (partialDeriv j f) x := fun j ↦
    (ContDiffAt.partialDeriv hf (m := 1) (by norm_num) j).differentiableAt (by norm_num)
  have hgj : ∀ j : Fin N, DifferentiableAt ℝ (partialDeriv j g) x := fun j ↦
    (ContDiffAt.partialDeriv hg (m := 1) (by norm_num) j).differentiableAt (by norm_num)
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hf.mul hg),
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hg]
  have hterm : ∀ j : Fin N,
      partialDeriv j (partialDeriv j fun y ↦ f y * g y) x =
        partialDeriv j (partialDeriv j f) x * g x +
          2 * (partialDeriv j f x * partialDeriv j g x) +
          f x * partialDeriv j (partialDeriv j g) x := fun j ↦ by
    rw [partialDeriv_congr_nhds j (h1 j),
      partialDeriv_add j ((hfj j).fun_mul hgx) (hfx.fun_mul (hgj j)),
      partialDeriv_complex_mul j (hfj j) hgx,
      partialDeriv_complex_mul j hfx (hgj j)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  ring

/-- Leibniz product rule for the Laplacian of a real function times a complex function. -/
theorem laplacian_ofReal_mul {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hφ : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x) :
    Δ (fun y ↦ Complex.ofReal (φ y) * u y) x =
      Complex.ofReal (φ x) * Δ u x +
        2 * ∑ j : Fin N, Complex.ofReal (partialDeriv j φ x) * partialDeriv j u x +
        Complex.ofReal (Δ φ x) * u x := by
  have hφc : ContDiffAt ℝ 2 (fun y ↦ Complex.ofReal (φ y)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hφ
  have hsum : (∑ j : Fin N, partialDeriv j (fun y ↦ Complex.ofReal (φ y)) x * partialDeriv j u x) =
      ∑ j : Fin N, Complex.ofReal (partialDeriv j φ x) * partialDeriv j u x :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [partialDeriv_ofReal j (hφ.differentiableAt (by norm_num))]
  rw [laplacian_complex_mul hφc hu, laplacian_ofReal hφ, hsum]

/-- Divergence theorem along a single coordinate: the Lebesgue integral of a coordinate
partial derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_partialDeriv_eq_zero {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j : Fin N) {f : EuclideanSpace ℝ (Fin N) → F}
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    ∫ x : EuclideanSpace ℝ (Fin N), partialDeriv j f x = 0 := by
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
  have hdf_cont : Continuous (partialDeriv j f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdf_cs : HasCompactSupport (partialDeriv j f) :=
    hasCompactSupport_partialDeriv j hcs
  obtain ⟨M, hM⟩ := hdf_cs.exists_bound_of_continuous hdf_cont
  obtain ⟨R, _, hR⟩ := hdf_cs.isCompact.isBounded.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin N))
  let bound : EuclideanSpace ℝ (Fin N) → ℝ :=
    (closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 2)).indicator fun _ ↦ max 0 M
  have hb_int : Integrable bound volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (y : EuclideanSpace ℝ (Fin N)) ↦ f (y + t • e))
    (F' := fun (t : ℝ) (y : EuclideanSpace ℝ (Fin N)) ↦ partialDeriv j f (y + t • e))
    (x₀ := (0 : ℝ)) (s := ball (0 : ℝ) 1) (bound := bound) (ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t ↦
      (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hcs)
    (by simpa using hdf_cont.aestronglyMeasurable)
    (Eventually.of_forall fun y t ht ↦ by
      by_cases hy : y + t • e ∈ tsupport (partialDeriv j f)
      · have hlt : ‖y + t • e‖ < R := by simpa [mem_ball, dist_zero_right] using hR hy
        have ht1 : |t| < 1 := by simpa [mem_ball] using ht
        have hmem : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 2) := by
          rw [mem_closedBall, dist_zero_right]
          have htri : ‖y‖ ≤ ‖y + t • e‖ + ‖t • e‖ := by
            simpa using norm_sub_le (y + t • e) (t • e)
          rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one] at htri
          linarith
        simpa [bound, indicator_of_mem hmem] using (hM (y + t • e)).trans (le_max_right 0 M)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ le_max_left 0 M) y)
    hb_int (Eventually.of_forall fun y t _ ↦ by
      have hg : HasDerivAt (fun s : ℝ ↦ y + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add y
      have hd : HasDerivAt (fun s : ℝ ↦ f (y + s • e))
          (fderiv ℝ f (y + t • e) e) t :=
        (hf.differentiable one_ne_zero (y + t • e)).hasFDerivAt.comp_hasDerivAt t hg
      simpa only [partialDeriv_apply, e] using hd)).2
  rw [show (fun t : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin N), f (y + t • e)) =
      fun _ ↦ ∫ y : EuclideanSpace ℝ (Fin N), f y from
    funext fun t ↦ integral_add_right_eq_self f (t • e)] at hparam
  simpa using hparam.unique (hasDerivAt_const (0 : ℝ) (∫ y : EuclideanSpace ℝ (Fin N), f y))

/-- Coordinate integration by parts for a product of `C¹` complex functions when the product
has compact support. -/
theorem integral_partialDeriv_mul_eq_neg_of_hasCompactSupport {N : ℕ}
    (j : Fin N) {f g : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport (fun x ↦ f x * g x)) :
    ∫ x : EuclideanSpace ℝ (Fin N), partialDeriv j f x * g x =
      -∫ x : EuclideanSpace ℝ (Fin N), f x * partialDeriv j g x := by
  have h0 : ∫ x, partialDeriv j (fun y ↦ f y * g y) x = 0 :=
    integral_partialDeriv_eq_zero j (hf.mul hg) hcs
  have hpt : (fun x ↦ partialDeriv j (fun y ↦ f y * g y) x) =
      fun x ↦ partialDeriv j f x * g x + f x * partialDeriv j g x :=
    funext fun x ↦ partialDeriv_complex_mul j (hf.differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x)
  have hint1 : Integrable (fun x ↦ partialDeriv j f x * g x) volume := by
    have hcont : Continuous (fun x ↦ partialDeriv j f x * g x) :=
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous
    refine hcont.integrable_of_hasCompactSupport (hcs.mono' fun x hx ↦ ?_)
    by_contra hnx
    have hfg : (fun y ↦ f y * g y) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnx
    by_cases hgx : g x = 0
    · exact hx (by simp [hgx])
    · have hf0 : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [hfg, hg.continuous.continuousAt.eventually_ne hgx] with y hy hgy
        exact mul_eq_zero.mp hy |>.resolve_right hgy
      exact hx (by dsimp only; rw [partialDeriv_apply, hf0.fderiv_eq]; simp)
  have hint2 : Integrable (fun x ↦ f x * partialDeriv j g x) volume := by
    have hcont : Continuous (fun x ↦ f x * partialDeriv j g x) :=
      hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    refine hcont.integrable_of_hasCompactSupport (hcs.mono' fun x hx ↦ ?_)
    by_contra hnx
    have hfg : (fun y ↦ f y * g y) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnx
    by_cases hfx : f x = 0
    · exact hx (by simp [hfx])
    · have hg0 : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hfg, hf.continuous.continuousAt.eventually_ne hfx] with y hy hfy
        exact mul_eq_zero.mp hy |>.resolve_left hfy
      exact hx (by dsimp only; rw [partialDeriv_apply, hg0.fderiv_eq]; simp)
  rw [hpt, integral_add hint1 hint2] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Self-adjointness of the Laplacian against a compactly supported `C²` test function:
$\int \overline{\Delta v}\, w = \int \overline{v}\, \Delta w$. -/
theorem integral_conj_laplacian_mul_hasCompactSupport {N : ℕ}
    {v w : EuclideanSpace ℝ (Fin N) → ℂ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hwc : HasCompactSupport w) :
    ∫ x, starRingEnd ℂ (Δ v x) * w x = ∫ x, starRingEnd ℂ (v x) * Δ w x := by
  have hv_conj : ContDiff ℝ 2 (fun y ↦ starRingEnd ℂ (v y)) := Complex.conjCLE.contDiff.comp hv
  have h1 : ∀ j : Fin N,
      ∫ x, partialDeriv j (partialDeriv j (fun y ↦ starRingEnd ℂ (v y))) x * w x =
        -∫ x, partialDeriv j (fun y ↦ starRingEnd ℂ (v y)) x * partialDeriv j w x := fun j ↦
    integral_partialDeriv_mul_eq_neg_of_hasCompactSupport j
      (ContDiff.partialDeriv hv_conj (m := 1) (by norm_num) j) (hw.of_le (by norm_num))
      hwc.mul_left
  have h2 : ∀ j : Fin N,
      ∫ x, partialDeriv j (fun y ↦ starRingEnd ℂ (v y)) x * partialDeriv j w x =
        -∫ x, starRingEnd ℂ (v x) * partialDeriv j (partialDeriv j w) x := fun j ↦
    integral_partialDeriv_mul_eq_neg_of_hasCompactSupport j
      (hv_conj.of_le (by norm_num)) (ContDiff.partialDeriv hw (m := 1) (by norm_num) j)
      (hasCompactSupport_partialDeriv j hwc).mul_left
  have hint_lhs : ∀ j : Fin N,
      Integrable (fun x ↦ partialDeriv j (partialDeriv j (fun y ↦ starRingEnd ℂ (v y))) x * w x)
        volume := fun j ↦
    ((ContDiff.partialDeriv (ContDiff.partialDeriv hv_conj (m := 1) (by norm_num) j) (m := 0)
      (by norm_num) j).continuous.mul hw.continuous).integrable_of_hasCompactSupport hwc.mul_left
  have hint_rhs : ∀ j : Fin N,
      Integrable (fun x ↦ starRingEnd ℂ (v x) * partialDeriv j (partialDeriv j w) x) volume :=
    fun j ↦
      (hv_conj.continuous.mul ((ContDiff.partialDeriv
        (ContDiff.partialDeriv hw (m := 1) (by norm_num) j) (m := 0)
        (by norm_num) j).continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv j (hasCompactSupport_partialDeriv j hwc)).mul_left
  have hΔv : (fun x ↦ starRingEnd ℂ (Δ v x) * w x) =
      fun x ↦ ∑ j : Fin N,
        partialDeriv j (partialDeriv j (fun y ↦ starRingEnd ℂ (v y))) x * w x := by
    funext x
    rw [← laplacian_conj hv.contDiffAt, laplacian_eq_sum_partialDeriv_of_contDiffAt
      hv_conj.contDiffAt, Finset.sum_mul]
  have hΔw : (fun x ↦ starRingEnd ℂ (v x) * Δ w x) =
      fun x ↦ ∑ j : Fin N, starRingEnd ℂ (v x) * partialDeriv j (partialDeriv j w) x := by
    funext x
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hw.contDiffAt, Finset.mul_sum]
  rw [hΔv, hΔw, integral_finsetSum Finset.univ (fun j _ ↦ hint_lhs j),
    integral_finsetSum Finset.univ (fun j _ ↦ hint_rhs j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h1 j, h2 j, neg_neg]

/-! ### Skew-Symmetry of the Morawetz Action and Virial Representation -/

private lemma continuous_morawetzAction {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 1 u) :
    Continuous (morawetzAction N φ u) := by
  rw [morawetzAction_def]
  simp_rw [← partialDeriv_apply]
  have hφ_cd : ∀ j : Fin N, ContDiff ℝ 1 (partialDeriv j φ) := fun j ↦
    ContDiff.partialDeriv hφ (m := 1) (by norm_num) j
  exact (continuous_const.mul (continuous_finset_sum Finset.univ fun j _ ↦
    (Complex.continuous_ofReal.comp (hφ_cd j).continuous).mul
      (ContDiff.partialDeriv hu (m := 0) (by norm_num) j).continuous)).add
    ((Complex.continuous_ofReal.comp (hφ.laplacian (m := 0) (by norm_num)).continuous).mul
      hu.continuous)

/-- **Skew-symmetry of the Morawetz action**: for $C^2$ weight $\phi$ with compactly supported
gradient and $C^1$ functions $u, v : \mathbb{R}^N \to \mathbb{C}$,
$\int \overline{u}\, D_\phi v + \int \overline{D_\phi u}\, v = 0$. -/
theorem integral_conj_mul_morawetzAction_add {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport (∇ φ))
    {u v : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (∫ x, starRingEnd ℂ (u x) * morawetzAction N φ v x) +
      ∫ x, starRingEnd ℂ (morawetzAction N φ u x) * v x = 0 := by
  have hφ_cd : ∀ j : Fin N, ContDiff ℝ 1 (partialDeriv j φ) := fun j ↦
    ContDiff.partialDeriv hφ (m := 1) (by norm_num) j
  have hφ_cs : ∀ j : Fin N, HasCompactSupport (partialDeriv j φ) :=
    hasCompactSupport_partialDeriv_of_gradient hsupp
  have hu_conj : ContDiff ℝ 1 (fun x ↦ starRingEnd ℂ (u x)) := Complex.conjCLE.contDiff.comp hu
  have hsum_zero : ∑ j : Fin N,
      ∫ x, partialDeriv j
        (fun y ↦ Complex.ofReal (partialDeriv j φ y) * starRingEnd ℂ (u y) * v y) x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ integral_partialDeriv_eq_zero j
      (((Complex.ofRealCLM.contDiff.comp (hφ_cd j)).mul hu_conj).mul hv)
      ((hasCompactSupport_ofReal (hφ_cs j)).mul_right.mul_right)
  have hpt : ∀ x,
      2 * ∑ j : Fin N,
        partialDeriv j
          (fun y ↦ Complex.ofReal (partialDeriv j φ y) * starRingEnd ℂ (u y) * v y) x =
      starRingEnd ℂ (u x) * morawetzAction N φ v x +
        starRingEnd ℂ (morawetzAction N φ u x) * v x := fun x ↦ by
    have hΔφ : Δ φ x = ∑ j : Fin N, partialDeriv j (partialDeriv j φ) x :=
      laplacian_eq_sum_partialDeriv_of_contDiffAt (hφ.contDiffAt.of_le (by norm_num))
    have hterm : ∀ j : Fin N,
        partialDeriv j
            (fun y ↦ Complex.ofReal (partialDeriv j φ y) * starRingEnd ℂ (u y) * v y) x =
          Complex.ofReal (partialDeriv j (partialDeriv j φ) x) * starRingEnd ℂ (u x) * v x +
          Complex.ofReal (partialDeriv j φ x) * starRingEnd ℂ (partialDeriv j u x) * v x +
          Complex.ofReal (partialDeriv j φ x) * starRingEnd ℂ (u x) * partialDeriv j v x :=
      fun j ↦ by
        have hφj := (hφ_cd j).differentiable one_ne_zero x
        have huc := hu_conj.differentiable one_ne_zero x
        have huv := hv.differentiable one_ne_zero x
        have hux := hu.differentiable one_ne_zero x
        have h1 : DifferentiableAt ℝ
            (fun y ↦ Complex.ofReal (partialDeriv j φ y) * starRingEnd ℂ (u y)) x :=
          (Complex.ofRealCLM.differentiableAt.comp x hφj).fun_mul huc
        rw [partialDeriv_complex_mul j h1 huv, partialDeriv_ofReal_mul j hφj huc,
          partialDeriv_conj j hux]
        ring
    simp_rw [hterm]
    simp only [morawetzAction_apply, map_add, map_mul, map_sum, map_ofNat, Complex.conj_ofReal,
      hΔφ, Complex.ofReal_sum, partialDeriv_apply, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint1 : Integrable (fun x ↦ starRingEnd ℂ (u x) * morawetzAction N φ v x) volume :=
    (hu_conj.continuous.mul (continuous_morawetzAction hφ hv)).integrable_of_hasCompactSupport
      (hasCompactSupport_morawetzAction hsupp v).mul_left
  have hint2 : Integrable (fun x ↦ starRingEnd ℂ (morawetzAction N φ u x) * v x) volume :=
    ((Complex.conjCLE.continuous.comp
      (continuous_morawetzAction hφ hu)).mul hv.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_conj (hasCompactSupport_morawetzAction hsupp u)).mul_right
  have hint_pt : ∀ j : Fin N, Integrable (fun x ↦
      partialDeriv j
        (fun y ↦ Complex.ofReal (partialDeriv j φ y) * starRingEnd ℂ (u y) * v y) x) volume :=
    fun j ↦
      ((((Complex.ofRealCLM.contDiff.comp (hφ_cd j)).mul hu_conj).mul hv).continuous_fderiv
        one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv j
          ((hasCompactSupport_ofReal (hφ_cs j)).mul_right.mul_right))
  rw [← integral_add hint1 hint2]
  simp_rw [← hpt]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ ↦ hint_pt j), hsum_zero,
    mul_zero]

/-- **Skew-symmetry on diagonal**: for $C^2$ weight $\phi$ with compactly supported gradient
and $C^1$ function $u$, $\mathrm{Re} \int \overline{u}\, D_\phi u = 0$. -/
theorem re_integral_conj_mul_morawetzAction_eq_zero {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport (∇ φ))
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 1 u) :
    (∫ x, starRingEnd ℂ (u x) * morawetzAction N φ u x).re = 0 := by
  have hadd := integral_conj_mul_morawetzAction_add hφ hsupp hu hu
  have hconj : ∫ x, starRingEnd ℂ (morawetzAction N φ u x) * u x =
      starRingEnd ℂ (∫ x, starRingEnd ℂ (u x) * morawetzAction N φ u x) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [mul_comm]
  rw [hconj] at hadd
  have hre := congrArg Complex.re hadd
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
  linarith

/-- **Virial-to-Morawetz identity**: for $C^2$ weight $\phi$ with compactly supported gradient
and $C^1$ function $u$,
$\mathrm{smoothVirial}\, N\, \phi\, u = \mathrm{Re} \int \overline{u}\, (i D_\phi u)$. -/
theorem smoothVirial_eq_neg_re_morawetzAction {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport (∇ φ))
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 1 u) :
    smoothVirial N φ u =
      (∫ x, starRingEnd ℂ (u x) * (Complex.I * morawetzAction N φ u x)).re := by
  have hφ_cd : ∀ j : Fin N, ContDiff ℝ 1 (partialDeriv j φ) := fun j ↦
    ContDiff.partialDeriv hφ (m := 1) (by norm_num) j
  have hφ_cs : ∀ j : Fin N, HasCompactSupport (partialDeriv j φ) :=
    hasCompactSupport_partialDeriv_of_gradient hsupp
  have hu_conj : ContDiff ℝ 1 (fun x ↦ starRingEnd ℂ (u x)) := Complex.conjCLE.contDiff.comp hu
  have hint1' : Integrable (fun x ↦
      (∑ j : Fin N, Complex.ofReal (partialDeriv j φ x) * partialDeriv j u x) *
        starRingEnd ℂ (u x)) volume := by
    have hcont : Continuous (fun x ↦
        (∑ j : Fin N, Complex.ofReal (partialDeriv j φ x) * partialDeriv j u x) *
          starRingEnd ℂ (u x)) :=
      (continuous_finset_sum Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.comp (hφ_cd j).continuous).mul
          ((ContDiff.partialDeriv hu (m := 0) (by norm_num) j).continuous)).mul hu_conj.continuous
    refine hcont.integrable_of_hasCompactSupport ?_
    exact (hasCompactSupport_finset_sum Finset.univ fun j _ ↦
      (hasCompactSupport_ofReal (hφ_cs j)).mul_right).mul_right
  have hint1 : Integrable (fun x ↦
      (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x)) volume := by
    simpa only [partialDeriv_apply] using hint1'
  have hint2 : Integrable (fun x ↦
      starRingEnd ℂ (u x) * (Complex.I * morawetzAction N φ u x)) volume := by
    have hcont : Continuous (fun x ↦
        starRingEnd ℂ (u x) * (Complex.I * morawetzAction N φ u x)) :=
      hu_conj.continuous.mul (continuous_const.mul (continuous_morawetzAction hφ hu))
    exact hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_morawetzAction hsupp u).mul_left.mul_left
  rw [smoothVirial_apply, ← Complex.imCLM_apply, ← Complex.reCLM_apply,
    ← Complex.imCLM.integral_comp_comm hint1, ← Complex.reCLM.integral_comp_comm hint2,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Complex.imCLM_apply, Complex.reCLM_apply, morawetzAction_apply]
  have h1 : starRingEnd ℂ (u x) * (Complex.I * (2 * (∑ j : Fin N,
      Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        fderiv ℝ u x (EuclideanSpace.single j 1)) + Complex.ofReal (Δ φ x) * u x)) =
      2 * Complex.I * ((∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        fderiv ℝ u x (EuclideanSpace.single j 1)) * starRingEnd ℂ (u x)) +
      Complex.I * (Complex.ofReal (Δ φ x) * (starRingEnd ℂ (u x) * u x)) := by ring
  rw [h1, Complex.add_re]
  have him0 : (Complex.I * (Complex.ofReal (Δ φ x) * (starRingEnd ℂ (u x) * u x))).re = 0 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [him0, add_zero]
  simp [Complex.mul_re]

/-! ### Inhomogeneous Nonlinearity Morawetz Identity -/

/-- **Inhomogeneous nonlinearity Morawetz identity**: for $C^2$ weight $\phi$ with compactly
supported gradient, $C^1$ spatial weight $W$, continuous $g$ with antiderivative $G$ ($G' = g$),
and $C^1$ function $u : \mathbb{R}^N \to \mathbb{C}$,
$-2\,\mathrm{Re} \int W g(|u|^2) \overline{u} D_\phi u =
2 \int \Delta\phi\, W (G(|u|^2) - g(|u|^2) |u|^2) + 2 \int (\nabla\phi \cdot \nabla W) G(|u|^2)$. -/
theorem inhomogeneous_morawetz_re_eq {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport (∇ φ))
    {W : EuclideanSpace ℝ (Fin N) → ℝ} (hW : ContDiff ℝ 1 W)
    {g G : ℝ → ℝ} (hg : Continuous g) (hG : ∀ s : ℝ, HasDerivAt G (g s) s)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 1 u) :
    -2 * (∫ x, Complex.ofReal (W x * g (‖u x‖ ^ 2)) * starRingEnd ℂ (u x) *
        morawetzAction N φ u x).re =
      2 * (∫ x, Δ φ x * W x * (G (‖u x‖ ^ 2) - g (‖u x‖ ^ 2) * ‖u x‖ ^ 2)) +
      2 * ∫ x, (∑ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) *
          fderiv ℝ W x (EuclideanSpace.single j 1)) * G (‖u x‖ ^ 2) := by
  have hG_cd : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hG s).differentiableAt, by simpa only [funext fun s ↦ (hG s).deriv] using hg⟩
  have hφ_cd : ∀ j : Fin N, ContDiff ℝ 1 (partialDeriv j φ) := fun j ↦
    ContDiff.partialDeriv hφ (m := 1) (by norm_num) j
  have hφ_cs : ∀ j : Fin N, HasCompactSupport (partialDeriv j φ) :=
    hasCompactSupport_partialDeriv_of_gradient hsupp
  have hΔφ_cd : ContDiff ℝ 0 (Δ φ) := hφ.laplacian (m := 0) (by norm_num)
  have hΔφ_cs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian_of_gradient hsupp
  have hGu_cd : ContDiff ℝ 1 (fun x ↦ G (‖u x‖ ^ 2)) := hG_cd.comp (hu.norm_sq ℝ)
  have hGu_deriv : ∀ j : Fin N, ∀ x,
      partialDeriv j (fun y ↦ G (‖u y‖ ^ 2)) x =
        g (‖u x‖ ^ 2) * (2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re) := fun j x ↦ by
    have hd := (hG (‖u x‖ ^ 2)).comp_hasFDerivAt x
      ((hu.differentiable one_ne_zero x).hasFDerivAt.norm_sq)
    change HasFDerivAt (fun y ↦ G (‖u y‖ ^ 2)) _ x at hd
    rw [partialDeriv_apply, hd.fderiv, smul_apply, smul_eq_mul, smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.inner,
      ← partialDeriv_apply]
    ring_nf
  have hIBP : ∑ j : Fin N, ∫ x,
      partialDeriv j (fun y ↦ partialDeriv j φ y * W y * G (‖u y‖ ^ 2)) x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ integral_partialDeriv_eq_zero j
      (((hφ_cd j).mul hW).mul hGu_cd) ((hφ_cs j).mul_right.mul_right)
  have hpt : ∀ j : Fin N, ∀ x,
      partialDeriv j (fun y ↦ partialDeriv j φ y * W y * G (‖u y‖ ^ 2)) x =
        partialDeriv j (partialDeriv j φ) x * W x * G (‖u x‖ ^ 2) +
          partialDeriv j φ x * partialDeriv j W x * G (‖u x‖ ^ 2) +
          partialDeriv j φ x * W x * g (‖u x‖ ^ 2) *
            (2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re) := fun j x ↦ by
    have h1 := ((hφ_cd j).differentiable one_ne_zero x).fun_mul (hW.differentiable one_ne_zero x)
    have h2 := hGu_cd.differentiable one_ne_zero x
    rw [partialDeriv_fun_mul j h1 h2,
      partialDeriv_fun_mul j ((hφ_cd j).differentiable one_ne_zero x)
        (hW.differentiable one_ne_zero x), hGu_deriv j x]
    ring
  have hint_a : ∀ j : Fin N, Integrable (fun x ↦
      partialDeriv j (partialDeriv j φ) x * W x * G (‖u x‖ ^ 2)) volume := fun j ↦
    (((ContDiff.partialDeriv (hφ_cd j) (m := 0) (by norm_num) j).continuous.mul hW.continuous).mul
      hGu_cd.continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_partialDeriv j (hφ_cs j)).mul_right.mul_right)
  have hint_b : ∀ j : Fin N, Integrable (fun x ↦
      partialDeriv j φ x * partialDeriv j W x * G (‖u x‖ ^ 2)) volume := fun j ↦
    (((hφ_cd j).continuous.mul
        (ContDiff.partialDeriv hW (m := 0) (by norm_num) j).continuous).mul
      hGu_cd.continuous).integrable_of_hasCompactSupport ((hφ_cs j).mul_right.mul_right)
  have hint_c : ∀ j : Fin N, Integrable (fun x ↦
      partialDeriv j φ x * W x * g (‖u x‖ ^ 2) *
        (2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re)) volume := fun j ↦
    ((((hφ_cd j).continuous.mul hW.continuous).mul
      (hg.comp (hu.continuous.norm.pow 2))).mul (continuous_const.mul
        (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp hu.continuous).mul
          (ContDiff.partialDeriv hu (m := 0) (by norm_num) j).continuous)))
      ).integrable_of_hasCompactSupport (((hφ_cs j).mul_right.mul_right).mul_right)
  have hIBP_j : ∀ j : Fin N,
      ∫ x, partialDeriv j (fun y ↦ partialDeriv j φ y * W y * G (‖u y‖ ^ 2)) x =
        (∫ x, partialDeriv j (partialDeriv j φ) x * W x * G (‖u x‖ ^ 2)) +
          (∫ x, partialDeriv j φ x * partialDeriv j W x * G (‖u x‖ ^ 2)) +
          ∫ x, partialDeriv j φ x * W x * g (‖u x‖ ^ 2) *
            (2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re) := fun j ↦ by
    have heq1 : ∫ x, (partialDeriv j (partialDeriv j φ) x * W x * G (‖u x‖ ^ 2) +
        partialDeriv j φ x * partialDeriv j W x * G (‖u x‖ ^ 2)) =
        (∫ x, partialDeriv j (partialDeriv j φ) x * W x * G (‖u x‖ ^ 2)) +
          ∫ x, partialDeriv j φ x * partialDeriv j W x * G (‖u x‖ ^ 2) :=
      integral_add (hint_a j) (hint_b j)
    have heq2 : ∫ x, ((partialDeriv j (partialDeriv j φ) x * W x * G (‖u x‖ ^ 2) +
        partialDeriv j φ x * partialDeriv j W x * G (‖u x‖ ^ 2)) +
        partialDeriv j φ x * W x * g (‖u x‖ ^ 2) *
          (2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re)) =
        (∫ x, partialDeriv j (partialDeriv j φ) x * W x * G (‖u x‖ ^ 2) +
          partialDeriv j φ x * partialDeriv j W x * G (‖u x‖ ^ 2)) +
          ∫ x, partialDeriv j φ x * W x * g (‖u x‖ ^ 2) *
            (2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re) :=
      integral_add ((hint_a j).add (hint_b j)) (hint_c j)
    rw [← heq1, ← heq2]
    exact integral_congr_ae (.of_forall fun x ↦ hpt j x)
  simp_rw [hIBP_j, Finset.sum_add_distrib] at hIBP
  have hint_lhs : Integrable (fun x ↦
      Complex.ofReal (W x * g (‖u x‖ ^ 2)) * starRingEnd ℂ (u x) * morawetzAction N φ u x)
      volume := by
    have hcont : Continuous (fun x ↦
        Complex.ofReal (W x * g (‖u x‖ ^ 2)) * starRingEnd ℂ (u x) * morawetzAction N φ u x) :=
      ((Complex.continuous_ofReal.comp
        (hW.continuous.mul (hg.comp (hu.continuous.norm.pow 2)))).mul
          (Complex.conjCLE.continuous.comp hu.continuous)).mul (continuous_morawetzAction hφ hu)
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_morawetzAction hsupp u).mul_left
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_lhs]
  have hre_lhs : (fun x ↦ Complex.reCLM
      (Complex.ofReal (W x * g (‖u x‖ ^ 2)) * starRingEnd ℂ (u x) * morawetzAction N φ u x)) =
      fun x ↦ ∑ j : Fin N, partialDeriv j φ x * W x * g (‖u x‖ ^ 2) *
          (2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re) +
        Δ φ x * W x * (g (‖u x‖ ^ 2) * ‖u x‖ ^ 2) := by
    funext x
    simp only [Complex.reCLM_apply, morawetzAction_apply]
    have hprod : Complex.ofReal (W x * g (‖u x‖ ^ 2)) * starRingEnd ℂ (u x) *
        (2 * (∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1)) + Complex.ofReal (Δ φ x) * u x) =
        ∑ j : Fin N, Complex.ofReal (partialDeriv j φ x * W x * g (‖u x‖ ^ 2)) *
          ((2 : ℂ) * (starRingEnd ℂ (u x) * partialDeriv j u x)) +
        Complex.ofReal (Δ φ x * W x * g (‖u x‖ ^ 2)) * (starRingEnd ℂ (u x) * u x) := by
      simp only [partialDeriv_apply, mul_add, Finset.mul_sum]
      push_cast
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    rw [hprod, Complex.add_re, Complex.re_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Complex.ofReal (partialDeriv j φ x * W x * g (‖u x‖ ^ 2)) *
          ((2 : ℂ) * (starRingEnd ℂ (u x) * partialDeriv j u x)) =
          Complex.ofReal (2 * (partialDeriv j φ x * W x * g (‖u x‖ ^ 2))) *
            (starRingEnd ℂ (u x) * partialDeriv j u x) by push_cast; ring,
        Complex.re_ofReal_mul]
      ring
    · rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
  have hint_wg : Integrable (fun x ↦ Δ φ x * W x * (g (‖u x‖ ^ 2) * ‖u x‖ ^ 2)) volume :=
    ((hΔφ_cd.continuous.mul hW.continuous).mul
      ((hg.comp (hu.continuous.norm.pow 2)).mul
        (hu.continuous.norm.pow 2))).integrable_of_hasCompactSupport
        (hΔφ_cs.mul_right.mul_right)
  have hint_sum_c : Integrable (fun x ↦ ∑ j : Fin N, partialDeriv j φ x * W x * g (‖u x‖ ^ 2) *
      (2 * (starRingEnd ℂ (u x) * partialDeriv j u x).re)) volume :=
    integrable_finsetSum Finset.univ (fun j _ ↦ hint_c j)
  rw [hre_lhs, integral_add hint_sum_c hint_wg,
    integral_finsetSum Finset.univ (fun j _ ↦ hint_c j)]
  have hint_ΔW : Integrable (fun x ↦ Δ φ x * W x * G (‖u x‖ ^ 2)) volume :=
    ((hΔφ_cd.continuous.mul hW.continuous).mul hGu_cd.continuous).integrable_of_hasCompactSupport
      (hΔφ_cs.mul_right.mul_right)
  have hRHS1 : (∫ x, Δ φ x * W x * (G (‖u x‖ ^ 2) - g (‖u x‖ ^ 2) * ‖u x‖ ^ 2)) =
      (∫ x, Δ φ x * W x * G (‖u x‖ ^ 2)) -
        ∫ x, Δ φ x * W x * (g (‖u x‖ ^ 2) * ‖u x‖ ^ 2) := by
    have heq : (fun x ↦ Δ φ x * W x * (G (‖u x‖ ^ 2) - g (‖u x‖ ^ 2) * ‖u x‖ ^ 2)) =
        fun x ↦ Δ φ x * W x * G (‖u x‖ ^ 2) - Δ φ x * W x * (g (‖u x‖ ^ 2) * ‖u x‖ ^ 2) := by
      funext x; ring
    rw [heq, integral_sub hint_ΔW hint_wg]
  have hsum_a : ∑ j : Fin N, ∫ x, partialDeriv j (partialDeriv j φ) x * W x * G (‖u x‖ ^ 2) =
      ∫ x, Δ φ x * W x * G (‖u x‖ ^ 2) := by
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_a j)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hφ.contDiffAt, Finset.sum_mul, Finset.sum_mul]
  have hsum_b : ∑ j : Fin N, ∫ x, partialDeriv j φ x * partialDeriv j W x * G (‖u x‖ ^ 2) =
      ∫ x, (∑ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) *
        fderiv ℝ W x (EuclideanSpace.single j 1)) * G (‖u x‖ ^ 2) := by
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_b j)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp_rw [partialDeriv_apply, Finset.sum_mul]
  rw [hRHS1, ← hsum_a, ← hsum_b]
  linarith

end BiharmonicSchrodinger
