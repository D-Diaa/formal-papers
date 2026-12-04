module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hyperbolic Laplacian, Maass Forms, and Maass Cusp Forms

Layer 3 definitions and basic theory of the hyperbolic Laplacian
`Δ_hyp = -y² (∂_x² + ∂_y²)`, `Γ`-invariance, polynomial growth, rapid decay, vanishing
constant term, Maass forms `IsMaassForm`, and Maass cusp forms `IsMaassCuspForm` on the
upper half-plane `ℍ`.

## Main declarations

- `ModularForm.IsC2OnUpperHalfPlane`, `ModularForm.IsSmoothOnUpperHalfPlane`,
  `ModularForm.hyperbolicLaplacian`, `ModularForm.hyperbolicLaplacian_affine`,
  `ModularForm.hyperbolicLaplacian_im_cpow`
- `ModularForm.IsGroupInvariant`, `ModularForm.HasPolynomialGrowthAtInfty`,
  `ModularForm.HasRapidDecayAtInfty`, `ModularForm.HasZeroConstantTermAtInfty`,
  `ModularForm.IsMaassForm`, `ModularForm.IsMaassCuspForm`
-/

public section

open Complex Filter MeasureTheory Matrix
open scoped ContDiff MatrixGroups Topology UpperHalfPlane

namespace ModularForm

/-! ### Regularity and the Hyperbolic Laplacian on `ℍ` -/

/-- A function `f : ℍ → ℂ` is `C²` on `ℍ` if `f ∘ UpperHalfPlane.ofComplex` is real `C²` on
`{w : ℂ | 0 < w.im}`. -/
def IsC2OnUpperHalfPlane (f : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ 2 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}

/-- A function `f : ℍ → ℂ` is smooth (`C^∞`) on `ℍ` if `f ∘ UpperHalfPlane.ofComplex` is real
`C^∞` on `{w : ℂ | 0 < w.im}`. -/
def IsSmoothOnUpperHalfPlane (f : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}

theorem isC2OnUpperHalfPlane_iff (f : ℍ → ℂ) :
    IsC2OnUpperHalfPlane f ↔ ContDiffOn ℝ 2 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
  Iff.rfl

theorem isSmoothOnUpperHalfPlane_iff (f : ℍ → ℂ) :
    IsSmoothOnUpperHalfPlane f ↔
      ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} := Iff.rfl

theorem IsSmoothOnUpperHalfPlane.isC2 {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsC2OnUpperHalfPlane f := hf.of_le (by simp)

/-- The hyperbolic Laplacian `-y² (∂_x² + ∂_y²)` acting on `f : ℍ → ℂ` at `z ∈ ℍ`. -/
noncomputable def hyperbolicLaplacian (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  -((z.im : ℂ) ^ 2) *
    (deriv (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I))) z.re +
      deriv (deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I))) z.im)

theorem hyperbolicLaplacian_def (f : ℍ → ℂ) (z : ℍ) :
    hyperbolicLaplacian f z =
      -((z.im : ℂ) ^ 2) *
        (deriv (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)))
            z.re +
          deriv (deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)))
            z.im) := by rfl

private lemma contDiffAt_xSlice {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (z : ℍ) (x : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((t : ℂ) + (z.im : ℂ) * I)) x :=
  (hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [z.im_pos]))).comp x
    ((Complex.ofRealCLM.contDiff.contDiffAt).add contDiffAt_const)

private lemma contDiffAt_ySlice {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (z : ℍ) {y : ℝ}
    (hy : 0 < y) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (t : ℂ) * I)) y :=
  (hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [hy]))).comp y
    (contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt).mul contDiffAt_const))

private lemma deriv_deriv_add_c2 {g h : ℝ → ℂ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t)
    (hh : ContDiffAt ℝ 2 h t) :
    deriv (deriv (fun s ↦ g s + h s)) t = deriv (deriv g) t + deriv (deriv h) t := by
  have hEv : deriv (fun s ↦ g s + h s) =ᶠ[𝓝 t] fun s ↦ deriv g s + deriv h s := by
    filter_upwards [(hg.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num),
      (hh.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)] with _ h1 h2
    exact deriv_add h1 h2
  rw [hEv.deriv_eq]
  exact deriv_add ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma deriv_deriv_cmul_c2 (c : ℂ) {g : ℝ → ℂ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    deriv (deriv (fun s ↦ c * g s)) t = c * deriv (deriv g) t := by
  have hEv : deriv (fun s ↦ c * g s) =ᶠ[𝓝 t] fun s ↦ c * deriv g s := by
    filter_upwards [(hg.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)]
      with _ h1
    exact deriv_const_mul c h1
  rw [hEv.deriv_eq]
  exact deriv_const_mul c ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

@[simp]
theorem hyperbolicLaplacian_const (c : ℂ) (z : ℍ) : hyperbolicLaplacian (fun _ ↦ c) z = 0 := by
  simp [hyperbolicLaplacian_def]

@[simp]
theorem hyperbolicLaplacian_zero (z : ℍ) : hyperbolicLaplacian 0 z = 0 :=
  hyperbolicLaplacian_const 0 z

theorem hyperbolicLaplacian_add {f g : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (hg : IsC2OnUpperHalfPlane g) (z : ℍ) :
    hyperbolicLaplacian (f + g) z = hyperbolicLaplacian f z + hyperbolicLaplacian g z := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hyperbolicLaplacian_def]
  have hx := deriv_deriv_add_c2 (contDiffAt_xSlice hf z z.re) (contDiffAt_xSlice hg z z.re)
  have hy := deriv_deriv_add_c2 (contDiffAt_ySlice hf z z.im_pos) (contDiffAt_ySlice hg z z.im_pos)
  have hxf : (fun x : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) =
      fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I) +
        (g ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I) := rfl
  have hyf : (fun y : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I) +
        (g ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I) := rfl
  rw [hxf, hyf, hx, hy]; ring

theorem hyperbolicLaplacian_smul (c : ℂ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (z : ℍ) :
    hyperbolicLaplacian (c • f) z = c * hyperbolicLaplacian f z := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def]
  have hx := deriv_deriv_cmul_c2 c (contDiffAt_xSlice hf z z.re)
  have hy := deriv_deriv_cmul_c2 c (contDiffAt_ySlice hf z z.im_pos)
  have hxf : (fun x : ℝ ↦ ((c • f) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) =
      fun x : ℝ ↦ c * (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I) := rfl
  have hyf : (fun y : ℝ ↦ ((c • f) ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ c * (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I) := rfl
  rw [hxf, hyf, hx, hy]; ring

/-- Positivity of the imaginary part of an affine image `a * z + b` (`a > 0`, `b ∈ ℝ`). -/
theorem im_affine_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (z : ℍ) :
    0 < ((a : ℂ) * (z : ℂ) + (b : ℂ)).im := by
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul]
  exact mul_pos ha z.im_pos

private lemma deriv_deriv_comp_affine {g : ℝ → ℂ} {a b t : ℝ} (hg : ContDiffAt ℝ 2 g (a * t + b)) :
    deriv (deriv (fun s : ℝ ↦ g (a * s + b))) t = (a : ℂ) ^ 2 * deriv (deriv g) (a * t + b) := by
  have haff : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ a * u + b) a r := fun r ↦ by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  have hEv : deriv (fun s : ℝ ↦ g (a * s + b)) =ᶠ[𝓝 t] fun s ↦ (a : ℂ) * deriv g (a * s + b) := by
    have hcont : Continuous (fun s : ℝ ↦ a * s + b) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      ((hg.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))] with s hs
    have hs' : DifferentiableAt ℝ g (a * s + b) := hs
    change deriv (g ∘ fun r : ℝ ↦ a * r + b) s = _
    simpa [Complex.real_smul] using (hs'.hasDerivAt.scomp s (haff s)).deriv
  rw [hEv.deriv_eq]
  have hd : DifferentiableAt ℝ (deriv g) (a * t + b) :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasDerivAt (fun s : ℝ ↦ (a : ℂ) * (deriv g ∘ fun r : ℝ ↦ a * r + b) s)
      ((a : ℂ) * (a • deriv (deriv g) (a * t + b))) t :=
    (hd.hasDerivAt.scomp t (haff t)).const_mul (a : ℂ)
  change deriv (fun s : ℝ ↦ (a : ℂ) * (deriv g ∘ fun r : ℝ ↦ a * r + b) s) t = _
  rw [hc.deriv, Complex.real_smul]; ring

/-- Affine invariance of `hyperbolicLaplacian` for `C²` functions and `a > 0, b ∈ ℝ`. -/
theorem hyperbolicLaplacian_affine {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (z : ℍ) :
    hyperbolicLaplacian (fun w : ℍ ↦ f ⟨(a : ℂ) * (w : ℂ) + (b : ℂ), im_affine_pos ha b w⟩) z =
      hyperbolicLaplacian f ⟨(a : ℂ) * (z : ℂ) + (b : ℂ), im_affine_pos ha b z⟩ := by
  set z' : ℍ := ⟨(a : ℂ) * (z : ℂ) + (b : ℂ), im_affine_pos ha b z⟩
  have hz'_re : z'.re = a * z.re + b := by simp [z', Complex.mul_re]
  have hz'_im : z'.im = a * z.im := by simp [z', Complex.mul_im]
  have hx_eq :
      (fun x : ℝ ↦ ((fun w : ℍ ↦ f ⟨(a : ℂ) * (w : ℂ) + (b : ℂ), im_affine_pos ha b w⟩) ∘
          UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) =
        fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) (((a * x + b : ℝ) : ℂ) + (z'.im : ℂ) * I) := by
    ext x
    have h1 : 0 < ((x : ℂ) + (z.im : ℂ) * I).im := by simp [z.im_pos]
    have h2 : 0 < (((a * x + b : ℝ) : ℂ) + (z'.im : ℂ) * I).im := by simp [z'.im_pos]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos h1,
      UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    congr 1; apply UpperHalfPlane.ext
    change (a : ℂ) * ((x : ℂ) + (z.im : ℂ) * I) + (b : ℂ) = ((a * x + b : ℝ) : ℂ) + (z'.im : ℂ) * I
    rw [hz'_im]; push_cast; ring
  have hy_ev :
      (fun y : ℝ ↦ ((fun w : ℍ ↦ f ⟨(a : ℂ) * (w : ℂ) + (b : ℂ), im_affine_pos ha b w⟩) ∘
          UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 z.im]
        fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z'.re : ℂ) + ((a * y + 0 : ℝ) : ℂ) * I) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    have h1 : 0 < ((z.re : ℂ) + (y : ℂ) * I).im := by simp [show 0 < y from hy]
    have h2 : 0 < ((z'.re : ℂ) + ((a * y + 0 : ℝ) : ℂ) * I).im := by
      simp [mul_pos ha (show 0 < y from hy)]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos h1,
      UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    congr 1; apply UpperHalfPlane.ext
    change (a : ℂ) * ((z.re : ℂ) + (y : ℂ) * I) + (b : ℂ) = (z'.re : ℂ) + ((a * y + 0 : ℝ) : ℂ) * I
    rw [hz'_re]; push_cast; ring
  have hgy : ContDiffAt ℝ 2
      (fun t : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z'.re : ℂ) + (t : ℂ) * I)) (a * z.im + 0) := by
    rw [add_zero]; exact contDiffAt_ySlice hf z' (mul_pos ha z.im_pos)
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hx_eq, hy_ev.deriv.deriv_eq,
    deriv_deriv_comp_affine (contDiffAt_xSlice hf z' (a * z.re + b)),
    deriv_deriv_comp_affine hgy, hz'_re, hz'_im, add_zero]
  push_cast; ring

/-- The power function `z ↦ y ^ s` is an eigenfunction of `hyperbolicLaplacian` with eigenvalue
`s * (1 - s)`. -/
theorem hyperbolicLaplacian_im_cpow (s : ℂ) (z : ℍ) :
    hyperbolicLaplacian (fun w ↦ (w.im : ℂ) ^ s) z = s * (1 - s) * (z.im : ℂ) ^ s := by
  have hx_eq :
      (fun x : ℝ ↦ ((fun w : ℍ ↦ (w.im : ℂ) ^ s) ∘ UpperHalfPlane.ofComplex)
          ((x : ℂ) + (z.im : ℂ) * I)) = fun _ : ℝ ↦ (z.im : ℂ) ^ s := by
    ext x; simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((x : ℂ) + (z.im : ℂ) * I).im by simp [z.im_pos])]
  have hy_ev :
      (fun y : ℝ ↦ ((fun w : ℍ ↦ (w.im : ℂ) ^ s) ∘ UpperHalfPlane.ofComplex)
          ((z.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 z.im] fun y : ℝ ↦ (y : ℂ) ^ s := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((z.re : ℂ) + (y : ℂ) * I).im by simp [show 0 < y from hy])]
  have hy_d1 : deriv (fun y : ℝ ↦ (y : ℂ) ^ s) =ᶠ[𝓝 z.im] fun y : ℝ ↦ s * (y : ℂ) ^ (s - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    by_cases hs : s = 0
    · subst hs; simp
    · exact (hasDerivAt_ofReal_cpow_const (show 0 < y from hy).ne' hs).deriv
  have hy_d2 :
      deriv (deriv (fun y : ℝ ↦ (y : ℂ) ^ s)) z.im = s * (s - 1) * (z.im : ℂ) ^ (s - 2) := by
    rw [hy_d1.deriv_eq]
    by_cases hs1 : s - 1 = 0
    · have hs : s = 1 := sub_eq_zero.mp hs1; subst hs; simp
    · rw [((hasDerivAt_ofReal_cpow_const z.im_pos.ne' hs1).const_mul s).deriv,
        show s - 1 - 1 = s - 2 by ring]; ring
  rw [hyperbolicLaplacian_def, hx_eq, hy_ev.deriv.deriv_eq, hy_d2, deriv_const', deriv_const,
    zero_add]
  have hpow : (z.im : ℂ) ^ 2 * (z.im : ℂ) ^ (s - 2) = (z.im : ℂ) ^ s := by
    rw [show ((z.im : ℂ) ^ 2) = (z.im : ℂ) ^ (2 : ℂ) by norm_cast,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr z.im_pos.ne')]; congr 1; ring
  calc -((z.im : ℂ) ^ 2) * (s * (s - 1) * (z.im : ℂ) ^ (s - 2))
      = s * (1 - s) * ((z.im : ℂ) ^ 2 * (z.im : ℂ) ^ (s - 2)) := by ring
    _ = s * (1 - s) * (z.im : ℂ) ^ s := by rw [hpow]

/-! ### Maass Forms and Maass Cusp Forms -/

/-- A function `f : ℍ → ℂ` is `Γ`-invariant if `f (g • z) = f z` for all `g ∈ Γ` and `z ∈ ℍ`. -/
def IsGroupInvariant (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) : Prop :=
  ∀ g ∈ Γ, ∀ z : ℍ, f (g • z) = f z

/-- Polynomial growth at `i∞`: `‖f z‖ ≤ C * z.im ^ N` for `z.im ≥ Y`. -/
def HasPolynomialGrowthAtInfty (f : ℍ → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ) (Y : ℝ), 0 ≤ C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im → ‖f z‖ ≤ C * z.im ^ N

/-- Rapid decay at `i∞`: for every `N : ℕ`, `‖f z‖ * z.im ^ N` is bounded for `z.im ≥ Y`. -/
def HasRapidDecayAtInfty (f : ℍ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ (C : ℝ) (Y : ℝ), 0 ≤ C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im → ‖f z‖ * z.im ^ N ≤ C

/-- Vanishing constant Fourier term at `i∞` (with explicit interval-integrability guard). -/
def HasZeroConstantTermAtInfty (f : ℍ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y →
    IntervalIntegrable
      (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) = 0

/-- A Maass form on `Γ ≤ GL(2, ℝ)` with Laplace eigenvalue `lam : ℂ`. -/
def IsMaassForm (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) (f : ℍ → ℂ) : Prop :=
  IsSmoothOnUpperHalfPlane f ∧ IsGroupInvariant Γ f ∧
    (∀ z : ℍ, hyperbolicLaplacian f z = lam * f z) ∧ HasPolynomialGrowthAtInfty f

/-- A Maass cusp form on `Γ ≤ GL(2, ℝ)` with Laplace eigenvalue `lam : ℂ`. -/
def IsMaassCuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) (f : ℍ → ℂ) : Prop :=
  IsMaassForm Γ lam f ∧ HasRapidDecayAtInfty f ∧ HasZeroConstantTermAtInfty f

theorem isGroupInvariant_def (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) :
    IsGroupInvariant Γ f ↔ ∀ g ∈ Γ, ∀ z : ℍ, f (g • z) = f z := Iff.rfl

theorem hasPolynomialGrowthAtInfty_def (f : ℍ → ℂ) :
    HasPolynomialGrowthAtInfty f ↔
      ∃ (C : ℝ) (N : ℕ) (Y : ℝ), 0 ≤ C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im → ‖f z‖ ≤ C * z.im ^ N :=
  Iff.rfl

theorem hasRapidDecayAtInfty_def (f : ℍ → ℂ) :
    HasRapidDecayAtInfty f ↔
      ∀ N : ℕ, ∃ (C : ℝ) (Y : ℝ), 0 ≤ C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im → ‖f z‖ * z.im ^ N ≤ C :=
  Iff.rfl

theorem hasZeroConstantTermAtInfty_def (f : ℍ → ℂ) :
    HasZeroConstantTermAtInfty f ↔ ∀ y : ℝ, 0 < y →
      IntervalIntegrable
        (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) = 0 := Iff.rfl

theorem isMaassForm_def (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) (f : ℍ → ℂ) :
    IsMaassForm Γ lam f ↔ IsSmoothOnUpperHalfPlane f ∧ IsGroupInvariant Γ f ∧
      (∀ z : ℍ, hyperbolicLaplacian f z = lam * f z) ∧ HasPolynomialGrowthAtInfty f := Iff.rfl

theorem isMaassCuspForm_def (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) (f : ℍ → ℂ) :
    IsMaassCuspForm Γ lam f ↔
      IsMaassForm Γ lam f ∧ HasRapidDecayAtInfty f ∧ HasZeroConstantTermAtInfty f := Iff.rfl

theorem HasRapidDecayAtInfty.hasPolynomialGrowthAtInfty {f : ℍ → ℂ}
    (hf : HasRapidDecayAtInfty f) : HasPolynomialGrowthAtInfty f := by
  obtain ⟨C, Y, hC, hY, hle⟩ := hf 0
  exact ⟨C, 0, Y, hC, hY, fun z hz ↦ by simpa using hle z hz⟩

theorem HasRapidDecayAtInfty.isZeroAtImInfty {f : ℍ → ℂ} (hf : HasRapidDecayAtInfty f) :
    UpperHalfPlane.IsZeroAtImInfty f := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε; obtain ⟨C, Y, _, _, hle⟩ := hf 1
  refine ⟨max Y (C / ε), fun z hz ↦ ?_⟩
  have h1 : ‖f z‖ * z.im ≤ C := by simpa using hle z ((le_max_left _ _).trans hz)
  have h2 : C ≤ z.im * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hz)
  exact (mul_le_mul_iff_left₀ z.im_pos).mp (h1.trans (by linarith))

theorem IsMaassCuspForm.isMaassForm {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ lam f) : IsMaassForm Γ lam f := hf.1

theorem IsMaassCuspForm.isZeroAtImInfty {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ lam f) : UpperHalfPlane.IsZeroAtImInfty f := hf.2.1.isZeroAtImInfty

theorem isMaassForm_zero (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) : IsMaassForm Γ lam 0 :=
  ⟨contDiffOn_const, fun _ _ _ ↦ rfl, fun z ↦ by simp,
    ⟨0, 0, 1, le_rfl, one_pos, fun _ _ ↦ by simp⟩⟩

theorem IsMaassForm.add {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} {f g : ℍ → ℂ}
    (hf : IsMaassForm Γ lam f) (hg : IsMaassForm Γ lam g) : IsMaassForm Γ lam (f + g) := by
  refine ⟨ContDiffOn.add hf.1 hg.1, fun γ hγ z ↦ by simp [hf.2.1 γ hγ z, hg.2.1 γ hγ z],
    fun z ↦ by
      rw [hyperbolicLaplacian_add hf.1.isC2 hg.1.isC2 z, hf.2.2.1 z, hg.2.2.1 z]; simp; ring,
    ?_⟩
  obtain ⟨C₁, N₁, Y₁, hC₁, _, hle₁⟩ := hf.2.2.2
  obtain ⟨C₂, N₂, Y₂, hC₂, _, hle₂⟩ := hg.2.2.2
  refine ⟨C₁ + C₂, max N₁ N₂, max (max Y₁ Y₂) 1, add_nonneg hC₁ hC₂,
    lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz ↦ ?_⟩
  have h1 : 1 ≤ z.im := (le_max_right _ _).trans hz
  calc ‖(f + g) z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C₁ * z.im ^ N₁ + C₂ * z.im ^ N₂ := add_le_add
        (hle₁ z (((le_max_left _ _).trans (le_max_left _ _)).trans hz))
        (hle₂ z (((le_max_right _ _).trans (le_max_left _ _)).trans hz))
    _ ≤ C₁ * z.im ^ max N₁ N₂ + C₂ * z.im ^ max N₁ N₂ := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC₁)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC₂)
    _ = (C₁ + C₂) * z.im ^ max N₁ N₂ := by ring

theorem IsMaassForm.smul {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} (c : ℂ) {f : ℍ → ℂ}
    (hf : IsMaassForm Γ lam f) : IsMaassForm Γ lam (c • f) := by
  obtain ⟨C, N, Y, hC, hY, hle⟩ := hf.2.2.2
  refine ⟨contDiffOn_const.smul hf.1, fun γ hγ z ↦ by simp [hf.2.1 γ hγ z],
    fun z ↦ by rw [hyperbolicLaplacian_smul c hf.1.isC2 z, hf.2.2.1 z]; simp; ring,
    ⟨‖c‖ * C, N, Y, mul_nonneg (norm_nonneg c) hC, hY, fun z hz ↦ ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle z hz) (norm_nonneg c)

/-- Subgroup monotonicity for Maass forms. -/
theorem IsMaassForm.mono {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} (h : Γ₁ ≤ Γ₂) {lam : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassForm Γ₂ lam f) : IsMaassForm Γ₁ lam f :=
  ⟨hf.1, fun g hg z ↦ hf.2.1 g (h hg) z, hf.2.2.1, hf.2.2.2⟩

theorem isMaassCuspForm_zero (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) : IsMaassCuspForm Γ lam 0 :=
  ⟨isMaassForm_zero Γ lam, fun _ ↦ ⟨0, 1, le_rfl, one_pos, fun _ _ ↦ by simp⟩,
    fun _ _ ↦ ⟨intervalIntegrable_const, by simp⟩⟩

theorem IsMaassCuspForm.add {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} {f g : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ lam f) (hg : IsMaassCuspForm Γ lam g) :
    IsMaassCuspForm Γ lam (f + g) := by
  refine ⟨hf.1.add hg.1, fun N ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨C₁, Y₁, hC₁, hY₁, hle₁⟩ := hf.2.1 N; obtain ⟨C₂, Y₂, hC₂, _, hle₂⟩ := hg.2.1 N
    refine ⟨C₁ + C₂, max Y₁ Y₂, add_nonneg hC₁ hC₂, lt_of_lt_of_le hY₁ (le_max_left _ _),
      fun z hz ↦ ?_⟩
    calc ‖(f + g) z‖ * z.im ^ N ≤ (‖f z‖ + ‖g z‖) * z.im ^ N :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg z.im_pos.le N)
      _ = ‖f z‖ * z.im ^ N + ‖g z‖ * z.im ^ N := add_mul _ _ _
      _ ≤ C₁ + C₂ :=
          add_le_add (hle₁ z ((le_max_left _ _).trans hz)) (hle₂ z ((le_max_right _ _).trans hz))
  · obtain ⟨hfi, hfeq⟩ := hf.2.2 y hy; obtain ⟨hgi, hgeq⟩ := hg.2.2 y hy
    refine ⟨hfi.add hgi, ?_⟩
    have hfg : (fun x : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) =
        fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) +
          (g ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) := rfl
    rw [hfg, intervalIntegral.integral_add hfi hgi, hfeq, hgeq, add_zero]

theorem IsMaassCuspForm.smul {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} (c : ℂ) {f : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ lam f) : IsMaassCuspForm Γ lam (c • f) := by
  refine ⟨hf.1.smul c, fun N ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨C, Y, hC, hY, hle⟩ := hf.2.1 N
    refine ⟨‖c‖ * C, Y, mul_nonneg (norm_nonneg c) hC, hY, fun z hz ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle z hz) (norm_nonneg c)
  · obtain ⟨hfi, hfeq⟩ := hf.2.2 y hy
    refine ⟨hfi.const_mul c, ?_⟩
    have hcf : (fun x : ℝ ↦ ((c • f) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) =
        fun x : ℝ ↦ c * (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) := rfl
    rw [hcf, intervalIntegral.integral_const_mul, hfeq, mul_zero]

/-- Subgroup monotonicity for Maass cusp forms. -/
theorem IsMaassCuspForm.mono {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} (h : Γ₁ ≤ Γ₂) {lam : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ₂ lam f) : IsMaassCuspForm Γ₁ lam f := ⟨hf.1.mono h, hf.2.1, hf.2.2⟩

/-- Positive witness: every constant `c : ℂ` is a Maass form of eigenvalue `0` for any `Γ`. -/
theorem isMaassForm_const (Γ : Subgroup (GL (Fin 2) ℝ)) (c : ℂ) : IsMaassForm Γ 0 (fun _ ↦ c) :=
  ⟨contDiffOn_const, fun _ _ _ ↦ rfl, fun z ↦ by simp,
    ⟨‖c‖, 0, 1, norm_nonneg c, one_pos, fun _ _ ↦ by simp⟩⟩

/-- Negative witness: constant `1` is not a Maass cusp form for any `Γ` and eigenvalue `lam`. -/
theorem not_isMaassCuspForm_one (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) :
    ¬ IsMaassCuspForm Γ lam (fun _ ↦ (1 : ℂ)) := fun h ↦ by
  have h0 := (h.2.2 1 one_pos).2; simp at h0

/-- Negative witness: `z ↦ y ^ s` is not a Maass form for any eigenvalue `lam ≠ s * (1 - s)`. -/
theorem not_isMaassForm_im_cpow_of_ne (Γ : Subgroup (GL (Fin 2) ℝ)) {s lam : ℂ}
    (h : lam ≠ s * (1 - s)) : ¬ IsMaassForm Γ lam (fun z ↦ (z.im : ℂ) ^ s) := fun hf ↦ by
  have hI := hf.2.2.1 UpperHalfPlane.I
  rw [hyperbolicLaplacian_im_cpow] at hI
  simp only [UpperHalfPlane.I_im, Complex.ofReal_one, Complex.one_cpow, mul_one] at hI
  exact h hI.symm

/-- Nonzero witness of rapid decay at `i∞`: `z ↦ exp (-z.im)`. -/
theorem hasRapidDecayAtInfty_exp_neg_im :
    HasRapidDecayAtInfty (fun z : ℍ ↦ Complex.exp (-(z.im : ℂ))) := fun N ↦
  ⟨(N.factorial : ℝ), 1, Nat.cast_nonneg _, one_pos, fun z _ ↦ by
    have hpow := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
      (Real.pow_div_factorial_le_exp z.im z.im_pos.le N)
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_neg, inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos z.im)]
    linarith⟩


end ModularForm

end
