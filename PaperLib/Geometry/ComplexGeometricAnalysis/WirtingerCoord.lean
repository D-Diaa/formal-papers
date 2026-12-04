module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coordinate Wirtinger Partial Derivatives

Holomorphic and antiholomorphic Wirtinger coordinate partial derivatives on open subsets of
$\mathbb{C}^m$ and product domains $\mathbb{C}^n \times \mathbb{C}^N$ under standard Lean axioms:

## Main declarations

* `ComplexGeometry.wirtingerCoordDeriv`, `ComplexGeometry.conjWirtingerCoordDeriv`
* `ComplexGeometry.hasDerivAt_comp_curve_eq_sum_wirtinger`,
  `ComplexGeometry.deriv_comp_curve_eq_sum_wirtinger`
* `ComplexGeometry.wirtinger_conjWirtinger_comm`,
  `ComplexGeometry.conjWirtinger_conjWirtinger_comm`,
  `ComplexGeometry.wirtinger_wirtinger_comm`,
  `ComplexGeometry.wirtinger_prod_comm`,
  `ComplexGeometry.conjWirtinger_prod_comm`
-/

@[expose] public section
noncomputable section

open Complex Filter Finset Set
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace ComplexGeometry

section WirtingerCoord

/-- Unified coordinate Wirtinger operator `(1 / 2) * (∂_{x_α} f + c * ∂_{y_α} f)` specializing to
`∂_α` for `c = -i` and `∂_{\bar α}` for `c = i`. -/
private def dirWirtinger (c : ℂ) {m : ℕ} (f : (Fin m → ℂ) → ℂ) (α : Fin m)
    (x : Fin m → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun t : ℝ ↦ f (x + t • (Pi.single α (1 : ℂ) : Fin m → ℂ))) 0 +
    c * deriv (fun t : ℝ ↦ f (x + t • (Pi.single α Complex.I : Fin m → ℂ))) 0)

/-- Holomorphic Wirtinger coordinate partial derivative
`∂_α f(x) = (1 / 2) * (∂_{x_α} f(x) - i ∂_{y_α} f(x))`. -/
def wirtingerCoordDeriv {m : ℕ} (f : (Fin m → ℂ) → ℂ) (α : Fin m) (x : Fin m → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun t : ℝ ↦ f (x + t • (Pi.single α (1 : ℂ) : Fin m → ℂ))) 0 -
    Complex.I * deriv (fun t : ℝ ↦ f (x + t • (Pi.single α Complex.I : Fin m → ℂ))) 0)

theorem wirtingerCoordDeriv_def {m : ℕ} (f : (Fin m → ℂ) → ℂ) (α : Fin m) (x : Fin m → ℂ) :
    wirtingerCoordDeriv f α x =
      (1 / 2 : ℂ) * (deriv (fun t : ℝ ↦ f (x + t • (Pi.single α (1 : ℂ) : Fin m → ℂ))) 0 -
        Complex.I * deriv (fun t : ℝ ↦ f (x + t • (Pi.single α Complex.I : Fin m → ℂ))) 0) :=
  rfl

/-- Antiholomorphic Wirtinger coordinate partial derivative
`∂_{\bar α} f(x) = (1 / 2) * (∂_{x_α} f(x) + i ∂_{y_α} f(x))`. -/
def conjWirtingerCoordDeriv {m : ℕ} (f : (Fin m → ℂ) → ℂ) (α : Fin m) (x : Fin m → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun t : ℝ ↦ f (x + t • (Pi.single α (1 : ℂ) : Fin m → ℂ))) 0 +
    Complex.I * deriv (fun t : ℝ ↦ f (x + t • (Pi.single α Complex.I : Fin m → ℂ))) 0)

theorem conjWirtingerCoordDeriv_def {m : ℕ} (f : (Fin m → ℂ) → ℂ) (α : Fin m) (x : Fin m → ℂ) :
    conjWirtingerCoordDeriv f α x =
      (1 / 2 : ℂ) * (deriv (fun t : ℝ ↦ f (x + t • (Pi.single α (1 : ℂ) : Fin m → ℂ))) 0 +
        Complex.I * deriv (fun t : ℝ ↦ f (x + t • (Pi.single α Complex.I : Fin m → ℂ))) 0) :=
  rfl

private lemma wirtinger_eq_dir {m : ℕ} (f : (Fin m → ℂ) → ℂ) (α : Fin m) (x : Fin m → ℂ) :
    wirtingerCoordDeriv f α x = dirWirtinger (-Complex.I) f α x := by
  simp only [wirtingerCoordDeriv, dirWirtinger, sub_eq_add_neg, neg_mul]

private lemma conjWirtinger_eq_dir {m : ℕ} (f : (Fin m → ℂ) → ℂ) (α : Fin m) (x : Fin m → ℂ) :
    conjWirtingerCoordDeriv f α x = dirWirtinger Complex.I f α x := rfl

private lemma deriv_line_eq_fderiv {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (v : Fin m → ℂ) :
    deriv (fun t : ℝ ↦ f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    rw [h0]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hline).deriv

private lemma dirWirtinger_eq_fderiv (c : ℂ) {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (α : Fin m) :
    dirWirtinger c f α x =
      (1 / 2 : ℂ) * (fderiv ℝ f x (Pi.single α (1 : ℂ)) +
        c * fderiv ℝ f x (Pi.single α Complex.I)) := by
  rw [dirWirtinger, deriv_line_eq_fderiv hf, deriv_line_eq_fderiv hf]

theorem wirtingerCoordDeriv_eq_fderiv {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (α : Fin m) :
    wirtingerCoordDeriv f α x =
      (1 / 2 : ℂ) * (fderiv ℝ f x (Pi.single α (1 : ℂ)) -
        Complex.I * fderiv ℝ f x (Pi.single α Complex.I)) := by
  rw [wirtinger_eq_dir, dirWirtinger_eq_fderiv _ hf]; ring

theorem conjWirtingerCoordDeriv_eq_fderiv {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (α : Fin m) :
    conjWirtingerCoordDeriv f α x =
      (1 / 2 : ℂ) * (fderiv ℝ f x (Pi.single α (1 : ℂ)) +
        Complex.I * fderiv ℝ f x (Pi.single α Complex.I)) :=
  dirWirtinger_eq_fderiv Complex.I hf α

private lemma dirWirtinger_congr_of_eventuallyEq (c : ℂ) {m : ℕ} {f g : (Fin m → ℂ) → ℂ}
    {x : Fin m → ℂ} (hfg : f =ᶠ[nhds x] g) (α : Fin m) :
    dirWirtinger c f α x = dirWirtinger c g α x := by
  have hline (v : Fin m → ℂ) :
      (fun t : ℝ ↦ f (x + t • v)) =ᶠ[nhds (0 : ℝ)] fun t : ℝ ↦ g (x + t • v) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
    have h0 : x + (0 : ℝ) • v = x := by simp
    exact (hcont.tendsto.mono_right (by rw [h0])).eventually hfg
  rw [dirWirtinger, dirWirtinger, (hline _).deriv_eq, (hline _).deriv_eq]

theorem wirtingerCoordDeriv_congr_of_eventuallyEq {m : ℕ} {f g : (Fin m → ℂ) → ℂ}
    {x : Fin m → ℂ} (hfg : f =ᶠ[nhds x] g) (α : Fin m) :
    wirtingerCoordDeriv f α x = wirtingerCoordDeriv g α x := by
  simpa only [wirtinger_eq_dir] using dirWirtinger_congr_of_eventuallyEq (-Complex.I) hfg α

theorem conjWirtingerCoordDeriv_congr_of_eventuallyEq {m : ℕ} {f g : (Fin m → ℂ) → ℂ}
    {x : Fin m → ℂ} (hfg : f =ᶠ[nhds x] g) (α : Fin m) :
    conjWirtingerCoordDeriv f α x = conjWirtingerCoordDeriv g α x :=
  dirWirtinger_congr_of_eventuallyEq Complex.I hfg α

@[simp]
theorem wirtingerCoordDeriv_const {m : ℕ} (c : ℂ) (α : Fin m) (x : Fin m → ℂ) :
    wirtingerCoordDeriv (fun _ ↦ c) α x = 0 := by
  simp [wirtingerCoordDeriv]

@[simp]
theorem conjWirtingerCoordDeriv_const {m : ℕ} (c : ℂ) (α : Fin m) (x : Fin m → ℂ) :
    conjWirtingerCoordDeriv (fun _ ↦ c) α x = 0 := by
  simp [conjWirtingerCoordDeriv]

theorem wirtingerCoordDeriv_add {m : ℕ} {f g : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin m) :
    wirtingerCoordDeriv (fun w ↦ f w + g w) α x =
      wirtingerCoordDeriv f α x + wirtingerCoordDeriv g α x := by
  simp only [wirtingerCoordDeriv_eq_fderiv (hf.fun_add hg), wirtingerCoordDeriv_eq_fderiv hf,
    wirtingerCoordDeriv_eq_fderiv hg, fderiv_fun_add hf hg, add_apply]; ring

theorem conjWirtingerCoordDeriv_add {m : ℕ} {f g : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin m) :
    conjWirtingerCoordDeriv (fun w ↦ f w + g w) α x =
      conjWirtingerCoordDeriv f α x + conjWirtingerCoordDeriv g α x := by
  simp only [conjWirtingerCoordDeriv_eq_fderiv (hf.fun_add hg),
    conjWirtingerCoordDeriv_eq_fderiv hf, conjWirtingerCoordDeriv_eq_fderiv hg,
    fderiv_fun_add hf hg, add_apply]; ring

theorem wirtingerCoordDeriv_smul {m : ℕ} (c : ℂ) {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (α : Fin m) :
    wirtingerCoordDeriv (fun w ↦ c * f w) α x = c * wirtingerCoordDeriv f α x := by
  have hcm : DifferentiableAt ℝ (fun w ↦ c * f w) x := (differentiableAt_const c).fun_mul hf
  have hfd (v : Fin m → ℂ) : fderiv ℝ (fun w ↦ c * f w) x v = c * fderiv ℝ f x v := by
    have h := ((ContinuousLinearMap.lsmul ℂ ℂ c |>.restrictScalars ℝ).hasFDerivAt.comp x
      hf.hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun L ↦ L v) h
  simp only [wirtingerCoordDeriv_eq_fderiv hcm, wirtingerCoordDeriv_eq_fderiv hf, hfd]; ring

theorem conjWirtingerCoordDeriv_smul {m : ℕ} (c : ℂ) {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (α : Fin m) :
    conjWirtingerCoordDeriv (fun w ↦ c * f w) α x = c * conjWirtingerCoordDeriv f α x := by
  have hcm : DifferentiableAt ℝ (fun w ↦ c * f w) x := (differentiableAt_const c).fun_mul hf
  have hfd (v : Fin m → ℂ) : fderiv ℝ (fun w ↦ c * f w) x v = c * fderiv ℝ f x v := by
    have h := ((ContinuousLinearMap.lsmul ℂ ℂ c |>.restrictScalars ℝ).hasFDerivAt.comp x
      hf.hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun L ↦ L v) h
  simp only [conjWirtingerCoordDeriv_eq_fderiv hcm, conjWirtingerCoordDeriv_eq_fderiv hf, hfd]; ring

theorem wirtingerCoordDeriv_neg {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (α : Fin m) :
    wirtingerCoordDeriv (fun w ↦ -f w) α x = -wirtingerCoordDeriv f α x := by
  have heq : (fun w ↦ -f w) = fun w ↦ (-1 : ℂ) * f w := by ext w; ring
  rw [heq, wirtingerCoordDeriv_smul (-1 : ℂ) hf α]; ring

theorem conjWirtingerCoordDeriv_neg {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (α : Fin m) :
    conjWirtingerCoordDeriv (fun w ↦ -f w) α x = -conjWirtingerCoordDeriv f α x := by
  have heq : (fun w ↦ -f w) = fun w ↦ (-1 : ℂ) * f w := by ext w; ring
  rw [heq, conjWirtingerCoordDeriv_smul (-1 : ℂ) hf α]; ring

theorem wirtingerCoordDeriv_sub {m : ℕ} {f g : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin m) :
    wirtingerCoordDeriv (fun w ↦ f w - g w) α x =
      wirtingerCoordDeriv f α x - wirtingerCoordDeriv g α x := by
  have hneg : (-g : (Fin m → ℂ) → ℂ) = fun w ↦ -g w := rfl
  change wirtingerCoordDeriv (fun w ↦ f w + (-g) w) α x = _
  rw [wirtingerCoordDeriv_add hf hg.neg α, hneg, wirtingerCoordDeriv_neg hg α]; ring

theorem conjWirtingerCoordDeriv_sub {m : ℕ} {f g : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin m) :
    conjWirtingerCoordDeriv (fun w ↦ f w - g w) α x =
      conjWirtingerCoordDeriv f α x - conjWirtingerCoordDeriv g α x := by
  have hneg : (-g : (Fin m → ℂ) → ℂ) = fun w ↦ -g w := rfl
  change conjWirtingerCoordDeriv (fun w ↦ f w + (-g) w) α x = _
  rw [conjWirtingerCoordDeriv_add hf hg.neg α, hneg, conjWirtingerCoordDeriv_neg hg α]; ring

theorem wirtingerCoordDeriv_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    {f : ι → (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (α : Fin m) :
    wirtingerCoordDeriv (fun w ↦ ∑ i ∈ s, f i w) α x =
      ∑ i ∈ s, wirtingerCoordDeriv (f i) α x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [wirtingerCoordDeriv_add (hf a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) α,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem conjWirtingerCoordDeriv_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    {f : ι → (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (α : Fin m) :
    conjWirtingerCoordDeriv (fun w ↦ ∑ i ∈ s, f i w) α x =
      ∑ i ∈ s, conjWirtingerCoordDeriv (f i) α x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [conjWirtingerCoordDeriv_add (hf a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) α,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem wirtingerCoordDeriv_mul {m : ℕ} {f g : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin m) :
    wirtingerCoordDeriv (fun w ↦ f w * g w) α x =
      wirtingerCoordDeriv f α x * g x + f x * wirtingerCoordDeriv g α x := by
  simp only [wirtingerCoordDeriv_eq_fderiv (hf.fun_mul hg), wirtingerCoordDeriv_eq_fderiv hf,
    wirtingerCoordDeriv_eq_fderiv hg, fderiv_fun_mul hf hg, add_apply, smul_apply,
    smul_eq_mul]; ring

theorem conjWirtingerCoordDeriv_mul {m : ℕ} {f g : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin m) :
    conjWirtingerCoordDeriv (fun w ↦ f w * g w) α x =
      conjWirtingerCoordDeriv f α x * g x + f x * conjWirtingerCoordDeriv g α x := by
  simp only [conjWirtingerCoordDeriv_eq_fderiv (hf.fun_mul hg),
    conjWirtingerCoordDeriv_eq_fderiv hf, conjWirtingerCoordDeriv_eq_fderiv hg,
    fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

theorem star_wirtingerCoordDeriv {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hf : DifferentiableAt ℝ f x) (α : Fin m) :
    star (wirtingerCoordDeriv f α x) =
      conjWirtingerCoordDeriv (fun w ↦ star (f w)) α x := by
  have hfd (v : Fin m → ℂ) : fderiv ℝ (fun w ↦ star (f w)) x v = star (fderiv ℝ f x v) := by
    have h := (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ |>.hasFDerivAt.comp x
      hf.hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun L ↦ L v) h
  rw [wirtingerCoordDeriv_eq_fderiv hf, conjWirtingerCoordDeriv_eq_fderiv hf.star]
  simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.star_def, Complex.conj_I]
  change (1 / 2 : ℂ) * (star (fderiv ℝ f x (Pi.single α 1)) -
      -Complex.I * star (fderiv ℝ f x (Pi.single α Complex.I))) =
    (1 / 2 : ℂ) * (fderiv ℝ (fun w ↦ star (f w)) x (Pi.single α 1) +
      Complex.I * fderiv ℝ (fun w ↦ star (f w)) x (Pi.single α Complex.I))
  rw [hfd, hfd]; ring

theorem star_wirtingerCoordDeriv_ofReal {m : ℕ} {φ : (Fin m → ℂ) → ℝ} {x : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ x) (α : Fin m) :
    star (wirtingerCoordDeriv (fun w ↦ (φ w : ℂ)) α x) =
      conjWirtingerCoordDeriv (fun w ↦ (φ w : ℂ)) α x := by
  have hφc : DifferentiableAt ℝ (fun w ↦ (φ w : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hφ
  rw [star_wirtingerCoordDeriv hφc α]
  congr 1; ext w; exact Complex.conj_ofReal (φ w)

private lemma fderiv_ofReal_log {m : ℕ} {φ : (Fin m → ℂ) → ℝ} {x : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ x) (hpos : 0 < φ x) (v : Fin m → ℂ) :
    fderiv ℝ (fun w ↦ (Real.log (φ w) : ℂ)) x v =
      ((φ x : ℂ))⁻¹ * fderiv ℝ (fun w ↦ (φ w : ℂ)) x v := by
  have hlog : DifferentiableAt ℝ (fun w ↦ Real.log (φ w)) x :=
    (Real.differentiableAt_log hpos.ne').comp x hφ
  have h1 := ((Real.hasDerivAt_log hpos.ne').hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun w ↦ Real.log (φ w)) x v = (φ x)⁻¹ * fderiv ℝ φ x v := by
    simpa [Function.comp_def, mul_comm] using congrArg (fun L ↦ L v) h1
  have h3v : fderiv ℝ (fun w ↦ (Real.log (φ w) : ℂ)) x v =
      (fderiv ℝ (fun w ↦ Real.log (φ w)) x v : ℂ) := by
    simpa [Function.comp_def] using
      congrArg (fun L ↦ L v) (Complex.ofRealCLM.hasFDerivAt.comp x hlog.hasFDerivAt).fderiv
  have h4v : fderiv ℝ (fun w ↦ (φ w : ℂ)) x v = (fderiv ℝ φ x v : ℂ) := by
    simpa [Function.comp_def] using
      congrArg (fun L ↦ L v) (Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  rw [h3v, h4v, h2, Complex.ofReal_mul, Complex.ofReal_inv]

theorem wirtingerCoordDeriv_ofReal_log {m : ℕ} {φ : (Fin m → ℂ) → ℝ} {x : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ x) (hpos : 0 < φ x) (α : Fin m) :
    wirtingerCoordDeriv (fun w ↦ (Real.log (φ w) : ℂ)) α x =
      ((φ x : ℂ))⁻¹ * wirtingerCoordDeriv (fun w ↦ (φ w : ℂ)) α x := by
  have hlog : DifferentiableAt ℝ (fun w ↦ (Real.log (φ w) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x ((Real.differentiableAt_log hpos.ne').comp x hφ)
  have hφc : DifferentiableAt ℝ (fun w ↦ (φ w : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hφ
  rw [wirtingerCoordDeriv_eq_fderiv hlog α, wirtingerCoordDeriv_eq_fderiv hφc α]
  simp only [fderiv_ofReal_log hφ hpos]; ring

theorem conjWirtingerCoordDeriv_ofReal_log {m : ℕ} {φ : (Fin m → ℂ) → ℝ} {x : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ x) (hpos : 0 < φ x) (α : Fin m) :
    conjWirtingerCoordDeriv (fun w ↦ (Real.log (φ w) : ℂ)) α x =
      ((φ x : ℂ))⁻¹ * conjWirtingerCoordDeriv (fun w ↦ (φ w : ℂ)) α x := by
  have hlog : DifferentiableAt ℝ (fun w ↦ (Real.log (φ w) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x ((Real.differentiableAt_log hpos.ne').comp x hφ)
  have hφc : DifferentiableAt ℝ (fun w ↦ (φ w : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hφ
  rw [conjWirtingerCoordDeriv_eq_fderiv hlog α, conjWirtingerCoordDeriv_eq_fderiv hφc α]
  simp only [fderiv_ofReal_log hφ hpos]; ring

/-- Real-parameter curve chain rule expressing `(f ∘ u)'(t)` in Wirtinger coordinates. -/
theorem hasDerivAt_comp_curve_eq_sum_wirtinger {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {u : ℝ → Fin n → ℂ} {u' : Fin n → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (u t)) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun r ↦ f (u r))
      (∑ α : Fin n, (wirtingerCoordDeriv f α (u t) * u' α +
        conjWirtingerCoordDeriv f α (u t) * star (u' α))) t := by
  have hcomp : HasDerivAt (fun r ↦ f (u r)) (fderiv ℝ f (u t) u') t :=
    hf.hasFDerivAt.comp_hasDerivAt t hu
  have hdecomp : u' = ∑ α : Fin n,
      ((u' α).re • (Pi.single α (1 : ℂ) : Fin n → ℂ) +
        (u' α).im • (Pi.single α Complex.I : Fin n → ℂ)) := by
    ext β
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Complex.real_smul]
    rw [Finset.sum_eq_single β]
    · simp only [↓reduceIte, mul_one]; exact (Complex.re_add_im (u' β)).symm
    · intro α _ hα; simp [Ne.symm hα]
    · intro h; exact (h (Finset.mem_univ β)).elim
  have hval : fderiv ℝ f (u t) u' =
      ∑ α : Fin n, (wirtingerCoordDeriv f α (u t) * u' α +
        conjWirtingerCoordDeriv f α (u t) * star (u' α)) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_add, (fderiv ℝ f (u t)).map_smul, (fderiv ℝ f (u t)).map_smul]
    simp only [wirtingerCoordDeriv_eq_fderiv hf, conjWirtingerCoordDeriv_eq_fderiv hf,
      Complex.real_smul, Complex.star_def]
    set a : ℝ := (u' α).re
    set b : ℝ := (u' α).im
    have hconj : starRingEnd ℂ (u' α) = (a : ℂ) - (b : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [a, b]
    have hself : u' α = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im (u' α)).symm
    rw [hconj, hself]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rwa [hval] at hcomp

/-- Real-parameter curve chain rule for `deriv (fun r ↦ f (u r)) t`. -/
theorem deriv_comp_curve_eq_sum_wirtinger {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {u : ℝ → Fin n → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (u t)) (hu : DifferentiableAt ℝ u t) :
    deriv (fun r ↦ f (u r)) t =
      ∑ α : Fin n, (wirtingerCoordDeriv f α (u t) * deriv (fun r ↦ u r α) t +
        conjWirtingerCoordDeriv f α (u t) * star (deriv (fun r ↦ u r α) t)) := by
  have hcomp (α : Fin n) : deriv (fun r ↦ u r α) t = deriv u t α := by
    let projα : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) α
    exact (projα.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv
  simp only [hcomp]
  exact (hasDerivAt_comp_curve_eq_sum_wirtinger hf hu.hasDerivAt).deriv

private lemma contDiffAt_dirWirtinger (c : ℂ) {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    {k : ℕ∞ω} (hf : ContDiffAt ℝ (k + 1) f x) (α : Fin m) :
    ContDiffAt ℝ k (fun w ↦ dirWirtinger c f α w) x := by
  have hdiff : ∀ᶠ w in nhds x, DifferentiableAt ℝ f w :=
    ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp)).mono fun w hw ↦
      hw.differentiableAt one_ne_zero
  have hev : (fun w ↦ dirWirtinger c f α w) =ᶠ[nhds x]
      fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w (Pi.single α (1 : ℂ)) +
        c * fderiv ℝ f w (Pi.single α Complex.I)) :=
    hdiff.mono fun w hw ↦ dirWirtinger_eq_fderiv c hw α
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hd : ContDiffAt ℝ k (fderiv ℝ f) x := hf.fderiv_right le_rfl
  exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))

theorem contDiffAt_wirtingerCoordDeriv {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    {k : ℕ∞ω} (hf : ContDiffAt ℝ (k + 1) f x) (α : Fin m) :
    ContDiffAt ℝ k (fun w ↦ wirtingerCoordDeriv f α w) x := by
  simpa only [wirtinger_eq_dir] using contDiffAt_dirWirtinger (-Complex.I) hf α

theorem contDiffAt_conjWirtingerCoordDeriv {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    {k : ℕ∞ω} (hf : ContDiffAt ℝ (k + 1) f x) (α : Fin m) :
    ContDiffAt ℝ k (fun w ↦ conjWirtingerCoordDeriv f α w) x :=
  contDiffAt_dirWirtinger Complex.I hf α

theorem contDiffOn_wirtingerCoordDeriv {m : ℕ} {U : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    {k : ℕ∞ω} (hf : ContDiffOn ℝ (k + 1) f U) (hU : IsOpen U) (α : Fin m) :
    ContDiffOn ℝ k (fun w ↦ wirtingerCoordDeriv f α w) U := fun _ hx ↦
  (contDiffAt_wirtingerCoordDeriv (hf.contDiffAt (hU.mem_nhds hx)) α).contDiffWithinAt

theorem contDiffOn_conjWirtingerCoordDeriv {m : ℕ} {U : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    {k : ℕ∞ω} (hf : ContDiffOn ℝ (k + 1) f U) (hU : IsOpen U) (α : Fin m) :
    ContDiffOn ℝ k (fun w ↦ conjWirtingerCoordDeriv f α w) U := fun _ hx ↦
  (contDiffAt_conjWirtingerCoordDeriv (hf.contDiffAt (hU.mem_nhds hx)) α).contDiffWithinAt

private lemma snd_dir_deriv_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w v) x u = fderiv ℝ (fun w ↦ fderiv ℝ f w u) x v := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have h2 (a b : E) :
      fderiv ℝ (fun w ↦ fderiv ℝ f w b) x a = fderiv ℝ (fderiv ℝ f) x a b := by
    have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hL : HasFDerivAt (fun w ↦ (ContinuousLinearMap.apply ℝ ℂ b) (fderiv ℝ f w))
        ((ContinuousLinearMap.apply ℝ ℂ b).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ b).hasFDerivAt.comp x hD.hasFDerivAt
    exact congrArg (fun L ↦ L a) hL.fderiv
  rw [h2 u v, h2 v u]
  exact hsymm.eq u v

private lemma dirWirtinger_comm (c₁ c₂ : ℂ) {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → ℂ} (hf : ContDiffOn ℝ 2 f U) {x : Fin m → ℂ} (hx : x ∈ U)
    (α β : Fin m) :
    dirWirtinger c₁ (fun w ↦ dirWirtinger c₂ f β w) α x =
      dirWirtinger c₂ (fun w ↦ dirWirtinger c₁ f α w) β x := by
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hdd (v : Fin m → ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) x :=
    ((hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hdiff_ev : ∀ᶠ w in nhds x, DifferentiableAt ℝ f w :=
    ((hfx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
      fun w hw ↦ hw.differentiableAt one_ne_zero
  have hev (c : ℂ) (γ : Fin m) : (fun w ↦ dirWirtinger c f γ w) =ᶠ[nhds x]
      fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w (Pi.single γ (1 : ℂ)) +
        c * fderiv ℝ f w (Pi.single γ Complex.I)) :=
    hdiff_ev.mono fun w hw ↦ dirWirtinger_eq_fderiv c hw γ
  rw [dirWirtinger_congr_of_eventuallyEq c₁ (hev c₂ β) α,
    dirWirtinger_congr_of_eventuallyEq c₂ (hev c₁ α) β]
  have hd (c : ℂ) (γ : Fin m) : DifferentiableAt ℝ
      (fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w (Pi.single γ (1 : ℂ)) +
        c * fderiv ℝ f w (Pi.single γ Complex.I))) x :=
    (differentiableAt_const _).fun_mul
      ((hdd _).fun_add ((differentiableAt_const _).fun_mul (hdd _)))
  rw [dirWirtinger_eq_fderiv c₁ (hd c₂ β) α, dirWirtinger_eq_fderiv c₂ (hd c₁ α) β]
  have hfd (c : ℂ) (γ : Fin m) (u : Fin m → ℂ) :
      fderiv ℝ (fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w (Pi.single γ (1 : ℂ)) +
        c * fderiv ℝ f w (Pi.single γ Complex.I))) x u =
      (1 / 2 : ℂ) * (fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single γ (1 : ℂ))) x u +
        c * fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single γ Complex.I)) x u) := by
    have hL : HasFDerivAt
        (fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w (Pi.single γ (1 : ℂ)) +
          c * fderiv ℝ f w (Pi.single γ Complex.I)))
        ((ContinuousLinearMap.lsmul ℂ ℂ (1 / 2 : ℂ)).restrictScalars ℝ |>.comp
          ((fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single γ (1 : ℂ))) x) +
            ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ |>.comp
              (fderiv ℝ (fun w ↦ fderiv ℝ f w (Pi.single γ Complex.I)) x)))) x :=
      ((ContinuousLinearMap.lsmul ℂ ℂ (1 / 2 : ℂ)).restrictScalars ℝ).hasFDerivAt.comp x
        ((hdd _).hasFDerivAt.fun_add
          (((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).hasFDerivAt.comp x
            (hdd _).hasFDerivAt))
    have hLu := congrArg (fun L ↦ L u) hL.fderiv
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply,
      smul_eq_mul] at hLu
    exact hLu
  simp only [hfd,
    snd_dir_deriv_symm hfx (Pi.single α (1 : ℂ)) (Pi.single β (1 : ℂ)),
    snd_dir_deriv_symm hfx (Pi.single α Complex.I) (Pi.single β (1 : ℂ)),
    snd_dir_deriv_symm hfx (Pi.single α (1 : ℂ)) (Pi.single β Complex.I),
    snd_dir_deriv_symm hfx (Pi.single α Complex.I) (Pi.single β Complex.I)]
  ring

/-- Schwarz commutativity `∂_α ∂_{\bar β} f = ∂_{\bar β} ∂_α f` for `C²` functions on open sets. -/
theorem wirtinger_conjWirtinger_comm {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → ℂ} (hf : ContDiffOn ℝ 2 f U) {x : Fin m → ℂ} (hx : x ∈ U)
    (α β : Fin m) :
    wirtingerCoordDeriv (fun w ↦ conjWirtingerCoordDeriv f β w) α x =
      conjWirtingerCoordDeriv (fun w ↦ wirtingerCoordDeriv f α w) β x := by
  simpa only [wirtinger_eq_dir, conjWirtinger_eq_dir] using
    dirWirtinger_comm (-Complex.I) Complex.I hU hf hx α β

/-- Schwarz commutativity `∂_{\bar α} ∂_{\bar β} f = ∂_{\bar β} ∂_{\bar α} f` for `C²`
functions on open sets. -/
theorem conjWirtinger_conjWirtinger_comm {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → ℂ} (hf : ContDiffOn ℝ 2 f U) {x : Fin m → ℂ} (hx : x ∈ U)
    (α β : Fin m) :
    conjWirtingerCoordDeriv (fun w ↦ conjWirtingerCoordDeriv f β w) α x =
      conjWirtingerCoordDeriv (fun w ↦ conjWirtingerCoordDeriv f α w) β x :=
  dirWirtinger_comm Complex.I Complex.I hU hf hx α β

/-- Schwarz commutativity `∂_α ∂_β f = ∂_β ∂_α f` for `C²` functions on open sets. -/
theorem wirtinger_wirtinger_comm {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → ℂ} (hf : ContDiffOn ℝ 2 f U) {x : Fin m → ℂ} (hx : x ∈ U)
    (α β : Fin m) :
    wirtingerCoordDeriv (fun w ↦ wirtingerCoordDeriv f β w) α x =
      wirtingerCoordDeriv (fun w ↦ wirtingerCoordDeriv f α w) β x := by
  simpa only [wirtinger_eq_dir] using
    dirWirtinger_comm (-Complex.I) (-Complex.I) hU hf hx α β

private lemma fderiv_apply_right_eq_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {G : E₁ × E₂ → ℂ} {w : E₁} {y : E₂}
    (hG : DifferentiableAt ℝ G (w, y)) (v : E₂) :
    fderiv ℝ (fun s ↦ G (w, s)) y v = fderiv ℝ G (w, y) (0, v) := by
  have hmk : HasFDerivAt (fun s : E₂ ↦ (w, s)) (ContinuousLinearMap.inr ℝ E₁ E₂) y :=
    hasFDerivAt_prodMk_right w y
  have h1 : fderiv ℝ (fun s ↦ G (w, s)) y =
      (fderiv ℝ G (w, y)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) :=
    (hG.hasFDerivAt.comp y hmk).fderiv
  simpa using congrArg (fun L : E₂ →L[ℝ] ℂ ↦ L v) h1

private lemma fderiv_apply_left_eq_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {G : E₁ × E₂ → ℂ} {x : E₁} {s : E₂}
    (hG : DifferentiableAt ℝ G (x, s)) (u : E₁) :
    fderiv ℝ (fun w ↦ G (w, s)) x u = fderiv ℝ G (x, s) (u, 0) := by
  have hmk : HasFDerivAt (fun w : E₁ ↦ (w, s)) (ContinuousLinearMap.inl ℝ E₁ E₂) x :=
    hasFDerivAt_prodMk_left x s
  have h1 : fderiv ℝ (fun w ↦ G (w, s)) x =
      (fderiv ℝ G (x, s)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) :=
    (hG.hasFDerivAt.comp x hmk).fderiv
  simpa using congrArg (fun L : E₁ →L[ℝ] ℂ ↦ L u) h1

private lemma prod_dir_deriv_symm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ → E₂ → ℂ} {x : E₁} {y : E₂}
    (hF : ContDiffAt ℝ 2 (fun p : E₁ × E₂ ↦ F p.1 p.2) (x, y)) (u : E₁) (v : E₂) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun s ↦ F w s) y v) x u =
      fderiv ℝ (fun s ↦ fderiv ℝ (fun w ↦ F w s) x u) y v := by
  let G : E₁ × E₂ → ℂ := fun p ↦ F p.1 p.2
  have h1 : ∀ᶠ w in nhds x, fderiv ℝ (fun s ↦ F w s) y v = fderiv ℝ G (w, y) (0, v) := by
    have hc : ContinuousAt (fun w ↦ (w, y)) x := by fun_prop
    have hev := (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
    exact ((hc.tendsto.eventually hev).mono fun w hw ↦
      hw.differentiableAt one_ne_zero).mono fun w hw ↦ fderiv_apply_right_eq_prod hw v
  have h2 : ∀ᶠ s in nhds y, fderiv ℝ (fun w ↦ F w s) x u = fderiv ℝ G (x, s) (u, 0) := by
    have hc : ContinuousAt (fun s ↦ (x, s)) y := by fun_prop
    have hev := (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
    exact ((hc.tendsto.eventually hev).mono fun s hs ↦
      hs.differentiableAt one_ne_zero).mono fun s hs ↦ fderiv_apply_left_eq_prod hs u
  rw [Filter.EventuallyEq.fderiv_eq h1, Filter.EventuallyEq.fderiv_eq h2]
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (x, y) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL : fderiv ℝ (fun w ↦ fderiv ℝ G (w, y) (0, v)) x u =
      fderiv ℝ (fun p ↦ fderiv ℝ G p (0, v)) (x, y) (u, 0) := by
    have hA : HasFDerivAt (fun p : E₁ × E₂ ↦ (ContinuousLinearMap.apply ℝ ℂ (0, v)) (fderiv ℝ G p))
        ((ContinuousLinearMap.apply ℝ ℂ (0, v)).comp (fderiv ℝ (fderiv ℝ G) (x, y))) (x, y) :=
      (ContinuousLinearMap.apply ℝ ℂ (0, v)).hasFDerivAt.comp (x, y) hD.hasFDerivAt
    have hcx : HasFDerivAt (fun w : E₁ ↦ (w, y)) (ContinuousLinearMap.inl ℝ E₁ E₂) x :=
      hasFDerivAt_prodMk_left x y
    exact (congrArg (fun L : E₁ →L[ℝ] ℂ ↦ L u) (hA.comp x hcx).fderiv).trans
      (congrArg (fun L : E₁ × E₂ →L[ℝ] ℂ ↦ L (u, 0)) hA.fderiv.symm)
  have hR : fderiv ℝ (fun s ↦ fderiv ℝ G (x, s) (u, 0)) y v =
      fderiv ℝ (fun p ↦ fderiv ℝ G p (u, 0)) (x, y) (0, v) := by
    have hA : HasFDerivAt (fun p : E₁ × E₂ ↦ (ContinuousLinearMap.apply ℝ ℂ (u, 0)) (fderiv ℝ G p))
        ((ContinuousLinearMap.apply ℝ ℂ (u, 0)).comp (fderiv ℝ (fderiv ℝ G) (x, y))) (x, y) :=
      (ContinuousLinearMap.apply ℝ ℂ (u, 0)).hasFDerivAt.comp (x, y) hD.hasFDerivAt
    have hcy : HasFDerivAt (fun s : E₂ ↦ (x, s)) (ContinuousLinearMap.inr ℝ E₁ E₂) y :=
      hasFDerivAt_prodMk_right x y
    exact (congrArg (fun L : E₂ →L[ℝ] ℂ ↦ L v) (hA.comp y hcy).fderiv).trans
      (congrArg (fun L : E₁ × E₂ →L[ℝ] ℂ ↦ L (0, v)) hA.fderiv.symm)
  rw [hL, hR]
  exact snd_dir_deriv_symm hF (u, 0) (0, v)

private lemma dirWirtinger_prod_comm (c₁ c₂ : ℂ) {n N : ℕ}
    {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    {F : (Fin n → ℂ) → (Fin N → ℂ) → ℂ}
    (hF : ContDiffOn ℝ 2 (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ F p.1 p.2) (U ×ˢ V))
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (α : Fin n) (i : Fin N) :
    dirWirtinger c₁ (fun w ↦ dirWirtinger c₂ (fun s' ↦ F w s') i s) α z =
      dirWirtinger c₂ (fun s' ↦ dirWirtinger c₁ (fun w ↦ F w s') α z) i s := by
  let G : (Fin n → ℂ) × (Fin N → ℂ) → ℂ := fun p ↦ F p.1 p.2
  have hFzs : ContDiffAt ℝ 2 G (z, s) := hF.contDiffAt ((hU.prod hV).mem_nhds ⟨hz, hs⟩)
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (z, s) :=
    (hFzs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 (v : Fin N → ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ (fun s' ↦ F w s') s v) z := by
    have heq : (fun w ↦ fderiv ℝ (fun s' ↦ F w s') s v) =ᶠ[nhds z]
        fun w ↦ fderiv ℝ G (w, s) (0, v) := by
      have hc : ContinuousAt (fun w ↦ (w, s)) z := by fun_prop
      have hev := (hFzs.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
      exact ((hc.tendsto.eventually hev).mono fun w hw ↦
        hw.differentiableAt one_ne_zero).mono fun w hw ↦ fderiv_apply_right_eq_prod hw v
    have hmk : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ (w, s)) z :=
      differentiableAt_id.prodMk (differentiableAt_const s)
    have hcomp : DifferentiableAt ℝ
        (fun w : Fin n → ℂ ↦ (ContinuousLinearMap.apply ℝ ℂ (0, v)) (fderiv ℝ G (w, s))) z :=
      ((ContinuousLinearMap.apply ℝ ℂ (0, v)).hasFDerivAt.comp z
        (hD.hasFDerivAt.comp z hmk.hasFDerivAt)).differentiableAt
    exact hcomp.congr_of_eventuallyEq heq
  have hd2 (u : Fin n → ℂ) : DifferentiableAt ℝ (fun s' ↦ fderiv ℝ (fun w ↦ F w s') z u) s := by
    have heq : (fun s' ↦ fderiv ℝ (fun w ↦ F w s') z u) =ᶠ[nhds s]
        fun s' ↦ fderiv ℝ G (z, s') (u, 0) := by
      have hc : ContinuousAt (fun s' ↦ (z, s')) s := by fun_prop
      have hev := (hFzs.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
      exact ((hc.tendsto.eventually hev).mono fun s' hs' ↦
        hs'.differentiableAt one_ne_zero).mono fun s' hs' ↦ fderiv_apply_left_eq_prod hs' u
    have hmk : DifferentiableAt ℝ (fun s' : Fin N → ℂ ↦ (z, s')) s :=
      (differentiableAt_const z).prodMk differentiableAt_id
    have hcomp : DifferentiableAt ℝ
        (fun s' : Fin N → ℂ ↦ (ContinuousLinearMap.apply ℝ ℂ (u, 0)) (fderiv ℝ G (z, s'))) s :=
      ((ContinuousLinearMap.apply ℝ ℂ (u, 0)).hasFDerivAt.comp s
        (hD.hasFDerivAt.comp s hmk.hasFDerivAt)).differentiableAt
    exact hcomp.congr_of_eventuallyEq heq
  have hev1 : (fun w ↦ dirWirtinger c₂ (fun s' ↦ F w s') i s) =ᶠ[nhds z]
      fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ (fun s' ↦ F w s') s (Pi.single i (1 : ℂ)) +
        c₂ * fderiv ℝ (fun s' ↦ F w s') s (Pi.single i Complex.I)) := by
    have hc : ContinuousAt (fun w ↦ (w, s)) z := by fun_prop
    have hev := (hFzs.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
    refine (hc.tendsto.eventually hev).mono fun w hw ↦ ?_
    have hmk : DifferentiableAt ℝ (fun s' : Fin N → ℂ ↦ (w, s')) s :=
      (differentiableAt_const w).prodMk differentiableAt_id
    exact dirWirtinger_eq_fderiv c₂ ((hw.differentiableAt one_ne_zero).comp s hmk) i
  have hev2 : (fun s' ↦ dirWirtinger c₁ (fun w ↦ F w s') α z) =ᶠ[nhds s]
      fun s' ↦ (1 / 2 : ℂ) * (fderiv ℝ (fun w ↦ F w s') z (Pi.single α (1 : ℂ)) +
        c₁ * fderiv ℝ (fun w ↦ F w s') z (Pi.single α Complex.I)) := by
    have hc : ContinuousAt (fun s' ↦ (z, s')) s := by fun_prop
    have hev := (hFzs.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
    refine (hc.tendsto.eventually hev).mono fun s' hs' ↦ ?_
    have hmk : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ (w, s')) z :=
      differentiableAt_id.prodMk (differentiableAt_const s')
    exact dirWirtinger_eq_fderiv c₁ ((hs'.differentiableAt one_ne_zero).comp z hmk) α
  rw [dirWirtinger_congr_of_eventuallyEq c₁ hev1 α,
    dirWirtinger_congr_of_eventuallyEq c₂ hev2 i]
  have h1 : DifferentiableAt ℝ
      (fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ (fun s' ↦ F w s') s (Pi.single i (1 : ℂ)) +
        c₂ * fderiv ℝ (fun s' ↦ F w s') s (Pi.single i Complex.I))) z :=
    (differentiableAt_const _).fun_mul
      ((hd1 _).fun_add ((differentiableAt_const _).fun_mul (hd1 _)))
  have h2 : DifferentiableAt ℝ
      (fun s' ↦ (1 / 2 : ℂ) * (fderiv ℝ (fun w ↦ F w s') z (Pi.single α (1 : ℂ)) +
        c₁ * fderiv ℝ (fun w ↦ F w s') z (Pi.single α Complex.I))) s :=
    (differentiableAt_const _).fun_mul
      ((hd2 _).fun_add ((differentiableAt_const _).fun_mul (hd2 _)))
  rw [dirWirtinger_eq_fderiv c₁ h1 α, dirWirtinger_eq_fderiv c₂ h2 i]
  have hfd1 (u : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ (fun s' ↦ F w s') s (Pi.single i (1 : ℂ)) +
        c₂ * fderiv ℝ (fun s' ↦ F w s') s (Pi.single i Complex.I))) z u =
      (1 / 2 : ℂ) * (fderiv ℝ (fun w ↦ fderiv ℝ (fun s' ↦ F w s') s (Pi.single i (1 : ℂ))) z u +
        c₂ * fderiv ℝ (fun w ↦ fderiv ℝ (fun s' ↦ F w s') s (Pi.single i Complex.I)) z u) := by
    have hL : HasFDerivAt
        (fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ (fun s' ↦ F w s') s (Pi.single i (1 : ℂ)) +
          c₂ * fderiv ℝ (fun s' ↦ F w s') s (Pi.single i Complex.I)))
        ((ContinuousLinearMap.lsmul ℂ ℂ (1 / 2 : ℂ)).restrictScalars ℝ |>.comp
          ((fderiv ℝ (fun w ↦ fderiv ℝ (fun s' ↦ F w s') s (Pi.single i (1 : ℂ))) z) +
            ((ContinuousLinearMap.lsmul ℂ ℂ c₂).restrictScalars ℝ |>.comp
              (fderiv ℝ (fun w ↦ fderiv ℝ (fun s' ↦ F w s') s (Pi.single i Complex.I)) z)))) z :=
      ((ContinuousLinearMap.lsmul ℂ ℂ (1 / 2 : ℂ)).restrictScalars ℝ).hasFDerivAt.comp z
        ((hd1 _).hasFDerivAt.fun_add
          (((ContinuousLinearMap.lsmul ℂ ℂ c₂).restrictScalars ℝ).hasFDerivAt.comp z
            (hd1 _).hasFDerivAt))
    have hLu := congrArg (fun L ↦ L u) hL.fderiv
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply,
      smul_eq_mul] at hLu
    exact hLu
  have hfd2 (v : Fin N → ℂ) :
      fderiv ℝ (fun s' ↦ (1 / 2 : ℂ) * (fderiv ℝ (fun w ↦ F w s') z (Pi.single α (1 : ℂ)) +
        c₁ * fderiv ℝ (fun w ↦ F w s') z (Pi.single α Complex.I))) s v =
      (1 / 2 : ℂ) * (fderiv ℝ (fun s' ↦ fderiv ℝ (fun w ↦ F w s') z (Pi.single α (1 : ℂ))) s v +
        c₁ * fderiv ℝ (fun s' ↦ fderiv ℝ (fun w ↦ F w s') z (Pi.single α Complex.I)) s v) := by
    have hL : HasFDerivAt
        (fun s' ↦ (1 / 2 : ℂ) * (fderiv ℝ (fun w ↦ F w s') z (Pi.single α (1 : ℂ)) +
          c₁ * fderiv ℝ (fun w ↦ F w s') z (Pi.single α Complex.I)))
        ((ContinuousLinearMap.lsmul ℂ ℂ (1 / 2 : ℂ)).restrictScalars ℝ |>.comp
          ((fderiv ℝ (fun s' ↦ fderiv ℝ (fun w ↦ F w s') z (Pi.single α (1 : ℂ))) s) +
            ((ContinuousLinearMap.lsmul ℂ ℂ c₁).restrictScalars ℝ |>.comp
              (fderiv ℝ (fun s' ↦ fderiv ℝ (fun w ↦ F w s') z (Pi.single α Complex.I)) s)))) s :=
      ((ContinuousLinearMap.lsmul ℂ ℂ (1 / 2 : ℂ)).restrictScalars ℝ).hasFDerivAt.comp s
        ((hd2 _).hasFDerivAt.fun_add
          (((ContinuousLinearMap.lsmul ℂ ℂ c₁).restrictScalars ℝ).hasFDerivAt.comp s
            (hd2 _).hasFDerivAt))
    have hLv := congrArg (fun L ↦ L v) hL.fderiv
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply,
      smul_eq_mul] at hLv
    exact hLv
  simp only [hfd1, hfd2,
    prod_dir_deriv_symm hFzs (Pi.single α (1 : ℂ)) (Pi.single i (1 : ℂ)),
    prod_dir_deriv_symm hFzs (Pi.single α Complex.I) (Pi.single i (1 : ℂ)),
    prod_dir_deriv_symm hFzs (Pi.single α (1 : ℂ)) (Pi.single i Complex.I),
    prod_dir_deriv_symm hFzs (Pi.single α Complex.I) (Pi.single i Complex.I)]
  ring

/-- Schwarz commutativity of fiber and base holomorphic Wirtinger derivatives on `U × V`. -/
theorem wirtinger_prod_comm {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hV : IsOpen V) {F : (Fin n → ℂ) → (Fin N → ℂ) → ℂ}
    (hF : ContDiffOn ℝ 2 (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ F p.1 p.2) (U ×ˢ V))
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (α : Fin n) (i : Fin N) :
    wirtingerCoordDeriv (fun w ↦ wirtingerCoordDeriv (fun s' ↦ F w s') i s) α z =
      wirtingerCoordDeriv (fun s' ↦ wirtingerCoordDeriv (fun w ↦ F w s') α z) i s := by
  simpa only [wirtinger_eq_dir] using
    dirWirtinger_prod_comm (-Complex.I) (-Complex.I) hU hV hF hz hs α i

/-- Schwarz commutativity of fiber antiholomorphic and base holomorphic Wirtinger derivatives
on `U × V`. -/
theorem conjWirtinger_prod_comm {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hV : IsOpen V) {F : (Fin n → ℂ) → (Fin N → ℂ) → ℂ}
    (hF : ContDiffOn ℝ 2 (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ F p.1 p.2) (U ×ˢ V))
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (δ : Fin n) (i : Fin N) :
    conjWirtingerCoordDeriv (fun w ↦ wirtingerCoordDeriv (fun s' ↦ F w s') i s) δ z =
      wirtingerCoordDeriv (fun s' ↦ conjWirtingerCoordDeriv (fun w ↦ F w s') δ z) i s := by
  simpa only [wirtinger_eq_dir, conjWirtinger_eq_dir] using
    dirWirtinger_prod_comm Complex.I (-Complex.I) hU hV hF hz hs δ i

/-- Smoothness of base holomorphic Wirtinger derivatives on product domains `U × V`. -/
theorem contDiffOn_wirtingerCoordDeriv_snd {n N : ℕ} {U : Set (Fin n → ℂ)}
    {V : Set (Fin N → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    {F : (Fin n → ℂ) → (Fin N → ℂ) → ℂ} {k : ℕ∞ω}
    (hF : ContDiffOn ℝ (k + 1) (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ F p.1 p.2) (U ×ˢ V))
    (i : Fin N) :
    ContDiffOn ℝ k (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦
      wirtingerCoordDeriv (fun s' ↦ F p.1 s') i p.2) (U ×ˢ V) := by
  let G : (Fin n → ℂ) × (Fin N → ℂ) → ℂ := fun p ↦ F p.1 p.2
  intro p hp
  have hp_at : ContDiffAt ℝ (k + 1) G p := hF.contDiffAt ((hU.prod hV).mem_nhds hp)
  have h1_ev : ∀ᶠ q in nhds p, DifferentiableAt ℝ G q :=
    ((hp_at.of_le (by norm_num : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp)).mono
      fun q hq ↦ hq.differentiableAt one_ne_zero
  have hev : (fun q : (Fin n → ℂ) × (Fin N → ℂ) ↦
      wirtingerCoordDeriv (fun s' ↦ F q.1 s') i q.2) =ᶠ[nhds p]
      fun q ↦ (1 / 2 : ℂ) * (fderiv ℝ G q (0, Pi.single i (1 : ℂ)) -
        Complex.I * fderiv ℝ G q (0, Pi.single i Complex.I)) := by
    refine h1_ev.mono fun q hq ↦ ?_
    dsimp only
    have hmk : DifferentiableAt ℝ (fun s' : Fin N → ℂ ↦ (q.1, s')) q.2 :=
      (differentiableAt_const q.1).prodMk differentiableAt_id
    have hq2 : DifferentiableAt ℝ (fun s' ↦ F q.1 s') q.2 :=
      (HasFDerivAt.comp (g := fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ F p.1 p.2)
        q.2 hq.hasFDerivAt hmk.hasFDerivAt).differentiableAt
    rw [wirtingerCoordDeriv_eq_fderiv hq2 i, fderiv_apply_right_eq_prod hq,
      fderiv_apply_right_eq_prod hq]
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  have hd : ContDiffAt ℝ k (fderiv ℝ G) p := hp_at.fderiv_right le_rfl
  exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))

/-- Smoothness of fiber antiholomorphic Wirtinger derivatives on product domains `U × V`. -/
theorem contDiffOn_conjWirtingerCoordDeriv_fst {n N : ℕ} {U : Set (Fin n → ℂ)}
    {V : Set (Fin N → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    {F : (Fin n → ℂ) → (Fin N → ℂ) → ℂ} {k : ℕ∞ω}
    (hF : ContDiffOn ℝ (k + 1) (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ F p.1 p.2) (U ×ˢ V))
    (β : Fin n) :
    ContDiffOn ℝ k (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦
      conjWirtingerCoordDeriv (fun w ↦ F w p.2) β p.1) (U ×ˢ V) := by
  let G : (Fin n → ℂ) × (Fin N → ℂ) → ℂ := fun p ↦ F p.1 p.2
  intro p hp
  have hp_at : ContDiffAt ℝ (k + 1) G p := hF.contDiffAt ((hU.prod hV).mem_nhds hp)
  have h1_ev : ∀ᶠ q in nhds p, DifferentiableAt ℝ G q :=
    ((hp_at.of_le (by norm_num : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp)).mono
      fun q hq ↦ hq.differentiableAt one_ne_zero
  have hev : (fun q : (Fin n → ℂ) × (Fin N → ℂ) ↦
      conjWirtingerCoordDeriv (fun w ↦ F w q.2) β q.1) =ᶠ[nhds p]
      fun q ↦ (1 / 2 : ℂ) * (fderiv ℝ G q (Pi.single β (1 : ℂ), 0) +
        Complex.I * fderiv ℝ G q (Pi.single β Complex.I, 0)) := by
    refine h1_ev.mono fun q hq ↦ ?_
    dsimp only
    have hmk : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ (w, q.2)) q.1 :=
      differentiableAt_id.prodMk (differentiableAt_const q.2)
    have hq1 : DifferentiableAt ℝ (fun w ↦ F w q.2) q.1 :=
      (HasFDerivAt.comp (g := fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ F p.1 p.2)
        q.1 hq.hasFDerivAt hmk.hasFDerivAt).differentiableAt
    rw [conjWirtingerCoordDeriv_eq_fderiv hq1 β, fderiv_apply_left_eq_prod hq,
      fderiv_apply_left_eq_prod hq]
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  have hd : ContDiffAt ℝ k (fderiv ℝ G) p := hp_at.fderiv_right le_rfl
  exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))

end WirtingerCoord

end ComplexGeometry
