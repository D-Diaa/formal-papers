/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.TranslationQuasimorphism
public import TauCeti.Analysis.Complex.Circle
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Geometry.Manifold.DeRham.Sphere
import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Tischler Fibrations and the Milnor–Wood Euler Bound

This module develops two foundational pillars of codimension-one foliation theory and flat circle
bundles on smooth manifolds under standard Lean axioms:

1. **Tischler's Fibration Theorem**: Maurer–Cartan pullback laws for the angular closed 1-form
   `circleAngularForm` on `Circle` under pointwise multiplication, inversion, integer powers, and
   `Circle.exp ∘ h`, together with the integral first cohomology span property and the equivalence
   between admitting a nowhere-vanishing closed smooth 1-form and admitting a smooth submersion
   `M → Circle` on compact smooth manifolds with integral first cohomology span.
2. **The Milnor–Wood Inequality**: the oriented principal `S¹`-bundle fundamental group
   `CircleBundleGroup g e` (with its surjective quotient onto `TauCeti.SurfaceGroup.Orientable`),
   Wood's commutator oscillation bound on `Units CircleDeg1Lift`, and the sharp Milnor–Wood Euler
   number bound `|e| ≤ max 0 (2 * (g : ℤ) - 2)` for flat `Homeo⁺(S¹)` holonomy representations,
   together with flat `e = 0` bundles and a smooth non-trivial commutator in `Units CircleDeg1Lift`.

## Main definitions

* `PaperLib.LowDimTopology.Foliation.HasIntegralFirstCohomologySpan`: predicate asserting that
  every closed smooth 1-form on `M` is cohomologous to a real linear combination of pullbacks of
  `circleAngularClosedForm` along smooth circle-valued maps.
* `PaperLib.LowDimTopology.Foliation.CircleBundleGen`,
  `PaperLib.LowDimTopology.Foliation.CircleBundleRelIdx`,
  `PaperLib.LowDimTopology.Foliation.circleBundleRelWord`,
  `PaperLib.LowDimTopology.Foliation.CircleBundleGroup`: presentation of the fundamental group of
  the oriented principal `S¹`-bundle of Euler number `e` over the closed oriented genus-`g`
  surface, together with its universal property `CircleBundleGroup.lift` and quotient map
  `CircleBundleGroup.toSurfaceGroup`.
* `PaperLib.LowDimTopology.Foliation.circleBundleTrivialHolonomy`: flat trivial-Euler (`e = 0`)
  circle-bundle holonomy representation for every genus `g`.

## Main results

* `PaperLib.LowDimTopology.Foliation.tischler_mpullback_circleAngularForm_mul`,
  `PaperLib.LowDimTopology.Foliation.tischler_mpullback_circleAngularForm_inv`,
  `PaperLib.LowDimTopology.Foliation.tischler_mpullback_circleAngularForm_zpow`,
  `PaperLib.LowDimTopology.Foliation.tischler_mpullback_circleAngularForm_circleExp_comp` (and
  their `SmoothForm` counterparts): Maurer–Cartan pullback laws for `circleAngularForm`.
* `PaperLib.LowDimTopology.Foliation.tischler_hasIntegralFirstCohomologySpan_circle`: the unit
  circle satisfies `HasIntegralFirstCohomologySpan`.
* `PaperLib.LowDimTopology.Foliation.tischlerTheorem_nonvanishingClosed1Form`: Tischler's
  fibration theorem on compact smooth manifolds with integral first cohomology span.
* `PaperLib.LowDimTopology.Foliation.milnorWood_commutator_exists_lt_and_gt`,
  `PaperLib.LowDimTopology.Foliation.milnorWood_commutator_bounds`: Wood's commutator crossing and
  oscillation bounds in `Units CircleDeg1Lift`.
* `PaperLib.LowDimTopology.Foliation.milnorWood_circleBundle_eulerBound`: the sharp Milnor–Wood
  inequality `|e| ≤ max 0 (2 * (g : ℤ) - 2)` for flat `Homeo⁺(S¹)` holonomy representations.
* `PaperLib.LowDimTopology.Foliation.milnorWood_exists_nontrivial_commutator`: non-commutativity
  of `Units CircleDeg1Lift`.

## References

* David Tischler, *On fibering certain foliated manifolds over $S^1$*, Topology 9 (1970), no. 2,
  153–154, doi:10.1016/0040-9383(70)90037-6.
* John Milnor, *On the existence of a connection with curvature zero*, Commentarii Mathematici
  Helvetici 32 (1958), 215–223, doi:10.1007/BF02564579.
* John W. Wood, *Bundles with totally disconnected structure group*, Commentarii Mathematici
  Helvetici 46 (1971), 257–273, doi:10.1007/BF02566843.
* Étienne Ghys, *Groups acting on the circle*, L'Enseignement Mathématique 47 (2001), 329–407,
  doi:10.5169/seals-65441.
* Alberto Candel and Lawrence Conlon, *Foliations I*, Graduate Studies in Mathematics 23,
  American Mathematical Society, Providence, RI, 2000, doi:10.1090/gsm/023.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology commutatorElement

namespace PaperLib.LowDimTopology.Foliation

/-! ### 1. Maurer–Cartan Identities on `Circle` and Tischler's Fibration Theorem -/

section Tischler

attribute [local instance] finrank_real_complex_fact'

private lemma planeAngularForm_coe_circle_eq (z : ℂ) (w : ℂ) :
    planeAngularForm z ![w] = ((starRingEnd ℂ) z * w).im :=
  (planeAngularForm_apply z ![w]).trans
    (by simp only [Matrix.cons_val_zero, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring)

private lemma contMDiff_coe_circle_infty :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
  ContMDiffMap.contMDiff_coe_circle ⟨id, contMDiff_id⟩

private lemma coe_circle_mdifferentiable {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Circle} (hf : MDifferentiable I (𝓡 1) f) :
    MDifferentiable I 𝓘(ℝ, ℂ) (fun y ↦ (f y : ℂ)) :=
  (contMDiff_coe_circle_infty.mdifferentiable (by simp)).comp hf

private lemma mpullback_circleAngularForm_eq_im {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (f : M → Circle) (hf : MDifferentiable I (𝓡 1) f)
    (x : M) (v : TangentSpace I x) :
    TauCeti.mpullback I (𝓡 1) f circleAngularForm x ![v] =
      ((starRingEnd ℂ) (f x : ℂ) * mvfderiv I (fun y ↦ (f y : ℂ)) x v).im := by
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (f x) :=
    contMDiff_coe_circle_infty.mdifferentiableAt (by simp)
  rw [circleAngularForm_def, TauCeti.mpullback_apply, TauCeti.mpullback_apply]
  have hcomp := mfderiv_comp x hcoe (hf x)
  have hfun : (fun i : Fin 1 ↦ mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (f x)
      (mfderiv I (𝓡 1) f x ((![v]) i))) =
      ![mvfderiv I (fun y ↦ (f y : ℂ)) x v] := by
    ext i; fin_cases i
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (f x)).comp
      (mfderiv I (𝓡 1) f x) v = _
    rw [← hcomp]; rfl
  exact (congrArg (planeAngularForm (f x : ℂ)) hfun).trans
    (planeAngularForm_coe_circle_eq (f x : ℂ) (mvfderiv I (fun y ↦ (f y : ℂ)) x v))

private lemma coe_circle_conj_mul (z : Circle) :
    (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1 := by
  apply Complex.ext
  · simp [Complex.mul_re]; simpa [sq, mul_comm] using Circle.re_sq_add_im_sq z
  · simp [Complex.mul_im]; ring

/-- Maurer–Cartan pullback law for the product of two smooth maps into `Circle`. -/
theorem tischler_mpullback_circleAngularForm_mul {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f g : M → Circle}
    (hf : ContMDiff I (𝓡 1) ∞ f) (hg : ContMDiff I (𝓡 1) ∞ g) :
    TauCeti.mpullback I (𝓡 1) (fun x ↦ f x * g x) circleAngularForm =
      TauCeti.mpullback I (𝓡 1) f circleAngularForm +
        TauCeti.mpullback I (𝓡 1) g circleAngularForm := by
  have hfd : MDifferentiable I (𝓡 1) f := hf.mdifferentiable (by simp)
  have hgd : MDifferentiable I (𝓡 1) g := hg.mdifferentiable (by simp)
  have hfgd : MDifferentiable I (𝓡 1) (fun x ↦ f x * g x) :=
    (hf.mul hg).mdifferentiable (by simp)
  let fc : M → ℂ := fun y ↦ (f y : ℂ)
  let gc : M → ℂ := fun y ↦ (g y : ℂ)
  have hfc : MDifferentiable I 𝓘(ℝ, ℂ) fc := coe_circle_mdifferentiable hfd
  have hgc : MDifferentiable I 𝓘(ℝ, ℂ) gc := coe_circle_mdifferentiable hgd
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  rw [mpullback_circleAngularForm_eq_im _ hfgd x (v 0),
    mpullback_circleAngularForm_eq_im f hfd x (v 0),
    mpullback_circleAngularForm_eq_im g hgd x (v 0)]
  have hEq : (fun y ↦ ((f y * g y : Circle) : ℂ)) = fun y ↦ fc y * gc y := by
    funext y; exact Circle.coe_mul (f y) (g y)
  have hderiv : mvfderiv I (fun y ↦ ((f y * g y : Circle) : ℂ)) x (v 0) =
      fc x * mvfderiv I gc x (v 0) + gc x * mvfderiv I fc x (v 0) := by
    have h0 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := (fc x, gc x))).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := (fc x, gc x)))
    have hcomp := h0.hasMFDerivAt.comp x ((hfc x).hasMFDerivAt.prodMk (hgc x).hasMFDerivAt)
    have hmf := congrArg (fun L : TangentSpace I x →L[ℝ] ℂ ↦ L (v 0)) hcomp.mfderiv
    rw [hEq, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_apply_eq_mfderiv_apply]
    exact hmf
  have hcoe_fg : ((f x * g x : Circle) : ℂ) = fc x * gc x := Circle.coe_mul (f x) (g x)
  have h1 : (starRingEnd ℂ) ((f x * g x : Circle) : ℂ) *
        mvfderiv I (fun y ↦ ((f y * g y : Circle) : ℂ)) x (v 0) =
      (starRingEnd ℂ) (g x : ℂ) * mvfderiv I (fun y ↦ (g y : ℂ)) x (v 0) +
        (starRingEnd ℂ) (f x : ℂ) * mvfderiv I (fun y ↦ (f y : ℂ)) x (v 0) := by
    rw [hcoe_fg, hderiv, map_mul]
    calc (starRingEnd ℂ) (f x : ℂ) * (starRingEnd ℂ) (g x : ℂ) *
          ((f x : ℂ) * mvfderiv I (fun y ↦ (g y : ℂ)) x (v 0) +
            (g x : ℂ) * mvfderiv I (fun y ↦ (f y : ℂ)) x (v 0))
        = ((starRingEnd ℂ) (f x : ℂ) * (f x : ℂ)) *
            ((starRingEnd ℂ) (g x : ℂ) * mvfderiv I (fun y ↦ (g y : ℂ)) x (v 0)) +
          ((starRingEnd ℂ) (g x : ℂ) * (g x : ℂ)) *
            ((starRingEnd ℂ) (f x : ℂ) * mvfderiv I (fun y ↦ (f y : ℂ)) x (v 0)) := by ring
      _ = _ := by rw [coe_circle_conj_mul (f x), coe_circle_conj_mul (g x), one_mul, one_mul]
  exact (congrArg Complex.im h1).trans (by rw [Complex.add_im, add_comm])

/-- Maurer–Cartan pullback law on `SmoothForm` for pointwise multiplication in `Circle`. -/
theorem tischler_mpullback_circleAngularClosedForm_mul {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {f g : M → Circle}
    (hf : ContMDiff I (𝓡 1) ∞ f) (hg : ContMDiff I (𝓡 1) ∞ g) :
    SmoothForm.mpullback (fun x ↦ f x * g x) (hf.mul hg)
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
      SmoothForm.mpullback f hf (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) +
        SmoothForm.mpullback g hg (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.add_toRoughForm, SmoothForm.coe_mpullback,
    SmoothForm.coe_mpullback, coe_circleAngularClosedForm]
  exact tischler_mpullback_circleAngularForm_mul hf hg

/-- Maurer–Cartan pullback law for pointwise inversion in `Circle`. -/
theorem tischler_mpullback_circleAngularForm_inv {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Circle} (hf : ContMDiff I (𝓡 1) ∞ f) :
    TauCeti.mpullback I (𝓡 1) (fun x ↦ (f x)⁻¹) circleAngularForm =
      -TauCeti.mpullback I (𝓡 1) f circleAngularForm := by
  have hfd : MDifferentiable I (𝓡 1) f := hf.mdifferentiable (by simp)
  have hid : MDifferentiable I (𝓡 1) (fun x ↦ (f x)⁻¹) :=
    hf.inv.mdifferentiable (by simp)
  have hfc : MDifferentiable I 𝓘(ℝ, ℂ) (fun y ↦ (f y : ℂ)) := coe_circle_mdifferentiable hfd
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  rw [mpullback_circleAngularForm_eq_im _ hid x (v 0),
    mpullback_circleAngularForm_eq_im f hfd x (v 0)]
  have hconj : (fun y ↦ (((f y)⁻¹ : Circle) : ℂ)) = Complex.conjCLE ∘ fun y ↦ (f y : ℂ) := by
    funext y; exact Circle.coe_inv_eq_conj (f y)
  have hclm : mvfderiv I (fun y ↦ (((f y)⁻¹ : Circle) : ℂ)) x (v 0) =
      (starRingEnd ℂ) (mvfderiv I (fun y ↦ (f y : ℂ)) x (v 0)) := by
    rw [hconj]
    exact Complex.conjCLE.toContinuousLinearMap.mvfderiv_comp_apply (hfc x) (v 0)
  have hcoe_inv : (((f x)⁻¹ : Circle) : ℂ) = (starRingEnd ℂ) (f x : ℂ) :=
    Circle.coe_inv_eq_conj (f x)
  have hsym : (starRingEnd ℂ) (((f x)⁻¹ : Circle) : ℂ) *
        mvfderiv I (fun y ↦ (((f y)⁻¹ : Circle) : ℂ)) x (v 0) =
      (starRingEnd ℂ) ((starRingEnd ℂ) (f x : ℂ) *
        mvfderiv I (fun y ↦ (f y : ℂ)) x (v 0)) := by
    rw [hcoe_inv, hclm, Complex.conj_conj, map_mul, Complex.conj_conj]
  exact (congrArg Complex.im hsym).trans (Complex.conj_im _)

/-- Maurer–Cartan pullback law on `SmoothForm` for pointwise inversion in `Circle`. -/
theorem tischler_mpullback_circleAngularClosedForm_inv {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {f : M → Circle} (hf : ContMDiff I (𝓡 1) ∞ f) :
    SmoothForm.mpullback (fun x ↦ (f x)⁻¹) hf.inv
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
      -SmoothForm.mpullback f hf (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.neg_toRoughForm, SmoothForm.coe_mpullback,
    coe_circleAngularClosedForm]
  exact tischler_mpullback_circleAngularForm_inv hf

private lemma mpullback_circleAngularForm_const {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (c : Circle) :
    TauCeti.mpullback I (𝓡 1) (fun _ : M ↦ c) circleAngularForm = 0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [TauCeti.mpullback_apply, mfderiv_const]
  change (circleAngularForm c) 0 = 0
  exact (circleAngularForm c).map_zero

private lemma mpullback_circleAngularForm_npow {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Circle}
    (hf : ContMDiff I (𝓡 1) ∞ f) (n : ℕ) :
    TauCeti.mpullback I (𝓡 1) (fun x ↦ f x ^ n) circleAngularForm =
      (n : ℝ) • TauCeti.mpullback I (𝓡 1) f circleAngularForm := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_smul]
    exact mpullback_circleAngularForm_const 1
  | succ k ih =>
    have hpow : ContMDiff I (𝓡 1) ∞ (fun x ↦ f x ^ k) :=
      ((TauCeti.contMDiff_zpow (k : ℤ)).comp hf).congr fun x ↦ by
        rw [Function.comp_apply, zpow_natCast]
    have hmul : (fun x ↦ f x ^ (k + 1)) = fun x ↦ f x ^ k * f x := by
      funext x; exact pow_succ (f x) k
    rw [hmul, tischler_mpullback_circleAngularForm_mul hpow hf, ih, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]

/-- Maurer–Cartan pullback law for integer powers `x ↦ f x ^ n` (`n : ℤ`). -/
theorem tischler_mpullback_circleAngularForm_zpow {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Circle}
    (hf : ContMDiff I (𝓡 1) ∞ f) (n : ℤ) :
    TauCeti.mpullback I (𝓡 1) (fun x ↦ f x ^ n) circleAngularForm =
      (n : ℝ) • TauCeti.mpullback I (𝓡 1) f circleAngularForm := by
  cases n with
  | ofNat m =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      mpullback_circleAngularForm_npow hf m
  | negSucc m =>
    have hpow : ContMDiff I (𝓡 1) ∞ (fun x ↦ f x ^ (m + 1)) :=
      ((TauCeti.contMDiff_zpow ((m + 1 : ℕ) : ℤ)).comp hf).congr fun x ↦ by
        rw [Function.comp_apply, zpow_natCast]
    have hz : (fun x ↦ f x ^ Int.negSucc m) = fun x ↦ (f x ^ (m + 1))⁻¹ := by
      funext x; exact zpow_negSucc (f x) m
    rw [hz, tischler_mpullback_circleAngularForm_inv hpow, mpullback_circleAngularForm_npow hf,
      Int.cast_negSucc, neg_smul]

/-- Maurer–Cartan pullback law on `SmoothForm` for integer powers in `Circle`. -/
theorem tischler_mpullback_circleAngularClosedForm_zpow {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {f : M → Circle}
    (hf : ContMDiff I (𝓡 1) ∞ f) (n : ℤ) :
    SmoothForm.mpullback (fun x ↦ f x ^ n) ((TauCeti.contMDiff_zpow n).comp hf)
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
      (n : ℝ) • SmoothForm.mpullback f hf
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.smul_toRoughForm, SmoothForm.coe_mpullback,
    coe_circleAngularClosedForm]
  exact tischler_mpullback_circleAngularForm_zpow hf n

private lemma mpullback_circleExp_circleAngularForm :
    TauCeti.mpullback 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp circleAngularForm =
      SmoothForm.realLineCoordForm.1 := by
  funext t
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  let r : ℝ := v 0
  rw [hv, TauCeti.mpullback_apply, SmoothForm.realLineCoordForm_apply, Matrix.cons_val_zero]
  have hvel : Manifold.curveVelocity (𝓡 1) Circle.exp t =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) := Manifold.curveVelocity_apply
  have hvsmul : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t ((![v 0]) i)) =
      fun _ ↦ r • Manifold.curveVelocity (𝓡 1) Circle.exp t := by
    funext i
    rw [Matrix.cons_val_fin_one, hvel]
    have h1 : (v 0 : ℝ) = r • (1 : ℝ) := ((smul_eq_mul r 1).trans (mul_one r)).symm
    rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (v 0) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (r • (1 : ℝ)) from congrArg _ h1]
    exact map_smul _ r (1 : ℝ)
  rw [hvsmul]
  have hsmul := (circleAngularForm (Circle.exp t)).map_smul_univ (fun _ ↦ r)
    (fun _ ↦ Manifold.curveVelocity (𝓡 1) Circle.exp t)
  rw [circleAngularForm_apply_curveVelocity_circleExp] at hsmul
  simp only [Fin.prod_univ_one, smul_eq_mul, mul_one] at hsmul
  exact hsmul

/-- Maurer–Cartan pullback law for `Circle.exp ∘ h` in terms of `mextDeriv`. -/
theorem tischler_mpullback_circleAngularForm_circleExp_comp {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    TauCeti.mpullback I (𝓡 1) (Circle.exp ∘ h) circleAngularForm =
      mextDeriv (RoughForm.ofFunction I h) := by
  have hhd : MDifferentiable I 𝓘(ℝ, ℝ) h := hh.mdifferentiable (by simp)
  have hexp : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  rw [TauCeti.mpullback_comp hhd hexp circleAngularForm, mpullback_circleExp_circleAngularForm,
    SmoothForm.mpullback_realLineCoordForm]

/-- Maurer–Cartan pullback law on `SmoothForm` for `Circle.exp ∘ h`. -/
theorem tischler_mpullback_circleAngularClosedForm_circleExp_comp {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    SmoothForm.mpullback (Circle.exp ∘ h) (contMDiff_circleExp.comp hh)
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (⟨h, hh⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)) := by
  let fh : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨h, hh⟩
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, coe_circleAngularClosedForm, mextDerivₗ_apply]
  exact (tischler_mpullback_circleAngularForm_circleExp_comp hh).trans
    (congrArg mextDeriv (SmoothForm.coe_ofFunction fh).symm)

private lemma circle_contMDiff_infty_finset_prod {E H M ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (s : Finset ι) (g : ι → M → Circle)
    (hg : ∀ i, ContMDiff I (𝓡 1) ∞ (g i)) :
    ContMDiff I (𝓡 1) ∞ (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contMDiff_const (c := (1 : Circle))
  | @insert a s ha ih =>
    have hmul := (hg a).mul ih
    refine hmul.congr fun x ↦ ?_
    rw [Finset.prod_insert ha]; rfl

private lemma tischler_mpullback_circleAngularClosedForm_finset_prod {E H M ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (s : Finset ι)
    (g : ι → M → Circle) (hg : ∀ i, ContMDiff I (𝓡 1) ∞ (g i)) :
    SmoothForm.mpullback (fun x ↦ ∏ i ∈ s, g i x)
        (circle_contMDiff_infty_finset_prod s g hg)
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
      ∑ i ∈ s, SmoothForm.mpullback (g i) (hg i)
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) := by
  classical
  induction s using Finset.induction with
  | empty =>
    apply Subtype.ext
    rw [Finset.sum_empty, Submodule.coe_zero, SmoothForm.coe_mpullback, coe_circleAngularClosedForm]
    simpa only [Finset.prod_empty] using
      mpullback_circleAngularForm_const (I := I) (M := M) (1 : Circle)
  | @insert a s ha ih =>
    have hrest : ContMDiff I (𝓡 1) ∞ (fun x ↦ ∏ i ∈ s, g i x) :=
      circle_contMDiff_infty_finset_prod s g hg
    have hcongr : SmoothForm.mpullback (fun x ↦ ∏ i ∈ insert a s, g i x)
        (circle_contMDiff_infty_finset_prod (insert a s) g hg)
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
        SmoothForm.mpullback (fun x ↦ g a x * ∏ i ∈ s, g i x)
          ((hg a).mul hrest)
          (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) := by
      apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
      have hfn : (fun y ↦ ∏ i ∈ insert a s, g i y) = fun y ↦ g a y * ∏ i ∈ s, g i y := by
        funext y; exact Finset.prod_insert ha
      simp only [SmoothForm.mpullback_apply, hfn]
    rw [hcongr, tischler_mpullback_circleAngularClosedForm_mul (hg a) hrest, ih,
      Finset.sum_insert ha]

/-- Predicate asserting that every closed smooth 1-form on `M` is cohomologous to a real linear
combination of pullbacks of `circleAngularClosedForm` along smooth circle-valued maps. -/
def HasIntegralFirstCohomologySpan {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] : Prop :=
  ∀ η : closedForms I M 1,
    ∃ (n : ℕ) (f : Fin n → M → Circle) (hf : ∀ i, ContMDiff I (𝓡 1) ∞ (f i))
      (c : Fin n → ℝ) (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g),
      (η : SmoothForm I M ℝ 1) =
        (∑ i : Fin n, c i • SmoothForm.mpullback (f i) (hf i)
          (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1)) +
          mextDerivₗ I 0 (SmoothForm.ofFunction (⟨g, hg⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯))

/-- Definitional characterization of `HasIntegralFirstCohomologySpan`. -/
theorem hasIntegralFirstCohomologySpan_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] :
    HasIntegralFirstCohomologySpan I M ↔
      ∀ η : closedForms I M 1,
        ∃ (n : ℕ) (f : Fin n → M → Circle) (hf : ∀ i, ContMDiff I (𝓡 1) ∞ (f i))
          (c : Fin n → ℝ) (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g),
          (η : SmoothForm I M ℝ 1) =
            (∑ i : Fin n, c i • SmoothForm.mpullback (f i) (hf i)
              (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1)) +
              mextDerivₗ I 0 (SmoothForm.ofFunction (⟨g, hg⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)) :=
  Iff.rfl

private def circleSphereDiffeomorph : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Metric.sphere (0 : ℂ) 1 where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    change ContMDiff (𝓡 1) (𝓡 1) ∞ (Set.codRestrict (fun z : Circle ↦ (z : ℂ)) _ _)
    exact contMDiff_coe_circle_infty.codRestrict_sphere (n := 1) _
  contMDiff_invFun :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).codRestrict_sphere (n := 1)
      (fun z : Metric.sphere (0 : ℂ) 1 ↦ z.2)

/-- The unit circle `Circle` satisfies `HasIntegralFirstCohomologySpan`. -/
theorem tischler_hasIntegralFirstCohomologySpan_circle :
    HasIntegralFirstCohomologySpan (𝓡 1) Circle := by
  intro η
  have h1 : Module.finrank ℝ (deRhamCohomology (𝓡 1) Circle 1) = 1 :=
    (deRhamCohomology.equivOfDiffeomorph circleSphereDiffeomorph 1).finrank_eq.trans
      (finrank_deRhamCohomology_sphere_self (E := ℂ) (n := 1) one_pos)
  have hfin : FiniteDimensional ℝ (deRhamCohomology (𝓡 1) Circle 1) :=
    Module.finite_of_finrank_eq_succ h1
  set α := deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm
  have hspan : Submodule.span ℝ {α} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton deRhamCohomology.mk_circleAngularClosedForm_ne_zero, h1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Submodule.mem_top : deRhamCohomology.mk (𝓡 1) 1 η ∈ Submodule.span ℝ {α})
  have hzero : deRhamCohomology.mk (𝓡 1) 1 (η - c • circleAngularClosedForm) = 0 :=
    (map_sub (deRhamCohomology.mk (𝓡 1) 1) η (c • circleAngularClosedForm)).trans <|
      (congrArg (deRhamCohomology.mk (𝓡 1) 1 η - ·)
        (map_smul (deRhamCohomology.mk (𝓡 1) 1) c circleAngularClosedForm)).trans
        (sub_eq_zero.mpr hc.symm)
  have hexact : ((η - c • circleAngularClosedForm : closedForms (𝓡 1) Circle 1) :
      SmoothForm (𝓡 1) Circle ℝ 1) ∈ exactForms (𝓡 1) Circle 1 :=
    (deRhamCohomology.mk_eq_zero_iff (𝓡 1) 1 _).mp hzero
  obtain ⟨g, hg, hdg⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms (𝓡 1) hexact
  refine ⟨1, fun _ ↦ id, fun _ ↦ contMDiff_id, fun _ ↦ c, g, hg, ?_⟩
  rw [Finset.univ_unique, Finset.sum_singleton, SmoothForm.mpullback_id, LinearMap.id_apply]
  apply Subtype.ext
  have hfg : (mextDerivₗ (𝓡 1) 0 (SmoothForm.ofFunction
      (⟨g, hg⟩ : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, ℝ), ℝ⟯))).1 = mextDeriv (RoughForm.ofFunction (𝓡 1) g) := by
    rw [mextDerivₗ_apply]
    exact congrArg mextDeriv (SmoothForm.coe_ofFunction (⟨g, hg⟩ : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, ℝ), ℝ⟯))
  rw [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, hfg, hdg]
  simp

private lemma smoothForm_finset_sum_coe {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (s : Finset ι) (f : ι → SmoothForm I M ℝ 1) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, SmoothForm.add_toRoughForm, ih, Finset.sum_insert ha]

private lemma tischler_perturbation_delta {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [CompactSpace M] {n : ℕ} (α : Fin n → SmoothForm I M ℝ 1)
    (β : SmoothForm I M ℝ 1) (c : Fin n → ℝ)
    (hne : ∀ x : M, ((∑ i : Fin n, c i • α i) + β).1 x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Fin n → ℝ, (∀ i, |q i - c i| < δ) →
      ∀ x : M, ((∑ i : Fin n, q i • α i) + β).1 x ≠ 0 := by
  let η : SmoothForm I M ℝ 1 := (∑ i : Fin n, c i • α i) + β
  have hcover : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ q : Fin n → ℝ, (∀ i, |q i - c i| < δ₀) → ∀ x ∈ U,
        ((∑ i : Fin n, q i • α i) + β).1 x ≠ 0 := by
    intro x₀
    obtain ⟨v₀, hv₀⟩ := RoughForm.exists_apply_ne_zero (hne x₀)
    let V : (y : M) → TangentSpace I y := FiberBundle.extend E v₀
    have hVx₀ : V x₀ = v₀ := FiberBundle.extend_apply_self E v₀
    let T := trivializationAt E (TangentSpace I) x₀
    have hx₀T : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
    have hV_tend : Tendsto (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) (𝓝 x₀) (𝓝 ⟨x₀, V x₀⟩) := by
      rw [hVx₀, T.tendsto_mk_nhds_mk_iff ℝ hx₀T]
      refine ⟨tendsto_id, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [T.open_baseSet.mem_nhds hx₀T] with y hy
      dsimp only [V, FiberBundle.extend]
      rw [T.continuousLinearMapAt_apply_of_mem ℝ hx₀T, T.continuousLinearMapAt_apply_of_mem ℝ hy,
        T.apply_mk_symm hy]
    have hcontη : ContinuousAt (fun y ↦ η.1 y ![V y]) x₀ :=
      (η.isSmoothForm.of_le zero_le).tendsto_apply tendsto_id
        (fun _ ↦ by simpa using hV_tend)
    have hcontα : ∀ i : Fin n, ContinuousAt (fun y ↦ (α i).1 y ![V y]) x₀ := fun i ↦
      ((α i).isSmoothForm.of_le zero_le).tendsto_apply tendsto_id
        (fun _ ↦ by simpa using hV_tend)
    have hcontsum : ContinuousAt (fun y ↦ ∑ i : Fin n, |(α i).1 y ![V y]|) x₀ := by
      have hfin : ∀ s : Finset (Fin n),
          ContinuousAt (fun y ↦ ∑ i ∈ s, |(α i).1 y ![V y]|) x₀ := fun s ↦ by
        induction s using Finset.induction with
        | empty => simpa using continuousAt_const
        | @insert a s ha ih =>
          have hsum : (fun y ↦ ∑ i ∈ insert a s, |(α i).1 y ![V y]|) =
              fun y ↦ |(α a).1 y ![V y]| + ∑ i ∈ s, |(α i).1 y ![V y]| :=
            funext fun y ↦ Finset.sum_insert ha
          rw [hsum]
          exact (hcontα a).abs.add ih
      exact hfin Finset.univ
    let m₀ : ℝ := |η.1 x₀ ![V x₀]| / 2
    have hηpos : 0 < |η.1 x₀ ![V x₀]| := by rw [hVx₀]; exact abs_pos.mpr hv₀
    have hm₀ : 0 < m₀ := half_pos hηpos
    let B₀ : ℝ := 1 + ∑ i : Fin n, |(α i).1 x₀ ![V x₀]|
    have hB₀ : 0 < B₀ := by positivity
    let U₁ : Set M := (fun y ↦ |η.1 y ![V y]|) ⁻¹' Ioi m₀
    let U₂ : Set M := (fun y ↦ ∑ i : Fin n, |(α i).1 y ![V y]|) ⁻¹' Iio B₀
    have hU₁ : U₁ ∈ 𝓝 x₀ := hcontη.abs.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show m₀ < |η.1 x₀ ![V x₀]| by dsimp [m₀]; linarith))
    have hU₂ : U₂ ∈ 𝓝 x₀ := hcontsum.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (show ∑ i : Fin n, |(α i).1 x₀ ![V x₀]| < B₀ by dsimp [B₀]; linarith))
    obtain ⟨U, hUsub, hUopen, hx₀U⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
    refine ⟨U, hUopen, hx₀U, m₀ / B₀, div_pos hm₀ hB₀, fun q hq x hxU heq0 ↦ ?_⟩
    have hx₁ : m₀ < |η.1 x ![V x]| := (hUsub hxU).1
    have hx₂ : ∑ i : Fin n, |(α i).1 x ![V x]| < B₀ := (hUsub hxU).2
    have hval : ((∑ i : Fin n, q i • α i) + β).1 x ![V x] = 0 := by
      rw [heq0]; simp
    have hdiff : ((∑ i : Fin n, q i • α i) + β).1 x ![V x] =
        η.1 x ![V x] + ∑ i : Fin n, (q i - c i) * (α i).1 x ![V x] := by
      simp only [η, SmoothForm.add_toRoughForm, smoothForm_finset_sum_coe,
        SmoothForm.smul_toRoughForm, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      rw [add_right_comm (∑ i, c i * (α i).1 x ![V x])]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hsum_abs : |∑ i : Fin n, (q i - c i) * (α i).1 x ![V x]| ≤ m₀ := by
      calc |∑ i : Fin n, (q i - c i) * (α i).1 x ![V x]|
          ≤ ∑ i : Fin n, |(q i - c i) * (α i).1 x ![V x]| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |q i - c i| * |(α i).1 x ![V x]| := by
            refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : Fin n, (m₀ / B₀) * |(α i).1 x ![V x]| := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hq i).le (abs_nonneg _)
        _ = (m₀ / B₀) * ∑ i : Fin n, |(α i).1 x ![V x]| := (Finset.mul_sum _ _ _).symm
        _ ≤ (m₀ / B₀) * B₀ := mul_le_mul_of_nonneg_left hx₂.le (div_pos hm₀ hB₀).le
        _ = m₀ := div_mul_cancel₀ m₀ hB₀.ne'
    rw [hdiff] at hval
    have hnorm : |η.1 x ![V x]| ≤ |∑ i : Fin n, (q i - c i) * (α i).1 x ![V x]| := by
      have : η.1 x ![V x] = -(∑ i : Fin n, (q i - c i) * (α i).1 x ![V x]) :=
        eq_neg_of_add_eq_zero_left hval
      rw [this, abs_neg]
    linarith
  choose U hUopen hxU δ₀ hδ₀ hUprop using hcover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ ↦ (hUopen x).mem_nhds (hxU x))
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · refine ⟨1, one_pos, fun q _ x ↦ ?_⟩
    have hx := hs.2 (Set.mem_univ x)
    simp at hx
  · refine ⟨s.inf' hsne δ₀, (Finset.lt_inf'_iff hsne).mpr fun x _ ↦ hδ₀ x, fun q hq x ↦ ?_⟩
    obtain ⟨x₀, hx₀s, hxU'⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ x))
    exact hUprop x₀ q (fun i ↦ (hq i).trans_le (Finset.inf'_le δ₀ hx₀s)) x hxU'

/-- **Tischler's Fibration Theorem**: on a compact smooth manifold `M` with integral
first cohomology span (`HasIntegralFirstCohomologySpan I M`), `M` admits a nowhere-vanishing
closed smooth 1-form if and only if `M` admits a smooth submersion `M → Circle`. -/
theorem tischlerTheorem_nonvanishingClosed1Form {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    (hspan : HasIntegralFirstCohomologySpan I M) :
    (∃ η : SmoothForm I M ℝ 1, η.IsClosed ∧ ∀ x : M, η.1 x ≠ 0) ↔
      ∃ F : M → Circle, ContMDiff I (𝓡 1) ∞ F ∧
        ∀ x : M, Function.Surjective (mfderiv I (𝓡 1) F x) := by
  constructor
  · rintro ⟨η, hηc, hηne⟩
    -- Step 1: Decompose `η` via `HasIntegralFirstCohomologySpan` and get a perturbation margin.
    let ηcl : closedForms I M 1 :=
      ⟨η, (mem_closedForms_iff_mextDerivₗ_eq_zero I η).mpr
        ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero η).mp hηc)⟩
    obtain ⟨n, f, hf, c, g, hg, hη_eq⟩ := hspan ηcl
    let α : Fin n → SmoothForm I M ℝ 1 := fun i ↦
      SmoothForm.mpullback (f i) (hf i) (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1)
    let β : SmoothForm I M ℝ 1 :=
      mextDerivₗ I 0 (SmoothForm.ofFunction (⟨g, hg⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯))
    have hη_eq' : ((∑ i : Fin n, c i • α i) + β) = η := hη_eq.symm
    obtain ⟨δ, hδ, hpert⟩ :=
      tischler_perturbation_delta α β c (fun x ↦ by rw [hη_eq']; exact hηne x)
    -- Step 2: Approximate real periods `c i` by rationals `k i / N'` within `δ`.
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    let N' : ℕ := N + 1
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by dsimp [N']; positivity
    let k : Fin n → ℤ := fun i ↦ ⌊(N' : ℝ) * c i⌋
    let q : Fin n → ℝ := fun i ↦ (k i : ℝ) / (N' : ℝ)
    have hq_approx : ∀ i, |q i - c i| < δ := fun i ↦ by
      have hfloor : |(k i : ℝ) - (N' : ℝ) * c i| < 1 := by
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · have h1 := Int.lt_floor_add_one ((N' : ℝ) * c i)
          dsimp [k]; linarith
        · have h2 := Int.floor_le ((N' : ℝ) * c i)
          dsimp [k]; linarith
      have hdiv : |q i - c i| = |(k i : ℝ) - (N' : ℝ) * c i| / (N' : ℝ) := by
        rw [show q i - c i = ((k i : ℝ) - (N' : ℝ) * c i) / (N' : ℝ) by
          dsimp [q]; field_simp [hN'_pos.ne']]
        rw [abs_div, abs_of_pos hN'_pos]
      rw [hdiv]
      calc |(k i : ℝ) - (N' : ℝ) * c i| / (N' : ℝ)
          < 1 / (N' : ℝ) := div_lt_div_of_pos_right hfloor hN'_pos
        _ < δ := by simpa [N'] using hN
    -- Step 3: Build `F(x) = (∏ f_i(x)^{k_i}) * exp(N' g(x))` and verify surjectivity of `dF`.
    let hfun : M → ℝ := fun x ↦ (N' : ℝ) * g x
    have hhfun : ContMDiff I 𝓘(ℝ, ℝ) ∞ hfun := contMDiff_const.mul hg
    let fk : Fin n → M → Circle := fun i x ↦ f i x ^ k i
    have hfk : ∀ i, ContMDiff I (𝓡 1) ∞ (fk i) :=
      fun i ↦ (TauCeti.contMDiff_zpow (k i)).comp (hf i)
    let F : M → Circle := fun x ↦ (∏ i : Fin n, fk i x) * (Circle.exp ∘ hfun) x
    have hF : ContMDiff I (𝓡 1) ∞ F :=
      (circle_contMDiff_infty_finset_prod Finset.univ fk hfk).mul (contMDiff_circleExp.comp hhfun)
    refine ⟨F, hF, fun x ↦ ?_⟩
    have hpull : SmoothForm.mpullback F hF
          (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
        (N' : ℝ) • ((∑ i : Fin n, q i • α i) + β) := by
      dsimp only [F]
      rw [tischler_mpullback_circleAngularClosedForm_mul
          (circle_contMDiff_infty_finset_prod Finset.univ fk hfk) (contMDiff_circleExp.comp hhfun),
        tischler_mpullback_circleAngularClosedForm_finset_prod Finset.univ fk hfk,
        tischler_mpullback_circleAngularClosedForm_circleExp_comp hhfun]
      have hprod_eq : ∑ i : Fin n, SmoothForm.mpullback (fk i) (hfk i)
            (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
          ∑ i : Fin n, (k i : ℝ) • α i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact tischler_mpullback_circleAngularClosedForm_zpow (hf i) (k i)
      have hβ_eq : mextDerivₗ I 0 (SmoothForm.ofFunction (⟨hfun, hhfun⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)) =
          (N' : ℝ) • β := by
        let fh : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨hfun, hhfun⟩
        let fg : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨g, hg⟩
        have hof : SmoothForm.ofFunction fh = (N' : ℝ) • SmoothForm.ofFunction fg := by
          apply Subtype.ext
          rw [SmoothForm.smul_toRoughForm, SmoothForm.coe_ofFunction fh,
            SmoothForm.coe_ofFunction fg]
          funext y; apply ContinuousAlternatingMap.ext; intro u
          simp [RoughForm.ofFunction_apply, fh, fg, hfun]
        rw [hof, map_smul]
      rw [hprod_eq, hβ_eq, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, show (N' : ℝ) * q i = (k i : ℝ) by
        dsimp [q]; field_simp [hN'_pos.ne']]
    have hFx_ne : (SmoothForm.mpullback F hF
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1)).1 x ≠ 0 := by
      rw [hpull, SmoothForm.smul_toRoughForm, Pi.smul_apply]
      exact smul_ne_zero hN'_pos.ne' (hpert q hq_approx x)
    obtain ⟨v, hv⟩ := RoughForm.exists_apply_ne_zero hFx_ne
    rw [SmoothForm.mpullback_apply_one, coe_circleAngularClosedForm] at hv
    set w₀ : TangentSpace (𝓡 1) (F x) := mfderiv I (𝓡 1) F x v
    have hw₀ : w₀ ≠ 0 := fun h0 ↦ hv (by
      rw [h0]
      exact (circleAngularForm (F x)).map_coord_zero (0 : Fin 1) rfl)
    let w₀' : EuclideanSpace ℝ (Fin 1) := w₀
    have hw₀0 : w₀' 0 ≠ 0 := by
      intro h0
      apply hw₀
      change w₀' = 0
      ext j; fin_cases j; exact h0
    intro w
    let w' : EuclideanSpace ℝ (Fin 1) := w
    refine ⟨(w' 0 / w₀' 0) • v, ?_⟩
    rw [map_smul]
    change (w' 0 / w₀' 0) • w₀' = w'
    ext j; fin_cases j
    change (w' 0 / w₀' 0) * w₀' 0 = w' 0
    exact div_mul_cancel₀ (w' 0) hw₀0
  · rintro ⟨F, hF, hsurj⟩
    refine ⟨SmoothForm.mpullback F hF
      (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1), ?_, ?_⟩
    · have hc : (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1).IsClosed :=
        (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
          ((mem_closedForms_iff_mextDerivₗ_eq_zero (𝓡 1) _).mp circleAngularClosedForm.2)
      exact hc.mpullback F hF
    · intro x hx
      apply circleAngularForm_ne_zero (F x)
      apply ContinuousAlternatingMap.ext
      intro w
      have hw : w = ![w 0] := by ext i; fin_cases i; rfl
      obtain ⟨v, hv⟩ := hsurj x (w 0)
      have h0 := congrArg (fun φ : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ φ ![v]) hx
      rw [SmoothForm.mpullback_apply_one, coe_circleAngularClosedForm, hv] at h0
      rw [hw]
      exact h0

-- Non-vacuity check: `Circle` satisfies the hypotheses of `tischlerTheorem_nonvanishingClosed1Form`
-- via `circleAngularClosedForm`, yielding a smooth submersion `Circle → Circle`.
example :
    ∃ F : Circle → Circle, ContMDiff (𝓡 1) (𝓡 1) ∞ F ∧
      ∀ x : Circle, Function.Surjective (mfderiv (𝓡 1) (𝓡 1) F x) := by
  refine (tischlerTheorem_nonvanishingClosed1Form
    tischler_hasIntegralFirstCohomologySpan_circle).mp ⟨circleAngularClosedForm, ?_, ?_⟩
  · exact (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
      ((mem_closedForms_iff_mextDerivₗ_eq_zero (𝓡 1) _).mp circleAngularClosedForm.2)
  · intro x
    rw [coe_circleAngularClosedForm]
    exact circleAngularForm_ne_zero x

end Tischler

/-! ### 2. Oriented Principal `S¹`-Bundle Groups and the Milnor–Wood Inequality -/

section MilnorWood

/-- Generators `a_i`, `b_i`, and central fiber `h` of the oriented principal `S¹`-bundle group over
a closed oriented genus-`g` surface. -/
inductive CircleBundleGen (g : ℕ) : Type
  | a (i : Fin g) : CircleBundleGen g
  | b (i : Fin g) : CircleBundleGen g
  | h : CircleBundleGen g
  deriving DecidableEq

/-- Relator index type for `CircleBundleGroup g e`. -/
inductive CircleBundleRelIdx (g : ℕ) : Type
  | commA (i : Fin g) : CircleBundleRelIdx g
  | commB (i : Fin g) : CircleBundleRelIdx g
  | surface : CircleBundleRelIdx g

/-- Defining relator words for the oriented principal `S¹`-bundle of Euler number `e` over `Σ_g`. -/
def circleBundleRelWord (g : ℕ) (e : ℤ) :
    CircleBundleRelIdx g → FreeGroup (CircleBundleGen g)
  | .commA i => ⁅FreeGroup.of (CircleBundleGen.a i), FreeGroup.of CircleBundleGen.h⁆
  | .commB i => ⁅FreeGroup.of (CircleBundleGen.b i), FreeGroup.of CircleBundleGen.h⁆
  | .surface =>
      (List.ofFn fun i : Fin g ↦
        ⁅FreeGroup.of (CircleBundleGen.a i), FreeGroup.of (CircleBundleGen.b i)⁆).prod *
        (FreeGroup.of CircleBundleGen.h ^ e)⁻¹

/-- Fundamental group of the oriented principal `S¹`-bundle of Euler number `e` over the closed
oriented genus-`g` surface `Σ_g`. -/
abbrev CircleBundleGroup (g : ℕ) (e : ℤ) : Type :=
  PresentedGroup (Set.range (circleBundleRelWord g e))

namespace CircleBundleGroup

variable {g : ℕ} {e : ℤ}

/-- First handle generator `a_i` of `CircleBundleGroup g e`. -/
def a (i : Fin g) : CircleBundleGroup g e := PresentedGroup.of (.a i)

/-- Second handle generator `b_i` of `CircleBundleGroup g e`. -/
def b (i : Fin g) : CircleBundleGroup g e := PresentedGroup.of (.b i)

/-- Central fiber generator `h` of `CircleBundleGroup g e`. -/
def h : CircleBundleGroup g e := PresentedGroup.of .h

/-- Definitional unfolding of `CircleBundleGroup.a`. -/
theorem a_def (i : Fin g) : (a i : CircleBundleGroup g e) = PresentedGroup.of (.a i) := by rfl

/-- Definitional unfolding of `CircleBundleGroup.b`. -/
theorem b_def (i : Fin g) : (b i : CircleBundleGroup g e) = PresentedGroup.of (.b i) := by rfl

/-- Definitional unfolding of `CircleBundleGroup.h`. -/
theorem h_def : (h : CircleBundleGroup g e) = PresentedGroup.of .h := by rfl

/-- Commutation relation `⁅a i, h⁆ = 1` in `CircleBundleGroup g e`. -/
theorem comm_a_h (i : Fin g) :
    ⁅(a i : CircleBundleGroup g e), (h : CircleBundleGroup g e)⁆ = 1 := by
  simp only [a_def, h_def, PresentedGroup.of, commutatorElement_def, ← _root_.map_inv,
    ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.commA i, rfl⟩

/-- Commutation relation `⁅b i, h⁆ = 1` in `CircleBundleGroup g e`. -/
theorem comm_b_h (i : Fin g) :
    ⁅(b i : CircleBundleGroup g e), (h : CircleBundleGroup g e)⁆ = 1 := by
  simp only [b_def, h_def, PresentedGroup.of, commutatorElement_def, ← _root_.map_inv,
    ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.commB i, rfl⟩

/-- Surface Euler relation `(∏_i ⁅a i, b i⁆) = h ^ e` in `CircleBundleGroup g e`. -/
theorem surface_rel :
    (List.ofFn fun i : Fin g ↦
      ⁅(a i : CircleBundleGroup g e), (b i : CircleBundleGroup g e)⁆).prod = h ^ e := by
  refine eq_of_mul_inv_eq_one ?_
  have h1 : PresentedGroup.mk (Set.range (circleBundleRelWord g e))
      ((List.ofFn fun i : Fin g ↦ ⁅FreeGroup.of (CircleBundleGen.a i),
        FreeGroup.of (CircleBundleGen.b i)⁆).prod * (FreeGroup.of CircleBundleGen.h ^ e)⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨.surface, rfl⟩
  simp only [commutatorElement_def, a_def, b_def, h_def, PresentedGroup.of] at h1 ⊢
  simpa only [_root_.map_mul, _root_.map_inv, _root_.map_zpow, map_list_prod, List.map_ofFn,
    Function.comp_def] using h1

/-- Universal property of `CircleBundleGroup g e`. -/
def lift {G : Type*} [Group G] (fa fb : Fin g → G) (fh : G)
    (ha : ∀ i, ⁅fa i, fh⁆ = 1) (hb : ∀ i, ⁅fb i, fh⁆ = 1)
    (hsurf : (List.ofFn fun i ↦ ⁅fa i, fb i⁆).prod = fh ^ e) :
    CircleBundleGroup g e →* G :=
  PresentedGroup.toGroup (f := fun x ↦ match x with
    | .a i => fa i
    | .b i => fb i
    | .h => fh) <| by
    rintro _ ⟨idx, rfl⟩
    cases idx with
    | commA i => simpa [circleBundleRelWord, commutatorElement_def] using ha i
    | commB i => simpa [circleBundleRelWord, commutatorElement_def] using hb i
    | surface =>
      simpa [circleBundleRelWord, commutatorElement_def, map_list_prod, List.map_ofFn,
        Function.comp_def] using mul_inv_eq_one.mpr hsurf

/-- Evaluation of `CircleBundleGroup.lift` on handle generator `a i`. -/
@[simp, grind =] theorem lift_a {G : Type*} [Group G] (fa fb : Fin g → G) (fh : G)
    (ha : ∀ i, ⁅fa i, fh⁆ = 1) (hb : ∀ i, ⁅fb i, fh⁆ = 1)
    (hsurf : (List.ofFn fun i ↦ ⁅fa i, fb i⁆).prod = fh ^ e) (i : Fin g) :
    lift fa fb fh ha hb hsurf (a i) = fa i :=
  PresentedGroup.toGroup.of _

/-- Evaluation of `CircleBundleGroup.lift` on handle generator `b i`. -/
@[simp, grind =] theorem lift_b {G : Type*} [Group G] (fa fb : Fin g → G) (fh : G)
    (ha : ∀ i, ⁅fa i, fh⁆ = 1) (hb : ∀ i, ⁅fb i, fh⁆ = 1)
    (hsurf : (List.ofFn fun i ↦ ⁅fa i, fb i⁆).prod = fh ^ e) (i : Fin g) :
    lift fa fb fh ha hb hsurf (b i) = fb i :=
  PresentedGroup.toGroup.of _

/-- Evaluation of `CircleBundleGroup.lift` on central fiber generator `h`. -/
@[simp, grind =] theorem lift_h {G : Type*} [Group G] (fa fb : Fin g → G) (fh : G)
    (ha : ∀ i, ⁅fa i, fh⁆ = 1) (hb : ∀ i, ⁅fb i, fh⁆ = 1)
    (hsurf : (List.ofFn fun i ↦ ⁅fa i, fb i⁆).prod = fh ^ e) :
    lift fa fb fh ha hb hsurf h = fh :=
  PresentedGroup.toGroup.of _

/-- Extensionality for homomorphisms out of `CircleBundleGroup g e`. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {φ ψ : CircleBundleGroup g e →* G}
    (ha : ∀ i, φ (a i) = ψ (a i)) (hb : ∀ i, φ (b i) = ψ (b i))
    (hh : φ h = ψ h) : φ = ψ :=
  PresentedGroup.ext fun x ↦ match x with
    | .a i => ha i
    | .b i => hb i
    | .h => hh

/-- Canonical quotient homomorphism from `CircleBundleGroup g e` onto the closed surface group
`TauCeti.SurfaceGroup.Orientable g 0` killing the central fiber `h`. -/
def toSurfaceGroup (g : ℕ) (e : ℤ) :
    CircleBundleGroup g e →* TauCeti.SurfaceGroup.Orientable g 0 :=
  lift (fun i ↦ (TauCeti.SurfaceGroup.Orientable.a g 0 i)⁻¹)
    (fun i ↦ (TauCeti.SurfaceGroup.Orientable.b g 0 i)⁻¹) 1
    (fun i ↦ by simp [commutatorElement_def])
    (fun i ↦ by simp [commutatorElement_def])
    (by
      have hw := TauCeti.SurfaceGroup.Orientable.orientableWord_a_b_peripheral g 0
      rw [TauCeti.SurfaceGroup.orientableWord_def] at hw
      simpa [commutatorElement_def, List.ofFn_zero, List.prod_nil, mul_one, one_zpow] using hw)

/-- Evaluation of `toSurfaceGroup` on handle generators `a i`. -/
@[simp] theorem toSurfaceGroup_a (g : ℕ) (e : ℤ) (i : Fin g) :
    toSurfaceGroup g e (a i) = (TauCeti.SurfaceGroup.Orientable.a g 0 i)⁻¹ :=
  lift_a _ _ _ _ _ _ i

/-- Evaluation of `toSurfaceGroup` on handle generators `b i`. -/
@[simp] theorem toSurfaceGroup_b (g : ℕ) (e : ℤ) (i : Fin g) :
    toSurfaceGroup g e (b i) = (TauCeti.SurfaceGroup.Orientable.b g 0 i)⁻¹ :=
  lift_b _ _ _ _ _ _ i

/-- `toSurfaceGroup` kills the central fiber generator `h`. -/
@[simp] theorem toSurfaceGroup_h (g : ℕ) (e : ℤ) :
    toSurfaceGroup g e h = 1 :=
  lift_h _ _ _ _ _ _

/-- `toSurfaceGroup` is surjective onto `TauCeti.SurfaceGroup.Orientable g 0`. -/
theorem toSurfaceGroup_surjective (g : ℕ) (e : ℤ) :
    Function.Surjective (toSurfaceGroup g e) := by
  intro y
  change y ∈ (toSurfaceGroup g e).range
  refine QuotientGroup.induction_on y fun w ↦ ?_
  change (PresentedGroup.mk _ w : TauCeti.SurfaceGroup.Orientable g 0) ∈ (toSurfaceGroup g e).range
  induction w using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    exact Subgroup.one_mem _
  | of x =>
    cases x with
    | a i =>
      refine ⟨(a i)⁻¹, ?_⟩
      rw [_root_.map_inv, toSurfaceGroup_a, inv_inv, TauCeti.SurfaceGroup.Orientable.a_def]
      rfl
    | b i =>
      refine ⟨(b i)⁻¹, ?_⟩
      rw [_root_.map_inv, toSurfaceGroup_b, inv_inv, TauCeti.SurfaceGroup.Orientable.b_def]
      rfl
    | peripheral j => exact Fin.elim0 j
  | inv_of x hx =>
    rw [_root_.map_inv]
    exact Subgroup.inv_mem _ hx
  | mul x₁ x₂ hx₁ hx₂ =>
    rw [_root_.map_mul]
    exact Subgroup.mul_mem _ hx₁ hx₂

end CircleBundleGroup

/-- Monotonicity of `CircleDeg1Lift.unitTranslationNumber` with respect to the pointwise order. -/
theorem milnorWood_unitTranslationNumber_mono {f g : Units CircleDeg1Lift}
    (h : (f : CircleDeg1Lift) ≤ (g : CircleDeg1Lift)) :
    CircleDeg1Lift.unitTranslationNumber f ≤ CircleDeg1Lift.unitTranslationNumber g :=
  CircleDeg1Lift.translationNumber_mono h

/-- Conjugacy invariance of `CircleDeg1Lift.unitTranslationNumber`. -/
@[simp] theorem milnorWood_unitTranslationNumber_conj (a b : Units CircleDeg1Lift) :
    CircleDeg1Lift.unitTranslationNumber (a * b * a⁻¹) =
      CircleDeg1Lift.unitTranslationNumber b := by
  rw [CircleDeg1Lift.unitTranslationNumber_apply, CircleDeg1Lift.unitTranslationNumber_apply]
  exact CircleDeg1Lift.translationNumber_conj_eq a (b : CircleDeg1Lift)

/-- Translation equivariance of `unitTranslationNumber` under central integer shifts. -/
theorem milnorWood_unitTranslationNumber_intShiftHom_mul (k : ℤ)
    (f : Units CircleDeg1Lift) :
    CircleDeg1Lift.unitTranslationNumber
        (CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd k) * f) =
      k + CircleDeg1Lift.unitTranslationNumber f := by
  rw [CircleDeg1Lift.unitTranslationNumber_apply, Units.val_mul,
    CircleDeg1Lift.translationNumber_mul_of_commute, ← CircleDeg1Lift.unitTranslationNumber_apply,
    ← CircleDeg1Lift.unitTranslationNumber_apply, CircleDeg1Lift.unitTranslationNumber_intShiftHom]
  have hmem := CircleDeg1Lift.intShiftHom_mem_center (Multiplicative.ofAdd k)
  change (CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd k) : CircleDeg1Lift) *
      (f : CircleDeg1Lift) =
    (f : CircleDeg1Lift) * (CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd k) : CircleDeg1Lift)
  rw [← Units.val_mul, ← Units.val_mul, (Subgroup.mem_center_iff.mp hmem) f]

/-- Wood's commutator crossing lemma: every commutator `⁅a, b⁆` in `Units CircleDeg1Lift` takes
at least one value strictly below `x₁ + 1` and at least one value strictly above `x₂ - 1`. -/
theorem milnorWood_commutator_exists_lt_and_gt (a b : Units CircleDeg1Lift) :
    (∃ x₁ : ℝ, ((⁅a, b⁆ : Units CircleDeg1Lift) : CircleDeg1Lift) x₁ < x₁ + 1) ∧
      (∃ x₂ : ℝ, x₂ - 1 < ((⁅a, b⁆ : Units CircleDeg1Lift) : CircleDeg1Lift) x₂) := by
  have hcomm_eval (x : ℝ) : ((⁅a, b⁆ : Units CircleDeg1Lift) : CircleDeg1Lift)
      ((b : CircleDeg1Lift) x) = ((a * b * a⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) x := by
    change ((a * b * a⁻¹ * b⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift)
      ((b : CircleDeg1Lift) x) = _
    rw [Units.val_mul, CircleDeg1Lift.mul_apply, CircleDeg1Lift.units_inv_apply_apply]
  constructor
  · by_contra! hge
    have hle : ((CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) * b :
          Units CircleDeg1Lift) : CircleDeg1Lift) ≤
        ((a * b * a⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) := fun x ↦ by
      have hx := hge ((b : CircleDeg1Lift) x)
      rw [hcomm_eval x] at hx
      rw [Units.val_mul, CircleDeg1Lift.mul_apply, CircleDeg1Lift.intShiftHom_apply,
        Int.cast_one]
      linarith
    have htau := milnorWood_unitTranslationNumber_mono hle
    rw [milnorWood_unitTranslationNumber_intShiftHom_mul, Int.cast_one,
      milnorWood_unitTranslationNumber_conj] at htau
    linarith
  · by_contra! hle
    have hle' : ((a * b * a⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) ≤
        ((CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (-1)) * b :
          Units CircleDeg1Lift) : CircleDeg1Lift) := fun x ↦ by
      have hx := hle ((b : CircleDeg1Lift) x)
      rw [hcomm_eval x] at hx
      have hrhs : ((CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (-1)) * b :
            Units CircleDeg1Lift) : CircleDeg1Lift) x = (-1 : ℝ) + (b : CircleDeg1Lift) x := by
        rw [Units.val_mul, CircleDeg1Lift.mul_apply, CircleDeg1Lift.intShiftHom_apply]
        push_cast; rfl
      rw [hrhs]
      linarith
    have htau := milnorWood_unitTranslationNumber_mono hle'
    rw [milnorWood_unitTranslationNumber_intShiftHom_mul, milnorWood_unitTranslationNumber_conj]
      at htau
    push_cast at htau
    linarith

/-- Wood's sharp commutator bound: `|⁅a, b⁆ x - x| < 2` for all `a, b : Units CircleDeg1Lift`
and all `x : ℝ`. -/
theorem milnorWood_commutator_bounds (a b : Units CircleDeg1Lift) (x : ℝ) :
    x - 2 < ((⁅a, b⁆ : Units CircleDeg1Lift) : CircleDeg1Lift) x ∧
      ((⁅a, b⁆ : Units CircleDeg1Lift) : CircleDeg1Lift) x < x + 2 := by
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := milnorWood_commutator_exists_lt_and_gt a b
  let c : CircleDeg1Lift := ((⁅a, b⁆ : Units CircleDeg1Lift) : CircleDeg1Lift)
  constructor
  · let m : ℤ := ⌊x - x₂⌋
    have hm1 : x - 1 < x₂ + (m : ℝ) := by
      have := Int.lt_floor_add_one (x - x₂)
      dsimp [m]; linarith
    have hm2 : x₂ + (m : ℝ) ≤ x := by
      have := Int.floor_le (x - x₂)
      dsimp [m]; linarith
    calc x - 2 = (x - 1) - 1 := by ring
      _ < (x₂ + (m : ℝ)) - 1 := by linarith
      _ = (x₂ - 1) + (m : ℝ) := by ring
      _ < c x₂ + (m : ℝ) := by linarith
      _ = c (x₂ + (m : ℝ)) := (c.map_add_int x₂ m).symm
      _ ≤ c x := c.mono hm2
  · let k : ℤ := ⌈x - x₁⌉
    have hk1 : x ≤ x₁ + (k : ℝ) := by
      have := Int.le_ceil (x - x₁)
      dsimp [k]; linarith
    have hk2 : x₁ + (k : ℝ) < x + 1 := by
      have := Int.ceil_lt_add_one (x - x₁)
      dsimp [k]; linarith
    calc c x ≤ c (x₁ + (k : ℝ)) := c.mono hk1
      _ = c x₁ + (k : ℝ) := c.map_add_int x₁ k
      _ < (x₁ + 1) + (k : ℝ) := by linarith
      _ = (x₁ + (k : ℝ)) + 1 := by ring
      _ < (x + 1) + 1 := by linarith
      _ = x + 2 := by ring

private lemma milnorWood_list_commutator_prod_bounds :
    ∀ (l : List (Units CircleDeg1Lift × Units CircleDeg1Lift)), l ≠ [] →
      let c : Units CircleDeg1Lift := (l.map fun p ↦ ⁅p.1, p.2⁆).prod
      ∀ x : ℝ, x - 2 * (l.length : ℝ) < (c : CircleDeg1Lift) x ∧
        (c : CircleDeg1Lift) x < x + 2 * (l.length : ℝ)
  | [], h => absurd rfl h
  | [p], _ => by
    intro c x
    simpa [c, List.prod_singleton] using milnorWood_commutator_bounds p.1 p.2 x
  | p :: q :: t, _ => by
    intro c x
    have hne : q :: t ≠ [] := List.cons_ne_nil q t
    have ih := milnorWood_list_commutator_prod_bounds (q :: t) hne
    set tailProd : Units CircleDeg1Lift := ((q :: t).map fun r ↦ ⁅r.1, r.2⁆).prod
    have hp := milnorWood_commutator_bounds p.1 p.2 ((tailProd : CircleDeg1Lift) x)
    have hxt := ih x
    have hlen : ((p :: q :: t).length : ℝ) = 1 + ((q :: t).length : ℝ) := by
      simp [Nat.cast_add]; ring
    have hc : (c : CircleDeg1Lift) x =
        ((⁅p.1, p.2⁆ : Units CircleDeg1Lift) : CircleDeg1Lift) ((tailProd : CircleDeg1Lift) x) := by
      change (((⁅p.1, p.2⁆ * tailProd : Units CircleDeg1Lift) : CircleDeg1Lift)) x = _
      rw [Units.val_mul, CircleDeg1Lift.mul_apply]
    rw [hc, hlen]
    constructor <;> linarith [hp.1, hp.2, hxt.1, hxt.2]

/-- **Milnor–Wood Inequality**: for any flat `Homeo⁺(S¹)` holonomy representation
`ρ : CircleBundleGroup g e →* Units CircleDeg1Lift` sending the central fiber generator `h` to the
unit integer translation `intShiftHom (ofAdd 1)`, the Euler number satisfies
`|e| ≤ max 0 (2 * (g : ℤ) - 2)`. -/
theorem milnorWood_circleBundle_eulerBound (g : ℕ) (e : ℤ)
    (ρ : CircleBundleGroup g e →* Units CircleDeg1Lift)
    (hρ : ρ CircleBundleGroup.h = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)) :
    |e| ≤ max 0 (2 * (g : ℤ) - 2) := by
  have hsurf := congrArg ρ (CircleBundleGroup.surface_rel (g := g) (e := e))
  rw [_root_.map_zpow, hρ, ← _root_.map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one] at hsurf
  cases g with
  | zero =>
    -- Step 1 (`g = 0`): empty commutator product forces `e = 0`.
    simp only [List.ofFn_zero, List.prod_nil, map_one] at hsurf
    have he0 : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd e :=
      CircleDeg1Lift.injective_intShiftHom (by simpa using hsurf)
    have he : e = 0 := by simpa using Multiplicative.toAdd.congr_arg he0 |>.symm
    subst he; simp
  | succ k =>
    cases k with
    | zero =>
      -- Step 2 (`g = 1`): conjugacy invariance of translation number forces `e = 0`.
      have hcomm : ⁅ρ (CircleBundleGroup.a 0), ρ (CircleBundleGroup.b 0)⁆ =
          CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd e) := by
        simpa [List.ofFn_succ, List.ofFn_zero, List.prod_singleton] using hsurf
      have hconj : ρ (CircleBundleGroup.a 0) * ρ (CircleBundleGroup.b 0) *
            (ρ (CircleBundleGroup.a 0))⁻¹ =
          CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd e) * ρ (CircleBundleGroup.b 0) := by
        rw [← hcomm, commutatorElement_def]
        group
      have htau := congrArg CircleDeg1Lift.unitTranslationNumber hconj
      rw [milnorWood_unitTranslationNumber_conj,
        milnorWood_unitTranslationNumber_intShiftHom_mul] at htau
      have he0 : (e : ℝ) = ((0 : ℤ) : ℝ) := by rw [Int.cast_zero]; linarith
      have he : e = 0 := Int.cast_injective he0
      subst he; simp
    | succ m =>
      -- Step 3 (`g = m + 2 ≥ 2`): peel off the last handle and bound the prefix by `±2(g - 1)`.
      let n : ℕ := m + 1
      have hlist : (List.ofFn fun i : Fin (n + 1) ↦
            ⁅ρ (CircleBundleGroup.a i), ρ (CircleBundleGroup.b i)⁆).prod =
          CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd e) := by
        simpa [map_list_prod, List.map_ofFn, Function.comp_def] using hsurf
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at hlist
      let pref : List (Units CircleDeg1Lift × Units CircleDeg1Lift) :=
        List.ofFn fun i : Fin n ↦
          (ρ (CircleBundleGroup.a i.castSucc), ρ (CircleBundleGroup.b i.castSucc))
      have hpref_ne : pref ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp [pref, n] at this
      let c : Units CircleDeg1Lift := (pref.map fun p ↦ ⁅p.1, p.2⁆).prod
      have hc_eq : (List.ofFn fun i : Fin n ↦
          ⁅ρ (CircleBundleGroup.a i.castSucc), ρ (CircleBundleGroup.b i.castSucc)⁆).prod = c := by
        simp [c, pref, List.map_ofFn, Function.comp_def]
      let A := ρ (CircleBundleGroup.a (Fin.last n))
      let B := ρ (CircleBundleGroup.b (Fin.last n))
      let U : Units CircleDeg1Lift := A * B * A⁻¹
      rw [hc_eq] at hlist
      have hconj_eq : c * U = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd e) * B := by
        calc c * U = (c * ⁅A, B⁆) * B := by
              dsimp [U]; rw [commutatorElement_def]; group
          _ = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd e) * B := by rw [hlist]
      have hbounds := milnorWood_list_commutator_prod_bounds pref hpref_ne
      have hlen : pref.length = n := by simp [pref, n]
      have hupper : ((CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd e) * B :
            Units CircleDeg1Lift) : CircleDeg1Lift) ≤
          ((CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (2 * (n : ℤ))) * U :
            Units CircleDeg1Lift) : CircleDeg1Lift) := fun x ↦ by
        rw [← hconj_eq, Units.val_mul c U, CircleDeg1Lift.mul_apply,
          Units.val_mul (CircleDeg1Lift.intShiftHom _) U, CircleDeg1Lift.mul_apply,
          CircleDeg1Lift.intShiftHom_apply]
        have hb := (hbounds ((U : CircleDeg1Lift) x)).2
        rw [hlen] at hb
        push_cast
        linarith
      have hlower : ((CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (-2 * (n : ℤ))) * U :
            Units CircleDeg1Lift) : CircleDeg1Lift) ≤
          ((CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd e) * B :
            Units CircleDeg1Lift) : CircleDeg1Lift) := fun x ↦ by
        rw [← hconj_eq, Units.val_mul c U, CircleDeg1Lift.mul_apply,
          Units.val_mul (CircleDeg1Lift.intShiftHom _) U, CircleDeg1Lift.mul_apply,
          CircleDeg1Lift.intShiftHom_apply]
        have hb := (hbounds ((U : CircleDeg1Lift) x)).1
        rw [hlen] at hb
        push_cast
        linarith
      have htau_up := milnorWood_unitTranslationNumber_mono hupper
      have htau_low := milnorWood_unitTranslationNumber_mono hlower
      rw [milnorWood_unitTranslationNumber_intShiftHom_mul,
        milnorWood_unitTranslationNumber_intShiftHom_mul] at htau_up htau_low
      have htauU : CircleDeg1Lift.unitTranslationNumber U =
          CircleDeg1Lift.unitTranslationNumber B := milnorWood_unitTranslationNumber_conj A B
      rw [htauU] at htau_up htau_low
      push_cast at htau_up htau_low
      have he_le : e ≤ 2 * (n : ℤ) := by
        have hcast : ((2 * (n : ℤ) : ℤ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
        exact_mod_cast (by linarith : (e : ℝ) ≤ ((2 * (n : ℤ) : ℤ) : ℝ))
      have hle_e : -(2 * (n : ℤ)) ≤ e := by
        have hcast : ((-(2 * (n : ℤ)) : ℤ) : ℝ) = -2 * (n : ℝ) := by push_cast; ring
        exact_mod_cast (by linarith : ((-(2 * (n : ℤ)) : ℤ) : ℝ) ≤ (e : ℝ))
      have habs : |e| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨hle_e, he_le⟩
      have hmax : (2 * (n : ℤ)) ≤ max 0 (2 * ((m + 2 : ℕ) : ℤ) - 2) := by
        apply le_max_of_le_right
        dsimp [n]; omega
      exact habs.trans hmax

/-- Flat trivial-Euler (`e = 0`) circle-bundle holonomy representation for every genus `g`. -/
def circleBundleTrivialHolonomy (g : ℕ) : CircleBundleGroup g 0 →* Units CircleDeg1Lift :=
  CircleBundleGroup.lift (fun _ ↦ 1) (fun _ ↦ 1)
    (CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1))
    (fun _ ↦ by simp [commutatorElement_def])
    (fun _ ↦ by simp [commutatorElement_def])
    (by simp)

/-- The trivial-Euler holonomy representation satisfies the central fiber normalization. -/
@[simp] theorem circleBundleTrivialHolonomy_h (g : ℕ) :
    circleBundleTrivialHolonomy g CircleBundleGroup.h =
      CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) :=
  CircleBundleGroup.lift_h _ _ _ _ _ _

private def sinPerturbFun (x : ℝ) : ℝ :=
  x + (1 / 8 : ℝ) * Real.sin (2 * Real.pi * x)

private lemma sinPerturbFun_hasDerivAt (x : ℝ) :
    HasDerivAt sinPerturbFun (1 + (Real.pi / 4) * Real.cos (2 * Real.pi * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h1
  have h3 : HasDerivAt (fun t : ℝ ↦ t + (1 / 8 : ℝ) * Real.sin (2 * Real.pi * t))
      (1 + (1 / 8 : ℝ) * (Real.cos (2 * Real.pi * x) * (2 * Real.pi))) x :=
    (hasDerivAt_id x).add (h2.const_mul (1 / 8 : ℝ))
  have hval : 1 + (1 / 8 : ℝ) * (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) =
      1 + (Real.pi / 4) * Real.cos (2 * Real.pi * x) := by ring
  rw [hval] at h3
  exact h3

private lemma strictMono_sinPerturbFun : StrictMono sinPerturbFun := by
  apply strictMono_of_deriv_pos (f := sinPerturbFun)
  intro x
  rw [(sinPerturbFun_hasDerivAt x).deriv]
  have hcos : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [Real.pi_pos]

private lemma sinPerturbFun_add_one (x : ℝ) :
    sinPerturbFun (x + 1) = sinPerturbFun x + 1 := by
  dsimp only [sinPerturbFun]
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
  ring

private lemma sinPerturbFun_surjective : Function.Surjective sinPerturbFun := by
  have hcont : Continuous sinPerturbFun := by
    unfold sinPerturbFun; fun_prop
  intro y
  have hlo : sinPerturbFun (y - 1) ≤ y := by
    dsimp only [sinPerturbFun]
    have hs := Real.sin_le_one (2 * Real.pi * (y - 1))
    linarith
  have hhi : y ≤ sinPerturbFun (y + 1) := by
    dsimp only [sinPerturbFun]
    have hs := Real.neg_one_le_sin (2 * Real.pi * (y + 1))
    linarith
  have hmem : y ∈ Set.Icc (sinPerturbFun (y - 1)) (sinPerturbFun (y + 1)) := ⟨hlo, hhi⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1) hcont.continuousOn hmem
  exact ⟨x, hx⟩

private def sinPerturbLift : CircleDeg1Lift where
  toFun := sinPerturbFun
  monotone' := strictMono_sinPerturbFun.monotone
  map_add_one' := sinPerturbFun_add_one

private lemma sinPerturbLift_isUnit : IsUnit sinPerturbLift :=
  CircleDeg1Lift.isUnit_iff_bijective.mpr
    ⟨strictMono_sinPerturbFun.injective, sinPerturbFun_surjective⟩

/-- The group `Units CircleDeg1Lift` of orientation-preserving circle homeomorphism lifts is
non-abelian: there exist elements with nontrivial commutator. -/
theorem milnorWood_exists_nontrivial_commutator :
    ∃ a b : Units CircleDeg1Lift, ⁅a, b⁆ ≠ 1 := by
  let a : Units CircleDeg1Lift := CircleDeg1Lift.translate (Multiplicative.ofAdd (1 / 2 : ℝ))
  let b : Units CircleDeg1Lift := sinPerturbLift_isUnit.unit
  refine ⟨a, b, fun h1 ↦ ?_⟩
  have hconj : a * b * a⁻¹ = b := by
    have hcomm : a * b * a⁻¹ * b⁻¹ = 1 := by simpa [commutatorElement_def] using h1
    calc a * b * a⁻¹ = (a * b * a⁻¹ * b⁻¹) * b := by group
      _ = 1 * b := by rw [hcomm]
      _ = b := one_mul b
  have hev := congrArg (fun u : Units CircleDeg1Lift ↦ (u : CircleDeg1Lift) (1 / 4 : ℝ)) hconj
  have hsin_neg : Real.sin (2 * Real.pi * (-1 / 4 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two]
  have hsin_pos : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hbu : ∀ x, (b : CircleDeg1Lift) x = sinPerturbFun x := fun x ↦ by
    dsimp [b]; rfl
  rw [Units.val_mul, Units.val_mul, CircleDeg1Lift.mul_apply, CircleDeg1Lift.mul_apply,
    CircleDeg1Lift.translate_inv_apply, hbu, hbu, CircleDeg1Lift.translate_apply] at hev
  dsimp [sinPerturbFun] at hev
  rw [show (-(1 / 2 : ℝ)) + 1 / 4 = -1 / 4 by ring, hsin_neg, hsin_pos] at hev
  linarith

end MilnorWood

end PaperLib.LowDimTopology.Foliation
