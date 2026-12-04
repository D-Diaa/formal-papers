/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.VolumeDivergence
public import PaperLib.Geometry.Manifold.CartanCalculus

import PaperLib.Geometry.HamiltonianCircle.CartanCohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Top-Form Proportionality Ratios and Conformal Lie Derivatives of Wedge Powers

On a smooth manifold $M$ modeled on a real normed space $E$, this module develops two foundational
tools for volume and top-degree differential forms in `TauCeti.SmoothForm`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`C^∞`-linearity of exterior products and Lie derivatives of wedge powers**: smooth-function
   bilinearity of `SmoothForm.wedge`, the exterior-derivative Leibniz formula
   `SmoothForm.mextDerivₗ_smul_contMDiffMap_one` on one-forms, the even-degree Lie-derivative
   power rule $\mathcal{L}_X(\beta^{n + 1}) = (n + 1)\,\beta^n \wedge \mathcal{L}_X \beta$
   (`SmoothForm.lieDeriv_wedgePow_succ`), and the conformal contact scaling law
   $\mathcal{L}_X(\alpha \wedge (d\alpha)^n) = (n + 1)c\,\alpha \wedge (d\alpha)^n$ whenever
   $\mathcal{L}_X \alpha = c\,\alpha$ (`SmoothForm.lieDeriv_contactTopForm_of_lieDeriv_eq_smul`
   and `SmoothForm.lieDeriv_contactVolumeForm_of_lieDeriv_eq_smul`).
2. **Smooth top-form proportionality (`SmoothForm.topFormRatio`)**: when $E$ has finite real
   dimension $m$ and $\mu \in \Omega^m(M)$ vanishes nowhere, every smooth $m$-form
   $\nu \in \Omega^m(M)$ factors uniquely as $\nu = f \cdot \mu$ for a smooth scalar function
   $f = \mathrm{topFormRatio}\;\mu\;\nu \in C^\infty(M, \mathbb{R})$. This induces a canonical
   $C^\infty(M, \mathbb{R})$-linear equivalence `SmoothForm.topFormRatioLinearEquiv`, expresses
   how top-form ratios transform under Lie derivatives (`SmoothForm.topFormRatio_lieDeriv`), and
   preserves nonvanishing under pullback along smooth local diffeomorphisms
   (`SmoothForm.topFormRatio_mpullback_ne_zero_of_isLocalDiffeomorph`).

## Main definitions

* `TauCeti.SmoothForm.topFormRatio`: smooth proportionality ratio `f = ν / μ ∈ C^∞⟮I, M; ℝ⟯`
  with respect to a nowhere-vanishing smooth top-degree form `μ`.
* `TauCeti.SmoothForm.topFormRatioLinearEquiv`: canonical `C^∞⟮I, M; ℝ⟯`-linear isomorphism
  `SmoothForm I M ℝ m ≃ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯` induced by `μ`.

## Main results

* `TauCeti.SmoothForm.wedge_smul_contMDiffMap_left`,
  `TauCeti.SmoothForm.wedge_smul_contMDiffMap_right`,
  `TauCeti.SmoothForm.mextDerivₗ_smul_contMDiffMap_one`: `C^∞`-linearity of `wedge` and product
  rule for `mextDerivₗ` on scalar multiples of one-forms.
* `TauCeti.SmoothForm.lieDeriv_wedgePow_zero`, `TauCeti.SmoothForm.lieDeriv_wedgePow_succ`,
  `TauCeti.SmoothForm.lieDeriv_wedgePow_of_lieDeriv_eq_smul`: Lie derivatives of exterior powers.
* `TauCeti.SmoothForm.wedge_lieDeriv_wedgePow_of_eq_smul_add_wedge`,
  `TauCeti.SmoothForm.lieDeriv_contactTopForm_of_lieDeriv_eq_smul`,
  `TauCeti.SmoothForm.lieDeriv_contactVolumeForm_of_lieDeriv_eq_smul`: conformal Lie-derivative
  laws for contact top and volume forms.
* `TauCeti.SmoothForm.topFormRatio_apply_basis`, `TauCeti.SmoothForm.topFormRatio_smul`,
  `TauCeti.SmoothForm.eq_topFormRatio_of_smul`, `TauCeti.SmoothForm.smul_eq_iff_eq_topFormRatio`,
  `TauCeti.SmoothForm.existsUnique_smul_of_topForm_ne_zero`: basis independence, reconstruction,
  and uniqueness of top-form proportionality ratios.
* `TauCeti.SmoothForm.topFormRatio_self`, `TauCeti.SmoothForm.topFormRatio_zero`,
  `TauCeti.SmoothForm.topFormRatio_add`, `TauCeti.SmoothForm.topFormRatio_neg`,
  `TauCeti.SmoothForm.topFormRatio_sub`, `TauCeti.SmoothForm.topFormRatio_smul_contMDiffMap`,
  `TauCeti.SmoothForm.topFormRatio_smul_self`, `TauCeti.SmoothForm.topFormRatio_smul_real`:
  `C^∞⟮I, M; ℝ⟯`-linearity and algebraic laws for `topFormRatio`.
* `TauCeti.SmoothForm.topFormRatio_lieDeriv`, `TauCeti.SmoothForm.topFormRatio_apply_eq_zero_iff`,
  `TauCeti.SmoothForm.topFormRatio_apply_ne_zero_iff`,
  `TauCeti.SmoothForm.topFormRatio_mpullback_ne_zero_of_isLocalDiffeomorphAt`,
  `TauCeti.SmoothForm.topFormRatio_mpullback_ne_zero_of_isLocalDiffeomorph`: Lie-derivative ratio
  formula and nonvanishing under local diffeomorphism pullbacks.
* `TauCeti.SmoothForm.topFormRatio_standardContactForm_smul`,
  `TauCeti.SmoothForm.topFormRatio_lieDeriv_standardContactForm_z`: concrete evaluations on
  standard contact `ℝ³`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  vol. 218, Springer, 2012, `doi:10.1007/978-1-4419-9982-5`.
* S. Morita, *Geometry of Differential Forms*, Translations of Mathematical Monographs,
  vol. 201, American Mathematical Society, 2001, `doi:10.1090/mmono/201`.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics, vol. 94, Springer, 1983, `doi:10.1007/978-1-4757-1799-0`.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics, vol. 82, Springer, 1982, `doi:10.1007/978-1-4757-3951-0`.

## Tags

differential forms, top form, volume form, Lie derivative, Cartan calculus, contact geometry
-/

public section

open Bundle Filter Manifold Module VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

/-! ### 1. Lie Derivative of Wedge Powers and Conformal Contact Top Forms -/

section LieDerivWedgePow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Left `C^∞⟮I, M; ℝ⟯`-linearity of the exterior product of smooth differential forms. -/
@[simp, grind =]
theorem wedge_smul_contMDiffMap_left [IsManifold I 1 M] {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    wedge (f • φ) ψ = f • wedge φ ψ := by
  apply Subtype.ext; funext x
  rw [coe_wedge, coe_smul_contMDiffMap, coe_smul_contMDiffMap, coe_wedge, RoughForm.wedge_def,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  dsimp only
  rw [RoughForm.wedgeWith_apply', ContinuousAlternatingMap.pairedWedge_smul_left]

/-- Right `C^∞⟮I, M; ℝ⟯`-linearity of the exterior product of smooth differential forms. -/
@[simp, grind =]
theorem wedge_smul_contMDiffMap_right [IsManifold I 1 M] {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    wedge φ (f • ψ) = f • wedge φ ψ := by
  apply Subtype.ext; funext x
  rw [coe_wedge, coe_smul_contMDiffMap, coe_smul_contMDiffMap, coe_wedge, RoughForm.wedge_def,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  dsimp only
  rw [RoughForm.wedgeWith_apply', ContinuousAlternatingMap.pairedWedge_smul_right]

/-- Bundled Leibniz rule $d(f \cdot \alpha) = f \cdot d\alpha + df \wedge \alpha$ for a smooth
scalar function $f$ multiplying a smooth one-form $\alpha$. -/
theorem mextDerivₗ_smul_contMDiffMap_one [IsManifold I 2 M] (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 (f • α) =
      f • mextDerivₗ I 1 α + wedge (mextDerivₗ I 0 (ofFunction f)) α := by
  apply Subtype.ext; funext x; ext v
  rw [mextDerivₗ_apply, coe_smul_contMDiffMap,
    mextDeriv_fun_smul (f.contMDiff.mdifferentiableAt (by simp)) (α.mdifferentiableAt x) v,
    add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply, smul_contMDiffMap_apply,
    smul_eq_mul, mextDerivₗ_apply, coe_wedge, mextDerivₗ_apply, coe_ofFunction, Fin.cast_refl,
    Function.comp_id]
  exact add_comm _ _

/-- The Lie derivative of the zeroth wedge power $\beta^0 = 1$ vanishes identically. -/
@[simp, grind =]
theorem lieDeriv_wedgePow_zero [IsManifold I ∞ M] {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (β : SmoothForm I M ℝ k) :
    lieDeriv (k := 0) X (β.wedgePow 0) = 0 := by
  have hw0 : β.wedgePow 0 = ofFunction (1 : C^∞⟮I, M; ℝ⟯) := by
    apply Subtype.ext; funext x; ext v
    rw [wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply, coe_ofFunction,
      RoughForm.ofFunction_apply]
    rfl
  rw [hw0, lieDeriv_zero_eq_interior_mextDeriv, ← extDerivDerivation_apply,
    extDerivDerivation.map_one_eq_zero, interior_zero]

private theorem wedge_wedge_swap_right [IsManifold I 1 M] {p k : ℕ} (hk : Even k)
    (P : SmoothForm I M ℝ p) (η β : SmoothForm I M ℝ k) :
    wedge (wedge P η) β = wedge (wedge P β) η := by
  apply Subtype.ext; funext x; ext v
  let μ := ContinuousLinearMap.mul ℝ ℝ
  have hμ := μ.continuous₂
  rw [coe_wedge, coe_wedge, coe_wedge, coe_wedge, RoughForm.wedge_def, RoughForm.wedge_def,
    RoughForm.wedge_def, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply']
  have ha1 := ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ
    mul_assoc (P.1 x) (η.1 x) (β.1 x) v
  have ha2 := ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ
    mul_assoc (P.1 x) (β.1 x) (η.1 x) v
  have hcomm : ContinuousAlternatingMap.pairedWedge μ hμ (η.1 x) (β.1 x) =
      ContinuousAlternatingMap.pairedWedge μ hμ (β.1 x) (η.1 x) := by
    ext u
    rw [ContinuousAlternatingMap.pairedWedge_comm hμ (fun a b ↦ mul_comm a b) (η.1 x) (β.1 x) u]
    have hsign : (-1 : ℝ) ^ (k * k) = 1 := (hk.mul_left k).neg_one_pow
    simp [hsign]
  rw [ha1, hcomm, ← ha2]

/-- Power rule for the Lie derivative of an even-degree smooth differential form:
$\mathcal{L}_X(\beta^{n + 1}) = (n + 1)\,\beta^n \wedge \mathcal{L}_X \beta$. -/
theorem lieDeriv_wedgePow_succ [IsManifold I ∞ M] {k : ℕ} (hk : Even k)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (β : SmoothForm I M ℝ k) (n : ℕ) :
    lieDeriv X (β.wedgePow (n + 1)) =
      (n + 1 : ℝ) • wedge (β.wedgePow n) (lieDeriv X β) := by
  induction n with
  | zero =>
    rw [wedgePow_succ, lieDeriv_wedge, lieDeriv_wedgePow_zero, map_zero, LinearMap.zero_apply,
      zero_add (wedge (β.wedgePow 0) (lieDeriv X β)), Nat.cast_zero, zero_add (1 : ℝ), one_smul]
  | succ m ih =>
    rw [wedgePow_succ, lieDeriv_wedge, ih, LinearMap.map_smul, LinearMap.smul_apply,
      wedge_wedge_swap_right hk, ← wedgePow_succ]
    have hcast : ((m + 1 : ℕ) + 1 : ℝ) = ((m : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, add_smul ((m : ℝ) + 1) 1, one_smul]

/-- Conformal Lie-derivative power law in arbitrary form degree: if $\mathcal{L}_X \beta = c \cdot
\beta$, then $\mathcal{L}_X(\beta^n) = (n \cdot c) \cdot \beta^n$ for all $n \in \mathbb{N}$. -/
theorem lieDeriv_wedgePow_of_lieDeriv_eq_smul [IsManifold I ∞ M] {k : ℕ}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {β : SmoothForm I M ℝ k}
    {c : C^∞⟮I, M; ℝ⟯} (hβ : lieDeriv X β = c • β) (n : ℕ) :
    lieDeriv X (β.wedgePow n) = (((n : ℝ) • c) : C^∞⟮I, M; ℝ⟯) • β.wedgePow n := by
  induction n with
  | zero =>
    rw [lieDeriv_wedgePow_zero, Nat.cast_zero, zero_smul, zero_smul]
  | succ m ih =>
    rw [wedgePow_succ, lieDeriv_wedge, ih, hβ, wedge_smul_contMDiffMap_left,
      wedge_smul_contMDiffMap_right, Nat.cast_succ, add_smul, one_smul, add_smul]

private theorem wedge_self_one [IsManifold I 1 M] (α : SmoothForm I M ℝ 1) :
    wedge α α = 0 := by
  apply Subtype.ext; funext x; ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, wedge_apply_one_one, mul_comm (α.1 x ![v 0]), sub_self, Submodule.coe_zero,
    Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]

private theorem wedge_wedge_wedge_self_one [IsManifold I 1 M] {p : ℕ}
    (α θ : SmoothForm I M ℝ 1) (P : SmoothForm I M ℝ p) :
    wedge α (wedge P (wedge θ α)) = 0 := by
  apply Subtype.ext; funext x; ext v
  let μ := ContinuousLinearMap.mul ℝ ℝ
  have hμ := μ.continuous₂
  rw [coe_wedge, coe_wedge, coe_wedge, Submodule.coe_zero, Pi.zero_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, RoughForm.wedge_def, RoughForm.wedge_def,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply',
    RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_comm hμ (fun a b ↦ mul_comm a b) (α.1 x)]
  have hassoc1 : ContinuousAlternatingMap.pairedWedge μ hμ (P.1 x)
      (ContinuousAlternatingMap.pairedWedge μ hμ (θ.1 x) (α.1 x)) =
      ContinuousAlternatingMap.pairedWedge μ hμ
        (ContinuousAlternatingMap.pairedWedge μ hμ (P.1 x) (θ.1 x)) (α.1 x) := by
    ext u
    have ha := ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ
      mul_assoc (P.1 x) (θ.1 x) (α.1 x) (u ∘ Fin.cast (Nat.add_assoc p 1 1).symm)
    simp only [Function.comp_def, Fin.cast_eq_self] at ha
    exact ha.symm
  rw [hassoc1]
  let Q := ContinuousAlternatingMap.pairedWedge μ hμ (P.1 x) (θ.1 x)
  have hassoc2 := ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ
    mul_assoc Q (α.1 x) (α.1 x) (v ∘ Fin.cast (Nat.add_comm (p + (1 + 1)) 1))
  have haa : ContinuousAlternatingMap.pairedWedge μ hμ (α.1 x) (α.1 x) = 0 := by
    have h0 := congrFun (congrArg Subtype.val (wedge_self_one α)) x
    rwa [coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply', Submodule.coe_zero,
      Pi.zero_apply] at h0
  rw [hassoc2, haa, ContinuousAlternatingMap.pairedWedge_zero_right,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero]

/-- If a smooth $2$-form $\beta$ satisfies $\mathcal{L}_X \beta = c \cdot \beta + \theta \wedge
\alpha$ for smooth $1$-forms $\alpha, \theta$ and $c \in C^\infty(M, \mathbb{R})$, then wedging on
the left with $\alpha$ annihilates the $\theta \wedge \alpha$ error term in every wedge power:
$\alpha \wedge \mathcal{L}_X(\beta^n) = (n \cdot c) \cdot (\alpha \wedge \beta^n)$. -/
theorem wedge_lieDeriv_wedgePow_of_eq_smul_add_wedge [IsManifold I ∞ M]
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {β : SmoothForm I M ℝ 2}
    {α θ : SmoothForm I M ℝ 1} {c : C^∞⟮I, M; ℝ⟯}
    (hβ : lieDeriv X β = c • β + wedge θ α) (n : ℕ) :
    wedge α (lieDeriv X (β.wedgePow n)) =
      (((n : ℝ) • c) : C^∞⟮I, M; ℝ⟯) • wedge α (β.wedgePow n) := by
  cases n with
  | zero =>
    rw [lieDeriv_wedgePow_zero, map_zero, Nat.cast_zero, zero_smul, zero_smul]
  | succ m =>
    rw [lieDeriv_wedgePow_succ even_two X β m, map_smul, hβ, map_add, map_add,
      wedge_smul_contMDiffMap_right, wedge_smul_contMDiffMap_right,
      wedge_wedge_wedge_self_one, add_zero, ← wedgePow_succ, smul_assoc, Nat.cast_succ]

/-- Conformal Lie-derivative formula for the unnormalized contact top form
$\Upsilon_{\alpha, n} = \alpha \wedge (d\alpha)^n$: if $\mathcal{L}_X \alpha = c \cdot \alpha$ for
$c \in C^\infty(M, \mathbb{R})$, then $\mathcal{L}_X(\alpha \wedge (d\alpha)^n) =
((n + 1) \cdot c) \cdot (\alpha \wedge (d\alpha)^n)$. -/
theorem lieDeriv_contactTopForm_of_lieDeriv_eq_smul [IsManifold I ∞ M]
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {α : SmoothForm I M ℝ 1}
    {c : C^∞⟮I, M; ℝ⟯} (hα : lieDeriv X α = c • α) (n : ℕ) :
    lieDeriv X (α.contactTopForm n) =
      (((n + 1 : ℝ) • c) : C^∞⟮I, M; ℝ⟯) • α.contactTopForm n := by
  have hdα : lieDeriv X (mextDerivₗ I 1 α) =
      c • mextDerivₗ I 1 α + wedge (mextDerivₗ I 0 (ofFunction c)) α := by
    rw [← mextDerivₗ_lieDeriv, hα, mextDerivₗ_smul_contMDiffMap_one]
  rw [contactTopForm_def, lieDeriv_wedge, hα, wedge_smul_contMDiffMap_left,
    wedge_lieDeriv_wedgePow_of_eq_smul_add_wedge hdα n, add_comm ((n : ℝ)) 1, add_smul,
    one_smul, add_smul, add_comm (c • _)]

/-- Conformal Lie-derivative formula for the normalized contact volume form
$\Omega_{\alpha, n} = \frac{1}{n!}\,\alpha \wedge (d\alpha)^n$: if $\mathcal{L}_X \alpha = c \cdot
\alpha$, then $\mathcal{L}_X \Omega_{\alpha, n} = ((n + 1) \cdot c) \cdot \Omega_{\alpha, n}$. -/
theorem lieDeriv_contactVolumeForm_of_lieDeriv_eq_smul [IsManifold I ∞ M]
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {α : SmoothForm I M ℝ 1}
    {c : C^∞⟮I, M; ℝ⟯} (hα : lieDeriv X α = c • α) (n : ℕ) :
    lieDeriv X (α.contactVolumeForm n) =
      (((n + 1 : ℝ) • c) : C^∞⟮I, M; ℝ⟯) • α.contactVolumeForm n := by
  rw [contactVolumeForm_def, map_smul, lieDeriv_contactTopForm_of_lieDeriv_eq_smul hα n,
    smul_comm]

end LieDerivWedgePow

/-! ### 2. Smooth Top-Form Proportionality Ratio -/

section TopFormRatio

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m : ℕ}

private noncomputable def tangentBasisAt (hm : Module.finrank ℝ E = m) (x : M) :
    Module.Basis (Fin m) ℝ (TangentSpace I x) :=
  (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasisOfFinrankEq ℝ E hm)
    (mem_baseSet_trivializationAt E (TangentSpace I) x)

omit [FiniteDimensional ℝ E] in
private theorem div_basis_mul_apply {μ ν : SmoothForm I M ℝ m} {x : M} (hx : μ.1 x ≠ 0)
    (b : Module.Basis (Fin m) ℝ (TangentSpace I x)) (v : Fin m → TangentSpace I x) :
    (ν.1 x b / μ.1 x b) * μ.1 x v = ν.1 x v := by
  have hb : μ.1 x b ≠ 0 := ((μ.1 x).map_basis_ne_zero_iff b).mpr hx
  rw [(μ.1 x).apply_eq_det_mul b v, (ν.1 x).apply_eq_det_mul b v]
  calc
    (ν.1 x b / μ.1 x b) * (b.det v * μ.1 x b)
      = b.det v * (ν.1 x b / μ.1 x b * μ.1 x b) := by ring
    _ = b.det v * ν.1 x b := by rw [div_mul_cancel₀ _ hb]

omit [FiniteDimensional ℝ E] in
private theorem div_basis_eq_div_basis {μ ν : SmoothForm I M ℝ m} {x : M} (hx : μ.1 x ≠ 0)
    (b b' : Module.Basis (Fin m) ℝ (TangentSpace I x)) :
    ν.1 x b / μ.1 x b = ν.1 x b' / μ.1 x b' := by
  have hb' : μ.1 x b' ≠ 0 := ((μ.1 x).map_basis_ne_zero_iff b').mpr hx
  exact (eq_div_iff hb').mpr (div_basis_mul_apply hx b b')

omit [FiniteDimensional ℝ E] in
private theorem trivializationAt_symmL_comp_basis {x₀ y : M}
    (b₀ : Module.Basis (Fin m) ℝ E)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y ∘ b₀ :
      Fin m → TangentSpace I y) =
      (trivializationAt E (TangentSpace I) x₀).basisAt b₀ hy :=
  funext fun i ↦ (Manifold.basisAt_apply b₀ hy i).symm

/-- Smooth scalar proportionality ratio $f = \nu / \mu \in C^\infty(M, \mathbb{R})$ of any smooth
top-degree $m$-form $\nu$ with respect to a nowhere-vanishing smooth top-degree $m$-form $\mu$ on
an $m$-dimensional smooth manifold $M$, uniquely characterized by $f \cdot \mu = \nu$. -/
noncomputable def topFormRatio (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ ν.1 x (tangentBasisAt hm x) / μ.1 x (tangentBasisAt hm x), fun x₀ ↦ by
    let b₀ : Module.Basis (Fin m) ℝ E := Module.finBasisOfFinrankEq ℝ E hm
    let e₀ := trivializationAt E (TangentSpace I) x₀
    have hx₀ : x₀ ∈ e₀.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    -- Step 1: Smoothness of local frame evaluations of `ν` and `μ` and nonvanishing of `μ` at `x₀`.
    have hν₀ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ν.1 y (e₀.symmL ℝ y ∘ b₀)) x₀ :=
      isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp ν.isSmoothForm x₀ b₀
    have hμ₀ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ μ.1 y (e₀.symmL ℝ y ∘ b₀)) x₀ :=
      isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp μ.isSmoothForm x₀ b₀
    have hne : μ.1 x₀ (e₀.symmL ℝ x₀ ∘ b₀) ≠ 0 := by
      rw [trivializationAt_symmL_comp_basis b₀ hx₀]
      exact ((μ.1 x₀).map_basis_ne_zero_iff (e₀.basisAt b₀ hx₀)).mpr (hμ x₀)
    -- Step 2: Apply quotient rule and transfer from the local frame to `tangentBasisAt`.
    have hdiv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ ν.1 y (e₀.symmL ℝ y ∘ b₀) / μ.1 y (e₀.symmL ℝ y ∘ b₀)) x₀ :=
      hν₀.div₀ hμ₀ hne
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
    rw [trivializationAt_symmL_comp_basis b₀ hy]
    exact div_basis_eq_div_basis (hμ y) (tangentBasisAt hm y) (e₀.basisAt b₀ hy)⟩

/-- At any point $x \in M$ and on any basis $b$ of $T_x M$, `topFormRatio hm hμ ν x` equals the
ratio $\nu_x(b) / \mu_x(b)$ of top-degree basis evaluations. -/
theorem topFormRatio_apply_basis (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) (x : M)
    (b : Module.Basis (Fin m) ℝ (TangentSpace I x)) :
    topFormRatio hm hμ ν x = ν.1 x b / μ.1 x b :=
  div_basis_eq_div_basis (hμ x) (tangentBasisAt hm x) b

/-- Pointwise vector-tuple identity `topFormRatio hm hμ ν x * μ.1 x v = ν.1 x v`. -/
@[simp, grind =]
theorem topFormRatio_apply_mul (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) (x : M)
    (v : Fin m → TangentSpace I x) :
    topFormRatio hm hμ ν x * μ.1 x v = ν.1 x v := by
  rw [topFormRatio_apply_basis hm hμ ν x (tangentBasisAt hm x)]
  exact div_basis_mul_apply (hμ x) (tangentBasisAt hm x) v

/-- Pointwise fibre identity `topFormRatio hm hμ ν x • μ.1 x = ν.1 x`. -/
@[simp, grind =]
theorem topFormRatio_apply_smul (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) (x : M) :
    topFormRatio hm hμ ν x • μ.1 x = ν.1 x := by
  ext v
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, topFormRatio_apply_mul]

/-- Multiplying the reference nowhere-vanishing top form $\mu$ by `topFormRatio hm hμ ν` recovers
$\nu$. -/
@[simp, grind =]
theorem topFormRatio_smul (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) :
    topFormRatio hm hμ ν • μ = ν :=
  Subtype.ext <| funext fun x ↦ by
    rw [coe_smul_contMDiffMap]
    exact topFormRatio_apply_smul hm hμ ν x

/-- Uniqueness of the smooth top-form ratio: if $f \cdot \mu = \nu$, then
$f = \mathrm{topFormRatio}\;\mu\;\nu$. -/
theorem eq_topFormRatio_of_smul (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) {ν : SmoothForm I M ℝ m} {f : C^∞⟮I, M; ℝ⟯} (hf : f • μ = ν) :
    f = topFormRatio hm hμ ν :=
  ContMDiffMap.ext fun x ↦ by
    let b := tangentBasisAt (I := I) hm x
    have hb : μ.1 x b ≠ 0 := ((μ.1 x).map_basis_ne_zero_iff b).mpr (hμ x)
    have hfx : f x * μ.1 x b = ν.1 x b := by
      have hval := congrArg (fun η : SmoothForm I M ℝ m ↦ η.1 x b) hf
      rwa [smul_contMDiffMap_apply, smul_eq_mul] at hval
    rw [topFormRatio_apply_basis hm hμ ν x b, eq_div_iff hb]
    exact hfx

/-- Characterization of smooth scalar multiples of $\mu$: $f \cdot \mu = \nu$ if and only if
$f = \mathrm{topFormRatio}\;\mu\;\nu$. -/
theorem smul_eq_iff_eq_topFormRatio (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) {ν : SmoothForm I M ℝ m} {f : C^∞⟮I, M; ℝ⟯} :
    f • μ = ν ↔ f = topFormRatio hm hμ ν :=
  ⟨eq_topFormRatio_of_smul hm hμ, fun h ↦ h ▸ topFormRatio_smul hm hμ ν⟩

/-- Every smooth $m$-form $\nu$ on an $m$-manifold with nowhere-vanishing $\mu \in \Omega^m(M)$
can be written as $f \cdot \mu$ for a unique smooth function $f \in C^\infty(M, \mathbb{R})$. -/
theorem existsUnique_smul_of_topForm_ne_zero (hm : Module.finrank ℝ E = m)
    {μ : SmoothForm I M ℝ m} (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) :
    ∃! f : C^∞⟮I, M; ℝ⟯, f • μ = ν :=
  ⟨topFormRatio hm hμ ν, topFormRatio_smul hm hμ ν, fun _ hf ↦ eq_topFormRatio_of_smul hm hμ hf⟩

/-- The ratio of $\mu$ with itself is the constant function $1$. -/
@[simp, grind =]
theorem topFormRatio_self (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) :
    topFormRatio hm hμ μ = 1 :=
  (eq_topFormRatio_of_smul hm hμ (one_smul C^∞⟮I, M; ℝ⟯ μ)).symm

/-- The ratio of the zero top form with $\mu$ is $0$. -/
@[simp, grind =]
theorem topFormRatio_zero (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) :
    topFormRatio hm hμ 0 = 0 :=
  (eq_topFormRatio_of_smul hm hμ (zero_smul C^∞⟮I, M; ℝ⟯ μ)).symm

/-- Additivity of `topFormRatio` in the numerator top form. -/
@[simp, grind =]
theorem topFormRatio_add (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν₁ ν₂ : SmoothForm I M ℝ m) :
    topFormRatio hm hμ (ν₁ + ν₂) = topFormRatio hm hμ ν₁ + topFormRatio hm hμ ν₂ :=
  (eq_topFormRatio_of_smul hm hμ <| by
    rw [add_smul, topFormRatio_smul, topFormRatio_smul]).symm

/-- Negation law for `topFormRatio`. -/
@[simp, grind =]
theorem topFormRatio_neg (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) :
    topFormRatio hm hμ (-ν) = -topFormRatio hm hμ ν :=
  (eq_topFormRatio_of_smul hm hμ <| by
    rw [neg_smul (topFormRatio hm hμ ν) μ, topFormRatio_smul]).symm

/-- Subtraction law for `topFormRatio`. -/
@[simp, grind =]
theorem topFormRatio_sub (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν₁ ν₂ : SmoothForm I M ℝ m) :
    topFormRatio hm hμ (ν₁ - ν₂) = topFormRatio hm hμ ν₁ - topFormRatio hm hμ ν₂ := by
  rw [sub_eq_add_neg, topFormRatio_add, topFormRatio_neg, sub_eq_add_neg]

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `topFormRatio`: rescaling $\nu$ by $f \in C^\infty(M, \mathbb{R})$
multiplies its ratio by $f$. -/
@[simp, grind =]
theorem topFormRatio_smul_contMDiffMap (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) (ν : SmoothForm I M ℝ m) :
    topFormRatio hm hμ (f • ν) = f * topFormRatio hm hμ ν :=
  (eq_topFormRatio_of_smul hm hμ <| by
    rw [mul_smul, topFormRatio_smul]).symm

/-- `topFormRatio` of $f \cdot \mu$ recovers $f$. -/
theorem topFormRatio_smul_self (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) :
    topFormRatio hm hμ (f • μ) = f := by
  rw [topFormRatio_smul_contMDiffMap, topFormRatio_self, mul_one]

/-- `ℝ`-linearity of `topFormRatio`: rescaling $\nu$ by $r \in \mathbb{R}$ scales its ratio by
$r$. -/
@[simp, grind =]
theorem topFormRatio_smul_real (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (r : ℝ) (ν : SmoothForm I M ℝ m) :
    topFormRatio hm hμ (r • ν) = r • topFormRatio hm hμ ν :=
  (eq_topFormRatio_of_smul hm hμ <| by
    rw [smul_assoc, topFormRatio_smul]).symm

/-- Canonical $C^\infty(M, \mathbb{R})$-linear isomorphism $\Omega^m(M) \simeq_{C^\infty(M)}
C^\infty(M, \mathbb{R})$ induced by a nowhere-vanishing top form $\mu \in \Omega^m(M)$. -/
noncomputable def topFormRatioLinearEquiv (hm : Module.finrank ℝ E = m)
    {μ : SmoothForm I M ℝ m} (hμ : ∀ x, μ.1 x ≠ 0) :
    SmoothForm I M ℝ m ≃ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun := topFormRatio hm hμ
  invFun f := f • μ
  map_add' := topFormRatio_add hm hμ
  map_smul' f ν := by
    rw [topFormRatio_smul_contMDiffMap, RingHom.id_apply, smul_eq_mul]
  left_inv := topFormRatio_smul hm hμ
  right_inv := topFormRatio_smul_self hm hμ

/-- Forward evaluation of `topFormRatioLinearEquiv` agrees with `topFormRatio`. -/
@[simp, grind =]
theorem topFormRatioLinearEquiv_apply (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) :
    topFormRatioLinearEquiv hm hμ ν = topFormRatio hm hμ ν := by rfl

/-- Inverse evaluation of `topFormRatioLinearEquiv` multiplies $\mu$ by $f$. -/
@[simp, grind =]
theorem topFormRatioLinearEquiv_symm_apply (hm : Module.finrank ℝ E = m)
    {μ : SmoothForm I M ℝ m} (hμ : ∀ x, μ.1 x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) :
    (topFormRatioLinearEquiv hm hμ).symm f = f • μ := by rfl

/-- Transformation law of `topFormRatio` under the Lie derivative along a smooth vector field $X$:
$(\mathcal{L}_X \nu) / \mu = (\nu / \mu)\,((\mathcal{L}_X \mu) / \mu) + X(\nu / \mu)$. -/
theorem topFormRatio_lieDeriv (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (ν : SmoothForm I M ℝ m) :
    topFormRatio hm hμ (lieDeriv X ν) =
      topFormRatio hm hμ ν * topFormRatio hm hμ (lieDeriv X μ) +
        vectorFieldDerivation X (topFormRatio hm hμ ν) := by
  conv_lhs => rw [← topFormRatio_smul hm hμ ν]
  rw [lieDeriv_smul_contMDiffMap, topFormRatio_add, topFormRatio_smul_contMDiffMap,
    topFormRatio_smul_contMDiffMap, topFormRatio_self, mul_one]

/-- Pointwise vanishing criterion: `topFormRatio hm hμ ν x = 0` if and only if $\nu_x = 0$. -/
@[simp, grind =]
theorem topFormRatio_apply_eq_zero_iff (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) (x : M) :
    topFormRatio hm hμ ν x = 0 ↔ ν.1 x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← topFormRatio_apply_smul hm hμ ν x, hx, zero_smul]
  · rw [topFormRatio_apply_basis hm hμ ν x (tangentBasisAt hm x), hx,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_div]

/-- Pointwise nonvanishing criterion: `topFormRatio hm hμ ν x ≠ 0` if and only if
$\nu_x \neq 0$. -/
theorem topFormRatio_apply_ne_zero_iff (hm : Module.finrank ℝ E = m) {μ : SmoothForm I M ℝ m}
    (hμ : ∀ x, μ.1 x ≠ 0) (ν : SmoothForm I M ℝ m) (x : M) :
    topFormRatio hm hμ ν x ≠ 0 ↔ ν.1 x ≠ 0 :=
  not_congr (topFormRatio_apply_eq_zero_iff hm hμ ν x)

/-- Pointwise nonvanishing of `topFormRatio` for a pullback along a smooth map that is a local
diffeomorphism at $x$ whenever the pulled-back form is nonzero at $\Phi(x)$. -/
theorem topFormRatio_mpullback_ne_zero_of_isLocalDiffeomorphAt (hm : Module.finrank ℝ E = m)
    {μ : SmoothForm I M ℝ m} (hμ : ∀ x, μ.1 x ≠ 0) {ν : SmoothForm I M ℝ m} {Φ : M → M}
    (hΦ : ContMDiff I I ∞ Φ) {x : M} (hd : IsLocalDiffeomorphAt I I ∞ Φ x)
    (hν : ν.1 (Φ x) ≠ 0) :
    topFormRatio hm hμ (mpullback Φ hΦ ν) x ≠ 0 := by
  rw [topFormRatio_apply_ne_zero_iff, coe_mpullback, ne_eq,
    hd.mpullback_apply_eq_zero_iff (by simp)]
  exact hν

/-- Pulling back a nowhere-vanishing smooth top form $\mu$ along a smooth local diffeomorphism
$\Phi : M \to M$ produces a top form whose proportionality ratio with $\mu$ vanishes nowhere. -/
theorem topFormRatio_mpullback_ne_zero_of_isLocalDiffeomorph (hm : Module.finrank ℝ E = m)
    {μ : SmoothForm I M ℝ m} (hμ : ∀ x, μ.1 x ≠ 0) {Φ : M → M}
    (hΦ : ContMDiff I I ∞ Φ) (hd : IsLocalDiffeomorph I I ∞ Φ) (x : M) :
    topFormRatio hm hμ (mpullback Φ hΦ μ) x ≠ 0 :=
  topFormRatio_mpullback_ne_zero_of_isLocalDiffeomorphAt hm hμ hΦ (hd x) (hμ (Φ x))

end TopFormRatio

/-! ### 3. Standard Contact $\mathbb{R}^3$ Applications -/

section StandardContactApplications

/-- Scaling recovery identity on $(\mathbb{R}^3, dz - x\,dy)$: with respect to the
nowhere-vanishing contact top form $\Upsilon_{\alpha_{\mathrm{std}}, 1} = \alpha_{\mathrm{std}}
\wedge d\alpha_{\mathrm{std}}$, `topFormRatio` of any rescaled form $f \cdot
\Upsilon_{\alpha_{\mathrm{std}}, 1}$ recovers $f$. -/
theorem topFormRatio_standardContactForm_smul
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ; ℝ⟯) :
    topFormRatio (show Module.finrank ℝ (ℝ × ℝ × ℝ) = 1 + 2 * 1 by simp [Module.finrank_prod])
      (isContactForm_standardContactForm.contactTopForm_apply_ne_zero
        (by simp [Module.finrank_prod]))
      (f • standardContactForm.contactTopForm 1) = f :=
  topFormRatio_smul_self _ _ f

/-- Conformal divergence identity on $(\mathbb{R}^3, dz - x\,dy)$: along the smooth contact
Hamiltonian vector field $X_z$ of $z(x, y, z) = z$, $\mathcal{L}_{X_z} \alpha_{\mathrm{std}} =
\alpha_{\mathrm{std}}$ and `topFormRatio` of $\mathcal{L}_{X_z}(\alpha_{\mathrm{std}} \wedge
d\alpha_{\mathrm{std}})$ with respect to $\alpha_{\mathrm{std}} \wedge d\alpha_{\mathrm{std}}$
is the constant smooth function $2$. -/
theorem topFormRatio_lieDeriv_standardContactForm_z :
    let hX :=
      IsContactForm.isContactHamiltonianVectorField_contactHamiltonianVectorField
        isContactForm_standardContactForm (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
    let Xz : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ); ℝ × ℝ × ℝ,
        (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ → Type _)⟯ :=
      ⟨standardContactForm.contactHamiltonianVectorField (fun q : ℝ × ℝ × ℝ ↦ q.2.2),
        hX.contMDiff isContactForm_standardContactForm (by simp)
          ((contDiff_snd.comp contDiff_snd).contMDiff)⟩
    topFormRatio (show Module.finrank ℝ (ℝ × ℝ × ℝ) = 1 + 2 * 1 by simp [Module.finrank_prod])
      (isContactForm_standardContactForm.contactTopForm_apply_ne_zero
        (by simp [Module.finrank_prod]))
      (lieDeriv Xz (standardContactForm.contactTopForm 1)) = 2 := by
  intro hX Xz
  have hLα : lieDeriv Xz standardContactForm =
      (1 : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ; ℝ⟯) • standardContactForm := by
    apply Subtype.ext
    rw [coe_lieDeriv, coe_smul_contMDiffMap]
    change mlieDerivForm (standardContactForm.contactHamiltonianVectorField fun q ↦ q.2.2)
        standardContactForm.1 = _
    rw [hX.mlieDerivForm_eq (Xz.contMDiff.mdifferentiable (by simp))]
    funext p
    rw [mvfderiv_snd_snd_reebVectorField_standardContactForm p]
    rfl
  rw [lieDeriv_contactTopForm_of_lieDeriv_eq_smul hLα 1, topFormRatio_smul_self, Nat.cast_one,
    add_smul, one_smul, one_add_one_eq_two]
end StandardContactApplications

end TauCeti.SmoothForm
