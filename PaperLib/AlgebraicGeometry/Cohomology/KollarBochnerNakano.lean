module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleLaplacian
public import PaperLib.AlgebraicGeometry.Cohomology.KollarChernCurvature
public import PaperLib.AlgebraicGeometry.Cohomology.KollarEnokiLambda
public import PaperLib.AlgebraicGeometry.Cohomology.KollarKahlerComm

import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold

/-!
# Twisted Kähler Identities and the Bochner–Kodaira–Nakano Identity

This module lifts the global scalar Lefschetz operator `L_σ` to smooth bundle-valued `(p, q)`-forms
`BundleDolbeaultForm L ⊤ p q` (pairing with `lefschetzLambdaBundle` from `KollarEnokiLambda`),
proves the twisted Kähler identities on an arbitrary Hermitian holomorphic line bundle `(L, h)`
over a Kähler `d`-manifold `(M, σ)`:
* `[Λ_σ, ∂̄_L] = -i (D'_L)^*` (`lefschetzLambdaBundle_delBarBundle_sub`,
  `lefschetzLambdaBundle_delBarBundle_zero`),
* `[Λ_σ, D'_L] = i ∂̄_L^*` (`lefschetzLambdaBundle_delBundle_sub`,
  `lefschetzLambdaBundle_delBundle_zero`),

and derives the **Bochner–Kodaira–Nakano identity**
`Δ''_h = Δ'_h + [i Θ(L, h), Λ_σ]` both at the operator level and in its global `L²` integral form
on compact Hausdorff Kähler manifolds, including the top-holomorphic-degree `(d, q + 1)` formula
(for Enoki/Kollár injectivity) and the trivial-bundle identity `Δ'' = Δ'` (for Hodge symmetry and
harmonic `(0, q)`-forms).

## Main declarations

* `AlgebraicGeometry.Kollar.lefschetzLBundle`,
  `AlgebraicGeometry.Kollar.bundlePointwiseInner_lefschetzLBundle`,
  `AlgebraicGeometry.Kollar.bundleL2Inner_lefschetzLBundle`:
  bundle-valued Lefschetz operator `L_σ` and pointwise/`L²` Hermitian adjointness with `Λ_σ`.
* `AlgebraicGeometry.Kollar.lefschetzLambdaBundle_delBarBundle_sub`,
  `AlgebraicGeometry.Kollar.lefschetzLambdaBundle_delBarBundle_zero`,
  `AlgebraicGeometry.Kollar.lefschetzLambdaBundle_delBundle_sub`,
  `AlgebraicGeometry.Kollar.lefschetzLambdaBundle_delBundle_zero`:
  the twisted Kähler identities on `(L, h)`.
* `AlgebraicGeometry.Kollar.curvatureCommutatorBundle`,
  `AlgebraicGeometry.Kollar.dolbeaultLaplacianBundle_eq_delLaplacianBundle_add_curvatureCommutator`:
  operator Bochner–Kodaira–Nakano identity `Δ''_h = Δ'_h + [i Θ(L, h), Λ_σ]`.
* `AlgebraicGeometry.Kollar.dolbeaultLaplacianBundle_top_succ`,
  `AlgebraicGeometry.Kollar.dolbeaultLaplacianBundle_trivial_eq_delLaplacianBundle`,
  `AlgebraicGeometry.Kollar.dolbeaultLaplacianBundle_trivial_conjTrivial`:
  top-degree and trivial-bundle specializations.
* `AlgebraicGeometry.Kollar.bochner_nakano_L2_energy`,
  `AlgebraicGeometry.Kollar.bochner_nakano_L2_top_succ`,
  `AlgebraicGeometry.Kollar.bochner_nakano_L2_top_succ_energy`,
  `AlgebraicGeometry.Kollar.bochner_nakano_harmonic_top_succ`,
  `AlgebraicGeometry.Kollar.bochner_nakano_L2_trivial_zero_left`,
  `AlgebraicGeometry.Kollar.dolbeaultLaplacian_trivial_zero_left_eq_zero_iff`:
  global `L²` Bochner–Kodaira–Nakano integral identities on compact Kähler manifolds.
-/

public section

noncomputable section

open Bundle TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

/-- Finite-dimensionality of `Fin d → ℂ` over `ℝ`. -/
local instance instFiniteDimensionalRealFinComplexBN (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-- Smooth real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealInfOfComplexBN {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N := IsManifold.restrictScalars ℝ ‹_›

/-- `C^2` real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealTwoOfComplexBN {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 2 N := IsManifold.of_le (n := ∞) (by simp)

/-- `C^1` real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealOneOfComplexBN {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 1 N := IsManifold.of_le (n := ∞) (by simp)

/-! ### 1. Bundle Lefschetz Operators `L_σ` and `Λ_σ` -/

section BundleLefschetz

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private lemma smoothForm_ext_bn {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] {k : ℕ} {φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k}
    (h : ∀ (x : N) (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x), φ.1 x v = ψ.1 x v) : φ = ψ :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext (h x)

private lemma smoothForm_cast_cast {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] {k₁ k₂ k₃ : ℕ} (h12 : k₁ = k₂) (h23 : k₂ = k₃)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k₁) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ n) h23
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ n) h12 φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ n)
        (h12.trans h23) φ := by
  subst h12; subst h23; rfl

private lemma smoothForm_cast_rfl {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] {k : ℕ} (hk : k = k)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ n) hk φ = φ := rfl

private lemma smoothForm_cast_sub {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k₁) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ n) hk (φ - ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ n) hk φ -
        LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ n) hk ψ := by
  subst hk; rfl

private lemma bundleDolbeaultForm_ext_coe {L : HolomorphicLineBundle (Fin d → ℂ) M} {p q : ℕ}
    {α β : BundleDolbeaultForm L ⊤ p q}
    (h : ∀ i : L.ι, (α.localForm i).1 = (β.localForm i).1) : α = β :=
  BundleDolbeaultForm.ext fun i x v ↦
    congrArg (fun θ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ (p + q) ↦ θ.1 x v)
      (h i)

private lemma smoothForm_cast_mpullback {U V : Opens M} (h : U ≤ V) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ k₁) :
    SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ n) hk φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ n) hk
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ) := by
  subst hk; rfl

private lemma smoothForm_cast_smulSmooth {U : Opens M} {k₁ k₂ : ℕ} (hk : k₁ = k₂) (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ n) hk
        (smulSmoothForm g hg φ) =
      smulSmoothForm g hg
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ n) hk φ) := by
  subst hk; rfl

private lemma lefschetzLSmooth_smulSmoothForm {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    lefschetzLSmooth (isKahler_restrict U hσ) k (smulSmoothForm g hg φ) =
      smulSmoothForm g hg (lefschetzLSmooth (isKahler_restrict U hσ) k φ) :=
  smoothForm_ext_bn fun x v ↦ by
    rw [smulSmoothForm_apply]
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin (k + 2)]→L[ℝ] ℂ ↦ A v)
      (lefschetzLSmooth_smulSmooth (isKahler_restrict U hσ) k g hg φ x)

private lemma lefschetzLambdaSmooth_smulSmoothForm {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (k + 2)) :
    lefschetzLambdaSmooth (isKahler_restrict U hσ) k (smulSmoothForm g hg ψ) =
      smulSmoothForm g hg (lefschetzLambdaSmooth (isKahler_restrict U hσ) k ψ) :=
  smoothForm_ext_bn fun x v ↦ by
    rw [smulSmoothForm_apply]
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℂ ↦ A v)
      (lefschetzLambdaSmooth_smulSmooth (isKahler_restrict U hσ) k g hg ψ x)

private lemma lefschetzLSmooth_restrict {U V : Opens M} (h : U ≤ V)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ k) :
    SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
        (lefschetzLSmooth (isKahler_restrict V hσ) k φ) =
      lefschetzLSmooth (isKahler_restrict U hσ) k
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ) := by
  refine smoothForm_ext_bn fun x v ↦ ?_
  let vV : Fin (k + 2) → TangentSpace 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion h x) := v
  have hL : (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
      (lefschetzLSmooth (isKahler_restrict V hσ) k φ)).1 x v =
      (SmoothForm.wedgeWith mulℂ (kahlerComplexForm (isKahler_restrict V hσ)).1 φ).1
        (Opens.inclusion h x) (vV ∘ Fin.cast (Nat.add_comm 2 k)) := by
    rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
    exact lefschetzLSmooth_apply (isKahler_restrict V hσ) k φ (Opens.inclusion h x) vV
  have hσ_eq : SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
      (kahlerComplexForm (isKahler_restrict V hσ)).1 =
      (kahlerComplexForm (isKahler_restrict U hσ)).1 := smoothForm_ext_bn fun y w ↦ by
    let wV : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion h y) := w
    have h1 : (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
        (kahlerComplexForm (isKahler_restrict V hσ)).1).1 y w =
        ((restrictKahlerForm V σ).1 (Opens.inclusion h y) wV : ℂ) := by
      rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
      exact kahlerComplexForm_apply (isKahler_restrict V hσ) (Opens.inclusion h y) wV
    rw [h1, kahlerComplexForm_apply]
    change ((SmoothForm.mpullback Subtype.val contMDiff_subtype_val σ).1
        (Opens.inclusion h y) wV : ℂ) =
      ((SmoothForm.mpullback Subtype.val contMDiff_subtype_val σ).1 y w : ℂ)
    rw [SmoothForm.coe_mpullback, mpullback_apply, SmoothForm.coe_mpullback, mpullback_apply]
    simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  have hmp := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (2 + k) ↦
      η.1 x (v ∘ Fin.cast (Nat.add_comm 2 k)))
    (SmoothForm.mpullback_wedgeWith mulℂ (Opens.inclusion h) (contMDiff_inclusion h)
      (kahlerComplexForm (isKahler_restrict V hσ)).1 φ)
  rw [hσ_eq, SmoothForm.coe_mpullback, mpullback_inclusion_apply] at hmp
  rw [hL, lefschetzLSmooth_apply]
  exact hmp

private lemma lefschetzL_compat_eval {U V O : Opens M} (hOU : O ≤ U) (hOV : O ≤ V)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (g : O → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    {φU : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (p + q)}
    {φV : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ (p + q)}
    (hcompat : ∀ (y : O) (w : Fin (p + q) → Fin d → ℂ),
      φU.1 (Opens.inclusion hOU y) w = g y * φV.1 (Opens.inclusion hOV y) w)
    (y : O) (v : Fin ((p + 1) + (q + 1)) → Fin d → ℂ) :
    (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict U hσ) (p + q) φU)).1 (Opens.inclusion hOU y) v =
      g y * (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict V hσ) (p + q) φV)).1 (Opens.inclusion hOV y) v := by
  have hφ : SmoothForm.mpullback (Opens.inclusion hOU) (contMDiff_inclusion hOU) φU =
      smulSmoothForm g hg (SmoothForm.mpullback (Opens.inclusion hOV) (contMDiff_inclusion hOV)
        φV) := smoothForm_ext_bn fun z w ↦ by
    rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply, smulSmoothForm_apply,
      SmoothForm.coe_mpullback, mpullback_inclusion_apply]
    exact hcompat z w
  have hres : SmoothForm.mpullback (Opens.inclusion hOU) (contMDiff_inclusion hOU)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ n)
          (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
          (lefschetzLSmooth (isKahler_restrict U hσ) (p + q) φU)) =
      smulSmoothForm g hg (SmoothForm.mpullback (Opens.inclusion hOV) (contMDiff_inclusion hOV)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ n)
          (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
          (lefschetzLSmooth (isKahler_restrict V hσ) (p + q) φV))) := by
    rw [smoothForm_cast_mpullback, smoothForm_cast_mpullback, ← smoothForm_cast_smulSmooth,
      lefschetzLSmooth_restrict hOU hσ, lefschetzLSmooth_restrict hOV hσ, hφ,
      lefschetzLSmooth_smulSmoothForm hσ]
  let vO : Fin ((p + 1) + (q + 1)) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := v
  have hpt := congrArg (fun θ : SmoothForm 𝓘(ℝ, Fin d → ℂ) O ℂ ((p + 1) + (q + 1)) ↦ θ.1 y vO) hres
  rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply, smulSmoothForm_apply,
    SmoothForm.coe_mpullback, mpullback_inclusion_apply] at hpt
  exact hpt

private def lefschetzLBundleFun (L : HolomorphicLineBundle (Fin d → ℂ) M)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (α : BundleDolbeaultForm L ⊤ p q) : BundleDolbeaultForm L ⊤ (p + 1) (q + 1) :=
  ⟨fun i ↦
    ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) _ ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q) (α.localForm i).1),
      ((ofComplexManifold (Fin d → ℂ) _).mem_typeForms (p + 1) (q + 1) _).mpr <|
        (lefschetzLSmooth_isOfType (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
          (((ofComplexManifold (Fin d → ℂ) _).mem_typeForms p q _).mp (α.localForm i).2)).cast
          (show (p + q) + 2 = (p + 1) + (q + 1) by omega)⟩,
    fun i j x hxW hi hj v ↦
      lefschetzL_compat_eval (U := ⊤ ⊓ L.cover i) (V := ⊤ ⊓ L.cover j)
        (O := ⊤ ⊓ (L.cover i ⊓ L.cover j))
        (fun _ hx ↦ ⟨hx.1, hx.2.1⟩) (fun _ hx ↦ ⟨hx.1, hx.2.2⟩) hσ
        (fun y ↦ L.cocycle i j (Opens.inclusion inf_le_right y).1)
        (by
          simpa only [Function.comp_def, modelWithCornersSelf_restrictScalars] using
            ((L.holomorphic_cocycle i j).comp
              (contMDiff_inclusion inf_le_right)).restrictScalars ℝ)
        (fun y w ↦ α.compat i j y.1 y.2.1 y.2.2.1 y.2.2.2 w) ⟨x, hxW, hi, hj⟩ v⟩

/-- Global bundle-valued Lefschetz operator `L_σ : A^{p, q}(M, L) →ₗ[ℂ] A^{p+1, q+1}(M, L)`
given locally by `φ_i ↦ σ_ℂ ∧ φ_i`. -/
def lefschetzLBundle (L : HolomorphicLineBundle (Fin d → ℂ) M)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) :
    BundleDolbeaultForm L ⊤ p q →ₗ[ℂ] BundleDolbeaultForm L ⊤ (p + 1) (q + 1) where
  toFun := lefschetzLBundleFun L hσ p q
  map_add' α β := by
    ext i x v
    let vT : Fin ((p + 1) + (q + 1)) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
    change (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
          ((α.localForm i).1 + (β.localForm i).1))).1 x vT =
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q) (α.localForm i).1)).1
        x vT +
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q) (β.localForm i).1)).1
        x vT
    rw [SmoothForm.cast_apply, SmoothForm.cast_apply, SmoothForm.cast_apply,
      LinearMap.map_add]; rfl
  map_smul' c α := by
    simp only [RingHom.id_apply]
    ext i x v
    let vT : Fin ((p + 1) + (q + 1)) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
    change (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
          (c • (α.localForm i).1))).1 x vT =
      c * (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q) (α.localForm i).1)).1
        x vT
    rw [SmoothForm.cast_apply, SmoothForm.cast_apply, LinearMap.map_smul]; rfl

/-- Local smooth-form formula for `lefschetzLBundle`. -/
@[simp] theorem lefschetzLBundle_localForm_coe {L : HolomorphicLineBundle (Fin d → ℂ) M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (α : BundleDolbeaultForm L ⊤ p q) (i : L.ι) :
    ((lefschetzLBundle L hσ p q α).localForm i).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) _ ℂ n)
        (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
        (lefschetzLSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q) (α.localForm i).1) := by
  rfl

/-- `lefschetzLambdaBundle` vanishes when `d < p + 1` or `d < q + 1`. -/
theorem lefschetzLambdaBundle_eq_zero_of_lt {L : HolomorphicLineBundle (Fin d → ℂ) M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (hgt : d < p + 1 ∨ d < q + 1) (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) :
    lefschetzLambdaBundle hσ p q α = 0 := by
  rw [bundleDolbeaultForm_eq_zero_of_lt α hgt,
    LinearMap.map_zero (lefschetzLambdaBundle (L := L) hσ p q)]

private lemma kahlerPointwiseInner_cast_lefschetzLSmooth {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {k m : ℕ}
    (hkm : k + 2 = m) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ m) (x : U) :
    kahlerPointwiseInner (isKahler_restrict U hσ)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hkm
          (lefschetzLSmooth (isKahler_restrict U hσ) k φ)) ψ x =
      kahlerPointwiseInner (isKahler_restrict U hσ) φ
        (lefschetzLambdaSmooth (isKahler_restrict U hσ) k
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hkm.symm ψ)) x := by
  subst hkm
  exact kahlerPointwiseInner_lefschetzLSmooth (isKahler_restrict U hσ) φ ψ x

/-- Pointwise Hermitian adjointness of `L_σ` and `Λ_σ` on bundle-valued forms:
`⟨L_σ α, β⟩_{L, x} = ⟨α, Λ_σ β⟩_{L, x}`. -/
theorem bundlePointwiseInner_lefschetzLBundle {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    (β : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) (x : M) :
    bundlePointwiseInner h hσ (lefschetzLBundle L hσ p q α) β x =
      bundlePointwiseInner h hσ α (lefschetzLambdaBundle hσ p q β) x := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [bundlePointwiseInner_eq_of_mem h hσ (lefschetzLBundle L hσ p q α) β hi,
    bundlePointwiseInner_eq_of_mem h hσ α (lefschetzLambdaBundle hσ p q β) hi,
    lefschetzLBundle_localForm_coe, lefschetzLambdaBundle_localForm_coe]
  exact congrArg (((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) * ·) <|
    kahlerPointwiseInner_cast_lefschetzLSmooth hσ
      (show (p + q) + 2 = (p + 1) + (q + 1) by omega)
      (α.localForm i).1 (β.localForm i).1 ⟨x, trivial, hi⟩

/-- Global `L²` Hermitian adjointness of `L_σ` and `Λ_σ` on bundle-valued forms:
`⟪L_σ α, β⟫_{L²} = ⟪α, Λ_σ β⟫_{L²}`. -/
theorem bundleL2Inner_lefschetzLBundle {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    (β : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) :
    bundleL2Inner h hσ (lefschetzLBundle L hσ p q α) β =
      bundleL2Inner h hσ α (lefschetzLambdaBundle hσ p q β) := by
  apply Complex.ext
  · rw [bundleL2Inner_re, bundleL2Inner_re]
    congr 1; funext x; rw [bundlePointwiseInner_lefschetzLBundle]
  · rw [bundleL2Inner_im, bundleL2Inner_im]
    congr 1; funext x; rw [bundlePointwiseInner_lefschetzLBundle]

end BundleLefschetz

/-! ### 2. Twisted Kähler Identities on `(L, h)` -/

section TwistedKahlerIdentities

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private def weightC {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    (i : L.ι) : (⊤ ⊓ L.cover i : Opens M) → ℂ :=
  fun y ↦ (h.weight i ⟨y.1, y.2.2⟩ : ℂ)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] in
private lemma smooth_weightC {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    (i : L.ι) : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (weightC h i) :=
  Complex.ofRealCLM.contMDiff.comp ((h.smooth_weight i).comp (contMDiff_inclusion inf_le_right))

private def invWeightC {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    (i : L.ι) : (⊤ ⊓ L.cover i : Opens M) → ℂ :=
  fun y ↦ (((h.weight i ⟨y.1, y.2.2⟩)⁻¹ : ℝ) : ℂ)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] in
private lemma smooth_invWeightC {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) (i : L.ι) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (invWeightC h i) :=
  Complex.ofRealCLM.contMDiff.comp
    (((h.smooth_weight i).comp (contMDiff_inclusion inf_le_right)).inv₀
      fun _ ↦ (h.weight_pos i _).ne')

private lemma smulSmoothForm_sub_bn {U : Opens M} {k : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    smulSmoothForm g hg (φ - ψ) = smulSmoothForm g hg φ - smulSmoothForm g hg ψ :=
  smoothForm_ext_bn fun x v ↦ by
    change (smulSmoothForm g hg (φ - ψ)).1 x v =
      (smulSmoothForm g hg φ).1 x v - (smulSmoothForm g hg ψ).1 x v
    rw [smulSmoothForm_apply, smulSmoothForm_apply, smulSmoothForm_apply]
    exact mul_sub _ _ _

private lemma smulSmoothForm_smul_bn {U : Opens M} {k : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (c : ℂ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    smulSmoothForm g hg (c • φ) = c • smulSmoothForm g hg φ :=
  smoothForm_ext_bn fun x v ↦ by
    change (smulSmoothForm g hg (c • φ)).1 x v = c * (smulSmoothForm g hg φ).1 x v
    rw [smulSmoothForm_apply, smulSmoothForm_apply]; exact mul_left_comm _ _ _

private lemma smulSmoothForm_neg_bn {U : Opens M} {k : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    smulSmoothForm g hg (-φ) = -smulSmoothForm g hg φ :=
  smoothForm_ext_bn fun x v ↦ by
    change (smulSmoothForm g hg (-φ)).1 x v = -((smulSmoothForm g hg φ).1 x v)
    rw [smulSmoothForm_apply, smulSmoothForm_apply]; exact mul_neg _ _

private lemma complexHodgeStar_smulSmoothForm_bn {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ}
    (hkl : k + l = 2 * d) (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    complexHodgeStar (isKahler_restrict U hσ) hkl (smulSmoothForm g hg φ) =
      smulSmoothForm g hg (complexHodgeStar (isKahler_restrict U hσ) hkl φ) :=
  smoothForm_ext_bn fun x v ↦ by
    rw [smulSmoothForm_apply]
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin l]→L[ℝ] ℂ ↦ A v)
      (complexHodgeStar_smulSmooth (isKahler_restrict U hσ) hkl g hg φ x)

private lemma connectionForm_eq_invWeight_delType {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) (i : L.ι) :
    connectionForm h ⊤ i =
      smulSmoothTypeForm (invWeightC h i) (smooth_invWeightC h i)
        (delType 0 0 (smoothZeroTypeForm (weightC h i) (smooth_weightC h i))) := by
  let U : Opens M := ⊤ ⊓ L.cover i
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  let v0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v 0
  have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
  have h1 := del_ofReal_log_apply (U := U)
    (fun y : U ↦ h.weight i ⟨y.1, y.2.2⟩)
    ((h.smooth_weight i).comp (contMDiff_inclusion inf_le_right))
    (fun y ↦ h.weight_pos i ⟨y.1, y.2.2⟩) x v0
  have hL : (connectionForm h ⊤ i).1.1 x v =
      ((ofComplexManifold (Fin d → ℂ) U).del (logWeightForm h ⊤ i).1).1 x ![v0] := by
    rw [hv, connectionForm_def]
    exact delType_apply 0 0 (logWeightForm h ⊤ i) x ![v0]
  have hR : (smulSmoothTypeForm (invWeightC h i) (smooth_invWeightC h i)
      (delType 0 0 (smoothZeroTypeForm (weightC h i) (smooth_weightC h i)))).1.1 x v =
      ((h.weight i ⟨x.1, x.2.2⟩ : ℂ))⁻¹ *
        ((ofComplexManifold (Fin d → ℂ) U).del
          (smoothZeroForm (weightC h i) (smooth_weightC h i))).1 x ![v0] := by
    rw [hv]
    have hsm := smulSmoothTypeForm_apply (invWeightC h i) (smooth_invWeightC h i)
      (delType 0 0 (smoothZeroTypeForm (weightC h i) (smooth_weightC h i))) x ![v0]
    refine hsm.trans ?_
    rw [invWeightC, Complex.ofReal_inv]
    exact congrArg (((h.weight i ⟨x.1, x.2.2⟩ : ℂ))⁻¹ * ·)
      (delType_apply 0 0 (smoothZeroTypeForm (weightC h i) (smooth_weightC h i)) x ![v0])
  exact hL.trans (h1.trans hR.symm)

private lemma delBundle_localForm_eq_smul_delType {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) (i : L.ι) :
    (BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i =
      smulSmoothTypeForm (invWeightC h i) (smooth_invWeightC h i)
        (delType p q (smulSmoothTypeForm (weightC h i) (smooth_weightC h i) (α.localForm i))) := by
  have hleib := delType_smulSmoothTypeForm (weightC h i) (smooth_weightC h i) (α.localForm i)
  rw [BundleDolbeaultForm.delBundle_localForm, hleib, smulSmoothTypeForm_add,
    ← wedgeOneZeroLeft_smulSmoothTypeForm_left, ← connectionForm_eq_invWeight_delType h i,
    add_comm (delType p q (α.localForm i)) _]
  congr 1
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have h1 := smulSmoothTypeForm_apply (invWeightC h i) (smooth_invWeightC h i)
    (smulSmoothTypeForm (weightC h i) (smooth_weightC h i) (delType p q (α.localForm i))) x v
  have h2 := smulSmoothTypeForm_apply (weightC h i) (smooth_weightC h i)
    (delType p q (α.localForm i)) x v
  refine (h1.trans ?_).symm
  rw [h2]; dsimp only [invWeightC, weightC]
  rw [Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (h.weight_pos i _).ne'), one_mul]

/-- Local conjugation identity `D'_L = h_i⁻¹ ∘ ∂ ∘ h_i` on `⊤ ⊓ L.cover i`. -/
private lemma delBundle_localForm_coe_eq_invWeight_del_weight
    {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ p q) (i : L.ι) :
    ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) _ ℂ n)
        (show (p + q) + 1 = (p + 1) + q by omega)
        (smulSmoothForm (invWeightC h i) (smooth_invWeightC h i)
          ((ofComplexManifold (Fin d → ℂ) _).del
            (smulSmoothForm (weightC h i) (smooth_weightC h i) (α.localForm i).1))) := by
  let U : Opens M := ⊤ ⊓ L.cover i
  have hsm_eq : (smulSmoothTypeForm (weightC h i) (smooth_weightC h i) (α.localForm i)).1 =
      smulSmoothForm (weightC h i) (smooth_weightC h i) (α.localForm i).1 :=
    smoothForm_ext_bn fun y w ↦
      (smulSmoothTypeForm_apply (weightC h i) (smooth_weightC h i) (α.localForm i) y w).trans
        (smulSmoothForm_apply (weightC h i) (smooth_weightC h i) (α.localForm i).1 y w).symm
  refine smoothForm_ext_bn fun x v ↦ ?_
  have hpt := congrArg
    (fun η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) (p + 1) q ↦ η.1.1 x v)
    (delBundle_localForm_eq_smul_delType h α i)
  refine hpt.trans ?_
  have h1 := smulSmoothTypeForm_apply (invWeightC h i) (smooth_invWeightC h i)
    (delType p q (smulSmoothTypeForm (weightC h i) (smooth_weightC h i) (α.localForm i))) x v
  have h2 := delType_apply p q
    (smulSmoothTypeForm (weightC h i) (smooth_weightC h i) (α.localForm i)) x v
  have h3 : (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ n)
      (show (p + q) + 1 = (p + 1) + q by omega)
      (smulSmoothForm (invWeightC h i) (smooth_invWeightC h i)
        ((ofComplexManifold (Fin d → ℂ) U).del
          (smulSmoothForm (weightC h i) (smooth_weightC h i) (α.localForm i).1)))).1 x v =
      invWeightC h i x * ((ofComplexManifold (Fin d → ℂ) U).del
        (smulSmoothForm (weightC h i) (smooth_weightC h i) (α.localForm i).1)).1 x
        (v ∘ Fin.cast (show (p + q) + 1 = (p + 1) + q by omega)) := by
    rw [SmoothForm.cast_apply, smulSmoothForm_apply]
  refine h1.trans <| (congrArg (invWeightC h i x * ·) h2).trans ?_
  rw [hsm_eq]; exact h3.symm

/-- Local conjugation identity `∂̄_L^* = h_i⁻¹ ∘ ∂̄^* ∘ h_i` on `⊤ ⊓ L.cover i`. -/
private lemma delBarBundleAdj_localForm_coe_eq_invWeight_delBarSmoothAdj_weight
    {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (β : BundleDolbeaultForm L ⊤ p (q + 1)) (i : L.ι) :
    ((delBarBundleAdj h hσ p q β).localForm i).1 =
      smulSmoothForm (invWeightC h i) (smooth_invWeightC h i)
        (delBarSmoothAdj (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
          (smulSmoothForm (weightC h i) (smooth_weightC h i) (β.localForm i).1)) := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · obtain ⟨hp, hq1⟩ := hbd
    have hkl : (p + q + 1) + ((d - (q + 1)) + (d - p)) = 2 * d := by omega
    have hkl' : (((d - (q + 1)) + (d - p)) + 1) + (p + q) = 2 * d := by omega
    have h1 := delBarBundleAdj_localForm_coe h hσ hp hq1 rfl β i
      (smooth_weightC h i) (smooth_invWeightC h i)
    have h2 := delBarSmoothAdj_of_le (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl
      (smulSmoothForm (weightC h i) (smooth_weightC h i) (β.localForm i).1)
    have hstar1 := complexHodgeStar_smulSmoothForm_bn hσ hkl'
      (invWeightC h i) (smooth_invWeightC h i)
      ((ofComplexManifold (Fin d → ℂ) _).del
        (smulSmoothForm (weightC h i) (smooth_weightC h i)
          (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl (β.localForm i).1)))
    have hstar2 := complexHodgeStar_smulSmoothForm_bn hσ hkl
      (weightC h i) (smooth_weightC h i) (β.localForm i).1
    have hneg := smulSmoothForm_neg_bn (invWeightC h i) (smooth_invWeightC h i)
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl'
        ((ofComplexManifold (Fin d → ℂ) _).del
          (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl
            (smulSmoothForm (weightC h i) (smooth_weightC h i) (β.localForm i).1))))
    refine h1.trans <| (congrArg Neg.neg ?_).trans (hneg.symm.trans (congrArg _ h2.symm))
    exact hstar1.trans <| congrArg
      (fun η ↦ smulSmoothForm (invWeightC h i) (smooth_invWeightC h i)
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl'
          ((ofComplexManifold (Fin d → ℂ) _).del η))) hstar2.symm
  · have hβ0 : β = 0 := bundleDolbeaultForm_eq_zero_of_lt β (by omega)
    rw [hβ0, LinearMap.map_zero (delBarBundleAdj h hσ p q)]
    have h0 : ((0 : BundleDolbeaultForm L ⊤ p (q + 1)).localForm i).1 = 0 := rfl
    rw [h0]
    have hsm0 : smulSmoothForm (weightC h i) (smooth_weightC h i)
        (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ (p + (q + 1))) = 0 :=
      smoothForm_ext_bn fun y w ↦ by rw [smulSmoothForm_apply]; exact mul_zero _
    rw [hsm0, LinearMap.map_zero]
    exact smoothForm_ext_bn fun x v ↦ by rw [smulSmoothForm_apply]; exact (mul_zero _).symm

/-- Local identity `(D'_L)^* = ∂^*` on `⊤ ⊓ L.cover i`. -/
private lemma delBundleAdj_localForm_coe_eq_delSmoothAdj
    {L : HolomorphicLineBundle (Fin d → ℂ) M} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (β : BundleDolbeaultForm L ⊤ (p + 1) q) (i : L.ι) :
    ((delBundleAdj L hσ p q β).localForm i).1 =
      delSmoothAdj (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) _ ℂ n)
          (show (p + 1) + q = (p + q) + 1 by omega) (β.localForm i).1) := by
  by_cases hbd : p + 1 ≤ d ∧ q ≤ d
  · obtain ⟨hp1, hq⟩ := hbd
    set l := (d - q) + (d - (p + 1))
    have hkl : ((p + q) + 1) + l = 2 * d := by omega
    rw [delBundleAdj_localForm_coe hσ hp1 hq rfl β i,
      delSmoothAdj_of_le (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl]
    congr 3
    have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : k₁ + l = 2 * d) (h2 : k₂ + l = 2 * d)
        (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ k₁),
        complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) h1 φ =
          complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) h2
            (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk φ) := by
      intro k₁ k₂ hk h1 h2 φ; subst hk; rfl
    exact hcast (show (p + 1) + q = (p + q) + 1 by omega) _ _ (β.localForm i).1
  · have hβ0 : β = 0 := bundleDolbeaultForm_eq_zero_of_lt β (by omega)
    rw [hβ0, LinearMap.map_zero (delBundleAdj L hσ p q)]
    have h0 : ((0 : BundleDolbeaultForm L ⊤ (p + 1) q).localForm i).1 = 0 := rfl
    have hcast0 : LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + 1) + q = (p + q) + 1 by omega)
        (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ ((p + 1) + q)) = 0 :=
      LinearEquiv.map_zero _
    rw [h0, hcast0, map_zero]; rfl

private lemma lefschetzLambdaBundle_delBarBundle_localForm_coe
    {L : HolomorphicLineBundle (Fin d → ℂ) M} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) (i : L.ι) :
    ((lefschetzLambdaBundle hσ p (q + 1)
        (BundleDolbeaultForm.delBarBundle L ⊤ (p + 1) (q + 1) α)).localForm i).1 =
      lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) ((p + q) + 1)
        ((ofComplexManifold (Fin d → ℂ) _).delBar
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
            (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1)) := by
  rw [lefschetzLambdaBundle_localForm_coe, BundleDolbeaultForm.delBarBundle_localForm,
    coe_delBarType, delBar_cast]
  rfl

private lemma delBarBundle_lefschetzLambdaBundle_localForm_coe
    {L : HolomorphicLineBundle (Fin d → ℂ) M} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) (i : L.ι) :
    ((BundleDolbeaultForm.delBarBundle L ⊤ p q
        (lefschetzLambdaBundle hσ p q α)).localForm i).1 =
      (ofComplexManifold (Fin d → ℂ) _).delBar
        (lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
            (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1)) := by
  rw [BundleDolbeaultForm.delBarBundle_localForm, coe_delBarType,
    lefschetzLambdaBundle_localForm_coe]

private lemma neg_I_smul_delBundleAdj_localForm_coe
    {L : HolomorphicLineBundle (Fin d → ℂ) M} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) (i : L.ι) :
    (((-Complex.I) • delBundleAdj L hσ p (q + 1) α).localForm i).1 =
      (-Complex.I) • delSmoothAdj (isKahler_restrict (⊤ ⊓ L.cover i) hσ) ((p + q) + 1)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
          (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1) := by
  change (-Complex.I) • ((delBundleAdj L hσ p (q + 1) α).localForm i).1 = _
  rw [delBundleAdj_localForm_coe_eq_delSmoothAdj hσ]
  rfl

/-- **First twisted Kähler identity**: `[Λ_σ, ∂̄_L] = -i (D'_L)^*` on `A^{p+1, q+1}(M, L)`. -/
theorem lefschetzLambdaBundle_delBarBundle_sub {L : HolomorphicLineBundle (Fin d → ℂ) M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) :
    lefschetzLambdaBundle hσ p (q + 1)
        (BundleDolbeaultForm.delBarBundle L ⊤ (p + 1) (q + 1) α) -
      BundleDolbeaultForm.delBarBundle L ⊤ p q (lefschetzLambdaBundle hσ p q α) =
      (-Complex.I) • delBundleAdj L hσ p (q + 1) α :=
  bundleDolbeaultForm_ext_coe fun i ↦
    (congrArg₂ (· - ·) (lefschetzLambdaBundle_delBarBundle_localForm_coe hσ α i)
      (delBarBundle_lefschetzLambdaBundle_localForm_coe hσ α i)).trans <|
      (lefschetzLambdaSmooth_delBar_sub (isKahler_restrict (⊤ ⊓ L.cover i) hσ) _).trans
        (neg_I_smul_delBundleAdj_localForm_coe hσ α i).symm

/-- **First twisted Kähler identity in antiholomorphic degree `0`**:
`Λ_σ (∂̄_L α) = -i (D'_L)^* α` on `A^{p+1, 0}(M, L)`. -/
theorem lefschetzLambdaBundle_delBarBundle_zero {L : HolomorphicLineBundle (Fin d → ℂ) M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) 0) :
    lefschetzLambdaBundle hσ p 0 (BundleDolbeaultForm.delBarBundle L ⊤ (p + 1) 0 α) =
      (-Complex.I) • delBundleAdj L hσ p 0 α := by
  refine bundleDolbeaultForm_ext_coe fun i ↦ ?_
  let U : Opens M := ⊤ ⊓ L.cover i
  let hσi := isKahler_restrict U hσ
  rw [lefschetzLambdaBundle_localForm_coe, BundleDolbeaultForm.delBarBundle_localForm,
    coe_delBarType]
  change _ = (-Complex.I) • ((delBundleAdj L hσ p 0 α).localForm i).1
  rw [delBundleAdj_localForm_coe_eq_delSmoothAdj hσ]
  cases p with
  | zero => exact lefschetzLambdaSmooth_delBar_one hσi (α.localForm i).1
  | succ p' =>
    let φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (p' + 2) :=
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p' + 1 + 1) + 0 = p' + 2 by omega) (α.localForm i).1
    have hlam0 : lefschetzLambdaSmooth hσi p' φ = 0 :=
      lefschetzLambdaSmooth_eq_zero_of_isOfType_zero_right hσi
        ((((ofComplexManifold (Fin d → ℂ) U).mem_typeForms (p' + 1 + 1) 0 _).mp
          (α.localForm i).2).cast (show (p' + 1 + 1) + 0 = p' + 2 by omega))
    have hcomm := lefschetzLambdaSmooth_delBar_sub hσi φ
    rw [hlam0, LinearMap.map_zero, sub_zero] at hcomm
    rw [delBar_cast] at hcomm
    exact hcomm

private lemma lefschetzLambdaSmooth_cast_smul_del_smul {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k₁ k₂ k₃ k₄ : ℕ} (h12 : k₁ + 1 = k₂) (h23 : k₂ = k₃ + 2) (h14 : k₁ = k₄ + 2)
    (h43 : k₄ + 1 = k₃) (g₁ g₂ : U → ℂ) (hg₁ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₁)
    (hg₂ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₂) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁) :
    lefschetzLambdaSmooth (isKahler_restrict U hσ) k₃
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) h23
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) h12
            (smulSmoothForm g₁ hg₁
              ((ofComplexManifold (Fin d → ℂ) U).del (smulSmoothForm g₂ hg₂ φ))))) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) h43
        (smulSmoothForm g₁ hg₁
          (lefschetzLambdaSmooth (isKahler_restrict U hσ) (k₄ + 1)
            ((ofComplexManifold (Fin d → ℂ) U).del
              (smulSmoothForm g₂ hg₂
                (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) h14 φ))))) := by
  subst h14; subst h12; subst h43
  exact lefschetzLambdaSmooth_smulSmoothForm hσ g₁ hg₁ _

private lemma smul_smulSmoothForm_delBarSmoothAdj_cast {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k₁ k₂ : ℕ} (h12 : k₁ + 1 = k₂) (h21 : k₂ + 1 = k₁ + 2) (c : ℂ) (g₁ g₂ : U → ℂ)
    (hg₁ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₁)
    (hg₂ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₂)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (k₂ + 1)) :
    c • smulSmoothForm g₁ hg₁
        (delBarSmoothAdj (isKahler_restrict U hσ) k₂ (smulSmoothForm g₂ hg₂ φ)) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) h12
        (smulSmoothForm g₁ hg₁
          (c • delBarSmoothAdj (isKahler_restrict U hσ) (k₁ + 1)
            (smulSmoothForm g₂ hg₂
              (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) h21 φ)))) := by
  subst h12
  exact (smulSmoothForm_smul_bn g₁ hg₁ c _).symm

private lemma lefschetzLambdaBundle_delBundle_localForm_coe
    {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) (i : L.ι) :
    ((lefschetzLambdaBundle hσ (p + 1) q
        (BundleDolbeaultForm.delBundle h ⊤ (p + 1) (q + 1) α)).localForm i).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + q) + 1 = (p + 1) + q by omega)
        (smulSmoothForm (invWeightC h i) (smooth_invWeightC h i)
          (lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) ((p + q) + 1)
            ((ofComplexManifold (Fin d → ℂ) _).del
              (smulSmoothForm (weightC h i) (smooth_weightC h i)
                (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
                  (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1))))) := by
  rw [lefschetzLambdaBundle_localForm_coe, delBundle_localForm_coe_eq_invWeight_del_weight h]
  exact lefschetzLambdaSmooth_cast_smul_del_smul hσ (by omega) (by omega) (by omega) (by omega)
    (invWeightC h i) (weightC h i) (smooth_invWeightC h i) (smooth_weightC h i) (α.localForm i).1

private lemma delBundle_lefschetzLambdaBundle_localForm_coe
    {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) (i : L.ι) :
    ((BundleDolbeaultForm.delBundle h ⊤ p q
        (lefschetzLambdaBundle hσ p q α)).localForm i).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + q) + 1 = (p + 1) + q by omega)
        (smulSmoothForm (invWeightC h i) (smooth_invWeightC h i)
          ((ofComplexManifold (Fin d → ℂ) _).del
            (lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
              (smulSmoothForm (weightC h i) (smooth_weightC h i)
                (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
                  (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1))))) := by
  rw [delBundle_localForm_coe_eq_invWeight_del_weight h, lefschetzLambdaBundle_localForm_coe,
    ← lefschetzLambdaSmooth_smulSmoothForm hσ]

private lemma I_smul_delBarBundleAdj_localForm_coe
    {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) (i : L.ι) :
    ((Complex.I • delBarBundleAdj h hσ (p + 1) q α).localForm i).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + q) + 1 = (p + 1) + q by omega)
        (smulSmoothForm (invWeightC h i) (smooth_invWeightC h i)
          (Complex.I • delBarSmoothAdj (isKahler_restrict (⊤ ⊓ L.cover i) hσ) ((p + q) + 1)
            (smulSmoothForm (weightC h i) (smooth_weightC h i)
              (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
                (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1)))) := by
  change Complex.I • ((delBarBundleAdj h hσ (p + 1) q α).localForm i).1 = _
  rw [delBarBundleAdj_localForm_coe_eq_invWeight_delBarSmoothAdj_weight h hσ]
  exact smul_smulSmoothForm_delBarSmoothAdj_cast hσ (k₁ := p + q) (k₂ := (p + 1) + q)
    (show (p + q) + 1 = (p + 1) + q by omega) (show ((p + 1) + q) + 1 = (p + q) + 2 by omega)
    Complex.I (invWeightC h i) (weightC h i) (smooth_invWeightC h i) (smooth_weightC h i)
    (α.localForm i).1

private lemma sub_cast_smul_eq {U : Opens M} {k₁ k₂ : ℕ} (hk : k₁ = k₂) (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    {a b c : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₂} {x y z : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁}
    (ha : a = LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk
      (smulSmoothForm g hg x))
    (hb : b = LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk
      (smulSmoothForm g hg y))
    (hxy : x - y = z)
    (hc : c = LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk
      (smulSmoothForm g hg z)) : a - b = c := by
  rw [ha, hb, hc, ← smoothForm_cast_sub, ← smulSmoothForm_sub_bn, hxy]

/-- **Second twisted Kähler identity**: `[Λ_σ, D'_L] = i ∂̄_L^*` on `A^{p+1, q+1}(M, L)`. -/
theorem lefschetzLambdaBundle_delBundle_sub {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) :
    lefschetzLambdaBundle hσ (p + 1) q (BundleDolbeaultForm.delBundle h ⊤ (p + 1) (q + 1) α) -
      BundleDolbeaultForm.delBundle h ⊤ p q (lefschetzLambdaBundle hσ p q α) =
      Complex.I • delBarBundleAdj h hσ (p + 1) q α :=
  bundleDolbeaultForm_ext_coe fun i ↦
    sub_cast_smul_eq (show (p + q) + 1 = (p + 1) + q by omega)
      (invWeightC h i) (smooth_invWeightC h i)
      (lefschetzLambdaBundle_delBundle_localForm_coe h hσ α i)
      (delBundle_lefschetzLambdaBundle_localForm_coe h hσ α i)
      (lefschetzLambdaSmooth_del_sub (isKahler_restrict (⊤ ⊓ L.cover i) hσ) _)
      (I_smul_delBarBundleAdj_localForm_coe h hσ α i)

private lemma lefschetzLambdaSmooth_del_of_isOfType_zero_left {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {q : ℕ}
    (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (q + 1))
    (hψ : ψ.IsOfType (ofComplexManifold (Fin d → ℂ) U) 0 (q + 1)) :
    lefschetzLambdaSmooth (isKahler_restrict U hσ) q ((ofComplexManifold (Fin d → ℂ) U).del ψ) =
      Complex.I • delBarSmoothAdj (isKahler_restrict U hσ) q ψ := by
  cases q with
  | zero => exact lefschetzLambdaSmooth_del_one (isKahler_restrict U hσ) ψ
  | succ q' =>
    have hlam0 := lefschetzLambdaSmooth_eq_zero_of_isOfType_zero_left (q := q' + 2)
      (isKahler_restrict U hσ) hψ
    have hc := lefschetzLambdaSmooth_del_sub (isKahler_restrict U hσ) ψ
    rw [hlam0, LinearMap.map_zero, sub_zero] at hc
    exact hc

private lemma lefschetzLambdaSmooth_del_zero_left_cast {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k q : ℕ} (hk : k = q) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (k + 1))
    (hψ : (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
      (congrArg (· + 1) hk) ψ).IsOfType (ofComplexManifold (Fin d → ℂ) U) 0 (q + 1)) :
    lefschetzLambdaSmooth (isKahler_restrict U hσ) k ((ofComplexManifold (Fin d → ℂ) U).del ψ) =
      Complex.I • delBarSmoothAdj (isKahler_restrict U hσ) k ψ := by
  subst hk
  exact lefschetzLambdaSmooth_del_of_isOfType_zero_left hσ ψ hψ

/-- **Second twisted Kähler identity in holomorphic degree `0`**:
`Λ_σ (D'_L α) = i ∂̄_L^* α` on `A^{0, q+1}(M, L)`. -/
theorem lefschetzLambdaBundle_delBundle_zero {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {q : ℕ} (α : BundleDolbeaultForm L ⊤ 0 (q + 1)) :
    lefschetzLambdaBundle hσ 0 q (BundleDolbeaultForm.delBundle h ⊤ 0 (q + 1) α) =
      Complex.I • delBarBundleAdj h hσ 0 q α := by
  refine bundleDolbeaultForm_ext_coe fun i ↦ ?_
  let U : Opens M := ⊤ ⊓ L.cover i
  have hsm : smulSmoothForm (weightC h i) (smooth_weightC h i) (α.localForm i).1 =
      (smulSmoothTypeForm (weightC h i) (smooth_weightC h i) (α.localForm i)).1 :=
    smoothForm_ext_bn fun y w ↦
      (smulSmoothForm_apply (weightC h i) (smooth_weightC h i) (α.localForm i).1 y w).trans
        (smulSmoothTypeForm_apply (weightC h i) (smooth_weightC h i) (α.localForm i) y w).symm
  have hT := ((ofComplexManifold (Fin d → ℂ) U).mem_typeForms 0 (q + 1) _).mp
    (smulSmoothTypeForm (weightC h i) (smooth_weightC h i) (α.localForm i)).2
  rw [← hsm] at hT
  have hcomm0 := lefschetzLambdaSmooth_del_zero_left_cast (U := U) hσ (Nat.zero_add q)
    (smulSmoothForm (weightC h i) (smooth_weightC h i) (α.localForm i).1)
    (hT.cast (Nat.zero_add (q + 1)))
  rw [lefschetzLambdaBundle_localForm_coe, delBundle_localForm_coe_eq_invWeight_del_weight h]
  change lefschetzLambdaSmooth (isKahler_restrict U hσ) (0 + q)
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show 1 + (q + 1) = (0 + q) + 2 by omega)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
          (show (0 + (q + 1)) + 1 = 1 + (q + 1) by omega)
          (smulSmoothForm (invWeightC h i) (smooth_invWeightC h i)
            ((ofComplexManifold (Fin d → ℂ) U).del
              (smulSmoothForm (weightC h i) (smooth_weightC h i) (α.localForm i).1))))) =
    Complex.I • ((delBarBundleAdj h hσ 0 q α).localForm i).1
  rw [delBarBundleAdj_localForm_coe_eq_invWeight_delBarSmoothAdj_weight h hσ,
    smoothForm_cast_cast, smoothForm_cast_rfl, lefschetzLambdaSmooth_smulSmoothForm hσ, hcomm0,
    smulSmoothForm_smul_bn]

end TwistedKahlerIdentities

/-! ### 3. Operator Bochner–Kodaira–Nakano Identity `Δ''_h = Δ'_h + [i Θ(L, h), Λ_σ]` -/

section BochnerNakanoOperator

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private def smulCompBN {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (c : ℂ) (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) : V →ₗ[ℂ] V where
  toFun x := c • f (g x)
  map_add' x y := by rw [map_add, map_add, smul_add]
  map_smul' r x := by rw [map_smul, map_smul, RingHom.id_apply, smul_comm]

private def smulCommBN {V W₁ W₂ : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (c : ℂ) (f₁ : W₁ →ₗ[ℂ] V) (g₁ : V →ₗ[ℂ] W₁) (f₂ : W₂ →ₗ[ℂ] V) (g₂ : V →ₗ[ℂ] W₂) :
    V →ₗ[ℂ] V where
  toFun x := c • (f₁ (g₁ x) - f₂ (g₂ x))
  map_add' x y := by rw [map_add, map_add, map_add, map_add, ← sub_add_sub_comm, smul_add]
  map_smul' r x := by
    rw [map_smul, map_smul, map_smul, map_smul, RingHom.id_apply, ← smul_sub, smul_comm]

/-- The curvature-Lefschetz commutator operator `[i Θ(L, h), Λ_σ]` on `BundleDolbeaultForm L ⊤ p q`:
* on `(0, q)` and `(p + 1, 0)` (where `Λ_σ = 0`), it equals `-i · Λ_σ (Θ(L, h) ∧ α)`;
* on `(p + 1, q + 1)`, it equals `i · (Θ(L, h) ∧ Λ_σ α - Λ_σ (Θ(L, h) ∧ α))`. -/
def curvatureCommutatorBundle {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) :
    ∀ p q : ℕ, BundleDolbeaultForm L ⊤ p q →ₗ[ℂ] BundleDolbeaultForm L ⊤ p q
  | 0, q => smulCompBN (-Complex.I) (lefschetzLambdaBundle (L := L) hσ 0 q)
      (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ 0 q)
  | p + 1, 0 => smulCompBN (-Complex.I) (lefschetzLambdaBundle (L := L) hσ (p + 1) 0)
      (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ (p + 1) 0)
  | p + 1, q + 1 => smulCommBN Complex.I
      (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ p q)
      (lefschetzLambdaBundle (L := L) hσ p q)
      (lefschetzLambdaBundle (L := L) hσ (p + 1) (q + 1))
      (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ (p + 1) (q + 1))

/-- Action of `curvatureCommutatorBundle` on `(0, q)`-forms. -/
theorem curvatureCommutatorBundle_zero_left_apply {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (q : ℕ) (α : BundleDolbeaultForm L ⊤ 0 q) :
    curvatureCommutatorBundle h hσ 0 q α =
      (-Complex.I) • lefschetzLambdaBundle hσ 0 q
        (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ 0 q α) := by rfl

/-- Action of `curvatureCommutatorBundle` on `(p + 1, 0)`-forms. -/
theorem curvatureCommutatorBundle_succ_zero_apply {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p : ℕ) (α : BundleDolbeaultForm L ⊤ (p + 1) 0) :
    curvatureCommutatorBundle h hσ (p + 1) 0 α =
      (-Complex.I) • lefschetzLambdaBundle hσ (p + 1) 0
        (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ (p + 1) 0 α) := by rfl

/-- Action of `curvatureCommutatorBundle` on `(p + 1, q + 1)`-forms. -/
@[simp] theorem curvatureCommutatorBundle_succ_succ_apply {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) :
    curvatureCommutatorBundle h hσ (p + 1) (q + 1) α =
      Complex.I • (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ p q
          (lefschetzLambdaBundle hσ p q α) -
        lefschetzLambdaBundle hσ (p + 1) (q + 1)
          (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ (p + 1) (q + 1) α)) := by rfl

private lemma solve_I_smul {L : HolomorphicLineBundle (Fin d → ℂ) M} {p q : ℕ}
    {x y : BundleDolbeaultForm L ⊤ p q} (h : y = Complex.I • x) : x = (-Complex.I) • y := by
  rw [h]
  ext i z v
  change (x.localForm i).1.1 z v = (-Complex.I) * (Complex.I * (x.localForm i).1.1 z v)
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, _root_.neg_neg, one_mul]

private lemma solve_neg_I_smul {L : HolomorphicLineBundle (Fin d → ℂ) M} {p q : ℕ}
    {x y : BundleDolbeaultForm L ⊤ p q} (h : y = (-Complex.I) • x) : x = Complex.I • y := by
  rw [h]
  ext i z v
  change (x.localForm i).1.1 z v = Complex.I * ((-Complex.I) * (x.localForm i).1.1 z v)
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, _root_.neg_neg, one_mul]

private def evalBDF {L : HolomorphicLineBundle (Fin d → ℂ) M} {p q : ℕ}
    (i : L.ι) (x : (⊤ ⊓ L.cover i : Opens M)) (v : Fin (p + q) → Fin d → ℂ)
    (α : BundleDolbeaultForm L ⊤ p q) : ℂ :=
  (α.localForm i).1.1 x v

private lemma bkn_c_00 {a b lx ly lz : ℂ} (h1 : lx = Complex.I * a) (h2 : ly = (-Complex.I) * b)
    (hl : lz = lx + ly) : a = b + (-Complex.I) * lz := by
  rw [hl, h1, h2]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (a - b) * hI

private lemma bkn_c_0s {a₁ a₂ b u lx ly lz : ℂ} (h1 : a₁ = (-Complex.I) * u)
    (h2 : lx = Complex.I * a₂) (h3 : ly - u = (-Complex.I) * b) (hl : lz = lx + ly) :
    a₁ + a₂ = b + (-Complex.I) * lz := by
  have hly : ly = u + (-Complex.I) * b := by linear_combination h3
  rw [hl, h1, h2, hly]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (a₂ - b) * hI

private lemma bkn_c_s0 {a b₁ b₂ u lx ly lz : ℂ} (h1 : b₁ = Complex.I * u)
    (h2 : ly = (-Complex.I) * b₂) (h3 : lx - u = Complex.I * a) (hl : lz = lx + ly) :
    a = (b₁ + b₂) + (-Complex.I) * lz := by
  have hlx : lx = u + Complex.I * a := by linear_combination h3
  rw [hl, h1, h2, hlx]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (a - b₂) * hI

private lemma bkn_c_ss {a₁ a₂ b₁ b₂ u₁ u₂ v₁ v₂ lx ly w₁ w₂ : ℂ}
    (hdb : a₁ = (-Complex.I) * (u₁ - u₂)) (h2 : lx - v₁ = Complex.I * a₂)
    (hd : b₁ = Complex.I * (v₁ - v₂)) (h4 : ly - u₁ = (-Complex.I) * b₂)
    (hc1 : v₂ + u₂ = w₁) (hl : w₂ = lx + ly) :
    a₁ + a₂ = (b₁ + b₂) + Complex.I * (w₁ - w₂) := by
  have hlx : lx = v₁ + Complex.I * a₂ := by linear_combination h2
  have hly : ly = u₁ + (-Complex.I) * b₂ := by linear_combination h4
  rw [hdb, hd, ← hc1, hl, hlx, hly]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (a₂ - b₂) * hI

private lemma lefschetzLambdaBundle_wedgeCurvature_eq {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (α : BundleDolbeaultForm L ⊤ p q) :
    lefschetzLambdaBundle hσ p q
        (BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ p q α) =
      lefschetzLambdaBundle hσ p q
        (BundleDolbeaultForm.delBundle h ⊤ p (q + 1)
          (BundleDolbeaultForm.delBarBundle L ⊤ p q α)) +
      lefschetzLambdaBundle hσ p q
        (BundleDolbeaultForm.delBarBundle L ⊤ (p + 1) q
          (BundleDolbeaultForm.delBundle h ⊤ p q α)) :=
  (congrArg (lefschetzLambdaBundle hσ p q)
    (BundleDolbeaultForm.delBundle_delBarBundle_add_delBarBundle_delBundle h ⊤ p q α).symm).trans
    ((lefschetzLambdaBundle (L := L) hσ p q).map_add _ _)

private lemma delBarBundle_delBarBundleAdj_zero_succ {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (q' : ℕ) (α : BundleDolbeaultForm L ⊤ 0 (q' + 1)) :
    BundleDolbeaultForm.delBarBundle L ⊤ 0 q' (delBarBundleAdj h hσ 0 q' α) =
      (-Complex.I) • BundleDolbeaultForm.delBarBundle L ⊤ 0 q'
        (lefschetzLambdaBundle hσ 0 q' (BundleDolbeaultForm.delBundle h ⊤ 0 (q' + 1) α)) :=
  (congrArg (BundleDolbeaultForm.delBarBundle L ⊤ 0 q')
    (solve_I_smul (lefschetzLambdaBundle_delBundle_zero h hσ α))).trans
    ((BundleDolbeaultForm.delBarBundle L ⊤ 0 q').map_smul (-Complex.I) _)

private lemma delBundle_delBundleAdj_succ_zero {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p' : ℕ) (α : BundleDolbeaultForm L ⊤ (p' + 1) 0) :
    BundleDolbeaultForm.delBundle h ⊤ p' 0 (delBundleAdj L hσ p' 0 α) =
      Complex.I • BundleDolbeaultForm.delBundle h ⊤ p' 0
        (lefschetzLambdaBundle hσ p' 0 (BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) 0 α)) :=
  (congrArg (BundleDolbeaultForm.delBundle h ⊤ p' 0)
    (solve_neg_I_smul (lefschetzLambdaBundle_delBarBundle_zero hσ α))).trans
    ((BundleDolbeaultForm.delBundle h ⊤ p' 0).map_smul Complex.I _)

private lemma delBarBundle_delBarBundleAdj_succ_succ {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p' q' : ℕ) (α : BundleDolbeaultForm L ⊤ (p' + 1) (q' + 1)) :
    BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) q' (delBarBundleAdj h hσ (p' + 1) q' α) =
      (-Complex.I) • (BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) q'
          (lefschetzLambdaBundle hσ (p' + 1) q'
            (BundleDolbeaultForm.delBundle h ⊤ (p' + 1) (q' + 1) α)) -
        BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) q'
          (BundleDolbeaultForm.delBundle h ⊤ p' q' (lefschetzLambdaBundle hσ p' q' α))) :=
  (congrArg (BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) q')
    (solve_I_smul (lefschetzLambdaBundle_delBundle_sub h hσ α))).trans <|
    ((BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) q').map_smul (-Complex.I) _).trans <|
      congrArg ((-Complex.I) • ·)
        ((BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) q').map_sub _ _)

private lemma delBundle_delBundleAdj_succ_succ {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p' q' : ℕ) (α : BundleDolbeaultForm L ⊤ (p' + 1) (q' + 1)) :
    BundleDolbeaultForm.delBundle h ⊤ p' (q' + 1) (delBundleAdj L hσ p' (q' + 1) α) =
      Complex.I • (BundleDolbeaultForm.delBundle h ⊤ p' (q' + 1)
          (lefschetzLambdaBundle hσ p' (q' + 1)
            (BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) (q' + 1) α)) -
        BundleDolbeaultForm.delBundle h ⊤ p' (q' + 1)
          (BundleDolbeaultForm.delBarBundle L ⊤ p' q' (lefschetzLambdaBundle hσ p' q' α))) :=
  (congrArg (BundleDolbeaultForm.delBundle h ⊤ p' (q' + 1))
    (solve_neg_I_smul (lefschetzLambdaBundle_delBarBundle_sub hσ α))).trans <|
    ((BundleDolbeaultForm.delBundle h ⊤ p' (q' + 1)).map_smul Complex.I _).trans <|
      congrArg (Complex.I • ·) ((BundleDolbeaultForm.delBundle h ⊤ p' (q' + 1)).map_sub _ _)

private lemma bkn_zero_zero {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (α : BundleDolbeaultForm L ⊤ 0 0) :
    dolbeaultLaplacianBundle h hσ 0 0 α =
      delLaplacianBundle h hσ 0 0 α + curvatureCommutatorBundle h hσ 0 0 α := by
  ext i x v
  exact bkn_c_00
    (congrArg (evalBDF i x v)
      (lefschetzLambdaBundle_delBundle_zero h hσ (BundleDolbeaultForm.delBarBundle L ⊤ 0 0 α)))
    (congrArg (evalBDF i x v)
      (lefschetzLambdaBundle_delBarBundle_zero hσ (BundleDolbeaultForm.delBundle h ⊤ 0 0 α)))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_wedgeCurvature_eq h hσ 0 0 α))

private lemma bkn_zero_succ {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (q' : ℕ) (α : BundleDolbeaultForm L ⊤ 0 (q' + 1)) :
    dolbeaultLaplacianBundle h hσ 0 (q' + 1) α =
      delLaplacianBundle h hσ 0 (q' + 1) α + curvatureCommutatorBundle h hσ 0 (q' + 1) α := by
  ext i x v
  exact bkn_c_0s
    (congrArg (evalBDF i x v) (delBarBundle_delBarBundleAdj_zero_succ h hσ q' α))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_delBundle_zero h hσ
      (BundleDolbeaultForm.delBarBundle L ⊤ 0 (q' + 1) α)))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_delBarBundle_sub hσ
      (BundleDolbeaultForm.delBundle h ⊤ 0 (q' + 1) α)))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_wedgeCurvature_eq h hσ 0 (q' + 1) α))

private lemma bkn_succ_zero {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p' : ℕ) (α : BundleDolbeaultForm L ⊤ (p' + 1) 0) :
    dolbeaultLaplacianBundle h hσ (p' + 1) 0 α =
      delLaplacianBundle h hσ (p' + 1) 0 α + curvatureCommutatorBundle h hσ (p' + 1) 0 α := by
  ext i x v
  exact bkn_c_s0
    (congrArg (evalBDF i x v) (delBundle_delBundleAdj_succ_zero h hσ p' α))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_delBarBundle_zero hσ
      (BundleDolbeaultForm.delBundle h ⊤ (p' + 1) 0 α)))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_delBundle_sub h hσ
      (BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) 0 α)))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_wedgeCurvature_eq h hσ (p' + 1) 0 α))

private lemma bkn_succ_succ {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p' q' : ℕ) (α : BundleDolbeaultForm L ⊤ (p' + 1) (q' + 1)) :
    dolbeaultLaplacianBundle h hσ (p' + 1) (q' + 1) α =
      delLaplacianBundle h hσ (p' + 1) (q' + 1) α +
        curvatureCommutatorBundle h hσ (p' + 1) (q' + 1) α := by
  ext i x v
  exact bkn_c_ss
    (congrArg (evalBDF i x v) (delBarBundle_delBarBundleAdj_succ_succ h hσ p' q' α))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_delBundle_sub h hσ
      (BundleDolbeaultForm.delBarBundle L ⊤ (p' + 1) (q' + 1) α)))
    (congrArg (evalBDF i x v) (delBundle_delBundleAdj_succ_succ h hσ p' q' α))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_delBarBundle_sub hσ
      (BundleDolbeaultForm.delBundle h ⊤ (p' + 1) (q' + 1) α)))
    (congrArg (evalBDF i x v)
      (BundleDolbeaultForm.delBundle_delBarBundle_add_delBarBundle_delBundle h ⊤ p' q'
        (lefschetzLambdaBundle hσ p' q' α)))
    (congrArg (evalBDF i x v) (lefschetzLambdaBundle_wedgeCurvature_eq h hσ (p' + 1) (q' + 1) α))

/-- **Bochner–Kodaira–Nakano Operator Identity**: on any Kähler manifold `(M, σ)` and any
Hermitian holomorphic line bundle `(L, h)`,
`Δ''_h α = Δ'_h α + [i Θ(L, h), Λ_σ] α` for all `(p, q)` and all `α ∈ A^{p, q}(M, L)`. -/
theorem dolbeaultLaplacianBundle_eq_delLaplacianBundle_add_curvatureCommutator
    {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (α : BundleDolbeaultForm L ⊤ p q) :
    dolbeaultLaplacianBundle h hσ p q α =
      delLaplacianBundle h hσ p q α + curvatureCommutatorBundle h hσ p q α :=
  match p, q with
  | 0, 0 => bkn_zero_zero h hσ α
  | 0, q' + 1 => bkn_zero_succ h hσ q' α
  | p' + 1, 0 => bkn_succ_zero h hσ p' α
  | p' + 1, q' + 1 => bkn_succ_succ h hσ p' q' α

private lemma mul_sub_zero_bn {c a b : ℂ} (h : b = 0) : c * (a - b) = c * a := by
  rw [h, sub_zero]

private lemma mul_zero_bn {c a : ℂ} (h : a = 0) : c * a = 0 := by rw [h, mul_zero]

private lemma mul_sub_zero_zero_bn {c a b : ℂ} (ha : a = 0) (hb : b = 0) : c * (a - b) = 0 := by
  rw [ha, hb, sub_self, mul_zero]

private lemma add_zero_bn {a b : ℂ} (h : b = 0) : a + b = a := by rw [h, add_zero]

/-- In top holomorphic degree `(d' + 1, q + 1)` on a complex `(d' + 1)`-manifold, the curvature
commutator reduces to `i · Θ(L, h) ∧ Λ_σ α`. -/
theorem curvatureCommutatorBundle_top_succ {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) N} (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) :
    curvatureCommutatorBundle h hσ (d' + 1) (q + 1) α =
      Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q
        (lefschetzLambdaBundle hσ d' q α) := by
  ext i x v
  exact mul_sub_zero_bn (congrArg (evalBDF i x v)
    (lefschetzLambdaBundle_eq_zero_of_lt hσ (Or.inl (Nat.lt_succ_self (d' + 1))) _))

/-- **Top-holomorphic-degree Bochner–Kodaira–Nakano identity** on `(d' + 1, q + 1)`-forms:
`Δ''_h α = Δ'_h α + i · Θ(L, h) ∧ Λ_σ α`. -/
theorem dolbeaultLaplacianBundle_top_succ {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) N} (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) :
    dolbeaultLaplacianBundle h hσ (d' + 1) (q + 1) α =
      delLaplacianBundle h hσ (d' + 1) (q + 1) α +
        Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q
          (lefschetzLambdaBundle hσ d' q α) :=
  (dolbeaultLaplacianBundle_eq_delLaplacianBundle_add_curvatureCommutator h hσ (d' + 1) (q + 1)
    α).trans (congrArg _ (curvatureCommutatorBundle_top_succ h hσ q α))

private lemma wedgeCurvature_zero {L : HolomorphicLineBundle (Fin d → ℂ) M} (p q : ℕ)
    (α : BundleDolbeaultForm L ⊤ p q) :
    BundleDolbeaultForm.wedgeCurvature
        (0 : (ofComplexManifold (Fin d → ℂ) M).typeForms (F := ℂ) 1 1) ⊤ p q α = 0 := by
  ext i x v
  let vT : Fin ((p + 1) + (q + 1)) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
  rw [BundleDolbeaultForm.wedgeCurvature_localForm, wedgeOneOneLeft_apply, wedgeC_def]
  change (SmoothForm.wedgeWith mulℂ (restrictGlobalTypeForm
    (0 : (ofComplexManifold (Fin d → ℂ) M).typeForms (F := ℂ) 1 1)).1 (α.localForm i).1).1 x
    (vT ∘ Fin.cast (show 1 + 1 + (p + q) = p + 1 + (q + 1) by omega)) = 0
  rw [SmoothForm.wedgeWith_apply]
  refine (congrArg (_ • ·) (Finset.sum_eq_zero fun τ _ ↦ ?_)).trans (smul_zero _)
  have h0 : (restrictGlobalTypeForm (U := (⊤ ⊓ L.cover i : Opens M))
      (0 : (ofComplexManifold (Fin d → ℂ) M).typeForms (F := ℂ) 1 1)).1.1 x
      (fun a ↦ (vT ∘ Fin.cast (show 1 + 1 + (p + q) = p + 1 + (q + 1) by omega))
        (τ (Fin.castAdd (p + q) a))) = 0 :=
    restrictGlobalTypeForm_apply (U := (⊤ ⊓ L.cover i : Opens M))
      (0 : (ofComplexManifold (Fin d → ℂ) M).typeForms (F := ℂ) 1 1) x
      (fun a ↦ (v ∘ Fin.cast (show 1 + 1 + (p + q) = p + 1 + (q + 1) by omega))
        (τ (Fin.castAdd (p + q) a)))
  rw [h0, mulℂ_apply, zero_mul, smul_zero]

private lemma wedgeCurvature_chernCurvature_trivial (p q : ℕ)
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    BundleDolbeaultForm.wedgeCurvature
        (chernCurvature (HermitianLineMetric.trivial (Fin d → ℂ) M)) ⊤ p q α = 0 := by
  rw [chernCurvature_trivial (E := Fin d → ℂ) (M := M)]
  exact wedgeCurvature_zero p q α

private lemma lefschetzLambda_wedgeCurvature_trivial {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    lefschetzLambdaBundle hσ p q
        (BundleDolbeaultForm.wedgeCurvature
          (chernCurvature (HermitianLineMetric.trivial (Fin d → ℂ) M)) ⊤ p q α) = 0 :=
  (congrArg (lefschetzLambdaBundle hσ p q) (wedgeCurvature_chernCurvature_trivial p q α)).trans
    ((lefschetzLambdaBundle (L := HolomorphicLineBundle.trivial (Fin d → ℂ) M) hσ p q).map_zero)

/-- On the trivial line bundle with constant metric `h = 1`, the curvature commutator vanishes. -/
@[simp] theorem curvatureCommutatorBundle_trivial_eq_zero
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    curvatureCommutatorBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q α = 0 :=
  match p, q with
  | 0, q => BundleDolbeaultForm.ext fun i x v ↦
      mul_zero_bn (congrArg (evalBDF i x v) (lefschetzLambda_wedgeCurvature_trivial hσ 0 q α))
  | p' + 1, 0 => BundleDolbeaultForm.ext fun i x v ↦
      mul_zero_bn (congrArg (evalBDF i x v)
        (lefschetzLambda_wedgeCurvature_trivial hσ (p' + 1) 0 α))
  | p' + 1, q' + 1 => BundleDolbeaultForm.ext fun i x v ↦
      mul_sub_zero_zero_bn
        (congrArg (evalBDF i x v)
          (wedgeCurvature_chernCurvature_trivial p' q' (lefschetzLambdaBundle hσ p' q' α)))
        (congrArg (evalBDF i x v)
          (lefschetzLambda_wedgeCurvature_trivial hσ (p' + 1) (q' + 1) α))

/-- **Kähler Hodge identity on the trivial line bundle**: `Δ'' = Δ'` on all smooth `(p, q)`-forms
(in particular on `(0, q)`-forms). -/
theorem dolbeaultLaplacianBundle_trivial_eq_delLaplacianBundle
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    dolbeaultLaplacianBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q α =
      delLaplacianBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q α := by
  refine (dolbeaultLaplacianBundle_eq_delLaplacianBundle_add_curvatureCommutator
    _ hσ p q α).trans ?_
  rw [curvatureCommutatorBundle_trivial_eq_zero]
  exact BundleDolbeaultForm.ext fun _ _ _ ↦ add_zero _

/-- **Conjugation symmetry of `Δ''` on the trivial line bundle** over a Kähler manifold:
`Δ'' (conj α) = conj (Δ'' α)`. -/
theorem dolbeaultLaplacianBundle_trivial_conjTrivial
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    dolbeaultLaplacianBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ q p
        (conjTrivialBundleForm α) =
      conjTrivialBundleForm
        (dolbeaultLaplacianBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q α) := by
  rw [dolbeaultLaplacianBundle_conjTrivial hσ α,
    dolbeaultLaplacianBundle_trivial_eq_delLaplacianBundle hσ p q α]

end BochnerNakanoOperator

/-! ### 4. Global `L²` Bochner–Kodaira–Nakano Integral Identities -/

section GlobalL2BochnerNakano

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] {L : HolomorphicLineBundle (Fin d → ℂ) M}
  (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
  (hσ : σ.IsKahler (Fin d → ℂ))

/-- `L_σ` as a `ℂ`-linear map on `KahlerBundleForm`. -/
def lefschetzLKahler (p q : ℕ) :
    KahlerBundleForm h hσ p q →ₗ[ℂ] KahlerBundleForm h hσ (p + 1) (q + 1) :=
  (KahlerBundleForm.toFormLinearEquiv.symm.toLinearMap.comp
    (lefschetzLBundle L hσ p q)).comp KahlerBundleForm.toFormLinearEquiv.toLinearMap

/-- Unwrapping `lefschetzLKahler` recovers `lefschetzLBundle`. -/
@[simp] theorem toForm_lefschetzLKahler (p q : ℕ) (u : KahlerBundleForm h hσ p q) :
    (lefschetzLKahler h hσ p q u).toForm = lefschetzLBundle L hσ p q u.toForm := by rfl

/-- `Λ_σ` as a `ℂ`-linear map on `KahlerBundleForm`. -/
def lefschetzLambdaKahler (p q : ℕ) :
    KahlerBundleForm h hσ (p + 1) (q + 1) →ₗ[ℂ] KahlerBundleForm h hσ p q :=
  (KahlerBundleForm.toFormLinearEquiv.symm.toLinearMap.comp
    (lefschetzLambdaBundle (L := L) hσ p q)).comp KahlerBundleForm.toFormLinearEquiv.toLinearMap

/-- Unwrapping `lefschetzLambdaKahler` recovers `lefschetzLambdaBundle`. -/
@[simp] theorem toForm_lefschetzLambdaKahler (p q : ℕ) (u : KahlerBundleForm h hσ (p + 1) (q + 1)) :
    (lefschetzLambdaKahler h hσ p q u).toForm = lefschetzLambdaBundle hσ p q u.toForm := by rfl

/-- `[i Θ(L, h), Λ_σ]` as a `ℂ`-linear map on `KahlerBundleForm`. -/
def curvatureCommutatorKahler (p q : ℕ) :
    KahlerBundleForm h hσ p q →ₗ[ℂ] KahlerBundleForm h hσ p q :=
  (KahlerBundleForm.toFormLinearEquiv.symm.toLinearMap.comp
    (curvatureCommutatorBundle h hσ p q)).comp KahlerBundleForm.toFormLinearEquiv.toLinearMap

/-- Unwrapping `curvatureCommutatorKahler` recovers `curvatureCommutatorBundle`. -/
@[simp] theorem toForm_curvatureCommutatorKahler (p q : ℕ) (u : KahlerBundleForm h hσ p q) :
    (curvatureCommutatorKahler h hσ p q u).toForm =
      curvatureCommutatorBundle h hσ p q u.toForm := by rfl

/-- `InnerProductSpace` formal adjointness of `L_σ` and `Λ_σ` on `KahlerBundleForm`. -/
theorem lefschetzLKahler_adjoint [CompactSpace M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) (v : KahlerBundleForm h hσ (p + 1) (q + 1)) :
    inner ℂ (lefschetzLKahler h hσ p q u) v = inner ℂ u (lefschetzLambdaKahler h hσ p q v) :=
  bundleL2Inner_lefschetzLBundle h hσ u.toForm v.toForm

/-- Bochner–Kodaira–Nakano identity on `KahlerBundleForm`:
`Δ''_h u = Δ'_h u + [i Θ(L, h), Λ_σ] u`. -/
theorem dolbeaultLaplacian_eq_delLaplacian_add_curvatureCommutator [CompactSpace M] [NeZero d]
    (p q : ℕ) (u : KahlerBundleForm h hσ p q) :
    dolbeaultLaplacian h hσ p q u =
      delLaplacian h hσ p q u + curvatureCommutatorKahler h hσ p q u :=
  KahlerBundleForm.ext <| by
    rw [KahlerBundleForm.toForm_add, toForm_dolbeaultLaplacian, toForm_delLaplacian,
      toForm_curvatureCommutatorKahler]
    exact dolbeaultLaplacianBundle_eq_delLaplacianBundle_add_curvatureCommutator h hσ p q u.toForm

/-- On the trivial line bundle with constant metric `h = 1`, `Δ'' = Δ'` on `KahlerBundleForm`. -/
theorem dolbeaultLaplacian_trivial_eq_delLaplacian [CompactSpace M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q) :
    dolbeaultLaplacian (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q u =
      delLaplacian (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q u :=
  KahlerBundleForm.ext <| by
    rw [toForm_dolbeaultLaplacian, toForm_delLaplacian]
    exact dolbeaultLaplacianBundle_trivial_eq_delLaplacianBundle hσ p q u.toForm

/-- **Global `L²` Bochner–Kodaira–Nakano identity**:
`⟪Δ''_h u, u⟫ = ⟪Δ'_h u, u⟫ + ⟪[i Θ(L, h), Λ_σ] u, u⟫`. -/
theorem inner_dolbeaultLaplacian_self_eq [CompactSpace M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) :
    inner ℂ (dolbeaultLaplacian h hσ p q u) u =
      inner ℂ (delLaplacian h hσ p q u) u +
        inner ℂ (curvatureCommutatorKahler h hσ p q u) u := by
  rw [dolbeaultLaplacian_eq_delLaplacian_add_curvatureCommutator, inner_add_left]

private lemma inner_self_re_eq_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : V) : (inner ℂ v v).re = ‖v‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v

private lemma inner_delBarAdjKahler_left [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (v : KahlerBundleForm h hσ p (q + 1)) (u : KahlerBundleForm h hσ p q) :
    inner ℂ (delBarAdjKahler h hσ p q v) u = inner ℂ v (delBarKahler h hσ p q u) := by
  rw [← inner_conj_symm, ← delBarKahler_adjoint, inner_conj_symm]

private lemma inner_delAdjKahler_left [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (v : KahlerBundleForm h hσ (p + 1) q) (u : KahlerBundleForm h hσ p q) :
    inner ℂ (delAdjKahler h hσ p q v) u = inner ℂ v (delKahler h hσ p q u) := by
  rw [← inner_conj_symm, ← delKahler_adjoint, inner_conj_symm]

/-- **Expanded `L²` Bochner–Kodaira–Nakano energy identity** on `(p + 1, q + 1)`-forms over a
compact Hausdorff Kähler manifold:
`‖∂̄_L^* u‖² + ‖∂̄_L u‖² = ‖(D'_L)^* u‖² + ‖D'_L u‖² + Re ⟪[i Θ(L, h), Λ_σ] u, u⟫`. -/
theorem bochner_nakano_L2_energy [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ (p + 1) (q + 1)) :
    ‖delBarAdjKahler h hσ (p + 1) q u‖ ^ 2 + ‖delBarKahler h hσ (p + 1) (q + 1) u‖ ^ 2 =
      ‖delAdjKahler h hσ p (q + 1) u‖ ^ 2 + ‖delKahler h hσ (p + 1) (q + 1) u‖ ^ 2 +
        (inner ℂ (curvatureCommutatorKahler h hσ (p + 1) (q + 1) u) u).re := by
  have h1 := congrArg Complex.re (inner_dolbeaultLaplacian_self_eq h hσ (p + 1) (q + 1) u)
  rw [dolbeaultLaplacian_succ_apply, delLaplacian_succ_apply, inner_add_left, inner_add_left,
    inner_delBarAdjKahler_left, delBarKahler_adjoint, inner_delAdjKahler_left, delKahler_adjoint,
    Complex.add_re, Complex.add_re, Complex.add_re, inner_self_re_eq_norm_sq,
    inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq] at h1
  exact h1

private lemma delBundleAdj_delBundle_top_eq_zero {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) N} (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) :
    delBundleAdj L hσ (d' + 1) (q + 1)
      (BundleDolbeaultForm.delBundle h ⊤ (d' + 1) (q + 1) α) = 0 :=
  (congrArg (delBundleAdj L hσ (d' + 1) (q + 1))
    (bundleDolbeaultForm_eq_zero_of_lt _ (Or.inl (Nat.lt_succ_self (d' + 1))))).trans
    ((delBundleAdj L hσ (d' + 1) (q + 1)).map_zero)

private lemma delLaplacian_top_succ {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    [CompactSpace N] {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) N}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N}
    (hσ : σ.IsKahler (Fin (d' + 1) → ℂ)) (q : ℕ)
    (u : KahlerBundleForm h hσ (d' + 1) (q + 1)) :
    delLaplacian h hσ (d' + 1) (q + 1) u =
      delKahler h hσ d' (q + 1) (delAdjKahler h hσ d' (q + 1) u) :=
  KahlerBundleForm.ext <| BundleDolbeaultForm.ext fun i x v ↦
    add_zero_bn (congrArg (evalBDF i x v) (delBundleAdj_delBundle_top_eq_zero h hσ q u.toForm))

/-- **Top-holomorphic-degree `L²` Bochner–Kodaira–Nakano identity** on `(d' + 1, q + 1)`-forms over
a compact Hausdorff Kähler `(d' + 1)`-manifold:
`⟪Δ''_h u, u⟫ = ⟪(D'_L)^* u, (D'_L)^* u⟫ + ⟪i Θ(L, h) ∧ Λ_σ u, u⟫_{L²}`. -/
theorem bochner_nakano_L2_top_succ {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    [CompactSpace N] [T2Space N] {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) N}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N}
    (hσ : σ.IsKahler (Fin (d' + 1) → ℂ)) (q : ℕ)
    (u : KahlerBundleForm h hσ (d' + 1) (q + 1)) :
    inner ℂ (dolbeaultLaplacian h hσ (d' + 1) (q + 1) u) u =
      inner ℂ (delAdjKahler h hσ d' (q + 1) u) (delAdjKahler h hσ d' (q + 1) u) +
        bundleL2Inner h hσ
          (Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q
            (lefschetzLambdaBundle hσ d' q u.toForm))
          u.toForm := by
  have h1 := inner_dolbeaultLaplacian_self_eq h hσ (d' + 1) (q + 1) u
  have h2 : inner ℂ (delLaplacian h hσ (d' + 1) (q + 1) u) u =
      inner ℂ (delAdjKahler h hσ d' (q + 1) u) (delAdjKahler h hσ d' (q + 1) u) :=
    (congrArg (fun v ↦ inner ℂ v u) (delLaplacian_top_succ h hσ q u)).trans
      (delKahler_adjoint h hσ d' (q + 1) (delAdjKahler h hσ d' (q + 1) u) u)
  have h3 : inner ℂ (curvatureCommutatorKahler h hσ (d' + 1) (q + 1) u) u =
      bundleL2Inner h hσ
        (Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q
          (lefschetzLambdaBundle hσ d' q u.toForm)) u.toForm :=
    congrArg (fun α ↦ bundleL2Inner h hσ α u.toForm)
      (curvatureCommutatorBundle_top_succ h hσ q u.toForm)
  exact h1.trans (congrArg₂ (· + ·) h2 h3)

/-- **Top-holomorphic-degree `L²` BKN energy identity** on `(d' + 1, q + 1)`-forms:
`‖∂̄_L^* u‖² + ‖∂̄_L u‖² = ‖(D'_L)^* u‖² + Re ⟪i Θ(L, h) ∧ Λ_σ u, u⟫_{L²}`. -/
theorem bochner_nakano_L2_top_succ_energy {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    [CompactSpace N] [T2Space N] {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) N}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N}
    (hσ : σ.IsKahler (Fin (d' + 1) → ℂ)) (q : ℕ)
    (u : KahlerBundleForm h hσ (d' + 1) (q + 1)) :
    ‖delBarAdjKahler h hσ (d' + 1) q u‖ ^ 2 + ‖delBarKahler h hσ (d' + 1) (q + 1) u‖ ^ 2 =
      ‖delAdjKahler h hσ d' (q + 1) u‖ ^ 2 +
        (bundleL2Inner h hσ
          (Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q
            (lefschetzLambdaBundle hσ d' q u.toForm))
          u.toForm).re := by
  have h1 := bochner_nakano_L2_energy h hσ d' q u
  have hdel0 : delKahler h hσ (d' + 1) (q + 1) u = 0 :=
    KahlerBundleForm.ext (bundleDolbeaultForm_eq_zero_of_lt _ (Or.inl (Nat.lt_succ_self (d' + 1))))
  rw [hdel0, norm_zero, zero_pow two_ne_zero, add_zero, KahlerBundleForm.inner_def,
    toForm_curvatureCommutatorKahler, curvatureCommutatorBundle_top_succ h hσ q u.toForm] at h1
  exact h1

private lemma real_zero_eq_sq_add {c d : ℝ} (h : 0 = c ^ 2 + d) (hd : 0 ≤ d) :
    c = 0 ∧ d = 0 := by
  have hc2 : c ^ 2 = 0 := by have := sq_nonneg c; linarith
  exact ⟨sq_eq_zero_iff.mp hc2, by linarith⟩

/-- **Harmonicity consequence of BKN in top holomorphic degree**: if `u` is a `∂̄_L`-harmonic
`(d' + 1, q + 1)`-form and the curvature integral `Re ⟪i Θ(L, h) ∧ Λ_σ u, u⟫_{L²}` is nonnegative,
then `(D'_L)^* u = 0`, `Δ'_h u = 0`, and `Re ⟪i Θ(L, h) ∧ Λ_σ u, u⟫_{L²} = 0`. -/
theorem bochner_nakano_harmonic_top_succ {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    [CompactSpace N] [T2Space N] {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) N}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N}
    (hσ : σ.IsKahler (Fin (d' + 1) → ℂ)) (q : ℕ)
    (u : KahlerBundleForm h hσ (d' + 1) (q + 1))
    (hharm : dolbeaultLaplacian h hσ (d' + 1) (q + 1) u = 0)
    (hpos : 0 ≤ (bundleL2Inner h hσ
      (Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q
        (lefschetzLambdaBundle hσ d' q u.toForm)) u.toForm).re) :
    delAdjKahler h hσ d' (q + 1) u = 0 ∧
      delLaplacian h hσ (d' + 1) (q + 1) u = 0 ∧
      (bundleL2Inner h hσ
        (Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q
          (lefschetzLambdaBundle hσ d' q u.toForm)) u.toForm).re = 0 := by
  have h0 : (inner ℂ (dolbeaultLaplacian h hσ (d' + 1) (q + 1) u) u).re = 0 :=
    (congrArg (fun v ↦ (inner ℂ v u).re) hharm).trans (by rw [inner_zero_left, Complex.zero_re])
  have h1 : (inner ℂ (dolbeaultLaplacian h hσ (d' + 1) (q + 1) u) u).re =
      ‖delAdjKahler h hσ d' (q + 1) u‖ ^ 2 +
        (bundleL2Inner h hσ
          (Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q
            (lefschetzLambdaBundle hσ d' q u.toForm)) u.toForm).re :=
    (congrArg Complex.re (bochner_nakano_L2_top_succ h hσ q u)).trans <|
      (Complex.add_re _ _).trans (congrArg (· + _) (inner_self_re_eq_norm_sq _))
  obtain ⟨hn0, hcurv0⟩ := real_zero_eq_sq_add (h0.symm.trans h1) hpos
  have hadj : delAdjKahler h hσ d' (q + 1) u = 0 := norm_eq_zero.mp hn0
  have hlap : delLaplacian h hσ (d' + 1) (q + 1) u = 0 :=
    (delLaplacian_top_succ h hσ q u).trans <|
      (congrArg (delKahler h hσ d' (q + 1)) hadj).trans (delKahler h hσ d' (q + 1)).map_zero
  exact ⟨hadj, hlap, hcurv0⟩

/-- **Global `L²` BKN identity on `(0, q + 1)`-forms for the trivial line bundle**:
`‖∂̄^* u‖² + ‖∂̄ u‖² = ‖∂ u‖²`. -/
theorem bochner_nakano_L2_trivial_zero_left [CompactSpace M] [T2Space M] [NeZero d] (q : ℕ)
    (u : KahlerBundleForm (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 (q + 1)) :
    ‖delBarAdjKahler (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 q u‖ ^ 2 +
        ‖delBarKahler (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 (q + 1) u‖ ^ 2 =
      ‖delKahler (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 (q + 1) u‖ ^ 2 := by
  have h1 := congrArg (fun v ↦ (inner ℂ v u).re)
    (dolbeaultLaplacian_trivial_eq_delLaplacian hσ 0 (q + 1) u)
  rw [dolbeaultLaplacian_succ_apply, delLaplacian_zero_apply, inner_add_left,
    inner_delBarAdjKahler_left, delBarKahler_adjoint, inner_delAdjKahler_left, Complex.add_re,
    inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq] at h1
  exact h1

/-- On a compact Hausdorff Kähler manifold, a `(0, q)`-form on the trivial bundle is `∂̄`-harmonic
iff it is `∂`-closed. -/
theorem dolbeaultLaplacian_trivial_zero_left_eq_zero_iff [CompactSpace M] [T2Space M] [NeZero d]
    (q : ℕ) (u : KahlerBundleForm (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 q) :
    dolbeaultLaplacian (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 q u = 0 ↔
      delKahler (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 q u = 0 := by
  rw [dolbeaultLaplacian_trivial_eq_delLaplacian hσ 0 q u,
    delLaplacian_zero_eq_zero_iff (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ q u]

/-- Complex conjugation sends any `∂̄`-harmonic `(0, q)`-form on a compact Hausdorff Kähler
manifold to a holomorphic (`∂̄`-closed) `(q, 0)`-form. -/
theorem delBarBundle_conjTrivial_eq_zero_of_harmonic_zero_left [CompactSpace M] [T2Space M]
    [NeZero d] (q : ℕ)
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ 0 q)
    (hharm : dolbeaultLaplacianBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 q α = 0) :
    BundleDolbeaultForm.delBarBundle (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ q 0
      (conjTrivialBundleForm α) = 0 := by
  have hu : dolbeaultLaplacian (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ 0 q
      (KahlerBundleForm.ofForm α) = 0 :=
    KahlerBundleForm.ext (by
      rw [toForm_dolbeaultLaplacian, KahlerBundleForm.toForm_ofForm, hharm]; rfl)
  have hdel : BundleDolbeaultForm.delBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) ⊤ 0 q α =
      0 := congrArg KahlerBundleForm.toForm
    ((dolbeaultLaplacian_trivial_zero_left_eq_zero_iff hσ q (KahlerBundleForm.ofForm α)).mp hu)
  rw [← conjTrivialBundleForm_del, hdel, conjTrivialBundleForm_zero]

end GlobalL2BochnerNakano

end AlgebraicGeometry.Kollar
