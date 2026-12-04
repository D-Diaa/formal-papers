module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleInner

import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff

/-!
# Formal `L²` Adjoints `∂̄_L^*` and `(D'_L)^*` on Twisted `(p, q)`-Forms

Constructs the formal `L²` adjoints `∂̄_L^*` (`delBarBundleAdj`) and `(D'_L)^*` (`delBundleAdj`)
of the twisted Dolbeault differential `∂̄_L` and the Chern `(1, 0)`-differential `D'_L` on smooth
`L`-valued `(p, q)`-forms over a Kähler manifold `(M, σ)` with Hermitian holomorphic line bundle
`(L, h)`. Proves naturality of `(D'_L)^*` under arbitrary holomorphic line bundle morphisms
(`delBundleAdj_mapHom`) and proves global `L²` formal adjointness (`delBarBundle_adjoint`,
`delBundle_adjoint`) on compact Hausdorff Kähler manifolds via boundaryless Stokes' theorem.

## Main declarations

* `AlgebraicGeometry.Kollar.delBarBundleAdj`: formal `L²` adjoint `∂̄_L^*`, with local formula
  `delBarBundleAdj_localForm_coe`.
* `AlgebraicGeometry.Kollar.delBundleAdj`: formal `L²` adjoint `(D'_L)^*`, with local formula
  `delBundleAdj_localForm_coe` and morphism naturality `delBundleAdj_mapHom`.
* `AlgebraicGeometry.Kollar.delBarBundle_adjoint`, `AlgebraicGeometry.Kollar.delBundle_adjoint`:
  global `L²` formal adjointness `⟪∂̄_L α, β⟫_{L²} = ⟪α, ∂̄_L^* β⟫_{L²}` and
  `⟪D'_L α, β⟫_{L²} = ⟪α, (D'_L)^* β⟫_{L²}`.
-/

public section

noncomputable section

open Bundle TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexStar (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

local instance (priority := high) instIsManifoldRealInfOfComplexStar {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N := IsManifold.restrictScalars ℝ ‹_›

local instance (priority := high) instIsManifoldRealTwoOfComplexStar {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 2 N := IsManifold.of_le (n := ∞) (by simp)

local instance (priority := high) instIsManifoldRealOneOfComplexStar {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 1 N := IsManifold.of_le (n := ∞) (by simp)

/-! ### Internal form and Stokes helpers -/

section StokesHelpers

private lemma integral_real_eq_of_mextDeriv_eq {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    [CompactSpace N] [T2Space N]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (f g : N → ℝ) (hf : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ) ∞ g)
    (η : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N ℝ (2 * d' + 1))
    (hd : ∀ (x : N) (v : Fin (2 * (d' + 1)) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) x),
      (mextDerivₗ 𝓘(ℝ, Fin (d' + 1) → ℂ) (2 * d' + 1) η).1 x v =
        (f x - g x) * (kahlerVolumeForm hσ).1 x v) :
    integralTopForm (kahlerOrientation (d := d' + 1) (M := N))
        (fun x ↦ f x • (kahlerVolumeForm hσ).1 x) =
      integralTopForm (kahlerOrientation (d := d' + 1) (M := N))
        (fun x ↦ g x • (kahlerVolumeForm hσ).1 x) := by
  have hstokes := integralTopForm_mextDeriv_eq_zero (kahlerOrientation (d := d' + 1) (M := N))
    (η.isSmoothForm.of_le (by simp)) (isClosed_tsupport _).isCompact
  have hdiff : TauCeti.mextDeriv η.1 = (fun x ↦ f x • (kahlerVolumeForm hσ).1 x) +
      ((-1 : ℝ) • fun x ↦ g x • (kahlerVolumeForm hσ).1 x) := by
    funext x; ext v
    have h1 := hd x v; rw [mextDerivₗ_apply] at h1
    rw [h1, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply]
    simp only [smul_eq_mul]; ring
  rw [hdiff, integralTopForm_add_of_compactSpace _
      (((kahlerVolumeForm hσ).isSmoothForm.fun_smul hf).of_le bot_le)
      ((((kahlerVolumeForm hσ).isSmoothForm.fun_smul hg).smul (-1)).of_le bot_le),
    integralTopForm_smul] at hstokes
  linarith

private lemma bundleL2Inner_eq_of_mextDeriv_eq {d' : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    [CompactSpace N] [T2Space N] {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) N}
    (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N}
    (hσ : σ.IsKahler (Fin (d' + 1) → ℂ)) {p₁ q₁ p₂ q₂ : ℕ}
    (α₁ β₁ : BundleDolbeaultForm L ⊤ p₁ q₁) (α₂ β₂ : BundleDolbeaultForm L ⊤ p₂ q₂)
    (η : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N ℂ (2 * d' + 1))
    (hd : ∀ (x : N) (v : Fin (2 * (d' + 1)) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) x),
      (mextDerivₗ 𝓘(ℝ, Fin (d' + 1) → ℂ) (2 * d' + 1) η).1 x v =
        (bundlePointwiseInner h hσ α₁ β₁ x - bundlePointwiseInner h hσ α₂ β₂ x) *
          ((kahlerVolumeForm hσ).1 x v : ℂ)) :
    bundleL2Inner h hσ α₁ β₁ = bundleL2Inner h hσ α₂ β₂ := by
  apply Complex.ext
  · rw [bundleL2Inner_re, bundleL2Inner_re]
    exact integral_real_eq_of_mextDeriv_eq hσ _ _
      (contMDiff_re_bundlePointwiseInner h hσ α₁ β₁)
      (contMDiff_re_bundlePointwiseInner h hσ α₂ β₂)
      (SmoothForm.mapCoeff Complex.reCLM η) fun x v ↦ by
        rw [SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
          Complex.reCLM_apply, hd x v, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re]; ring
  · rw [bundleL2Inner_im, bundleL2Inner_im]
    exact integral_real_eq_of_mextDeriv_eq hσ _ _
      (contMDiff_im_bundlePointwiseInner h hσ α₁ β₁)
      (contMDiff_im_bundlePointwiseInner h hσ α₂ β₂)
      (SmoothForm.mapCoeff Complex.imCLM η) fun x v ↦ by
        rw [SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
          Complex.imCLM_apply, hd x v, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im]; ring

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_eq_of_add_eq_two_mul {a b d : ℕ} (h : a + b = 2 * d) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have hmul : (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = 1 := by
    rw [← pow_add, h, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ a = (-1 : ℂ) ^ a * ((-1 : ℂ) ^ b * (-1 : ℂ) ^ b) := by
        rw [neg_one_pow_sq, mul_one]
    _ = ((-1 : ℂ) ^ a * (-1 : ℂ) ^ b) * (-1 : ℂ) ^ b := by ring
    _ = (-1 : ℂ) ^ b := by rw [hmul, one_mul]

end StokesHelpers

section WeightHelpers

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)

private lemma weight_cocycle_eq {i j : L.ι} {x : M} (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) :
    (h.weight j ⟨x, hj⟩ : ℂ) =
      L.cocycle i j x * conj (L.cocycle i j x) * (h.weight i ⟨x, hi⟩ : ℂ) := by
  rw [h.compat i j x hi hj, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]

private def weightFun (i : L.ι) : (⊤ ⊓ L.cover i : Opens M) → ℂ :=
  fun y ↦ (h.weight i (Opens.inclusion inf_le_right y) : ℂ)

private lemma smooth_weightFun (i : L.ι) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (weightFun h i) :=
  Complex.ofRealCLM.contMDiff.comp ((h.smooth_weight i).comp (contMDiff_inclusion inf_le_right))

private def invWeightFun (i : L.ι) : (⊤ ⊓ L.cover i : Opens M) → ℂ :=
  fun y ↦ (((h.weight i (Opens.inclusion inf_le_right y))⁻¹ : ℝ) : ℂ)

private lemma smooth_invWeightFun (i : L.ι) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (invWeightFun h i) :=
  Complex.ofRealCLM.contMDiff.comp
    (((h.smooth_weight i).comp (contMDiff_inclusion inf_le_right)).inv₀
      fun _ ↦ (h.weight_pos i _).ne')

private lemma contMDiff_mulC {U : Opens M} {g₁ g₂ : U → ℂ}
    (hg₁ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₁) (hg₂ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₂) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun x ↦ g₁ x * g₂ x) :=
  ContMDiff.clm_apply (mulℂ.contDiff.contMDiff.comp hg₁) hg₂

end WeightHelpers

section FormAlgebraHelpers

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private lemma smoothForm_ext {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] {k : ℕ} {φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k}
    (h : ∀ (x : N) (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x), φ.1 x v = ψ.1 x v) : φ = ψ :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext (h x)

private lemma typeForm_ext {U : Opens M} {p q : ℕ}
    {φ ψ : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) p q}
    (h : ∀ (x : U) (v : Fin (p + q) → Fin d → ℂ), φ.1.1 x v = ψ.1.1 x v) : φ = ψ :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext (h x)

private lemma isOfType_congr_pq {U : Opens M} {k p₁ q₁ p₂ q₂ : ℕ}
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k}
    (h : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p₁ q₁) (hp : p₁ = p₂) (hq : q₁ = q₂) :
    φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p₂ q₂ := by subst hp; subst hq; exact h

private lemma wedgeC_cast_left {U : Opens M} {k₁ k₂ l m : ℕ} (hk : k₁ = k₂)
    (h1 : k₁ + l = m) (h2 : k₂ + l = m)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ l)
    (y : U) (v : Fin m → TangentSpace 𝓘(ℝ, Fin d → ℂ) y) :
    (SmoothForm.wedgeWith mulℂ
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk φ) ψ).1 y
      (v ∘ Fin.cast h2) = (SmoothForm.wedgeWith mulℂ φ ψ).1 y (v ∘ Fin.cast h1) := by
  subst hk; rfl

private lemma complexHodgeStar_smulSmoothForm {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ}
    (hkl : k + l = 2 * d) (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    complexHodgeStar (isKahler_restrict U hσ) hkl (smulSmoothForm g hg φ) =
      smulSmoothForm g hg (complexHodgeStar (isKahler_restrict U hσ) hkl φ) :=
  smoothForm_ext fun x v ↦ by
    rw [smulSmoothForm_apply]
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin l]→L[ℝ] ℂ ↦ A v)
      (complexHodgeStar_smulSmooth (isKahler_restrict U hσ) hkl g hg φ x)

private lemma smulSmoothForm_isOfType {U : Opens M} {k p q : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p q) :
    (smulSmoothForm g hg φ).IsOfType (ofComplexManifold (Fin d → ℂ) U) p q := by
  let g0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, Fin d → ℂ) g,
      (isSmoothForm_ofFunction_iff.mpr hg).mem_smoothBundleForms⟩
  have heq : smulSmoothForm g hg φ = SmoothForm.wedgeWith mulℂ φ g0 :=
    smoothForm_ext fun x v ↦ by
      rw [smulSmoothForm_apply, SmoothForm.wedgeWith_apply_zero_right]
      change g x * φ.1 x v = φ.1 x v * RoughForm.ofFunction 𝓘(ℝ, Fin d → ℂ) g x 0
      rw [RoughForm.ofFunction_apply, mul_comm]
  rw [heq]
  simpa only [Nat.add_zero] using
    hφ.wedgeWith mulℂ_smul_left mulℂ_smul_right (SmoothForm.isOfType_zero_zero g0 _)

private lemma smulSmoothForm_add {U : Opens M} {k : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    smulSmoothForm g hg (φ + ψ) = smulSmoothForm g hg φ + smulSmoothForm g hg ψ :=
  smoothForm_ext fun x v ↦ by
    change (smulSmoothForm g hg (φ + ψ)).1 x v =
      (smulSmoothForm g hg φ).1 x v + (smulSmoothForm g hg ψ).1 x v
    rw [smulSmoothForm_apply, smulSmoothForm_apply, smulSmoothForm_apply]; exact mul_add _ _ _

private lemma smulSmoothForm_smul {U : Opens M} {k : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (c : ℂ) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    smulSmoothForm g hg (c • φ) = c • smulSmoothForm g hg φ :=
  smoothForm_ext fun x v ↦ by
    change (smulSmoothForm g hg (c • φ)).1 x v = c * (smulSmoothForm g hg φ).1 x v
    rw [smulSmoothForm_apply, smulSmoothForm_apply]; exact mul_left_comm _ _ _

private lemma smulSmoothForm_neg {U : Opens M} {k : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    smulSmoothForm g hg (-φ) = -smulSmoothForm g hg φ :=
  smoothForm_ext fun x v ↦ by
    change (smulSmoothForm g hg (-φ)).1 x v = -((smulSmoothForm g hg φ).1 x v)
    rw [smulSmoothForm_apply, smulSmoothForm_apply]; exact mul_neg _ _

private lemma smulSmoothForm_mul {U : Opens M} {k : ℕ} (g₁ g₂ : U → ℂ)
    (hg₁ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₁)
    (hg₂ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₂) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    smulSmoothForm g₁ hg₁ (smulSmoothForm g₂ hg₂ φ) =
      smulSmoothForm (fun x ↦ g₁ x * g₂ x) (contMDiff_mulC hg₁ hg₂) φ :=
  smoothForm_ext fun x v ↦ by
    rw [smulSmoothForm_apply, smulSmoothForm_apply, smulSmoothForm_apply, mul_assoc]

private lemma smulSmoothForm_congr_fun {U : Opens M} {k : ℕ} {g₁ g₂ : U → ℂ}
    (hg₁ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₁)
    (hg₂ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₂) (h : ∀ x, g₁ x = g₂ x)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    smulSmoothForm g₁ hg₁ φ = smulSmoothForm g₂ hg₂ φ :=
  smoothForm_ext fun x v ↦ by rw [smulSmoothForm_apply, smulSmoothForm_apply, h x]

private lemma conjForm_cast {U : Opens M} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁) :
    conjForm (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk (conjForm φ) := by
  subst hk; rfl

private lemma mpullback_smulSmoothForm {U V : Opens M} (h : U ≤ V) {k : ℕ} (g : V → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ k) :
    SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) (smulSmoothForm g hg φ) =
      smulSmoothForm (g ∘ Opens.inclusion h) (hg.comp (contMDiff_inclusion h))
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ) :=
  smoothForm_ext fun x v ↦ by
    rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply, smulSmoothForm_apply,
      SmoothForm.coe_mpullback, mpullback_inclusion_apply, Function.comp_apply]
    let vV : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion h x) := v
    change (smulSmoothForm g hg φ).1 (Opens.inclusion h x) vV =
      g (Opens.inclusion h x) * φ.1 (Opens.inclusion h x) vV
    rw [smulSmoothForm_apply]

private lemma isPseudoholomorphic_inclusion {U V : Opens M} (h : U ≤ V) :
    IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) U) (ofComplexManifold (Fin d → ℂ) V)
      (Opens.inclusion h) :=
  isPseudoholomorphic_ofComplexManifold_iff.mpr
    ((contMDiff_inclusion (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) h).mdifferentiable (by simp))

private lemma delBar_smulSmoothForm_holomorphic {U : Opens M} {r s : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞ g) (hgR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (r + s)}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) r s) :
    (ofComplexManifold (Fin d → ℂ) U).delBar (smulSmoothForm g hgR φ) =
      smulSmoothForm g hgR ((ofComplexManifold (Fin d → ℂ) U).delBar φ) :=
  smoothForm_ext fun y v ↦ by
    let φT : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) r s :=
      ⟨φ, ((ofComplexManifold (Fin d → ℂ) U).mem_typeForms r s φ).mpr hφ⟩
    have hsm : (smulSmoothTypeForm g hgR φT).1 = smulSmoothForm g hgR φ :=
      smoothForm_ext fun z w ↦ by
        let w' : Fin (r + s) → Fin d → ℂ := w
        change (smulSmoothTypeForm g hgR φT).1.1 z w' = (smulSmoothForm g hgR φ).1 z w
        rw [smulSmoothTypeForm_apply, smulSmoothForm_apply]
    have h := delBar_smulSmoothTypeForm_holomorphic g hg φT y v
    rw [coe_delBarType, coe_delBarType, hsm] at h
    rw [smulSmoothForm_apply]; exact h

private lemma del_smulSmoothForm_antiholomorphic {U : Opens M} {r s : ℕ} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞ g)
    (hcg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ conj (g y)))
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (r + s)}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) r s) :
    (ofComplexManifold (Fin d → ℂ) U).del (smulSmoothForm (fun y ↦ conj (g y)) hcg φ) =
      smulSmoothForm (fun y ↦ conj (g y)) hcg ((ofComplexManifold (Fin d → ℂ) U).del φ) := by
  have hgR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  let ψ := LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (Nat.add_comm r s)
    (conjForm φ)
  have hψ : ψ.IsOfType (ofComplexManifold (Fin d → ℂ) U) s r :=
    (conjForm_isOfType hφ).cast (Nat.add_comm r s)
  have hdb := delBar_smulSmoothForm_holomorphic g hg hgR hψ
  have hconj_eq : conjForm (smulSmoothForm (fun y ↦ conj (g y)) hcg φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (Nat.add_comm s r)
        (smulSmoothForm g hgR ψ) := smoothForm_ext fun y v ↦ by
    rw [conjForm_apply, smulSmoothForm_apply, SmoothForm.cast_apply, smulSmoothForm_apply,
      SmoothForm.cast_apply, conjForm_apply, map_mul, Complex.conj_conj]; congr 2
  have h1 := congrArg conjForm (show (ofComplexManifold (Fin d → ℂ) U).delBar
      (conjForm (smulSmoothForm (fun y ↦ conj (g y)) hcg φ)) =
      conjForm (smulSmoothForm (fun y ↦ conj (g y)) hcg
        ((ofComplexManifold (Fin d → ℂ) U).del φ)) by
    rw [hconj_eq, delBar_cast, hdb]
    refine smoothForm_ext fun y v ↦ ?_
    rw [SmoothForm.cast_apply, smulSmoothForm_apply, conjForm_apply, smulSmoothForm_apply,
      map_mul, Complex.conj_conj, delBar_cast, SmoothForm.cast_apply, ← conjForm_del,
      conjForm_apply]; congr 2)
  rw [← conjForm_del, conjForm_conjForm, conjForm_conjForm] at h1
  exact h1

private lemma wedgeC_compat_eval {U V : Opens M} {k l : ℕ}
    (φ₁ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) (ψ₁ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ l)
    (φ₂ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ k) (ψ₂ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ l)
    (x : U) (y : V) (c₁ c₂ : ℂ) (v : Fin (k + l) → Fin d → ℂ)
    (hφ : ∀ w : Fin k → Fin d → ℂ, φ₁.1 x w = c₁ * φ₂.1 y w)
    (hψ : ∀ w : Fin l → Fin d → ℂ, ψ₁.1 x w = c₂ * ψ₂.1 y w) :
    (SmoothForm.wedgeWith mulℂ φ₁ ψ₁).1 x v =
      (c₁ * c₂) * (SmoothForm.wedgeWith mulℂ φ₂ ψ₂).1 y v := by
  let vU : Fin (k + l) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
  let vV : Fin (k + l) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := v
  change (SmoothForm.wedgeWith mulℂ φ₁ ψ₁).1 x vU =
    (c₁ * c₂) * (SmoothForm.wedgeWith mulℂ φ₂ ψ₂).1 y vV
  rw [SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
  have h1 : ∀ (u : ℤˣ) (z : ℂ), u • z = (u : ℂ) * z := fun u z ↦ by
    rw [Units.smul_def, zsmul_eq_mul]
  simp only [mulℂ_apply, Complex.real_smul, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hφ (fun a ↦ v (σ (Fin.castAdd l a))), hψ (fun b ↦ v (σ (Fin.natAdd k b)))]; ring

private lemma del_cast_wedgeC {U : Opens M} {k l m p₁ q₁ p₂ q₂ : ℕ} (hm : k + l = m)
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k} {ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ l}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p₁ q₁)
    (hψ : ψ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p₂ q₂) :
    (ofComplexManifold (Fin d → ℂ) U).del
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hm
          (SmoothForm.wedgeWith mulℂ φ ψ)) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (by omega)
        (SmoothForm.wedgeWith mulℂ ((ofComplexManifold (Fin d → ℂ) U).del φ) ψ) +
      (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (by omega)
        (SmoothForm.wedgeWith mulℂ φ ((ofComplexManifold (Fin d → ℂ) U).del ψ)) := by
  rw [del_cast, del_wedgeC_of_isOfType hφ hψ, LinearEquiv.map_add, LinearEquiv.map_smul]
  refine congrArg₂ (· + ·) (smoothForm_ext fun z u ↦ ?_) (congrArg _ (smoothForm_ext fun z u ↦ ?_))
  · rw [SmoothForm.cast_apply, SmoothForm.cast_apply, SmoothForm.cast_apply]; congr 1
  · rw [SmoothForm.cast_apply, SmoothForm.cast_apply, SmoothForm.cast_apply]; congr 1

private lemma delBar_cast_wedgeC {U : Opens M} {k l m p₁ q₁ p₂ q₂ : ℕ} (hm : k + l = m)
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k} {ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ l}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p₁ q₁)
    (hψ : ψ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p₂ q₂) :
    (ofComplexManifold (Fin d → ℂ) U).delBar
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hm
          (SmoothForm.wedgeWith mulℂ φ ψ)) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (by omega)
        (SmoothForm.wedgeWith mulℂ ((ofComplexManifold (Fin d → ℂ) U).delBar φ) ψ) +
      (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (by omega)
        (SmoothForm.wedgeWith mulℂ φ ((ofComplexManifold (Fin d → ℂ) U).delBar ψ)) := by
  rw [delBar_cast, delBar_wedgeC_of_isOfType hφ hψ, LinearEquiv.map_add, LinearEquiv.map_smul]
  refine congrArg₂ (· + ·) (smoothForm_ext fun z u ↦ ?_) (congrArg _ (smoothForm_ext fun z u ↦ ?_))
  · rw [SmoothForm.cast_apply, SmoothForm.cast_apply, SmoothForm.cast_apply]; congr 1
  · rw [SmoothForm.cast_apply, SmoothForm.cast_apply, SmoothForm.cast_apply]; congr 1

private lemma bundleForm_complexHodgeStar_compat {L : HolomorphicLineBundle (Fin d → ℂ) M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q l : ℕ}
    (hkl : (p + q) + l = 2 * d) (β : BundleDolbeaultForm L ⊤ p q) {i j : L.ι} {x : M}
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) (w : Fin l → Fin d → ℂ) :
    (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl (β.localForm i).1).1
        ⟨x, Set.mem_univ x, hi⟩ w =
      L.cocycle i j x *
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover j) hσ) hkl (β.localForm j).1).1
          ⟨x, Set.mem_univ x, hj⟩ w := by
  let O : Opens M := ⊤ ⊓ (L.cover i ⊓ L.cover j)
  have hOi : O ≤ ⊤ ⊓ L.cover i := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hOj : O ≤ ⊤ ⊓ L.cover j := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  let g : O → ℂ := fun y ↦ L.cocycle i j (Opens.inclusion inf_le_right y).1
  have hg : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞ g :=
    (L.holomorphic_cocycle i j).comp (contMDiff_inclusion inf_le_right)
  have hgR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  have hβO : SmoothForm.mpullback (Opens.inclusion hOi) (contMDiff_inclusion hOi)
      (β.localForm i).1 = smulSmoothForm g hgR
        (SmoothForm.mpullback (Opens.inclusion hOj) (contMDiff_inclusion hOj)
          (β.localForm j).1) :=
    smoothForm_ext fun y u ↦ by
      rw [smulSmoothForm_apply]
      let u' : Fin (p + q) → Fin d → ℂ := u
      change (restrictTypeForm hOi (β.localForm i)).1.1 y u' =
        L.cocycle i j y.1 * (restrictTypeForm hOj (β.localForm j)).1.1 y u'
      rw [restrictTypeForm_apply, restrictTypeForm_apply]
      exact β.compat i j y.1 y.2.1 y.2.2.1 y.2.2.2 u'
  let yO : O := ⟨x, Set.mem_univ x, hi, hj⟩
  let wO : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) yO := w
  have hr1 := congrArg (fun θ : SmoothForm _ O ℂ l ↦ θ.1 yO wO)
    (complexHodgeStar_restrict hOi hσ hkl (β.localForm i).1)
  have hr2 := congrArg (fun θ : SmoothForm _ O ℂ l ↦ θ.1 yO wO)
    (complexHodgeStar_restrict hOj hσ hkl (β.localForm j).1)
  rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at hr1 hr2
  have hstar_eq : (complexHodgeStar (isKahler_restrict O hσ) hkl
      (SmoothForm.mpullback (Opens.inclusion hOi) (contMDiff_inclusion hOi)
        (β.localForm i).1)).1 yO wO =
      g yO * (complexHodgeStar (isKahler_restrict O hσ) hkl
        (SmoothForm.mpullback (Opens.inclusion hOj) (contMDiff_inclusion hOj)
          (β.localForm j).1)).1 yO wO := by
    rw [hβO, complexHodgeStar_smulSmoothForm hσ, smulSmoothForm_apply]
  exact hr1.trans (hstar_eq.trans (congrArg (g yO * ·) hr2.symm))

end FormAlgebraHelpers

/-! ### 1. Formal adjoints `delBarBundleAdj` and `delBundleAdj` -/

section FormalAdjoints

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}

private def delBarAdjForm (U : Opens M) (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (hp : p ≤ d)
    (hq1 : q + 1 ≤ d) (w winv : U → ℂ) (hw : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ w)
    (hwinv : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ winv)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (p + (q + 1))) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (p + q) :=
  -complexHodgeStar (isKahler_restrict U hσ)
    (show (((d - (q + 1)) + (d - p)) + 1) + (p + q) = 2 * d by omega)
    (smulSmoothForm winv hwinv ((ofComplexManifold (Fin d → ℂ) U).del (smulSmoothForm w hw
      (complexHodgeStar (isKahler_restrict U hσ)
        (show (p + (q + 1)) + ((d - (q + 1)) + (d - p)) = 2 * d by omega) φ))))

private lemma delBarAdjForm_isOfType (U : Opens M) (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (hp : p ≤ d) (hq1 : q + 1 ≤ d) (w winv : U → ℂ) (hw : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ w)
    (hwinv : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ winv)
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (p + (q + 1))}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p (q + 1)) :
    (delBarAdjForm U hσ hp hq1 w winv hw hwinv φ).IsOfType
      (ofComplexManifold (Fin d → ℂ) U) p q := by
  have h1 := (smulSmoothForm_isOfType w hw (complexHodgeStar_isOfType (isKahler_restrict U hσ)
    (show (p + (q + 1)) + ((d - (q + 1)) + (d - p)) = 2 * d by omega) hp hq1 hφ)).del
  rw [show d - (q + 1) + 1 = d - q by omega] at h1
  have h2 := complexHodgeStar_isOfType (isKahler_restrict U hσ)
    (show (((d - (q + 1)) + (d - p)) + 1) + (p + q) = 2 * d by omega)
    (Nat.sub_le d q) (Nat.sub_le d p) (smulSmoothForm_isOfType winv hwinv h1)
  rw [Nat.sub_sub_self hp, Nat.sub_sub_self (by omega : q ≤ d)] at h2
  exact ((ofComplexManifold (Fin d → ℂ) U).mem_typeForms p q _).mp
    (Submodule.neg_mem _ (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms p q _).mpr h2))

private lemma delBarAdjForm_compat {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (hp : p ≤ d)
    (hq1 : q + 1 ≤ d) (β : BundleDolbeaultForm L ⊤ p (q + 1)) (i j : L.ι) (x : M)
    (hxW : x ∈ (⊤ : Opens M)) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j)
    (v : Fin (p + q) → Fin d → ℂ) :
    (delBarAdjForm (⊤ ⊓ L.cover i) hσ hp hq1 (weightFun h i) (invWeightFun h i)
        (smooth_weightFun h i) (smooth_invWeightFun h i) (β.localForm i).1).1 ⟨x, hxW, hi⟩ v =
      L.cocycle i j x * (delBarAdjForm (⊤ ⊓ L.cover j) hσ hp hq1 (weightFun h j)
        (invWeightFun h j) (smooth_weightFun h j) (smooth_invWeightFun h j)
        (β.localForm j).1).1 ⟨x, hxW, hj⟩ v := by
  let O : Opens M := ⊤ ⊓ (L.cover i ⊓ L.cover j)
  have hOi : O ≤ ⊤ ⊓ L.cover i := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hOj : O ≤ ⊤ ⊓ L.cover j := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  let g : O → ℂ := fun y ↦ L.cocycle i j (Opens.inclusion inf_le_right y).1
  have hg : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞ g :=
    (L.holomorphic_cocycle i j).comp (contMDiff_inclusion inf_le_right)
  have hgne : ∀ y : O, g y ≠ 0 := fun y ↦ L.cocycle_ne_zero i j y.1 y.2.2.1 y.2.2.2
  have hgR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  have hginv : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞ (fun y : O ↦ (g y)⁻¹) := hg.inv₀ hgne
  have hcf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : O ↦ conj ((g y)⁻¹)) :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp
      (by simpa only [modelWithCornersSelf_restrictScalars] using hginv.restrictScalars ℝ)
  have hβ : SmoothForm.mpullback (Opens.inclusion hOi) (contMDiff_inclusion hOi) (β.localForm i).1 =
      smulSmoothForm g hgR (SmoothForm.mpullback (Opens.inclusion hOj) (contMDiff_inclusion hOj)
        (β.localForm j).1) := smoothForm_ext fun y w ↦ by
    rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply, smulSmoothForm_apply,
      SmoothForm.coe_mpullback, mpullback_inclusion_apply]
    exact β.compat i j y.1 y.2.1 y.2.2.1 y.2.2.2 w
  have hw1 : ∀ y : O, weightFun h i (Opens.inclusion hOi y) * g y =
      conj ((g y)⁻¹) * weightFun h j (Opens.inclusion hOj y) := fun y ↦ by
    have hcg : conj (L.cocycle i j y.1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (hgne y)
    change (h.weight i ⟨y.1, y.2.2.1⟩ : ℂ) * L.cocycle i j y.1 =
      conj ((L.cocycle i j y.1)⁻¹) * (h.weight j ⟨y.1, y.2.2.2⟩ : ℂ)
    rw [map_inv₀, weight_cocycle_eq h y.2.2.1 y.2.2.2]; field_simp [hcg]
  have hw2 : ∀ y : O, invWeightFun h i (Opens.inclusion hOi y) * conj ((g y)⁻¹) =
      g y * invWeightFun h j (Opens.inclusion hOj y) := fun y ↦ by
    have hhi : (h.weight i ⟨y.1, y.2.2.1⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (h.weight_pos i _).ne'
    have hhj : (h.weight j ⟨y.1, y.2.2.2⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (h.weight_pos j _).ne'
    have hgne' : L.cocycle i j y.1 ≠ 0 := hgne y
    have hcg : conj (L.cocycle i j y.1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hgne'
    change (((h.weight i ⟨y.1, y.2.2.1⟩)⁻¹ : ℝ) : ℂ) * conj ((L.cocycle i j y.1)⁻¹) =
      L.cocycle i j y.1 * (((h.weight j ⟨y.1, y.2.2.2⟩)⁻¹ : ℝ) : ℂ)
    rw [Complex.ofReal_inv, Complex.ofReal_inv, map_inv₀, weight_cocycle_eq h y.2.2.1 y.2.2.2]
    field_simp [hhi, hhj, hcg, hgne']
  let sβj := complexHodgeStar (isKahler_restrict O hσ)
    (show p + (q + 1) + ((d - (q + 1)) + (d - p)) = 2 * d by omega)
    (SmoothForm.mpullback (Opens.inclusion hOj) (contMDiff_inclusion hOj) (β.localForm j).1)
  have hstar_jT : (smulSmoothForm (weightFun h j ∘ Opens.inclusion hOj)
      ((smooth_weightFun h j).comp (contMDiff_inclusion hOj)) sβj).IsOfType
      (ofComplexManifold (Fin d → ℂ) O) (d - (q + 1)) (d - p) :=
    smulSmoothForm_isOfType _ _ (complexHodgeStar_isOfType (isKahler_restrict O hσ)
      (show p + (q + 1) + ((d - (q + 1)) + (d - p)) = 2 * d by omega) hp hq1
      (((ofComplexManifold (Fin d → ℂ) O).mem_typeForms p (q + 1) _).mp
        (restrictTypeForm hOj (β.localForm j)).2))
  have hres : SmoothForm.mpullback (Opens.inclusion hOi) (contMDiff_inclusion hOi)
        (delBarAdjForm (⊤ ⊓ L.cover i) hσ hp hq1 (weightFun h i) (invWeightFun h i)
          (smooth_weightFun h i) (smooth_invWeightFun h i) (β.localForm i).1) =
      smulSmoothForm g hgR (SmoothForm.mpullback (Opens.inclusion hOj) (contMDiff_inclusion hOj)
        (delBarAdjForm (⊤ ⊓ L.cover j) hσ hp hq1 (weightFun h j) (invWeightFun h j)
          (smooth_weightFun h j) (smooth_invWeightFun h j) (β.localForm j).1)) := by
    dsimp only [delBarAdjForm]
    rw [LinearMap.map_neg, LinearMap.map_neg, smulSmoothForm_neg]; congr 1
    rw [complexHodgeStar_restrict hOi hσ, complexHodgeStar_restrict hOj hσ,
      ← complexHodgeStar_smulSmoothForm hσ _ g hgR]
    refine congrArg (complexHodgeStar (isKahler_restrict O hσ)
      (show (((d - (q + 1)) + (d - p)) + 1) + (p + q) = 2 * d by omega)) ?_
    rw [mpullback_smulSmoothForm, mpullback_smulSmoothForm,
      (ofComplexManifold (Fin d → ℂ) O).mpullback_del (contMDiff_inclusion hOi)
        (isPseudoholomorphic_inclusion hOi),
      (ofComplexManifold (Fin d → ℂ) O).mpullback_del (contMDiff_inclusion hOj)
        (isPseudoholomorphic_inclusion hOj),
      mpullback_smulSmoothForm, mpullback_smulSmoothForm, complexHodgeStar_restrict hOi hσ,
      complexHodgeStar_restrict hOj hσ, hβ, complexHodgeStar_smulSmoothForm hσ, smulSmoothForm_mul]
    have hstep1 : smulSmoothForm (fun y ↦ (weightFun h i ∘ Opens.inclusion hOi) y * g y)
          (contMDiff_mulC ((smooth_weightFun h i).comp (contMDiff_inclusion hOi)) hgR) sβj =
        smulSmoothForm (fun y ↦ conj ((g y)⁻¹)) hcf
          (smulSmoothForm (weightFun h j ∘ Opens.inclusion hOj)
            ((smooth_weightFun h j).comp (contMDiff_inclusion hOj)) sβj) := by
      rw [smulSmoothForm_mul]; exact smulSmoothForm_congr_fun _ _ hw1 _
    rw [hstep1, del_smulSmoothForm_antiholomorphic (fun y ↦ (g y)⁻¹) hginv hcf hstar_jT,
      smulSmoothForm_mul, smulSmoothForm_mul]
    exact smulSmoothForm_congr_fun _ _ hw2 _
  let yO : O := ⟨x, hxW, hi, hj⟩
  let vO : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin d → ℂ) yO := v
  have hpt := congrArg (fun θ : SmoothForm 𝓘(ℝ, Fin d → ℂ) O ℂ (p + q) ↦ θ.1 yO vO) hres
  rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply, smulSmoothForm_apply,
    SmoothForm.coe_mpullback, mpullback_inclusion_apply] at hpt
  exact hpt

/-- Formal `L²` adjoint `∂̄_L^* : A^{p, q+1}(M, L) →ₗ[ℂ] A^{p, q}(M, L)` of the twisted
Dolbeault operator `∂̄_L`, defined locally by `-⋆_ℂ (h_i⁻¹ · ∂ (h_i · ⋆_ℂ β_i))`. -/
def delBarBundleAdj {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) :
    BundleDolbeaultForm L ⊤ p (q + 1) →ₗ[ℂ] BundleDolbeaultForm L ⊤ p q :=
  if hbd : p ≤ d ∧ q + 1 ≤ d then
    { toFun := fun β ↦
        ⟨fun i ↦ ⟨delBarAdjForm (⊤ ⊓ L.cover i) hσ hbd.1 hbd.2 (weightFun h i) (invWeightFun h i)
            (smooth_weightFun h i) (smooth_invWeightFun h i) (β.localForm i).1,
            ((ofComplexManifold (Fin d → ℂ) _).mem_typeForms p q _).mpr
              (delBarAdjForm_isOfType _ hσ hbd.1 hbd.2 _ _ _ _
                (((ofComplexManifold (Fin d → ℂ) _).mem_typeForms p (q + 1) _).mp
                  (β.localForm i).2))⟩,
          fun i j x hxW hi hj v ↦ delBarAdjForm_compat h hσ hbd.1 hbd.2 β i j x hxW hi hj v⟩
      map_add' := fun β₁ β₂ ↦ by
        ext i x v
        exact congrArg (fun θ : SmoothForm _ _ ℂ (p + q) ↦ θ.1 x v) (by
          dsimp only [delBarAdjForm]; simp only [LinearMap.map_add, smulSmoothForm_add, neg_add] :
            delBarAdjForm (⊤ ⊓ L.cover i) hσ hbd.1 hbd.2 (weightFun h i) (invWeightFun h i)
              (smooth_weightFun h i) (smooth_invWeightFun h i)
              ((β₁.localForm i).1 + (β₂.localForm i).1) = _ + _)
      map_smul' := fun c β ↦ by
        ext i x v
        exact congrArg (fun θ : SmoothForm _ _ ℂ (p + q) ↦ θ.1 x v) (by
          dsimp only [delBarAdjForm]
          simp only [LinearMap.map_smul, smulSmoothForm_smul, smul_neg] :
            delBarAdjForm (⊤ ⊓ L.cover i) hσ hbd.1 hbd.2 (weightFun h i) (invWeightFun h i)
              (smooth_weightFun h i) (smooth_invWeightFun h i) (c • (β.localForm i).1) = c • _) }
  else 0

/-- `delBarBundleAdj` vanishes when `d < p` or `d < q + 1`. -/
theorem delBarBundleAdj_eq_zero_of_lt {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (hgt : d < p ∨ d < q + 1) (β : BundleDolbeaultForm L ⊤ p (q + 1)) :
    delBarBundleAdj h hσ p q β = 0 := by
  have hnot : ¬(p ≤ d ∧ q + 1 ≤ d) := by omega
  simp only [delBarBundleAdj, hnot, ↓reduceDIte, LinearMap.zero_apply]

/-- Local smooth-form formula for `delBarBundleAdj h hσ p q β` on `⊤ ⊓ L.cover i`. -/
theorem delBarBundleAdj_localForm_coe {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) (hσ : σ.IsKahler (Fin d → ℂ)) {p q l : ℕ} (hp : p ≤ d)
    (hq1 : q + 1 ≤ d) (hl : l = (d - (q + 1)) + (d - p)) (β : BundleDolbeaultForm L ⊤ p (q + 1))
    (i : L.ι) (hw : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ (h.weight i ⟨y.1, y.2.2⟩ : ℂ)))
    (hwinv : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ (((h.weight i ⟨y.1, y.2.2⟩)⁻¹ : ℝ) : ℂ))) :
    ((delBarBundleAdj h hσ p q β).localForm i).1 =
      -complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
        (show (l + 1) + (p + q) = 2 * d by omega)
        (smulSmoothForm
          (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ (((h.weight i ⟨y.1, y.2.2⟩)⁻¹ : ℝ) : ℂ)) hwinv
          ((ofComplexManifold (Fin d → ℂ) _).del
            (smulSmoothForm
              (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ (h.weight i ⟨y.1, y.2.2⟩ : ℂ)) hw
              (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
                (show (p + (q + 1)) + l = 2 * d by omega) (β.localForm i).1)))) := by
  subst hl; have hbd : p ≤ d ∧ q + 1 ≤ d := ⟨hp, hq1⟩
  simp only [delBarBundleAdj, hbd, delBarAdjForm]; rfl

private def delAdjForm (U : Opens M) (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (hp1 : p + 1 ≤ d)
    (hq : q ≤ d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ ((p + 1) + q)) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (p + q) :=
  -complexHodgeStar (isKahler_restrict U hσ)
    (show (((d - q) + (d - (p + 1))) + 1) + (p + q) = 2 * d by omega)
    ((ofComplexManifold (Fin d → ℂ) U).delBar (complexHodgeStar (isKahler_restrict U hσ)
      (show ((p + 1) + q) + ((d - q) + (d - (p + 1))) = 2 * d by omega) φ))

private lemma delAdjForm_isOfType (U : Opens M) (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (hp1 : p + 1 ≤ d) (hq : q ≤ d) {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ ((p + 1) + q)}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) (p + 1) q) :
    (delAdjForm U hσ hp1 hq φ).IsOfType (ofComplexManifold (Fin d → ℂ) U) p q := by
  have h1 := (complexHodgeStar_isOfType (isKahler_restrict U hσ)
    (show ((p + 1) + q) + ((d - q) + (d - (p + 1))) = 2 * d by omega) hp1 hq hφ).delBar
  rw [show d - (p + 1) + 1 = d - p by omega] at h1
  have h2 := complexHodgeStar_isOfType (isKahler_restrict U hσ)
    (show (((d - q) + (d - (p + 1))) + 1) + (p + q) = 2 * d by omega)
    (Nat.sub_le d q) (Nat.sub_le d p) h1
  rw [Nat.sub_sub_self (by omega : p ≤ d), Nat.sub_sub_self hq] at h2
  exact ((ofComplexManifold (Fin d → ℂ) U).mem_typeForms p q _).mp
    (Submodule.neg_mem _ (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms p q _).mpr h2))

private lemma delAdjForm_restrict_smulSmooth {U V O : Opens M} (hOU : O ≤ U) (hOV : O ≤ V)
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (hp1 : p + 1 ≤ d) (hq : q ≤ d) (g : O → ℂ)
    (hg : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞ g) (hgR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    {φU : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ ((p + 1) + q)}
    {φV : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ ((p + 1) + q)}
    (hφVT : φV.IsOfType (ofComplexManifold (Fin d → ℂ) V) (p + 1) q)
    (hφ : SmoothForm.mpullback (Opens.inclusion hOU) (contMDiff_inclusion hOU) φU =
      smulSmoothForm g hgR
        (SmoothForm.mpullback (Opens.inclusion hOV) (contMDiff_inclusion hOV) φV)) :
    SmoothForm.mpullback (Opens.inclusion hOU) (contMDiff_inclusion hOU)
        (delAdjForm U hσ hp1 hq φU) =
      smulSmoothForm g hgR (SmoothForm.mpullback (Opens.inclusion hOV) (contMDiff_inclusion hOV)
        (delAdjForm V hσ hp1 hq φV)) := by
  have hstarT : (complexHodgeStar (isKahler_restrict O hσ)
      (show ((p + 1) + q) + ((d - q) + (d - (p + 1))) = 2 * d by omega)
      (SmoothForm.mpullback (Opens.inclusion hOV) (contMDiff_inclusion hOV) φV)).IsOfType
      (ofComplexManifold (Fin d → ℂ) O) (d - q) (d - (p + 1)) :=
    complexHodgeStar_isOfType (isKahler_restrict O hσ)
      (show ((p + 1) + q) + ((d - q) + (d - (p + 1))) = 2 * d by omega) hp1 hq
      (((ofComplexManifold (Fin d → ℂ) O).mem_typeForms (p + 1) q _).mp
        (restrictTypeForm hOV
          ⟨φV, ((ofComplexManifold (Fin d → ℂ) V).mem_typeForms (p + 1) q _).mpr hφVT⟩).2)
  dsimp only [delAdjForm]; rw [LinearMap.map_neg, LinearMap.map_neg, smulSmoothForm_neg]; congr 1
  rw [complexHodgeStar_restrict hOU hσ, complexHodgeStar_restrict hOV hσ,
    ← complexHodgeStar_smulSmoothForm hσ]
  refine congrArg (complexHodgeStar (isKahler_restrict O hσ)
    (show (((d - q) + (d - (p + 1))) + 1) + (p + q) = 2 * d by omega)) ?_
  rw [(ofComplexManifold (Fin d → ℂ) O).mpullback_delBar (contMDiff_inclusion hOU)
      (isPseudoholomorphic_inclusion hOU),
    (ofComplexManifold (Fin d → ℂ) O).mpullback_delBar (contMDiff_inclusion hOV)
      (isPseudoholomorphic_inclusion hOV),
    complexHodgeStar_restrict hOU hσ, complexHodgeStar_restrict hOV hσ, hφ,
    complexHodgeStar_smulSmoothForm hσ, delBar_smulSmoothForm_holomorphic g hg hgR hstarT]

private lemma delAdjForm_apply_of_compat {U V O : Opens M} (hOU : O ≤ U) (hOV : O ≤ V)
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (hp1 : p + 1 ≤ d) (hq : q ≤ d) (g : O → ℂ)
    (hg : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞ g)
    {φU : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ ((p + 1) + q)}
    {φV : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ ((p + 1) + q)}
    (hφVT : φV.IsOfType (ofComplexManifold (Fin d → ℂ) V) (p + 1) q)
    (hcompat : ∀ (y : O) (w : Fin ((p + 1) + q) → Fin d → ℂ),
      φU.1 (Opens.inclusion hOU y) w = g y * φV.1 (Opens.inclusion hOV y) w)
    (y : O) (v : Fin (p + q) → Fin d → ℂ) :
    (delAdjForm U hσ hp1 hq φU).1 (Opens.inclusion hOU y) v =
      g y * (delAdjForm V hσ hp1 hq φV).1 (Opens.inclusion hOV y) v := by
  have hgR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  have hres := delAdjForm_restrict_smulSmooth hOU hOV hσ hp1 hq g hg hgR (φU := φU) hφVT
    (smoothForm_ext fun z w ↦ by
      rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply, smulSmoothForm_apply,
        SmoothForm.coe_mpullback, mpullback_inclusion_apply]
      exact hcompat z w)
  let vO : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := v
  have hpt := congrArg (fun θ : SmoothForm 𝓘(ℝ, Fin d → ℂ) O ℂ (p + q) ↦ θ.1 y vO) hres
  rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply, smulSmoothForm_apply,
    SmoothForm.coe_mpullback, mpullback_inclusion_apply] at hpt
  exact hpt

/-- Formal `L²` adjoint `(D'_L)^* : A^{p+1, q}(M, L) →ₗ[ℂ] A^{p, q}(M, L)` of the Chern
`(1, 0)`-differential `D'_L`, defined locally by `-⋆_ℂ (∂̄ (⋆_ℂ β_i))`. -/
def delBundleAdj (L : HolomorphicLineBundle (Fin d → ℂ) M) (hσ : σ.IsKahler (Fin d → ℂ))
    (p q : ℕ) : BundleDolbeaultForm L ⊤ (p + 1) q →ₗ[ℂ] BundleDolbeaultForm L ⊤ p q :=
  if hbd : p + 1 ≤ d ∧ q ≤ d then
    { toFun := fun β ↦
        ⟨fun i ↦ ⟨delAdjForm (⊤ ⊓ L.cover i) hσ hbd.1 hbd.2 (β.localForm i).1,
            ((ofComplexManifold (Fin d → ℂ) _).mem_typeForms p q _).mpr
              (delAdjForm_isOfType (⊤ ⊓ L.cover i) hσ hbd.1 hbd.2
                (((ofComplexManifold (Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M)).mem_typeForms
                  (p + 1) q _).mp (β.localForm i).2))⟩,
          fun i j x hxW hi hj v ↦
            delAdjForm_apply_of_compat (U := ⊤ ⊓ L.cover i) (V := ⊤ ⊓ L.cover j)
              (O := ⊤ ⊓ (L.cover i ⊓ L.cover j))
              (fun _ hx ↦ ⟨hx.1, hx.2.1⟩) (fun _ hx ↦ ⟨hx.1, hx.2.2⟩) hσ hbd.1 hbd.2
              (fun y ↦ L.cocycle i j (Opens.inclusion inf_le_right y).1)
              ((L.holomorphic_cocycle i j).comp (contMDiff_inclusion inf_le_right))
              (((ofComplexManifold (Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M)).mem_typeForms
                (p + 1) q _).mp (β.localForm j).2)
              (fun y w ↦ β.compat i j y.1 y.2.1 y.2.2.1 y.2.2.2 w) ⟨x, hxW, hi, hj⟩ v⟩
      map_add' := fun β₁ β₂ ↦ by
        ext i x v
        exact congrArg (fun θ : SmoothForm _ _ ℂ (p + q) ↦ θ.1 x v)
          (by dsimp only [delAdjForm]; simp only [LinearMap.map_add, neg_add] :
            delAdjForm (⊤ ⊓ L.cover i) hσ hbd.1 hbd.2 ((β₁.localForm i).1 + (β₂.localForm i).1) =
              _ + _)
      map_smul' := fun c β ↦ by
        ext i x v
        exact congrArg (fun θ : SmoothForm _ _ ℂ (p + q) ↦ θ.1 x v)
          (by dsimp only [delAdjForm]; simp only [LinearMap.map_smul, smul_neg] :
            delAdjForm (⊤ ⊓ L.cover i) hσ hbd.1 hbd.2 (c • (β.localForm i).1) = c • _) }
  else 0

/-- `delBundleAdj` vanishes when `d < p + 1` or `d < q`. -/
theorem delBundleAdj_eq_zero_of_lt (L : HolomorphicLineBundle (Fin d → ℂ) M)
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (hgt : d < p + 1 ∨ d < q)
    (β : BundleDolbeaultForm L ⊤ (p + 1) q) : delBundleAdj L hσ p q β = 0 := by
  have hnot : ¬(p + 1 ≤ d ∧ q ≤ d) := by omega
  simp only [delBundleAdj, hnot, ↓reduceDIte, LinearMap.zero_apply]

/-- Local smooth-form formula for `delBundleAdj L hσ p q β` on `⊤ ⊓ L.cover i`. -/
theorem delBundleAdj_localForm_coe {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q l : ℕ} (hp1 : p + 1 ≤ d) (hq : q ≤ d)
    (hl : l = (d - q) + (d - (p + 1))) (β : BundleDolbeaultForm L ⊤ (p + 1) q) (i : L.ι) :
    ((delBundleAdj L hσ p q β).localForm i).1 =
      -complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
        (show (l + 1) + (p + q) = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) _).delBar
          (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
            (show ((p + 1) + q) + l = 2 * d by omega) (β.localForm i).1)) := by
  subst hl; have hbd : p + 1 ≤ d ∧ q ≤ d := ⟨hp1, hq⟩; simp only [delBundleAdj, hbd, delAdjForm]
  rfl

private lemma delBundleAdj_localForm_eq_delAdjForm {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (hp1 : p + 1 ≤ d) (hq : q ≤ d)
    (β : BundleDolbeaultForm L ⊤ (p + 1) q) (i : L.ι) :
    ((delBundleAdj L hσ p q β).localForm i).1 =
      delAdjForm (⊤ ⊓ L.cover i) hσ hp1 hq (β.localForm i).1 := by
  have hbd : p + 1 ≤ d ∧ q ≤ d := ⟨hp1, hq⟩; simp only [delBundleAdj, hbd]; rfl

private lemma delBundleAdj_mapHom_of_le {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (f : HolomorphicLineBundleHom L₁ L₂) (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (hp1 : p + 1 ≤ d) (hq : q ≤ d) (β : BundleDolbeaultForm L₁ ⊤ (p + 1) q) :
    delBundleAdj L₂ hσ p q (BundleDolbeaultForm.mapHom f ⊤ (p + 1) q β) =
      BundleDolbeaultForm.mapHom f ⊤ p q (delBundleAdj L₁ hσ p q β) := by
  ext j x v
  rcases L₁.exists_mem_cover x.1 with ⟨i, hi⟩
  have hpt := delAdjForm_apply_of_compat (U := ⊤ ⊓ L₂.cover j) (V := ⊤ ⊓ L₁.cover i)
    (O := ⊤ ⊓ (L₂.cover j ⊓ L₁.cover i))
    (fun _ hx ↦ ⟨hx.1, hx.2.1⟩) (fun _ hx ↦ ⟨hx.1, hx.2.2⟩) hσ hp1 hq
    (fun y ↦ f.map j i (Opens.inclusion inf_le_right y).1)
    ((f.holomorphic j i).comp (contMDiff_inclusion inf_le_right))
    (φU := ((BundleDolbeaultForm.mapHom f ⊤ (p + 1) q β).localForm j).1)
    (((ofComplexManifold (Fin d → ℂ) (⊤ ⊓ L₁.cover i : Opens M)).mem_typeForms (p + 1) q _).mp
      (β.localForm i).2)
    (fun y w ↦ BundleDolbeaultForm.mapHom_apply_of_mem f ⊤ (p + 1) q β j i
      ⟨y.1, y.2.1, y.2.2.1⟩ y.2.2.2 w) ⟨x.1, x.2.1, x.2.2, hi⟩ v
  have hL := congrArg (fun θ : SmoothForm _ _ ℂ (p + q) ↦ θ.1 x v)
    (delBundleAdj_localForm_eq_delAdjForm hσ hp1 hq
      (BundleDolbeaultForm.mapHom f ⊤ (p + 1) q β) j)
  have hR := congrArg (fun θ : SmoothForm _ _ ℂ (p + q) ↦ θ.1 ⟨x.1, Set.mem_univ _, hi⟩ v)
    (delBundleAdj_localForm_eq_delAdjForm hσ hp1 hq β i)
  exact hL.trans (hpt.trans ((congrArg (f.map j i x.1 * ·) hR.symm).trans
    (BundleDolbeaultForm.mapHom_apply_of_mem f ⊤ p q (delBundleAdj L₁ hσ p q β) j i x hi v).symm))

/-- Naturality of `(D'_L)^*` under holomorphic line bundle morphisms:
`(D'_{L₂})^* (f_* β) = f_* ((D'_{L₁})^* β)`. -/
theorem delBundleAdj_mapHom {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (f : HolomorphicLineBundleHom L₁ L₂) (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (β : BundleDolbeaultForm L₁ ⊤ (p + 1) q) :
    delBundleAdj L₂ hσ p q (BundleDolbeaultForm.mapHom f ⊤ (p + 1) q β) =
      BundleDolbeaultForm.mapHom f ⊤ p q (delBundleAdj L₁ hσ p q β) := by
  by_cases hbd : p + 1 ≤ d ∧ q ≤ d
  · exact delBundleAdj_mapHom_of_le f hσ hbd.1 hbd.2 β
  · rw [delBundleAdj_eq_zero_of_lt _ hσ (by omega), delBundleAdj_eq_zero_of_lt _ hσ (by omega),
      LinearMap.map_zero]

/-! ### 2. Local-to-global gluing and global `L²` Stokes adjointness -/

private def glueRoughForm {L : HolomorphicLineBundle (Fin d → ℂ) M} {k : ℕ}
    (η : ∀ i : L.ι, SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ k) :
    RoughForm 𝓘(ℝ, Fin d → ℂ) M ℂ k := fun x ↦
  (η (L.exists_mem_cover x).choose).1 ⟨x, Set.mem_univ x, (L.exists_mem_cover x).choose_spec⟩

private lemma glueRoughForm_eq {L : HolomorphicLineBundle (Fin d → ℂ) M} {k : ℕ}
    (η : ∀ i : L.ι, SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ k)
    (hcompat : ∀ (i j : L.ι) (x : M) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j)
      (v : Fin k → Fin d → ℂ), (η i).1 ⟨x, Set.mem_univ x, hi⟩ v =
        (η j).1 ⟨x, Set.mem_univ x, hj⟩ v) (i : L.ι) (y : (⊤ ⊓ L.cover i : Opens M)) :
    glueRoughForm η y.1 = (η i).1 y :=
  ContinuousAlternatingMap.ext fun v ↦ hcompat _ i y.1 (L.exists_mem_cover y.1).choose_spec y.2.2 v

private def glueSmoothForm {L : HolomorphicLineBundle (Fin d → ℂ) M} {k : ℕ}
    (η : ∀ i : L.ι, SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ k)
    (hcompat : ∀ (i j : L.ι) (x : M) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j)
      (v : Fin k → Fin d → ℂ), (η i).1 ⟨x, Set.mem_univ x, hi⟩ v =
        (η j).1 ⟨x, Set.mem_univ x, hj⟩ v) : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k :=
  ⟨glueRoughForm η, by
    let γtop : RoughForm 𝓘(ℝ, Fin d → ℂ) (⊤ : Opens M) ℂ k :=
      mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Subtype.val (glueRoughForm η)
    have hγtop : IsSmoothForm 𝓘(ℝ, Fin d → ℂ) ∞ γtop := by
      refine IsSmoothForm.of_mpullback_inclusion (U := fun i : L.ι ↦ ⊤ ⊓ L.cover i)
        (fun _ ↦ inf_le_left)
        (fun x ↦ let ⟨i, hi⟩ := L.exists_mem_cover x.1; ⟨i, Set.mem_univ x.1, hi⟩) fun i ↦ ?_
      have hpb : mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (Opens.inclusion (inf_le_left : ⊤ ⊓ L.cover i ≤ ⊤)) γtop = (η i).1 := by
        funext y; ext v; rw [mpullback_inclusion_apply]
        let yT : (⊤ : Opens M) := Opens.inclusion (inf_le_left : ⊤ ⊓ L.cover i ≤ ⊤) y
        let vT : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) yT := v
        change mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Subtype.val (glueRoughForm η) yT vT = _
        rw [mpullback_apply]
        simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
          Manifold.tangentSpaceOpenEquiv_apply]
        exact congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A v) (glueRoughForm_eq η hcompat i y)
      rw [hpb]; exact (η i).isSmoothForm
    let toTop : M → (⊤ : Opens M) := fun x ↦ ⟨x, Set.mem_univ x⟩
    have htoTop : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ toTop :=
      (ContMDiff.subtypeVal_comp_iff ⊤ toTop).mp contMDiff_id
    have hback : mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) toTop γtop = glueRoughForm η := by
      dsimp only [γtop]
      rw [← mpullback_comp (htoTop.mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))]
      exact mpullback_id (glueRoughForm η)
    have hsm := (SmoothForm.mpullback toTop htoTop ⟨γtop, hγtop.mem_smoothBundleForms⟩).isSmoothForm
    rw [SmoothForm.coe_mpullback, hback] at hsm; exact hsm.mem_smoothBundleForms⟩

private lemma mextDerivₗ_glueSmoothForm_apply {L : HolomorphicLineBundle (Fin d → ℂ) M} {k : ℕ}
    (η : ∀ i : L.ι, SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ k)
    (hcompat : ∀ (i j : L.ι) (x : M) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j)
      (v : Fin k → Fin d → ℂ), (η i).1 ⟨x, Set.mem_univ x, hi⟩ v =
        (η j).1 ⟨x, Set.mem_univ x, hj⟩ v) (i : L.ι) (y : (⊤ ⊓ L.cover i : Opens M))
    (v : Fin (k + 1) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y.1) :
    (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) k (glueSmoothForm η hcompat)).1 y.1 v =
      (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) k (η i)).1 y v := by
  have hpb : SmoothForm.mpullback (Subtype.val : (⊤ ⊓ L.cover i : Opens M) → M)
      contMDiff_subtype_val (glueSmoothForm η hcompat) = η i := smoothForm_ext fun z w ↦ by
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply]
    exact congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A w) (glueRoughForm_eq η hcompat i z)
  let vy : Fin (k + 1) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := v
  have hd := congrArg (fun θ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ (k + 1) ↦
      θ.1 y vy) (SmoothForm.mextDerivₗ_mpullback (Subtype.val : (⊤ ⊓ L.cover i : Opens M) → M)
    contMDiff_subtype_val k (glueSmoothForm η hcompat))
  rw [hpb, SmoothForm.coe_mpullback, mpullback_apply] at hd
  simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply] at hd
  exact hd.symm

private lemma wedgeC_bundleInner_vol {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) (hσ : σ.IsKahler (Fin d → ℂ)) {p q l : ℕ}
    (hkl : (p + q) + l = 2 * d) (α β : BundleDolbeaultForm L ⊤ p q) {i : L.ι}
    (y : (⊤ ⊓ L.cover i : Opens M)) (v : Fin (2 * d) → Fin d → ℂ) :
    weightFun h i y * (SmoothForm.wedgeWith mulℂ (conjForm (α.localForm i).1)
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl (β.localForm i).1)).1 y
        (v ∘ Fin.cast hkl) =
      bundlePointwiseInner h hσ α β y.1 * ((kahlerVolumeForm hσ).1 y.1 v : ℂ) := by
  let vy : Fin ((p + q) + l) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := v ∘ Fin.cast hkl
  change weightFun h i y * (SmoothForm.wedgeWith mulℂ (conjForm (α.localForm i).1)
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl (β.localForm i).1)).1 y vy = _
  rw [wedgeC_conjForm_complexHodgeStar]
  have hv : vy ∘ finCongr hkl.symm = (v : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y) := by
    funext a; congr 1
  rw [hv, kahlerVolumeForm_restrict (⊤ ⊓ L.cover i) hσ y v,
    bundlePointwiseInner_eq_of_mem h hσ α β y.2.2]; dsimp only [weightFun]; ring

end FormalAdjoints

section StokesAdjointness

variable {d' : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (d' + 1) → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ M] {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M}
  (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M}
  (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))

private def delBarAdjLocalForm {p q : ℕ} (hp : p ≤ d' + 1) (hq1 : q + 1 ≤ d' + 1)
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ p (q + 1)) (i : L.ι) :
    SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ (2 * d' + 1) :=
  LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
    (show (p + q) + ((d' + 1 - (q + 1)) + (d' + 1 - p)) = 2 * d' + 1 by omega)
    (SmoothForm.wedgeWith mulℂ (conjForm (α.localForm i).1)
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i)
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
          (show (p + (q + 1)) + ((d' + 1 - (q + 1)) + (d' + 1 - p)) = 2 * (d' + 1) by omega)
          (β.localForm i).1)))

private lemma conjForm_bundle_compat {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) {i j : L.ι}
    {x : M} (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) (w : Fin (p + q) → Fin (d' + 1) → ℂ) :
    (conjForm (α.localForm i).1).1 ⟨x, Set.mem_univ x, hi⟩ w =
      conj (L.cocycle i j x) * (conjForm (α.localForm j).1).1 ⟨x, Set.mem_univ x, hj⟩ w := by
  let xi : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
  let xj : (⊤ ⊓ L.cover j : Opens M) := ⟨x, Set.mem_univ x, hj⟩
  let wi : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xi := w
  let wj : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xj := w
  change (conjForm (α.localForm i).1).1 xi wi =
    conj (L.cocycle i j x) * (conjForm (α.localForm j).1).1 xj wj
  rw [conjForm_apply, conjForm_apply, α.compat i j x (Set.mem_univ x) hi hj w, map_mul]

private lemma weight_star_bundle_compat {p q l : ℕ} (hkl1 : (p + (q + 1)) + l = 2 * (d' + 1))
    (β : BundleDolbeaultForm L ⊤ p (q + 1)) {i j : L.ι} {x : M}
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) (w : Fin l → Fin (d' + 1) → ℂ) :
    (smulSmoothForm (weightFun h i) (smooth_weightFun h i)
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1)).1
        ⟨x, Set.mem_univ x, hi⟩ w =
      (conj (L.cocycle i j x))⁻¹ * (smulSmoothForm (weightFun h j) (smooth_weightFun h j)
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover j) hσ) hkl1 (β.localForm j).1)).1
          ⟨x, Set.mem_univ x, hj⟩ w := by
  have hcg : conj (L.cocycle i j x) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (L.cocycle_ne_zero i j x hi hj)
  have hwt : ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) * L.cocycle i j x =
      (conj (L.cocycle i j x))⁻¹ * ((h.weight j ⟨x, hj⟩ : ℝ) : ℂ) := by
    rw [weight_cocycle_eq h hi hj]; field_simp [hcg]
  let xi : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
  let xj : (⊤ ⊓ L.cover j : Opens M) := ⟨x, Set.mem_univ x, hj⟩
  let wi : Fin l → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xi := w
  let wj : Fin l → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xj := w
  change (smulSmoothForm (weightFun h i) (smooth_weightFun h i) _).1 xi wi =
    (conj (L.cocycle i j x))⁻¹ * (smulSmoothForm (weightFun h j) (smooth_weightFun h j) _).1 xj wj
  rw [smulSmoothForm_apply, smulSmoothForm_apply]
  have hs := bundleForm_complexHodgeStar_compat hσ hkl1 β hi hj w
  let c : ℂ := (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover j) hσ) hkl1 (β.localForm j).1).1
    xj wj
  change ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) * _ =
    (conj (L.cocycle i j x))⁻¹ * (((h.weight j ⟨x, hj⟩ : ℝ) : ℂ) * c)
  rw [hs]; change ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) * (L.cocycle i j x * c) = _
  rw [← mul_assoc, hwt, mul_assoc]

private lemma delBarAdjLocalForm_compat {p q : ℕ} (hp : p ≤ d' + 1) (hq1 : q + 1 ≤ d' + 1)
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ p (q + 1)) (i j : L.ι) (x : M)
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) (v : Fin (2 * d' + 1) → Fin (d' + 1) → ℂ) :
    (delBarAdjLocalForm h hσ hp hq1 α β i).1 ⟨x, Set.mem_univ x, hi⟩ v =
      (delBarAdjLocalForm h hσ hp hq1 α β j).1 ⟨x, Set.mem_univ x, hj⟩ v := by
  have hcg : conj (L.cocycle i j x) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (L.cocycle_ne_zero i j x hi hj)
  let xi : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
  let xj : (⊤ ⊓ L.cover j : Opens M) := ⟨x, Set.mem_univ x, hj⟩
  let vi : Fin (2 * d' + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xi := v
  let vj : Fin (2 * d' + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xj := v
  change (delBarAdjLocalForm h hσ hp hq1 α β i).1 xi vi =
    (delBarAdjLocalForm h hσ hp hq1 α β j).1 xj vj
  dsimp only [delBarAdjLocalForm]; rw [SmoothForm.cast_apply, SmoothForm.cast_apply]
  let l : ℕ := (d' + 1 - (q + 1)) + (d' + 1 - p)
  have hkl1 : (p + (q + 1)) + l = 2 * (d' + 1) := by omega
  have hw := wedgeC_compat_eval (conjForm (α.localForm i).1)
    (smulSmoothForm (weightFun h i) (smooth_weightFun h i)
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1))
    (conjForm (α.localForm j).1)
    (smulSmoothForm (weightFun h j) (smooth_weightFun h j)
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover j) hσ) hkl1 (β.localForm j).1))
    xi xj (conj (L.cocycle i j x)) (conj (L.cocycle i j x))⁻¹
    (v ∘ Fin.cast (show (p + q) + l = 2 * d' + 1 by omega))
    (fun w ↦ conjForm_bundle_compat α hi hj w)
    (fun w ↦ weight_star_bundle_compat h hσ hkl1 β hi hj w)
  rw [mul_inv_cancel₀ hcg, one_mul] at hw; exact hw

private lemma delBarAdjLocalForm_term1 {p q l : ℕ} (hkl1 : (p + (q + 1)) + l = 2 * (d' + 1))
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ p (q + 1))
    (i : L.ι) (y : (⊤ ⊓ L.cover i : Opens M)) (v : Fin (2 * (d' + 1)) → Fin (d' + 1) → ℂ) :
    (SmoothForm.wedgeWith mulℂ
      ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del (conjForm (α.localForm i).1))
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i)
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1))).1 y
      (v ∘ Fin.cast (show (p + q) + 1 + l = 2 * (d' + 1) by omega)) =
      bundlePointwiseInner h hσ (BundleDolbeaultForm.delBarBundle L ⊤ p q α) β y.1 *
        ((kahlerVolumeForm hσ).1 y.1 v : ℂ) := by
  rw [← conjForm_delBar]
  have hdb : ((BundleDolbeaultForm.delBarBundle L ⊤ p q α).localForm i).1 =
      (ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar (α.localForm i).1 := by
    rw [BundleDolbeaultForm.delBarBundle_localForm, coe_delBarType]
  have hw1 := (wedgeC_compat_eval
    (conjForm ((ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar (α.localForm i).1))
    (smulSmoothForm (weightFun h i) (smooth_weightFun h i)
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1))
    (conjForm ((BundleDolbeaultForm.delBarBundle L ⊤ p q α).localForm i).1)
    (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1)
    y y 1 (weightFun h i y) (v ∘ Fin.cast (show (p + q) + 1 + l = 2 * (d' + 1) by omega))
    (fun u ↦ by rw [one_mul, hdb])
    (fun w ↦ smulSmoothForm_apply _ _ _ y w)).trans (congrArg (· * _) (one_mul _))
  exact hw1.trans
    (wedgeC_bundleInner_vol h hσ hkl1 (BundleDolbeaultForm.delBarBundle L ⊤ p q α) β y v)

private lemma delBarAdjLocalForm_star_del {p q : ℕ} (hp : p ≤ d' + 1) (hq1 : q + 1 ≤ d' + 1)
    (β : BundleDolbeaultForm L ⊤ p (q + 1)) (i : L.ι) (y : (⊤ ⊓ L.cover i : Opens M))
    (w : Fin (((d' + 1 - (q + 1)) + (d' + 1 - p)) + 1) → Fin (d' + 1) → ℂ) :
    ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i)
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
          (show (p + (q + 1)) + ((d' + 1 - (q + 1)) + (d' + 1 - p)) = 2 * (d' + 1) by omega)
          (β.localForm i).1))).1 y w =
      (-((-1 : ℂ) ^ (p + q)) * weightFun h i y) *
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
          (show (p + q) + (((d' + 1 - (q + 1)) + (d' + 1 - p)) + 1) = 2 * (d' + 1) by omega)
          ((delBarBundleAdj h hσ p q β).localForm i).1).1 y w := by
  let l : ℕ := (d' + 1 - (q + 1)) + (d' + 1 - p)
  have hkl1 : (p + (q + 1)) + l = 2 * (d' + 1) := by omega
  have hkl2 : (p + q) + (l + 1) = 2 * (d' + 1) := by omega
  have hγeq := delBarBundleAdj_localForm_coe h hσ hp hq1 (rfl : l = _) β i
    (smooth_weightFun h i) (smooth_invWeightFun h i)
  let sβ := smulSmoothForm (weightFun h i) (smooth_weightFun h i)
    (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1)
  have hform : complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl2
      ((delBarBundleAdj h hσ p q β).localForm i).1 =
      -((-1 : ℂ) ^ (l + 1) • smulSmoothForm (invWeightFun h i) (smooth_invWeightFun h i)
        ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del sβ)) := by
    rw [hγeq, LinearMap.map_neg, complexHodgeStar_complexHodgeStar _
      (show (l + 1) + (p + q) = 2 * (d' + 1) by omega) hkl2]; rfl
  let wy : Fin (l + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y := w
  have hpt := congrArg (fun θ : SmoothForm _ _ ℂ (l + 1) ↦ θ.1 y wy) hform
  change (complexHodgeStar _ hkl2 _).1 y wy =
    -((-1 : ℂ) ^ (l + 1) * (smulSmoothForm (invWeightFun h i) _ _).1 y wy) at hpt
  rw [smulSmoothForm_apply] at hpt
  have hwinv : weightFun h i y * invWeightFun h i y = 1 := by
    dsimp only [weightFun, invWeightFun]
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (h.weight_pos i _).ne')]
  let dval : ℂ := ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del sβ).1 y wy
  rw [hpt, neg_one_pow_eq_of_add_eq_two_mul (show (l + 1) + (p + q) = 2 * (d' + 1) by omega)]
  change dval = (-((-1 : ℂ) ^ (p + q)) * weightFun h i y) *
    -((-1 : ℂ) ^ (p + q) * (invWeightFun h i y * dval))
  calc dval = ((-1 : ℂ) ^ (p + q) * (-1 : ℂ) ^ (p + q)) *
        (weightFun h i y * invWeightFun h i y) * dval := by
        rw [neg_one_pow_sq, hwinv, one_mul, one_mul]
    _ = (-((-1 : ℂ) ^ (p + q)) * weightFun h i y) *
        -((-1 : ℂ) ^ (p + q) * (invWeightFun h i y * dval)) := by ring

private lemma delBarAdjLocalForm_term2 {p q : ℕ} (hp : p ≤ d' + 1) (hq1 : q + 1 ≤ d' + 1)
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ p (q + 1))
    (i : L.ι) (y : (⊤ ⊓ L.cover i : Opens M)) (v : Fin (2 * (d' + 1)) → Fin (d' + 1) → ℂ) :
    ((-1 : ℝ) ^ (p + q) : ℝ) •
      (SmoothForm.wedgeWith mulℂ (conjForm (α.localForm i).1)
        ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
          (smulSmoothForm (weightFun h i) (smooth_weightFun h i)
            (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
              (show (p + (q + 1)) + ((d' + 1 - (q + 1)) + (d' + 1 - p)) = 2 * (d' + 1) by omega)
              (β.localForm i).1)))).1 y
      (v ∘ Fin.cast (show (p + q) + (((d' + 1 - (q + 1)) + (d' + 1 - p)) + 1) =
        2 * (d' + 1) by omega)) =
      -(bundlePointwiseInner h hσ α (delBarBundleAdj h hσ p q β) y.1 *
        ((kahlerVolumeForm hσ).1 y.1 v : ℂ)) := by
  let l : ℕ := (d' + 1 - (q + 1)) + (d' + 1 - p)
  have hkl1 : (p + (q + 1)) + l = 2 * (d' + 1) := by omega
  have hkl2 : (p + q) + (l + 1) = 2 * (d' + 1) := by omega
  have hw2 := (wedgeC_compat_eval (conjForm (α.localForm i).1)
    ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i)
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1)))
    (conjForm (α.localForm i).1)
    (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl2
      ((delBarBundleAdj h hσ p q β).localForm i).1) y y
    1 (-((-1 : ℂ) ^ (p + q)) * weightFun h i y) (v ∘ Fin.cast hkl2)
    (fun _ ↦ (one_mul _).symm)
    (fun w ↦ delBarAdjLocalForm_star_del h hσ hp hq1 β i y w)).trans
    (congrArg (· * _) (one_mul _))
  have hsq : (((-1 : ℝ) ^ (p + q) : ℝ) : ℂ) * (-((-1 : ℂ) ^ (p + q)) * weightFun h i y) =
      -(weightFun h i y) := by
    push_cast; linear_combination -weightFun h i y * neg_one_pow_sq (p + q)
  rw [Complex.real_smul]
  exact ((congrArg ((((-1 : ℝ) ^ (p + q) : ℝ) : ℂ) * ·) hw2).trans
    ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) hsq).trans (neg_mul _ _)))).trans
    (congrArg Neg.neg (wedgeC_bundleInner_vol h hσ hkl2 α (delBarBundleAdj h hσ p q β) y v))

private lemma delBarAdjLocalForm_mextDeriv {p q : ℕ} (hp : p ≤ d' + 1) (hq1 : q + 1 ≤ d' + 1)
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ p (q + 1)) (i : L.ι)
    (y : (⊤ ⊓ L.cover i : Opens M))
    (v : Fin (2 * (d' + 1)) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y) :
    (mextDerivₗ 𝓘(ℝ, Fin (d' + 1) → ℂ) (2 * d' + 1) (delBarAdjLocalForm h hσ hp hq1 α β i)).1 y v =
      (bundlePointwiseInner h hσ (BundleDolbeaultForm.delBarBundle L ⊤ p q α) β y.1 -
        bundlePointwiseInner h hσ α (delBarBundleAdj h hσ p q β) y.1) *
        ((kahlerVolumeForm hσ).1 y.1 v : ℂ) := by
  let l : ℕ := (d' + 1 - (q + 1)) + (d' + 1 - p)
  have hkl_top : (p + q) + l = 2 * d' + 1 := by omega
  have hkl1 : (p + (q + 1)) + l = 2 * (d' + 1) := by omega
  have hαT := ((ofComplexManifold (Fin (d' + 1) → ℂ) _).mem_typeForms p q _).mp (α.localForm i).2
  have hsβT := smulSmoothForm_isOfType (weightFun h i) (smooth_weightFun h i)
    (complexHodgeStar_isOfType (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 hp hq1
      (((ofComplexManifold (Fin (d' + 1) → ℂ) _).mem_typeForms p (q + 1) _).mp (β.localForm i).2))
  have hηT : (delBarAdjLocalForm h hσ hp hq1 α β i).IsOfType
      (ofComplexManifold (Fin (d' + 1) → ℂ) _) d' (d' + 1) :=
    (isOfType_congr_pq ((conjForm_isOfType hαT).wedgeWith mulℂ_smul_left mulℂ_smul_right hsβT)
      (by omega) (by omega)).cast hkl_top
  have hd_eq : mextDerivₗ 𝓘(ℝ, Fin (d' + 1) → ℂ) (2 * d' + 1)
        (delBarAdjLocalForm h hσ hp hq1 α β i) =
      (ofComplexManifold (Fin (d' + 1) → ℂ) _).del (delBarAdjLocalForm h hσ hp hq1 α β i) := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
      smoothForm_isOfType_eq_zero_of_lt hηT.delBar (Or.inr (by omega)), add_zero]
  have hpt := congrArg (fun θ : SmoothForm _ _ ℂ (2 * (d' + 1)) ↦ θ.1 y v)
    (hd_eq.trans (del_cast_wedgeC hkl_top (conjForm_isOfType hαT) hsβT))
  change _ = (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
      (show (p + q) + 1 + l = 2 * (d' + 1) by omega) _).1 y v +
    ((-1 : ℝ) ^ (p + q) : ℝ) • (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
      (show (p + q) + (l + 1) = 2 * (d' + 1) by omega) _).1 y v at hpt
  rw [SmoothForm.cast_apply, SmoothForm.cast_apply] at hpt
  exact hpt.trans ((congrArg₂ (· + ·) (delBarAdjLocalForm_term1 h hσ hkl1 α β i y v)
    (delBarAdjLocalForm_term2 h hσ hp hq1 α β i y v)).trans (by ring))

private lemma weight_smul_connectionForm (i : L.ι) :
    smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i) (connectionForm h ⊤ i) =
      delType 0 0 (smoothZeroTypeForm (weightFun h i) (smooth_weightFun h i)) := by
  refine typeForm_ext fun y v ↦ ?_
  have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
  rw [hv, smulSmoothTypeForm_apply, connectionForm_def, delType_apply, delType_apply,
    smoothZeroTypeForm_coe]
  have hlog := del_ofReal_log_apply
    (fun z : (⊤ ⊓ L.cover i : Opens M) ↦ h.weight i (Opens.inclusion inf_le_right z))
    ((h.smooth_weight i).comp (contMDiff_inclusion inf_le_right))
    (fun z ↦ h.weight_pos i (Opens.inclusion inf_le_right z)) y (v 0)
  let vy : Fin (0 + 1 + 0) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y := ![v 0]
  let v0 : Fin 1 → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y := ![v 0]
  have hcast : (vy ∘ Fin.cast (show 0 + 0 + 1 = (0 + 1) + 0 by omega)) = v0 :=
    funext fun a ↦ by fin_cases a; rfl
  change weightFun h i y * ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
    (logWeightForm h ⊤ i).1).1 y (vy ∘ Fin.cast (show 0 + 0 + 1 = (0 + 1) + 0 by omega)) =
    ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
      (smoothZeroForm (weightFun h i) (smooth_weightFun h i))).1 y
      (vy ∘ Fin.cast (show 0 + 0 + 1 = (0 + 1) + 0 by omega))
  rw [hcast, show ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del (logWeightForm h ⊤ i).1).1 y v0 = _
    from hlog]
  dsimp only [weightFun]
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (h.weight_pos i _).ne'), one_mul]
  rfl

private lemma del_weight_smul_eq_weight_smul_delBundle {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    (i : L.ι) :
    delType p q (smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i) (α.localForm i)) =
      smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i)
        ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i) :=
  calc delType p q (smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i) (α.localForm i))
      = wedgeOneZeroLeft (delType 0 0 (smoothZeroTypeForm (weightFun h i) (smooth_weightFun h i)))
          (α.localForm i) +
        smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i) (delType p q (α.localForm i)) :=
        delType_smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i) (α.localForm i)
    _ = smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i)
          (wedgeOneZeroLeft (connectionForm h ⊤ i) (α.localForm i)) +
        smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i) (delType p q (α.localForm i)) :=
        congrArg (· + _) ((congrArg (fun θ ↦ wedgeOneZeroLeft θ (α.localForm i))
          (weight_smul_connectionForm h i).symm).trans
          (wedgeOneZeroLeft_smulSmoothTypeForm_left (weightFun h i) (smooth_weightFun h i)
            (connectionForm h ⊤ i) (α.localForm i)))
    _ = smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i) (delType p q (α.localForm i)) +
        smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i)
          (wedgeOneZeroLeft (connectionForm h ⊤ i) (α.localForm i)) := add_comm _ _
    _ = smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i)
          (delType p q (α.localForm i) + wedgeOneZeroLeft (connectionForm h ⊤ i) (α.localForm i)) :=
        (smulSmoothTypeForm_add (weightFun h i) (smooth_weightFun h i) _ _).symm
    _ = smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i)
          ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i) :=
        congrArg (smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i))
          (BundleDolbeaultForm.delBundle_localForm h ⊤ p q α i).symm

private def delAdjLocalForm {p q : ℕ} (hp1 : p + 1 ≤ d' + 1) (hq : q ≤ d' + 1)
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ (p + 1) q) (i : L.ι) :
    SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ (2 * d' + 1) :=
  LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
    (show (p + q) + ((d' + 1 - q) + (d' + 1 - (p + 1))) = 2 * d' + 1 by omega)
    (SmoothForm.wedgeWith mulℂ
      (conjForm (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1))
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
        (show ((p + 1) + q) + ((d' + 1 - q) + (d' + 1 - (p + 1))) = 2 * (d' + 1) by omega)
        (β.localForm i).1))

private lemma conj_weight_bundle_compat {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) {i j : L.ι}
    {x : M} (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) (w : Fin (p + q) → Fin (d' + 1) → ℂ) :
    (conjForm (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1)).1
        ⟨x, Set.mem_univ x, hi⟩ w =
      (L.cocycle i j x)⁻¹ *
        (conjForm (smulSmoothForm (weightFun h j) (smooth_weightFun h j) (α.localForm j).1)).1
          ⟨x, Set.mem_univ x, hj⟩ w := by
  have hne : L.cocycle i j x ≠ 0 := L.cocycle_ne_zero i j x hi hj
  have hwt : ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) * conj (L.cocycle i j x) =
      (L.cocycle i j x)⁻¹ * ((h.weight j ⟨x, hj⟩ : ℝ) : ℂ) := by
    rw [weight_cocycle_eq h hi hj]; field_simp [hne]
  let xi : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
  let xj : (⊤ ⊓ L.cover j : Opens M) := ⟨x, Set.mem_univ x, hj⟩
  let wi : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xi := w
  let wj : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xj := w
  change (conjForm (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1)).1
      xi wi =
    (L.cocycle i j x)⁻¹ *
      (conjForm (smulSmoothForm (weightFun h j) (smooth_weightFun h j) (α.localForm j).1)).1 xj wj
  rw [conjForm_apply, conjForm_apply, smulSmoothForm_apply, smulSmoothForm_apply,
    α.compat i j x (Set.mem_univ x) hi hj w, map_mul, map_mul, map_mul]
  let c : ℂ := conj ((α.localForm j).1.1 xj wj)
  change conj ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) * (conj (L.cocycle i j x) * c) =
    (L.cocycle i j x)⁻¹ * (conj ((h.weight j ⟨x, hj⟩ : ℝ) : ℂ) * c)
  rw [Complex.conj_ofReal, Complex.conj_ofReal, ← mul_assoc, hwt, mul_assoc]

private lemma delAdjLocalForm_compat {p q : ℕ} (hp1 : p + 1 ≤ d' + 1) (hq : q ≤ d' + 1)
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ (p + 1) q) (i j : L.ι) (x : M)
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) (v : Fin (2 * d' + 1) → Fin (d' + 1) → ℂ) :
    (delAdjLocalForm h hσ hp1 hq α β i).1 ⟨x, Set.mem_univ x, hi⟩ v =
      (delAdjLocalForm h hσ hp1 hq α β j).1 ⟨x, Set.mem_univ x, hj⟩ v := by
  have hne : L.cocycle i j x ≠ 0 := L.cocycle_ne_zero i j x hi hj
  let xi : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
  let xj : (⊤ ⊓ L.cover j : Opens M) := ⟨x, Set.mem_univ x, hj⟩
  let vi : Fin (2 * d' + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xi := v
  let vj : Fin (2 * d' + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) xj := v
  change (delAdjLocalForm h hσ hp1 hq α β i).1 xi vi =
    (delAdjLocalForm h hσ hp1 hq α β j).1 xj vj
  dsimp only [delAdjLocalForm]; rw [SmoothForm.cast_apply, SmoothForm.cast_apply]
  let l : ℕ := (d' + 1 - q) + (d' + 1 - (p + 1))
  have hkl1 : ((p + 1) + q) + l = 2 * (d' + 1) := by omega
  have hw := wedgeC_compat_eval
    (conjForm (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1))
    (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1)
    (conjForm (smulSmoothForm (weightFun h j) (smooth_weightFun h j) (α.localForm j).1))
    (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover j) hσ) hkl1 (β.localForm j).1)
    xi xj (L.cocycle i j x)⁻¹ (L.cocycle i j x)
    (v ∘ Fin.cast (show (p + q) + l = 2 * d' + 1 by omega))
    (fun w ↦ conj_weight_bundle_compat h α hi hj w)
    (fun w ↦ bundleForm_complexHodgeStar_compat hσ hkl1 β hi hj w)
  rw [inv_mul_cancel₀ hne, one_mul] at hw; exact hw

private lemma del_weight_smul_apply {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) (i : L.ι)
    (y : (⊤ ⊓ L.cover i : Opens M)) (u : Fin (p + q + 1) → Fin (d' + 1) → ℂ) :
    ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1)).1 y u =
      weightFun h i y * ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i).1.1 y
        (u ∘ Fin.cast (show (p + 1) + q = p + q + 1 by omega)) := by
  have hsm : (smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i) (α.localForm i)).1 =
      smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1 :=
    smoothForm_ext fun z w ↦ by
      let w' : Fin (p + q) → Fin (d' + 1) → ℂ := w
      change (smulSmoothTypeForm _ _ _).1.1 z w' = (smulSmoothForm _ _ _).1 z w
      rw [smulSmoothTypeForm_apply, smulSmoothForm_apply]
  have hloc := congrArg
    (fun (η : (ofComplexManifold (Fin (d' + 1) → ℂ) _).typeForms (F := ℂ) (p + 1) q) ↦
      η.1.1 y (u ∘ Fin.cast (show (p + 1) + q = p + q + 1 by omega)))
    (del_weight_smul_eq_weight_smul_delBundle h α i)
  have hL := delType_apply p q (smulSmoothTypeForm (weightFun h i) (smooth_weightFun h i)
    (α.localForm i)) y (u ∘ Fin.cast (show (p + 1) + q = p + q + 1 by omega))
  rw [hsm] at hL
  have harg : ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1)).1 y
      ((u ∘ Fin.cast (show (p + 1) + q = p + q + 1 by omega)) ∘
        Fin.cast (show p + q + 1 = (p + 1) + q by omega)) =
      ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
        (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1)).1 y u :=
    congrArg (((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1)).1 y)
      (funext fun _ ↦ congrArg u (Fin.ext rfl))
  exact (hL.trans harg).symm.trans (hloc.trans (smulSmoothTypeForm_apply _ _ _ y _))

private lemma conj_del_weight_smul_apply {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) (i : L.ι)
    (y : (⊤ ⊓ L.cover i : Opens M)) (u : Fin (p + q + 1) → Fin (d' + 1) → ℂ) :
    (conjForm ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1))).1 y u =
      weightFun h i y * (conjForm (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + 1) + q = p + q + 1 by omega)
        ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i).1)).1 y u := by
  let uy : Fin (p + q + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y := u
  have h1 : (conjForm ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
      (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1))).1 y uy =
      conj (((ofComplexManifold (Fin (d' + 1) → ℂ) _).del
        (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1)).1 y uy) :=
    conjForm_apply _ y uy
  have h2 : (conjForm (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
      (show (p + 1) + q = p + q + 1 by omega)
      ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i).1)).1 y uy =
      conj (((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i).1.1 y
        (u ∘ Fin.cast (show (p + 1) + q = p + q + 1 by omega))) :=
    (conjForm_apply _ y uy).trans (congrArg conj (SmoothForm.cast_apply _ _ y uy))
  have hw : conj (weightFun h i y) = weightFun h i y := Complex.conj_ofReal _
  exact h1.trans ((congrArg conj (del_weight_smul_apply h α i y u)).trans
    ((map_mul conj _ _).trans ((congrArg (· * _) hw).trans
      (congrArg (weightFun h i y * ·) h2.symm))))

private lemma delAdjLocalForm_term1 {p q l : ℕ} (hkl1 : ((p + 1) + q) + l = 2 * (d' + 1))
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ (p + 1) q)
    (i : L.ι) (y : (⊤ ⊓ L.cover i : Opens M)) (v : Fin (2 * (d' + 1)) → Fin (d' + 1) → ℂ) :
    (SmoothForm.wedgeWith mulℂ
      ((ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar
        (conjForm (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1)))
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1)).1 y
      (v ∘ Fin.cast (show (p + q) + 1 + l = 2 * (d' + 1) by omega)) =
      bundlePointwiseInner h hσ (BundleDolbeaultForm.delBundle h ⊤ p q α) β y.1 *
        ((kahlerVolumeForm hσ).1 y.1 v : ℂ) := by
  let wα := smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1
  let sβ := complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1
  have hcd : (SmoothForm.wedgeWith mulℂ
      ((ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar (conjForm wα)) sβ).1 y
      (v ∘ Fin.cast (show (p + q) + 1 + l = 2 * (d' + 1) by omega)) =
      (SmoothForm.wedgeWith mulℂ
        (conjForm ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del wα)) sβ).1 y
      (v ∘ Fin.cast (show (p + q) + 1 + l = 2 * (d' + 1) by omega)) :=
    congrArg (fun θ : SmoothForm _ _ ℂ (p + q + 1) ↦ (SmoothForm.wedgeWith mulℂ θ sβ).1 y
      (v ∘ Fin.cast (show (p + q) + 1 + l = 2 * (d' + 1) by omega))) (conjForm_del wα).symm
  have hw1 := (wedgeC_compat_eval
    (conjForm ((ofComplexManifold (Fin (d' + 1) → ℂ) _).del wα)) sβ
    (conjForm (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
      (show (p + 1) + q = p + q + 1 by omega)
      ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i).1)) sβ
    y y (weightFun h i y) 1 (v ∘ Fin.cast (show p + q + 1 + l = 2 * (d' + 1) by omega))
    (fun u ↦ conj_del_weight_smul_apply h α i y u)
    (fun _ ↦ (one_mul _).symm)).trans (congrArg (· * _) (mul_one _))
  have hcast_w : (SmoothForm.wedgeWith mulℂ
      (conjForm (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + 1) + q = p + q + 1 by omega)
        ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i).1)) sβ).1 y
      (v ∘ Fin.cast (show p + q + 1 + l = 2 * (d' + 1) by omega)) =
      (SmoothForm.wedgeWith mulℂ
        (conjForm ((BundleDolbeaultForm.delBundle h ⊤ p q α).localForm i).1) sβ).1 y
        (v ∘ Fin.cast hkl1) :=
    (congrArg (fun θ : SmoothForm _ _ ℂ (p + q + 1) ↦ (SmoothForm.wedgeWith mulℂ θ sβ).1 y
      (v ∘ Fin.cast (show p + q + 1 + l = 2 * (d' + 1) by omega)))
      (conjForm_cast (show (p + 1) + q = p + q + 1 by omega) _)).trans
      (wedgeC_cast_left (show (p + 1) + q = p + q + 1 by omega) hkl1
        (show p + q + 1 + l = 2 * (d' + 1) by omega) _ sβ y v)
  exact hcd.trans (hw1.trans ((congrArg (weightFun h i y * ·) hcast_w).trans
    (wedgeC_bundleInner_vol h hσ hkl1 (BundleDolbeaultForm.delBundle h ⊤ p q α) β y v)))

private lemma delAdjLocalForm_star_delBar {p q : ℕ} (hp1 : p + 1 ≤ d' + 1) (hq : q ≤ d' + 1)
    (β : BundleDolbeaultForm L ⊤ (p + 1) q) (i : L.ι) (y : (⊤ ⊓ L.cover i : Opens M))
    (w : Fin (((d' + 1 - q) + (d' + 1 - (p + 1))) + 1) → Fin (d' + 1) → ℂ) :
    ((ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar
      (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
        (show ((p + 1) + q) + ((d' + 1 - q) + (d' + 1 - (p + 1))) = 2 * (d' + 1) by omega)
        (β.localForm i).1)).1 y w =
      (-((-1 : ℂ) ^ (p + q))) *
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
          (show (p + q) + (((d' + 1 - q) + (d' + 1 - (p + 1))) + 1) = 2 * (d' + 1) by omega)
          ((delBundleAdj L hσ p q β).localForm i).1).1 y w := by
  let l : ℕ := (d' + 1 - q) + (d' + 1 - (p + 1))
  have hkl1 : ((p + 1) + q) + l = 2 * (d' + 1) := by omega
  have hkl2 : (p + q) + (l + 1) = 2 * (d' + 1) := by omega
  have hδeq := delBundleAdj_localForm_coe hσ hp1 hq (rfl : l = _) β i
  have hform : complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl2
      ((delBundleAdj L hσ p q β).localForm i).1 =
      -((-1 : ℂ) ^ (l + 1) • (ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar
        (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1)) := by
    rw [hδeq, LinearMap.map_neg, complexHodgeStar_complexHodgeStar _
      (show (l + 1) + (p + q) = 2 * (d' + 1) by omega) hkl2]
  let wy : Fin (l + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y := w
  have hpt := congrArg (fun θ : SmoothForm _ _ ℂ (l + 1) ↦ θ.1 y wy) hform
  change (complexHodgeStar _ hkl2 _).1 y wy =
    -((-1 : ℂ) ^ (l + 1) * ((ofComplexManifold _ _).delBar _).1 y wy) at hpt
  let dval : ℂ := ((ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar
    (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1)).1 y wy
  rw [hpt, neg_one_pow_eq_of_add_eq_two_mul (show (l + 1) + (p + q) = 2 * (d' + 1) by omega)]
  change dval = -((-1 : ℂ) ^ (p + q)) * -((-1 : ℂ) ^ (p + q) * dval)
  linear_combination -dval * neg_one_pow_sq (p + q)

private lemma delAdjLocalForm_term2 {p q : ℕ} (hp1 : p + 1 ≤ d' + 1) (hq : q ≤ d' + 1)
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ (p + 1) q)
    (i : L.ι) (y : (⊤ ⊓ L.cover i : Opens M)) (v : Fin (2 * (d' + 1)) → Fin (d' + 1) → ℂ) :
    ((-1 : ℝ) ^ (p + q) : ℝ) •
      (SmoothForm.wedgeWith mulℂ
        (conjForm (smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1))
        ((ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar
          (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
            (show ((p + 1) + q) + ((d' + 1 - q) + (d' + 1 - (p + 1))) = 2 * (d' + 1) by omega)
            (β.localForm i).1))).1 y
      (v ∘ Fin.cast (show (p + q) + (((d' + 1 - q) + (d' + 1 - (p + 1))) + 1) =
        2 * (d' + 1) by omega)) =
      -(bundlePointwiseInner h hσ α (delBundleAdj L hσ p q β) y.1 *
        ((kahlerVolumeForm hσ).1 y.1 v : ℂ)) := by
  let l : ℕ := (d' + 1 - q) + (d' + 1 - (p + 1))
  have hkl1 : ((p + 1) + q) + l = 2 * (d' + 1) := by omega
  have hkl2 : (p + q) + (l + 1) = 2 * (d' + 1) := by omega
  let wα := smulSmoothForm (weightFun h i) (smooth_weightFun h i) (α.localForm i).1
  let sβ := complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 (β.localForm i).1
  have hw2 := wedgeC_compat_eval (conjForm wα) ((ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar sβ)
    (conjForm (α.localForm i).1)
    (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl2
      ((delBundleAdj L hσ p q β).localForm i).1) y y
    (weightFun h i y) (-((-1 : ℂ) ^ (p + q))) (v ∘ Fin.cast hkl2)
    (fun u ↦ by
      let uy : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y := u
      change (conjForm wα).1 y uy = weightFun h i y * (conjForm (α.localForm i).1).1 y uy
      dsimp only [wα]; rw [conjForm_apply, conjForm_apply, smulSmoothForm_apply, map_mul]
      dsimp only [weightFun]; rw [Complex.conj_ofReal])
    (fun w ↦ delAdjLocalForm_star_delBar hσ hp1 hq β i y w)
  have hsq : (((-1 : ℝ) ^ (p + q) : ℝ) : ℂ) * (weightFun h i y * -((-1 : ℂ) ^ (p + q))) =
      -(weightFun h i y) := by
    push_cast; linear_combination -weightFun h i y * neg_one_pow_sq (p + q)
  rw [Complex.real_smul]
  exact ((congrArg ((((-1 : ℝ) ^ (p + q) : ℝ) : ℂ) * ·) hw2).trans
    ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) hsq).trans (neg_mul _ _)))).trans
    (congrArg Neg.neg (wedgeC_bundleInner_vol h hσ hkl2 α (delBundleAdj L hσ p q β) y v))

private lemma delAdjLocalForm_mextDeriv {p q : ℕ} (hp1 : p + 1 ≤ d' + 1) (hq : q ≤ d' + 1)
    (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ (p + 1) q) (i : L.ι)
    (y : (⊤ ⊓ L.cover i : Opens M))
    (v : Fin (2 * (d' + 1)) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y) :
    (mextDerivₗ 𝓘(ℝ, Fin (d' + 1) → ℂ) (2 * d' + 1) (delAdjLocalForm h hσ hp1 hq α β i)).1 y v =
      (bundlePointwiseInner h hσ (BundleDolbeaultForm.delBundle h ⊤ p q α) β y.1 -
        bundlePointwiseInner h hσ α (delBundleAdj L hσ p q β) y.1) *
        ((kahlerVolumeForm hσ).1 y.1 v : ℂ) := by
  let l : ℕ := (d' + 1 - q) + (d' + 1 - (p + 1))
  have hkl_top : (p + q) + l = 2 * d' + 1 := by omega
  have hkl1 : ((p + 1) + q) + l = 2 * (d' + 1) := by omega
  have hwαT := smulSmoothForm_isOfType (weightFun h i) (smooth_weightFun h i)
    (((ofComplexManifold (Fin (d' + 1) → ℂ) _).mem_typeForms p q _).mp (α.localForm i).2)
  have hsβT := complexHodgeStar_isOfType (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl1 hp1 hq
    (((ofComplexManifold (Fin (d' + 1) → ℂ) _).mem_typeForms (p + 1) q _).mp (β.localForm i).2)
  have hξT : (delAdjLocalForm h hσ hp1 hq α β i).IsOfType
      (ofComplexManifold (Fin (d' + 1) → ℂ) _) (d' + 1) d' :=
    (isOfType_congr_pq ((conjForm_isOfType hwαT).wedgeWith mulℂ_smul_left mulℂ_smul_right hsβT)
      (by omega) (by omega)).cast hkl_top
  have hd_eq : mextDerivₗ 𝓘(ℝ, Fin (d' + 1) → ℂ) (2 * d' + 1)
        (delAdjLocalForm h hσ hp1 hq α β i) =
      (ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar (delAdjLocalForm h hσ hp1 hq α β i) := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
      smoothForm_isOfType_eq_zero_of_lt hξT.del (Or.inl (by omega)), zero_add]
  have hpt := congrArg (fun θ : SmoothForm _ _ ℂ (2 * (d' + 1)) ↦ θ.1 y v)
    (hd_eq.trans (delBar_cast_wedgeC hkl_top (conjForm_isOfType hwαT) hsβT))
  change _ = (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
      (show (p + q) + 1 + l = 2 * (d' + 1) by omega) _).1 y v +
    ((-1 : ℝ) ^ (p + q) : ℝ) • (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
      (show (p + q) + (l + 1) = 2 * (d' + 1) by omega) _).1 y v at hpt
  rw [SmoothForm.cast_apply, SmoothForm.cast_apply] at hpt
  exact hpt.trans ((congrArg₂ (· + ·) (delAdjLocalForm_term1 h hσ hkl1 α β i y v)
    (delAdjLocalForm_term2 h hσ hp1 hq α β i y v)).trans (by ring))

private lemma delBarBundle_adjoint_succ [CompactSpace M] [T2Space M] {p q : ℕ} (hp : p ≤ d' + 1)
    (hq1 : q + 1 ≤ d' + 1) (α : BundleDolbeaultForm L ⊤ p q)
    (β : BundleDolbeaultForm L ⊤ p (q + 1)) :
    bundleL2Inner h hσ (BundleDolbeaultForm.delBarBundle L ⊤ p q α) β =
      bundleL2Inner h hσ α (delBarBundleAdj h hσ p q β) :=
  bundleL2Inner_eq_of_mextDeriv_eq h hσ (BundleDolbeaultForm.delBarBundle L ⊤ p q α) β α
    (delBarBundleAdj h hσ p q β)
    (glueSmoothForm (delBarAdjLocalForm h hσ hp hq1 α β)
      (delBarAdjLocalForm_compat h hσ hp hq1 α β)) fun x v ↦ by
    rcases L.exists_mem_cover x with ⟨i, hi⟩
    let y : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
    exact (mextDerivₗ_glueSmoothForm_apply (delBarAdjLocalForm h hσ hp hq1 α β)
      (delBarAdjLocalForm_compat h hσ hp hq1 α β) i y v).trans
      (delBarAdjLocalForm_mextDeriv h hσ hp hq1 α β i y v)

private lemma delBundle_adjoint_succ [CompactSpace M] [T2Space M] {p q : ℕ} (hp1 : p + 1 ≤ d' + 1)
    (hq : q ≤ d' + 1) (α : BundleDolbeaultForm L ⊤ p q) (β : BundleDolbeaultForm L ⊤ (p + 1) q) :
    bundleL2Inner h hσ (BundleDolbeaultForm.delBundle h ⊤ p q α) β =
      bundleL2Inner h hσ α (delBundleAdj L hσ p q β) :=
  bundleL2Inner_eq_of_mextDeriv_eq h hσ (BundleDolbeaultForm.delBundle h ⊤ p q α) β α
    (delBundleAdj L hσ p q β)
    (glueSmoothForm (delAdjLocalForm h hσ hp1 hq α β)
      (delAdjLocalForm_compat h hσ hp1 hq α β)) fun x v ↦ by
    rcases L.exists_mem_cover x with ⟨i, hi⟩
    let y : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
    exact (mextDerivₗ_glueSmoothForm_apply (delAdjLocalForm h hσ hp1 hq α β)
      (delAdjLocalForm_compat h hσ hp1 hq α β) i y v).trans
      (delAdjLocalForm_mextDeriv h hσ hp1 hq α β i y v)

end StokesAdjointness

section GlobalAdjoints

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] [CompactSpace M] [T2Space M]
  {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
  {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))

/-- **`∂̄_L^*` is the global `L²` formal adjoint of `∂̄_L`**: on a compact Hausdorff Kähler
manifold, `⟪∂̄_L α, β⟫_{L²} = ⟪α, ∂̄_L^* β⟫_{L²}`. -/
theorem delBarBundle_adjoint (p q : ℕ) (α : BundleDolbeaultForm L ⊤ p q)
    (β : BundleDolbeaultForm L ⊤ p (q + 1)) :
    bundleL2Inner h hσ (BundleDolbeaultForm.delBarBundle L ⊤ p q α) β =
      bundleL2Inner h hσ α (delBarBundleAdj h hσ p q β) := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · cases d with | zero => omega | succ d' => exact delBarBundle_adjoint_succ h hσ hbd.1 hbd.2 α β
  · have hβ : β = 0 := bundleDolbeaultForm_eq_zero_of_lt β (by omega)
    subst hβ; rw [LinearMap.map_zero, bundleL2Inner_zero_right, bundleL2Inner_zero_right]

/-- **`(D'_L)^*` is the global `L²` formal adjoint of `D'_L`**: on a compact Hausdorff Kähler
manifold, `⟪D'_L α, β⟫_{L²} = ⟪α, (D'_L)^* β⟫_{L²}`. -/
theorem delBundle_adjoint (p q : ℕ) (α : BundleDolbeaultForm L ⊤ p q)
    (β : BundleDolbeaultForm L ⊤ (p + 1) q) :
    bundleL2Inner h hσ (BundleDolbeaultForm.delBundle h ⊤ p q α) β =
      bundleL2Inner h hσ α (delBundleAdj L hσ p q β) := by
  by_cases hbd : p + 1 ≤ d ∧ q ≤ d
  · cases d with | zero => omega | succ d' => exact delBundle_adjoint_succ h hσ hbd.1 hbd.2 α β
  · have hβ : β = 0 := bundleDolbeaultForm_eq_zero_of_lt β (by omega)
    subst hβ; rw [LinearMap.map_zero, bundleL2Inner_zero_right, bundleL2Inner_zero_right]

end GlobalAdjoints

end AlgebraicGeometry.Kollar
