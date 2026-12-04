module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BVectorGeometry
public import PaperLib.Analysis.MicrolocalRadialPropagation.CosphereBundle

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Boundary.Basic

/-!
# $\mathrm{b}$-Vector Field Symbols, Local Gram Frames, and Interior Cosphere Brackets

Constructs the order-$1$ smooth $\mathrm{b}$-principal symbol of smooth real and complex
$\mathrm{b}$-vector fields on `UnitTangentBundle n X`, together with the local Gram-matrix
frame calculus and the chart-independent interior cosphere $\mathrm{b}$-Poisson bracket
`intBracket`.

## Main declarations

- `Microlocal.realBVectorFieldSymbol`, `Microlocal.bVectorFieldSymbol`: order-$1$ smooth
  $\mathrm{b}$-principal symbols of real and complex $\mathrm{b}$-vector fields on
  `UnitTangentBundle n X`, with homogeneity, additivity, and $C^\infty$-module laws.
- `Microlocal.gramOp`, `Microlocal.eucAdj`: local Euclidean Gram operator and adjoint for smooth
  frames on `TangentBundle (𝓡∂ (n + 1)) X`.
- `Microlocal.intLift`, `Microlocal.intCovector`, `Microlocal.intBracket`: interior chart covector
  lift, chart-smoothness (`contMDiffAt_intBracket`), and symplectic chart independence
  (`intBracket_indep`).

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: local chart $\mathrm{b}$-symbol
  and interior symplectic Poisson bracket scaffolding for `Microlocal.melrose_bCalculus_exists`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace Microlocal

universe u

/-! ### Section 1: $\mathrm{b}$-Vector Field Principal Symbols -/

section VectorFieldSymbols

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Order-$1$ smooth $\mathrm{b}$-principal symbol of a real $\mathrm{b}$-vector field $\delta$:
$\sigma_{\mathrm{b}, 1}(\delta)(x, v) = i \langle v, W_\delta(x) \rangle_g$. -/
def realBVectorFieldSymbol (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) :
    C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun q ↦ Complex.I *
      (⟪q.toTangent.2, realBVectorFieldSection c hρ δ hδ q.proj⟫_ℝ : ℂ), by
    have h1 : ContMDiff (𝓡∂ (2 * n + 1)) (𝓡∂ (n + 1)).tangent ∞
        (UnitTangentBundle.toTangent (n := n) (X := X)) :=
      UnitTangentBundle.contMDiff_toTangent
    have h2 : ContMDiff (𝓡∂ (2 * n + 1)) (𝓡∂ (n + 1)).tangent ∞
        (fun q : UnitTangentBundle n X ↦
          T% (realBVectorFieldSection c hρ δ hδ) q.proj) :=
      (contMDiff_realBVectorFieldSection c hρ δ hδ).comp UnitTangentBundle.contMDiff_proj
    have hinner : ContMDiff (𝓡∂ (2 * n + 1)) 𝓘(ℝ) ∞
        (fun q : UnitTangentBundle n X ↦
          ⟪q.toTangent.2, realBVectorFieldSection c hρ δ hδ q.proj⟫_ℝ) :=
      h1.inner_bundle h2
    exact contMDiff_const.mul (Complex.ofRealCLM.contDiff.contMDiff.comp hinner)⟩

@[simp] lemma realBVectorFieldSymbol_apply (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (q : UnitTangentBundle n X) :
    realBVectorFieldSymbol c hρ δ hδ q =
      Complex.I * (⟪q.toTangent.2, realBVectorFieldSection c hρ δ hδ q.proj⟫_ℝ : ℂ) := rfl

lemma homogExt_realBVectorFieldSymbol (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) {p : TangentBundle (𝓡∂ (n + 1)) X} (hp : p.2 ≠ 0) :
    UnitTangentBundle.homogExt 1 (realBVectorFieldSymbol c hρ δ hδ) p =
      Complex.I * (⟪p.2, realBVectorFieldSection c hρ δ hδ p.1⟫_ℝ : ℂ) := by
  have hnorm : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  change ((‖p.2‖ ^ (1 : ℝ) : ℝ) : ℂ) *
      realBVectorFieldSymbol c hρ δ hδ (UnitTangentBundle.normalizeTangent p) = _
  rw [realBVectorFieldSymbol_apply, Real.rpow_one,
    UnitTangentBundle.normalizeTangent_proj, UnitTangentBundle.normalizeTangent_toTangent_of_ne hp]
  change ((‖p.2‖ : ℝ) : ℂ) *
      (Complex.I * (⟪‖p.2‖⁻¹ • p.2, realBVectorFieldSection c hρ δ hδ p.1⟫_ℝ : ℂ)) = _
  rw [real_inner_smul_left, Complex.ofReal_mul]
  have hc : ((‖p.2‖ : ℝ) : ℂ) * ((‖p.2‖⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hnorm, Complex.ofReal_one]
  calc ((‖p.2‖ : ℝ) : ℂ) *
        (Complex.I * (((‖p.2‖⁻¹ : ℝ) : ℂ) *
          (⟪p.2, realBVectorFieldSection c hρ δ hδ p.1⟫_ℝ : ℂ)))
      = (((‖p.2‖ : ℝ) : ℂ) * ((‖p.2‖⁻¹ : ℝ) : ℂ)) *
          (Complex.I * (⟪p.2, realBVectorFieldSection c hρ δ hδ p.1⟫_ℝ : ℂ)) := by ring
    _ = Complex.I * (⟪p.2, realBVectorFieldSection c hρ δ hδ p.1⟫_ℝ : ℂ) := by
        rw [hc, one_mul]

/-- Order-$1$ smooth $\mathrm{b}$-principal symbol of a complex $\mathrm{b}$-vector field $V$:
$\sigma_{\mathrm{b}, 1}(V) = \sigma_{\mathrm{b}, 1}(V_{\mathrm{re}}) +
i \sigma_{\mathrm{b}, 1}(V_{\mathrm{im}})$. -/
def bVectorFieldSymbol (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  realBVectorFieldSymbol c hρ V.re (isRealBVectorField_re hV) +
    Complex.I • realBVectorFieldSymbol c hρ V.im (isRealBVectorField_im hV)

@[simp] lemma bVectorFieldSymbol_apply (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (q : UnitTangentBundle n X) :
    bVectorFieldSymbol c hρ V hV q =
      realBVectorFieldSymbol c hρ V.re (isRealBVectorField_re hV) q +
        Complex.I * realBVectorFieldSymbol c hρ V.im (isRealBVectorField_im hV) q := by
  simp [bVectorFieldSymbol]

lemma homogExt_bVectorFieldSymbol (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    {p : TangentBundle (𝓡∂ (n + 1)) X} :
    UnitTangentBundle.homogExt 1 (bVectorFieldSymbol c hρ V hV) p =
      UnitTangentBundle.homogExt 1
          (realBVectorFieldSymbol c hρ V.re (isRealBVectorField_re hV)) p +
        Complex.I * UnitTangentBundle.homogExt 1
          (realBVectorFieldSymbol c hρ V.im (isRealBVectorField_im hV)) p := by
  change ((‖p.2‖ ^ (1 : ℝ) : ℝ) : ℂ) *
      bVectorFieldSymbol c hρ V hV (UnitTangentBundle.normalizeTangent p) =
    ((‖p.2‖ ^ (1 : ℝ) : ℝ) : ℂ) *
      realBVectorFieldSymbol c hρ V.re (isRealBVectorField_re hV)
        (UnitTangentBundle.normalizeTangent p) +
    Complex.I * (((‖p.2‖ ^ (1 : ℝ) : ℝ) : ℂ) *
      realBVectorFieldSymbol c hρ V.im (isRealBVectorField_im hV)
        (UnitTangentBundle.normalizeTangent p))
  rw [bVectorFieldSymbol_apply]
  ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma realDerivationVectorField_zero (x : X) :
    realDerivationVectorField (n := n) (X := X) 0 x = 0 := by
  apply (boundaryPointDerivationEquivTangentSpace x).symm.injective
  rw [map_zero]
  change (boundaryPointDerivationEquivTangentSpace x).symm
      (boundaryPointDerivationEquivTangentSpace x (Derivation.evalAt x 0)) = 0
  rw [LinearEquiv.symm_apply_apply]
  ext f
  rfl

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma realDerivationVectorField_add
    (δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (x : X) :
    realDerivationVectorField (δ₁ + δ₂) x =
      realDerivationVectorField δ₁ x + realDerivationVectorField δ₂ x := by
  apply (boundaryPointDerivationEquivTangentSpace x).symm.injective
  rw [map_add]
  change (boundaryPointDerivationEquivTangentSpace x).symm
      (boundaryPointDerivationEquivTangentSpace x (Derivation.evalAt x (δ₁ + δ₂))) =
    (boundaryPointDerivationEquivTangentSpace x).symm
      (boundaryPointDerivationEquivTangentSpace x (Derivation.evalAt x δ₁)) +
    (boundaryPointDerivationEquivTangentSpace x).symm
      (boundaryPointDerivationEquivTangentSpace x (Derivation.evalAt x δ₂))
  simp only [LinearEquiv.symm_apply_apply]
  ext f
  rfl

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma realDerivationVectorField_smul_fun (g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (x : X) :
    realDerivationVectorField (g • δ) x = g x • realDerivationVectorField δ x := by
  apply (boundaryPointDerivationEquivTangentSpace x).symm.injective
  rw [map_smul]
  change (boundaryPointDerivationEquivTangentSpace x).symm
      (boundaryPointDerivationEquivTangentSpace x (Derivation.evalAt x (g • δ))) =
    g x • (boundaryPointDerivationEquivTangentSpace x).symm
      (boundaryPointDerivationEquivTangentSpace x (Derivation.evalAt x δ))
  simp only [LinearEquiv.symm_apply_apply]
  ext f
  rfl

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma realBVectorFieldSection_eq_of_eq (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (heq : δ₁ = δ₂) (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂) (x : X) :
    realBVectorFieldSection c hρ δ₁ h₁ x = realBVectorFieldSection c hρ δ₂ h₂ x := by
  subst heq
  rfl

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma realBVectorFieldSection_zero (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (h0 : IsRealBVectorField ρ (0 : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ _)) (x : X) :
    realBVectorFieldSection c hρ 0 h0 x = 0 := by
  refine realBVectorFieldSection_unique hρ
    (contMDiff_realBVectorFieldSection c hρ 0 h0).continuous
    (contMDiff_zeroSection (n := ∞) ℝ (TangentSpace (𝓡∂ (n + 1))) (IB := 𝓡∂ (n + 1))).continuous
    (fun y hy ↦ ?_) x
  rw [realBVectorFieldSection_eq_bMapInv c hρ 0 h0 hy, realDerivationVectorField_zero, map_zero]

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma realBVectorFieldSection_add (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂)
    (h12 : IsRealBVectorField ρ (δ₁ + δ₂)) (x : X) :
    realBVectorFieldSection c hρ (δ₁ + δ₂) h12 x =
      realBVectorFieldSection c hρ δ₁ h₁ x + realBVectorFieldSection c hρ δ₂ h₂ x := by
  have hcont_add : Continuous
      (T% (fun y ↦ realBVectorFieldSection c hρ δ₁ h₁ y +
        realBVectorFieldSection c hρ δ₂ h₂ y)) :=
    ((contMDiff_realBVectorFieldSection c hρ δ₁ h₁).add_section
      (contMDiff_realBVectorFieldSection c hρ δ₂ h₂)).continuous
  refine realBVectorFieldSection_unique hρ
    (contMDiff_realBVectorFieldSection c hρ (δ₁ + δ₂) h12).continuous hcont_add
    (fun y hy ↦ ?_) x
  rw [realBVectorFieldSection_eq_bMapInv c hρ (δ₁ + δ₂) h12 hy,
    realBVectorFieldSection_eq_bMapInv c hρ δ₁ h₁ hy,
    realBVectorFieldSection_eq_bMapInv c hρ δ₂ h₂ hy,
    realDerivationVectorField_add, map_add]

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma realBVectorFieldSection_smul_fun (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    {δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (hδ : IsRealBVectorField ρ δ) (hgδ : IsRealBVectorField ρ (g • δ)) (x : X) :
    realBVectorFieldSection c hρ (g • δ) hgδ x =
      g x • realBVectorFieldSection c hρ δ hδ x := by
  have hcont_smul : Continuous
      (T% (fun y ↦ g y • realBVectorFieldSection c hρ δ hδ y)) :=
    (g.contMDiff.smul_section (contMDiff_realBVectorFieldSection c hρ δ hδ)).continuous
  refine realBVectorFieldSection_unique hρ
    (contMDiff_realBVectorFieldSection c hρ (g • δ) hgδ).continuous hcont_smul
    (fun y hy ↦ ?_) x
  rw [realBVectorFieldSection_eq_bMapInv c hρ (g • δ) hgδ hy,
    realBVectorFieldSection_eq_bMapInv c hρ δ hδ hy,
    realDerivationVectorField_smul_fun, map_smul]

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma realBVectorFieldSection_neg (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (hδ : IsRealBVectorField ρ δ) (hneg : IsRealBVectorField ρ (-δ)) (x : X) :
    realBVectorFieldSection c hρ (-δ) hneg x = -realBVectorFieldSection c hρ δ hδ x := by
  have h0_mem : IsRealBVectorField ρ (0 : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ _) :=
    ⟨0, by simp⟩
  have hsum := realBVectorFieldSection_add c hρ hδ hneg
    (by rw [add_neg_cancel]; exact h0_mem) x
  have h0 : realBVectorFieldSection c hρ (δ + -δ)
      (by rw [add_neg_cancel]; exact h0_mem) x = 0 :=
    (realBVectorFieldSection_eq_of_eq c hρ (add_neg_cancel δ) _ h0_mem x).trans
      (realBVectorFieldSection_zero c hρ h0_mem x)
  rw [h0] at hsum
  exact eq_neg_of_add_eq_zero_right hsum.symm

lemma realBVectorFieldSymbol_eq_of_eq (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (heq : δ₁ = δ₂) (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂)
    (q : UnitTangentBundle n X) :
    realBVectorFieldSymbol c hρ δ₁ h₁ q = realBVectorFieldSymbol c hρ δ₂ h₂ q := by
  subst heq
  rfl

lemma bVectorFieldSymbol_zero (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (q : UnitTangentBundle n X) :
    bVectorFieldSymbol c hρ 0 (isBVectorField_zero ρ) q = 0 := by
  have h0_mem : IsRealBVectorField ρ (0 : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ _) :=
    ⟨0, by simp⟩
  have hre : (0 : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _).re = 0 := Derivation.re_zero
  have him : (0 : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _).im = 0 := Derivation.im_zero
  simp only [bVectorFieldSymbol_apply]
  rw [realBVectorFieldSymbol_eq_of_eq c hρ hre _ h0_mem,
    realBVectorFieldSymbol_eq_of_eq c hρ him _ h0_mem]
  simp only [realBVectorFieldSymbol_apply, realBVectorFieldSection_zero c hρ h0_mem,
    inner_zero_right, Complex.ofReal_zero, mul_zero, add_zero]

lemma bVectorFieldSymbol_add (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) (q : UnitTangentBundle n X) :
    bVectorFieldSymbol c hρ (V + W) (isBVectorField_add hV hW) q =
      bVectorFieldSymbol c hρ V hV q + bVectorFieldSymbol c hρ W hW q := by
  have hre_mem : IsRealBVectorField ρ (V.re + W.re) := by
    rw [← Derivation.re_add]; exact isRealBVectorField_re (isBVectorField_add hV hW)
  have him_mem : IsRealBVectorField ρ (V.im + W.im) := by
    rw [← Derivation.im_add]; exact isRealBVectorField_im (isBVectorField_add hV hW)
  simp only [bVectorFieldSymbol_apply]
  rw [realBVectorFieldSymbol_eq_of_eq c hρ (Derivation.re_add V W) _ hre_mem,
    realBVectorFieldSymbol_eq_of_eq c hρ (Derivation.im_add V W) _ him_mem]
  simp only [realBVectorFieldSymbol_apply,
    realBVectorFieldSection_add c hρ (isRealBVectorField_re hV) (isRealBVectorField_re hW) hre_mem,
    realBVectorFieldSection_add c hρ (isRealBVectorField_im hV) (isRealBVectorField_im hW) him_mem,
    inner_add_right, Complex.ofReal_add]
  ring

lemma bVectorFieldSymbol_smul_fun (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) (q : UnitTangentBundle n X) :
    bVectorFieldSymbol c hρ (f • V) (isBVectorField_smul f hV) q =
      f q.proj * bVectorFieldSymbol c hρ V hV q := by
  have hre_eq : (f • V).re = f.re • V.re + -(f.im • V.im) := by
    ext u x
    simp [Derivation.re_apply, Derivation.im_apply, Complex.mul_re, sub_eq_add_neg]
  have him_eq : (f • V).im = f.re • V.im + f.im • V.re := by
    ext u x
    simp [Derivation.re_apply, Derivation.im_apply, Complex.mul_im]
  have hmul : ∀ (g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
      {δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ _},
      IsRealBVectorField ρ δ → IsRealBVectorField ρ (g • δ) := by
    rintro g δ ⟨h, hh⟩
    exact ⟨g * h, by ext x; simp [hh]; ring⟩
  have h1 := hmul f.re (isRealBVectorField_re hV)
  have h2 := hmul f.im (isRealBVectorField_im hV)
  have h2neg : IsRealBVectorField ρ (-(f.im • V.im)) := by
    rcases h2 with ⟨h, hh⟩
    exact ⟨-h, by ext x; simp [hh]⟩
  have h3 := hmul f.re (isRealBVectorField_im hV)
  have h4 := hmul f.im (isRealBVectorField_re hV)
  have hre_mem : IsRealBVectorField ρ (f.re • V.re + -(f.im • V.im)) := by
    rw [← hre_eq]; exact isRealBVectorField_re (isBVectorField_smul f hV)
  have him_mem : IsRealBVectorField ρ (f.re • V.im + f.im • V.re) := by
    rw [← him_eq]; exact isRealBVectorField_im (isBVectorField_smul f hV)
  simp only [bVectorFieldSymbol_apply]
  rw [realBVectorFieldSymbol_eq_of_eq c hρ hre_eq _ hre_mem,
    realBVectorFieldSymbol_eq_of_eq c hρ him_eq _ him_mem]
  simp only [realBVectorFieldSymbol_apply,
    realBVectorFieldSection_add c hρ h1 h2neg hre_mem,
    realBVectorFieldSection_add c hρ h3 h4 him_mem,
    realBVectorFieldSection_neg c hρ h2 h2neg,
    realBVectorFieldSection_smul_fun c hρ f.re (isRealBVectorField_re hV) h1,
    realBVectorFieldSection_smul_fun c hρ f.im (isRealBVectorField_im hV) h2,
    realBVectorFieldSection_smul_fun c hρ f.re (isRealBVectorField_im hV) h3,
    realBVectorFieldSection_smul_fun c hρ f.im (isRealBVectorField_re hV) h4,
    inner_add_right, inner_neg_right, real_inner_smul_right,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  have hf : f q.proj = (f.re q.proj : ℂ) + Complex.I * (f.im q.proj : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im (f q.proj)).symm
  rw [hf]
  ring_nf
  simp [Complex.I_sq]
  ring

end VectorFieldSymbols

/-! ### Section 2: Local Gram Operator, Euclidean Adjoint, and Tangent Bundle Helpers -/

section LocalGram

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Euclidean Gram endomorphism $G_F \in \mathrm{End}(\mathbb{R}^{n + 1})$ associated to a frame
$F : \mathbb{R}^{n + 1} \to T_y X$, characterized by $\langle G_F u, w \rangle =
\langle F u, F w \rangle_g$. -/
def gramOp (y : X) (F : Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y) :
    Euc n →L[ℝ] Euc n :=
  ∑ j : Fin (n + 1),
    ((innerSL ℝ (F (eucBasis n j))).comp F).smulRight (eucBasis n j)

omit [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma gramOp_inner (y : X) (F : Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y)
    (u w : Euc n) :
    ⟪gramOp y F u, w⟫_ℝ = ⟪F u, F w⟫_ℝ := by
  have h1 : ∀ j : Fin (n + 1),
      ⟪gramOp y F u, (eucBasis n j : Euc n)⟫_ℝ = ⟪F u, F (eucBasis n j)⟫_ℝ := by
    intro j
    simp [gramOp, sum_inner, EuclideanSpace.inner_single_right, PiLp.single_apply,
      real_inner_comm]
  calc ⟪gramOp y F u, w⟫_ℝ
      = ⟪gramOp y F u,
          ∑ j : Fin (n + 1), ⟪(eucBasis n j : Euc n), w⟫_ℝ • (eucBasis n j : Euc n)⟫_ℝ := by
        rw [(eucBasis n).sum_repr' w]
    _ = ∑ j : Fin (n + 1), ⟪(eucBasis n j : Euc n), w⟫_ℝ * ⟪F u, F (eucBasis n j)⟫_ℝ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right, h1 j]
    _ = ⟪F u, F (∑ j : Fin (n + 1),
          ⟪(eucBasis n j : Euc n), w⟫_ℝ • (eucBasis n j : Euc n))⟫_ℝ := by
        simp [map_sum, map_smul, inner_sum, real_inner_smul_right]
    _ = ⟪F u, F w⟫_ℝ := by rw [(eucBasis n).sum_repr' w]

lemma isUnit_of_injective_clm {L : Euc n →L[ℝ] Euc n}
    (hinj : Function.Injective L) : IsUnit L := by
  have hbij : Function.Bijective (L : Euc n →ₗ[ℝ] Euc n) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : Euc n ≃ₗ[ℝ] Euc n := LinearEquiv.ofBijective (L : Euc n →ₗ[ℝ] Euc n) hbij
  let Linv : Euc n →L[ℝ] Euc n := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨⟨L, Linv, ?_, ?_⟩, rfl⟩
  · exact ContinuousLinearMap.ext fun u ↦ e.apply_symm_apply u
  · exact ContinuousLinearMap.ext fun u ↦ e.symm_apply_apply u

omit [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma isUnit_gramOp (y : X) {F : Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y}
    (hF : Function.Injective F) : IsUnit (gramOp y F) := by
  refine isUnit_of_injective_clm fun u₁ u₂ hu ↦ ?_
  have hsub : gramOp y F (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
  have h0 : ⟪F (u₁ - u₂), F (u₁ - u₂)⟫_ℝ = 0 := by
    rw [← gramOp_inner y F, hsub, inner_zero_left]
  exact sub_eq_zero.mp (hF ((inner_self_eq_zero.mp h0).trans (map_zero F).symm))

omit [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma gramOp_gramInv_inner (y : X) {F : Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y}
    (hF : Function.Injective F) (ξ w : Euc n) :
    ⟪F (Ring.inverse (gramOp y F) ξ), F w⟫_ℝ = ⟪ξ, w⟫_ℝ := by
  rw [← gramOp_inner y F]
  have hmul : gramOp y F * Ring.inverse (gramOp y F) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_gramOp y hF)
  have happ : gramOp y F (Ring.inverse (gramOp y F) ξ) = ξ :=
    congrArg (fun T : Euc n →L[ℝ] Euc n ↦ T ξ) hmul
  rw [happ]

omit [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma gramOp_eq_sum_basis (y : X) (F : Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y) :
    gramOp y F = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      ⟪F (eucBasis n j), F (eucBasis n k)⟫_ℝ •
        ((innerSL ℝ (eucBasis n k : Euc n)).smulRight (eucBasis n j : Euc n)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [gramOp, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  conv_lhs => rw [← (eucBasis n).sum_repr' u]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, real_inner_smul_right, mul_comm]

lemma contDiffWithinAt_gramOp {b : Euc n → X}
    {F : (z : Euc n) → Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) (b z)}
    {S : Set (Euc n)} {z₀ : Euc n}
    (hF : ∀ j : Fin (n + 1),
      ContMDiffWithinAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)).tangent ∞
        (fun z ↦ (⟨b z, F z (eucBasis n j)⟩ : TangentBundle (𝓡∂ (n + 1)) X)) S z₀) :
    ContDiffWithinAt ℝ ∞ (fun z ↦ gramOp (b z) (F z)) S z₀ := by
  have heq : (fun z ↦ gramOp (b z) (F z)) = fun z ↦
      ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        ⟪F z (eucBasis n j), F z (eucBasis n k)⟫_ℝ •
          ((innerSL ℝ (eucBasis n k : Euc n)).smulRight (eucBasis n j : Euc n)) :=
    funext fun z ↦ gramOp_eq_sum_basis (b z) (F z)
  rw [heq]
  refine ContDiffWithinAt.sum fun j _ ↦ ContDiffWithinAt.sum fun k _ ↦ ?_
  have hjk : ContDiffWithinAt ℝ ∞
      (fun z ↦ ⟪F z (eucBasis n j), F z (eucBasis n k)⟫_ℝ) S z₀ :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp ((hF j).inner_bundle (hF k))
  exact hjk.smul contDiffWithinAt_const

lemma contDiffWithinAt_ringInverse_comp {L : Euc n → (Euc n →L[ℝ] Euc n)}
    {S : Set (Euc n)} {z₀ : Euc n}
    (hL : ContDiffWithinAt ℝ ∞ L S z₀) (hu : IsUnit (L z₀)) :
    ContDiffWithinAt ℝ ∞ (fun z ↦ Ring.inverse (L z)) S z₀ := by
  rcases hu with ⟨u, hu⟩
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (L z₀) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hinv.comp_contDiffWithinAt z₀ hL

/-- Euclidean adjoint of a continuous linear endomorphism of `Euc n`. -/
def eucAdj (L : Euc n →L[ℝ] Euc n) : Euc n →L[ℝ] Euc n :=
  ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
    ⟪(eucBasis n k : Euc n), L (eucBasis n j)⟫_ℝ •
      ((innerSL ℝ (eucBasis n k : Euc n)).smulRight (eucBasis n j : Euc n))

lemma eucAdj_inner (L : Euc n →L[ℝ] Euc n) (ξ w : Euc n) :
    ⟪eucAdj L ξ, w⟫_ℝ = ⟪ξ, L w⟫_ℝ := by
  have h1 : ∀ j : Fin (n + 1),
      ⟪eucAdj L ξ, (eucBasis n j : Euc n)⟫_ℝ = ⟪ξ, L (eucBasis n j)⟫_ℝ := by
    intro j
    have hbasis : ∀ i : Fin (n + 1),
        ⟪(eucBasis n i : Euc n), (eucBasis n j : Euc n)⟫_ℝ = if i = j then 1 else 0 := by
      intro i
      simp [EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm]
    simp only [eucAdj, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, sum_inner, real_inner_smul_left, hbasis, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [← (eucBasis n).sum_repr' ξ]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, mul_comm]
  calc ⟪eucAdj L ξ, w⟫_ℝ
      = ⟪eucAdj L ξ,
          ∑ j : Fin (n + 1), ⟪(eucBasis n j : Euc n), w⟫_ℝ • (eucBasis n j : Euc n)⟫_ℝ := by
        rw [(eucBasis n).sum_repr' w]
    _ = ∑ j : Fin (n + 1), ⟪(eucBasis n j : Euc n), w⟫_ℝ * ⟪ξ, L (eucBasis n j)⟫_ℝ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right, h1 j]
    _ = ⟪ξ, L (∑ j : Fin (n + 1),
          ⟪(eucBasis n j : Euc n), w⟫_ℝ • (eucBasis n j : Euc n))⟫_ℝ := by
        simp [map_sum, map_smul, inner_sum, real_inner_smul_right]
    _ = ⟪ξ, L w⟫_ℝ := by rw [(eucBasis n).sum_repr' w]

lemma isUnit_eucAdj {L : Euc n →L[ℝ] Euc n} (hL : IsUnit L) :
    IsUnit (eucAdj L) := by
  rcases hL with ⟨u, rfl⟩
  refine isUnit_of_injective_clm fun ξ₁ ξ₂ h ↦ ?_
  apply ext_inner_right ℝ
  intro w
  have hu : (u : Euc n →L[ℝ] Euc n) ((↑u⁻¹ : Euc n →L[ℝ] Euc n) w) = w :=
    congrArg (fun T : Euc n →L[ℝ] Euc n ↦ T w) u.mul_inv
  rw [← hu, ← eucAdj_inner, h, eucAdj_inner]

lemma contDiffAt_eucAdj {L : Euc n → (Euc n →L[ℝ] Euc n)} {z₀ : Euc n}
    (hL : ∀ j : Fin (n + 1), ContDiffAt ℝ ∞ (fun z ↦ L z (eucBasis n j)) z₀) :
    ContDiffAt ℝ ∞ (fun z ↦ eucAdj (L z)) z₀ := by
  refine ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ?_
  exact (contDiffAt_const.inner ℝ (hL j)).smul contDiffAt_const

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The nonzero tangent locus $\{p \in TX \mid p_2 \ne 0\}$ is a neighborhood of each of its
points. -/
lemma tangent_ne_zero_mem_nhds {p₀ : TangentBundle (𝓡∂ (n + 1)) X} (hp₀ : p₀.2 ≠ 0) :
    {p : TangentBundle (𝓡∂ (n + 1)) X | p.2 ≠ 0} ∈ 𝓝 p₀ := by
  let trp := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) p₀.1
  have hsrc : p₀ ∈ trp.source := by
    rw [trp.mem_source]; exact mem_baseSet_trivializationAt _ _ _
  have hcont : ContinuousAt (fun q ↦ (trp q).2) p₀ :=
    continuous_snd.continuousAt.comp
      (trp.continuousOn.continuousAt (trp.open_source.mem_nhds hsrc))
  have hne2 : (trp p₀).2 ≠ 0 := by
    intro h0
    have h1 := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) trp
      (mem_baseSet_trivializationAt _ _ _) p₀.2
    rw [h0] at h1
    have h2 := trp.symmL_continuousLinearMapAt (R := ℝ) (mem_baseSet_trivializationAt _ _ _) p₀.2
    rw [h1, map_zero] at h2
    exact hp₀ h2.symm
  filter_upwards [trp.open_source.mem_nhds hsrc,
    hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hne2)] with q hqsrc hqne2
  intro hq0
  have hqbase : q.1 ∈ trp.baseSet := by rwa [← trp.mem_source]
  have h1 := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) trp hqbase q.2
  rw [hq0, map_zero] at h1
  have hq_eq : q = ⟨q.1, 0⟩ := TotalSpace.ext rfl (heq_of_eq hq0)
  rw [hq_eq] at hqne2
  exact hqne2 h1.symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- Extensionality in `TangentBundle (𝓡∂ (n + 1)) X` from equality of base points and equality of
Riemannian inner products after fiber transport. -/
lemma totalSpace_ext_inner {y₁ y₂ : X} {v₁ : TangentSpace (𝓡∂ (n + 1)) y₁}
    {v₂ : TangentSpace (𝓡∂ (n + 1)) y₂} (hbase : y₁ = y₂)
    (hinner : ∀ v : TangentSpace (𝓡∂ (n + 1)) y₂,
      ⟪v₁, cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hbase.symm) v⟫_ℝ = ⟪v₂, v⟫_ℝ) :
    (⟨y₁, v₁⟩ : TangentBundle (𝓡∂ (n + 1)) X) = ⟨y₂, v₂⟩ := by
  subst hbase
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  exact ext_inner_right ℝ hinner

omit [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- If a linear-in-fiber lift maps `(z, ξ)` to a unit tangent vector `q.toTangent`, then `ξ ≠ 0`. -/
lemma covector_ne_zero_of_lift_eq {lift : Euc n × Euc n → TangentBundle (𝓡∂ (n + 1)) X}
    {z ξ : Euc n} {q : UnitTangentBundle n X}
    (hlift : lift (z, ξ) = q.toTangent) (hzero : (lift (z, 0)).2 = 0) : ξ ≠ 0 := by
  intro h0
  rw [h0] at hlift
  have hnorm : ‖(lift (z, 0)).2‖ = 1 := by
    rw [hlift]
    exact q.norm_eq_one
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

end LocalGram

/-! ### Section 3: Interior Chart Covector Lift and Symplectic Invariance -/

section InteriorBracket

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Local tangent frame in the extended chart around `x₀`. -/
def intFrame (x₀ : X) (z : Euc n) :
    Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) ((extChartAt (𝓡∂ (n + 1)) x₀).symm z) :=
  (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL ℝ
    ((extChartAt (𝓡∂ (n + 1)) x₀).symm z)

/-- Coordinate representation of `bMap c` in the extended chart around `x₀`. -/
def intBMap (c : RhoCollar ρ) (x₀ : X) (z : Euc n) : Euc n →L[ℝ] Euc n :=
  ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt ℝ
    ((extChartAt (𝓡∂ (n + 1)) x₀).symm z)).comp
    ((bMap c ((extChartAt (𝓡∂ (n + 1)) x₀).symm z)).comp (intFrame x₀ z))

/-- Symplectic covector-to-$\mathrm{b}$-tangent lift in the interior chart around `x₀`. -/
def intLift (c : RhoCollar ρ) (x₀ : X) (p : Euc n × Euc n) :
    TangentBundle (𝓡∂ (n + 1)) X :=
  ⟨(extChartAt (𝓡∂ (n + 1)) x₀).symm p.1,
    intFrame x₀ p.1
      (Ring.inverse (gramOp ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.1) (intFrame x₀ p.1))
        (eucAdj (intBMap c x₀ p.1) p.2))⟩

/-- Inverse interior-chart covector map `UnitTangentBundle n X → Euc n`. -/
def intCovector (c : RhoCollar ρ) (x₀ : X) (q : UnitTangentBundle n X) : Euc n :=
  ∑ j : Fin (n + 1),
    ⟪q.toTangent.2, bMapInv c q.proj
      ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL ℝ q.proj
        (eucBasis n j))⟫_ℝ •
      (eucBasis n j : Euc n)

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma extChartAt_source_mem_nhds_local (x₀ y : X)
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    (extChartAt (𝓡∂ (n + 1)) x₀).source ∈ 𝓝 y := by
  rw [extChartAt_source] at hy ⊢
  exact (chartAt (EuclideanHalfSpace (n + 1)) x₀).open_source.mem_nhds hy

omit [T2Space X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma intFrame_injective (x₀ : X) {z : Euc n}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) :
    Function.Injective (intFrame x₀ z) := by
  have hy : (extChartAt (𝓡∂ (n + 1)) x₀).symm z ∈
      (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡∂ (n + 1)) x₀).map_target hz
  intro u₁ u₂ hu
  have h1 := (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt_symmL
    (R := ℝ) hy u₁
  have h2 := (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt_symmL
    (R := ℝ) hy u₂
  rw [← h1, ← h2]
  exact congrArg _ hu

omit [T2Space X] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma intLift_inner (c : RhoCollar ρ) (x₀ : X) {p : Euc n × Euc n}
    (hp : p.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (v : TangentSpace (𝓡∂ (n + 1)) ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.1)) :
    ⟪(intLift c x₀ p).2, v⟫_ℝ =
      ⟪p.2, (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt ℝ
        ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.1)
        (bMap c ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.1) v)⟫_ℝ := by
  let y := (extChartAt (𝓡∂ (n + 1)) x₀).symm p.1
  have hy : y ∈ (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).baseSet := by
    simpa [y, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡∂ (n + 1)) x₀).map_target hp
  let w := (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt ℝ y v
  have hv : v = intFrame x₀ p.1 w :=
    ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL_continuousLinearMapAt
      hy v).symm
  calc ⟪(intLift c x₀ p).2, v⟫_ℝ
      = ⟪intFrame x₀ p.1 (Ring.inverse (gramOp y (intFrame x₀ p.1))
            (eucAdj (intBMap c x₀ p.1) p.2)), intFrame x₀ p.1 w⟫_ℝ := by
        conv_lhs => rw [hv]
        rfl
    _ = ⟪eucAdj (intBMap c x₀ p.1) p.2, w⟫_ℝ :=
        gramOp_gramInv_inner y (intFrame_injective x₀ hp) _ _
    _ = ⟪p.2, intBMap c x₀ p.1 w⟫_ℝ := eucAdj_inner _ _ _
    _ = ⟪p.2, (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt ℝ y
          (bMap c y v)⟫_ℝ := by
        simp only [intBMap, ContinuousLinearMap.comp_apply, ← hv]
        rfl

omit [T2Space X] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma intCovector_inner (c : RhoCollar ρ) (x₀ : X) (q : UnitTangentBundle n X)
    (w : Euc n) :
    ⟪intCovector c x₀ q, w⟫_ℝ =
      ⟪q.toTangent.2, bMapInv c q.proj
        ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL ℝ q.proj w)⟫_ℝ := by
  have h1 : ∀ j : Fin (n + 1),
      ⟪intCovector c x₀ q, (eucBasis n j : Euc n)⟫_ℝ =
        ⟪q.toTangent.2, bMapInv c q.proj
          ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL ℝ q.proj
            (eucBasis n j))⟫_ℝ := by
    intro j
    simp [intCovector, sum_inner, EuclideanSpace.inner_single_right, PiLp.single_apply]
  calc ⟪intCovector c x₀ q, w⟫_ℝ
      = ⟪intCovector c x₀ q,
          ∑ j : Fin (n + 1), ⟪(eucBasis n j : Euc n), w⟫_ℝ • (eucBasis n j : Euc n)⟫_ℝ := by
        rw [(eucBasis n).sum_repr' w]
    _ = ∑ j : Fin (n + 1), ⟪(eucBasis n j : Euc n), w⟫_ℝ *
          ⟪q.toTangent.2, bMapInv c q.proj
            ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL ℝ q.proj
              (eucBasis n j))⟫_ℝ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right, h1 j]
    _ = ⟪q.toTangent.2, bMapInv c q.proj
          ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL ℝ q.proj
            (∑ j : Fin (n + 1),
              ⟪(eucBasis n j : Euc n), w⟫_ℝ • (eucBasis n j : Euc n)))⟫_ℝ := by
        simp [map_sum, map_smul, inner_sum, real_inner_smul_right]
    _ = ⟪q.toTangent.2, bMapInv c q.proj
          ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL ℝ q.proj w)⟫_ℝ := by
        rw [(eucBasis n).sum_repr' w]

omit [T2Space X] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma intLift_intCovector (c : RhoCollar ρ) (x₀ : X) {q : UnitTangentBundle n X}
    (hq : q.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) (hpos : 0 < ρ q.proj) :
    intLift c x₀ (extChartAt (𝓡∂ (n + 1)) x₀ q.proj, intCovector c x₀ q) = q.toTangent := by
  have hbase : (extChartAt (𝓡∂ (n + 1)) x₀).symm (extChartAt (𝓡∂ (n + 1)) x₀ q.proj) = q.proj :=
    (extChartAt (𝓡∂ (n + 1)) x₀).left_inv hq
  have htgt : extChartAt (𝓡∂ (n + 1)) x₀ q.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target :=
    (extChartAt (𝓡∂ (n + 1)) x₀).map_source hq
  have hy_triv : q.proj ∈
      (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq
  change (⟨(extChartAt (𝓡∂ (n + 1)) x₀).symm (extChartAt (𝓡∂ (n + 1)) x₀ q.proj),
      (intLift c x₀ (extChartAt (𝓡∂ (n + 1)) x₀ q.proj, intCovector c x₀ q)).2⟩ :
      TangentBundle (𝓡∂ (n + 1)) X) = ⟨q.proj, q.toTangent.2⟩
  refine totalSpace_ext_inner hbase fun v ↦ (intLift_inner c x₀ htgt _).trans ?_
  have htr : ∀ (y : X) (hy : y = q.proj),
      (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt ℝ y
        (bMap c y (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hy.symm) v)) =
      (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt ℝ q.proj
        (bMap c q.proj v) := by
    rintro _ rfl
    rfl
  rw [htr _ hbase, intCovector_inner,
    (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL_continuousLinearMapAt
      hy_triv (bMap c q.proj v)]
  have hinv := congrArg (fun T : _ →L[ℝ] _ ↦ T v) (bMapInv_comp_bMap c hpos)
  simpa using congrArg (fun u ↦ ⟪q.toTangent.2, u⟫_ℝ) hinv

omit [T2Space X] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma intLift_snd_ne_zero (c : RhoCollar ρ) (x₀ : X) {p : Euc n × Euc n}
    (hp : p.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.1)) (hξ : p.2 ≠ 0) :
    (intLift c x₀ p).2 ≠ 0 := by
  intro h0
  have hy : (extChartAt (𝓡∂ (n + 1)) x₀).symm p.1 ∈
      (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡∂ (n + 1)) x₀).map_target hp
  have hzero : ∀ w : Euc n, ⟪p.2, w⟫_ℝ = 0 := by
    intro w
    have h1 := intLift_inner c x₀ hp
      (bMapInv c ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.1) (intFrame x₀ p.1 w))
    have h0' : ⟪(intLift c x₀ p).2,
        bMapInv c ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.1) (intFrame x₀ p.1 w)⟫_ℝ = 0 := by
      rw [h0]
      exact inner_zero_left _
    rw [h0'] at h1
    have hbb := congrArg (fun T : _ →L[ℝ] _ ↦ T (intFrame x₀ p.1 w)) (bMap_comp_bMapInv c hpos)
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hbb
    rw [hbb] at h1
    dsimp only [intFrame] at h1
    rw [(trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt_symmL
        (R := ℝ) hy w] at h1
    exact h1.symm
  exact hξ (ext_inner_right ℝ fun w ↦ (hzero w).trans (inner_zero_left w).symm)

omit [T2Space X] [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma isUnit_intBMap (c : RhoCollar ρ) (x₀ : X) {z : Euc n}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) x₀).symm z)) :
    IsUnit (intBMap c x₀ z) := by
  have hy : (extChartAt (𝓡∂ (n + 1)) x₀).symm z ∈
      (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡∂ (n + 1)) x₀).map_target hz
  refine isUnit_of_injective_clm fun u₁ u₂ hu ↦ ?_
  have h1 := congrArg
    ((trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL ℝ
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm z)) hu
  simp only [intBMap, ContinuousLinearMap.comp_apply,
    (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).symmL_continuousLinearMapAt
      (R := ℝ) hy] at h1
  have h2 := congrArg (bMapInv c ((extChartAt (𝓡∂ (n + 1)) x₀).symm z)) h1
  have hbb1 := congrArg (fun T : _ →L[ℝ] _ ↦ T (intFrame x₀ z u₁)) (bMapInv_comp_bMap c hpos)
  have hbb2 := congrArg (fun T : _ →L[ℝ] _ ↦ T (intFrame x₀ z u₂)) (bMapInv_comp_bMap c hpos)
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hbb1 hbb2
  rw [hbb1, hbb2] at h2
  exact intFrame_injective x₀ hz h2

omit [T2Space X] [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma contMDiffAt_intFrame_apply (x₀ : X) {z₀ : Euc n}
    (hz₀ : z₀ ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hint : (𝓡∂ (n + 1)).IsInteriorPoint ((extChartAt (𝓡∂ (n + 1)) x₀).symm z₀))
    (u : Euc n) :
    ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)).tangent ∞
      (fun z ↦ (⟨(extChartAt (𝓡∂ (n + 1)) x₀).symm z, intFrame x₀ z u⟩ :
        TangentBundle (𝓡∂ (n + 1)) X)) z₀ := by
  have hy₀_src : (extChartAt (𝓡∂ (n + 1)) x₀).symm z₀ ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source :=
    (extChartAt (𝓡∂ (n + 1)) x₀).map_target hz₀
  have hnhds : (extChartAt (𝓡∂ (n + 1)) x₀).target ∈ 𝓝 z₀ := by
    have h := TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₀ hy₀_src hint
    rwa [(extChartAt (𝓡∂ (n + 1)) x₀).right_inv hz₀] at h
  have hsymm : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) ∞
      (extChartAt (𝓡∂ (n + 1)) x₀).symm z₀ :=
    (contMDiffOn_extChartAt_symm x₀ z₀ hz₀).contMDiffAt hnhds
  let tr := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀
  have hmem : ((extChartAt (𝓡∂ (n + 1)) x₀).symm z₀, u) ∈ tr.target := by
    rw [tr.mem_target]
    simpa [tr, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy₀_src
  have htr : ContMDiffAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, Euc n)) (𝓡∂ (n + 1)).tangent ∞
      tr.toOpenPartialHomeomorph.symm ((extChartAt (𝓡∂ (n + 1)) x₀).symm z₀, u) :=
    (tr.contMDiffOn_symm _ hmem).contMDiffAt (tr.open_target.mem_nhds hmem)
  have hcomp := htr.comp z₀ (hsymm.prodMk contMDiffAt_const)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with z hz
  have hy_base : (extChartAt (𝓡∂ (n + 1)) x₀).symm z ∈ tr.baseSet := by
    simpa [tr, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡∂ (n + 1)) x₀).map_target hz
  dsimp only [Function.comp_apply, intFrame]
  rw [tr.symmL_apply (R := ℝ) hy_base u]
  exact tr.mk_symm hy_base u

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma contDiffAt_intBMap_apply (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (x₀ : X) {z₀ : Euc n} (hz₀ : z₀ ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) x₀).symm z₀)) (u : Euc n) :
    ContDiffAt ℝ ∞ (fun z ↦ intBMap c x₀ z u) z₀ := by
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  let tr := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀
  have hy₀_src : e.symm z₀ ∈ e.source := e.map_target hz₀
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint (e.symm z₀) :=
    (hρ.pos_iff_isInteriorPoint _).mp hpos
  have hnhds : e.target ∈ 𝓝 z₀ := by
    have h := TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₀ hy₀_src hint
    rwa [e.right_inv hz₀] at h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let bump : ContDiffBump z₀ :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  let W : (y : X) → TangentSpace (𝓡∂ (n + 1)) y := fun y ↦
    @dite _ (y ∈ e.source) (Classical.propDecidable _)
      (fun _ ↦ bump (e y) • tr.symmL ℝ y u) (fun _ ↦ 0)
  have hW : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% W) := by
    intro y
    by_cases hy : y ∈ e.source
    · have hsrc : e.source ∈ 𝓝 y := extChartAt_source_mem_nhds_local x₀ y hy
      have he_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) ∞ e y :=
        (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := x₀) y
          (by simpa [e, extChartAt_source] using hy)).contMDiffAt
          (by simpa [e, extChartAt_source] using hsrc)
      have hbump_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun w ↦ bump (e w)) y :=
        bump.contDiff.contMDiff.contMDiffAt.comp y he_at
      have htr_at : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun w ↦ tr.toOpenPartialHomeomorph.symm (w, u)) y := by
        have hmem : (y, u) ∈ tr.target := by
          rw [tr.mem_target]
          simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
        exact ((tr.contMDiffOn_symm _ hmem).contMDiffAt (tr.open_target.mem_nhds hmem)).comp y
          (contMDiffAt_id.prodMk contMDiffAt_const)
      have hsec_at : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun w ↦ (⟨w, tr.symmL ℝ w u⟩ : TangentBundle (𝓡∂ (n + 1)) X)) y := by
        refine htr_at.congr_of_eventuallyEq ?_
        filter_upwards [hsrc] with w hw
        have hw_base : w ∈ tr.baseSet := by
          simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hw
        rw [tr.symmL_apply (R := ℝ) hw_base u]
        exact tr.mk_symm hw_base u
      have hsm : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun w ↦ (⟨w, bump (e w) • tr.symmL ℝ w u⟩ : TangentBundle (𝓡∂ (n + 1)) X)) y :=
        hbump_at.smul_section hsec_at
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with w hw
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      dsimp only [W]
      rw [dite_eq_left hw]
    · let K : Set X := e.symm '' Metric.closedBall z₀ (r / 2)
      have hK_sub : Metric.closedBall z₀ (r / 2) ⊆ e.target :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      have hK_cpt : IsCompact K :=
        (isCompact_closedBall z₀ (r / 2)).image_of_continuousOn
          ((continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) x₀).mono hK_sub)
      have hyK : y ∉ K := by
        rintro ⟨z, hz, rfl⟩
        exact hy (e.map_target (hK_sub hz))
      have hopen : Kᶜ ∈ 𝓝 y := hK_cpt.isClosed.isOpen_compl.mem_nhds hyK
      refine (contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ (n + 1))) (IB := 𝓡∂ (n + 1))
        y).congr_of_eventuallyEq ?_
      filter_upwards [hopen] with w hw
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      dsimp only [W]
      by_cases hws : w ∈ e.source
      · rw [dite_eq_left hws]
        have hout : e w ∉ Metric.closedBall z₀ (r / 2) := fun hmem ↦
          hw ⟨e w, hmem, e.left_inv hws⟩
        have hb0 : bump (e w) = 0 :=
          bump.zero_of_le_dist (le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall] using hout)))
        rw [hb0, zero_smul]
        rfl
      · rw [dite_eq_right hws]
        rfl
  have hbW := contMDiff_bMap_apply c hW
  have hsymm : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) ∞ e.symm z₀ :=
    (contMDiffOn_extChartAt_symm x₀ z₀ hz₀).contMDiffAt hnhds
  have hcomp_bW : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)).tangent ∞
      (fun z ↦ T% (fun y ↦ bMap c y (W y)) (e.symm z)) z₀ :=
    (hbW (e.symm z₀)).comp z₀ hsymm
  have hmem_tr : T% (fun y ↦ bMap c y (W y)) (e.symm z₀) ∈ tr.source := by
    rw [tr.mem_source]
    simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy₀_src
  have htr_comp : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞
      (fun z ↦ (tr (T% (fun y ↦ bMap c y (W y)) (e.symm z))).2) z₀ :=
    (contMDiffAt_snd (I := 𝓡∂ (n + 1)) (J := 𝓘(ℝ, Euc n))).comp z₀
      (((tr.contMDiffOn _ hmem_tr).contMDiffAt (tr.open_source.mem_nhds hmem_tr)).comp z₀
        hcomp_bW)
  refine (contMDiffAt_iff_contDiffAt.mp htr_comp).congr_of_eventuallyEq ?_
  filter_upwards [hnhds, bump.eventuallyEq_one] with z hz hb1
  have hy_src : e.symm z ∈ e.source := e.map_target hz
  have hy_base : e.symm z ∈ tr.baseSet := by
    simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy_src
  have hWz : W (e.symm z) = intFrame x₀ z u := by
    dsimp only [W]
    rw [dite_eq_left hy_src, e.right_inv hz, hb1, Pi.one_apply, one_smul]
    rfl
  dsimp only [intBMap, ContinuousLinearMap.comp_apply]
  rw [← hWz]
  exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr hy_base
    (bMap c (e.symm z) (W (e.symm z)))

lemma contMDiffAt_intLift (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (x₀ : X) {p₀ : Euc n × Euc n} (hp₀ : p₀.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) x₀).symm p₀.1)) :
    ContMDiffAt 𝓘(ℝ, Euc n × Euc n) (𝓡∂ (n + 1)).tangent ∞ (intLift c x₀) p₀ := by
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  let tr := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀
  have hy₀_src : e.symm p₀.1 ∈ e.source := e.map_target hp₀
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint (e.symm p₀.1) :=
    (hρ.pos_iff_isInteriorPoint _).mp hpos
  have hnhds : e.target ∈ 𝓝 p₀.1 := by
    have h := TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₀ hy₀_src hint
    rwa [e.right_inv hp₀] at h
  have hG : ContDiffAt ℝ ∞ (fun z ↦ gramOp (e.symm z) (intFrame x₀ z)) p₀.1 := by
    rw [← contDiffWithinAt_univ]
    exact contDiffWithinAt_gramOp fun j ↦
      (contMDiffAt_intFrame_apply x₀ hp₀ hint (eucBasis n j)).contMDiffWithinAt
  have hGinv : ContDiffAt ℝ ∞
      (fun z ↦ Ring.inverse (gramOp (e.symm z) (intFrame x₀ z))) p₀.1 := by
    rw [← contDiffWithinAt_univ]
    exact contDiffWithinAt_ringInverse_comp hG.contDiffWithinAt
      (isUnit_gramOp (e.symm p₀.1) (intFrame_injective x₀ hp₀))
  have hBadj : ContDiffAt ℝ ∞ (fun z ↦ eucAdj (intBMap c x₀ z)) p₀.1 :=
    contDiffAt_eucAdj fun j ↦ contDiffAt_intBMap_apply c hρ x₀ hp₀ hpos (eucBasis n j)
  have hv : ContDiffAt ℝ ∞
      (fun p : Euc n × Euc n ↦
        Ring.inverse (gramOp (e.symm p.1) (intFrame x₀ p.1))
          (eucAdj (intBMap c x₀ p.1) p.2)) p₀ :=
    (hGinv.comp p₀ contDiffAt_fst).clm_apply
      ((hBadj.comp p₀ contDiffAt_fst).clm_apply contDiffAt_snd)
  have hsymm : ContMDiffAt 𝓘(ℝ, Euc n × Euc n) (𝓡∂ (n + 1)) ∞
      (fun p : Euc n × Euc n ↦ e.symm p.1) p₀ :=
    ((contMDiffOn_extChartAt_symm x₀ p₀.1 hp₀).contMDiffAt hnhds).comp p₀
      contDiffAt_fst.contMDiffAt
  have hmem : (e.symm p₀.1, Ring.inverse (gramOp (e.symm p₀.1) (intFrame x₀ p₀.1))
      (eucAdj (intBMap c x₀ p₀.1) p₀.2)) ∈ tr.target := by
    rw [tr.mem_target]
    simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy₀_src
  have htr : ContMDiffAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, Euc n)) (𝓡∂ (n + 1)).tangent ∞
      tr.toOpenPartialHomeomorph.symm _ :=
    (tr.contMDiffOn_symm _ hmem).contMDiffAt (tr.open_target.mem_nhds hmem)
  have hcomp := htr.comp p₀ (hsymm.prodMk hv.contMDiffAt)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hnhds] with p hp
  have hy_base : e.symm p.1 ∈ tr.baseSet := by
    simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using e.map_target hp
  dsimp only [Function.comp_apply, intLift, intFrame]
  rw [tr.symmL_apply (R := ℝ) hy_base]
  exact tr.mk_symm hy_base _

private lemma contMDiffAt_intCovector (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (x₀ : X) {q₀ : UnitTangentBundle n X}
    (hq₀ : q₀.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) (hpos : 0 < ρ q₀.proj) :
    ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n) ∞ (intCovector c x₀) q₀ := by
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  let tr := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀
  have hsrc : e.source ∈ 𝓝 q₀.proj := extChartAt_source_mem_nhds_local x₀ q₀.proj hq₀
  have hpos_open : {y : X | 0 < ρ y} ∈ 𝓝 q₀.proj :=
    (isOpen_lt continuous_const ρ.contMDiff.continuous).mem_nhds hpos
  have hz₀ : e q₀.proj ∈ e.target := e.map_source hq₀
  have hposz : 0 < ρ (e.symm (e q₀.proj)) := by rwa [e.left_inv hq₀]
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint (e.symm (e q₀.proj)) :=
    (hρ.pos_iff_isInteriorPoint _).mp hposz
  have hG : ContDiffAt ℝ ∞ (fun z ↦ gramOp (e.symm z) (intFrame x₀ z)) (e q₀.proj) := by
    rw [← contDiffWithinAt_univ]
    exact contDiffWithinAt_gramOp fun j ↦
      (contMDiffAt_intFrame_apply x₀ hz₀ hint (eucBasis n j)).contMDiffWithinAt
  have hBadj : ContDiffAt ℝ ∞ (fun z ↦ eucAdj (intBMap c x₀ z)) (e q₀.proj) :=
    contDiffAt_eucAdj fun j ↦ contDiffAt_intBMap_apply c hρ x₀ hz₀ hposz (eucBasis n j)
  have hBadjInv : ContDiffAt ℝ ∞
      (fun z ↦ Ring.inverse (eucAdj (intBMap c x₀ z))) (e q₀.proj) := by
    rw [← contDiffWithinAt_univ]
    exact contDiffWithinAt_ringInverse_comp hBadj.contDiffWithinAt
      (isUnit_eucAdj (isUnit_intBMap c x₀ hz₀ hposz))
  have heq_proj : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n) ∞ (fun q : UnitTangentBundle n X ↦
      e q.proj) q₀ :=
    ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := x₀) q₀.proj
      (by simpa [extChartAt_source] using hq₀)).contMDiffAt
      (by simpa [e, extChartAt_source] using hsrc)).comp q₀
      (UnitTangentBundle.contMDiff_proj q₀)
  have hmem_tr : q₀.toTangent ∈ tr.source := by
    rw [tr.mem_source]
    simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq₀
  have htr_q : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n) ∞
      (fun q : UnitTangentBundle n X ↦ (tr q.toTangent).2) q₀ :=
    (contMDiffAt_snd (I := 𝓡∂ (n + 1)) (J := 𝓘(ℝ, Euc n))).comp q₀
      (((tr.contMDiffOn _ hmem_tr).contMDiffAt (tr.open_source.mem_nhds hmem_tr)).comp q₀
        (UnitTangentBundle.contMDiff_toTangent q₀))
  have hform : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n) ∞
      (fun q : UnitTangentBundle n X ↦
        Ring.inverse (eucAdj (intBMap c x₀ (e q.proj)))
          (gramOp (e.symm (e q.proj)) (intFrame x₀ (e q.proj)) (tr q.toTangent).2)) q₀ :=
    ((hBadjInv.contMDiffAt.comp q₀ heq_proj).clm_apply
      ((hG.contMDiffAt.comp q₀ heq_proj).clm_apply htr_q))
  refine hform.congr_of_eventuallyEq ?_
  filter_upwards [UnitTangentBundle.continuous_proj.continuousAt.preimage_mem_nhds
      (Filter.inter_mem hsrc hpos_open)] with q ⟨hq_src, hq_pos⟩
  have hqt : e q.proj ∈ e.target := e.map_source hq_src
  have hq_base : q.proj ∈ tr.baseSet := by
    simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq_src
  have hleft : e.symm (e q.proj) = q.proj := e.left_inv hq_src
  have hunit : IsUnit (eucAdj (intBMap c x₀ (e q.proj))) :=
    isUnit_eucAdj (isUnit_intBMap c x₀ hqt (by rwa [hleft]))
  have hstep : eucAdj (intBMap c x₀ (e q.proj)) (intCovector c x₀ q) =
      gramOp (e.symm (e q.proj)) (intFrame x₀ (e q.proj)) (tr q.toTangent).2 := by
    apply ext_inner_right ℝ
    intro w
    rw [eucAdj_inner, gramOp_inner, intCovector_inner]
    have htr_apply : (tr q.toTangent).2 = tr.continuousLinearMapAt ℝ q.proj q.toTangent.2 :=
      (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr hq_base q.toTangent.2).symm
    have hsymm_q : tr.symmL ℝ q.proj (tr q.toTangent).2 = q.toTangent.2 := by
      rw [htr_apply]
      exact tr.symmL_continuousLinearMapAt hq_base q.toTangent.2
    have hB_aux : ∀ (y : X), y = q.proj →
        tr.continuousLinearMapAt ℝ y (bMap c y (tr.symmL ℝ y w)) =
          tr.continuousLinearMapAt ℝ q.proj (bMap c q.proj (tr.symmL ℝ q.proj w)) := by
      rintro _ rfl; rfl
    have hB : intBMap c x₀ (e q.proj) w =
        tr.continuousLinearMapAt ℝ q.proj (bMap c q.proj (tr.symmL ℝ q.proj w)) :=
      hB_aux (e.symm (e q.proj)) hleft
    rw [hB, tr.symmL_continuousLinearMapAt hq_base]
    have hinv := congrArg (fun T : _ →L[ℝ] _ ↦ T (tr.symmL ℝ q.proj w))
      (bMapInv_comp_bMap c hq_pos)
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
    rw [hinv]
    have hgram_aux : ∀ (y : X), y = q.proj →
        ⟪tr.symmL ℝ y (tr q.toTangent).2, tr.symmL ℝ y w⟫_ℝ =
          ⟪tr.symmL ℝ q.proj (tr q.toTangent).2, tr.symmL ℝ q.proj w⟫_ℝ := by
      rintro _ rfl; rfl
    change ⟪q.toTangent.2, tr.symmL ℝ q.proj w⟫_ℝ =
      ⟪tr.symmL ℝ (e.symm (e q.proj)) (tr q.toTangent).2,
        tr.symmL ℝ (e.symm (e q.proj)) w⟫_ℝ
    rw [hgram_aux (e.symm (e q.proj)) hleft, hsymm_q]
  have hinv_eq : Ring.inverse (eucAdj (intBMap c x₀ (e q.proj)))
      (eucAdj (intBMap c x₀ (e q.proj)) (intCovector c x₀ q)) = intCovector c x₀ q :=
    congrArg (fun T : Euc n →L[ℝ] Euc n ↦ T (intCovector c x₀ q))
      (Ring.inverse_mul_cancel _ hunit)
  rw [← hstep, hinv_eq]

/-- Interior-chart cosphere $\mathrm{b}$-Poisson bracket in the chart around `x₀`. -/
def intBracket (c : RhoCollar ρ) (x₀ : X) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    (q : UnitTangentBundle n X) : ℂ :=
  eucPoissonBracket
    (UnitTangentBundle.homogExt m₁ f ∘ intLift c x₀)
    (UnitTangentBundle.homogExt m₂ g ∘ intLift c x₀)
    (extChartAt (𝓡∂ (n + 1)) x₀ q.proj, intCovector c x₀ q)

lemma contDiffAt_homogExt_comp_intLift (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (x₀ : X) (m : ℝ) (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {p₀ : Euc n × Euc n} (hp₀ : p₀.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) x₀).symm p₀.1)) (hξ : p₀.2 ≠ 0) :
    ContDiffAt ℝ ∞ (UnitTangentBundle.homogExt m f ∘ intLift c x₀) p₀ := by
  have hlift := contMDiffAt_intLift c hρ x₀ hp₀ hpos
  have hne : (intLift c x₀ p₀).2 ≠ 0 := intLift_snd_ne_zero c x₀ hp₀ hpos hξ
  have hhom : ContMDiffAt (𝓡∂ (n + 1)).tangent 𝓘(ℝ, ℂ) ∞
      (UnitTangentBundle.homogExt m f) (intLift c x₀ p₀) :=
    (UnitTangentBundle.contMDiffOn_homogExt m f _ hne).contMDiffAt
      (tangent_ne_zero_mem_nhds hne)
  exact contMDiffAt_iff_contDiffAt.mp (hhom.comp p₀ hlift)

lemma contMDiffAt_intBracket (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (x₀ : X) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q₀ : UnitTangentBundle n X}
    (hq₀ : q₀.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) (hpos : 0 < ρ q₀.proj) :
    ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, ℂ) ∞ (intBracket c x₀ m₁ m₂ f g) q₀ := by
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  have hsrc : e.source ∈ 𝓝 q₀.proj := extChartAt_source_mem_nhds_local x₀ q₀.proj hq₀
  have hz₀ : e q₀.proj ∈ e.target := e.map_source hq₀
  have hposz : 0 < ρ (e.symm (e q₀.proj)) := by rwa [e.left_inv hq₀]
  have hξ₀ : intCovector c x₀ q₀ ≠ 0 :=
    covector_ne_zero_of_lift_eq (intLift_intCovector c x₀ hq₀ hpos)
      (by dsimp only [intLift]; simp only [map_zero]; rfl)
  have hA : ContDiffAt ℝ ∞ (UnitTangentBundle.homogExt m₁ f ∘ intLift c x₀)
      (e q₀.proj, intCovector c x₀ q₀) :=
    contDiffAt_homogExt_comp_intLift c hρ x₀ m₁ f hz₀ hposz hξ₀
  have hB : ContDiffAt ℝ ∞ (UnitTangentBundle.homogExt m₂ g ∘ intLift c x₀)
      (e q₀.proj, intCovector c x₀ q₀) :=
    contDiffAt_homogExt_comp_intLift c hρ x₀ m₂ g hz₀ hposz hξ₀
  have hbr : ContDiffAt ℝ ∞ (eucPoissonBracket
      (UnitTangentBundle.homogExt m₁ f ∘ intLift c x₀)
      (UnitTangentBundle.homogExt m₂ g ∘ intLift c x₀))
      (e q₀.proj, intCovector c x₀ q₀) := by
    refine ContDiffAt.sum fun k _ ↦ ?_
    have hdA := hA.fderiv_right (m := ∞) (by simp)
    have hdB := hB.fderiv_right (m := ∞) (by simp)
    exact ((hdA.clm_apply contDiffAt_const).mul (hdB.clm_apply contDiffAt_const)).sub
      ((hdA.clm_apply contDiffAt_const).mul (hdB.clm_apply contDiffAt_const))
  have harg : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n × Euc n) ∞
      (fun q : UnitTangentBundle n X ↦ (e q.proj, intCovector c x₀ q)) q₀ :=
    (((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := x₀) q₀.proj
      (by simpa [extChartAt_source] using hq₀)).contMDiffAt
      (by simpa [e, extChartAt_source] using hsrc)).comp q₀
      (UnitTangentBundle.contMDiff_proj q₀)).prodMk_space
      (contMDiffAt_intCovector c hρ x₀ hq₀ hpos)
  exact hbr.contMDiffAt.comp q₀ harg

lemma intBracket_indep (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (x₁ x₂ : X) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q : UnitTangentBundle n X}
    (h1 : q.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₁).source)
    (h2 : q.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₂).source)
    (hpos : 0 < ρ q.proj) :
    intBracket c x₁ m₁ m₂ f g q = intBracket c x₂ m₁ m₂ f g q := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let e₁ := extChartAt (𝓡∂ (n + 1)) x₁
  let e₂ := extChartAt (𝓡∂ (n + 1)) x₂
  let tr₁ := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₁
  let tr₂ := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₂
  let φ : Euc n → Euc n := e₂ ∘ e₁.symm
  let ψ : Euc n → Euc n := e₁ ∘ e₂.symm
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint q.proj :=
    (hρ.pos_iff_isInteriorPoint _).mp hpos
  have hz₁ : e₁ q.proj ∈ e₁.target := e₁.map_source h1
  have hz₂ : e₂ q.proj ∈ e₂.target := e₂.map_source h2
  have hnhds₁ : e₁.target ∈ 𝓝 (e₁ q.proj) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₁ h1 hint
  have hnhds₂ : e₂.target ∈ 𝓝 (e₂ q.proj) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₂ h2 hint
  have hsrc₁ : e₁.source ∈ 𝓝 q.proj := extChartAt_source_mem_nhds_local x₁ q.proj h1
  have hsrc₂ : e₂.source ∈ 𝓝 q.proj := extChartAt_source_mem_nhds_local x₂ q.proj h2
  have hsymm₁_cont : ContinuousAt e₁.symm (e₁ q.proj) :=
    (continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) x₁ _ hz₁).continuousAt hnhds₁
  have hsymm₂_cont : ContinuousAt e₂.symm (e₂ q.proj) :=
    (continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) x₂ _ hz₂).continuousAt hnhds₂
  have hφ_pt : φ (e₁ q.proj) = e₂ q.proj := by simp [φ, e₁.left_inv h1]
  have hφ_cd : ContDiffAt ℝ 2 φ (e₁ q.proj) := by
    have h1s := (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) x₁ (e₁ q.proj)
      hz₁).contMDiffAt hnhds₁
    have h2e := (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := x₂) q.proj
      (by simpa [extChartAt_source] using h2)).contMDiffAt
      (by simpa [e₂, extChartAt_source] using hsrc₂)
    have hcomp : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞ φ (e₁ q.proj) := by
      have : e₁.symm (e₁ q.proj) = q.proj := e₁.left_inv h1
      rw [← this] at h2e
      exact h2e.comp (e₁ q.proj) h1s
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).of_le (by simp)
  have hψ_cd : ContDiffAt ℝ 2 ψ (φ (e₁ q.proj)) := by
    rw [hφ_pt]
    have h2s := (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) x₂ (e₂ q.proj)
      hz₂).contMDiffAt hnhds₂
    have h1e := (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := x₁) q.proj
      (by simpa [extChartAt_source] using h1)).contMDiffAt
      (by simpa [e₁, extChartAt_source] using hsrc₁)
    have hcomp : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞ ψ (e₂ q.proj) := by
      have : e₂.symm (e₂ q.proj) = q.proj := e₂.left_inv h2
      rw [← this] at h1e
      exact h1e.comp (e₂ q.proj) h2s
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).of_le (by simp)
  have hinvL : ∀ᶠ z in 𝓝 (e₁ q.proj), ψ (φ z) = z := by
    filter_upwards [hnhds₁,
      hsymm₁_cont.preimage_mem_nhds (t := e₂.source) (by rwa [e₁.left_inv h1])] with z hz h2z
    simp only [φ, ψ, Function.comp_apply, e₂.left_inv h2z, e₁.right_inv hz]
  have hinvR : ∀ᶠ w in 𝓝 (φ (e₁ q.proj)), φ (ψ w) = w := by
    rw [hφ_pt]
    filter_upwards [hnhds₂,
      hsymm₂_cont.preimage_mem_nhds (t := e₁.source) (by rwa [e₂.left_inv h2])] with w hw h1w
    simp only [φ, ψ, Function.comp_apply, e₁.left_inv h1w, e₂.right_inv hw]
  have hlift_eq : ∀ᶠ p in 𝓝 (e₁ q.proj, intCovector c x₁ q),
      intLift c x₂ (cotangentLift φ ψ p) = intLift c x₁ p := by
    have hU : ∀ᶠ z in 𝓝 (e₁ q.proj),
        z ∈ e₁.target ∧ e₁.symm z ∈ e₂.source ∧ 0 < ρ (e₁.symm z) := by
      have hpos_mem : {y : X | 0 < ρ y} ∈ 𝓝 (e₁.symm (e₁ q.proj)) := by
        rw [e₁.left_inv h1]
        exact (isOpen_lt continuous_const ρ.contMDiff.continuous).mem_nhds hpos
      filter_upwards [hnhds₁,
        hsymm₁_cont.preimage_mem_nhds (t := e₂.source) (by rwa [e₁.left_inv h1]),
        hsymm₁_cont.preimage_mem_nhds hpos_mem] with z hz1 hz2 hzpos
      exact ⟨hz1, hz2, hzpos⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU] with p ⟨hp1, hp2, hppos⟩
    let y := e₁.symm p.1
    have hφp_tgt : (cotangentLift φ ψ p).1 ∈ e₂.target := e₂.map_source hp2
    have hbase : e₂.symm (φ p.1) = y := e₂.left_inv hp2
    have hpsi_fderiv : fderiv ℝ ψ (φ p.1) =
        (tr₁.continuousLinearMapAt ℝ y).comp (tr₂.symmL ℝ y) := by
      have hy_int : (𝓡∂ (n + 1)).IsInteriorPoint y := (hρ.pos_iff_isInteriorPoint _).mp hppos
      have hnh2 : e₂.target ∈ 𝓝 (φ p.1) :=
        TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
          (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₂ hp2 hy_int
      have hmd_e1' : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) e₁ (e₂.symm (φ p.1)) :=
        mdifferentiableAt_extChartAt
          (by rw [hbase]; simpa [y, e₁, extChartAt_source] using e₁.map_target hp1)
      have hmd_e2s : MDifferentiableAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) e₂.symm (φ p.1) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) x₂ (φ p.1)
          hφp_tgt).contMDiffAt hnh2).mdifferentiableAt (by simp)
      have hcomp_mf := (hmd_e1'.hasMFDerivAt.comp (φ p.1) hmd_e2s.hasMFDerivAt).mfderiv
      rw [mfderiv_eq_fderiv] at hcomp_mf
      have htr1 : tr₁.continuousLinearMapAt ℝ (e₂.symm (φ p.1)) =
          mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) e₁ (e₂.symm (φ p.1)) :=
        TangentBundle.continuousLinearMapAt_trivializationAt
          (by rw [hbase]; simpa [y, e₁, extChartAt_source] using e₁.map_target hp1)
      have htr2 : tr₂.symmL ℝ (e₂.symm (φ p.1)) =
          mfderiv 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) e₂.symm (φ p.1) := by
        have h := TangentBundle.symmL_trivializationAt (I := 𝓡∂ (n + 1))
          (x₀ := x₂) (x := e₂.symm (φ p.1))
          (by rw [hbase]; simpa [y, e₂, extChartAt_source] using hp2)
        have hright : e₂ (e₂.symm (φ p.1)) = φ p.1 := e₂.right_inv hφp_tgt
        have hran : range (𝓡∂ (n + 1)) ∈ 𝓝 (φ p.1) :=
          Filter.mem_of_superset hnh2 (extChartAt_target_subset_range x₂)
        rwa [hright, mfderivWithin_of_mem_nhds hran] at h
      have hcomp : fderiv ℝ ψ (φ p.1) =
          (tr₁.continuousLinearMapAt ℝ (e₂.symm (φ p.1))).comp
            (tr₂.symmL ℝ (e₂.symm (φ p.1))) := by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        have hu := ContinuousLinearMap.ext_iff.mp hcomp_mf u
        change fderiv ℝ ψ (φ p.1) u =
          mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) e₁ (e₂.symm (φ p.1))
            (mfderiv 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) e₂.symm (φ p.1) u) at hu
        rw [← htr1, ← htr2] at hu
        exact hu
      rw [hcomp]
      exact congrArg (fun z : X ↦ (tr₁.continuousLinearMapAt ℝ z).comp (tr₂.symmL ℝ z)) hbase
    change (⟨e₂.symm (φ p.1), (intLift c x₂ (cotangentLift φ ψ p)).2⟩ :
        TangentBundle (𝓡∂ (n + 1)) X) = ⟨y, (intLift c x₁ p).2⟩
    refine totalSpace_ext_inner hbase fun v ↦
      (intLift_inner c x₂ hφp_tgt _).trans (Eq.trans ?_ (intLift_inner c x₁ hp1 v).symm)
    have htr2_eq : ∀ (z : X) (hz : z = y),
        tr₂.continuousLinearMapAt ℝ z
          (bMap c z (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hz.symm) v)) =
        tr₂.continuousLinearMapAt ℝ y (bMap c y v) := by
      rintro _ rfl
      rfl
    change ⟪(cotangentLift φ ψ p).2,
        tr₂.continuousLinearMapAt ℝ (e₂.symm (φ p.1))
          (bMap c (e₂.symm (φ p.1))
            (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hbase.symm) v))⟫_ℝ =
      ⟪p.2, tr₁.continuousLinearMapAt ℝ y (bMap c y v)⟫_ℝ
    rw [htr2_eq _ hbase, cotangentLift_snd_inner, hpsi_fderiv, ContinuousLinearMap.comp_apply]
    have hy2_base : y ∈ tr₂.baseSet := by
      simpa [y, tr₂, e₂, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp2
    rw [tr₂.symmL_continuousLinearMapAt (R := ℝ) hy2_base]
  have hcot_pt : cotangentLift φ ψ (e₁ q.proj, intCovector c x₁ q) =
      (e₂ q.proj, intCovector c x₂ q) := by
    have hself := hlift_eq.self_of_nhds
    rw [intLift_intCovector c x₁ h1 hpos] at hself
    have h2lift := intLift_intCovector c x₂ h2 hpos
    refine Prod.ext hφ_pt ?_
    apply ext_inner_right ℝ
    intro w
    have hfst : (cotangentLift φ ψ (e₁ q.proj, intCovector c x₁ q)).1 = e₂ q.proj := hφ_pt
    have hpos2 : 0 < ρ (e₂.symm (e₂ q.proj)) := by rwa [e₂.left_inv h2]
    have hq2_base : e₂.symm (e₂ q.proj) ∈ tr₂.baseSet := by
      rw [e₂.left_inv h2]
      simpa [tr₂, e₂, TangentBundle.trivializationAt_baseSet, extChartAt_source] using h2
    have hrecover : ∀ ξ : Euc n,
        ⟪(intLift c x₂ (e₂ q.proj, ξ)).2,
          bMapInv c (e₂.symm (e₂ q.proj)) (intFrame x₂ (e₂ q.proj) w)⟫_ℝ = ⟪ξ, w⟫_ℝ := by
      intro ξ
      rw [intLift_inner c x₂ hz₂]
      have hbb := congrArg (fun T : _ →L[ℝ] _ ↦ T (intFrame x₂ (e₂ q.proj) w))
        (bMap_comp_bMapInv c hpos2)
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hbb
      rw [hbb]
      dsimp only [intFrame]
      rw [tr₂.continuousLinearMapAt_symmL (R := ℝ) hq2_base]
    have hpair : (e₂ q.proj, (cotangentLift φ ψ (e₁ q.proj, intCovector c x₁ q)).2) =
        cotangentLift φ ψ (e₁ q.proj, intCovector c x₁ q) := by
      rw [← hfst]
    rw [← hrecover _, ← hrecover (intCovector c x₂ q), hpair, hself, h2lift]
  have hξ₂ : intCovector c x₂ q ≠ 0 :=
    covector_ne_zero_of_lift_eq (intLift_intCovector c x₂ h2 hpos)
      (by dsimp only [intLift]; simp only [map_zero]; rfl)
  have hpos2 : 0 < ρ (e₂.symm (e₂ q.proj)) := by rwa [e₂.left_inv h2]
  have hA2 : DifferentiableAt ℝ (UnitTangentBundle.homogExt m₁ f ∘ intLift c x₂)
      (cotangentLift φ ψ (e₁ q.proj, intCovector c x₁ q)) := by
    rw [hcot_pt]
    exact (contDiffAt_homogExt_comp_intLift c hρ x₂ m₁ f hz₂ hpos2 hξ₂).differentiableAt (by simp)
  have hB2 : DifferentiableAt ℝ (UnitTangentBundle.homogExt m₂ g ∘ intLift c x₂)
      (cotangentLift φ ψ (e₁ q.proj, intCovector c x₁ q)) := by
    rw [hcot_pt]
    exact (contDiffAt_homogExt_comp_intLift c hρ x₂ m₂ g hz₂ hpos2 hξ₂).differentiableAt (by simp)
  have hsymp := eucPoissonBracket_symp_invariant hφ_cd hψ_cd hinvL hinvR hA2 hB2
  have hcongr : eucPoissonBracket
      (UnitTangentBundle.homogExt m₁ f ∘ intLift c x₁)
      (UnitTangentBundle.homogExt m₂ g ∘ intLift c x₁)
      (e₁ q.proj, intCovector c x₁ q) =
    eucPoissonBracket
      ((UnitTangentBundle.homogExt m₁ f ∘ intLift c x₂) ∘ cotangentLift φ ψ)
      ((UnitTangentBundle.homogExt m₂ g ∘ intLift c x₂) ∘ cotangentLift φ ψ)
      (e₁ q.proj, intCovector c x₁ q) := by
    refine eucPoissonBracket_congr ?_ ?_
    · filter_upwards [hlift_eq] with p hp; simp [hp]
    · filter_upwards [hlift_eq] with p hp; simp [hp]
  dsimp only [intBracket]
  rw [hcongr, hsymp, hcot_pt]

end InteriorBracket

end Microlocal
