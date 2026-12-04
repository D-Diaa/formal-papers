module

public import PaperLib.Geometry.Complex.KahlerPotential
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Locally Conformally Kähler Forms, Conformal Rescaling, and Quotient Descent

Locally conformally Kähler (LCK) smooth two-forms, closed Lee one-forms, conformal rescaling
along smooth real potentials, global conformal Kählerization of exact Lee forms, local
biholomorphic pullback, invariant differential-form descent to orbit-space quotients under free
properly discontinuous holomorphic actions, Lee-form uniqueness in complex dimension at least two,
automatic LCK compatibility on complex curves, and strict non-Kähler LCK witnesses on `ℂ × ℂ`
under standard Lean axioms.

## Main declarations

- `ContMDiffMap.exp`, `ContMDiffMap.exp_zero`, `ContMDiffMap.exp_const`, `ContMDiffMap.exp_add`,
  `ContMDiffMap.exp_neg_mul_exp`, `ContMDiffMap.exp_pos`.
- `TauCeti.SmoothForm.funSMulₗ_mul_left`, `TauCeti.SmoothForm.mpullback_funSMulₗ`,
  `TauCeti.SmoothForm.mextDeriv_funSMulₗ`,
  `TauCeti.SmoothForm.existsUnique_mpullback_quotientMk_eq`.
- `TauCeti.SmoothTwoForm.IsLocallyConformallyKahlerWith`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahlerWith_iff`,
  `TauCeti.SmoothTwoForm.IsLocallyConformallyKahler`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahler_iff`,
  `TauCeti.SmoothTwoForm.isKahler_iff_isLocallyConformallyKahlerWith_zero`,
  `TauCeti.SmoothTwoForm.IsKahler.isLocallyConformallyKahler`,
  `TauCeti.SmoothTwoForm.IsLocallyConformallyKahlerWith.smul_of_pos`,
  `TauCeti.SmoothTwoForm.IsLocallyConformallyKahlerWith.eq_of_finrank_ge`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahler_of_compatible_of_finrank_eq_one`.
- `TauCeti.SmoothTwoForm.IsLocallyConformallyKahlerWith.funSMulₗ_exp`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahlerWith_funSMulₗ_exp_iff`,
  `TauCeti.SmoothTwoForm.isKahler_exp_neg_smul_of_exact`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahlerWith_exp_smul_of_isKahler`.
- `TauCeti.SmoothTwoForm.IsLocallyConformallyKahlerWith.mpullback_of_isLocalDiffeomorph`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahlerWith_mpullback_iff_of_surjective`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahler_mpullback_diffeomorph_iff`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahlerWith_quotient_iff`,
  `TauCeti.SmoothTwoForm.exists_isLocallyConformallyKahler_quotient_iff`,
  `TauCeti.SmoothTwoForm.exists_isLocallyConformallyKahler_quotient_iff_of_finrank_ge`.
- `TauCeti.SmoothTwoForm.complexTwoSpaceStdKahlerForm`,
  `TauCeti.SmoothTwoForm.complexTwoSpaceRealFst`,
  `TauCeti.SmoothTwoForm.complexTwoSpaceLCKForm`,
  `TauCeti.SmoothTwoForm.isLocallyConformallyKahler_and_not_isKahler_complexTwoSpaceLCKForm`.
-/

public section
noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace ContMDiffMap

section Exp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth real-valued exponential `x ↦ Real.exp (f x)` of a smooth real function `f`. -/
def exp (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ Real.exp (f x), Real.contDiff_exp.contMDiff.comp f.contMDiff⟩

/-- Definitional formula for `ContMDiffMap.exp`. -/
theorem exp_def (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (exp f : M → ℝ) = fun x ↦ Real.exp (f x) := by
  rw [exp]; rfl

/-- Coercion to function of `ContMDiffMap.exp`. -/
theorem coe_exp (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ⇑(exp f) = fun x ↦ Real.exp (f x) :=
  exp_def f

/-- Pointwise evaluation of `ContMDiffMap.exp`. -/
@[simp, grind =]
theorem exp_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    exp f x = Real.exp (f x) :=
  congrFun (exp_def f) x

/-- Pointwise strict positivity of `ContMDiffMap.exp`. -/
theorem exp_pos (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) : 0 < exp f x := by
  rw [exp_apply]; exact Real.exp_pos (f x)

/-- The exponential of the zero smooth function is `1`. -/
@[simp]
theorem exp_zero : exp (0 : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) = 1 :=
  ext fun _ ↦ by simp

/-- The exponential of a constant smooth function `c` is the constant function `Real.exp c`. -/
@[simp]
theorem exp_const (c : ℝ) :
    exp (const c : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) = const (Real.exp c) :=
  ext fun _ ↦ exp_apply (const c) _

/-- Exponential converts addition of smooth real functions into pointwise multiplication. -/
theorem exp_add (f g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : exp (f + g) = exp f * exp g :=
  ext fun x ↦ Real.exp_add (f x) (g x)

/-- Pointwise inverse identity `exp (-f) * exp f = 1` for smooth real functions. -/
@[simp]
theorem exp_neg_mul_exp (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : exp (-f) * exp f = 1 := by
  rw [← exp_add, neg_add_cancel, exp_zero]

/-- Pointwise inverse identity `exp f * exp (-f) = 1` for smooth real functions. -/
@[simp]
theorem exp_mul_exp_neg (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : exp f * exp (-f) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

end Exp

end ContMDiffMap

namespace TauCeti.SmoothForm

section FunSMulAndQuotient

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

section OnceDifferentiable

variable [IsManifold I 1 M]

/-- Multiplying a smooth form by `1 : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯` acts as the identity. -/
private theorem funSMulₗ_one_left (φ : SmoothForm I M F k) :
    funSMulₗ (1 : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) φ = φ := by
  ext x v; simp [coe_funSMulₗ]

/-- Multiplicativity of `SmoothForm.funSMulₗ` in the smooth scalar function argument. -/
theorem funSMulₗ_mul_left (f g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (φ : SmoothForm I M F k) :
    funSMulₗ (f * g) φ = funSMulₗ f (funSMulₗ g φ) := by
  ext x v; simp [coe_funSMulₗ, mul_smul]

/-- Naturality of `SmoothForm.funSMulₗ` under smooth pullback of differential forms. -/
theorem mpullback_funSMulₗ {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    (f : M → M') (hf : ContMDiff I I' ∞ f)
    (g : C^∞⟮I', M'; 𝓘(ℝ, ℝ), ℝ⟯) (φ : SmoothForm I' M' F k) :
    mpullback f hf (funSMulₗ g φ) = funSMulₗ (g.comp ⟨f, hf⟩) (mpullback f hf φ) :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    simp only [coe_mpullback, coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      TauCeti.mpullback_apply]
    rfl

/-- Pointwise evaluation of the exterior derivative of `funSMulₗ g φ` via the Leibniz rule. -/
theorem mextDeriv_funSMulₗ (g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (φ : SmoothForm I M ℝ k)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    mextDeriv (funSMulₗ g φ).1 x v =
      (mextDeriv (RoughForm.ofFunction I g)).wedge φ.1 x
          (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) +
        g x * mextDeriv φ.1 x v := by
  rw [coe_funSMulₗ]
  exact TauCeti.mextDeriv_fun_smul (g.contMDiff.mdifferentiable (by simp) x)
    (φ.mdifferentiableAt x) v

/-- Pointwise evaluation of `d(exp f • φ)` as `(df ∧ (exp f • φ)) + exp f • dφ`. -/
private theorem mextDeriv_funSMulₗ_exp_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (φ : SmoothForm I M ℝ k) (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    mextDeriv (funSMulₗ f.exp φ).1 x v =
      (mextDeriv (RoughForm.ofFunction I f)).wedge (funSMulₗ f.exp φ).1 x
          (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) +
        Real.exp (f x) * mextDeriv φ.1 x v := by
  rw [mextDeriv_funSMulₗ, ContMDiffMap.exp_apply, ContMDiffMap.coe_exp]
  have hdexp : mextDeriv (RoughForm.ofFunction I fun y ↦ Real.exp (f y)) x =
      Real.exp (f x) • mextDeriv (RoughForm.ofFunction I f) x :=
    TauCeti.mextDeriv_ofFunction_comp_of_hasDerivAt
      (f.contMDiff.mdifferentiable (by simp) x) (Real.hasDerivAt_exp (f x))
  have hwedge : (mextDeriv (RoughForm.ofFunction I fun y ↦ Real.exp (f y))).wedge φ.1 x
        (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) =
      (mextDeriv (RoughForm.ofFunction I f)).wedge (funSMulₗ f.exp φ).1 x
        (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) := by
    rw [coe_funSMulₗ, TauCeti.RoughForm.wedge_apply, TauCeti.RoughForm.wedge_apply, hdexp]
    simp only [ContMDiffMap.exp_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1; ring
  rw [hwedge]

end OnceDifferentiable

section QuotientDescent

variable {G : Type*} [Group G] [MulAction G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M]
  [IsManifold I ∞ M] [ContMDiffConstSMul I ∞ G M]

/-- Every `G`-invariant smooth `k`-form on `M` descends to a unique smooth `k`-form on the
quotient manifold `MulAction.orbitRel.Quotient G M` along the orbit projection. -/
theorem existsUnique_mpullback_quotientMk_eq (φ : SmoothForm I M F k)
    (hφ : ∀ g : G, mpullback (g • ·) (contMDiff_const_smul g) φ = φ) :
    ∃! ψ : SmoothForm I (MulAction.orbitRel.Quotient G M) F k,
      mpullback (Quotient.mk (MulAction.orbitRel G M))
        isLocalDiffeomorph_quotientMk.contMDiff ψ = φ :=
  ⟨descend φ hφ, mpullback_quotientMk_descend, fun _ hψ ↦ eq_descend_iff.mpr hψ⟩

/-- A smooth `k`-form on `M` is the pullback along `Quotient.mk (MulAction.orbitRel G M)` of a
smooth `k`-form on the orbit quotient if and only if it is `G`-invariant. -/
theorem exists_mpullback_quotientMk_eq_iff (φ : SmoothForm I M F k) :
    (∃ ψ : SmoothForm I (MulAction.orbitRel.Quotient G M) F k,
      mpullback (Quotient.mk (MulAction.orbitRel G M))
        isLocalDiffeomorph_quotientMk.contMDiff ψ = φ) ↔
      ∀ g : G, mpullback (g • ·) (contMDiff_const_smul g) φ = φ := by
  refine ⟨?_, fun hφ ↦ ⟨descend φ hφ, mpullback_quotientMk_descend⟩⟩
  rintro ⟨ψ, rfl⟩ g
  have hcomp : Quotient.mk (MulAction.orbitRel G M) ∘ (g • · : M → M) =
      Quotient.mk (MulAction.orbitRel G M) :=
    funext fun x ↦ Quotient.sound ⟨g, rfl⟩
  rw [← LinearMap.comp_apply,
    ← mpullback_comp (g • ·) (Quotient.mk (MulAction.orbitRel G M))
      (contMDiff_const_smul g) isLocalDiffeomorph_quotientMk.contMDiff]
  exact Subtype.ext <| by
    rw [coe_mpullback, coe_mpullback, hcomp]

end QuotientDescent

end FunSMulAndQuotient

end TauCeti.SmoothForm

namespace TauCeti.SmoothTwoForm

section AlmostComplexFunSMul

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- Multiplying a `J`-invariant smooth two-form by any smooth real function preserves
`J`-invariance. -/
private theorem invariant_funSMulₗ (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (hσ : σ.Invariant J) :
    SmoothTwoForm.Invariant (SmoothForm.funSMulₗ f σ) J :=
  invariant_iff.mpr fun x v w ↦ by
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
      invariant_iff.mp hσ x v w]

/-- Multiplying a smooth two-form taming `J` by a nowhere-nonpositive smooth real function
preserves tameness. -/
private theorem tames_funSMulₗ_of_pos {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯} (hf : ∀ x, 0 < f x)
    (hσ : σ.Tames J) : SmoothTwoForm.Tames (SmoothForm.funSMulₗ f σ) J :=
  tames_iff.mpr fun x v hv ↦ by
    rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [← SmoothBundleForm.eval₂_apply]
    exact mul_pos (hf x) (tames_iff.mp hσ x v hv)

/-- Multiplying a `J`-compatible smooth two-form by a strictly positive smooth real function
preserves `J`-compatibility. -/
private theorem compatible_funSMulₗ_of_pos {f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯} (hf : ∀ x, 0 < f x)
    (hσ : σ.Compatible J) : SmoothTwoForm.Compatible (SmoothForm.funSMulₗ f σ) J :=
  ⟨invariant_funSMulₗ f hσ.invariant, tames_funSMulₗ_of_pos hf hσ.tames⟩

end AlmostComplexFunSMul

section LocallyConformallyKahler

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth real two-form `σ` on a complex manifold `M` modelled on `𝓘(ℂ, E)` is **locally
conformally Kähler (LCK) with Lee one-form `θ`** when `σ` is compatible with the canonical almost
complex structure `SmoothAlmostComplexStructure.ofComplexManifold E M`, `θ` is `d`-closed, and
`dσ = θ ∧ σ`. -/
def IsLocallyConformallyKahlerWith (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) : Prop :=
  σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
    θ.IsClosed ∧
    mextDeriv σ.1 = (SmoothForm.wedge θ σ).1

/-- A smooth real two-form `σ` on a complex manifold `M` modelled on `𝓘(ℂ, E)` is **locally
conformally Kähler (LCK)** if it admits a smooth closed Lee one-form `θ` with `dσ = θ ∧ σ`. -/
def IsLocallyConformallyKahler (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∃ θ : SmoothForm 𝓘(ℝ, E) M ℝ 1, σ.IsLocallyConformallyKahlerWith E θ

variable {E} {σ σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} {θ θ₁ θ₂ : SmoothForm 𝓘(ℝ, E) M ℝ 1}

/-- Definitional characterization of `SmoothTwoForm.IsLocallyConformallyKahlerWith`. -/
theorem isLocallyConformallyKahlerWith_def (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) :
    σ.IsLocallyConformallyKahlerWith E θ ↔
      σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
        θ.IsClosed ∧
        mextDeriv σ.1 = (SmoothForm.wedge θ σ).1 := Iff.rfl

/-- Unfolding characterization of `SmoothTwoForm.IsLocallyConformallyKahlerWith`. -/
@[simp, grind =]
theorem isLocallyConformallyKahlerWith_iff :
    σ.IsLocallyConformallyKahlerWith E θ ↔
      σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
        θ.IsClosed ∧
        mextDeriv σ.1 = (SmoothForm.wedge θ σ).1 := Iff.rfl

/-- Definitional characterization of `SmoothTwoForm.IsLocallyConformallyKahler`. -/
theorem isLocallyConformallyKahler_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsLocallyConformallyKahler E ↔
      ∃ θ : SmoothForm 𝓘(ℝ, E) M ℝ 1, σ.IsLocallyConformallyKahlerWith E θ := Iff.rfl

/-- Unfolding characterization of `SmoothTwoForm.IsLocallyConformallyKahler`. -/
@[simp, grind =]
theorem isLocallyConformallyKahler_iff :
    σ.IsLocallyConformallyKahler E ↔
      ∃ θ : SmoothForm 𝓘(ℝ, E) M ℝ 1,
        σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
          θ.IsClosed ∧
          mextDeriv σ.1 = (SmoothForm.wedge θ σ).1 := Iff.rfl

/-- Every LCK form with Lee form `θ` is compatible with `ofComplexManifold E M`. -/
theorem IsLocallyConformallyKahlerWith.compatible (hσ : σ.IsLocallyConformallyKahlerWith E θ) :
    σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) := hσ.1

/-- Every LCK form with Lee form `θ` is invariant under `ofComplexManifold E M`. -/
theorem IsLocallyConformallyKahlerWith.invariant (hσ : σ.IsLocallyConformallyKahlerWith E θ) :
    σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := hσ.1.invariant

/-- Every LCK form with Lee form `θ` tames `ofComplexManifold E M`. -/
theorem IsLocallyConformallyKahlerWith.tames (hσ : σ.IsLocallyConformallyKahlerWith E θ) :
    σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M) := hσ.1.tames

/-- Every LCK form with Lee form `θ` is fiberwise nondegenerate. -/
theorem IsLocallyConformallyKahlerWith.isNondegenerate
    (hσ : σ.IsLocallyConformallyKahlerWith E θ) : σ.IsNondegenerate := hσ.1.isNondegenerate

/-- The Lee one-form `θ` of an LCK pair `(σ, θ)` is `d`-closed. -/
theorem IsLocallyConformallyKahlerWith.isClosed_leeForm
    (hσ : σ.IsLocallyConformallyKahlerWith E θ) : θ.IsClosed := hσ.2.1

/-- An LCK pair `(σ, θ)` satisfies the exterior differential identity `dσ = θ ∧ σ`. -/
theorem IsLocallyConformallyKahlerWith.mextDeriv_eq
    (hσ : σ.IsLocallyConformallyKahlerWith E θ) :
    mextDeriv σ.1 = (SmoothForm.wedge θ σ).1 := hσ.2.2

/-- Bundled exterior derivative form `mextDerivₗ 𝓘(ℝ, E) 2 σ = SmoothForm.wedge θ σ` of an LCK
pair `(σ, θ)`. -/
theorem IsLocallyConformallyKahlerWith.mextDerivₗ_eq
    (hσ : σ.IsLocallyConformallyKahlerWith E θ) :
    mextDerivₗ 𝓘(ℝ, E) 2 σ = SmoothForm.wedge θ σ :=
  Subtype.ext <| (mextDerivₗ_apply 𝓘(ℝ, E) 2 σ).trans hσ.mextDeriv_eq

/-- Forgetting the explicit Lee form yields `IsLocallyConformallyKahler`. -/
theorem IsLocallyConformallyKahlerWith.isLocallyConformallyKahler
    (hσ : σ.IsLocallyConformallyKahlerWith E θ) : σ.IsLocallyConformallyKahler E := ⟨θ, hσ⟩

/-- Every LCK form is compatible with `ofComplexManifold E M`. -/
theorem IsLocallyConformallyKahler.compatible (hσ : σ.IsLocallyConformallyKahler E) :
    σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  let ⟨_, h⟩ := hσ; h.compatible

/-- Every LCK form is invariant under `ofComplexManifold E M`. -/
theorem IsLocallyConformallyKahler.invariant (hσ : σ.IsLocallyConformallyKahler E) :
    σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  hσ.compatible.invariant

/-- Every LCK form tames `ofComplexManifold E M`. -/
theorem IsLocallyConformallyKahler.tames (hσ : σ.IsLocallyConformallyKahler E) :
    σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  hσ.compatible.tames

/-- Every LCK form is fiberwise nondegenerate. -/
theorem IsLocallyConformallyKahler.isNondegenerate (hσ : σ.IsLocallyConformallyKahler E) :
    σ.IsNondegenerate :=
  hσ.compatible.isNondegenerate

/-! ### Bridge to Kähler forms, cone operations, and Lee-form uniqueness -/

/-- A smooth two-form is Kähler if and only if it is locally conformally Kähler with zero Lee
form. -/
theorem isKahler_iff_isLocallyConformallyKahlerWith_zero :
    σ.IsKahler E ↔ σ.IsLocallyConformallyKahlerWith E 0 := by
  rw [isKahler_iff, isLocallyConformallyKahlerWith_iff, SmoothForm.isClosed_def]
  simp only [SmoothForm.isClosed_zero, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    true_and, and_comm]

/-- Every Kähler form is locally conformally Kähler with zero Lee form. -/
theorem IsKahler.isLocallyConformallyKahlerWith_zero (hσ : σ.IsKahler E) :
    σ.IsLocallyConformallyKahlerWith E 0 :=
  isKahler_iff_isLocallyConformallyKahlerWith_zero.mp hσ

/-- Every Kähler form is locally conformally Kähler. -/
theorem IsKahler.isLocallyConformallyKahler (hσ : σ.IsKahler E) :
    σ.IsLocallyConformallyKahler E :=
  ⟨0, hσ.isLocallyConformallyKahlerWith_zero⟩

/-- Scaling an LCK form by a positive real scalar preserves the Lee form `θ`. -/
theorem IsLocallyConformallyKahlerWith.smul_of_pos {c : ℝ} (hc : 0 < c)
    (hσ : σ.IsLocallyConformallyKahlerWith E θ) :
    (c • σ).IsLocallyConformallyKahlerWith E θ := by
  refine ⟨hσ.compatible.smul_of_pos hc, hσ.isClosed_leeForm, ?_⟩
  rw [← mextDerivₗ_apply 𝓘(ℝ, E) 2 (c • σ), map_smul, hσ.mextDerivₗ_eq, map_smul,
    Submodule.coe_smul]

/-- Positive scalar multiplication preserves and reflects `IsLocallyConformallyKahlerWith E θ`. -/
theorem isLocallyConformallyKahlerWith_smul_iff_of_pos {c : ℝ} (hc : 0 < c) :
    (c • σ).IsLocallyConformallyKahlerWith E θ ↔ σ.IsLocallyConformallyKahlerWith E θ :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ hc.ne'] using h.smul_of_pos (inv_pos.mpr hc),
    fun h ↦ h.smul_of_pos hc⟩

/-- Scaling an LCK form by a positive real scalar preserves the LCK property. -/
theorem IsLocallyConformallyKahler.smul_of_pos {c : ℝ} (hc : 0 < c)
    (hσ : σ.IsLocallyConformallyKahler E) : (c • σ).IsLocallyConformallyKahler E :=
  let ⟨θ, hθ⟩ := hσ; ⟨θ, hθ.smul_of_pos hc⟩

/-- Positive scalar multiplication preserves and reflects `IsLocallyConformallyKahler E`. -/
theorem isLocallyConformallyKahler_smul_iff_of_pos {c : ℝ} (hc : 0 < c) :
    (c • σ).IsLocallyConformallyKahler E ↔ σ.IsLocallyConformallyKahler E :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ hc.ne'] using h.smul_of_pos (inv_pos.mpr hc),
    fun h ↦ h.smul_of_pos hc⟩

/-- Convex combinations of LCK forms sharing the same Lee form `θ` remain LCK with Lee form `θ`. -/
theorem IsLocallyConformallyKahlerWith.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (h₁ : σ₁.IsLocallyConformallyKahlerWith E θ)
    (h₂ : σ₂.IsLocallyConformallyKahlerWith E θ) :
    (s • σ₁ + t • σ₂).IsLocallyConformallyKahlerWith E θ := by
  refine ⟨h₁.compatible.convex_combination hs ht hst h₂.compatible, h₁.isClosed_leeForm, ?_⟩
  rw [← mextDerivₗ_apply 𝓘(ℝ, E) 2 (s • σ₁ + t • σ₂), map_add, map_smul, map_smul,
    h₁.mextDerivₗ_eq, h₂.mextDerivₗ_eq, map_add, map_smul, map_smul]

/-- On complex curves (`finrank ℂ E = 1`), every two-form compatible with the complex structure is
automatically Kähler, hence locally conformally Kähler with zero Lee form. -/
theorem isLocallyConformallyKahler_of_compatible_of_finrank_eq_one
    (hdim : Module.finrank ℂ E = 1)
    (hσ : σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    σ.IsKahler E ∧ σ.IsLocallyConformallyKahlerWith E 0 := by
  have : Module.Finite ℂ E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hdimR : Module.finrank ℝ E ≤ 2 := by
    have h2 : Module.finrank ℝ E = 2 * Module.finrank ℂ E := finrank_real_of_complex E
    omega
  have hkah : σ.IsKahler E := isKahler_iff.mpr ⟨SmoothForm.isClosed_of_finrank_le hdimR σ, hσ⟩
  exact ⟨hkah, hkah.isLocallyConformallyKahlerWith_zero⟩

/-- **Lee-form uniqueness in complex dimension at least two**: if `finrank ℂ E ≥ 2`, then wedging
with an LCK two-form `σ` is injective on `1`-forms, so the Lee one-form of `(σ, θ)` is uniquely
determined by `σ`. -/
theorem IsLocallyConformallyKahlerWith.eq_of_finrank_ge
    (hdim : 2 ≤ Module.finrank ℂ E)
    (h₁ : σ.IsLocallyConformallyKahlerWith E θ₁)
    (h₂ : σ.IsLocallyConformallyKahlerWith E θ₂) : θ₁ = θ₂ := by
  have hdiff : SmoothForm.wedge (θ₁ - θ₂) σ = 0 := by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact Subtype.ext (h₁.mextDeriv_eq.symm.trans h₂.mextDeriv_eq)
  rw [← sub_eq_zero]
  ext x u
  have hu : u = ![u 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hu]
  change ((θ₁ - θ₂).1 x) ![u 0] = 0
  set v : TangentSpace 𝓘(ℝ, E) x := u 0
  set α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ := (θ₁ - θ₂).1 x
  let L : E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ (0 : Fin 1)).symm α
  have hL (y : TangentSpace 𝓘(ℝ, E) x) : α ![y] = L y := by
    have hα : α = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ
        (0 : Fin 1) L :=
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ
        (0 : Fin 1)).apply_symm_apply α).symm
    conv_lhs => rw [hα]
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]; rfl
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hJ_lin : ∀ a : E, J x a = Complex.I • a :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x
  by_contra hv_ne
  let Λ : E →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ ⟨L y, -L (Complex.I • y)⟩
      map_add' := fun y₁ y₂ ↦ Complex.ext (by simp [map_add])
        (by simp [smul_add, map_add]; ring)
      map_smul' := fun c y ↦ by
        have hcy : c • y = c.re • y + c.im • (Complex.I • y) := by
          have hc' : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
          nth_rw 1 [hc']; rw [add_smul, mul_smul]; rfl
        have hIcy : Complex.I • (c • y) = (-c.im) • y + c.re • (Complex.I • y) := by
          rw [smul_smul]
          have hIc : Complex.I * c = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I :=
            Complex.ext (by simp) (by simp)
          rw [hIc, add_smul, mul_smul]; rfl
        refine Complex.ext ?_ ?_
        · simp only [RingHom.id_apply, smul_eq_mul, Complex.mul_re]
          rw [hcy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
        · simp only [RingHom.id_apply, smul_eq_mul, Complex.mul_im]
          rw [hIcy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring }
  have hker_nontriv : ∃ z : E, z ≠ 0 ∧ Λ z = 0 := by
    by_contra htriv
    push Not at htriv
    have hinj : Function.Injective Λ :=
      (injective_iff_map_eq_zero Λ).mpr fun z hz ↦ by_contra fun hzne ↦ htriv z hzne hz
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self ℂ] at hle
    omega
  obtain ⟨zE, hzE_ne, hzE_ker⟩ := hker_nontriv
  set z : TangentSpace 𝓘(ℝ, E) x := zE
  have hz_ne : z ≠ 0 := hzE_ne
  have hαz : α ![z] = 0 := by
    rw [hL z]
    exact congrArg Complex.re hzE_ker
  have hαJz : α ![J x z] = 0 := by
    rw [hL (J x z), hJ_lin zE]
    have him : -(L (Complex.I • zE)) = 0 := congrArg Complex.im hzE_ker
    linarith
  have hzJz : 0 < σ.eval₂ x z (J x z) := tames_iff.mp h₁.tames x z hz_ne
  have hw0 : (SmoothForm.wedge (θ₁ - θ₂) σ).1 x
      (Matrix.vecCons v ![z, J x z] ∘ Fin.cast (Nat.add_comm 1 2)) = 0 := by
    rw [hdiff]; rfl
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply'] at hw0
  have hw_kill : ∀ i : Fin 2, α ![![z, J x z] i] = 0 := by
    intro i; fin_cases i
    · exact hαz
    · exact hαJz
  rw [ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α (σ.1 x)
    v ![z, J x z] hw_kill, ContinuousLinearMap.mul_apply',
    ← SmoothBundleForm.eval₂_apply] at hw0
  exact hv_ne ((mul_eq_zero.mp hw0).resolve_right hzJz.ne')

/-! ### Conformal rescaling and exact-Lee-form global Kählerization -/

/-- **Conformal rescaling of LCK forms**: multiplying an LCK form `σ` (with Lee form `θ`) by
`exp f` for any smooth real potential `f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` yields an LCK form with
shifted Lee form `θ + df`. -/
theorem IsLocallyConformallyKahlerWith.funSMulₗ_exp (hσ : σ.IsLocallyConformallyKahlerWith E θ)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm.IsLocallyConformallyKahlerWith E (SmoothForm.funSMulₗ f.exp σ)
      (θ + mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)) := by
  refine ⟨compatible_funSMulₗ_of_pos (ContMDiffMap.exp_pos f) hσ.compatible,
    hσ.isClosed_leeForm.add (SmoothForm.isClosed_mextDerivₗ _), ?_⟩
  funext x
  ext v
  have hv_cast : (v ∘ Fin.cast (show 0 + 1 + 2 = 2 + 1 by omega)) = v :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [SmoothForm.mextDeriv_funSMulₗ_exp_apply, hv_cast, hσ.mextDeriv_eq, map_add,
    LinearMap.add_apply]
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.coe_wedge]
  have hdf : (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)).1 =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) f) := by
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  have hexp_wedge : Real.exp (f x) * (RoughForm.wedge θ.1 σ.1 x v) =
      RoughForm.wedge θ.1 (SmoothForm.funSMulₗ f.exp σ).1 x v := by
    rw [SmoothForm.coe_funSMulₗ, RoughForm.wedge_apply, RoughForm.wedge_apply]
    simp only [ContMDiffMap.exp_apply, ContinuousAlternatingMap.smul_apply]
    rw [← smul_eq_mul, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_comm]; congr 1
    simp only [smul_eq_mul]; ring
  rw [hdf, hexp_wedge, add_comm]

/-- Conformal rescaling by `exp f` preserves and reflects the LCK relation, shifting the Lee form
by `df`. -/
theorem isLocallyConformallyKahlerWith_funSMulₗ_exp_iff (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm.IsLocallyConformallyKahlerWith E (SmoothForm.funSMulₗ f.exp σ)
      (θ + mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)) ↔
      σ.IsLocallyConformallyKahlerWith E θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.funSMulₗ_exp f⟩
  have hneg := h.funSMulₗ_exp (-f)
  have hform : SmoothForm.funSMulₗ (-f).exp (SmoothForm.funSMulₗ f.exp σ) = σ := by
    rw [← SmoothForm.funSMulₗ_mul_left, ContMDiffMap.exp_neg_mul_exp,
      SmoothForm.funSMulₗ_one_left]
  have hlee : θ + mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f) +
      mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (-f)) = θ := by
    have hof : SmoothForm.ofFunction (-f) = -SmoothForm.ofFunction f := by
      simpa only [SmoothForm.ofFunctionₗ_apply] using SmoothForm.ofFunctionₗ.map_neg f
    rw [hof, map_neg, add_neg_cancel_right]
  rwa [hform, hlee] at hneg

/-- Conformal rescaling by `exp f` preserves `IsLocallyConformallyKahler`. -/
theorem IsLocallyConformallyKahler.funSMulₗ_exp (hσ : σ.IsLocallyConformallyKahler E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm.IsLocallyConformallyKahler E (SmoothForm.funSMulₗ f.exp σ) :=
  let ⟨_, hθ⟩ := hσ; ⟨_, hθ.funSMulₗ_exp f⟩

/-- Conformal rescaling by `exp f` preserves and reflects `IsLocallyConformallyKahler`. -/
theorem isLocallyConformallyKahler_funSMulₗ_exp_iff (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm.IsLocallyConformallyKahler E (SmoothForm.funSMulₗ f.exp σ) ↔
      σ.IsLocallyConformallyKahler E :=
  ⟨fun h ↦ by
    have hform : SmoothForm.funSMulₗ (-f).exp (SmoothForm.funSMulₗ f.exp σ) = σ := by
      rw [← SmoothForm.funSMulₗ_mul_left, ContMDiffMap.exp_neg_mul_exp,
        SmoothForm.funSMulₗ_one_left]
    exact hform ▸ h.funSMulₗ_exp (-f), fun h ↦ h.funSMulₗ_exp f⟩

/-- **Global conformal Kählerization of exact Lee forms**: if `σ` is LCK with exact Lee form
`θ = df`, then `exp (-f) • σ` is a global Kähler form on `M`. -/
theorem isKahler_exp_neg_smul_of_exact (hσ : σ.IsLocallyConformallyKahlerWith E θ)
    {f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hθ : θ = mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)) :
    SmoothTwoForm.IsKahler E (SmoothForm.funSMulₗ (-f).exp σ) := by
  rw [isKahler_iff_isLocallyConformallyKahlerWith_zero]
  have hres := hσ.funSMulₗ_exp (-f)
  have hof : SmoothForm.ofFunction (-f) = -SmoothForm.ofFunction f := by
    simpa only [SmoothForm.ofFunctionₗ_apply] using SmoothForm.ofFunctionₗ.map_neg f
  rw [hθ, hof, map_neg, add_neg_cancel] at hres
  exact hres

/-- Conversely, rescaling any Kähler form `σ` by `exp f` produces an LCK form with exact Lee
form `df`. -/
theorem isLocallyConformallyKahlerWith_exp_smul_of_isKahler (hσ : σ.IsKahler E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm.IsLocallyConformallyKahlerWith E (SmoothForm.funSMulₗ f.exp σ)
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)) := by
  simpa only [zero_add] using hσ.isLocallyConformallyKahlerWith_zero.funSMulₗ_exp f

/-- Exact-Lee-form LCK characterization: `σ` is LCK with exact Lee form `df` if and only if
`exp (-f) • σ` is Kähler. -/
theorem isLocallyConformallyKahlerWith_exact_iff_isKahler_exp_neg_smul
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.IsLocallyConformallyKahlerWith E (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)) ↔
      SmoothTwoForm.IsKahler E (SmoothForm.funSMulₗ (-f).exp σ) := by
  refine ⟨fun h ↦ isKahler_exp_neg_smul_of_exact h rfl, fun h ↦ ?_⟩
  have h1 := isLocallyConformallyKahlerWith_exp_smul_of_isKahler h f
  have hform : SmoothForm.funSMulₗ f.exp (SmoothForm.funSMulₗ (-f).exp σ) = σ := by
    rw [← SmoothForm.funSMulₗ_mul_left, ContMDiffMap.exp_mul_exp_neg,
      SmoothForm.funSMulₗ_one_left]
  rwa [hform] at h1

/-! ### Pullback along local biholomorphisms and descent to orbit quotients -/

section PullbackAndQuotient

variable {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {τ : SmoothTwoForm 𝓘(ℝ, E') N} {η : SmoothForm 𝓘(ℝ, E') N ℝ 1}

/-- Pullback along a smooth local biholomorphism preserves LCK pairs `(τ, η)`. -/
theorem IsLocallyConformallyKahlerWith.mpullback_of_isLocalDiffeomorph {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (hτ : τ.IsLocallyConformallyKahlerWith E' η) :
    SmoothTwoForm.IsLocallyConformallyKahlerWith E
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff τ)
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff η) := by
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  refine ⟨⟨?_, ?_⟩, hτ.isClosed_leeForm.mpullback f hfR.contMDiff, ?_⟩
  · rw [invariant_iff]; intro x v w
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hcomm v, hcomm w]
    exact invariant_iff.mp hτ.invariant (f x) _ _
  · rw [tames_iff]; intro x v hv
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v
    have hinj := (hfR.isInvertible_mfderiv (by simp) x).injective
    rw [SmoothForm.eval₂_mpullback, hcomm]
    exact tames_iff.mp hτ.tames (f x) _ fun h0 ↦ hv ((injective_iff_map_eq_zero _).mp hinj v h0)
  · rw [← mextDerivₗ_apply 𝓘(ℝ, E) 2, SmoothForm.mextDerivₗ_mpullback, hτ.mextDerivₗ_eq]
    exact congrArg Subtype.val (SmoothForm.mpullback_wedge f hfR.contMDiff η τ)

/-- Pullback along a smooth local biholomorphism preserves `IsLocallyConformallyKahler`. -/
theorem IsLocallyConformallyKahler.mpullback_of_isLocalDiffeomorph {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (hτ : τ.IsLocallyConformallyKahler E') :
    SmoothTwoForm.IsLocallyConformallyKahler E
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff τ) :=
  let ⟨_, hη⟩ := hτ; ⟨_, hη.mpullback_of_isLocalDiffeomorph hf⟩

/-- Along a surjective smooth local biholomorphism, pullback preserves and reflects LCK pairs
`(τ, η)`. -/
theorem isLocallyConformallyKahlerWith_mpullback_iff_of_surjective {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hsurj : Function.Surjective f) :
    SmoothTwoForm.IsLocallyConformallyKahlerWith E
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff τ)
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff η) ↔
      τ.IsLocallyConformallyKahlerWith E' η := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mpullback_of_isLocalDiffeomorph hf⟩
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  refine ⟨⟨?_, ?_⟩, (hfR.isClosed_mpullback_iff hsurj).mp h.isClosed_leeForm, ?_⟩
  · rw [invariant_iff]; intro y v w
    obtain ⟨x, rfl⟩ := hsurj y
    have hinv := hfR.isInvertible_mfderiv (by simp) x
    obtain ⟨v₀, rfl⟩ := hinv.surjective v; obtain ⟨w₀, rfl⟩ := hinv.surjective w
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
    rw [← hcomm v₀, ← hcomm w₀, ← SmoothForm.eval₂_mpullback f hfR.contMDiff,
      ← SmoothForm.eval₂_mpullback f hfR.contMDiff]
    exact invariant_iff.mp h.invariant x v₀ w₀
  · rw [tames_iff]; intro y v hv
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨v₀, rfl⟩ := (hfR.isInvertible_mfderiv (by simp) x).surjective v
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v₀
    rw [← hcomm, ← SmoothForm.eval₂_mpullback f hfR.contMDiff]
    exact tames_iff.mp h.tames x v₀ fun h0 ↦ hv (by simp [h0])
  · have hpb : SmoothForm.mpullback f hfR.contMDiff (mextDerivₗ 𝓘(ℝ, E') 2 τ) =
        SmoothForm.mpullback f hfR.contMDiff (SmoothForm.wedge η τ) := by
      rw [← SmoothForm.mextDerivₗ_mpullback, h.mextDerivₗ_eq, SmoothForm.mpullback_wedge]
    have hpb_rough : TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E') f (mextDeriv τ.1) =
        TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E') f (SmoothForm.wedge η τ).1 := by
      simpa only [SmoothForm.coe_mpullback, mextDerivₗ_apply] using congrArg Subtype.val hpb
    exact hfR.mpullback_injective (by simp) hsurj hpb_rough

/-- Pullback along a biholomorphism `Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N` preserves and reflects
`IsLocallyConformallyKahlerWith`. -/
theorem isLocallyConformallyKahlerWith_mpullback_diffeomorph_iff
    (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) :
    SmoothTwoForm.IsLocallyConformallyKahlerWith E
      (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff τ)
      (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff η) ↔
      τ.IsLocallyConformallyKahlerWith E' η :=
  isLocallyConformallyKahlerWith_mpullback_iff_of_surjective Φ.isLocalDiffeomorph Φ.surjective

/-- Pullback along a biholomorphism `Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N` preserves and reflects
`IsLocallyConformallyKahler`. -/
theorem isLocallyConformallyKahler_mpullback_diffeomorph_iff
    (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) :
    SmoothTwoForm.IsLocallyConformallyKahler E
      (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff τ) ↔
      τ.IsLocallyConformallyKahler E' := by
  refine ⟨?_, fun h ↦ h.mpullback_of_isLocalDiffeomorph Φ.isLocalDiffeomorph⟩
  rintro ⟨θ₀, hθ₀⟩
  let η₀ := SmoothForm.mpullback Φ.symm (Φ.symm.isLocalDiffeomorph.restrictScalars ℝ).contMDiff θ₀
  have hθ₀_eq : SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff η₀ =
      θ₀ := by
    have hcomp : (Φ.symm : N → M) ∘ (Φ : M → N) = id := funext Φ.left_inv
    rw [← LinearMap.comp_apply,
      ← SmoothForm.mpullback_comp Φ Φ.symm
        (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (Φ.symm.isLocalDiffeomorph.restrictScalars ℝ).contMDiff]
    exact Subtype.ext (by simp [hcomp])
  rw [← hθ₀_eq] at hθ₀
  exact ⟨η₀, (isLocallyConformallyKahlerWith_mpullback_diffeomorph_iff Φ).mp hθ₀⟩

section OrbitQuotient

variable {G : Type*} [Group G] [MulAction G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M]
  [ContMDiffConstSMul 𝓘(ℂ, E) ∞ G M]

/-- Descent of LCK pairs `(σ, θ)` to the complex quotient manifold
`MulAction.orbitRel.Quotient G M`: a `G`-invariant two-form `σ` and `G`-invariant one-form `θ` on
`M` descend to an LCK pair on `M ⧸ G` if and only if `(σ, θ)` is LCK on `M`. -/
theorem isLocallyConformallyKahlerWith_quotient_iff
    [ContMDiffConstSMul 𝓘(ℝ, E) ∞ G M]
    {hσ_inv : ∀ g : G,
      SmoothForm.mpullback (g • ·) (contMDiff_const_smul (I := 𝓘(ℝ, E)) g) σ = σ}
    {hθ_inv : ∀ g : G,
      SmoothForm.mpullback (g • ·) (contMDiff_const_smul (I := 𝓘(ℝ, E)) g) θ = θ} :
    SmoothTwoForm.IsLocallyConformallyKahlerWith E
      (SmoothForm.descend σ hσ_inv) (SmoothForm.descend θ hθ_inv) ↔
      σ.IsLocallyConformallyKahlerWith E θ := by
  have hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Quotient.mk (MulAction.orbitRel G M)) :=
    isLocalDiffeomorph_quotientMk
  rw [← isLocallyConformallyKahlerWith_mpullback_iff_of_surjective hπ Quotient.mk_surjective]
  have hpb_σ : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
      (hπ.restrictScalars ℝ).contMDiff (SmoothForm.descend σ hσ_inv) = σ :=
    SmoothForm.mpullback_quotientMk_descend
  have hpb_θ : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
      (hπ.restrictScalars ℝ).contMDiff (SmoothForm.descend θ hθ_inv) = θ :=
    SmoothForm.mpullback_quotientMk_descend
  rw [hpb_σ, hpb_θ]

/-- **Quotient characterization of LCK manifolds**: under a free, properly discontinuous action of
`G` by biholomorphisms on `M`, the complex quotient `MulAction.orbitRel.Quotient G M` admits a
locally conformally Kähler two-form if and only if `M` admits a `G`-invariant LCK two-form with a
`G`-invariant Lee one-form. -/
theorem exists_isLocallyConformallyKahler_quotient_iff :
    (∃ ω_Q : SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient G M),
      ω_Q.IsLocallyConformallyKahler E) ↔
      ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1),
        (∀ g : G, SmoothForm.mpullback (g • ·)
          ((ContMDiffConstSMul.restrictScalars ℝ
            (inferInstance : ContMDiffConstSMul 𝓘(ℂ, E) ∞ G M)).contMDiff_const_smul g) σ = σ) ∧
        (∀ g : G, SmoothForm.mpullback (g • ·)
          ((ContMDiffConstSMul.restrictScalars ℝ
            (inferInstance : ContMDiffConstSMul 𝓘(ℂ, E) ∞ G M)).contMDiff_const_smul g) θ = θ) ∧
        σ.IsLocallyConformallyKahlerWith E θ := by
  let _ : ContMDiffConstSMul 𝓘(ℝ, E) ∞ G M :=
    ContMDiffConstSMul.restrictScalars ℝ (inferInstance : ContMDiffConstSMul 𝓘(ℂ, E) ∞ G M)
  have hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Quotient.mk (MulAction.orbitRel G M)) :=
    isLocalDiffeomorph_quotientMk
  refine ⟨?_, ?_⟩
  · rintro ⟨ω_Q, θ_Q, hLCK⟩
    refine ⟨SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (hπ.restrictScalars ℝ).contMDiff ω_Q,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (hπ.restrictScalars ℝ).contMDiff θ_Q,
      (SmoothForm.exists_mpullback_quotientMk_eq_iff _).mp ⟨ω_Q, rfl⟩,
      (SmoothForm.exists_mpullback_quotientMk_eq_iff _).mp ⟨θ_Q, rfl⟩,
      hLCK.mpullback_of_isLocalDiffeomorph hπ⟩
  · rintro ⟨σ, θ, hσ_inv, hθ_inv, hLCK⟩
    exact ⟨SmoothForm.descend σ hσ_inv, SmoothForm.descend θ hθ_inv,
      isLocallyConformallyKahlerWith_quotient_iff.mpr hLCK⟩

/-- In complex dimension at least two, Lee-form uniqueness makes `G`-invariance of the Lee form
automatic for any `G`-invariant LCK form on `M`: the orbit quotient `M ⧸ G` admits an LCK form if
and only if `M` admits a `G`-invariant LCK form. -/
theorem exists_isLocallyConformallyKahler_quotient_iff_of_finrank_ge
    (hdim : 2 ≤ Module.finrank ℂ E) :
    (∃ ω_Q : SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient G M),
      ω_Q.IsLocallyConformallyKahler E) ↔
      ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M,
        (∀ g : G, SmoothForm.mpullback (g • ·)
          ((ContMDiffConstSMul.restrictScalars ℝ
            (inferInstance : ContMDiffConstSMul 𝓘(ℂ, E) ∞ G M)).contMDiff_const_smul g) σ = σ) ∧
        σ.IsLocallyConformallyKahler E := by
  rw [exists_isLocallyConformallyKahler_quotient_iff]
  refine ⟨fun ⟨σ, θ, hσ_inv, _, hLCK⟩ ↦ ⟨σ, hσ_inv, θ, hLCK⟩, ?_⟩
  rintro ⟨σ, hσ_inv, θ, hLCK⟩
  refine ⟨σ, θ, hσ_inv, fun g ↦ ?_, hLCK⟩
  let Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M := Diffeomorph.constSmul 𝓘(ℂ, E) ∞ g
  have hΦ_coe : (Φ : M → M) = (g • ·) := funext fun x ↦ Diffeomorph.constSmul_apply g x
  have hΦ_diffeo : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (g • ·) :=
    hΦ_coe ▸ Φ.isLocalDiffeomorph
  have hΦ_LCK : SmoothTwoForm.IsLocallyConformallyKahlerWith E
      (SmoothForm.mpullback (g • ·) (hΦ_diffeo.restrictScalars ℝ).contMDiff σ)
      (SmoothForm.mpullback (g • ·) (hΦ_diffeo.restrictScalars ℝ).contMDiff θ) :=
    hLCK.mpullback_of_isLocalDiffeomorph hΦ_diffeo
  rw [hσ_inv g] at hΦ_LCK
  exact hΦ_LCK.eq_of_finrank_ge hdim hLCK

end OrbitQuotient

end PullbackAndQuotient

end LocallyConformallyKahler

/-! ### Non-vacuity and strict separation from `IsKahler` on `ℂ × ℂ` -/

section Witnesses

/-- Standard Euclidean Kähler two-form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` on `ℂ × ℂ`. -/
def complexTwoSpaceStdKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm +
    SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm

/-- Definitional formula for `SmoothTwoForm.complexTwoSpaceStdKahlerForm`. -/
theorem complexTwoSpaceStdKahlerForm_def :
    complexTwoSpaceStdKahlerForm =
      SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm +
        SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm := by
  rw [complexTwoSpaceStdKahlerForm]

/-- The standard Euclidean two-form `complexTwoSpaceStdKahlerForm` on `ℂ × ℂ` is Kähler. -/
theorem isKahler_complexTwoSpaceStdKahlerForm :
    complexTwoSpaceStdKahlerForm.IsKahler (ℂ × ℂ) := by
  have hfst_eval (p : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff
          complexPlaneKahlerForm).eval₂ p v w =
        (NormedSpace.fromTangentSpace p v).1.re * (NormedSpace.fromTangentSpace p w).1.im -
          (NormedSpace.fromTangentSpace p v).1.im * (NormedSpace.fromTangentSpace p w).1.re := by
    rw [SmoothForm.eval₂_mpullback, complexPlaneKahlerForm_eval₂]
    have hmf (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
        NormedSpace.fromTangentSpace p.1 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst p u) =
          (NormedSpace.fromTangentSpace p u).1 := by
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]; rfl
    rw [hmf, hmf]
  have hsnd_eval (p : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      (SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff
          complexPlaneKahlerForm).eval₂ p v w =
        (NormedSpace.fromTangentSpace p v).2.re * (NormedSpace.fromTangentSpace p w).2.im -
          (NormedSpace.fromTangentSpace p v).2.im * (NormedSpace.fromTangentSpace p w).2.re := by
    rw [SmoothForm.eval₂_mpullback, complexPlaneKahlerForm_eval₂]
    have hmf (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
        NormedSpace.fromTangentSpace p.2 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.snd p u) =
          (NormedSpace.fromTangentSpace p u).2 := by
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_eq_fderiv, hasFDerivAt_snd.fderiv]; rfl
    rw [hmf, hmf]
  have hJ_prod (p : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      NormedSpace.fromTangentSpace p
          (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v) =
        Complex.I • NormedSpace.fromTangentSpace p v :=
    (NormedSpace.fromTangentSpace_apply p _).trans
      ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) (M := ℂ × ℂ) p v).trans
        (congrArg (Complex.I • ·) (NormedSpace.fromTangentSpace_apply p v).symm))
  refine isKahler_iff.mpr ⟨(isKahler_complexPlaneKahlerForm.isClosed.mpullback _ _).add
    (isKahler_complexPlaneKahlerForm.isClosed.mpullback _ _), ⟨?_, ?_⟩⟩
  · rw [invariant_iff]; intro p v w
    rw [complexTwoSpaceStdKahlerForm_def, SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_add,
      hfst_eval, hsnd_eval, hfst_eval, hsnd_eval, hJ_prod, hJ_prod]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    ring
  · rw [tames_iff]; intro p v hv
    rw [complexTwoSpaceStdKahlerForm_def, SmoothBundleForm.eval₂_add, hfst_eval, hsnd_eval,
      hJ_prod]
    set u : ℂ × ℂ := NormedSpace.fromTangentSpace p v
    have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace p).injective
      (h0.trans (map_zero _).symm))
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    have hsq : 0 < Complex.normSq u.1 + Complex.normSq u.2 := by
      rcases not_and_or.mp (mt Prod.ext_iff.mpr hu) with h1 | h2
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h1) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h2)
    rw [Complex.normSq_apply, Complex.normSq_apply] at hsq
    linarith

/-- Smooth linear real coordinate `p ↦ p.1.re` on `ℂ × ℂ`. -/
def complexTwoSpaceRealFst : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ p.1.re, (Complex.reCLM.contDiff.comp contDiff_fst).contMDiff⟩

/-- Definitional formula for `SmoothTwoForm.complexTwoSpaceRealFst`. -/
theorem complexTwoSpaceRealFst_def :
    (complexTwoSpaceRealFst : ℂ × ℂ → ℝ) = fun p ↦ p.1.re := by
  rw [complexTwoSpaceRealFst]; rfl

/-- Pointwise evaluation of `SmoothTwoForm.complexTwoSpaceRealFst`. -/
@[simp, grind =]
theorem complexTwoSpaceRealFst_apply (p : ℂ × ℂ) :
    complexTwoSpaceRealFst p = p.1.re :=
  congrFun complexTwoSpaceRealFst_def p

/-- Conformally rescaled two-form `exp(Re z₁) • (dx₁ ∧ dy₁ + dx₂ ∧ dy₂)` on `ℂ × ℂ`. -/
def complexTwoSpaceLCKForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.funSMulₗ complexTwoSpaceRealFst.exp complexTwoSpaceStdKahlerForm

/-- Definitional formula for `SmoothTwoForm.complexTwoSpaceLCKForm`. -/
theorem complexTwoSpaceLCKForm_def :
    complexTwoSpaceLCKForm =
      SmoothForm.funSMulₗ complexTwoSpaceRealFst.exp complexTwoSpaceStdKahlerForm := by
  rw [complexTwoSpaceLCKForm]

/-- **Strict separation of `IsLocallyConformallyKahler` from `IsKahler` on `ℂ × ℂ`**:
`complexTwoSpaceLCKForm` is locally conformally Kähler on `ℂ × ℂ` with Lee one-form `d(Re z₁)`,
yet is not `d`-closed and therefore not Kähler. -/
theorem isLocallyConformallyKahler_and_not_isKahler_complexTwoSpaceLCKForm :
    complexTwoSpaceLCKForm.IsLocallyConformallyKahlerWith (ℂ × ℂ)
        (mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 0 (SmoothForm.ofFunction complexTwoSpaceRealFst)) ∧
      complexTwoSpaceLCKForm.IsLocallyConformallyKahler (ℂ × ℂ) ∧
      ¬ complexTwoSpaceLCKForm.IsKahler (ℂ × ℂ) := by
  have hlck : complexTwoSpaceLCKForm.IsLocallyConformallyKahlerWith (ℂ × ℂ)
      (mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 0 (SmoothForm.ofFunction complexTwoSpaceRealFst)) := by
    rw [complexTwoSpaceLCKForm_def]
    exact isLocallyConformallyKahlerWith_exp_smul_of_isKahler
      isKahler_complexTwoSpaceStdKahlerForm complexTwoSpaceRealFst
  refine ⟨hlck, hlck.isLocallyConformallyKahler, fun hkah ↦ ?_⟩
  have hzero : mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 0 (SmoothForm.ofFunction complexTwoSpaceRealFst) = 0 :=
    hlck.eq_of_finrank_ge (by simp) hkah.isLocallyConformallyKahlerWith_zero
  let p₀ : ℂ × ℂ := (0, 0)
  let e₁ : TangentSpace 𝓘(ℝ, ℂ × ℂ) p₀ := ((1 : ℂ), (0 : ℂ))
  have heval : (mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 0 (SmoothForm.ofFunction complexTwoSpaceRealFst)).1
      p₀ ![e₁] = 0 := by
    rw [hzero]; rfl
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    mvfderiv_eq_fderiv_apply, complexTwoSpaceRealFst_def] at heval
  have hre : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p₀ :=
    (Complex.reCLM.hasFDerivAt (x := p₀.1)).comp p₀ hasFDerivAt_fst
  rw [hre.fderiv] at heval
  exact one_ne_zero heval

end Witnesses

end TauCeti.SmoothTwoForm
end
