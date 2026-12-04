module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Planar ACL Characterization, Axis-Line Slicing, and Gluing of Weak Derivatives

For an open subset `Ω ⊆ ℝ²` (modeled on `EuclideanSpace ℝ (Fin 2)` with its Lebesgue measure
`volume`), this module develops the classical **ACL (absolute continuity on lines)**
characterization of planar weak derivatives:

1. **Horizontal and vertical slicing of `HasWeakFDerivOn`**: if `u : ℝ² → F` has weak Fréchet
   derivative `D` on an open rectangle `(a, b) × (c, d) ⊆ Ω` with `u` and `D` integrable on the
   rectangle, then for almost every `y ∈ (c, d)` the horizontal slice `x ↦ u (x, y)` has weak
   derivative `x ↦ D (x, y) e₀` on `(a, b)` (hence has an absolutely continuous representative on
   `[a, b]` satisfying the fundamental theorem of calculus), and analogously on vertical slices
   `y ↦ u (x, y)` for almost every `x ∈ (a, b)`.
2. **Oscillation / ACL lower bound on horizontal segments**: if `u` has weak Fréchet derivative `D`
   on an open rectangle `R = (a, b) × (c, d)` and agrees almost everywhere with constants `c_L` on
   a left strip `(a, a + δ) × (c, d)` and `c_R` on a right strip `(b - δ, b) × (c, d)`, then for
   almost every `y ∈ (c, d)` we have `|c_R - c_L| ≤ ∫ x in Ioo a b, ‖D (x, y)‖` and hence for
   every `1 ≤ q < ∞`,
   `(|c_R - c_L| ^ q) * (d - c) ≤ (b - a) ^ (q - 1) * ∫ z in R, ‖D z‖ ^ q`.
3. **Weak derivatives from globally Lipschitz coordinate slices**: if `u : ℝ² → F` is locally
   integrable on an open set `Ω ⊆ ℝ²`, `D : ℝ² → ℝ² →L[ℝ] F` is locally integrable on `Ω`,
   almost every horizontal slice `x ↦ u (x, y)` is globally Lipschitz with a.e. derivative
   `x ↦ D (x, y) e₀`, and almost every vertical slice `y ↦ u (x, y)` is globally Lipschitz with
   a.e. derivative `y ↦ D (x, y) e₁`, then `HasWeakFDerivOn volume Ω u D`.

## Main declarations

* `PlanarACL.planarPt`, `PlanarACL.planarProdCLE`, `PlanarACL.measurePreserving_planarProdCLE`,
  `PlanarACL.planarRect`: coordinate identification `ℝ × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` and open
  rectangles.
* `TauCeti.HasWeakFDerivOn.ae_hasWeakLineDerivOn_horiz_rect`: horizontal ACL slicing on open
  rectangles.
* `TauCeti.HasWeakFDerivOn.ae_hasWeakLineDerivOn_vert_rect`: vertical ACL slicing on open
  rectangles.
* `TauCeti.HasWeakFDerivOn.ae_abs_sub_le_setIntegral_horiz_rect`: horizontal FTC oscillation lower
  bound across a rectangle where `u` takes constant values on left and right sub-strips.
* `TauCeti.HasWeakFDerivOn.rpow_mul_le_setLIntegral_of_const_strips`: integrated `L^q` lower bound
  over a rectangle with constant left and right strips.
* `PlanarACL.hasWeakFDerivOn_of_ae_lipschitz_slices`: gluing weak Fréchet derivatives from
  globally Lipschitz horizontal and vertical slices (no smoothness across curves required).
-/

@[expose] public section

noncomputable section

open Filter _root_.MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

namespace PlanarACL

/-! ### Coordinate identification `ℝ × ℝ ≃ E₂` and measure preservation -/

section PlanarCoords

/-- Embed `(x₁, x₂) : ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (x₁ x₂ : ℝ) : E₂ :=
  WithLp.toLp 2 ![x₁, x₂]

/-- Definitional unfolding of `PlanarACL.planarPt`. -/
theorem planarPt_def (x₁ x₂ : ℝ) : planarPt x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl

@[simp, grind =]
theorem planarPt_apply_zero (x₁ x₂ : ℝ) : planarPt x₁ x₂ 0 = x₁ := rfl

@[simp, grind =]
theorem planarPt_apply_one (x₁ x₂ : ℝ) : planarPt x₁ x₂ 1 = x₂ := rfl

/-- The canonical continuous linear equivalence `ℝ × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` preserving
Lebesgue measure. -/
def planarProdCLE : (ℝ × ℝ) ≃L[ℝ] E₂ where
  toFun p := planarPt p.1 p.2
  invFun x := (x 0, x 1)
  map_add' p q := by ext i; fin_cases i <;> simp [planarPt]
  map_smul' c p := by ext i; fin_cases i <;> simp [planarPt]
  left_inv p := by ext <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.prodMk (EuclideanSpace.proj (1 : Fin 2)).continuous

@[simp, grind =]
theorem planarProdCLE_apply (p : ℝ × ℝ) : planarProdCLE p = planarPt p.1 p.2 := rfl

@[simp, grind =]
theorem planarProdCLE_symm_apply (x : E₂) : planarProdCLE.symm x = (x 0, x 1) := rfl

private def planarProdLIE : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] E₂ where
  toFun p := planarPt (WithLp.ofLp p).1 (WithLp.ofLp p).2
  invFun x := WithLp.toLp 2 (x 0, x 1)
  map_add' p q := by ext i; fin_cases i <;> simp [planarPt]
  map_smul' c p := by ext i; fin_cases i <;> simp [planarPt]
  left_inv p := by rcases p with ⟨⟨x, y⟩⟩; rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    rcases p with ⟨⟨x, y⟩⟩
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, planarPt]

/-- `planarProdCLE` preserves Lebesgue measure (`volume.prod volume` on `ℝ × ℝ` maps to `volume`
on `EuclideanSpace ℝ (Fin 2)`). -/
theorem measurePreserving_planarProdCLE :
    MeasurePreserving planarProdCLE (volume.prod volume) (volume : Measure E₂) := by
  have h1 : MeasurePreserving (planarProdLIE ∘ WithLp.toLp 2)
      (volume : Measure (ℝ × ℝ)) (volume : Measure E₂) :=
    planarProdLIE.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
  exact h1

/-- `planarProdCLE.symm` preserves Lebesgue measure. -/
theorem measurePreserving_planarProdCLE_symm :
    MeasurePreserving planarProdCLE.symm (volume : Measure E₂) (volume.prod volume) :=
  measurePreserving_planarProdCLE.symm planarProdCLE.toHomeomorph.toMeasurableEquiv

/-- Open rectangle `(a, b) × (c, d)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarRect (a b c d : ℝ) : Opens E₂ :=
  ⟨{x : E₂ | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d},
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)⟩

/-- Definitional unfolding of `PlanarACL.planarRect`. -/
theorem planarRect_def (a b c d : ℝ) :
    (planarRect a b c d : Set E₂) = {x : E₂ | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} := by rfl

@[simp, grind =]
theorem mem_planarRect_iff {a b c d : ℝ} {x : E₂} :
    x ∈ planarRect a b c d ↔ x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d := Iff.rfl

theorem planarProdCLE_preimage_planarRect (a b c d : ℝ) :
    planarProdCLE ⁻¹' (planarRect a b c d : Set E₂) = Ioo a b ×ˢ Ioo c d := by
  ext ⟨x₁, x₂⟩
  simp [planarRect_def, planarProdCLE_apply]

/-- Iterated integral over `E₂` via `planarPt` (outer `y`, inner `x`). -/
theorem integral_planar_eq_iterated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → F} (hf : Integrable f volume) :
    ∫ x : E₂, f x = ∫ y : ℝ, ∫ x : ℝ, f (planarPt x y) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ f (planarProdCLE p)) (volume.prod volume) :=
    measurePreserving_planarProdCLE.integrable_comp_of_integrable hf
  rw [← measurePreserving_planarProdCLE.integral_comp planarProdCLE.toHomeomorph.measurableEmbedding
    f, integral_prod_symm _ h1]
  rfl

/-- Iterated integral over `E₂` via `planarPt` (outer `x`, inner `y`). -/
theorem integral_planar_eq_iterated_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → F} (hf : Integrable f volume) :
    ∫ x : E₂, f x = ∫ x : ℝ, ∫ y : ℝ, f (planarPt x y) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ f (planarProdCLE p)) (volume.prod volume) :=
    measurePreserving_planarProdCLE.integrable_comp_of_integrable hf
  rw [← measurePreserving_planarProdCLE.integral_comp planarProdCLE.toHomeomorph.measurableEmbedding
    f, integral_prod _ h1]
  rfl

/-- Iterated `lintegral` over `E₂` (outer `y`, inner `x`). -/
theorem lintegral_planar_eq_iterated {f : E₂ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ z : E₂, f z = ∫⁻ y : ℝ, ∫⁻ x : ℝ, f (planarPt x y) := by
  have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ f (planarProdCLE p)) (volume.prod volume) :=
    AEMeasurable.comp_quasiMeasurePreserving hf
      measurePreserving_planarProdCLE.quasiMeasurePreserving
  rw [← measurePreserving_planarProdCLE.lintegral_comp_emb
    planarProdCLE.toHomeomorph.measurableEmbedding f, lintegral_prod_symm _ h1]
  rfl

private lemma measurePreserving_planarProdCLE_rect (a b c d : ℝ) :
    MeasurePreserving planarProdCLE
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)))
      (volume.restrict (planarRect a b c d : Set E₂)) := by
  rw [Measure.prod_restrict, ← planarProdCLE_preimage_planarRect]
  exact measurePreserving_planarProdCLE.restrict_preimage
    (planarRect a b c d).isOpen.measurableSet

/-- Iterated `lintegral` over a planar rectangle `(a, b) × (c, d)` (outer `y`, inner `x`). -/
theorem setLIntegral_planarRect_eq_iterated {a b c d : ℝ} {f : E₂ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (planarRect a b c d : Set E₂))) :
    ∫⁻ z in (planarRect a b c d : Set E₂), f z =
      ∫⁻ y in Ioo c d, ∫⁻ x in Ioo a b, f (planarPt x y) := by
  have hmp := measurePreserving_planarProdCLE_rect a b c d
  have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ f (planarProdCLE p))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
    AEMeasurable.comp_quasiMeasurePreserving hf hmp.quasiMeasurePreserving
  rw [← hmp.lintegral_comp_emb planarProdCLE.toHomeomorph.measurableEmbedding f,
    lintegral_prod_symm _ h1]
  rfl

/-- Measure of a planar rectangle `(a, b) × (c, d)` when `a ≤ b` and `c ≤ d`. -/
theorem volume_planarRect (a b c d : ℝ) :
    (volume : Measure E₂) (planarRect a b c d : Set E₂) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [← measurePreserving_planarProdCLE.measure_preimage
    (planarRect a b c d).isOpen.measurableSet.nullMeasurableSet,
    planarProdCLE_preimage_planarRect, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

end PlanarCoords

/-! ### Weak derivative gluing from Lipschitz slices -/

section SliceGluing

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma lineDeriv_planar_e0 {φ : E₂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    lineDeriv ℝ φ (planarPt x y) e₀ = deriv (fun t ↦ φ (planarPt t y)) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ planarPt t y) e₀ x := by
    have heq : (fun t : ℝ ↦ planarPt t y) = fun t : ℝ ↦ t • e₀ + planarPt 0 y := by
      funext t; ext i; fin_cases i <;> simp [planarPt]
    rw [heq]
    simpa using ((hasDerivAt_id x).smul_const e₀).add_const (planarPt 0 y)
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (planarPt t y))
      (fderiv ℝ φ (planarPt x y) e₀) x :=
    (hφ.differentiable (by simp) (planarPt x y)).hasFDerivAt.comp_hasDerivAt x hline
  rw [(hφ.differentiable (by simp) (planarPt x y)).lineDeriv_eq_fderiv, hcomp.deriv]

private lemma lineDeriv_planar_e1 {φ : E₂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    lineDeriv ℝ φ (planarPt x y) e₁ = deriv (fun t ↦ φ (planarPt x t)) y := by
  have hline : HasDerivAt (fun t : ℝ ↦ planarPt x t) e₁ y := by
    have heq : (fun t : ℝ ↦ planarPt x t) = fun t : ℝ ↦ t • e₁ + planarPt x 0 := by
      funext t; ext i; fin_cases i <;> simp [planarPt]
    rw [heq]
    simpa using ((hasDerivAt_id y).smul_const e₁).add_const (planarPt x 0)
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (planarPt x t))
      (fderiv ℝ φ (planarPt x y) e₁) y :=
    (hφ.differentiable (by simp) (planarPt x y)).hasFDerivAt.comp_hasDerivAt y hline
  rw [(hφ.differentiable (by simp) (planarPt x y)).lineDeriv_eq_fderiv, hcomp.deriv]

/-- One-dimensional integration by parts for a globally Lipschitz `g : ℝ → F` with prescribed a.e.
derivative on an open set `U ⊆ ℝ` against a test function `ψ : 𝓓(U, ℝ)`. -/
private lemma integral_deriv_smul_eq_neg_of_lipschitz_slice {U : Opens ℝ} {g g' : ℝ → F}
    {K : NNReal} (hK : LipschitzWith K g)
    (hderiv : ∀ᵐ x : ℝ, x ∈ (U : Set ℝ) → HasDerivAt g (g' x) x)
    (ψ : 𝓓(U, ℝ)) :
    ∫ x : ℝ, deriv (ψ : ℝ → ℝ) x • g x = -∫ x : ℝ, (ψ : ℝ → ℝ) x • g' x := by
  have hweak : HasWeakLineDerivOn volume U g g' 1 := by
    refine (hK.locallyLipschitz.locallyLipschitzOn (s := (U : Set ℝ))).hasWeakLineDerivOn ?_
    filter_upwards [hderiv] with x hx hxU
    have hadd : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add x
    have hx0 : HasDerivAt g (g' x) (x + 0) := by simpa only [add_zero] using hx hxU
    have hcomp := hx0.scomp (0 : ℝ) hadd
    simpa [HasLineDerivAt, Function.comp_def, smul_eq_mul, one_smul] using hcomp
  have h := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hld : ∀ x : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 = deriv (ψ : ℝ → ℝ) x := fun x ↦ by
    rw [(ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  simpa only [hld] using h

/-- **Weak Fréchet derivative from globally Lipschitz coordinate slices.**
If `u : ℝ² → F` and `D : ℝ² → ℝ² →L[ℝ] F` are locally integrable on an open set `Ω ⊆ ℝ²`,
almost every horizontal slice `x ↦ u (x, y)` is globally Lipschitz with a.e. derivative
`x ↦ D (x, y) e₀` on `{x | (x, y) ∈ Ω}`, and almost every vertical slice `y ↦ u (x, y)` is
globally Lipschitz with a.e. derivative `y ↦ D (x, y) e₁` on `{y | (x, y) ∈ Ω}`, then `D` is the
weak Fréchet derivative of `u` on `Ω`. -/
theorem hasWeakFDerivOn_of_ae_lipschitz_slices {Ω : Opens E₂} {u : E₂ → F}
    {D : E₂ → E₂ →L[ℝ] F} (hu : LocallyIntegrableOn u Ω volume)
    (hD : LocallyIntegrableOn D Ω volume)
    (hhoriz : ∀ᵐ y : ℝ, (∃ K : NNReal, LipschitzWith K (fun x ↦ u (planarPt x y))) ∧
      ∀ᵐ x : ℝ, planarPt x y ∈ (Ω : Set E₂) →
        HasDerivAt (fun t ↦ u (planarPt t y)) (D (planarPt x y) e₀) x)
    (hvert : ∀ᵐ x : ℝ, (∃ K : NNReal, LipschitzWith K (fun y ↦ u (planarPt x y))) ∧
      ∀ᵐ y : ℝ, planarPt x y ∈ (Ω : Set E₂) →
        HasDerivAt (fun t ↦ u (planarPt x t)) (D (planarPt x y) e₁) y) :
    HasWeakFDerivOn volume Ω u D := by
  refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.hasWeakFDerivOn_of_forall hu fun i ↦ ?_
  fin_cases i
  · -- Horizontal direction `e₀`.
    have hbasis0 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (0 : Fin 2) = e₀ := by
      simp [EuclideanSpace.basisFun_apply]
    simp only [Fin.zero_eta, hbasis0]
    have hD0 : LocallyIntegrableOn (fun z ↦ D z e₀) Ω volume := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ F e₀).locallyIntegrableOn_comp hD
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu, hD0, fun φ ↦ ?_⟩
    have hi₁ : Integrable (fun z ↦ lineDeriv ℝ (φ : E₂ → ℝ) z e₀ • u z) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ e₀
    have hi₂ : Integrable (fun z ↦ (φ : E₂ → ℝ) z • D z e₀) volume :=
      φ.integrable_smul hD0
    rw [integral_planar_eq_iterated hi₁, integral_planar_eq_iterated hi₂, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hhoriz] with y ⟨⟨K, hK⟩, hderiv⟩
    let Uy : Opens ℝ := ⟨{x : ℝ | planarPt x y ∈ (Ω : Set E₂)},
      Ω.isOpen.preimage (planarProdCLE.continuous.comp (continuous_id.prodMk continuous_const))⟩
    have hφy_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ (φ : E₂ → ℝ) (planarPt x y)) :=
      φ.contDiff.comp (planarProdCLE.contDiff.comp (contDiff_id.prodMk contDiff_const))
    have hφy_cpt : HasCompactSupport (fun x : ℝ ↦ (φ : E₂ → ℝ) (planarPt x y)) := by
      obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E₂)
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx ↦ ?_
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hnorm : ‖planarPt x y‖ ≤ R := by simpa using hR hmem
      have hx_le : |x| ≤ ‖planarPt x y‖ := by
        simpa [planarPt_apply_zero, Real.norm_eq_abs] using
          PiLp.norm_apply_le (planarPt x y) (0 : Fin 2)
      have hx_gt : R < |x| := by simpa [mem_closedBall_zero_iff, not_le] using hx
      linarith
    have hφy_supp : tsupport (fun x : ℝ ↦ (φ : E₂ → ℝ) (planarPt x y)) ⊆ (Uy : Set ℝ) := by
      intro x hx
      have hpre : planarPt x y ∈ tsupport (φ : E₂ → ℝ) :=
        tsupport_comp_subset_preimage (φ : E₂ → ℝ)
          (planarProdCLE.continuous.comp (continuous_id.prodMk continuous_const)) hx
      exact φ.tsupport_subset hpre
    let ψ : 𝓓(Uy, ℝ) := ⟨fun x ↦ (φ : E₂ → ℝ) (planarPt x y), hφy_cd, hφy_cpt, hφy_supp⟩
    have hibp := integral_deriv_smul_eq_neg_of_lipschitz_slice (U := Uy) hK hderiv ψ
    have hlhs : (fun x : ℝ ↦ lineDeriv ℝ (φ : E₂ → ℝ) (planarPt x y) e₀ • u (planarPt x y)) =
        fun x : ℝ ↦ deriv (ψ : ℝ → ℝ) x • u (planarPt x y) := by
      funext x
      rw [lineDeriv_planar_e0 φ.contDiff x y]
      rfl
    rw [hlhs]
    exact hibp
  · -- Vertical direction `e₁`.
    have hbasis1 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (1 : Fin 2) = e₁ := by
      simp [EuclideanSpace.basisFun_apply]
    simp only [Fin.mk_one, hbasis1]
    have hD1 : LocallyIntegrableOn (fun z ↦ D z e₁) Ω volume := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ F e₁).locallyIntegrableOn_comp hD
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu, hD1, fun φ ↦ ?_⟩
    have hi₁ : Integrable (fun z ↦ lineDeriv ℝ (φ : E₂ → ℝ) z e₁ • u z) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ e₁
    have hi₂ : Integrable (fun z ↦ (φ : E₂ → ℝ) z • D z e₁) volume :=
      φ.integrable_smul hD1
    rw [integral_planar_eq_iterated_fst hi₁, integral_planar_eq_iterated_fst hi₂, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hvert] with x ⟨⟨K, hK⟩, hderiv⟩
    let Ux : Opens ℝ := ⟨{y : ℝ | planarPt x y ∈ (Ω : Set E₂)},
      Ω.isOpen.preimage (planarProdCLE.continuous.comp (continuous_const.prodMk continuous_id))⟩
    have hφx_cd : ContDiff ℝ ∞ (fun y : ℝ ↦ (φ : E₂ → ℝ) (planarPt x y)) :=
      φ.contDiff.comp (planarProdCLE.contDiff.comp (contDiff_const.prodMk contDiff_id))
    have hφx_cpt : HasCompactSupport (fun y : ℝ ↦ (φ : E₂ → ℝ) (planarPt x y)) := by
      obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E₂)
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun y hy ↦ ?_
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hnorm : ‖planarPt x y‖ ≤ R := by simpa using hR hmem
      have hy_le : |y| ≤ ‖planarPt x y‖ := by
        simpa [planarPt_apply_one, Real.norm_eq_abs] using
          PiLp.norm_apply_le (planarPt x y) (1 : Fin 2)
      have hy_gt : R < |y| := by simpa [mem_closedBall_zero_iff, not_le] using hy
      linarith
    have hφx_supp : tsupport (fun y : ℝ ↦ (φ : E₂ → ℝ) (planarPt x y)) ⊆ (Ux : Set ℝ) := by
      intro y hy
      have hpre : planarPt x y ∈ tsupport (φ : E₂ → ℝ) :=
        tsupport_comp_subset_preimage (φ : E₂ → ℝ)
          (planarProdCLE.continuous.comp (continuous_const.prodMk continuous_id)) hy
      exact φ.tsupport_subset hpre
    let ψ : 𝓓(Ux, ℝ) := ⟨fun y ↦ (φ : E₂ → ℝ) (planarPt x y), hφx_cd, hφx_cpt, hφx_supp⟩
    have hibp := integral_deriv_smul_eq_neg_of_lipschitz_slice (U := Ux) hK hderiv ψ
    have hlhs : (fun y : ℝ ↦ lineDeriv ℝ (φ : E₂ → ℝ) (planarPt x y) e₁ • u (planarPt x y)) =
        fun y : ℝ ↦ deriv (ψ : ℝ → ℝ) y • u (planarPt x y) := by
      funext y
      rw [lineDeriv_planar_e1 φ.contDiff x y]
      rfl
    rw [hlhs]
    exact hibp

end SliceGluing

end PlanarACL

open PlanarACL

/-! ### Horizontal and vertical ACL slicing on rectangles -/

section RectSlicing

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Product of two 1D test functions as a 2D test function on a planar rectangle. -/
private def prodTestFunction {a b c d : ℝ}
    (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) (ψ : 𝓓(⟨Ioo c d, isOpen_Ioo⟩, ℝ)) :
    𝓓(planarRect a b c d, ℝ) where
  toFun z := (φ : ℝ → ℝ) (z 0) * (ψ : ℝ → ℝ) (z 1)
  contDiff' :=
    (φ.contDiff.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).mul
      (ψ.contDiff.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      ((φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image
        planarProdCLE.continuous) fun z hz ↦ ?_
    by_cases h0 : z 0 ∈ tsupport (φ : ℝ → ℝ)
    · by_cases h1 : z 1 ∈ tsupport (ψ : ℝ → ℝ)
      · exfalso
        exact hz ⟨(z 0, z 1), ⟨h0, h1⟩, by ext i; fin_cases i <;> rfl⟩
      · simp [image_eq_zero_of_notMem_tsupport h1]
    · simp [image_eq_zero_of_notMem_tsupport h0]
  tsupport_subset' := by
    have hsub : Function.support (fun z : E₂ ↦ (φ : ℝ → ℝ) (z 0) * (ψ : ℝ → ℝ) (z 1)) ⊆
        planarProdCLE '' (tsupport (φ : ℝ → ℝ) ×ˢ tsupport (ψ : ℝ → ℝ)) := by
      intro z hz
      rw [Function.mem_support, mul_ne_zero_iff] at hz
      exact ⟨(z 0, z 1), ⟨subset_tsupport _ hz.1, subset_tsupport _ hz.2⟩,
        by ext i; fin_cases i <;> rfl⟩
    have hcl : IsClosed (planarProdCLE '' (tsupport (φ : ℝ → ℝ) ×ˢ tsupport (ψ : ℝ → ℝ))) :=
      ((φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image
        planarProdCLE.continuous).isClosed
    refine (closure_minimal hsub hcl).trans ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨φ.tsupport_subset hx, ψ.tsupport_subset hy⟩

private lemma lineDeriv_prodTestFunction_e0 {a b c d : ℝ}
    (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) (ψ : 𝓓(⟨Ioo c d, isOpen_Ioo⟩, ℝ)) (x y : ℝ) :
    lineDeriv ℝ (prodTestFunction φ ψ : E₂ → ℝ) (planarPt x y) e₀ =
      deriv (φ : ℝ → ℝ) x * (ψ : ℝ → ℝ) y := by
  rw [lineDeriv_planar_e0 (prodTestFunction φ ψ).contDiff x y]
  change deriv (fun t : ℝ ↦ (φ : ℝ → ℝ) t * (ψ : ℝ → ℝ) y) x =
    deriv (φ : ℝ → ℝ) x * (ψ : ℝ → ℝ) y
  exact (((φ.contDiff.differentiable (by simp) x).hasDerivAt).mul_const _).deriv

private lemma lineDeriv_prodTestFunction_e1 {a b c d : ℝ}
    (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) (ψ : 𝓓(⟨Ioo c d, isOpen_Ioo⟩, ℝ)) (x y : ℝ) :
    lineDeriv ℝ (prodTestFunction φ ψ : E₂ → ℝ) (planarPt x y) e₁ =
      (φ : ℝ → ℝ) x * deriv (ψ : ℝ → ℝ) y := by
  rw [lineDeriv_planar_e1 (prodTestFunction φ ψ).contDiff x y]
  change deriv (fun t : ℝ ↦ (φ : ℝ → ℝ) x * (ψ : ℝ → ℝ) t) y =
    (φ : ℝ → ℝ) x * deriv (ψ : ℝ → ℝ) y
  exact (((ψ.contDiff.differentiable (by simp) y).hasDerivAt).const_mul _).deriv

/-- **Horizontal ACL slicing on an open rectangle.**
If `u : ℝ² → F` has weak Fréchet derivative `D` on `(a, b) × (c, d)` with `u` and `D` integrable
on `(a, b) × (c, d)`, then for almost every `y ∈ (c, d)` the horizontal slice `x ↦ u (x, y)` has
weak derivative `x ↦ D (x, y) e₀` on `(a, b)` (and in particular admits a continuous, absolutely
continuous representative on `[a, b]`). -/
theorem TauCeti.HasWeakFDerivOn.ae_hasWeakLineDerivOn_horiz_rect {a b c d : ℝ} {u : E₂ → F}
    {D : E₂ → E₂ →L[ℝ] F} (h : HasWeakFDerivOn volume (planarRect a b c d) u D)
    (hu : IntegrableOn u (planarRect a b c d : Set E₂) volume)
    (hD : IntegrableOn D (planarRect a b c d : Set E₂) volume) :
    ∀ᵐ y ∂volume.restrict (Ioo c d),
      IntegrableOn (fun x ↦ u (planarPt x y)) (Ioo a b) volume ∧
      IntegrableOn (fun x ↦ D (planarPt x y) e₀) (Ioo a b) volume ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun x ↦ u (planarPt x y)) (fun x ↦ D (planarPt x y) e₀) 1 := by
  have : CompleteSpace F := h.completeSpace
  have hD0 : IntegrableOn (fun z ↦ D z e₀) (planarRect a b c d : Set E₂) volume :=
    (ContinuousLinearMap.apply ℝ F e₀).integrable_comp hD
  -- Transfer integrability of `u` and `D · e₀` to the product `(a, b) × (c, d)`.
  have hmp := measurePreserving_planarProdCLE_rect a b c d
  have hu_prod : Integrable (fun p : ℝ × ℝ ↦ u (planarPt p.1 p.2))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
    hmp.integrable_comp_of_integrable hu
  have hD0_prod : Integrable (fun p : ℝ × ℝ ↦ D (planarPt p.1 p.2) e₀)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
    hmp.integrable_comp_of_integrable hD0
  have hu_slice : ∀ᵐ y ∂volume.restrict (Ioo c d),
      IntegrableOn (fun x ↦ u (planarPt x y)) (Ioo a b) volume :=
    ((integrable_prod_iff hu_prod.swap.1).mp hu_prod.swap).1
  have hD0_slice : ∀ᵐ y ∂volume.restrict (Ioo c d),
      IntegrableOn (fun x ↦ D (planarPt x y) e₀) (Ioo a b) volume :=
    ((integrable_prod_iff hD0_prod.swap.1).mp hD0_prod.swap).1
  -- For any fixed 1D test function `φ` on `(a, b)`, the horizontal IBP identity holds for a.e.
  -- `y ∈ (c, d)` by the fundamental lemma of the calculus of variations in `y`.
  have hibp_one : ∀ φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ), ∀ᵐ y ∂volume.restrict (Ioo c d),
      ∫ x in Ioo a b, deriv (φ : ℝ → ℝ) x • u (planarPt x y) =
        -∫ x in Ioo a b, (φ : ℝ → ℝ) x • D (planarPt x y) e₀ := by
    intro φ
    obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨Mdφ, hMdφ⟩ := (φ.contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
      φ.hasCompactSupport.deriv
    let G : ℝ → F := fun y ↦
      (∫ x in Ioo a b, deriv (φ : ℝ → ℝ) x • u (planarPt x y)) +
        ∫ x in Ioo a b, (φ : ℝ → ℝ) x • D (planarPt x y) e₀
    have h1_prod : Integrable (fun p : ℝ × ℝ ↦ deriv (φ : ℝ → ℝ) p.1 • u (planarPt p.1 p.2))
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
      Integrable.bdd_smul hu_prod Mdφ
        ((φ.contDiff.continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hMdφ p.1)
    have h2_prod : Integrable (fun p : ℝ × ℝ ↦ (φ : ℝ → ℝ) p.1 • D (planarPt p.1 p.2) e₀)
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
      Integrable.bdd_smul hD0_prod Mφ
        (φ.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hMφ p.1)
    have hG_int : IntegrableOn G (Ioo c d) volume :=
      h1_prod.integral_prod_right.add h2_prod.integral_prod_right
    have hG_zero : G =ᵐ[volume.restrict (Ioo c d)] 0 := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        hG_int.locallyIntegrableOn fun ψ hψ_cd hψ_cpt hψ_supp ↦ ?_
      let ψT : 𝓓(⟨Ioo c d, isOpen_Ioo⟩, ℝ) := ⟨ψ, hψ_cd, hψ_cpt, hψ_supp⟩
      have h2d := (h.hasWeakLineDerivOn e₀).integral_lineDeriv_smul_eq_neg_integral_smul
        (prodTestFunction φ ψT)
      have hL : ∫ z : E₂, lineDeriv ℝ (prodTestFunction φ ψT : E₂ → ℝ) z e₀ • u z =
          ∫ y in Ioo c d, ψ y • ∫ x in Ioo a b, deriv (φ : ℝ → ℝ) x • u (planarPt x y) := by
        rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (prodTestFunction φ ψT) e₀]
        have hi_sub : Integrable (fun z ↦ lineDeriv ℝ (prodTestFunction φ ψT : E₂ → ℝ) z e₀ • u z)
            (volume.restrict (planarRect a b c d : Set E₂)) :=
          (integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn
            (prodTestFunction φ ψT) e₀).integrableOn
        rw [← hmp.integral_comp planarProdCLE.toHomeomorph.measurableEmbedding
          (fun z ↦ lineDeriv ℝ (prodTestFunction φ ψT : E₂ → ℝ) z e₀ • u z)]
        have hi_comp : Integrable
            (fun p : ℝ × ℝ ↦
              lineDeriv ℝ (prodTestFunction φ ψT : E₂ → ℝ) (planarProdCLE p) e₀ •
                u (planarProdCLE p))
            ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
          hmp.integrable_comp_of_integrable hi_sub
        rw [integral_prod_symm _ hi_comp]
        refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        rw [planarProdCLE_apply, lineDeriv_prodTestFunction_e0, mul_comm, mul_smul]
        rfl
      have hR : ∫ z : E₂, (prodTestFunction φ ψT : E₂ → ℝ) z • D z e₀ =
          ∫ y in Ioo c d, ψ y • ∫ x in Ioo a b, (φ : ℝ → ℝ) x • D (planarPt x y) e₀ := by
        rw [← setIntegral_smul_eq_integral_smul (prodTestFunction φ ψT)]
        have hi_sub : Integrable (fun z ↦ (prodTestFunction φ ψT : E₂ → ℝ) z • D z e₀)
            (volume.restrict (planarRect a b c d : Set E₂)) :=
          ((prodTestFunction φ ψT).integrable_smul
            (h.hasWeakLineDerivOn e₀).locallyIntegrableOn_deriv).integrableOn
        rw [← hmp.integral_comp planarProdCLE.toHomeomorph.measurableEmbedding
          (fun z ↦ (prodTestFunction φ ψT : E₂ → ℝ) z • D z e₀)]
        have hi_comp : Integrable
            (fun p : ℝ × ℝ ↦ (prodTestFunction φ ψT : E₂ → ℝ) (planarProdCLE p) •
              D (planarProdCLE p) e₀)
            ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
          hmp.integrable_comp_of_integrable hi_sub
        rw [integral_prod_symm _ hi_comp]
        refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        change ((φ : ℝ → ℝ) x * ψ y) • D (planarPt x y) e₀ =
          ψ y • ((φ : ℝ → ℝ) x • D (planarPt x y) e₀)
        rw [mul_comm, mul_smul]
      rw [hL, hR] at h2d
      have hadd : ∫ y in Ioo c d, ψ y • G y =
          (∫ y in Ioo c d, ψ y • ∫ x in Ioo a b, deriv (φ : ℝ → ℝ) x • u (planarPt x y)) +
            ∫ y in Ioo c d, ψ y • ∫ x in Ioo a b, (φ : ℝ → ℝ) x • D (planarPt x y) e₀ := by
        obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cpt
        have h1m := Integrable.bdd_smul h1_prod.integral_prod_right Mψ
          hψ_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun y ↦ hMψ y)
        have h2m := Integrable.bdd_smul h2_prod.integral_prod_right Mψ
          hψ_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun y ↦ hMψ y)
        simp_rw [G, smul_add]
        exact integral_add h1m h2m
      have hψG_eq : ∫ y : ℝ, ψ y • G y = ∫ y in Ioo c d, ψ y • G y := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro y hy
        rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hy (hψ_supp hmem)), zero_smul]
      rw [hψG_eq, hadd, h2d, neg_add_cancel]
    filter_upwards [hG_zero] with y hy
    exact eq_neg_of_add_eq_zero_left hy
  rcases le_or_gt b a with hba | hab
  · have h0 : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty_of_le hba]
    refine Eventually.of_forall fun y ↦ ⟨by simp [IntegrableOn, h0], by simp [IntegrableOn, h0], ?_⟩
    exact (hasWeakLineDerivOn_zero.congr_ae (by simp [h0, EventuallyEq])).congr_ae_deriv
      (by simp [h0, EventuallyEq])
  -- Reference bump `φ₀` on `(a, b)` of integral `1`.
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let r₀ : ℝ := (b - a) / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  let bump₀ : ContDiffBump mid := ⟨r₀ / 2, r₀, by linarith, half_lt_self hr₀⟩
  let φ₀ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) :=
    ⟨bump₀.normed volume, bump₀.contDiff_normed, bump₀.hasCompactSupport_normed, by
      rw [bump₀.tsupport_normed_eq]
      intro x hx
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      exact ⟨by dsimp [mid, r₀, bump₀] at hx; linarith [hx.1],
        by dsimp [mid, r₀, bump₀] at hx; linarith [hx.2]⟩⟩
  have hφ₀_int : ∫ x : ℝ, (φ₀ : ℝ → ℝ) x = 1 := bump₀.integral_normed
  -- Countable family of smooth inner cutoffs `η q n` approximating `1_{Ioo r s}` for rational
  -- `r < s` inside `(a, b)`.
  have hex_cutoff : ∀ (r s : ℚ), a < (r : ℝ) → (r : ℝ) < (s : ℝ) → (s : ℝ) < b →
      ∃ η : ℕ → 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
        (∀ n x, 0 ≤ (η n : ℝ → ℝ) x ∧ (η n : ℝ → ℝ) x ≤ 1) ∧
        (∀ x, Tendsto (fun n ↦ (η n : ℝ → ℝ) x) atTop
          (𝓝 ((Ioo (r : ℝ) (s : ℝ)).indicator 1 x))) := by
    intro r s har hrs hsb
    let cm : ℝ := ((r : ℝ) + (s : ℝ)) / 2
    let R : ℝ := ((s : ℝ) - (r : ℝ)) / 2
    have hR : 0 < R := by dsimp [R]; linarith
    let bfn' : ℕ → ContDiffBump cm := fun n ↦
      ⟨R * (1 - 1 / ((n : ℝ) + 2)), R * (1 - 1 / (2 * ((n : ℝ) + 2))),
        mul_pos hR (sub_pos.mpr (by
          rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])),
        mul_lt_mul_of_pos_left (by
          have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hlt : 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) := by
            rw [div_lt_div_iff₀ (by positivity) hn]; linarith
          linarith) hR⟩
    refine ⟨fun n ↦ ⟨bfn' n, (bfn' n).contDiff, (bfn' n).hasCompactSupport, ?_⟩,
      fun n x ↦ ⟨(bfn' n).nonneg, (bfn' n).le_one⟩, fun x ↦ ?_⟩
    · rw [(bfn' n).tsupport_eq]
      have hlt : (bfn' n).rOut < R := mul_lt_of_lt_one_right hR (sub_lt_self _ (by positivity))
      intro z hz
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      exact ⟨by dsimp [cm, R] at hlt hz; linarith [hz.1],
        by dsimp [cm, R] at hlt hz; linarith [hz.2]⟩
    · by_cases hx : x ∈ Ioo (r : ℝ) (s : ℝ)
      · rw [indicator_of_mem hx, Pi.one_apply]
        have hdist : |x - cm| < R := by
          rw [abs_lt]; dsimp [cm, R]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have ht : Tendsto (fun n : ℕ ↦ R * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 R) := by
          have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [one_div] using h0
          have h2 : Tendsto (fun n : ℕ ↦ R * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (R * (1 - 0))) :=
            (tendsto_const_nhds.sub h1).const_mul R
          simpa only [sub_zero, mul_one] using h2
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ht.eventually (Ioi_mem_nhds hdist)] with n hn
        exact ((bfn' n).one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq]; exact hn.le)).symm
      · rw [indicator_of_notMem hx]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        refine ((bfn' n).zero_of_le_dist ?_).symm
        have hlt : (bfn' n).rOut < R := mul_lt_of_lt_one_right hR (sub_lt_self _ (by positivity))
        rw [Real.dist_eq]
        by_contra hlt'
        push Not at hlt'
        have habs : |x - cm| < R := hlt'.trans hlt
        rw [abs_lt] at habs
        dsimp [cm, R] at habs
        exact hx ⟨by linarith, by linarith⟩
  let QPair := {p : ℚ × ℚ // a < (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < b}
  have : Countable QPair := inferInstance
  choose η hη_bd hη_lim using fun q : QPair ↦ hex_cutoff q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2
  have hex_prim : ∀ (q : QPair) (n : ℕ), ∃ Φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      deriv (Φ : ℝ → ℝ) =
        fun t ↦ (η q n : ℝ → ℝ) t - (∫ s : ℝ, (η q n : ℝ → ℝ) s) * (φ₀ : ℝ → ℝ) t := by
    intro q n
    set α : ℝ := ∫ s : ℝ, (η q n : ℝ → ℝ) s
    set g : ℝ → ℝ := fun t ↦ (η q n : ℝ → ℝ) t - α * (φ₀ : ℝ → ℝ) t
    have hg_cd : ContDiff ℝ ∞ g := (η q n).contDiff.sub (contDiff_const.mul φ₀.contDiff)
    have hg_supp : tsupport g ⊆ Ioo a b :=
      ((tsupport_sub (η q n : ℝ → ℝ) (fun t ↦ α * (φ₀ : ℝ → ℝ) t)).trans
        (union_subset_union_right _ tsupport_mul_subset_right)).trans
        (union_subset (η q n).tsupport_subset φ₀.tsupport_subset)
    have hg_int : ∫ t : ℝ, g t = 0 := by
      rw [integral_sub
        ((η q n).continuous.integrable_of_hasCompactSupport (η q n).hasCompactSupport)
        ((φ₀.continuous.integrable_of_hasCompactSupport φ₀.hasCompactSupport).const_mul α),
        integral_const_mul, hφ₀_int, mul_one, sub_self]
    obtain ⟨ψ, hψ_cd, hψ_supp, hψ_deriv⟩ :=
      hg_cd.exists_contDiff_deriv_eq_of_integral_eq_zero hg_supp hg_int
    have hψ_cpt : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ)
        (hψ_supp.trans Ioo_subset_Icc_self)
    exact ⟨⟨ψ, hψ_cd, hψ_cpt, hψ_supp⟩, hψ_deriv⟩
  choose Φ hΦ_deriv using hex_prim
  have hall_ibp : ∀ᵐ y ∂volume.restrict (Ioo c d),
      ∀ (q : QPair) (n : ℕ),
        ∫ x in Ioo a b, deriv (Φ q n : ℝ → ℝ) x • u (planarPt x y) =
          -∫ x in Ioo a b, (Φ q n : ℝ → ℝ) x • D (planarPt x y) e₀ :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun n ↦ hibp_one (Φ q n)
  filter_upwards [hu_slice, hD0_slice, hall_ibp] with y huy hDy hy_ibp
  refine ⟨huy, hDy, ?_⟩
  let P : ℝ → F := fun x ↦ ∫ s in a..x, D (planarPt s y) e₀
  have hP_weak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ P
      (fun x ↦ D (planarPt x y) e₀) 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hDy
  have hP_int : IntegrableOn P (Ioo a b) volume := by
    have hcont : ContinuousOn P (Icc a b) := by
      simpa [uIcc_of_le hab.le] using
        TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hDy
          (left_mem_Icc.mpr hab.le)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  let w : ℝ → F := fun x ↦ u (planarPt x y) - P x
  have hw_int : IntegrableOn w (Ioo a b) volume := huy.sub hP_int
  have hw_orth : ∀ (q : QPair) (n : ℕ),
      ∫ x in Ioo a b, deriv (Φ q n : ℝ → ℝ) x • w x = 0 := by
    intro q n
    have hP_ibp := hP_weak.integral_lineDeriv_smul_eq_neg_integral_smul (Φ q n)
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Φ q n) 1,
      ← setIntegral_smul_eq_integral_smul (Φ q n)] at hP_ibp
    have hld : ∀ x : ℝ, lineDeriv ℝ (Φ q n : ℝ → ℝ) x 1 = deriv (Φ q n : ℝ → ℝ) x := fun x ↦ by
      rw [((Φ q n).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv]
    simp only [hld, Opens.coe_mk] at hP_ibp
    have hu_n := hy_ibp q n
    have hint1 : IntegrableOn (fun x ↦ deriv (Φ q n : ℝ → ℝ) x • u (planarPt x y))
        (Ioo a b) volume := by
      obtain ⟨M, hM⟩ :=
        ((Φ q n).contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
          (Φ q n).hasCompactSupport.deriv
      exact Integrable.bdd_smul huy M
        ((Φ q n).contDiff.continuous_deriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall hM)
    have hint2 : IntegrableOn (fun x ↦ deriv (Φ q n : ℝ → ℝ) x • P x) (Ioo a b) volume := by
      obtain ⟨M, hM⟩ :=
        ((Φ q n).contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
          (Φ q n).hasCompactSupport.deriv
      exact Integrable.bdd_smul hP_int M
        ((Φ q n).contDiff.continuous_deriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall hM)
    have hsub : (fun x ↦ deriv (Φ q n : ℝ → ℝ) x • w x) =
        fun x ↦ deriv (Φ q n : ℝ → ℝ) x • u (planarPt x y) -
          deriv (Φ q n : ℝ → ℝ) x • P x := by
      funext x; simp [w, smul_sub]
    rw [hsub, integral_sub hint1 hint2, hu_n, hP_ibp, sub_self]
  let c₀ : F := ∫ x in Ioo a b, (φ₀ : ℝ → ℝ) x • w x
  have hrat_zero : ∀ (r s : ℚ), a < (r : ℝ) → (r : ℝ) < (s : ℝ) → (s : ℝ) < b →
      ∫ x in Ioo (r : ℝ) (s : ℝ), (w x - c₀) = 0 := by
    intro r s har hrs hsb
    let q : QPair := ⟨(r, s), ⟨har, hrs, hsb⟩⟩
    have hn_eq : ∀ n : ℕ,
        ∫ x in Ioo a b, (η q n : ℝ → ℝ) x • w x =
          (∫ t : ℝ, (η q n : ℝ → ℝ) t) • c₀ := by
      intro n
      have h0 := hw_orth q n
      rw [hΦ_deriv q n] at h0
      set α : ℝ := ∫ t : ℝ, (η q n : ℝ → ℝ) t
      have h1 : Integrable (fun x ↦ (η q n : ℝ → ℝ) x • w x) (volume.restrict (Ioo a b)) :=
        Integrable.bdd_smul hw_int 1 (η q n).continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hη_bd q n x).1]; exact (hη_bd q n x).2)
      obtain ⟨M₀, hM₀⟩ := φ₀.continuous.bounded_above_of_compact_support φ₀.hasCompactSupport
      have h2 : Integrable (fun x ↦ α • ((φ₀ : ℝ → ℝ) x • w x)) (volume.restrict (Ioo a b)) :=
        (Integrable.bdd_smul hw_int M₀ φ₀.continuous.aestronglyMeasurable
          (Eventually.of_forall hM₀)).smul α
      have hdiff : (fun x ↦ ((η q n : ℝ → ℝ) x - α * (φ₀ : ℝ → ℝ) x) • w x) =
          fun x ↦ (η q n : ℝ → ℝ) x • w x - α • ((φ₀ : ℝ → ℝ) x • w x) := by
        funext x; rw [sub_smul, mul_smul]
      rw [hdiff, integral_sub h1 h2, integral_smul] at h0
      exact sub_eq_zero.mp h0
    have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ x in Ioo a b, (η q n : ℝ → ℝ) x • w x) atTop
        (𝓝 (∫ x in Ioo a b, ((Ioo (r : ℝ) (s : ℝ)).indicator (1 : ℝ → ℝ) x) • w x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x‖)
        (fun n ↦ (η q n).continuous.aestronglyMeasurable.smul hw_int.aestronglyMeasurable)
        hw_int.norm
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη_bd q n x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hη_bd q n x).2)
        (Eventually.of_forall fun x ↦ (hη_lim q x).smul tendsto_const_nhds)
    have hlim_α : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, (η q n : ℝ → ℝ) t) atTop
        (𝓝 (∫ t : ℝ, (Ioo (r : ℝ) (s : ℝ)).indicator (1 : ℝ → ℝ) t)) := by
      have hdom_int : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      refine tendsto_integral_of_dominated_convergence ((Ioo a b).indicator (1 : ℝ → ℝ))
        (fun n ↦ (η q n).continuous.aestronglyMeasurable) hdom_int
        (fun n ↦ Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hη_bd q n t).1]
          by_cases ht : t ∈ Ioo a b
          · rw [indicator_of_mem ht, Pi.one_apply]; exact (hη_bd q n t).2
          · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport
              (fun hmem ↦ ht ((η q n).tsupport_subset hmem))])
        (Eventually.of_forall (hη_lim q))
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (∫ t : ℝ, (η q n : ℝ → ℝ) t) • c₀) atTop
        (𝓝 ((∫ t : ℝ, (Ioo (r : ℝ) (s : ℝ)).indicator (1 : ℝ → ℝ) t) • c₀)) :=
      hlim_α.smul tendsto_const_nhds
    have heq := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (hn_eq n).symm)
    have hsub_rs : Ioo (r : ℝ) (s : ℝ) ⊆ Ioo a b := Ioo_subset_Ioo har.le hsb.le
    have hlhs_eq : ∫ x in Ioo a b, ((Ioo (r : ℝ) (s : ℝ)).indicator (1 : ℝ → ℝ) x) • w x =
        ∫ x in Ioo (r : ℝ) (s : ℝ), w x := by
      have h1 : (fun x ↦ ((Ioo (r : ℝ) (s : ℝ)).indicator (1 : ℝ → ℝ) x) • w x) =
          (Ioo (r : ℝ) (s : ℝ)).indicator w := by
        funext x; by_cases hx : x ∈ Ioo (r : ℝ) (s : ℝ) <;> simp [hx]
      rw [h1, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_rs]
    have hrhs_eq : (∫ t : ℝ, (Ioo (r : ℝ) (s : ℝ)).indicator (1 : ℝ → ℝ) t) • c₀ =
        ∫ x in Ioo (r : ℝ) (s : ℝ), c₀ := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const]
      simp
    rw [hlhs_eq, hrhs_eq] at heq
    rw [integral_sub (hw_int.mono_set hsub_rs)
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
      heq, sub_self]
  have hIoo_zero : ∀ u₁ u₂ : ℝ, a ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b →
      ∫ x in Ioo u₁ u₂, (w x - c₀) = 0 := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂
    rcases eq_or_lt_of_le hu₁₂ with rfl | hlt
    · simp
    let d₀ : ℝ := (u₂ - u₁) / 3
    have hd₀ : 0 < d₀ := by dsimp [d₀]; linarith
    have hex_r : ∀ n : ℕ, ∃ r : ℚ, u₁ < (r : ℝ) ∧ (r : ℝ) < u₁ + d₀ / ((n : ℝ) + 1) :=
      fun n ↦ exists_rat_btwn (lt_add_of_pos_right u₁ (div_pos hd₀ (by positivity)))
    have hex_s : ∀ n : ℕ, ∃ s : ℚ, u₂ - d₀ / ((n : ℝ) + 1) < (s : ℝ) ∧ (s : ℝ) < u₂ :=
      fun n ↦ exists_rat_btwn (sub_lt_self u₂ (div_pos hd₀ (by positivity)))
    choose rn hrn using hex_r
    choose sn hsn using hex_s
    have hrs_lt : ∀ n : ℕ, (rn n : ℝ) < (sn n : ℝ) := fun n ↦ by
      have h1 : d₀ / ((n : ℝ) + 1) ≤ d₀ :=
        div_le_self hd₀.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      have hr := (hrn n).2
      have hs := (hsn n).1
      dsimp [d₀] at hr hs h1
      linarith
    have hw_c₀_int : IntegrableOn (fun x ↦ w x - c₀) (Ioo u₁ u₂) volume :=
      (hw_int.mono_set (Ioo_subset_Ioo hu₁ hu₂)).sub
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    have hlim_ind : ∀ x ∈ Ioo u₁ u₂,
        Tendsto (fun n : ℕ ↦ (Ioo (rn n : ℝ) (sn n : ℝ)).indicator (fun t ↦ w t - c₀) x)
          atTop (𝓝 (w x - c₀)) := by
      intro x hx
      have hr_tend : Tendsto (fun n : ℕ ↦ (rn n : ℝ)) atTop (𝓝 u₁) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun n ↦ (hrn n).1.le) (fun n ↦ (hrn n).2.le)
        have h0 : Tendsto (fun n : ℕ ↦ d₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := d₀)).mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using tendsto_const_nhds.add h0
      have hs_tend : Tendsto (fun n : ℕ ↦ (sn n : ℝ)) atTop (𝓝 u₂) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun n ↦ (hsn n).1.le) (fun n ↦ (hsn n).2.le)
        have h0 : Tendsto (fun n : ℕ ↦ d₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := d₀)).mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using tendsto_const_nhds.sub h0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr_tend.eventually (Iio_mem_nhds hx.1),
        hs_tend.eventually (Ioi_mem_nhds hx.2)] with n h1 h2
      exact (indicator_of_mem (s := Ioo (rn n : ℝ) (sn n : ℝ)) (⟨h1, h2⟩ : x ∈ Ioo _ _)
        (fun t ↦ w t - c₀)).symm
    have htend := tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x - c₀‖)
      (fun n ↦ (hw_c₀_int.aestronglyMeasurable.indicator measurableSet_Ioo))
      hw_c₀_int.norm
      (fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hlim_ind))
    refine tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ ?_)
    have hsub_n : Ioo (rn n : ℝ) (sn n : ℝ) ⊆ Ioo u₁ u₂ :=
      Ioo_subset_Ioo (hrn n).1.le (hsn n).2.le
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_n,
      hrat_zero (rn n) (sn n) (lt_of_le_of_lt hu₁ (hrn n).1) (hrs_lt n)
        (lt_of_lt_of_le (hsn n).2 hu₂)]
  have hw_ae : w =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ c₀ := by
    let μI := volume.restrict (Ioo a b)
    have hwc_int : Integrable (fun x ↦ w x - c₀) μI :=
      hw_int.sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    let S : Set (Set ℝ) := range fun p : ℝ × ℝ ↦ Ioo p.1 p.2
    have hpi : IsPiSystem S := by
      rintro _ ⟨⟨p₁, q₁⟩, rfl⟩ _ ⟨⟨p₂, q₂⟩, rfl⟩ _
      exact ⟨(max p₁ p₂, min q₁ q₂), Ioo_inter_Ioo.symm⟩
    have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom S := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
      · rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]
        refine MeasurableSpace.generateFrom_mono ?_
        intro s hs
        simp only [mem_iUnion, mem_singleton_iff] at hs
        rcases hs with ⟨p, q, _, rfl⟩
        exact ⟨((p : ℝ), (q : ℝ)), rfl⟩
      · obtain ⟨⟨p, q⟩, rfl⟩ := hs
        exact isOpen_Ioo.measurableSet
    have hS_zero : ∀ s ∈ S, ∫ x in s, (w x - c₀) ∂μI = 0 := by
      rintro _ ⟨⟨p₁, q₁⟩, rfl⟩
      rw [Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioo]
      rcases le_or_gt (min q₁ b) (max p₁ a) with hle | hgt
      · simp [Ioo_eq_empty_of_le hle]
      · exact hIoo_zero (max p₁ a) (min q₁ b) (le_max_right _ _) hgt.le (min_le_right _ _)
    have huniv : ∫ x, (w x - c₀) ∂μI = 0 := hIoo_zero a b le_rfl hab.le le_rfl
    have hall := setIntegral_eq_zero_of_isPiSystem le_rfl hgen hpi hwc_int huniv hS_zero
    have hae0 := hwc_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp hx
  have hconst_weak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun _ : ℝ ↦ c₀) 0 1 :=
    hasWeakLineDerivOn_const c₀
  refine ((hconst_weak.add hP_weak).congr_ae ?_).congr_ae_deriv
    (EventuallyEq.of_eq (zero_add _))
  filter_upwards [hw_ae] with x hx
  change c₀ + P x = u (planarPt x y)
  rw [← hx]
  simp [w]

/-- **Vertical ACL slicing on an open rectangle.**
If `u : ℝ² → F` has weak Fréchet derivative `D` on `(a, b) × (c, d)` with `u` and `D` integrable
on `(a, b) × (c, d)`, then for almost every `x ∈ (a, b)` the vertical slice `y ↦ u (x, y)` has
weak derivative `y ↦ D (x, y) e₁` on `(c, d)`. -/
theorem TauCeti.HasWeakFDerivOn.ae_hasWeakLineDerivOn_vert_rect {a b c d : ℝ} {u : E₂ → F}
    {D : E₂ → E₂ →L[ℝ] F} (h : HasWeakFDerivOn volume (planarRect a b c d) u D)
    (hu : IntegrableOn u (planarRect a b c d : Set E₂) volume)
    (hD : IntegrableOn D (planarRect a b c d : Set E₂) volume) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      IntegrableOn (fun y ↦ u (planarPt x y)) (Ioo c d) volume ∧
      IntegrableOn (fun y ↦ D (planarPt x y) e₁) (Ioo c d) volume ∧
      HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩
        (fun y ↦ u (planarPt x y)) (fun y ↦ D (planarPt x y) e₁) 1 := by
  let S : E₂ ≃ₗᵢ[ℝ] E₂ :=
    { toLinearEquiv :=
        { toFun := fun z ↦ planarPt (z 1) (z 0)
          invFun := fun z ↦ planarPt (z 1) (z 0)
          map_add' := fun z w ↦ by ext i; fin_cases i <;> simp [planarPt]
          map_smul' := fun r z ↦ by ext i; fin_cases i <;> simp [planarPt]
          left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun z ↦ by ext i; fin_cases i <;> rfl }
      norm_map' := fun z ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [planarPt, add_comm] }
  have hS_mp : MeasurePreserving S (volume : Measure E₂) (volume : Measure E₂) :=
    S.measurePreserving
  have hS_rect : S ⁻¹' (planarRect a b c d : Set E₂) = (planarRect c d a b : Set E₂) := by
    ext z; simp [S, planarRect_def, and_comm]
  have hS_mp_rect : MeasurePreserving S
      (volume.restrict (planarRect c d a b : Set E₂))
      (volume.restrict (planarRect a b c d : Set E₂)) := by
    rw [← hS_rect]
    exact hS_mp.restrict_preimage (planarRect a b c d).isOpen.measurableSet
  have hweak_S : HasWeakFDerivOn volume (planarRect c d a b) (fun z ↦ u (S z))
      (fun z ↦ (D (S z)).comp S.toContinuousLinearEquiv.toContinuousLinearMap) := by
    have := h.completeSpace
    have hS_inv : ∀ z : E₂, S (S z) = z := fun z ↦ by ext i; fin_cases i <;> rfl
    have hu_loc : LocallyIntegrableOn (fun z ↦ u (S z)) (planarRect c d a b) volume :=
      IntegrableOn.locallyIntegrableOn (hS_mp_rect.integrable_comp_of_integrable hu)
    have hD_loc : LocallyIntegrableOn
        (fun z ↦ (D (S z)).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
        (planarRect c d a b) volume :=
      IntegrableOn.locallyIntegrableOn
        ((ContinuousLinearMap.compL ℝ E₂ E₂ F).flip
          S.toContinuousLinearEquiv.toContinuousLinearMap |>.integrable_comp
          (hS_mp_rect.integrable_comp_of_integrable hD))
    refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.hasWeakFDerivOn_of_forall hu_loc fun i ↦ ?_
    set v : E₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i
    have hDi_loc : LocallyIntegrableOn
        (fun z ↦ ((D (S z)).comp S.toContinuousLinearEquiv.toContinuousLinearMap) v)
        (planarRect c d a b) volume :=
      (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hD_loc
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨‹CompleteSpace F›, hu_loc, hDi_loc, fun φ ↦ ?_⟩
    let ψ : 𝓓(planarRect a b c d, ℝ) :=
      { toFun := fun z ↦ (φ : E₂ → ℝ) (S z)
        contDiff' := φ.contDiff.comp S.toContinuousLinearEquiv.contDiff
        hasCompactSupport' := by
          refine φ.hasCompactSupport.comp_homeomorph S.toHomeomorph
        tsupport_subset' := by
          intro z hz
          have hpre : S z ∈ tsupport (φ : E₂ → ℝ) :=
            tsupport_comp_subset_preimage (φ : E₂ → ℝ) S.continuous hz
          have hmem := φ.tsupport_subset hpre
          simpa [← hS_rect, hS_inv] using hmem }
    have hψ_ibp :=
      (h.hasWeakLineDerivOn (S v)).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hld_eq : ∀ z : E₂,
        lineDeriv ℝ (φ : E₂ → ℝ) z v = lineDeriv ℝ (ψ : E₂ → ℝ) (S z) (S v) := by
      intro z
      have hfdψ : HasFDerivAt (ψ : E₂ → ℝ)
          ((fderiv ℝ (φ : E₂ → ℝ) (S (S z))).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
          (S z) :=
        (φ.contDiff.differentiable (by simp) (S (S z))).hasFDerivAt.comp (S z)
          S.toContinuousLinearEquiv.hasFDerivAt
      rw [(φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv,
        (ψ.contDiff.differentiable (by simp) (S z)).lineDeriv_eq_fderiv, hfdψ.fderiv]
      simp [hS_inv]
    have hL : ∫ z : E₂, lineDeriv ℝ (φ : E₂ → ℝ) z v • u (S z) =
        ∫ z : E₂, lineDeriv ℝ (ψ : E₂ → ℝ) z (S v) • u z := by
      simp_rw [hld_eq]
      exact hS_mp.integral_comp S.toHomeomorph.measurableEmbedding
        (fun z ↦ lineDeriv ℝ (ψ : E₂ → ℝ) z (S v) • u z)
    have hR : ∫ z : E₂, (φ : E₂ → ℝ) z •
          ((D (S z)).comp S.toContinuousLinearEquiv.toContinuousLinearMap) v =
        ∫ z : E₂, (ψ : E₂ → ℝ) z • D z (S v) := by
      have harg : (fun z : E₂ ↦ (φ : E₂ → ℝ) z •
            ((D (S z)).comp S.toContinuousLinearEquiv.toContinuousLinearMap) v) =
          fun z : E₂ ↦ (ψ : E₂ → ℝ) (S z) • D (S z) (S v) := by
        funext z
        change (φ : E₂ → ℝ) z • D (S z) (S v) = (φ : E₂ → ℝ) (S (S z)) • D (S z) (S v)
        rw [hS_inv]
      rw [harg]
      exact hS_mp.integral_comp S.toHomeomorph.measurableEmbedding
        (fun z ↦ (ψ : E₂ → ℝ) z • D z (S v))
    rw [hL, hR]
    exact hψ_ibp
  have hu_S : IntegrableOn (fun z ↦ u (S z)) (planarRect c d a b : Set E₂) volume :=
    hS_mp_rect.integrable_comp_of_integrable hu
  have hD_S : IntegrableOn (fun z ↦ (D (S z)).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
      (planarRect c d a b : Set E₂) volume := by
    have h1 : IntegrableOn (fun z ↦ D (S z)) (planarRect c d a b : Set E₂) volume :=
      hS_mp_rect.integrable_comp_of_integrable hD
    exact (ContinuousLinearMap.compL ℝ E₂ E₂ F).flip
      S.toContinuousLinearEquiv.toContinuousLinearMap |>.integrable_comp h1
  have hhoriz := hweak_S.ae_hasWeakLineDerivOn_horiz_rect hu_S hD_S
  filter_upwards [hhoriz] with x hx
  have hSe0 : S e₀ = e₁ := by ext i; fin_cases i <;> simp [S, planarPt]
  have hpt : ∀ y : ℝ, S (planarPt y x) = planarPt x y := fun y ↦ by
    ext i; fin_cases i <;> rfl
  simpa [hpt, hSe0] using hx

end RectSlicing

/-! ### Horizontal strip oscillation and `L^q` lower bounds -/

section StripOscillation

/-- **Horizontal ACL oscillation lower bound across a rectangle with constant side strips.**
Let `a < a' ≤ b' < b` and `c < d`. Suppose `u : ℝ² → ℝ` has weak Fréchet derivative `D` on the
open rectangle `R = (a, b) × (c, d)` with `u` and `D` integrable on `R`, and suppose `u = c_L`
almost everywhere on the left sub-rectangle `(a, a') × (c, d)` and `u = c_R` almost everywhere on
the right sub-rectangle `(b', b) × (c, d)`. Then for almost every `y ∈ (c, d)`,
`|c_R - c_L| ≤ ∫ x in Ioo a b, ‖D (planarPt x y)‖`. -/
theorem TauCeti.HasWeakFDerivOn.ae_abs_sub_le_setIntegral_horiz_rect
    {a a' b' b c d cL cR : ℝ} (haa' : a < a') (ha'b' : a' ≤ b') (hb'b : b' < b)
    {u : E₂ → ℝ} {D : E₂ → E₂ →L[ℝ] ℝ}
    (h : HasWeakFDerivOn volume (planarRect a b c d) u D)
    (hu : IntegrableOn u (planarRect a b c d : Set E₂) volume)
    (hD : IntegrableOn D (planarRect a b c d : Set E₂) volume)
    (hL : ∀ᵐ z ∂volume.restrict (planarRect a a' c d : Set E₂), u z = cL)
    (hR : ∀ᵐ z ∂volume.restrict (planarRect b' b c d : Set E₂), u z = cR) :
    ∀ᵐ y ∂volume.restrict (Ioo c d),
      |cR - cL| ≤ ∫ x in Ioo a b, ‖D (planarPt x y)‖ := by
  have hab : a < b := (haa'.trans_le ha'b').trans hb'b
  have hL_slice : ∀ᵐ y ∂volume.restrict (Ioo c d),
      ∀ᵐ x ∂volume.restrict (Ioo a a'), u (planarPt x y) = cL := by
    have hmp := measurePreserving_planarProdCLE_rect a a' c d
    have hpre : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo c d)).prod (volume.restrict (Ioo a a')),
        u (planarPt p.2 p.1) = cL :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hmp.quasiMeasurePreserving.ae hL)
    exact Measure.ae_ae_of_ae_prod hpre
  have hR_slice : ∀ᵐ y ∂volume.restrict (Ioo c d),
      ∀ᵐ x ∂volume.restrict (Ioo b' b), u (planarPt x y) = cR := by
    have hmp := measurePreserving_planarProdCLE_rect b' b c d
    have hpre : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo c d)).prod (volume.restrict (Ioo b' b)),
        u (planarPt p.2 p.1) = cR :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hmp.quasiMeasurePreserving.ae hR)
    exact Measure.ae_ae_of_ae_prod hpre
  have hD_norm_int : IntegrableOn (fun z ↦ ‖D z‖) (planarRect a b c d : Set E₂) volume := hD.norm
  have hmp_full := measurePreserving_planarProdCLE_rect a b c d
  have hD_norm_slice : ∀ᵐ y ∂volume.restrict (Ioo c d),
      IntegrableOn (fun x ↦ ‖D (planarPt x y)‖) (Ioo a b) volume :=
    (integrable_prod_iff (hmp_full.integrable_comp_of_integrable hD_norm_int).swap.1).mp
      (hmp_full.integrable_comp_of_integrable hD_norm_int).swap |>.1
  filter_upwards [h.ae_hasWeakLineDerivOn_horiz_rect hu hD, hL_slice, hR_slice, hD_norm_slice]
    with y ⟨_, hDy, hwy⟩ hLy hRy hDny
  obtain ⟨v, hv_cont, hv_ae⟩ := hwy.exists_continuousOn_ae_eq hDy
  have hneL : (ae (volume.restrict (Ioo a a'))).NeBot :=
    ae_restrict_neBot.mpr (by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr haa')).ne')
  have hneR : (ae (volume.restrict (Ioo b' b))).NeBot :=
    ae_restrict_neBot.mpr (by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb'b)).ne')
  have hv_ae_L : v =ᵐ[volume.restrict (Ioo a a')] fun _ ↦ cL :=
    (hv_ae.symm.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo_right (ha'b'.trans hb'b.le)) le_rfl))).trans hLy
  have hv_ae_R : v =ᵐ[volume.restrict (Ioo b' b)] fun _ ↦ cR :=
    (hv_ae.symm.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo_left (haa'.le.trans ha'b')) le_rfl))).trans hRy
  obtain ⟨xL, ⟨hxL_eq, hxL_mem⟩⟩ := (hv_ae_L.and (ae_restrict_mem measurableSet_Ioo)).exists
  obtain ⟨xR, ⟨hxR_eq, hxR_mem⟩⟩ := (hv_ae_R.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hxL_Icc : xL ∈ Icc a b := ⟨hxL_mem.1.le, hxL_mem.2.le.trans (ha'b'.trans hb'b.le)⟩
  have hxR_Icc : xR ∈ Icc a b := ⟨(haa'.le.trans ha'b').trans hxR_mem.1.le, hxR_mem.2.le⟩
  have hxLR : xL ≤ xR := (hxL_mem.2.le.trans ha'b').trans hxR_mem.1.le
  have hftc := hwy.integral_eq_sub hDy hv_cont hv_ae hxL_Icc hxR_Icc
  dsimp only at hxL_eq hxR_eq
  rw [hxL_eq, hxR_eq] at hftc
  have hnorm_e0 : ‖e₀‖ = 1 := by simp
  calc |cR - cL|
      = ‖∫ r in xL..xR, D (planarPt r y) e₀‖ := by rw [hftc, Real.norm_eq_abs]
    _ ≤ ∫ r in xL..xR, ‖D (planarPt r y) e₀‖ :=
        intervalIntegral.norm_integral_le_integral_norm hxLR
    _ = ∫ r in Ioc xL xR, ‖D (planarPt r y) e₀‖ := intervalIntegral.integral_of_le hxLR
    _ = ∫ r in Ioo xL xR, ‖D (planarPt r y) e₀‖ := integral_Ioc_eq_integral_Ioo
    _ ≤ ∫ r in Ioo a b, ‖D (planarPt r y)‖ := by
        have hsub : Ioo xL xR ⊆ Ioo a b := Ioo_subset_Ioo hxL_Icc.1 hxR_Icc.2
        have hDy_norm : IntegrableOn (fun r ↦ ‖D (planarPt r y) e₀‖) (Ioo a b) volume := hDy.norm
        refine (setIntegral_mono_on (hDy_norm.mono_set hsub) (hDny.mono_set hsub)
          measurableSet_Ioo fun r _ ↦ ?_).trans
          (setIntegral_mono_set hDny (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ hr ↦ hsub hr))
        calc ‖D (planarPt r y) e₀‖ ≤ ‖D (planarPt r y)‖ * ‖e₀‖ := (D (planarPt r y)).le_opNorm e₀
          _ = ‖D (planarPt r y)‖ := by rw [hnorm_e0, mul_one]

/-- **Integrated `L^q` oscillation lower bound on a rectangle with constant side strips.**
Under the assumptions of `TauCeti.HasWeakFDerivOn.ae_abs_sub_le_setIntegral_horiz_rect`, for every
real exponent `1 ≤ q`:
`ENNReal.ofReal (|cR - cL| ^ q) * ENNReal.ofReal (d - c) ≤
  ENNReal.ofReal ((b - a) ^ (q - 1)) * ∫⁻ z in planarRect a b c d, ‖D z‖ₑ ^ q`. -/
theorem TauCeti.HasWeakFDerivOn.rpow_mul_le_setLIntegral_of_const_strips
    {a a' b' b c d cL cR q : ℝ} (haa' : a < a') (ha'b' : a' ≤ b') (hb'b : b' < b) (hq : 1 ≤ q)
    {u : E₂ → ℝ} {D : E₂ → E₂ →L[ℝ] ℝ}
    (h : HasWeakFDerivOn volume (planarRect a b c d) u D)
    (hu : IntegrableOn u (planarRect a b c d : Set E₂) volume)
    (hD : IntegrableOn D (planarRect a b c d : Set E₂) volume)
    (hL : ∀ᵐ z ∂volume.restrict (planarRect a a' c d : Set E₂), u z = cL)
    (hR : ∀ᵐ z ∂volume.restrict (planarRect b' b c d : Set E₂), u z = cR) :
    ENNReal.ofReal (|cR - cL| ^ q) * ENNReal.ofReal (d - c) ≤
      ENNReal.ofReal ((b - a) ^ (q - 1)) *
        ∫⁻ z in (planarRect a b c d : Set E₂), ‖D z‖ₑ ^ q := by
  have hab : a < b := (haa'.trans_le ha'b').trans hb'b
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hD_meas : AEMeasurable (fun z ↦ ‖D z‖ₑ ^ q)
      (volume.restrict (planarRect a b c d : Set E₂)) :=
    hD.aestronglyMeasurable.eNorm.pow_const q
  rw [setLIntegral_planarRect_eq_iterated hD_meas]
  have hslice_le : ∀ᵐ y ∂volume.restrict (Ioo c d),
      ENNReal.ofReal (|cR - cL| ^ q) ≤
        ENNReal.ofReal ((b - a) ^ (q - 1)) * ∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q := by
    have hD_slice_int : ∀ᵐ y ∂volume.restrict (Ioo c d),
        IntegrableOn (fun x ↦ ‖D (planarPt x y)‖) (Ioo a b) volume := by
      have hmp_full := measurePreserving_planarProdCLE_rect a b c d
      exact (integrable_prod_iff (hmp_full.integrable_comp_of_integrable hD.norm).swap.1).mp
        (hmp_full.integrable_comp_of_integrable hD.norm).swap |>.1
    filter_upwards [h.ae_abs_sub_le_setIntegral_horiz_rect haa' ha'b' hb'b hu hD hL hR,
      hD_slice_int] with y hy hDny
    have hlhs : ENNReal.ofReal (|cR - cL| ^ q) ≤
        (∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ) ^ q := by
      have h1 : ENNReal.ofReal |cR - cL| ≤ ∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ := by
        calc ENNReal.ofReal |cR - cL|
            ≤ ENNReal.ofReal (∫ x in Ioo a b, ‖D (planarPt x y)‖) := ENNReal.ofReal_le_ofReal hy
          _ = ∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ := by
              rw [ofReal_integral_eq_lintegral_ofReal hDny
                (Eventually.of_forall fun _ ↦ norm_nonneg _)]
              refine lintegral_congr fun x ↦ ?_
              rw [ofReal_norm]
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
      exact ENNReal.rpow_le_rpow h1 hq_pos.le
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simpa [sub_self, Real.rpow_zero] using hlhs
    · let q' : ℝ := q / (q - 1)
      have hconj : q.HolderConjugate q' := Real.holderConjugate_iff.mpr ⟨hq_gt, by
        dsimp [q']; field_simp [sub_ne_zero.mpr hq_gt.ne']; ring⟩
      have hfn_meas : AEMeasurable (fun x ↦ ‖D (planarPt x y)‖ₑ) (volume.restrict (Ioo a b)) := by
        simpa only [eNorm_norm] using hDny.aestronglyMeasurable.aemeasurable.eNorm
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo a b)) hconj
        (f := fun x ↦ ‖D (planarPt x y)‖ₑ) (g := fun _ ↦ (1 : ℝ≥0∞))
        hfn_meas aemeasurable_const
      have hholder' : ∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ≤
          (∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q) ^ (1 / q) *
            ENNReal.ofReal (b - a) ^ (1 / q') := by
        simpa [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
          using hholder
      have hexp : (1 / q') * q = q - 1 := by
        dsimp [q']; field_simp [hq_pos.ne', (sub_pos.mpr hq_gt).ne']
      calc ENNReal.ofReal (|cR - cL| ^ q)
          ≤ (∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ) ^ q := hlhs
        _ ≤ ((∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q) ^ (1 / q) *
              ENNReal.ofReal (b - a) ^ (1 / q')) ^ q :=
            ENNReal.rpow_le_rpow hholder' hq_pos.le
        _ = (∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q) *
              ENNReal.ofReal ((b - a) ^ (q - 1)) := by
            have hA : ((∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q) ^ (1 / q)) ^ q =
                ∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
            have hB : (ENNReal.ofReal (b - a) ^ (1 / q')) ^ q =
                ENNReal.ofReal ((b - a) ^ (q - 1)) := by
              rw [← ENNReal.rpow_mul, hexp,
                ENNReal.ofReal_rpow_of_nonneg hba_pos.le (sub_nonneg.mpr hq)]
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, hA, hB]
        _ = ENNReal.ofReal ((b - a) ^ (q - 1)) *
              ∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q := mul_comm _ _
  calc ENNReal.ofReal (|cR - cL| ^ q) * ENNReal.ofReal (d - c)
      = ∫⁻ _ in Ioo c d, ENNReal.ofReal (|cR - cL| ^ q) := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ ≤ ∫⁻ y in Ioo c d,
          (ENNReal.ofReal ((b - a) ^ (q - 1)) * ∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q) :=
        lintegral_mono_ae hslice_le
    _ = ENNReal.ofReal ((b - a) ^ (q - 1)) *
          ∫⁻ y in Ioo c d, ∫⁻ x in Ioo a b, ‖D (planarPt x y)‖ₑ ^ q := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

namespace PlanarACL

/-- Positive benchmark witness: the coordinate projection `x ↦ x 0` on `ℝ²` has weak derivative
`innerSL ℝ e₀` via `hasWeakFDerivOn_of_ae_lipschitz_slices`. -/
theorem hasWeakFDerivOn_fst_planar :
    HasWeakFDerivOn volume (⊤ : Opens E₂) (fun z : E₂ ↦ z 0)
      (fun _ : E₂ ↦ innerSL ℝ e₀) := by
  refine hasWeakFDerivOn_of_ae_lipschitz_slices
    (Continuous.locallyIntegrable (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      |>.locallyIntegrableOn _)
    (continuous_const.locallyIntegrable.locallyIntegrableOn _) ?_ ?_
  · refine Eventually.of_forall fun y ↦ ⟨⟨1, LipschitzWith.id⟩, Eventually.of_forall fun x _ ↦ ?_⟩
    have h1 : innerSL ℝ e₀ e₀ = (1 : ℝ) := by simp [innerSL_apply_apply]
    rw [h1]
    exact hasDerivAt_id x
  · refine Eventually.of_forall fun x ↦ ⟨⟨0, LipschitzWith.const x⟩,
      Eventually.of_forall fun y _ ↦ ?_⟩
    have h0 : innerSL ℝ e₀ e₁ = (0 : ℝ) := by
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    rw [h0]
    exact hasDerivAt_const y x

/-- Negative sharpness witness: the horizontal step function `z ↦ if z 0 < 0 then 0 else 1` fails
to admit any weak Fréchet derivative on `(-1, 1) × (-1, 1)`. -/
theorem not_exists_hasWeakFDerivOn_horiz_step :
    ¬ ∃ D : E₂ → E₂ →L[ℝ] ℝ,
      HasWeakFDerivOn volume (planarRect (-1) 1 (-1) 1)
        (fun z : E₂ ↦ if z 0 < 0 then (0 : ℝ) else 1) D := by
  rintro ⟨D, hD⟩
  let u : E₂ → ℝ := fun z ↦ if z 0 < 0 then 0 else 1
  have hK : IsCompact (planarProdCLE '' (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))) :=
    (isCompact_Icc.prod isCompact_Icc).image planarProdCLE.continuous
  have hK_sub : planarProdCLE '' (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) ⊆
      (planarRect (-1) 1 (-1) 1 : Set E₂) := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [SetLike.mem_coe, mem_planarRect_iff, planarProdCLE_apply, planarPt_apply_zero,
      planarPt_apply_one]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hR'_sub_K : (planarRect (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) : Set E₂) ⊆
      planarProdCLE '' (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) := by
    intro z hz
    exact ⟨(z 0, z 1), ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩,
      by ext i; fin_cases i <;> rfl⟩
  have hu_int : IntegrableOn u (planarRect (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) : Set E₂) volume :=
    (hD.locallyIntegrableOn.integrableOn_compact_subset hK_sub hK).mono_set hR'_sub_K
  have hD_int : IntegrableOn D (planarRect (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) : Set E₂) volume :=
    (hD.locallyIntegrableOn_deriv.integrableOn_compact_subset hK_sub hK).mono_set hR'_sub_K
  have hD_left : D =ᵐ[volume.restrict (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2) : Set E₂)] 0 := by
    have hconst : HasWeakFDerivOn volume (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2))
        (fun _ : E₂ ↦ (0 : ℝ)) 0 := hasWeakFDerivOn_zero
    have heq : (fun _ : E₂ ↦ (0 : ℝ)) =ᵐ[volume.restrict
        (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2) : Set E₂)] u := by
      filter_upwards [ae_restrict_mem (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2)).isOpen.measurableSet]
        with z hz
      simp [u, hz.1.2]
    exact ((hD.mono (fun z hz ↦ ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩)).ae_eq (hconst.congr_ae heq))
  have hD_right : D =ᵐ[volume.restrict (planarRect 0 (1 / 2) (-1 / 2) (1 / 2) : Set E₂)] 0 := by
    have hconst : HasWeakFDerivOn volume (planarRect 0 (1 / 2) (-1 / 2) (1 / 2))
        (fun _ : E₂ ↦ (1 : ℝ)) 0 := by
      refine hasWeakFDerivOn_of_ae_lipschitz_slices
        (continuous_const.locallyIntegrable.locallyIntegrableOn _)
        (continuous_const.locallyIntegrable.locallyIntegrableOn _)
        (Eventually.of_forall fun y ↦ ⟨⟨0, LipschitzWith.const (1 : ℝ)⟩,
          Eventually.of_forall fun x _ ↦ hasDerivAt_const x (1 : ℝ)⟩)
        (Eventually.of_forall fun x ↦ ⟨⟨0, LipschitzWith.const (1 : ℝ)⟩,
          Eventually.of_forall fun y _ ↦ hasDerivAt_const y (1 : ℝ)⟩)
    have heq : (fun _ : E₂ ↦ (1 : ℝ)) =ᵐ[volume.restrict
        (planarRect 0 (1 / 2) (-1 / 2) (1 / 2) : Set E₂)] u := by
      filter_upwards [ae_restrict_mem (planarRect 0 (1 / 2) (-1 / 2) (1 / 2)).isOpen.measurableSet]
        with z hz
      simp [u, not_lt.mpr hz.1.1.le]
    exact ((hD.mono (fun z hz ↦ ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩)).ae_eq (hconst.congr_ae heq))
  have hzero_line : volume ({z : E₂ | z 0 = 0 ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}) = 0 := by
    rw [← measurePreserving_planarProdCLE.measure_preimage]
    · have hpre : planarProdCLE ⁻¹' {z : E₂ | z 0 = 0 ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)} =
          ({0} : Set ℝ) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := by
        ext ⟨x, y⟩; simp [planarProdCLE_apply]
      rw [hpre, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · exact ((isClosed_singleton.preimage
        (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        (isOpen_Ioo.preimage
          (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet).nullMeasurableSet
  have hlint0 :
      ∫⁻ z in (planarRect (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) : Set E₂), ‖D z‖ₑ ^ (1 : ℝ) = 0 := by
    have hunion : (planarRect (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) : Set E₂) ⊆
        (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2) : Set E₂) ∪
          (planarRect 0 (1 / 2) (-1 / 2) (1 / 2) : Set E₂) ∪
          {z : E₂ | z 0 = 0 ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)} := by
      intro z hz
      rcases lt_trichotomy (z 0) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨⟨hz.1.1, hlt⟩, hz.2⟩)
      · exact Or.inr ⟨heq, hz.2⟩
      · exact Or.inl (Or.inr ⟨⟨hgt, hz.1.2⟩, hz.2⟩)
    refine nonpos_iff_eq_zero.mp ((lintegral_mono_set hunion).trans ?_)
    refine (lintegral_union_le _ _ _).trans ?_
    have h3 :
        ∫⁻ z in {z : E₂ | z 0 = 0 ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}, ‖D z‖ₑ ^ (1 : ℝ) = 0 :=
      setLIntegral_measure_zero _ _ hzero_line
    have h1 : ∫⁻ z in (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2) : Set E₂), ‖D z‖ₑ ^ (1 : ℝ) = 0 := by
      have hae : (fun z : E₂ ↦ ‖D z‖ₑ ^ (1 : ℝ)) =ᵐ[volume.restrict
          (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2) : Set E₂)] fun _ ↦ 0 :=
        hD_left.mono fun z hz ↦ by simp [hz]
      rw [lintegral_congr_ae hae, lintegral_zero]
    have h2 : ∫⁻ z in (planarRect 0 (1 / 2) (-1 / 2) (1 / 2) : Set E₂), ‖D z‖ₑ ^ (1 : ℝ) = 0 := by
      have hae : (fun z : E₂ ↦ ‖D z‖ₑ ^ (1 : ℝ)) =ᵐ[volume.restrict
          (planarRect 0 (1 / 2) (-1 / 2) (1 / 2) : Set E₂)] fun _ ↦ 0 :=
        hD_right.mono fun z hz ↦ by simp [hz]
      rw [lintegral_congr_ae hae, lintegral_zero]
    have h12 :
        ∫⁻ z in (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2) : Set E₂) ∪
          (planarRect 0 (1 / 2) (-1 / 2) (1 / 2) : Set E₂), ‖D z‖ₑ ^ (1 : ℝ) ≤ 0 := by
      refine (lintegral_union_le _ _ _).trans ?_
      rw [h1, h2, add_zero]
    calc (∫⁻ z in (planarRect (-1 / 2) 0 (-1 / 2) (1 / 2) : Set E₂) ∪
            (planarRect 0 (1 / 2) (-1 / 2) (1 / 2) : Set E₂), ‖D z‖ₑ ^ (1 : ℝ)) +
          ∫⁻ z in {z : E₂ | z 0 = 0 ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}, ‖D z‖ₑ ^ (1 : ℝ)
        ≤ 0 + 0 := add_le_add h12 h3.le
      _ = 0 := add_zero 0
  have hD_sub : HasWeakFDerivOn volume (planarRect (-1 / 2) (1 / 2) (-1 / 2) (1 / 2)) u D :=
    hD.mono fun z hz ↦ ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hbd := hD_sub.rpow_mul_le_setLIntegral_of_const_strips
    (a' := -1 / 4) (b' := 1 / 4) (cL := 0) (cR := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hu_int hD_int
    (by
      filter_upwards [ae_restrict_mem
        (planarRect (-1 / 2) (-1 / 4) (-1 / 2) (1 / 2)).isOpen.measurableSet] with z hz
      exact ite_eq_left (by linarith [hz.1.2]))
    (by
      filter_upwards [ae_restrict_mem
        (planarRect (1 / 4) (1 / 2) (-1 / 2) (1 / 2)).isOpen.measurableSet] with z hz
      exact ite_eq_right (not_lt.mpr (by linarith [hz.1.1])))
  rw [hlint0, mul_zero] at hbd
  norm_num at hbd

end PlanarACL

end StripOscillation

end
