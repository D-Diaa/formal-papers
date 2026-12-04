module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Classical $C^{2,1}$ Parabolic Regularity and Interior Heat Constant

This module defines classical $C^{2,1}$ parabolic regularity
`PaperLib.ParabolicBMO.IsParabolicC21On` on spacetime subsets of `ℝ × EuclideanSpace ℝ (Fin d)`,
proves its closure under linear operations, parabolic scaling, and translation, and defines the
explicit positive constant `PaperLib.ParabolicBMO.interiorHeatConst` governing interior
$L^p \to L^\infty$ estimates for $\partial_t w - \kappa \Delta w = f$ when $p > (d + 2) / 2$.

## Main declarations

* `PaperLib.ParabolicBMO.IsParabolicC21On`: classical $C^{2,1}$ parabolic regularity on spacetime
  subsets.
* `PaperLib.ParabolicBMO.isParabolicC21On_iff`: `@[grind =]` characterization of
  `IsParabolicC21On`.
* `PaperLib.ParabolicBMO.IsParabolicC21On.continuousOn_laplacian`: joint continuity of
  $(t, x) \mapsto \Delta(w\,t)\,x$.
* `PaperLib.ParabolicBMO.IsParabolicC21On.comp_parabolicScale`,
  `PaperLib.ParabolicBMO.IsParabolicC21On.comp_translate`: stability under parabolic rescaling and
  translation.
* `PaperLib.ParabolicBMO.interiorHeatConst`, `PaperLib.ParabolicBMO.interiorHeatConst_pos`:
  explicit positive constant in the interior $L^p \to L^\infty$ parabolic estimate.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBMO

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff Nat NNReal RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

section ParabolicC21

/-- Classical $C^{2,1}$ parabolic regularity of `w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` on a
spacetime set `U`: joint continuity of `w`, pointwise time differentiability with jointly
continuous time derivative `∂_t w`, and pointwise second-order spatial smoothness with jointly
continuous first and second spatial Fréchet derivatives on `U`. -/
def IsParabolicC21On {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) : Prop :=
  ContinuousOn (Function.uncurry w) U ∧
    (∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ w s z.2) z.1) ∧
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ w s z.2) z.1) U ∧
    (∀ z ∈ U, ContDiffAt ℝ 2 (w z.1) z.2) ∧
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (w z.1) z.2) U ∧
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 2 (w z.1) z.2) U

/-- Definitional unfolding of `IsParabolicC21On`. -/
theorem isParabolicC21On_def {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    IsParabolicC21On w U =
      (ContinuousOn (Function.uncurry w) U ∧
        (∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ w s z.2) z.1) ∧
        ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ w s z.2) z.1) U ∧
        (∀ z ∈ U, ContDiffAt ℝ 2 (w z.1) z.2) ∧
        ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (w z.1) z.2) U ∧
        ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 2 (w z.1) z.2) U) :=
  by rfl

@[grind =]
theorem isParabolicC21On_iff {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} :
    IsParabolicC21On w U ↔
      ContinuousOn (Function.uncurry w) U ∧
        (∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ w s z.2) z.1) ∧
        ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ w s z.2) z.1) U ∧
        (∀ z ∈ U, ContDiffAt ℝ 2 (w z.1) z.2) ∧
        ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (w z.1) z.2) U ∧
        ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 2 (w z.1) z.2) U :=
  by rw [isParabolicC21On_def]

/-- Joint spacetime continuity extracted from `IsParabolicC21On`. -/
theorem IsParabolicC21On.continuousOn {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U) :
    ContinuousOn (Function.uncurry w) U := hw.1

/-- Pointwise time differentiability extracted from `IsParabolicC21On`. -/
theorem IsParabolicC21On.differentiableAt_time {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) :
    DifferentiableAt ℝ (fun s ↦ w s z.2) z.1 := hw.2.1 z hz

/-- Joint continuity of the time derivative extracted from `IsParabolicC21On`. -/
theorem IsParabolicC21On.continuousOn_deriv_time {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U) :
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ w s z.2) z.1) U :=
  hw.2.2.1

/-- Pointwise spatial `C²` regularity extracted from `IsParabolicC21On`. -/
theorem IsParabolicC21On.contDiffAt_space {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) :
    ContDiffAt ℝ 2 (w z.1) z.2 := hw.2.2.2.1 z hz

/-- Joint continuity of the spatial Fréchet derivative extracted from `IsParabolicC21On`. -/
theorem IsParabolicC21On.continuousOn_fderiv_space {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U) :
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (w z.1) z.2) U :=
  hw.2.2.2.2.1

/-- Joint continuity of the second spatial Fréchet derivative extracted from `IsParabolicC21On`. -/
theorem IsParabolicC21On.continuousOn_iteratedFDeriv_two_space {d : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hw : IsParabolicC21On w U) :
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 2 (w z.1) z.2) U :=
  hw.2.2.2.2.2

/-- Joint continuity of the spatial Laplacian `(t, x) ↦ Δ (w t) x` on `U`. -/
theorem IsParabolicC21On.continuousOn_laplacian {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U) :
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ (Δ (w z.1)) z.2) U := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Space d) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space d) ℝ
      ![stdOrthonormalBasis ℝ (Space d) i, stdOrthonormalBasis ℝ (Space d) i]
  exact (L.continuous.comp_continuousOn hw.continuousOn_iteratedFDeriv_two_space).congr
    fun z _ ↦ TauCeti.laplacian_eq_traceL_iteratedFDeriv (w z.1) z.2

/-- Monotonicity of `IsParabolicC21On` with respect to set inclusion. -/
theorem IsParabolicC21On.mono {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U₁ U₂ : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U₂) (hU : U₁ ⊆ U₂) :
    IsParabolicC21On w U₁ :=
  ⟨hw.1.mono hU, fun z hz ↦ hw.2.1 z (hU hz), hw.2.2.1.mono hU,
    fun z hz ↦ hw.2.2.2.1 z (hU hz), hw.2.2.2.2.1.mono hU, hw.2.2.2.2.2.mono hU⟩

/-- Every globally $C^2$ spacetime function satisfies `IsParabolicC21On` on any set `U`. -/
theorem isParabolicC21On_of_contDiff {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 2 (Function.uncurry w)) (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    IsParabolicC21On w U := by
  have hdt : ∀ z : ℝ × Space d,
      HasDerivAt (fun s ↦ w s z.2) (fderiv ℝ (Function.uncurry w) z (1, 0)) z.1 := fun z ↦ by
    have h1 := (hw.differentiable (by norm_num) z).hasFDerivAt
    have h2 : HasFDerivAt (fun s : ℝ ↦ (s, z.2)) (ContinuousLinearMap.inl ℝ ℝ (Space d)) z.1 :=
      hasFDerivAt_prodMk_left z.1 z.2
    exact (h1.comp z.1 h2).hasDerivAt
  have hdx : ∀ t : ℝ, ContDiff ℝ 2 (w t) := fun _ ↦ hw.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hw.continuous.continuousOn, fun z _ ↦ (hdt z).differentiableAt, ?_,
    fun z _ ↦ (hdx z.1).contDiffAt, ?_, ?_⟩
  · exact (((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn).congr
      fun z _ ↦ (hdt z).deriv
  · refine (((ContinuousLinearMap.compL ℝ (Space d) (ℝ × Space d) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ (Space d))).continuous.comp
      (hw.continuous_fderiv (by norm_num)) |>.continuousOn).congr fun z _ ↦ ?_
    have h1 : HasFDerivAt (Function.uncurry w) (fderiv ℝ (Function.uncurry w) z) z :=
      (hw.differentiable (by norm_num) z).hasFDerivAt
    have hcomp := HasFDerivAt.comp z.2 h1 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    exact hcomp.fderiv
  · let inr : Space d →L[ℝ] ℝ × Space d := ContinuousLinearMap.inr ℝ ℝ (Space d)
    let compL : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ × Space d) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Space d) ℝ :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin 2 ↦ inr)
    refine (compL.continuous.comp (hw.continuous_iteratedFDeriv le_rfl)
      |>.continuousOn).congr fun z _ ↦ ?_
    let g_z : ℝ × Space d → ℝ := fun p ↦ Function.uncurry w ((z.1, (0 : Space d)) + p)
    have hfun : w z.1 = g_z ∘ inr := by
      funext y; simp [g_z, inr, Function.uncurry]
    have hshift : ContDiff ℝ 2 g_z := hw.comp (contDiff_const.add contDiff_id)
    rw [hfun, inr.iteratedFDeriv_comp_right hshift z.2 le_rfl]
    have hadd : iteratedFDeriv ℝ 2 g_z (inr z.2) =
        iteratedFDeriv ℝ 2 (Function.uncurry w) z := by
      simpa [g_z, inr] using
        iteratedFDeriv_comp_add_left (f := Function.uncurry w) 2 (z.1, (0 : Space d)) (inr z.2)
    rw [hadd]; rfl

/-- Every constant function satisfies `IsParabolicC21On` on any spacetime set `U`. -/
theorem isParabolicC21On_const {d : ℕ} (c : ℝ) (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    IsParabolicC21On (fun _ _ ↦ c) U :=
  isParabolicC21On_of_contDiff contDiff_const U

/-- Closure of `IsParabolicC21On` under scalar multiplication by a real constant. -/
theorem IsParabolicC21On.const_mul {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U) (c : ℝ) :
    IsParabolicC21On (fun t x ↦ c * w t x) U := by
  refine ⟨(continuousOn_const (c := c)).mul hw.1, fun z hz ↦ (hw.2.1 z hz).const_mul c, ?_,
    fun z hz ↦ contDiffAt_const.mul (hw.2.2.2.1 z hz), ?_, ?_⟩
  · exact ((continuousOn_const (c := c)).mul hw.2.2.1).congr fun z hz ↦
      deriv_const_mul c (hw.2.1 z hz)
  · exact ((continuousOn_const (c := c)).smul hw.2.2.2.2.1).congr fun z hz ↦
      fderiv_const_mul ((hw.2.2.2.1 z hz).differentiableAt (by norm_num)) c
  · refine ((continuousOn_const (c := c)).smul hw.2.2.2.2.2).congr fun z hz ↦ ?_
    change iteratedFDeriv ℝ 2 (c • w z.1) z.2 = c • iteratedFDeriv ℝ 2 (w z.1) z.2
    exact iteratedFDeriv_const_smul_apply (hw.2.2.2.1 z hz)

/-- Closure of `IsParabolicC21On` under negation. -/
theorem IsParabolicC21On.neg {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hw : IsParabolicC21On w U) :
    IsParabolicC21On (fun t x ↦ -w t x) U := by simpa using hw.const_mul (-1)

/-- Closure of `IsParabolicC21On` under pointwise addition. -/
theorem IsParabolicC21On.add {d : ℕ} {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hw₁ : IsParabolicC21On w₁ U) (hw₂ : IsParabolicC21On w₂ U) :
    IsParabolicC21On (fun t x ↦ w₁ t x + w₂ t x) U := by
  refine ⟨hw₁.1.add hw₂.1, fun z hz ↦ (hw₁.2.1 z hz).add (hw₂.2.1 z hz), ?_,
    fun z hz ↦ (hw₁.2.2.2.1 z hz).add (hw₂.2.2.2.1 z hz), ?_, ?_⟩
  · exact (hw₁.2.2.1.add hw₂.2.2.1).congr fun z hz ↦ deriv_add (hw₁.2.1 z hz) (hw₂.2.1 z hz)
  · exact (hw₁.2.2.2.2.1.add hw₂.2.2.2.2.1).congr fun z hz ↦
      fderiv_add ((hw₁.2.2.2.1 z hz).differentiableAt (by norm_num))
        ((hw₂.2.2.2.1 z hz).differentiableAt (by norm_num))
  · exact (hw₁.2.2.2.2.2.add hw₂.2.2.2.2.2).congr fun z hz ↦
      iteratedFDeriv_add_apply (hw₁.2.2.2.1 z hz) (hw₂.2.2.2.1 z hz)

/-- Closure of `IsParabolicC21On` under pointwise subtraction. -/
theorem IsParabolicC21On.sub {d : ℕ} {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hw₁ : IsParabolicC21On w₁ U) (hw₂ : IsParabolicC21On w₂ U) :
    IsParabolicC21On (fun t x ↦ w₁ t x - w₂ t x) U := by
  simpa [sub_eq_add_neg] using hw₁.add hw₂.neg

/-- Parabolic scaling and spacetime translation invariance of `IsParabolicC21On`: if `w` is
$C^{2,1}$ on `V`, then `(s, y) ↦ w (t₀ + r ^ 2 * s) (x₀ + r • y)` is $C^{2,1}$ on any set `U`
mapped into `V` by `(s, y) ↦ (t₀ + r ^ 2 * s, x₀ + r • y)`. -/
theorem IsParabolicC21On.comp_parabolicScale {d : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U V : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hw : IsParabolicC21On w V) (t₀ r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hUV : ∀ z ∈ U, (t₀ + r ^ 2 * z.1, x₀ + r • z.2) ∈ V) :
    IsParabolicC21On (fun s y ↦ w (t₀ + r ^ 2 * s) (x₀ + r • y)) U := by
  let Φ : ℝ × Space d → ℝ × Space d := fun z ↦ (t₀ + r ^ 2 * z.1, x₀ + r • z.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
      (continuous_const.add ((continuous_const (y := r)).smul continuous_snd))
  have hdt : ∀ z ∈ U, HasDerivAt (fun s ↦ w (t₀ + r ^ 2 * s) (x₀ + r • z.2))
      (r ^ 2 * deriv (fun τ ↦ w τ (x₀ + r • z.2)) (t₀ + r ^ 2 * z.1)) z.1 := fun z hz ↦ by
    have h1 := (hw.differentiableAt_time (hUV z hz)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ t₀ + r ^ 2 * s) (r ^ 2) z.1 := by
      simpa using (hasDerivAt_const z.1 t₀).fun_add ((hasDerivAt_id z.1).const_mul (r ^ 2))
    simpa [Function.comp_def, mul_comm] using h1.comp z.1 h2
  refine ⟨hw.1.comp hΦ_cont.continuousOn hUV,
    fun z hz ↦ (hdt z hz).differentiableAt, ?_, ?_, ?_, ?_⟩
  · exact ((continuousOn_const (c := r ^ 2)).mul
      (hw.2.2.1.comp hΦ_cont.continuousOn hUV)).congr fun z hz ↦ (hdt z hz).deriv
  · exact fun z hz ↦ (hw.contDiffAt_space (hUV z hz)).comp z.2
      ((contDiff_const.add (contDiff_id.const_smul r)).contDiffAt)
  · refine ((continuousOn_const (c := r)).smul
      (hw.2.2.2.2.1.comp hΦ_cont.continuousOn hUV)).congr fun z hz ↦ ?_
    have h1 := ((hw.contDiffAt_space (hUV z hz)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Space d ↦ x₀ + r • y)
        (r • ContinuousLinearMap.id ℝ (Space d)) z.2 := by
      simpa using (hasFDerivAt_const x₀ z.2).fun_add ((hasFDerivAt_id z.2).const_smul r)
    have hcomp : HasFDerivAt (fun y : Space d ↦ w (Φ z).1 (x₀ + r • y))
        ((fderiv ℝ (w (Φ z).1) (Φ z).2).comp (r • ContinuousLinearMap.id ℝ (Space d))) z.2 :=
      h1.comp z.2 h2
    rw [hcomp.fderiv]; ext v; simp [Φ]
  · refine ((continuousOn_const (c := r ^ 2)).smul
      (hw.2.2.2.2.2.comp hΦ_cont.continuousOn hUV)).congr fun z _ ↦ ?_
    have h1 := TauCeti.iteratedFDeriv_comp_const_smul_apply
      (fun u : Space d ↦ w (t₀ + r ^ 2 * z.1) (x₀ + u)) r z.2 2
    have h2 : iteratedFDeriv ℝ 2 (fun u : Space d ↦ w (t₀ + r ^ 2 * z.1) (x₀ + u)) (r • z.2) =
        iteratedFDeriv ℝ 2 (w (t₀ + r ^ 2 * z.1)) (x₀ + r • z.2) :=
      iteratedFDeriv_comp_add_left (f := w (t₀ + r ^ 2 * z.1)) 2 x₀ (r • z.2)
    exact h1.trans (congrArg (r ^ 2 • ·) h2)

/-- Spacetime translation invariance of `IsParabolicC21On`. -/
theorem IsParabolicC21On.comp_translate {d : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U V : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hw : IsParabolicC21On w V) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hUV : ∀ z ∈ U, (t₀ + z.1, x₀ + z.2) ∈ V) :
    IsParabolicC21On (fun s y ↦ w (t₀ + s) (x₀ + y)) U := by
  simpa using hw.comp_parabolicScale t₀ 1 x₀ (by simpa using hUV)

end ParabolicC21

section Constant

/-- Explicit positive constant $C(d, p, \kappa)$ in the interior $L^p \to L^\infty$ parabolic
estimate on backward cylinders $Q_{r/2}^-(t_0, x_0) \subset Q_r^-(t_0, x_0)$. -/
def interiorHeatConst (d : ℕ) (p κ : ℝ) : ℝ :=
  let c₁ : ℝ := sSup ((fun u : ℝ ↦ |deriv Real.smoothTransition u|) '' Set.Icc 0 1)
  let c₂ : ℝ := sSup ((fun u : ℝ ↦ |deriv (deriv Real.smoothTransition) u|) '' Set.Icc 0 1)
  let vd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let K₀ : ℝ := (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * (d ! : ℝ) * Real.exp 1
  let K₁ : ℝ := 8 * (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((d + 1)! : ℝ) * Real.exp 1
  let Blap : ℝ := 4 * (64 / 13) ^ 2 * c₂ + 2 * (d : ℝ) * (64 / 13) * c₁
  let Bgrad : ℝ := 2 * (64 / 13) * c₁
  let Ct : ℝ := 8 * c₁ * (π * κ) ^ (-(d : ℝ) / 2) * vd
  let Cx : ℝ := κ * (K₀ * Blap + 2 * K₁ * Bgrad) * vd
  let γ : ℝ := (d : ℝ) / (2 * (p - 1))
  let Cf : ℝ := ((4 * π * κ) ^ (-γ) * (2 / (1 - γ))) ^ ((p - 1) / p) * vd ^ (1 / p)
  max (Ct + Cx) Cf

/-- Definitional unfolding of `interiorHeatConst`. -/
theorem interiorHeatConst_def (d : ℕ) (p κ : ℝ) :
    interiorHeatConst d p κ =
      let c₁ : ℝ := sSup ((fun u : ℝ ↦ |deriv Real.smoothTransition u|) '' Set.Icc 0 1)
      let c₂ : ℝ := sSup ((fun u : ℝ ↦ |deriv (deriv Real.smoothTransition) u|) '' Set.Icc 0 1)
      let vd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      let K₀ : ℝ := (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * (d ! : ℝ) * Real.exp 1
      let K₁ : ℝ := 8 * (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((d + 1)! : ℝ) * Real.exp 1
      let Blap : ℝ := 4 * (64 / 13) ^ 2 * c₂ + 2 * (d : ℝ) * (64 / 13) * c₁
      let Bgrad : ℝ := 2 * (64 / 13) * c₁
      let Ct : ℝ := 8 * c₁ * (π * κ) ^ (-(d : ℝ) / 2) * vd
      let Cx : ℝ := κ * (K₀ * Blap + 2 * K₁ * Bgrad) * vd
      let γ : ℝ := (d : ℝ) / (2 * (p - 1))
      let Cf : ℝ := ((4 * π * κ) ^ (-γ) * (2 / (1 - γ))) ^ ((p - 1) / p) * vd ^ (1 / p)
      max (Ct + Cx) Cf :=
  by rfl

/-- Strict positivity of `interiorHeatConst d p κ` when `1 ≤ d`, `(d + 2) / 2 < p`, and `0 < κ`. -/
theorem interiorHeatConst_pos {d : ℕ} {p κ : ℝ}
    (hd : 1 ≤ d) (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ) :
    0 < interiorHeatConst d p κ := by
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  have hγ_lt : (d : ℝ) / (2 * (p - 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1γ : 0 < 1 - (d : ℝ) / (2 * (p - 1)) := sub_pos.mpr hγ_lt
  have hvd : 0 < volume.real (Metric.ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [interiorHeatConst_def]; dsimp only
  refine lt_max_of_lt_right ?_; positivity

/-- Strict positivity of `interiorHeatConst d p κ` under `[NeZero d]`. -/
theorem interiorHeatConst_pos_of_neZero {d : ℕ} [NeZero d] {p κ : ℝ}
    (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ) :
    0 < interiorHeatConst d p κ :=
  interiorHeatConst_pos (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) hp hκ

end Constant

end PaperLib.ParabolicBMO
