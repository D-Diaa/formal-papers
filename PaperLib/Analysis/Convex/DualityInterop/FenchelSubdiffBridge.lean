/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.Convex.LegendreDuality
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.MonotoneOperator.Basic
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.NaturalGradient.FenchelMirror
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fenchel Duality, Subdifferential Monotonicity, and Smoothness Bridges

Cross-stack interoperability theorems connecting Mathlib's `ConvexOn` and `StrongConvexOn`
predicates, TauCeti's Legendre–Fenchel conjugate, biconjugation, and subdifferential APIs, and
PaperLib's conjugate smoothness, Legendre duality, Fenchel–Rockafellar, and monotone-operator
frameworks.

## Main declarations

* **Conjugate and epigraph bridges**: `ConvexDualityInterop.fenchelConjugate_eq_tauCeti_bridge`,
  `ConvexDualityInterop.fenchelConjugate_strongDual_eq_tauCeti`,
  `ConvexDualityInterop.fenchelConjugate_strongDual_eq_innerₗ`,
  `ConvexDualityInterop.convex_epigraph_coe_iff`,
  `ConvexDualityInterop.fenchelBiconjugate_coe_eq_of_convexOn_lowerSemicontinuous`.
* **Fenchel–Young equality and subdifferential inversion**:
  `ConvexDualityInterop.fenchelYoung_eq_iff_mem_subdifferential`,
  `ConvexDualityInterop.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate`,
  `ConvexDualityInterop.fenchelYoung_eq_tfae_subdifferential`,
  `ConvexDualityInterop.fenchelYoung_coe_eq_tfae_subdifferential`.
* **Subdifferential and gradient monotonicity**:
  `ConvexDualityInterop.subdifferential_isMaximalMonotone_bridge`,
  `ConvexDualityInterop.subdifferential_coe_isMaximalMonotone`,
  `ConvexDualityInterop.isMonotone_of_mem_subdifferential_strongDual`,
  `ConvexDualityInterop.isMonotone_fderiv_of_convexOn`,
  `ConvexDualityInterop.isStrictlyMonotone_fderiv_of_strictConvexOn`,
  `ConvexDualityInterop.isCoercive_fderiv_of_strongConvexOn`.
* **Strong-convexity / Lipschitz-gradient conjugate duality**:
  `ConvexDualityInterop.hasLipschitzGrad_conjugate_of_strongConvexOn`,
  `ConvexDualityInterop.strongConvexOn_conjugate_of_hasLipschitzGrad`,
  `ConvexDualityInterop.strongConvexOn_iff_conjugate_lipschitzGrad`.
* **Baillon–Haddad cocoercivity**: `ConvexDualityInterop.baillonHaddad_cocoercive_bridge`,
  `ConvexDualityInterop.baillonHaddad_iff_isCocoercive`,
  `ConvexDualityInterop.isMaximalMonotone_ofFun_grad_of_hasLipschitzGrad`.
* **Non-vacuity and sharpness witnesses**:
  `ConvexDualityInterop.strongConvexOn_half_mul_norm_sq_conjugate_witness`,
  `ConvexDualityInterop.not_isCocoercive_neg_id_witness`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace ConvexDualityInterop

/-! ### Conjugate and Epigraph Bridges -/

section ConjugateBridges

private lemma flip_innerₗ_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (innerₗ H).flip = innerₗ H := by
  ext x y
  simp [innerₗ_apply_apply]

private lemma lowerSemicontinuous_coe_of_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hlsc : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x : X ↦ (f x : EReal)) := by
  intro x y hy
  induction y with
  | bot => exact Eventually.of_forall fun z ↦ EReal.bot_lt_coe (f z)
  | top => exact False.elim (not_lt_of_ge le_top hy)
  | coe r =>
      have hr : r < f x := EReal.coe_lt_coe_iff.mp hy
      exact (hlsc x r hr).mono fun z hz ↦ EReal.coe_lt_coe_iff.mpr hz

/-- On any real inner product space `H`, `Optimization.bilinFenchelConjugate` for the continuous
inner-product pairing `innerSL ℝ` agrees with `TauCeti.fenchelConjugate (innerₗ H)`. -/
theorem fenchelConjugate_eq_tauCeti_bridge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (y : H) :
    Optimization.bilinFenchelConjugate (innerSL ℝ) f y =
      TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y := by
  rw [Optimization.bilinFenchelConjugate_def, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  rfl

/-- On any real normed space `E`, `Optimization.bilinFenchelConjugate` for
`Optimization.strongDualPairing E` agrees with `TauCeti.fenchelConjugate TauCeti.strongDualPairing`
from Fenchel–Rockafellar duality. -/
theorem fenchelConjugate_strongDual_eq_tauCeti {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (yStar : StrongDual ℝ E) :
    Optimization.bilinFenchelConjugate (Optimization.strongDualPairing E) f yStar =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun x ↦ (f x : EReal)) yStar := by
  rw [Optimization.bilinFenchelConjugate_def, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  rw [TauCeti.strongDualPairing_apply]
  rfl

/-- On any real inner product space `H`, evaluating the strong-dual Fenchel conjugate at the Riesz
functional `innerSL ℝ y` agrees with the inner-product Fenchel conjugate at `y`. -/
theorem fenchelConjugate_strongDual_eq_innerₗ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → EReal) (y : H) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing φ (innerSL ℝ y) =
      TauCeti.fenchelConjugate (innerₗ H) φ y := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  simp [TauCeti.strongDualPairing_apply, innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- Mathlib's global convexity `ConvexOn ℝ Set.univ f` is equivalent to TauCeti's epigraph
convexity `Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)}`. -/
theorem convex_epigraph_coe_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} ↔ ConvexOn ℝ Set.univ f := by
  have hset : {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} = {p : E × ℝ | f p.1 ≤ p.2} := by
    ext p
    simp [EReal.coe_le_coe_iff]
  rw [hset]
  constructor
  · intro h
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hx : (x, f x) ∈ {p : E × ℝ | f p.1 ≤ p.2} := by simp
    have hy : (y, f y) ∈ {p : E × ℝ | f p.1 ≤ p.2} := by simp
    simpa [smul_eq_mul] using h hx hy ha hb hab
  · intro hf p hp q hq a b ha hb hab
    have hconv := hf.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hconv ⊢
    nlinarith

/-- **Fenchel–Moreau biconjugation for real convex functions**: if `f : H → ℝ` is globally convex
and lower semicontinuous on a real Hilbert space `H`, then its double inner-product Fenchel
conjugate equals `x ↦ (f x : EReal)`. -/
theorem fenchelBiconjugate_coe_eq_of_convexOn_lowerSemicontinuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f) :
    TauCeti.fenchelConjugate (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal))) =
      fun x ↦ (f x : EReal) :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_coe_iff.mpr hf)
    (lowerSemicontinuous_coe_of_lowerSemicontinuous hlsc)
    (fun x ↦ EReal.coe_ne_bot (f x))

end ConjugateBridges

/-! ### Fenchel–Young Equality and Subdifferential Inversion -/

section FenchelYoungBridges

/-- **Fenchel–Young equality characterization**: for any real bilinear pairing `B` and extended-real
functional `f`, equality `f x + f*(y) = B x y` holds if and only if `y ∈ ∂f(x)`. -/
theorem fenchelYoung_eq_iff_mem_subdifferential {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E} {y : F} :
    f x + TauCeti.fenchelConjugate B f y = (B x y : EReal) ↔
      y ∈ TauCeti.subdifferential B f x :=
  (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq B).symm

/-- **Subdifferential inversion on a Hilbert space**: for an epigraph-convex, lower-semicontinuous
functional `f : H → EReal` never taking `⊥`, `y ∈ ∂f(x) ↔ x ∈ ∂f*(y)`. -/
theorem mem_subdifferential_iff_mem_subdifferential_fenchelConjugate {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥) {x y : H} :
    y ∈ TauCeti.subdifferential (innerₗ H) f x ↔
      x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) y := by
  have hbiconj :
      TauCeti.fenchelConjugate (innerₗ H).flip (TauCeti.fenchelConjugate (innerₗ H) f) x = f x := by
    rw [flip_innerₗ_eq]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf hlsc hbot) x
  have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H) (y := y) hbiconj
  rw [flip_innerₗ_eq] at hiff
  exact hiff.symm

/-- **Three-way Fenchel–Young equivalence on a Hilbert space**: for an epigraph-convex,
lower-semicontinuous functional `f : H → EReal` never taking `⊥`, the following are equivalent:
1. `f x + f*(y) = ⟪x, y⟫`,
2. `y ∈ ∂f(x)`,
3. `x ∈ ∂f*(y)`. -/
theorem fenchelYoung_eq_tfae_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥) (x y : H) :
    List.TFAE
      [f x + TauCeti.fenchelConjugate (innerₗ H) f y = (⟪x, y⟫ : EReal),
       y ∈ TauCeti.subdifferential (innerₗ H) f x,
       x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) y] := by
  tfae_have 1 ↔ 2 := by
    simpa [innerₗ_apply_apply] using fenchelYoung_eq_iff_mem_subdifferential (innerₗ H)
      (f := f) (x := x) (y := y)
  tfae_have 2 ↔ 3 := mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hf hlsc hbot
  tfae_finish

/-- **Three-way Fenchel–Young equivalence for Mathlib convex functions**: if `f : H → ℝ` is
globally convex and lower semicontinuous on a real Hilbert space `H`, then
`f x + f*(y) = ⟪x, y⟫`, `y ∈ ∂f(x)`, and `x ∈ ∂f*(y)` are equivalent. -/
theorem fenchelYoung_coe_eq_tfae_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f) (x y : H) :
    List.TFAE
      [(f x : EReal) + TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y =
          (⟪x, y⟫ : EReal),
       y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x,
       x ∈ TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) y] :=
  fenchelYoung_eq_tfae_subdifferential (convex_epigraph_coe_iff.mpr hf)
    (lowerSemicontinuous_coe_of_lowerSemicontinuous hlsc) (fun z ↦ EReal.coe_ne_bot (f z)) x y

end FenchelYoungBridges

/-! ### Subdifferential and Gradient Monotonicity Bridges -/

section MonotonicityBridges

/-- **Rockafellar maximal monotonicity bridge**: for any proper (`TauCeti.IsProper`),
epigraph-convex, lower-semicontinuous functional `φ : H → EReal` on a real Hilbert space `H`,
its subdifferential `TauCeti.subdifferential (innerₗ H) φ` is maximally monotone in the sense of
`MonotoneOperator.IsMaximalMonotone`. -/
theorem subdifferential_isMaximalMonotone_bridge {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) φ) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    (VariationalAnalysis.isProperPotential_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩) hconv hlsc

/-- For any globally convex, lower-semicontinuous real function `f : H → ℝ` on a real Hilbert
space `H`, its subdifferential `TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal))` is
maximally monotone. -/
theorem subdifferential_coe_isMaximalMonotone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f) :
    MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal))) :=
  subdifferential_isMaximalMonotone_bridge (TauCeti.isProper_coe f)
    (convex_epigraph_coe_iff.mpr hf) (lowerSemicontinuous_coe_of_lowerSemicontinuous hlsc)

/-- Any single-valued selection `T : B → StrongDual ℝ B` of the strong-dual subdifferential of an
extended-real functional `φ : B → EReal` is a monotone operator in `MonotoneOperator.Basic`. -/
theorem isMonotone_of_mem_subdifferential_strongDual {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {φ : B → EReal} {T : B → StrongDual ℝ B}
    (hT : ∀ x : B, T x ∈ TauCeti.subdifferential TauCeti.strongDualPairing φ x) :
    MonotoneOperator.IsMonotone T := by
  rw [MonotoneOperator.isMonotone_iff]
  intro u v
  have hle := TauCeti.apply_le_apply_of_mem_subdifferential TauCeti.strongDualPairing (hT v) (hT u)
  simp only [TauCeti.strongDualPairing_apply] at hle
  rw [sub_apply]
  linarith

/-- If `f : B → ℝ` is globally convex on a real normed space `B` with Fréchet derivative
`f' : B → StrongDual ℝ B`, then `f'` is monotone in `MonotoneOperator.Basic`. -/
theorem isMonotone_fderiv_of_convexOn {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : B → ℝ} {f' : B → StrongDual ℝ B} (hf : ConvexOn ℝ Set.univ f)
    (hf' : ∀ x : B, HasFDerivAt f (f' x) x) :
    MonotoneOperator.IsMonotone f' := by
  rw [MonotoneOperator.isMonotone_iff]
  have hmono := (convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hf' x).hasFDerivWithinAt)).mp hf
  intro u v
  exact hmono u (mem_univ u) v (mem_univ v)

/-- If `f : B → ℝ` is strictly convex on a real normed space `B` with Fréchet derivative
`f' : B → StrongDual ℝ B`, then `f'` is strictly monotone in `MonotoneOperator.Basic`. -/
theorem isStrictlyMonotone_fderiv_of_strictConvexOn {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : B → ℝ} {f' : B → StrongDual ℝ B}
    (hf : StrictConvexOn ℝ Set.univ f) (hf' : ∀ x : B, HasFDerivAt f (f' x) x) :
    MonotoneOperator.IsStrictlyMonotone f' := by
  rw [MonotoneOperator.isStrictlyMonotone_iff]
  have hmono := (strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hf' x).hasFDerivWithinAt)).mp hf
  intro u v huv
  exact hmono u (mem_univ u) v (mem_univ v) huv

/-- If `f : B → ℝ` is `μ`-strongly convex (`0 < μ`) on a real normed space `B` with Fréchet
derivative `f' : B → StrongDual ℝ B`, then `f'` is coercive in `MonotoneOperator.Basic`. -/
theorem isCoercive_fderiv_of_strongConvexOn {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {μ : ℝ} {f : B → ℝ} {f' : B → StrongDual ℝ B} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) (hf' : ∀ x : B, HasFDerivAt f (f' x) x) :
    MonotoneOperator.IsCoercive f' := by
  rw [MonotoneOperator.isCoercive_iff]
  have hmono := (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hf' x).hasFDerivWithinAt)).mp hf
  have hbound : ∀ u : B, u ≠ 0 → μ * ‖u‖ - ‖f' 0‖ ≤ f' u u / ‖u‖ := by
    intro u hu
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have h1 := hmono u (mem_univ u) 0 (mem_univ 0)
    simp only [sub_zero, sub_apply] at h1
    have h2 : -(f' 0 u) ≤ ‖f' 0‖ * ‖u‖ :=
      (neg_le_abs _).trans (ContinuousLinearMap.le_opNorm (f' 0) u)
    rw [le_div_iff₀ hpos]
    nlinarith
  have hlin : Tendsto (fun u : B ↦ μ * ‖u‖ - ‖f' 0‖) (Bornology.cobounded B) atTop := by
    have hnorm : Tendsto (fun u : B ↦ ‖u‖) (Bornology.cobounded B) atTop :=
      tendsto_norm_cobounded_atTop
    have hmul : Tendsto (fun u : B ↦ μ * ‖u‖) (Bornology.cobounded B) atTop :=
      Tendsto.const_mul_atTop hμ hnorm
    simpa [sub_eq_add_neg] using hmul.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (Bornology.cobounded B) ?_ hlin
  filter_upwards [Filter.mem_map.mp (tendsto_norm_cobounded_atTop (E := B) (Ioi_mem_atTop 0))]
    with u hu
  exact hbound u (norm_pos_iff.mp hu)

end MonotonicityBridges

/-! ### Strong-Convexity and Lipschitz-Gradient Conjugate Duality -/

section StrongConvexConjugateDuality

private lemma hasFDerivAt_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) (y : H) :
    HasFDerivAt (fun z : H ↦ (c / 2) * ‖z‖ ^ 2) (innerSL ℝ (c • y)) y :=
  (TauCeti.hasLipschitzGrad_half_mul_norm_sq hc).hasFDerivAt y

private lemma fenchelConjugate_eq_quad_sub_moreauEnvelope {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hlsc : LowerSemicontinuous f) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y =
      (((1 / (2 * μ)) * ‖y‖ ^ 2 -
          TauCeti.moreauEnvelope (fun x ↦ ((f x - μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
            ⟨μ⁻¹, inv_nonneg.mpr hμ.le⟩ (μ⁻¹ • y) : ℝ) : EReal) := by
  let g : H → EReal := fun x ↦ ((f x - μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
  let τ : ℝ≥0 := ⟨μ⁻¹, inv_nonneg.mpr hμ.le⟩
  change TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y =
    (((1 / (2 * μ)) * ‖y‖ ^ 2 - TauCeti.moreauEnvelope g τ ((τ : ℝ) • y) : ℝ) : EReal)
  have hτ_pos : 0 < τ := inv_pos.mpr hμ
  have hτ_val : (τ : ℝ) = μ⁻¹ := rfl
  have hg_conv : ConvexOn ℝ Set.univ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) :=
    TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hg_epi : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} := convex_epigraph_coe_iff.mpr hg_conv
  have hg_lsc_real : LowerSemicontinuous (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) := by
    have hcont : Continuous (fun x : H ↦ -(μ / 2 * ‖x‖ ^ 2)) :=
      ((continuous_norm.pow 2).const_mul (μ / 2)).neg
    simpa [sub_eq_add_neg] using hlsc.add hcont.lowerSemicontinuous
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_coe_of_lowerSemicontinuous hg_lsc_real
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe _
  have hident : ∀ x : H,
      (f x - μ / 2 * ‖x‖ ^ 2) + ‖(τ : ℝ) • y - x‖ ^ 2 / (2 * (τ : ℝ)) =
        (1 / (2 * μ)) * ‖y‖ ^ 2 - (⟪x, y⟫ - f x) := by
    intro x
    rw [norm_sub_sq_real, norm_smul, hτ_val, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), mul_pow,
      real_inner_smul_left, real_inner_comm y x]
    have hμne : μ ≠ 0 := hμ.ne'
    field_simp
    ring
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
    have hle := TauCeti.moreauEnvelope_le_toReal_add_div hg_prop hg_epi hg_lsc hτ_pos
      ((τ : ℝ) • y) (EReal.coe_ne_top (f x - μ / 2 * ‖x‖ ^ 2))
    simp only [g, EReal.toReal_coe] at hle
    have hbound : ⟪x, y⟫ - f x ≤
        (1 / (2 * μ)) * ‖y‖ ^ 2 - TauCeti.moreauEnvelope g τ ((τ : ℝ) • y) := by
      linarith [hident x]
    simpa [innerₗ_apply_apply, EReal.coe_sub] using EReal.coe_le_coe_iff.mpr hbound
  · set p : H := TauCeti.proximalMap g τ ((τ : ℝ) • y)
    have hatt := TauCeti.moreauEnvelope_eq_toReal_add_div hg_prop hg_epi hg_lsc hτ_pos ((τ : ℝ) • y)
    simp only [g, EReal.toReal_coe] at hatt
    have heq : ⟪p, y⟫ - f p =
        (1 / (2 * μ)) * ‖y‖ ^ 2 - TauCeti.moreauEnvelope g τ ((τ : ℝ) • y) := by
      linarith [hident p, hatt]
    rw [← heq]
    simpa [innerₗ_apply_apply, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) p y

/-- **Strong convexity implies conjugate Lipschitz smoothness (Hilbert spaces)**: if `f : H → ℝ`
is `μ`-strongly convex (`0 < μ`) and lower semicontinuous on a real Hilbert space `H`, then its
Fenchel conjugate `f*` is everywhere finite (`f* y ≠ ⊤`) and its real representative
`y ↦ (f* y).toReal` has `(1 / μ)`-Lipschitz gradient everywhere on `H`. -/
theorem hasLipschitzGrad_conjugate_of_strongConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hlsc : LowerSemicontinuous f) :
    (∀ y : H, TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤) ∧
      TauCeti.HasLipschitzGrad (1 / μ)
        (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal)
        (gradient
          (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal)) := by
  let g : H → EReal := fun x ↦ ((f x - μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
  let τ : ℝ≥0 := ⟨μ⁻¹, inv_nonneg.mpr hμ.le⟩
  have hτ_pos : 0 < τ := inv_pos.mpr hμ
  have hτ_val : (τ : ℝ) = μ⁻¹ := rfl
  have hg_conv : ConvexOn ℝ Set.univ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) :=
    TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hg_epi : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} := convex_epigraph_coe_iff.mpr hg_conv
  have hg_lsc : LowerSemicontinuous g := by
    have hcont : Continuous (fun x : H ↦ -(μ / 2 * ‖x‖ ^ 2)) :=
      ((continuous_norm.pow 2).const_mul (μ / 2)).neg
    exact lowerSemicontinuous_coe_of_lowerSemicontinuous
      (by simpa [sub_eq_add_neg] using hlsc.add hcont.lowerSemicontinuous)
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe _
  let fStar : H → ℝ :=
    fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal
  have hfin : ∀ y : H, TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤ := by
    intro y
    rw [fenchelConjugate_eq_quad_sub_moreauEnvelope hμ hf hlsc y]
    exact EReal.coe_ne_top _
  have hfStar_eq : fStar = fun y : H ↦
      (1 / (2 * μ)) * ‖y‖ ^ 2 - TauCeti.moreauEnvelope g τ ((τ : ℝ) • y) := by
    ext y
    dsimp only [fStar, g, τ]
    rw [fenchelConjugate_eq_quad_sub_moreauEnvelope hμ hf hlsc y, EReal.toReal_coe]
    rfl
  let p : H → H := fun y ↦ TauCeti.proximalMap g τ ((τ : ℝ) • y)
  have hderiv : ∀ y : H, HasFDerivAt fStar (innerSL ℝ (p y)) y := by
    intro y
    rw [hfStar_eq]
    have hq : HasFDerivAt (fun z : H ↦ (1 / (2 * μ)) * ‖z‖ ^ 2) (innerSL ℝ (μ⁻¹ • y)) y := by
      have hq' := hasFDerivAt_half_mul_norm_sq (H := H) (inv_nonneg.mpr hμ.le) y
      have hfun : (fun z : H ↦ (μ⁻¹ / 2) * ‖z‖ ^ 2) = fun z : H ↦ (1 / (2 * μ)) * ‖z‖ ^ 2 := by
        ext z; ring
      rwa [hfun] at hq'
    have hsmul : HasFDerivAt (fun z : H ↦ (τ : ℝ) • z)
        ((τ : ℝ) • ContinuousLinearMap.id ℝ H) y :=
      (hasFDerivAt_id y).const_smul (τ : ℝ)
    have hmor : HasFDerivAt (TauCeti.moreauEnvelope g τ)
        (innerSL ℝ ((τ : ℝ)⁻¹ • ((τ : ℝ) • y - p y))) ((τ : ℝ) • y) :=
      (TauCeti.hasGradientAt_moreauEnvelope hg_prop hg_epi hg_lsc hτ_pos
        ((τ : ℝ) • y)).hasFDerivAt
    have hcomp : HasFDerivAt (fun z : H ↦ TauCeti.moreauEnvelope g τ ((τ : ℝ) • z))
        ((innerSL ℝ ((τ : ℝ)⁻¹ • ((τ : ℝ) • y - p y))).comp
          ((τ : ℝ) • ContinuousLinearMap.id ℝ H)) y :=
      hmor.comp y hsmul
    have hsub := hq.fun_sub hcomp
    have hclm : innerSL ℝ (μ⁻¹ • y) -
        (innerSL ℝ ((τ : ℝ)⁻¹ • ((τ : ℝ) • y - p y))).comp
          ((τ : ℝ) • ContinuousLinearMap.id ℝ H) = innerSL ℝ (p y) := by
      ext v
      have hμne : μ ≠ 0 := hμ.ne'
      simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left,
        real_inner_smul_right, inner_sub_left, hτ_val]
      field_simp
      ring
    rwa [hclm] at hsub
  have hgrad_eq : ∀ y : H, gradient fStar y = p y := fun y ↦ by
    have hgAt : HasGradientAt fStar (p y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hderiv y
    exact hgAt.gradient
  refine ⟨hfin, ?_⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun y ↦ by rw [hgrad_eq y]; exact hderiv y, fun y₁ y₂ ↦ ?_⟩
  rw [hgrad_eq y₁, hgrad_eq y₂]
  have hlip := (TauCeti.lipschitzWith_proximalMap hg_prop hg_epi hg_lsc hτ_pos).dist_le_mul
    ((τ : ℝ) • y₁) ((τ : ℝ) • y₂)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul] at hlip
  dsimp only [p]
  simpa [one_div, hτ_val, abs_of_pos hμ] using hlip

/-- **Lipschitz smoothness implies conjugate strong convexity**: if `f : H → ℝ` is globally convex
and has `L`-Lipschitz gradient (`0 < L`), then the real representative of its Fenchel conjugate
`f*` is `(1 / L)`-strongly convex on its effective domain `{y | f* y ≠ ⊤}`. -/
theorem strongConvexOn_conjugate_of_hasLipschitzGrad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g) :
    StrongConvexOn {y : H | TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤}
      (1 / L)
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal) :=
  TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hL hf hLip

/-- **Full strong-convexity / Lipschitz-gradient conjugate duality on Hilbert spaces**: for a
globally convex, lower-semicontinuous function `f : H → ℝ` on a real Hilbert space `H` and
`0 < μ`, `f` is `μ`-strongly convex on `Set.univ` if and only if its Fenchel conjugate `f*` is
everywhere finite and has `(1 / μ)`-Lipschitz gradient everywhere on `H`. -/
theorem strongConvexOn_iff_conjugate_lipschitzGrad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : ConvexOn ℝ Set.univ f)
    (hlsc : LowerSemicontinuous f) :
    StrongConvexOn Set.univ μ f ↔
      (∀ y : H, TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤) ∧
      TauCeti.HasLipschitzGrad (1 / μ)
        (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal)
        (gradient
          (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal)) := by
  constructor
  · intro hstrong
    exact hasLipschitzGrad_conjugate_of_strongConvexOn hμ hstrong hlsc
  · rintro ⟨hfin, hLip⟩
    let fStar : H → ℝ :=
      fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal
    have hfStar_coe : (fun y ↦ (fStar y : EReal)) =
        TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) := by
      ext y
      exact TauCeti.coe_toReal_fenchelConjugate_coe (hfin y)
    have hfStar_conv : ConvexOn ℝ Set.univ fStar := by
      have hdom : {y : H | TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤} =
          Set.univ := Set.eq_univ_iff_forall.mpr hfin
      simpa [hdom, fStar] using TauCeti.convexOn_toReal_fenchelConjugate_coe f
    have hdual := TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad
      (one_div_pos.mpr hμ) hfStar_conv hLip
    have hbiconj : TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (fStar y : EReal)) =
        fun x ↦ (f x : EReal) := by
      rw [hfStar_coe]
      exact fenchelBiconjugate_coe_eq_of_convexOn_lowerSemicontinuous hf hlsc
    have hdom2 : {x : H | TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (fStar y : EReal)) x ≠ ⊤} =
        Set.univ := by
      rw [hbiconj]
      exact Set.eq_univ_iff_forall.mpr fun x ↦ EReal.coe_ne_top (f x)
    have hfun2 : (fun x ↦ (TauCeti.fenchelConjugate (innerₗ H)
        (fun y ↦ (fStar y : EReal)) x).toReal) = f := by
      ext x
      rw [hbiconj]
      exact EReal.toReal_coe (f x)
    have hdiv : 1 / (1 / μ) = μ := one_div_one_div μ
    simpa [hdom2, hfun2, hdiv] using hdual

end StrongConvexConjugateDuality

/-! ### Baillon–Haddad Cocoercivity Bridge -/

section BaillonHaddadBridge

/-- **Baillon–Haddad cocoercivity bridge**: the gradient `g` of a globally convex function
`f : H → ℝ` with `L`-Lipschitz gradient (`0 < L`) is `(1 / L)`-cocoercive in the sense of
`IsCocoercive`. -/
theorem baillonHaddad_cocoercive_bridge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g) :
    IsCocoercive (1 / L) g := by
  rw [isCocoercive_iff]
  intro x y
  have hbh := hLip.norm_grad_sub_sq_le_mul_inner hf y x
  rw [one_div_mul_eq_div, div_le_iff₀ hL]
  linarith

/-- **Baillon–Haddad equivalence**: for a Fréchet-differentiable function `f : H → ℝ` with gradient
field `g : H → H` and `0 < L`, global convexity together with `L`-Lipschitz gradient is equivalent
to `(1 / L)`-cocoercivity of `g`. -/
theorem baillonHaddad_iff_isCocoercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    (ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f g) ↔ IsCocoercive (1 / L) g := by
  constructor
  · rintro ⟨hf, hLip⟩
    exact baillonHaddad_cocoercive_bridge hL hf hLip
  · intro hcoc
    rw [isCocoercive_iff] at hcoc
    have hconv : ConvexOn ℝ Set.univ f := by
      rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
        (fun x _ ↦ (hd x).hasFDerivWithinAt)]
      intro x _ y _
      have h1 := hcoc x y
      have hnn : 0 ≤ (1 / L) * ‖g x - g y‖ ^ 2 := by positivity
      simpa [sub_apply, innerSL_apply_apply, inner_sub_left] using hnn.trans h1
    have hLip : TauCeti.HasLipschitzGrad L f g := by
      rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨hL.le, hd, fun x y ↦ ?_⟩
      by_cases hzero : ‖g x - g y‖ = 0
      · rw [hzero]; positivity
      have hpos : 0 < ‖g x - g y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hcs : ⟪g x - g y, x - y⟫ ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
      have h1 : (1 / L) * ‖g x - g y‖ ^ 2 ≤ ‖g x - g y‖ * ‖x - y‖ := (hcoc x y).trans hcs
      have h2 : ‖g x - g y‖ ^ 2 ≤ L * (‖g x - g y‖ * ‖x - y‖) := by
        rwa [one_div_mul_eq_div, div_le_iff₀ hL, mul_comm] at h1
      nlinarith
    exact ⟨hconv, hLip⟩

/-- Every `L`-Lipschitz gradient field (`0 < L`) of a globally convex function `f : H → ℝ` defines
a maximally monotone single-valued operator `MonotoneOperator.ofFun g`. -/
theorem isMaximalMonotone_ofFun_grad_of_hasLipschitzGrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun g) :=
  MonotoneOperator.isMaximalMonotone_ofFun_of_isCocoercive
    (baillonHaddad_cocoercive_bridge hL hf hLip) (one_div_pos.mpr hL)

end BaillonHaddadBridge

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: for any real Hilbert space `H` and `0 < μ`, the quadratic potential
`f(x) = (μ / 2) * ‖x‖ ^ 2` satisfies all hypotheses and conclusions of the conjugate duality,
Baillon–Haddad cocoercivity, and maximal-monotonicity bridges simultaneously. -/
theorem strongConvexOn_half_mul_norm_sq_conjugate_witness {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ : ℝ} (hμ : 0 < μ) :
    let f : H → ℝ := fun x ↦ (μ / 2) * ‖x‖ ^ 2
    StrongConvexOn Set.univ μ f ∧
      TauCeti.HasLipschitzGrad μ f (fun x ↦ μ • x) ∧
      IsCocoercive (1 / μ) (fun x : H ↦ μ • x) ∧
      MonotoneOperator.IsMaximalMonotone
        (TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal))) ∧
      TauCeti.HasLipschitzGrad (1 / μ)
        (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal)
        (gradient
          (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal)) := by
  intro f
  have hstrong : StrongConvexOn Set.univ μ f := TauCeti.strongConvexOn_half_mul_norm_sq μ
  have hconv : ConvexOn ℝ Set.univ f := TauCeti.convexOn_half_mul_norm_sq hμ.le
  have hLip : TauCeti.HasLipschitzGrad μ f (fun x ↦ μ • x) :=
    TauCeti.hasLipschitzGrad_half_mul_norm_sq hμ.le
  have hlsc : LowerSemicontinuous f := hLip.continuous.lowerSemicontinuous
  refine ⟨hstrong, hLip, baillonHaddad_cocoercive_bridge hμ hconv hLip,
    subdifferential_coe_isMaximalMonotone hconv hlsc,
    (hasLipschitzGrad_conjugate_of_strongConvexOn hμ hstrong hlsc).2⟩

/-- **Sharpness witness**: on any nontrivial real inner product space `H`, the negated identity
`-id` (gradient of the concave quadratic `-‖x‖ ^ 2 / 2`) fails `IsCocoercive β` for every
`0 < β`, demonstrating that convexity cannot be omitted in the Baillon–Haddad bridge. -/
theorem not_isCocoercive_neg_id_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {β : ℝ} (hβ : 0 < β) :
    ¬ IsCocoercive β (fun x : H ↦ -x) := by
  intro hcoc
  rw [isCocoercive_iff] at hcoc
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h := hcoc x 0
  simp only [neg_zero, sub_zero, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq] at h
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  nlinarith

end Witnesses

end ConvexDualityInterop
