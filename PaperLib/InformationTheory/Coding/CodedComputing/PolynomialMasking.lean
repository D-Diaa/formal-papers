/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Information-Theoretic Polynomial Masking and Beaver Triple Privacy

This module formalizes measure-theoretic one-time pad masking, Beaver triple opening privacy,
Shamir polynomial masking, degree-shifted polynomial masking, deterministic post-processing, and
coordinate-projection / coalition privacy over finite modules and fields.

## Main declarations

- **Bijective fiber**: `PaperLib.ProbabilityTheory.map_prod_bijective_fiber`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_bijective_fiber`,
  `PaperLib.ProbabilityTheory.indepFun_bijective_fiber`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_bijective_fiber_of_finite`,
  `PaperLib.ProbabilityTheory.indepFun_bijective_fiber_of_finite`
- **One-time pad & Beaver**: `PaperLib.ProbabilityTheory.hasLaw_uniformOn_add_equiv`,
  `PaperLib.ProbabilityTheory.indepFun_add_equiv`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_sub`,
  `PaperLib.ProbabilityTheory.indepFun_sub`,
  `PaperLib.ProbabilityTheory.uniformOn_univ_prod_uniformOn_univ`,
  `PaperLib.ProbabilityTheory.indepFun_prod_right_of_indepFun`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_beaverOpen`,
  `PaperLib.ProbabilityTheory.indepFun_beaverOpen`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_beaverOpen_prod`,
  `PaperLib.ProbabilityTheory.indepFun_beaverOpen_prod`
- **Polynomial masking**: `PaperLib.ProbabilityTheory.polyMaskEval`,
  `PaperLib.ProbabilityTheory.polyMaskEval_def`,
  `PaperLib.ProbabilityTheory.polyMaskEval_apply`,
  `PaperLib.ProbabilityTheory.bijective_polyMaskEval`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_polyMaskEval`,
  `PaperLib.ProbabilityTheory.indepFun_polyMaskEval`,
  `PaperLib.ProbabilityTheory.shiftedPolyMaskEval`,
  `PaperLib.ProbabilityTheory.shiftedPolyMaskEval_def`,
  `PaperLib.ProbabilityTheory.shiftedPolyMaskEval_apply`,
  `PaperLib.ProbabilityTheory.bijective_shiftedPolyMaskEval`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_shiftedPolyMaskEval`,
  `PaperLib.ProbabilityTheory.indepFun_shiftedPolyMaskEval`
- **Coalitions**: `PaperLib.ProbabilityTheory.IndepFun.comp_right`,
  `PaperLib.ProbabilityTheory.map_restrict_uniformOn_univ`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_restrict`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_polyMaskEval_restrict`,
  `PaperLib.ProbabilityTheory.indepFun_polyMaskEval_restrict`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_shiftedPolyMaskEval_restrict`,
  `PaperLib.ProbabilityTheory.indepFun_shiftedPolyMaskEval_restrict`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_shiftedPolyMaskEval_of_le`,
  `PaperLib.ProbabilityTheory.indepFun_shiftedPolyMaskEval_of_le`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformOn_shiftedPolyMaskEval_finset`,
  `PaperLib.ProbabilityTheory.indepFun_shiftedPolyMaskEval_finset`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1. Bijective Fiber Masking -/

section BijectiveFiber

variable {Ω S R V : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace R] [MeasurableSingletonClass R] [Finite R]
  [MeasurableSpace V] [MeasurableSingletonClass V] [Finite V]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `mask` is uniform on `R` and independent of `secret`, and `enc : S → R → V` is measurable
and fiberwise bijective, `(secret, enc secret mask)` has law
`(Measure.map secret μ).prod (uniformOn .univ)`. -/
theorem map_prod_bijective_fiber {secret : Ω → S} (h_secret : Measurable secret)
    {mask : Ω → R} (h_mask : Measurable mask) (h_law : HasLaw mask (uniformOn (.univ : Set R)) μ)
    (h_indep : IndepFun secret mask μ) (enc : S → R → V) (h_bij : ∀ s, Function.Bijective (enc s))
    (h_enc : Measurable (Function.uncurry enc)) :
    Measure.map (fun ω ↦ (secret ω, enc (secret ω) (mask ω))) μ =
      (Measure.map secret μ).prod (uniformOn (.univ : Set V)) := by
  let φ : S × R → S × V := fun p ↦ (p.1, enc p.1 p.2)
  have hφ : Measurable φ := measurable_fst.prodMk h_enc
  rw [show (fun ω ↦ (secret ω, enc (secret ω) (mask ω))) =
      φ ∘ (fun ω ↦ (secret ω, mask ω)) from rfl, ← Measure.map_map hφ (h_secret.prodMk h_mask),
    h_indep.map_prod_eq_prod_map_map h_secret.aemeasurable h_mask.aemeasurable, h_law.map_eq]
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hR_ne : Nonempty R := ⟨mask ω₀⟩; have hV_ne : Nonempty V := ⟨enc (secret ω₀) (mask ω₀)⟩
  have hP : IsProbabilityMeasure (Measure.map secret μ) :=
    (Measure.isProbabilityMeasure_map_iff h_secret.aemeasurable).2 inferInstance
  have hR : IsProbabilityMeasure (uniformOn (.univ : Set R)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hV : IsProbabilityMeasure (uniformOn (.univ : Set V)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hφ (hA.prod hB), Measure.prod_apply (hφ (hA.prod hB))]
  have h_ind : (fun s ↦ (uniformOn (.univ : Set R)) (Prod.mk s ⁻¹' (φ ⁻¹' (A ×ˢ B)))) =
      A.indicator (fun _ ↦ (uniformOn (.univ : Set V)) B) := by
    ext s
    by_cases hs : s ∈ A
    · have hpre : Prod.mk s ⁻¹' (φ ⁻¹' (A ×ˢ B)) = (enc s) ⁻¹' B := by ext r; simp [φ, hs]
      rw [hpre, Set.indicator_of_mem hs,
        ← Equiv.map_uniformOn_univ (Equiv.ofBijective (enc s) (h_bij s)),
        Measure.map_apply Measurable.of_discrete hB]; rfl
    · have hpre : Prod.mk s ⁻¹' (φ ⁻¹' (A ×ˢ B)) = ∅ := by ext r; simp [φ, hs]
      rw [hpre, measure_empty]; simp [Set.indicator, hs]
  rw [h_ind, lintegral_indicator_const hA, mul_comm]

/-- Under the hypotheses of `map_prod_bijective_fiber`, `fun ω ↦ enc (secret ω) (mask ω)` has law
`uniformOn (.univ : Set V)`. -/
theorem hasLaw_uniformOn_bijective_fiber {secret : Ω → S} (h_secret : Measurable secret)
    {mask : Ω → R} (h_mask : Measurable mask) (h_law : HasLaw mask (uniformOn (.univ : Set R)) μ)
    (h_indep : IndepFun secret mask μ) (enc : S → R → V) (h_bij : ∀ s, Function.Bijective (enc s))
    (h_enc : Measurable (Function.uncurry enc)) :
    HasLaw (fun ω ↦ enc (secret ω) (mask ω)) (uniformOn (.univ : Set V)) μ := by
  have hZ : Measurable (fun ω ↦ enc (secret ω) (mask ω)) := h_enc.comp (h_secret.prodMk h_mask)
  have hP : IsProbabilityMeasure (Measure.map secret μ) :=
    (Measure.isProbabilityMeasure_map_iff h_secret.aemeasurable).2 inferInstance
  refine ⟨hZ.aemeasurable, ?_⟩
  rw [show (fun ω ↦ enc (secret ω) (mask ω)) =
      Prod.snd ∘ (fun ω ↦ (secret ω, enc (secret ω) (mask ω))) from rfl,
    ← Measure.map_map measurable_snd (h_secret.prodMk hZ),
    map_prod_bijective_fiber h_secret h_mask h_law h_indep enc h_bij h_enc,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Under the hypotheses of `map_prod_bijective_fiber`, `secret` and
`fun ω ↦ enc (secret ω) (mask ω)` are statistically independent (`IndepFun`). -/
theorem indepFun_bijective_fiber {secret : Ω → S} (h_secret : Measurable secret)
    {mask : Ω → R} (h_mask : Measurable mask) (h_law : HasLaw mask (uniformOn (.univ : Set R)) μ)
    (h_indep : IndepFun secret mask μ) (enc : S → R → V) (h_bij : ∀ s, Function.Bijective (enc s))
    (h_enc : Measurable (Function.uncurry enc)) :
    IndepFun secret (fun ω ↦ enc (secret ω) (mask ω)) μ :=
  (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map h_secret.aemeasurable)
    (hasLaw_uniformOn_bijective_fiber h_secret h_mask h_law h_indep enc h_bij h_enc)).2
    ⟨(h_secret.prodMk (h_enc.comp (h_secret.prodMk h_mask))).aemeasurable,
      map_prod_bijective_fiber h_secret h_mask h_law h_indep enc h_bij h_enc⟩

/-- Finite-domain specialization of `hasLaw_uniformOn_bijective_fiber`. -/
theorem hasLaw_uniformOn_bijective_fiber_of_finite [MeasurableSingletonClass S] [Finite S]
    {secret : Ω → S} (h_secret : Measurable secret) {mask : Ω → R} (h_mask : Measurable mask)
    (h_law : HasLaw mask (uniformOn (.univ : Set R)) μ) (h_indep : IndepFun secret mask μ)
    (enc : S → R → V) (h_bij : ∀ s, Function.Bijective (enc s)) :
    HasLaw (fun ω ↦ enc (secret ω) (mask ω)) (uniformOn (.univ : Set V)) μ :=
  hasLaw_uniformOn_bijective_fiber h_secret h_mask h_law h_indep enc h_bij .of_discrete

/-- Finite-domain specialization of `indepFun_bijective_fiber`. -/
theorem indepFun_bijective_fiber_of_finite [MeasurableSingletonClass S] [Finite S]
    {secret : Ω → S} (h_secret : Measurable secret) {mask : Ω → R} (h_mask : Measurable mask)
    (h_law : HasLaw mask (uniformOn (.univ : Set R)) μ) (h_indep : IndepFun secret mask μ)
    (enc : S → R → V) (h_bij : ∀ s, Function.Bijective (enc s)) :
    IndepFun secret (fun ω ↦ enc (secret ω) (mask ω)) μ :=
  indepFun_bijective_fiber h_secret h_mask h_law h_indep enc h_bij .of_discrete

end BijectiveFiber

/-! ### 2. Additive & Affine-Equiv One-Time Pads and Beaver Triple Privacy -/

section AdditiveAndBeaver

section AddEquiv

variable {Ω S R V : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace R] [MeasurableSingletonClass R] [Finite R] [AddCommGroup V] [Finite V]
  [MeasurableSpace V] [MeasurableSingletonClass V] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Affine-equiv one-time pad: `fun ω ↦ base (secret ω) + L (mask ω)` has law `uniformOn .univ`. -/
theorem hasLaw_uniformOn_add_equiv {secret : Ω → S} (h_secret : Measurable secret)
    {mask : Ω → R} (h_mask : Measurable mask) (h_law : HasLaw mask (uniformOn (.univ : Set R)) μ)
    (h_indep : IndepFun secret mask μ) (base : S → V) (h_base : Measurable base) (L : R ≃ V) :
    HasLaw (fun ω ↦ base (secret ω) + L (mask ω)) (uniformOn (.univ : Set V)) μ :=
  hasLaw_uniformOn_bijective_fiber h_secret h_mask h_law h_indep
    (fun s r ↦ base s + L r) (fun s ↦ (Equiv.addLeft (base s)).bijective.comp L.bijective)
    ((h_base.comp measurable_fst).add (Measurable.of_discrete.comp measurable_snd))

/-- Affine-equiv one-time pad independence: `secret` and `fun ω ↦ base (secret ω) + L (mask ω)`
are independent. -/
theorem indepFun_add_equiv {secret : Ω → S} (h_secret : Measurable secret)
    {mask : Ω → R} (h_mask : Measurable mask) (h_law : HasLaw mask (uniformOn (.univ : Set R)) μ)
    (h_indep : IndepFun secret mask μ) (base : S → V) (h_base : Measurable base) (L : R ≃ V) :
    IndepFun secret (fun ω ↦ base (secret ω) + L (mask ω)) μ :=
  indepFun_bijective_fiber h_secret h_mask h_law h_indep
    (fun s r ↦ base s + L r) (fun s ↦ (Equiv.addLeft (base s)).bijective.comp L.bijective)
    ((h_base.comp measurable_fst).add (Measurable.of_discrete.comp measurable_snd))

end AddEquiv

section SubPad

variable {Ω V : Type*} [MeasurableSpace Ω] [AddCommGroup V] [Finite V]
  [MeasurableSpace V] [MeasurableSingletonClass V] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Additive subtraction one-time pad: `fun ω ↦ secret ω - mask ω` has law `uniformOn .univ`. -/
theorem hasLaw_uniformOn_sub {secret mask : Ω → V} (h_secret : Measurable secret)
    (h_mask : Measurable mask) (h_law : HasLaw mask (uniformOn (.univ : Set V)) μ)
    (h_indep : IndepFun secret mask μ) :
    HasLaw (fun ω ↦ secret ω - mask ω) (uniformOn (.univ : Set V)) μ := by
  convert hasLaw_uniformOn_add_equiv h_secret h_mask h_law h_indep id measurable_id (Equiv.neg V)
    using 2; exact sub_eq_add_neg _ _

/-- Additive subtraction one-time pad independence: `secret` and `fun ω ↦ secret ω - mask ω`
are independent. -/
theorem indepFun_sub {secret mask : Ω → V} (h_secret : Measurable secret)
    (h_mask : Measurable mask) (h_law : HasLaw mask (uniformOn (.univ : Set V)) μ)
    (h_indep : IndepFun secret mask μ) :
    IndepFun secret (fun ω ↦ secret ω - mask ω) μ := by
  convert indepFun_add_equiv h_secret h_mask h_law h_indep id measurable_id (Equiv.neg V)
    using 2; exact sub_eq_add_neg _ _

end SubPad

private lemma isFiniteMeasure_uniformOn_univ (V : Type*) [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] : IsFiniteMeasure (uniformOn (.univ : Set V)) :=
  ⟨by by_cases hV : Nonempty V
      · rw [uniformOn_self Set.finite_univ Set.univ_nonempty]; exact ENNReal.one_lt_top
      · rw [not_nonempty_iff] at hV; simp⟩

/-- Product of uniform laws on finite spaces `V₁` and `V₂` equals the uniform law on `V₁ × V₂`. -/
theorem uniformOn_univ_prod_uniformOn_univ {V₁ V₂ : Type*} [Finite V₁] [MeasurableSpace V₁]
    [MeasurableSingletonClass V₁] [Finite V₂] [MeasurableSpace V₂] [MeasurableSingletonClass V₂] :
    (uniformOn (.univ : Set V₁)).prod (uniformOn (.univ : Set V₂)) =
      uniformOn (.univ : Set (V₁ × V₂)) := by
  have h1 := isFiniteMeasure_uniformOn_univ V₁; have h2 := isFiniteMeasure_uniformOn_univ V₂
  cases nonempty_fintype V₁; cases nonempty_fintype V₂
  refine Measure.ext_of_singleton fun ⟨v₁, v₂⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformOn_univ, uniformOn_univ,
    uniformOn_univ]
  simp [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]

/-- Chain rule for independence: if `f` is independent of `g` and `(f, g)` is independent of `h`,
then `f` is independent of `(g, h)`. -/
theorem indepFun_prod_right_of_indepFun {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → X} {g : Ω → Y} {h : Ω → Z}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfg : IndepFun f g μ) (hfgh : IndepFun (fun ω ↦ (f ω, g ω)) h μ) :
    IndepFun f (fun ω ↦ (g ω, h ω)) μ := by
  have hgh : IndepFun g h μ := (hfgh.symm.comp measurable_id measurable_snd).symm
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable (hg.prodMk hh).aemeasurable,
    show (fun ω ↦ (f ω, (g ω, h ω))) =
      MeasurableEquiv.prodAssoc ∘ (fun ω ↦ ((f ω, g ω), h ω)) from rfl,
    ← Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hf.prodMk hg).prodMk hh),
    hfgh.map_prod_eq_prod_map_map (hf.prodMk hg).aemeasurable hh.aemeasurable,
    hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.prodAssoc_prod, ← hgh.map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable]

section Beaver

variable {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
  [AddCommGroup V₁] [Finite V₁] [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
  [AddCommGroup V₂] [Finite V₂] [MeasurableSpace V₂] [MeasurableSingletonClass V₂]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Beaver triple opening uniformity (joint mask form). -/
theorem hasLaw_uniformOn_beaverOpen_prod {A R₁ : Ω → V₁} {B R₂ : Ω → V₂}
    (hA : Measurable A) (hB : Measurable B) (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hR_law : HasLaw (fun ω ↦ (R₁ ω, R₂ ω)) (uniformOn (.univ : Set (V₁ × V₂))) μ)
    (h_indep : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (R₁ ω, R₂ ω)) μ) :
    HasLaw (fun ω ↦ (A ω - R₁ ω, B ω - R₂ ω)) (uniformOn (.univ : Set (V₁ × V₂))) μ :=
  hasLaw_uniformOn_sub (hA.prodMk hB) (hR₁.prodMk hR₂) hR_law h_indep

/-- Beaver triple opening privacy (joint mask form). -/
theorem indepFun_beaverOpen_prod {A R₁ : Ω → V₁} {B R₂ : Ω → V₂}
    (hA : Measurable A) (hB : Measurable B) (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hR_law : HasLaw (fun ω ↦ (R₁ ω, R₂ ω)) (uniformOn (.univ : Set (V₁ × V₂))) μ)
    (h_indep : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (R₁ ω, R₂ ω)) μ) :
    IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (A ω - R₁ ω, B ω - R₂ ω)) μ :=
  indepFun_sub (hA.prodMk hB) (hR₁.prodMk hR₂) hR_law h_indep

/-- Beaver triple opening uniformity: `(A - R₁, B - R₂)` has uniform law on `V₁ × V₂`. -/
theorem hasLaw_uniformOn_beaverOpen {A R₁ : Ω → V₁} {B R₂ : Ω → V₂}
    (hA : Measurable A) (hB : Measurable B) (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hR₁_law : HasLaw R₁ (uniformOn (.univ : Set V₁)) μ)
    (hR₂_law : HasLaw R₂ (uniformOn (.univ : Set V₂)) μ) (hR_indep : IndepFun R₁ R₂ μ)
    (h_indep : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (R₁ ω, R₂ ω)) μ) :
    HasLaw (fun ω ↦ (A ω - R₁ ω, B ω - R₂ ω)) (uniformOn (.univ : Set (V₁ × V₂))) μ :=
  hasLaw_uniformOn_beaverOpen_prod hA hB hR₁ hR₂
    (uniformOn_univ_prod_uniformOn_univ (V₁ := V₁) (V₂ := V₂) ▸
      hR_indep.hasLaw_prod hR₁_law hR₂_law) h_indep

/-- Beaver triple opening privacy: `(A - R₁, B - R₂)` is independent of `(A, B)`. -/
theorem indepFun_beaverOpen {A R₁ : Ω → V₁} {B R₂ : Ω → V₂}
    (hA : Measurable A) (hB : Measurable B) (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hR₁_law : HasLaw R₁ (uniformOn (.univ : Set V₁)) μ)
    (hR₂_law : HasLaw R₂ (uniformOn (.univ : Set V₂)) μ) (hR_indep : IndepFun R₁ R₂ μ)
    (h_indep : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (R₁ ω, R₂ ω)) μ) :
    IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (A ω - R₁ ω, B ω - R₂ ω)) μ :=
  indepFun_beaverOpen_prod hA hB hR₁ hR₂
    (uniformOn_univ_prod_uniformOn_univ (V₁ := V₁) (V₂ := V₂) ▸
      hR_indep.hasLaw_prod hR₁_law hR₂_law) h_indep

end Beaver

end AdditiveAndBeaver

/-! ### 3. Shamir / Polynomial Masking and Shifted Polynomial Masking -/

section PolynomialMasking

section PolyDefs

variable {F M : Type*} [Semiring F] [AddCommMonoid M] [Module F M]

private def matSMulVec {m n : Type*} [Fintype n] (A : Matrix m n F) (x : n → M) (i : m) : M :=
  ∑ j : n, A i j • x j

private lemma one_matSMulVec {n : Type*} [Fintype n] [DecidableEq n] (x : n → M) :
    matSMulVec (1 : Matrix n n F) x = x := by
  ext i; simp [matSMulVec, Matrix.one_apply]

private lemma mul_matSMulVec {l m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m F) (B : Matrix m n F) (x : n → M) :
    matSMulVec (A * B) x = matSMulVec A (matSMulVec B x) := by
  ext i; simp only [matSMulVec, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- Shamir / polynomial mask evaluation at points `β : Fin d → F` with module coefficients
`coeffs : Fin d → M`. -/
@[expose]
def polyMaskEval {d : ℕ} (β : Fin d → F) (coeffs : Fin d → M) (i : Fin d) : M :=
  ∑ ℓ : Fin d, (β i ^ (ℓ : ℕ)) • coeffs ℓ

/-- Definitional equation for `polyMaskEval`. -/
theorem polyMaskEval_def {d : ℕ} (β : Fin d → F) (coeffs : Fin d → M) :
    polyMaskEval β coeffs = fun i ↦ ∑ ℓ : Fin d, (β i ^ (ℓ : ℕ)) • coeffs ℓ := rfl

/-- Pointwise evaluation of `polyMaskEval`. -/
@[simp, grind =]
theorem polyMaskEval_apply {d : ℕ} (β : Fin d → F) (coeffs : Fin d → M) (i : Fin d) :
    polyMaskEval β coeffs i = ∑ ℓ : Fin d, (β i ^ (ℓ : ℕ)) • coeffs ℓ := rfl

/-- Degree-shifted polynomial mask evaluation `base i + ∑ ℓ, (β i ^ (shift + ℓ)) • R ℓ`. -/
@[expose]
def shiftedPolyMaskEval {d : ℕ} (shift : ℕ) (β : Fin d → F) (base R : Fin d → M) (i : Fin d) : M :=
  base i + ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ℓ

/-- Definitional equation for `shiftedPolyMaskEval`. -/
theorem shiftedPolyMaskEval_def {d : ℕ} (shift : ℕ) (β : Fin d → F) (base R : Fin d → M) :
    shiftedPolyMaskEval shift β base R =
      fun i ↦ base i + ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ℓ := rfl

/-- Pointwise evaluation of `shiftedPolyMaskEval`. -/
@[simp, grind =]
theorem shiftedPolyMaskEval_apply {d : ℕ} (shift : ℕ) (β : Fin d → F) (base R : Fin d → M)
    (i : Fin d) : shiftedPolyMaskEval shift β base R i =
      base i + ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ℓ := rfl

private def polyMaskTail {d : ℕ} (shift : ℕ) (β : Fin d → F) (R : Fin d → M) (i : Fin d) : M :=
  ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ℓ

end PolyDefs

/-- Vandermonde bijectivity of `polyMaskEval β` at `d` distinct points `β : Fin d → F`. -/
theorem bijective_polyMaskEval {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {d : ℕ} {β : Fin d → F} (hβ : Function.Injective β) :
    Function.Bijective (polyMaskEval (M := M) β) := by
  let V : Matrix (Fin d) (Fin d) F := Matrix.vandermonde β
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hβ)
  change Function.Bijective (matSMulVec V)
  refine Equiv.bijective ⟨matSMulVec V, matSMulVec V⁻¹, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [← mul_matSMulVec, Matrix.nonsing_inv_mul V hV, one_matSMulVec]
  · rw [← mul_matSMulVec, Matrix.mul_nonsing_inv V hV, one_matSMulVec]

/-- Uniformity of `polyMaskEval β (R ω)` for any `d` distinct points `β : Fin d → F`. -/
theorem hasLaw_uniformOn_polyMaskEval {Ω F M : Type*} [MeasurableSpace Ω] [Field F]
    [AddCommGroup M] [Module F M] [Finite M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {μ : Measure Ω} {d : ℕ} {β : Fin d → F} (hβ : Function.Injective β)
    {R : Ω → Fin d → M} (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) :
    HasLaw (fun ω i ↦ polyMaskEval β (R ω) i) (uniformOn (.univ : Set (Fin d → M))) μ :=
  HasLaw.comp ⟨Measurable.of_discrete.aemeasurable,
    (Equiv.ofBijective (polyMaskEval β) (bijective_polyMaskEval hβ)).map_uniformOn_univ⟩ hR_law

/-- Independence of `polyMaskEval β (R ω)` from `other`. -/
theorem indepFun_polyMaskEval {Ω Y F M : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Semiring F] [AddCommMonoid M] [Module F M] [Finite M] [MeasurableSpace M]
    [MeasurableSingletonClass M] {μ : Measure Ω} {d : ℕ} (β : Fin d → F) {other : Ω → Y}
    {R : Ω → Fin d → M} (h_indep : IndepFun other R μ) :
    IndepFun other (fun ω i ↦ polyMaskEval β (R ω) i) μ :=
  h_indep.comp measurable_id (Measurable.of_discrete (f := polyMaskEval β))

private noncomputable def shiftedTailEquiv {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {d : ℕ} (shift : ℕ) {β : Fin d → F} (hβ : Function.Injective β) (hβ₀ : ∀ i, β i ≠ 0) :
    (Fin d → M) ≃ (Fin d → M) :=
  Equiv.ofBijective (polyMaskTail (M := M) shift β) (by
    rw [show polyMaskTail (M := M) shift β = (fun y i ↦ (β i ^ shift) • y i) ∘ polyMaskEval β
      from funext fun R ↦ funext fun i ↦ by
        simp only [Function.comp_apply, polyMaskTail, polyMaskEval_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [pow_add, mul_smul]]
    refine Function.Bijective.comp (Equiv.bijective
      ⟨fun y i ↦ (β i ^ shift) • y i, fun y i ↦ (β i ^ shift)⁻¹ • y i,
        fun y ↦ funext fun i ↦ inv_smul_smul₀ (pow_ne_zero shift (hβ₀ i)) (y i),
        fun z ↦ funext fun i ↦ smul_inv_smul₀ (pow_ne_zero shift (hβ₀ i)) (z i)⟩)
      (bijective_polyMaskEval hβ))

/-- Bijectivity of `shiftedPolyMaskEval shift β base` at `d` distinct nonzero points `β`. -/
theorem bijective_shiftedPolyMaskEval {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {d : ℕ} (shift : ℕ) {β : Fin d → F} (hβ : Function.Injective β)
    (hβ₀ : ∀ i, β i ≠ 0) (base : Fin d → M) :
    Function.Bijective (shiftedPolyMaskEval shift β base) :=
  (Equiv.addLeft base).bijective.comp (shiftedTailEquiv shift hβ hβ₀).bijective

end PolynomialMasking

/-! ### 4. Deterministic Post-Processing, Coordinate Projections, and Coalition Privacy -/

section PostProcessingAndCoalitions

/-- Deterministic post-processing preserves independence from `X`. -/
theorem IndepFun.comp_right {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (h : IndepFun X Y μ) {g : β → γ} (hg : Measurable g) :
    IndepFun X (fun ω ↦ g (Y ω)) μ :=
  h.comp measurable_id hg

/-- Coordinate projection of `uniformOn (.univ : Set (ι → M))` onto `s : Finset ι` equals
`uniformOn (.univ : Set (s → M))`. -/
theorem map_restrict_uniformOn_univ {ι M : Type*} [Finite ι] [Finite M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (s : Finset ι) :
    (uniformOn (.univ : Set (ι → M))).map (fun x (i : s) ↦ x i) =
      uniformOn (.univ : Set (s → M)) := by
  classical
  cases nonempty_fintype ι
  let e : (ι → M) ≃ (s → M) × ({i : ι // i ∉ s} → M) :=
    { toFun := fun x ↦ (fun i ↦ x i.1, fun i ↦ x i.1)
      invFun := fun p i ↦ if h : i ∈ s then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun x ↦ by ext i; by_cases h : i ∈ s <;> simp [h]
      right_inv := fun p ↦ by ext i <;> simp [i.2] }
  have h_prob : IsProbabilityMeasure (uniformOn (.univ : Set ({i : ι // i ∉ s} → M))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [show (fun (x : ι → M) (i : s) ↦ x i) = Prod.fst ∘ e from rfl,
    ← Measure.map_map measurable_fst Measurable.of_discrete, e.map_uniformOn_univ,
    ← uniformOn_univ_prod_uniformOn_univ, Measure.map_fst_prod, measure_univ, one_smul]

/-- Coordinate restriction of a uniform random vector `X : Ω → ι → M` to `s : Finset ι` is
uniform on `s → M`. -/
theorem hasLaw_uniformOn_restrict {Ω ι M : Type*} [MeasurableSpace Ω] [Finite ι] [Finite M]
    [MeasurableSpace M] [MeasurableSingletonClass M] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset ι) {X : Ω → ι → M} (hX : Measurable X)
    (hX_law : HasLaw X (uniformOn (.univ : Set (ι → M))) μ) :
    HasLaw (fun ω (i : s) ↦ X ω i) (uniformOn (.univ : Set (s → M))) μ := by
  have h_meas : Measurable (fun ω (i : s) ↦ X ω i) :=
    measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.1).comp hX
  refine ⟨h_meas.aemeasurable, ?_⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι; obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
    have hM : Nonempty M := ⟨X ω₀ i₀⟩
    have hπ : Measurable (fun (x : ι → M) (i : s) ↦ x i) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
    rw [show (fun ω (i : s) ↦ X ω i) = (fun (x : ι → M) (i : s) ↦ x i) ∘ X from rfl,
      ← Measure.map_map hπ hX, hX_law.map_eq, map_restrict_uniformOn_univ]
  · rw [not_nonempty_iff] at hι
    have hs_empty : IsEmpty s := ⟨fun i ↦ IsEmpty.elim hι i.1⟩
    have hP1 : IsProbabilityMeasure (Measure.map (fun ω (i : s) ↦ X ω i) μ) :=
      (Measure.isProbabilityMeasure_map_iff h_meas.aemeasurable).2 inferInstance
    have hP2 : IsProbabilityMeasure (uniformOn (.univ : Set (s → M))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    ext A _
    by_cases hA_ne : A.Nonempty
    · obtain ⟨f⟩ := hA_ne
      have hA : A = Set.univ := Set.eq_univ_of_forall fun g ↦ Subsingleton.elim f g ▸ ‹f ∈ A›
      rw [hA, measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hA_ne, measure_empty, measure_empty]

/-- Coordinate restriction of `polyMaskEval` evaluations to `s : Finset (Fin d)` is uniform. -/
theorem hasLaw_uniformOn_polyMaskEval_restrict {Ω F M : Type*} [MeasurableSpace Ω] [Field F]
    [AddCommGroup M] [Module F M] [Finite M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (s : Finset (Fin d)) {β : Fin d → F}
    (hβ : Function.Injective β) {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) :
    HasLaw (fun ω (i : s) ↦ polyMaskEval β (R ω) i) (uniformOn (.univ : Set (s → M))) μ :=
  hasLaw_uniformOn_restrict s ((Measurable.of_discrete (f := polyMaskEval β)).comp hR)
    (hasLaw_uniformOn_polyMaskEval hβ hR_law)

/-- Coordinate restriction of `polyMaskEval` evaluations is independent of `other`. -/
theorem indepFun_polyMaskEval_restrict {Ω Y F M : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Semiring F] [AddCommMonoid M] [Module F M] [Finite M] [MeasurableSpace M]
    [MeasurableSingletonClass M] {μ : Measure Ω} {d : ℕ} (s : Finset (Fin d)) (β : Fin d → F)
    {other : Ω → Y} {R : Ω → Fin d → M} (h_indep : IndepFun other R μ) :
    IndepFun other (fun ω (i : s) ↦ polyMaskEval β (R ω) i) μ :=
  IndepFun.comp_right (indepFun_polyMaskEval β h_indep)
    (Measurable.of_discrete (f := fun (x : Fin d → M) (i : s) ↦ x i))

private def finSplitEquiv (M : Type*) {k d : ℕ} (hkd : k ≤ d) :
    (Fin d → M) ≃ (Fin (d - k) → M) × (Fin k → M) where
  toFun x := (fun m ↦ x ⟨k + m, by omega⟩, fun j ↦ x (Fin.castLE hkd j))
  invFun p ℓ := if h : (ℓ : ℕ) < k then p.2 ⟨ℓ, h⟩ else p.1 ⟨ℓ - k, by omega⟩
  left_inv x := funext fun ℓ ↦ by
    have hℓ := ℓ.isLt; by_cases h : (ℓ : ℕ) < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congr_arg x (Fin.ext (by dsimp only; omega))
  right_inv p := by
    ext1 <;> funext j
    · have hj := j.isLt; have hlt : ¬ (k + (j : ℕ) < k) := by omega
      simp only [hlt, ↓reduceDIte]; exact congr_arg p.1 (Fin.ext (by dsimp only; omega))
    · simp

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {k d : ℕ} (hkd : k ≤ d)
    (f : Fin d → M) : ∑ ℓ : Fin d, f ℓ =
      (∑ j : Fin k, f (Fin.castLE hkd j)) + (∑ m : Fin (d - k), f ⟨k + m, by omega⟩) := by
  let e : Fin k ⊕ Fin (d - k) ≃ Fin d :=
    { toFun := Sum.elim (Fin.castLE hkd) (fun m ↦ ⟨k + m, by omega⟩)
      invFun := fun ℓ ↦ if h : (ℓ : ℕ) < k then Sum.inl ⟨ℓ, h⟩ else Sum.inr ⟨ℓ - k, by omega⟩
      left_inv := fun s ↦ by
        rcases s with j | m
        · simp
        · have hm := m.isLt; have hlt : ¬ (k + (m : ℕ) < k) := by omega
          simp only [Sum.elim_inr, hlt, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp only; omega
      right_inv := fun ℓ ↦ by
        have hℓ := ℓ.isLt; by_cases h : (ℓ : ℕ) < k
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp only; omega }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl

section ShiftedAndCoalitions

variable {Ω S F M : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Field F] [AddCommGroup M]
  [Module F M] [Finite M] [MeasurableSpace M] [MeasurableSingletonClass M] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Uniformity of shifted polynomial-masked shares at `d` distinct nonzero points `β`. -/
theorem hasLaw_uniformOn_shiftedPolyMaskEval {d : ℕ} (shift : ℕ) {β : Fin d → F}
    (hβ : Function.Injective β) (hβ₀ : ∀ i, β i ≠ 0) {secret : Ω → S}
    (h_secret : Measurable secret) (base : S → Fin d → M) (h_base : Measurable base)
    {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    HasLaw (fun ω i ↦ shiftedPolyMaskEval shift β (base (secret ω)) (R ω) i)
      (uniformOn (.univ : Set (Fin d → M))) μ := by
  rw [show (fun ω i ↦ shiftedPolyMaskEval shift β (base (secret ω)) (R ω) i) =
      (fun ω ↦ base (secret ω) + shiftedTailEquiv shift hβ hβ₀ (R ω)) from by
    ext ω i; simp [shiftedTailEquiv, polyMaskTail]]
  exact hasLaw_uniformOn_add_equiv h_secret hR hR_law h_indep base h_base _

/-- Secret independence of shifted polynomial-masked shares at `d` distinct nonzero points `β`. -/
theorem indepFun_shiftedPolyMaskEval {d : ℕ} (shift : ℕ) {β : Fin d → F}
    (hβ : Function.Injective β) (hβ₀ : ∀ i, β i ≠ 0) {secret : Ω → S}
    (h_secret : Measurable secret) (base : S → Fin d → M) (h_base : Measurable base)
    {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    IndepFun secret (fun ω i ↦ shiftedPolyMaskEval shift β (base (secret ω)) (R ω) i) μ := by
  rw [show (fun ω i ↦ shiftedPolyMaskEval shift β (base (secret ω)) (R ω) i) =
      (fun ω ↦ base (secret ω) + shiftedTailEquiv shift hβ hβ₀ (R ω)) from by
    ext ω i; simp [shiftedTailEquiv, polyMaskTail]]
  exact indepFun_add_equiv h_secret hR hR_law h_indep base h_base _

/-- Coordinate restriction of shifted polynomial-masked shares to `s : Finset (Fin d)` is
uniform. -/
theorem hasLaw_uniformOn_shiftedPolyMaskEval_restrict {d : ℕ} (s : Finset (Fin d)) (shift : ℕ)
    {β : Fin d → F} (hβ : Function.Injective β) (hβ₀ : ∀ i, β i ≠ 0) {secret : Ω → S}
    (h_secret : Measurable secret) (base : S → Fin d → M) (h_base : Measurable base)
    {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    HasLaw (fun ω (i : s) ↦ shiftedPolyMaskEval shift β (base (secret ω)) (R ω) i)
      (uniformOn (.univ : Set (s → M))) μ :=
  hasLaw_uniformOn_restrict s
    ((Measurable.of_discrete (f := Function.uncurry (shiftedPolyMaskEval shift β))).comp
      ((h_base.comp h_secret).prodMk hR))
    (hasLaw_uniformOn_shiftedPolyMaskEval shift hβ hβ₀ h_secret base h_base hR hR_law h_indep)

/-- Coordinate restriction of shifted polynomial-masked shares to `s : Finset (Fin d)` is
independent of `secret`. -/
theorem indepFun_shiftedPolyMaskEval_restrict {d : ℕ} (s : Finset (Fin d)) (shift : ℕ)
    {β : Fin d → F} (hβ : Function.Injective β) (hβ₀ : ∀ i, β i ≠ 0) {secret : Ω → S}
    (h_secret : Measurable secret) (base : S → Fin d → M) (h_base : Measurable base)
    {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    IndepFun secret (fun ω (i : s) ↦ shiftedPolyMaskEval shift β (base (secret ω)) (R ω) i) μ :=
  IndepFun.comp_right
    (indepFun_shiftedPolyMaskEval shift hβ hβ₀ h_secret base h_base hR hR_law h_indep)
    (Measurable.of_discrete (f := fun (x : Fin d → M) (i : s) ↦ x i))

private lemma shiftedPolyMaskEval_of_le_aux {k d : ℕ} (hkd : k ≤ d) (shift : ℕ) {β : Fin k → F}
    (hβ : Function.Injective β) (hβ₀ : ∀ i, β i ≠ 0) {secret : Ω → S}
    (h_secret : Measurable secret) (base : S → Fin k → M) (h_base : Measurable base)
    {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    HasLaw (fun ω (i : Fin k) ↦
        base (secret ω) i + ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ω ℓ)
      (uniformOn (.univ : Set (Fin k → M))) μ ∧
    IndepFun secret (fun ω (i : Fin k) ↦
        base (secret ω) i + ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ω ℓ) μ := by
  let e := finSplitEquiv M hkd
  let R_tail : Ω → Fin (d - k) → M := fun ω ↦ (e (R ω)).1
  let R_head : Ω → Fin k → M := fun ω ↦ (e (R ω)).2
  have hR_tail : Measurable R_tail :=
    measurable_pi_iff.2 fun m ↦ (measurable_pi_apply (⟨k + m, by omega⟩ : Fin d)).comp hR
  have hR_head : Measurable R_head :=
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply (Fin.castLE hkd j)).comp hR
  have he_law : HasLaw (fun ω ↦ (R_tail ω, R_head ω))
      ((uniformOn (.univ : Set (Fin (d - k) → M))).prod (uniformOn (.univ : Set (Fin k → M)))) μ :=
    uniformOn_univ_prod_uniformOn_univ (V₁ := Fin (d - k) → M) (V₂ := Fin k → M) ▸
      HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, e.map_uniformOn_univ⟩ hR_law
  have h_prob : IsProbabilityMeasure (uniformOn (.univ : Set (Fin (d - k) → M))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hR_tail_law : HasLaw R_tail (uniformOn (.univ : Set (Fin (d - k) → M))) μ :=
    (⟨measurable_fst.aemeasurable, by simp⟩ : HasLaw Prod.fst _ _).comp he_law
  have hR_head_law : HasLaw R_head (uniformOn (.univ : Set (Fin k → M))) μ :=
    (⟨measurable_snd.aemeasurable, by simp⟩ : HasLaw Prod.snd _ _).comp he_law
  have h_sec_th : IndepFun secret (fun ω ↦ (R_tail ω, R_head ω)) μ :=
    h_indep.comp measurable_id (Measurable.of_discrete (f := ⇑e))
  have h_pair_indep : IndepFun (fun ω ↦ (secret ω, R_tail ω)) R_head μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (h_secret.prodMk hR_tail).aemeasurable
      hR_head.aemeasurable]
    refine MeasurableEquiv.prodAssoc.map_measurableEquiv_injective ?_
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((h_secret.prodMk hR_tail).prodMk hR_head),
      (IndepFun.comp_right h_sec_th measurable_fst).map_prod_eq_prod_map_map
        h_secret.aemeasurable hR_tail.aemeasurable,
      Measure.prodAssoc_prod, hR_tail_law.map_eq, hR_head_law.map_eq, ← he_law.map_eq,
      ← h_sec_th.map_prod_eq_prod_map_map
        h_secret.aemeasurable (hR_tail.prodMk hR_head).aemeasurable]; rfl
  let base' : S × (Fin (d - k) → M) → Fin k → M := fun p i ↦
    base p.1 i + ∑ m : Fin (d - k), (β i ^ (shift + (k + (m : ℕ)))) • p.2 m
  have h_base' : Measurable base' := measurable_pi_iff.2 fun i ↦
    (((measurable_pi_apply i).comp h_base).comp measurable_fst).add
      ((Measurable.of_discrete (f := fun r : Fin (d - k) → M ↦
        ∑ m : Fin (d - k), (β i ^ (shift + (k + (m : ℕ)))) • r m)).comp measurable_snd)
  have h_eq : (fun ω (i : Fin k) ↦
        base (secret ω) i + ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ω ℓ) =
      (fun ω i ↦ shiftedPolyMaskEval shift β (base' (secret ω, R_tail ω)) (R_head ω) i) := by
    ext ω i; rw [shiftedPolyMaskEval_apply, sum_fin_split hkd _]
    simp only [base', R_head, R_tail, e, finSplitEquiv, Equiv.coe_fn_mk, Fin.val_castLE]; abel
  rw [h_eq]
  exact ⟨hasLaw_uniformOn_shiftedPolyMaskEval shift hβ hβ₀ (h_secret.prodMk hR_tail)
    base' h_base' hR_head hR_head_law h_pair_indep,
    (indepFun_shiftedPolyMaskEval shift hβ hβ₀ (h_secret.prodMk hR_tail)
      base' h_base' hR_head hR_head_law h_pair_indep).comp measurable_fst measurable_id⟩

/-- Sub-threshold shifted polynomial masking (uniformity) for `k ≤ d` distinct nonzero points. -/
theorem hasLaw_uniformOn_shiftedPolyMaskEval_of_le {k d : ℕ} (hkd : k ≤ d) (shift : ℕ)
    {β : Fin k → F} (hβ : Function.Injective β) (hβ₀ : ∀ i, β i ≠ 0) {secret : Ω → S}
    (h_secret : Measurable secret) (base : S → Fin k → M) (h_base : Measurable base)
    {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    HasLaw (fun ω (i : Fin k) ↦ base (secret ω) i + ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ω ℓ)
      (uniformOn (.univ : Set (Fin k → M))) μ :=
  (shiftedPolyMaskEval_of_le_aux hkd shift hβ hβ₀ h_secret base h_base hR hR_law h_indep).1

/-- Sub-threshold shifted polynomial masking (secret independence) for `k ≤ d` distinct nonzero
points. -/
theorem indepFun_shiftedPolyMaskEval_of_le {k d : ℕ} (hkd : k ≤ d) (shift : ℕ) {β : Fin k → F}
    (hβ : Function.Injective β) (hβ₀ : ∀ i, β i ≠ 0) {secret : Ω → S}
    (h_secret : Measurable secret) (base : S → Fin k → M) (h_base : Measurable base)
    {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    IndepFun secret
      (fun ω (i : Fin k) ↦ base (secret ω) i + ∑ ℓ : Fin d, (β i ^ (shift + (ℓ : ℕ))) • R ω ℓ) μ :=
  (shiftedPolyMaskEval_of_le_aux hkd shift hβ hβ₀ h_secret base h_base hR hR_law h_indep).2

private lemma shiftedPolyMaskEval_finset_aux {N d : ℕ} (T : Finset (Fin N)) (hT : T.card ≤ d)
    (shift : ℕ) {α : Fin N → F} (hα : Function.Injective α) (hα₀ : ∀ n, α n ≠ 0)
    {secret : Ω → S} (h_secret : Measurable secret) (base : S → Fin N → M)
    (h_base : Measurable base) {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    HasLaw (fun ω (a : T) ↦ base (secret ω) a + ∑ ℓ : Fin d, (α a ^ (shift + (ℓ : ℕ))) • R ω ℓ)
      (uniformOn (.univ : Set (T → M))) μ ∧
    IndepFun secret
      (fun ω (a : T) ↦ base (secret ω) a + ∑ ℓ : Fin d, (α a ^ (shift + (ℓ : ℕ))) • R ω ℓ) μ := by
  let σ := T.equivFin.symm; let β := fun j ↦ α (σ j); let baseT := fun s j ↦ base s (σ j)
  have h_fin := shiftedPolyMaskEval_of_le_aux hT shift
    (hα.comp (Subtype.val_injective.comp σ.injective)) (fun j ↦ hα₀ (σ j)) h_secret baseT
    (measurable_pi_iff.2 fun j ↦ (measurable_pi_apply (σ j : Fin N)).comp h_base) hR hR_law h_indep
  let πEquiv : (Fin T.card → M) ≃ (T → M) := Equiv.piCongrLeft' (fun _ ↦ M) T.equivFin.symm
  rw [show (fun ω (a : T) ↦ base (secret ω) a + ∑ ℓ : Fin d, (α a ^ (shift + (ℓ : ℕ))) • R ω ℓ) =
      πEquiv ∘ (fun ω (j : Fin T.card) ↦ baseT (secret ω) j +
        ∑ ℓ : Fin d, (β j ^ (shift + (ℓ : ℕ))) • R ω ℓ) from by
    ext ω a; simp [πEquiv, baseT, β, σ]]
  exact ⟨HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, πEquiv.map_uniformOn_univ⟩ h_fin.1,
    IndepFun.comp_right h_fin.2 Measurable.of_discrete⟩

/-- Coalition privacy (uniformity): for `T : Finset (Fin N)` with `T.card ≤ d`, the joint vector
of shares observed by `T` has uniform law `uniformOn (.univ : Set (T → M))`. -/
theorem hasLaw_uniformOn_shiftedPolyMaskEval_finset {N d : ℕ} (T : Finset (Fin N))
    (hT : T.card ≤ d) (shift : ℕ) {α : Fin N → F} (hα : Function.Injective α)
    (hα₀ : ∀ n, α n ≠ 0) {secret : Ω → S} (h_secret : Measurable secret) (base : S → Fin N → M)
    (h_base : Measurable base) {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    HasLaw (fun ω (a : T) ↦ base (secret ω) a + ∑ ℓ : Fin d, (α a ^ (shift + (ℓ : ℕ))) • R ω ℓ)
      (uniformOn (.univ : Set (T → M))) μ :=
  (shiftedPolyMaskEval_finset_aux T hT shift hα hα₀ h_secret base h_base hR hR_law h_indep).1

/-- Coalition privacy (secret independence): for `T : Finset (Fin N)` with `T.card ≤ d`, the joint
vector of shares observed by `T` is statistically independent of `secret`. -/
theorem indepFun_shiftedPolyMaskEval_finset {N d : ℕ} (T : Finset (Fin N)) (hT : T.card ≤ d)
    (shift : ℕ) {α : Fin N → F} (hα : Function.Injective α) (hα₀ : ∀ n, α n ≠ 0)
    {secret : Ω → S} (h_secret : Measurable secret) (base : S → Fin N → M)
    (h_base : Measurable base) {R : Ω → Fin d → M} (hR : Measurable R)
    (hR_law : HasLaw R (uniformOn (.univ : Set (Fin d → M))) μ) (h_indep : IndepFun secret R μ) :
    IndepFun secret
      (fun ω (a : T) ↦ base (secret ω) a + ∑ ℓ : Fin d, (α a ^ (shift + (ℓ : ℕ))) • R ω ℓ) μ :=
  (shiftedPolyMaskEval_finset_aux T hT shift hα hα₀ h_secret base h_base hR hR_law h_indep).2

end ShiftedAndCoalitions

/-- Singletons in `Matrix m n α` are measurable when `m` and `n` are countable and singletons in
`α` are measurable. -/
scoped instance instMeasurableSingletonClassMatrix {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Matrix m n α) :=
  inferInstanceAs <| MeasurableSingletonClass (m → n → α)

end PostProcessingAndCoalitions

end PaperLib.ProbabilityTheory
