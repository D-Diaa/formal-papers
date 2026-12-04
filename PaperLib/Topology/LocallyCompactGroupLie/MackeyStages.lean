/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import PaperLib.Topology.LocallyCompactGroupLie.MackeySlice
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Direct-Integral Unitary Equivalence and Mackey Quotient Induction in Stages

This module defines the direct-integral unitary equivalence predicate
`ContRepresentation.IsUnitaryEquivDirectIntegral`, proves Mackey's subgroup induction-in-stages
theorem (`ContRepresentation.unitaryIndRep_isUnitarilyEquiv_of_subgroup`) for second-countable
locally compact Hausdorff totally disconnected unimodular groups under standard Lean axioms, and
establishes
concrete base cases, sharpness counterexamples, and `[Nontrivial]` witnesses.

## Main declarations

* `ContRepresentation.IsUnitaryEquivDirectIntegral`,
  `ContRepresentation.isUnitaryEquivDirectIntegral_def`,
  `ContRepresentation.isUnitaryEquivDirectIntegral_iff`,
  `ContRepresentation.IsUnitarilyEquiv.isUnitaryEquivDirectIntegral`,
  `ContRepresentation.isUnitaryEquivDirectIntegral_trivial_zmodTwo`,
  `ContRepresentation.not_isUnitaryEquivDirectIntegral_trivial_zmodTwoSignRep`: unitary equivalence
  between a continuous group representation and a measurable direct integral
  $\int_X^\oplus \rho_x\,d\mu(x)$, transport along unitary equivalences, and `[Nontrivial]`
  positive and negative witnesses.
* `ContRepresentation.unitaryIndRep_isUnitarilyEquiv_of_subgroup`: proved in Lean with standard
  axioms, Mackey induction in
  stages for closed subgroups $R_1, R_2 \le T \le G$ of a second-countable locally profinite
  unimodular group $G$.
* `ContRepresentation.scalarCharRep`, `ContRepresentation.scalarCharRep_def`,
  `ContRepresentation.scalarCharRep_apply`,
  `ContRepresentation.unitaryIndRep_top_isUnitarilyEquiv_char`,
  `ContRepresentation.unitaryIndRep_bot_zmodTwo_isUnitarilyEquiv_regular`,
  `ContRepresentation.not_isUnitary_nonunitaryChar_int`: base cases and sharpness counterexample.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ComplexConjugate
open scoped ENNReal NNReal Pointwise InnerProductSpace CompactlySupported

namespace ContRepresentation

universe u v

/-! ### Direct-integral unitary equivalence -/

section DirectIntegralEquiv

/-- A continuous representation $\pi$ of $G$ on a Hilbert space $V$ is **unitarily equivalent to a
measurable direct integral** $\int_X^\oplus \rho_x\,d\mu(x)$ when a unitary equivalence intertwines
$\pi(g)$ with the decomposable operator field $x \mapsto \rho_x(g)$ for every $g \in G$. -/
def IsUnitaryEquivDirectIntegral {G : Type u} [Group G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : ContRepresentation ℂ G V)
    {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : MeasureTheory.IsFundamentalMeasurableSeq e)
    (ρ : ∀ x : X, ContRepresentation ℂ G (H x))
    (hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e μ (fun x ↦ ρ x g)) : Prop :=
  ∃ U : V ≃ₗᵢ[ℂ] MeasureTheory.DirectIntegralL2 he μ,
    ∀ (g : G) (v : V),
      U (π g v) = MeasureTheory.decomposableOp he μ (fun x ↦ ρ x g) (hbd g) (U v)

/-- Definitional characterization of `IsUnitaryEquivDirectIntegral`. -/
lemma isUnitaryEquivDirectIntegral_def {G : Type u} [Group G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V)
    {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : MeasureTheory.IsFundamentalMeasurableSeq e)
    (ρ : ∀ x : X, ContRepresentation ℂ G (H x))
    (hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e μ (fun x ↦ ρ x g)) :
    IsUnitaryEquivDirectIntegral π μ he ρ hbd =
      ∃ U : V ≃ₗᵢ[ℂ] MeasureTheory.DirectIntegralL2 he μ, ∀ (g : G) (v : V),
        U (π g v) = MeasureTheory.decomposableOp he μ (fun x ↦ ρ x g) (hbd g) (U v) := rfl

@[simp, grind =]
theorem isUnitaryEquivDirectIntegral_iff {G : Type u} [Group G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V)
    {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : MeasureTheory.IsFundamentalMeasurableSeq e)
    (ρ : ∀ x : X, ContRepresentation ℂ G (H x))
    (hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e μ (fun x ↦ ρ x g)) :
    IsUnitaryEquivDirectIntegral π μ he ρ hbd ↔
      ∃ U : V ≃ₗᵢ[ℂ] MeasureTheory.DirectIntegralL2 he μ, ∀ (g : G) (v : V),
        U (π g v) = MeasureTheory.decomposableOp he μ (fun x ↦ ρ x g) (hbd g) (U v) := Iff.rfl

/-- Transport of `IsUnitaryEquivDirectIntegral` along a unitary equivalence of representations. -/
theorem IsUnitarilyEquiv.isUnitaryEquivDirectIntegral {G : Type u} [Group G]
    {V₁ V₂ : Type v} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {π₁ : ContRepresentation ℂ G V₁} {π₂ : ContRepresentation ℂ G V₂}
    (heq : π₁.IsUnitarilyEquiv π₂) {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} {he : MeasureTheory.IsFundamentalMeasurableSeq e}
    {ρ : ∀ x : X, ContRepresentation ℂ G (H x)}
    {hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e μ (fun x ↦ ρ x g)}
    (hdi : IsUnitaryEquivDirectIntegral π₂ μ he ρ hbd) :
    IsUnitaryEquivDirectIntegral π₁ μ he ρ hbd := by
  obtain ⟨W, hW⟩ := heq; obtain ⟨U, hU⟩ := hdi
  exact ⟨W.trans U, fun g v ↦ by simp only [LinearIsometryEquiv.trans_apply]; rw [hW g v, hU g]⟩

private noncomputable def complexToDiracDirectIntegral :
    ℂ ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_const_complex PUnit)
      (Measure.dirac PUnit.unit) :=
  let he := isFundamentalMeasurableSeq_const_complex PUnit
  let μ : Measure PUnit := Measure.dirac PUnit.unit
  let hsq (s : PUnit → ℂ) : IsSquareIntegrableSection (fun _ _ ↦ (1 : ℂ)) μ s :=
    ⟨fun _ ↦ Measurable.of_discrete, Integrable.of_finite⟩
  LinearIsometryEquiv.ofSurjective
    { toFun := fun z ↦ DirectIntegralL2.mk he μ (fun _ ↦ z) (hsq _)
      map_add' := fun _ _ ↦ by
        rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun _ ↦ rfl
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun _ ↦ rfl
      norm_map' := fun z ↦ by
        change ‖DirectIntegralL2.mk he μ (fun _ ↦ z) (hsq _)‖ = ‖z‖
        rw [norm_mk, integral_dirac, Real.sqrt_sq (norm_nonneg z)] }
    fun q ↦ Quotient.inductionOn q fun s ↦ ⟨s.1 PUnit.unit, by
      change DirectIntegralL2.mk he μ (fun _ ↦ s.1 PUnit.unit) (hsq _) =
        DirectIntegralL2.mk he μ s.1 s.2
      rw [DirectIntegralL2.mk_eq_mk_iff]; exact Eventually.of_forall fun x ↦ by cases x; rfl⟩

/-- Positive `[Nontrivial]` witness for `IsUnitaryEquivDirectIntegral`: the trivial representation
of `Multiplicative (ZMod 2)` on $\mathbb{C}$ is unitarily equivalent to the singleton direct
integral of itself over `(PUnit, Measure.dirac PUnit.unit)`. -/
theorem isUnitaryEquivDirectIntegral_trivial_zmodTwo :
    let G := Multiplicative (ZMod 2)
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    let he := isFundamentalMeasurableSeq_const_complex PUnit
    let ρ : PUnit → ContRepresentation ℂ G ℂ := fun _ ↦ ContRepresentation.trivial ℂ G ℂ
    have hbd : ∀ g : G, IsBoundedMeasurableOpField (fun _ _ ↦ (1 : ℂ)) μ (fun x ↦ ρ x g) :=
      fun g ↦ ⟨fun _ _ _ ↦ Measurable.of_discrete, 1, zero_le_one,
        Eventually.of_forall fun _ ↦ ContRepresentation.isUnitary_trivial.norm_le_one g⟩
    IsUnitaryEquivDirectIntegral (ContRepresentation.trivial ℂ G ℂ) μ he ρ hbd := by
  intro G μ he ρ hbd
  refine ⟨complexToDiracDirectIntegral, fun g z ↦ ?_⟩
  rw [trivial_apply]
  have hsq : IsSquareIntegrableSection (fun _ _ ↦ (1 : ℂ)) μ (fun _ ↦ z) :=
    ⟨fun _ ↦ Measurable.of_discrete, Integrable.of_finite⟩
  change DirectIntegralL2.mk he μ (fun _ ↦ z) hsq =
    decomposableOp he μ (fun x ↦ ρ x g) (hbd g) (DirectIntegralL2.mk he μ (fun _ ↦ z) hsq)
  rw [decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun _ ↦ by simp [ρ]

/-- Negative `[Nontrivial]` witness for `IsUnitaryEquivDirectIntegral`: the trivial representation
of `Multiplicative (ZMod 2)` on $\mathbb{C}$ is not unitarily equivalent to the singleton direct
integral of the sign representation `zmodTwoSignRep`. -/
theorem not_isUnitaryEquivDirectIntegral_trivial_zmodTwoSignRep :
    let G := Multiplicative (ZMod 2)
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    let he := isFundamentalMeasurableSeq_const_complex PUnit
    let ρ : PUnit → ContRepresentation ℂ G ℂ := fun _ ↦ zmodTwoSignRep
    have hbd : ∀ g : G, IsBoundedMeasurableOpField (fun _ _ ↦ (1 : ℂ)) μ (fun x ↦ ρ x g) :=
      fun g ↦ ⟨fun _ _ _ ↦ Measurable.of_discrete, 1, zero_le_one,
        Eventually.of_forall fun _ ↦ isUnitary_zmodTwoSignRep.norm_le_one g⟩
    ¬ IsUnitaryEquivDirectIntegral (ContRepresentation.trivial ℂ G ℂ) μ he ρ hbd := by
  intro G μ he ρ hbd ⟨U, hU⟩
  refine not_isUnitarilyEquiv_trivial_zmodTwoSignRep
    ⟨U.trans complexToDiracDirectIntegral.symm, fun g z ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply]
  apply complexToDiracDirectIntegral.injective
  rw [complexToDiracDirectIntegral.apply_symm_apply, hU g z]
  have hcomm (w : ℂ) : complexToDiracDirectIntegral (zmodTwoSignRep g w) =
      decomposableOp he μ (fun x ↦ ρ x g) (hbd g) (complexToDiracDirectIntegral w) := by
    have hsq1 : IsSquareIntegrableSection (fun _ _ ↦ (1 : ℂ)) μ (fun _ ↦ zmodTwoSignRep g w) :=
      ⟨fun _ ↦ Measurable.of_discrete, Integrable.of_finite⟩
    have hsq2 : IsSquareIntegrableSection (fun _ _ ↦ (1 : ℂ)) μ (fun _ ↦ w) :=
      ⟨fun _ ↦ Measurable.of_discrete, Integrable.of_finite⟩
    change DirectIntegralL2.mk he μ (fun _ ↦ zmodTwoSignRep g w) hsq1 =
      decomposableOp he μ (fun x ↦ ρ x g) (hbd g) (DirectIntegralL2.mk he μ (fun _ ↦ w) hsq2)
    rw [decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun _ ↦ rfl
  rw [hcomm, complexToDiracDirectIntegral.apply_symm_apply]

end DirectIntegralEquiv

/-! ### Double-coset gluing and Mackey induction in stages for closed subgroups -/

section Gluing

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [TotallyDisconnectedSpace G]
  {T : Subgroup G} (hT_closed : IsClosed (T : Set G)) [LocallyCompactSpace T]

private lemma smooth_extHat_decomp
    {R : Subgroup G} (hRT : R ≤ T) {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    (hχT : IsUnitaryChar (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    [T2Space (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
    [BorelSpace (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel T))]
    [BorelSpace (Quotient (QuotientGroup.rightRel T))]
    {νT : Measure (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))}
    [IsFiniteMeasureOnCompacts νT]
    {νTG : Measure (Quotient (QuotientGroup.rightRel T))}
    (νG : Measure (Quotient (QuotientGroup.rightRel R))) [IsFiniteMeasureOnCompacts νG]
    (hνT : HasRightInvariantQuotientMeasure (R.subgroupOf T) νT)
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    {f : compactEquivSmoothSubmodule R χ} (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g)
    {J : Finset G}
    (hd : ∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂))
    (hc : Function.support f.1 ⊆ ⋃ g₀ ∈ J, dcoset T K g₀) :
    unitaryIndOfSmooth hχ νG f = ∑ g₀ ∈ J,
      extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀
        (mkFixedSmooth hRT hχT hνT (sliceSmooth hT_closed hRT g₀ f)
          (sliceSmooth_stabInv hT_closed hRT g₀ hfK)) := by
  conv_lhs => rw [smooth_dcoset_decomp hT_closed hRT hK hfK hd hc]
  rw [map_sum]
  exact Finset.sum_congr rfl fun g₀ _ ↦
    (extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K hK g₀ _ _).symm

section StageGlueHelpers

variable {R₁ R₂ : Subgroup G} (hR₁T : R₁ ≤ T) (hR₂T : R₂ ≤ T)
  {χ₁ : R₁ →* ℂ} {χ₂ : R₂ →* ℂ} (hχ₂ : IsUnitaryChar χ₂)
  (hχT₁ : IsUnitaryChar (χ₁.comp (Subgroup.subgroupOfEquivOfLe hR₁T).toMonoidHom))
  (hχT₂ : IsUnitaryChar (χ₂.comp (Subgroup.subgroupOfEquivOfLe hR₂T).toMonoidHom))
  [T2Space (Quotient (QuotientGroup.rightRel (R₁.subgroupOf T)))]
  [MeasurableSpace (Quotient (QuotientGroup.rightRel (R₁.subgroupOf T)))]
  [BorelSpace (Quotient (QuotientGroup.rightRel (R₁.subgroupOf T)))]
  [T2Space (Quotient (QuotientGroup.rightRel (R₂.subgroupOf T)))]
  [MeasurableSpace (Quotient (QuotientGroup.rightRel (R₂.subgroupOf T)))]
  [BorelSpace (Quotient (QuotientGroup.rightRel (R₂.subgroupOf T)))]
  [T2Space (Quotient (QuotientGroup.rightRel R₂))]
  [MeasurableSpace (Quotient (QuotientGroup.rightRel R₂))]
  [BorelSpace (Quotient (QuotientGroup.rightRel R₂))]
  [MeasurableSpace (Quotient (QuotientGroup.rightRel T))]
  [BorelSpace (Quotient (QuotientGroup.rightRel T))]
  {νT₁ : Measure (Quotient (QuotientGroup.rightRel (R₁.subgroupOf T)))}
  [IsFiniteMeasureOnCompacts νT₁]
  {νT₂ : Measure (Quotient (QuotientGroup.rightRel (R₂.subgroupOf T)))}
  [IsFiniteMeasureOnCompacts νT₂]
  {νTG : Measure (Quotient (QuotientGroup.rightRel T))}
  (νG₂ : Measure (Quotient (QuotientGroup.rightRel R₂))) [IsFiniteMeasureOnCompacts νG₂]
  (hνT₁ : HasRightInvariantQuotientMeasure (R₁.subgroupOf T) νT₁)
  (hνT₂ : HasRightInvariantQuotientMeasure (R₂.subgroupOf T) νT₂)

private noncomputable def stageTerm
    (hFub₂ : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R₂), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R₂ q g) ∂νT₂) →
      ∫ x, F x ∂νG₂ = ∫ y, Φ y ∂νTG)
    (UT : UnitaryIndSpace (R₁.subgroupOf T)
        (χ₁.comp (Subgroup.subgroupOfEquivOfLe hR₁T).toMonoidHom) hχT₁ νT₁ ≃ₗᵢ[ℂ]
      UnitaryIndSpace (R₂.subgroupOf T)
        (χ₂.comp (Subgroup.subgroupOfEquivOfLe hR₂T).toMonoidHom) hχT₂ νT₂)
    (hUT : ∀ (t : T) (v), UT (unitaryIndRep hχT₁ hνT₁ t v) = unitaryIndRep hχT₂ hνT₂ t (UT v))
    (f : compactEquivSmoothSubmodule R₁ χ₁) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g) (g₀ : G) :
    UnitaryIndSpace R₂ χ₂ hχ₂ νG₂ :=
  let w₁ := mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ f)
    (sliceSmooth_stabInv hT_closed hR₁T g₀ hfK)
  extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀
    ⟨UT w₁.1, fun v ↦ by rw [← hUT v.1 w₁.1, w₁.2 v]⟩

private noncomputable def stageGlue
    (hFub₂ : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R₂), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R₂ q g) ∂νT₂) →
      ∫ x, F x ∂νG₂ = ∫ y, Φ y ∂νTG)
    (UT : UnitaryIndSpace (R₁.subgroupOf T)
        (χ₁.comp (Subgroup.subgroupOfEquivOfLe hR₁T).toMonoidHom) hχT₁ νT₁ ≃ₗᵢ[ℂ]
      UnitaryIndSpace (R₂.subgroupOf T)
        (χ₂.comp (Subgroup.subgroupOfEquivOfLe hR₂T).toMonoidHom) hχT₂ νT₂)
    (hUT : ∀ (t : T) (v), UT (unitaryIndRep hχT₁ hνT₁ t v) = unitaryIndRep hχT₂ hνT₂ t (UT v))
    (f : compactEquivSmoothSubmodule R₁ χ₁) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g) (J : Finset G) :
    UnitaryIndSpace R₂ χ₂ hχ₂ νG₂ :=
  ∑ g₀ ∈ J, stageTerm hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K hK hfK g₀

private lemma stageGlue_sameK
    (hFub₂ : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R₂), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R₂ q g) ∂νT₂) →
      ∫ x, F x ∂νG₂ = ∫ y, Φ y ∂νTG)
    (UT : UnitaryIndSpace (R₁.subgroupOf T)
        (χ₁.comp (Subgroup.subgroupOfEquivOfLe hR₁T).toMonoidHom) hχT₁ νT₁ ≃ₗᵢ[ℂ]
      UnitaryIndSpace (R₂.subgroupOf T)
        (χ₂.comp (Subgroup.subgroupOfEquivOfLe hR₂T).toMonoidHom) hχT₂ νT₂)
    (hUT : ∀ (t : T) (v), UT (unitaryIndRep hχT₁ hνT₁ t v) = unitaryIndRep hχT₂ hνT₂ t (UT v))
    (f : compactEquivSmoothSubmodule R₁ χ₁) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g) (J₁ J₂ : Finset G)
    (hd₁ : ∀ g₁ ∈ J₁, ∀ g₂ ∈ J₁, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂))
    (hc₁ : Function.support f.1 ⊆ ⋃ g₀ ∈ J₁, dcoset T K g₀)
    (hd₂ : ∀ g₁ ∈ J₂, ∀ g₂ ∈ J₂, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂))
    (hc₂ : Function.support f.1 ⊆ ⋃ g₀ ∈ J₂, dcoset T K g₀) :
    stageGlue hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K hK hfK J₁ =
      stageGlue hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K hK hfK J₂ := by
  classical
  have hterm_zero (g₀ : G) (h0 : Disjoint (dcoset T K g₀) (Function.support f.1)) :
      stageTerm hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K hK hfK g₀ = 0 := by
    have hslice0 : sliceSmooth hT_closed hR₁T g₀ f = 0 := Subtype.ext <| funext fun t ↦ by
      rw [sliceSmooth_apply]; change f.1 (t.1 * g₀) = 0; by_contra hne
      exact Set.disjoint_left.mp h0 ⟨t, 1, by simp⟩ hne
    let w₁ := mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ f)
      (sliceSmooth_stabInv hT_closed hR₁T g₀ hfK)
    have hzero : (⟨UT w₁.1, fun v ↦ by rw [← hUT v.1 w₁.1, w₁.2 v]⟩ :
        fixedSubmodule hR₂T hχT₂ hνT₂ (stabSubgroup T K g₀)) = 0 := by
      apply Subtype.ext
      change UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ f) _).1 = 0
      rw [coe_mkFixedSmooth, hslice0, map_zero, map_zero]
    exact (congrArg (extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀) hzero).trans
      (map_zero _)
  let s₁ := J₁.filter fun g₀ ↦ (dcoset T K g₀ ∩ Function.support f.1).Nonempty
  let s₂ := J₂.filter fun g₀ ↦ (dcoset T K g₀ ∩ Function.support f.1).Nonempty
  dsimp only [stageGlue]
  rw [(Finset.sum_subset (Finset.filter_subset _ J₁) fun g₀ hg₀ hnot ↦ hterm_zero g₀ <|
        Set.disjoint_iff_inter_eq_empty.mpr <| Set.not_nonempty_iff_eq_empty.mp <|
          (not_and.mp (Finset.mem_filter.not.mp hnot)) hg₀).symm,
    (Finset.sum_subset (Finset.filter_subset _ J₂) fun g₀ hg₀ hnot ↦ hterm_zero g₀ <|
        Set.disjoint_iff_inter_eq_empty.mpr <| Set.not_nonempty_iff_eq_empty.mp <|
          (not_and.mp (Finset.mem_filter.not.mp hnot)) hg₀).symm]
  have hex₁ (g₁ : G) (hg₁ : g₁ ∈ s₁) : ∃ g₂ ∈ s₂, dcoset T K g₁ = dcoset T K g₂ := by
    obtain ⟨_, ⟨x, hxg₁, hxf⟩⟩ := Finset.mem_filter.mp hg₁
    obtain ⟨g₂, hg₂J₂, hxg₂⟩ := Set.mem_iUnion₂.mp (hc₂ hxf)
    exact ⟨g₂, Finset.mem_filter.mpr ⟨hg₂J₂, ⟨x, hxg₂, hxf⟩⟩,
      (dcoset_eq_of_mem hxg₁).symm.trans (dcoset_eq_of_mem hxg₂)⟩
  have hex₂ (g₂ : G) (hg₂ : g₂ ∈ s₂) : ∃ g₁ ∈ s₁, dcoset T K g₂ = dcoset T K g₁ := by
    obtain ⟨_, ⟨x, hxg₂, hxf⟩⟩ := Finset.mem_filter.mp hg₂
    obtain ⟨g₁, hg₁J₁, hxg₁⟩ := Set.mem_iUnion₂.mp (hc₁ hxf)
    exact ⟨g₁, Finset.mem_filter.mpr ⟨hg₁J₁, ⟨x, hxg₁, hxf⟩⟩,
      (dcoset_eq_of_mem hxg₂).symm.trans (dcoset_eq_of_mem hxg₁)⟩
  refine Finset.sum_nbij' (fun g₁ ↦ if h : g₁ ∈ s₁ then (hex₁ g₁ h).choose else g₁)
    (fun g₂ ↦ if h : g₂ ∈ s₂ then (hex₂ g₂ h).choose else g₂)
    (fun g₁ hg₁ ↦ by rw [dite_eq_left_of_eq_true (eq_true hg₁)]; exact (hex₁ g₁ hg₁).choose_spec.1)
    (fun g₂ hg₂ ↦ by rw [dite_eq_left_of_eq_true (eq_true hg₂)]; exact (hex₂ g₂ hg₂).choose_spec.1)
    ?_ ?_ ?_
  · intro g₁ hg₁; rw [dite_eq_left_of_eq_true (eq_true hg₁)]
    have hg₂ : (hex₁ g₁ hg₁).choose ∈ s₂ := (hex₁ g₁ hg₁).choose_spec.1
    rw [dite_eq_left_of_eq_true (eq_true hg₂)]
    have hdeq := (hex₁ g₁ hg₁).choose_spec.2.trans (hex₂ _ hg₂).choose_spec.2
    have hm1 : g₁ ∈ dcoset T K g₁ := ⟨1, 1, by simp⟩
    by_contra hne
    exact Set.disjoint_left.mp (hd₁ g₁ (Finset.mem_filter.mp hg₁).1 _
      (Finset.mem_filter.mp (hex₂ _ hg₂).choose_spec.1).1 (Ne.symm hne)) hm1 (hdeq ▸ hm1)
  · intro g₂ hg₂; rw [dite_eq_left_of_eq_true (eq_true hg₂)]
    have hg₁ : (hex₂ g₂ hg₂).choose ∈ s₁ := (hex₂ g₂ hg₂).choose_spec.1
    rw [dite_eq_left_of_eq_true (eq_true hg₁)]
    have hdeq := (hex₂ g₂ hg₂).choose_spec.2.trans (hex₁ _ hg₁).choose_spec.2
    have hm1 : g₂ ∈ dcoset T K g₂ := ⟨1, 1, by simp⟩
    by_contra hne
    exact Set.disjoint_left.mp (hd₂ g₂ (Finset.mem_filter.mp hg₂).1 _
      (Finset.mem_filter.mp (hex₁ _ hg₁).choose_spec.1).1 (Ne.symm hne)) hm1 (hdeq ▸ hm1)
  · intro g₁ hg₁; rw [dite_eq_left_of_eq_true (eq_true hg₁)]
    let g₂ := (hex₁ g₁ hg₁).choose
    have hmem2 : g₂ ∈ dcoset T K g₂ := ⟨1, 1, by simp⟩
    obtain ⟨t₀, k₀, hg₂_eq⟩ := (hex₁ g₁ hg₁).choose_spec.2.symm ▸ hmem2
    have hslice_eq : sliceSmooth hT_closed hR₁T g₂ f =
        compactEquivSmoothRightLinearEquiv (R₁.subgroupOf T) _ t₀
          (sliceSmooth hT_closed hR₁T g₁ f) := Subtype.ext <| funext fun t ↦ by
      rw [sliceSmooth_apply, compactEquivSmoothRightLinearEquiv_apply, sliceSmooth_apply, hg₂_eq,
        show t.1 * (t₀.1 * g₁ * k₀.1) = ((t * t₀).1 * g₁) * k₀.1 by simp [mul_assoc]]
      exact hfK _ k₀
    let w₁ := mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₁ f)
      (sliceSmooth_stabInv hT_closed hR₁T g₁ hfK)
    have hEq := extHat_changeRep hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK hg₂_eq
      ⟨UT w₁.1, fun v ↦ by rw [← hUT v.1 w₁.1, w₁.2 v]⟩
    refine hEq.symm.trans (congrArg (extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₂) ?_)
    apply Subtype.ext
    change unitaryIndRep hχT₂ hνT₂ t₀ (UT w₁.1) =
      UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₂ f) _).1
    rw [coe_mkFixedSmooth, coe_mkFixedSmooth, hslice_eq, ← hUT, unitaryIndRep_apply_smooth]

private lemma stageGlue_refine
    (hFub₂ : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R₂), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R₂ q g) ∂νT₂) →
      ∫ x, F x ∂νG₂ = ∫ y, Φ y ∂νTG)
    (UT : UnitaryIndSpace (R₁.subgroupOf T)
        (χ₁.comp (Subgroup.subgroupOfEquivOfLe hR₁T).toMonoidHom) hχT₁ νT₁ ≃ₗᵢ[ℂ]
      UnitaryIndSpace (R₂.subgroupOf T)
        (χ₂.comp (Subgroup.subgroupOfEquivOfLe hR₂T).toMonoidHom) hχT₂ νT₂)
    (hUT : ∀ (t : T) (v), UT (unitaryIndRep hχT₁ hνT₁ t v) = unitaryIndRep hχT₂ hνT₂ t (UT v))
    (f : compactEquivSmoothSubmodule R₁ χ₁)
    (K K' : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hK' : IsCompact (K' : Set G))
    (hKK' : (K' : Set G) ⊆ (K : Set G))
    (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g) (J : Finset G)
    (hd : ∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂))
    (hc : Function.support f.1 ⊆ ⋃ g₀ ∈ J, dcoset T K g₀) :
    ∃ J' : Finset G,
      (∀ g₁ ∈ J', ∀ g₂ ∈ J', g₁ ≠ g₂ → Disjoint (dcoset T K' g₁) (dcoset T K' g₂)) ∧
      (Function.support f.1 ⊆ ⋃ g₀ ∈ J', dcoset T K' g₀) ∧
      stageGlue hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K hK hfK J =
        stageGlue hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K' hK'
          (fun g k ↦ hfK g ⟨k.1, hKK' k.2⟩) J' := by
  classical
  choose A hA_disj hA_cov using fun g₀ : G ↦ exists_finset_dcoset_refine T hK hKK' g₀
  let pieces (g₀ : G) : Finset G := (A g₀).image (fun k : K ↦ g₀ * k.1)
  have hpieces_disj : Set.PairwiseDisjoint (J : Set G) pieces := fun g₁ hg₁ g₂ hg₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨k₂, _, hEq⟩ := Finset.mem_image.mp hx₂
    exact Set.disjoint_left.mp (hd g₁ hg₁ g₂ hg₂ hne)
      ⟨1, k₁, by rw [Subgroup.coe_one, one_mul]⟩
      ⟨1, k₂, by rw [Subgroup.coe_one, one_mul, hEq]⟩
  let J' : Finset G := J.biUnion pieces
  have hdisj' : ∀ x₁ ∈ J', ∀ x₂ ∈ J', x₁ ≠ x₂ → Disjoint (dcoset T K' x₁) (dcoset T K' x₂) := by
    intro x₁ hx₁ x₂ hx₂ hne
    obtain ⟨g₁, hg₁, hxp₁⟩ := Finset.mem_biUnion.mp hx₁
    obtain ⟨g₂, hg₂, hxp₂⟩ := Finset.mem_biUnion.mp hx₂
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hxp₁
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hxp₂
    by_cases hg : g₁ = g₂
    · subst hg; exact hA_disj g₁ k₁ hk₁ k₂ hk₂ fun hk ↦ hne (by rw [hk])
    · refine (hd g₁ hg₁ g₂ hg₂ hg).mono ?_ ?_
      · rw [hA_cov g₁]; exact fun z hz ↦ Set.mem_biUnion hk₁ hz
      · rw [hA_cov g₂]; exact fun z hz ↦ Set.mem_biUnion hk₂ hz
  have hcov' : Function.support f.1 ⊆ ⋃ x ∈ J', dcoset T K' x := fun x hx ↦ by
    obtain ⟨g₀, hg₀, hxg₀⟩ := Set.mem_iUnion₂.mp (hc hx); rw [hA_cov g₀] at hxg₀
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hxg₀
    exact Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨g₀, hg₀, Finset.mem_image_of_mem _ hk⟩) hxk
  refine ⟨J', hdisj', hcov', ?_⟩
  dsimp only [stageGlue]
  rw [Finset.sum_biUnion hpieces_disj]
  refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
  rw [Finset.sum_image (fun k₁ _ k₂ _ hEq ↦ Subtype.ext (mul_left_cancel hEq))]
  refine (extHat_refine hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ hK hK' hKK' g₀
    (A g₀) (hA_disj g₀) (hA_cov g₀) _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  refine congrArg (extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K' hK' (g₀ * k.1)) ?_
  apply Subtype.ext
  change UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ f) _).1 =
    UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T (g₀ * k.1) f) _).1
  rw [coe_mkFixedSmooth, coe_mkFixedSmooth]
  refine congrArg (fun s ↦ UT (unitaryIndOfSmooth hχT₁ νT₁ s)) (Subtype.ext <| funext fun t ↦ ?_)
  rw [sliceSmooth_apply, sliceSmooth_apply, ← mul_assoc, hfK (t.1 * g₀) k]

/-- Glues double-coset extensions along $U_T$ into a $G$-equivariant linear isometry
$L^2(R_1 \backslash G, \chi_1) \to L^2(R_2 \backslash G, \chi_2)$. -/
private lemma exists_stage_linearIsometry [LocallyCompactSpace G]
    (hχ₁ : IsUnitaryChar χ₁)
    [T2Space (Quotient (QuotientGroup.rightRel R₁))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R₁))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R₁))]
    (νG₁ : Measure (Quotient (QuotientGroup.rightRel R₁))) [IsFiniteMeasureOnCompacts νG₁]
    (hνG₁ : HasRightInvariantQuotientMeasure R₁ νG₁)
    (hνG₂ : HasRightInvariantQuotientMeasure R₂ νG₂)
    (hFub₁ : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R₁), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R₁ q g) ∂νT₁) →
      ∫ x, F x ∂νG₁ = ∫ y, Φ y ∂νTG)
    (hFub₂ : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R₂), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R₂ q g) ∂νT₂) →
      ∫ x, F x ∂νG₂ = ∫ y, Φ y ∂νTG)
    (UT : UnitaryIndSpace (R₁.subgroupOf T)
        (χ₁.comp (Subgroup.subgroupOfEquivOfLe hR₁T).toMonoidHom) hχT₁ νT₁ ≃ₗᵢ[ℂ]
      UnitaryIndSpace (R₂.subgroupOf T)
        (χ₂.comp (Subgroup.subgroupOfEquivOfLe hR₂T).toMonoidHom) hχT₂ νT₂)
    (hUT : ∀ (t : T) (v), UT (unitaryIndRep hχT₁ hνT₁ t v) = unitaryIndRep hχT₂ hνT₂ t (UT v)) :
    ∃ UG : UnitaryIndSpace R₁ χ₁ hχ₁ νG₁ →ₗᵢ[ℂ] UnitaryIndSpace R₂ χ₂ hχ₂ νG₂,
      (∀ (g : G) (v), UG (unitaryIndRep hχ₁ hνG₁ g v) = unitaryIndRep hχ₂ hνG₂ g (UG v)) ∧
      (∀ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
        (w : fixedSubmodule hR₁T hχT₁ hνT₁ (stabSubgroup T K g₀)),
        UG (extHat hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK g₀ w) =
          extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀
            ⟨UT w.1, fun v ↦ by rw [← hUT v.1 w.1, w.2 v]⟩) := by
  classical
  have hglue_indep (f : compactEquivSmoothSubmodule R₁ χ₁)
      (K₁ K₂ : OpenSubgroup G) (hK₁ : IsCompact (K₁ : Set G)) (hK₂ : IsCompact (K₂ : Set G))
      (hfK₁ : ∀ (g : G) (k : K₁), f.1 (g * k.1) = f.1 g)
      (hfK₂ : ∀ (g : G) (k : K₂), f.1 (g * k.1) = f.1 g) (J₁ J₂ : Finset G)
      (hd₁ : ∀ g₁ ∈ J₁, ∀ g₂ ∈ J₁, g₁ ≠ g₂ → Disjoint (dcoset T K₁ g₁) (dcoset T K₁ g₂))
      (hc₁ : Function.support f.1 ⊆ ⋃ g₀ ∈ J₁, dcoset T K₁ g₀)
      (hd₂ : ∀ g₁ ∈ J₂, ∀ g₂ ∈ J₂, g₁ ≠ g₂ → Disjoint (dcoset T K₂ g₁) (dcoset T K₂ g₂))
      (hc₂ : Function.support f.1 ⊆ ⋃ g₀ ∈ J₂, dcoset T K₂ g₀) :
      stageGlue hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K₁ hK₁ hfK₁ J₁ =
        stageGlue hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K₂ hK₂ hfK₂ J₂ :=
            by
    let K' : OpenSubgroup G := K₁ ⊓ K₂
    have hK' : IsCompact (K' : Set G) := hK₁.inter_right K₂.isClosed
    obtain ⟨J₁', hd₁', hc₁', hEq₁⟩ := stageGlue_refine hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂
      hνT₁ hνT₂ hFub₂ UT hUT f K₁ K' hK₁ hK' Set.inter_subset_left hfK₁ J₁ hd₁ hc₁
    obtain ⟨J₂', hd₂', hc₂', hEq₂⟩ := stageGlue_refine hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂
      hνT₁ hνT₂ hFub₂ UT hUT f K₂ K' hK₂ hK' Set.inter_subset_right hfK₂ J₂ hd₂ hc₂
    exact hEq₁.trans ((stageGlue_sameK hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂
      UT hUT f K' hK' (fun g k ↦ hfK₁ g ⟨k.1, k.2.1⟩) J₁' J₂' hd₁' hc₁' hd₂' hc₂').trans hEq₂.symm)
  have hex_valid (f : compactEquivSmoothSubmodule R₁ χ₁) :
      ∃ (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
        (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g) (J : Finset G),
        (∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂)) ∧
        Function.support f.1 ⊆ ⋃ g₀ ∈ J, dcoset T K g₀ := by
    obtain ⟨K, hK, hfK⟩ := exists_compact_openSubgroup_rightInv f
    obtain ⟨C, hC, hs⟩ := f.2.2.2; obtain ⟨J, hd, hc⟩ := exists_finset_dcoset_cover T K hC
    exact ⟨K, hK, hfK, J, hd, hs.trans ((Set.mul_subset_mul_right hR₁T).trans hc)⟩
  let Φfun : compactEquivSmoothSubmodule R₁ χ₁ → UnitaryIndSpace R₂ χ₂ hχ₂ νG₂ := fun f ↦
    let h := hex_valid f
    stageGlue hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f
      h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose
  have hΦ_eq (f : compactEquivSmoothSubmodule R₁ χ₁) (K : OpenSubgroup G)
      (hK : IsCompact (K : Set G)) (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g)
      (J : Finset G)
      (hd : ∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂))
      (hc : Function.support f.1 ⊆ ⋃ g₀ ∈ J, dcoset T K g₀) :
      Φfun f = stageGlue hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT
        f K hK hfK J := by
    let h := hex_valid f
    exact hglue_indep f h.choose K h.choose_spec.choose hK
      h.choose_spec.choose_spec.choose hfK h.choose_spec.choose_spec.choose_spec.choose J
      h.choose_spec.choose_spec.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.choose_spec.choose_spec.2 hd hc
  let Φ : compactEquivSmoothSubmodule R₁ χ₁ →ₗ[ℂ] UnitaryIndSpace R₂ χ₂ hχ₂ νG₂ :=
    { toFun := Φfun
      map_add' := fun f₁ f₂ ↦ by
        obtain ⟨K₁, hK₁, hf₁⟩ := exists_compact_openSubgroup_rightInv f₁
        obtain ⟨K₂, hK₂, hf₂⟩ := exists_compact_openSubgroup_rightInv f₂
        let K := K₁ ⊓ K₂; have hK : IsCompact (K : Set G) := hK₁.inter_right K₂.isClosed
        have h1 : ∀ (g : G) (k : K), f₁.1 (g * k.1) = f₁.1 g := fun g k ↦ hf₁ g ⟨k.1, k.2.1⟩
        have h2 : ∀ (g : G) (k : K), f₂.1 (g * k.1) = f₂.1 g := fun g k ↦ hf₂ g ⟨k.1, k.2.2⟩
        have h12 : ∀ (g : G) (k : K), (f₁ + f₂).1 (g * k.1) = (f₁ + f₂).1 g :=
          fun g k ↦ by change f₁.1 (g * k.1) + f₂.1 (g * k.1) = f₁.1 g + f₂.1 g; rw [h1, h2]
        obtain ⟨C₁, hC₁, hs₁⟩ := f₁.2.2.2; obtain ⟨C₂, hC₂, hs₂⟩ := f₂.2.2.2
        obtain ⟨J, hd, hc⟩ := exists_finset_dcoset_cover T K (hC₁.union hC₂)
        have hc₁ := hs₁.trans ((Set.mul_subset_mul hR₁T Set.subset_union_left).trans hc)
        have hc₂ := hs₂.trans ((Set.mul_subset_mul hR₁T Set.subset_union_right).trans hc)
        rw [hΦ_eq (f₁ + f₂) K hK h12 J hd ((Function.support_add _ _).trans
            (Set.union_subset hc₁ hc₂)),
          hΦ_eq f₁ K hK h1 J hd hc₁, hΦ_eq f₂ K hK h2 J hd hc₂]
        dsimp only [stageGlue]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
        refine (congrArg (extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀) ?_).trans
          (map_add _ _ _)
        apply Subtype.ext
        change UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ (f₁ + f₂)) _).1 =
          UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ f₁) _).1 +
          UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ f₂) _).1
        rw [coe_mkFixedSmooth, coe_mkFixedSmooth, coe_mkFixedSmooth, map_add, map_add, map_add]
      map_smul' := fun c f ↦ by
        obtain ⟨K, hK, hfK, J, hd, hc⟩ := hex_valid f
        have hcf : ∀ (g : G) (k : K), (c • f).1 (g * k.1) = (c • f).1 g :=
          fun g k ↦ by change c * f.1 (g * k.1) = c * f.1 g; rw [hfK]
        rw [RingHom.id_apply, hΦ_eq (c • f) K hK hcf J hd
          (fun x hx ↦ hc fun h0 ↦ hx (by change c * f.1 x = 0; rw [h0, mul_zero])),
          hΦ_eq f K hK hfK J hd hc]
        dsimp only [stageGlue]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
        refine (congrArg (extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀) ?_).trans
          (map_smul _ c _)
        apply Subtype.ext
        change UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ (c • f)) _).1 =
          c • UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ f) _).1
        rw [coe_mkFixedSmooth, coe_mkFixedSmooth, map_smul, map_smul, map_smul] }
  have hΦ_norm (f : compactEquivSmoothSubmodule R₁ χ₁) :
      ‖Φ f‖ = ‖unitaryIndOfSmooth hχ₁ νG₁ f‖ := by
    obtain ⟨K, hK, hfK, J, hd, hc⟩ := hex_valid f
    have hsq : ‖Φ f‖ ^ 2 = ‖unitaryIndOfSmooth hχ₁ νG₁ f‖ ^ 2 := by
      have h1 : Φ f = ∑ g₀ ∈ J,
          stageTerm hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K hK hfK g₀ :=
        hΦ_eq f K hK hfK J hd hc
      have h2 := smooth_extHat_decomp hT_closed hR₁T hχ₁ hχT₁ νG₁ hνT₁ hFub₁ hK hfK hd hc
      have horth₂ : ∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ →
          ⟪stageTerm hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K hK hfK g₁,
            stageTerm hT_closed hR₁T hR₂T hχ₂ hχT₁ hχT₂ νG₂ hνT₁ hνT₂ hFub₂ UT hUT f K hK hfK
                g₂⟫_ℂ = 0 :=
        fun g₁ hg₁ g₂ hg₂ hne ↦
          inner_extHat_eq_zero hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK (hd g₁ hg₁ g₂ hg₂ hne)
              _ _
      have horth₁ : ∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ →
          ⟪extHat hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK g₁
              (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₁ f)
                (sliceSmooth_stabInv hT_closed hR₁T g₁ hfK)),
            extHat hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK g₂
              (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₂ f)
                (sliceSmooth_stabInv hT_closed hR₁T g₂ hfK))⟫_ℂ = 0 :=
        fun g₁ hg₁ g₂ hg₂ hne ↦
          inner_extHat_eq_zero hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK (hd g₁ hg₁ g₂ hg₂ hne)
              _ _
      rw [h1, h2, norm_sq_finset_sum_orthogonal J _ horth₂, norm_sq_finset_sum_orthogonal J _
          horth₁]
      refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
      dsimp only [stageTerm]
      rw [norm_sq_extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀,
        norm_sq_extHat hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK g₀]
      exact congrArg (νTG.real (dcosetQ T K g₀) * ·) (congrArg (· ^ 2) (UT.norm_map _))
    nlinarith [norm_nonneg (Φ f), norm_nonneg (unitaryIndOfSmooth hχ₁ νG₁ f),
      sq_nonneg (‖Φ f‖ - ‖unitaryIndOfSmooth hχ₁ νG₁ f‖)]
  have hdense₁ : DenseRange (unitaryIndOfSmooth hχ₁ νG₁) := by
    rw [DenseRange, show Set.range (unitaryIndOfSmooth hχ₁ νG₁) =
      Set.range ((↑) : UnitaryIndPre R₁ χ₁ hχ₁ νG₁ → _) by
        ext y; exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f⟩, hf⟩, fun ⟨⟨f⟩, hf⟩ ↦ ⟨f, hf⟩⟩]
    exact UniformSpace.Completion.denseRange_coe
  let UG : UnitaryIndSpace R₁ χ₁ hχ₁ νG₁ →ₗᵢ[ℂ] UnitaryIndSpace R₂ χ₂ hχ₂ νG₂ :=
    Φ.extendOfIsometry hdense₁ hΦ_norm
  have hUG_smooth (f : compactEquivSmoothSubmodule R₁ χ₁) :
      UG (unitaryIndOfSmooth hχ₁ νG₁ f) = Φfun f :=
    LinearMap.extendOfIsometry_eq Φ hdense₁ hΦ_norm f
  refine ⟨UG, fun g v ↦ ?_, fun K hK g₀ w ↦ ?_⟩
  · refine hdense₁.induction ?_ (isClosed_eq (UG.continuous.comp (unitaryIndRep hχ₁ hνG₁
      g).continuous)
      ((unitaryIndRep hχ₂ hνG₂ g).continuous.comp UG.continuous)) v
    rintro _ ⟨f, rfl⟩
    rw [unitaryIndRep_apply_smooth, hUG_smooth, hUG_smooth]
    obtain ⟨K, hK, hfK, J, hd, hc⟩ := hex_valid f
    let K' := conjOpenSubgroup g K; have hK' := isCompact_conjOpenSubgroup g hK
    let fg := compactEquivSmoothRightLinearEquiv R₁ χ₁ g f
    have hfgK' : ∀ (x : G) (k' : K'), fg.1 (x * k'.1) = fg.1 x := fun x k' ↦ by
      rw [compactEquivSmoothRightLinearEquiv_apply, compactEquivSmoothRightLinearEquiv_apply,
        show x * k'.1 * g = (x * g) * (g⁻¹ * k'.1 * g) by group]
      exact hfK (x * g) ⟨g⁻¹ * k'.1 * g, k'.2⟩
    let J' : Finset G := J.image (· * g⁻¹)
    have hd' : ∀ y₁ ∈ J', ∀ y₂ ∈ J', y₁ ≠ y₂ → Disjoint (dcoset T K' y₁) (dcoset T K' y₂) := by
      intro y₁ hy₁ y₂ hy₂ hne
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp hy₂
      refine Set.disjoint_left.mpr fun x ⟨t₁, k₁', h1⟩ ⟨t₂, k₂', h2⟩ ↦ ?_
      have hx1 : x * g ∈ dcoset T K g₁ := ⟨t₁, ⟨g⁻¹ * k₁'.1 * g, k₁'.2⟩, by
        rw [h1]; change t₁.1 * (g₁ * g⁻¹) * k₁'.1 * g = t₁.1 * g₁ * (g⁻¹ * k₁'.1 * g); group⟩
      have hx2 : x * g ∈ dcoset T K g₂ := ⟨t₂, ⟨g⁻¹ * k₂'.1 * g, k₂'.2⟩, by
        rw [h2]; change t₂.1 * (g₂ * g⁻¹) * k₂'.1 * g = t₂.1 * g₂ * (g⁻¹ * k₂'.1 * g); group⟩
      exact Set.disjoint_left.mp (hd g₁ hg₁ g₂ hg₂ fun heq ↦ hne (by rw [heq])) hx1 hx2
    have hc' : Function.support fg.1 ⊆ ⋃ y ∈ J', dcoset T K' y := fun x hx ↦ by
      have hxf : x * g ∈ Function.support f.1 := by
        rwa [Function.mem_support, compactEquivSmoothRightLinearEquiv_apply] at hx
      obtain ⟨g₀, hg₀, t, k, hEq⟩ := Set.mem_iUnion₂.mp (hc hxf)
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ hg₀)
        ⟨t, ⟨g * k.1 * g⁻¹, by rw [mem_conjOpenSubgroup_iff]; simp [mul_assoc]⟩, by
          calc x = (x * g) * g⁻¹ := (mul_inv_cancel_right x g).symm
            _ = t.1 * (g₀ * g⁻¹) * (g * k.1 * g⁻¹) := by rw [hEq]; group⟩
    rw [hΦ_eq fg K' hK' hfgK' J' hd' hc', hΦ_eq f K hK hfK J hd hc]
    dsimp only [stageGlue]
    rw [Finset.sum_image (fun a _ b _ hEq ↦ mul_right_cancel hEq), map_sum]
    refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
    dsimp only [stageTerm]
    refine (congrArg (extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K' hK' (g₀ * g⁻¹)) ?_).trans
      (extHat_rightTranslate hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hνG₂ hFub₂ K hK g₀ g _).symm
    apply Subtype.ext
    change UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T (g₀ * g⁻¹) fg) _).1 =
      UT (mkFixedSmooth hR₁T hχT₁ hνT₁ (sliceSmooth hT_closed hR₁T g₀ f) _).1
    rw [coe_mkFixedSmooth, coe_mkFixedSmooth]
    refine congrArg (fun s ↦ UT (unitaryIndOfSmooth hχT₁ νT₁ s)) (Subtype.ext <| funext fun t ↦ ?_)
    rw [sliceSmooth_apply, compactEquivSmoothRightLinearEquiv_apply, sliceSmooth_apply]
    simp [mul_assoc]
  · let mapFix_clm : fixedSubmodule hR₁T hχT₁ hνT₁ (stabSubgroup T K g₀) →L[ℂ]
        fixedSubmodule hR₂T hχT₂ hνT₂ (stabSubgroup T K g₀) :=
      LinearIsometry.toContinuousLinearMap
        { toFun := fun u ↦ ⟨UT u.1, fun v ↦ by rw [← hUT v.1 u.1, u.2 v]⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
          norm_map' := fun u ↦ UT.norm_map u.1 }
    change UG (extHat hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK g₀ w) =
      extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀ (mapFix_clm w)
    refine smooth_induction hR₁T hχT₁ hνT₁ (isCompact_stabSubgroup hT_closed hK g₀)
      (isClosed_eq (UG.continuous.comp
          (extHat hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK g₀).continuous)
        ((extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀).continuous.comp
          mapFix_clm.continuous))
      (fun φ hφ ↦ ?_) w
    change UG (extHat hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK g₀
        (mkFixedSmooth hR₁T hχT₁ hνT₁ φ hφ)) =
      extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀
        (mapFix_clm (mkFixedSmooth hR₁T hχT₁ hνT₁ φ hφ))
    refine (congrArg UG
        (extHat_smooth hR₁T hχT₁ hνT₁ hχ₁ νG₁ hT_closed hFub₁ K hK g₀ φ hφ)).trans ?_
    refine (hUG_smooth (extSmooth hR₁T χ₁ K hK g₀ φ hφ)).trans ?_
    have hfK : ∀ (x : G) (k : K),
        (extSmooth hR₁T χ₁ K hK g₀ φ hφ).1 (x * k.1) = (extSmooth hR₁T χ₁ K hK g₀ φ hφ).1 x :=
      fun x k ↦ by
        rw [coe_extSmooth]
        by_cases hx : x ∈ dcoset T K g₀
        · obtain ⟨t, k₀, rfl⟩ := hx
          rw [mul_assoc, show k₀.1 * k.1 = (k₀ * k).1 from rfl,
            extFun_apply_mul hφ t (k₀ * k), extFun_apply_mul hφ t k₀]
        · rw [extFun_apply_of_notMem fun ⟨t, k₀, hEq⟩ ↦ hx ⟨t, k₀ * k⁻¹, by
                calc x = (x * k.1) * k.1⁻¹ := (mul_inv_cancel_right x k.1).symm
                  _ = t.1 * g₀ * (k₀ * k⁻¹).1 := by rw [hEq]; simp [mul_assoc]⟩,
            extFun_apply_of_notMem hx]
    have hcf : Function.support (extSmooth hR₁T χ₁ K hK g₀ φ hφ).1 ⊆
        ⋃ y ∈ ({g₀} : Finset G), dcoset T K y := fun x hx ↦ by
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
      by_contra hnot; apply hx; rw [coe_extSmooth]; exact extFun_apply_of_notMem hnot
    have hdisj1 : ∀ a ∈ ({g₀} : Finset G), ∀ b ∈ ({g₀} : Finset G), a ≠ b →
        Disjoint (dcoset T K a) (dcoset T K b) := fun a ha b hb hne ↦
      absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hne
    refine (hΦ_eq (extSmooth hR₁T χ₁ K hK g₀ φ hφ) K hK hfK {g₀} hdisj1 hcf).trans ?_
    refine (Finset.sum_singleton _ g₀).trans ?_
    refine congrArg (extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂ hT_closed hFub₂ K hK g₀) ?_
    apply Subtype.ext
    change UT (mkFixedSmooth hR₁T hχT₁ hνT₁
        (sliceSmooth hT_closed hR₁T g₀ (extSmooth hR₁T χ₁ K hK g₀ φ hφ)) _).1 =
      UT (mkFixedSmooth hR₁T hχT₁ hνT₁ φ hφ).1
    rw [coe_mkFixedSmooth, coe_mkFixedSmooth]
    refine congrArg (fun s ↦ UT (unitaryIndOfSmooth hχT₁ νT₁ s)) (Subtype.ext <| funext fun t ↦ ?_)
    rw [sliceSmooth_apply, coe_extSmooth]
    simpa [mul_one] using extFun_apply_mul hφ t 1

end StageGlueHelpers

end Gluing

/-! ### Mackey induction in stages for closed subgroups -/

section MackeySubgroupStages

/-- **Mackey Induction in Stages for Subgroups (under standard Lean axioms)**: for a
second-countable locally
compact Hausdorff totally disconnected unimodular topological group $G$, a closed unimodular
subgroup $T \le G$, closed subgroups $R_1, R_2 \le T$, unitary characters $\chi_1, \chi_2$, and
right-invariant quotient measures on $R_i \backslash T$ and $R_i \backslash G$, any unitary
$T$-equivalence $L^2(R_1 \backslash T, \chi_1) \simeq_T L^2(R_2 \backslash T, \chi_2)$ induces a
unitary $G$-equivalence $L^2(R_1 \backslash G, \chi_1) \simeq_G L^2(R_2 \backslash G, \chi_2)$. -/
theorem unitaryIndRep_isUnitarilyEquiv_of_subgroup
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (hG_uni : MeasureTheory.IsUnimodularGroup G)
    {T : Subgroup G} (hT_closed : IsClosed (T : Set G)) [LocallyCompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (hT_uni : MeasureTheory.IsUnimodularGroup T)
    {R₁ R₂ : Subgroup G} (hR₁T : R₁ ≤ T) (hR₂T : R₂ ≤ T)
    (hR₁_closed : IsClosed (R₁ : Set G)) (hR₂_closed : IsClosed (R₂ : Set G))
    {χ₁ : R₁ →* ℂ} {χ₂ : R₂ →* ℂ}
    (hχ₁ : IsUnitaryChar χ₁) (hχ₂ : IsUnitaryChar χ₂)
    [T2Space (Quotient (QuotientGroup.rightRel (R₁.subgroupOf T)))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (R₁.subgroupOf T)))]
    [BorelSpace (Quotient (QuotientGroup.rightRel (R₁.subgroupOf T)))]
    [T2Space (Quotient (QuotientGroup.rightRel (R₂.subgroupOf T)))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (R₂.subgroupOf T)))]
    [BorelSpace (Quotient (QuotientGroup.rightRel (R₂.subgroupOf T)))]
    [T2Space (Quotient (QuotientGroup.rightRel R₁))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R₁))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R₁))]
    [T2Space (Quotient (QuotientGroup.rightRel R₂))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R₂))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R₂))]
    {νT₁ : Measure (Quotient (QuotientGroup.rightRel (R₁.subgroupOf T)))}
    [IsFiniteMeasureOnCompacts νT₁]
    {νT₂ : Measure (Quotient (QuotientGroup.rightRel (R₂.subgroupOf T)))}
    [IsFiniteMeasureOnCompacts νT₂]
    {νG₁ : Measure (Quotient (QuotientGroup.rightRel R₁))} [IsFiniteMeasureOnCompacts νG₁]
    {νG₂ : Measure (Quotient (QuotientGroup.rightRel R₂))} [IsFiniteMeasureOnCompacts νG₂]
    (hνT₁ : HasRightInvariantQuotientMeasure (R₁.subgroupOf T) νT₁)
    (hνT₂ : HasRightInvariantQuotientMeasure (R₂.subgroupOf T) νT₂)
    (hνG₁ : HasRightInvariantQuotientMeasure R₁ νG₁)
    (hνG₂ : HasRightInvariantQuotientMeasure R₂ νG₂)
    (hχT₁ : IsUnitaryChar (χ₁.comp (Subgroup.subgroupOfEquivOfLe hR₁T).toMonoidHom))
    (hχT₂ : IsUnitaryChar (χ₂.comp (Subgroup.subgroupOfEquivOfLe hR₂T).toMonoidHom))
    (heqT : (unitaryIndRep hχT₁ hνT₁).IsUnitarilyEquiv (unitaryIndRep hχT₂ hνT₂)) :
    (unitaryIndRep hχ₁ hνG₁).IsUnitarilyEquiv (unitaryIndRep hχ₂ hνG₂) := by
  have _ : T2Space (Quotient (QuotientGroup.rightRel T)) := t2Space_rightCoset_of_isClosed hT_closed
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel T)) := borel _
  have _ : BorelSpace (Quotient (QuotientGroup.rightRel T)) := ⟨rfl⟩
  obtain ⟨νTG, _, hνTG⟩ := exists_hasRightInvariantQuotientMeasure
    ((MeasureTheory.isUnimodularGroup_iff G).mp hG_uni) T hT_closed
    ((MeasureTheory.isUnimodularGroup_iff T).mp hT_uni)
  obtain ⟨νG₁', _, hνG₁', hFub₁⟩ := exists_stageQuotientMeasure hT_closed hR₁T hνT₁ hνTG
  obtain ⟨νG₂', _, hνG₂', hFub₂⟩ := exists_stageQuotientMeasure hT_closed hR₂T hνT₂ hνTG
  obtain ⟨c₁, hc₁, hsmul₁⟩ := hasRightInvariantQuotientMeasure_eq_smul hR₁_closed hνG₁ hνG₁'
  obtain ⟨c₂, hc₂, hsmul₂⟩ := hasRightInvariantQuotientMeasure_eq_smul hR₂_closed hνG₂ hνG₂'
  refine (unitaryIndRep_isUnitarilyEquiv_of_smul hχ₁ hνG₁ hνG₁' hc₁ hsmul₁).trans
    (IsUnitarilyEquiv.trans ?_
      (unitaryIndRep_isUnitarilyEquiv_of_smul hχ₂ hνG₂ hνG₂' hc₂ hsmul₂).symm)
  obtain ⟨UT, hUT⟩ := heqT
  have hUT_symm (t : T) (v) :
      UT.symm (unitaryIndRep hχT₂ hνT₂ t v) = unitaryIndRep hχT₁ hνT₁ t (UT.symm v) :=
    UT.injective (by rw [UT.apply_symm_apply, hUT, UT.apply_symm_apply])
  obtain ⟨U₁₂, hU₁₂_eq, hU₁₂_ext⟩ := exists_stage_linearIsometry hT_closed hR₁T hR₂T hχ₂
    hχT₁ hχT₂ νG₂' hνT₁ hνT₂ hχ₁ νG₁' hνG₁' hνG₂' hFub₁ hFub₂ UT hUT
  obtain ⟨U₂₁, _, hU₂₁_ext⟩ := exists_stage_linearIsometry hT_closed hR₂T hR₁T hχ₁
    hχT₂ hχT₁ νG₁' hνT₂ hνT₁ hχ₂ νG₂' hνG₂' hνG₁' hFub₂ hFub₁ UT.symm hUT_symm
  refine ⟨LinearIsometryEquiv.ofSurjective U₁₂ fun v ↦ ⟨U₂₁ v, ?_⟩, hU₁₂_eq⟩
  have hdense₂ : DenseRange (unitaryIndOfSmooth hχ₂ νG₂') := by
    rw [DenseRange, show Set.range (unitaryIndOfSmooth hχ₂ νG₂') =
      Set.range ((↑) : UnitaryIndPre R₂ χ₂ hχ₂ νG₂' → _) by
        ext y; exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f⟩, hf⟩, fun ⟨⟨f⟩, hf⟩ ↦ ⟨f, hf⟩⟩]
    exact UniformSpace.Completion.denseRange_coe
  refine hdense₂.induction ?_ (isClosed_eq (U₁₂.continuous.comp U₂₁.continuous) continuous_id) v
  rintro _ ⟨f, rfl⟩
  obtain ⟨K, hK, hfK⟩ := exists_compact_openSubgroup_rightInv f
  obtain ⟨C, hC, hs⟩ := f.2.2.2; obtain ⟨J, hd, hc⟩ := exists_finset_dcoset_cover T K hC
  have hdecomp := smooth_extHat_decomp hT_closed hR₂T hχ₂ hχT₂ νG₂' hνT₂ hFub₂ hK hfK hd
    (hs.trans ((Set.mul_subset_mul_right hR₂T).trans hc))
  rw [hdecomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
  rw [hU₂₁_ext K hK g₀, hU₁₂_ext K hK g₀]
  refine congrArg (extHat hR₂T hχT₂ hνT₂ hχ₂ νG₂' hT_closed hFub₂ K hK g₀) ?_
  apply Subtype.ext; exact UT.apply_symm_apply _

end MackeySubgroupStages

/-! ### Base cases and sharpness (under standard Lean axioms) counterexample -/

section BaseCasesAndSharpness

/-- One-dimensional representation on $\mathbb{C}$ associated to a character
$\chi : G \to \mathbb{C}$. -/
noncomputable def scalarCharRep {G : Type*} [Group G] (χ : G →* ℂ) :
    ContRepresentation ℂ G ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ χ g • (1 : ℂ →L[ℂ] ℂ)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun z ↦ by
        change (χ (g₁ * g₂) * z) = χ g₁ * (χ g₂ * z); rw [map_mul, mul_assoc] }

/-- Definitional characterization of `scalarCharRep`. -/
lemma scalarCharRep_def {G : Type*} [Group G] (χ : G →* ℂ) (g : G) :
    scalarCharRep χ g = χ g • (1 : ℂ →L[ℂ] ℂ) := rfl

@[simp, grind =]
theorem scalarCharRep_apply {G : Type*} [Group G] (χ : G →* ℂ) (g : G) (z : ℂ) :
    scalarCharRep χ g z = χ g * z := rfl

/-- Base case (under standard Lean axioms) 1 (`R = ⊤`): for any discrete topological group $G$ and
any unitary
character $\chi : G \to \mathbb{C}$, the induced representation
$L^2(\top \backslash G, \chi)$ (with Dirac measure on the singleton quotient) is unconditionally
unitarily equivalent to the 1-dimensional character representation $\chi$. -/
theorem unitaryIndRep_top_isUnitarilyEquiv_char {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G]
    (χ : (⊤ : Subgroup G) →* ℂ) (hχ : IsUnitaryChar χ) :
    let Q := Quotient (QuotientGroup.rightRel (⊤ : Subgroup G))
    let _ : MeasurableSpace Q := borel Q
    have _ : BorelSpace Q := ⟨rfl⟩
    have _ : Subsingleton Q :=
      ⟨fun a b ↦ by
        induction a using Quotient.inductionOn' with | h x =>
        induction b using Quotient.inductionOn' with | h y =>
        exact Quotient.sound' (by rw [QuotientGroup.rightRel_apply]; exact Subgroup.mem_top _)⟩
    let ν : Measure Q := Measure.dirac (Quotient.mk'' (1 : G))
    have hν : HasRightInvariantQuotientMeasure (⊤ : Subgroup G) ν := by
      refine ⟨Measure.dirac_ne_zero, inferInstance, fun g ↦ ?_⟩
      have hm : Measurable (rightCosetMul (⊤ : Subgroup G) g) :=
        (rightCosetHomeomorph (⊤ : Subgroup G) g).continuous.measurable
      rw [Measure.map_dirac' hm]; exact congrArg Measure.dirac (Subsingleton.elim _ _)
    (unitaryIndRep hχ hν).IsUnitarilyEquiv
      (scalarCharRep (χ.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom)) := by
  intro Q _ _ _ ν hν
  let eval1 : UnitaryIndPre (⊤ : Subgroup G) χ hχ ν →ₗᵢ[ℂ] ℂ :=
    { toFun := fun x ↦ x.toFun.1 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun ⟨f⟩ ↦ by
        change ‖f.1 1‖ = ‖(⟨f⟩ : UnitaryIndPre (⊤ : Subgroup G) χ hχ ν)‖
        have hsq : ‖(⟨f⟩ : UnitaryIndPre (⊤ : Subgroup G) χ hχ ν)‖ ^ 2 = ‖f.1 1‖ ^ 2 := by
          rw [UnitaryIndPre.norm_sq_mk, integral_dirac, quotientInnerIntegrand_mk,
            mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (⟨f⟩ : UnitaryIndPre (⊤ : Subgroup G) χ hχ ν), norm_nonneg (f.1 1),
          sq_nonneg (‖(⟨f⟩ : UnitaryIndPre (⊤ : Subgroup G) χ hχ ν)‖ - ‖f.1 1‖)] }
  let U_lin : UnitaryIndSpace (⊤ : Subgroup G) χ hχ ν →ₗᵢ[ℂ] ℂ := eval1.fromCompletion
  have hU_coe (f : compactEquivSmoothSubmodule (⊤ : Subgroup G) χ) :
      U_lin (unitaryIndOfSmooth hχ ν f) = f.1 1 := eval1.fromCompletion_apply_coe ⟨f⟩
  have hsurj : Function.Surjective U_lin := fun z ↦
    ⟨unitaryIndOfSmooth hχ ν ⟨fun g ↦ χ ⟨g, Subgroup.mem_top g⟩ * z, IsLocallyConstant.of_discrete
        _,
      fun r g ↦ by
        change χ (r * ⟨g, Subgroup.mem_top g⟩) * z = χ r * (χ ⟨g, Subgroup.mem_top g⟩ * z)
        rw [map_mul, mul_assoc],
      {1}, isCompact_singleton, fun g _ ↦ ⟨g, Subgroup.mem_top g, 1, rfl, mul_one g⟩⟩,
     by rw [hU_coe]; change χ 1 * z = z; simp⟩
  let U : UnitaryIndSpace (⊤ : Subgroup G) χ hχ ν ≃ₗᵢ[ℂ] ℂ :=
    LinearIsometryEquiv.ofSurjective U_lin hsurj
  refine ⟨U, fun g v ↦ UniformSpace.Completion.induction_on v
    (isClosed_eq (U.continuous.comp (unitaryIndRep hχ hν g).continuous)
      ((scalarCharRep _ g).continuous.comp U.continuous)) fun ⟨f⟩ ↦ ?_⟩
  change U_lin (unitaryIndRep hχ hν g (unitaryIndOfSmooth hχ ν f)) =
    χ ⟨g, Subgroup.mem_top g⟩ * U_lin (unitaryIndOfSmooth hχ ν f)
  rw [unitaryIndRep_apply_smooth, hU_coe, hU_coe, compactEquivSmoothRightLinearEquiv_apply, one_mul]
  conv_lhs => rw [show g = ((⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G)) : G) * 1 from
    (mul_one g).symm]
  exact f.2.2.1 ⟨g, Subgroup.mem_top g⟩ 1

/-- Base case (under standard Lean axioms) 2 (`R = ⊥`, finite group `Multiplicative (ZMod 2)`): with
counting measure
on `⊥ \ G`, the induced representation `L^2(⊥ \ G, 1)` is unitarily equivalent to the right
regular representation on `EuclideanSpace ℂ (Multiplicative (ZMod 2))` of dimension $2$. -/
theorem unitaryIndRep_bot_zmodTwo_isUnitarilyEquiv_regular :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let Q := Quotient (QuotientGroup.rightRel (⊥ : Subgroup G))
    let _ : MeasurableSpace Q := borel Q
    have _ : DiscreteTopology G := ⟨rfl⟩
    have _ : DiscreteTopology Q :=
      discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)
    have _ : BorelSpace Q := ⟨rfl⟩
    let ν : Measure Q := Measure.count
    have hν : HasRightInvariantQuotientMeasure (⊥ : Subgroup G) ν := by
      refine ⟨fun h0 ↦ ?_, inferInstance, fun g ↦ ?_⟩
      · have := congrArg (fun m ↦ m {Quotient.mk'' (1 : G)}) h0; simp [ν] at this
      · ext s hs
        have hm : Measurable (rightCosetMul (⊥ : Subgroup G) g) :=
          (rightCosetHomeomorph (⊥ : Subgroup G) g).continuous.measurable
        rw [Measure.map_apply hm hs]
        simp only [ν, Measure.count_apply hs, Measure.count_apply (hm hs)]
        let e := (rightCosetHomeomorph (⊥ : Subgroup G) g).toEquiv
        congr 1; change (e ⁻¹' s).encard = s.encard
        rw [← e.image_symm_eq_preimage]; exact e.symm.injective.encard_image s
    (unitaryIndRep (isUnitaryChar_one (⊥ : Subgroup G)) hν).IsUnitarilyEquiv
      (ContRepresentation.ofMonoidHom
        { toFun := fun g ↦
            LinearMap.toContinuousLinearMap
              { toFun := fun (v : EuclideanSpace ℂ G) ↦
                  WithLp.toLp 2 (fun x : G ↦ v.ofLp (x * g))
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
          map_one' := by ext v x; simp
          map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun v ↦ by
            ext x; change v.ofLp (x * (g₁ * g₂)) = v.ofLp ((x * g₁) * g₂); rw [mul_assoc] }) := by
  intro G _ Q _ _ _ _ ν hν
  let R : Subgroup G := ⊥
  let χ : R →* ℂ := 1
  have hχ : IsUnitaryChar χ := isUnitaryChar_one R
  let eG : G ≃ Quotient (QuotientGroup.rightRel R) :=
    { toFun := Quotient.mk''
      invFun := Quotient.lift id fun a b hab ↦ by
        change QuotientGroup.rightRel R a b at hab
        rw [QuotientGroup.rightRel_apply, Subgroup.mem_bot] at hab
        exact (mul_inv_eq_one.mp hab).symm
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by induction q using Quotient.inductionOn' with | h _ => rfl }
  let _ : Fintype (Quotient (QuotientGroup.rightRel R)) := Fintype.ofEquiv G eG
  let toEuc : UnitaryIndPre R χ hχ ν →ₗᵢ[ℂ] EuclideanSpace ℂ G :=
    { toFun := fun x ↦ WithLp.toLp 2 x.toFun.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun ⟨f⟩ ↦ by
        change ‖WithLp.toLp 2 f.1‖ = ‖(⟨f⟩ : UnitaryIndPre R χ hχ ν)‖
        have hsq : ‖(⟨f⟩ : UnitaryIndPre R χ hχ ν)‖ ^ 2 = ‖WithLp.toLp 2 f.1‖ ^ 2 := by
          rw [UnitaryIndPre.norm_sq_mk, integral_fintype Integrable.of_finite,
            EuclideanSpace.norm_sq_eq, ← eG.sum_comp]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [show eG g = Quotient.mk'' g from rfl]
          simp only [ν, Measure.real, Measure.count_singleton, ENNReal.toReal_one,
            one_smul, quotientInnerIntegrand_mk, mul_comm (conj _), Complex.mul_conj,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (⟨f⟩ : UnitaryIndPre R χ hχ ν), norm_nonneg (WithLp.toLp 2 f.1),
          sq_nonneg (‖(⟨f⟩ : UnitaryIndPre R χ hχ ν)‖ - ‖WithLp.toLp 2 f.1‖)] }
  let U_lin : UnitaryIndSpace R χ hχ ν →ₗᵢ[ℂ] EuclideanSpace ℂ G := toEuc.fromCompletion
  have hU_coe (f : compactEquivSmoothSubmodule R χ) :
      U_lin (unitaryIndOfSmooth hχ ν f) = WithLp.toLp 2 f.1 := toEuc.fromCompletion_apply_coe ⟨f⟩
  have hsurj : Function.Surjective U_lin := fun v ↦
    ⟨unitaryIndOfSmooth hχ ν ⟨v.ofLp, IsLocallyConstant.of_discrete _,
      fun r _ ↦ by have hr : (r : G) = 1 := r.2; simp [hr, χ],
      Set.univ, isCompact_univ, fun g _ ↦ ⟨1, rfl, g, Set.mem_univ g, one_mul g⟩⟩, hU_coe _⟩
  let U : UnitaryIndSpace R χ hχ ν ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
    LinearIsometryEquiv.ofSurjective U_lin hsurj
  refine ⟨U, fun g w ↦ UniformSpace.Completion.induction_on w
    (isClosed_eq (U.continuous.comp (unitaryIndRep hχ hν g).continuous)
      ((ContRepresentation.ofMonoidHom _ g).continuous.comp U.continuous)) fun ⟨f⟩ ↦ ?_⟩
  change U_lin (unitaryIndRep hχ hν g (unitaryIndOfSmooth hχ ν f)) =
    WithLp.toLp 2 (fun x : G ↦ (U_lin (unitaryIndOfSmooth hχ ν f)).ofLp (x * g))
  rw [unitaryIndRep_apply_smooth, hU_coe, hU_coe]
  ext x; exact compactEquivSmoothRightLinearEquiv_apply _ _ _ _ _

/-- Sharpness (under standard Lean axioms) counterexample: for the non-unitary character $n \mapsto
2^n$ of
$\mathbb{Z}$, the associated scalar representation on $\mathbb{C}$ is not unitary, showing that
the unitarity hypothesis `IsUnitaryChar` in Mackey's theorem is sharp. -/
theorem not_isUnitary_nonunitaryChar_int :
    let χ : Multiplicative ℤ →* ℂ :=
      { toFun := fun g ↦ (((2 : ℝ) ^ Multiplicative.toAdd g : ℝ) : ℂ)
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by
          simp [toAdd_mul, zpow_add₀ (two_ne_zero (α := ℝ)), Complex.ofReal_mul] }
    ¬ IsUnitaryChar χ ∧ ¬ (scalarCharRep χ).IsUnitary := by
  intro χ; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.2 (Multiplicative.ofAdd (1 : ℤ)); simp [χ] at h1
  · have h1 := (ContRepresentation.isUnitary_iff_norm_map _).mp h (Multiplicative.ofAdd (1 : ℤ)) 1
    simp [χ, scalarCharRep_apply] at h1

end BaseCasesAndSharpness

end ContRepresentation
