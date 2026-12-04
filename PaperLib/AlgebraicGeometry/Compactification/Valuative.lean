module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.AlgebraicGeometry.Compactification.AffineLine
public import TauCeti.AlgebraicGeometry.Compactification.Restrict

/-!
# Valuative Centers, Boundary Escape, and Properness Criteria on Scheme Compactifications

Given a morphism of schemes `f : X ⟶ S` and a compactification `C : Compactification f`
(`X ⟶ C.Xbar ⟶ S`), every valuative commutative square `sq : ValuativeCommSq f` pushes forward
along `C.j` to an ambient valuative square `toValuativeCommSq C sq : ValuativeCommSq C.p`. Because
`C.p` is proper, `toValuativeCommSq C sq` admits a unique ambient lift
`valuativeLift C sq : Spec (.of sq.R) ⟶ C.Xbar`, whose image of the closed point
`IsLocalRing.closedPoint sq.R` defines the *valuative center* `valuativeCenter C sq : C.Xbar`.

We establish refinement functoriality, base-change compatibility, restriction compatibility over
opens `U : S.Opens` of the base (`C.restrict U`), factorization through the schematic closure
`(denseReplacement C).obj` (showing `valuativeCenter C sq ∈ closure (Set.range C.j)` without
density assumptions on `C`), the open-specialization dichotomy
`sq.commSq.HasLift ↔ valuativeCenter C sq ∈ Set.range C.j`, the resulting boundary-escape
characterization of `IsProper f`, and explicit formal-Laurent-series test curves on
`𝔸¹_K ↪ ℙ¹_K` witnessing both escape to `projectiveLine.infinity K` and interior lifting at the
origin.

## Main declarations

* `Compactification.toValuativeCommSq`: ambient valuative square over `C.p`.
* `Compactification.valuativeLiftStruct`, `Compactification.valuativeLift`:
  unique ambient valuative lift `Spec (.of sq.R) ⟶ C.Xbar`.
* `Compactification.valuativeCenter`: image of `IsLocalRing.closedPoint sq.R` in `C.Xbar`.
* `Compactification.valuativeLift_comp_hom`, `Compactification.hom_valuativeCenter`:
  functoriality along refinement morphisms `C ⟶ D`.
* `Compactification.denseReplacement_valuativeLift_comp_imageι`,
  `Compactification.valuativeCenter_mem_closure_range_j`: factorization through dense
  replacement and membership of valuative centers in `closure (Set.range C.j)`.
* `Compactification.baseChangeValuativeCommSq`,
  `Compactification.baseChange_valuativeLift_comp_fst`,
  `Compactification.restrictValuativeCommSq`,
  `Compactification.restrict_valuativeLift_comp_ι`: compatibility with arbitrary base change
  and restriction over opens of the base.
* `Compactification.hasLift_iff_valuativeCenter_mem_range_j`,
  `Compactification.liftOfValuativeCenterMem`: valuative boundary dichotomy and explicit
  source lift.
* `Compactification.isProper_iff_forall_valuativeCenter_mem_range_j`,
  `Compactification.not_isProper_iff_exists_valuativeCenter_notMem_range_j`,
  `DenseCompactification.isProper_iff_forall_valuativeCenter_mem_range_j`: properness
  and boundary-escape criteria.
* `Compactification.affineLineInfinityValuativeSq`,
  `Compactification.affineLineOriginValuativeSq`,
  `Compactification.valuativeCenter_affineLineInfinityValuativeSq`,
  `Compactification.valuativeCenter_affineLineOrigin_ne_infinity`,
  `Compactification.nontrivial_projectiveLine_denseCompactification_Xbar`: concrete
  `K⟦X⟧`/`K⸨X⸩` test curves on `𝔸¹_K ↪ ℙ¹_K` and non-vacuity witnesses.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped PowerSeries LaurentSeries

universe u

namespace Compactification

open TauCeti.Compactification

section General

variable {X S T : Scheme.{u}} {f : X ⟶ S}

/-- Push a valuative commutative square over `f` forward along `C.j` to an ambient valuative
square over the proper morphism `C.p`. -/
@[expose, implicit_reducible]
noncomputable def toValuativeCommSq (C : Compactification f) (sq : ValuativeCommSq f) :
    ValuativeCommSq C.p where
  R := sq.R
  K := sq.K
  i₁ := sq.i₁ ≫ C.j
  i₂ := sq.i₂
  commSq := ⟨by rw [Category.assoc, C.obj.ι_π, sq.commSq.w]⟩

/-- Definitional unfolding of `toValuativeCommSq C sq`. -/
theorem toValuativeCommSq_def (C : Compactification f) (sq : ValuativeCommSq f) :
    toValuativeCommSq C sq =
      { R := sq.R
        K := sq.K
        i₁ := sq.i₁ ≫ C.j
        i₂ := sq.i₂
        commSq := ⟨by rw [Category.assoc, C.obj.ι_π, sq.commSq.w]⟩ } :=
  rfl

/-- The valuation ring of `toValuativeCommSq C sq` is `sq.R`. -/
@[simp, grind =]
theorem toValuativeCommSq_R (C : Compactification f) (sq : ValuativeCommSq f) :
    (toValuativeCommSq C sq).R = sq.R :=
  rfl

/-- The fraction field of `toValuativeCommSq C sq` is `sq.K`. -/
@[simp, grind =]
theorem toValuativeCommSq_K (C : Compactification f) (sq : ValuativeCommSq f) :
    (toValuativeCommSq C sq).K = sq.K :=
  rfl

/-- The top morphism of `toValuativeCommSq C sq` is `sq.i₁ ≫ C.j`. -/
@[simp, grind =]
theorem toValuativeCommSq_i₁ (C : Compactification f) (sq : ValuativeCommSq f) :
    (toValuativeCommSq C sq).i₁ = sq.i₁ ≫ C.j :=
  rfl

/-- The bottom morphism of `toValuativeCommSq C sq` is `sq.i₂`. -/
@[simp, grind =]
theorem toValuativeCommSq_i₂ (C : Compactification f) (sq : ValuativeCommSq f) :
    (toValuativeCommSq C sq).i₂ = sq.i₂ :=
  rfl

private theorem valuativeCriterion_p (C : Compactification f) : ValuativeCriterion C.p := by
  have hp : IsProper C.p := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  exact hp.1.1.1

/-- Unique `CommSq.LiftStruct` for the ambient valuative square `toValuativeCommSq C sq` supplied
by the valuative criterion for the proper morphism `C.p`. -/
noncomputable def valuativeLiftStruct (C : Compactification f) (sq : ValuativeCommSq f) :
    (toValuativeCommSq C sq).commSq.LiftStruct :=
  (valuativeCriterion_p C (toValuativeCommSq C sq)).some.default

/-- The lift structure of an ambient valuative square over `C.p` is unique. -/
instance subsingleton_toValuativeCommSq_liftStruct (C : Compactification f)
    (sq : ValuativeCommSq f) : Subsingleton (toValuativeCommSq C sq).commSq.LiftStruct :=
  ⟨fun a b ↦ by
    have hU := (valuativeCriterion_p C (toValuativeCommSq C sq)).some
    exact (hU.uniq a).trans (hU.uniq b).symm⟩

/-- Unique ambient valuative lift `Spec (.of sq.R) ⟶ C.Xbar` extending `sq.i₁ ≫ C.j` over
`sq.i₂`. -/
@[expose]
noncomputable def valuativeLift (C : Compactification f) (sq : ValuativeCommSq f) :
    Spec (.of sq.R) ⟶ C.Xbar :=
  (valuativeLiftStruct C sq).l

/-- Definitional unfolding of `valuativeLift C sq` as `(valuativeLiftStruct C sq).l`. -/
theorem valuativeLift_def (C : Compactification f) (sq : ValuativeCommSq f) :
    valuativeLift C sq = (valuativeLiftStruct C sq).l :=
  rfl

/-- The underlying diagonal morphism of `valuativeLiftStruct C sq` is `valuativeLift C sq`. -/
@[simp, grind =]
theorem valuativeLiftStruct_l (C : Compactification f) (sq : ValuativeCommSq f) :
    (valuativeLiftStruct C sq).l = valuativeLift C sq :=
  rfl

/-- Upper-left triangle for the ambient valuative lift `valuativeLift C sq`. -/
@[reassoc (attr := simp)]
theorem specMap_comp_valuativeLift (C : Compactification f) (sq : ValuativeCommSq f) :
    Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ valuativeLift C sq = sq.i₁ ≫ C.j :=
  (valuativeLiftStruct C sq).fac_left

/-- Lower-right triangle for the ambient valuative lift `valuativeLift C sq`. -/
@[reassoc (attr := simp)]
theorem valuativeLift_comp_p (C : Compactification f) (sq : ValuativeCommSq f) :
    valuativeLift C sq ≫ C.p = sq.i₂ :=
  (valuativeLiftStruct C sq).fac_right

/-- Any morphism `Spec (.of sq.R) ⟶ C.Xbar` compatible with `sq.i₁ ≫ C.j` and `sq.i₂` equals
`valuativeLift C sq`. -/
theorem eq_valuativeLift (C : Compactification f) (sq : ValuativeCommSq f)
    {l : Spec (.of sq.R) ⟶ C.Xbar}
    (hl₁ : Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ l = sq.i₁ ≫ C.j)
    (hl₂ : l ≫ C.p = sq.i₂) :
    l = valuativeLift C sq := by
  let s : (toValuativeCommSq C sq).commSq.LiftStruct := ⟨l, hl₁, hl₂⟩
  exact congrArg CommSq.LiftStruct.l
    (Subsingleton.elim s (valuativeLiftStruct C sq))

/-- Existence and uniqueness of the ambient valuative lift in `C.Xbar`. -/
theorem existsUnique_valuativeLift (C : Compactification f) (sq : ValuativeCommSq f) :
    ∃! l : Spec (.of sq.R) ⟶ C.Xbar,
      Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ l = sq.i₁ ≫ C.j ∧ l ≫ C.p = sq.i₂ :=
  ⟨valuativeLift C sq, ⟨specMap_comp_valuativeLift C sq, valuativeLift_comp_p C sq⟩,
    fun _ ⟨hl₁, hl₂⟩ ↦ eq_valuativeLift C sq hl₁ hl₂⟩

/-- The valuative center of `sq` in `C`: the image in `C.Xbar` of the unique closed point of
`Spec (.of sq.R)` under the ambient valuative lift. -/
@[expose]
noncomputable def valuativeCenter (C : Compactification f) (sq : ValuativeCommSq f) : C.Xbar :=
  valuativeLift C sq (IsLocalRing.closedPoint sq.R)

/-- Definitional unfolding of `valuativeCenter C sq`. -/
theorem valuativeCenter_def (C : Compactification f) (sq : ValuativeCommSq f) :
    valuativeCenter C sq = valuativeLift C sq (IsLocalRing.closedPoint sq.R) :=
  rfl

/-- Evaluating any morphism equal to `valuativeLift C sq` at a point representing
`IsLocalRing.closedPoint sq.R` computes `valuativeCenter C sq`. -/
theorem valuativeCenter_eq_apply (C : Compactification f) (sq : ValuativeCommSq f)
    {l : Spec (.of sq.R) ⟶ C.Xbar} (hl : valuativeLift C sq = l)
    (x₀ : Spec (.of sq.R)) (hx₀ : (x₀ : PrimeSpectrum sq.R) = IsLocalRing.closedPoint sq.R) :
    valuativeCenter C sq = l x₀ := by
  rw [valuativeCenter_def, hl, ← hx₀]

/-- The structure morphism `C.p` maps `valuativeCenter C sq` to the image of the closed point of
`Spec (.of sq.R)` under `sq.i₂`. -/
@[simp, grind =]
theorem p_valuativeCenter (C : Compactification f) (sq : ValuativeCommSq f) :
    C.p (valuativeCenter C sq) = sq.i₂ (IsLocalRing.closedPoint sq.R) :=
  (Scheme.Hom.comp_apply (valuativeLift C sq) C.p _).symm.trans <|
    congr($(valuativeLift_comp_p C sq) _)

/-- Refinement functoriality of ambient valuative lifts: composing `valuativeLift C sq` with any
refinement `φ : C ⟶ D` yields `valuativeLift D sq`. -/
@[reassoc (attr := simp)]
theorem valuativeLift_comp_hom {C D : Compactification f} (φ : C ⟶ D) (sq : ValuativeCommSq f) :
    valuativeLift C sq ≫ φ.hom.h = valuativeLift D sq := by
  apply eq_valuativeLift D sq
  · rw [specMap_comp_valuativeLift_assoc, φ.hom.ι_h]
  · rw [Category.assoc, φ.hom.h_π, valuativeLift_comp_p]

/-- Refinement functoriality of valuative centers: any refinement `φ : C ⟶ D` maps
`valuativeCenter C sq` to `valuativeCenter D sq`. -/
@[simp, grind =]
theorem hom_valuativeCenter {C D : Compactification f} (φ : C ⟶ D) (sq : ValuativeCommSq f) :
    φ.hom.h (valuativeCenter C sq) = valuativeCenter D sq :=
  (Scheme.Hom.comp_apply (valuativeLift C sq) φ.hom.h _).symm.trans <|
    congr($(valuativeLift_comp_hom φ sq) _)

/-- Even when `C` is not schematically dense, its ambient valuative lift factors through the
scheme-theoretic image `(denseReplacement C).obj.Xbar = C.j.image` via `C.j.imageι`. -/
@[reassoc (attr := simp)]
theorem denseReplacement_valuativeLift_comp_imageι (C : Compactification f)
    (sq : ValuativeCommSq f) :
    valuativeLift (denseReplacement C).obj sq ≫ C.j.imageι = valuativeLift C sq := by
  simpa using valuativeLift_comp_hom (denseReplacementMap C) sq

/-- The canonical closed immersion `C.j.imageι` maps the valuative center in
`(denseReplacement C).obj` to `valuativeCenter C sq`. -/
@[simp, grind =]
theorem imageι_denseReplacement_valuativeCenter (C : Compactification f)
    (sq : ValuativeCommSq f) :
    C.j.imageι (valuativeCenter (denseReplacement C).obj sq) = valuativeCenter C sq := by
  simpa using hom_valuativeCenter (denseReplacementMap C) sq

/-- Every valuative center in an arbitrary compactification `C` belongs to the Zariski closure
`closure (Set.range C.j)` of the interior. -/
theorem valuativeCenter_mem_closure_range_j (C : Compactification f) (sq : ValuativeCommSq f) :
    valuativeCenter C sq ∈ closure (Set.range C.j) := by
  rw [← imageι_denseReplacement_valuativeCenter C sq, ← Scheme.Hom.support_ker C.j]
  exact C.j.imageι.range_subset_ker_support.trans
    (by rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]) ⟨_, rfl⟩

/-- Push a valuative square over `pullback.snd f g` forward along `pullback.fst f g` and `g` to a
valuative square over `f`. -/
@[expose, implicit_reducible]
noncomputable def baseChangeValuativeCommSq (g : T ⟶ S) (sq : ValuativeCommSq (pullback.snd f g)) :
    ValuativeCommSq f where
  R := sq.R
  K := sq.K
  i₁ := sq.i₁ ≫ pullback.fst f g
  i₂ := sq.i₂ ≫ g
  commSq := ⟨by rw [Category.assoc, pullback.condition, reassoc_of% sq.commSq.w]⟩

/-- Definitional unfolding of `baseChangeValuativeCommSq g sq`. -/
theorem baseChangeValuativeCommSq_def (g : T ⟶ S) (sq : ValuativeCommSq (pullback.snd f g)) :
    baseChangeValuativeCommSq g sq =
      { R := sq.R
        K := sq.K
        i₁ := sq.i₁ ≫ pullback.fst f g
        i₂ := sq.i₂ ≫ g
        commSq := ⟨by rw [Category.assoc, pullback.condition, reassoc_of% sq.commSq.w]⟩ } :=
  rfl

/-- The valuation ring of `baseChangeValuativeCommSq g sq` is `sq.R`. -/
@[simp, grind =]
theorem baseChangeValuativeCommSq_R (g : T ⟶ S) (sq : ValuativeCommSq (pullback.snd f g)) :
    (baseChangeValuativeCommSq g sq).R = sq.R :=
  rfl

/-- The fraction field of `baseChangeValuativeCommSq g sq` is `sq.K`. -/
@[simp, grind =]
theorem baseChangeValuativeCommSq_K (g : T ⟶ S) (sq : ValuativeCommSq (pullback.snd f g)) :
    (baseChangeValuativeCommSq g sq).K = sq.K :=
  rfl

/-- The top morphism of `baseChangeValuativeCommSq g sq` is `sq.i₁ ≫ pullback.fst f g`. -/
@[simp, grind =]
theorem baseChangeValuativeCommSq_i₁ (g : T ⟶ S) (sq : ValuativeCommSq (pullback.snd f g)) :
    (baseChangeValuativeCommSq g sq).i₁ = sq.i₁ ≫ pullback.fst f g :=
  rfl

/-- The bottom morphism of `baseChangeValuativeCommSq g sq` is `sq.i₂ ≫ g`. -/
@[simp, grind =]
theorem baseChangeValuativeCommSq_i₂ (g : T ⟶ S) (sq : ValuativeCommSq (pullback.snd f g)) :
    (baseChangeValuativeCommSq g sq).i₂ = sq.i₂ ≫ g :=
  rfl

/-- Base-change compatibility of ambient valuative lifts: projecting the ambient lift on
`C.baseChange g` to `C.Xbar` recovers the ambient lift of the pushed-forward valuative square. -/
@[reassoc (attr := simp)]
theorem baseChange_valuativeLift_comp_fst (C : Compactification f) (g : T ⟶ S)
    (sq : ValuativeCommSq (pullback.snd f g)) :
    valuativeLift (C.baseChange g) sq ≫ pullback.fst C.p g =
      valuativeLift C (baseChangeValuativeCommSq g sq) := by
  apply eq_valuativeLift C (baseChangeValuativeCommSq g sq)
  · dsimp only [baseChangeValuativeCommSq]
    rw [specMap_comp_valuativeLift_assoc, baseChange_j_fst, Category.assoc]
  · dsimp only [baseChangeValuativeCommSq]
    rw [Category.assoc, pullback.condition, ← baseChange_p C g, valuativeLift_comp_p_assoc]

/-- Base-change compatibility of valuative centers: `pullback.fst C.p g` maps the valuative center
in `C.baseChange g` to the valuative center of `baseChangeValuativeCommSq g sq` in `C`. -/
@[simp, grind =]
theorem fst_baseChange_valuativeCenter (C : Compactification f) (g : T ⟶ S)
    (sq : ValuativeCommSq (pullback.snd f g)) :
    pullback.fst C.p g (valuativeCenter (C.baseChange g) sq) =
      valuativeCenter C (baseChangeValuativeCommSq g sq) :=
  (Scheme.Hom.comp_apply (valuativeLift (C.baseChange g) sq) (pullback.fst C.p g) _).symm.trans <|
    congr($(baseChange_valuativeLift_comp_fst C g sq) _)

/-- Push a valuative square over the open restriction `f ∣_ U` forward along `(f ⁻¹ᵁ U).ι` and
`U.ι` to a valuative square over `f`. -/
@[expose, implicit_reducible]
noncomputable def restrictValuativeCommSq (U : S.Opens) (sq : ValuativeCommSq (f ∣_ U)) :
    ValuativeCommSq f where
  R := sq.R
  K := sq.K
  i₁ := sq.i₁ ≫ (f ⁻¹ᵁ U).ι
  i₂ := sq.i₂ ≫ U.ι
  commSq := ⟨by rw [Category.assoc, ← morphismRestrict_ι, reassoc_of% sq.commSq.w]⟩

/-- Definitional unfolding of `restrictValuativeCommSq U sq`. -/
theorem restrictValuativeCommSq_def (U : S.Opens) (sq : ValuativeCommSq (f ∣_ U)) :
    restrictValuativeCommSq U sq =
      { R := sq.R
        K := sq.K
        i₁ := sq.i₁ ≫ (f ⁻¹ᵁ U).ι
        i₂ := sq.i₂ ≫ U.ι
        commSq := ⟨by rw [Category.assoc, ← morphismRestrict_ι, reassoc_of% sq.commSq.w]⟩ } :=
  rfl

/-- The valuation ring of `restrictValuativeCommSq U sq` is `sq.R`. -/
@[simp, grind =]
theorem restrictValuativeCommSq_R (U : S.Opens) (sq : ValuativeCommSq (f ∣_ U)) :
    (restrictValuativeCommSq U sq).R = sq.R :=
  rfl

/-- The fraction field of `restrictValuativeCommSq U sq` is `sq.K`. -/
@[simp, grind =]
theorem restrictValuativeCommSq_K (U : S.Opens) (sq : ValuativeCommSq (f ∣_ U)) :
    (restrictValuativeCommSq U sq).K = sq.K :=
  rfl

/-- The top morphism of `restrictValuativeCommSq U sq` is `sq.i₁ ≫ (f ⁻¹ᵁ U).ι`. -/
@[simp, grind =]
theorem restrictValuativeCommSq_i₁ (U : S.Opens) (sq : ValuativeCommSq (f ∣_ U)) :
    (restrictValuativeCommSq U sq).i₁ = sq.i₁ ≫ (f ⁻¹ᵁ U).ι :=
  rfl

/-- The bottom morphism of `restrictValuativeCommSq U sq` is `sq.i₂ ≫ U.ι`. -/
@[simp, grind =]
theorem restrictValuativeCommSq_i₂ (U : S.Opens) (sq : ValuativeCommSq (f ∣_ U)) :
    (restrictValuativeCommSq U sq).i₂ = sq.i₂ ≫ U.ι :=
  rfl

/-- Restriction compatibility of ambient valuative lifts: composing the ambient lift on
`C.restrict U` with `(C.p ⁻¹ᵁ U).ι` recovers the ambient lift of the pushed-forward square. -/
@[reassoc (attr := simp)]
theorem restrict_valuativeLift_comp_ι (C : Compactification f) (U : S.Opens)
    (sq : ValuativeCommSq (f ∣_ U)) :
    valuativeLift (C.restrict U) sq ≫ (C.p ⁻¹ᵁ U).ι =
      valuativeLift C (restrictValuativeCommSq U sq) := by
  apply eq_valuativeLift C (restrictValuativeCommSq U sq)
  · dsimp only [restrictValuativeCommSq]
    rw [specMap_comp_valuativeLift_assoc, ← (isPullback_restrict_j U C).w, Category.assoc]
  · dsimp only [restrictValuativeCommSq]
    rw [Category.assoc, ← morphismRestrict_ι C.p U, ← restrict_p U C, valuativeLift_comp_p_assoc]

/-- Restriction compatibility of valuative centers: `(C.p ⁻¹ᵁ U).ι` maps the valuative center in
`C.restrict U` to the valuative center of `restrictValuativeCommSq U sq` in `C`. -/
@[simp, grind =]
theorem ι_restrict_valuativeCenter (C : Compactification f) (U : S.Opens)
    (sq : ValuativeCommSq (f ∣_ U)) :
    (C.p ⁻¹ᵁ U).ι (valuativeCenter (C.restrict U) sq) =
      valuativeCenter C (restrictValuativeCommSq U sq) :=
  (Scheme.Hom.comp_apply (valuativeLift (C.restrict U) sq) (C.p ⁻¹ᵁ U).ι _).symm.trans <|
    congr($(restrict_valuativeLift_comp_ι C U sq) _)

/-- When `f` is proper, the ambient valuative lift in the identity compactification `identity f`
directly lifts `sq.commSq` to `X`. -/
@[reassoc]
theorem specMap_comp_identity_valuativeLift [IsProper f] (sq : ValuativeCommSq f) :
    Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫
        valuativeLift (identity f) sq = sq.i₁ := by
  simp

/-- When `f` is proper, the ambient valuative lift in `identity f` composes with `f` to `sq.i₂`. -/
@[reassoc (attr := simp)]
theorem identity_valuativeLift_comp_f [IsProper f] (sq : ValuativeCommSq f) :
    valuativeLift (identity f) sq ≫ f = sq.i₂ :=
  valuativeLift_comp_p (identity f) sq

/-- When `f` is proper, composing the identity valuative lift with `C.j` recovers
`valuativeLift C sq` for every compactification `C` of `f`. -/
@[reassoc (attr := simp)]
theorem identity_valuativeLift_comp_j [IsProper f] (C : Compactification f)
    (sq : ValuativeCommSq f) :
    valuativeLift (identity f) sq ≫ C.j = valuativeLift C sq := by
  simpa using valuativeLift_comp_hom ((isInitialIdentity f).to C) sq

/-- When `f` is proper, `C.j` maps the valuative center in `identity f` to `valuativeCenter C sq`.
-/
@[simp, grind =]
theorem j_identity_valuativeCenter [IsProper f] (C : Compactification f)
    (sq : ValuativeCommSq f) :
    C.j (valuativeCenter (identity f) sq) = valuativeCenter C sq := by
  simpa using hom_valuativeCenter ((isInitialIdentity f).to C) sq

/-! ### Valuative boundary dichotomy and properness criteria -/

/-- Because `C` shows `f` is separated, a valuative square over `f` has at most one lift. -/
theorem subsingleton_liftStruct (C : Compactification f) (sq : ValuativeCommSq f) :
    Subsingleton sq.commSq.LiftStruct :=
  have := C.isSeparated
  IsSeparated.valuativeCriterion f sq

/-- Whenever the valuative center of `sq` lies in `Set.range C.j`, the entire image of the ambient
valuative lift `valuativeLift C sq` lies in `Set.range C.j`. -/
theorem range_valuativeLift_subset_range_j_of_mem (C : Compactification f)
    (sq : ValuativeCommSq f) (h : valuativeCenter C sq ∈ Set.range C.j) :
    Set.range (valuativeLift C sq) ⊆ Set.range C.j := by
  rintro _ ⟨x, rfl⟩
  have hopen : IsOpen ((valuativeLift C sq) ⁻¹' Set.range C.j) :=
    C.j.isOpenEmbedding.isOpen_range.preimage (valuativeLift C sq).continuous
  exact (IsLocalRing.specializes_closedPoint (x : PrimeSpectrum sq.R)).mem_open hopen h

/-- Explicit lift `Spec (.of sq.R) ⟶ X` of a valuative square `sq` when its valuative center
`valuativeCenter C sq` belongs to the interior `Set.range C.j`. -/
@[expose]
noncomputable def liftOfValuativeCenterMem (C : Compactification f) (sq : ValuativeCommSq f)
    (h : valuativeCenter C sq ∈ Set.range C.j) : Spec (.of sq.R) ⟶ X :=
  IsOpenImmersion.lift C.j (valuativeLift C sq) (range_valuativeLift_subset_range_j_of_mem C sq h)

/-- Definitional unfolding of `liftOfValuativeCenterMem C sq h`. -/
theorem liftOfValuativeCenterMem_def (C : Compactification f) (sq : ValuativeCommSq f)
    (h : valuativeCenter C sq ∈ Set.range C.j) :
    liftOfValuativeCenterMem C sq h =
      IsOpenImmersion.lift C.j (valuativeLift C sq)
        (range_valuativeLift_subset_range_j_of_mem C sq h) :=
  rfl

/-- Composing `liftOfValuativeCenterMem C sq h` with `C.j` recovers the ambient valuative lift
`valuativeLift C sq`. -/
@[reassoc (attr := simp)]
theorem liftOfValuativeCenterMem_comp_j (C : Compactification f) (sq : ValuativeCommSq f)
    (h : valuativeCenter C sq ∈ Set.range C.j) :
    liftOfValuativeCenterMem C sq h ≫ C.j = valuativeLift C sq :=
  IsOpenImmersion.lift_fac _ _ _

/-- Upper-left triangle for the interior lift `liftOfValuativeCenterMem C sq h`. -/
@[reassoc (attr := simp)]
theorem specMap_comp_liftOfValuativeCenterMem (C : Compactification f) (sq : ValuativeCommSq f)
    (h : valuativeCenter C sq ∈ Set.range C.j) :
    Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ liftOfValuativeCenterMem C sq h =
      sq.i₁ := by
  rw [← cancel_mono C.j, Category.assoc, liftOfValuativeCenterMem_comp_j,
    specMap_comp_valuativeLift]

/-- Lower-right triangle for the interior lift `liftOfValuativeCenterMem C sq h`. -/
@[reassoc (attr := simp)]
theorem liftOfValuativeCenterMem_comp_f (C : Compactification f) (sq : ValuativeCommSq f)
    (h : valuativeCenter C sq ∈ Set.range C.j) :
    liftOfValuativeCenterMem C sq h ≫ f = sq.i₂ := by
  calc
    liftOfValuativeCenterMem C sq h ≫ f = liftOfValuativeCenterMem C sq h ≫ C.j ≫ C.p := by
      rw [C.obj.ι_π]
    _ = sq.i₂ := by
      rw [liftOfValuativeCenterMem_comp_j_assoc, valuativeLift_comp_p]

/-- Any lift of `sq` into `X` composes with `C.j` to `valuativeLift C sq`. -/
theorem comp_j_eq_valuativeLift_of_lift (C : Compactification f) (sq : ValuativeCommSq f)
    {l : Spec (.of sq.R) ⟶ X}
    (hl₁ : Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ l = sq.i₁)
    (hl₂ : l ≫ f = sq.i₂) :
    l ≫ C.j = valuativeLift C sq :=
  eq_valuativeLift C sq (by rw [← Category.assoc, hl₁])
    (by rw [Category.assoc, C.obj.ι_π, hl₂])

/-- Uniqueness of the source lift when `valuativeCenter C sq ∈ Set.range C.j`. -/
theorem eq_liftOfValuativeCenterMem (C : Compactification f) (sq : ValuativeCommSq f)
    (h : valuativeCenter C sq ∈ Set.range C.j) {l : Spec (.of sq.R) ⟶ X}
    (hl₁ : Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ l = sq.i₁)
    (hl₂ : l ≫ f = sq.i₂) :
    l = liftOfValuativeCenterMem C sq h := by
  rw [← cancel_mono C.j, liftOfValuativeCenterMem_comp_j]
  exact comp_j_eq_valuativeLift_of_lift C sq hl₁ hl₂

/-- **Valuative boundary dichotomy**: a valuative square `sq` over `f` lifts to `X` if and only if
its valuative center in `C` belongs to the interior `Set.range C.j`. -/
theorem hasLift_iff_valuativeCenter_mem_range_j (C : Compactification f) (sq : ValuativeCommSq f) :
    sq.commSq.HasLift ↔ valuativeCenter C sq ∈ Set.range C.j := by
  refine ⟨fun ⟨⟨s⟩⟩ ↦ ?_, fun h ↦
    ⟨⟨⟨liftOfValuativeCenterMem C sq h, specMap_comp_liftOfValuativeCenterMem C sq h,
      liftOfValuativeCenterMem_comp_f C sq h⟩⟩⟩⟩
  have hs := comp_j_eq_valuativeLift_of_lift C sq s.fac_left s.fac_right
  refine ⟨s.l (IsLocalRing.closedPoint sq.R), ?_⟩
  exact (Scheme.Hom.comp_apply s.l C.j _).symm.trans congr($hs _)

/-- Boundary formulation of the valuative dichotomy: `sq` lifts to `X` if and only if its valuative
center does not lie in the boundary `(Set.range C.j)ᶜ`. -/
theorem hasLift_iff_valuativeCenter_notMem_compl_range_j (C : Compactification f)
    (sq : ValuativeCommSq f) :
    sq.commSq.HasLift ↔ valuativeCenter C sq ∉ (Set.range C.j)ᶜ := by
  rw [hasLift_iff_valuativeCenter_mem_range_j, Set.mem_compl_iff, not_not]

/-- **Boundary escape criterion for properness**: in the presence of a compactification `C` of `f`,
`f` is proper if and only if every valuative square over `f` has valuative center in
`Set.range C.j`. -/
theorem isProper_iff_forall_valuativeCenter_mem_range_j (C : Compactification f) :
    IsProper f ↔ ∀ sq : ValuativeCommSq f, valuativeCenter C sq ∈ Set.range C.j := by
  have := C.isSeparated
  have := C.quasiCompact
  have := C.locallyOfFiniteType
  refine ⟨fun _ sq ↦ (hasLift_iff_valuativeCenter_mem_range_j C sq).mp ?_, fun h ↦ ?_⟩
  · have hvc : ValuativeCriterion f := by
      have hp : IsProper f := inferInstance
      rw [IsProper.eq_valuativeCriterion] at hp
      exact hp.1.1.1
    exact hvc.existence sq
  · refine IsProper.of_valuativeCriterion f (ValuativeCriterion.iff.mpr ⟨?_, ?_⟩)
    · exact fun sq ↦ (hasLift_iff_valuativeCenter_mem_range_j C sq).mpr (h sq)
    · exact IsSeparated.valuativeCriterion f

/-- Contrapositive escape characterization: `f` fails to be proper if and only if there exists a
valuative test square whose valuative center escapes to `(Set.range C.j)ᶜ`. -/
theorem not_isProper_iff_exists_valuativeCenter_notMem_range_j (C : Compactification f) :
    ¬ IsProper f ↔ ∃ sq : ValuativeCommSq f, valuativeCenter C sq ∉ Set.range C.j := by
  rw [isProper_iff_forall_valuativeCenter_mem_range_j C]
  push Not
  rfl

end General

/-! ### Concrete Laurent-series test curves on `𝔸¹_K ↪ ℙ¹_K` -/

section AffineLine

open Polynomial TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

/-- Ring homomorphism `K[X] →+* K⸨X⸩` sending the polynomial indeterminate `X` to `t⁻¹`, i.e.,
`(algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X)⁻¹`. -/
@[expose, implicit_reducible]
noncomputable def affineLineInfinityRingHom (K : Type u) [Field K] :
    K[X] →+* K⸨X⸩ :=
  (Polynomial.aeval (R := K) (A := K⸨X⸩)
    ((algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X)⁻¹)).toRingHom

/-- Definitional unfolding of `affineLineInfinityRingHom K`. -/
theorem affineLineInfinityRingHom_def (K : Type u) [Field K] :
    affineLineInfinityRingHom K =
      (Polynomial.aeval (R := K) (A := K⸨X⸩)
        ((algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X)⁻¹)).toRingHom :=
  rfl

/-- `affineLineInfinityRingHom K` sends `Polynomial.X` to `(algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X)⁻¹`.
-/
@[simp, grind =]
theorem affineLineInfinityRingHom_X (K : Type u) [Field K] :
    affineLineInfinityRingHom K Polynomial.X = (algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X)⁻¹ := by
  simp [affineLineInfinityRingHom_def]

/-- `affineLineInfinityRingHom K` acts as the canonical scalar map on constants `Polynomial.C c`.
-/
@[simp, grind =]
theorem affineLineInfinityRingHom_C (K : Type u) [Field K] (c : K) :
    affineLineInfinityRingHom K (Polynomial.C c) =
      algebraMap K⟦X⟧ K⸨X⸩ (algebraMap K K⟦X⟧ c) := by
  rw [affineLineInfinityRingHom_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← Polynomial.algebraMap_eq, AlgHom.commutes]
  rfl

/-- Formal-Laurent-series valuative test square over `𝔸¹_K ⟶ Spec K` sending the coordinate `X` to
`t⁻¹ ∈ K⸨X⸩` over `K ↪ K⟦X⟧`. -/
@[expose, implicit_reducible]
noncomputable def affineLineInfinityValuativeSq (K : Type u) [Field K] :
    ValuativeCommSq (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))) where
  R := K⟦X⟧
  K := K⸨X⸩
  i₁ := Spec.map (CommRingCat.ofHom (affineLineInfinityRingHom K))
  i₂ := Spec.map (CommRingCat.ofHom (algebraMap K K⟦X⟧))
  commSq := ⟨by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp [Polynomial.algebraMap_eq]⟩

/-- Definitional unfolding of `affineLineInfinityValuativeSq K`. -/
theorem affineLineInfinityValuativeSq_def (K : Type u) [Field K] :
    affineLineInfinityValuativeSq K =
      { R := K⟦X⟧
        K := K⸨X⸩
        i₁ := Spec.map (CommRingCat.ofHom (affineLineInfinityRingHom K))
        i₂ := Spec.map (CommRingCat.ofHom (algebraMap K K⟦X⟧))
        commSq := ⟨by
          rw [← Spec.map_comp, ← Spec.map_comp]
          congr 1
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro c
          simp [Polynomial.algebraMap_eq]⟩ } :=
  rfl

/-- The valuation ring of `affineLineInfinityValuativeSq K` is `K⟦X⟧`. -/
@[simp, grind =]
theorem affineLineInfinityValuativeSq_R (K : Type u) [Field K] :
    (affineLineInfinityValuativeSq K).R = K⟦X⟧ :=
  rfl

/-- The fraction field of `affineLineInfinityValuativeSq K` is `K⸨X⸩`. -/
@[simp, grind =]
theorem affineLineInfinityValuativeSq_K (K : Type u) [Field K] :
    (affineLineInfinityValuativeSq K).K = K⸨X⸩ :=
  rfl

/-- The top morphism of `affineLineInfinityValuativeSq K` is induced by
`affineLineInfinityRingHom K`. -/
@[simp, grind =]
theorem affineLineInfinityValuativeSq_i₁ (K : Type u) [Field K] :
    (affineLineInfinityValuativeSq K).i₁ =
      Spec.map (CommRingCat.ofHom (affineLineInfinityRingHom K)) :=
  rfl

/-- The bottom morphism of `affineLineInfinityValuativeSq K` is induced by `algebraMap K K⟦X⟧`. -/
@[simp, grind =]
theorem affineLineInfinityValuativeSq_i₂ (K : Type u) [Field K] :
    (affineLineInfinityValuativeSq K).i₂ =
      Spec.map (CommRingCat.ofHom (algebraMap K K⟦X⟧)) :=
  rfl

/-- Positive companion valuative square over `𝔸¹_K ⟶ Spec K` sending `X` to `t ∈ K⟦X⟧ ⊆ K⸨X⸩`,
converging to the origin inside `𝔸¹_K`. -/
@[expose, implicit_reducible]
noncomputable def affineLineOriginValuativeSq (K : Type u) [Field K] :
    ValuativeCommSq (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))) where
  R := K⟦X⟧
  K := K⸨X⸩
  i₁ := Spec.map (CommRingCat.ofHom
    ((algebraMap K⟦X⟧ K⸨X⸩).comp (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom))
  i₂ := Spec.map (CommRingCat.ofHom (algebraMap K K⟦X⟧))
  commSq := ⟨by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp [Polynomial.algebraMap_eq]⟩

/-- Definitional unfolding of `affineLineOriginValuativeSq K`. -/
theorem affineLineOriginValuativeSq_def (K : Type u) [Field K] :
    affineLineOriginValuativeSq K =
      { R := K⟦X⟧
        K := K⸨X⸩
        i₁ := Spec.map (CommRingCat.ofHom
          ((algebraMap K⟦X⟧ K⸨X⸩).comp (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom))
        i₂ := Spec.map (CommRingCat.ofHom (algebraMap K K⟦X⟧))
        commSq := ⟨by
          rw [← Spec.map_comp, ← Spec.map_comp]
          congr 1
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro c
          simp [Polynomial.algebraMap_eq]⟩ } :=
  rfl

/-- The valuation ring of `affineLineOriginValuativeSq K` is `K⟦X⟧`. -/
@[simp, grind =]
theorem affineLineOriginValuativeSq_R (K : Type u) [Field K] :
    (affineLineOriginValuativeSq K).R = K⟦X⟧ :=
  rfl

/-- The fraction field of `affineLineOriginValuativeSq K` is `K⸨X⸩`. -/
@[simp, grind =]
theorem affineLineOriginValuativeSq_K (K : Type u) [Field K] :
    (affineLineOriginValuativeSq K).K = K⸨X⸩ :=
  rfl

/-- The top morphism of `affineLineOriginValuativeSq K` is induced by evaluating `X` at
`PowerSeries.X` inside `K⸨X⸩`. -/
@[simp, grind =]
theorem affineLineOriginValuativeSq_i₁ (K : Type u) [Field K] :
    (affineLineOriginValuativeSq K).i₁ =
      Spec.map (CommRingCat.ofHom
        ((algebraMap K⟦X⟧ K⸨X⸩).comp (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom)) :=
  rfl

/-- The bottom morphism of `affineLineOriginValuativeSq K` is induced by `algebraMap K K⟦X⟧`. -/
@[simp, grind =]
theorem affineLineOriginValuativeSq_i₂ (K : Type u) [Field K] :
    (affineLineOriginValuativeSq K).i₂ =
      Spec.map (CommRingCat.ofHom (algebraMap K K⟦X⟧)) :=
  rfl

private theorem specMap_infinity_comp_polynomialChartι_zero (K : Type u) [Field K] :
    Spec.map (CommRingCat.ofHom (algebraMap K⟦X⟧ K⸨X⸩)) ≫
        (Spec.map (CommRingCat.ofHom (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom) ≫
          polynomialChartι K 1) =
      Spec.map (CommRingCat.ofHom (affineLineInfinityRingHom K)) ≫ polynomialChartι K 0 := by
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
  have hx₀ : coord K 0 ∈ 𝒜 1 := coord_mem K 0
  have hx₁ : coord K 1 ∈ 𝒜 1 := coord_mem K 1
  let φ₀ : HomogeneousLocalization.Away 𝒜 (coord K 0) →+* K⸨X⸩ :=
    (affineLineInfinityRingHom K).comp (awayEquivPolynomial K 0).toRingEquiv.toRingHom
  let φ₁ : HomogeneousLocalization.Away 𝒜 (coord K 1) →+* K⸨X⸩ :=
    ((algebraMap K⟦X⟧ K⸨X⸩).comp (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom).comp
      (awayEquivPolynomial K 1).toRingEquiv.toRingHom
  let : Algebra (HomogeneousLocalization.Away 𝒜 (coord K 0))
      (HomogeneousLocalization.Away 𝒜 (coord K 0 * coord K 1)) :=
    (HomogeneousLocalization.awayMap 𝒜 hx₁ rfl).toAlgebra
  have : IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hx₀ hx₁)
      (HomogeneousLocalization.Away 𝒜 (coord K 0 * coord K 1)) :=
    HomogeneousLocalization.Away.isLocalization_mul hx₀ hx₁ rfl one_ne_zero
  have ht_ne : algebraMap K⟦X⟧ K⸨X⸩ (PowerSeries.X : K⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K⟦X⟧ K⸨X⸩)).mpr PowerSeries.X_ne_zero
  have hφ₀_elem : φ₀ (HomogeneousLocalization.Away.isLocalizationElem hx₀ hx₁) =
      (algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X)⁻¹ := by
    change affineLineInfinityRingHom K
        (awayEquivPolynomial K 0 (HomogeneousLocalization.Away.mk 𝒜 hx₀ 1 (coord K 1 ^ 1) _)) = _
    rw [awayEquivPolynomial_mk, pow_one, show coord K 1 = coord K (0 : Fin 2).rev from rfl,
      dehomogenize_coord_rev, affineLineInfinityRingHom_X]
  have hunit : IsUnit (φ₀ (HomogeneousLocalization.Away.isLocalizationElem hx₀ hx₁)) := by
    rw [hφ₀_elem]
    exact Ne.isUnit (inv_ne_zero ht_ne)
  let ψ : HomogeneousLocalization.Away 𝒜 (coord K 0 * coord K 1) →+* K⸨X⸩ :=
    IsLocalization.Away.lift (S := HomogeneousLocalization.Away 𝒜 (coord K 0 * coord K 1))
      _ hunit
  have hψ₀ : ψ.comp (HomogeneousLocalization.awayMap 𝒜 hx₁ rfl) = φ₀ :=
    IsLocalization.Away.lift_comp _ hunit
  have hψ₁ : ψ.comp (HomogeneousLocalization.awayMap 𝒜 hx₀ (mul_comm (coord K 0) (coord K 1))) =
      φ₁ := by
    have hsurj : Function.Surjective ((awayEquivPolynomial K 1).symm.toRingEquiv.toRingHom) :=
      (awayEquivPolynomial K 1).symm.surjective
    rw [← RingHom.cancel_right hsurj]
    have hcomm (c : K) :
        (ψ.comp (HomogeneousLocalization.awayMap 𝒜 hx₀ (mul_comm _ _))).comp
            (awayEquivPolynomial K 1).symm.toRingEquiv.toRingHom (algebraMap K K[X] c) =
          φ₁.comp (awayEquivPolynomial K 1).symm.toRingEquiv.toRingHom (algebraMap K K[X] c) := by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_toRingEquiv]
      rw [(awayEquivPolynomial K 1).symm.commutes c]
      have hc : algebraMap K (HomogeneousLocalization.Away 𝒜 (coord K 1)) c =
          HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap K (𝒜 0) c) := rfl
      have hc₀ : algebraMap K (HomogeneousLocalization.Away 𝒜 (coord K 0)) c =
          HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap K (𝒜 0) c) := rfl
      rw [hc, HomogeneousLocalization.awayMap_fromZeroRingHom,
        ← HomogeneousLocalization.awayMap_fromZeroRingHom 𝒜 hx₁ rfl, ← RingHom.comp_apply, hψ₀,
        ← hc₀, ← hc]
      change affineLineInfinityRingHom K (awayEquivPolynomial K 0 (algebraMap K _ c)) =
        algebraMap K⟦X⟧ K⸨X⸩ ((Polynomial.aeval PowerSeries.X)
          (awayEquivPolynomial K 1 (algebraMap K _ c)))
      rw [(awayEquivPolynomial K 0).commutes c, (awayEquivPolynomial K 1).commutes c,
        (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).commutes c,
        Polynomial.algebraMap_eq, affineLineInfinityRingHom_C]
    refine Polynomial.ringHom_ext' (RingHom.ext hcomm) ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_toRingEquiv]
    have hmul :
        HomogeneousLocalization.awayMap 𝒜 hx₁ rfl
            (HomogeneousLocalization.Away.isLocalizationElem hx₀ hx₁) *
          HomogeneousLocalization.awayMap 𝒜 hx₀ (mul_comm (coord K 0) (coord K 1))
            ((awayEquivPolynomial K 1).symm Polynomial.X) = 1 := by
      rw [awayEquivPolynomial_symm_X]
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
      change HomogeneousLocalization.val
            (HomogeneousLocalization.awayMap 𝒜 hx₁ rfl
              (HomogeneousLocalization.Away.mk 𝒜 hx₀ 1 (coord K 1 ^ 1) _)) *
          HomogeneousLocalization.val
            (HomogeneousLocalization.awayMap 𝒜 hx₀ (mul_comm (coord K 0) (coord K 1))
              (HomogeneousLocalization.Away.mk 𝒜 hx₁ 1 (coord K (1 : Fin 2).rev) _)) =
        1
      rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      dsimp [show (1 : Fin 2).rev = 0 from rfl]
      ring
    have hψ_mul := congrArg ψ hmul
    rw [map_mul, map_one, show ψ (HomogeneousLocalization.awayMap 𝒜 hx₁ rfl _) =
      φ₀ (HomogeneousLocalization.Away.isLocalizationElem hx₀ hx₁) from
        RingHom.congr_fun hψ₀ _, hφ₀_elem] at hψ_mul
    have hX_val :
        ψ (HomogeneousLocalization.awayMap 𝒜 hx₀ (mul_comm (coord K 0) (coord K 1))
            ((awayEquivPolynomial K 1).symm Polynomial.X)) =
          algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X :=
      mul_left_cancel₀ (inv_ne_zero ht_ne) (hψ_mul.trans (inv_mul_cancel₀ ht_ne).symm)
    rw [hX_val]
    change _ = algebraMap K⟦X⟧ K⸨X⸩ ((Polynomial.aeval PowerSeries.X)
      (awayEquivPolynomial K 1 ((awayEquivPolynomial K 1).symm Polynomial.X)))
    rw [(awayEquivPolynomial K 1).apply_symm_apply, Polynomial.aeval_X]
  rw [polynomialChartι_def K 1, polynomialChartι_def K 0,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  change Spec.map (CommRingCat.ofHom φ₁) ≫ awayι K 1 =
    Spec.map (CommRingCat.ofHom φ₀) ≫ awayι K 0
  rw [← hψ₁, ← hψ₀, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp_assoc,
    Spec.map_comp_assoc, Proj.SpecMap_awayMap_awayι 𝒜 hx₁ one_pos hx₀ (mul_comm _ _),
    Proj.SpecMap_awayMap_awayι 𝒜 hx₀ one_pos hx₁ rfl]

/-- Explicit identification of the ambient valuative lift of `affineLineInfinityValuativeSq K` in
`ℙ¹_K`: it factors through the opposite polynomial chart `D₊(X₁)` via `X ↦ PowerSeries.X`. -/
theorem valuativeLift_affineLineInfinityValuativeSq (K : Type u) [Field K] :
    valuativeLift (denseCompactification K).obj (affineLineInfinityValuativeSq K) =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom) ≫
        polynomialChartι K 1 := by
  symm
  apply eq_valuativeLift (denseCompactification K).obj (affineLineInfinityValuativeSq K)
  · simpa using specMap_infinity_comp_polynomialChartι_zero K
  · rw [denseCompactification_p, Category.assoc, polynomialChartι_over, ← Spec.map_comp,
      affineLineInfinityValuativeSq_i₂]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp [Polynomial.algebraMap_eq]

/-- The valuative center of `affineLineInfinityValuativeSq K` escapes the affine-line interior
`D₊(X₀) = Set.range (polynomialChartι K 0)`. -/
theorem valuativeCenter_affineLineInfinityValuativeSq_notMem_range (K : Type u) [Field K] :
    valuativeCenter (denseCompactification K).obj (affineLineInfinityValuativeSq K) ∉
      Set.range (polynomialChartι K 0) := by
  let x₀ : Spec (.of K⟦X⟧) := IsLocalRing.closedPoint (CommRingCat.of K⟦X⟧)
  let φ : CommRingCat.of K[X] ⟶ CommRingCat.of K⟦X⟧ :=
    CommRingCat.ofHom (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom
  have hcenter :
      valuativeCenter (denseCompactification K).obj (affineLineInfinityValuativeSq K) =
        polynomialChartι K 1 (Spec.map φ x₀) :=
    (valuativeCenter_eq_apply (denseCompactification K).obj (affineLineInfinityValuativeSq K)
      (valuativeLift_affineLineInfinityValuativeSq K) x₀ rfl).trans <|
      Scheme.Hom.comp_apply (Spec.map φ) (polynomialChartι K 1) x₀
  rw [hcenter, show (0 : Fin 2) = (1 : Fin 2).rev from rfl, polynomialChartι_mem_range_iff,
    not_not]
  change Polynomial.X ∈ Ideal.comap (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom
    (IsLocalRing.maximalIdeal K⟦X⟧)
  rw [Ideal.mem_comap, ← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker]
  simp

/-- The valuative center of the Laurent-series test square `X ↦ t⁻¹` in `ℙ¹_K` is the point at
infinity `[0 : 1]`. -/
@[simp, grind =]
theorem valuativeCenter_affineLineInfinityValuativeSq (K : Type u) [Field K] :
    valuativeCenter (denseCompactification K).obj (affineLineInfinityValuativeSq K) =
      infinity K := by
  have hmem :
      valuativeCenter (denseCompactification K).obj (affineLineInfinityValuativeSq K) ∈
        (Set.range (polynomialChartι K 0))ᶜ :=
    valuativeCenter_affineLineInfinityValuativeSq_notMem_range K
  rwa [compl_range_polynomialChartι, Set.mem_singleton_iff] at hmem

/-- The Laurent-series test square `X ↦ t⁻¹` admits no lift `Spec K⟦X⟧ ⟶ 𝔸¹_K`. -/
theorem not_hasLift_affineLineInfinityValuativeSq (K : Type u) [Field K] :
    ¬ (affineLineInfinityValuativeSq K).commSq.HasLift := by
  rw [hasLift_iff_valuativeCenter_mem_range_j (denseCompactification K).obj,
    denseCompactification_j]
  exact valuativeCenter_affineLineInfinityValuativeSq_notMem_range K

/-- Over any field `K`, the affine line `𝔸¹_K = Spec K[X] ⟶ Spec K` is not proper. -/
theorem not_isProper_affineLine (K : Type u) [Field K] :
    ¬ IsProper (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))) := by
  rw [not_isProper_iff_exists_valuativeCenter_notMem_range_j (denseCompactification K).obj]
  exact ⟨affineLineInfinityValuativeSq K, by
    simpa [denseCompactification_j] using
      valuativeCenter_affineLineInfinityValuativeSq_notMem_range K⟩

/-- Positive witness: the origin test square `X ↦ t` does lift to `𝔸¹_K`. -/
theorem hasLift_affineLineOriginValuativeSq (K : Type u) [Field K] :
    (affineLineOriginValuativeSq K).commSq.HasLift :=
  ⟨⟨⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval (PowerSeries.X : K⟦X⟧)).toRingHom),
    by
      rw [← Spec.map_comp]
      rfl,
    by
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      simp [Polynomial.algebraMap_eq]⟩⟩⟩

/-- Positive witness: the valuative center of `affineLineOriginValuativeSq K` lies inside the
affine-line chart `Set.range (polynomialChartι K 0)`. -/
theorem valuativeCenter_affineLineOriginValuativeSq_mem_range (K : Type u) [Field K] :
    valuativeCenter (denseCompactification K).obj (affineLineOriginValuativeSq K) ∈
      Set.range (polynomialChartι K 0) := by
  rw [← denseCompactification_j,
    ← hasLift_iff_valuativeCenter_mem_range_j (denseCompactification K).obj]
  exact hasLift_affineLineOriginValuativeSq K

/-- Non-vacuity witness: the origin and infinity Laurent-series test curves have distinct valuative
centers in `(denseCompactification K).obj.Xbar = ℙ¹_K`. -/
theorem valuativeCenter_affineLineOrigin_ne_infinity (K : Type u) [Field K] :
    valuativeCenter (denseCompactification K).obj (affineLineOriginValuativeSq K) ≠
      valuativeCenter (denseCompactification K).obj (affineLineInfinityValuativeSq K) := by
  intro h
  exact valuativeCenter_affineLineInfinityValuativeSq_notMem_range K
    (h ▸ valuativeCenter_affineLineOriginValuativeSq_mem_range K)

/-- Non-vacuity witness: the ambient scheme `(denseCompactification K).obj.Xbar` of the projective
compactification of `𝔸¹_K` is nontrivial, separated by the origin and infinity valuative centers.
-/
theorem nontrivial_projectiveLine_denseCompactification_Xbar (K : Type u) [Field K] :
    Nontrivial (denseCompactification K).obj.Xbar :=
  ⟨valuativeCenter (denseCompactification K).obj (affineLineOriginValuativeSq K),
    valuativeCenter (denseCompactification K).obj (affineLineInfinityValuativeSq K),
    valuativeCenter_affineLineOrigin_ne_infinity K⟩

end AffineLine

end Compactification

namespace DenseCompactification

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Refinement functoriality of ambient valuative lifts in `DenseCompactification f`. -/
@[reassoc]
theorem valuativeLift_comp_hom {C D : DenseCompactification f} (φ : C ⟶ D)
    (sq : ValuativeCommSq f) :
    Compactification.valuativeLift C.obj sq ≫ φ.hom.hom.h =
      Compactification.valuativeLift D.obj sq :=
  Compactification.valuativeLift_comp_hom φ.hom sq

/-- Refinement functoriality of valuative centers in `DenseCompactification f`. -/
theorem hom_valuativeCenter {C D : DenseCompactification f} (φ : C ⟶ D)
    (sq : ValuativeCommSq f) :
    φ.hom.hom.h (Compactification.valuativeCenter C.obj sq) =
      Compactification.valuativeCenter D.obj sq :=
  Compactification.hom_valuativeCenter φ.hom sq

/-- Properness criterion on any schematically dense compactification. -/
theorem isProper_iff_forall_valuativeCenter_mem_range_j (C : DenseCompactification f) :
    IsProper f ↔ ∀ sq : ValuativeCommSq f,
      Compactification.valuativeCenter C.obj sq ∈ Set.range C.obj.j :=
  Compactification.isProper_iff_forall_valuativeCenter_mem_range_j C.obj

end DenseCompactification
