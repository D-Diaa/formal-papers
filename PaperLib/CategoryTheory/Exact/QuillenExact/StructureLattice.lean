module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Exact.AdmissibleBaseChange
public import TauCeti.CategoryTheory.Exact.Injective

import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Poset, Infima, Functorial Pullbacks, and Purity Operations on Quillen Exact Structures

Quillen exact structures on an additive category `C` form a poset under inclusion of conflation
classes with minimum `TauCeti.ExactStructure.split C`, binary meets, nonempty infima, functorial
pullbacks along conflation-exact additive functors, and projective-pure / injective-pure
refinements relative to an `ObjectProperty C`. On an abelian category `A`,
`TauCeti.ExactStructure.abelian A` is the maximum element and `TauCeti.ExactStructure A` is a
complete lattice. On `AddCommGrpCat.{0}`, the projective-pure exact structures for `{ℤ/2ℤ}` and
`{ℤ/3ℤ}` are incomparable and form a strict four-element chain.

## Main declarations

All declarations live in `namespace PaperLib.CategoryTheory.Exact.ExactStructure`:

- `instPartialOrder`, `le_iff_conflation`, `le_iff_isInflation`, `le_iff_isDeflation`,
  `le_iff_isConflationExact_id`, `tfae_le`, `inf`, `instSemilatticeInf`, `iInfOfNonempty`,
  `instOrderBot`, `bot_eq_split`: inclusion order, meets, nonempty infima, and bottom element.
- `le_abelian`, `instOrderTop`, `top_eq_abelian`, `instInfSet`, `instCompleteLattice`,
  `sInf_conflation_iff`, `iInf_conflation_iff`: top element and complete lattice on abelian `A`.
- `comap`, `le_comap_iff`, `splitComap`, `abelianComap`: relative functorial pullback, `F`-split
  exact structure, and exact-functor preimage on abelian categories.
- `projectivePure`, `le_projectivePure_iff`, `injectivePure`, `le_injectivePure_iff`,
  `op_projectivePure`, `op_injectivePure`: purity exact structures, universal properties, duality.
- `zmodTwoProjectivePure`, `zmodThreeProjectivePure`,
  `not_zmodTwoProjectivePure_le_zmodThreeProjectivePure`,
  `not_zmodThreeProjectivePure_le_zmodTwoProjectivePure`,
  `split_lt_zmodTwoInfThreeProjectivePure`,
  `zmodTwoInfThreeProjectivePure_lt_zmodTwoProjectivePure`, `zmodTwoProjectivePure_lt_abelian`.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject
open TauCeti TauCeti.ExactStructure

namespace PaperLib.CategoryTheory.Exact.ExactStructure

universe v v₁ v₂ u u₁ u₂

section OrderAndInf

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Partial order on Quillen exact structures on `C` defined by inclusion of conflation classes. -/
@[expose, instance_reducible]
def instPartialOrder : PartialOrder (ExactStructure C) where
  le E₁ E₂ := ∀ S, E₁.Conflation S → E₂.Conflation S
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ S hS := h₂₃ S (h₁₂ S hS)
  le_antisymm _ _ h₁₂ h₂₁ := ext _ _ fun S ↦ ⟨h₁₂ S, h₂₁ S⟩

attribute [instance] instPartialOrder

/-- Two exact structures satisfy `E₁ ≤ E₂` if and only if every `E₁`-conflation is an
`E₂`-conflation. -/
theorem le_iff_conflation {E₁ E₂ : ExactStructure C} :
    E₁ ≤ E₂ ↔ ∀ S, E₁.Conflation S → E₂.Conflation S := by rfl

/-- `E₁ ≤ E₂` holds if and only if every `E₁`-inflation is an `E₂`-inflation. -/
theorem le_iff_isInflation {E₁ E₂ : ExactStructure C} :
    E₁ ≤ E₂ ↔ ∀ ⦃X Y : C⦄ (i : X ⟶ Y), E₁.IsInflation i → E₂.IsInflation i := by
  refine ⟨fun h X Y i hi ↦ ?_, fun h S hS ↦ E₂.conflation_of_isKernelCokernelPair_of_isInflation
    (E₁.isKernelCokernelPair S hS) (h S.f (E₁.isInflation_f hS))⟩
  obtain ⟨Z, p, zero, hS⟩ := (ConflationClass.isInflation_iff _ i).mp hi
  exact (ConflationClass.isInflation_iff _ i).mpr ⟨Z, p, zero, h _ hS⟩

/-- `E₁ ≤ E₂` holds if and only if every `E₁`-deflation is an `E₂`-deflation. -/
theorem le_iff_isDeflation {E₁ E₂ : ExactStructure C} :
    E₁ ≤ E₂ ↔ ∀ ⦃Y Z : C⦄ (p : Y ⟶ Z), E₁.IsDeflation p → E₂.IsDeflation p := by
  refine ⟨fun h Y Z p hp ↦ ?_, fun h S hS ↦ E₂.conflation_of_isKernelCokernelPair_of_isDeflation
    (E₁.isKernelCokernelPair S hS) (h S.g (E₁.isDeflation_g hS))⟩
  obtain ⟨X, i, zero, hS⟩ := (ConflationClass.isDeflation_iff _ p).mp hp
  exact (ConflationClass.isDeflation_iff _ p).mpr ⟨X, i, zero, h _ hS⟩

/-- `E₁ ≤ E₂` holds if and only if the identity functor `𝟭 C` is conflation-exact. -/
theorem le_iff_isConflationExact_id {E₁ E₂ : ExactStructure C} :
    E₁ ≤ E₂ ↔ E₁.IsConflationExact E₂ (𝟭 C) :=
  ⟨fun h ↦ ⟨fun hS ↦ by simpa using h _ hS⟩, fun h S hS ↦ by simpa using h.map_conflation hS⟩

/-- Four-way equivalence characterizing `E₁ ≤ E₂` via conflations, inflations, deflations, and
conflation-exactness of `𝟭 C`. -/
theorem tfae_le (E₁ E₂ : ExactStructure C) :
    List.TFAE [E₁ ≤ E₂, ∀ ⦃X Y : C⦄ (i : X ⟶ Y), E₁.IsInflation i → E₂.IsInflation i,
      ∀ ⦃Y Z : C⦄ (p : Y ⟶ Z), E₁.IsDeflation p → E₂.IsDeflation p,
      E₁.IsConflationExact E₂ (𝟭 C)] := by
  tfae_have 1 ↔ 2 := le_iff_isInflation
  tfae_have 1 ↔ 3 := le_iff_isDeflation
  tfae_have 1 ↔ 4 := le_iff_isConflationExact_id
  tfae_finish

/-- Passing to opposite exact structures reflects and preserves the inclusion order. -/
@[simp, grind =]
theorem op_le_op_iff {E₁ E₂ : ExactStructure C} : E₁.op ≤ E₂.op ↔ E₁ ≤ E₂ :=
  ⟨fun h S hS ↦ (E₂.op_conflation_op_iff S).mp (h S.op ((E₁.op_conflation_op_iff S).mpr hS)),
    fun h S hS ↦ (E₂.op_conflation S).mpr (h S.unop ((E₁.op_conflation S).mp hS))⟩

private theorem mkSub_axioms (E : ExactStructure C) (Q : ObjectProperty (ShortComplex C))
    (hsub : ∀ {S}, Q S → E.Conflation S) (hiso : Q.IsClosedUnderIsomorphisms)
    (Pinf Pdef : MorphismProperty C)
    (hQinf : ∀ {S}, E.Conflation S → (Q S ↔ Pinf S.f))
    (hQdef : ∀ {S}, E.Conflation S → (Q S ↔ Pdef S.g))
    (hid_inf : ∀ X : C, Pinf (𝟙 X)) (hid_def : ∀ X : C, Pdef (𝟙 X))
    (hcomp_inf : ∀ {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z),
      E.IsInflation i → Pinf i → E.IsInflation j → Pinf j → Pinf (i ≫ j))
    (hcomp_def : ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z),
      E.IsDeflation p → Pdef p → E.IsDeflation q → Pdef q → Pdef (p ≫ q))
    (hcobase : ∀ {A A' B B' : C} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'},
      IsPushout g f f' g' → E.IsInflation f → Pinf f → Pinf f')
    (hbase : ∀ {X Y Y' S₀ : C} {f : X ⟶ S₀} {g : Y ⟶ S₀} {f' : Y' ⟶ Y} {g' : Y' ⟶ X},
      IsPullback f' g' g f → E.IsDeflation g → Pdef g → Pdef g') :
    let C₀ := ConflationClass.mk Q (fun _ hS ↦ E.isKernelCokernelPair _ (hsub hS)) hiso
    (∀ X : C, C₀.IsInflation (𝟙 X)) ∧ (∀ X : C, C₀.IsDeflation (𝟙 X)) ∧
      (∀ {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z),
        C₀.IsInflation i → C₀.IsInflation j → C₀.IsInflation (i ≫ j)) ∧
      (∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z),
        C₀.IsDeflation p → C₀.IsDeflation q → C₀.IsDeflation (p ≫ q)) ∧
      C₀.inflations.HasPushouts ∧ C₀.inflations.IsStableUnderCobaseChange ∧
      C₀.deflations.HasPullbacks ∧ C₀.deflations.IsStableUnderBaseChange := by
  intro C₀
  have hinf : ∀ {X Y : C} (i : X ⟶ Y), C₀.IsInflation i ↔ E.IsInflation i ∧ Pinf i := fun i ↦
    (ConflationClass.isInflation_iff C₀ i).trans
      ⟨fun ⟨_, _, _, hS⟩ ↦ ⟨E.isInflation_f (hsub hS), (hQinf (hsub hS)).mp hS⟩, fun ⟨hi, hP⟩ ↦ by
        obtain ⟨Z, p, z, hS⟩ := (ConflationClass.isInflation_iff _ i).mp hi
        exact ⟨Z, p, z, (hQinf hS).mpr hP⟩⟩
  have hdef : ∀ {Y Z : C} (p : Y ⟶ Z), C₀.IsDeflation p ↔ E.IsDeflation p ∧ Pdef p := fun p ↦
    (ConflationClass.isDeflation_iff C₀ p).trans
      ⟨fun ⟨_, _, _, hS⟩ ↦ ⟨E.isDeflation_g (hsub hS), (hQdef (hsub hS)).mp hS⟩, fun ⟨hp, hP⟩ ↦ by
        obtain ⟨X, i, z, hS⟩ := (ConflationClass.isDeflation_iff _ p).mp hp
        exact ⟨X, i, z, (hQdef hS).mpr hP⟩⟩
  exact ⟨fun X ↦ (hinf _).mpr ⟨E.isInflation_id X, hid_inf X⟩,
    fun X ↦ (hdef _).mpr ⟨E.isDeflation_id X, hid_def X⟩,
    fun i j hi hj ↦ (hinf _).mpr ⟨E.isInflation_comp i j ((hinf i).mp hi).1 ((hinf j).mp hj).1,
      hcomp_inf i j ((hinf i).mp hi).1 ((hinf i).mp hi).2 ((hinf j).mp hj).1 ((hinf j).mp hj).2⟩,
    fun p q hp hq ↦ (hdef _).mpr ⟨E.isDeflation_comp p q ((hdef p).mp hp).1 ((hdef q).mp hq).1,
      hcomp_def p q ((hdef p).mp hp).1 ((hdef p).mp hp).2 ((hdef q).mp hq).1 ((hdef q).mp hq).2⟩,
    ⟨fun g hi ↦ E.hasPushouts_inflations.hasPushout g ((hinf _).mp hi).1⟩,
    { of_isPushout := fun sq hi ↦ (hinf _).mpr
        ⟨E.isStableUnderCobaseChange_inflations.of_isPushout sq ((hinf _).mp hi).1,
          hcobase sq ((hinf _).mp hi).1 ((hinf _).mp hi).2⟩ },
    ⟨fun g hp ↦ E.hasPullbacks_deflations.hasPullback g ((hdef _).mp hp).1⟩,
    { of_isPullback := fun sq hp ↦ (hdef _).mpr
        ⟨E.isStableUnderBaseChange_deflations.of_isPullback sq ((hdef _).mp hp).1,
          hbase sq ((hdef _).mp hp).1 ((hdef _).mp hp).2⟩ }⟩

private theorem iInf_confl_iff_inf {ι : Sort*} (i₀ : ι) (E : ι → ExactStructure C)
    {S : ShortComplex C} (hS₀ : (E i₀).Conflation S) :
    (∀ i, (E i).Conflation S) ↔ ∀ i, (E i).IsInflation S.f :=
  ⟨fun h i ↦ (E i).isInflation_f (h i), fun h i ↦
    (E i).conflation_of_isKernelCokernelPair_of_isInflation
      ((E i₀).isKernelCokernelPair S hS₀) (h i)⟩

private theorem iInf_confl_iff_def {ι : Sort*} (i₀ : ι) (E : ι → ExactStructure C)
    {S : ShortComplex C} (hS₀ : (E i₀).Conflation S) :
    (∀ i, (E i).Conflation S) ↔ ∀ i, (E i).IsDeflation S.g :=
  ⟨fun h i ↦ (E i).isDeflation_g (h i), fun h i ↦
    (E i).conflation_of_isKernelCokernelPair_of_isDeflation
      ((E i₀).isKernelCokernelPair S hS₀) (h i)⟩

/-- Intersection of a nonempty indexed family `(E i)_{i : ι}` of Quillen exact structures on `C`. -/
noncomputable def iInfOfNonempty {ι : Sort*} [Nonempty ι] (E : ι → ExactStructure C) :
    ExactStructure C :=
  let i₀ : ι := Classical.arbitrary ι
  have hiso : ObjectProperty.IsClosedUnderIsomorphisms (fun S ↦ ∀ i, (E i).Conflation S) :=
    ⟨fun e hS i ↦ (E i).conflation_of_iso e (hS i)⟩
  have hax := mkSub_axioms (E i₀) _ (· i₀) hiso (fun _ _ u ↦ ∀ i, (E i).IsInflation u)
    (fun _ _ u ↦ ∀ i, (E i).IsDeflation u) (iInf_confl_iff_inf i₀ E) (iInf_confl_iff_def i₀ E)
    (fun X i ↦ (E i).isInflation_id X) (fun X i ↦ (E i).isDeflation_id X)
    (fun f g _ hf _ hg i ↦ (E i).isInflation_comp f g (hf i) (hg i))
    (fun p q _ hp _ hq i ↦ (E i).isDeflation_comp p q (hp i) (hq i))
    (fun sq _ hf i ↦ (E i).isStableUnderCobaseChange_inflations.of_isPushout sq (hf i))
    (fun sq _ hp i ↦ (E i).isStableUnderBaseChange_deflations.of_isPullback sq (hp i))
  { Conflation := fun S ↦ ∀ i, (E i).Conflation S,
    isKernelCokernelPair := fun S hS ↦ (E i₀).isKernelCokernelPair S (hS i₀),
    isClosedUnderIsomorphisms := hiso, isInflation_id := hax.1, isDeflation_id := hax.2.1,
    isInflation_comp := hax.2.2.1, isDeflation_comp := hax.2.2.2.1,
    hasPushouts_inflations := hax.2.2.2.2.1,
    isStableUnderCobaseChange_inflations := hax.2.2.2.2.2.1,
    hasPullbacks_deflations := hax.2.2.2.2.2.2.1,
    isStableUnderBaseChange_deflations := hax.2.2.2.2.2.2.2 }

/-- Conflation characterization of `iInfOfNonempty E`. -/
@[grind =]
theorem iInfOfNonempty_conflation_iff {ι : Sort*} [Nonempty ι] (E : ι → ExactStructure C)
    (S : ShortComplex C) : (iInfOfNonempty E).Conflation S ↔ ∀ i, (E i).Conflation S := by rfl

/-- Inflation characterization of `iInfOfNonempty E`. -/
@[grind =]
theorem iInfOfNonempty_isInflation_iff {ι : Sort*} [Nonempty ι] (E : ι → ExactStructure C)
    {X Y : C} (f : X ⟶ Y) : (iInfOfNonempty E).IsInflation f ↔ ∀ i, (E i).IsInflation f := by
  let i₀ : ι := Classical.arbitrary ι
  refine (ConflationClass.isInflation_iff (iInfOfNonempty E).toConflationClass f).trans
    ⟨fun ⟨_, _, _, hS⟩ i ↦ (E i).isInflation_f ((iInfOfNonempty_conflation_iff E _).mp hS i),
      fun hf ↦ ?_⟩
  obtain ⟨Z, p, zero, hS₀⟩ := (ConflationClass.isInflation_iff _ f).mp (hf i₀)
  exact ⟨Z, p, zero, (iInfOfNonempty_conflation_iff E _).mpr ((iInf_confl_iff_inf i₀ E hS₀).mpr hf)⟩

/-- Deflation characterization of `iInfOfNonempty E`. -/
@[grind =]
theorem iInfOfNonempty_isDeflation_iff {ι : Sort*} [Nonempty ι] (E : ι → ExactStructure C)
    {Y Z : C} (p : Y ⟶ Z) : (iInfOfNonempty E).IsDeflation p ↔ ∀ i, (E i).IsDeflation p := by
  let i₀ : ι := Classical.arbitrary ι
  refine (ConflationClass.isDeflation_iff (iInfOfNonempty E).toConflationClass p).trans
    ⟨fun ⟨_, _, _, hS⟩ i ↦ (E i).isDeflation_g ((iInfOfNonempty_conflation_iff E _).mp hS i),
      fun hp ↦ ?_⟩
  obtain ⟨X, f, zero, hS₀⟩ := (ConflationClass.isDeflation_iff _ p).mp (hp i₀)
  exact ⟨X, f, zero, (iInfOfNonempty_conflation_iff E _).mpr ((iInf_confl_iff_def i₀ E hS₀).mpr hp)⟩

/-- Greatest-lower-bound universal property of `iInfOfNonempty E` in `ExactStructure C`. -/
@[grind =]
theorem le_iInfOfNonempty_iff {ι : Sort*} [Nonempty ι] {E₀ : ExactStructure C}
    {E : ι → ExactStructure C} : E₀ ≤ iInfOfNonempty E ↔ ∀ i, E₀ ≤ E i := by
  simp only [le_iff_conflation, iInfOfNonempty_conflation_iff]
  exact ⟨fun h i S hS ↦ h S hS i, fun h S hS i ↦ h i S hS⟩

/-- `iInfOfNonempty E` is contained in each member `E i` of the family. -/
theorem iInfOfNonempty_le {ι : Sort*} [Nonempty ι] (E : ι → ExactStructure C) (i : ι) :
    iInfOfNonempty E ≤ E i := le_iInfOfNonempty_iff.mp le_rfl i

/-- `iInfOfNonempty E` is the greatest lower bound of `Set.range E`. -/
theorem isGLB_range_iInfOfNonempty {ι : Sort*} [Nonempty ι] (E : ι → ExactStructure C) :
    IsGLB (Set.range E) (iInfOfNonempty E) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact iInfOfNonempty_le E i,
    fun _ h ↦ le_iInfOfNonempty_iff.mpr fun i ↦ h ⟨i, rfl⟩⟩

/-- Passing to opposite exact structures commutes with nonempty indexed infima. -/
@[simp, grind =]
theorem op_iInfOfNonempty {ι : Sort*} [Nonempty ι] (E : ι → ExactStructure C) :
    (iInfOfNonempty E).op = iInfOfNonempty (fun i ↦ (E i).op) := by
  ext S; simp [iInfOfNonempty_conflation_iff]

/-- Binary intersection of two Quillen exact structures on an additive category `C`. -/
@[expose]
noncomputable def inf (E₁ E₂ : ExactStructure C) : ExactStructure C :=
  iInfOfNonempty (fun b : Bool ↦ if b then E₁ else E₂)

/-- Meet-semilattice structure on `ExactStructure C` given by binary intersection. -/
@[expose, instance_reducible]
noncomputable def instSemilatticeInf : SemilatticeInf (ExactStructure C) where
  inf := inf
  inf_le_left E₁ E₂ := iInfOfNonempty_le (fun b : Bool ↦ if b then E₁ else E₂) true
  inf_le_right E₁ E₂ := iInfOfNonempty_le (fun b : Bool ↦ if b then E₁ else E₂) false
  le_inf _ _ _ h₁ h₂ := le_iInfOfNonempty_iff.mpr fun b ↦ by cases b <;> assumption

attribute [instance] instSemilatticeInf

/-- Definitional identification of `inf E₁ E₂` with the lattice meet `E₁ ⊓ E₂`. -/
theorem inf_def (E₁ E₂ : ExactStructure C) : inf E₁ E₂ = E₁ ⊓ E₂ := by rfl

/-- Conflation characterization of the binary meet `E₁ ⊓ E₂`. -/
@[simp, grind =]
theorem inf_conflation_iff (E₁ E₂ : ExactStructure C) (S : ShortComplex C) :
    (E₁ ⊓ E₂).Conflation S ↔ E₁.Conflation S ∧ E₂.Conflation S := by
  change (iInfOfNonempty (fun b : Bool ↦ if b then E₁ else E₂)).Conflation S ↔ _
  simp [iInfOfNonempty_conflation_iff, and_comm]

/-- Inflation characterization of the binary meet `E₁ ⊓ E₂`. -/
@[simp, grind =]
theorem inf_isInflation_iff (E₁ E₂ : ExactStructure C) {X Y : C} (i : X ⟶ Y) :
    (E₁ ⊓ E₂).IsInflation i ↔ E₁.IsInflation i ∧ E₂.IsInflation i := by
  change (iInfOfNonempty (fun b : Bool ↦ if b then E₁ else E₂)).IsInflation i ↔ _
  simp [iInfOfNonempty_isInflation_iff, and_comm]

/-- Deflation characterization of the binary meet `E₁ ⊓ E₂`. -/
@[simp, grind =]
theorem inf_isDeflation_iff (E₁ E₂ : ExactStructure C) {Y Z : C} (p : Y ⟶ Z) :
    (E₁ ⊓ E₂).IsDeflation p ↔ E₁.IsDeflation p ∧ E₂.IsDeflation p := by
  change (iInfOfNonempty (fun b : Bool ↦ if b then E₁ else E₂)).IsDeflation p ↔ _
  simp [iInfOfNonempty_isDeflation_iff, and_comm]

/-- Passing to opposite exact structures commutes with binary meets. -/
@[simp, grind =]
theorem op_inf (E₁ E₂ : ExactStructure C) : (E₁ ⊓ E₂).op = E₁.op ⊓ E₂.op := by ext S; simp

/-- The split exact structure `ExactStructure.split C` is the minimum exact structure on `C`. -/
@[expose, instance_reducible]
noncomputable def instOrderBot : OrderBot (ExactStructure C) where
  bot := split C
  bot_le E _ hS := E.conflation_of_split_conflation hS

attribute [instance] instOrderBot

/-- The bottom element of `ExactStructure C` is `ExactStructure.split C`. -/
theorem bot_eq_split : (⊥ : ExactStructure C) = split C := by rfl

/-- A short complex is a conflation for `⊥ : ExactStructure C` if and only if it splits. -/
@[simp, grind =]
theorem bot_conflation_iff (S : ShortComplex C) :
    (⊥ : ExactStructure C).Conflation S ↔ Nonempty S.Splitting := by
  rw [bot_eq_split, split_conflation]

end OrderAndInf

section AbelianLattice

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Every Quillen exact structure on an abelian category `A` is contained in
`ExactStructure.abelian A`. -/
theorem le_abelian (E : ExactStructure A) : E ≤ abelian A := fun S hS ↦
  (abelian_conflation_iff_isKernelCokernelPair S).mpr (E.isKernelCokernelPair S hS)

/-- `ExactStructure.abelian A` is the maximum exact structure on an abelian category `A`. -/
@[expose, instance_reducible]
noncomputable def instOrderTop : OrderTop (ExactStructure A) where
  top := abelian A
  le_top := le_abelian

attribute [instance] instOrderTop

/-- The top element of `ExactStructure A` is `ExactStructure.abelian A`. -/
theorem top_eq_abelian : (⊤ : ExactStructure A) = abelian A := by rfl

/-- A short complex is a conflation for `⊤ : ExactStructure A` if and only if it is short exact. -/
@[simp, grind =]
theorem top_conflation_iff (S : ShortComplex A) :
    (⊤ : ExactStructure A).Conflation S ↔ S.ShortExact := by rw [top_eq_abelian, abelian_conflation]

private instance instNonemptySInfCarrier (𝒮 : Set (ExactStructure A)) :
    Nonempty {E : ExactStructure A // E = abelian A ∨ E ∈ 𝒮} := ⟨⟨abelian A, Or.inl rfl⟩⟩

/-- Infimum of an arbitrary set `𝒮` of exact structures on an abelian category `A`, intersecting
`𝒮` inside `ExactStructure.abelian A` so that `sInf ∅ = ⊤ = ExactStructure.abelian A`. -/
@[expose, instance_reducible]
noncomputable def instInfSet : InfSet (ExactStructure A) where
  sInf 𝒮 :=
    have : Nonempty {E : ExactStructure A // E = abelian A ∨ E ∈ 𝒮} := ⟨⟨abelian A, Or.inl rfl⟩⟩
    iInfOfNonempty (fun E : {E : ExactStructure A // E = abelian A ∨ E ∈ 𝒮} ↦ E.1)

attribute [instance] instInfSet

/-- Conflation characterization of `sInf 𝒮` on an abelian category `A`. -/
@[grind =]
theorem sInf_conflation_iff (𝒮 : Set (ExactStructure A)) (S : ShortComplex A) :
    (sInf 𝒮).Conflation S ↔ S.ShortExact ∧ ∀ E ∈ 𝒮, E.Conflation S := by
  change (iInfOfNonempty
    (fun E : {E : ExactStructure A // E = abelian A ∨ E ∈ 𝒮} ↦ E.1)).Conflation S ↔ _
  simp [iInfOfNonempty_conflation_iff, Subtype.forall, or_imp, forall_and]

/-- Inflation characterization of `sInf 𝒮` on an abelian category `A`. -/
@[grind =]
theorem sInf_isInflation_iff (𝒮 : Set (ExactStructure A)) {X Y : A} (i : X ⟶ Y) :
    (sInf 𝒮).IsInflation i ↔ Mono i ∧ ∀ E ∈ 𝒮, E.IsInflation i := by
  change (iInfOfNonempty
    (fun E : {E : ExactStructure A // E = abelian A ∨ E ∈ 𝒮} ↦ E.1)).IsInflation i ↔ _
  simp [iInfOfNonempty_isInflation_iff, Subtype.forall, or_imp, forall_and]

/-- Deflation characterization of `sInf 𝒮` on an abelian category `A`. -/
@[grind =]
theorem sInf_isDeflation_iff (𝒮 : Set (ExactStructure A)) {Y Z : A} (p : Y ⟶ Z) :
    (sInf 𝒮).IsDeflation p ↔ Epi p ∧ ∀ E ∈ 𝒮, E.IsDeflation p := by
  change (iInfOfNonempty
    (fun E : {E : ExactStructure A // E = abelian A ∨ E ∈ 𝒮} ↦ E.1)).IsDeflation p ↔ _
  simp [iInfOfNonempty_isDeflation_iff, Subtype.forall, or_imp, forall_and]

/-- Complete lattice structure on `ExactStructure A` for an abelian category `A`, with
`⊥ = ExactStructure.split A` and `⊤ = ExactStructure.abelian A`. -/
@[expose, instance_reducible]
noncomputable def instCompleteLattice : CompleteLattice (ExactStructure A) where
  __ := completeLatticeOfInf (ExactStructure A) fun 𝒮 ↦
    ⟨fun _ hE S hS ↦ ((sInf_conflation_iff 𝒮 S).mp hS).2 _ hE,
      fun E₀ h₀ S hS ↦ (sInf_conflation_iff 𝒮 S).mpr
        ⟨(abelian_conflation S).mp (le_abelian E₀ S hS), fun _ hE ↦ h₀ hE S hS⟩⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⊤
  le_top _ := le_top
  bot := ⊥
  bot_le _ := bot_le

attribute [instance] instCompleteLattice

/-- Conflation characterization of an indexed infimum `⨅ i, E i` on an abelian category `A`. -/
@[grind =]
theorem iInf_conflation_iff {ι : Sort*} (E : ι → ExactStructure A) (S : ShortComplex A) :
    (⨅ i, E i).Conflation S ↔ S.ShortExact ∧ ∀ i, (E i).Conflation S := by
  rw [iInf, sInf_conflation_iff, Set.forall_mem_range]

/-- Inflation characterization of an indexed infimum `⨅ i, E i` on an abelian category `A`. -/
@[grind =]
theorem iInf_isInflation_iff {ι : Sort*} (E : ι → ExactStructure A) {X Y : A} (f : X ⟶ Y) :
    (⨅ i, E i).IsInflation f ↔ Mono f ∧ ∀ i, (E i).IsInflation f := by
  rw [iInf, sInf_isInflation_iff, Set.forall_mem_range]

/-- Deflation characterization of an indexed infimum `⨅ i, E i` on an abelian category `A`. -/
@[grind =]
theorem iInf_isDeflation_iff {ι : Sort*} (E : ι → ExactStructure A) {Y Z : A} (p : Y ⟶ Z) :
    (⨅ i, E i).IsDeflation p ↔ Epi p ∧ ∀ i, (E i).IsDeflation p := by
  rw [iInf, sInf_isDeflation_iff, Set.forall_mem_range]

/-- On an abelian category `A`, the lattice infimum `⨅ i, E i` of a nonempty family agrees with
`iInfOfNonempty E`. -/
theorem iInf_eq_iInfOfNonempty {ι : Sort*} [Nonempty ι] (E : ι → ExactStructure A) :
    (⨅ i, E i) = iInfOfNonempty E := by
  let i₀ : ι := Classical.arbitrary ι
  ext S
  simp only [iInf_conflation_iff, iInfOfNonempty_conflation_iff, and_iff_right_iff_imp]
  exact fun h ↦ (abelian_conflation S).mp (le_abelian (E i₀) S (h i₀))

end AbelianLattice

section FunctorialPullback

variable {C : Type u₁} {D : Type u₂}
variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]

private theorem comap_confl_iff_inf (hF : E.IsConflationExact E' F) (E'' : ExactStructure D)
    {S : ShortComplex C} (hS : E.Conflation S) :
    (E.Conflation S ∧ E''.Conflation (S.map F)) ↔ E''.IsInflation (F.map S.f) :=
  ⟨fun h ↦ E''.isInflation_f h.2, fun hFi ↦
    ⟨hS, E''.conflation_of_isKernelCokernelPair_of_isInflation
      (hF.map_isKernelCokernelPair hS) hFi⟩⟩

private theorem comap_confl_iff_def (hF : E.IsConflationExact E' F) (E'' : ExactStructure D)
    {S : ShortComplex C} (hS : E.Conflation S) :
    (E.Conflation S ∧ E''.Conflation (S.map F)) ↔ E''.IsDeflation (F.map S.g) :=
  ⟨fun h ↦ E''.isDeflation_g h.2, fun hFp ↦
    ⟨hS, E''.conflation_of_isKernelCokernelPair_of_isDeflation
      (hF.map_isKernelCokernelPair hS) hFp⟩⟩

/-- Relative functorial pullback exact structure `F^*_E(E'')` on `C` along a conflation-exact
additive functor `F : (C, E) → (D, E')` for an exact structure `E''` on `D`. -/
noncomputable def comap (hF : E.IsConflationExact E' F) (E'' : ExactStructure D) :
    ExactStructure C :=
  have hiso : ObjectProperty.IsClosedUnderIsomorphisms
      (fun S : ShortComplex C ↦ E.Conflation S ∧ E''.Conflation (S.map F)) :=
    ⟨fun e hS ↦
      ⟨E.conflation_of_iso e hS.1, E''.conflation_of_iso (F.mapShortComplex.mapIso e) hS.2⟩⟩
  have hax := mkSub_axioms E _ And.left hiso (fun _ _ i ↦ E''.IsInflation (F.map i))
    (fun _ _ p ↦ E''.IsDeflation (F.map p)) (comap_confl_iff_inf hF E'')
    (comap_confl_iff_def hF E'') (fun X ↦ by rw [F.map_id]; exact E''.isInflation_id (F.obj X))
    (fun X ↦ by rw [F.map_id]; exact E''.isDeflation_id (F.obj X))
    (fun i j _ hi _ hj ↦ by rw [F.map_comp]; exact E''.isInflation_comp _ _ hi hj)
    (fun p q _ hp _ hq ↦ by rw [F.map_comp]; exact E''.isDeflation_comp _ _ hp hq)
    (fun sq hiE hiE'' ↦ E''.isStableUnderCobaseChange_inflations.of_isPushout
      (hF.map_isPushout hiE sq.flip).flip hiE'')
    (fun sq hpE hpE'' ↦ E''.isStableUnderBaseChange_deflations.of_isPullback
      (hF.map_isPullback hpE sq) hpE'')
  { Conflation := fun S ↦ E.Conflation S ∧ E''.Conflation (S.map F),
    isKernelCokernelPair := fun S hS ↦ E.isKernelCokernelPair S hS.1,
    isClosedUnderIsomorphisms := hiso, isInflation_id := hax.1, isDeflation_id := hax.2.1,
    isInflation_comp := hax.2.2.1, isDeflation_comp := hax.2.2.2.1,
    hasPushouts_inflations := hax.2.2.2.2.1,
    isStableUnderCobaseChange_inflations := hax.2.2.2.2.2.1,
    hasPullbacks_deflations := hax.2.2.2.2.2.2.1,
    isStableUnderBaseChange_deflations := hax.2.2.2.2.2.2.2 }

/-- Conflation characterization of the pullback exact structure `comap hF E''`. -/
@[simp, grind =]
theorem comap_conflation_iff (hF : E.IsConflationExact E' F) (E'' : ExactStructure D)
    (S : ShortComplex C) :
    (comap hF E'').Conflation S ↔ E.Conflation S ∧ E''.Conflation (S.map F) := by rfl

/-- Inflation characterization of the pullback exact structure `comap hF E''`. -/
@[simp, grind =]
theorem comap_isInflation_iff (hF : E.IsConflationExact E' F) (E'' : ExactStructure D) {X Y : C}
    (i : X ⟶ Y) :
    (comap hF E'').IsInflation i ↔ E.IsInflation i ∧ E''.IsInflation (F.map i) :=
  (ConflationClass.isInflation_iff (comap hF E'').toConflationClass i).trans
    ⟨fun ⟨_, _, _, hS⟩ ↦ by
      obtain ⟨h₁, h₂⟩ := (comap_conflation_iff hF E'' _).mp hS
      exact ⟨E.isInflation_f h₁, E''.isInflation_f h₂⟩, fun ⟨hi, hFi⟩ ↦ by
      obtain ⟨Z, p, zero, hS⟩ := (ConflationClass.isInflation_iff _ i).mp hi
      exact ⟨Z, p, zero, (comap_conflation_iff hF E'' _).mpr
        ((comap_confl_iff_inf hF E'' hS).mpr hFi)⟩⟩

/-- Deflation characterization of the pullback exact structure `comap hF E''`. -/
@[simp, grind =]
theorem comap_isDeflation_iff (hF : E.IsConflationExact E' F) (E'' : ExactStructure D) {Y Z : C}
    (p : Y ⟶ Z) :
    (comap hF E'').IsDeflation p ↔ E.IsDeflation p ∧ E''.IsDeflation (F.map p) :=
  (ConflationClass.isDeflation_iff (comap hF E'').toConflationClass p).trans
    ⟨fun ⟨_, _, _, hS⟩ ↦ by
      obtain ⟨h₁, h₂⟩ := (comap_conflation_iff hF E'' _).mp hS
      exact ⟨E.isDeflation_g h₁, E''.isDeflation_g h₂⟩, fun ⟨hp, hFp⟩ ↦ by
      obtain ⟨X, i, zero, hS⟩ := (ConflationClass.isDeflation_iff _ p).mp hp
      exact ⟨X, i, zero, (comap_conflation_iff hF E'' _).mpr
        ((comap_confl_iff_def hF E'' hS).mpr hFp)⟩⟩

/-- The pullback exact structure `comap hF E''` refines `E`. -/
theorem comap_le (hF : E.IsConflationExact E' F) (E'' : ExactStructure D) : comap hF E'' ≤ E :=
  fun S hS ↦ ((comap_conflation_iff hF E'' S).mp hS).1

/-- `F` is conflation-exact from `comap hF E''` to `E''`. -/
theorem isConflationExact_comap (hF : E.IsConflationExact E' F) (E'' : ExactStructure D) :
    (comap hF E'').IsConflationExact E'' F :=
  ⟨fun {S} hS ↦ ((comap_conflation_iff hF E'' S).mp hS).2⟩

/-- Universal Galois characterization of `comap hF E''` among exact structures `E₀ ≤ E`. -/
theorem le_comap_iff {E₀ : ExactStructure C} (hF : E.IsConflationExact E' F)
    (E'' : ExactStructure D) (h₀ : E₀ ≤ E) : E₀ ≤ comap hF E'' ↔ E₀.IsConflationExact E'' F :=
  ⟨fun h ↦ ⟨fun {S} hS ↦ ((comap_conflation_iff hF E'' S).mp (h S hS)).2⟩,
    fun h S hS ↦ (comap_conflation_iff hF E'' S).mpr ⟨h₀ S hS, h.map_conflation hS⟩⟩

/-- The `F`-split exact structure on `C` associated to `F : (C, E) → (D, E')`. -/
noncomputable def splitComap (hF : E.IsConflationExact E' F) : ExactStructure C :=
  comap hF (⊥ : ExactStructure D)

/-- Definitional unfolding of `splitComap hF` as `comap hF ⊥`. -/
theorem splitComap_def (hF : E.IsConflationExact E' F) :
    splitComap hF = comap hF (⊥ : ExactStructure D) := by rfl

/-- Conflation characterization of the `F`-split exact structure `splitComap hF`. -/
@[simp, grind =]
theorem splitComap_conflation_iff (hF : E.IsConflationExact E' F) (S : ShortComplex C) :
    (splitComap hF).Conflation S ↔ E.Conflation S ∧ Nonempty (S.map F).Splitting := by
  rw [splitComap_def, comap_conflation_iff, bot_conflation_iff]

/-- Inflation characterization of the `F`-split exact structure `splitComap hF`. -/
@[simp, grind =]
theorem splitComap_isInflation_iff (hF : E.IsConflationExact E' F) {X Y : C} (i : X ⟶ Y) :
    (splitComap hF).IsInflation i ↔ E.IsInflation i ∧ (split D).IsInflation (F.map i) := by
  rw [splitComap_def, comap_isInflation_iff, bot_eq_split]

/-- Deflation characterization of the `F`-split exact structure `splitComap hF`. -/
@[simp, grind =]
theorem splitComap_isDeflation_iff (hF : E.IsConflationExact E' F) {Y Z : C} (p : Y ⟶ Z) :
    (splitComap hF).IsDeflation p ↔ E.IsDeflation p ∧ (split D).IsDeflation (F.map p) := by
  rw [splitComap_def, comap_isDeflation_iff, bot_eq_split]

/-- The `F`-split exact structure `splitComap hF` refines `E`. -/
theorem splitComap_le (hF : E.IsConflationExact E' F) : splitComap hF ≤ E :=
  splitComap_def hF ▸ comap_le hF ⊥

/-- Universal characterization of `splitComap hF` among exact structures `E₀ ≤ E`. -/
theorem le_splitComap_iff {E₀ : ExactStructure C} (hF : E.IsConflationExact E' F) (h₀ : E₀ ≤ E) :
    E₀ ≤ splitComap hF ↔ E₀.IsConflationExact (split D) F := by
  rw [splitComap_def, le_comap_iff hF ⊥ h₀, bot_eq_split]

end FunctorialPullback

section AbelianPullback

variable {A : Type u₁} {B : Type u₂}
variable [Category.{v₁} A] [Abelian A] [Category.{v₂} B] [Abelian B]

/-- Pullback of an exact structure `E''` on an abelian category `B` along an exact functor
`F : A ⥤ B` from an abelian category `A`. -/
noncomputable def abelianComap (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (E'' : ExactStructure B) : ExactStructure A :=
  comap (isConflationExact_abelian F) E''

/-- Definitional unfolding of `abelianComap F E''` as `comap (isConflationExact_abelian F) E''`. -/
theorem abelianComap_def (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (E'' : ExactStructure B) :
    abelianComap F E'' = comap (isConflationExact_abelian F) E'' := by rfl

/-- Conflation characterization of `abelianComap F E''`. -/
@[simp, grind =]
theorem abelianComap_conflation_iff (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (E'' : ExactStructure B) (S : ShortComplex A) :
    (abelianComap F E'').Conflation S ↔ S.ShortExact ∧ E''.Conflation (S.map F) := by
  rw [abelianComap_def, comap_conflation_iff, abelian_conflation]

/-- Inflation characterization of `abelianComap F E''`. -/
@[simp, grind =]
theorem abelianComap_isInflation_iff (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (E'' : ExactStructure B) {X Y : A} (i : X ⟶ Y) :
    (abelianComap F E'').IsInflation i ↔ Mono i ∧ E''.IsInflation (F.map i) := by
  rw [abelianComap_def, comap_isInflation_iff, abelian_isInflation_iff]

/-- Deflation characterization of `abelianComap F E''`. -/
@[simp, grind =]
theorem abelianComap_isDeflation_iff (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (E'' : ExactStructure B) {Y Z : A} (p : Y ⟶ Z) :
    (abelianComap F E'').IsDeflation p ↔ Epi p ∧ E''.IsDeflation (F.map p) := by
  rw [abelianComap_def, comap_isDeflation_iff, abelian_isDeflation_iff]

/-- Universal characterization of `abelianComap F E''` in `ExactStructure A`. -/
@[simp, grind =]
theorem le_abelianComap_iff {E₀ : ExactStructure A} (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (E'' : ExactStructure B) :
    E₀ ≤ abelianComap F E'' ↔ E₀.IsConflationExact E'' F := by
  rw [abelianComap_def, le_comap_iff (isConflationExact_abelian F) E'' (le_abelian E₀)]

end AbelianPullback

section Purity

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private theorem projPure_comp_inf {E : ExactStructure C} {P : ObjectProperty C}
    {X Y W Z V : C} {i : X ⟶ Y} {p : Y ⟶ Z} {hip : i ≫ p = 0}
    {j : Y ⟶ W} {q : W ⟶ V} {hjq : j ≫ q = 0}
    (h₁ : E.Conflation (ShortComplex.mk i p hip) ∧
      ∀ ⦃R : C⦄, P R → ∀ f : R ⟶ Z, ∃ g : R ⟶ Y, g ≫ p = f)
    (h₂ : E.Conflation (ShortComplex.mk j q hjq) ∧
      ∀ ⦃R : C⦄, P R → ∀ f : R ⟶ V, ∃ g : R ⟶ W, g ≫ q = f) :
    ∃ (Q : C) (c : W ⟶ Q) (hc : (i ≫ j) ≫ c = 0),
      E.Conflation (ShortComplex.mk (i ≫ j) c hc) ∧
        ∀ ⦃R : C⦄, P R → ∀ f : R ⟶ Q, ∃ g : R ⟶ W, g ≫ c = f := by
  obtain ⟨Q, c, _, β, hc, _, hcompE, hquotE, hjc, hcβ⟩ := E.exists_conflation_comp h₁.1 h₂.1
  refine ⟨Q, c, hc, hcompE, fun _ hR f ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := h₂.2 hR (f ≫ β)
  have hker : (f - w₀ ≫ c) ≫ β = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hcβ, hw₀, sub_self]
  have hpair := E.isKernelCokernelPair _ hquotE
  obtain ⟨y₀, hy₀⟩ := h₁.2 hR (hpair.lift (f - w₀ ≫ c) hker)
  exact ⟨w₀ + y₀ ≫ j, by
    rw [Preadditive.add_comp, Category.assoc, hjc, ← Category.assoc y₀, hy₀,
      hpair.lift_f (f - w₀ ≫ c) hker, add_sub_cancel]⟩

/-- The `P`-projectively pure exact structure `projectivePure E P` refining `E`, whose conflations
are the `E`-conflations across whose deflation every morphism from an object in `P` lifts. -/
noncomputable def projectivePure (E : ExactStructure C) (P : ObjectProperty C) :
    ExactStructure C :=
  let Q₀ : ObjectProperty (ShortComplex C) := fun S ↦
    E.Conflation S ∧ ∀ ⦃Q : C⦄, P Q → ∀ f : Q ⟶ S.X₃, ∃ g : Q ⟶ S.X₂, g ≫ S.g = f
  have hiso : Q₀.IsClosedUnderIsomorphisms :=
    ⟨fun e hS ↦ ⟨E.conflation_of_iso e hS.1, fun _ hQ f ↦ by
      obtain ⟨g, hg⟩ := hS.2 hQ (f ≫ e.inv.τ₃)
      exact ⟨g ≫ e.hom.τ₂, by
        rw [Category.assoc, e.hom.comm₂₃, ← Category.assoc, hg, Category.assoc,
          ← ShortComplex.comp_τ₃, e.inv_hom_id, ShortComplex.id_τ₃, Category.comp_id]⟩⟩⟩
  let C₀ := ConflationClass.mk Q₀ (fun _ hS ↦ E.isKernelCokernelPair _ hS.1) hiso
  have hax := mkSub_axioms E Q₀ And.left hiso C₀.inflations
    (fun Y Z p ↦ ∀ ⦃Q : C⦄, P Q → ∀ f : Q ⟶ Z, ∃ g : Q ⟶ Y, g ≫ p = f)
    (fun hS ↦ ⟨fun h ↦ C₀.isInflation_f h, fun hi ↦
      C₀.conflation_of_isKernelCokernelPair_of_isInflation (E.isKernelCokernelPair _ hS) hi⟩)
    (fun hS ↦ ⟨And.right, fun h ↦ ⟨hS, h⟩⟩)
    (fun X ↦ (ConflationClass.isInflation_iff _ (𝟙 X)).mpr
      ⟨0, 0, by simp, E.conflation_id_zero X, fun _ _ f ↦ ⟨0, (isZero_zero C).eq_of_tgt _ _⟩⟩)
    (fun _ _ _ f ↦ ⟨f, Category.comp_id f⟩)
    (fun i j _ hi _ hj ↦ by
      obtain ⟨_, _, _, hS₁⟩ := (ConflationClass.isInflation_iff _ i).mp hi
      obtain ⟨_, _, _, hS₂⟩ := (ConflationClass.isInflation_iff _ j).mp hj
      exact (ConflationClass.isInflation_iff _ (i ≫ j)).mpr (projPure_comp_inf hS₁ hS₂))
    (fun _ _ _ hp _ hq _ hQ f ↦
      let ⟨g₁, hg₁⟩ := hq hQ f; let ⟨g₂, hg₂⟩ := hp hQ g₁
      ⟨g₂, by rw [← Category.assoc, hg₂, hg₁]⟩)
    (fun {_ _ _ _ _ _ w v} sq _ hi ↦ by
      obtain ⟨Z, p₀, hp₀, hSE, hL⟩ := (ConflationClass.isInflation_iff _ _).mp hi
      let S₀ := ShortComplex.mk _ p₀ hp₀
      have hcE : E.Conflation (cobaseChange S₀ sq.flip) := E.conflation_cobaseChange hSE sq.flip
      rw [cobaseChange_def] at hcE
      exact (ConflationClass.isInflation_iff _ w).mpr
        ⟨Z, cobaseChangeπ S₀ sq.flip, inr_cobaseChangeπ S₀ sq.flip, hcE, fun _ hR f ↦
          let ⟨g, hg⟩ := hL hR f
          ⟨g ≫ v, (Category.assoc g v _).trans ((congrArg (g ≫ ·)
            (inl_cobaseChangeπ S₀ sq.flip)).trans hg)⟩⟩)
    (fun {_ _ _ _ f _ _ _} sq _ hp _ hQ u ↦
      let ⟨l, hl⟩ := hp hQ (u ≫ f); ⟨sq.lift l u (by rw [hl]), sq.lift_snd _ _ _⟩)
  { Conflation := Q₀, isKernelCokernelPair := fun S hS ↦ E.isKernelCokernelPair S hS.1,
    isClosedUnderIsomorphisms := hiso, isInflation_id := hax.1, isDeflation_id := hax.2.1,
    isInflation_comp := hax.2.2.1, isDeflation_comp := hax.2.2.2.1,
    hasPushouts_inflations := hax.2.2.2.2.1,
    isStableUnderCobaseChange_inflations := hax.2.2.2.2.2.1,
    hasPullbacks_deflations := hax.2.2.2.2.2.2.1,
    isStableUnderBaseChange_deflations := hax.2.2.2.2.2.2.2 }

/-- Conflation characterization of the `P`-projectively pure exact structure
`projectivePure E P`. -/
@[grind =]
theorem projectivePure_conflation_iff (E : ExactStructure C) (P : ObjectProperty C)
    (S : ShortComplex C) :
    (projectivePure E P).Conflation S ↔
      E.Conflation S ∧ ∀ ⦃Q : C⦄, P Q → ∀ f : Q ⟶ S.X₃, ∃ g : Q ⟶ S.X₂, g ≫ S.g = f := by rfl

/-- Deflation characterization of the `P`-projectively pure exact structure
`projectivePure E P`. -/
@[grind =]
theorem projectivePure_isDeflation_iff (E : ExactStructure C) (P : ObjectProperty C) {Y Z : C}
    (p : Y ⟶ Z) :
    (projectivePure E P).IsDeflation p ↔
      E.IsDeflation p ∧ ∀ ⦃Q : C⦄, P Q → ∀ f : Q ⟶ Z, ∃ g : Q ⟶ Y, g ≫ p = f :=
  (ConflationClass.isDeflation_iff (projectivePure E P).toConflationClass p).trans
    ⟨fun ⟨_, _, _, hS⟩ ↦ by
      obtain ⟨h₁, h₂⟩ := (projectivePure_conflation_iff E P _).mp hS
      exact ⟨E.isDeflation_g h₁, h₂⟩, fun ⟨hp, hlift⟩ ↦ by
      obtain ⟨X, i, zero, hS⟩ := (ConflationClass.isDeflation_iff _ p).mp hp
      exact ⟨X, i, zero, (projectivePure_conflation_iff E P _).mpr ⟨hS, hlift⟩⟩⟩

/-- `projectivePure E P` refines `E`. -/
theorem projectivePure_le (E : ExactStructure C) (P : ObjectProperty C) :
    projectivePure E P ≤ E :=
  fun S hS ↦ ((projectivePure_conflation_iff E P S).mp hS).1

/-- Every object satisfying `P` is relatively projective for `projectivePure E P`. -/
theorem isProjective_projectivePure (E : ExactStructure C) (P : ObjectProperty C) {Q : C}
    (hQ : P Q) : (projectivePure E P).isProjective Q :=
  isProjective_iff.mpr fun _ _ _ hp f ↦ ((projectivePure_isDeflation_iff E P _).mp hp).2 hQ f

/-- Universal maximality of `projectivePure E P` among exact structures `E₀ ≤ E`. -/
theorem le_projectivePure_iff {E E₀ : ExactStructure C} {P : ObjectProperty C} (h₀ : E₀ ≤ E) :
    E₀ ≤ projectivePure E P ↔ P ≤ E₀.isProjective :=
  ⟨fun h _ hQ ↦ isProjective_iff.mpr fun _ _ p hp f ↦
    ((projectivePure_isDeflation_iff E P p).mp (le_iff_isDeflation.mp h p hp)).2 hQ f,
    fun h S hS ↦ (projectivePure_conflation_iff E P S).mpr
      ⟨h₀ S hS, fun _ hQ f ↦ isProjective_iff.mp (h _ hQ) (E₀.isDeflation_g hS) f⟩⟩

private theorem injPure_comp_def {E : ExactStructure C} {P : ObjectProperty C}
    {W Y Z X V : C} {i : X ⟶ Y} {p : Y ⟶ Z} {hip : i ≫ p = 0}
    {v : V ⟶ W} {q : W ⟶ Y} {hvq : v ≫ q = 0}
    (h₁ : E.Conflation (ShortComplex.mk i p hip) ∧
      ∀ ⦃R : C⦄, P R → ∀ f : X ⟶ R, ∃ g : Y ⟶ R, i ≫ g = f)
    (h₂ : E.Conflation (ShortComplex.mk v q hvq) ∧
      ∀ ⦃R : C⦄, P R → ∀ f : V ⟶ R, ∃ g : W ⟶ R, v ≫ g = f) :
    ∃ (Q : C) (c : Q ⟶ W) (hc : c ≫ (q ≫ p) = 0),
      E.Conflation (ShortComplex.mk c (q ≫ p) hc) ∧
        ∀ ⦃R : C⦄, P R → ∀ f : Q ⟶ R, ∃ g : W ⟶ R, c ≫ g = f := by
  obtain ⟨Q, c, _, β, hc, _, hcompE, hsubE, hcq, hβc⟩ := E.exists_conflation_comp' h₁.1 h₂.1
  refine ⟨Q, c, hc, hcompE, fun _ hR f ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := h₂.2 hR (β ≫ f)
  have hcoker : β ≫ (f - c ≫ w₀) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, hβc, hw₀, sub_self]
  have hpair := E.isKernelCokernelPair _ hsubE
  obtain ⟨y₀, hy₀⟩ := h₁.2 hR (hpair.desc (f - c ≫ w₀) hcoker)
  exact ⟨w₀ + q ≫ y₀, by
    rw [Preadditive.comp_add, ← Category.assoc, hcq, Category.assoc, hy₀,
      hpair.g_desc (f - c ≫ w₀) hcoker, add_sub_cancel]⟩

/-- The `P`-injectively pure exact structure `injectivePure E P` refining `E`, whose conflations
are the `E`-conflations along whose inflation every morphism into an object in `P` extends. -/
noncomputable def injectivePure (E : ExactStructure C) (P : ObjectProperty C) :
    ExactStructure C :=
  let Q₀ : ObjectProperty (ShortComplex C) := fun S ↦
    E.Conflation S ∧ ∀ ⦃Q : C⦄, P Q → ∀ f : S.X₁ ⟶ Q, ∃ g : S.X₂ ⟶ Q, S.f ≫ g = f
  have hiso : Q₀.IsClosedUnderIsomorphisms :=
    ⟨fun e hS ↦ ⟨E.conflation_of_iso e hS.1, fun _ hQ f ↦ by
      obtain ⟨g, hg⟩ := hS.2 hQ (e.hom.τ₁ ≫ f)
      exact ⟨e.inv.τ₂ ≫ g, by
        rw [← Category.assoc, ← e.inv.comm₁₂, Category.assoc, hg, ← Category.assoc,
          ← ShortComplex.comp_τ₁, e.inv_hom_id, ShortComplex.id_τ₁, Category.id_comp]⟩⟩⟩
  let C₀ := ConflationClass.mk Q₀ (fun _ hS ↦ E.isKernelCokernelPair _ hS.1) hiso
  have hax := mkSub_axioms E Q₀ And.left hiso
    (fun X Y i ↦ ∀ ⦃Q : C⦄, P Q → ∀ f : X ⟶ Q, ∃ g : Y ⟶ Q, i ≫ g = f) C₀.deflations
    (fun hS ↦ ⟨And.right, fun h ↦ ⟨hS, h⟩⟩)
    (fun hS ↦ ⟨fun h ↦ C₀.isDeflation_g h, fun hd ↦
      C₀.conflation_of_isKernelCokernelPair_of_isDeflation (E.isKernelCokernelPair _ hS) hd⟩)
    (fun _ _ _ f ↦ ⟨f, Category.id_comp f⟩)
    (fun X ↦ (ConflationClass.isDeflation_iff _ (𝟙 X)).mpr
      ⟨0, 0, by simp, E.conflation_zero_id X, fun _ _ f ↦ ⟨0, (isZero_zero C).eq_of_src _ _⟩⟩)
    (fun _ _ _ hi _ hj _ hQ f ↦
      let ⟨g₁, hg₁⟩ := hi hQ f; let ⟨g₂, hg₂⟩ := hj hQ g₁
      ⟨g₂, by rw [Category.assoc, hg₂, hg₁]⟩)
    (fun q p _ hq _ hp ↦ by
      obtain ⟨_, _, _, hS₁⟩ := (ConflationClass.isDeflation_iff _ p).mp hp
      obtain ⟨_, _, _, hS₂⟩ := (ConflationClass.isDeflation_iff _ q).mp hq
      exact (ConflationClass.isDeflation_iff _ (q ≫ p)).mpr (injPure_comp_def hS₁ hS₂))
    (fun {_ _ _ _ _ g _ _} sq _ hi _ hQ u ↦
      let ⟨l, hl⟩ := hi hQ (g ≫ u); ⟨sq.desc u l (by rw [hl]), sq.inl_desc _ _ _⟩)
    (fun {_ _ _ _ _ _ v w} sq _ hp ↦ by
      obtain ⟨X₀, i₀, hi₀, hSE, hL⟩ := (ConflationClass.isDeflation_iff _ _).mp hp
      let S₀ := ShortComplex.mk i₀ _ hi₀
      have hcE : E.Conflation (baseChange S₀ sq) := E.conflation_baseChange hSE sq
      rw [baseChange_def] at hcE
      exact (ConflationClass.isDeflation_iff _ w).mpr
        ⟨X₀, baseChangeι S₀ sq, baseChangeι_snd S₀ sq, hcE, fun _ hR f ↦
          let ⟨g, hg⟩ := hL hR f; ⟨v ≫ g, by rw [← Category.assoc, baseChangeι_fst, hg]⟩⟩)
  { Conflation := Q₀, isKernelCokernelPair := fun S hS ↦ E.isKernelCokernelPair S hS.1,
    isClosedUnderIsomorphisms := hiso, isInflation_id := hax.1, isDeflation_id := hax.2.1,
    isInflation_comp := hax.2.2.1, isDeflation_comp := hax.2.2.2.1,
    hasPushouts_inflations := hax.2.2.2.2.1,
    isStableUnderCobaseChange_inflations := hax.2.2.2.2.2.1,
    hasPullbacks_deflations := hax.2.2.2.2.2.2.1,
    isStableUnderBaseChange_deflations := hax.2.2.2.2.2.2.2 }

/-- Conflation characterization of the `P`-injectively pure exact structure
`injectivePure E P`. -/
@[grind =]
theorem injectivePure_conflation_iff (E : ExactStructure C) (P : ObjectProperty C)
    (S : ShortComplex C) :
    (injectivePure E P).Conflation S ↔
      E.Conflation S ∧ ∀ ⦃Q : C⦄, P Q → ∀ f : S.X₁ ⟶ Q, ∃ g : S.X₂ ⟶ Q, S.f ≫ g = f := by rfl

/-- Inflation characterization of the `P`-injectively pure exact structure
`injectivePure E P`. -/
@[grind =]
theorem injectivePure_isInflation_iff (E : ExactStructure C) (P : ObjectProperty C) {X Y : C}
    (i : X ⟶ Y) :
    (injectivePure E P).IsInflation i ↔
      E.IsInflation i ∧ ∀ ⦃Q : C⦄, P Q → ∀ f : X ⟶ Q, ∃ g : Y ⟶ Q, i ≫ g = f :=
  (ConflationClass.isInflation_iff (injectivePure E P).toConflationClass i).trans
    ⟨fun ⟨_, _, _, hS⟩ ↦ by
      obtain ⟨h₁, h₂⟩ := (injectivePure_conflation_iff E P _).mp hS
      exact ⟨E.isInflation_f h₁, h₂⟩, fun ⟨hi, hext⟩ ↦ by
      obtain ⟨Z, p, zero, hS⟩ := (ConflationClass.isInflation_iff _ i).mp hi
      exact ⟨Z, p, zero, (injectivePure_conflation_iff E P _).mpr ⟨hS, hext⟩⟩⟩

/-- `injectivePure E P` refines `E`. -/
theorem injectivePure_le (E : ExactStructure C) (P : ObjectProperty C) :
    injectivePure E P ≤ E :=
  fun S hS ↦ ((injectivePure_conflation_iff E P S).mp hS).1

/-- Every object satisfying `P` is relatively injective for `injectivePure E P`. -/
theorem isInjective_injectivePure (E : ExactStructure C) (P : ObjectProperty C) {Q : C}
    (hQ : P Q) : (injectivePure E P).isInjective Q :=
  isInjective_iff.mpr fun _ _ _ hi f ↦ ((injectivePure_isInflation_iff E P _).mp hi).2 hQ f

/-- Universal maximality of `injectivePure E P` among exact structures `E₀ ≤ E`. -/
theorem le_injectivePure_iff {E E₀ : ExactStructure C} {P : ObjectProperty C} (h₀ : E₀ ≤ E) :
    E₀ ≤ injectivePure E P ↔ P ≤ E₀.isInjective :=
  ⟨fun h _ hQ ↦ isInjective_iff.mpr fun _ _ i hi f ↦
    ((injectivePure_isInflation_iff E P i).mp (le_iff_isInflation.mp h i hi)).2 hQ f,
    fun h S hS ↦ (injectivePure_conflation_iff E P S).mpr
      ⟨h₀ S hS, fun _ hQ f ↦ isInjective_iff.mp (h _ hQ) (E₀.isInflation_f hS) f⟩⟩

/-- Opposite duality: `(projectivePure E P).op = injectivePure E.op P.op`. -/
@[simp, grind =]
theorem op_projectivePure (E : ExactStructure C) (P : ObjectProperty C) :
    (projectivePure E P).op = injectivePure E.op P.op := by
  ext S
  rw [op_conflation, projectivePure_conflation_iff, injectivePure_conflation_iff, op_conflation]
  exact and_congr Iff.rfl
    ⟨fun h _ hQ u ↦ let ⟨l, hl⟩ := h hQ u.unop; ⟨l.op, Quiver.Hom.unop_inj hl⟩,
      fun h _ hQ u ↦ let ⟨l, hl⟩ := h ((P.op_iff _).mpr hQ) u.op; ⟨l.unop, Quiver.Hom.op_inj hl⟩⟩

/-- Opposite duality: `(injectivePure E P).op = projectivePure E.op P.op`. -/
@[simp, grind =]
theorem op_injectivePure (E : ExactStructure C) (P : ObjectProperty C) :
    (injectivePure E P).op = projectivePure E.op P.op := by
  ext S
  rw [op_conflation, injectivePure_conflation_iff, projectivePure_conflation_iff, op_conflation]
  exact and_congr Iff.rfl
    ⟨fun h _ hQ u ↦ let ⟨l, hl⟩ := h hQ u.unop; ⟨l.op, Quiver.Hom.unop_inj hl⟩,
      fun h _ hQ u ↦ let ⟨l, hl⟩ := h ((P.op_iff _).mpr hQ) u.op; ⟨l.unop, Quiver.Hom.op_inj hl⟩⟩

end Purity

section SeparationWitness

private def zmodMulHom (p : ℕ) : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨p • Int.castAddHom (ZMod (p ^ 2)), by
    change p • ((p : ℤ) : ZMod (p ^ 2)) = 0
    rw [nsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ← sq, ZMod.natCast_self]⟩

private def zmodProjHom (p : ℕ) : ZMod (p ^ 2) →+ ZMod p :=
  (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toAddMonoidHom

private lemma zmodMulHom_natCast (p k : ℕ) :
    zmodMulHom p k = ((p * k : ℕ) : ZMod (p ^ 2)) := by
  rw [← Int.cast_natCast k, zmodMulHom, ZMod.lift_coe]; simp [nsmul_eq_mul]

private def zmodPrimeSquareSeq (p : ℕ) [NeZero p] : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (zmodMulHom p)) (AddCommGrpCat.ofHom (zmodProjHom p)) (by
    ext x; rw [← ZMod.natCast_zmod_val x]
    change zmodProjHom p (zmodMulHom p x.val) = 0; rw [zmodMulHom_natCast]; simp [zmodProjHom])

private theorem zmodPrimeSquareSeq_shortExact (p : ℕ) [Fact (1 < p)] :
    (zmodPrimeSquareSeq p).ShortExact := by
  have hp : 1 < p := Fact.out
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  have hp2 : p ^ 2 = p * p := sq p
  refine ShortComplex.ShortExact.mk'
    ((ShortComplex.ab_exact_iff_function_exact _).mpr fun (y : ZMod (p ^ 2)) ↦
      ⟨fun hy ↦ ?_, fun ⟨(x : ZMod p), hx⟩ ↦ ?_⟩)
    ((AddCommGrpCat.mono_iff_injective _).mpr fun (x₁ x₂ : ZMod p) h ↦ ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr fun (z : ZMod p) ↦ ⟨(z.val : ZMod (p ^ 2)), ?_⟩)
  · change (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) y = 0 at hy
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hy
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff y.val p).mp hy
    exact ⟨(k : ZMod p), by
      change zmodMulHom p k = y; rw [zmodMulHom_natCast, ← hk, ZMod.natCast_zmod_val]⟩
  · rw [← hx, ← ZMod.natCast_zmod_val x]
    change zmodProjHom p (zmodMulHom p x.val) = 0; rw [zmodMulHom_natCast]; simp [zmodProjHom]
  · change zmodMulHom p x₁ = zmodMulHom p x₂ at h
    rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, zmodMulHom_natCast,
      zmodMulHom_natCast] at h
    have hlt1 : p * x₁.val < p ^ 2 := hp2 ▸ Nat.mul_lt_mul_of_pos_left x₁.val_lt (by omega)
    have hlt2 : p * x₂.val < p ^ 2 := hp2 ▸ Nat.mul_lt_mul_of_pos_left x₂.val_lt (by omega)
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (by omega) hval)
  · change (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (z.val : ZMod (p ^ 2)) = z
    simp

private theorem not_lift_id_zmodPrimeSquareSeq (p : ℕ) [Fact (1 < p)] :
    ¬ ∃ g : AddCommGrpCat.of (ZMod p) ⟶ AddCommGrpCat.of (ZMod (p ^ 2)),
        g ≫ AddCommGrpCat.ofHom (zmodProjHom p) = 𝟙 (AddCommGrpCat.of (ZMod p)) := by
  have hp : 1 < p := Fact.out
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  rintro ⟨g, hg⟩
  have h1 : (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (g.hom 1) =
      (1 : ZMod p) := ConcreteCategory.congr_hom hg (1 : ZMod p)
  have h0 : p • g.hom 1 = 0 := by
    rw [← map_nsmul g.hom, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hmod : (g.hom 1).val % p = 1 := by
    have hv := congrArg ZMod.val h1; rwa [ZMod.val_natCast, ZMod.val_one] at hv
  rw [nsmul_eq_mul] at h0
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (p * (g.hom 1).val) (p ^ 2)).mp
    (by simpa [ZMod.natCast_zmod_val] using h0)
  have hu_eq : (g.hom 1).val = p * k :=
    Nat.eq_of_mul_eq_mul_left (by omega) (hk.trans (by rw [sq, Nat.mul_assoc]))
  rw [hu_eq, Nat.mul_mod_right] at hmod
  exact Nat.zero_ne_one hmod

private theorem addCommGrp_hom_eq_zero_of_coprime {q p : ℕ} (hcop : Nat.Coprime q p)
    (f : AddCommGrpCat.of (ZMod q) ⟶ AddCommGrpCat.of (ZMod p)) : f = 0 := by
  ext x
  have hq : (q : ℤ) • f x = 0 := by
    exact_mod_cast (show q • f x = 0 by
      rw [← map_nsmul f.hom, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero])
  have hp : (p : ℤ) • f x = 0 := by
    exact_mod_cast (show p • f x = 0 by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  have hgcdZ : ((Nat.gcd q p : ℕ) : ℤ) • f x = 0 := by
    rw [Nat.gcd_eq_gcd_ab q p, add_smul, mul_comm (q : ℤ), mul_smul, hq, smul_zero,
      mul_comm (p : ℤ), mul_smul, hp, smul_zero, add_zero]
  simpa [hcop.gcd_eq_one] using (show Nat.gcd q p • f x = 0 by exact_mod_cast hgcdZ)

/-- The projective-pure exact structure on `AddCommGrpCat.{0}` relative to `{ℤ/2ℤ}`. -/
noncomputable def zmodTwoProjectivePure : ExactStructure AddCommGrpCat.{0} :=
  projectivePure (abelian AddCommGrpCat.{0}) (fun X ↦ Nonempty (X ≅ AddCommGrpCat.of (ZMod 2)))

/-- Definitional unfolding of `zmodTwoProjectivePure`. -/
theorem zmodTwoProjectivePure_def :
    zmodTwoProjectivePure = projectivePure (abelian AddCommGrpCat.{0})
      (fun X ↦ Nonempty (X ≅ AddCommGrpCat.of (ZMod 2))) := by rfl

/-- The projective-pure exact structure on `AddCommGrpCat.{0}` relative to `{ℤ/3ℤ}`. -/
noncomputable def zmodThreeProjectivePure : ExactStructure AddCommGrpCat.{0} :=
  projectivePure (abelian AddCommGrpCat.{0}) (fun X ↦ Nonempty (X ≅ AddCommGrpCat.of (ZMod 3)))

/-- Definitional unfolding of `zmodThreeProjectivePure`. -/
theorem zmodThreeProjectivePure_def :
    zmodThreeProjectivePure = projectivePure (abelian AddCommGrpCat.{0})
      (fun X ↦ Nonempty (X ≅ AddCommGrpCat.of (ZMod 3))) := by rfl

private theorem zmodProjectivePure_conflation_of_coprime {q p : ℕ} [Fact (1 < p)]
    (hcop : Nat.Coprime q p) :
    (projectivePure (abelian AddCommGrpCat.{0})
      (fun X ↦ Nonempty (X ≅ AddCommGrpCat.of (ZMod q)))).Conflation (zmodPrimeSquareSeq p) := by
  refine (projectivePure_conflation_iff _ _ _).mpr
    ⟨(abelian_conflation _).mpr (zmodPrimeSquareSeq_shortExact p), fun _ ⟨e⟩ f ↦ ⟨0, ?_⟩⟩
  have hf0 : e.inv ≫ f = 0 := addCommGrp_hom_eq_zero_of_coprime hcop (e.inv ≫ f)
  rw [zero_comp, ← Iso.hom_inv_id_assoc e f, hf0, comp_zero]

private theorem not_zmodProjectivePure_conflation_self (p : ℕ) [Fact (1 < p)] :
    ¬ (projectivePure (abelian AddCommGrpCat.{0})
      (fun X ↦ Nonempty (X ≅ AddCommGrpCat.of (ZMod p)))).Conflation (zmodPrimeSquareSeq p) :=
  fun hS ↦ not_lift_id_zmodPrimeSquareSeq p
    (((projectivePure_conflation_iff _ _ _).mp hS).2 ⟨Iso.refl _⟩ (𝟙 _))

/-- `zmodTwoProjectivePure` is not contained in `zmodThreeProjectivePure` on `AddCommGrpCat.{0}`,
witnessed by `0 → ℤ/3ℤ → ℤ/9ℤ → ℤ/3ℤ → 0`. -/
theorem not_zmodTwoProjectivePure_le_zmodThreeProjectivePure :
    ¬ (zmodTwoProjectivePure ≤ zmodThreeProjectivePure) := by
  have _ : Fact (1 < 3) := ⟨by decide⟩
  rw [zmodTwoProjectivePure_def, zmodThreeProjectivePure_def]
  exact fun hle ↦ not_zmodProjectivePure_conflation_self 3
    (hle _ (zmodProjectivePure_conflation_of_coprime (q := 2) (p := 3) (by decide)))

/-- `zmodThreeProjectivePure` is not contained in `zmodTwoProjectivePure` on `AddCommGrpCat.{0}`,
witnessed by `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`. -/
theorem not_zmodThreeProjectivePure_le_zmodTwoProjectivePure :
    ¬ (zmodThreeProjectivePure ≤ zmodTwoProjectivePure) := by
  have _ : Fact (1 < 2) := ⟨by decide⟩
  rw [zmodThreeProjectivePure_def, zmodTwoProjectivePure_def]
  exact fun hle ↦ not_zmodProjectivePure_conflation_self 2
    (hle _ (zmodProjectivePure_conflation_of_coprime (q := 3) (p := 2) (by decide)))

/-- Strict containment `ExactStructure.split AddCommGrpCat.{0} < E₂ ⊓ E₃`, witnessed by
`0 → ℤ/5ℤ → ℤ/25ℤ → ℤ/5ℤ → 0`. -/
theorem split_lt_zmodTwoInfThreeProjectivePure :
    split AddCommGrpCat.{0} < zmodTwoProjectivePure ⊓ zmodThreeProjectivePure := by
  have _ : Fact (1 < 5) := ⟨by decide⟩
  refine lt_of_le_not_ge ((bot_eq_split (C := AddCommGrpCat.{0})) ▸ bot_le) fun hle ↦ ?_
  obtain ⟨s⟩ := (split_conflation _).mp
    (hle (zmodPrimeSquareSeq 5) ((inf_conflation_iff _ _ _).mpr ⟨by
      rw [zmodTwoProjectivePure_def]
      exact zmodProjectivePure_conflation_of_coprime (q := 2) (p := 5) (by decide), by
      rw [zmodThreeProjectivePure_def]
      exact zmodProjectivePure_conflation_of_coprime (q := 3) (p := 5) (by decide)⟩))
  exact not_lift_id_zmodPrimeSquareSeq 5 ⟨s.s, s.s_g⟩

/-- Strict containment `E₂ ⊓ E₃ < E₂` on `AddCommGrpCat.{0}`. -/
theorem zmodTwoInfThreeProjectivePure_lt_zmodTwoProjectivePure :
    zmodTwoProjectivePure ⊓ zmodThreeProjectivePure < zmodTwoProjectivePure :=
  lt_of_le_not_ge inf_le_left fun hle ↦
    not_zmodTwoProjectivePure_le_zmodThreeProjectivePure (hle.trans inf_le_right)

/-- Strict containment `E₂ < ExactStructure.abelian AddCommGrpCat.{0}`, witnessed by
`0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`. -/
theorem zmodTwoProjectivePure_lt_abelian :
    zmodTwoProjectivePure < abelian AddCommGrpCat.{0} := by
  have _ : Fact (1 < 2) := ⟨by decide⟩
  exact lt_of_le_not_ge (le_abelian _) fun hle ↦ not_zmodProjectivePure_conflation_self 2
    ((zmodTwoProjectivePure_def ▸ hle) _
      ((abelian_conflation _).mpr (zmodPrimeSquareSeq_shortExact 2)))

end SeparationWitness

end PaperLib.CategoryTheory.Exact.ExactStructure
