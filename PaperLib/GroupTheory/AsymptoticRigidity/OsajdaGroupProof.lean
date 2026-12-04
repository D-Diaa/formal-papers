module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.WallLadders

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Arzhantseva–Osajda Haagerup Non-Property-A Group Witness

Assembles the unconditional properties of `Group.OsajdaGroup` needed to discharge
`Group.arzhantsevaOsajda_haagerup_nonPropertyA` in `PropertyAMonster.lean`:

1. `Group.osajdaGroup_fg`: finite generation of `OsajdaGroup`, from
   `Group.GraphicalPresentation.fg_PGroup`.
2. `Group.osajdaGeneratorSet`: finite symmetric generating set `S ∪ S⁻¹ ⊆ OsajdaGroup`.
3. `Group.osajdaGroup_not_propertyA_witness`: failure of Yu's Property $\mathrm{A}$ at
   `(osajdaGeneratorSet, 1 / 6)`, via `Group.not_propertyA_witness_of_injective_highGirth` applied
   to the sequence of finite cover graphs `CoverVert (osajdaBaseGraph M)` with injective embeddings
   `osajdaPresentation.embedVertex M (coverBaseVert (osajdaBaseGraph M))`.
4. `Group.osajdaGroup_hasHaagerupProperty`: already exported via `public import` of
   `OsajdaGroup.WallLadders`.

## Main declarations

* `Group.osajdaGroup_fg`: `Group.FG OsajdaGroup`.
* `Group.osajdaGeneratorSet`: finite symmetric generating set in `OsajdaGroup`.
* `Group.osajdaGroup_not_propertyA_witness`: obstruction to Property-$\mathrm{A}$ witnesses.
-/

@[expose] public section

namespace Group

/-- `Group.OsajdaGroup` is finitely generated. -/
theorem osajdaGroup_fg : Group.FG OsajdaGroup :=
  osajdaPresentation.fg_PGroup

/-- Finite symmetric generating set `S ∪ S⁻¹` of `Group.OsajdaGroup`. -/
noncomputable def osajdaGeneratorSet : Finset OsajdaGroup :=
  @Finset.image (OsajdaAlpha × Bool) OsajdaGroup (Classical.decEq OsajdaGroup)
    (fun a ↦ osajdaPresentation.mkQuot (evalLetter a)) Finset.univ

/-- Membership characterization for `Group.osajdaGeneratorSet`. -/
@[simp] theorem mem_osajdaGeneratorSet (x : OsajdaGroup) :
    x ∈ osajdaGeneratorSet ↔
      ∃ a : OsajdaAlpha × Bool, osajdaPresentation.mkQuot (evalLetter a) = x := by
  rw [osajdaGeneratorSet, @Finset.mem_image _ _ (Classical.decEq OsajdaGroup)]
  simp only [Finset.mem_univ, true_and]

/-- `Group.OsajdaGroup` admits no `(osajdaGeneratorSet, 1 / 6)`-Property-$\mathrm{A}$ witness,
since the high-girth cover graphs `CoverVert (osajdaBaseGraph M)` embed injectively with edge
jumps in `osajdaGeneratorSet`. -/
theorem osajdaGroup_not_propertyA_witness :
    ¬ (∃ (S : Finset OsajdaGroup) (η : OsajdaGroup → OsajdaGroup → ℝ),
        (∀ x z : OsajdaGroup, 0 ≤ η x z) ∧
        (∀ x : OsajdaGroup, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S : Set OsajdaGroup)) ∧
        (∀ x : OsajdaGroup, ∑ᶠ z : OsajdaGroup, η x z = 1) ∧
        ∀ (x : OsajdaGroup) {k : OsajdaGroup}, k ∈ osajdaGeneratorSet →
          ∑ᶠ z : OsajdaGroup, |η (x * k) z - η x z| < 1 / ((5 : ℝ) + 1)) := by
  refine not_propertyA_witness_of_injective_highGirth osajdaGeneratorSet 5 fun M ↦ ?_
  let Z := osajdaBaseGraph M
  refine ⟨CoverVert Z, inferInstance, inferInstance, coverAdj Z, inferInstance,
    coverVert_nonempty Z, fun _ _ h ↦ coverAdj_symm Z h, coverAdj_irrefl Z,
    coverAdj_minDeg Z, coverAdj_maxDeg Z, ?_,
    osajdaPresentation.embedVertex M (coverBaseVert Z),
    osajda_relatorInjectiveHyp M (coverBaseVert Z), ?_⟩
  · intro k c hk hle hinj hadj
    exact cover_hasNoShortSimpleCycle Z k c hk (by simp only [osajdaGirthParam_def]; omega)
      hinj hadj
  · intro u v huv
    have hstep := osajdaPresentation.embedVertex_step (r := M) (coverBaseVert Z) huv
    rw [hstep, inv_mul_cancel_left, mem_osajdaGeneratorSet]
    exact ⟨osajdaCoverLbl M u v, rfl⟩

end Group
