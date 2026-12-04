module

public import PaperLib.Algebra.MonoidFactorization.Hierarchy

import PaperLib.Algebra.Group.Equiv.FinsuppAut

/-!
# Direct-Sum (`Finsupp`) Transfer for Monoid Factorization

This module establishes that all seven factorization classes on additive commutative monoids
(`IsAtomicAddMonoid`, `IsAntimatterAddMonoid`, `IsACCPAddMonoid`,
`IsBoundedFactorizationAddMonoid`, `IsFiniteFactorizationAddMonoid`, `IsHalfFactorialAddMonoid`,
and `IsUniqueFactorizationAddMonoid`) transfer along direct sums `ι →₀ M`: forward for every
index type `ι`, and equivalently whenever `Nonempty ι`.

## Main declarations

- `Finsupp.reducedAddEquiv`: canonical additive equivalence
  `ReducedAddMonoid (ι →₀ M) ≃+ (ι →₀ ReducedAddMonoid M)`.
- `Finsupp.addIrreducible_iff_of_subsingleton_addUnits`: characterization of additive atoms of
  `ι →₀ M` as standard singletons `Finsupp.single i a` for pointed `M`.
- `Finsupp.pointedAtomEquiv`: canonical bijection between reduced atoms of `ι →₀ M` and
  `ι × {a : ReducedAddMonoid M // AddIrreducible a}` for pointed `M`.
- `Finsupp.addFactorizationEquiv`: canonical additive equivalence
  `AddFactorization (ι →₀ M) ≃+ (ι →₀ AddFactorization M)` for pointed `M`.
- `Finsupp.isAtomicAddMonoid`, `Finsupp.isAntimatterAddMonoid`, `Finsupp.isACCPAddMonoid`,
  `Finsupp.isBoundedFactorizationAddMonoid`, `Finsupp.isFiniteFactorizationAddMonoid`,
  `Finsupp.isHalfFactorialAddMonoid`, `Finsupp.isUniqueFactorizationAddMonoid`: forward transfer
  from `M` to `ι →₀ M`.
- `Finsupp.isAtomicAddMonoid_iff`, `Finsupp.isAntimatterAddMonoid_iff`,
  `Finsupp.isACCPAddMonoid_iff`, `Finsupp.isBoundedFactorizationAddMonoid_iff`,
  `Finsupp.isFiniteFactorizationAddMonoid_iff`, `Finsupp.isHalfFactorialAddMonoid_iff`,
  `Finsupp.isUniqueFactorizationAddMonoid_iff`: exact equivalence between `ι →₀ M` and `M` for
  `[Nonempty ι]`.
-/

public section

open _root_.AddCommMonoid Function PaperLib
open _root_.PaperLib.AddCommMonoid
open scoped PaperLib.Finsupp

namespace Finsupp

/-- The reduced unit quotient of `ι →₀ M` is canonically additively equivalent to
`ι →₀ ReducedAddMonoid M`. -/
@[expose] noncomputable def reducedAddEquiv (ι M : Type*) [AddCommMonoid M] :
    ReducedAddMonoid (ι →₀ M) ≃+ (ι →₀ ReducedAddMonoid M) :=
  let fwdHom : (ι →₀ M) →+ (ι →₀ ReducedAddMonoid M) :=
    Finsupp.mapRange.addMonoidHom toReduced
  let fwd : ReducedAddMonoid (ι →₀ M) →+ (ι →₀ ReducedAddMonoid M) :=
    (unitAddCon (ι →₀ M)).lift fwdHom fun f g hfg ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hfg
      ext i
      have hi : f i + (u : ι →₀ M) i = g i := DFunLike.congr_fun hu i
      have hui : IsAddUnit ((u : ι →₀ M) i) := PaperLib.Finsupp.isAddUnit_iff.mp u.isAddUnit i
      exact toReduced_eq_iff.mpr ⟨hui.addUnit, by simpa [IsAddUnit.addUnit_spec] using hi⟩
  AddEquiv.ofBijective fwd ⟨by
    intro x y hxy
    induction x using ReducedAddMonoid.induction_on with
    | h f =>
      induction y using ReducedAddMonoid.induction_on with
      | h g =>
        classical
        have hcoord : ∀ i : ι, ∃ u : AddUnits M, f i + (u : M) = g i := fun i ↦
          toReduced_eq_iff.mp (DFunLike.congr_fun hxy i)
        choose u hu using hcoord
        have hzero : ∀ i ∉ f.support ∪ g.support, (u i : M) = 0 := fun i hi ↦ by
          have hf0 : f i = 0 :=
            Finsupp.notMem_support_iff.mp (fun h ↦ hi (Finset.mem_union_left _ h))
          have hg0 : g i = 0 :=
            Finsupp.notMem_support_iff.mp (fun h ↦ hi (Finset.mem_union_right _ h))
          have hui := hu i
          rw [hf0, hg0, zero_add] at hui
          exact hui
        let ufin : ι →₀ M := Finsupp.onFinset (f.support ∪ g.support) (fun i ↦ (u i : M))
          fun i hi ↦ by
            by_contra hnot
            exact hi (hzero i hnot)
        have hufin_unit : IsAddUnit ufin := PaperLib.Finsupp.isAddUnit_iff.mpr fun i ↦ ⟨u i, rfl⟩
        have hsum : f + ufin = g := Finsupp.ext fun i ↦ hu i
        exact (AddCon.eq (unitAddCon (ι →₀ M))).mpr (unitAddCon_rel.mpr ⟨hufin_unit.addUnit,
          by simpa [IsAddUnit.addUnit_spec] using hsum⟩),
    fun y ↦ by
      classical
      choose x hx using fun i ↦ toReduced_surjective (y i)
      let f : ι →₀ M := Finsupp.onFinset y.support (fun i ↦ if i ∈ y.support then x i else 0)
        fun i hi ↦ by
          by_contra hnot
          simp [hnot] at hi
      refine ⟨toReduced f, Finsupp.ext fun i ↦ ?_⟩
      change toReduced (f i) = y i
      have hfi : f i = if i ∈ y.support then x i else 0 := rfl
      rw [hfi]
      split_ifs with hi
      · exact hx i
      · rw [map_zero]
        exact (Finsupp.notMem_support_iff.mp hi).symm⟩

/-- Evaluation of `Finsupp.reducedAddEquiv ι M` on `toReduced f`. -/
@[simp, grind =]
lemma reducedAddEquiv_toReduced {ι M : Type*} [AddCommMonoid M] (f : ι →₀ M) :
    reducedAddEquiv ι M (toReduced f) = Finsupp.mapRange toReduced (map_zero _) f :=
  rfl

/-- In a pointed additive commutative monoid `M`, the atoms of `ι →₀ M` are precisely the
standard singletons `Finsupp.single i a` where `a` is an atom of `M`. -/
theorem addIrreducible_iff_of_subsingleton_addUnits {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (x : ι →₀ M) :
    AddIrreducible x ↔ ∃ (i : ι) (a : M), AddIrreducible a ∧ x = Finsupp.single i a := by
  classical
  constructor
  · intro hx
    have hx0 : x ≠ 0 := hx.ne_zero
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
    have hxi0 : x i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hdec : x = Finsupp.single i (x i) + x.erase i := (Finsupp.single_add_erase i x).symm
    rcases (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp hx).2 _ _
        hdec with hs | he
    · exact absurd hs (Finsupp.single_ne_zero.mpr hxi0)
    · rw [he, add_zero] at hdec
      refine ⟨i, x i, ?_, hdec⟩
      rw [PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits]
      refine ⟨hxi0, fun a b hab ↦ ?_⟩
      have hsingle : Finsupp.single i (x i) = Finsupp.single i a + Finsupp.single i b := by
        rw [← Finsupp.single_add, hab]
      rcases (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp
          (hdec ▸ hx)).2 _ _ hsingle with ha | hb
      · exact Or.inl (by simpa using congrArg (fun f ↦ f i) ha)
      · exact Or.inr (by simpa using congrArg (fun f ↦ f i) hb)
  · rintro ⟨i, a, ha, rfl⟩
    rw [PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits]
    refine ⟨Finsupp.single_ne_zero.mpr ha.ne_zero, fun u v huv ↦ ?_⟩
    have hi : a = u i + v i := by
      have h := DFunLike.congr_fun huv i
      rwa [Finsupp.add_apply, Finsupp.single_eq_same] at h
    have hj : ∀ j ≠ i, u j = 0 ∧ v j = 0 := fun j hne ↦ by
      have h := DFunLike.congr_fun huv j
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne] at h
      have hunit := _root_.IsAddUnit.add_iff.mp (h ▸ isAddUnit_zero)
      exact ⟨isAddUnit_iff_eq_zero.mp hunit.1, isAddUnit_iff_eq_zero.mp hunit.2⟩
    rcases (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp ha).2
        (u i) (v i) hi with hu | hv
    · refine Or.inl (Finsupp.ext fun j ↦ ?_)
      by_cases hji : j = i
      · exact hji ▸ hu
      · exact (hj j hji).1
    · refine Or.inr (Finsupp.ext fun j ↦ ?_)
      by_cases hji : j = i
      · exact hji ▸ hv
      · exact (hj j hji).2

/-- For a pointed additive commutative monoid `M`, the reduced atoms of `ι →₀ M` correspond
bijectively to pairs `(i, a)` of a coordinate `i : ι` and a reduced atom `a` of `M`. -/
noncomputable def pointedAtomEquiv (ι M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    {b : ReducedAddMonoid (ι →₀ M) // AddIrreducible b} ≃
      ι × {a : ReducedAddMonoid M // AddIrreducible a} :=
  let hspec : ∀ b : {b : ReducedAddMonoid (ι →₀ M) // AddIrreducible b},
      ∃ (i : ι) (a : M), AddIrreducible a ∧ (toReducedEquiv (ι →₀ M)).symm b.1 =
        Finsupp.single i a := fun b ↦
    (addIrreducible_iff_of_subsingleton_addUnits _).mp
      (addIrreducible_toReduced_iff.mp (by simpa using b.2))
  { toFun := fun b ↦
      (Classical.choose (hspec b),
        ⟨toReduced (Classical.choose (Classical.choose_spec (hspec b))),
          addIrreducible_toReduced_iff.mpr
            (Classical.choose_spec (Classical.choose_spec (hspec b))).1⟩)
    invFun := fun p ↦
      ⟨toReduced (Finsupp.single p.1 ((toReducedEquiv M).symm p.2.1)),
        addIrreducible_toReduced_iff.mpr
          ((addIrreducible_iff_of_subsingleton_addUnits _).mpr ⟨p.1,
            (toReducedEquiv M).symm p.2.1,
            addIrreducible_toReduced_iff.mp (by simpa using p.2.2), rfl⟩)⟩
    left_inv := fun b ↦ by
      apply Subtype.ext
      dsimp only
      have heq := (Classical.choose_spec (Classical.choose_spec (hspec b))).2
      let a₀ := Classical.choose (Classical.choose_spec (hspec b))
      have ha₀ : (toReducedEquiv M).symm (toReduced a₀) = a₀ :=
        (toReducedEquiv M).symm_apply_apply a₀
      change toReduced (Finsupp.single _ ((toReducedEquiv M).symm (toReduced a₀))) = b.1
      rw [ha₀, ← heq, toReduced_toReducedEquiv_symm]
    right_inv := fun p ↦ by
      dsimp only
      let b : {b : ReducedAddMonoid (ι →₀ M) // AddIrreducible b} :=
        ⟨toReduced (Finsupp.single p.1 ((toReducedEquiv M).symm p.2.1)),
          addIrreducible_toReduced_iff.mpr
            ((addIrreducible_iff_of_subsingleton_addUnits _).mpr ⟨p.1,
              (toReducedEquiv M).symm p.2.1,
              addIrreducible_toReduced_iff.mp (by simpa using p.2.2), rfl⟩)⟩
      let i := Classical.choose (hspec b)
      let a := Classical.choose (Classical.choose_spec (hspec b))
      have ha : AddIrreducible a := (Classical.choose_spec (Classical.choose_spec (hspec b))).1
      have heq : (toReducedEquiv (ι →₀ M)).symm b.1 = Finsupp.single i a :=
        (Classical.choose_spec (Classical.choose_spec (hspec b))).2
      have hsymm : (toReducedEquiv (ι →₀ M)).symm b.1 =
          Finsupp.single p.1 ((toReducedEquiv M).symm p.2.1) := by
        change (toReducedEquiv (ι →₀ M)).symm (toReduced _) = _
        rw [← toReducedEquiv_apply, (toReducedEquiv (ι →₀ M)).symm_apply_apply]
      have hs : Finsupp.single i a = Finsupp.single p.1 ((toReducedEquiv M).symm p.2.1) :=
        heq.symm.trans hsymm
      have hi : i = p.1 := by
        by_contra hne
        have h := DFunLike.congr_fun hs i
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h
        exact ha.ne_zero h
      have ha_eq : a = (toReducedEquiv M).symm p.2.1 := by
        have h := DFunLike.congr_fun hs i
        rw [Finsupp.single_eq_same, hi, Finsupp.single_eq_same] at h
        exact h
      change (i, ⟨toReduced a, _⟩) = p
      ext
      · exact hi
      · simp [ha_eq] }

/-- For a pointed additive commutative monoid `M`, formal factorizations over `ι →₀ M` are
canonically equivalent to finitely supported families of formal factorizations over `M`. -/
noncomputable def addFactorizationEquiv (ι M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    AddFactorization (ι →₀ M) ≃+ (ι →₀ AddFactorization M) :=
  (Finsupp.domCongr (pointedAtomEquiv ι M)).trans Finsupp.curryAddEquiv

private lemma addFactorizationEquiv_symm_single_single {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι)
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) (n : ℕ) :
    (addFactorizationEquiv ι M).symm (Finsupp.single i (Finsupp.single a n)) =
      Finsupp.single ((pointedAtomEquiv ι M).symm (i, a)) n := by
  rw [addFactorizationEquiv, AddEquiv.symm_trans_apply, Finsupp.curryAddEquiv_symm_apply,
    Finsupp.uncurry_single, Finsupp.domCongr_symm, PaperLib.Finsupp.domCongr_single]

private lemma addFactorizationEquiv_symm_single {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (w : AddFactorization M) :
    (toReducedEquiv (ι →₀ M)).symm
      (addFactorizationMap (ι →₀ M) ((addFactorizationEquiv ι M).symm (Finsupp.single i w))) =
      Finsupp.single i ((toReducedEquiv M).symm (addFactorizationMap M w)) := by
  refine w.induction ?_ ?_
  · simp
  · intro a n f _ _ ih
    have hatom : (toReducedEquiv (ι →₀ M)).symm ↑((pointedAtomEquiv ι M).symm (i, a)) =
        Finsupp.single i ((toReducedEquiv M).symm a.1) := by
      change (toReducedEquiv (ι →₀ M)).symm
        (toReduced (Finsupp.single i ((toReducedEquiv M).symm a.1))) =
        Finsupp.single i ((toReducedEquiv M).symm a.1)
      rw [← toReducedEquiv_apply, (toReducedEquiv (ι →₀ M)).symm_apply_apply]
    rw [Finsupp.single_add, map_add (addFactorizationEquiv ι M).symm,
      map_add (addFactorizationMap (ι →₀ M)), map_add (toReducedEquiv (ι →₀ M)).symm, ih,
      addFactorizationEquiv_symm_single_single, addFactorizationMap_single,
      map_nsmul (toReducedEquiv (ι →₀ M)).symm, hatom, Finsupp.smul_single,
      map_add (addFactorizationMap M), addFactorizationMap_single,
      map_add (toReducedEquiv M).symm, map_nsmul (toReducedEquiv M).symm, Finsupp.single_add]

private lemma addFactorizationLength_symm_single {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (w : AddFactorization M) :
    addFactorizationLength (ι →₀ M)
      ((addFactorizationEquiv ι M).symm (Finsupp.single i w)) = addFactorizationLength M w := by
  refine w.induction ?_ ?_
  · simp
  · intro a n f _ _ ih
    rw [Finsupp.single_add, map_add (addFactorizationEquiv ι M).symm,
      map_add (addFactorizationLength (ι →₀ M)), ih, addFactorizationEquiv_symm_single_single,
      addFactorizationLength_single, map_add (addFactorizationLength M),
      addFactorizationLength_single]

private lemma addFactorizationMap_symm_apply {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (g : ι →₀ AddFactorization M) (j : ι) :
    (toReducedEquiv (ι →₀ M)).symm
      (addFactorizationMap (ι →₀ M) ((addFactorizationEquiv ι M).symm g)) j =
      (toReducedEquiv M).symm (addFactorizationMap M (g j)) := by
  refine g.induction ?_ ?_
  · simp
  · intro i w f hi _ ih
    rw [map_add (addFactorizationEquiv ι M).symm, map_add (addFactorizationMap (ι →₀ M)),
      map_add (toReducedEquiv (ι →₀ M)).symm, Finsupp.add_apply,
      addFactorizationEquiv_symm_single, ih, Finsupp.add_apply]
    by_cases hij : j = i
    · subst hij
      simp [Finsupp.notMem_support_iff.mp hi]
    · simp [hij]

private lemma addFactorizationLength_eq_sum {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (z : AddFactorization (ι →₀ M)) :
    addFactorizationLength (ι →₀ M) z =
      (addFactorizationEquiv ι M z).sum fun _ w ↦ addFactorizationLength M w := by
  let g := addFactorizationEquiv ι M z
  have hg : z = (addFactorizationEquiv ι M).symm g :=
    ((addFactorizationEquiv ι M).symm_apply_apply z).symm
  conv_lhs => rw [hg]
  change addFactorizationLength (ι →₀ M) ((addFactorizationEquiv ι M).symm g) =
    g.sum fun _ w ↦ addFactorizationLength M w
  refine g.induction ?_ ?_
  · simp
  · intro i w f _ _ ih
    rw [map_add (addFactorizationEquiv ι M).symm, map_add (addFactorizationLength (ι →₀ M)),
      addFactorizationLength_symm_single, ih,
      Finsupp.sum_add_index' (fun _ ↦ map_zero (addFactorizationLength M))
        (fun _ w₁ w₂ ↦ map_add (addFactorizationLength M) w₁ w₂),
      Finsupp.sum_single_index (h := fun (_ : ι) (w : AddFactorization M) ↦
        addFactorizationLength M w) (map_zero (addFactorizationLength M))]

private lemma mem_addFactorizationsOf_iff_coord {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] {f : ι →₀ M} {z : AddFactorization (ι →₀ M)} :
    z ∈ addFactorizationsOf f ↔
      ∀ i : ι, addFactorizationEquiv ι M z i ∈ addFactorizationsOf (f i) := by
  rw [mem_addFactorizationsOf_iff]
  have h1 : addFactorizationMap (ι →₀ M) z = toReduced f ↔
      (toReducedEquiv (ι →₀ M)).symm (addFactorizationMap (ι →₀ M) z) = f := by
    rw [← toReducedEquiv_apply, (toReducedEquiv (ι →₀ M)).symm_apply_eq]
  rw [h1, Finsupp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hz : z = (addFactorizationEquiv ι M).symm (addFactorizationEquiv ι M z) :=
    ((addFactorizationEquiv ι M).symm_apply_apply z).symm
  conv_lhs => rw [hz, addFactorizationMap_symm_apply]
  rw [mem_addFactorizationsOf_iff, ← toReducedEquiv_apply, (toReducedEquiv M).symm_apply_eq]

private lemma isAtomicAddMonoid_of_subsingleton {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsAtomicAddMonoid M] : IsAtomicAddMonoid (ι →₀ M) where
  exists_factorization f _ := by
    classical
    choose w hw using fun i ↦ IsAtomicAddMonoid.addFactorizationsOf_nonempty (f i)
    let g : ι →₀ AddFactorization M := Finsupp.onFinset f.support
      (fun i ↦ if i ∈ f.support then w i else 0) fun i hi ↦ by
        by_contra hnot
        simp [hnot] at hi
    refine ⟨(addFactorizationEquiv ι M).symm g, mem_addFactorizationsOf_iff_coord.mpr fun i ↦ ?_⟩
    rw [(addFactorizationEquiv ι M).apply_symm_apply]
    have hgi : g i = if i ∈ f.support then w i else 0 := rfl
    rw [hgi]
    split_ifs with hi
    · exact hw i
    · have hf0 : f i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [hf0, addFactorizationsOf_zero]
      exact Set.mem_singleton 0

/-- If `M` is atomic, then `ι →₀ M` is atomic for every index type `ι`. -/
theorem isAtomicAddMonoid (ι : Type*) {M : Type*} [AddCommMonoid M] [IsAtomicAddMonoid M] :
    IsAtomicAddMonoid (ι →₀ M) := by
  have _ : IsAtomicAddMonoid (ReducedAddMonoid M) :=
    (PaperLib.reducedAddMonoid_isAtomicAddMonoid_iff M).mpr inferInstance
  have _ : IsAtomicAddMonoid (ι →₀ ReducedAddMonoid M) := isAtomicAddMonoid_of_subsingleton
  rw [← PaperLib.reducedAddMonoid_isAtomicAddMonoid_iff]
  exact (PaperLib.AddEquiv.isAtomicAddMonoid_iff (reducedAddEquiv ι M)).mpr inferInstance

private lemma isAntimatterAddMonoid_of_subsingleton {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsAntimatterAddMonoid M] : IsAntimatterAddMonoid (ι →₀ M) where
  not_addIrreducible x hx := by
    obtain ⟨i, a, ha, _⟩ := (addIrreducible_iff_of_subsingleton_addUnits x).mp hx
    exact IsAntimatterAddMonoid.not_addIrreducible a ha

/-- If `M` is antimatter, then `ι →₀ M` is antimatter for every index type `ι`. -/
theorem isAntimatterAddMonoid (ι : Type*) {M : Type*} [AddCommMonoid M]
    [IsAntimatterAddMonoid M] : IsAntimatterAddMonoid (ι →₀ M) := by
  have _ : IsAntimatterAddMonoid (ReducedAddMonoid M) :=
    (PaperLib.reducedAddMonoid_isAntimatterAddMonoid_iff M).mpr inferInstance
  have _ : IsAntimatterAddMonoid (ι →₀ ReducedAddMonoid M) :=
    isAntimatterAddMonoid_of_subsingleton
  rw [← PaperLib.reducedAddMonoid_isAntimatterAddMonoid_iff]
  exact (PaperLib.AddEquiv.isAntimatterAddMonoid_iff (reducedAddEquiv ι M)).mpr inferInstance

private lemma isACCPAddMonoid_of_subsingleton {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsACCPAddMonoid M] : IsACCPAddMonoid (ι →₀ M) := by
  classical
  rw [isACCPAddMonoid_iff_not_exists_strict_chain]
  rintro ⟨f, hf⟩
  choose d hfd using fun n ↦ (hf n).1
  have hsupp : ∀ n : ℕ, (f n).support ⊆ (f 0).support := by
    intro n
    induction n with
    | zero => exact fun _ h ↦ h
    | succ n ih =>
      intro i hi
      apply ih
      rw [Finsupp.mem_support_iff] at hi ⊢
      intro h0
      have heq : 0 = f (n + 1) i + d n i := by
        rw [← h0, DFunLike.congr_fun (hfd n) i, Finsupp.add_apply]
      have hunit := _root_.IsAddUnit.add_iff.mp (heq ▸ isAddUnit_zero)
      exact hi (isAddUnit_iff_eq_zero.mp hunit.1)
  have hex_i : ∀ n : ℕ, ∃ i : (f 0).support, ¬ ∃ e : M, f (n + 1) i.1 = f n i.1 + e := fun n ↦ by
    by_contra hnot
    push Not at hnot
    choose e he using hnot
    let efin : ι →₀ M := Finsupp.onFinset (f 0).support
      (fun i ↦ if hi : i ∈ (f 0).support then e ⟨i, hi⟩ else 0) fun i hi ↦ by
        by_contra hni
        simp [hni] at hi
    refine (hf n).2 ⟨efin, Finsupp.ext fun i ↦ ?_⟩
    rw [Finsupp.add_apply]
    change f (n + 1) i = f n i + if hi : i ∈ (f 0).support then e ⟨i, hi⟩ else 0
    split_ifs with hi
    · exact he ⟨i, hi⟩
    · have hfn : f n i = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ hi (hsupp n h))
      have hfn1 : f (n + 1) i = 0 :=
        Finsupp.notMem_support_iff.mp (fun h ↦ hi (hsupp (n + 1) h))
      rw [hfn, hfn1, add_zero]
  choose idx hidx using hex_i
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
  have hnext : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ¬ ∃ e : M, f (m + 1) i₀.1 = f m i₀.1 + e := fun n ↦ by
    by_contra hnot
    push Not at hnot
    have hsub : (idx ⁻¹' {i₀}) ⊆ ↑(Finset.range (n + 1)) := fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hmn : n < m := by omega
      have hdm : ¬ ∃ e : M, f (m + 1) i₀.1 = f m i₀.1 + e := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hm
        rw [← hm]
        exact hidx m
      exact hdm (hnot m hmn)
    have _ : Finite ↑(idx ⁻¹' {i₀}) := ((Finset.finite_toSet _).subset hsub).to_subtype
    exact not_finite ↑(idx ⁻¹' {i₀})
  have hdiff : ∀ a b : ℕ, a ≤ b → ∃ s : M, f a i₀.1 = f b i₀.1 + s := fun a b hab ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => exact ⟨0, (add_zero _).symm⟩
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih (Nat.le_add_right a k)
      refine ⟨d (a + k) i₀.1 + s, ?_⟩
      rw [hs, DFunLike.congr_fun (hfd (a + k)) i₀.1, Finsupp.add_apply, add_assoc]
      rfl
  let seq : ℕ → ℕ := Nat.rec (Classical.choose (hnext 0)) fun _ n ↦ Classical.choose (hnext n)
  have hseq_lt : ∀ k : ℕ, seq k < seq (k + 1) := fun k ↦
    (Classical.choose_spec (hnext (seq k))).1
  have hseq_strict : ∀ k : ℕ, ¬ ∃ e : M, f (seq k + 1) i₀.1 = f (seq k) i₀.1 + e := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hnext 0)).2
    | succ k => exact (Classical.choose_spec (hnext (seq k))).2
  have hchain : ∀ k : ℕ,
      (∃ s : M, f (seq k) i₀.1 = f (seq (k + 1)) i₀.1 + s) ∧
        ¬ ∃ e : M, f (seq (k + 1)) i₀.1 = f (seq k) i₀.1 + e := by
    intro k
    refine ⟨hdiff (seq k) (seq (k + 1)) (Nat.le_of_lt (hseq_lt k)), ?_⟩
    rintro ⟨e, he⟩
    obtain ⟨s, hs⟩ := hdiff (seq k + 1) (seq (k + 1)) (hseq_lt k)
    refine hseq_strict k ⟨e + s, ?_⟩
    rw [hs, he, add_assoc]
  exact (isACCPAddMonoid_iff_not_exists_strict_chain M).mp inferInstance
    ⟨fun k ↦ f (seq k) i₀.1, hchain⟩

/-- If `M` satisfies ACCP, then `ι →₀ M` satisfies ACCP for every index type `ι`. -/
theorem isACCPAddMonoid (ι : Type*) {M : Type*} [AddCommMonoid M] [IsACCPAddMonoid M] :
    IsACCPAddMonoid (ι →₀ M) := by
  have _ : IsACCPAddMonoid (ReducedAddMonoid M) :=
    (PaperLib.reducedAddMonoid_isACCPAddMonoid_iff M).mpr inferInstance
  have _ : IsACCPAddMonoid (ι →₀ ReducedAddMonoid M) := isACCPAddMonoid_of_subsingleton
  rw [← PaperLib.reducedAddMonoid_isACCPAddMonoid_iff]
  exact (PaperLib.AddEquiv.isACCPAddMonoid_iff (reducedAddEquiv ι M)).mpr inferInstance

private lemma isBoundedFactorizationAddMonoid_of_subsingleton {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsBoundedFactorizationAddMonoid M] :
    IsBoundedFactorizationAddMonoid (ι →₀ M) := by
  let _ : IsAtomicAddMonoid (ι →₀ M) := isAtomicAddMonoid_of_subsingleton
  refine { finite_lengths := fun f ↦ ?_ }
  have hbdd : ∀ i : ι, ∃ N : ℕ, ∀ n ∈ addFactorizationLengths (f i), n ≤ N := fun i ↦
    Set.finite_iff_bddAbove.mp (IsBoundedFactorizationAddMonoid.finite_lengths (f i))
  choose N hN using hbdd
  refine (Set.finite_Iic (∑ i ∈ f.support, N i)).subset ?_
  intro l hl
  obtain ⟨z, hz, rfl⟩ := mem_addFactorizationLengths_iff.mp hl
  rw [Set.mem_Iic, addFactorizationLength_eq_sum]
  have hsupp : (addFactorizationEquiv ι M z).support ⊆ f.support := fun i hi ↦ by
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro hf0
    have hmem := mem_addFactorizationsOf_iff_coord.mp hz i
    rw [hf0, addFactorizationsOf_zero, Set.mem_singleton_iff] at hmem
    exact hi hmem
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ map_zero _)]
  refine Finset.sum_le_sum fun i _ ↦ hN i _ ?_
  exact mem_addFactorizationLengths_iff.mpr
    ⟨addFactorizationEquiv ι M z i, mem_addFactorizationsOf_iff_coord.mp hz i, rfl⟩

/-- If `M` is a bounded factorization monoid, then `ι →₀ M` is a bounded factorization monoid
for every index type `ι`. -/
theorem isBoundedFactorizationAddMonoid (ι : Type*) {M : Type*} [AddCommMonoid M]
    [IsBoundedFactorizationAddMonoid M] : IsBoundedFactorizationAddMonoid (ι →₀ M) := by
  have _ : IsBoundedFactorizationAddMonoid (ReducedAddMonoid M) :=
    (PaperLib.reducedAddMonoid_isBoundedFactorizationAddMonoid_iff M).mpr inferInstance
  have _ : IsBoundedFactorizationAddMonoid (ι →₀ ReducedAddMonoid M) :=
    isBoundedFactorizationAddMonoid_of_subsingleton
  rw [← PaperLib.reducedAddMonoid_isBoundedFactorizationAddMonoid_iff]
  exact (PaperLib.AddEquiv.isBoundedFactorizationAddMonoid_iff (reducedAddEquiv ι M)).mpr
    inferInstance

private lemma isFiniteFactorizationAddMonoid_of_subsingleton {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsFiniteFactorizationAddMonoid M] :
    IsFiniteFactorizationAddMonoid (ι →₀ M) := by
  let _ : IsAtomicAddMonoid (ι →₀ M) := isAtomicAddMonoid_of_subsingleton
  refine { finite_factorizations := fun f ↦ ?_ }
  have _ : ∀ i : f.support, Finite (addFactorizationsOf (f i.1)) := fun i ↦
    (IsFiniteFactorizationAddMonoid.finite_factorizations (f i.1)).to_subtype
  let φ : addFactorizationsOf f → ∀ i : f.support, addFactorizationsOf (f i.1) := fun z i ↦
    ⟨addFactorizationEquiv ι M z.1 i.1, mem_addFactorizationsOf_iff_coord.mp z.2 i.1⟩
  have hφ_inj : Injective φ := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    apply Subtype.ext
    apply (addFactorizationEquiv ι M).injective
    refine Finsupp.ext fun i ↦ ?_
    by_cases hi : i ∈ f.support
    · exact congrArg Subtype.val (congrFun heq ⟨i, hi⟩)
    · have hf0 : f i = 0 := Finsupp.notMem_support_iff.mp hi
      have h1 := mem_addFactorizationsOf_iff_coord.mp hz₁ i
      have h2 := mem_addFactorizationsOf_iff_coord.mp hz₂ i
      rw [hf0, addFactorizationsOf_zero, Set.mem_singleton_iff] at h1 h2
      rw [h1, h2]
  have hfin_type : Finite (addFactorizationsOf f) := Finite.of_injective φ hφ_inj
  exact Set.toFinite (addFactorizationsOf f)

/-- If `M` is a finite factorization monoid, then `ι →₀ M` is a finite factorization monoid for
every index type `ι`. -/
theorem isFiniteFactorizationAddMonoid (ι : Type*) {M : Type*} [AddCommMonoid M]
    [IsFiniteFactorizationAddMonoid M] : IsFiniteFactorizationAddMonoid (ι →₀ M) := by
  have _ : IsFiniteFactorizationAddMonoid (ReducedAddMonoid M) :=
    (PaperLib.reducedAddMonoid_isFiniteFactorizationAddMonoid_iff M).mpr inferInstance
  have _ : IsFiniteFactorizationAddMonoid (ι →₀ ReducedAddMonoid M) :=
    isFiniteFactorizationAddMonoid_of_subsingleton
  rw [← PaperLib.reducedAddMonoid_isFiniteFactorizationAddMonoid_iff]
  exact (PaperLib.AddEquiv.isFiniteFactorizationAddMonoid_iff (reducedAddEquiv ι M)).mpr
    inferInstance

private lemma isHalfFactorialAddMonoid_of_subsingleton {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsHalfFactorialAddMonoid M] :
    IsHalfFactorialAddMonoid (ι →₀ M) := by
  let _ : IsAtomicAddMonoid (ι →₀ M) := isAtomicAddMonoid_of_subsingleton
  refine { subsingleton_lengths := fun f l₁ hl₁ l₂ hl₂ ↦ ?_ }
  obtain ⟨z₁, hz₁, rfl⟩ := mem_addFactorizationLengths_iff.mp hl₁
  obtain ⟨z₂, hz₂, rfl⟩ := mem_addFactorizationLengths_iff.mp hl₂
  rw [addFactorizationLength_eq_sum, addFactorizationLength_eq_sum]
  have hsupp : ∀ z ∈ addFactorizationsOf f, (addFactorizationEquiv ι M z).support ⊆ f.support :=
    fun z hz i hi ↦ by
      rw [Finsupp.mem_support_iff] at hi ⊢
      intro hf0
      have hmem := mem_addFactorizationsOf_iff_coord.mp hz i
      rw [hf0, addFactorizationsOf_zero, Set.mem_singleton_iff] at hmem
      exact hi hmem
  rw [Finsupp.sum_of_support_subset _ (hsupp z₁ hz₁) _ (fun _ _ ↦ map_zero _),
    Finsupp.sum_of_support_subset _ (hsupp z₂ hz₂) _ (fun _ _ ↦ map_zero _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact IsHalfFactorialAddMonoid.subsingleton_lengths (f i)
    (mem_addFactorizationLengths_iff.mpr
      ⟨addFactorizationEquiv ι M z₁ i, mem_addFactorizationsOf_iff_coord.mp hz₁ i, rfl⟩)
    (mem_addFactorizationLengths_iff.mpr
      ⟨addFactorizationEquiv ι M z₂ i, mem_addFactorizationsOf_iff_coord.mp hz₂ i, rfl⟩)

/-- If `M` is half-factorial, then `ι →₀ M` is half-factorial for every index type `ι`. -/
theorem isHalfFactorialAddMonoid (ι : Type*) {M : Type*} [AddCommMonoid M]
    [IsHalfFactorialAddMonoid M] : IsHalfFactorialAddMonoid (ι →₀ M) := by
  have _ : IsHalfFactorialAddMonoid (ReducedAddMonoid M) :=
    (PaperLib.reducedAddMonoid_isHalfFactorialAddMonoid_iff M).mpr inferInstance
  have _ : IsHalfFactorialAddMonoid (ι →₀ ReducedAddMonoid M) :=
    isHalfFactorialAddMonoid_of_subsingleton
  rw [← PaperLib.reducedAddMonoid_isHalfFactorialAddMonoid_iff]
  exact (PaperLib.AddEquiv.isHalfFactorialAddMonoid_iff (reducedAddEquiv ι M)).mpr inferInstance

private lemma isUniqueFactorizationAddMonoid_of_subsingleton {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsUniqueFactorizationAddMonoid M] :
    IsUniqueFactorizationAddMonoid (ι →₀ M) := by
  let _ : IsAtomicAddMonoid (ι →₀ M) := isAtomicAddMonoid_of_subsingleton
  refine { subsingleton_factorizations := fun f z₁ hz₁ z₂ hz₂ ↦ ?_ }
  apply (addFactorizationEquiv ι M).injective
  refine Finsupp.ext fun i ↦ ?_
  exact IsUniqueFactorizationAddMonoid.subsingleton_factorizations (f i)
    (mem_addFactorizationsOf_iff_coord.mp hz₁ i)
    (mem_addFactorizationsOf_iff_coord.mp hz₂ i)

/-- If `M` is a unique factorization additive monoid, then `ι →₀ M` is a unique factorization
additive monoid for every index type `ι`. -/
theorem isUniqueFactorizationAddMonoid (ι : Type*) {M : Type*} [AddCommMonoid M]
    [IsUniqueFactorizationAddMonoid M] : IsUniqueFactorizationAddMonoid (ι →₀ M) := by
  have _ : IsUniqueFactorizationAddMonoid (ReducedAddMonoid M) :=
    (PaperLib.reducedAddMonoid_isUniqueFactorizationAddMonoid_iff M).mpr inferInstance
  have _ : IsUniqueFactorizationAddMonoid (ι →₀ ReducedAddMonoid M) :=
    isUniqueFactorizationAddMonoid_of_subsingleton
  rw [← PaperLib.reducedAddMonoid_isUniqueFactorizationAddMonoid_iff]
  exact (PaperLib.AddEquiv.isUniqueFactorizationAddMonoid_iff (reducedAddEquiv ι M)).mpr
    inferInstance

private noncomputable def singleFactorizationsEquiv {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i₀ : ι) (x : M) :
    addFactorizationsOf (Finsupp.single i₀ x) ≃ addFactorizationsOf x where
  toFun z := ⟨addFactorizationEquiv ι M z.1 i₀, by
    simpa using mem_addFactorizationsOf_iff_coord.mp z.2 i₀⟩
  invFun w := ⟨(addFactorizationEquiv ι M).symm (Finsupp.single i₀ w.1), by
    rw [mem_addFactorizationsOf_iff_coord]
    intro i
    rw [(addFactorizationEquiv ι M).apply_symm_apply]
    by_cases hi : i = i₀
    · subst hi; simp [w.2]
    · simp [Finsupp.single_eq_of_ne hi, addFactorizationsOf_zero]⟩
  left_inv z := by
    apply Subtype.ext
    apply (addFactorizationEquiv ι M).injective
    rw [(addFactorizationEquiv ι M).apply_symm_apply]
    refine Finsupp.ext fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      exact Finsupp.single_eq_same
    · rw [Finsupp.single_eq_of_ne hi]
      have hmem := mem_addFactorizationsOf_iff_coord.mp z.2 i
      rw [Finsupp.single_eq_of_ne hi, addFactorizationsOf_zero, Set.mem_singleton_iff] at hmem
      exact hmem.symm
  right_inv w := by
    apply Subtype.ext
    change addFactorizationEquiv ι M ((addFactorizationEquiv ι M).symm (Finsupp.single i₀ w.1)) i₀ =
      w.1
    rw [(addFactorizationEquiv ι M).apply_symm_apply, Finsupp.single_eq_same]

private lemma singleFactorizationsEquiv_length {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i₀ : ι) (x : M)
    (z : addFactorizationsOf (Finsupp.single i₀ x)) :
    addFactorizationLength M (singleFactorizationsEquiv i₀ x z).1 =
      addFactorizationLength (ι →₀ M) z.1 := by
  classical
  have hcoord : addFactorizationEquiv ι M z.1 =
      Finsupp.single i₀ (singleFactorizationsEquiv i₀ x z).1 := by
    refine Finsupp.ext fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      rw [Finsupp.single_eq_same]
      rfl
    · rw [Finsupp.single_eq_of_ne hi]
      have hmem := mem_addFactorizationsOf_iff_coord.mp z.2 i
      rw [Finsupp.single_eq_of_ne hi, addFactorizationsOf_zero, Set.mem_singleton_iff] at hmem
      exact hmem
  rw [addFactorizationLength_eq_sum, hcoord,
    Finsupp.sum_single_index (h := fun (_ : ι) (w : AddFactorization M) ↦
      addFactorizationLength M w) (map_zero (addFactorizationLength M))]

private lemma addFactorizationLengths_single_eq {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i₀ : ι) (x : M) :
    addFactorizationLengths (Finsupp.single i₀ x) = addFactorizationLengths x := by
  ext n
  simp only [mem_addFactorizationLengths_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(singleFactorizationsEquiv i₀ x ⟨z, hz⟩).1,
      (singleFactorizationsEquiv i₀ x ⟨z, hz⟩).2,
      singleFactorizationsEquiv_length i₀ x ⟨z, hz⟩⟩
  · rintro ⟨w, hw, rfl⟩
    let z := (singleFactorizationsEquiv i₀ x).symm ⟨w, hw⟩
    refine ⟨z.1, z.2, ?_⟩
    rw [← singleFactorizationsEquiv_length i₀ x z,
      (singleFactorizationsEquiv i₀ x).apply_symm_apply]

/-- For any nonempty index type `ι`, `ι →₀ M` is atomic if and only if `M` is atomic. -/
theorem isAtomicAddMonoid_iff (ι M : Type*) [Nonempty ι] [AddCommMonoid M] :
    IsAtomicAddMonoid (ι →₀ M) ↔ IsAtomicAddMonoid M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isAtomicAddMonoid ι⟩
  rw [← PaperLib.reducedAddMonoid_isAtomicAddMonoid_iff] at h ⊢
  have _ : IsAtomicAddMonoid (ι →₀ ReducedAddMonoid M) :=
    (PaperLib.AddEquiv.isAtomicAddMonoid_iff (reducedAddEquiv ι M)).mp h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun x hx ↦ ?_⟩
  have hsingle_nu : ¬ IsAddUnit (Finsupp.single i₀ x) := fun hu ↦
    hx (by simpa using PaperLib.Finsupp.isAddUnit_iff.mp hu i₀)
  obtain ⟨z, hz⟩ := IsAtomicAddMonoid.exists_factorization (Finsupp.single i₀ x) hsingle_nu
  exact ⟨(singleFactorizationsEquiv i₀ x ⟨z, hz⟩).1, (singleFactorizationsEquiv i₀ x ⟨z, hz⟩).2⟩

/-- For any nonempty index type `ι`, `ι →₀ M` is antimatter if and only if `M` is antimatter. -/
theorem isAntimatterAddMonoid_iff (ι M : Type*) [Nonempty ι] [AddCommMonoid M] :
    IsAntimatterAddMonoid (ι →₀ M) ↔ IsAntimatterAddMonoid M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isAntimatterAddMonoid ι⟩
  rw [← PaperLib.reducedAddMonoid_isAntimatterAddMonoid_iff] at h ⊢
  have _ : IsAntimatterAddMonoid (ι →₀ ReducedAddMonoid M) :=
    (PaperLib.AddEquiv.isAntimatterAddMonoid_iff (reducedAddEquiv ι M)).mp h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun a ha ↦ ?_⟩
  exact IsAntimatterAddMonoid.not_addIrreducible (Finsupp.single i₀ a)
    ((addIrreducible_iff_of_subsingleton_addUnits _).mpr ⟨i₀, a, ha, rfl⟩)

/-- For any nonempty index type `ι`, `ι →₀ M` satisfies ACCP if and only if `M` satisfies ACCP.
-/
theorem isACCPAddMonoid_iff (ι M : Type*) [Nonempty ι] [AddCommMonoid M] :
    IsACCPAddMonoid (ι →₀ M) ↔ IsACCPAddMonoid M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isACCPAddMonoid ι⟩
  rw [isACCPAddMonoid_iff_not_exists_strict_chain] at h ⊢
  rintro ⟨f, hf⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine h ⟨fun n ↦ Finsupp.single i₀ (f n), fun n ↦ ?_⟩
  obtain ⟨⟨d, hfn⟩, hnot⟩ := hf n
  refine ⟨⟨Finsupp.single i₀ d, ?_⟩, ?_⟩
  · change Finsupp.single i₀ (f n) = Finsupp.single i₀ (f (n + 1)) + Finsupp.single i₀ d
    rw [← Finsupp.single_add, hfn]
  · rintro ⟨e, he⟩
    refine hnot ⟨e i₀, ?_⟩
    have h0 := DFunLike.congr_fun he i₀
    rwa [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same] at h0

/-- For any nonempty index type `ι`, `ι →₀ M` is a bounded factorization monoid if and only if
`M` is a bounded factorization monoid. -/
theorem isBoundedFactorizationAddMonoid_iff (ι M : Type*) [Nonempty ι] [AddCommMonoid M] :
    IsBoundedFactorizationAddMonoid (ι →₀ M) ↔ IsBoundedFactorizationAddMonoid M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isBoundedFactorizationAddMonoid ι⟩
  rw [← PaperLib.reducedAddMonoid_isBoundedFactorizationAddMonoid_iff] at h ⊢
  have _ : IsBoundedFactorizationAddMonoid (ι →₀ ReducedAddMonoid M) :=
    (PaperLib.AddEquiv.isBoundedFactorizationAddMonoid_iff (reducedAddEquiv ι M)).mp h
  have _ : IsAtomicAddMonoid (ReducedAddMonoid M) :=
    (isAtomicAddMonoid_iff ι (ReducedAddMonoid M)).mp inferInstance
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine { finite_lengths := fun x ↦ ?_ }
  rw [← addFactorizationLengths_single_eq i₀ x]
  exact IsBoundedFactorizationAddMonoid.finite_lengths (Finsupp.single i₀ x)

/-- For any nonempty index type `ι`, `ι →₀ M` is a finite factorization monoid if and only if
`M` is a finite factorization monoid. -/
theorem isFiniteFactorizationAddMonoid_iff (ι M : Type*) [Nonempty ι] [AddCommMonoid M] :
    IsFiniteFactorizationAddMonoid (ι →₀ M) ↔ IsFiniteFactorizationAddMonoid M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isFiniteFactorizationAddMonoid ι⟩
  rw [← PaperLib.reducedAddMonoid_isFiniteFactorizationAddMonoid_iff] at h ⊢
  have _ : IsFiniteFactorizationAddMonoid (ι →₀ ReducedAddMonoid M) :=
    (PaperLib.AddEquiv.isFiniteFactorizationAddMonoid_iff (reducedAddEquiv ι M)).mp h
  have _ : IsAtomicAddMonoid (ReducedAddMonoid M) :=
    (isAtomicAddMonoid_iff ι (ReducedAddMonoid M)).mp inferInstance
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine { finite_factorizations := fun x ↦ ?_ }
  have _ : Finite (addFactorizationsOf (Finsupp.single i₀ x)) :=
    (IsFiniteFactorizationAddMonoid.finite_factorizations (Finsupp.single i₀ x)).to_subtype
  have hfin_type : Finite (addFactorizationsOf x) :=
    Finite.of_equiv _ (singleFactorizationsEquiv i₀ x)
  exact Set.toFinite (addFactorizationsOf x)

/-- For any nonempty index type `ι`, `ι →₀ M` is half-factorial if and only if `M` is
half-factorial. -/
theorem isHalfFactorialAddMonoid_iff (ι M : Type*) [Nonempty ι] [AddCommMonoid M] :
    IsHalfFactorialAddMonoid (ι →₀ M) ↔ IsHalfFactorialAddMonoid M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isHalfFactorialAddMonoid ι⟩
  rw [← PaperLib.reducedAddMonoid_isHalfFactorialAddMonoid_iff] at h ⊢
  have _ : IsHalfFactorialAddMonoid (ι →₀ ReducedAddMonoid M) :=
    (PaperLib.AddEquiv.isHalfFactorialAddMonoid_iff (reducedAddEquiv ι M)).mp h
  have _ : IsAtomicAddMonoid (ReducedAddMonoid M) :=
    (isAtomicAddMonoid_iff ι (ReducedAddMonoid M)).mp inferInstance
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine { subsingleton_lengths := fun x ↦ ?_ }
  rw [← addFactorizationLengths_single_eq i₀ x]
  exact IsHalfFactorialAddMonoid.subsingleton_lengths (Finsupp.single i₀ x)

/-- For any nonempty index type `ι`, `ι →₀ M` is a unique factorization monoid if and only if
`M` is a unique factorization monoid. -/
theorem isUniqueFactorizationAddMonoid_iff (ι M : Type*) [Nonempty ι] [AddCommMonoid M] :
    IsUniqueFactorizationAddMonoid (ι →₀ M) ↔ IsUniqueFactorizationAddMonoid M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isUniqueFactorizationAddMonoid ι⟩
  rw [← PaperLib.reducedAddMonoid_isUniqueFactorizationAddMonoid_iff] at h ⊢
  have _ : IsUniqueFactorizationAddMonoid (ι →₀ ReducedAddMonoid M) :=
    (PaperLib.AddEquiv.isUniqueFactorizationAddMonoid_iff (reducedAddEquiv ι M)).mp h
  have _ : IsAtomicAddMonoid (ReducedAddMonoid M) :=
    (isAtomicAddMonoid_iff ι (ReducedAddMonoid M)).mp inferInstance
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine { subsingleton_factorizations := fun x z₁ hz₁ z₂ hz₂ ↦ ?_ }
  let e := singleFactorizationsEquiv i₀ x
  have hsub := IsUniqueFactorizationAddMonoid.subsingleton_factorizations (Finsupp.single i₀ x)
    (e.symm ⟨z₁, hz₁⟩).2 (e.symm ⟨z₂, hz₂⟩).2
  have heq : (⟨z₁, hz₁⟩ : addFactorizationsOf x) = ⟨z₂, hz₂⟩ :=
    e.symm.injective (Subtype.ext hsub)
  exact congrArg Subtype.val heq

end Finsupp
