module

public import PaperLib.GroupTheory.MarkedGroup.Basic
public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.QuotientGroup.Subdirect

/-!
# Varieties of Marked Groups, Quasi-Identity Classes, and Monolithic Exclusion

This module develops word and quasi-identity evaluation on `TauCeti.LimitGroup.MarkedGroup`,
Birkhoff varieties and quasi-identity classes of `n`-marked groups, concrete varieties (abelian,
nilpotent, solvable, and bounded-exponent) and the torsion-free quasivariety, monolithic marked
groups and their bridge to `Group.monolith`, and monolithic subgroup exclusion via universal Horn
clauses.

## Main declarations

- `LimitGroup.MarkedGroup.evalWord_gen_eq_mk`,
  `LimitGroup.MarkedGroup.evalWord_gen_eq_one_iff`,
  `LimitGroup.MarkedGroup.satisfiesIdentity_carrier_iff_forall_hom_mem_ker`,
  `LimitGroup.MarkedGroup.satisfies_quasiIdentity_carrier_iff_forall_hom_mem_ker`.
- `LimitGroup.MarkedGroup.IsInvariantUnderMarkingChange`,
  `LimitGroup.MarkedGroup.IsDefinedByIdentities`,
  `LimitGroup.MarkedGroup.IsVariety`, `LimitGroup.MarkedGroup.varMarkedGroups`,
  `LimitGroup.MarkedGroup.IsDefinedByQuasiIdentities`,
  `LimitGroup.MarkedGroup.isQuasivariety_setOf_satisfies`.
- `LimitGroup.MarkedGroup.abelianMarkings`,
  `LimitGroup.MarkedGroup.nilpotentMarkings`,
  `LimitGroup.MarkedGroup.solvableMarkings`,
  `LimitGroup.MarkedGroup.exponentMarkings`,
  `LimitGroup.MarkedGroup.torsionFreeMarkings`,
  `LimitGroup.MarkedGroup.not_isVariety_torsionFreeMarkings`.
- `LimitGroup.MarkedGroup.IsMonolithicWith`,
  `LimitGroup.MarkedGroup.IsMonolithic`,
  `LimitGroup.MarkedGroup.isMonolithicWith_iff_mem_monolith`,
  `LimitGroup.MarkedGroup.isMonolithic_iff_isMonolithic_carrier`,
  `LimitGroup.MarkedGroup.c2MarkedGroup`,
  `LimitGroup.MarkedGroup.avoidsMonolithicMarkings`,
  `LimitGroup.MarkedGroup.satisfies_avoidsMonolithicQuasiIdentity_iff_not_exists_injective`.
-/

@[expose] public section

namespace LimitGroup.MarkedGroup

open TauCeti.LimitGroup
open TauCeti.LimitGroup.MarkedGroup

section WordAndQuasiIdentityEval

variable {α : Type*} {n : ℕ}

/-- Evaluating a word `w : FreeGroup (Fin n)` on `M.gen` yields its coset `QuotientGroup.mk w`. -/
@[simp, grind =]
theorem evalWord_gen_eq_mk (M : MarkedGroup n) (w : FreeGroup (Fin n)) :
    FreeGroup.evalWord w M.gen = QuotientGroup.mk w := by
  rw [FreeGroup.evalWord_def, lift_gen_eq_mk', QuotientGroup.mk'_apply]

/-- Evaluating `w` at `M.gen` gives `1` if and only if `w ∈ M.ker`. -/
theorem evalWord_gen_eq_one_iff (M : MarkedGroup n) (w : FreeGroup (Fin n)) :
    FreeGroup.evalWord w M.gen = 1 ↔ w ∈ M.ker := by
  rw [evalWord_gen_eq_mk, QuotientGroup.eq_one_iff]

private lemma evalWord_mk_comp (M : MarkedGroup n) (φ : FreeGroup α →* FreeGroup (Fin n))
    (u : FreeGroup α) :
    FreeGroup.evalWord u (fun a ↦ (QuotientGroup.mk (φ (FreeGroup.of a)) : M.Carrier)) =
      QuotientGroup.mk (φ u) := by
  rw [FreeGroup.evalWord_def]
  have hcomp : FreeGroup.lift (fun a ↦ (QuotientGroup.mk (φ (FreeGroup.of a)) : M.Carrier)) =
      (QuotientGroup.mk' M.ker).comp φ :=
    FreeGroup.ext_hom _ _ fun a ↦ by simp
  exact DFunLike.congr_fun hcomp u

/-- Homomorphism criterion for quasi-identity satisfaction on `M.Carrier`: `q.Satisfies M.Carrier`
holds iff for every `φ : FreeGroup α →* FreeGroup (Fin n)` mapping `q.antecedents` into `M.ker`,
one has `φ q.consequent ∈ M.ker`. -/
theorem satisfies_quasiIdentity_carrier_iff_forall_hom_mem_ker (q : Group.QuasiIdentity α)
    (M : MarkedGroup n) :
    q.Satisfies M.Carrier ↔
      ∀ φ : FreeGroup α →* FreeGroup (Fin n),
        (∀ r ∈ q.antecedents, φ r ∈ M.ker) → φ q.consequent ∈ M.ker := by
  rw [Group.QuasiIdentity.satisfies_iff]
  constructor
  · intro h φ hφ
    have hcon := h (fun a ↦ QuotientGroup.mk (φ (FreeGroup.of a))) fun r hr ↦ by
      rw [evalWord_mk_comp, QuotientGroup.eq_one_iff]
      exact hφ r hr
    rwa [evalWord_mk_comp, QuotientGroup.eq_one_iff] at hcon
  · intro h g hg
    choose u hu using fun a : α ↦ QuotientGroup.mk_surjective (g a)
    let φ : FreeGroup α →* FreeGroup (Fin n) := FreeGroup.lift u
    have hfg : (fun a ↦ (QuotientGroup.mk (φ (FreeGroup.of a)) : M.Carrier)) = g :=
      funext fun a ↦ by simpa [φ] using hu a
    have hant : ∀ r ∈ q.antecedents, φ r ∈ M.ker := fun r hr ↦ by
      have hr1 := hg r hr
      rwa [← hfg, evalWord_mk_comp, QuotientGroup.eq_one_iff] at hr1
    rw [← hfg, evalWord_mk_comp, QuotientGroup.eq_one_iff]
    exact h φ hant

/-- Homomorphism criterion for identity satisfaction on `M.Carrier`: `M.Carrier` satisfies `w` iff
`φ w ∈ M.ker` for every homomorphism `φ : FreeGroup α →* FreeGroup (Fin n)`. -/
theorem satisfiesIdentity_carrier_iff_forall_hom_mem_ker (M : MarkedGroup n) (w : FreeGroup α) :
    Group.SatisfiesIdentity M.Carrier w ↔
      ∀ φ : FreeGroup α →* FreeGroup (Fin n), φ w ∈ M.ker := by
  rw [← Group.satisfies_identityQuasiIdentity_iff,
    satisfies_quasiIdentity_carrier_iff_forall_hom_mem_ker]
  simp

end WordAndQuasiIdentityEval

section VarietiesAndQuasiIdentityClasses

variable {n : ℕ}

/-- A class `C : Set (MarkedGroup n)` is invariant under changing generating sets if membership in
`C` depends only on the isomorphism class of `M.Carrier`. -/
def IsInvariantUnderMarkingChange (C : Set (MarkedGroup n)) : Prop :=
  ∀ ⦃G H : MarkedGroup n⦄, Nonempty (G.Carrier ≃* H.Carrier) → (G ∈ C ↔ H ∈ C)

/-- Equivalence characterization of `IsInvariantUnderMarkingChange`. -/
@[simp, grind =]
theorem isInvariantUnderMarkingChange_iff {C : Set (MarkedGroup n)} :
    IsInvariantUnderMarkingChange C ↔
      ∀ ⦃G H : MarkedGroup n⦄, Nonempty (G.Carrier ≃* H.Carrier) → (G ∈ C ↔ H ∈ C) := Iff.rfl

/-- A class `C : Set (MarkedGroup n)` is defined by group identities if there exists a family `W`
of words in finite-rank free groups cutting out `C` on carriers. -/
def IsDefinedByIdentities (C : Set (MarkedGroup n)) : Prop :=
  ∃ W : Set (Σ m : ℕ, FreeGroup (Fin m)),
    C = {M : MarkedGroup n | ∀ p ∈ W, Group.SatisfiesIdentity M.Carrier p.2}

/-- Equivalence characterization of `IsDefinedByIdentities`. -/
@[simp, grind =]
theorem isDefinedByIdentities_iff {C : Set (MarkedGroup n)} :
    IsDefinedByIdentities C ↔
      ∃ W : Set (Σ m : ℕ, FreeGroup (Fin m)),
        C = {M : MarkedGroup n | ∀ p ∈ W, Group.SatisfiesIdentity M.Carrier p.2} := Iff.rfl

/-- Every class defined by group identities equals its residual closure `resClass C`. -/
theorem IsDefinedByIdentities.eq_resClass {C : Set (MarkedGroup n)}
    (hC : IsDefinedByIdentities C) : C = resClass C := by
  obtain ⟨W, rfl⟩ := hC
  refine Set.Subset.antisymm (subset_resClass _) ?_
  rintro G ⟨M, rfl⟩ p hp
  rw [satisfiesIdentity_carrier_iff_forall_hom_mem_ker]
  exact fun φ ↦ mem_ker_resMarkedGroup.mpr fun H hH _ ↦
    (satisfiesIdentity_carrier_iff_forall_hom_mem_ker H p.2).mp (hH p hp) φ

/-- Every class defined by group identities is invariant under changing generating sets. -/
theorem IsDefinedByIdentities.isInvariantUnderMarkingChange {C : Set (MarkedGroup n)}
    (hC : IsDefinedByIdentities C) : IsInvariantUnderMarkingChange C := by
  obtain ⟨W, rfl⟩ := hC
  rintro G H ⟨e⟩
  exact forall₂_congr fun _ _ ↦ e.satisfiesIdentity_iff

/-- Every class defined by group identities equals its quasivariety closure `qvarMarkedGroups C`. -/
theorem IsDefinedByIdentities.qvarMarkedGroups_eq {C : Set (MarkedGroup n)}
    (hC : IsDefinedByIdentities C) : qvarMarkedGroups C = C := by
  refine Set.Subset.antisymm ?_ (subset_qvarMarkedGroups C)
  obtain ⟨W, rfl⟩ := hC
  intro G hG p hp
  rw [satisfiesIdentity_carrier_iff_forall_hom_mem_ker]
  intro φ
  refine mem_qvarMarkedGroups_iff.mp hG (φ p.2) ⟨∅, by simp, ?_⟩
  exact impliesRelTo_iff.mpr fun H hH _ ↦
    (satisfiesIdentity_carrier_iff_forall_hom_mem_ker H p.2).mp (hH p hp) φ

/-- A class `C : Set (MarkedGroup n)` is a variety of marked groups if `C = resClass C` and `C` is
defined by group identities. -/
def IsVariety (C : Set (MarkedGroup n)) : Prop := C = resClass C ∧ IsDefinedByIdentities C

/-- Equivalence characterization of `IsVariety`. -/
@[simp, grind =]
theorem isVariety_iff {C : Set (MarkedGroup n)} :
    IsVariety C ↔ C = resClass C ∧ IsDefinedByIdentities C := Iff.rfl

/-- `IsVariety C` is equivalent to `IsDefinedByIdentities C`. -/
theorem isVariety_iff_isDefinedByIdentities {C : Set (MarkedGroup n)} :
    IsVariety C ↔ IsDefinedByIdentities C :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.eq_resClass, h⟩⟩

/-- Residual closure equality for a variety of marked groups. -/
theorem IsVariety.eq_resClass {C : Set (MarkedGroup n)} (hC : IsVariety C) : C = resClass C := hC.1

/-- Underlying identity presentation of a variety of marked groups. -/
theorem IsVariety.isDefinedByIdentities {C : Set (MarkedGroup n)} (hC : IsVariety C) :
    IsDefinedByIdentities C := hC.2

/-- Every variety of marked groups is invariant under changing generating sets. -/
theorem IsVariety.isInvariantUnderMarkingChange {C : Set (MarkedGroup n)} (hC : IsVariety C) :
    IsInvariantUnderMarkingChange C := hC.2.isInvariantUnderMarkingChange

/-- Every variety of marked groups is closed under marked quotients (`H ≤ G`). -/
theorem IsVariety.mem_of_le {C : Set (MarkedGroup n)} (hC : IsVariety C) {H G : MarkedGroup n}
    (hHG : H ≤ G) (hG : G ∈ C) : H ∈ C := by
  obtain ⟨W, rfl⟩ := hC.2
  exact fun p hp ↦ (hG p hp).of_surjective (quotientHom hHG) (quotientHom_surjective hHG)

/-- Every variety of marked groups is a quasivariety of marked groups. -/
theorem IsVariety.isQuasivariety {C : Set (MarkedGroup n)} (hC : IsVariety C) :
    IsQuasivariety C := by
  rw [isQuasivariety_iff, ← resClass_eq_qvarMarkedGroups_iff, ← hC.eq_resClass]
  exact ⟨rfl, hC.isDefinedByIdentities.qvarMarkedGroups_eq.symm⟩

/-- The empty class `∅ : Set (MarkedGroup n)` is never a variety of marked groups. -/
theorem not_isVariety_empty : ¬ IsVariety (∅ : Set (MarkedGroup n)) :=
  fun h ↦ not_isQuasivariety_empty h.isQuasivariety

/-- Variety `varMarkedGroups C` generated by a class `C : Set (MarkedGroup n)`. -/
def varMarkedGroups (C : Set (MarkedGroup n)) : Set (MarkedGroup n) :=
  {G : MarkedGroup n | ∀ (m : ℕ) (w : FreeGroup (Fin m)),
    (∀ H ∈ C, Group.SatisfiesIdentity H.Carrier w) → Group.SatisfiesIdentity G.Carrier w}

/-- Membership characterization of `varMarkedGroups C`. -/
@[simp, grind =]
theorem mem_varMarkedGroups_iff {C : Set (MarkedGroup n)} {G : MarkedGroup n} :
    G ∈ varMarkedGroups C ↔ ∀ (m : ℕ) (w : FreeGroup (Fin m)),
      (∀ H ∈ C, Group.SatisfiesIdentity H.Carrier w) →
        Group.SatisfiesIdentity G.Carrier w := Iff.rfl

/-- Every class `C` is contained in `varMarkedGroups C`. -/
theorem subset_varMarkedGroups (C : Set (MarkedGroup n)) : C ⊆ varMarkedGroups C :=
  fun _ hG _ _ hw ↦ hw _ hG

/-- For every `C : Set (MarkedGroup n)`, `varMarkedGroups C` is a variety of marked groups. -/
theorem isVariety_varMarkedGroups (C : Set (MarkedGroup n)) : IsVariety (varMarkedGroups C) := by
  rw [isVariety_iff_isDefinedByIdentities]
  refine ⟨{p : Σ m : ℕ, FreeGroup (Fin m) | ∀ H ∈ C, Group.SatisfiesIdentity H.Carrier p.2}, ?_⟩
  ext G
  exact ⟨fun h ⟨m, w⟩ hw ↦ h m w hw, fun h m w hw ↦ h ⟨m, w⟩ hw⟩

/-- Quasivariety closure is contained in variety closure: `qvarMarkedGroups C ⊆ varMarkedGroups C`.
-/
theorem qvarMarkedGroups_subset_varMarkedGroups (C : Set (MarkedGroup n)) :
    qvarMarkedGroups C ⊆ varMarkedGroups C := by
  rw [← (isVariety_varMarkedGroups C).isDefinedByIdentities.qvarMarkedGroups_eq]
  intro G hG
  rw [mem_qvarMarkedGroups_iff] at hG ⊢
  intro w ⟨R₀, hR₀, himp⟩
  exact hG w ⟨R₀, hR₀, impliesRelTo_iff.mpr fun H hH hRH ↦
    impliesRelTo_iff.mp himp H (subset_varMarkedGroups C hH) hRH⟩

/-- Residual closure is contained in variety closure: `resClass C ⊆ varMarkedGroups C`. -/
theorem resClass_subset_varMarkedGroups (C : Set (MarkedGroup n)) :
    resClass C ⊆ varMarkedGroups C :=
  (resClass_subset_qvarMarkedGroups C).trans (qvarMarkedGroups_subset_varMarkedGroups C)

/-- The class of `n`-marked groups satisfying a single identity `w : FreeGroup (Fin m)` is a
variety. -/
theorem isVariety_setOf_satisfiesIdentity {m : ℕ} (w : FreeGroup (Fin m)) :
    IsVariety {G : MarkedGroup n | Group.SatisfiesIdentity G.Carrier w} :=
  isVariety_iff_isDefinedByIdentities.mpr ⟨{⟨m, w⟩}, by ext G; simp⟩

/-- A class `C : Set (MarkedGroup n)` is defined by group quasi-identities if there exists a family
`Q` of finite-rank quasi-identities cutting out `C` on carriers. -/
def IsDefinedByQuasiIdentities (C : Set (MarkedGroup n)) : Prop :=
  ∃ Q : Set (Σ m : ℕ, Group.QuasiIdentity (Fin m)),
    C = {M : MarkedGroup n | ∀ p ∈ Q, p.2.Satisfies M.Carrier}

/-- Equivalence characterization of `IsDefinedByQuasiIdentities`. -/
@[simp, grind =]
theorem isDefinedByQuasiIdentities_iff {C : Set (MarkedGroup n)} :
    IsDefinedByQuasiIdentities C ↔
      ∃ Q : Set (Σ m : ℕ, Group.QuasiIdentity (Fin m)),
        C = {M : MarkedGroup n | ∀ p ∈ Q, p.2.Satisfies M.Carrier} := Iff.rfl

/-- Every class defined by quasi-identities equals `qvarMarkedGroups C`. -/
theorem IsDefinedByQuasiIdentities.qvarMarkedGroups_eq {C : Set (MarkedGroup n)}
    (hC : IsDefinedByQuasiIdentities C) : qvarMarkedGroups C = C := by
  refine Set.Subset.antisymm ?_ (subset_qvarMarkedGroups C)
  obtain ⟨Q, rfl⟩ := hC
  intro G hG p hp
  rw [satisfies_quasiIdentity_carrier_iff_forall_hom_mem_ker]
  intro φ hφ
  classical
  refine mem_qvarMarkedGroups_iff.mp hG (φ p.2.consequent)
    ⟨p.2.antecedents.image φ, fun u hu ↦ ?_, impliesRelTo_iff.mpr fun H hH hsub ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨r, hr, rfl⟩
    exact hφ r hr
  · refine (satisfies_quasiIdentity_carrier_iff_forall_hom_mem_ker p.2 H).mp (hH p hp) φ ?_
    exact fun r hr ↦ hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hr))

/-- Every class defined by quasi-identities equals its residual closure `resClass C`. -/
theorem IsDefinedByQuasiIdentities.eq_resClass {C : Set (MarkedGroup n)}
    (hC : IsDefinedByQuasiIdentities C) : C = resClass C :=
  Set.Subset.antisymm (subset_resClass C)
    ((resClass_subset_qvarMarkedGroups C).trans hC.qvarMarkedGroups_eq.le)

/-- Every class defined by quasi-identities is a quasivariety of marked groups. -/
theorem IsDefinedByQuasiIdentities.isQuasivariety {C : Set (MarkedGroup n)}
    (hC : IsDefinedByQuasiIdentities C) : IsQuasivariety C := by
  rw [isQuasivariety_iff, ← resClass_eq_qvarMarkedGroups_iff, ← hC.eq_resClass]
  exact ⟨rfl, hC.qvarMarkedGroups_eq.symm⟩

private lemma qvarMarkedGroups_setOf_satisfies_eq {α : Type*} (q : Group.QuasiIdentity α) :
    qvarMarkedGroups {G : MarkedGroup n | q.Satisfies G.Carrier} =
      {G : MarkedGroup n | q.Satisfies G.Carrier} := by
  refine Set.Subset.antisymm ?_ (subset_qvarMarkedGroups _)
  intro G hG
  rw [Set.mem_ofPred_eq, satisfies_quasiIdentity_carrier_iff_forall_hom_mem_ker]
  intro φ hφ
  classical
  refine mem_qvarMarkedGroups_iff.mp hG (φ q.consequent)
    ⟨q.antecedents.image φ, fun u hu ↦ ?_, impliesRelTo_iff.mpr fun H hH hsub ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨r, hr, rfl⟩
    exact hφ r hr
  · exact (satisfies_quasiIdentity_carrier_iff_forall_hom_mem_ker q H).mp hH φ fun r hr ↦
      hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hr))

/-- For any `q : Group.QuasiIdentity α` over an arbitrary alphabet `α`, the class of `n`-marked
groups satisfying `q` equals its residual closure. -/
theorem eq_resClass_setOf_satisfies {α : Type*} (q : Group.QuasiIdentity α) :
    {G : MarkedGroup n | q.Satisfies G.Carrier} =
      resClass {G : MarkedGroup n | q.Satisfies G.Carrier} :=
  Set.Subset.antisymm (subset_resClass _)
    ((resClass_subset_qvarMarkedGroups _).trans (qvarMarkedGroups_setOf_satisfies_eq q).le)

/-- For any `q : Group.QuasiIdentity α` over an arbitrary alphabet `α`, the class of `n`-marked
groups satisfying `q` is a quasivariety. -/
theorem isQuasivariety_setOf_satisfies {α : Type*} (q : Group.QuasiIdentity α) :
    IsQuasivariety {G : MarkedGroup n | q.Satisfies G.Carrier} := by
  rw [isQuasivariety_iff, ← resClass_eq_qvarMarkedGroups_iff, ← eq_resClass_setOf_satisfies]
  exact ⟨rfl, (qvarMarkedGroups_setOf_satisfies_eq q).symm⟩

end VarietiesAndQuasiIdentityClasses

section ConcreteVarietiesAndTorsionFree

/-- The variety of abelian `n`-marked groups defined by `FreeGroup.commutatorWord`. -/
def abelianMarkings (n : ℕ) : Set (MarkedGroup n) :=
  {G : MarkedGroup n | Group.SatisfiesIdentity G.Carrier FreeGroup.commutatorWord}

/-- Membership characterization of `abelianMarkings n` via commutativity of `G.Carrier`. -/
@[simp, grind =]
theorem mem_abelianMarkings_iff {n : ℕ} {G : MarkedGroup n} :
    G ∈ abelianMarkings n ↔ ∀ x y : G.Carrier, x * y = y * x :=
  Group.satisfiesIdentity_commutatorWord_iff_mul_comm

/-- `abelianMarkings n` is a variety of `n`-marked groups. -/
theorem isVariety_abelianMarkings (n : ℕ) : IsVariety (abelianMarkings n) :=
  isVariety_setOf_satisfiesIdentity FreeGroup.commutatorWord

/-- `abelianMarkings n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_abelianMarkings (n : ℕ) : IsQuasivariety (abelianMarkings n) :=
  (isVariety_abelianMarkings n).isQuasivariety

/-- Every abelian `n`-marked group has a commutative-transitive carrier. -/
theorem abelianMarkings_subset_commTransitiveMarkings (n : ℕ) :
    abelianMarkings n ⊆ commTransitiveMarkings n := fun G hG ↦ by
  rw [mem_commTransitiveMarkings_iff]
  have : IsMulCommutative G.Carrier := ⟨⟨mem_abelianMarkings_iff.mp hG⟩⟩
  exact Group.IsCommTransitive.of_commGroup

/-- The variety of `c`-step nilpotent `n`-marked groups defined by `FreeGroup.nilpotentWord c`. -/
def nilpotentMarkings (c n : ℕ) : Set (MarkedGroup n) :=
  {G : MarkedGroup n | Group.SatisfiesIdentity G.Carrier (FreeGroup.nilpotentWord c)}

/-- Membership characterization of `nilpotentMarkings c n`. -/
@[simp, grind =]
theorem mem_nilpotentMarkings_iff {c n : ℕ} {G : MarkedGroup n} :
    G ∈ nilpotentMarkings c n ↔ Group.SatisfiesIdentity G.Carrier (FreeGroup.nilpotentWord c) :=
  Iff.rfl

/-- `G ∈ nilpotentMarkings c n` iff the `c`-th term of the lower central series of `G.Carrier` is
trivial. -/
theorem mem_nilpotentMarkings_iff_lowerCentralSeries {c n : ℕ} {G : MarkedGroup n} :
    G ∈ nilpotentMarkings c n ↔ (⊤ : Subgroup G.Carrier).lowerCentralSeries c = ⊥ :=
  Group.satisfiesIdentity_nilpotentWord_iff G.Carrier c

/-- `nilpotentMarkings c n` is a variety of `n`-marked groups. -/
theorem isVariety_nilpotentMarkings (c n : ℕ) : IsVariety (nilpotentMarkings c n) :=
  isVariety_setOf_satisfiesIdentity (FreeGroup.nilpotentWord c)

/-- `nilpotentMarkings c n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_nilpotentMarkings (c n : ℕ) : IsQuasivariety (nilpotentMarkings c n) :=
  (isVariety_nilpotentMarkings c n).isQuasivariety

/-- The variety of `d`-step solvable `n`-marked groups defined by `FreeGroup.solvableWord d`. -/
def solvableMarkings (d n : ℕ) : Set (MarkedGroup n) :=
  {G : MarkedGroup n | Group.SatisfiesIdentity G.Carrier (FreeGroup.solvableWord d)}

/-- Membership characterization of `solvableMarkings d n`. -/
@[simp, grind =]
theorem mem_solvableMarkings_iff {d n : ℕ} {G : MarkedGroup n} :
    G ∈ solvableMarkings d n ↔ Group.SatisfiesIdentity G.Carrier (FreeGroup.solvableWord d) :=
  Iff.rfl

/-- `G ∈ solvableMarkings d n` iff `Subgroup.derivedSeries G.Carrier d = ⊥`. -/
theorem mem_solvableMarkings_iff_derivedSeries {d n : ℕ} {G : MarkedGroup n} :
    G ∈ solvableMarkings d n ↔ Subgroup.derivedSeries G.Carrier d = ⊥ :=
  Group.satisfiesIdentity_solvableWord_iff G.Carrier d

/-- `solvableMarkings d n` is a variety of `n`-marked groups. -/
theorem isVariety_solvableMarkings (d n : ℕ) : IsVariety (solvableMarkings d n) :=
  isVariety_setOf_satisfiesIdentity (FreeGroup.solvableWord d)

/-- `solvableMarkings d n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_solvableMarkings (d n : ℕ) : IsQuasivariety (solvableMarkings d n) :=
  (isVariety_solvableMarkings d n).isQuasivariety

/-- The variety of exponent-`e` `n`-marked groups defined by `FreeGroup.exponentWord e`. -/
def exponentMarkings (e n : ℕ) : Set (MarkedGroup n) :=
  {G : MarkedGroup n | Group.SatisfiesIdentity G.Carrier (FreeGroup.exponentWord e)}

/-- Membership characterization of `exponentMarkings e n` via `x ^ e = 1` on `G.Carrier`. -/
@[simp, grind =]
theorem mem_exponentMarkings_iff {e n : ℕ} {G : MarkedGroup n} :
    G ∈ exponentMarkings e n ↔ ∀ x : G.Carrier, x ^ e = 1 :=
  Group.satisfiesIdentity_exponentWord_iff e

/-- `exponentMarkings e n` is a variety of `n`-marked groups. -/
theorem isVariety_exponentMarkings (e n : ℕ) : IsVariety (exponentMarkings e n) :=
  isVariety_setOf_satisfiesIdentity (FreeGroup.exponentWord e)

/-- `exponentMarkings e n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_exponentMarkings (e n : ℕ) : IsQuasivariety (exponentMarkings e n) :=
  (isVariety_exponentMarkings e n).isQuasivariety

/-- The quasivariety of torsion-free `n`-marked groups cut out by `Group.powerQuasiIdentity r` for
all `r ≠ 0`. -/
def torsionFreeMarkings (n : ℕ) : Set (MarkedGroup n) :=
  {M : MarkedGroup n | ∀ r : ℕ, r ≠ 0 → (Group.powerQuasiIdentity r).Satisfies M.Carrier}

/-- Membership characterization of `torsionFreeMarkings n`. -/
@[simp, grind =]
theorem mem_torsionFreeMarkings_iff {n : ℕ} {M : MarkedGroup n} :
    M ∈ torsionFreeMarkings n ↔
      ∀ r : ℕ, r ≠ 0 → (Group.powerQuasiIdentity r).Satisfies M.Carrier := Iff.rfl

/-- `M ∈ torsionFreeMarkings n` iff `IsMulTorsionFree M.Carrier`. -/
theorem mem_torsionFreeMarkings_iff_isMulTorsionFree {n : ℕ} {M : MarkedGroup n} :
    M ∈ torsionFreeMarkings n ↔ IsMulTorsionFree M.Carrier :=
  Group.forall_satisfies_powerQuasiIdentity_iff M.Carrier

/-- `torsionFreeMarkings n` is defined by the family of power quasi-identities. -/
theorem isDefinedByQuasiIdentities_torsionFreeMarkings (n : ℕ) :
    IsDefinedByQuasiIdentities (torsionFreeMarkings n) := by
  refine ⟨{p : Σ m : ℕ, Group.QuasiIdentity (Fin m) |
    ∃ r : ℕ, r ≠ 0 ∧ p = ⟨1, Group.powerQuasiIdentity r⟩}, ?_⟩
  ext M
  exact ⟨fun h _ ⟨r, hr, hp⟩ ↦ hp ▸ h r hr, fun h r hr ↦ h ⟨1, Group.powerQuasiIdentity r⟩
    ⟨r, hr, rfl⟩⟩

/-- `torsionFreeMarkings n` equals its residual closure `resClass (torsionFreeMarkings n)`. -/
theorem eq_resClass_torsionFreeMarkings (n : ℕ) :
    torsionFreeMarkings n = resClass (torsionFreeMarkings n) :=
  (isDefinedByQuasiIdentities_torsionFreeMarkings n).eq_resClass

/-- `torsionFreeMarkings n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_torsionFreeMarkings (n : ℕ) : IsQuasivariety (torsionFreeMarkings n) :=
  (isDefinedByQuasiIdentities_torsionFreeMarkings n).isQuasivariety

private lemma ofMarking_const_int_mem_torsionFreeMarkings (n : ℕ) :
    ofMarking (fun _ : Fin n ↦ Multiplicative.ofAdd (1 : ℤ)) ∈ torsionFreeMarkings n := by
  let S : Fin n → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd 1
  let emb : (ofMarking S).Carrier →* Multiplicative ℤ :=
    (QuotientGroup.kerLift (FreeGroup.lift S)).comp
      (QuotientGroup.quotientMulEquivOfEq (ker_ofMarking S)).toMonoidHom
  have hemb : Function.Injective emb := by
    rw [MonoidHom.coe_comp]
    exact (QuotientGroup.kerLift_injective (FreeGroup.lift S)).comp
      (QuotientGroup.quotientMulEquivOfEq (ker_ofMarking S)).injective
  intro r hr
  refine Group.QuasiIdentity.Satisfies.of_injective ?_ emb hemb
  rw [Group.satisfies_powerQuasiIdentity_iff]
  intro x hx
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul] at hx
  have hmul : (r : ℤ) * Multiplicative.toAdd x = 0 :=
    by simpa using Multiplicative.ofAdd.injective hx
  exact Multiplicative.toAdd.injective <|
    (mul_eq_zero.mp hmul).resolve_left (Int.natCast_ne_zero.mpr hr)

/-- For `n ≥ 1`, `torsionFreeMarkings n` is not closed under marked quotients and therefore is not
a variety of `n`-marked groups. -/
theorem not_isVariety_torsionFreeMarkings {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsVariety (torsionFreeMarkings n) := by
  intro hvar
  let S_int : Fin n → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd 1
  let S_mod : Fin n → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd 1
  let π : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (Int.castRingHom (ZMod 2)).toAddMonoidHom
  have hHG : ofMarking S_mod ≤ ofMarking S_int := fun w hw ↦ by
    rw [mem_ofMarking_ker] at hw ⊢
    have hcomp : FreeGroup.lift S_mod = π.comp (FreeGroup.lift S_int) :=
      FreeGroup.ext_hom _ _ fun _ ↦ by simp [S_int, S_mod, π]
    rw [hcomp, MonoidHom.comp_apply, hw, map_one]
  have hH_tf := hvar.mem_of_le hHG (ofMarking_const_int_mem_torsionFreeMarkings n)
  let i₀ : Fin n := ⟨0, hn⟩
  have hpow : ((ofMarking S_mod).gen i₀) ^ 2 = 1 := by
    rw [gen_pow_eq_one_iff, mem_ofMarking_ker, map_pow, FreeGroup.lift_apply_of]
    dsimp [S_mod]; decide
  have h1 : (ofMarking S_mod).gen i₀ = 1 :=
    (Group.satisfies_powerQuasiIdentity_iff 2).mp (hH_tf 2 (by decide)) _ hpow
  rw [gen_eq_one_iff, mem_ofMarking_ker, FreeGroup.lift_apply_of] at h1
  dsimp [S_mod] at h1
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h1

end ConcreteVarietiesAndTorsionFree

section MonolithicAndExclusion

variable {n : ℕ}

/-- `H : MarkedGroup n` is monolithic with monolith witness `w₀` if `w₀ ∉ H.ker` and every normal
subgroup of `FreeGroup (Fin n)` strictly containing `H.ker` contains `w₀`. -/
def IsMonolithicWith (H : MarkedGroup n) (w₀ : FreeGroup (Fin n)) : Prop :=
  w₀ ∉ H.ker ∧ ∀ N : Subgroup (FreeGroup (Fin n)), N.Normal → H.ker < N → w₀ ∈ N

/-- Equivalence characterization of `IsMonolithicWith`. -/
@[simp, grind =]
theorem isMonolithicWith_iff {H : MarkedGroup n} {w₀ : FreeGroup (Fin n)} :
    IsMonolithicWith H w₀ ↔
      w₀ ∉ H.ker ∧ ∀ N : Subgroup (FreeGroup (Fin n)), N.Normal → H.ker < N → w₀ ∈ N := Iff.rfl

/-- `H : MarkedGroup n` is monolithic if it admits a monolith witness `w₀ : FreeGroup (Fin n)`. -/
def IsMonolithic (H : MarkedGroup n) : Prop :=
  ∃ w₀ : FreeGroup (Fin n), IsMonolithicWith H w₀

/-- Equivalence characterization of `IsMonolithic`. -/
@[simp, grind =]
theorem isMonolithic_iff {H : MarkedGroup n} :
    IsMonolithic H ↔ ∃ w₀ : FreeGroup (Fin n), IsMonolithicWith H w₀ := Iff.rfl

/-- `IsMonolithicWith H w₀` holds iff the coset of `w₀` in `H.Carrier` is a non-identity element of
`Group.monolith H.Carrier`. -/
theorem isMonolithicWith_iff_mem_monolith (H : MarkedGroup n) (w₀ : FreeGroup (Fin n)) :
    IsMonolithicWith H w₀ ↔
      (QuotientGroup.mk w₀ : H.Carrier) ∈ Group.monolith H.Carrier ∧
        (QuotientGroup.mk w₀ : H.Carrier) ≠ 1 := by
  have hmem : (QuotientGroup.mk w₀ : H.Carrier) ∈ Group.monolith H.Carrier ↔
      ∀ N : Subgroup (FreeGroup (Fin n)), N.Normal → H.ker < N → w₀ ∈ N := by
    rw [← QuotientGroup.mk'_apply H.ker w₀, ← Subgroup.mem_comap,
      QuotientGroup.comap_mk'_monolith, Subgroup.mem_iInf]
    simp only [Subgroup.mem_iInf]
  rw [isMonolithicWith_iff, ← hmem, ← not_congr (QuotientGroup.eq_one_iff w₀), and_comm]

/-- A marked group `H` is monolithic iff its underlying carrier group satisfies
`Group.IsMonolithic H.Carrier`. -/
theorem isMonolithic_iff_isMonolithic_carrier (H : MarkedGroup n) :
    IsMonolithic H ↔ Group.IsMonolithic H.Carrier := by
  rw [isMonolithic_iff, Group.isMonolithic_iff]
  constructor
  · rintro ⟨w₀, hw₀⟩
    obtain ⟨hmon, hne⟩ := (isMonolithicWith_iff_mem_monolith H w₀).mp hw₀
    exact Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨⟨_, hmon⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
  · intro hne
    obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    obtain ⟨w₀, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨w₀, (isMonolithicWith_iff_mem_monolith H w₀).mpr ⟨hx, fun h ↦ hx1 (Subtype.ext h)⟩⟩

/-- The trivial `n`-marked group `⊥` has no monolith witness. -/
theorem not_isMonolithicWith_bot (w₀ : FreeGroup (Fin n)) :
    ¬ IsMonolithicWith (⊥ : MarkedGroup n) w₀ :=
  fun h ↦ h.1 (by simp)

/-- The trivial `n`-marked group `⊥` is not monolithic. -/
theorem not_isMonolithic_bot : ¬ IsMonolithic (⊥ : MarkedGroup n) :=
  fun ⟨w₀, h⟩ ↦ not_isMonolithicWith_bot w₀ h

/-- The `1`-marked cyclic group of order `2`, presented as `⟨x₀ | x₀ ^ 2⟩`. -/
def c2MarkedGroup : MarkedGroup 1 := ofRelators {FreeGroup.of 0 ^ 2}

/-- Relator subgroup of `c2MarkedGroup`, equal to the normal closure of `{x₀ ^ 2}`. -/
@[simp, grind =]
theorem ker_c2MarkedGroup :
    c2MarkedGroup.ker = Subgroup.normalClosure {FreeGroup.of 0 ^ 2} := rfl

private lemma exists_zpow_of_zero_eq (w : FreeGroup (Fin 1)) :
    ∃ m : ℤ, w = FreeGroup.of 0 ^ m := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of i => exact ⟨1, by rw [Subsingleton.elim i 0, zpow_one]⟩
  | inv_of i _ => exact ⟨-1, by rw [Subsingleton.elim i 0, zpow_neg_one]⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨a, rfl⟩
    rcases ih₂ with ⟨b, rfl⟩
    exact ⟨a + b, (zpow_add (FreeGroup.of 0) a b).symm⟩

private lemma ker_c2MarkedGroup_eq_ker_lift :
    c2MarkedGroup.ker =
      (FreeGroup.lift fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ZMod 2)).ker := by
  let φ : FreeGroup (Fin 1) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) fun w hw ↦ ?_
  · rintro _ rfl
    change φ (FreeGroup.of 0 ^ 2) = 1
    simp only [φ, map_pow, FreeGroup.lift_apply_of]
    decide
  · obtain ⟨m, rfl⟩ := exists_zpow_of_zero_eq w
    have hφ : Multiplicative.ofAdd (m : ZMod 2) = 1 := by
      simpa [φ, ← ofAdd_zsmul] using MonoidHom.mem_ker.mp hw
    have hdvd : (2 : ℤ) ∣ m :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp (Multiplicative.ofAdd.injective hφ)
    rcases hdvd with ⟨q, rfl⟩
    have hmem : FreeGroup.of (0 : Fin 1) ^ 2 ∈ c2MarkedGroup.ker :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    simpa [zpow_mul] using c2MarkedGroup.ker.zpow_mem hmem q

/-- `c2MarkedGroup` is monolithic with monolith witness `FreeGroup.of 0`. -/
theorem isMonolithicWith_c2MarkedGroup :
    IsMonolithicWith c2MarkedGroup (FreeGroup.of 0) := by
  let φ : FreeGroup (Fin 1) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  have hker : c2MarkedGroup.ker = φ.ker := ker_c2MarkedGroup_eq_ker_lift
  refine ⟨fun h ↦ ?_, fun N _ hlt ↦ ?_⟩
  · rw [hker, MonoidHom.mem_ker] at h
    simp [φ, ← ofAdd_zero] at h
  · obtain ⟨u, huN, hu_not⟩ := Set.exists_of_ssubset hlt
    rw [SetLike.mem_coe, hker, MonoidHom.mem_ker] at hu_not
    rcases Multiplicative.ofAdd.surjective (φ u) with ⟨z, hz⟩
    have hz1 : z = 1 := match z with
      | 0 => False.elim (hu_not hz.symm)
      | 1 => rfl
    have hprod : FreeGroup.of 0 * u⁻¹ ∈ c2MarkedGroup.ker := by
      rw [hker, MonoidHom.mem_ker, map_mul, map_inv, ← hz, hz1]
      simp [φ]
    simpa using N.mul_mem (hlt.le hprod) huN

/-- `c2MarkedGroup` is a monolithic `1`-marked group. -/
theorem isMonolithic_c2MarkedGroup : IsMonolithic c2MarkedGroup :=
  ⟨FreeGroup.of 0, isMonolithicWith_c2MarkedGroup⟩

/-- The carrier of `c2MarkedGroup` is nontrivial. -/
theorem nontrivial_carrier_c2MarkedGroup : Nontrivial c2MarkedGroup.Carrier :=
  ((isMonolithic_iff_isMonolithic_carrier c2MarkedGroup).mp isMonolithic_c2MarkedGroup).nontrivial

/-- The free `1`-marked group `⊤` is not monolithic. -/
theorem not_isMonolithic_top_one : ¬ IsMonolithic (⊤ : MarkedGroup 1) := by
  rintro ⟨w₀, hw₀⟩
  have hw₀_ne : w₀ ≠ 1 := fun h ↦ hw₀.1 (by simp [h])
  obtain ⟨m, rfl⟩ := exists_zpow_of_zero_eq w₀
  have hm : m ≠ 0 := fun h ↦ hw₀_ne (by simp [h])
  let d : ℕ := m.natAbs + 1
  let ψ : FreeGroup (Fin 1) →* Multiplicative (ZMod d) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  have hlt : (⊤ : MarkedGroup 1).ker < ψ.ker := by
    rw [ker_top]
    refine lt_of_le_of_ne bot_le fun heq ↦ ?_
    have hmem : FreeGroup.of 0 ^ d ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, ofAdd_zero]
    have h1 : FreeGroup.of (0 : Fin 1) ^ d = 1 := Subgroup.mem_bot.mp (heq ▸ hmem)
    have hint := congrArg (FreeGroup.lift fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ)) h1
    simp only [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, map_one,
      ← ofAdd_zero] at hint
    have hd0 : (d : ℤ) = 0 := Multiplicative.ofAdd.injective hint
    omega
  have hw₀_mem := MonoidHom.mem_ker.mp (hw₀.2 ψ.ker ψ.normal_ker hlt)
  have hdvd : (d : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m d).mp <|
    Multiplicative.ofAdd.injective (by simpa [ψ, ← ofAdd_zsmul] using hw₀_mem)
  have hle : d ≤ m.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.natCast_dvd.mp hdvd)
  omega

/-- The free `1`-marked group `⊤` is not monolithic with witness `FreeGroup.of 0`. -/
theorem not_isMonolithicWith_top_one :
    ¬ IsMonolithicWith (⊤ : MarkedGroup 1) (FreeGroup.of 0) :=
  fun h ↦ not_isMonolithic_top_one ⟨FreeGroup.of 0, h⟩

/-- Class of `n`-marked groups satisfying `Group.avoidsMonolithicQuasiIdentity R w₀`. -/
def avoidsMonolithicMarkings {m : ℕ} (R : Finset (FreeGroup (Fin m))) (w₀ : FreeGroup (Fin m))
    (n : ℕ) : Set (MarkedGroup n) :=
  {G : MarkedGroup n | (Group.avoidsMonolithicQuasiIdentity R w₀).Satisfies G.Carrier}

/-- Membership characterization of `avoidsMonolithicMarkings R w₀ n`. -/
@[simp, grind =]
theorem mem_avoidsMonolithicMarkings_iff {m n : ℕ}
    {R : Finset (FreeGroup (Fin m))} {w₀ : FreeGroup (Fin m)} {G : MarkedGroup n} :
    G ∈ avoidsMonolithicMarkings R w₀ n ↔
      (Group.avoidsMonolithicQuasiIdentity R w₀).Satisfies G.Carrier := Iff.rfl

/-- `avoidsMonolithicMarkings R w₀ n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_avoidsMonolithicMarkings {m : ℕ} (R : Finset (FreeGroup (Fin m)))
    (w₀ : FreeGroup (Fin m)) (n : ℕ) : IsQuasivariety (avoidsMonolithicMarkings R w₀ n) :=
  isQuasivariety_setOf_satisfies (Group.avoidsMonolithicQuasiIdentity R w₀)

/-- Monolithic subgroup exclusion: when `H = ofRelators R` is monolithic with witness `w₀`, a group
`G` satisfies `Group.avoidsMonolithicQuasiIdentity R w₀` iff `H.Carrier` does not embed into `G`. -/
theorem satisfies_avoidsMonolithicQuasiIdentity_iff_not_exists_injective {G : Type*} [Group G]
    {m : ℕ} {R : Finset (FreeGroup (Fin m))} {w₀ : FreeGroup (Fin m)}
    (hmono : IsMonolithicWith (ofRelators (R : Set (FreeGroup (Fin m)))) w₀) :
    (Group.avoidsMonolithicQuasiIdentity R w₀).Satisfies G ↔
      ¬ ∃ φ : (ofRelators (R : Set (FreeGroup (Fin m)))).Carrier →* G, Function.Injective φ := by
  let H := ofRelators (R : Set (FreeGroup (Fin m)))
  rw [Group.QuasiIdentity.satisfies_iff, Group.avoidsMonolithicQuasiIdentity_antecedents,
    Group.avoidsMonolithicQuasiIdentity_consequent]
  constructor
  · rintro hsat ⟨φ, hφ⟩
    have hg : ∀ r ∈ R, FreeGroup.evalWord r (φ ∘ H.gen) = 1 := fun r hr ↦ by
      rw [← FreeGroup.map_evalWord,
        (evalWord_gen_eq_one_iff H r).mpr (Subgroup.subset_normalClosure hr), map_one]
    have hw₀ := hsat (φ ∘ H.gen) hg
    rw [← FreeGroup.map_evalWord, map_eq_one_iff φ hφ, evalWord_gen_eq_one_iff] at hw₀
    exact hmono.1 hw₀
  · intro hno g hg
    by_contra hw₀
    have hR_ker : H.ker ≤ (FreeGroup.lift g).ker := Subgroup.normalClosure_le_normal fun r hr ↦
      MonoidHom.mem_ker.mpr ((FreeGroup.evalWord_def r g).symm.trans (hg r hr))
    let φ : H.Carrier →* G := QuotientGroup.lift H.ker (FreeGroup.lift g) hR_ker
    have hlt : H.ker < (FreeGroup.lift g).ker := lt_of_le_of_ne hR_ker fun heq ↦ hno ⟨φ, by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
      exact (QuotientGroup.eq_one_iff w).mpr (heq ▸ MonoidHom.mem_ker.mp hx)⟩
    exact hw₀ ((FreeGroup.evalWord_def w₀ g).trans
      (MonoidHom.mem_ker.mp (hmono.2 (FreeGroup.lift g).ker (FreeGroup.lift g).normal_ker hlt)))

end MonolithicAndExclusion

section NonVacuityWitnesses

/-- Nontrivial positive witness for `IsVariety` (and hence `IsDefinedByIdentities` and
`IsInvariantUnderMarkingChange`). -/
theorem exists_isVariety_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1),
      G ∈ C ∧ Nontrivial G.Carrier ∧ IsVariety C := by
  let S : Fin 1 → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd 1
  have hnt : Nontrivial (ofMarking S).Carrier :=
    ⟨(ofMarking S).gen 0, 1, fun h ↦ (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) <| by
      simpa [S] using mem_ofMarking_ker.mp ((gen_eq_one_iff _ 0).mp h)⟩
  refine ⟨abelianMarkings 1, ofMarking S, mem_abelianMarkings_iff.mpr fun x y ↦ ?_,
    hnt, isVariety_abelianMarkings 1⟩
  have : Subsingleton (Fin 1) := inferInstance
  have hF : IsMulCommutative (FreeGroup (Fin 1)) :=
    FreeGroup.isMulCommutative_iff_subsingleton.mpr inferInstance
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hF.is_comm.comm u v]

/-- Nontrivial negative witness for `IsVariety` and `IsDefinedByIdentities`. -/
theorem exists_not_isDefinedByIdentities_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1),
      G ∈ C ∧ Nontrivial G.Carrier ∧ ¬ IsDefinedByIdentities C ∧ ¬ IsVariety C := by
  let S : Fin 1 → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd 1
  have hnt : Nontrivial (ofMarking S).Carrier :=
    ⟨(ofMarking S).gen 0, 1, fun h ↦ (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) <| by
      simpa [S] using mem_ofMarking_ker.mp ((gen_eq_one_iff _ 0).mp h)⟩
  exact ⟨torsionFreeMarkings 1, ofMarking S, ofMarking_const_int_mem_torsionFreeMarkings 1, hnt,
    fun h ↦ not_isVariety_torsionFreeMarkings le_rfl (isVariety_iff_isDefinedByIdentities.mpr h),
    not_isVariety_torsionFreeMarkings le_rfl⟩

/-- Nontrivial positive witness for `IsDefinedByIdentities`. -/
theorem exists_isDefinedByIdentities_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1),
      G ∈ C ∧ Nontrivial G.Carrier ∧ IsDefinedByIdentities C :=
  let ⟨C, G, hG, hnt, hV⟩ := exists_isVariety_nontrivial
  ⟨C, G, hG, hnt, hV.isDefinedByIdentities⟩

/-- Nontrivial positive witness for `IsInvariantUnderMarkingChange`. -/
theorem exists_isInvariantUnderMarkingChange_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1),
      G ∈ C ∧ Nontrivial G.Carrier ∧ IsInvariantUnderMarkingChange C :=
  let ⟨C, G, hG, hnt, hV⟩ := exists_isVariety_nontrivial
  ⟨C, G, hG, hnt, hV.isInvariantUnderMarkingChange⟩

/-- Nontrivial negative witness for `IsInvariantUnderMarkingChange`: in `MarkedGroup 2`,
`ofRelators {x₀}` and `ofRelators {x₁}` have isomorphic carriers (`≃* ℤ`) via `Equiv.swap 0 1`. -/
theorem exists_not_isInvariantUnderMarkingChange_nontrivial :
    ∃ (C : Set (MarkedGroup 2)) (G : MarkedGroup 2),
      G ∈ C ∧ Nontrivial G.Carrier ∧ ¬ IsInvariantUnderMarkingChange C := by
  let G₁ : MarkedGroup 2 := ofRelators {FreeGroup.of 0}
  let G₂ : MarkedGroup 2 := ofRelators {FreeGroup.of 1}
  let σ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) := FreeGroup.freeGroupCongr (Equiv.swap 0 1)
  have hker : G₁.ker.map σ.toMonoidHom = G₂.ker := by
    change (Subgroup.normalClosure {FreeGroup.of 0}).map σ.toMonoidHom =
      Subgroup.normalClosure {FreeGroup.of 1}
    rw [Subgroup.map_normalClosure _ σ.toMonoidHom σ.surjective]
    congr 1
    ext w
    simp [σ]
  let e : G₁.Carrier ≃* G₂.Carrier := QuotientGroup.congr G₁.ker G₂.ker σ hker
  refine ⟨{G₁}, G₁, Set.mem_singleton G₁, nontrivial_carrier_ofRelators_singleton_zero 0,
    fun hinv ↦ ?_⟩
  have hG₂ : G₂ = G₁ := Set.mem_singleton_iff.mp ((hinv ⟨e⟩).mp (Set.mem_singleton G₁))
  have h1 : G₁.gen 1 = 1 := (gen_eq_one_iff G₁ 1).mpr
    (hG₂ ▸ Subgroup.subset_normalClosure (Set.mem_singleton (FreeGroup.of (1 : Fin 2))))
  let ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then 1 else Multiplicative.ofAdd 1
  have hle : G₁.ker ≤ ψ.ker := Subgroup.normalClosure_le_normal (by rintro _ rfl; simp [ψ])
  have hψ1 : ψ (FreeGroup.of 1) = 1 := hle ((gen_eq_one_iff G₁ 1).mp h1)
  simp [ψ, ← ofAdd_zero] at hψ1

/-- Nontrivial positive witness for `IsDefinedByQuasiIdentities` and `torsionFreeMarkings`. -/
theorem exists_isDefinedByQuasiIdentities_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1),
      G ∈ C ∧ Nontrivial G.Carrier ∧ IsDefinedByQuasiIdentities C := by
  let S : Fin 1 → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd 1
  have hnt : Nontrivial (ofMarking S).Carrier :=
    ⟨(ofMarking S).gen 0, 1, fun h ↦ (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) <| by
      simpa [S] using mem_ofMarking_ker.mp ((gen_eq_one_iff _ 0).mp h)⟩
  exact ⟨torsionFreeMarkings 1, ofMarking S, ofMarking_const_int_mem_torsionFreeMarkings 1, hnt,
    isDefinedByQuasiIdentities_torsionFreeMarkings 1⟩

/-- Nontrivial negative witness for `IsDefinedByQuasiIdentities`. -/
theorem exists_not_isDefinedByQuasiIdentities_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1),
      G ∈ C ∧ Nontrivial G.Carrier ∧ ¬ IsDefinedByQuasiIdentities C := by
  refine ⟨{⊤}, ⊤, Set.mem_singleton ⊤, nontrivial_carrier_top_succ 0, fun h ↦ ?_⟩
  have hmem : (⊥ : MarkedGroup 1) ∈ resClass ({⊤} : Set (MarkedGroup 1)) :=
    resMarkedGroup_bot ({⊤} : Set (MarkedGroup 1)) ▸ resMarkedGroup_mem_resClass {⊤} ⊥
  rw [← h.eq_resClass, Set.mem_singleton_iff] at hmem
  exact top_ne_bot_succ 0 hmem.symm

/-- Nontrivial negative witness for `torsionFreeMarkings`. -/
theorem exists_notMem_torsionFreeMarkings_nontrivial :
    ∃ G : MarkedGroup 1, Nontrivial G.Carrier ∧ G ∉ torsionFreeMarkings 1 := by
  refine ⟨c2MarkedGroup, nontrivial_carrier_c2MarkedGroup, fun htf ↦ ?_⟩
  have hpow : (c2MarkedGroup.gen 0) ^ 2 = 1 :=
    (gen_pow_eq_one_iff c2MarkedGroup 0 2).mpr
      (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have h1 := (Group.satisfies_powerQuasiIdentity_iff 2).mp (htf 2 (by decide)) _ hpow
  exact isMonolithicWith_c2MarkedGroup.1 ((gen_eq_one_iff c2MarkedGroup 0).mp h1)

/-- Nontrivial positive witness for `IsMonolithicWith` and `IsMonolithic` via `c2MarkedGroup`. -/
theorem exists_isMonolithicWith_nontrivial :
    ∃ (H : MarkedGroup 1) (w₀ : FreeGroup (Fin 1)),
      Nontrivial H.Carrier ∧ IsMonolithicWith H w₀ ∧ IsMonolithic H :=
  ⟨c2MarkedGroup, FreeGroup.of 0, nontrivial_carrier_c2MarkedGroup,
    isMonolithicWith_c2MarkedGroup, isMonolithic_c2MarkedGroup⟩

/-- Nontrivial negative witness for `IsMonolithic` and `IsMonolithicWith` via
`(⊤ : MarkedGroup 1)`. -/
theorem exists_not_isMonolithic_nontrivial :
    ∃ (H : MarkedGroup 1) (w₀ : FreeGroup (Fin 1)),
      Nontrivial H.Carrier ∧ ¬ IsMonolithic H ∧ ¬ IsMonolithicWith H w₀ :=
  ⟨⊤, FreeGroup.of 0, nontrivial_carrier_top_succ 0,
    not_isMonolithic_top_one, not_isMonolithicWith_top_one⟩

end NonVacuityWitnesses

end LimitGroup.MarkedGroup
