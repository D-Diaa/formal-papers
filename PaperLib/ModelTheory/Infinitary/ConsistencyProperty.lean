module

public import TauCeti.ModelTheory.ModelExistence.ConsistencyProperty

/-!
# Lattice Algebra, Subset Closure, and Disjunction Enlargements of Consistency Properties

This module develops the order and complete lattice algebra, subset closure operator, and
disjunction enlargements of Makkai–Keisler consistency properties
(`FirstOrder.Language.ConsistencyProperty`) over `L[[ℕ]]`:

- **`SetLike` and constructive `CompleteLattice`**: `ConsistencyProperty L` is ordered by member
  inclusion (`SetLike`), closed under `⊥`, binary unions (`⊔`), and arbitrary unions (`sSup`), with
  top `⊤ = sSup Set.univ` and interior meets `sInf` and `⊓`. On the nontrivial carrier `Fin 2` over
  `Language.empty`, `finTwoLeftEnum`, `finTwoRightEnum`, and `finTwoSepSentence` witness
  `((C₁ ⊓ C₂ : ConsistencyProperty _) : Set _) ⊂ (C₁ : Set _) ∩ (C₂ : Set _)` and that
  `(C₁ : Set _) ∩ (C₂ : Set _)` is not a consistency property
  (`finTwo_inf_sets_ssubset_inter`, `exists_nontrivial_inf_sets_ssubset_inter`).
- **Subset closure and lattice permanence**: `IsSubsetClosed`, the downward hull `downClosure`, the
  bundled `ClosureOperator` `downClosureOperator`, and permanence of `IsSubsetClosed` under all
  lattice operations and `ofModel`.
- **Disjunction enlargements**: `adjoinDisjunctions` enlarges every member of `C` by a theory `D`
  of countable disjunctions decidable in `C`, producing non-subset-closed consistency properties
  whenever `C` and `D` are nonempty (`not_isSubsetClosed_adjoinDisjunctions`).

## Main definitions

- `PaperLib.FirstOrder.Language.ConsistencyProperty.instSetLike`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.instPartialOrder`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.instBot`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.instSupSet`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.instTop`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.instInfSet`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.instCompleteLattice`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.finTwoLeftEnum`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.finTwoRightEnum`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.finTwoSepSentence`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.IsSubsetClosed`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.downClosure`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.downClosureOperator`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.adjoinDisjunctions`

## Main results

- `PaperLib.FirstOrder.Language.ConsistencyProperty.coe_sInf_subset_biInter`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.coe_inf_subset_inter`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.finTwoLeftEnum_surjective`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.finTwoRightEnum_surjective`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.finTwo_inf_sets_ssubset_inter`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.exists_nontrivial_inf_sets_ssubset_inter`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.downClosure_le_iff`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.downClosure_eq_self_iff`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.isSubsetClosed_ofModel`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.not_isSubsetClosed_adjoinDisjunctions`

## References

- H. J. Keisler, *Model Theory for Infinitary Logic*, North-Holland, 1971,
  `doi:10.1016/s0049-237x(08)x7034-x`.
- M. Makkai, *On the model theory of denumerably long formulas with finite strings of quantifiers*,
  J. Symbolic Logic 34 (1969), 437–459, `doi:10.2307/2270908`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, `doi:10.1017/cbo9780511551574`.

## Tags

infinitary logic, consistency property, complete lattice, closure operator
-/

public section

universe u v w

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language
open BoundedFormulaInf
open _root_.FirstOrder.Language.ConsistencyProperty
  (ofModel mem_ofModel_iff ofSatisfiable mem_ofSatisfiable_iff)

namespace ConsistencyProperty

/-! ### `SetLike` and Constructive `CompleteLattice` Structure -/

section Lattice

variable {L : Language.{u, v}}

/-- A consistency property over `L` is coerced to its underlying family of `L[[ℕ]]`-theories. -/
scoped instance instSetLike : SetLike (ConsistencyProperty L) L[[ℕ]].Theoryω where
  coe C := C.sets
  coe_injective _ _ h := _root_.FirstOrder.Language.ConsistencyProperty.ext h

/-- Coercing a consistency property to a set yields its `sets` field. -/
theorem coe_sets (C : ConsistencyProperty L) : (C : Set L[[ℕ]].Theoryω) = C.sets := rfl

/-- Membership in `C.sets` coincides with `SetLike` membership in `C`. -/
@[scoped simp, scoped grind =]
theorem mem_sets {C : ConsistencyProperty L} {s : L[[ℕ]].Theoryω} : s ∈ C.sets ↔ s ∈ C := Iff.rfl

/-- A theory `s` belongs to `ofModel M hM` iff `M` models `s`. -/
@[simp, grind =]
theorem mem_ofModel {M : Type w} [L[[ℕ]].Structure M]
    {hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)} {s : L[[ℕ]].Theoryω} :
    s ∈ ofModel M hM ↔ s.Model M := by
  rw [← mem_sets, mem_ofModel_iff]

/-- Characterization of membership in `ofSatisfiable T A hA hT` as finite `A`-instance extensions
of `T` that are satisfiable. -/
@[grind =]
theorem mem_ofSatisfiable {A : Fragment L} {T : L.Theoryω} {hA : A.FormationClosed}
    {hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A} {s : L[[ℕ]].Theoryω} :
    s ∈ ofSatisfiable T A hA hT ↔
      (∃ σ : L[[ℕ]].Theoryω, σ.Finite ∧ σ ⊆ A.instances ℕ ∧
        s = (L.lhomWithConstants ℕ).onTheoryω T ∪ σ) ∧ s.IsSatisfiable := by
  rw [← mem_sets, mem_ofSatisfiable_iff]

/-- Consistency properties are partially ordered by set-theoretic inclusion of member families. -/
scoped instance instPartialOrder : PartialOrder (ConsistencyProperty L) :=
  PartialOrder.ofSetLike (ConsistencyProperty L)

/-- Inclusion of consistency properties coincides with subset inclusion of coerced theory sets. -/
theorem le_iff_subset {C₁ C₂ : ConsistencyProperty L} :
    C₁ ≤ C₂ ↔ (C₁ : Set L[[ℕ]].Theoryω) ⊆ C₂ := Iff.rfl

/-- Pointwise membership characterization of the order on consistency properties. -/
theorem le_def {C₁ C₂ : ConsistencyProperty L} :
    C₁ ≤ C₂ ↔ ∀ ⦃s : L[[ℕ]].Theoryω⦄, s ∈ C₁ → s ∈ C₂ := Iff.rfl

/-- The empty family of `L[[ℕ]]`-theories is the least consistency property over `L`. -/
scoped instance instBot : Bot (ConsistencyProperty L) where
  bot :=
    { sets := ∅, no_falsum := fun _ h ↦ False.elim h, no_contradiction := fun _ h ↦ False.elim h
      imp := fun _ h ↦ False.elim h, not_imp := fun _ h ↦ False.elim h
      iInf := fun _ h ↦ False.elim h, not_iInf := fun _ h ↦ False.elim h
      iSup := fun _ h ↦ False.elim h, not_iSup := fun _ h ↦ False.elim h
      all := fun _ h ↦ False.elim h, not_all := fun _ h ↦ False.elim h
      eq_refl := fun _ h ↦ False.elim h, eq_subst := fun _ h ↦ False.elim h
      eq_name := fun _ h ↦ False.elim h }

/-- Arbitrary set-theoretic unions of consistency properties form a consistency property. -/
scoped instance instSupSet : SupSet (ConsistencyProperty L) where
  sSup 𝒞 :=
    { sets := ⋃ C ∈ 𝒞, C.sets
      no_falsum := fun s hs ↦ let ⟨C, _, hsC⟩ := Set.mem_iUnion₂.1 hs; C.no_falsum s hsC
      no_contradiction := fun s hs ↦
        let ⟨C, _, hsC⟩ := Set.mem_iUnion₂.1 hs; C.no_contradiction s hsC
      imp := fun s hs φ ψ h ↦ let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs
        (C.imp s hsC φ ψ h).imp
          (fun h' ↦ Set.mem_iUnion₂.2 ⟨C, hC, h'⟩) (fun h' ↦ Set.mem_iUnion₂.2 ⟨C, hC, h'⟩)
      not_imp := fun s hs φ ψ h ↦ let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs
        ⟨Set.mem_iUnion₂.2 ⟨C, hC, (C.not_imp s hsC φ ψ h).1⟩,
          Set.mem_iUnion₂.2 ⟨C, hC, (C.not_imp s hsC φ ψ h).2⟩⟩
      iInf := fun s hs φs h k ↦
        let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs; Set.mem_iUnion₂.2 ⟨C, hC, C.iInf s hsC φs h k⟩
      not_iInf := fun s hs φs h ↦ let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs
        let ⟨k, hk⟩ := C.not_iInf s hsC φs h; ⟨k, Set.mem_iUnion₂.2 ⟨C, hC, hk⟩⟩
      iSup := fun s hs φs h ↦ let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs
        let ⟨k, hk⟩ := C.iSup s hsC φs h; ⟨k, Set.mem_iUnion₂.2 ⟨C, hC, hk⟩⟩
      not_iSup := fun s hs φs h k ↦
        let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs; Set.mem_iUnion₂.2 ⟨C, hC, C.not_iSup s hsC φs h k⟩
      all := fun s hs φ h c ↦
        let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs; Set.mem_iUnion₂.2 ⟨C, hC, C.all s hsC φ h c⟩
      not_all := fun s hs φ h ↦ let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs
        let ⟨c, hc⟩ := C.not_all s hsC φ h; ⟨c, Set.mem_iUnion₂.2 ⟨C, hC, hc⟩⟩
      eq_refl := fun s hs u ↦
        let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs; Set.mem_iUnion₂.2 ⟨C, hC, C.eq_refl s hsC u⟩
      eq_subst := fun s hs u u' φ hφ hu h ↦ let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs
        Set.mem_iUnion₂.2 ⟨C, hC, C.eq_subst s hsC u u' φ hφ hu h⟩
      eq_name := fun s hs u ↦ let ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.1 hs
        let ⟨c, hc⟩ := C.eq_name s hsC u; ⟨c, Set.mem_iUnion₂.2 ⟨C, hC, hc⟩⟩ }

/-- The greatest consistency property over `L` is `sSup Set.univ`. -/
scoped instance instTop : Top (ConsistencyProperty L) where
  top := sSup Set.univ

/-- The infimum of a family of consistency properties is the supremum of its common lower bounds. -/
scoped instance instInfSet : InfSet (ConsistencyProperty L) where
  sInf 𝒞 := sSup {D : ConsistencyProperty L | ∀ C ∈ 𝒞, D ≤ C}

/-- Constructive `CompleteLattice` structure on `ConsistencyProperty L` whose binary join has
underlying set `C₁.sets ∪ C₂.sets`, whose arbitrary joins are unions, and whose meets are interior
suprema of common lower bounds. -/
scoped instance instCompleteLattice : CompleteLattice (ConsistencyProperty L) where
  sup C₁ C₂ :=
    { sets := C₁.sets ∪ C₂.sets
      no_falsum := fun s hs ↦ Or.elim hs (C₁.no_falsum s) (C₂.no_falsum s)
      no_contradiction := fun s hs ↦ Or.elim hs (C₁.no_contradiction s) (C₂.no_contradiction s)
      imp := fun s hs φ ψ h ↦ Or.elim hs (fun h₁ ↦ (C₁.imp s h₁ φ ψ h).imp Or.inl Or.inl)
        (fun h₂ ↦ (C₂.imp s h₂ φ ψ h).imp Or.inr Or.inr)
      not_imp := fun s hs φ ψ h ↦ Or.elim hs
        (fun h₁ ↦ ⟨Or.inl (C₁.not_imp s h₁ φ ψ h).1, Or.inl (C₁.not_imp s h₁ φ ψ h).2⟩)
        (fun h₂ ↦ ⟨Or.inr (C₂.not_imp s h₂ φ ψ h).1, Or.inr (C₂.not_imp s h₂ φ ψ h).2⟩)
      iInf := fun s hs φs h k ↦ Or.elim hs
        (fun h₁ ↦ Or.inl (C₁.iInf s h₁ φs h k)) (fun h₂ ↦ Or.inr (C₂.iInf s h₂ φs h k))
      not_iInf := fun s hs φs h ↦ Or.elim hs
        (fun h₁ ↦ let ⟨k, hk⟩ := C₁.not_iInf s h₁ φs h; ⟨k, Or.inl hk⟩)
        (fun h₂ ↦ let ⟨k, hk⟩ := C₂.not_iInf s h₂ φs h; ⟨k, Or.inr hk⟩)
      iSup := fun s hs φs h ↦ Or.elim hs
        (fun h₁ ↦ let ⟨k, hk⟩ := C₁.iSup s h₁ φs h; ⟨k, Or.inl hk⟩)
        (fun h₂ ↦ let ⟨k, hk⟩ := C₂.iSup s h₂ φs h; ⟨k, Or.inr hk⟩)
      not_iSup := fun s hs φs h k ↦ Or.elim hs
        (fun h₁ ↦ Or.inl (C₁.not_iSup s h₁ φs h k)) (fun h₂ ↦ Or.inr (C₂.not_iSup s h₂ φs h k))
      all := fun s hs φ h c ↦ Or.elim hs
        (fun h₁ ↦ Or.inl (C₁.all s h₁ φ h c)) (fun h₂ ↦ Or.inr (C₂.all s h₂ φ h c))
      not_all := fun s hs φ h ↦ Or.elim hs
        (fun h₁ ↦ let ⟨c, hc⟩ := C₁.not_all s h₁ φ h; ⟨c, Or.inl hc⟩)
        (fun h₂ ↦ let ⟨c, hc⟩ := C₂.not_all s h₂ φ h; ⟨c, Or.inr hc⟩)
      eq_refl := fun s hs u ↦ Or.elim hs
        (fun h₁ ↦ Or.inl (C₁.eq_refl s h₁ u)) (fun h₂ ↦ Or.inr (C₂.eq_refl s h₂ u))
      eq_subst := fun s hs u u' φ hφ hu h ↦ Or.elim hs
        (fun h₁ ↦ Or.inl (C₁.eq_subst s h₁ u u' φ hφ hu h))
        (fun h₂ ↦ Or.inr (C₂.eq_subst s h₂ u u' φ hφ hu h))
      eq_name := fun s hs u ↦ Or.elim hs
        (fun h₁ ↦ let ⟨c, hc⟩ := C₁.eq_name s h₁ u; ⟨c, Or.inl hc⟩)
        (fun h₂ ↦ let ⟨c, hc⟩ := C₂.eq_name s h₂ u; ⟨c, Or.inr hc⟩) }
  inf C₁ C₂ := sSup {D : ConsistencyProperty L | D ≤ C₁ ∧ D ≤ C₂}
  le_sup_left _ _ _ hs := Or.inl hs
  le_sup_right _ _ _ hs := Or.inr hs
  sup_le _ _ _ h₁ h₂ _ hs := Or.elim hs (fun h ↦ h₁ h) (fun h ↦ h₂ h)
  inf_le_left _ _ _ hs := let ⟨_, hD, hsD⟩ := Set.mem_iUnion₂.1 hs; hD.1 hsD
  inf_le_right _ _ _ hs := let ⟨_, hD, hsD⟩ := Set.mem_iUnion₂.1 hs; hD.2 hsD
  le_inf D _ _ h₁ h₂ _ hs := Set.mem_iUnion₂.2 ⟨D, ⟨h₁, h₂⟩, hs⟩
  isLUB_sSup _ := ⟨fun C hC _ hs ↦ Set.mem_iUnion₂.2 ⟨C, hC, hs⟩,
    fun _ hD _ hs ↦ let ⟨_, hC, hsC⟩ := Set.mem_iUnion₂.1 hs; hD hC hsC⟩
  isGLB_sInf _ := ⟨fun C hC _ hs ↦ let ⟨_, hD, hsD⟩ := Set.mem_iUnion₂.1 hs; hD C hC hsD,
    fun D hD _ hs ↦ Set.mem_iUnion₂.2 ⟨D, fun _ hC ↦ hD hC, hs⟩⟩
  le_top C _ hs := Set.mem_iUnion₂.2 ⟨C, Set.mem_univ C, hs⟩
  bot_le _ _ hs := False.elim hs

/-- No theory belongs to the bottom consistency property `⊥`. -/
@[simp]
theorem notMem_bot (s : L[[ℕ]].Theoryω) : s ∉ (⊥ : ConsistencyProperty L) := id

/-- Membership in the bottom consistency property `⊥` is always false. -/
@[grind =]
theorem mem_bot_iff {s : L[[ℕ]].Theoryω} : s ∈ (⊥ : ConsistencyProperty L) ↔ False := Iff.rfl

/-- Coercing the bottom consistency property `⊥` to a set yields `∅`. -/
@[simp, norm_cast]
theorem coe_bot : ((⊥ : ConsistencyProperty L) : Set L[[ℕ]].Theoryω) = ∅ := rfl

/-- Membership in `C₁ ⊔ C₂` is membership in `C₁` or `C₂`. -/
@[simp, grind =]
theorem mem_sup_iff {C₁ C₂ : ConsistencyProperty L} {s : L[[ℕ]].Theoryω} :
    s ∈ C₁ ⊔ C₂ ↔ s ∈ C₁ ∨ s ∈ C₂ := Iff.rfl

/-- Coercing `C₁ ⊔ C₂` to a set yields the union of the underlying sets. -/
@[simp, norm_cast]
theorem coe_sup (C₁ C₂ : ConsistencyProperty L) :
    ((C₁ ⊔ C₂ : ConsistencyProperty L) : Set L[[ℕ]].Theoryω) =
      (C₁ : Set L[[ℕ]].Theoryω) ∪ (C₂ : Set L[[ℕ]].Theoryω) := rfl

/-- Membership in `sSup 𝒞` is membership in some `C ∈ 𝒞`. -/
@[grind =]
theorem mem_sSup_iff {𝒞 : Set (ConsistencyProperty L)} {s : L[[ℕ]].Theoryω} :
    s ∈ sSup 𝒞 ↔ ∃ C ∈ 𝒞, s ∈ C :=
  ⟨fun h ↦ let ⟨C, hC, hs⟩ := Set.mem_iUnion₂.1 h; ⟨C, hC, hs⟩,
    fun ⟨C, hC, hs⟩ ↦ Set.mem_iUnion₂.2 ⟨C, hC, hs⟩⟩

/-- Coercing `sSup 𝒞` to a set yields the union of the underlying sets of `C ∈ 𝒞`. -/
@[simp, norm_cast]
theorem coe_sSup (𝒞 : Set (ConsistencyProperty L)) :
    ((sSup 𝒞 : ConsistencyProperty L) : Set L[[ℕ]].Theoryω) =
      ⋃ C ∈ 𝒞, (C : Set L[[ℕ]].Theoryω) := rfl

/-- Membership in `⨆ i, f i` is membership in `f i` for some index `i`. -/
@[grind =]
theorem mem_iSup_iff {ι : Sort*} {f : ι → ConsistencyProperty L} {s : L[[ℕ]].Theoryω} :
    s ∈ ⨆ i, f i ↔ ∃ i, s ∈ f i := by
  rw [_root_.iSup, mem_sSup_iff, Set.exists_range_iff]

/-- A theory belongs to `⊤` iff it belongs to some consistency property over `L`. -/
@[grind =]
theorem mem_top_iff {s : L[[ℕ]].Theoryω} :
    s ∈ (⊤ : ConsistencyProperty L) ↔ ∃ C : ConsistencyProperty L, s ∈ C := by
  change s ∈ sSup Set.univ ↔ _; simp only [mem_sSup_iff, Set.mem_univ, true_and]

/-- A theory belongs to `sInf 𝒞` iff it belongs to some common lower bound of `𝒞`. -/
@[grind =]
theorem mem_sInf_iff {𝒞 : Set (ConsistencyProperty L)} {s : L[[ℕ]].Theoryω} :
    s ∈ sInf 𝒞 ↔ ∃ D : ConsistencyProperty L, (∀ C ∈ 𝒞, D ≤ C) ∧ s ∈ D :=
  ⟨fun h ↦ let ⟨D, hD, hs⟩ := Set.mem_iUnion₂.1 h; ⟨D, hD, hs⟩,
    fun ⟨D, hD, hs⟩ ↦ Set.mem_iUnion₂.2 ⟨D, hD, hs⟩⟩

/-- A theory belongs to `C₁ ⊓ C₂` iff it belongs to some common lower bound `D` of `C₁` and `C₂`. -/
@[grind =]
theorem mem_inf_iff {C₁ C₂ : ConsistencyProperty L} {s : L[[ℕ]].Theoryω} :
    s ∈ C₁ ⊓ C₂ ↔ ∃ D : ConsistencyProperty L, (D ≤ C₁ ∧ D ≤ C₂) ∧ s ∈ D :=
  ⟨fun h ↦ let ⟨D, hD, hs⟩ := Set.mem_iUnion₂.1 h; ⟨D, hD, hs⟩,
    fun ⟨D, hD, hs⟩ ↦ Set.mem_iUnion₂.2 ⟨D, hD, hs⟩⟩

/-- Every member of `sInf 𝒞` lies in the set-theoretic intersection of `𝒞`. -/
theorem coe_sInf_subset_biInter (𝒞 : Set (ConsistencyProperty L)) :
    ((sInf 𝒞 : ConsistencyProperty L) : Set L[[ℕ]].Theoryω) ⊆
      ⋂ C ∈ 𝒞, (C : Set L[[ℕ]].Theoryω) := fun _ hs ↦
  let ⟨_, hD, hsD⟩ := mem_sInf_iff.1 hs; Set.mem_iInter₂.2 fun C hC ↦ hD C hC hsD

/-- Every member of `C₁ ⊓ C₂` lies in `(C₁ : Set _) ∩ (C₂ : Set _)`. -/
theorem coe_inf_subset_inter (C₁ C₂ : ConsistencyProperty L) :
    ((C₁ ⊓ C₂ : ConsistencyProperty L) : Set L[[ℕ]].Theoryω) ⊆
      (C₁ : Set L[[ℕ]].Theoryω) ∩ (C₂ : Set L[[ℕ]].Theoryω) :=
  fun _ hs ↦ ⟨(inf_le_left : C₁ ⊓ C₂ ≤ C₁) hs, (inf_le_right : C₁ ⊓ C₂ ≤ C₂) hs⟩

end Lattice

section NonIntersection

attribute [local instance] Language.emptyStructure

/-- First surjective Henkin constant interpretation `ℕ → Fin 2` (`0, 0, 1, 1, ...`). -/
@[expose] def finTwoLeftEnum : ℕ → Fin 2 := fun c ↦ if c ≤ 1 then 0 else 1

/-- Definitional unfolding of `finTwoLeftEnum`. -/
theorem finTwoLeftEnum_def (c : ℕ) : finTwoLeftEnum c = if c ≤ 1 then 0 else 1 := rfl

/-- `finTwoLeftEnum` evaluates to `0` at `0`. -/
@[simp] theorem finTwoLeftEnum_zero : finTwoLeftEnum 0 = 0 := rfl

/-- `finTwoLeftEnum` evaluates to `0` at `1`. -/
@[simp] theorem finTwoLeftEnum_one : finTwoLeftEnum 1 = 0 := rfl

/-- `finTwoLeftEnum` evaluates to `1` at `2`. -/
@[simp] theorem finTwoLeftEnum_two : finTwoLeftEnum 2 = 1 := rfl

/-- Second surjective Henkin constant interpretation `ℕ → Fin 2` (`0, 1, 1, 1, ...`). -/
@[expose] def finTwoRightEnum : ℕ → Fin 2 := fun c ↦ if c = 0 then 0 else 1

/-- Definitional unfolding of `finTwoRightEnum`. -/
theorem finTwoRightEnum_def (c : ℕ) : finTwoRightEnum c = if c = 0 then 0 else 1 := rfl

/-- `finTwoRightEnum` evaluates to `0` at `0`. -/
@[simp] theorem finTwoRightEnum_zero : finTwoRightEnum 0 = 0 := rfl

/-- `finTwoRightEnum` evaluates to `1` at `1`. -/
@[simp] theorem finTwoRightEnum_one : finTwoRightEnum 1 = 1 := rfl

/-- `finTwoRightEnum` evaluates to `1` at `2`. -/
@[simp] theorem finTwoRightEnum_two : finTwoRightEnum 2 = 1 := rfl

/-- `finTwoLeftEnum : ℕ → Fin 2` is surjective. -/
theorem finTwoLeftEnum_surjective : Function.Surjective finTwoLeftEnum := by
  rintro ⟨_ | _ | n, hn⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · omega

/-- `finTwoRightEnum : ℕ → Fin 2` is surjective. -/
theorem finTwoRightEnum_surjective : Function.Surjective finTwoRightEnum := by
  rintro ⟨_ | _ | n, hn⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · omega

/-- The countable disjunction `⋁_{k : ℕ} θ_k` over `Language.empty[[ℕ]]` with `θ_0 := (c_0 = c_1)`
and `θ_k := (c_1 = c_2)` for `k ≥ 1`, separating the naive intersection of the `Fin 2` consistency
properties induced by `finTwoLeftEnum` and `finTwoRightEnum` from their lattice meet. -/
@[expose] def finTwoSepSentence : Language.empty[[ℕ]].Sentenceω :=
  BoundedFormulaInf.iSup fun k ↦
    if k = 0 then equal (Language.empty.con 0).term (Language.empty.con 1).term
    else equal (Language.empty.con 1).term (Language.empty.con 2).term

/-- Unfolding equation for `finTwoSepSentence`. -/
theorem finTwoSepSentence_def :
    finTwoSepSentence = BoundedFormulaInf.iSup fun k ↦
      if k = 0 then equal (Language.empty.con 0).term (Language.empty.con 1).term
      else equal (Language.empty.con 1).term (Language.empty.con 2).term := rfl

/-- **Concrete `Fin 2` non-closure under naive intersection**: for the semantic consistency
properties `C₁` and `C₂` on `Fin 2` over `Language.empty` induced by `finTwoLeftEnum` and
`finTwoRightEnum`, `{finTwoSepSentence}` belongs to both `C₁` and `C₂` yet lies outside `C₁ ⊓ C₂`,
so `((C₁ ⊓ C₂ : ConsistencyProperty _) : Set _) ⊂ (C₁ : Set _) ∩ (C₂ : Set _)` and
`(C₁ : Set _) ∩ (C₂ : Set _)` is not a consistency property. -/
theorem finTwo_inf_sets_ssubset_inter :
    let C₁ : ConsistencyProperty Language.empty :=
      let := constantsOn.structure finTwoLeftEnum; ofModel (Fin 2) finTwoLeftEnum_surjective
    let C₂ : ConsistencyProperty Language.empty :=
      let := constantsOn.structure finTwoRightEnum; ofModel (Fin 2) finTwoRightEnum_surjective
    {finTwoSepSentence} ∈ C₁ ∧ {finTwoSepSentence} ∈ C₂ ∧ {finTwoSepSentence} ∉ C₁ ⊓ C₂ ∧
      ((C₁ ⊓ C₂ : ConsistencyProperty Language.empty) : Set Language.empty[[ℕ]].Theoryω) ⊂
        (C₁ : Set Language.empty[[ℕ]].Theoryω) ∩ (C₂ : Set Language.empty[[ℕ]].Theoryω) ∧
      ¬ ∃ D : ConsistencyProperty Language.empty,
        (D : Set Language.empty[[ℕ]].Theoryω) =
          (C₁ : Set Language.empty[[ℕ]].Theoryω) ∩ (C₂ : Set Language.empty[[ℕ]].Theoryω) := by
  intro C₁ C₂
  let φs : ℕ → Language.empty[[ℕ]].Sentenceω := fun k ↦
    if k = 0 then equal (Language.empty.con 0).term (Language.empty.con 1).term
    else equal (Language.empty.con 1).term (Language.empty.con 2).term
  have hC₁ : {finTwoSepSentence} ∈ C₁ := by
    let := constantsOn.structure finTwoLeftEnum
    refine (mem_ofModel (L := Language.empty) (M := Fin 2)
      (hM := finTwoLeftEnum_surjective)).2 ?_
    rw [Theoryω.model_singleton_iff, finTwoSepSentence_def, SentenceInf.realize_iSup]
    refine ⟨0, ?_⟩
    simp only [↓reduceIte, SentenceInf.realize_def, FormulaInf.realize_def, realize_equal,
      Term.realize_constants, coe_con_constantsOn_structure, finTwoLeftEnum_zero,
      finTwoLeftEnum_one]
  have hC₂ : {finTwoSepSentence} ∈ C₂ := by
    let := constantsOn.structure finTwoRightEnum
    refine (mem_ofModel (L := Language.empty) (M := Fin 2)
      (hM := finTwoRightEnum_surjective)).2 ?_
    rw [Theoryω.model_singleton_iff, finTwoSepSentence_def, SentenceInf.realize_iSup]
    refine ⟨1, ?_⟩
    simp only [one_ne_zero, ↓reduceIte, SentenceInf.realize_def, FormulaInf.realize_def,
      realize_equal, Term.realize_constants, coe_con_constantsOn_structure, finTwoRightEnum_one,
      finTwoRightEnum_two]
  have hnotInf : {finTwoSepSentence} ∉ C₁ ⊓ C₂ := by
    rw [mem_inf_iff]
    rintro ⟨D, ⟨hD₁, hD₂⟩, hφD⟩
    obtain ⟨k, hk⟩ := D.iSup {finTwoSepSentence} (mem_sets.2 hφD) φs
      (Set.mem_singleton finTwoSepSentence)
    rw [mem_sets] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · let := constantsOn.structure finTwoRightEnum
      have hk₂ := (mem_ofModel (L := Language.empty) (M := Fin 2)
        (hM := finTwoRightEnum_surjective)).1 (hD₂ hk)
      have heq := (Theoryω.model_insert_iff.1 hk₂).1
      simp only [φs, ↓reduceIte, SentenceInf.realize_def, FormulaInf.realize_def, realize_equal,
        Term.realize_constants, coe_con_constantsOn_structure] at heq
      exact absurd heq (by decide)
    · let := constantsOn.structure finTwoLeftEnum
      have hk₁ := (mem_ofModel (L := Language.empty) (M := Fin 2)
        (hM := finTwoLeftEnum_surjective)).1 (hD₁ hk)
      have heq := (Theoryω.model_insert_iff.1 hk₁).1
      simp only [φs, hk0, ↓reduceIte, SentenceInf.realize_def, FormulaInf.realize_def,
        realize_equal, Term.realize_constants, coe_con_constantsOn_structure] at heq
      exact absurd heq (by decide)
  have hnotCP : ¬ ∃ D : ConsistencyProperty Language.empty,
      (D : Set Language.empty[[ℕ]].Theoryω) =
        (C₁ : Set Language.empty[[ℕ]].Theoryω) ∩ (C₂ : Set Language.empty[[ℕ]].Theoryω) := by
    rintro ⟨D, hD⟩
    have hle₁ : D ≤ C₁ := le_iff_subset.2 (hD.symm ▸ Set.inter_subset_left)
    have hle₂ : D ≤ C₂ := le_iff_subset.2 (hD.symm ▸ Set.inter_subset_right)
    have hmemD : {finTwoSepSentence} ∈ D := SetLike.mem_coe.1 (hD.symm ▸ ⟨hC₁, hC₂⟩)
    exact hnotInf (mem_inf_iff.2 ⟨D, ⟨hle₁, hle₂⟩, hmemD⟩)
  exact ⟨hC₁, hC₂, hnotInf,
    ⟨coe_inf_subset_inter C₁ C₂, fun hsub ↦ hnotInf (hsub ⟨hC₁, hC₂⟩)⟩, hnotCP⟩

/-- **Non-closure under naive intersection**: on the nontrivial carrier `Fin 2` over
`Language.empty`, two surjective Henkin interpretations yield semantic consistency properties `C₁`
and `C₂` and a countable disjunction `φ` with `{φ} ∈ C₁`, `{φ} ∈ C₂`, and `{φ} ∉ C₁ ⊓ C₂`, so
`((C₁ ⊓ C₂ : ConsistencyProperty _) : Set _) ⊂ (C₁ : Set _) ∩ (C₂ : Set _)` and
`(C₁ : Set _) ∩ (C₂ : Set _)` is not a consistency property. -/
theorem exists_nontrivial_inf_sets_ssubset_inter :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.empty.Structure M) (e₁ e₂ : ℕ → M)
      (h₁ : let := constantsOn.structure e₁;
        Function.Surjective fun c : ℕ ↦ (Language.empty.con c : M))
      (h₂ : let := constantsOn.structure e₂;
        Function.Surjective fun c : ℕ ↦ (Language.empty.con c : M))
      (φ : Language.empty[[ℕ]].Sentenceω),
      let C₁ : ConsistencyProperty Language.empty :=
        let := constantsOn.structure e₁; ofModel M h₁
      let C₂ : ConsistencyProperty Language.empty :=
        let := constantsOn.structure e₂; ofModel M h₂
      {φ} ∈ C₁ ∧ {φ} ∈ C₂ ∧ {φ} ∉ C₁ ⊓ C₂ ∧
        ((C₁ ⊓ C₂ : ConsistencyProperty Language.empty) : Set _) ⊂
          (C₁ : Set Language.empty[[ℕ]].Theoryω) ∩ (C₂ : Set Language.empty[[ℕ]].Theoryω) ∧
        ¬ ∃ D : ConsistencyProperty Language.empty,
          (D : Set Language.empty[[ℕ]].Theoryω) =
            (C₁ : Set Language.empty[[ℕ]].Theoryω) ∩ (C₂ : Set Language.empty[[ℕ]].Theoryω) :=
  ⟨Fin 2, inferInstance, inferInstance, finTwoLeftEnum, finTwoRightEnum,
    finTwoLeftEnum_surjective, finTwoRightEnum_surjective, finTwoSepSentence,
    finTwo_inf_sets_ssubset_inter⟩

end NonIntersection

/-! ### Subset Closure Operator and Disjunction Enlargements -/

section SubsetClosure

variable {L : Language.{u, v}}

/-- A consistency property `C` is **subset-closed** when every subtheory of a member of `C` is
again a member of `C`. -/
@[expose] def IsSubsetClosed (C : ConsistencyProperty L) : Prop :=
  ∀ ⦃s t : L[[ℕ]].Theoryω⦄, s ⊆ t → t ∈ C → s ∈ C

/-- Unfolding equation for `IsSubsetClosed`. -/
theorem isSubsetClosed_def (C : ConsistencyProperty L) :
    IsSubsetClosed C = ∀ ⦃s t : L[[ℕ]].Theoryω⦄, s ⊆ t → t ∈ C → s ∈ C := rfl

/-- Unfolding characterization of `IsSubsetClosed`. -/
@[grind =]
theorem isSubsetClosed_iff {C : ConsistencyProperty L} :
    IsSubsetClosed C ↔ ∀ ⦃s t : L[[ℕ]].Theoryω⦄, s ⊆ t → t ∈ C → s ∈ C := Iff.rfl

/-- Downward monotonicity of membership in a subset-closed consistency property. -/
theorem IsSubsetClosed.mono {C : ConsistencyProperty L} (hC : IsSubsetClosed C)
    {s t : L[[ℕ]].Theoryω} (hst : s ⊆ t) (ht : t ∈ C) : s ∈ C := hC hst ht

/-- The **downward subset closure** of `C`: all subtheories of members of `C`. -/
@[expose] def downClosure (C : ConsistencyProperty L) : ConsistencyProperty L where
  sets := {s | ∃ t ∈ C, s ⊆ t}
  no_falsum := fun _ ⟨t, ht, hst⟩ hb ↦ C.no_falsum t ht (hst hb)
  no_contradiction := fun _ ⟨t, ht, hst⟩ φ hφ hnφ ↦ C.no_contradiction t ht φ (hst hφ) (hst hnφ)
  imp := fun _ ⟨t, ht, hst⟩ φ ψ h ↦ (C.imp t ht φ ψ (hst h)).imp
    (fun h' ↦ ⟨_, h', Set.insert_subset_insert hst⟩)
    (fun h' ↦ ⟨_, h', Set.insert_subset_insert hst⟩)
  not_imp := fun _ ⟨t, ht, hst⟩ φ ψ h ↦
    ⟨⟨_, (C.not_imp t ht φ ψ (hst h)).1, Set.insert_subset_insert hst⟩,
      ⟨_, (C.not_imp t ht φ ψ (hst h)).2, Set.insert_subset_insert hst⟩⟩
  iInf := fun _ ⟨t, ht, hst⟩ φs h k ↦ ⟨_, C.iInf t ht φs (hst h) k, Set.insert_subset_insert hst⟩
  not_iInf := fun _ ⟨t, ht, hst⟩ φs h ↦
    let ⟨k, hk⟩ := C.not_iInf t ht φs (hst h); ⟨k, _, hk, Set.insert_subset_insert hst⟩
  iSup := fun _ ⟨t, ht, hst⟩ φs h ↦
    let ⟨k, hk⟩ := C.iSup t ht φs (hst h); ⟨k, _, hk, Set.insert_subset_insert hst⟩
  not_iSup := fun _ ⟨t, ht, hst⟩ φs h k ↦
    ⟨_, C.not_iSup t ht φs (hst h) k, Set.insert_subset_insert hst⟩
  all := fun _ ⟨t, ht, hst⟩ φ h c ↦ ⟨_, C.all t ht φ (hst h) c, Set.insert_subset_insert hst⟩
  not_all := fun _ ⟨t, ht, hst⟩ φ h ↦
    let ⟨c, hc⟩ := C.not_all t ht φ (hst h); ⟨c, _, hc, Set.insert_subset_insert hst⟩
  eq_refl := fun _ ⟨t, ht, hst⟩ u ↦ ⟨_, C.eq_refl t ht u, Set.insert_subset_insert hst⟩
  eq_subst := fun _ ⟨t, ht, hst⟩ u u' φ hφ hu h ↦
    ⟨_, C.eq_subst t ht u u' φ hφ (hst hu) (hst h), Set.insert_subset_insert hst⟩
  eq_name := fun _ ⟨t, ht, hst⟩ u ↦
    let ⟨c, hc⟩ := C.eq_name t ht u; ⟨c, _, hc, Set.insert_subset_insert hst⟩

/-- Set-level equation for `downClosure`. -/
theorem downClosure_def (C : ConsistencyProperty L) :
    (downClosure C : Set L[[ℕ]].Theoryω) = {s | ∃ t ∈ C, s ⊆ t} := rfl

/-- A theory `s` belongs to `downClosure C` iff it is a subset of some member `t ∈ C`. -/
@[grind =]
theorem mem_downClosure_iff {C : ConsistencyProperty L} {s : L[[ℕ]].Theoryω} :
    s ∈ downClosure C ↔ ∃ t ∈ C, s ⊆ t := Iff.rfl

/-- Every consistency property is contained in its downward subset closure. -/
theorem le_downClosure (C : ConsistencyProperty L) : C ≤ downClosure C :=
  fun s hs ↦ ⟨s, hs, Set.Subset.rfl⟩

/-- Downward subset closure is monotone with respect to inclusion of consistency properties. -/
theorem downClosure_mono : Monotone (downClosure (L := L)) :=
  fun _ _ h _ ⟨t, ht, hst⟩ ↦ ⟨t, h ht, hst⟩

/-- The downward subset closure of any consistency property is subset-closed. -/
theorem isSubsetClosed_downClosure (C : ConsistencyProperty L) :
    IsSubsetClosed (downClosure C) :=
  fun _ _ hsu ⟨t, ht, hut⟩ ↦ ⟨t, ht, hsu.trans hut⟩

/-- `downClosure C` is the least subset-closed consistency property above `C`. -/
theorem downClosure_le_iff {C D : ConsistencyProperty L} (hD : IsSubsetClosed D) :
    downClosure C ≤ D ↔ C ≤ D :=
  ⟨(le_downClosure C).trans, fun hCD _ ⟨_, ht, hst⟩ ↦ hD hst (hCD ht)⟩

/-- A consistency property equals `downClosure C` if and only if it is subset-closed. -/
theorem downClosure_eq_self_iff {C : ConsistencyProperty L} :
    downClosure C = C ↔ IsSubsetClosed C :=
  ⟨fun h ↦ h ▸ isSubsetClosed_downClosure C,
    fun hC ↦ le_antisymm ((downClosure_le_iff hC).2 le_rfl) (le_downClosure C)⟩

/-- Downward subset closure is idempotent. -/
@[simp]
theorem downClosure_idem (C : ConsistencyProperty L) :
    downClosure (downClosure C) = downClosure C :=
  downClosure_eq_self_iff.2 (isSubsetClosed_downClosure C)

/-- Bundled `ClosureOperator` on `ConsistencyProperty L` sending `C` to `downClosure C`, with
`IsSubsetClosed` as its closedness predicate. -/
@[expose] def downClosureOperator : ClosureOperator (ConsistencyProperty L) where
  toFun := downClosure
  monotone' := downClosure_mono
  le_closure' := le_downClosure
  idempotent' := downClosure_idem
  IsClosed := IsSubsetClosed
  isClosed_iff := downClosure_eq_self_iff.symm

/-- Evaluation of `downClosureOperator` on a consistency property `C`. -/
@[simp]
theorem downClosureOperator_apply (C : ConsistencyProperty L) :
    downClosureOperator C = downClosure C := rfl

/-- Closedness under `downClosureOperator` coincides with `IsSubsetClosed`. -/
@[simp]
theorem downClosureOperator_isClosed_iff {C : ConsistencyProperty L} :
    (downClosureOperator (L := L)).IsClosed C ↔ IsSubsetClosed C := Iff.rfl

/-- The bottom consistency property `⊥` is subset-closed. -/
theorem isSubsetClosed_bot : IsSubsetClosed (⊥ : ConsistencyProperty L) := fun _ _ _ h ↦ h

/-- The greatest consistency property `⊤` is subset-closed. -/
theorem isSubsetClosed_top : IsSubsetClosed (⊤ : ConsistencyProperty L) :=
  fun _ _ hst ht ↦ let ⟨D, htD⟩ := mem_top_iff.1 ht; mem_top_iff.2 ⟨downClosure D, ⟨_, htD, hst⟩⟩

/-- Binary joins preserve subset-closedness. -/
theorem IsSubsetClosed.sup {C₁ C₂ : ConsistencyProperty L}
    (h₁ : IsSubsetClosed C₁) (h₂ : IsSubsetClosed C₂) : IsSubsetClosed (C₁ ⊔ C₂) :=
  fun _ _ hst ht ↦ Or.elim ht (fun h ↦ Or.inl (h₁ hst h)) (fun h ↦ Or.inr (h₂ hst h))

/-- Arbitrary joins preserve subset-closedness. -/
theorem IsSubsetClosed.sSup {𝒞 : Set (ConsistencyProperty L)}
    (h : ∀ C ∈ 𝒞, IsSubsetClosed C) : IsSubsetClosed (sSup 𝒞) :=
  fun _ _ hst ht ↦ let ⟨C, hC, htC⟩ := mem_sSup_iff.1 ht; mem_sSup_iff.2 ⟨C, hC, h C hC hst htC⟩

/-- Indexed joins preserve subset-closedness. -/
theorem IsSubsetClosed.iSup {ι : Sort*} {f : ι → ConsistencyProperty L}
    (h : ∀ i, IsSubsetClosed (f i)) : IsSubsetClosed (⨆ i, f i) :=
  IsSubsetClosed.sSup <| Set.forall_mem_range.2 h

/-- Arbitrary meets preserve subset-closedness. -/
theorem IsSubsetClosed.sInf {𝒞 : Set (ConsistencyProperty L)}
    (h : ∀ C ∈ 𝒞, IsSubsetClosed C) : IsSubsetClosed (sInf 𝒞) :=
  fun _ _ hst ht ↦
    let ⟨D, hD, htD⟩ := mem_sInf_iff.1 ht
    mem_sInf_iff.2 ⟨downClosure D,
      fun C hC ↦ (downClosure_le_iff (h C hC)).2 (hD C hC), ⟨_, htD, hst⟩⟩

/-- Binary meets preserve subset-closedness. -/
theorem IsSubsetClosed.inf {C₁ C₂ : ConsistencyProperty L}
    (h₁ : IsSubsetClosed C₁) (h₂ : IsSubsetClosed C₂) : IsSubsetClosed (C₁ ⊓ C₂) :=
  fun _ _ hst ht ↦
    let ⟨D, ⟨hD₁, hD₂⟩, htD⟩ := mem_inf_iff.1 ht
    mem_inf_iff.2 ⟨downClosure D,
      ⟨(downClosure_le_iff h₁).2 hD₁, (downClosure_le_iff h₂).2 hD₂⟩, ⟨_, htD, hst⟩⟩

/-- Every semantic consistency property `ofModel M hM` is subset-closed. -/
theorem isSubsetClosed_ofModel (M : Type w) [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) :
    IsSubsetClosed (ofModel M hM) :=
  fun _ _ hst ht ↦ mem_ofModel.2 ((mem_ofModel.1 ht).mono hst)

end SubsetClosure

section AdjoinDisjunctions

variable {L : Language.{u, v}}

private theorem mem_of_mem_union_disjunctions {D : L[[ℕ]].Theoryω}
    {P : (ℕ → L[[ℕ]].Sentenceω) → Prop}
    (hD : ∀ φ ∈ D, ∃ φs : ℕ → L[[ℕ]].Sentenceω, φ = BoundedFormulaInf.iSup φs ∧ P φs)
    {t : L[[ℕ]].Theoryω} {φ : L[[ℕ]].Sentenceω} (h : φ ∈ t ∪ D)
    (hφ : ∀ φs, φ ≠ BoundedFormulaInf.iSup φs) : φ ∈ t :=
  h.resolve_right fun h ↦ (hD φ h).elim fun φs h' ↦ hφ φs h'.1

/-- The **disjunction enlargement** of `C` by a theory `D` of countable disjunctions, each of which
every member `t ∈ C` can extend by at least one disjunct inside `C`. -/
@[expose] def adjoinDisjunctions (C : ConsistencyProperty L) (D : L[[ℕ]].Theoryω)
    (hD : ∀ φ ∈ D, ∃ φs : ℕ → L[[ℕ]].Sentenceω, φ = BoundedFormulaInf.iSup φs ∧
      ∀ t ∈ C, ∃ k, insert (φs k) t ∈ C) : ConsistencyProperty L where
  sets := (· ∪ D) '' (C : Set L[[ℕ]].Theoryω)
  no_falsum := by
    rintro _ ⟨t, ht, rfl⟩ h
    exact C.no_falsum t ht (mem_of_mem_union_disjunctions hD h fun _ ↦ nofun)
  no_contradiction := by
    rintro _ ⟨t, ht, rfl⟩ φ hφ hnφ
    have hnφt := mem_of_mem_union_disjunctions hD hnφ fun _ ↦ nofun
    rcases hφ with hφ | hφ
    · exact C.no_contradiction t ht φ hφ hnφt
    · obtain ⟨φs, rfl, hφs⟩ := hD φ hφ; obtain ⟨k, hk⟩ := hφs t ht
      exact C.no_contradiction _ (C.not_iSup _ hk φs (Set.mem_insert_of_mem _ hnφt) k) (φs k)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
  imp := by
    rintro _ ⟨t, ht, rfl⟩ φ ψ h
    exact (C.imp t ht φ ψ (mem_of_mem_union_disjunctions hD h fun _ ↦ nofun)).imp
      (⟨_, ·, Set.insert_union⟩) (⟨_, ·, Set.insert_union⟩)
  not_imp := by
    rintro _ ⟨t, ht, rfl⟩ φ ψ h
    exact (C.not_imp t ht φ ψ (mem_of_mem_union_disjunctions hD h fun _ ↦ nofun)).imp
      (⟨_, ·, Set.insert_union⟩) (⟨_, ·, Set.insert_union⟩)
  iInf := by
    rintro _ ⟨t, ht, rfl⟩ φs h k
    exact ⟨_, C.iInf t ht φs (mem_of_mem_union_disjunctions hD h fun _ ↦ nofun) k,
      Set.insert_union⟩
  not_iInf := by
    rintro _ ⟨t, ht, rfl⟩ φs h
    exact (C.not_iInf t ht φs (mem_of_mem_union_disjunctions hD h fun _ ↦ nofun)).imp
      fun _ hk ↦ ⟨_, hk, Set.insert_union⟩
  iSup := by
    rintro _ ⟨t, ht, rfl⟩ φs (h | h)
    · exact (C.iSup t ht φs h).imp fun _ hk ↦ ⟨_, hk, Set.insert_union⟩
    · obtain ⟨φs', hφs, hφs'⟩ := hD _ h; cases hφs
      exact (hφs' t ht).imp fun _ hk ↦ ⟨_, hk, Set.insert_union⟩
  not_iSup := by
    rintro _ ⟨t, ht, rfl⟩ φs h k
    exact ⟨_, C.not_iSup t ht φs (mem_of_mem_union_disjunctions hD h fun _ ↦ nofun) k,
      Set.insert_union⟩
  all := by
    rintro _ ⟨t, ht, rfl⟩ φ h c
    exact ⟨_, C.all t ht φ (mem_of_mem_union_disjunctions hD h fun _ ↦ nofun) c, Set.insert_union⟩
  not_all := by
    rintro _ ⟨t, ht, rfl⟩ φ h
    exact (C.not_all t ht φ (mem_of_mem_union_disjunctions hD h fun _ ↦ nofun)).imp
      fun _ hc ↦ ⟨_, hc, Set.insert_union⟩
  eq_refl := by rintro _ ⟨t, ht, rfl⟩ u; exact ⟨_, C.eq_refl t ht u, Set.insert_union⟩
  eq_subst := by
    rintro _ ⟨t, ht, rfl⟩ u u' φ hφ hu h
    refine ⟨_, C.eq_subst t ht u u' φ hφ (mem_of_mem_union_disjunctions hD hu fun _ ↦ nofun)
      (mem_of_mem_union_disjunctions hD h fun φs h' ↦ ?_), Set.insert_union⟩
    have hat := hφ.substBounds fun _ ↦ u; rw [← inst_def, h'] at hat; nomatch hat
  eq_name := by
    rintro _ ⟨t, ht, rfl⟩ u; exact (C.eq_name t ht u).imp fun _ hc ↦ ⟨_, hc, Set.insert_union⟩

/-- Set-level equation for `adjoinDisjunctions`. -/
theorem adjoinDisjunctions_def (C : ConsistencyProperty L) (D : L[[ℕ]].Theoryω)
    (hD : ∀ φ ∈ D, ∃ φs : ℕ → L[[ℕ]].Sentenceω, φ = BoundedFormulaInf.iSup φs ∧
      ∀ t ∈ C, ∃ k, insert (φs k) t ∈ C) :
    (adjoinDisjunctions C D hD : Set L[[ℕ]].Theoryω) = (· ∪ D) '' (C : Set L[[ℕ]].Theoryω) := rfl

section AdjoinAPI

variable {C : ConsistencyProperty L} {D : L[[ℕ]].Theoryω}
  {hD : ∀ φ ∈ D, ∃ φs : ℕ → L[[ℕ]].Sentenceω, φ = BoundedFormulaInf.iSup φs ∧
    ∀ t ∈ C, ∃ k, insert (φs k) t ∈ C}

/-- A theory `s` belongs to `adjoinDisjunctions C D hD` iff it has the form `t ∪ D` for some
`t ∈ C`. -/
@[grind =]
theorem mem_adjoinDisjunctions_iff {s : L[[ℕ]].Theoryω} :
    s ∈ adjoinDisjunctions C D hD ↔ ∃ t ∈ C, t ∪ D = s := Iff.rfl

/-- Extending any member `t ∈ C` by `D` belongs to `adjoinDisjunctions C D hD`. -/
theorem union_mem_adjoinDisjunctions {t : L[[ℕ]].Theoryω} (ht : t ∈ C) :
    t ∪ D ∈ adjoinDisjunctions C D hD := ⟨t, ht, rfl⟩

/-- Adjoining a nonempty disjunction set to a nonempty consistency property produces a consistency
property that is not subset-closed. -/
theorem not_isSubsetClosed_adjoinDisjunctions {t₀ : L[[ℕ]].Theoryω} (ht₀ : t₀ ∈ C)
    (hDne : D.Nonempty) : ¬IsSubsetClosed (adjoinDisjunctions C D hD) := by
  intro hsub
  obtain ⟨δ, hδ⟩ := hDne
  obtain ⟨t, -, htD⟩ := mem_adjoinDisjunctions_iff.1
    (hsub (Set.empty_subset (t₀ ∪ D)) (union_mem_adjoinDisjunctions ht₀))
  exact (htD ▸ Or.inr hδ : δ ∈ (∅ : L[[ℕ]].Theoryω))

end AdjoinAPI

end AdjoinDisjunctions

end ConsistencyProperty

end PaperLib.FirstOrder.Language
