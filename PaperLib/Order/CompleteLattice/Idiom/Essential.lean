module

public import PaperLib.Algebra.Module.BaerInjective
public import PaperLib.Order.CompleteLattice.Idiom.Defs
public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import Mathlib.Order.Interval.Basic
public import Mathlib.Order.Irreducible
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Intervals, Diamond Similarity, Essential Elements, and Condition `C₁` in Idioms

This module develops closed intervals (`NonemptyInterval α`), diamond similarity, simple,
complemented, weakly atomic, uniform, and semisimple intervals, essential elements, relative
pseudocomplements, maximal essential extensions, condition `C₁`, and the Cantor–Bendixson essential
infimum (`PaperLib.Idiom.essentialInf`) and socle (`PaperLib.Idiom.atomSup`) in idioms.

## Main definitions

- `PaperLib.Idiom.mkInterval`, `PaperLib.Idiom.trivialIntervals`: interval constructor and trivial
  intervals.
- `PaperLib.Idiom.IsSimilar`, `PaperLib.Idiom.IsSimple`, `PaperLib.Idiom.simpleIntervals`,
  `PaperLib.Idiom.IsComplemented`, `PaperLib.Idiom.IsComplementedIn`,
  `PaperLib.Idiom.IsWeaklyAtomicInterval`, `PaperLib.Idiom.IsWeaklyAtomic`,
  `PaperLib.Idiom.IsInfPrimeElem`, `PaperLib.Idiom.IsIndepOver`,
  `PaperLib.Idiom.IsIndepFamilyOver`: interval and lattice predicates and relative supremum
  independence.
- `PaperLib.Idiom.IsEssentialInInterval`, `PaperLib.Idiom.IsRelPseudocomplement`,
  `PaperLib.Idiom.IsEssentiallyClosedIn`, `PaperLib.Idiom.IsMaxEssentialExtIn`,
  `PaperLib.Idiom.IsC1`, `PaperLib.Idiom.IsC1Lattice`: essential elements, relative
  pseudocomplements, maximal essential extensions, and condition `C₁`.
- `PaperLib.Idiom.essentialInf`, `PaperLib.Idiom.atomSup`, `PaperLib.Idiom.IsSemisimple`,
  `PaperLib.Idiom.IsSemisimpleFinite`, `PaperLib.Idiom.IsUniform`,
  `PaperLib.Idiom.HasFiniteUniformDim`: essential infimum, socle, semisimplicity, uniformity, and
  finite uniform dimension.

## Main results

- `PaperLib.Idiom.IsSimilar.orderIso`, `PaperLib.Idiom.IsSimilar.exists_le_isSimilar`,
  `PaperLib.Idiom.IsSimilar.exists_bot_subinterval_isSimilar_and_isEssentialIn_iff`: modular
  diamond-similarity isomorphism and subinterval transport.
- `PaperLib.Idiom.exists_le_isRelPseudocomplement`, `PaperLib.Idiom.exists_isMaxEssentialExtIn`,
  `PaperLib.Idiom.IsC1.isComplementedIn_of_isEssentiallyClosedIn`,
  `PaperLib.Idiom.submodule_isEssentialInInterval_bot_top_iff`,
  `PaperLib.Idiom.submodule_isEssentialInInterval_bot_iff_comap_subtype`,
  `PaperLib.Idiom.submodule_isC1Lattice_iff_isExtending`: Zorn existence of relative
  pseudocomplements and maximal essential extensions, condition `C₁`, and submodule bridges.
- `PaperLib.Idiom.essentialInf_eq_atomSup`,
  `PaperLib.Idiom.isEssentialInInterval_essentialInf_of_wellFoundedLT`,
  `PaperLib.Idiom.submodule_atomSup_bot_eq_socle`,
  `PaperLib.Idiom.IsComplemented.isSemisimple_of_isWeaklyAtomic`,
  `PaperLib.Idiom.submodule_top_isUniform_iff`,
  `PaperLib.Idiom.exists_essential_uniform_not_complemented_zmod_four`: socle–essential-infimum
  equality, semisimplicity, uniformity, and separation benchmark on `Submodule ℤ (ZMod 4)`.

## References

- G. Călugăreanu, *Lattice Concepts of Module Theory*, Mathematics and Its Applications, Vol. 518,
  Kluwer Academic Publishers, 2000, `doi:10.1007/978-94-015-9588-9`.
- S. H. Mohamed and B. J. Müller, *Continuous and Discrete Modules*, London Mathematical Society
  Lecture Note Series, Vol. 147, Cambridge University Press, 1990,
  `doi:10.1017/cbo9780511600692`.
- H. Simmons, *The Gabriel Dimension and Cantor–Bendixson Rank of a Ring*, Bull. London Math. Soc.
  **20** (1988), 16–22, `doi:10.1112/blms/20.1.16`.
-/

public section

namespace PaperLib.Idiom

open scoped PaperLib.Idiom PaperLib.Idiom.Ici

/-! ### Interval constructor, trivial intervals, and diamond similarity -/

/-- Construct a `NonemptyInterval α` from endpoints `a ≤ b`. -/
@[expose] def mkInterval {α : Type*} [LE α] (a b : α) (h : a ≤ b) : NonemptyInterval α :=
  ⟨(a, b), h⟩

/-- Unfolding equation for `PaperLib.Idiom.mkInterval`. -/
theorem mkInterval_def {α : Type*} [LE α] (a b : α) (h : a ≤ b) :
    mkInterval a b h = ⟨(a, b), h⟩ := rfl

@[simp, grind =]
lemma mkInterval_fst {α : Type*} [LE α] (a b : α) (h : a ≤ b) : (mkInterval a b h).fst = a := rfl

@[simp, grind =]
lemma mkInterval_snd {α : Type*} [LE α] (a b : α) (h : a ≤ b) : (mkInterval a b h).snd = b := rfl

@[simp, grind =]
lemma coe_mkInterval {α : Type*} [Preorder α] (a b : α) (h : a ≤ b) :
    ((mkInterval a b h : NonemptyInterval α) : Set α) = Set.Icc a b := rfl

@[simp, grind =]
lemma mem_mkInterval {α : Type*} [Preorder α] {a b x : α} (h : a ≤ b) :
    x ∈ mkInterval a b h ↔ a ≤ x ∧ x ≤ b := Iff.rfl

@[simp]
lemma mkInterval_eq_iff {α : Type*} [LE α] {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    mkInterval a₁ b₁ h₁ = mkInterval a₂ b₂ h₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  simp [mkInterval, NonemptyInterval.ext_iff]

@[simp]
lemma mkInterval_le_mkInterval_iff {α : Type*} [LE α] {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≤ b₁)
    (h₂ : a₂ ≤ b₂) : mkInterval a₁ b₁ h₁ ≤ mkInterval a₂ b₂ h₂ ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂ := Iff.rfl

@[simp]
lemma mkInterval_self {α : Type*} [Preorder α] (a : α) :
    mkInterval a a le_rfl = NonemptyInterval.pure a := rfl

/-- The set of trivial (singleton) intervals `{I : NonemptyInterval α | I.fst = I.snd}`. -/
@[expose] def trivialIntervals (α : Type*) [Preorder α] : Set (NonemptyInterval α) :=
  {I | I.fst = I.snd}

/-- Unfolding equation for `PaperLib.Idiom.trivialIntervals`. -/
theorem trivialIntervals_def (α : Type*) [Preorder α] :
    trivialIntervals α = {I | I.fst = I.snd} := rfl

@[simp, grind =]
lemma mem_trivialIntervals_iff {α : Type*} [Preorder α] {I : NonemptyInterval α} :
    I ∈ trivialIntervals α ↔ I.fst = I.snd := Iff.rfl

/-- Every singleton interval `NonemptyInterval.pure a` belongs to
`PaperLib.Idiom.trivialIntervals`. -/
lemma pure_mem_trivialIntervals {α : Type*} [Preorder α] (a : α) :
    NonemptyInterval.pure a ∈ trivialIntervals α := rfl

section TrivialAndSimilarity

private lemma ext_fst_snd {α : Type*} [LE α] {I J : NonemptyInterval α} (h₁ : I.fst = J.fst)
    (h₂ : I.snd = J.snd) : I = J := by ext : 1; exact Prod.ext h₁ h₂

@[simp]
lemma mkInterval_fst_snd {α : Type*} [LE α] (I : NonemptyInterval α) :
    mkInterval I.fst I.snd I.fst_le_snd = I := rfl

/-- An interval has equal endpoints if and only if it is `NonemptyInterval.pure a` for some `a`. -/
theorem fst_eq_snd_iff_exists_pure {α : Type*} [Preorder α] {I : NonemptyInterval α} :
    I.fst = I.snd ↔ ∃ a : α, I = NonemptyInterval.pure a :=
  ⟨fun h ↦ ⟨I.fst, ext_fst_snd rfl h.symm⟩, fun ⟨_, h⟩ ↦ h ▸ rfl⟩

/-- An interval equals `NonemptyInterval.pure a` iff both endpoints equal `a`. -/
theorem eq_pure_iff {α : Type*} [Preorder α] {I : NonemptyInterval α} {a : α} :
    I = NonemptyInterval.pure a ↔ I.fst = a ∧ I.snd = a :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ext_fst_snd h₁ h₂⟩

/-- Any subinterval of a trivial interval is trivial. -/
theorem fst_eq_snd_of_le {α : Type*} [PartialOrder α] {I J : NonemptyInterval α} (hIJ : I ≤ J)
    (hJ : J.fst = J.snd) : I.fst = I.snd :=
  le_antisymm I.fst_le_snd (hIJ.2.trans (hJ.symm.le.trans hIJ.1))

/-- Two nonempty intervals `J, I` in a lattice `α` are diamond-similar (`IsSimilar J I`) if there
exist `l, r : α` such that `{J, I} = {[l, l ⊔ r], [l ⊓ r, r]}`. -/
@[expose] def IsSimilar {α : Type*} [Lattice α] (J I : NonemptyInterval α) : Prop :=
  ∃ l r : α, (J = ⟨(l, l ⊔ r), le_sup_left⟩ ∧ I = ⟨(l ⊓ r, r), inf_le_right⟩) ∨
    (J = ⟨(l ⊓ r, r), inf_le_right⟩ ∧ I = ⟨(l, l ⊔ r), le_sup_left⟩)

/-- Unfolding equation for `PaperLib.Idiom.IsSimilar`. -/
theorem isSimilar_def {α : Type*} [Lattice α] (J I : NonemptyInterval α) :
    IsSimilar J I = ∃ l r : α, (J = ⟨(l, l ⊔ r), le_sup_left⟩ ∧ I = ⟨(l ⊓ r, r), inf_le_right⟩) ∨
      (J = ⟨(l ⊓ r, r), inf_le_right⟩ ∧ I = ⟨(l, l ⊔ r), le_sup_left⟩) := rfl

@[grind =]
lemma isSimilar_iff {α : Type*} [Lattice α] {J I : NonemptyInterval α} :
    IsSimilar J I ↔ ∃ l r : α, (J = ⟨(l, l ⊔ r), le_sup_left⟩ ∧ I = ⟨(l ⊓ r, r), inf_le_right⟩) ∨
      (J = ⟨(l ⊓ r, r), inf_le_right⟩ ∧ I = ⟨(l, l ⊔ r), le_sup_left⟩) := Iff.rfl

/-- Canonical diamond similarity `[l ⊓ r, r] ~ [l, l ⊔ r]`. -/
theorem isSimilar_inf_sup {α : Type*} [Lattice α] (l r : α) :
    IsSimilar ⟨(l ⊓ r, r), inf_le_right⟩ ⟨(l, l ⊔ r), le_sup_left⟩ := ⟨l, r, Or.inr ⟨rfl, rfl⟩⟩

/-- Canonical diamond similarity `[l, l ⊔ r] ~ [l ⊓ r, r]`. -/
theorem isSimilar_sup_inf {α : Type*} [Lattice α] (l r : α) :
    IsSimilar ⟨(l, l ⊔ r), le_sup_left⟩ ⟨(l ⊓ r, r), inf_le_right⟩ := ⟨l, r, Or.inl ⟨rfl, rfl⟩⟩

/-- Canonical diamond similarity for `PaperLib.Idiom.mkInterval` in `[l ⊓ r, r] ~ [l, l ⊔ r]`
orientation. -/
theorem isSimilar_mkInterval_inf_sup {α : Type*} [Lattice α] (l r : α) :
    IsSimilar (mkInterval (l ⊓ r) r inf_le_right) (mkInterval l (l ⊔ r) le_sup_left) :=
  isSimilar_inf_sup l r

/-- Canonical diamond similarity for `PaperLib.Idiom.mkInterval` in `[l, l ⊔ r] ~ [l ⊓ r, r]`
orientation. -/
theorem isSimilar_mkInterval_sup_inf {α : Type*} [Lattice α] (l r : α) :
    IsSimilar (mkInterval l (l ⊔ r) le_sup_left) (mkInterval (l ⊓ r) r inf_le_right) :=
  isSimilar_sup_inf l r

/-- Diamond similarity is reflexive (`l = I.fst`, `r = I.snd`). -/
@[refl]
theorem IsSimilar.refl {α : Type*} [Lattice α] (I : NonemptyInterval α) : IsSimilar I I :=
  ⟨I.fst, I.snd, Or.inl ⟨ext_fst_snd rfl (sup_eq_right.mpr I.fst_le_snd).symm,
    ext_fst_snd (inf_eq_left.mpr I.fst_le_snd).symm rfl⟩⟩

/-- Diamond similarity is symmetric. -/
@[symm]
theorem IsSimilar.symm {α : Type*} [Lattice α] {J I : NonemptyInterval α} (h : IsSimilar J I) :
    IsSimilar I J :=
  let ⟨l, r, hlr⟩ := h
  ⟨l, r, hlr.elim (fun ⟨h₁, h₂⟩ ↦ Or.inr ⟨h₂, h₁⟩) (fun ⟨h₁, h₂⟩ ↦ Or.inl ⟨h₂, h₁⟩)⟩

/-- Diamond similarity preserves and reflects endpoint equality (triviality) in any lattice. -/
theorem IsSimilar.fst_eq_snd_iff {α : Type*} [Lattice α] {J I : NonemptyInterval α}
    (h : IsSimilar J I) : J.fst = J.snd ↔ I.fst = I.snd := by
  obtain ⟨l, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    simp only [eq_comm (a := l), sup_eq_left, inf_eq_right]

/-- Diamond similarity preserves membership in `PaperLib.Idiom.trivialIntervals`. -/
theorem IsSimilar.mem_trivialIntervals_iff {α : Type*} [Lattice α] {J I : NonemptyInterval α}
    (h : IsSimilar J I) : J ∈ trivialIntervals α ↔ I ∈ trivialIntervals α :=
  h.fst_eq_snd_iff

end TrivialAndSimilarity

section ModularSimilarity

variable {α : Type*} [Lattice α] [IsModularLattice α]

/-- Any two diamond-similar intervals in a modular lattice are order-isomorphic as closed intervals.
-/
theorem IsSimilar.nonempty_orderIso {J I : NonemptyInterval α} (h : IsSimilar J I) :
    Nonempty (Set.Icc J.fst J.snd ≃o Set.Icc I.fst I.snd) := by
  obtain ⟨l, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨(infIccOrderIsoIccSup' l r).symm⟩
  · exact ⟨infIccOrderIsoIccSup' l r⟩

/-- Canonical order isomorphism `Set.Icc J.fst J.snd ≃o Set.Icc I.fst I.snd` extracted from
`h : IsSimilar J I` in a modular lattice. -/
@[expose] noncomputable def IsSimilar.orderIso {J I : NonemptyInterval α} (h : IsSimilar J I) :
    Set.Icc J.fst J.snd ≃o Set.Icc I.fst I.snd := h.nonempty_orderIso.some

/-- Coerced set order isomorphism `(J : Set α) ≃o (I : Set α)` extracted from `h : IsSimilar J I`
in a modular lattice. -/
@[expose] noncomputable def IsSimilar.coeOrderIso {J I : NonemptyInterval α} (h : IsSimilar J I) :
    (J : Set α) ≃o (I : Set α) := h.orderIso

/-- Subinterval similarity transport in a modular lattice: if `IsSimilar J I` and `K ≤ J`, there
exists a subinterval `K' ≤ I` such that `IsSimilar K K'`. -/
theorem IsSimilar.exists_le_isSimilar {J I K : NonemptyInterval α} (h : IsSimilar J I)
    (hKJ : K ≤ J) : ∃ K' ≤ I, IsSimilar K K' := by
  obtain ⟨l, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · obtain ⟨hlx, hyr⟩ : l ≤ K.fst ∧ K.snd ≤ l ⊔ r := hKJ
    refine ⟨mkInterval (K.fst ⊓ r) (K.snd ⊓ r) (inf_le_inf_right r K.fst_le_snd),
      ⟨inf_le_inf_right r hlx, inf_le_right⟩, K.fst, K.snd ⊓ r, Or.inl ⟨?_, ?_⟩⟩
    · refine ext_fst_snd rfl ?_; change K.snd = K.fst ⊔ K.snd ⊓ r
      rw [inf_comm K.snd r, ← sup_inf_assoc_of_le r K.fst_le_snd,
        inf_eq_right.mpr (hyr.trans (sup_le_sup_right hlx r))]
    · refine ext_fst_snd ?_ rfl; change K.fst ⊓ r = K.fst ⊓ (K.snd ⊓ r)
      rw [← inf_assoc, inf_eq_left.mpr K.fst_le_snd]
  · obtain ⟨hlx, hyr⟩ : l ⊓ r ≤ K.fst ∧ K.snd ≤ r := hKJ
    refine ⟨mkInterval (l ⊔ K.fst) (l ⊔ K.snd) (sup_le_sup_left K.fst_le_snd l),
      ⟨le_sup_left, sup_le le_sup_left (hyr.trans le_sup_right)⟩, l ⊔ K.fst, K.snd,
      Or.inr ⟨?_, ?_⟩⟩
    · refine ext_fst_snd ?_ rfl; change K.fst = (l ⊔ K.fst) ⊓ K.snd
      rw [sup_comm l K.fst, sup_inf_assoc_of_le l K.fst_le_snd,
        sup_eq_left.mpr ((inf_le_inf_left l hyr).trans hlx)]
    · refine ext_fst_snd rfl ?_; change l ⊔ K.snd = l ⊔ K.fst ⊔ K.snd
      rw [sup_assoc, sup_eq_right.mpr K.fst_le_snd]

end ModularSimilarity

/-! ### Interval and lattice properties -/

/-- A closed interval `I` is simple (`IsSimple I`) if `I.fst ⋖ I.snd`. -/
@[expose] def IsSimple {α : Type*} [PartialOrder α] (I : NonemptyInterval α) : Prop :=
  I.fst ⋖ I.snd

/-- Unfolding equation for `PaperLib.Idiom.IsSimple`. -/
theorem isSimple_def {α : Type*} [PartialOrder α] (I : NonemptyInterval α) :
    IsSimple I = (I.fst ⋖ I.snd) := rfl

@[simp, grind =]
lemma isSimple_iff {α : Type*} [PartialOrder α] {I : NonemptyInterval α} :
    IsSimple I ↔ I.fst ⋖ I.snd := Iff.rfl

/-- `IsSimple I` iff `I.fst < I.snd` and there is no `x` with `I.fst < x < I.snd`. -/
theorem isSimple_iff_lt_and_forall_not_lt {α : Type*} [PartialOrder α] {I : NonemptyInterval α} :
    IsSimple I ↔ I.fst < I.snd ∧ ∀ x, I.fst < x → x < I.snd → False := Iff.rfl

/-- `IsSimple I` iff `(I : Set α) = {I.fst, I.snd}` with distinct endpoints `I.fst ≠ I.snd`. -/
theorem isSimple_iff_coe_eq_pair {α : Type*} [PartialOrder α] {I : NonemptyInterval α} :
    IsSimple I ↔ (I : Set α) = {I.fst, I.snd} ∧ I.fst ≠ I.snd := by
  refine ⟨fun h ↦ ⟨h.wcovBy.Icc_eq, h.ne⟩, fun ⟨hset, hne⟩ ↦
    ⟨lt_of_le_of_ne I.fst_le_snd hne, fun x hx₁ hx₂ ↦ ?_⟩⟩
  have hmem : x ∈ (I : Set α) := ⟨hx₁.le, hx₂.le⟩
  rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact hmem.elim hx₁.ne' hx₂.ne

/-- In a modular lattice, diamond-similar intervals are simultaneously simple. -/
theorem IsSimilar.isSimple_iff {α : Type*} [Lattice α] [IsModularLattice α]
    {J I : NonemptyInterval α} (h : IsSimilar J I) : IsSimple J ↔ IsSimple I := by
  have : Fact (J.fst ≤ J.snd) := ⟨J.fst_le_snd⟩
  have : Fact (I.fst ≤ I.snd) := ⟨I.fst_le_snd⟩
  obtain ⟨e⟩ := h.nonempty_orderIso
  have hcov : ∀ (K : NonemptyInterval α) [Fact (K.fst ≤ K.snd)],
      IsSimple K ↔ (⊥ : Set.Icc K.fst K.snd) ⋖ (⊤ : Set.Icc K.fst K.snd) := fun K _ ↦
    ⟨fun hK ↦ ⟨Subtype.mk_lt_mk.mpr hK.lt, fun _ hz₁ hz₂ ↦ hK.2 hz₁ hz₂⟩,
      fun hK ↦ ⟨Subtype.mk_lt_mk.mp hK.lt, fun x hx₁ hx₂ ↦
        hK.2 (c := ⟨x, hx₁.le, hx₂.le⟩) hx₁ hx₂⟩⟩
  rw [hcov J, hcov I, ← apply_covBy_apply_iff e, e.map_bot, e.map_top]

/-- The set of simple intervals `{I : NonemptyInterval α | IsSimple I}`. -/
@[expose] def simpleIntervals (α : Type*) [PartialOrder α] : Set (NonemptyInterval α) :=
  {I | IsSimple I}

/-- Unfolding equation for `PaperLib.Idiom.simpleIntervals`. -/
theorem simpleIntervals_def (α : Type*) [PartialOrder α] :
    simpleIntervals α = {I | IsSimple I} := rfl

@[simp, grind =]
lemma mem_simpleIntervals_iff {α : Type*} [PartialOrder α] {I : NonemptyInterval α} :
    I ∈ simpleIntervals α ↔ IsSimple I := Iff.rfl

/-- An element `x` is complemented in `[a, b]` (`PaperLib.Idiom.IsComplementedIn a b x`) if
`a ≤ x ≤ b` and there exists `y` with `a ≤ y ≤ b`, `x ⊓ y = a`, and `x ⊔ y = b`. -/
@[expose] def IsComplementedIn {α : Type*} [Lattice α] (a b x : α) : Prop :=
  a ≤ x ∧ x ≤ b ∧ ∃ y, a ≤ y ∧ y ≤ b ∧ x ⊓ y = a ∧ x ⊔ y = b

/-- Unfolding equation for `PaperLib.Idiom.IsComplementedIn`. -/
theorem isComplementedIn_def {α : Type*} [Lattice α] (a b x : α) :
    IsComplementedIn a b x = (a ≤ x ∧ x ≤ b ∧ ∃ y, a ≤ y ∧ y ≤ b ∧ x ⊓ y = a ∧ x ⊔ y = b) := rfl

@[grind =]
lemma isComplementedIn_iff {α : Type*} [Lattice α] {a b x : α} :
    IsComplementedIn a b x ↔ a ≤ x ∧ x ≤ b ∧ ∃ y, a ≤ y ∧ y ≤ b ∧ x ⊓ y = a ∧ x ⊔ y = b :=
  Iff.rfl

@[simp]
lemma isComplementedIn_self_left {α : Type*} [Lattice α] {a b : α} (hab : a ≤ b) :
    IsComplementedIn a b a :=
  ⟨le_rfl, hab, b, hab, le_rfl, inf_eq_left.mpr hab, sup_eq_right.mpr hab⟩

@[simp]
lemma isComplementedIn_self_right {α : Type*} [Lattice α] {a b : α} (hab : a ≤ b) :
    IsComplementedIn a b b :=
  ⟨hab, le_rfl, a, le_rfl, hab, inf_eq_right.mpr hab, sup_eq_left.mpr hab⟩

lemma isComplementedIn_bot_top_iff {α : Type*} [Lattice α] [BoundedOrder α] {x : α} :
    IsComplementedIn (⊥ : α) ⊤ x ↔ ∃ y : α, IsCompl x y := by
  simp [IsComplementedIn, isCompl_iff, disjoint_iff, codisjoint_iff]

/-- Restriction of a relative complement to a subinterval in a modular lattice: if
`IsComplementedIn a b x` and `a ≤ a' ≤ x ≤ b' ≤ b`, then `IsComplementedIn a' b' x`. -/
theorem IsComplementedIn.restrict_of_isModularLattice {α : Type*} [Lattice α] [IsModularLattice α]
    {a b a' b' x : α} (h : IsComplementedIn a b x) (haa' : a ≤ a') (ha'x : a' ≤ x)
    (hxb' : x ≤ b') (hb'b : b' ≤ b) : IsComplementedIn a' b' x := by
  obtain ⟨_, _, y, _, _, hinf, hsup⟩ := h
  refine ⟨ha'x, hxb', (y ⊔ a') ⊓ b', le_inf le_sup_right (ha'x.trans hxb'), inf_le_right, ?_, ?_⟩
  · have hxb'_eq : x ⊓ ((y ⊔ a') ⊓ b') = x ⊓ b' ⊓ (y ⊔ a') := by ac_rfl
    rw [hxb'_eq, inf_eq_left.mpr hxb', ← inf_sup_assoc_of_le y ha'x, hinf, sup_eq_right.mpr haa']
  · rw [← sup_inf_assoc_of_le (y ⊔ a') hxb']
    have hsup_eq : x ⊔ (y ⊔ a') = x ⊔ a' ⊔ y := by ac_rfl
    rw [hsup_eq, sup_eq_left.mpr ha'x, hsup, inf_eq_right.mpr hb'b]

/-- A closed interval `I` in a lattice is complemented (`IsComplemented I`) if every `x ∈ I` admits
a complement `y ∈ I` with `x ⊓ y = I.fst` and `x ⊔ y = I.snd`. -/
@[expose] def IsComplemented {α : Type*} [Lattice α] (I : NonemptyInterval α) : Prop :=
  ∀ x ∈ I, ∃ y ∈ I, x ⊓ y = I.fst ∧ x ⊔ y = I.snd

/-- Unfolding equation for `PaperLib.Idiom.IsComplemented`. -/
theorem isComplemented_def {α : Type*} [Lattice α] (I : NonemptyInterval α) :
    IsComplemented I = ∀ x ∈ I, ∃ y ∈ I, x ⊓ y = I.fst ∧ x ⊔ y = I.snd := rfl

@[grind =]
lemma isComplemented_iff {α : Type*} [Lattice α] {I : NonemptyInterval α} :
    IsComplemented I ↔ ∀ x ∈ I, ∃ y ∈ I, x ⊓ y = I.fst ∧ x ⊔ y = I.snd := Iff.rfl

/-- `IsComplemented I` iff every `x ∈ I` satisfies `PaperLib.Idiom.IsComplementedIn I.fst I.snd x`.
-/
theorem isComplemented_iff_forall_isComplementedIn {α : Type*} [Lattice α]
    {I : NonemptyInterval α} :
    IsComplemented I ↔ ∀ x ∈ I, IsComplementedIn I.fst I.snd x :=
  ⟨fun h x hx ↦ let ⟨y, hy, h₁, h₂⟩ := h x hx; ⟨hx.1, hx.2, y, hy.1, hy.2, h₁, h₂⟩,
    fun h x hx ↦ let ⟨_, _, y, hy₁, hy₂, h₁, h₂⟩ := h x hx; ⟨y, ⟨hy₁, hy₂⟩, h₁, h₂⟩⟩

/-- `IsComplemented I` is equivalent to `ComplementedLattice (Set.Icc I.fst I.snd)` under
`[Fact (I.fst ≤ I.snd)]`. -/
theorem isComplemented_iff_complementedLattice {α : Type*} [Lattice α] (I : NonemptyInterval α)
    [Fact (I.fst ≤ I.snd)] :
    IsComplemented I ↔ ComplementedLattice (Set.Icc I.fst I.snd) := by
  rw [complementedLattice_iff]
  simp_rw [Set.Icc.isCompl_iff, Subtype.forall, Subtype.exists, exists_prop]; rfl

/-- In a modular lattice, any subinterval of a complemented interval is complemented. -/
theorem IsComplemented.of_le {α : Type*} [Lattice α] [IsModularLattice α]
    {I J : NonemptyInterval α} (hJ : IsComplemented J) (hIJ : I ≤ J) : IsComplemented I := by
  rw [isComplemented_iff_forall_isComplementedIn] at hJ ⊢
  exact fun x hx ↦ (hJ x ⟨hIJ.1.trans hx.1, hx.2.trans hIJ.2⟩).restrict_of_isModularLattice
    hIJ.1 hx.1 hx.2 hIJ.2

/-- In a modular lattice, diamond-similar intervals are simultaneously complemented. -/
theorem IsSimilar.isComplemented_iff {α : Type*} [Lattice α] [IsModularLattice α]
    {J I : NonemptyInterval α} (h : IsSimilar J I) : IsComplemented J ↔ IsComplemented I := by
  have : Fact (J.fst ≤ J.snd) := ⟨J.fst_le_snd⟩
  have : Fact (I.fst ≤ I.snd) := ⟨I.fst_le_snd⟩
  obtain ⟨e⟩ := h.nonempty_orderIso
  rw [isComplemented_iff_complementedLattice J, isComplemented_iff_complementedLattice I]
  exact ⟨fun _ ↦ e.complementedLattice, fun _ ↦ e.symm.complementedLattice⟩

/-- A closed interval `I` in a partial order is weakly atomic (`IsWeaklyAtomicInterval I`) if every
nontrivial subinterval `[c, d] ⊆ I` (`I.fst ≤ c < d ≤ I.snd`) contains a covering pair
`c ≤ x ⋖ y ≤ d`. -/
@[expose] def IsWeaklyAtomicInterval {α : Type*} [PartialOrder α] (I : NonemptyInterval α) : Prop :=
  ∀ c d, I.fst ≤ c → c < d → d ≤ I.snd → ∃ x y, c ≤ x ∧ x ⋖ y ∧ y ≤ d

/-- Unfolding equation for `PaperLib.Idiom.IsWeaklyAtomicInterval`. -/
theorem isWeaklyAtomicInterval_def {α : Type*} [PartialOrder α] (I : NonemptyInterval α) :
    IsWeaklyAtomicInterval I =
      ∀ c d, I.fst ≤ c → c < d → d ≤ I.snd → ∃ x y, c ≤ x ∧ x ⋖ y ∧ y ≤ d := rfl

@[grind =]
lemma isWeaklyAtomicInterval_iff {α : Type*} [PartialOrder α] {I : NonemptyInterval α} :
    IsWeaklyAtomicInterval I ↔
      ∀ c d, I.fst ≤ c → c < d → d ≤ I.snd → ∃ x y, c ≤ x ∧ x ⋖ y ∧ y ≤ d :=
  Iff.rfl

/-- Any subinterval of a weakly atomic interval is weakly atomic. -/
theorem IsWeaklyAtomicInterval.of_le {α : Type*} [PartialOrder α] {I J : NonemptyInterval α}
    (hJ : IsWeaklyAtomicInterval J) (hIJ : I ≤ J) : IsWeaklyAtomicInterval I :=
  fun c d h₁ hlt h₂ ↦ hJ c d (hIJ.1.trans h₁) hlt (h₂.trans hIJ.2)

/-- A partial order `α` is weakly atomic (`PaperLib.Idiom.IsWeaklyAtomic α`) if every strict
inequality `c < d` contains a covering step `c ≤ x ⋖ y ≤ d`. -/
class IsWeaklyAtomic (α : Type*) [PartialOrder α] : Prop where
  /-- Every strict interval `c < d` contains a covering pair `c ≤ x ⋖ y ≤ d`. -/
  exists_covBy_of_lt : ∀ {c d : α}, c < d → ∃ x y, c ≤ x ∧ x ⋖ y ∧ y ≤ d

/-- Unfolding characterization of `PaperLib.Idiom.IsWeaklyAtomic α`. -/
theorem isWeaklyAtomic_iff {α : Type*} [PartialOrder α] :
    IsWeaklyAtomic α ↔ ∀ ⦃c d : α⦄, c < d → ∃ x y, c ≤ x ∧ x ⋖ y ∧ y ≤ d :=
  ⟨fun h _ _ hcd ↦ h.exists_covBy_of_lt hcd, fun h ↦ ⟨fun hcd ↦ h hcd⟩⟩

/-- `PaperLib.Idiom.IsWeaklyAtomic α` holds iff every `I : NonemptyInterval α` is weakly atomic. -/
theorem isWeaklyAtomic_iff_forall_interval {α : Type*} [PartialOrder α] :
    IsWeaklyAtomic α ↔ ∀ I : NonemptyInterval α, IsWeaklyAtomicInterval I :=
  isWeaklyAtomic_iff.trans ⟨fun h _ _ _ _ hcd _ ↦ h hcd,
    fun h c d hcd ↦ h (mkInterval c d hcd.le) c d le_rfl hcd le_rfl⟩

/-- Every interval in a weakly atomic partial order is weakly atomic. -/
theorem isWeaklyAtomic_interval {α : Type*} [PartialOrder α] [IsWeaklyAtomic α]
    (I : NonemptyInterval α) : IsWeaklyAtomicInterval I :=
  isWeaklyAtomic_iff_forall_interval.mp ‹_› I

/-- Every strongly atomic partial order (`IsStronglyAtomic`) is weakly atomic. -/
instance (priority := 100) instIsWeaklyAtomicOfIsStronglyAtomic (α : Type*) [PartialOrder α]
    [IsStronglyAtomic α] : IsWeaklyAtomic α where
  exists_covBy_of_lt {c _} hcd :=
    let ⟨y, hcy, hyd⟩ := exists_covBy_le_of_lt hcd; ⟨c, y, le_rfl, hcy, hyd⟩

/-- Every strongly coatomic partial order (`IsStronglyCoatomic`) is weakly atomic. -/
instance (priority := 100) instIsWeaklyAtomicOfIsStronglyCoatomic (α : Type*) [PartialOrder α]
    [IsStronglyCoatomic α] : IsWeaklyAtomic α where
  exists_covBy_of_lt {_ d} hcd :=
    let ⟨x, hcx, hxd⟩ := exists_le_covBy_of_lt hcd; ⟨x, d, hcx, hxd, le_rfl⟩

/-- Every Artinian partial order (`WellFoundedLT`) is weakly atomic. -/
theorem isWeaklyAtomic_of_wellFoundedLT (α : Type*) [PartialOrder α] [WellFoundedLT α] :
    IsWeaklyAtomic α := inferInstance

/-- Every Noetherian partial order (`WellFoundedGT`) is weakly atomic. -/
theorem isWeaklyAtomic_of_wellFoundedGT (α : Type*) [PartialOrder α] [WellFoundedGT α] :
    IsWeaklyAtomic α := inferInstance

/-- Meet-primality predicate (`PaperLib.Idiom.IsInfPrimeElem a`): whenever `x ⊓ y ≤ a`, either
`x ≤ a` or `y ≤ a` (including maximal/top elements, unlike `InfPrime` which excludes `IsMax a`). -/
@[expose] def IsInfPrimeElem {α : Type*} [SemilatticeInf α] (a : α) : Prop :=
  ∀ ⦃x y : α⦄, x ⊓ y ≤ a → x ≤ a ∨ y ≤ a

/-- Unfolding equation for `PaperLib.Idiom.IsInfPrimeElem`. -/
theorem isInfPrimeElem_def {α : Type*} [SemilatticeInf α] (a : α) :
    IsInfPrimeElem a = ∀ ⦃x y : α⦄, x ⊓ y ≤ a → x ≤ a ∨ y ≤ a := rfl

@[grind =]
lemma isInfPrimeElem_iff {α : Type*} [SemilatticeInf α] {a : α} :
    IsInfPrimeElem a ↔ ∀ ⦃x y : α⦄, x ⊓ y ≤ a → x ≤ a ∨ y ≤ a := Iff.rfl

/-- The top element `⊤` satisfies `PaperLib.Idiom.IsInfPrimeElem`. -/
lemma isInfPrimeElem_top {α : Type*} [SemilatticeInf α] [OrderTop α] :
    IsInfPrimeElem (⊤ : α) := fun _ _ _ ↦ Or.inl le_top

/-- Mathlib's `InfPrime a` is equivalent to `¬ IsMax a ∧ PaperLib.Idiom.IsInfPrimeElem a`. -/
theorem infPrime_iff_not_isMax_and_isInfPrimeElem {α : Type*} [SemilatticeInf α] {a : α} :
    InfPrime a ↔ ¬ IsMax a ∧ IsInfPrimeElem a := Iff.rfl

/-- Relative supremum independence of a subset `X : Set α` over a base element `a : α`: every
`x ∈ X` satisfies `a ≤ x` and `x ⊓ (a ⊔ sSup (X \ {x})) = a`. -/
@[expose] def IsIndepOver {α : Type*} [CompleteLattice α] (a : α) (X : Set α) : Prop :=
  (∀ x ∈ X, a ≤ x) ∧ ∀ x ∈ X, x ⊓ (a ⊔ sSup (X \ {x})) = a

/-- Unfolding equation for `PaperLib.Idiom.IsIndepOver`. -/
theorem isIndepOver_def {α : Type*} [CompleteLattice α] (a : α) (X : Set α) :
    IsIndepOver a X = ((∀ x ∈ X, a ≤ x) ∧ ∀ x ∈ X, x ⊓ (a ⊔ sSup (X \ {x})) = a) := rfl

@[grind =]
lemma isIndepOver_iff {α : Type*} [CompleteLattice α] {a : α} {X : Set α} :
    IsIndepOver a X ↔ (∀ x ∈ X, a ≤ x) ∧ ∀ x ∈ X, x ⊓ (a ⊔ sSup (X \ {x})) = a := Iff.rfl

@[simp]
lemma isIndepOver_bot_iff {α : Type*} [CompleteLattice α] {X : Set α} :
    IsIndepOver (⊥ : α) X ↔ sSupIndep X := by simp [IsIndepOver, sSupIndep, disjoint_iff]

@[simp]
lemma isIndepOver_empty {α : Type*} [CompleteLattice α] (a : α) :
    IsIndepOver a (∅ : Set α) := by simp [IsIndepOver]

/-- Subset monotonicity of `PaperLib.Idiom.IsIndepOver`. -/
theorem IsIndepOver.mono {α : Type*} [CompleteLattice α] {a : α} {X Y : Set α}
    (hY : IsIndepOver a Y) (hXY : X ⊆ Y) : IsIndepOver a X :=
  ⟨fun x hx ↦ hY.1 x (hXY hx), fun x hx ↦ le_antisymm
    ((inf_le_inf_left x (sup_le_sup_left (sSup_le_sSup (Set.sdiff_subset_sdiff_left hXY)) a)).trans
      (hY.2 x (hXY hx)).le) (le_inf (hY.1 x (hXY hx)) le_sup_left)⟩

/-- `PaperLib.Idiom.IsIndepOver a X` holds iff `X ⊆ Set.Ici a` and `{y : Set.Ici a | (y : α) ∈ X}`
is `sSupIndep` in the complete lattice `Set.Ici a`. -/
theorem isIndepOver_iff_sSupIndep_Ici {α : Type*} [CompleteLattice α] {a : α} {X : Set α} :
    IsIndepOver a X ↔ X ⊆ Set.Ici a ∧ sSupIndep {y : Set.Ici a | (y : α) ∈ X} := by
  have himg : X ⊆ Set.Ici a → ∀ (y : Set.Ici a),
      ((↑) '' ({z : Set.Ici a | (z : α) ∈ X} \ {y}) : Set α) = X \ {(y : α)} := fun hle y ↦ by
    ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨w, ⟨hwX, hwy⟩, hwz⟩ ↦ ⟨hwz ▸ hwX, fun h ↦ hwy (Subtype.ext (hwz.trans h))⟩,
      fun ⟨hzX, hzy⟩ ↦ ⟨⟨z, hle hzX⟩, ⟨hzX, fun h ↦ hzy (congrArg Subtype.val h)⟩, rfl⟩⟩
  refine ⟨fun ⟨hle, hind⟩ ↦ ⟨hle, fun y hy ↦ ?_⟩, fun ⟨hle, hind⟩ ↦ ⟨hle, fun x hx ↦ ?_⟩⟩
  · rw [Set.Ici.disjoint_iff, Ici.coe_sSup, himg hle y]; exact hind y hy
  · have hdisj := hind (show (⟨x, hle hx⟩ : Set.Ici a) ∈ {y : Set.Ici a | (y : α) ∈ X} from hx)
    rwa [Set.Ici.disjoint_iff, Ici.coe_sSup, himg hle ⟨x, hle hx⟩] at hdisj

/-- Relative supremum independence of an indexed family `u : ι → α` over `a : α`: every `i`
satisfies `a ≤ u i` and `u i ⊓ (a ⊔ ⨆ j ≠ i, u j) = a`. -/
@[expose] def IsIndepFamilyOver {ι : Sort*} {α : Type*} [CompleteLattice α] (a : α) (u : ι → α) :
    Prop :=
  (∀ i, a ≤ u i) ∧ ∀ i, u i ⊓ (a ⊔ ⨆ (j) (_ : j ≠ i), u j) = a

/-- Unfolding equation for `PaperLib.Idiom.IsIndepFamilyOver`. -/
theorem isIndepFamilyOver_def {ι : Sort*} {α : Type*} [CompleteLattice α] (a : α) (u : ι → α) :
    IsIndepFamilyOver a u = ((∀ i, a ≤ u i) ∧ ∀ i, u i ⊓ (a ⊔ ⨆ (j) (_ : j ≠ i), u j) = a) := rfl

@[grind =]
lemma isIndepFamilyOver_iff {ι : Sort*} {α : Type*} [CompleteLattice α] {a : α} {u : ι → α} :
    IsIndepFamilyOver a u ↔ (∀ i, a ≤ u i) ∧ ∀ i, u i ⊓ (a ⊔ ⨆ (j) (_ : j ≠ i), u j) = a :=
  Iff.rfl

@[simp]
lemma isIndepFamilyOver_bot_iff {ι : Sort*} {α : Type*} [CompleteLattice α] {u : ι → α} :
    IsIndepFamilyOver (⊥ : α) u ↔ iSupIndep u := by
  simp [IsIndepFamilyOver, iSupIndep, disjoint_iff]

/-- Equivalence between `PaperLib.Idiom.IsIndepOver a X` and
`PaperLib.Idiom.IsIndepFamilyOver a ((↑) : X → α)`. -/
theorem isIndepOver_iff_isIndepFamilyOver {α : Type*} [CompleteLattice α] {a : α} {X : Set α} :
    IsIndepOver a X ↔ IsIndepFamilyOver a ((↑) : X → α) := by
  rw [isIndepOver_iff, isIndepFamilyOver_iff, Subtype.forall, Subtype.forall]
  refine and_congr_right' (forall₂_congr fun x hx ↦ ?_)
  have hsSup : sSup (X \ {x}) = ⨆ (j : X) (_ : j ≠ ⟨x, hx⟩), (j : α) := by
    rw [sSup_eq_iSup]; exact le_antisymm
      (iSup₂_le fun y hy ↦ le_iSup₂_of_le ⟨y, hy.1⟩ (fun h ↦ hy.2 (congrArg Subtype.val h)) le_rfl)
      (iSup₂_le fun j hj ↦ le_iSup₂_of_le j.1 ⟨j.2, fun h ↦ hj (Subtype.ext h)⟩ le_rfl)
  rw [hsSup]

/-! ### Essential elements, relative pseudocomplements, maximal essential extensions, and `(C₁)` -/

/-- An element `x` is essential in `[a, b]` (`PaperLib.Idiom.IsEssentialInInterval a b x`) if
`a ≤ x ≤ b` and every `y` with `a ≤ y ≤ b` and `x ⊓ y = a` satisfies `y = a`. -/
@[expose] def IsEssentialInInterval {α : Type*} [SemilatticeInf α] (a b x : α) : Prop :=
  a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → x ⊓ y = a → y = a

/-- Unfolding equation for `PaperLib.Idiom.IsEssentialInInterval`. -/
theorem isEssentialInInterval_def {α : Type*} [SemilatticeInf α] (a b x : α) :
    IsEssentialInInterval a b x = (a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → x ⊓ y = a → y = a) := rfl

@[grind =]
lemma isEssentialInInterval_iff {α : Type*} [SemilatticeInf α] {a b x : α} :
    IsEssentialInInterval a b x ↔ a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → x ⊓ y = a → y = a := Iff.rfl

@[simp]
lemma isEssentialInInterval_self_right {α : Type*} [SemilatticeInf α] {a b : α} (hab : a ≤ b) :
    IsEssentialInInterval a b b :=
  ⟨hab, le_rfl, fun _ _ hyb hby ↦ (inf_eq_right.mpr hyb).symm.trans hby⟩

/-- Every element `a` is essential in the singleton interval `[a, a]`. -/
lemma isEssentialInInterval_self {α : Type*} [SemilatticeInf α] (a : α) :
    IsEssentialInInterval a a a :=
  isEssentialInInterval_self_right le_rfl

@[simp]
lemma isEssentialInInterval_self_left_iff {α : Type*} [SemilatticeInf α] {a b : α} (hab : a ≤ b) :
    IsEssentialInInterval a b a ↔ a = b :=
  ⟨fun h ↦ (h.2.2 b hab le_rfl (inf_eq_left.mpr hab)).symm,
    fun h ↦ h ▸ isEssentialInInterval_self a⟩

/-- Upward monotonicity of `PaperLib.Idiom.IsEssentialInInterval` in `x`. -/
theorem IsEssentialInInterval.mono {α : Type*} [SemilatticeInf α] {a b x x' : α}
    (h : IsEssentialInInterval a b x) (hxx' : x ≤ x') (hx'b : x' ≤ b) :
    IsEssentialInInterval a b x' :=
  ⟨h.1.trans hxx', hx'b, fun y hay hyb hinf ↦ h.2.2 y hay hyb
    (le_antisymm ((inf_le_inf_right y hxx').trans hinf.le) (le_inf h.1 hay))⟩

/-- Shrinking the upper endpoint preserves `PaperLib.Idiom.IsEssentialInInterval`. -/
theorem IsEssentialInInterval.of_le {α : Type*} [SemilatticeInf α] {a b b' x : α}
    (h : IsEssentialInInterval a b x) (hxb' : x ≤ b') (hb'b : b' ≤ b) :
    IsEssentialInInterval a b' x :=
  ⟨h.1, hxb', fun y hay hyb' hinf ↦ h.2.2 y hay (hyb'.trans hb'b) hinf⟩

/-- Binary infima of essential elements in `[a, b]` remain essential in `[a, b]`. -/
theorem IsEssentialInInterval.inf {α : Type*} [SemilatticeInf α] {a b x₁ x₂ : α}
    (h₁ : IsEssentialInInterval a b x₁) (h₂ : IsEssentialInInterval a b x₂) :
    IsEssentialInInterval a b (x₁ ⊓ x₂) :=
  ⟨le_inf h₁.1 h₂.1, inf_le_left.trans h₁.2.1, fun y hay hyb hinf ↦
    h₂.2.2 y hay hyb (h₁.2.2 (x₂ ⊓ y) (le_inf h₂.1 hay) (inf_le_right.trans hyb)
      (by rwa [← inf_assoc]))⟩

/-- Meet with an intermediate element `c ∈ [a, b]` restricts essentiality to `[a, c]`. -/
theorem IsEssentialInInterval.inf_right {α : Type*} [SemilatticeInf α] {a b c x : α}
    (h : IsEssentialInInterval a b x) (hac : a ≤ c) (hcb : c ≤ b) :
    IsEssentialInInterval a c (x ⊓ c) :=
  ⟨le_inf h.1 hac, inf_le_right, fun y hay hyc hinf ↦ h.2.2 y hay (hyc.trans hcb) <| by
    rw [← inf_eq_right.mpr hyc, ← inf_assoc, hinf]⟩

/-- Transitivity of essentiality: if `x` is essential in `[a, y]` and `y` is essential in `[a, b]`,
then `x` is essential in `[a, b]`. -/
theorem IsEssentialInInterval.trans {α : Type*} [SemilatticeInf α] {a b x y : α}
    (hxy : IsEssentialInInterval a y x) (hyb : IsEssentialInInterval a b y) :
    IsEssentialInInterval a b x :=
  ⟨hxy.1, hxy.2.1.trans hyb.2.1, fun z haz hzb hinf ↦ hyb.2.2 z haz hzb <|
    hxy.2.2 (y ⊓ z) (le_inf hyb.1 haz) inf_le_left <| by
      rw [← inf_assoc, inf_eq_left.mpr hxy.2.1, hinf]⟩

/-- Two-step characterization of essentiality for `a ≤ x ≤ y ≤ b`. -/
theorem isEssentialInInterval_iff_trans {α : Type*} [SemilatticeInf α] {a b x y : α}
    (hxy : x ≤ y) (hyb : y ≤ b) :
    IsEssentialInInterval a b x ↔ IsEssentialInInterval a y x ∧ IsEssentialInInterval a b y :=
  ⟨fun h ↦ ⟨h.of_le hxy hyb, h.mono hxy hyb⟩, fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩

/-- Transport `PaperLib.Idiom.IsEssentialInInterval` across an order isomorphism of closed
intervals. -/
theorem IsEssentialInInterval.iff_of_orderIso {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]
    {a b x : α} {c d : β} (hab : a ≤ b) (hcd : c ≤ d) (hx₁ : a ≤ x) (hx₂ : x ≤ b)
    (e : Set.Icc a b ≃o Set.Icc c d) :
    IsEssentialInInterval a b x ↔ IsEssentialInInterval c d (e ⟨x, hx₁, hx₂⟩ : β) := by
  have : Fact (a ≤ b) := ⟨hab⟩; have : Fact (c ≤ d) := ⟨hcd⟩
  refine ⟨fun h ↦ ⟨(e ⟨x, hx₁, hx₂⟩).2.1, (e ⟨x, hx₁, hx₂⟩).2.2, fun y hcy hyd hinf ↦ ?_⟩,
    fun h ↦ ⟨hx₁, hx₂, fun y hay hyb hinf ↦ ?_⟩⟩
  · let y' : Set.Icc c d := ⟨y, hcy, hyd⟩
    have hbot : (⟨x, hx₁, hx₂⟩ : Set.Icc a b) ⊓ e.symm y' = ⊥ :=
      e.injective (by rw [map_inf, e.apply_symm_apply, e.map_bot]; exact Subtype.ext hinf)
    have hsymm := h.2.2 (e.symm y') (e.symm y').2.1 (e.symm y').2.2 (congrArg Subtype.val hbot)
    exact congrArg Subtype.val
      (by rw [← e.apply_symm_apply y', show e.symm y' = ⊥ from Subtype.ext hsymm, e.map_bot] :
        y' = ⊥)
  · let y' : Set.Icc a b := ⟨y, hay, hyb⟩
    have hbot : e ⟨x, hx₁, hx₂⟩ ⊓ e y' = ⊥ := by
      rw [← map_inf, show (⟨x, hx₁, hx₂⟩ : Set.Icc a b) ⊓ y' = ⊥ from Subtype.ext hinf, e.map_bot]
    have hey := h.2.2 (e y') (e y').2.1 (e y').2.2 (congrArg Subtype.val hbot)
    exact congrArg Subtype.val (e.injective ((Subtype.ext hey).trans e.map_bot.symm) : y' = ⊥)

/-- Any element both essential and complemented in `[a, b]` equals `b`. -/
theorem IsEssentialInInterval.eq_of_isComplementedIn {α : Type*} [Lattice α] {a b x : α}
    (hess : IsEssentialInInterval a b x) (hcomp : IsComplementedIn a b x) : x = b := by
  obtain ⟨_, _, y, hay, hyb, hinf, hsup⟩ := hcomp
  rw [← hsup, hess.2.2 y hay hyb hinf, sup_eq_left.mpr hess.1]

/-- Diamond transfer of essentiality in a modular lattice: for `l ⊓ r ≤ x ≤ r`, `x` is essential in
`[l ⊓ r, r]` iff `l ⊔ x` is essential in `[l, l ⊔ r]`. -/
theorem isEssentialInInterval_inf_iff_sup {α : Type*} [Lattice α] [IsModularLattice α] {l r x : α}
    (hx₁ : l ⊓ r ≤ x) (hx₂ : x ≤ r) :
    IsEssentialInInterval (l ⊓ r) r x ↔ IsEssentialInInterval l (l ⊔ r) (l ⊔ x) := by
  have heq : ((infIccOrderIsoIccSup' l r ⟨x, hx₁, hx₂⟩) : α) = l ⊔ x := by
    simp [infIccOrderIsoIccSup', sup_comm]
  rw [IsEssentialInInterval.iff_of_orderIso inf_le_right le_sup_left hx₁ hx₂
    (infIccOrderIsoIccSup' l r), heq]

/-- Dual-direction diamond transfer of essentiality in a modular lattice: for `l ≤ z ≤ l ⊔ r`, `z`
is essential in `[l, l ⊔ r]` iff `z ⊓ r` is essential in `[l ⊓ r, r]`. -/
theorem isEssentialInInterval_sup_iff_inf {α : Type*} [Lattice α] [IsModularLattice α] {l r z : α}
    (hz₁ : l ≤ z) (hz₂ : z ≤ l ⊔ r) :
    IsEssentialInInterval l (l ⊔ r) z ↔ IsEssentialInInterval (l ⊓ r) r (z ⊓ r) := by
  rw [isEssentialInInterval_inf_iff_sup (inf_le_inf_right r hz₁) inf_le_right,
    inf_comm z r, ← sup_inf_assoc_of_le r hz₁, inf_eq_right.mpr hz₂]

/-- Modular pushout of essentiality along a disjoint element: if `x` is essential in `[a, b]`,
`a ≤ d`, `b ⊓ d = a`, and `b ⊔ d` is essential in `[a, c]`, then `x ⊔ d` is essential in `[a, c]`.
-/
theorem IsEssentialInInterval.sup_of_inf_eq_of_sup_isEssentialIn {α : Type*} [Lattice α]
    [IsModularLattice α] {a b c d x : α} (hx : IsEssentialInInterval a b x) (had : a ≤ d)
    (hbd : b ⊓ d = a) (hsup_ess : IsEssentialInInterval a c (b ⊔ d)) :
    IsEssentialInInterval a c (x ⊔ d) := by
  refine IsEssentialInInterval.trans ⟨hx.1.trans le_sup_left, sup_le_sup_right hx.2.1 d,
    fun z _ hzbd hinf ↦ ?_⟩ hsup_ess
  have hmod₁ : (x ⊔ d) ⊓ (d ⊔ z) = d := by
    rw [inf_comm, sup_inf_assoc_of_le z le_sup_right, inf_comm z (x ⊔ d), hinf,
      sup_eq_left.mpr had]
  have hx_dz : x ⊓ ((d ⊔ z) ⊓ b) = a := by
    refine le_antisymm ?_ (le_inf hx.1 (le_inf (had.trans le_sup_left) (hx.1.trans hx.2.1)))
    have hassoc : x ⊓ ((d ⊔ z) ⊓ b) = x ⊓ b ⊓ (d ⊔ z) := by ac_rfl
    rw [hassoc, inf_eq_left.mpr hx.2.1,
      congrArg (· ⊓ (d ⊔ z)) (inf_eq_left.mpr (le_sup_left : x ≤ x ⊔ d)).symm, inf_assoc, hmod₁]
    exact (inf_le_inf_right d hx.2.1).trans hbd.le
  have hdz_b :=
    hx.2.2 ((d ⊔ z) ⊓ b) (le_inf (had.trans le_sup_left) (hx.1.trans hx.2.1)) inf_le_right hx_dz
  have hdz_eq_d : d ⊔ z = d := by
    have h1 := sup_inf_assoc_of_le (x := d) b (z := d ⊔ z) le_sup_left
    have h2 : (d ⊔ b) ⊓ (d ⊔ z) = d ⊔ z :=
      inf_eq_right.mpr (sup_le le_sup_left (hzbd.trans (by rw [sup_comm])))
    rwa [h2, inf_comm b (d ⊔ z), hdz_b, sup_eq_left.mpr had] at h1
  exact (inf_eq_right.mpr ((le_sup_right.trans hdz_eq_d.le).trans le_sup_right)).symm.trans hinf

/-- Essentiality in an upper-continuous complete lattice is preserved by nonempty directed joins. -/
theorem isEssentialInInterval_sSup_of_directedOn {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α] {a x : α} {s : Set α} (hne : s.Nonempty)
    (hs : DirectedOn (· ≤ ·) s) (hess : ∀ y ∈ s, IsEssentialInInterval a y x) :
    IsEssentialInInterval a (sSup s) x := by
  obtain ⟨y₀, hy₀⟩ := hne
  refine ⟨(hess y₀ hy₀).1, (hess y₀ hy₀).2.1.trans (le_sSup hy₀), fun z haz hzs hinf ↦ ?_⟩
  rw [← inf_eq_left.mpr hzs, inf_sSup_directed_eq z hs]
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_)
    (le_iSup₂_of_le y₀ hy₀ (le_inf haz ((hess y₀ hy₀).1.trans (hess y₀ hy₀).2.1)))
  exact ((hess y hy).2.2 (z ⊓ y) (le_inf haz ((hess y hy).1.trans (hess y hy).2.1)) inf_le_right
    (le_antisymm ((inf_le_inf_left x inf_le_left).trans hinf.le)
      (le_inf (hess y hy).1 (le_inf haz ((hess y hy).1.trans (hess y hy).2.1))))).le

/-- Bottom-sharing subinterval similarity transport together with essentiality equivalence. -/
theorem IsSimilar.exists_bot_subinterval_isSimilar_and_isEssentialIn_iff {α : Type*} [Lattice α]
    [IsModularLattice α] {J I : NonemptyInterval α} (h : IsSimilar J I) {z : α}
    (hz₁ : J.fst ≤ z) (hz₂ : z ≤ J.snd) :
    ∃ (z' : α) (hz'₁ : I.fst ≤ z'), z' ≤ I.snd ∧
      IsSimilar (mkInterval J.fst z hz₁) (mkInterval I.fst z' hz'₁) ∧
      (IsEssentialInInterval J.fst J.snd z ↔ IsEssentialInInterval I.fst I.snd z') := by
  obtain ⟨l, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · change l ≤ z at hz₁; change z ≤ l ⊔ r at hz₂
    refine ⟨z ⊓ r, inf_le_inf_right r hz₁, inf_le_right, ⟨l, z ⊓ r, Or.inl ⟨?_, ?_⟩⟩,
      isEssentialInInterval_sup_iff_inf hz₁ hz₂⟩
    · refine ext_fst_snd rfl ?_; change z = l ⊔ z ⊓ r
      rw [inf_comm z r, ← sup_inf_assoc_of_le r hz₁, inf_eq_right.mpr hz₂]
    · refine ext_fst_snd ?_ rfl; change l ⊓ r = l ⊓ (z ⊓ r); rw [← inf_assoc, inf_eq_left.mpr hz₁]
  · change l ⊓ r ≤ z at hz₁; change z ≤ r at hz₂
    refine ⟨l ⊔ z, le_sup_left, sup_le le_sup_left (hz₂.trans le_sup_right),
      ⟨l, z, Or.inr ⟨?_, rfl⟩⟩, isEssentialInInterval_inf_iff_sup hz₁ hz₂⟩
    refine ext_fst_snd ?_ rfl; change l ⊓ r = l ⊓ z
    exact le_antisymm (le_inf inf_le_left hz₁) (inf_le_inf_left l hz₂)

/-- Bottom-sharing subinterval similarity transport: if `IsSimilar J I` in a modular lattice and
`J.fst ≤ z ≤ J.snd`, there exists `z'` with `hz'₁ : I.fst ≤ z'` and `z' ≤ I.snd` such that
`[J.fst, z]` is similar to `[I.fst, z']`. -/
theorem IsSimilar.exists_bot_subinterval_isSimilar {α : Type*} [Lattice α] [IsModularLattice α]
    {J I : NonemptyInterval α} (h : IsSimilar J I) {z : α} (hz₁ : J.fst ≤ z) (hz₂ : z ≤ J.snd) :
    ∃ (z' : α) (hz'₁ : I.fst ≤ z'), z' ≤ I.snd ∧
      IsSimilar (mkInterval J.fst z hz₁) (mkInterval I.fst z' hz'₁) :=
  let ⟨z', hz'₁, hz'₂, hsim, _⟩ := h.exists_bot_subinterval_isSimilar_and_isEssentialIn_iff hz₁ hz₂
  ⟨z', hz'₁, hz'₂, hsim⟩

/-- In `Submodule R M`, `PaperLib.Idiom.IsEssentialInInterval ⊥ ⊤ N` coincides with
`TauCeti.IsEssential N`. -/
@[simp]
theorem submodule_isEssentialInInterval_bot_top_iff {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {N : Submodule R M} :
    IsEssentialInInterval (⊥ : Submodule R M) ⊤ N ↔ TauCeti.IsEssential N := by
  simp [IsEssentialInInterval, TauCeti.isEssential_iff]

/-- For submodules `N ≤ P`, `PaperLib.Idiom.IsEssentialInInterval ⊥ P N` coincides with
`TauCeti.IsEssential (N.comap P.subtype)`. -/
theorem submodule_isEssentialInInterval_bot_iff_comap_subtype {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {N P : Submodule R M} (hNP : N ≤ P) :
    IsEssentialInInterval (⊥ : Submodule R M) P N ↔
      TauCeti.IsEssential (N.comap P.subtype) := by
  rw [isEssentialInInterval_iff, TauCeti.isEssential_iff]
  refine ⟨fun ⟨_, _, h⟩ K hK ↦ ?_, fun h ↦ ⟨bot_le, hNP, fun Y _ hYP hNY ↦ ?_⟩⟩
  · have hmap : K.map P.subtype = ⊥ := h (K.map P.subtype) bot_le (Submodule.map_subtype_le P K) <|
      eq_bot_iff.mpr <| by
        rintro _ ⟨hxN, x, hxK, rfl⟩
        exact by simpa using (Submodule.mem_bot R).mp (hK ▸ (⟨hxN, hxK⟩ : x ∈ _ ⊓ K))
    exact eq_bot_iff.mpr fun x hxK ↦ Subtype.ext <|
      (Submodule.mem_bot R).mp (hmap ▸ Submodule.mem_map_of_mem hxK)
  · have hcomap : Y.comap P.subtype = ⊥ := h (Y.comap P.subtype) <|
      eq_bot_iff.mpr fun x ⟨hxN, hxY⟩ ↦ Subtype.ext <|
        (Submodule.mem_bot R).mp (hNY ▸ (⟨hxN, hxY⟩ : (x : M) ∈ N ⊓ Y))
    rw [← Submodule.map_bot P.subtype, ← hcomap, Submodule.map_comap_subtype, inf_eq_right.mpr hYP]

/-- Relative pseudocomplement (maximal relative complement) predicate
(`PaperLib.Idiom.IsRelPseudocomplement a b x d`): `d ∈ [a, b]`, `x ⊓ d = a`, and `d` is maximal in
`[a, b]` among elements `y` satisfying `x ⊓ y = a`. -/
@[expose] def IsRelPseudocomplement {α : Type*} [SemilatticeInf α] (a b x d : α) : Prop :=
  a ≤ d ∧ d ≤ b ∧ x ⊓ d = a ∧ ∀ y, d ≤ y → y ≤ b → x ⊓ y = a → y = d

/-- Unfolding equation for `PaperLib.Idiom.IsRelPseudocomplement`. -/
theorem isRelPseudocomplement_def {α : Type*} [SemilatticeInf α] (a b x d : α) :
    IsRelPseudocomplement a b x d =
      (a ≤ d ∧ d ≤ b ∧ x ⊓ d = a ∧ ∀ y, d ≤ y → y ≤ b → x ⊓ y = a → y = d) := rfl

@[grind =]
lemma isRelPseudocomplement_iff {α : Type*} [SemilatticeInf α] {a b x d : α} :
    IsRelPseudocomplement a b x d ↔
      a ≤ d ∧ d ≤ b ∧ x ⊓ d = a ∧ ∀ y, d ≤ y → y ≤ b → x ⊓ y = a → y = d := Iff.rfl

/-- `PaperLib.Idiom.IsRelPseudocomplement a b x d` coincides with
`Maximal (fun y ↦ a ≤ y ∧ y ≤ b ∧ x ⊓ y = a) d`. -/
theorem isRelPseudocomplement_iff_maximal {α : Type*} [SemilatticeInf α] {a b x d : α} :
    IsRelPseudocomplement a b x d ↔ Maximal (fun y ↦ a ≤ y ∧ y ≤ b ∧ x ⊓ y = a) d :=
  ⟨fun ⟨h₁, h₂, h₃, hmax⟩ ↦ ⟨⟨h₁, h₂, h₃⟩, fun _ hy hdy ↦ (hmax _ hdy hy.2.1 hy.2.2).le⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, hmax⟩ ↦ ⟨h₁, h₂, h₃,
      fun _ hdy hyb hxy ↦ le_antisymm (hmax ⟨h₁.trans hdy, hyb, hxy⟩ hdy) hdy⟩⟩

/-- Zorn existence of a relative pseudocomplement above any `y₀ ∈ [a, b]` disjoint from `x` over
`a` in an upper-continuous complete lattice. -/
theorem exists_le_isRelPseudocomplement {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α]
    {a b x y₀ : α} (hax : a ≤ x) (hay₀ : a ≤ y₀) (hy₀b : y₀ ≤ b) (hxy₀ : x ⊓ y₀ = a) :
    ∃ d, y₀ ≤ d ∧ IsRelPseudocomplement a b x d := by
  let S : Set α := {y | a ≤ y ∧ y ≤ b ∧ x ⊓ y = a}
  have hzorn : ∃ d, y₀ ≤ d ∧ Maximal (· ∈ S) d := zorn_le_nonempty₀ S (fun c hcS hchain y hyc ↦
    ⟨sSup c, ⟨(hcS hyc).1.trans (le_sSup hyc), sSup_le fun _ hzc ↦ (hcS hzc).2.1, by
      rw [inf_sSup_directed_eq x hchain.directedOn]
      exact le_antisymm (iSup₂_le fun _ hzc ↦ (hcS hzc).2.2.le)
        (le_iSup₂_of_le y hyc (le_inf hax (hcS hyc).1))⟩, fun _ ↦ le_sSup⟩) y₀ ⟨hay₀, hy₀b, hxy₀⟩
  exact hzorn.imp fun _ ⟨hle, hd⟩ ↦ ⟨hle, isRelPseudocomplement_iff_maximal.mpr hd⟩

/-- Existence of a relative pseudocomplement of `x ∈ [a, b]` in `[a, b]` in any upper-continuous
complete lattice. -/
theorem exists_isRelPseudocomplement {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α]
    {a b x : α} (hax : a ≤ x) (hab : a ≤ b) : ∃ d, IsRelPseudocomplement a b x d :=
  let ⟨d, _, hd⟩ := exists_le_isRelPseudocomplement hax le_rfl hab (inf_eq_right.mpr hax); ⟨d, hd⟩

/-- If `d` is a relative pseudocomplement of `z` in `[x, b]`, then `d ⊔ z` is essential in
`[d, b]`. -/
theorem IsRelPseudocomplement.isEssentialInInterval_sup_right {α : Type*} [Lattice α] {x b z d : α}
    (h : IsRelPseudocomplement x b z d) (hzb : z ≤ b) : IsEssentialInInterval d b (d ⊔ z) :=
  ⟨le_sup_left, sup_le h.2.1 hzb, fun u hdu hub hinf ↦ h.2.2.2 u hdu hub <| by
    rw [congrArg (· ⊓ u) (inf_eq_left.mpr (le_sup_right : z ≤ d ⊔ z)).symm, inf_assoc, hinf,
      h.2.2.1]⟩

/-- In a modular lattice, if `x ∈ [a, b]` and `d` is a relative pseudocomplement of `x` in `[a, b]`,
then `x ⊔ d` is essential in `[a, b]`. -/
theorem IsRelPseudocomplement.isEssentialInInterval_sup {α : Type*} [Lattice α] [IsModularLattice α]
    {a b x d : α} (h : IsRelPseudocomplement a b x d) (hax : a ≤ x) (hxb : x ≤ b) :
    IsEssentialInInterval a b (x ⊔ d) := by
  refine ⟨hax.trans le_sup_left, sup_le hxb h.2.1, fun y _ hyb hinf ↦ ?_⟩
  have hmod : (x ⊔ d) ⊓ (d ⊔ y) = d := by
    rw [inf_comm, sup_inf_assoc_of_le y le_sup_right, inf_comm y (x ⊔ d), hinf, sup_eq_left.mpr h.1]
  have hxdy : x ⊓ (d ⊔ y) = a := by
    rw [congrArg (· ⊓ (d ⊔ y)) (inf_eq_left.mpr (le_sup_left : x ≤ x ⊔ d)).symm, inf_assoc, hmod,
      h.2.2.1]
  have hyd : y ≤ d := le_sup_right.trans (h.2.2.2 (d ⊔ y) le_sup_left (sup_le h.2.1 hyb) hxdy).le
  exact (inf_eq_right.mpr (hyd.trans le_sup_right)).symm.trans hinf

/-- An element `z` is essentially closed in `[a, b]` (`PaperLib.Idiom.IsEssentiallyClosedIn a b z`)
if `a ≤ z ≤ b` and `z` admits no proper essential extension inside `[a, b]`. -/
@[expose] def IsEssentiallyClosedIn {α : Type*} [SemilatticeInf α] (a b z : α) : Prop :=
  a ≤ z ∧ z ≤ b ∧ ∀ w, z ≤ w → w ≤ b → IsEssentialInInterval a w z → w = z

/-- Unfolding equation for `PaperLib.Idiom.IsEssentiallyClosedIn`. -/
theorem isEssentiallyClosedIn_def {α : Type*} [SemilatticeInf α] (a b z : α) :
    IsEssentiallyClosedIn a b z =
      (a ≤ z ∧ z ≤ b ∧ ∀ w, z ≤ w → w ≤ b → IsEssentialInInterval a w z → w = z) := rfl

@[grind =]
lemma isEssentiallyClosedIn_iff {α : Type*} [SemilatticeInf α] {a b z : α} :
    IsEssentiallyClosedIn a b z ↔
      a ≤ z ∧ z ≤ b ∧ ∀ w, z ≤ w → w ≤ b → IsEssentialInInterval a w z → w = z := Iff.rfl

/-- Every relative pseudocomplement `d` in `[a, b]` is essentially closed in `[a, b]`. -/
theorem IsRelPseudocomplement.isEssentiallyClosedIn {α : Type*} [SemilatticeInf α]
    {a b x d : α} (h : IsRelPseudocomplement a b x d) (hax : a ≤ x) :
    IsEssentiallyClosedIn a b d :=
  ⟨h.1, h.2.1, fun w hdw hwb hess ↦ h.2.2.2 w hdw hwb <|
    hess.2.2 (x ⊓ w) (le_inf hax (h.1.trans hdw)) inf_le_right <| by
      have hassoc : d ⊓ (x ⊓ w) = (x ⊓ d) ⊓ w := by ac_rfl
      rw [hassoc, h.2.2.1, inf_eq_left.mpr (h.1.trans hdw)]⟩

/-- An element `z` is a maximal essential extension of `x` in `[a, b]`
(`PaperLib.Idiom.IsMaxEssentialExtIn a b x z`) if `x` is essential in `[a, z]`, `z ≤ b`, and no
strictly larger `w ≤ b` has `x` essential in `[a, w]`. -/
@[expose] def IsMaxEssentialExtIn {α : Type*} [SemilatticeInf α] (a b x z : α) : Prop :=
  IsEssentialInInterval a z x ∧ z ≤ b ∧ ∀ w, z ≤ w → w ≤ b → IsEssentialInInterval a w x → w = z

/-- Unfolding equation for `PaperLib.Idiom.IsMaxEssentialExtIn`. -/
theorem isMaxEssentialExtIn_def {α : Type*} [SemilatticeInf α] (a b x z : α) :
    IsMaxEssentialExtIn a b x z =
      (IsEssentialInInterval a z x ∧ z ≤ b ∧ ∀ w, z ≤ w → w ≤ b → IsEssentialInInterval a w x →
        w = z) := rfl

@[grind =]
lemma isMaxEssentialExtIn_iff {α : Type*} [SemilatticeInf α] {a b x z : α} :
    IsMaxEssentialExtIn a b x z ↔
      IsEssentialInInterval a z x ∧ z ≤ b ∧ ∀ w, z ≤ w → w ≤ b → IsEssentialInInterval a w x →
        w = z := Iff.rfl

/-- Every maximal essential extension `z` of `x` in `[a, b]` is essentially closed in `[a, b]`. -/
theorem IsMaxEssentialExtIn.isEssentiallyClosedIn {α : Type*} [SemilatticeInf α] {a b x z : α}
    (h : IsMaxEssentialExtIn a b x z) : IsEssentiallyClosedIn a b z :=
  ⟨h.1.1.trans h.1.2.1, h.2.1, fun w hzw hwb hess ↦ h.2.2 w hzw hwb (h.1.trans hess)⟩

/-- Zorn existence of a maximal essential extension of `x ∈ [a, b]` in `[a, b]` in any
upper-continuous complete lattice. -/
theorem exists_isMaxEssentialExtIn {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α]
    {a b x : α} (hax : a ≤ x) (hxb : x ≤ b) : ∃ z, IsMaxEssentialExtIn a b x z := by
  let S : Set α := {w | w ≤ b ∧ IsEssentialInInterval a w x}
  obtain ⟨z, _, hz⟩ := zorn_le_nonempty₀ S (fun c hcS hchain y hyc ↦
    ⟨sSup c, ⟨sSup_le fun _ hwc ↦ (hcS hwc).1,
      isEssentialInInterval_sSup_of_directedOn ⟨y, hyc⟩ hchain.directedOn fun _ hwc ↦ (hcS hwc).2⟩,
      fun _ ↦ le_sSup⟩) x ⟨hxb, isEssentialInInterval_self_right hax⟩
  exact ⟨z, hz.prop.2, hz.prop.1,
    fun _ hzw hwb hess ↦ le_antisymm (hz.le_of_ge ⟨hwb, hess⟩ hzw) hzw⟩

/-- Upper-ray lifting helper for idioms: for any `x ≤ y` in an upper-continuous complete lattice,
there exist `z` and `a` with `y ≤ z`, `IsEssentialInInterval x z y`, `x ≤ a`, `a ⊓ z = x`, and
`IsEssentialInInterval a ⊤ (a ⊔ z)`. -/
theorem exists_isEssentialIn_and_sup_isEssentialIn_top {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α] {x y : α} (hxy : x ≤ y) :
    ∃ z a : α, y ≤ z ∧ IsEssentialInInterval x z y ∧ x ≤ a ∧ a ⊓ z = x ∧
      IsEssentialInInterval a ⊤ (a ⊔ z) :=
  let ⟨z, hz⟩ := exists_isMaxEssentialExtIn hxy (le_top : y ≤ ⊤)
  let ⟨a, ha⟩ := exists_isRelPseudocomplement (hxy.trans hz.1.2.1) (le_top : x ≤ ⊤)
  ⟨z, a, hz.1.2.1, hz.1, ha.1, (inf_comm a z).trans ha.2.2.1,
    ha.isEssentialInInterval_sup_right le_top⟩

/-- Condition `(C₁)` on a closed interval `I` (`IsC1 I`): every `x ∈ I` is essential in
`[I.fst, c]` for some `c ∈ I` complemented in `I`. -/
@[expose] def IsC1 {α : Type*} [Lattice α] (I : NonemptyInterval α) : Prop :=
  ∀ x ∈ I, ∃ c ∈ I, IsComplementedIn I.fst I.snd c ∧ IsEssentialInInterval I.fst c x

/-- Unfolding equation for `PaperLib.Idiom.IsC1`. -/
theorem isC1_def {α : Type*} [Lattice α] (I : NonemptyInterval α) :
    IsC1 I =
      ∀ x ∈ I, ∃ c ∈ I, IsComplementedIn I.fst I.snd c ∧ IsEssentialInInterval I.fst c x := rfl

@[grind =]
lemma isC1_iff {α : Type*} [Lattice α] {I : NonemptyInterval α} :
    IsC1 I ↔
      ∀ x ∈ I, ∃ c ∈ I, IsComplementedIn I.fst I.snd c ∧ IsEssentialInInterval I.fst c x :=
  Iff.rfl

/-- Every essentially closed element in a `(C₁)` interval `I` is complemented in `I`. -/
theorem IsC1.isComplementedIn_of_isEssentiallyClosedIn {α : Type*} [Lattice α]
    {I : NonemptyInterval α} (hI : IsC1 I) {z : α}
    (hz : IsEssentiallyClosedIn I.fst I.snd z) : IsComplementedIn I.fst I.snd z :=
  let ⟨c, hcI, hcomp, hess⟩ := hI z ⟨hz.1, hz.2.1⟩; hz.2.2 c hess.2.1 hcI.2 hess ▸ hcomp

/-- Every maximal essential extension in a `(C₁)` interval `I` is complemented in `I`. -/
theorem IsC1.isComplementedIn_of_isMaxEssentialExtIn {α : Type*} [Lattice α]
    {I : NonemptyInterval α} (hI : IsC1 I) {x z : α}
    (hz : IsMaxEssentialExtIn I.fst I.snd x z) : IsComplementedIn I.fst I.snd z :=
  hI.isComplementedIn_of_isEssentiallyClosedIn hz.isEssentiallyClosedIn

/-- A bounded lattice `α` satisfies condition `(C₁)` (`PaperLib.Idiom.IsC1Lattice α`, also called an
extending or CS lattice) if every `a : α` is essential in `[⊥, c]` for some complemented element
`c : α`. -/
class IsC1Lattice (α : Type*) [Lattice α] [BoundedOrder α] : Prop where
  /-- Every `a : α` is essential below some complemented element `c`. -/
  exists_isCompl_isEssentialIn : ∀ a : α, ∃ c d : α, IsCompl c d ∧ IsEssentialInInterval ⊥ c a

/-- Unfolding characterization of `PaperLib.Idiom.IsC1Lattice α`. -/
theorem isC1Lattice_iff {α : Type*} [Lattice α] [BoundedOrder α] :
    IsC1Lattice α ↔ ∀ a : α, ∃ c d : α, IsCompl c d ∧ IsEssentialInInterval ⊥ c a :=
  ⟨fun h ↦ h.exists_isCompl_isEssentialIn, fun h ↦ ⟨h⟩⟩

/-- `PaperLib.Idiom.IsC1Lattice α` is equivalent to `IsC1 (⊤ : NonemptyInterval α)`. -/
theorem isC1Lattice_iff_top_isC1 {α : Type*} [Lattice α] [BoundedOrder α] :
    IsC1Lattice α ↔ IsC1 (⊤ : NonemptyInterval α) := by
  rw [isC1Lattice_iff, isC1_iff]
  exact ⟨fun h x _ ↦ let ⟨c, d, hcd, hess⟩ := h x
      ⟨c, ⟨bot_le, le_top⟩, isComplementedIn_bot_top_iff.mpr ⟨d, hcd⟩, hess⟩,
    fun h a ↦ let ⟨c, _, hcomp, hess⟩ := h a ⟨bot_le, le_top⟩
      let ⟨d, hcd⟩ := isComplementedIn_bot_top_iff.mp hcomp; ⟨c, d, hcd, hess⟩⟩

/-- Every complemented bounded lattice satisfies `(C₁)`. -/
instance (priority := 100) instIsC1LatticeOfComplementedLattice (α : Type*) [Lattice α]
    [BoundedOrder α] [ComplementedLattice α] : IsC1Lattice α where
  exists_isCompl_isEssentialIn a :=
    let ⟨d, had⟩ := exists_isCompl a; ⟨a, d, had, isEssentialInInterval_self_right bot_le⟩

/-- For any semiring `R` and `R`-module `M`, `PaperLib.Idiom.IsC1Lattice (Submodule R M)` coincides
with `Module.IsExtending R M`. -/
theorem submodule_isC1Lattice_iff_isExtending {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] : IsC1Lattice (Submodule R M) ↔ Module.IsExtending R M := by
  rw [isC1Lattice_iff, Module.isExtending_iff]
  exact ⟨fun h N ↦ let ⟨D, K, hDK, hess⟩ := h N
      ⟨D, K, hDK, hess.2.1,
        (submodule_isEssentialInInterval_bot_iff_comap_subtype hess.2.1).mp hess⟩,
    fun h N ↦ let ⟨D, K, hDK, hND, hess⟩ := h N
      ⟨D, K, hDK, (submodule_isEssentialInInterval_bot_iff_comap_subtype hND).mpr hess⟩⟩

/-! ### Essential infimum (`cbd`), socle (`atomSup`), semisimplicity, and uniformity -/

/-- The Cantor–Bendixson essential infimum `PaperLib.Idiom.essentialInf a` above `a : α`, defined
as the infimum of all elements `x` essential in `[a, ⊤]`. -/
@[expose] def essentialInf {α : Type*} [CompleteLattice α] (a : α) : α :=
  sInf {x : α | IsEssentialInInterval a ⊤ x}

/-- Unfolding equation for `PaperLib.Idiom.essentialInf`. -/
theorem essentialInf_def {α : Type*} [CompleteLattice α] (a : α) :
    essentialInf a = sInf {x : α | IsEssentialInInterval a ⊤ x} := rfl

/-- Equivalent formulation of `PaperLib.Idiom.essentialInf a` including `a ≤ x` explicitly. -/
theorem essentialInf_eq_sInf_le {α : Type*} [CompleteLattice α] (a : α) :
    essentialInf a = sInf {x : α | a ≤ x ∧ IsEssentialInInterval a ⊤ x} :=
  congrArg sInf (Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩)

@[simp]
lemma le_essentialInf {α : Type*} [CompleteLattice α] (a : α) : a ≤ essentialInf a :=
  le_sInf fun _ hx ↦ hx.1

/-- `PaperLib.Idiom.essentialInf a ≤ x` whenever `x` is essential in `[a, ⊤]`. -/
theorem essentialInf_le_of_isEssentialIn {α : Type*} [CompleteLattice α] {a x : α}
    (hx : IsEssentialInInterval a ⊤ x) : essentialInf a ≤ x := sInf_le hx

@[simp]
lemma essentialInf_top {α : Type*} [CompleteLattice α] : essentialInf (⊤ : α) = ⊤ :=
  top_unique (le_essentialInf ⊤)

/-- Relative socle (`PaperLib.Idiom.atomSup a`) above `a : α`, defined as
`a ⊔ sSup {x : α | a ⋖ x}` inside `[a, ⊤]`. -/
@[expose] def atomSup {α : Type*} [CompleteLattice α] (a : α) : α := a ⊔ sSup {x : α | a ⋖ x}

/-- Unfolding equation for `PaperLib.Idiom.atomSup`. -/
theorem atomSup_def {α : Type*} [CompleteLattice α] (a : α) :
    atomSup a = a ⊔ sSup {x : α | a ⋖ x} := rfl

@[simp]
lemma atomSup_bot {α : Type*} [CompleteLattice α] : atomSup (⊥ : α) = sSup {x : α | ⊥ ⋖ x} :=
  bot_sup_eq _

@[simp]
lemma atomSup_top {α : Type*} [CompleteLattice α] : atomSup (⊤ : α) = ⊤ := top_sup_eq _

@[simp]
lemma le_atomSup {α : Type*} [CompleteLattice α] (a : α) : a ≤ atomSup a := le_sup_left

private lemma covBy_le_atomSup {α : Type*} [CompleteLattice α] {a s : α} (h : a ⋖ s) :
    s ≤ atomSup a := (le_sSup h).trans le_sup_right

/-- Every essential element `x` in `[a, b]` contains every atom `s ≤ b` covering `a`. -/
theorem IsEssentialInInterval.covBy_le {α : Type*} [SemilatticeInf α] {a b x s : α}
    (hx : IsEssentialInInterval a b x) (hs : a ⋖ s) (hsb : s ≤ b) : s ≤ x :=
  (hs.wcovBy.eq_or_eq (le_inf hx.1 hs.le) (inf_le_right : x ⊓ s ≤ s)).elim
    (fun h ↦ absurd (hx.2.2 s hs.le hsb h) hs.ne') inf_eq_right.mp

/-- Characterization of essentiality in `[a, b]` via covering elements in a strongly atomic
meet-semilattice. -/
theorem isEssentialInInterval_iff_forall_covBy_le {α : Type*} [SemilatticeInf α]
    [IsStronglyAtomic α] {a b x : α} (hx₁ : a ≤ x) (hx₂ : x ≤ b) :
    IsEssentialInInterval a b x ↔ ∀ s, a ⋖ s → s ≤ b → s ≤ x := by
  refine ⟨fun hx s hs hsb ↦ hx.covBy_le hs hsb, fun h ↦ ⟨hx₁, hx₂, fun y hay hyb hinf ↦ ?_⟩⟩
  rcases hay.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨s, has, hsy⟩ := exists_covBy_le_of_lt hlt
    exact absurd (le_antisymm (hinf ▸ le_inf (h s has (hsy.trans hyb)) hsy) has.le) has.ne'

/-- In any complete lattice, `PaperLib.Idiom.atomSup a ≤ PaperLib.Idiom.essentialInf a`. -/
theorem atomSup_le_essentialInf {α : Type*} [CompleteLattice α] (a : α) :
    atomSup a ≤ essentialInf a :=
  sup_le (le_essentialInf a) (sSup_le fun _ hs ↦ le_sInf fun _ hx ↦ hx.covBy_le hs le_top)

/-- In any weakly atomic idiom, `PaperLib.Idiom.essentialInf a = PaperLib.Idiom.atomSup a`
(`cbd(a) = soc(a)`). -/
theorem essentialInf_eq_atomSup {α : Type*} [CompleteLattice α] [IsIdiom α] [IsWeaklyAtomic α]
    (a : α) : essentialInf a = atomSup a := by
  refine le_antisymm ?_ (atomSup_le_essentialInf a)
  by_contra hnot
  obtain ⟨u, v, hau, huv, hvc⟩ := IsWeaklyAtomic.exists_covBy_of_lt
    (lt_of_le_of_ne (atomSup_le_essentialInf a) fun h ↦ hnot h.symm.le)
  have ha_u : a ≤ u := (le_atomSup a).trans hau
  obtain ⟨d, hd⟩ := exists_isRelPseudocomplement ha_u (le_top : a ≤ ⊤)
  have hv_ud : v ≤ u ⊔ d :=
    hvc.trans (essentialInf_le_of_isEssentialIn (hd.isEssentialInInterval_sup ha_u le_top))
  have hcov_dv : a ⋖ d ⊓ v := by
    have hsup : u ⊔ d ⊓ v = v := by rw [← sup_inf_assoc_of_le d huv.le, inf_eq_right.mpr hv_ud]
    have hinf_cov : u ⊓ (d ⊓ v) ⋖ d ⊓ v := inf_covBy_of_covBy_sup_left (hsup.symm ▸ huv)
    rwa [← inf_assoc, inf_comm u d, inf_assoc, inf_eq_left.mpr huv.le, inf_comm d u,
      hd.2.2.1] at hinf_cov
  exact hcov_dv.ne (le_antisymm hcov_dv.le
    ((le_inf ((covBy_le_atomSup hcov_dv).trans hau) inf_le_left).trans hd.2.2.1.le))

/-- In any Artinian (`WellFoundedLT`) complete lattice, `PaperLib.Idiom.essentialInf a` is itself
essential in `[a, ⊤]`. -/
theorem isEssentialInInterval_essentialInf_of_wellFoundedLT {α : Type*} [CompleteLattice α]
    [WellFoundedLT α] (a : α) : IsEssentialInInterval a ⊤ (essentialInf a) := by
  obtain ⟨m, hmS, hmin⟩ := wellFounded_lt.has_min {x : α | IsEssentialInInterval a ⊤ x}
    ⟨⊤, isEssentialInInterval_self_right le_top⟩
  have heq : essentialInf a = m := le_antisymm (sInf_le hmS) <| le_sInf fun x hxS ↦
    inf_eq_left.mp (eq_of_le_of_not_lt inf_le_left (hmin (m ⊓ x) (hmS.inf hxS)))
  exact heq ▸ hmS

/-- In any Artinian (`WellFoundedLT`) complete lattice, `PaperLib.Idiom.essentialInf ⊥` is essential
in `[⊥, ⊤]`. -/
theorem isEssentialInInterval_essentialInf_bot_of_wellFoundedLT {α : Type*} [CompleteLattice α]
    [WellFoundedLT α] : IsEssentialInInterval (⊥ : α) ⊤ (essentialInf ⊥) :=
  isEssentialInInterval_essentialInf_of_wellFoundedLT ⊥

/-- Arbitrary-infimum essentiality stability under `IsEssentialInInterval ⊥ ⊤ (essentialInf ⊥)` in
an idiom: if every `x ∈ X` is essential in `[⊥, b]`, then `sInf X ⊓ b` is essential in `[⊥, b]`. -/
theorem isEssentialInInterval_sInf_of_essentialInf_bot {α : Type*} [CompleteLattice α] [IsIdiom α]
    (hcbd : IsEssentialInInterval (⊥ : α) ⊤ (essentialInf ⊥)) {b : α} {X : Set α}
    (hX : ∀ x ∈ X, IsEssentialInInterval ⊥ b x) : IsEssentialInInterval ⊥ b (sInf X ⊓ b) := by
  obtain ⟨c, hc⟩ := exists_isRelPseudocomplement (bot_le : ⊥ ≤ b) (le_top : (⊥ : α) ≤ ⊤)
  have hcbd_inf_le : essentialInf ⊥ ⊓ b ≤ sInf X ⊓ b := le_inf (le_sInf fun x hx ↦ by
    have hle : essentialInf ⊥ ≤ x ⊔ c := essentialInf_le_of_isEssentialIn
      ((hX x hx).sup_of_inf_eq_of_sup_isEssentialIn bot_le hc.2.2.1
        (hc.isEssentialInInterval_sup bot_le le_top))
    exact (inf_le_inf_right b hle).trans <| by
      rw [sup_inf_assoc_of_le c (hX x hx).2.1, inf_comm c b, hc.2.2.1, sup_bot_eq]) inf_le_right
  exact (hcbd.inf_right bot_le le_top).mono hcbd_inf_le inf_le_right

/-- For any ring `R` and left `R`-module `M`, `PaperLib.Idiom.atomSup (⊥ : Submodule R M)`
coincides with `TauCeti.socle R M`. -/
theorem submodule_atomSup_bot_eq_socle (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    atomSup (⊥ : Submodule R M) = TauCeti.socle R M := by
  rw [atomSup_bot]
  exact le_antisymm
    (sSup_le fun _ hN ↦ TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr (bot_covBy_iff.mp hN)))
    (TauCeti.socle_le fun _ hN ↦ le_sSup (bot_covBy_iff.mpr (isSimpleModule_iff_isAtom.mp hN)))

/-- A closed interval `I` in a complete lattice is semisimple (`IsSemisimple I`) if there exists a
subset `X : Set α` independent over `I.fst` consisting of atoms `I.fst ⋖ x ≤ I.snd` whose join over
`I.fst` equals `I.snd`. -/
@[expose] def IsSemisimple {α : Type*} [CompleteLattice α] (I : NonemptyInterval α) : Prop :=
  ∃ X : Set α, IsIndepOver I.fst X ∧ (∀ x ∈ X, I.fst ⋖ x ∧ x ≤ I.snd) ∧ I.fst ⊔ sSup X = I.snd

/-- Unfolding equation for `PaperLib.Idiom.IsSemisimple`. -/
theorem isSemisimple_def {α : Type*} [CompleteLattice α] (I : NonemptyInterval α) :
    IsSemisimple I = ∃ X : Set α,
      IsIndepOver I.fst X ∧ (∀ x ∈ X, I.fst ⋖ x ∧ x ≤ I.snd) ∧ I.fst ⊔ sSup X = I.snd := rfl

@[grind =]
lemma isSemisimple_iff {α : Type*} [CompleteLattice α] {I : NonemptyInterval α} :
    IsSemisimple I ↔ ∃ X : Set α,
      IsIndepOver I.fst X ∧ (∀ x ∈ X, I.fst ⋖ x ∧ x ≤ I.snd) ∧ I.fst ⊔ sSup X = I.snd :=
  Iff.rfl

@[simp]
lemma isSemisimple_pure {α : Type*} [CompleteLattice α] (a : α) :
    IsSemisimple (NonemptyInterval.pure a) :=
  ⟨∅, isIndepOver_empty a, by simp, by simp⟩

private lemma isIndepOver_sUnion_of_isChain {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α] {a : α} {C : Set (Set α)} (hC : ∀ X ∈ C, IsIndepOver a X)
    (hchain : IsChain (· ⊆ ·) C) : IsIndepOver a (⋃₀ C) := by
  refine ⟨fun x ⟨X, hXC, hxX⟩ ↦ (hC X hXC).1 x hxX, fun x ⟨X₀, hX₀C, hxX₀⟩ ↦ ?_⟩
  let C' : Set (Set α) := {Y ∈ C | X₀ ⊆ Y}
  have hX₀C' : X₀ ∈ C' := ⟨hX₀C, Set.Subset.rfl⟩
  have hunion : ⋃₀ C = ⋃₀ C' := Set.ext fun z ↦
    ⟨fun ⟨Y, hYC, hzY⟩ ↦ (hchain.total hX₀C hYC).elim (fun hXY ↦ ⟨Y, ⟨hYC, hXY⟩, hzY⟩)
      (fun hYX ↦ ⟨X₀, hX₀C', hYX hzY⟩), fun ⟨Y, hY, hzY⟩ ↦ ⟨Y, hY.1, hzY⟩⟩
  rw [hunion]
  let g : C' → α := fun Y ↦ a ⊔ sSup (Y.1 \ {x})
  have hdir : Directed (· ≤ ·) g := fun Y₁ Y₂ ↦ (hchain.total Y₁.2.1 Y₂.2.1).elim
    (fun h₁₂ ↦ ⟨Y₂, sup_le_sup_left (sSup_le_sSup (Set.sdiff_subset_sdiff_left h₁₂)) a, le_rfl⟩)
    (fun h₂₁ ↦ ⟨Y₁, le_rfl, sup_le_sup_left (sSup_le_sSup (Set.sdiff_subset_sdiff_left h₂₁)) a⟩)
  have hsSup_eq : a ⊔ sSup ((⋃₀ C') \ {x}) = ⨆ Y : C', g Y :=
    le_antisymm (sup_le (le_iSup_of_le ⟨X₀, hX₀C'⟩ le_sup_left) (sSup_le fun _ ⟨⟨Y, hYC', hzY⟩, h⟩ ↦
      le_iSup_of_le ⟨Y, hYC'⟩ ((le_sSup (s := Y \ {x}) ⟨hzY, h⟩).trans le_sup_right)))
      (iSup_le fun Y ↦ sup_le_sup_left
        (sSup_le_sSup (Set.sdiff_subset_sdiff_left (Set.subset_sUnion_of_mem Y.2))) a)
  rw [hsSup_eq, inf_iSup_directed_eq x hdir]
  exact le_antisymm (iSup_le fun Y ↦ ((hC Y.1 Y.2.1).2 x (Y.2.2 hxX₀)).le)
    (le_iSup_of_le ⟨X₀, hX₀C'⟩ ((hC X₀ hX₀C).2 x hxX₀).ge)

private lemma isIndepOver_insert {α : Type*} [CompleteLattice α] [IsModularLattice α]
    {a w : α} {X : Set α} (hX : IsIndepOver a X) (haw : a < w)
    (hdisj : w ⊓ (a ⊔ sSup X) = a) : IsIndepOver a (insert w X) := by
  have hwX : w ∉ X := fun hw ↦ haw.not_ge (hdisj ▸ le_inf le_rfl ((le_sSup hw).trans le_sup_right))
  refine ⟨Set.forall_mem_insert.mpr ⟨haw.le, hX.1⟩, Set.forall_mem_insert.mpr ⟨?_, fun x hx ↦ ?_⟩⟩
  · rwa [Set.insert_sdiff_of_mem _ (Set.mem_singleton w), Set.sdiff_singleton_eq_self hwX]
  · have hwx : w ≠ x := fun h ↦ hwX (h ▸ hx)
    rw [Set.insert_sdiff_of_notMem X (Set.notMem_singleton_iff.mpr hwx), sSup_insert]
    have hsup_eq : a ⊔ (w ⊔ sSup (X \ {x})) = (a ⊔ sSup (X \ {x})) ⊔ w := by ac_rfl
    rw [hsup_eq]; set R := a ⊔ sSup (X \ {x})
    have hxRw_le : x ⊔ R ≤ a ⊔ sSup X := sup_le ((le_sSup hx).trans le_sup_right)
      (sup_le le_sup_left ((sSup_le_sSup Set.sdiff_subset).trans le_sup_right))
    have hw_xR : (x ⊔ R) ⊓ w = a := le_antisymm
      ((inf_le_inf_right w hxRw_le).trans ((inf_comm _ _).trans hdisj).le)
      (le_inf (le_sup_left.trans le_sup_right) haw.le)
    have hRw_xR : (R ⊔ w) ⊓ (x ⊔ R) = R := by
      rw [sup_inf_assoc_of_le w le_sup_right, inf_comm w (x ⊔ R), hw_xR]
      exact sup_eq_left.mpr le_sup_left
    have hassoc : (x ⊓ (x ⊔ R)) ⊓ (R ⊔ w) = x ⊓ ((R ⊔ w) ⊓ (x ⊔ R)) := by ac_rfl
    rw [congrArg (· ⊓ (R ⊔ w)) (inf_eq_left.mpr (le_sup_left : x ≤ x ⊔ R)).symm, hassoc, hRw_xR,
      hX.2 x hx]

/-- Every complemented weakly atomic interval in an idiom is semisimple. -/
theorem IsComplemented.isSemisimple_of_isWeaklyAtomic {α : Type*} [CompleteLattice α]
    [IsIdiom α] {I : NonemptyInterval α} (hcomp : IsComplemented I)
    (hwa : IsWeaklyAtomicInterval I) : IsSemisimple I := by
  let S : Set (Set α) :=
    {X : Set α | IsIndepOver I.fst X ∧ ∀ x ∈ X, I.fst ⋖ x ∧ x ≤ I.snd}
  obtain ⟨X, _, hXmax⟩ := zorn_subset_nonempty S (fun C hCS hchain _ ↦
    ⟨⋃₀ C, ⟨isIndepOver_sUnion_of_isChain (fun Y hYC ↦ (hCS hYC).1) hchain,
      fun x ⟨Y, hYC, hxY⟩ ↦ (hCS hYC).2 x hxY⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩)
    ∅ ⟨isIndepOver_empty I.fst, by simp⟩
  refine ⟨X, hXmax.prop.1, hXmax.prop.2, ?_⟩
  let s : α := I.fst ⊔ sSup X
  have hs_le : s ≤ I.snd := sup_le I.fst_le_snd (sSup_le fun x hx ↦ (hXmax.prop.2 x hx).2)
  rcases hs_le.eq_or_lt with heq | hlt
  · exact heq
  · obtain ⟨d, hdI, hsd_inf, hsd_sup⟩ := hcomp s ⟨le_sup_left, hs_le⟩
    have hd_gt : I.fst < d := lt_of_le_of_ne hdI.1 fun hfd ↦ hlt.ne <| by
      rw [← hsd_sup, ← hfd, sup_eq_left.mpr le_sup_left]
    obtain ⟨u, v, hfu, huv, hvd⟩ := hwa I.fst d le_rfl hd_gt hdI.2
    obtain ⟨w, hw, huw_inf, huw_sup⟩ :=
      (hcomp.of_le (I := mkInterval I.fst v (hfu.trans huv.le))
        ⟨le_rfl, hvd.trans hdI.2⟩) u ⟨hfu, huv.le⟩
    have hfw_cov : I.fst ⋖ w := huw_inf ▸ inf_covBy_of_covBy_sup_left (huw_sup.symm ▸ huv)
    have hwd : w ≤ d := hw.2.trans hvd
    have hw_disj : w ⊓ s = I.fst :=
      le_antisymm ((inf_le_inf_right s hwd).trans (by rw [inf_comm, hsd_inf]))
        (le_inf hw.1 le_sup_left)
    have hwX : w ∈ X := hXmax.eq_of_subset ⟨isIndepOver_insert hXmax.prop.1 hfw_cov.lt hw_disj,
      Set.forall_mem_insert.mpr ⟨⟨hfw_cov, hwd.trans hdI.2⟩, hXmax.prop.2⟩⟩
      (Set.subset_insert w X) ▸ Set.mem_insert w X
    exact (hfw_cov.ne' <| by
      rw [← inf_eq_left.mpr ((le_sSup hwX).trans le_sup_right), hw_disj]).elim

/-- A closed interval `I` in a complete lattice is finite-semisimple (`IsSemisimpleFinite I`) if
`I.snd` is the join over `I.fst` of a finite independent family of atoms `I.fst ⋖ u i ≤ I.snd`. -/
@[expose] def IsSemisimpleFinite {α : Type*} [CompleteLattice α] (I : NonemptyInterval α) : Prop :=
  ∃ (n : ℕ) (u : Fin n → α),
    IsIndepFamilyOver I.fst u ∧ (∀ i, I.fst ⋖ u i ∧ u i ≤ I.snd) ∧ I.fst ⊔ (⨆ i, u i) = I.snd

/-- Unfolding equation for `PaperLib.Idiom.IsSemisimpleFinite`. -/
theorem isSemisimpleFinite_def {α : Type*} [CompleteLattice α] (I : NonemptyInterval α) :
    IsSemisimpleFinite I = ∃ (n : ℕ) (u : Fin n → α),
      IsIndepFamilyOver I.fst u ∧ (∀ i, I.fst ⋖ u i ∧ u i ≤ I.snd) ∧
        I.fst ⊔ (⨆ i, u i) = I.snd := rfl

@[grind =]
lemma isSemisimpleFinite_iff {α : Type*} [CompleteLattice α] {I : NonemptyInterval α} :
    IsSemisimpleFinite I ↔ ∃ (n : ℕ) (u : Fin n → α),
      IsIndepFamilyOver I.fst u ∧ (∀ i, I.fst ⋖ u i ∧ u i ≤ I.snd) ∧
        I.fst ⊔ (⨆ i, u i) = I.snd := Iff.rfl

/-- Every finite-semisimple interval is semisimple. -/
theorem IsSemisimpleFinite.isSemisimple {α : Type*} [CompleteLattice α] {I : NonemptyInterval α}
    (h : IsSemisimpleFinite I) : IsSemisimple I := by
  obtain ⟨n, u, hind, hatom, hsup⟩ := h
  have hinj : Function.Injective u := fun i j hij ↦ by
    by_contra hne
    have hle : u i ≤ I.fst ⊔ ⨆ (k) (_ : k ≠ i), u k :=
      (hij ▸ le_iSup₂ (f := fun k (_ : k ≠ i) ↦ u k) j (Ne.symm hne)).trans le_sup_right
    exact (hatom i).1.ne' (by rw [← inf_eq_left.mpr hle, hind.2 i])
  refine ⟨Set.range u, ⟨?_, ?_⟩, ?_, by rwa [sSup_range]⟩
  · rintro _ ⟨i, rfl⟩; exact (hatom i).1.le
  · rintro _ ⟨i, rfl⟩
    have hdiff : Set.range u \ {u i} = u '' {j | j ≠ i} := Set.ext fun z ↦ by
      simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨j, hj⟩, hne⟩ ↦ ⟨j, fun h ↦ hne (hj ▸ congrArg u h), hj⟩,
        fun ⟨j, hji, hjz⟩ ↦ ⟨⟨j, hjz⟩, fun h ↦ hji (hinj (hjz.trans h))⟩⟩
    rw [hdiff, sSup_image]; exact hind.2 i
  · rintro _ ⟨i, rfl⟩; exact hatom i

/-- A closed interval `I` in a partial order is uniform (`IsUniform I`) if `I.fst < I.snd` and
every two strictly-above-`I.fst` elements of `I` contain a common strictly-above-`I.fst` element. -/
@[expose] def IsUniform {α : Type*} [PartialOrder α] (I : NonemptyInterval α) : Prop :=
  I.fst < I.snd ∧ ∀ x y, I.fst < x → x ≤ I.snd → I.fst < y → y ≤ I.snd →
    ∃ z, I.fst < z ∧ z ≤ x ∧ z ≤ y

/-- Unfolding equation for `PaperLib.Idiom.IsUniform`. -/
theorem isUniform_def {α : Type*} [PartialOrder α] (I : NonemptyInterval α) :
    IsUniform I = (I.fst < I.snd ∧ ∀ x y, I.fst < x → x ≤ I.snd → I.fst < y → y ≤ I.snd →
      ∃ z, I.fst < z ∧ z ≤ x ∧ z ≤ y) := rfl

@[grind =]
lemma isUniform_iff {α : Type*} [PartialOrder α] {I : NonemptyInterval α} :
    IsUniform I ↔ I.fst < I.snd ∧ ∀ x y, I.fst < x → x ≤ I.snd → I.fst < y → y ≤ I.snd →
      ∃ z, I.fst < z ∧ z ≤ x ∧ z ≤ y := Iff.rfl

/-- In a meet-semilattice, `IsUniform I` iff `I.fst < I.snd` and `I.fst < x ⊓ y` for all
`I.fst < x ≤ I.snd` and `I.fst < y ≤ I.snd`. -/
theorem isUniform_iff_lt_inf {α : Type*} [SemilatticeInf α] {I : NonemptyInterval α} :
    IsUniform I ↔
      I.fst < I.snd ∧ ∀ x y, I.fst < x → x ≤ I.snd → I.fst < y → y ≤ I.snd → I.fst < x ⊓ y :=
  and_congr_right' <| forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      ⟨fun ⟨_, hfz, hzx, hzy⟩ ↦ hfz.trans_le (le_inf hzx hzy),
        fun hlt ↦ ⟨x ⊓ y, hlt, inf_le_left, inf_le_right⟩⟩

/-- In a meet-semilattice, `IsUniform I` iff `I.fst < I.snd` and every `x` with `I.fst < x ≤ I.snd`
is essential in `[I.fst, I.snd]`. -/
theorem isUniform_iff_forall_isEssentialIn {α : Type*} [SemilatticeInf α]
    {I : NonemptyInterval α} :
    IsUniform I ↔
      I.fst < I.snd ∧ ∀ x, I.fst < x → x ≤ I.snd → IsEssentialInInterval I.fst I.snd x := by
  rw [isUniform_iff_lt_inf]
  refine and_congr_right' ⟨fun h x hx₁ hx₂ ↦ ⟨hx₁.le, hx₂, fun y hy₁ hy₂ hinf ↦ ?_⟩,
    fun h x y hx₁ hx₂ hy₁ hy₂ ↦ lt_of_le_of_ne (le_inf hx₁.le hy₁.le) fun heq ↦
      hy₁.ne' ((h x hx₁ hx₂).2.2 y hy₁.le hy₂ heq.symm)⟩
  exact hy₁.eq_or_lt.elim Eq.symm fun hy_lt ↦ absurd hinf (h x y hx₁ hx₂ hy_lt hy₂).ne'

/-- Every simple interval is uniform. -/
theorem IsSimple.isUniform {α : Type*} [PartialOrder α] {I : NonemptyInterval α}
    (h : IsSimple I) : IsUniform I :=
  ⟨h.lt, fun _ _ hx₁ hx₂ hy₁ hy₂ ↦
    ⟨I.snd, h.lt, ((h.wcovBy.eq_or_eq hx₁.le hx₂).resolve_left hx₁.ne').symm.le,
      ((h.wcovBy.eq_or_eq hy₁.le hy₂).resolve_left hy₁.ne').symm.le⟩⟩

/-- Any nontrivial subinterval sharing the bottom endpoint of a uniform interval is uniform. -/
theorem IsUniform.of_le_of_fst_eq {α : Type*} [PartialOrder α] {I J : NonemptyInterval α}
    (hJ : IsUniform J) (hIJ : I ≤ J) (hfst : I.fst = J.fst) (hlt : I.fst < I.snd) :
    IsUniform I :=
  ⟨hlt, fun x y hx₁ hx₂ hy₁ hy₂ ↦ by
    rw [hfst] at hx₁ hy₁ ⊢; exact hJ.2 x y hx₁ (hx₂.trans hIJ.2) hy₁ (hy₂.trans hIJ.2)⟩

/-- In a modular lattice, diamond-similar intervals are simultaneously uniform. -/
theorem IsSimilar.isUniform_iff {α : Type*} [Lattice α] [IsModularLattice α]
    {J I : NonemptyInterval α} (h : IsSimilar J I) : IsUniform J ↔ IsUniform I := by
  have haux : ∀ {A B : NonemptyInterval α}, IsSimilar A B → IsUniform A → IsUniform B := by
    intro A B hAB hA; rw [isUniform_iff_forall_isEssentialIn] at hA ⊢
    refine ⟨lt_of_le_of_ne B.fst_le_snd (mt hAB.symm.fst_eq_snd_iff.mp hA.1.ne),
      fun y hy₁ hy₂ ↦ ?_⟩
    obtain ⟨x, hx₁, hx₂, hsim, hess_iff⟩ :=
      hAB.symm.exists_bot_subinterval_isSimilar_and_isEssentialIn_iff hy₁.le hy₂
    exact hess_iff.mpr (hA.2 x (lt_of_le_of_ne hx₁ (mt hsim.fst_eq_snd_iff.mpr hy₁.ne)) hx₂)
  exact ⟨haux h, haux h.symm⟩

/-- The top interval `⊤ : NonemptyInterval (Submodule R M)` is uniform if and only if `M` is a
uniform `R`-module (`Module.IsUniform R M`). -/
theorem submodule_top_isUniform_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsUniform (⊤ : NonemptyInterval (Submodule R M)) ↔ Module.IsUniform R M := by
  rw [isUniform_iff_forall_isEssentialIn, Module.isUniform_iff]
  have hnt : ((⊤ : NonemptyInterval (Submodule R M)).fst <
      (⊤ : NonemptyInterval (Submodule R M)).snd) ↔ Nontrivial M := by
    change ((⊥ : Submodule R M) < ⊤) ↔ Nontrivial M
    rw [lt_iff_le_and_ne, and_iff_right bot_le, ne_eq,
      ← isEssentialInInterval_self_left_iff bot_le,
      submodule_isEssentialInInterval_bot_top_iff, TauCeti.isEssential_bot_iff,
      not_subsingleton_iff_nontrivial]
  exact and_congr hnt
    ⟨fun h I hI ↦
        submodule_isEssentialInInterval_bot_top_iff.mp (h I (bot_lt_iff_ne_bot.mpr hI) le_top),
      fun h _ hI _ ↦ submodule_isEssentialInInterval_bot_top_iff.mpr (h (bot_lt_iff_ne_bot.mp hI))⟩

/-- A complete lattice `α` has finite uniform (Goldie) dimension
(`PaperLib.Idiom.HasFiniteUniformDim α`) if there exists a finite `iSupIndep` family `u : Fin n → α`
of uniform lower intervals `[⊥, u i]` whose join `⨆ i, u i` is essential in `[⊥, ⊤]`. -/
@[expose] def HasFiniteUniformDim (α : Type*) [CompleteLattice α] : Prop :=
  ∃ (n : ℕ) (u : Fin n → α),
    iSupIndep u ∧ (∀ i, IsUniform (mkInterval ⊥ (u i) bot_le)) ∧
      IsEssentialInInterval ⊥ ⊤ (⨆ i, u i)

/-- Unfolding equation for `PaperLib.Idiom.HasFiniteUniformDim`. -/
theorem hasFiniteUniformDim_def (α : Type*) [CompleteLattice α] :
    HasFiniteUniformDim α = ∃ (n : ℕ) (u : Fin n → α),
      iSupIndep u ∧ (∀ i, IsUniform (mkInterval ⊥ (u i) bot_le)) ∧
        IsEssentialInInterval ⊥ ⊤ (⨆ i, u i) := rfl

@[grind =]
lemma hasFiniteUniformDim_iff {α : Type*} [CompleteLattice α] :
    HasFiniteUniformDim α ↔ ∃ (n : ℕ) (u : Fin n → α),
      iSupIndep u ∧ (∀ i, IsUniform (mkInterval ⊥ (u i) bot_le)) ∧
        IsEssentialInInterval ⊥ ⊤ (⨆ i, u i) := Iff.rfl

/-! ### Concrete non-vacuity and separation benchmark witnesses -/

/-- Concrete non-vacuity witness on `Submodule ℤ (ZMod 4)`: the unique proper nonzero ideal
`2ℤ / 4ℤ` is strictly between `⊥` and `⊤`, covers `⊥`, is essential in `[⊥, ⊤]`, and satisfies
`essentialInf ⊥ = atomSup ⊥`, making `Submodule ℤ (ZMod 4)` a uniform `(C₁)` Artinian idiom that is
not complemented. -/
theorem exists_essential_uniform_not_complemented_zmod_four :
    let N : Submodule ℤ (ZMod 4) := Submodule.span ℤ {(2 : ZMod 4)}
    ⊥ ⋖ N ∧ N < ⊤ ∧ IsEssentialInInterval (⊥ : Submodule ℤ (ZMod 4)) ⊤ N ∧
      essentialInf (⊥ : Submodule ℤ (ZMod 4)) = N ∧
      atomSup (⊥ : Submodule ℤ (ZMod 4)) = N ∧
      IsUniform (⊤ : NonemptyInterval (Submodule ℤ (ZMod 4))) ∧
      IsC1Lattice (Submodule ℤ (ZMod 4)) ∧
      ¬ IsComplemented (⊤ : NonemptyInterval (Submodule ℤ (ZMod 4))) := by
  intro N
  have h2_ne_0 : (2 : ZMod 4) ≠ 0 := by decide
  have h1_not_N : (1 : ZMod 4) ∉ N := by
    intro h1
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h1
    have hval : (k : ZMod 4) * 2 = 1 := by simpa [zsmul_eq_mul] using hk
    have hmul : ((k : ZMod 4) * 2) * 2 = 1 * 2 := congrArg (· * 2) hval
    have h22 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [mul_assoc, h22, mul_zero] at hmul
    exact absurd hmul (by decide)
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have hmem : (2 : ZMod 4) ∈ (⊥ : Submodule ℤ (ZMod 4)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    exact h2_ne_0 ((Submodule.mem_bot ℤ).mp hmem)
  have hN_lt_top : N < ⊤ := lt_of_le_of_ne le_top fun htop ↦ h1_not_N (htop ▸ Submodule.mem_top)
  have hclassify : ∀ K : Submodule ℤ (ZMod 4), K = ⊥ ∨ K = N ∨ K = ⊤ := fun K ↦ by
    by_cases h1 : (1 : ZMod 4) ∈ K
    · refine Or.inr (Or.inr (eq_top_iff.mpr fun x _ ↦ ?_))
      have hx : (x.val : ℤ) • (1 : ZMod 4) ∈ K := K.smul_mem x.val h1
      simpa using hx
    · have h3 : (3 : ZMod 4) ∉ K := fun h3K ↦ h1 <| by
        have h33 : (3 : ℤ) • (3 : ZMod 4) = 1 := by decide
        exact h33 ▸ K.smul_mem (3 : ℤ) h3K
      by_cases h2 : (2 : ZMod 4) ∈ K
      · refine Or.inr (Or.inl (le_antisymm (fun x hxK ↦ ?_)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h2))))
        fin_cases x
        · exact N.zero_mem
        · exact (h1 hxK).elim
        · exact Submodule.subset_span (Set.mem_singleton _)
        · exact (h3 hxK).elim
      · refine Or.inl (eq_bot_iff.mpr fun x hxK ↦ ?_)
        fin_cases x
        · exact Submodule.zero_mem ⊥
        · exact (h1 hxK).elim
        · exact (h2 hxK).elim
        · exact (h3 hxK).elim
  have hcov : (⊥ : Submodule ℤ (ZMod 4)) ⋖ N :=
    ⟨bot_lt_iff_ne_bot.mpr hN_ne_bot, fun K hK₁ hK₂ ↦ by
      rcases hclassify K with rfl | rfl | rfl
      · exact hK₁.ne rfl
      · exact hK₂.ne rfl
      · exact hK₂.not_ge le_top⟩
  have hess : IsEssentialInInterval (⊥ : Submodule ℤ (ZMod 4)) ⊤ N :=
    ⟨bot_le, le_top, fun K _ _ hinf ↦ by
      rcases hclassify K with rfl | rfl | rfl
      · rfl
      · exact (inf_idem N).symm.trans hinf
      · exact absurd ((inf_top_eq N).symm.trans hinf) hN_ne_bot⟩
  have hcbd : essentialInf (⊥ : Submodule ℤ (ZMod 4)) = N :=
    le_antisymm (essentialInf_le_of_isEssentialIn hess) <| le_sInf fun K hK ↦ by
      rcases hclassify K with rfl | rfl | rfl
      · exact absurd ((isEssentialInInterval_self_left_iff bot_le).mp hK) hN_lt_top.ne_bot.symm
      · exact le_rfl
      · exact le_top
  have hsoc : atomSup (⊥ : Submodule ℤ (ZMod 4)) = N :=
    (essentialInf_eq_atomSup (⊥ : Submodule ℤ (ZMod 4))).symm.trans hcbd
  have hunif : IsUniform (⊤ : NonemptyInterval (Submodule ℤ (ZMod 4))) := by
    rw [isUniform_iff_forall_isEssentialIn]
    refine ⟨(bot_lt_iff_ne_bot.mpr hN_ne_bot).trans hN_lt_top, fun K hK _ ↦ ?_⟩
    rcases hclassify K with rfl | rfl | rfl
    · exact (hK.ne rfl).elim
    · exact hess
    · exact isEssentialInInterval_self_right bot_le
  have hc1 : IsC1Lattice (Submodule ℤ (ZMod 4)) :=
    submodule_isC1Lattice_iff_isExtending.mpr Module.isExtending_int_zmod_four
  have hnot_comp : ¬ IsComplemented (⊤ : NonemptyInterval (Submodule ℤ (ZMod 4))) := fun hcomp ↦ by
    obtain ⟨Y, hY, hNY_inf, hNY_sup⟩ := hcomp N ⟨bot_le, le_top⟩
    have hY_bot : Y = ⊥ := hess.2.2 Y hY.1 hY.2 hNY_inf
    rw [hY_bot, sup_bot_eq] at hNY_sup
    exact hN_lt_top.ne hNY_sup
  exact ⟨hcov, hN_lt_top, hess, hcbd, hsoc, hunif, hc1, hnot_comp⟩

end PaperLib.Idiom
