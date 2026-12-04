module

public import PaperLib.Order.PartialOrder.ChoiceFunction.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Data.Fin.VecNotation

/-!
# Elementary Choice Functions, Compatibility, and Diamond Witnesses

This module develops Danilov's order-theoretic theory of elementary choice functions on preorders
and their compatibility with general choice functions under standard Lean axioms, building on
`PaperLib.Order.ChoiceFunction`:

1. **Initial-segment characterization of well-orders**: injectivity of `LowerSet.Iio` on linear
   orders (`PaperLib.LowerSet.Iio_injective`, `PaperLib.LowerSet.Iio_inj`) and the
   characterization `WellFoundedLT I` iff every proper lower set `V ≠ ⊤` has the form
   `LowerSet.Iio i` (`PaperLib.Order.wellFoundedLT_iff_forall_lowerSet_ne_top_eq_Iio` and its
   unique-witness variant
   `PaperLib.Order.wellFoundedLT_iff_forall_lowerSet_ne_top_existsUnique_Iio`).
2. **Elementary choice functions**: for a sequence `a : I → P` in a preorder `P`,
   `PaperLib.Order.ChoiceFunction.elementary a` maps each lower set `X` to
   `X ⊓ lowerClosure (a '' {j : I | ∀ l < j, a l ∉ X})`. For well-ordered `I`, we establish the
   first-index `WellFoundedLT.min` formulation (`elementary_apply_eq_of_exists`,
   `elementary_apply_eq_of_forall_notMem`, `elementary_apply_eq_dite`), empty and singleton
   specializations (`elementary_empty`, `elementary_unique`), order-isomorphism reindexing
   invariance (`elementary_comp_orderIso`), and the non-repeating first-occurrence reduction
   (`PaperLib.Order.ChoiceFunction.firstOccurIndex`,
   `PaperLib.Order.ChoiceFunction.firstOccurSeq`, `firstOccurSeq_injective`,
   `elementary_firstOccurSeq`).
3. **Conservativeness of elementary choice functions**: every
   `PaperLib.Order.ChoiceFunction.elementary a` is hereditary (`elementary_isHereditary`), and when
   `I` is well-ordered it satisfies outcast (`elementary_isOutcast`) and is conservative
   (`elementary_isConservative`).
4. **Compatibility, antichain sequences, and domination**: complementary filter ideals
   `PaperLib.Order.ChoiceFunction.seqComplFilter`, compatibility
   `PaperLib.Order.ChoiceFunction.Compatible`, antichain sequences
   `PaperLib.Order.ChoiceFunction.IsACSequence` (injectivity, antichain range, and
   self-compatibility of elementary choice functions of AC-sequences), and the domination theorem
   `PaperLib.Order.ChoiceFunction.elementary_le_of_compatible` showing `elementary a ≤ f` whenever
   `f` is hereditary and compatible with `a`.
5. **Diamond poset witnesses**: explicit witnesses on `Bool × Bool`
   (`PaperLib.Order.ChoiceFunction.diamondACSeq`,
   `PaperLib.Order.ChoiceFunction.diamondACSeqAlt`,
   `PaperLib.Order.ChoiceFunction.diamondOutcastCF`) proving that `elementary diamondACSeq` is
   conservative and non-constant, that its join with `elementary diamondACSeqAlt` is constant while
   their meet fails outcast, and that `Compatible` without heredity does not force
   `elementary a ≤ f`.

## Main definitions

- `PaperLib.Order.ChoiceFunction.elementary`,
  `PaperLib.Order.ChoiceFunction.firstOccurIndex`,
  `PaperLib.Order.ChoiceFunction.firstOccurSeq`,
  `PaperLib.Order.ChoiceFunction.seqComplFilter`,
  `PaperLib.Order.ChoiceFunction.Compatible`,
  `PaperLib.Order.ChoiceFunction.IsACSequence`
- `PaperLib.Order.ChoiceFunction.diamondACSeq`,
  `PaperLib.Order.ChoiceFunction.diamondACSeqAlt`,
  `PaperLib.Order.ChoiceFunction.diamondOutcastCF`

## Main results

- `PaperLib.LowerSet.Iio_injective`, `PaperLib.LowerSet.Iio_inj`,
  `PaperLib.Order.wellFoundedLT_iff_forall_lowerSet_ne_top_eq_Iio`,
  `PaperLib.Order.wellFoundedLT_iff_forall_lowerSet_ne_top_existsUnique_Iio`
- `PaperLib.Order.ChoiceFunction.elementary_def`,
  `PaperLib.Order.ChoiceFunction.elementary_apply`,
  `PaperLib.Order.ChoiceFunction.mem_elementary_iff`,
  `PaperLib.Order.ChoiceFunction.elementary_apply_eq_of_exists`,
  `PaperLib.Order.ChoiceFunction.elementary_apply_eq_of_forall_notMem`,
  `PaperLib.Order.ChoiceFunction.elementary_apply_eq_dite`,
  `PaperLib.Order.ChoiceFunction.elementary_empty`,
  `PaperLib.Order.ChoiceFunction.elementary_unique`,
  `PaperLib.Order.ChoiceFunction.elementary_comp_orderIso`,
  `PaperLib.Order.ChoiceFunction.firstOccurIndex_def`,
  `PaperLib.Order.ChoiceFunction.mem_firstOccurIndex_iff`,
  `PaperLib.Order.ChoiceFunction.firstOccurSeq_def`,
  `PaperLib.Order.ChoiceFunction.firstOccurSeq_apply`,
  `PaperLib.Order.ChoiceFunction.firstOccurSeq_injective`,
  `PaperLib.Order.ChoiceFunction.elementary_firstOccurSeq`
- `PaperLib.Order.ChoiceFunction.elementary_isHereditary`,
  `PaperLib.Order.ChoiceFunction.elementary_isOutcast`,
  `PaperLib.Order.ChoiceFunction.elementary_isConservative`
- `PaperLib.Order.ChoiceFunction.seqComplFilter_def`,
  `PaperLib.Order.ChoiceFunction.seqComplFilter_eq_compl_upperClosure_Iio`,
  `PaperLib.Order.ChoiceFunction.mem_seqComplFilter_iff`,
  `PaperLib.Order.ChoiceFunction.seqComplFilter_anti`,
  `PaperLib.Order.ChoiceFunction.seqComplFilter_eq_top_of_isBot`,
  `PaperLib.Order.ChoiceFunction.seqComplFilter_comp_orderIso`,
  `PaperLib.Order.ChoiceFunction.compatible_def`,
  `PaperLib.Order.ChoiceFunction.compatible_iff`,
  `PaperLib.Order.ChoiceFunction.Compatible.mem_choice`,
  `PaperLib.Order.ChoiceFunction.Compatible.injective`,
  `PaperLib.Order.ChoiceFunction.Compatible.comp_orderIso`,
  `PaperLib.Order.ChoiceFunction.Compatible.mono`,
  `PaperLib.Order.ChoiceFunction.isACSequence_def`,
  `PaperLib.Order.ChoiceFunction.isACSequence_iff`,
  `PaperLib.Order.ChoiceFunction.IsACSequence.not_le`,
  `PaperLib.Order.ChoiceFunction.IsACSequence.injective`,
  `PaperLib.Order.ChoiceFunction.IsACSequence.isAntichain_range`,
  `PaperLib.Order.ChoiceFunction.isACSequence_iff_injective_and_isAntichain_range`,
  `PaperLib.Order.ChoiceFunction.IsACSequence.mem_seqComplFilter`,
  `PaperLib.Order.ChoiceFunction.IsACSequence.mem_elementary_seqComplFilter`,
  `PaperLib.Order.ChoiceFunction.IsACSequence.compatible_elementary`,
  `PaperLib.Order.ChoiceFunction.elementary_le_of_compatible`
- `PaperLib.Order.ChoiceFunction.diamondACSeq_apply`,
  `PaperLib.Order.ChoiceFunction.diamondACSeqAlt_apply`,
  `PaperLib.Order.ChoiceFunction.isACSequence_diamondACSeq`,
  `PaperLib.Order.ChoiceFunction.isACSequence_diamondACSeqAlt`,
  `PaperLib.Order.ChoiceFunction.elementary_diamondACSeq_isConservative`,
  `PaperLib.Order.ChoiceFunction.compatible_elementary_diamondACSeq`,
  `PaperLib.Order.ChoiceFunction.elementary_diamondACSeq_ne_const`,
  `PaperLib.Order.ChoiceFunction.elementary_diamondACSeq_sup_alt`,
  `PaperLib.Order.ChoiceFunction.elementary_diamondACSeq_lt_const_offDiag`,
  `PaperLib.Order.ChoiceFunction.not_isOutcast_elementary_diamondACSeq_inf_alt`,
  `PaperLib.Order.ChoiceFunction.isArbitraryPathIndependent_diamondOutcastCF`,
  `PaperLib.Order.ChoiceFunction.isOutcast_diamondOutcastCF`,
  `PaperLib.Order.ChoiceFunction.compatible_diamondOutcastCF_diamondACSeq`,
  `PaperLib.Order.ChoiceFunction.not_isHereditary_diamondOutcastCF`,
  `PaperLib.Order.ChoiceFunction.not_elementary_diamondACSeq_le_diamondOutcastCF`

## References

- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, 2002 (ISBN 0-521-78451-4).
- E. Harzheim, *Ordered Sets*, Advances in Mathematics, Vol. 7, Springer, New York, 2005
  (`doi:10.1007/b104891`).
- V. I. Danilov, *Choice Functions on Posets*, Order, 2022
  (`doi:10.1007/s11083-022-09618-2`).
-/

public section

/-! ### Initial-Segment Characterization of Well-Orders -/

namespace PaperLib.LowerSet

section LinearOrder

variable {I : Type*} [LinearOrder I]

/-- On a linear order `I`, the strict principal lower set map `LowerSet.Iio` is injective. -/
theorem Iio_injective : Function.Injective (LowerSet.Iio : I → LowerSet I) := fun _ _ h ↦
  Set.Iio_injective (congr_arg ((↑) : LowerSet I → Set I) h)

/-- Injectivity equivalence for `LowerSet.Iio` on a linear order:
`LowerSet.Iio i = LowerSet.Iio j ↔ i = j`. -/
lemma Iio_inj {i j : I} : LowerSet.Iio i = LowerSet.Iio j ↔ i = j :=
  Iio_injective.eq_iff

end LinearOrder

end PaperLib.LowerSet

namespace PaperLib.Order

/-- A linear order `I` is well-ordered (`WellFoundedLT I`) if and only if every proper lower set
`V ≠ ⊤` has the form `LowerSet.Iio i` for some `i : I`. -/
theorem wellFoundedLT_iff_forall_lowerSet_ne_top_eq_Iio {I : Type*} [LinearOrder I] :
    WellFoundedLT I ↔ ∀ V : LowerSet I, V ≠ ⊤ → ∃ i : I, V = LowerSet.Iio i := by
  constructor
  · intro _ V hV
    rcases V.lower.eq_univ_or_Iio with htop | ⟨i, hi⟩
    · exact absurd (LowerSet.coe_eq_univ.mp htop) hV
    · exact ⟨i, SetLike.coe_injective hi⟩
  · intro h
    refine WellFounded.wellFounded_iff_has_min.mpr fun S hS ↦ ?_
    obtain ⟨s₀, hs₀⟩ := hS
    let V : LowerSet I :=
      ⟨{j : I | ∀ s ∈ S, j < s}, fun j k hjk hk s hs ↦ lt_of_le_of_lt hjk (hk s hs)⟩
    have hVne : V ≠ ⊤ := by
      intro hVtop
      have hs₀V : s₀ ∈ V := hVtop ▸ (LowerSet.mem_top : s₀ ∈ (⊤ : LowerSet I))
      exact lt_irrefl s₀ (hs₀V s₀ hs₀)
    obtain ⟨i, hi⟩ := h V hVne
    have hle : ∀ s ∈ S, i ≤ s := by
      intro s hs
      refine not_lt.mp fun hsi ↦ ?_
      have hsV : s ∈ V := hi ▸ (LowerSet.mem_Iio_iff.mpr hsi)
      exact lt_irrefl s (hsV s hs)
    have hiS : i ∈ S := by
      by_contra hi_not
      have hiV : i ∈ V := fun s hs ↦ lt_of_le_of_ne (hle s hs) fun h_eq ↦ hi_not (h_eq ▸ hs)
      rw [hi] at hiV
      exact lt_irrefl i (LowerSet.mem_Iio_iff.mp hiV)
    exact ⟨i, hiS, fun x hx ↦ not_lt.mpr (hle x hx)⟩

/-- Unique-index variant of the initial-segment characterization of well-orders: a linear order `I`
is well-ordered if and only if every proper lower set `V ≠ ⊤` equals `LowerSet.Iio i` for a
unique `i : I`. -/
theorem wellFoundedLT_iff_forall_lowerSet_ne_top_existsUnique_Iio {I : Type*} [LinearOrder I] :
    WellFoundedLT I ↔ ∀ V : LowerSet I, V ≠ ⊤ → ∃! i : I, V = LowerSet.Iio i := by
  rw [wellFoundedLT_iff_forall_lowerSet_ne_top_eq_Iio]
  refine ⟨fun h V hV ↦ ?_, fun h V hV ↦ (h V hV).exists⟩
  obtain ⟨i, rfl⟩ := h V hV
  exact ⟨i, rfl, fun j hj ↦ (LowerSet.Iio_injective hj).symm⟩

namespace ChoiceFunction

/-! ### Elementary Choice Functions -/

section Elementary

/-- The elementary choice function associated with a sequence `a : I → P` in a preorder `P`,
sending each lower set `X` to `X ⊓ lowerClosure (a '' {j : I | ∀ l < j, a l ∉ X})`. -/
@[expose]
def elementary {P I : Type*} [Preorder P] [LT I] (a : I → P) : ChoiceFunction P where
  toFun X := X ⊓ lowerClosure (a '' {j : I | ∀ l < j, a l ∉ X})
  choice_le' _ := inf_le_left

/-- Definitional presentation of `PaperLib.Order.ChoiceFunction.elementary`. -/
lemma elementary_def {P I : Type*} [Preorder P] [LT I] (a : I → P) :
    elementary a =
      ⟨fun X ↦ X ⊓ lowerClosure (a '' {j : I | ∀ l < j, a l ∉ X}), fun _ ↦ inf_le_left⟩ :=
  rfl

/-- Pointwise evaluation of `PaperLib.Order.ChoiceFunction.elementary`. -/
@[grind =]
lemma elementary_apply {P I : Type*} [Preorder P] [LT I] (a : I → P) (X : LowerSet P) :
    elementary a X = X ⊓ lowerClosure (a '' {j : I | ∀ l < j, a l ∉ X}) :=
  rfl

/-- Elementwise membership criterion for `elementary a X`: `x ∈ elementary a X` iff `x ∈ X` and
there exists `j : I` with `x ≤ a j` such that `a l ∉ X` for all `l < j`. -/
lemma mem_elementary_iff {P I : Type*} [Preorder P] [LT I] {a : I → P} {X : LowerSet P} {x : P} :
    x ∈ elementary a X ↔ x ∈ X ∧ ∃ j : I, x ≤ a j ∧ ∀ l < j, a l ∉ X := by
  simp only [elementary_apply, LowerSet.mem_inf_iff, mem_lowerClosure, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, ⟨_, ⟨j, hj, rfl⟩, hxj⟩⟩
    exact ⟨hx, j, hxj, hj⟩
  · rintro ⟨hx, j, hxj, hj⟩
    exact ⟨hx, a j, ⟨j, hj, rfl⟩, hxj⟩

/-- First-index evaluation of `elementary a X` when `{j : I | a j ∈ X}` is nonempty:
`elementary a X = X ⊓ lowerClosure (a '' Set.Iic (WellFoundedLT.min {j : I | a j ∈ X} h))`. -/
theorem elementary_apply_eq_of_exists {P I : Type*} [Preorder P] [LinearOrder I] [WellFoundedLT I]
    (a : I → P) {X : LowerSet P} (h : {j : I | a j ∈ X}.Nonempty) :
    elementary a X =
      X ⊓ lowerClosure (a '' Set.Iic (WellFoundedLT.min {j : I | a j ∈ X} h)) := by
  have hset : {j : I | ∀ l < j, a l ∉ X} = Set.Iic (WellFoundedLT.min {j : I | a j ∈ X} h) := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro hj
      exact not_lt.mp fun hlt ↦ hj _ hlt (WellFounded.min_mem _ {k : I | a k ∈ X} h)
    · intro hj l hl hal
      have hmin : WellFoundedLT.min {j : I | a j ∈ X} h ≤ l :=
        WellFoundedLT.min_le (s := {j : I | a j ∈ X}) hal
      exact (lt_of_le_of_lt hmin (lt_of_lt_of_le hl hj)).false
  rw [elementary_apply, hset]

/-- Evaluation of `elementary a X` when no term of `a` belongs to `X`:
`elementary a X = X ⊓ lowerClosure (Set.range a)`. -/
theorem elementary_apply_eq_of_forall_notMem {P I : Type*} [Preorder P] [LT I]
    (a : I → P) {X : LowerSet P} (h : ∀ j : I, a j ∉ X) :
    elementary a X = X ⊓ lowerClosure (Set.range a) := by
  have hset : {j : I | ∀ l < j, a l ∉ X} = Set.univ :=
    Set.eq_univ_of_forall fun _ l _ ↦ h l
  rw [elementary_apply, hset, Set.image_univ]

/-- Combined `dite` characterization of `elementary a X` splitting on whether `{j : I | a j ∈ X}`
is nonempty. -/
theorem elementary_apply_eq_dite {P I : Type*} [Preorder P] [LinearOrder I] [WellFoundedLT I]
    (a : I → P) (X : LowerSet P) [Decidable {j : I | a j ∈ X}.Nonempty] :
    elementary a X =
      if h : {j : I | a j ∈ X}.Nonempty then
        X ⊓ lowerClosure (a '' Set.Iic (WellFoundedLT.min {j : I | a j ∈ X} h))
      else
        X ⊓ lowerClosure (Set.range a) := by
  split_ifs with h
  · exact elementary_apply_eq_of_exists a h
  · exact elementary_apply_eq_of_forall_notMem a fun j hj ↦ h ⟨j, hj⟩

/-- On an empty index type `I`, every elementary choice function equals `⊥`. -/
@[simp]
theorem elementary_empty {P I : Type*} [Preorder P] [LT I] [IsEmpty I] (a : I → P) :
    elementary a = ⊥ := by
  ext X
  simp [elementary_apply, Set.eq_empty_of_isEmpty]

/-- On a singleton index type `[Unique I]`, `elementary a` equals the constant choice function of
the principal lower set `LowerSet.Iic (a default)`. -/
@[simp]
theorem elementary_unique {P I : Type*} [Preorder P] [Preorder I] [Unique I] (a : I → P) :
    elementary a = const (LowerSet.Iic (a default)) := by
  refine ChoiceFunction.ext fun X ↦ ?_
  have hset : {j : I | ∀ l < j, a l ∉ X} = {default} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun _ ↦ Unique.eq_default j, fun h l hl ↦ ?_⟩
    subst h
    rw [Unique.eq_default l] at hl
    exact (lt_irrefl _ hl).elim
  rw [elementary_apply, hset, Set.image_singleton, lowerClosure_singleton, const_apply, inf_comm]

/-- Reindexing a sequence along an order isomorphism `e : I' ≃o I` leaves the associated
elementary choice function unchanged. -/
theorem elementary_comp_orderIso {P I I' : Type*} [Preorder P] [Preorder I] [Preorder I']
    (a : I → P) (e : I' ≃o I) : elementary (a ∘ e) = elementary a := by
  refine ChoiceFunction.ext fun X ↦ ?_
  have him :
      (a ∘ e) '' {j' : I' | ∀ m < j', (a ∘ e) m ∉ X} = a '' {j : I | ∀ l < j, a l ∉ X} := by
    rw [Set.image_comp]
    congr 1
    ext j
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨j', hj', rfl⟩ l hl
      have hl' : e.symm l < j' := e.lt_iff_lt.mp (by simpa using hl)
      simpa using hj' (e.symm l) hl'
    · intro hj
      refine ⟨e.symm j, fun m hm ↦ ?_, e.apply_symm_apply j⟩
      exact hj (e m) (by simpa [e.lt_iff_lt] using e.lt_symm_apply.mp hm)
  rw [elementary_apply, elementary_apply, him]

/-! ### Non-Repeating First-Occurrence Reduction -/

/-- The subset of indices `i : I` at which the sequence `a : I → P` takes a value `a i` not
already appearing at any strictly smaller index `j < i`. -/
@[expose]
def firstOccurIndex {P I : Type*} [LT I] (a : I → P) : Set I :=
  {i : I | ∀ j < i, a j ≠ a i}

/-- Definitional presentation of `PaperLib.Order.ChoiceFunction.firstOccurIndex`. -/
lemma firstOccurIndex_def {P I : Type*} [LT I] (a : I → P) :
    firstOccurIndex a = {i : I | ∀ j < i, a j ≠ a i} :=
  rfl

/-- Membership characterization for `PaperLib.Order.ChoiceFunction.firstOccurIndex`. -/
lemma mem_firstOccurIndex_iff {P I : Type*} [LT I] {a : I → P} {i : I} :
    i ∈ firstOccurIndex a ↔ ∀ j < i, a j ≠ a i :=
  Iff.rfl

/-- The restriction of `a : I → P` to its first-occurrence indices `firstOccurIndex a`. -/
@[expose]
def firstOccurSeq {P I : Type*} [LT I] (a : I → P) : firstOccurIndex a → P :=
  fun i ↦ a i.1

/-- Definitional presentation of `PaperLib.Order.ChoiceFunction.firstOccurSeq`. -/
lemma firstOccurSeq_def {P I : Type*} [LT I] (a : I → P) :
    firstOccurSeq a = fun i : firstOccurIndex a ↦ a i.1 :=
  rfl

/-- Pointwise evaluation of `PaperLib.Order.ChoiceFunction.firstOccurSeq`. -/
@[grind =]
lemma firstOccurSeq_apply {P I : Type*} [LT I] (a : I → P) (i : firstOccurIndex a) :
    firstOccurSeq a i = a i.1 :=
  rfl

/-- The first-occurrence subsequence `firstOccurSeq a` is injective (non-repeating). -/
theorem firstOccurSeq_injective {P I : Type*} [LinearOrder I] (a : I → P) :
    Function.Injective (firstOccurSeq a) := by
  intro i₁ i₂ hij
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · exact ((mem_firstOccurIndex_iff.mp i₂.2) i₁.1 hlt hij).elim
  · exact Subtype.ext heq
  · exact ((mem_firstOccurIndex_iff.mp i₁.2) i₂.1 hgt hij.symm).elim

/-- Restricting a well-ordered sequence `a : I → P` to its non-repeating first-occurrence
subsequence `firstOccurSeq a` yields the same elementary choice function. -/
theorem elementary_firstOccurSeq {P I : Type*} [Preorder P] [LinearOrder I] [WellFoundedLT I]
    (a : I → P) : elementary (firstOccurSeq a) = elementary a := by
  refine ChoiceFunction.ext fun X ↦ ?_
  have him :
      firstOccurSeq a '' {i : firstOccurIndex a | ∀ l < i, firstOccurSeq a l ∉ X} =
        a '' {i : I | ∀ l < i, a l ∉ X} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, firstOccurSeq_apply]
    constructor
    · rintro ⟨⟨i, _⟩, hi, rfl⟩
      refine ⟨i, fun l hl ↦ ?_, rfl⟩
      let S : Set I := {k : I | a k = a l}
      let l₀ : I := WellFoundedLT.min S ⟨l, rfl⟩
      have hl₀_mem : a l₀ = a l := WellFounded.min_mem _ S ⟨l, rfl⟩
      have hl₀_le : l₀ ≤ l := WellFoundedLT.min_le (by simp [S])
      have hl₀_idx : l₀ ∈ firstOccurIndex a := by
        intro j hj hjl
        have hj_mem : j ∈ S := hjl.trans hl₀_mem
        exact (lt_of_lt_of_le hj (WellFoundedLT.min_le hj_mem)).false
      have hl₀_lt : (⟨l₀, hl₀_idx⟩ : firstOccurIndex a) < ⟨i, ‹_›⟩ :=
        Subtype.mk_lt_mk.mpr (lt_of_le_of_lt hl₀_le hl)
      simpa [hl₀_mem] using hi ⟨l₀, hl₀_idx⟩ hl₀_lt
    · rintro ⟨i, hi, rfl⟩
      let S : Set I := {k : I | a k = a i}
      let i₀ : I := WellFoundedLT.min S ⟨i, rfl⟩
      have hi₀_mem : a i₀ = a i := WellFounded.min_mem _ S ⟨i, rfl⟩
      have hi₀_le : i₀ ≤ i := WellFoundedLT.min_le (by simp [S])
      have hi₀_idx : i₀ ∈ firstOccurIndex a := by
        intro j hj hji
        have hj_mem : j ∈ S := hji.trans hi₀_mem
        exact (lt_of_lt_of_le hj (WellFoundedLT.min_le hj_mem)).false
      refine ⟨⟨i₀, hi₀_idx⟩, fun l hl ↦ ?_, hi₀_mem⟩
      exact hi l.1 (lt_of_lt_of_le (Subtype.coe_lt_coe.mp hl) hi₀_le)
  rw [elementary_apply, elementary_apply, him]

/-! ### Conservativeness of Elementary Choice Functions -/

/-- Every elementary choice function `elementary a` is hereditary. -/
theorem elementary_isHereditary {P I : Type*} [Preorder P] [LT I] (a : I → P) :
    (elementary a).IsHereditary := by
  refine isHereditary_iff.mpr fun A B hAB x ⟨hxB, hxA⟩ ↦ ?_
  obtain ⟨_, j, hxj, hnotB⟩ := mem_elementary_iff.mp hxB
  exact mem_elementary_iff.mpr ⟨hxA, j, hxj, fun l hl hA ↦ hnotB l hl (hAB hA)⟩

/-- Every elementary choice function `elementary a` indexed by a well-order satisfies the outcast
property. -/
theorem elementary_isOutcast {P I : Type*} [Preorder P] [LinearOrder I] [WellFoundedLT I]
    (a : I → P) : (elementary a).IsOutcast := by
  refine isOutcast_iff.mpr fun A B hB hAB ↦ le_antisymm ?_ ?_
  · intro y hyA
    obtain ⟨hyA', j, hyj, hnotA⟩ := mem_elementary_iff.mp hyA
    refine mem_elementary_iff.mpr ⟨hAB hyA', j, hyj, fun l hl hlB ↦ ?_⟩
    let S : Set I := {m : I | m < j ∧ a m ∈ B}
    let l₀ : I := WellFoundedLT.min S ⟨l, hl, hlB⟩
    obtain ⟨hl₀_lt, hl₀B⟩ := WellFounded.min_mem _ S ⟨l, hl, hlB⟩
    have hl₀_elem : a l₀ ∈ elementary a B := by
      refine mem_elementary_iff.mpr ⟨hl₀B, l₀, le_rfl, fun m hm hmB ↦ ?_⟩
      have hmS : m ∈ S := ⟨hm.trans hl₀_lt, hmB⟩
      exact (lt_of_lt_of_le hm (WellFoundedLT.min_le hmS)).false
    exact hnotA l₀ hl₀_lt (hB hl₀_elem)
  · have hher := (elementary_isHereditary a).inf_le hAB
    rwa [inf_eq_left.mpr hB] at hher

/-- Every elementary choice function `elementary a` indexed by a well-order is conservative
(hereditary and outcast). -/
theorem elementary_isConservative {P I : Type*} [Preorder P] [LinearOrder I] [WellFoundedLT I]
    (a : I → P) : (elementary a).IsConservative :=
  isConservative_iff.mpr ⟨elementary_isHereditary a, elementary_isOutcast a⟩

end Elementary

/-! ### Complementary Filter Ideals, Compatibility, and Antichain Sequences -/

section Compatibility

/-- The complementary filter ideal `B_i = P \ ↑{a_j | j < i}` of a sequence `a : I → P` at
index `i : I`. -/
@[expose]
def seqComplFilter {P I : Type*} [Preorder P] [LT I] (a : I → P) (i : I) : LowerSet P :=
  (upperClosure (a '' {j : I | j < i})).compl

/-- Definitional presentation of `PaperLib.Order.ChoiceFunction.seqComplFilter`. -/
lemma seqComplFilter_def {P I : Type*} [Preorder P] [LT I] (a : I → P) (i : I) :
    seqComplFilter a i = (upperClosure (a '' {j : I | j < i})).compl :=
  rfl

/-- When `I` is a preorder, `seqComplFilter a i` equals `(upperClosure (a '' Set.Iio i)).compl`.
-/
lemma seqComplFilter_eq_compl_upperClosure_Iio {P I : Type*} [Preorder P] [Preorder I]
    (a : I → P) (i : I) : seqComplFilter a i = (upperClosure (a '' Set.Iio i)).compl :=
  rfl

/-- Elementwise membership criterion for `seqComplFilter a i`:
`x ∈ seqComplFilter a i ↔ ∀ j < i, ¬ a j ≤ x`. -/
lemma mem_seqComplFilter_iff {P I : Type*} [Preorder P] [LT I] {a : I → P} {i : I} {x : P} :
    x ∈ seqComplFilter a i ↔ ∀ j < i, ¬ a j ≤ x := by
  simp [seqComplFilter_def, UpperSet.mem_compl_iff, mem_upperClosure]

/-- `seqComplFilter a` is antitone in the index `i`. -/
theorem seqComplFilter_anti {P I : Type*} [Preorder P] [Preorder I] (a : I → P) :
    Antitone (seqComplFilter a) := by
  intro i₁ i₂ h x hx
  refine mem_seqComplFilter_iff.mpr fun j hj ↦ ?_
  exact mem_seqComplFilter_iff.mp hx j (lt_of_lt_of_le hj h)

/-- At a bottom element `i` (`IsBot i`), `seqComplFilter a i = ⊤`. -/
@[simp]
theorem seqComplFilter_eq_top_of_isBot {P I : Type*} [Preorder P] [Preorder I]
    (a : I → P) {i : I} (hi : IsBot i) : seqComplFilter a i = ⊤ := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_seqComplFilter_iff, LowerSet.mem_top, iff_true]
  exact fun j hj _ ↦ (hi j).not_gt hj

/-- Reindexing along an order isomorphism `e : I' ≃o I` preserves `seqComplFilter`. -/
@[simp]
lemma seqComplFilter_comp_orderIso {P I I' : Type*} [Preorder P] [Preorder I] [Preorder I']
    (a : I → P) (e : I' ≃o I) (i' : I') :
    seqComplFilter (a ∘ e) i' = seqComplFilter a (e i') := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_seqComplFilter_iff, Function.comp_apply]
  constructor
  · intro h j hj
    simpa using h (e.symm j) (e.symm_apply_lt.mpr hj)
  · intro h j' hj'
    exact h (e j') (e.lt_iff_lt.mpr hj')

/-- A sequence `a : I → P` is *compatible* with a choice function `f : ChoiceFunction P` if
`a i ∈ f (seqComplFilter a i)` for every `i : I`. -/
@[expose]
def Compatible {P I : Type*} [Preorder P] [LT I] (f : ChoiceFunction P) (a : I → P) : Prop :=
  ∀ i : I, a i ∈ f (seqComplFilter a i)

/-- Definitional presentation of `PaperLib.Order.ChoiceFunction.Compatible`. -/
lemma compatible_def {P I : Type*} [Preorder P] [LT I] (f : ChoiceFunction P) (a : I → P) :
    Compatible f a = ∀ i : I, a i ∈ f (seqComplFilter a i) :=
  rfl

/-- Characterization of `PaperLib.Order.ChoiceFunction.Compatible`. -/
lemma compatible_iff {P I : Type*} [Preorder P] [LT I] {f : ChoiceFunction P} {a : I → P} :
    Compatible f a ↔ ∀ i : I, a i ∈ f (seqComplFilter a i) :=
  Iff.rfl

/-- Projection from `Compatible f a`: `a i ∈ f (seqComplFilter a i)` for each `i`. -/
lemma Compatible.mem_choice {P I : Type*} [Preorder P] [LT I] {f : ChoiceFunction P} {a : I → P}
    (h : Compatible f a) (i : I) : a i ∈ f (seqComplFilter a i) :=
  h i

/-- Any linearly indexed sequence compatible with a choice function is injective. -/
theorem Compatible.injective {P I : Type*} [Preorder P] [LinearOrder I] {f : ChoiceFunction P}
    {a : I → P} (h : Compatible f a) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hmem : a j ∈ seqComplFilter a j := f.mem_of_mem_choice (h.mem_choice j)
    exact ((mem_seqComplFilter_iff.mp hmem i hlt) (hij ▸ le_rfl)).elim
  · rfl
  · have hmem : a i ∈ seqComplFilter a i := f.mem_of_mem_choice (h.mem_choice i)
    exact ((mem_seqComplFilter_iff.mp hmem j hgt) (hij ▸ le_rfl)).elim

/-- Compatibility is preserved under reindexing along an order isomorphism `e : I' ≃o I`. -/
theorem Compatible.comp_orderIso {P I I' : Type*} [Preorder P] [Preorder I] [Preorder I']
    {f : ChoiceFunction P} {a : I → P} (h : Compatible f a) (e : I' ≃o I) :
    Compatible f (a ∘ e) := by
  intro i'
  rw [Function.comp_apply, seqComplFilter_comp_orderIso]
  exact h.mem_choice (e i')

/-- Compatibility is monotone in the choice function: if `Compatible f a` and `f ≤ g`, then
`Compatible g a`. -/
theorem Compatible.mono {P I : Type*} [Preorder P] [LT I] {f g : ChoiceFunction P} {a : I → P}
    (hf : Compatible f a) (hfg : f ≤ g) : Compatible g a :=
  fun i ↦ le_iff.mp hfg (seqComplFilter a i) (hf.mem_choice i)

/-- A sequence `a : I → P` is an *antichain sequence* (AC-sequence) if `¬ a i ≤ a j` for all
distinct `i ≠ j` in `I`. -/
@[expose]
def IsACSequence {P I : Type*} [LE P] (a : I → P) : Prop :=
  Pairwise fun i j ↦ ¬ a i ≤ a j

/-- Definitional presentation of `PaperLib.Order.ChoiceFunction.IsACSequence`. -/
lemma isACSequence_def {P I : Type*} [LE P] (a : I → P) :
    IsACSequence a = Pairwise fun i j ↦ ¬ a i ≤ a j :=
  rfl

/-- Characterization of `PaperLib.Order.ChoiceFunction.IsACSequence`. -/
lemma isACSequence_iff {P I : Type*} [LE P] {a : I → P} :
    IsACSequence a ↔ ∀ ⦃i j : I⦄, i ≠ j → ¬ a i ≤ a j :=
  Iff.rfl

/-- Distinct indices in an AC-sequence satisfy `¬ a i ≤ a j`. -/
lemma IsACSequence.not_le {P I : Type*} [LE P] {a : I → P} (ha : IsACSequence a) {i j : I}
    (hij : i ≠ j) : ¬ a i ≤ a j :=
  ha hij

/-- Every AC-sequence in a preorder is injective. -/
theorem IsACSequence.injective {P I : Type*} [Preorder P] {a : I → P} (ha : IsACSequence a) :
    Function.Injective a := fun i j hij ↦ by
  by_contra hne
  exact ha.not_le hne (hij ▸ le_rfl)

/-- The range of an AC-sequence is an antichain under `≤`. -/
theorem IsACSequence.isAntichain_range {P I : Type*} [LE P] {a : I → P} (ha : IsACSequence a) :
    IsAntichain (· ≤ ·) (Set.range a) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact ha.not_le (ne_of_apply_ne a hne)

/-- In a preorder, `a` is an AC-sequence if and only if `a` is injective and `Set.range a` is an
antichain. -/
theorem isACSequence_iff_injective_and_isAntichain_range {P I : Type*} [Preorder P]
    {a : I → P} : IsACSequence a ↔ Function.Injective a ∧ IsAntichain (· ≤ ·) (Set.range a) := by
  refine ⟨fun ha ↦ ⟨ha.injective, ha.isAntichain_range⟩, fun ⟨hinj, hant⟩ i j hij ↦ ?_⟩
  exact hant (Set.mem_range_self i) (Set.mem_range_self j) (hinj.ne hij)

/-- Every term `a i` of an AC-sequence belongs to its own complementary filter ideal
`seqComplFilter a i`. -/
theorem IsACSequence.mem_seqComplFilter {P I : Type*} [Preorder P] [Preorder I] {a : I → P}
    (ha : IsACSequence a) (i : I) : a i ∈ seqComplFilter a i :=
  mem_seqComplFilter_iff.mpr fun _ hj ↦ ha.not_le hj.ne

/-- Every term `a i` of an AC-sequence belongs to `elementary a (seqComplFilter a i)`. -/
theorem IsACSequence.mem_elementary_seqComplFilter {P I : Type*} [Preorder P] [Preorder I]
    {a : I → P} (ha : IsACSequence a) (i : I) :
    a i ∈ elementary a (seqComplFilter a i) := by
  refine mem_elementary_iff.mpr ⟨ha.mem_seqComplFilter i, i, le_rfl, fun l hl hm ↦ ?_⟩
  exact mem_seqComplFilter_iff.mp hm l hl le_rfl

/-- Every AC-sequence `a` on a preorder is compatible with its own elementary choice function
`elementary a`. -/
theorem IsACSequence.compatible_elementary {P I : Type*} [Preorder P] [Preorder I]
    {a : I → P} (ha : IsACSequence a) : Compatible (elementary a) a :=
  ha.mem_elementary_seqComplFilter

end Compatibility

/-! ### Domination by Hereditary Compatible Choice Functions -/

section Domination

/-- If `f : ChoiceFunction P` is hereditary and compatible with a sequence `a : I → P`, then
`elementary a ≤ f`. -/
theorem elementary_le_of_compatible {P I : Type*} [Preorder P] [LT I]
    {f : ChoiceFunction P} {a : I → P} (hf : f.IsHereditary) (hfa : Compatible f a) :
    elementary a ≤ f := by
  refine le_iff.mpr fun X x hx ↦ ?_
  obtain ⟨hxX, j, hxj, hnot⟩ := mem_elementary_iff.mp hx
  have hXB : X ≤ seqComplFilter a j := fun y hyX ↦
    mem_seqComplFilter_iff.mpr fun l hl hle ↦ hnot l hl (X.lower hle hyX)
  have hxB : x ∈ f (seqComplFilter a j) := (f (seqComplFilter a j)).lower hxj (hfa.mem_choice j)
  exact hf.mem_of_mem_of_le hXB hxB hxX

end Domination

/-! ### Diamond Poset Witnesses on `Bool × Bool` -/

section Witnesses

/-- Primary antichain sequence `((true, false), (false, true))` in the four-element diamond
poset `Bool × Bool`. -/
def diamondACSeq : Fin 2 → Bool × Bool :=
  ![(true, false), (false, true)]

/-- Pointwise evaluation of `PaperLib.Order.ChoiceFunction.diamondACSeq`. -/
lemma diamondACSeq_apply (i : Fin 2) :
    diamondACSeq i = if i = 0 then (true, false) else (false, true) := by
  match i with
  | 0 => decide
  | 1 => decide

/-- Swapped antichain sequence `((false, true), (true, false))` in `Bool × Bool`. -/
def diamondACSeqAlt : Fin 2 → Bool × Bool :=
  ![(false, true), (true, false)]

/-- Pointwise evaluation of `PaperLib.Order.ChoiceFunction.diamondACSeqAlt`. -/
lemma diamondACSeqAlt_apply (i : Fin 2) :
    diamondACSeqAlt i = if i = 0 then (false, true) else (true, false) := by
  match i with
  | 0 => decide
  | 1 => decide

/-- Evaluation of `diamondACSeq` at index `0`. -/
@[simp]
lemma diamondACSeq_zero : diamondACSeq 0 = (true, false) := by
  decide

/-- Evaluation of `diamondACSeq` at index `1`. -/
@[simp]
lemma diamondACSeq_one : diamondACSeq 1 = (false, true) := by
  decide

/-- Evaluation of `diamondACSeqAlt` at index `0`. -/
@[simp]
lemma diamondACSeqAlt_zero : diamondACSeqAlt 0 = (false, true) := by
  decide

/-- Evaluation of `diamondACSeqAlt` at index `1`. -/
@[simp]
lemma diamondACSeqAlt_one : diamondACSeqAlt 1 = (true, false) := by
  decide

/-- `diamondACSeq` is an antichain sequence in `Bool × Bool`. -/
theorem isACSequence_diamondACSeq : IsACSequence diamondACSeq := by
  intro i j hij
  match i, j with
  | 0, 0 => exact (hij rfl).elim
  | 0, 1 => decide
  | 1, 0 => decide
  | 1, 1 => exact (hij rfl).elim

/-- `diamondACSeqAlt` is an antichain sequence in `Bool × Bool`. -/
theorem isACSequence_diamondACSeqAlt : IsACSequence diamondACSeqAlt := by
  intro i j hij
  match i, j with
  | 0, 0 => exact (hij rfl).elim
  | 0, 1 => decide
  | 1, 0 => decide
  | 1, 1 => exact (hij rfl).elim

/-- `elementary diamondACSeq` is a conservative choice function on `Bool × Bool`. -/
theorem elementary_diamondACSeq_isConservative : (elementary diamondACSeq).IsConservative :=
  elementary_isConservative diamondACSeq

/-- `diamondACSeq` is compatible with `elementary diamondACSeq`. -/
theorem compatible_elementary_diamondACSeq : Compatible (elementary diamondACSeq) diamondACSeq :=
  isACSequence_diamondACSeq.compatible_elementary

private lemma elementary_diamondACSeq_top :
    elementary diamondACSeq ⊤ = LowerSet.Iic (true, false) := by
  have h0 : {j : Fin 2 | diamondACSeq j ∈ (⊤ : LowerSet (Bool × Bool))}.Nonempty :=
    ⟨0, LowerSet.mem_top⟩
  rw [elementary_apply_eq_of_exists diamondACSeq h0]
  have hmin :
      WellFoundedLT.min {j : Fin 2 | diamondACSeq j ∈ (⊤ : LowerSet (Bool × Bool))} h0 = 0 :=
    le_antisymm (WellFoundedLT.min_le LowerSet.mem_top) (Fin.zero_le _)
  rw [hmin, top_inf_eq]
  ext p
  simp

private lemma elementary_diamondACSeq_Iic_false_true :
    elementary diamondACSeq (LowerSet.Iic (false, true)) = LowerSet.Iic (false, true) := by
  refine le_antisymm ((elementary diamondACSeq).choice_le _) fun p hp ↦ ?_
  refine mem_elementary_iff.mpr ⟨hp, 1, LowerSet.mem_Iic_iff.mp hp, fun l hl ↦ ?_⟩
  have hl0 : l = 0 := by omega
  subst hl0
  simp only [diamondACSeq_zero, LowerSet.mem_Iic_iff]
  decide

private lemma elementary_diamondACSeq_Iic_true_false :
    elementary diamondACSeq (LowerSet.Iic (true, false)) = LowerSet.Iic (true, false) := by
  refine le_antisymm ((elementary diamondACSeq).choice_le _) fun p hp ↦ ?_
  exact mem_elementary_iff.mpr
    ⟨hp, 0, LowerSet.mem_Iic_iff.mp hp, fun l hl ↦ (Fin.not_lt_zero l hl).elim⟩

private lemma elementary_diamondACSeqAlt_Iic_true_false :
    elementary diamondACSeqAlt (LowerSet.Iic (true, false)) = LowerSet.Iic (true, false) := by
  refine le_antisymm ((elementary diamondACSeqAlt).choice_le _) fun p hp ↦ ?_
  refine mem_elementary_iff.mpr ⟨hp, 1, LowerSet.mem_Iic_iff.mp hp, fun l hl ↦ ?_⟩
  have hl0 : l = 0 := by omega
  subst hl0
  simp only [diamondACSeqAlt_zero, LowerSet.mem_Iic_iff]
  decide

private lemma elementary_diamondACSeq_offDiag :
    elementary diamondACSeq (lowerClosure ({(true, false), (false, true)} : Set (Bool × Bool))) =
      LowerSet.Iic (true, false) := by
  let B : LowerSet (Bool × Bool) := lowerClosure {(true, false), (false, true)}
  have h0B : (0 : Fin 2) ∈ {j : Fin 2 | diamondACSeq j ∈ B} :=
    subset_lowerClosure (Or.inl rfl)
  have hB : {j : Fin 2 | diamondACSeq j ∈ B}.Nonempty := ⟨0, h0B⟩
  rw [elementary_apply_eq_of_exists diamondACSeq hB]
  have hmin : WellFoundedLT.min {j : Fin 2 | diamondACSeq j ∈ B} hB = 0 :=
    le_antisymm (WellFoundedLT.min_le h0B) (Fin.zero_le _)
  rw [hmin]
  refine SetLike.ext fun p ↦ ?_
  simp only [B, LowerSet.mem_inf_iff, mem_lowerClosure, Set.mem_image, Set.mem_Iic,
    Set.mem_insert_iff, Set.mem_singleton_iff, LowerSet.mem_Iic_iff]
  constructor
  · rintro ⟨_, _, ⟨j, hj, rfl⟩, hjp⟩
    have hj0 : j = 0 := Fin.le_zero_iff.mp hj
    subst hj0
    exact hjp
  · intro hp
    exact ⟨⟨(true, false), Or.inl rfl, hp⟩, ⟨(true, false), ⟨0, le_rfl, rfl⟩, hp⟩⟩

private lemma elementary_diamondACSeqAlt_offDiag :
    elementary diamondACSeqAlt
        (lowerClosure ({(true, false), (false, true)} : Set (Bool × Bool))) =
      LowerSet.Iic (false, true) := by
  let B : LowerSet (Bool × Bool) := lowerClosure {(true, false), (false, true)}
  have h0B : (0 : Fin 2) ∈ {j : Fin 2 | diamondACSeqAlt j ∈ B} :=
    subset_lowerClosure (Or.inr rfl)
  have hB : {j : Fin 2 | diamondACSeqAlt j ∈ B}.Nonempty := ⟨0, h0B⟩
  rw [elementary_apply_eq_of_exists diamondACSeqAlt hB]
  have hmin : WellFoundedLT.min {j : Fin 2 | diamondACSeqAlt j ∈ B} hB = 0 :=
    le_antisymm (WellFoundedLT.min_le h0B) (Fin.zero_le _)
  rw [hmin]
  refine SetLike.ext fun p ↦ ?_
  simp only [B, LowerSet.mem_inf_iff, mem_lowerClosure, Set.mem_image, Set.mem_Iic,
    Set.mem_insert_iff, Set.mem_singleton_iff, LowerSet.mem_Iic_iff]
  constructor
  · rintro ⟨_, _, ⟨j, hj, rfl⟩, hjp⟩
    have hj0 : j = 0 := Fin.le_zero_iff.mp hj
    subst hj0
    exact hjp
  · intro hp
    exact ⟨⟨(false, true), Or.inr rfl, hp⟩, ⟨(false, true), ⟨0, le_rfl, rfl⟩, hp⟩⟩

/-- `elementary diamondACSeq` is not equal to any constant choice function `const L`. -/
theorem elementary_diamondACSeq_ne_const :
    ∀ L : LowerSet (Bool × Bool), elementary diamondACSeq ≠ const L := by
  intro L hL
  have htop : L = LowerSet.Iic (true, false) := by
    have h1 := DFunLike.congr_fun hL ⊤
    rw [elementary_diamondACSeq_top, const_apply, inf_top_eq] at h1
    exact h1.symm
  subst htop
  have h2 := DFunLike.congr_fun hL (LowerSet.Iic (false, true))
  rw [elementary_diamondACSeq_Iic_false_true, const_apply] at h2
  have hmem : (false, true) ∈ LowerSet.Iic (true, false) ⊓ LowerSet.Iic (false, true) := by
    rw [← h2]
    exact LowerSet.mem_Iic_iff.mpr le_rfl
  exact absurd (LowerSet.mem_Iic_iff.mp hmem.1) (by decide)

/-- The join `elementary diamondACSeq ⊔ elementary diamondACSeqAlt` equals the constant choice
function of `lowerClosure {(true, false), (false, true)}`. -/
theorem elementary_diamondACSeq_sup_alt :
    elementary diamondACSeq ⊔ elementary diamondACSeqAlt =
      const (lowerClosure ({(true, false), (false, true)} : Set (Bool × Bool))) := by
  refine ChoiceFunction.ext fun X ↦ SetLike.ext fun p ↦ ?_
  simp only [sup_apply, LowerSet.mem_sup_iff, mem_elementary_iff, const_apply, LowerSet.mem_inf_iff,
    mem_lowerClosure, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hx, j, hp, _⟩ | ⟨hx, j, hp, _⟩)
    · match j with
      | 0 => exact ⟨⟨(true, false), Or.inl rfl, hp⟩, hx⟩
      | 1 => exact ⟨⟨(false, true), Or.inr rfl, hp⟩, hx⟩
    · match j with
      | 0 => exact ⟨⟨(false, true), Or.inr rfl, hp⟩, hx⟩
      | 1 => exact ⟨⟨(true, false), Or.inl rfl, hp⟩, hx⟩
  · rintro ⟨⟨_, (rfl | rfl), hp⟩, hx⟩
    · exact Or.inl ⟨hx, 0, hp, fun l hl ↦ (Fin.not_lt_zero l hl).elim⟩
    · exact Or.inr ⟨hx, 0, hp, fun l hl ↦ (Fin.not_lt_zero l hl).elim⟩

/-- `elementary diamondACSeq` lies strictly below the constant choice function
`const (lowerClosure {(true, false), (false, true)})`. -/
theorem elementary_diamondACSeq_lt_const_offDiag :
    elementary diamondACSeq <
      const (lowerClosure ({(true, false), (false, true)} : Set (Bool × Bool))) :=
  lt_of_le_of_ne (elementary_diamondACSeq_sup_alt ▸ le_sup_left)
    (elementary_diamondACSeq_ne_const _)

/-- The meet `elementary diamondACSeq ⊓ elementary diamondACSeqAlt` fails the outcast property,
showing that pointwise meets of conservative choice functions need not be conservative. -/
theorem not_isOutcast_elementary_diamondACSeq_inf_alt :
    ¬ (elementary diamondACSeq ⊓ elementary diamondACSeqAlt).IsOutcast := by
  intro hout
  let A : LowerSet (Bool × Bool) := LowerSet.Iic (true, false)
  let B : LowerSet (Bool × Bool) := lowerClosure {(true, false), (false, true)}
  have hinfB : (elementary diamondACSeq ⊓ elementary diamondACSeqAlt) B ≤ A := by
    intro p hp
    rw [inf_apply, elementary_diamondACSeq_offDiag] at hp
    exact hp.1
  have hAB : A ≤ B := LowerSet.Iic_le.mpr (subset_lowerClosure (Or.inl rfl))
  have heq := hout.eq_of_le hinfB hAB
  have hmemA : (true, false) ∈ (elementary diamondACSeq ⊓ elementary diamondACSeqAlt) A := by
    rw [inf_apply, elementary_diamondACSeq_Iic_true_false,
      elementary_diamondACSeqAlt_Iic_true_false]
    exact ⟨LowerSet.mem_Iic_iff.mpr le_rfl, LowerSet.mem_Iic_iff.mpr le_rfl⟩
  rw [heq, inf_apply, elementary_diamondACSeqAlt_offDiag] at hmemA
  exact absurd (LowerSet.mem_Iic_iff.mp hmemA.2) (by decide)

/-- Non-hereditary outcast choice function on `Bool × Bool`: sends `⊤` to `⊤`, lower sets
containing `(false, true)` (but not `(true, true)`) to `LowerSet.Iic (false, true)`, and all
other lower sets to `⊥`. -/
def diamondOutcastCF : ChoiceFunction (Bool × Bool) where
  toFun X :=
    ⟨{p : Bool × Bool | (true, true) ∈ X ∨ ((false, true) ∈ X ∧ p ≤ (false, true))},
      fun p q hpq hq ↦ hq.imp id fun ⟨hft, hqle⟩ ↦ ⟨hft, hpq.trans hqle⟩⟩
  choice_le' X p hp := by
    rcases hp with htt | ⟨hft, hple⟩
    · exact X.lower le_top htt
    · exact X.lower hple hft

private lemma mem_diamondOutcastCF_iff {X : LowerSet (Bool × Bool)} {p : Bool × Bool} :
    p ∈ diamondOutcastCF X ↔ (true, true) ∈ X ∨ ((false, true) ∈ X ∧ p ≤ (false, true)) :=
  Iff.rfl

private lemma diamondOutcastCF_apply_of_top_mem {X : LowerSet (Bool × Bool)}
    (h : (true, true) ∈ X) : diamondOutcastCF X = ⊤ :=
  SetLike.ext fun _ ↦ iff_of_true (Or.inl h) LowerSet.mem_top

private lemma diamondOutcastCF_apply_of_notMem_top_of_mem {X : LowerSet (Bool × Bool)}
    (htt : (true, true) ∉ X) (hft : (false, true) ∈ X) :
    diamondOutcastCF X = LowerSet.Iic (false, true) := by
  refine SetLike.ext fun p ↦ ?_
  simp only [mem_diamondOutcastCF_iff, htt, false_or, hft, true_and, LowerSet.mem_Iic_iff]

private lemma diamondOutcastCF_apply_of_notMem {X : LowerSet (Bool × Bool)}
    (hft : (false, true) ∉ X) : diamondOutcastCF X = ⊥ := by
  refine SetLike.ext fun p ↦ ?_
  have htt : (true, true) ∉ X := fun h ↦ hft (X.lower (by decide) h)
  simp only [mem_diamondOutcastCF_iff, htt, false_or, hft, LowerSet.notMem_bot, iff_false]
  exact fun h ↦ h.1

/-- `diamondOutcastCF` satisfies arbitrary-union path independence on `Bool × Bool`. -/
theorem isArbitraryPathIndependent_diamondOutcastCF :
    diamondOutcastCF.IsArbitraryPathIndependent := by
  classical
  refine isArbitraryPathIndependent_iff.mpr fun S ↦ ?_
  by_cases htt : (true, true) ∈ sSup S
  · obtain ⟨X, hXS, hXtt⟩ := LowerSet.mem_sSup_iff.mp htt
    have hVtt : (true, true) ∈ sSup (diamondOutcastCF '' S) := by
      refine LowerSet.mem_sSup_iff.mpr ⟨diamondOutcastCF X, Set.mem_image_of_mem _ hXS, ?_⟩
      rw [diamondOutcastCF_apply_of_top_mem hXtt]
      exact LowerSet.mem_top
    rw [diamondOutcastCF_apply_of_top_mem htt, diamondOutcastCF_apply_of_top_mem hVtt]
  · by_cases hft : (false, true) ∈ sSup S
    · obtain ⟨X₀, hX₀S, hX₀ft⟩ := LowerSet.mem_sSup_iff.mp hft
      have hX₀tt : (true, true) ∉ X₀ := fun h ↦ htt (LowerSet.mem_sSup_iff.mpr ⟨X₀, hX₀S, h⟩)
      have hVft : (false, true) ∈ sSup (diamondOutcastCF '' S) := by
        refine LowerSet.mem_sSup_iff.mpr ⟨diamondOutcastCF X₀, Set.mem_image_of_mem _ hX₀S, ?_⟩
        rw [diamondOutcastCF_apply_of_notMem_top_of_mem hX₀tt hX₀ft]
        exact LowerSet.mem_Iic_iff.mpr le_rfl
      have hVtt : (true, true) ∉ sSup (diamondOutcastCF '' S) := by
        intro hmem
        obtain ⟨_, ⟨X, hXS, rfl⟩, hXmem⟩ := LowerSet.mem_sSup_iff.mp hmem
        have hXtt : (true, true) ∉ X := fun h ↦ htt (LowerSet.mem_sSup_iff.mpr ⟨X, hXS, h⟩)
        rcases mem_diamondOutcastCF_iff.mp hXmem with h1 | ⟨_, h2⟩
        · exact hXtt h1
        · exact absurd h2 (by decide)
      rw [diamondOutcastCF_apply_of_notMem_top_of_mem htt hft,
        diamondOutcastCF_apply_of_notMem_top_of_mem hVtt hVft]
    · have hVft : (false, true) ∉ sSup (diamondOutcastCF '' S) := by
        intro hmem
        obtain ⟨_, ⟨X, hXS, rfl⟩, hXmem⟩ := LowerSet.mem_sSup_iff.mp hmem
        have hXft : (false, true) ∉ X := fun h ↦ hft (LowerSet.mem_sSup_iff.mpr ⟨X, hXS, h⟩)
        rw [diamondOutcastCF_apply_of_notMem hXft] at hXmem
        exact LowerSet.notMem_bot hXmem
      rw [diamondOutcastCF_apply_of_notMem hft, diamondOutcastCF_apply_of_notMem hVft]

/-- `diamondOutcastCF` satisfies the outcast property. -/
theorem isOutcast_diamondOutcastCF : diamondOutcastCF.IsOutcast :=
  isArbitraryPathIndependent_diamondOutcastCF.isPathIndependent.isOutcast

/-- `diamondACSeq` is compatible with `diamondOutcastCF`. -/
theorem compatible_diamondOutcastCF_diamondACSeq : Compatible diamondOutcastCF diamondACSeq := by
  refine compatible_iff.mpr fun i ↦ ?_
  match i with
  | 0 =>
    rw [seqComplFilter_eq_top_of_isBot diamondACSeq (Fin.zero_le : IsBot (0 : Fin 2)),
      diamondOutcastCF_apply_of_top_mem LowerSet.mem_top]
    exact LowerSet.mem_top
  | 1 =>
    have htt : (true, true) ∉ seqComplFilter diamondACSeq 1 := by
      intro hmem
      exact (mem_seqComplFilter_iff.mp hmem 0 (by decide)) (by decide)
    have hft : (false, true) ∈ seqComplFilter diamondACSeq 1 := by
      refine mem_seqComplFilter_iff.mpr fun j hj ↦ ?_
      have hj0 : j = 0 := by omega
      subst hj0
      decide
    rw [diamondOutcastCF_apply_of_notMem_top_of_mem htt hft]
    exact LowerSet.mem_Iic_iff.mpr le_rfl

/-- `diamondOutcastCF` is not hereditary. -/
theorem not_isHereditary_diamondOutcastCF : ¬ diamondOutcastCF.IsHereditary := by
  intro hher
  have hle := hher.inf_le (le_top : LowerSet.Iic (true, false) ≤ ⊤)
  have hft : (false, true) ∉ LowerSet.Iic (true, false) :=
    mt LowerSet.mem_Iic_iff.mp (by decide)
  rw [diamondOutcastCF_apply_of_top_mem LowerSet.mem_top, top_inf_eq,
    diamondOutcastCF_apply_of_notMem hft] at hle
  exact LowerSet.notMem_bot (hle (LowerSet.mem_Iic_iff.mpr le_rfl))

/-- Sharpness witness for `elementary_le_of_compatible`: `diamondACSeq` is compatible with
`diamondOutcastCF` (which even satisfies outcast and arbitrary path independence), yet
`¬ elementary diamondACSeq ≤ diamondOutcastCF` because `diamondOutcastCF` fails heredity. -/
theorem not_elementary_diamondACSeq_le_diamondOutcastCF :
    ¬ elementary diamondACSeq ≤ diamondOutcastCF := by
  intro hle
  have hmem := le_iff.mp hle (LowerSet.Iic (true, false))
  have hft : (false, true) ∉ LowerSet.Iic (true, false) :=
    mt LowerSet.mem_Iic_iff.mp (by decide)
  rw [elementary_diamondACSeq_Iic_true_false, diamondOutcastCF_apply_of_notMem hft] at hmem
  exact LowerSet.notMem_bot (hmem (LowerSet.mem_Iic_iff.mpr le_rfl))

end Witnesses

end ChoiceFunction

end PaperLib.Order
