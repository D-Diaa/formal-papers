module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# The Space `FIN` of Nonempty Finite Subsets of `ℕ` and Infinite Block Sequences

This module develops the foundational combinatorics, order structure, and Polish topology on the
space $\mathrm{FIN}$ of nonempty finite subsets of $\mathbb{N}$ (`PaperLib.Order.FinNat`),
infinite block sequences (`PaperLib.Order.FinBlockSeq`, $\mathrm{FIN}^{[\infty]}$), and finite
block prefixes (`PaperLib.Order.FinBlockPrefix`, $\mathrm{FIN}^{[<\infty]}$):

1. **The space $\mathrm{FIN}$ (`PaperLib.Order.FinNat`)**: nonempty `Finset ℕ` values with
   `FinNat.min`, `FinNat.max`, block precedence `FinNat.lt` (`a.max < b.min`), `FinNat.union`,
   `FinNat.singleton`, and `Countable`, `DecidableEq`, and scoped `Inhabited`/`Nontrivial`
   instances.
2. **Infinite and finite block sequences (`PaperLib.Order.IsFinBlockSeq`,
   `PaperLib.Order.FinBlockSeq`, `PaperLib.Order.IsFinBlockList`,
   `PaperLib.Order.FinBlockPrefix`)**: strictly increasing blocks (`a_n < a_{n+1}`),
   `FunLike` coercion, `blockFinNat`, `minAt`, `maxAt`, `singletons`, `tailShift`, `take`, prefix
   membership `FinBlockPrefix.IsPrefixOf`, `FinBlockPrefix.ltSeq`, `FinBlockPrefix.append`, and
   `Countable FinBlockPrefix`.
3. **Span, tails, and partial order**: `FinBlockSeq.span` ($\langle A \rangle$), unique
   finite-index representation (`FinBlockSeq.biUnion_injective`,
   `FinBlockSeq.mem_span_iff_existsUnique`), `FinBlockSeq.tailAfter` ($A / n$),
   `FinBlockSeq.tailAfterPrefix` ($A / a$), `PartialOrder FinBlockSeq` ($A \preceq B$ iff
   $\langle A \rangle \subseteq \langle B \rangle$), eventual domination `FinBlockSeq.leStar`
   ($\preceq^*$), prefix dominance `FinBlockPrefix.leSeq`, and downsets `FinBlockSeq.downset`
   ($A^{[\infty]}$).
4. **Polish and standard Borel topology on $\mathrm{FIN}^{[\infty]}$**: subspace topology induced
   from $\mathbb{N} \to \mathrm{Finset}\ \mathbb{N}$ (with discrete `⊥` topology on `Finset ℕ`),
   `BorelSpace`, `T2Space`, `SecondCountableTopology`, `PolishSpace`, `StandardBorelSpace`, closed
   downsets (`FinBlockSeq.isClosed_downset`), clopen cylinders (`FinBlockSeq.cylinder`), and the
   cylinder neighborhood basis (`FinBlockSeq.mem_nhds_iff_cylinder`,
   `FinBlockSeq.isTopologicalBasis_range_cylinder`).
5. **Non-vacuity witnesses**: `FinBlockSeq.singletons`, `FinBlockSeq.evens`, `FinBlockSeq.odds`,
   `FinBlockSeq.pairSum`, separating `≤` and `leStar` and exhibiting incomparability.

## Main declarations

- `PaperLib.Order.FinNat`, `PaperLib.Order.FinNat.min`, `PaperLib.Order.FinNat.max`,
  `PaperLib.Order.FinNat.lt`, `PaperLib.Order.FinNat.union`, `PaperLib.Order.FinNat.singleton`.
- `PaperLib.Order.IsFinBlockSeq`, `PaperLib.Order.FinBlockSeq`,
  `PaperLib.Order.FinBlockSeq.blockFinNat`, `PaperLib.Order.FinBlockSeq.minAt`,
  `PaperLib.Order.FinBlockSeq.maxAt`, `PaperLib.Order.FinBlockSeq.singletons`,
  `PaperLib.Order.FinBlockSeq.tailShift`.
- `PaperLib.Order.IsFinBlockList`, `PaperLib.Order.FinBlockPrefix`,
  `PaperLib.Order.FinBlockPrefix.empty`, `PaperLib.Order.FinBlockPrefix.singleton`,
  `PaperLib.Order.FinBlockSeq.take`, `PaperLib.Order.FinBlockPrefix.IsPrefixOf`,
  `PaperLib.Order.FinBlockPrefix.ltSeq`, `PaperLib.Order.FinBlockPrefix.append`.
- `PaperLib.Order.FinBlockSeq.span`, `PaperLib.Order.FinBlockSeq.biUnion_injective`,
  `PaperLib.Order.FinBlockSeq.mem_span_iff_existsUnique`,
  `PaperLib.Order.FinBlockSeq.tailAfter`, `PaperLib.Order.FinBlockSeq.tailAfterPrefix`,
  `PaperLib.Order.FinBlockSeq.mem_span_tailAfter_iff`,
  `PaperLib.Order.FinBlockSeq.instPartialOrder`,
  `PaperLib.Order.FinBlockSeq.le_iff_forall_mem_span`, `PaperLib.Order.FinBlockSeq.le_antisymm`,
  `PaperLib.Order.FinBlockSeq.leStar`, `PaperLib.Order.FinBlockPrefix.leSeq`,
  `PaperLib.Order.FinBlockSeq.downset`.
- `PaperLib.Order.FinBlockSeq.instTopologicalSpace`,
  `PaperLib.Order.FinBlockSeq.instMeasurableSpace`, `PaperLib.Order.FinBlockSeq.instBorelSpace`,
  `PaperLib.Order.FinBlockSeq.instT2Space`,
  `PaperLib.Order.FinBlockSeq.instSecondCountableTopology`,
  `PaperLib.Order.FinBlockSeq.instPolishSpace`,
  `PaperLib.Order.FinBlockSeq.instStandardBorelSpace`,
  `PaperLib.Order.FinBlockSeq.isClosed_downset`, `PaperLib.Order.FinBlockSeq.cylinder`,
  `PaperLib.Order.FinBlockSeq.isClopen_cylinder`,
  `PaperLib.Order.FinBlockSeq.mem_nhds_iff_cylinder`.
-/

public section

namespace PaperLib.Order

section FinNatSection

/-- The set $\mathrm{FIN}$ of nonempty finite subsets of $\mathbb{N}$. -/
abbrev FinNat : Type := {a : Finset ℕ // a.Nonempty}

namespace FinNat

/-- Singleton element `{n}` in `FinNat`. -/
@[expose] def singleton (n : ℕ) : FinNat := ⟨{n}, Finset.singleton_nonempty n⟩

lemma singleton_def (n : ℕ) : singleton n = ⟨{n}, Finset.singleton_nonempty n⟩ := rfl

@[simp, grind =]
lemma coe_singleton (n : ℕ) : (singleton n).1 = {n} := rfl

/-- Default element of `FinNat`, given by `{0}`. -/
scoped instance instInhabited : Inhabited FinNat := ⟨singleton 0⟩

/-- `FinNat` is nontrivial, witnessed by `{0}` and `{1}`. -/
scoped instance instNontrivial : Nontrivial FinNat :=
  ⟨⟨singleton 0, singleton 1, fun h ↦ by
    have := congrArg (fun a : FinNat ↦ 0 ∈ a.1) h
    simp at this⟩⟩

/-- `FinNat` is countable. -/
theorem countable : Countable FinNat := inferInstance

/-- `FinNat` has decidable equality. -/
@[expose] def decidableEq : DecidableEq FinNat := inferInstance

/-- The minimum element `a.min` of `a : FinNat`. -/
@[expose] def min (a : FinNat) : ℕ := a.1.min' a.2

lemma min_def (a : FinNat) : a.min = a.1.min' a.2 := rfl

@[simp, grind =]
lemma min_mk (a : Finset ℕ) (ha : a.Nonempty) : FinNat.min ⟨a, ha⟩ = a.min' ha := rfl

@[simp, grind .]
lemma min_mem (a : FinNat) : a.min ∈ a.1 := Finset.min'_mem a.1 a.2

lemma min_le (a : FinNat) {x : ℕ} (hx : x ∈ a.1) : a.min ≤ x := Finset.min'_le a.1 x hx

lemma le_min (a : FinNat) {m : ℕ} (hm : ∀ x ∈ a.1, m ≤ x) : m ≤ a.min :=
  Finset.le_min' a.1 a.2 m hm

@[simp, grind =]
lemma min_singleton (n : ℕ) : (singleton n).min = n := Finset.min'_singleton n

/-- The maximum element `a.max` of `a : FinNat`. -/
@[expose] def max (a : FinNat) : ℕ := a.1.max' a.2

lemma max_def (a : FinNat) : a.max = a.1.max' a.2 := rfl

@[simp, grind =]
lemma max_mk (a : Finset ℕ) (ha : a.Nonempty) : FinNat.max ⟨a, ha⟩ = a.max' ha := rfl

@[simp, grind .]
lemma max_mem (a : FinNat) : a.max ∈ a.1 := Finset.max'_mem a.1 a.2

lemma le_max (a : FinNat) {x : ℕ} (hx : x ∈ a.1) : x ≤ a.max := Finset.le_max' a.1 x hx

lemma max_le (a : FinNat) {m : ℕ} (hm : ∀ x ∈ a.1, x ≤ m) : a.max ≤ m :=
  Finset.max'_le a.1 a.2 m hm

@[simp, grind =]
lemma max_singleton (n : ℕ) : (singleton n).max = n := Finset.max'_singleton n

lemma min_le_max (a : FinNat) : a.min ≤ a.max := a.min_le a.max_mem

/-- Strict block precedence `a < b` in `FIN`, defined by `a.max < b.min`. -/
@[expose] def lt (a b : FinNat) : Prop := a.max < b.min

lemma lt_def (a b : FinNat) : lt a b = (a.max < b.min) := rfl

@[simp, grind =]
lemma lt_iff {a b : FinNat} : lt a b ↔ a.max < b.min := Iff.rfl

/-- Elementwise characterization of `FinNat.lt`: `a.max < b.min` iff every element of `a` is
strictly less than every element of `b`. -/
theorem lt_iff_forall {a b : FinNat} : lt a b ↔ ∀ x ∈ a.1, ∀ y ∈ b.1, x < y :=
  ⟨fun h _ hx _ hy ↦ (a.le_max hx).trans_lt (h.trans_le (b.min_le hy)),
    fun h ↦ h a.max a.max_mem b.min b.min_mem⟩

lemma lt.irrefl (a : FinNat) : ¬ lt a a := fun h ↦ (a.min_le_max.trans_lt h).false

lemma lt.trans {a b c : FinNat} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_trans hab (b.min_le_max.trans_lt hbc)

lemma lt.asymm {a b : FinNat} (hab : lt a b) : ¬ lt b a := fun hba ↦ lt.irrefl a (lt.trans hab hba)

lemma lt.disjoint {a b : FinNat} (hab : lt a b) : Disjoint a.1 b.1 :=
  Finset.disjoint_left.mpr fun _ hxa hxb ↦ (lt_iff_forall.mp hab _ hxa _ hxb).false

@[grind =]
lemma lt_singleton_iff {a : FinNat} {n : ℕ} : lt a (singleton n) ↔ a.max < n := by
  simp [lt]

@[grind =]
lemma singleton_lt_iff {n : ℕ} {b : FinNat} : lt (singleton n) b ↔ n < b.min := by
  simp [lt]

/-- Union `a ∪ b` of two elements of `FinNat`. -/
@[expose] def union (a b : FinNat) : FinNat := ⟨a.1 ∪ b.1, a.2.mono Finset.subset_union_left⟩

lemma union_def (a b : FinNat) :
    a.union b = ⟨a.1 ∪ b.1, a.2.mono Finset.subset_union_left⟩ := rfl

@[simp, grind =]
lemma coe_union (a b : FinNat) : (a.union b).1 = a.1 ∪ b.1 := rfl

@[grind =]
lemma mem_union {a b : FinNat} {x : ℕ} : x ∈ (a.union b).1 ↔ x ∈ a.1 ∨ x ∈ b.1 :=
  Finset.mem_union

lemma union_comm (a b : FinNat) : a.union b = b.union a :=
  Subtype.ext (Finset.union_comm a.1 b.1)

lemma union_assoc (a b c : FinNat) : (a.union b).union c = a.union (b.union c) :=
  Subtype.ext (Finset.union_assoc a.1 b.1 c.1)

@[simp]
lemma union_self (a : FinNat) : a.union a = a :=
  Subtype.ext (Finset.union_self a.1)

lemma min_union (a b : FinNat) : (a.union b).min = Nat.min a.min b.min :=
  le_antisymm
    (Nat.le_min.mpr ⟨FinNat.min_le _ (mem_union.mpr (Or.inl a.min_mem)),
      FinNat.min_le _ (mem_union.mpr (Or.inr b.min_mem))⟩)
    (FinNat.le_min _ fun _ hx ↦ (mem_union.mp hx).elim
      (fun h ↦ (Nat.min_le_left _ _).trans (a.min_le h))
      (fun h ↦ (Nat.min_le_right _ _).trans (b.min_le h)))

lemma max_union (a b : FinNat) : (a.union b).max = Nat.max a.max b.max :=
  le_antisymm
    (FinNat.max_le _ fun _ hx ↦ (mem_union.mp hx).elim
      (fun h ↦ (a.le_max h).trans (Nat.le_max_left _ _))
      (fun h ↦ (b.le_max h).trans (Nat.le_max_right _ _)))
    (Nat.max_le.mpr ⟨FinNat.le_max _ (mem_union.mpr (Or.inl a.max_mem)),
      FinNat.le_max _ (mem_union.mpr (Or.inr b.max_mem))⟩)

lemma lt_union_right {a b c : FinNat} (hab : lt a b) (hac : lt a c) : lt a (b.union c) := by
  rw [lt_iff, min_union]
  exact Nat.lt_min.mpr ⟨hab, hac⟩

lemma union_lt_left {a b c : FinNat} (hac : lt a c) (hbc : lt b c) : lt (a.union b) c := by
  rw [lt_iff, max_union]
  exact Nat.max_lt.mpr ⟨hac, hbc⟩

end FinNat

end FinNatSection

section BlockSequences

/-- A sequence `I : ℕ → Finset ℕ` is a *finite block sequence* in `ℕ` if each `I n` is
nonempty and every element of `I n` is strictly less than every element of `I (n + 1)`. -/
@[expose] def IsFinBlockSeq (I : ℕ → Finset ℕ) : Prop :=
  (∀ n : ℕ, (I n).Nonempty) ∧ ∀ n : ℕ, ∀ a ∈ I n, ∀ b ∈ I (n + 1), a < b

/-- Definitional unfolding of `PaperLib.Order.IsFinBlockSeq`. -/
lemma isFinBlockSeq_def (I : ℕ → Finset ℕ) : IsFinBlockSeq I =
    ((∀ n : ℕ, (I n).Nonempty) ∧ ∀ n : ℕ, ∀ a ∈ I n, ∀ b ∈ I (n + 1), a < b) := rfl

/-- Logical equivalence unfolding `PaperLib.Order.IsFinBlockSeq`. -/
@[grind =]
lemma isFinBlockSeq_iff {I : ℕ → Finset ℕ} : IsFinBlockSeq I ↔
    ((∀ n : ℕ, (I n).Nonempty) ∧ ∀ n : ℕ, ∀ a ∈ I n, ∀ b ∈ I (n + 1), a < b) := Iff.rfl

/-- Strict order monotonicity across arbitrary distinct indices `m < n` of a finite block
sequence. -/
theorem IsFinBlockSeq.lt_of_lt {I : ℕ → Finset ℕ} (hI : IsFinBlockSeq I) {m n : ℕ}
    (hmn : m < n) {a b : ℕ} (ha : a ∈ I m) (hb : b ∈ I n) : a < b := by
  induction n, hmn using Nat.le_induction generalizing b with
  | base => exact hI.2 m a ha b hb
  | succ k hk ih =>
    obtain ⟨c, hc⟩ := hI.1 k
    exact (ih hc).trans (hI.2 k c hc b hb)

/-- Distinct blocks of a finite block sequence are pairwise disjoint as subsets of `ℕ`. -/
theorem IsFinBlockSeq.pairwise_disjoint {I : ℕ → Finset ℕ} (hI : IsFinBlockSeq I) :
    Pairwise (fun m n : ℕ ↦ Disjoint (I m : Set ℕ) (I n : Set ℕ)) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases hmn.lt_or_gt with hlt | hlt
  · exact (hI.lt_of_lt hlt hxm hxn).ne rfl
  · exact (hI.lt_of_lt hlt hxn hxm).ne rfl

/-- Every element of the `n`-th block of a finite block sequence is at least `n`. -/
theorem IsFinBlockSeq.le_min {I : ℕ → Finset ℕ} (hI : IsFinBlockSeq I) (n : ℕ) :
    ∀ x ∈ I n, n ≤ x := by
  induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy⟩ := hI.1 n
    exact Nat.succ_le_of_lt ((ih y hy).trans_lt (hI.2 n y hy x hx))

lemma IsFinBlockSeq.disjoint {I : ℕ → Finset ℕ} (hI : IsFinBlockSeq I) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (I m) (I n) :=
  Finset.disjoint_coe.mp (hI.pairwise_disjoint hmn)

lemma IsFinBlockSeq.comp_strictMono {I : ℕ → Finset ℕ} (hI : IsFinBlockSeq I)
    {f : ℕ → ℕ} (hf : StrictMono f) : IsFinBlockSeq (fun n ↦ I (f n)) :=
  ⟨fun n ↦ hI.1 (f n), fun n _ ha _ hb ↦ hI.lt_of_lt (hf (Nat.lt_succ_self n)) ha hb⟩

/-- An infinite block sequence `A : ℕ → Finset ℕ` in `FIN` (`FIN^{[∞]}`). -/
@[ext]
structure FinBlockSeq where
  /-- The underlying sequence of finite subsets of `ℕ`. -/
  toFun : ℕ → Finset ℕ
  /-- Proof that `toFun` is a finite block sequence. -/
  isFinBlockSeq' : IsFinBlockSeq toFun

namespace FinBlockSeq

/-- Function-like coercion identifying `A : FinBlockSeq` with `A : ℕ → Finset ℕ`. -/
instance instFunLike : FunLike FinBlockSeq ℕ (Finset ℕ) where
  coe := FinBlockSeq.toFun
  coe_injective A B h := by cases A; cases B; congr

@[simp]
lemma toFun_eq_coe (A : FinBlockSeq) : A.toFun = A := rfl

@[simp, grind =]
lemma coe_mk (f : ℕ → Finset ℕ) (hf : IsFinBlockSeq f) :
    (⟨f, hf⟩ : FinBlockSeq) = f := rfl

lemma isFinBlockSeq (A : FinBlockSeq) : IsFinBlockSeq A := A.isFinBlockSeq'

lemma nonempty (A : FinBlockSeq) (n : ℕ) : (A n).Nonempty := A.isFinBlockSeq.1 n

lemma lt_of_lt (A : FinBlockSeq) {m n : ℕ} (hmn : m < n) {a b : ℕ}
    (ha : a ∈ A m) (hb : b ∈ A n) : a < b :=
  A.isFinBlockSeq.lt_of_lt hmn ha hb

lemma pairwise_disjoint (A : FinBlockSeq) :
    Pairwise (fun m n : ℕ ↦ Disjoint (A m : Set ℕ) (A n : Set ℕ)) :=
  A.isFinBlockSeq.pairwise_disjoint

lemma disjoint (A : FinBlockSeq) {m n : ℕ} (hmn : m ≠ n) : Disjoint (A m) (A n) :=
  A.isFinBlockSeq.disjoint hmn

lemma le_min (A : FinBlockSeq) (n : ℕ) : ∀ x ∈ A n, n ≤ x :=
  A.isFinBlockSeq.le_min n

/-- The `n`-th block of `A : FinBlockSeq` viewed as an element of `FinNat`. -/
@[expose] def blockFinNat (A : FinBlockSeq) (n : ℕ) : FinNat := ⟨A n, A.nonempty n⟩

lemma blockFinNat_def (A : FinBlockSeq) (n : ℕ) :
    A.blockFinNat n = ⟨A n, A.nonempty n⟩ := rfl

@[simp, grind =]
lemma coe_blockFinNat (A : FinBlockSeq) (n : ℕ) : (A.blockFinNat n).1 = A n := rfl

lemma blockFinNat_lt_of_lt (A : FinBlockSeq) {m n : ℕ} (hmn : m < n) :
    FinNat.lt (A.blockFinNat m) (A.blockFinNat n) :=
  FinNat.lt_iff_forall.mpr fun _ ha _ hb ↦ A.lt_of_lt hmn ha hb

/-- Minimum element `A.minAt n` of the `n`-th block of `A : FinBlockSeq`. -/
@[expose] def minAt (A : FinBlockSeq) (n : ℕ) : ℕ := (A.blockFinNat n).min

lemma minAt_def (A : FinBlockSeq) (n : ℕ) : A.minAt n = (A.blockFinNat n).min := rfl

@[simp, grind .]
lemma minAt_mem (A : FinBlockSeq) (n : ℕ) : A.minAt n ∈ A n := (A.blockFinNat n).min_mem

lemma minAt_le (A : FinBlockSeq) {n x : ℕ} (hx : x ∈ A n) : A.minAt n ≤ x :=
  (A.blockFinNat n).min_le hx

lemma le_minAt (A : FinBlockSeq) (n : ℕ) : n ≤ A.minAt n :=
  A.le_min n _ (A.minAt_mem n)

lemma strictMono_minAt (A : FinBlockSeq) : StrictMono A.minAt :=
  strictMono_nat_of_lt_succ fun n ↦
    A.lt_of_lt (Nat.lt_succ_self n) (A.minAt_mem n) (A.minAt_mem (n + 1))

/-- Maximum element `A.maxAt n` of the `n`-th block of `A : FinBlockSeq`. -/
@[expose] def maxAt (A : FinBlockSeq) (n : ℕ) : ℕ := (A.blockFinNat n).max

lemma maxAt_def (A : FinBlockSeq) (n : ℕ) : A.maxAt n = (A.blockFinNat n).max := rfl

@[simp, grind .]
lemma maxAt_mem (A : FinBlockSeq) (n : ℕ) : A.maxAt n ∈ A n := (A.blockFinNat n).max_mem

lemma le_maxAt (A : FinBlockSeq) {n x : ℕ} (hx : x ∈ A n) : x ≤ A.maxAt n :=
  (A.blockFinNat n).le_max hx

lemma minAt_le_maxAt (A : FinBlockSeq) (n : ℕ) : A.minAt n ≤ A.maxAt n :=
  A.minAt_le (A.maxAt_mem n)

lemma maxAt_lt_minAt (A : FinBlockSeq) {m n : ℕ} (hmn : m < n) : A.maxAt m < A.minAt n :=
  A.lt_of_lt hmn (A.maxAt_mem m) (A.minAt_mem n)

lemma strictMono_maxAt (A : FinBlockSeq) : StrictMono A.maxAt :=
  strictMono_nat_of_lt_succ fun n ↦
    A.lt_of_lt (Nat.lt_succ_self n) (A.maxAt_mem n) (A.maxAt_mem (n + 1))

/-- Canonical singleton block sequence `n ↦ {n}` in `FinBlockSeq`. -/
@[expose] def singletons : FinBlockSeq where
  toFun n := {n}
  isFinBlockSeq' := ⟨fun n ↦ Finset.singleton_nonempty n, fun n a ha b hb ↦ by
    simp only [Finset.mem_singleton] at ha hb
    omega⟩

lemma singletons_def : singletons = ⟨fun n ↦ {n}, singletons.isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma singletons_apply (n : ℕ) : singletons n = {n} := rfl

@[simp, grind =]
lemma blockFinNat_singletons (n : ℕ) : singletons.blockFinNat n = FinNat.singleton n := rfl

@[simp, grind =]
lemma minAt_singletons (n : ℕ) : singletons.minAt n = n := Finset.min'_singleton n

@[simp, grind =]
lemma maxAt_singletons (n : ℕ) : singletons.maxAt n = n := Finset.max'_singleton n

/-- Default element of `FinBlockSeq`, given by `FinBlockSeq.singletons`. -/
instance instInhabited : Inhabited FinBlockSeq := ⟨singletons⟩

/-- Drop the first `k` blocks of `A : FinBlockSeq`, yielding `n ↦ A (k + n)`. -/
@[expose] def drop (A : FinBlockSeq) (k : ℕ) : FinBlockSeq where
  toFun n := A (k + n)
  isFinBlockSeq' := A.isFinBlockSeq.comp_strictMono fun _ _ h ↦ Nat.add_lt_add_left h k

lemma drop_def (A : FinBlockSeq) (k : ℕ) :
    A.drop k = ⟨fun n ↦ A (k + n), (A.drop k).isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma drop_apply (A : FinBlockSeq) (k n : ℕ) : A.drop k n = A (k + n) := rfl

@[simp, grind =]
lemma drop_zero (A : FinBlockSeq) : A.drop 0 = A := by
  ext n; simp

/-- One-step tail shift `n ↦ A (n + 1)` on `FinBlockSeq`. -/
@[expose] def tailShift (A : FinBlockSeq) : FinBlockSeq where
  toFun n := A (n + 1)
  isFinBlockSeq' := A.isFinBlockSeq.comp_strictMono fun _ _ h ↦ Nat.add_lt_add_right h 1

lemma tailShift_def (A : FinBlockSeq) :
    A.tailShift = ⟨fun n ↦ A (n + 1), A.tailShift.isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma tailShift_apply (A : FinBlockSeq) (n : ℕ) : A.tailShift n = A (n + 1) := rfl

/-- `FinBlockSeq` is nontrivial, witnessed by `singletons` and `singletons.tailShift`. -/
instance instNontrivial : Nontrivial FinBlockSeq :=
  ⟨⟨singletons, singletons.tailShift, fun h ↦ by
    have := congrArg (fun A : FinBlockSeq ↦ 0 ∈ A 0) h
    simp at this⟩⟩

end FinBlockSeq

end BlockSequences

section BlockPrefixes

/-- A list `l : List (Finset ℕ)` is a *finite block list* if every entry is nonempty and every
element of `l[i]` is strictly less than every element of `l[i + 1]`. -/
@[expose] def IsFinBlockList (l : List (Finset ℕ)) : Prop :=
  (∀ a ∈ l, a.Nonempty) ∧
    ∀ i : ℕ, ∀ hi : i + 1 < l.length, ∀ x ∈ l[i], ∀ y ∈ l[i + 1], x < y

lemma isFinBlockList_def (l : List (Finset ℕ)) : IsFinBlockList l =
    ((∀ a ∈ l, a.Nonempty) ∧
      ∀ i : ℕ, ∀ hi : i + 1 < l.length, ∀ x ∈ l[i], ∀ y ∈ l[i + 1], x < y) := rfl

@[grind =]
lemma isFinBlockList_iff {l : List (Finset ℕ)} : IsFinBlockList l ↔
    (∀ a ∈ l, a.Nonempty) ∧
      ∀ i : ℕ, ∀ hi : i + 1 < l.length, ∀ x ∈ l[i], ∀ y ∈ l[i + 1], x < y := Iff.rfl

@[grind .]
lemma isFinBlockList_nil : IsFinBlockList [] :=
  ⟨fun _ h ↦ False.elim (List.not_mem_nil h), fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩

@[grind .]
lemma isFinBlockList_singleton {a : Finset ℕ} (ha : a.Nonempty) : IsFinBlockList [a] :=
  ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ ha, fun _ hi ↦ False.elim (by simp at hi)⟩

lemma IsFinBlockList.lt_of_lt {l : List (Finset ℕ)} (hl : IsFinBlockList l) {i j : ℕ}
    (hij : i < j) (hj : j < l.length) {x y : ℕ} (hx : x ∈ l[i]) (hy : y ∈ l[j]) : x < y := by
  induction j, hij using Nat.le_induction generalizing y with
  | base => exact hl.2 i hj x hx y hy
  | succ k hk ih =>
    have hk_lt : k < l.length := Nat.lt_of_succ_lt hj
    obtain ⟨c, hc⟩ := hl.1 l[k] (List.getElem_mem hk_lt)
    exact (ih hk_lt hx hc).trans (hl.2 k hj c hc y hy)

lemma IsFinBlockSeq.isFinBlockList_ofFn {I : ℕ → Finset ℕ} (hI : IsFinBlockSeq I) (n : ℕ) :
    IsFinBlockList (List.ofFn fun i : Fin n ↦ I i.1) := by
  refine ⟨fun a ha ↦ ?_, fun i hi x hx y hy ↦ ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp ha
    exact hI.1 k
  · simp only [List.length_ofFn] at hi
    rw [List.getElem_ofFn] at hx hy
    exact hI.2 i x hx y hy

/-- A finite block sequence `a ∈ FIN^{[<\infty]}` represented by a finite block list. -/
@[ext]
structure FinBlockPrefix where
  /-- The underlying list of nonempty finite subsets of `ℕ`. -/
  toList : List (Finset ℕ)
  /-- Proof that `toList` is a finite block list. -/
  isFinBlockList' : IsFinBlockList toList

namespace FinBlockPrefix

/-- `FinBlockPrefix` is countable. -/
instance instCountable : Countable FinBlockPrefix :=
  Function.Injective.countable fun _ _ h ↦ FinBlockPrefix.ext h

/-- `FinBlockPrefix` has decidable equality. -/
instance instDecidableEq : DecidableEq FinBlockPrefix := fun a b ↦
  decidable_of_iff (a.toList = b.toList) ⟨FinBlockPrefix.ext, congrArg FinBlockPrefix.toList⟩

lemma isFinBlockList (a : FinBlockPrefix) : IsFinBlockList a.toList := a.isFinBlockList'

/-- Length of a finite block prefix. -/
@[expose] def length (a : FinBlockPrefix) : ℕ := a.toList.length

lemma length_def (a : FinBlockPrefix) : a.length = a.toList.length := rfl

/-- Indexing `a[i]` into a finite block prefix `a : FinBlockPrefix` for `i < a.length`. -/
instance instGetElem : GetElem FinBlockPrefix ℕ (Finset ℕ) (fun a i ↦ i < a.length) where
  getElem a i hi := a.toList[i]'hi

lemma getElem_eq_getElem_toList (a : FinBlockPrefix) (i : ℕ) (hi : i < a.length) :
    a[i] = a.toList[i]'hi := rfl

lemma block_nonempty (a : FinBlockPrefix) (i : ℕ) (hi : i < a.length) : a[i].Nonempty :=
  a.isFinBlockList.1 _ (List.getElem_mem hi)

/-- The `i`-th block of `a : FinBlockPrefix` as an element of `FinNat`. -/
@[expose] def blockFinNat (a : FinBlockPrefix) (i : ℕ) (hi : i < a.length) : FinNat :=
  ⟨a[i], a.block_nonempty i hi⟩

lemma blockFinNat_def (a : FinBlockPrefix) (i : ℕ) (hi : i < a.length) :
    a.blockFinNat i hi = ⟨a[i], a.block_nonempty i hi⟩ := rfl

@[simp, grind =]
lemma coe_blockFinNat (a : FinBlockPrefix) (i : ℕ) (hi : i < a.length) :
    (a.blockFinNat i hi).1 = a[i] := rfl

/-- The empty finite block prefix `[]`. -/
@[expose] def empty : FinBlockPrefix := ⟨[], isFinBlockList_nil⟩

lemma empty_def : empty = ⟨[], isFinBlockList_nil⟩ := rfl

@[simp, grind =]
lemma toList_empty : empty.toList = [] := rfl

@[simp, grind =]
lemma length_empty : empty.length = 0 := rfl

/-- Default element of `FinBlockPrefix`, given by `FinBlockPrefix.empty`. -/
instance instInhabited : Inhabited FinBlockPrefix := ⟨empty⟩

/-- One-block finite prefix `[s]` for `s : FinNat`. -/
@[expose] def singleton (s : FinNat) : FinBlockPrefix := ⟨[s.1], isFinBlockList_singleton s.2⟩

lemma singleton_def (s : FinNat) : singleton s = ⟨[s.1], isFinBlockList_singleton s.2⟩ := rfl

@[simp, grind =]
lemma toList_singleton (s : FinNat) : (singleton s).toList = [s.1] := rfl

@[simp, grind =]
lemma length_singleton (s : FinNat) : (singleton s).length = 1 := rfl

/-- `FinBlockPrefix` is nontrivial, witnessed by `empty` and `singleton (FinNat.singleton 0)`. -/
instance instNontrivial : Nontrivial FinBlockPrefix :=
  ⟨⟨empty, singleton (FinNat.singleton 0), fun h ↦ by
    have := congrArg FinBlockPrefix.length h
    simp at this⟩⟩

lemma lt_of_lt (a : FinBlockPrefix) {i j : ℕ} (hij : i < j) (hj : j < a.length)
    {x y : ℕ} (hx : x ∈ a[i]) (hy : y ∈ a[j]) : x < y :=
  a.isFinBlockList.lt_of_lt hij hj hx hy

lemma eq_empty_iff_length_eq_zero {a : FinBlockPrefix} : a = empty ↔ a.length = 0 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ FinBlockPrefix.ext (List.length_eq_zero_iff.mp h)⟩

end FinBlockPrefix

namespace FinBlockSeq

/-- The initial prefix `A.take n` of length `n` of `A : FinBlockSeq`. -/
@[expose] def take (A : FinBlockSeq) (n : ℕ) : FinBlockPrefix :=
  ⟨List.ofFn fun i : Fin n ↦ A i.1, A.isFinBlockSeq.isFinBlockList_ofFn n⟩

lemma take_def (A : FinBlockSeq) (n : ℕ) :
    A.take n = ⟨List.ofFn fun i : Fin n ↦ A i.1, A.isFinBlockSeq.isFinBlockList_ofFn n⟩ := rfl

@[simp, grind =]
lemma toList_take (A : FinBlockSeq) (n : ℕ) :
    (A.take n).toList = List.ofFn fun i : Fin n ↦ A i.1 := rfl

@[simp, grind =]
lemma length_take (A : FinBlockSeq) (n : ℕ) : (A.take n).length = n := List.length_ofFn

@[simp, grind =]
lemma take_zero (A : FinBlockSeq) : A.take 0 = FinBlockPrefix.empty := by
  ext; simp

@[simp, grind =]
lemma getElem_take (A : FinBlockSeq) (n i : ℕ) (hi : i < (A.take n).length) :
    (A.take n)[i] = A i := by
  simp [FinBlockPrefix.getElem_eq_getElem_toList, List.getElem_ofFn]

end FinBlockSeq

namespace FinBlockPrefix

/-- Prefix relation `a ⊑ A` between a finite block prefix `a : FinBlockPrefix` and an infinite
block sequence `A : FinBlockSeq`. -/
@[expose] def IsPrefixOf (a : FinBlockPrefix) (A : FinBlockSeq) : Prop :=
  A.take a.length = a

lemma isPrefixOf_def (a : FinBlockPrefix) (A : FinBlockSeq) :
    a.IsPrefixOf A = (A.take a.length = a) := rfl

@[simp, grind =]
lemma isPrefixOf_iff {a : FinBlockPrefix} {A : FinBlockSeq} :
    a.IsPrefixOf A ↔ A.take a.length = a := Iff.rfl

/-- Elementwise characterization of `FinBlockPrefix.IsPrefixOf`. -/
theorem isPrefixOf_iff_forall {a : FinBlockPrefix} {A : FinBlockSeq} :
    a.IsPrefixOf A ↔ ∀ i : ℕ, ∀ hi : i < a.length, A i = a[i] := by
  rw [isPrefixOf_iff, FinBlockPrefix.ext_iff, FinBlockSeq.toList_take]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hget := congrArg (fun l : List (Finset ℕ) ↦ l[i]?) h
    have hi' : i < (List.ofFn fun j : Fin a.length ↦ A j.1).length := by simpa using hi
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, List.getElem_ofFn] at hget
    simpa [FinBlockPrefix.getElem_eq_getElem_toList] using Option.some.inj hget
  · refine List.ext_getElem (by simp [length]) fun i hi₁ _ ↦ ?_
    have hi₁' : i < a.length := by simpa using hi₁
    rw [List.getElem_ofFn]
    exact h i hi₁'

lemma isPrefixOf_iff_exists_take {a : FinBlockPrefix} {A : FinBlockSeq} :
    a.IsPrefixOf A ↔ ∃ n : ℕ, A.take n = a :=
  ⟨fun h ↦ ⟨a.length, h⟩, fun ⟨n, hn⟩ ↦ by
    have hlen : n = a.length := by simpa using congrArg FinBlockPrefix.length hn
    subst hlen; exact hn⟩

@[grind .]
lemma empty_isPrefixOf (A : FinBlockSeq) : empty.IsPrefixOf A := A.take_zero

@[grind .]
lemma take_isPrefixOf (A : FinBlockSeq) (n : ℕ) : (A.take n).IsPrefixOf A := by
  simp [isPrefixOf_iff]

/-- Strict precedence `a < A` between a finite block prefix `a : FinBlockPrefix` and an infinite
block sequence `A : FinBlockSeq`: every element of every block in `a` is strictly less than every
element of every block in `A`. -/
@[expose] def ltSeq (a : FinBlockPrefix) (A : FinBlockSeq) : Prop :=
  ∀ s ∈ a.toList, ∀ x ∈ s, ∀ n : ℕ, ∀ y ∈ A n, x < y

lemma ltSeq_def (a : FinBlockPrefix) (A : FinBlockSeq) :
    a.ltSeq A = (∀ s ∈ a.toList, ∀ x ∈ s, ∀ n : ℕ, ∀ y ∈ A n, x < y) := rfl

@[grind =]
lemma ltSeq_iff {a : FinBlockPrefix} {A : FinBlockSeq} :
    a.ltSeq A ↔ ∀ s ∈ a.toList, ∀ x ∈ s, ∀ n : ℕ, ∀ y ∈ A n, x < y := Iff.rfl

@[grind .]
lemma empty_ltSeq (A : FinBlockSeq) : empty.ltSeq A := fun _ h ↦ False.elim (List.not_mem_nil h)

lemma ltSeq_iff_lt_minAt_zero {a : FinBlockPrefix} {A : FinBlockSeq} :
    a.ltSeq A ↔ ∀ s ∈ a.toList, ∀ x ∈ s, x < A.minAt 0 := by
  refine ⟨fun h s hs x hx ↦ h s hs x hx 0 (A.minAt 0) (A.minAt_mem 0), fun h s hs x hx n y hy ↦ ?_⟩
  refine (h s hs x hx).trans_le ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact A.minAt_le hy
  · exact (A.strictMono_minAt hn).le.trans (A.minAt_le hy)

/-- Concatenation `a ⌢ A` of a finite block prefix `a` and an infinite block sequence `A` under
`a.ltSeq A`. -/
@[expose] def append (a : FinBlockPrefix) (A : FinBlockSeq) (h : a.ltSeq A) : FinBlockSeq where
  toFun k := if hk : k < a.length then a[k] else A (k - a.length)
  isFinBlockSeq' := by
    refine ⟨fun k ↦ ?_, fun k x hx y hy ↦ ?_⟩
    · by_cases hk : k < a.length
      · simp only [dite_eq_left hk]; exact a.block_nonempty k hk
      · simp only [dite_eq_right hk]; exact A.nonempty _
    · by_cases hk : k < a.length
      · simp only [dite_eq_left hk] at hx
        by_cases hk1 : k + 1 < a.length
        · simp only [dite_eq_left hk1] at hy
          exact a.isFinBlockList.2 k hk1 x hx y hy
        · simp only [dite_eq_right hk1] at hy
          exact h a[k] (List.getElem_mem hk) x hx _ y hy
      · have hk1 : ¬ k + 1 < a.length := by omega
        simp only [dite_eq_right hk] at hx
        simp only [dite_eq_right hk1] at hy
        rw [show k + 1 - a.length = (k - a.length) + 1 by omega] at hy
        exact A.isFinBlockSeq.2 _ x hx y hy

lemma append_def (a : FinBlockPrefix) (A : FinBlockSeq) (h : a.ltSeq A) :
    a.append A h = ⟨fun k ↦ if hk : k < a.length then a[k] else A (k - a.length),
      (a.append A h).isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma append_apply_lt (a : FinBlockPrefix) (A : FinBlockSeq) (h : a.ltSeq A) {k : ℕ}
    (hk : k < a.length) : a.append A h k = a[k] :=
  dite_eq_left hk

@[simp, grind =]
lemma append_apply_ge (a : FinBlockPrefix) (A : FinBlockSeq) (h : a.ltSeq A) {k : ℕ}
    (hk : a.length ≤ k) : a.append A h k = A (k - a.length) :=
  dite_eq_right (not_lt.mpr hk)

lemma isPrefixOf_append (a : FinBlockPrefix) (A : FinBlockSeq) (h : a.ltSeq A) :
    a.IsPrefixOf (a.append A h) :=
  isPrefixOf_iff_forall.mpr fun _ hi ↦ append_apply_lt a A h hi

end FinBlockPrefix

end BlockPrefixes

section SpanAndOrder

namespace FinBlockSeq

/-- The span `⟨A⟩ ⊆ FIN` of all nonempty finite unions of blocks of `A : FinBlockSeq`. -/
@[expose] def span (A : FinBlockSeq) : Set FinNat :=
  {s : FinNat | ∃ I : Finset ℕ, I.Nonempty ∧ s.1 = I.biUnion A}

lemma span_def (A : FinBlockSeq) :
    A.span = {s : FinNat | ∃ I : Finset ℕ, I.Nonempty ∧ s.1 = I.biUnion A} := rfl

@[grind =]
lemma mem_span_iff {A : FinBlockSeq} {s : FinNat} :
    s ∈ A.span ↔ ∃ I : Finset ℕ, I.Nonempty ∧ s.1 = I.biUnion A := Iff.rfl

/-- Every block of `A` belongs to `A.span`. -/
@[grind .]
theorem blockFinNat_mem_span (A : FinBlockSeq) (n : ℕ) : A.blockFinNat n ∈ A.span :=
  ⟨{n}, Finset.singleton_nonempty n, by simp⟩

/-- The finite-union map `I ↦ I.biUnion A` is injective on `Finset ℕ`. -/
theorem biUnion_injective (A : FinBlockSeq) :
    Function.Injective (fun I : Finset ℕ ↦ I.biUnion A) := by
  intro I J hIJ
  dsimp only at hIJ
  ext k
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨x, hx⟩ := A.nonempty k
    have hxI : x ∈ I.biUnion A := Finset.mem_biUnion.mpr ⟨k, hk, hx⟩
    rw [hIJ] at hxI
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxI
    have hkj : k = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (A.disjoint hne) hx hxj
    exact hkj ▸ hj
  · obtain ⟨x, hx⟩ := A.nonempty k
    have hxJ : x ∈ J.biUnion A := Finset.mem_biUnion.mpr ⟨k, hk, hx⟩
    rw [← hIJ] at hxJ
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxJ
    have hki : k = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (A.disjoint hne) hx hxi
    exact hki ▸ hi

/-- Every element of `A.span` admits a unique nonempty finite index set `I : Finset ℕ`. -/
theorem mem_span_iff_existsUnique {A : FinBlockSeq} {s : FinNat} :
    s ∈ A.span ↔ ∃! I : Finset ℕ, I.Nonempty ∧ s.1 = I.biUnion A :=
  ⟨fun ⟨I, hIne, hs⟩ ↦ ⟨I, ⟨hIne, hs⟩, fun _ ⟨_, hJ⟩ ↦
    A.biUnion_injective (hJ.symm.trans hs)⟩,
    fun ⟨I, hI, _⟩ ↦ ⟨I, hI⟩⟩

/-- The span of `singletons` is all of `FinNat`. -/
@[simp, grind =]
theorem span_singletons : singletons.span = Set.univ := by
  refine Set.eq_univ_of_forall fun s ↦ ⟨s.1, s.2, ?_⟩
  ext x
  simp

lemma exists_lt_minAt (A : FinBlockSeq) (n : ℕ) : ∃ k : ℕ, n < A.minAt k :=
  ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (A.le_minAt (n + 1))⟩

/-- First index `k` whose `k`-th block of `A` lies strictly above `n`. -/
@[expose] def tailIndex (A : FinBlockSeq) (n : ℕ) : ℕ :=
  Nat.find (exists_lt_minAt A n)

lemma tailIndex_def (A : FinBlockSeq) (n : ℕ) :
    A.tailIndex n = Nat.find (exists_lt_minAt A n) := rfl

lemma lt_minAt_tailIndex (A : FinBlockSeq) (n : ℕ) : n < A.minAt (A.tailIndex n) := by
  rw [tailIndex_def]
  exact Nat.find_spec (exists_lt_minAt A n)

lemma tailIndex_le_iff {A : FinBlockSeq} {n k : ℕ} : A.tailIndex n ≤ k ↔ n < A.minAt k := by
  rw [tailIndex_def]
  exact ⟨fun hk ↦ (Nat.find_spec (exists_lt_minAt A n)).trans_le (A.strictMono_minAt.monotone hk),
    fun hk ↦ Nat.find_min' (exists_lt_minAt A n) hk⟩

/-- The tail block sequence `A / n` consisting of all blocks of `A` strictly above `n : ℕ`. -/
@[expose] def tailAfter (A : FinBlockSeq) (n : ℕ) : FinBlockSeq :=
  A.drop (A.tailIndex n)

lemma tailAfter_def (A : FinBlockSeq) (n : ℕ) :
    A.tailAfter n = A.drop (A.tailIndex n) := rfl

@[simp, grind =]
lemma tailAfter_apply (A : FinBlockSeq) (n i : ℕ) :
    A.tailAfter n i = A (A.tailIndex n + i) := rfl

lemma lt_of_mem_tailAfter (A : FinBlockSeq) (n i : ℕ) {x : ℕ} (hx : x ∈ A.tailAfter n i) :
    n < x := by
  have hk : n < A.minAt (A.tailIndex n + i) :=
    (A.lt_minAt_tailIndex n).trans_le (A.strictMono_minAt.monotone (Nat.le_add_right _ _))
  exact hk.trans_le (A.minAt_le hx)

/-- Membership in `(A.tailAfter n).span` is equivalent to membership in `A.span` with all
elements strictly above `n`. -/
theorem mem_span_tailAfter_iff {A : FinBlockSeq} {n : ℕ} {s : FinNat} :
    s ∈ (A.tailAfter n).span ↔ s ∈ A.span ∧ ∀ x ∈ s.1, n < x := by
  refine ⟨fun ⟨I, hIne, hs⟩ ↦ ⟨⟨I.image (fun i ↦ A.tailIndex n + i), hIne.image _, ?_⟩, ?_⟩,
    fun ⟨⟨I, hIne, hs⟩, hgt⟩ ↦ ?_⟩
  · rw [hs]
    ext x
    simp [tailAfter_apply]
  · intro x hx
    rw [hs, Finset.mem_biUnion] at hx
    obtain ⟨i, _, hxi⟩ := hx
    exact A.lt_of_mem_tailAfter n i hxi
  · have hge : ∀ k ∈ I, A.tailIndex n ≤ k := fun k hk ↦ by
      rw [tailIndex_le_iff]
      exact hgt _ (hs ▸ Finset.mem_biUnion.mpr ⟨k, hk, A.minAt_mem k⟩)
    refine ⟨I.image (fun k ↦ k - A.tailIndex n), hIne.image _, ?_⟩
    rw [hs]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, tailAfter_apply]
    refine ⟨fun ⟨k, hkI, hxk⟩ ↦ ⟨k - A.tailIndex n, ⟨k, hkI, rfl⟩, ?_⟩,
      fun ⟨_, ⟨k, hkI, rfl⟩, hxk⟩ ↦ ⟨k, hkI, ?_⟩⟩
    · rwa [Nat.add_sub_of_le (hge k hkI)]
    · rwa [Nat.add_sub_of_le (hge k hkI)] at hxk

lemma mem_span_tailAfter_iff_lt_min {A : FinBlockSeq} {n : ℕ} {s : FinNat} :
    s ∈ (A.tailAfter n).span ↔ s ∈ A.span ∧ n < s.min := by
  rw [mem_span_tailAfter_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h s.min s.min_mem, fun h x hx ↦ h.trans_le (s.min_le hx)⟩

/-- Partial order on `FinBlockSeq` given by span inclusion: `A ≤ B ↔ A.span ⊆ B.span`. -/
instance instPartialOrder : PartialOrder FinBlockSeq where
  le A B := A.span ⊆ B.span
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm A B hAB hBA := by
    refine DFunLike.ext A B fun n ↦ ?_
    refine Nat.strong_induction_on n fun n ih ↦ ?_
    obtain ⟨I, _, hAI⟩ := hAB (A.blockFinNat_mem_span n)
    obtain ⟨J, _, hBJ⟩ := hBA (B.blockFinNat_mem_span n)
    rw [coe_blockFinNat] at hAI hBJ
    have hI_ge : ∀ i ∈ I, n ≤ i := fun i hi ↦ by
      by_contra hlt
      have hni : i < n := not_le.mp hlt
      have hBAeq : B i = A i := (ih i hni).symm
      have hsub : B i ⊆ A n := hAI ▸ Finset.subset_biUnion_of_mem (u := B) hi
      rw [hBAeq] at hsub
      obtain ⟨x, hx⟩ := A.nonempty i
      exact Finset.disjoint_left.mp (A.disjoint hni.ne) hx (hsub hx)
    have hJ_ge : ∀ j ∈ J, n ≤ j := fun j hj ↦ by
      by_contra hlt
      have hnj : j < n := not_le.mp hlt
      have hABeq : A j = B j := ih j hnj
      have hsub : A j ⊆ B n := hBJ ▸ Finset.subset_biUnion_of_mem (u := A) hj
      rw [hABeq] at hsub
      obtain ⟨x, hx⟩ := B.nonempty j
      exact Finset.disjoint_left.mp (B.disjoint hnj.ne) hx (hsub hx)
    have hAmin_in : A.minAt n ∈ I.biUnion B := hAI ▸ A.minAt_mem n
    obtain ⟨i₀, hi₀I, hi₀⟩ := Finset.mem_biUnion.mp hAmin_in
    have hBmin_in : B.minAt n ∈ J.biUnion A := hBJ ▸ B.minAt_mem n
    obtain ⟨j₀, hj₀J, hj₀⟩ := Finset.mem_biUnion.mp hBmin_in
    have hle1 : B.minAt n ≤ A.minAt n :=
      (B.strictMono_minAt.monotone (hI_ge i₀ hi₀I)).trans (B.minAt_le hi₀)
    have hle2 : A.minAt n ≤ B.minAt n :=
      (A.strictMono_minAt.monotone (hJ_ge j₀ hj₀J)).trans (A.minAt_le hj₀)
    have hmin_eq : A.minAt n = B.minAt n := _root_.le_antisymm hle2 hle1
    have hi₀_eq : i₀ = n := by
      by_contra hne
      have hlt : n < i₀ := lt_of_le_of_ne (hI_ge i₀ hi₀I) (Ne.symm hne)
      have hlt' : B.minAt n < A.minAt n := (B.strictMono_minAt hlt).trans_le (B.minAt_le hi₀)
      omega
    have hj₀_eq : j₀ = n := by
      by_contra hne
      have hlt : n < j₀ := lt_of_le_of_ne (hJ_ge j₀ hj₀J) (Ne.symm hne)
      have hlt' : A.minAt n < B.minAt n := (A.strictMono_minAt hlt).trans_le (A.minAt_le hj₀)
      omega
    have hBA_sub : B n ⊆ A n := hAI ▸ Finset.subset_biUnion_of_mem (u := B) (hi₀_eq ▸ hi₀I)
    have hAB_sub : A n ⊆ B n := hBJ ▸ Finset.subset_biUnion_of_mem (u := A) (hj₀_eq ▸ hj₀J)
    exact Finset.Subset.antisymm hAB_sub hBA_sub

lemma le_iff_span_subset {A B : FinBlockSeq} : A ≤ B ↔ A.span ⊆ B.span := Iff.rfl

/-- `A ≤ B` iff every block of `A` belongs to `B.span`. -/
theorem le_iff_forall_mem_span {A B : FinBlockSeq} : A ≤ B ↔ ∀ n : ℕ, A.blockFinNat n ∈ B.span := by
  refine ⟨fun h n ↦ h (A.blockFinNat_mem_span n), fun h s ⟨I, hIne, hs⟩ ↦ ?_⟩
  choose J hJne hAJ using fun n ↦ mem_span_iff.mp (h n)
  refine ⟨I.biUnion J, ?_, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hIne
    obtain ⟨m₀, hm₀⟩ := hJne n₀
    exact ⟨m₀, Finset.mem_biUnion.mpr ⟨n₀, hn₀, hm₀⟩⟩
  · rw [hs, Finset.biUnion_biUnion]
    refine Finset.biUnion_congr rfl fun n _ ↦ hAJ n

/-- Antisymmetry of span inclusion on `FinBlockSeq`. -/
theorem le_antisymm {A B : FinBlockSeq} (hAB : A ≤ B) (hBA : B ≤ A) : A = B :=
  _root_.le_antisymm hAB hBA

lemma le_singletons (A : FinBlockSeq) : A ≤ singletons := fun s _ ↦ by
  simp [span_singletons]

lemma tailAfter_le (A : FinBlockSeq) (n : ℕ) : A.tailAfter n ≤ A := fun _ h ↦
  (mem_span_tailAfter_iff.mp h).1

lemma tailAfter_antitone (A : FinBlockSeq) {m n : ℕ} (hmn : m ≤ n) :
    A.tailAfter n ≤ A.tailAfter m := fun _ hs ↦ by
  rw [mem_span_tailAfter_iff] at hs ⊢
  exact ⟨hs.1, fun x hx ↦ hmn.trans_lt (hs.2 x hx)⟩

lemma drop_le (A : FinBlockSeq) (k : ℕ) : A.drop k ≤ A :=
  le_iff_forall_mem_span.mpr fun n ↦ by
    simpa [blockFinNat_def] using A.blockFinNat_mem_span (k + n)

/-- Tail `A / a` of `A : FinBlockSeq` strictly above all blocks of `a : FinBlockPrefix`. -/
@[expose] def tailAfterPrefix (A : FinBlockSeq) (a : FinBlockPrefix) : FinBlockSeq :=
  if h : a.toList = [] then A
  else A.tailAfter ((a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h)))

lemma tailAfterPrefix_def (A : FinBlockSeq) (a : FinBlockPrefix) :
    A.tailAfterPrefix a =
      if h : a.toList = [] then A
      else A.tailAfter ((a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h))) :=
  rfl

@[simp, grind =]
lemma tailAfterPrefix_empty (A : FinBlockSeq) :
    A.tailAfterPrefix FinBlockPrefix.empty = A := by
  simp only [tailAfterPrefix_def, FinBlockPrefix.toList_empty]
  exact dite_eq_left rfl

private lemma forall_le_getLast_max {a : FinBlockPrefix} (h : a.toList ≠ [])
    {s : Finset ℕ} (hs : s ∈ a.toList) {x : ℕ} (hx : x ∈ s) :
    x ≤ (a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hlen : 0 < a.toList.length := List.length_pos_iff.mpr h
  have hlast_eq : a.toList.getLast h = a.toList[a.toList.length - 1] := List.getLast_eq_getElem h
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
  · have hmem : (a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h)) ∈
        a.toList[a.toList.length - 1] := hlast_eq ▸ Finset.max'_mem _ _
    exact (a.isFinBlockList.lt_of_lt hlt (Nat.sub_lt hlen Nat.zero_lt_one) hx hmem).le
  · have hmem : x ∈ a.toList.getLast h := hlast_eq ▸ heq ▸ hx
    exact Finset.le_max' _ _ hmem

lemma ltSeq_tailAfterPrefix (A : FinBlockSeq) (a : FinBlockPrefix) :
    a.ltSeq (A.tailAfterPrefix a) := by
  by_cases h : a.toList = []
  · simp [FinBlockPrefix.ltSeq_iff, h]
  · intro s hs x hx i y hy
    rw [tailAfterPrefix_def, dite_eq_right h] at hy
    exact (forall_le_getLast_max h hs hx).trans_lt (A.lt_of_mem_tailAfter _ i hy)

lemma mem_span_tailAfterPrefix_iff {A : FinBlockSeq} {a : FinBlockPrefix} {s : FinNat} :
    s ∈ (A.tailAfterPrefix a).span ↔
      s ∈ A.span ∧ ∀ t ∈ a.toList, ∀ x ∈ t, ∀ y ∈ s.1, x < y := by
  by_cases h : a.toList = []
  · simp [tailAfterPrefix_def, h]
  · rw [tailAfterPrefix_def, dite_eq_right h, mem_span_tailAfter_iff]
    refine and_congr_right fun _ ↦ ⟨fun hgt t ht x hx y hy ↦ ?_, fun hlt y hy ↦ ?_⟩
    · exact (forall_le_getLast_max h ht hx).trans_lt (hgt y hy)
    · exact hlt _ (List.getLast_mem h) _ (Finset.max'_mem _ _) y hy

lemma tailAfterPrefix_le (A : FinBlockSeq) (a : FinBlockPrefix) : A.tailAfterPrefix a ≤ A :=
  fun _ hs ↦ (mem_span_tailAfterPrefix_iff.mp hs).1

@[simp, grind =]
lemma tailAfterPrefix_take (A : FinBlockSeq) (n : ℕ) :
    A.tailAfterPrefix (A.take n) = A.drop n := by
  cases n with
  | zero => simp
  | succ k =>
    have hne : (A.take (k + 1)).toList ≠ [] := by simp
    have hlast : (A.take (k + 1)).toList.getLast hne = A k := by
      rw [List.getLast_eq_getElem]
      simp only [toList_take, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
    have hidx : A.tailIndex ((A.take (k + 1)).toList.getLast hne |>.max'
        ((A.take (k + 1)).isFinBlockList.1 _ (List.getLast_mem hne))) = k + 1 := by
      have hmax_eq : ((A.take (k + 1)).toList.getLast hne |>.max'
          ((A.take (k + 1)).isFinBlockList.1 _ (List.getLast_mem hne))) = A.maxAt k := by
        simp only [maxAt_def, FinNat.max_def, blockFinNat_def]
        congr 1
      rw [hmax_eq]
      refine _root_.le_antisymm ?_ ?_
      · rw [tailIndex_le_iff]
        exact A.maxAt_lt_minAt (Nat.lt_succ_self k)
      · by_contra hlt
        have hle : A.tailIndex (A.maxAt k) ≤ k := not_lt.mp hlt
        have hlt_min : A.maxAt k < A.minAt k :=
          (A.lt_minAt_tailIndex (A.maxAt k)).trans_le (A.strictMono_minAt.monotone hle)
        exact (A.minAt_le_maxAt k).not_gt hlt_min
    rw [tailAfterPrefix_def, dite_eq_right hne, tailAfter_def, hidx]

/-- Almost-domination preorder `A ⪯* B` on `FinBlockSeq`: `∃ n, A.tailAfter n ≤ B`. -/
@[expose] def leStar (A B : FinBlockSeq) : Prop := ∃ n : ℕ, A.tailAfter n ≤ B

lemma leStar_def (A B : FinBlockSeq) : A.leStar B = ∃ n : ℕ, A.tailAfter n ≤ B := rfl

@[grind =]
lemma leStar_iff {A B : FinBlockSeq} : A.leStar B ↔ ∃ n : ℕ, A.tailAfter n ≤ B := Iff.rfl

/-- `FinBlockSeq.leStar` is reflexive. -/
theorem leStar_refl (A : FinBlockSeq) : A.leStar A := ⟨0, A.tailAfter_le 0⟩

/-- `A ≤ B` implies `A.leStar B`. -/
theorem leStar_of_le {A B : FinBlockSeq} (h : A ≤ B) : A.leStar B :=
  ⟨0, (A.tailAfter_le 0).trans h⟩

/-- `FinBlockSeq.leStar` is transitive. -/
theorem leStar.trans {A B C : FinBlockSeq} (hAB : A.leStar B) (hBC : B.leStar C) :
    A.leStar C := by
  obtain ⟨m, hm⟩ := hAB
  obtain ⟨n, hn⟩ := hBC
  refine ⟨max m n, fun s hs ↦ hn ?_⟩
  rw [mem_span_tailAfter_iff] at hs ⊢
  refine ⟨hm (mem_span_tailAfter_iff.mpr ⟨hs.1, fun x hx ↦ (le_max_left m n).trans_lt (hs.2 x hx)⟩),
    fun x hx ↦ (le_max_right m n).trans_lt (hs.2 x hx)⟩

/-- `A.leStar B` holds iff all sufficiently large blocks of `A` lie in `B.span`. -/
theorem leStar_iff_eventually_mem_span {A B : FinBlockSeq} :
    A.leStar B ↔ ∃ N : ℕ, ∀ k ≥ N, A.blockFinNat k ∈ B.span := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨A.tailIndex n, fun k hk ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact le_iff_forall_mem_span.mp hn i
  · cases N with
    | zero => exact leStar_of_le (le_iff_forall_mem_span.mpr fun k ↦ hN k (Nat.zero_le k))
    | succ N =>
      refine ⟨A.maxAt N, le_iff_forall_mem_span.mpr fun i ↦ hN (A.tailIndex (A.maxAt N) + i) ?_⟩
      have hgt : N < A.tailIndex (A.maxAt N) := by
        by_contra hle
        have hle' : A.tailIndex (A.maxAt N) ≤ N := not_lt.mp hle
        have := (A.lt_minAt_tailIndex (A.maxAt N)).trans_le (A.strictMono_minAt.monotone hle')
        exact (A.minAt_le_maxAt N).not_gt this
      omega

/-- Principal downset `A^{[∞]} = {B : FinBlockSeq | B ≤ A}` below `A : FinBlockSeq`. -/
@[expose] def downset (A : FinBlockSeq) : Set FinBlockSeq := {B : FinBlockSeq | B ≤ A}

lemma downset_def (A : FinBlockSeq) : A.downset = {B : FinBlockSeq | B ≤ A} := rfl

@[simp, grind =]
lemma mem_downset_iff {A B : FinBlockSeq} : B ∈ A.downset ↔ B ≤ A := Iff.rfl

lemma self_mem_downset (A : FinBlockSeq) : A ∈ A.downset := mem_downset_iff.mpr le_rfl

lemma downset_mono {A B : FinBlockSeq} (h : A ≤ B) : A.downset ⊆ B.downset :=
  fun _ hCA ↦ le_trans hCA h

@[simp, grind =]
lemma downset_singletons : singletons.downset = Set.univ :=
  Set.eq_univ_of_forall le_singletons

end FinBlockSeq

namespace FinBlockPrefix

/-- Prefix dominance `a ⪯ A` between `a : FinBlockPrefix` and `A : FinBlockSeq`: every block of
`a` belongs to `A.span`. -/
@[expose] def leSeq (a : FinBlockPrefix) (A : FinBlockSeq) : Prop :=
  ∀ i : ℕ, ∀ hi : i < a.length, a.blockFinNat i hi ∈ A.span

lemma leSeq_def (a : FinBlockPrefix) (A : FinBlockSeq) :
    a.leSeq A = ∀ i : ℕ, ∀ hi : i < a.length, a.blockFinNat i hi ∈ A.span := rfl

@[grind =]
lemma leSeq_iff {a : FinBlockPrefix} {A : FinBlockSeq} :
    a.leSeq A ↔ ∀ i : ℕ, ∀ hi : i < a.length, a.blockFinNat i hi ∈ A.span := Iff.rfl

@[grind .]
lemma empty_leSeq (A : FinBlockSeq) : empty.leSeq A := fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)

lemma IsPrefixOf.leSeq {a : FinBlockPrefix} {A : FinBlockSeq} (h : a.IsPrefixOf A) :
    a.leSeq A := fun i hi ↦ by
  have hget := FinBlockPrefix.isPrefixOf_iff_forall.mp h i hi
  have hmem : A.blockFinNat i ∈ A.span := A.blockFinNat_mem_span i
  convert hmem using 1
  exact Subtype.ext hget.symm

lemma leSeq.trans {a : FinBlockPrefix} {A B : FinBlockSeq} (ha : a.leSeq A) (hAB : A ≤ B) :
    a.leSeq B := fun i hi ↦ hAB (ha i hi)

end FinBlockPrefix

end SpanAndOrder

section PolishTopology

namespace FinBlockSeq

open TopologicalSpace Topology

/-- Subspace topology on `FinBlockSeq` induced from `ℕ → Finset ℕ` where `Finset ℕ` is equipped
with the discrete topology `⊥`. -/
instance instTopologicalSpace : TopologicalSpace FinBlockSeq :=
  @TopologicalSpace.induced FinBlockSeq (ℕ → Finset ℕ) DFunLike.coe
    (@Pi.topologicalSpace ℕ (fun _ ↦ Finset ℕ) (fun _ ↦ ⊥))

/-- Borel measurable space on `FinBlockSeq`. -/
instance instMeasurableSpace : MeasurableSpace FinBlockSeq := borel FinBlockSeq

/-- `FinBlockSeq` is a `BorelSpace` with respect to its Polish topology. -/
instance instBorelSpace : BorelSpace FinBlockSeq := ⟨rfl⟩

private lemma isClosed_range_coe :
    @IsClosed (ℕ → Finset ℕ) (@Pi.topologicalSpace ℕ (fun _ ↦ Finset ℕ) (fun _ ↦ ⊥))
      (Set.range (DFunLike.coe : FinBlockSeq → (ℕ → Finset ℕ))) := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  have : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  have hrange : Set.range (DFunLike.coe : FinBlockSeq → (ℕ → Finset ℕ)) =
      (⋂ n : ℕ, {f : ℕ → Finset ℕ | (f n).Nonempty}) ∩
      (⋂ n : ℕ, {f : ℕ → Finset ℕ | ∀ a ∈ f n, ∀ b ∈ f (n + 1), a < b}) := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨A, hA⟩ ↦ hA ▸ A.isFinBlockSeq, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  rw [hrange]
  refine (isClosed_iInter fun n ↦ ?_).inter (isClosed_iInter fun n ↦ ?_)
  · exact (isClosed_discrete {s : Finset ℕ | s.Nonempty}).preimage
      (continuous_apply (A := fun _ : ℕ ↦ Finset ℕ) n)
  · exact (isClosed_discrete {p : Finset ℕ × Finset ℕ | ∀ a ∈ p.1, ∀ b ∈ p.2, a < b}).preimage
      ((continuous_apply (A := fun _ : ℕ ↦ Finset ℕ) n).prodMk
        (continuous_apply (A := fun _ : ℕ ↦ Finset ℕ) (n + 1)))

private lemma isInducing_coe :
    @IsInducing FinBlockSeq (ℕ → Finset ℕ) _
      (@Pi.topologicalSpace ℕ (fun _ ↦ Finset ℕ) (fun _ ↦ ⊥))
      DFunLike.coe := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  exact ⟨rfl⟩

private lemma isEmbedding_coe :
    @IsEmbedding FinBlockSeq (ℕ → Finset ℕ) _
      (@Pi.topologicalSpace ℕ (fun _ ↦ Finset ℕ) (fun _ ↦ ⊥))
      DFunLike.coe := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  exact ⟨isInducing_coe, DFunLike.coe_injective⟩

private lemma isClosedEmbedding_coe :
    @IsClosedEmbedding FinBlockSeq (ℕ → Finset ℕ) _
      (@Pi.topologicalSpace ℕ (fun _ ↦ Finset ℕ) (fun _ ↦ ⊥))
      DFunLike.coe := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  exact ⟨isEmbedding_coe, isClosed_range_coe⟩

/-- `FinBlockSeq` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space FinBlockSeq := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  have : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  exact isEmbedding_coe.t2Space

/-- `FinBlockSeq` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology FinBlockSeq := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  have : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  exact isInducing_coe.secondCountableTopology

/-- `FinBlockSeq` is a Polish space, being a closed subspace of `ℕ → Finset ℕ` with the discrete
topology on `Finset ℕ`. -/
instance instPolishSpace : PolishSpace FinBlockSeq := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  have : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  have : PolishSpace (ℕ → Finset ℕ) := TauCeti.polishSpace_pi_of_discreteTopology
  exact isClosedEmbedding_coe.polishSpace

/-- `FinBlockSeq` is a standard Borel space. -/
instance instStandardBorelSpace : StandardBorelSpace FinBlockSeq := inferInstance

private lemma isClopen_setOf_apply_eq (n : ℕ) (s : Finset ℕ) :
    IsClopen {A : FinBlockSeq | A n = s} := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  have : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  have hcont : Continuous (fun A : FinBlockSeq ↦ A n) :=
    (continuous_apply n).comp isInducing_coe.continuous
  simpa [Set.preimage] using (isClopen_discrete ({s} : Set (Finset ℕ))).preimage hcont

private lemma isClopen_setOf_apply_mem (n : ℕ) (S : Set (Finset ℕ)) :
    IsClopen {A : FinBlockSeq | A n ∈ S} := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  have : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  have hcont : Continuous (fun A : FinBlockSeq ↦ A n) :=
    (continuous_apply n).comp isInducing_coe.continuous
  simpa [Set.preimage] using (isClopen_discrete S).preimage hcont

/-- Basic cylinder `[a] = {A : FinBlockSeq | a.IsPrefixOf A}` determined by `a : FinBlockPrefix`. -/
@[expose] def cylinder (a : FinBlockPrefix) : Set FinBlockSeq :=
  {A : FinBlockSeq | a.IsPrefixOf A}

lemma cylinder_def (a : FinBlockPrefix) :
    cylinder a = {A : FinBlockSeq | a.IsPrefixOf A} := rfl

@[simp, grind =]
lemma mem_cylinder_iff {a : FinBlockPrefix} {A : FinBlockSeq} :
    A ∈ cylinder a ↔ a.IsPrefixOf A := Iff.rfl

@[simp, grind =]
lemma cylinder_empty : cylinder FinBlockPrefix.empty = Set.univ :=
  Set.eq_univ_of_forall FinBlockPrefix.empty_isPrefixOf

lemma take_mem_cylinder (A : FinBlockSeq) (n : ℕ) : A ∈ cylinder (A.take n) :=
  FinBlockPrefix.take_isPrefixOf A n

lemma cylinder_nonempty (a : FinBlockPrefix) : (cylinder a).Nonempty :=
  ⟨a.append (singletons.tailAfterPrefix a) (singletons.ltSeq_tailAfterPrefix a),
    a.isPrefixOf_append _ _⟩

/-- Every basic cylinder `FinBlockSeq.cylinder a` is clopen in `FinBlockSeq`. -/
theorem isClopen_cylinder (a : FinBlockPrefix) : IsClopen (cylinder a) := by
  have h : cylinder a = ⋂ i : Fin a.length, {A : FinBlockSeq | A i.1 = a[i.1]} := by
    ext A
    simp only [mem_cylinder_iff, FinBlockPrefix.isPrefixOf_iff_forall, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [h]
  exact ⟨isClosed_iInter fun i ↦ (isClopen_setOf_apply_eq i.1 a[i.1]).isClosed,
    isOpen_iInter_of_finite fun i ↦ (isClopen_setOf_apply_eq i.1 a[i.1]).isOpen⟩

/-- Every basic cylinder `FinBlockSeq.cylinder a` is open in `FinBlockSeq`. -/
theorem isOpen_cylinder (a : FinBlockPrefix) : IsOpen (cylinder a) :=
  (isClopen_cylinder a).isOpen

/-- Every basic cylinder `FinBlockSeq.cylinder a` is closed in `FinBlockSeq`. -/
theorem isClosed_cylinder (a : FinBlockPrefix) : IsClosed (cylinder a) :=
  (isClopen_cylinder a).isClosed

/-- Every basic cylinder `FinBlockSeq.cylinder a` is Borel measurable in `FinBlockSeq`. -/
@[measurability]
theorem measurableSet_cylinder (a : FinBlockPrefix) : MeasurableSet (cylinder a) :=
  (isOpen_cylinder a).measurableSet

/-- Neighborhood characterization in `FinBlockSeq` via cylinders `cylinder (A.take n)`. -/
theorem mem_nhds_iff_cylinder {A : FinBlockSeq} {U : Set FinBlockSeq} :
    U ∈ 𝓝 A ↔ ∃ n : ℕ, cylinder (A.take n) ⊆ U := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  refine ⟨fun hU ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨V, hVU, hVopen, hAV⟩ := mem_nhds_iff.mp hU
    obtain ⟨W, hWopen, rfl⟩ := isInducing_coe.isOpen_iff.mp hVopen
    obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp hWopen A hAV
    let n : ℕ := I.sup id + 1
    refine ⟨n, fun B hB ↦ hVU (hIsub fun i hiI ↦ ?_)⟩
    have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI)
    have hBi : B i = A i := by
      have hpre := FinBlockPrefix.isPrefixOf_iff_forall.mp hB i (by rw [length_take]; exact hi_lt)
      simpa only [getElem_take] using hpre
    exact hBi ▸ (hu i hiI).2
  · exact mem_nhds_iff.mpr ⟨cylinder (A.take n), hn, isOpen_cylinder _, take_mem_cylinder A n⟩

/-- The countable family `Set.range FinBlockSeq.cylinder` forms a topological basis of
`FinBlockSeq`. -/
theorem isTopologicalBasis_range_cylinder : IsTopologicalBasis (Set.range cylinder) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨a, ha⟩ ↦ ha ▸ isOpen_cylinder a) ?_
  intro A U hAU hU
  obtain ⟨n, hn⟩ := mem_nhds_iff_cylinder.mp (hU.mem_nhds hAU)
  exact ⟨cylinder (A.take n), ⟨A.take n, rfl⟩, take_mem_cylinder A n, hn⟩

/-- The Borel `σ`-algebra on `FinBlockSeq` is generated by `Set.range FinBlockSeq.cylinder`. -/
theorem borel_eq_generateFrom_range_cylinder :
    instMeasurableSpace = MeasurableSpace.generateFrom (Set.range cylinder) :=
  borel_eq_generateFrom_of_subbasis isTopologicalBasis_range_cylinder.eq_generateFrom

/-- Every principal downset `A.downset` (`A^{[∞]}`) is closed in `FinBlockSeq`. -/
theorem isClosed_downset (A : FinBlockSeq) : IsClosed A.downset := by
  let S : Set (Finset ℕ) := {s : Finset ℕ | ∃ hs : s.Nonempty, (⟨s, hs⟩ : FinNat) ∈ A.span}
  have h : A.downset = ⋂ n : ℕ, {B : FinBlockSeq | B n ∈ S} := by
    ext B
    simp only [mem_downset_iff, le_iff_forall_mem_span, Set.mem_iInter, Set.mem_ofPred_eq, S]
    exact ⟨fun h n ↦ ⟨B.nonempty n, h n⟩, fun h n ↦ let ⟨_, hs⟩ := h n; hs⟩
  rw [h]
  exact isClosed_iInter fun n ↦ (isClopen_setOf_apply_mem n S).isClosed

/-- Every principal downset `A.downset` is Borel measurable in `FinBlockSeq`. -/
@[measurability]
theorem measurableSet_downset (A : FinBlockSeq) : MeasurableSet A.downset :=
  (isClosed_downset A).measurableSet

end FinBlockSeq

end PolishTopology

section Witnesses

namespace FinBlockSeq

/-- The even singleton block sequence `n ↦ {2 * n}`. -/
@[expose] def evens : FinBlockSeq where
  toFun n := {2 * n}
  isFinBlockSeq' := ⟨fun n ↦ Finset.singleton_nonempty _, fun n a ha b hb ↦ by
    simp only [Finset.mem_singleton] at ha hb
    omega⟩

lemma evens_def : evens = ⟨fun n ↦ {2 * n}, evens.isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma evens_apply (n : ℕ) : evens n = {2 * n} := rfl

/-- The odd singleton block sequence `n ↦ {2 * n + 1}`. -/
@[expose] def odds : FinBlockSeq where
  toFun n := {2 * n + 1}
  isFinBlockSeq' := ⟨fun n ↦ Finset.singleton_nonempty _, fun n a ha b hb ↦ by
    simp only [Finset.mem_singleton] at ha hb
    omega⟩

lemma odds_def : odds = ⟨fun n ↦ {2 * n + 1}, odds.isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma odds_apply (n : ℕ) : odds n = {2 * n + 1} := rfl

/-- The two-element block sequence `n ↦ {2 * n, 2 * n + 1}`. -/
@[expose] def pairSum : FinBlockSeq where
  toFun n := {2 * n, 2 * n + 1}
  isFinBlockSeq' := ⟨fun n ↦ ⟨2 * n, by simp⟩, fun n a ha b hb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega⟩

lemma pairSum_def : pairSum = ⟨fun n ↦ {2 * n, 2 * n + 1}, pairSum.isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma pairSum_apply (n : ℕ) : pairSum n = {2 * n, 2 * n + 1} := rfl

/-- `evens ≤ singletons` holds in `FinBlockSeq`. -/
theorem evens_le_singletons : evens ≤ singletons := le_singletons evens

/-- `singletons ≤ evens` fails in `FinBlockSeq` (witnessed by `{1} ∉ evens.span`). -/
theorem not_singletons_le_evens : ¬ singletons ≤ evens := by
  intro h
  obtain ⟨I, _, hI⟩ := h (singletons.blockFinNat_mem_span 1)
  have h1 : (1 : ℕ) ∈ I.biUnion evens := hI ▸ Finset.mem_singleton_self 1
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h1
  simp only [evens_apply, Finset.mem_singleton] at hk
  omega

/-- `evens` and `odds` are incomparable under `≤`. -/
theorem not_evens_le_odds : ¬ evens ≤ odds := by
  intro h
  obtain ⟨I, _, hI⟩ := h (evens.blockFinNat_mem_span 0)
  have h0 : (0 : ℕ) ∈ I.biUnion odds := hI ▸ Finset.mem_singleton_self 0
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h0
  simp only [odds_apply, Finset.mem_singleton] at hk
  omega

/-- `odds ≤ evens` fails in `FinBlockSeq`. -/
theorem not_odds_le_evens : ¬ odds ≤ evens := by
  intro h
  obtain ⟨I, _, hI⟩ := h (odds.blockFinNat_mem_span 0)
  have h1 : (1 : ℕ) ∈ I.biUnion evens := hI ▸ Finset.mem_singleton_self 1
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h1
  simp only [evens_apply, Finset.mem_singleton] at hk
  omega

/-- `singletons.leStar singletons.tailShift` holds, whereas `singletons ≤ singletons.tailShift`
fails, separating `leStar` from `≤`. -/
theorem singletons_leStar_tailShift : singletons.leStar singletons.tailShift := by
  refine leStar_iff_eventually_mem_span.mpr ⟨1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨{m}, Finset.singleton_nonempty m, ?_⟩
  simp [Nat.add_comm]

/-- `singletons ≤ singletons.tailShift` fails, witnessing that `leStar` is strictly coarser
than `≤`. -/
theorem not_singletons_le_tailShift : ¬ singletons ≤ singletons.tailShift := by
  intro h
  obtain ⟨I, _, hI⟩ := h (singletons.blockFinNat_mem_span 0)
  have h0 : (0 : ℕ) ∈ I.biUnion singletons.tailShift := hI ▸ Finset.mem_singleton_self 0
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h0
  simp only [tailShift_apply, singletons_apply, Finset.mem_singleton] at hk
  omega

end FinBlockSeq

end Witnesses

end PaperLib.Order
