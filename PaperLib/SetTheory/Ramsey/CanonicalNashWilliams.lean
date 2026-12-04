module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Fin.Basic

/-!
# Infinite Ramsey, Erdős–Rado Canonical Ramsey, and Nash–Williams Barriers

This module develops foundational results of infinite Ramsey theory on `ℕ` under standard Lean
axioms.

## Main definitions

* `PaperLib.SetTheory.Ramsey.IsInitialSegmentOf`, `IsFinsetInitialSegment`,
  `IsProperInitialSegment`: finite initial segment relations on `ℕ`.
* `PaperLib.SetTheory.Ramsey.kElementSubsets`: the family `[M]^k` of `k`-element finite subsets.
* `PaperLib.SetTheory.Ramsey.IsCanonicalColoringOn`: canonical colorings of strictly increasing
  `k`-tuples with an essential coordinate pattern.
* `PaperLib.SetTheory.Ramsey.IsThinFamily`, `IsSpernerFamily`, `IsNashWilliamsFront`,
  `IsNashWilliamsBarrier`: thin and Sperner families, Nash–Williams fronts, and barriers.
* `PaperLib.SetTheory.Ramsey.restrictFamily`, `schreierFamily`, `frontNotBarrier`: family
  restriction, the Schreier barrier, and a front separating fronts from barriers.

## Main results

* `PaperLib.SetTheory.Ramsey.infiniteRamsey_finTuple_coloring` and
  `infiniteRamsey_kSubset_coloring`: infinite hypergraph Ramsey theorem (`ω → (ω)^k_c`).
* `PaperLib.SetTheory.Ramsey.konig_tree_infinite_branch`: König's infinity lemma for finitely
  branching prefix-closed trees of finite sequences of natural numbers.
* `PaperLib.SetTheory.Ramsey.finiteRamsey_multicolor_compactness` and `finiteRamsey_symmetric`:
  finite multicolor hypergraph Ramsey theorem via compactness.
* `PaperLib.SetTheory.Ramsey.erdosRado_canonicalRamsey_general` and
  `erdosRado_canonicalRamsey_fourTypes`: Erdős–Rado canonical Ramsey theorem and its four-type
  specialization for pairs.
* `PaperLib.SetTheory.Ramsey.schreierFamily_isNashWilliamsBarrier`,
  `kElementSubsets_isNashWilliamsBarrier`, and `frontNotBarrier_isFront_not_isBarrier`: barrier
  examples and strict separation of fronts from barriers.
* `PaperLib.SetTheory.Ramsey.nashWilliams_frontPartition_monochromatic`,
  `nashWilliams_barrierPartition_monochromatic`, and
  `nashWilliams_schreierPartition_monochromatic`: Nash–Williams partition theorem for fronts,
  barriers, and the Schreier family.

## References

* F. P. Ramsey, *On a Problem of Formal Logic*, Proc. London Math. Soc. s2-30 (1930), 264–286.
  DOI: `10.1112/plms/s2-30.1.264`.
* P. Erdős and R. Rado, *A Combinatorial Theorem*, J. London Math. Soc. s1-25 (1950), 249–255.
  DOI: `10.1112/jlms/s1-25.4.249`.
* C. St. J. A. Nash-Williams, *On well-quasi-ordering transfinite sequences*, Proc. Cambridge
  Philos. Soc. 61 (1965), 33–39. DOI: `10.1017/s0305004100038603`.
* R. L. Graham, *Rudiments of Ramsey Theory*, CBMS Regional Conference Series in Mathematics 45,
  AMS (1981). DOI: `10.1090/cbms/045`.
* S. A. Argyros and S. Todorčević, *Ramsey Methods in Analysis*, Birkhäuser (2005).
  DOI: `10.1007/3-7643-7360-1`.
* S. Todorčević, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies 174, Princeton
  University Press (2010). DOI: `10.1515/9781400835409`.
-/

namespace PaperLib.SetTheory.Ramsey

public section

/-! ## Section 1: Initial Segments and Uniform Families -/

/-- A finite set `s : Finset ℕ` is an initial segment of `A : Set ℕ` if `s ⊆ A` and every element
of `A` strictly below an element of `s` also lies in `s`. -/
def IsInitialSegmentOf (s : Finset ℕ) (A : Set ℕ) : Prop :=
  (s : Set ℕ) ⊆ A ∧ ∀ a ∈ A, ∀ b ∈ s, a < b → a ∈ s

/-- Unapplied definition lemma for `IsInitialSegmentOf`. -/
theorem isInitialSegmentOf_def :
    IsInitialSegmentOf = fun (s : Finset ℕ) (A : Set ℕ) ↦
      (s : Set ℕ) ⊆ A ∧ ∀ a ∈ A, ∀ b ∈ s, a < b → a ∈ s := by rfl

/-- Characterization of `IsInitialSegmentOf`. -/
theorem isInitialSegmentOf_iff (s : Finset ℕ) (A : Set ℕ) :
    IsInitialSegmentOf s A ↔ (s : Set ℕ) ⊆ A ∧ ∀ a ∈ A, ∀ b ∈ s, a < b → a ∈ s := Iff.rfl

/-- A finite set `s` is a finite initial segment of `t` if `s ⊆ t` and `s` is downward closed
within `t`. -/
def IsFinsetInitialSegment (s t : Finset ℕ) : Prop := s ⊆ t ∧ ∀ a ∈ t, ∀ b ∈ s, a < b → a ∈ s

/-- Unapplied definition lemma for `IsFinsetInitialSegment`. -/
theorem isFinsetInitialSegment_def :
    IsFinsetInitialSegment = fun s t ↦ s ⊆ t ∧ ∀ a ∈ t, ∀ b ∈ s, a < b → a ∈ s := by rfl

/-- Characterization of `IsFinsetInitialSegment`. -/
theorem isFinsetInitialSegment_iff (s t : Finset ℕ) :
    IsFinsetInitialSegment s t ↔ s ⊆ t ∧ ∀ a ∈ t, ∀ b ∈ s, a < b → a ∈ s := Iff.rfl

/-- A finite set `s` is a proper initial segment of `t` if `IsFinsetInitialSegment s t` and
`s ≠ t`. -/
def IsProperInitialSegment (s t : Finset ℕ) : Prop := IsFinsetInitialSegment s t ∧ s ≠ t

/-- Unapplied definition lemma for `IsProperInitialSegment`. -/
theorem isProperInitialSegment_def :
    IsProperInitialSegment = fun s t ↦ IsFinsetInitialSegment s t ∧ s ≠ t := by rfl

/-- Characterization of `IsProperInitialSegment`. -/
@[simp] theorem isProperInitialSegment_iff (s t : Finset ℕ) :
    IsProperInitialSegment s t ↔ IsFinsetInitialSegment s t ∧ s ≠ t := Iff.rfl

/-- The family of all `k`-element finite subsets of `M : Set ℕ`. -/
def kElementSubsets (M : Set ℕ) (k : ℕ) : Set (Finset ℕ) :=
  {s : Finset ℕ | (s : Set ℕ) ⊆ M ∧ s.card = k}

/-- Unapplied definition lemma for `kElementSubsets`. -/
theorem kElementSubsets_def :
    kElementSubsets = fun M k ↦ {s : Finset ℕ | (s : Set ℕ) ⊆ M ∧ s.card = k} := by rfl

/-- Membership characterization for `kElementSubsets`. -/
@[simp] theorem mem_kElementSubsets (M : Set ℕ) (k : ℕ) (s : Finset ℕ) :
    s ∈ kElementSubsets M k ↔ (s : Set ℕ) ⊆ M ∧ s.card = k := Iff.rfl

/-- The empty finset is an initial segment of every set of natural numbers. -/
theorem isInitialSegmentOf_empty (A : Set ℕ) : IsInitialSegmentOf ∅ A :=
  ⟨by simp, fun _ _ _ hb _ ↦ False.elim (Finset.notMem_empty _ hb)⟩

/-- `IsInitialSegmentOf` with a finite ambient set agrees with `IsFinsetInitialSegment`. -/
theorem isInitialSegmentOf_coe_iff (s t : Finset ℕ) :
    IsInitialSegmentOf s (t : Set ℕ) ↔ IsFinsetInitialSegment s t := by
  simp only [isInitialSegmentOf_iff, isFinsetInitialSegment_iff, Finset.coe_subset, Finset.mem_coe]

/-- Monotonicity of `IsInitialSegmentOf` under shrinking the ambient set while keeping `s`. -/
theorem IsInitialSegmentOf.mono_right {s : Finset ℕ} {A B : Set ℕ}
    (h : IsInitialSegmentOf s B) (hsA : (s : Set ℕ) ⊆ A) (hAB : A ⊆ B) :
    IsInitialSegmentOf s A := ⟨hsA, fun a ha b hb hab ↦ h.2 a (hAB ha) b hb hab⟩

/-- Reflexivity of `IsFinsetInitialSegment`. -/
theorem isFinsetInitialSegment_refl (s : Finset ℕ) : IsFinsetInitialSegment s s :=
  ⟨Finset.Subset.refl s, fun _ ha _ _ _ ↦ ha⟩

/-- The empty finset is an initial segment of every finset. -/
theorem isFinsetInitialSegment_empty (t : Finset ℕ) : IsFinsetInitialSegment ∅ t :=
  ⟨Finset.empty_subset t, fun _ _ _ hb _ ↦ False.elim (Finset.notMem_empty _ hb)⟩

/-- Transitivity of `IsFinsetInitialSegment`. -/
theorem IsFinsetInitialSegment.trans {r s t : Finset ℕ}
    (hrs : IsFinsetInitialSegment r s) (hst : IsFinsetInitialSegment s t) :
    IsFinsetInitialSegment r t :=
  ⟨hrs.1.trans hst.1, fun a ha b hb hab ↦ hrs.2 a (hst.2 a ha b (hrs.1 hb) hab) b hb hab⟩

/-- Antisymmetry of `IsFinsetInitialSegment`. -/
theorem IsFinsetInitialSegment.antisymm {s t : Finset ℕ}
    (hst : IsFinsetInitialSegment s t) (hts : IsFinsetInitialSegment t s) : s = t :=
  Finset.Subset.antisymm hst.1 hts.1

/-- Combining a finite initial segment with an ambient initial segment. -/
theorem IsFinsetInitialSegment.trans_set {s t : Finset ℕ} {A : Set ℕ}
    (hst : IsFinsetInitialSegment s t) (htA : IsInitialSegmentOf t A) :
    IsInitialSegmentOf s A :=
  ⟨(Finset.coe_subset.mpr hst.1).trans htA.1, fun a ha b hb hab ↦
    hst.2 a (htA.2 a ha b (hst.1 hb) hab) b hb hab⟩

/-- Irreflexivity of `IsProperInitialSegment`. -/
theorem isProperInitialSegment_irrefl (s : Finset ℕ) : ¬ IsProperInitialSegment s s :=
  fun h ↦ h.2 rfl

/-- Transitivity of `IsProperInitialSegment`. -/
theorem IsProperInitialSegment.trans {r s t : Finset ℕ}
    (hrs : IsProperInitialSegment r s) (hst : IsProperInitialSegment s t) :
    IsProperInitialSegment r t :=
  ⟨hrs.1.trans hst.1, fun hrt ↦ hrs.2 (hrs.1.antisymm (hrt ▸ hst.1))⟩

/-- A proper initial segment has strictly smaller cardinality. -/
theorem IsProperInitialSegment.card_lt {s t : Finset ℕ} (h : IsProperInitialSegment s t) :
    s.card < t.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.1.1, h.2⟩)

/-- Any two initial segments of the same set `A` are comparable under `IsFinsetInitialSegment`. -/
theorem isInitialSegmentOf_total {s t : Finset ℕ} {A : Set ℕ}
    (hs : IsInitialSegmentOf s A) (ht : IsInitialSegmentOf t A) :
    IsFinsetInitialSegment s t ∨ IsFinsetInitialSegment t s := by
  by_cases hst : s ⊆ t
  · exact Or.inl ⟨hst, fun a ha b hb hab ↦ hs.2 a (ht.1 ha) b hb hab⟩
  · right; rcases Finset.not_subset.mp hst with ⟨x, hxs, hxt⟩
    refine ⟨fun y hyt ↦ ?_, fun a ha b hb hab ↦ ht.2 a (hs.1 ha) b hb hab⟩
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · exact hs.2 y (ht.1 hyt) x hxs hyx
    · exact False.elim (hxt hyt)
    · exact False.elim (hxt (ht.2 x (hs.1 hxs) y hyt hxy))

/-- Two initial segments of the same set `A` with equal cardinality are equal. -/
theorem isInitialSegmentOf_eq_of_card_eq {s t : Finset ℕ} {A : Set ℕ}
    (hs : IsInitialSegmentOf s A) (ht : IsInitialSegmentOf t A) (hcard : s.card = t.card) :
    s = t :=
  (isInitialSegmentOf_total hs ht).elim (fun h ↦ Finset.eq_of_subset_of_card_le h.1 hcard.ge)
    (fun h ↦ (Finset.eq_of_subset_of_card_le h.1 hcard.le).symm)

/-- Every infinite subset `A ⊆ ℕ` admits an initial segment of any given cardinality `k`. -/
theorem exists_isInitialSegmentOf_card {A : Set ℕ} (hA : A.Infinite) (k : ℕ) :
    ∃ s : Finset ℕ, IsInitialSegmentOf s A ∧ s.card = k := by
  classical
  let e : ℕ → ℕ := Nat.nth (· ∈ A)
  have he_strict : StrictMono e := Nat.nth_strictMono hA
  refine ⟨(Finset.range k).image e, ⟨fun _ hx ↦ ?_, fun a ha b hb hab ↦ ?_⟩,
    by rw [Finset.card_image_of_injective _ he_strict.injective, Finset.card_range]⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨n, _, rfl⟩
    exact Nat.nth_mem_of_infinite hA n
  · rcases Finset.mem_image.mp hb with ⟨n, hn, rfl⟩
    have ha_eq : e (Nat.count (· ∈ A) a) = a := Nat.nth_count ha
    exact Finset.mem_image.mpr ⟨Nat.count (· ∈ A) a, Finset.mem_range.mpr
      (lt_trans (he_strict.lt_iff_lt.mp (ha_eq.symm ▸ hab)) (Finset.mem_range.mp hn)), ha_eq⟩

/-- Monotonicity of `kElementSubsets` in the ambient set. -/
theorem kElementSubsets_mono {M N : Set ℕ} (hMN : M ⊆ N) (k : ℕ) :
    kElementSubsets M k ⊆ kElementSubsets N k := fun _ hs ↦ ⟨hs.1.trans hMN, hs.2⟩

/-! ## Section 2: Infinite Hypergraph Ramsey, König's Lemma, and Finite Ramsey -/

private def tailAbove (A : Set ℕ) (a : ℕ) : Set ℕ := {x ∈ A | a < x}

private theorem tailAbove_subset (A : Set ℕ) (a : ℕ) : tailAbove A a ⊆ A := fun _ hx ↦ hx.1

private theorem tailAbove_infinite {A : Set ℕ} (hA : A.Infinite) (a : ℕ) :
    (tailAbove A a).Infinite := fun hfin ↦ hA ((hfin.union (Set.finite_Iic a)).subset fun x hx ↦
  if hax : a < x then Or.inl ⟨hx, hax⟩ else Or.inr (Nat.le_of_not_lt hax))

private def consEmb (a : ℕ) {k : ℕ} (f : Fin k ↪o ℕ) (h : ∀ i, a < f i) : Fin (k + 1) ↪o ℕ :=
  OrderEmbedding.ofStrictMono (Fin.cases a f) fun i j ↦ by
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => intro hij; exact False.elim (lt_irrefl _ hij)
      | succ j' => intro _; exact h j'
    | succ i' => induction j using Fin.cases with
      | zero => intro hij; exact False.elim (Nat.not_lt_zero _ hij)
      | succ j' => intro hij; exact f.strictMono (Fin.succ_lt_succ_iff.mp hij)

private def tailEmb {k : ℕ} (f : Fin (k + 1) ↪o ℕ) : Fin k ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i ↦ f i.succ) fun _ _ hij ↦
    f.strictMono (Fin.succ_lt_succ_iff.mpr hij)

private def finValEmb (k : ℕ) : Fin k ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i : Fin k ↦ (i : ℕ)) fun _ _ h ↦ h

private theorem ofStrictMono_apply {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} (h : StrictMono f) (x : α) : OrderEmbedding.ofStrictMono f h x = f x := rfl

/-- Infinite hypergraph Ramsey theorem (`ω → (ω)^k_c`) for finite colorings of strictly
increasing `k`-tuples in an infinite set of natural numbers. -/
theorem infiniteRamsey_finTuple_coloring {κ : Type*} [Finite κ] (k : ℕ) {A : Set ℕ}
    (hA : A.Infinite) (c : (Fin k ↪o ℕ) → κ) :
    ∃ (H : Set ℕ) (col : κ), H ⊆ A ∧ H.Infinite ∧
      ∀ f : Fin k ↪o ℕ, (∀ i, f i ∈ H) → c f = col := by
  classical
  induction k generalizing A with
  | zero =>
    exact ⟨A, c (finValEmb 0), Set.Subset.refl A, hA,
      fun f _ ↦ congrArg c (by ext i; exact Fin.elim0 i)⟩
  | succ k ih =>
    let colDefault : κ := c (finValEmb (k + 1))
    let step : {B : Set ℕ // B.Infinite} → {B : Set ℕ // B.Infinite} × ℕ × κ := fun S ↦
      let a : ℕ := S.2.nonempty.some
      let hrec := ih (tailAbove_infinite S.2 a) fun f ↦
        if h : ∀ i, a < f i then c (consEmb a f h) else colDefault
      (⟨hrec.choose, hrec.choose_spec.choose_spec.2.1⟩, a, hrec.choose_spec.choose)
    let state : ℕ → {B : Set ℕ // B.Infinite} := fun n ↦
      Nat.rec ⟨A, hA⟩ (fun _ prev ↦ (step prev).1) n
    let a : ℕ → ℕ := fun n ↦ (step (state n)).2.1
    let col : ℕ → κ := fun n ↦ (step (state n)).2.2
    have ha_mem : ∀ n, a n ∈ (state n).1 := fun n ↦ (state n).2.nonempty.some_mem
    have hstep_sub : ∀ n, (state (n + 1)).1 ⊆ tailAbove (state n).1 (a n) := fun n ↦
      (ih (tailAbove_infinite (state n).2 (state n).2.nonempty.some) _).choose_spec.choose_spec.1
    have hstep_mono : ∀ n, ∀ f : Fin k ↪o ℕ, ∀ hf : (∀ i, f i ∈ (state (n + 1)).1),
        c (consEmb (a n) f (fun i ↦ (hstep_sub n (hf i)).2)) = col n := by
      intro n f hf
      have hspec := (ih (tailAbove_infinite (state n).2 (state n).2.nonempty.some)
        (fun g ↦ if h : ∀ i, (state n).2.nonempty.some < g i then
          c (consEmb (state n).2.nonempty.some g h) else colDefault)).choose_spec.choose_spec.2.2
      have hgt : ∀ i, (state n).2.nonempty.some < f i := fun i ↦ (hstep_sub n (hf i)).2
      simpa [a, col, step, hgt] using hspec f hf
    have hstate_anti : ∀ {n m}, n ≤ m → (state m).1 ⊆ (state n).1 := by
      intro n m hnm; induction hnm with
      | refl => exact Set.Subset.refl _
      | step _ ih_le => exact ((hstep_sub _).trans (tailAbove_subset _ _)).trans ih_le
    have ha_lt_state : ∀ {n m}, n < m → a m ∈ (state (n + 1)).1 :=
      fun {_ m} hnm ↦ hstate_anti hnm (ha_mem m)
    have ha_strict : StrictMono a := fun n _ hnm ↦ (hstep_sub n (ha_lt_state hnm)).2
    obtain ⟨col₀, hcol₀_inf⟩ : ∃ col₀ : κ, {n : ℕ | col n = col₀}.Infinite := by
      by_contra hnone; push Not at hnone
      have hunion : (Set.univ : Set ℕ) = ⋃ x : κ, {n : ℕ | col n = x} := by ext n; simp
      exact Set.infinite_univ (hunion ▸ Set.finite_iUnion hnone)
    refine ⟨a '' {n : ℕ | col n = col₀}, col₀,
      by rintro _ ⟨n, _, rfl⟩; exact hstate_anti (Nat.zero_le n) (ha_mem n),
      hcol₀_inf.image ha_strict.injective.injOn, fun f hf ↦ ?_⟩
    rcases hf 0 with ⟨n, hn, hfn⟩
    have htail_mem : ∀ i : Fin k, tailEmb f i ∈ (state (n + 1)).1 := fun i ↦ by
      rcases hf i.succ with ⟨m, _, hfm⟩
      have hnm : n < m :=
        ha_strict.lt_iff_lt.mp (by rw [hfn, hfm]; exact f.strictMono (Fin.succ_pos i))
      change f i.succ ∈ (state (n + 1)).1
      rw [← hfm]; exact ha_lt_state hnm
    have hcons : consEmb (a n) (tailEmb f) (fun i ↦ (hstep_sub n (htail_mem i)).2) = f := by
      ext i; refine Fin.cases hfn (fun _ ↦ rfl) i
    rw [← hcons, hstep_mono n (tailEmb f) htail_mem, hn]

/-- Infinite hypergraph Ramsey theorem for colorings of `k`-element finite subsets of `ℕ`. -/
theorem infiniteRamsey_kSubset_coloring {κ : Type*} [Finite κ] (k : ℕ) {A : Set ℕ}
    (hA : A.Infinite) (c : {s : Finset ℕ // s.card = k} → κ) :
    ∃ (H : Set ℕ) (col : κ), H ⊆ A ∧ H.Infinite ∧
      ∀ (s : Finset ℕ) (hs : s.card = k), (s : Set ℕ) ⊆ H → c ⟨s, hs⟩ = col := by
  let cEmb : (Fin k ↪o ℕ) → κ := fun f ↦
    c ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]⟩
  obtain ⟨H, col, hHA, hHinf, hHmono⟩ := infiniteRamsey_finTuple_coloring k hA cEmb
  refine ⟨H, col, hHA, hHinf, fun s hs hsH ↦ ?_⟩
  let f : Fin k ↪o ℕ := s.orderEmbOfFin hs
  have himg : Finset.univ.image f = s := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                   exact Finset.orderEmbOfFin_mem s hs i)
    (by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin, hs])
  have hval := hHmono f fun i ↦ hsH (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem s hs i))
  dsimp only [cEmb] at hval; convert hval using 2; exact Subtype.ext himg.symm

/-- König's infinity lemma for prefix-closed finitely branching infinite trees of finite sequences
of natural numbers. -/
theorem konig_tree_infinite_branch (T : Set (List ℕ))
    (hprefix : ∀ l₁ l₂, l₁ <+: l₂ → l₂ ∈ T → l₁ ∈ T)
    (hfin : ∀ l ∈ T, {a : ℕ | l ++ [a] ∈ T}.Finite)
    (hinf : T.Infinite) :
    ∃ f : ℕ → ℕ, ∀ n : ℕ, (List.ofFn fun i : Fin n ↦ f i) ∈ T := by
  classical
  let IsGood : List ℕ → Prop := fun l ↦ {t ∈ T | l <+: t}.Infinite
  have hgood_mem : ∀ {l}, IsGood l → l ∈ T := fun hl ↦ by
    rcases hl.nonempty with ⟨t, htT, hlt⟩; exact hprefix _ t hlt htT
  have hgood_nil : IsGood [] := by
    have heq : {t ∈ T | [] <+: t} = T := by ext t; simp
    simpa [IsGood, heq] using hinf
  have hgood_step : ∀ {l}, IsGood l → ∃ a : ℕ, IsGood (l ++ [a]) := by
    intro l hl
    have hdiff : ({t ∈ T | l <+: t} \ {l}).Infinite := hl.sdiff (Set.finite_singleton l)
    have hcover : {t ∈ T | l <+: t} \ {l} ⊆
        ⋃ a ∈ {a : ℕ | l ++ [a] ∈ T}, {t ∈ T | l ++ [a] <+: t} := by
      rintro t ⟨⟨htT, ⟨r, rfl⟩⟩, hne⟩
      cases r with
      | nil => exact False.elim (hne (by simp))
      | cons a r' =>
        have hpref : l ++ [a] <+: l ++ a :: r' := ⟨r', by simp [List.append_assoc]⟩
        exact Set.mem_biUnion (hprefix _ _ hpref htT) ⟨htT, hpref⟩
    by_contra hnone; push Not at hnone
    exact hdiff (((hfin l (hgood_mem hl)).biUnion
      fun a _ ↦ Set.not_infinite.mp (hnone a)).subset hcover)
  let next : {l : List ℕ // IsGood l} → ℕ := fun s ↦ (hgood_step s.2).choose
  let branch : ℕ → {l : List ℕ // IsGood l} := fun n ↦ Nat.rec ⟨[], hgood_nil⟩
    (fun _ prev ↦ ⟨prev.1 ++ [next prev], (hgood_step prev.2).choose_spec⟩) n
  let f : ℕ → ℕ := fun n ↦ next (branch n)
  have hbranch_eq : ∀ n, (branch n).1 = List.ofFn (fun i : Fin n ↦ f i) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.ofFn_succ', List.concat_eq_append]; change (branch n).1 ++ [f n] = _
                   rw [ih]
  exact ⟨f, fun n ↦ hbranch_eq n ▸ hgood_mem (branch n).2⟩

private def initEmbNat {k' : ℕ} (f : Fin (k' + 1) ↪o ℕ) : Fin k' ↪o Fin (f (Fin.last k')) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨f i.castSucc, f.strictMono (Fin.castSucc_lt_last i)⟩)
    (fun _ _ h ↦ f.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h))

private def initEmbFin {k' N : ℕ} (f : Fin (k' + 1) ↪o Fin N) :
    Fin k' ↪o Fin (f (Fin.last k')).1 :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(f i.castSucc).1, f.strictMono (Fin.castSucc_lt_last i)⟩)
    (fun _ _ h ↦ f.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h))

private def snocEmbFin {k' N : ℕ} (m : Fin N) (g : Fin k' ↪o Fin m.1) : Fin (k' + 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono
    (Fin.snoc (α := fun _ ↦ Fin N) (fun i : Fin k' ↦ ⟨(g i).1, lt_trans (g i).2 m.2⟩) m) <| by
    intro i j; induction i using Fin.lastCases with
    | last => intro hij; exact False.elim (Nat.not_lt.mpr (Fin.le_last j) hij)
    | cast i' => induction j using Fin.lastCases with
      | last => intro _; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (g i').2
      | cast j' => intro hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                   exact g.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)

private theorem snocEmbFin_last {k' N : ℕ} (m : Fin N) (g : Fin k' ↪o Fin m.1) :
    snocEmbFin m g (Fin.last k') = m :=
  Fin.snoc_last (α := fun _ ↦ Fin N) m (fun i : Fin k' ↦ ⟨(g i).1, lt_trans (g i).2 m.2⟩)

private theorem snocEmbFin_castSucc {k' N : ℕ} (m : Fin N) (g : Fin k' ↪o Fin m.1) (i : Fin k') :
    (snocEmbFin m g i.castSucc).1 = (g i).1 := by
  rw [show snocEmbFin m g i.castSucc = ⟨(g i).1, lt_trans (g i).2 m.2⟩ from
    Fin.snoc_castSucc (α := fun _ ↦ Fin N) m
      (fun j : Fin k' ↦ ⟨(g j).1, lt_trans (g j).2 m.2⟩) i]

/-- Finite multicolor hypergraph Ramsey theorem `R(k; r₁, …, r_c)`, derived from the infinite
Ramsey theorem via König's lemma compactness. -/
theorem finiteRamsey_multicolor_compactness {κ : Type*} [Finite κ] (k : ℕ) (r : κ → ℕ) :
    ∃ N : ℕ, ∀ c : (Fin k ↪o Fin N) → κ,
      ∃ (col : κ) (g : Fin (r col) ↪o Fin N),
        ∀ f : Fin k ↪o Fin (r col), c (f.trans g) = col := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  cases k with
  | zero =>
    by_cases hκ : IsEmpty κ
    · exact ⟨0, fun c ↦ False.elim (hκ.false (c (OrderEmbedding.ofStrictMono Fin.elim0
        (fun i ↦ Fin.elim0 i))))⟩
    · refine ⟨Finset.univ.sup r, fun c ↦ ?_⟩
      let e₀ : Fin 0 ↪o Fin (Finset.univ.sup r) :=
        OrderEmbedding.ofStrictMono Fin.elim0 (fun i ↦ Fin.elim0 i)
      exact ⟨c e₀, Fin.castLEOrderEmb (Finset.le_sup (f := r) (Finset.mem_univ (c e₀))),
        fun f ↦ congrArg c (by ext i; exact Fin.elim0 i)⟩
  | succ k' =>
    have hfinEmb : ∀ m : ℕ, Finite (Fin k' ↪o Fin m) := fun m ↦
      Finite.of_injective (fun f : Fin k' ↪o Fin m ↦ (f : Fin k' → Fin m))
        (fun _ _ h ↦ DFunLike.ext' h)
    let Level : ℕ → Type _ := fun m ↦ (Fin k' ↪o Fin m) → κ
    have _ : ∀ m : ℕ, Finite (Level m) := fun m ↦ let _ := hfinEmb m; inferInstance
    let cardL : ℕ → ℕ := fun m ↦ let _ := Fintype.ofFinite (Level m); Fintype.card (Level m)
    let equivL : ∀ m : ℕ, Level m ≃ Fin (cardL m) := fun m ↦
      let _ := Fintype.ofFinite (Level m); Fintype.equivFin (Level m)
    let IsValid : List ℕ → Prop := fun l ↦ ∀ i : Fin l.length, l[i] < cardL i.1
    let decode : (l : List ℕ) → IsValid l → (Fin (k' + 1) ↪o Fin l.length) → κ := fun l hl f ↦
      ((equivL (f (Fin.last k')).1).symm ⟨l[f (Fin.last k')], hl (f (Fin.last k'))⟩) (initEmbFin f)
    let IsBad : (N : ℕ) → ((Fin (k' + 1) ↪o Fin N) → κ) → Prop := fun N c ↦
      ¬ ∃ (col : κ) (g : Fin (r col) ↪o Fin N),
        ∀ f : Fin (k' + 1) ↪o Fin (r col), c (f.trans g) = col
    let T : Set (List ℕ) := {l : List ℕ | ∃ hl : IsValid l, IsBad l.length (decode l hl)}
    by_contra hno; push Not at hno
    have hprefix : ∀ l₁ l₂, l₁ <+: l₂ → l₂ ∈ T → l₁ ∈ T := by
      intro l₁ l₂ hpref ⟨hl₂_val, hl₂_bad⟩
      have hlen : l₁.length ≤ l₂.length := hpref.length_le
      have hget : ∀ i : Fin l₁.length, l₁[i.1] = l₂[i.1]'(lt_of_lt_of_le i.2 hlen) := fun i ↦ by
        rcases hpref with ⟨_, rfl⟩; exact (List.getElem_append_left i.2).symm
      have hl₁_val : IsValid l₁ := fun i ↦ by
        change l₁[i.1] < cardL i.1; rw [hget i]; exact hl₂_val ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
      refine ⟨hl₁_val, fun ⟨col, g, hg⟩ ↦
        hl₂_bad ⟨col, g.trans (Fin.castLEOrderEmb hlen), fun f ↦ Eq.trans ?_ (hg f)⟩⟩
      dsimp only [decode]
      have hinit : initEmbFin (f.trans (g.trans (Fin.castLEOrderEmb hlen))) =
          initEmbFin (f.trans g) := by ext i; rfl
      simp only [hinit]
      exact congrFun (congrArg (equivL ((f.trans g) (Fin.last k')).1).symm
        (Fin.ext (hget ((f.trans g) (Fin.last k'))).symm :
          (⟨l₂[(f.trans (g.trans (Fin.castLEOrderEmb hlen))) (Fin.last k')], hl₂_val _⟩ :
            Fin (cardL ((f.trans g) (Fin.last k')).1)) = ⟨l₁[(f.trans g) (Fin.last k')], _⟩)) _
    have hfinT : ∀ l ∈ T, {a : ℕ | l ++ [a] ∈ T}.Finite := fun l _ ↦
      (Set.finite_Iio (cardL l.length)).subset fun a ⟨hval, _⟩ ↦ by
        simpa using hval ⟨l.length, by simp⟩
    have hexists_len : ∀ N : ℕ, ∃ l ∈ T, l.length = N := fun N ↦ by
      rcases hno N with ⟨c, hc_bad⟩
      let enc : List ℕ := List.ofFn fun m : Fin N ↦
        (equivL m.1 (fun g : Fin k' ↪o Fin m.1 ↦ c (snocEmbFin m g))).1
      have henc_len : enc.length = N := List.length_ofFn
      have henc_val : IsValid enc := fun i ↦ by
        have hi : i.1 < N := henc_len ▸ i.2
        change enc[i.1] < cardL i.1
        rw [show enc[i.1] = (equivL i.1 (fun g ↦ c (snocEmbFin ⟨i.1, hi⟩ g))).1 by
          dsimp only [enc]; rw [List.getElem_ofFn]]
        exact (equivL i.1 _).2
      have hdec_eq : ∀ f : Fin (k' + 1) ↪o Fin enc.length,
          decode enc henc_val f = c (f.trans (Fin.castOrderIso henc_len).toOrderEmbedding) := by
        intro f; dsimp only [decode]
        set m : Fin enc.length := f (Fin.last k')
        have hmN : m.1 < N := henc_len ▸ m.2
        have hget : enc[m.1] = (equivL m.1 (fun g ↦ c (snocEmbFin ⟨m.1, hmN⟩ g))).1 := by
          dsimp only [enc]; rw [List.getElem_ofFn]
        rw [show (⟨enc[m], henc_val m⟩ : Fin (cardL m.1)) =
            equivL m.1 (fun g ↦ c (snocEmbFin ⟨m.1, hmN⟩ g)) from Fin.ext hget,
          Equiv.symm_apply_apply]
        congr 1; ext i; induction i using Fin.lastCases with
        | last => rw [snocEmbFin_last]; rfl
        | cast i' => rw [snocEmbFin_castSucc]; rfl
      refine ⟨enc, ⟨henc_val, fun ⟨col, g, hg⟩ ↦ ?_⟩, henc_len⟩
      rcases hc_bad col (g.trans (Fin.castOrderIso henc_len).toOrderEmbedding) with ⟨f, hf⟩
      exact hf (by rw [show f.trans (g.trans (Fin.castOrderIso henc_len).toOrderEmbedding) =
        (f.trans g).trans (Fin.castOrderIso henc_len).toOrderEmbedding from rfl,
        ← hdec_eq (f.trans g), hg f])
    have hinfT : T.Infinite := fun hfin ↦ Set.infinite_univ <| by
      have huniv : List.length '' T = Set.univ := by
        ext N; simp only [Set.mem_image, Set.mem_univ, iff_true]; exact hexists_len N
      exact huniv ▸ hfin.image List.length
    obtain ⟨b, hb⟩ := konig_tree_infinite_branch T hprefix hfinT hinfT
    have hb_lt : ∀ m : ℕ, b m < cardL m := fun m ↦ by
      rcases hb (m + 1) with ⟨hval, _⟩
      let lm : List ℕ := List.ofFn fun i : Fin (m + 1) ↦ b i
      have h : lm[m]'(by rw [List.length_ofFn]; exact Nat.lt_succ_self m) < cardL m :=
        hval ⟨m, by rw [List.length_ofFn]; exact Nat.lt_succ_self m⟩
      rw [show lm[m]'(by rw [List.length_ofFn]; exact Nat.lt_succ_self m) = b m by
        dsimp only [lm]; rw [List.getElem_ofFn]] at h
      exact h
    let C : (Fin (k' + 1) ↪o ℕ) → κ := fun f ↦
      ((equivL (f (Fin.last k'))).symm ⟨b (f (Fin.last k')), hb_lt _⟩) (initEmbNat f)
    obtain ⟨H, col, _, hHinf, hHmono⟩ :=
      infiniteRamsey_finTuple_coloring (k' + 1) Set.infinite_univ C
    let e : ℕ → ℕ := Nat.nth (· ∈ H)
    have he_strict : StrictMono e := Nat.nth_strictMono hHinf
    let N : ℕ := e (r col) + 1
    let lN : List ℕ := List.ofFn fun i : Fin N ↦ b i
    have hlN_len : lN.length = N := List.length_ofFn
    rcases hb N with ⟨hlN_val, hlN_bad⟩
    let g : Fin (r col) ↪o Fin lN.length := OrderEmbedding.ofStrictMono
      (fun i : Fin (r col) ↦ ⟨e i.1, hlN_len ▸ Nat.lt_succ_of_lt (he_strict i.2)⟩)
      (fun _ _ hij ↦ he_strict hij)
    refine hlN_bad ⟨col, g, fun f ↦ ?_⟩
    let fNat : Fin (k' + 1) ↪o ℕ := (f.trans g).trans (finValEmb lN.length)
    have hdec_C : decode lN hlN_val (f.trans g) = C fNat := by
      dsimp only [decode, C, fNat, finValEmb]
      have hm_eq : lN[((f.trans g) (Fin.last k')).1] = b ((f.trans g) (Fin.last k')).1 := by
        dsimp only [lN]; rw [List.getElem_ofFn]
      have hinit_eq : initEmbFin (f.trans g) =
          initEmbNat ((f.trans g).trans (finValEmb lN.length)) := by ext i; rfl
      simp only [hinit_eq]
      exact congrFun (congrArg (equivL ((f.trans g) (Fin.last k')).1).symm
        (Fin.ext hm_eq : (⟨lN[(f.trans g) (Fin.last k')], hlN_val _⟩ :
          Fin (cardL ((f.trans g) (Fin.last k')).1)) = ⟨b _, hb_lt _⟩)) _
    rw [hdec_C]; exact hHmono fNat (fun i ↦ Nat.nth_mem_of_infinite hHinf (f i).1)

/-- Symmetric finite hypergraph Ramsey theorem: for every `k`, number of colors `c`, and target
clique size `m`, there exists `N` such that every `c`-coloring of `k`-tuples in `Fin N` has a
monochromatic `m`-tuple. -/
theorem finiteRamsey_symmetric (k c m : ℕ) :
    ∃ N : ℕ, ∀ col : (Fin k ↪o Fin N) → Fin c,
      ∃ (j : Fin c) (g : Fin m ↪o Fin N),
        ∀ f : Fin k ↪o Fin m, col (f.trans g) = j :=
  finiteRamsey_multicolor_compactness (κ := Fin c) k (fun _ ↦ m)

/-! ## Section 3: Erdős–Rado Canonical Ramsey Theorem -/

/-- A coloring `c : (Fin k ↪o ℕ) → α` is canonical on `H : Set ℕ` with essential coordinate set
`I : Finset (Fin k)` if two `k`-tuples in `H` receive the same color if and only if they agree on
all coordinates in `I`. -/
def IsCanonicalColoringOn {α : Type*} (k : ℕ) (c : (Fin k ↪o ℕ) → α) (H : Set ℕ)
    (I : Finset (Fin k)) : Prop :=
  ∀ f g : Fin k ↪o ℕ, (∀ i, f i ∈ H) → (∀ i, g i ∈ H) → (c f = c g ↔ ∀ i ∈ I, f i = g i)

/-- Unapplied definition lemma for `IsCanonicalColoringOn`. -/
theorem isCanonicalColoringOn_def {α : Type*} :
    @IsCanonicalColoringOn α = fun k c H I ↦
      ∀ f g : Fin k ↪o ℕ, (∀ i, f i ∈ H) → (∀ i, g i ∈ H) → (c f = c g ↔ ∀ i ∈ I, f i = g i) := by
  rfl

/-- Characterization of `IsCanonicalColoringOn`. -/
theorem isCanonicalColoringOn_iff {α : Type*} (k : ℕ) (c : (Fin k ↪o ℕ) → α) (H : Set ℕ)
    (I : Finset (Fin k)) :
    IsCanonicalColoringOn k c H I ↔
      ∀ f g : Fin k ↪o ℕ, (∀ i, f i ∈ H) → (∀ i, g i ∈ H) → (c f = c g ↔ ∀ i ∈ I, f i = g i) :=
  Iff.rfl

/-- Monotonicity of `IsCanonicalColoringOn` under passing to a subset `H' ⊆ H`. -/
theorem IsCanonicalColoringOn.mono {α : Type*} {k : ℕ} {c : (Fin k ↪o ℕ) → α}
    {H H' : Set ℕ} {I : Finset (Fin k)} (h : IsCanonicalColoringOn k c H I) (hH' : H' ⊆ H) :
    IsCanonicalColoringOn k c H' I :=
  fun f g hf hg ↦ h f g (fun i ↦ hH' (hf i)) (fun i ↦ hH' (hg i))

/-- On an infinite set `H`, the essential coordinate pattern `I` of a canonical coloring is
unique. -/
theorem IsCanonicalColoringOn.pattern_unique {α : Type*} {k : ℕ} {c : (Fin k ↪o ℕ) → α}
    {H : Set ℕ} {I₁ I₂ : Finset (Fin k)} (hH : H.Infinite)
    (h₁ : IsCanonicalColoringOn k c H I₁) (h₂ : IsCanonicalColoringOn k c H I₂) : I₁ = I₂ := by
  classical
  let e : ℕ → ℕ := Nat.nth (· ∈ H)
  have he_mem : ∀ n, e n ∈ H := fun n ↦ Nat.nth_mem_of_infinite hH n
  have he_strict : StrictMono e := Nat.nth_strictMono hH
  have hsub : ∀ {J₁ J₂ : Finset (Fin k)},
      IsCanonicalColoringOn k c H J₁ → IsCanonicalColoringOn k c H J₂ → J₁ ⊆ J₂ := by
    intro J₁ J₂ hJ₁ hJ₂ i₀ hi₀; by_contra hi₀_not
    let f : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono
      (fun j : Fin k ↦ e (if j ≤ i₀ then j.1 else j.1 + 1))
      (fun _ _ _ ↦ he_strict (by split_ifs <;> omega))
    let g : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono
      (fun j : Fin k ↦ e (if j < i₀ then j.1 else j.1 + 1))
      (fun _ _ _ ↦ he_strict (by split_ifs <;> omega))
    have hfg_eq : ∀ j ∈ J₂, f j = g j := fun j hj ↦ by
      have hjne : j ≠ i₀ := fun hjeq ↦ hi₀_not (hjeq ▸ hj)
      change e (if j ≤ i₀ then j.1 else j.1 + 1) = e (if j < i₀ then j.1 else j.1 + 1)
      by_cases hlt : j < i₀
      · simp [hlt, le_of_lt hlt]
      · simp [hlt, show ¬ j ≤ i₀ from fun hle ↦ hjne (le_antisymm hle (not_lt.mp hlt))]
    have hi₀_eq : f i₀ = g i₀ := (hJ₁ f g (fun _ ↦ he_mem _) (fun _ ↦ he_mem _)).mp
      ((hJ₂ f g (fun _ ↦ he_mem _) (fun _ ↦ he_mem _)).mpr hfg_eq) i₀ hi₀
    have hval := he_strict.injective hi₀_eq
    change (if i₀ ≤ i₀ then i₀.1 else i₀.1 + 1) = (if i₀ < i₀ then i₀.1 else i₀.1 + 1) at hval
    simp at hval
  exact Finset.Subset.antisymm (hsub h₁ h₂) (hsub h₂ h₁)

private def SameRelOrder {k : ℕ} (f₁ g₁ f₂ g₂ : Fin k ↪o ℕ) : Prop :=
  ∀ i j : Fin k, (f₁ i < g₁ j ↔ f₂ i < g₂ j) ∧ (g₁ j < f₁ i ↔ g₂ j < f₂ i)

private theorem sameRelOrder_eq_iff {k : ℕ} {f₁ g₁ f₂ g₂ : Fin k ↪o ℕ}
    (h : SameRelOrder f₁ g₁ f₂ g₂) (i j : Fin k) : f₁ i = g₁ j ↔ f₂ i = g₂ j :=
  ⟨fun heq ↦ le_antisymm (not_lt.mp fun hlt ↦ not_lt.mpr heq.le ((h i j).2.mpr hlt))
      (not_lt.mp fun hlt ↦ not_lt.mpr heq.ge ((h i j).1.mpr hlt)),
   fun heq ↦ le_antisymm (not_lt.mp fun hlt ↦ not_lt.mpr heq.le ((h i j).2.mp hlt))
      (not_lt.mp fun hlt ↦ not_lt.mpr heq.ge ((h i j).1.mp hlt))⟩

private theorem exists_finset_extend_above {H₀ : Set ℕ} (hH₀ : H₀.Infinite) {m : ℕ}
    (S : Finset ℕ) (hSH₀ : (S : Set ℕ) ⊆ H₀) (hcard : S.card ≤ m) :
    ∃ T : Finset ℕ, S ⊆ T ∧ (T : Set ℕ) ⊆ H₀ ∧ T.card = m ∧
      ∀ x ∈ S, ∀ y ∈ T, y ∉ S → x < y := by
  classical
  obtain ⟨R, hRseg, hRcard⟩ :=
    exists_isInitialSegmentOf_card (tailAbove_infinite hH₀ (S.sup id)) (m - S.card)
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun _ hxS hxR ↦
    Nat.not_lt.mpr (Finset.le_sup (f := id) hxS) (hRseg.1 (Finset.mem_coe.mpr hxR)).2
  refine ⟨S ∪ R, Finset.subset_union_left,
    fun _ hx ↦ (Finset.mem_union.mp (Finset.mem_coe.mp hx)).elim
      (fun h ↦ hSH₀ (Finset.mem_coe.mpr h)) (fun h ↦ (hRseg.1 (Finset.mem_coe.mpr h)).1),
    by rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega, fun _ hxS _ hyT hyS ↦
    lt_of_le_of_lt (Finset.le_sup (f := id) hxS)
      (hRseg.1 (Finset.mem_coe.mpr ((Finset.mem_union.mp hyT).resolve_left hyS))).2⟩

private theorem sameRelOrder_color_iff {α : Type*} {k : ℕ} {c : (Fin k ↪o ℕ) → α}
    {H₀ : Set ℕ} (hH₀ : H₀.Infinite)
    {P : (Fin k ↪o Fin (2 * k)) → (Fin k ↪o Fin (2 * k)) → Bool}
    (hP : ∀ h : Fin (2 * k) ↪o ℕ, (∀ r, h r ∈ H₀) →
      ∀ u v : Fin k ↪o Fin (2 * k), c (u.trans h) = c (v.trans h) ↔ P u v = true)
    {f₁ g₁ f₂ g₂ : Fin k ↪o ℕ}
    (hf₁ : ∀ i, f₁ i ∈ H₀) (hg₁ : ∀ i, g₁ i ∈ H₀)
    (hf₂ : ∀ i, f₂ i ∈ H₀) (hg₂ : ∀ i, g₂ i ∈ H₀)
    (hord : SameRelOrder f₁ g₁ f₂ g₂) : c f₁ = c g₁ ↔ c f₂ = c g₂ := by
  classical
  let S₁ := Finset.univ.image f₁ ∪ Finset.univ.image g₁
  let S₂ := Finset.univ.image f₂ ∪ Finset.univ.image g₂
  have mkExt : ∀ (f g : Fin k ↪o ℕ), (∀ i, f i ∈ H₀) → (∀ i, g i ∈ H₀) →
      ∃ T : Finset ℕ, Finset.univ.image f ∪ Finset.univ.image g ⊆ T ∧ (T : Set ℕ) ⊆ H₀ ∧
        T.card = 2 * k ∧ ∀ x ∈ Finset.univ.image f ∪ Finset.univ.image g,
          ∀ y ∈ T, y ∉ Finset.univ.image f ∪ Finset.univ.image g → x < y := fun f g hf hg ↦
    exists_finset_extend_above hH₀ _
      (fun _ hx ↦ (Finset.mem_union.mp (Finset.mem_coe.mp hx)).elim
        (fun h ↦ by rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩; exact hf i)
        (fun h ↦ by rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩; exact hg i))
      ((Finset.card_union_le _ _).trans <| by
        have h1 : (Finset.univ.image f).card ≤ k := Finset.card_image_le.trans (by simp)
        have h2 : (Finset.univ.image g).card ≤ k := Finset.card_image_le.trans (by simp)
        omega)
  obtain ⟨T₁, hS₁T₁, hT₁H₀, hT₁card, hT₁above⟩ := mkExt f₁ g₁ hf₁ hg₁
  obtain ⟨T₂, hS₂T₂, hT₂H₀, hT₂card, hT₂above⟩ := mkExt f₂ g₂ hf₂ hg₂
  have liftEmb : ∀ (f : Fin k ↪o ℕ) (S T : Finset ℕ) (hST : S ⊆ T) (hcard : T.card = 2 * k)
      (_ : ∀ x ∈ S, ∀ y ∈ T, y ∉ S → x < y) (_ : ∀ i, f i ∈ S),
      ∃ u : Fin k ↪o Fin (2 * k), u.trans (T.orderEmbOfFin hcard) = f ∧
        ∀ i, (u i).1 = (S.filter (· < f i)).card := fun f S T hST hcard habove hfS ↦ by
    have hsurj : Finset.univ.image (T.orderEmbOfFin hcard) = T :=
      Finset.eq_of_subset_of_card_le
        (fun _ hy ↦ by rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
                       exact T.orderEmbOfFin_mem hcard r)
        (by rw [Finset.card_image_of_injective _ (T.orderEmbOfFin hcard).injective,
          Finset.card_fin, hcard])
    have hrank : ∀ x ∈ S, ∃ r : Fin (2 * k),
        T.orderEmbOfFin hcard r = x ∧ r.1 = (S.filter (· < x)).card := fun x hx ↦ by
      rcases Finset.mem_image.mp (hsurj.symm ▸ hST hx) with ⟨r, _, hr⟩
      refine ⟨r, hr, ?_⟩
      have hflt : T.filter (· < x) = S.filter (· < x) := by
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hyT, hyx⟩ ↦ ⟨by_contra fun hyS ↦
          Nat.not_lt.mpr (le_of_lt hyx) (habove x hx y hyT hyS), hyx⟩,
          fun ⟨hyS, hyx⟩ ↦ ⟨hST hyS, hyx⟩⟩
      have himg : (Finset.univ.filter (· < r)).image (T.orderEmbOfFin hcard) =
          T.filter (· < x) := by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hjr, hjy⟩ ↦ ⟨hjy ▸ T.orderEmbOfFin_mem hcard j,
          hjy ▸ hr ▸ (T.orderEmbOfFin hcard).strictMono hjr⟩, fun ⟨hyT, hyx⟩ ↦ ?_⟩
        rcases Finset.mem_image.mp (hsurj.symm ▸ hyT) with ⟨j, _, rfl⟩
        exact ⟨j, (T.orderEmbOfFin hcard).strictMono.lt_iff_lt.mp (hr.symm ▸ hyx), rfl⟩
      have hbij : (Finset.univ.filter (· < r)).image Fin.val = Finset.range r.1 := by
        ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨_, hjr, hjn⟩ ↦ hjn ▸ hjr, fun hn ↦ ⟨⟨n, lt_trans hn r.2⟩, hn, rfl⟩⟩
      rw [← hflt, ← himg, Finset.card_image_of_injective _ (T.orderEmbOfFin hcard).injective,
        ← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    choose u hu_eq hu_card using fun i ↦ hrank (f i) (hfS i)
    exact ⟨OrderEmbedding.ofStrictMono u fun _ _ hij ↦
      (T.orderEmbOfFin hcard).strictMono.lt_iff_lt.mp
        (by rw [hu_eq, hu_eq]; exact f.strictMono hij), by ext i; exact hu_eq i, hu_card⟩
  let ψ : ℕ → ℕ := fun x ↦ if h : ∃ a : Fin k, f₁ a = x then f₂ h.choose
    else if h' : ∃ b : Fin k, g₁ b = x then g₂ h'.choose else 0
  have hψ_f : ∀ a, ψ (f₁ a) = f₂ a := fun a ↦ by
    have hex : ∃ a', f₁ a' = f₁ a := ⟨a, rfl⟩
    simp only [ψ, hex, ↓reduceDIte]; exact congrArg f₂ (f₁.injective hex.choose_spec)
  have hψ_g : ∀ b, ψ (g₁ b) = g₂ b := fun b ↦ by
    by_cases hex : ∃ a, f₁ a = g₁ b
    · simp only [ψ, hex, ↓reduceDIte]
      exact (sameRelOrder_eq_iff hord hex.choose b).mp hex.choose_spec
    · have hex' : ∃ b', g₁ b' = g₁ b := ⟨b, rfl⟩
      simp only [ψ, hex, hex', ↓reduceDIte]; exact congrArg g₂ (g₁.injective hex'.choose_spec)
  have hψ_lt : ∀ x ∈ S₁, ∀ y ∈ S₁, x < y ↔ ψ x < ψ y := fun x hx y hy ↦ by
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_image.mp hx with ⟨a, _,
      rfl⟩ <;>
    rcases Finset.mem_union.mp hy with hy | hy <;> rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    · simp only [hψ_f, f₁.strictMono.lt_iff_lt, f₂.strictMono.lt_iff_lt]
    · simp only [hψ_f, hψ_g]; exact (hord a b).1
    · simp only [hψ_f, hψ_g]; exact (hord b a).2
    · simp only [hψ_g, g₁.strictMono.lt_iff_lt, g₂.strictMono.lt_iff_lt]
  have hψ_card : ∀ x ∈ S₁, (S₁.filter (· < x)).card = (S₂.filter (· < ψ x)).card := fun x hx ↦
    Finset.card_bij (fun y _ ↦ ψ y)
      (fun y hy ↦ by
        rcases Finset.mem_filter.mp hy with ⟨hyS₁, hyx⟩
        refine Finset.mem_filter.mpr ⟨?_, (hψ_lt y hyS₁ x hx).mp hyx⟩
        rcases Finset.mem_union.mp hyS₁ with h | h <;> rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩
        · rw [hψ_f]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
        · rw [hψ_g]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp)))
      (fun y₁ hy₁ y₂ hy₂ hEq ↦ (lt_trichotomy y₁ y₂).elim
        (fun hlt ↦ False.elim (lt_irrefl _ (hEq ▸ (hψ_lt _ (Finset.mem_filter.mp hy₁).1 _
          (Finset.mem_filter.mp hy₂).1).mp hlt)))
        (fun h ↦ h.elim id fun hgt ↦ False.elim (lt_irrefl _ (hEq ▸ (hψ_lt _
          (Finset.mem_filter.mp hy₂).1 _ (Finset.mem_filter.mp hy₁).1).mp hgt))))
      (fun z hz ↦ by
        rcases Finset.mem_filter.mp hz with ⟨hzS₂, hzx⟩
        rcases Finset.mem_union.mp hzS₂ with h | h <;> rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩
        · have ha : f₁ a ∈ S₁ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
          exact ⟨f₁ a, Finset.mem_filter.mpr ⟨ha, (hψ_lt _ ha x hx).mpr (by rwa [hψ_f])⟩, hψ_f a⟩
        · have ha : g₁ a ∈ S₁ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
          exact ⟨g₁ a, Finset.mem_filter.mpr ⟨ha, (hψ_lt _ ha x hx).mpr (by rwa [hψ_g])⟩, hψ_g a⟩)
  obtain ⟨u₁, hu₁_eq, hu₁_c⟩ := liftEmb f₁ S₁ T₁ hS₁T₁ hT₁card hT₁above
    (fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ (Finset.mem_univ i)))
  obtain ⟨v₁, hv₁_eq, hv₁_c⟩ := liftEmb g₁ S₁ T₁ hS₁T₁ hT₁card hT₁above
    (fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem g₁ (Finset.mem_univ i)))
  obtain ⟨u₂, hu₂_eq, hu₂_c⟩ := liftEmb f₂ S₂ T₂ hS₂T₂ hT₂card hT₂above
    (fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem f₂ (Finset.mem_univ i)))
  obtain ⟨v₂, hv₂_eq, hv₂_c⟩ := liftEmb g₂ S₂ T₂ hS₂T₂ hT₂card hT₂above
    (fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem g₂ (Finset.mem_univ i)))
  have hu_eq : u₁ = u₂ := by
    ext i; rw [hu₁_c i, hu₂_c i, ← hψ_f i]
    exact hψ_card (f₁ i) (Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ (Finset.mem_univ i)))
  have hv_eq : v₁ = v₂ := by
    ext i; rw [hv₁_c i, hv₂_c i, ← hψ_g i]
    exact hψ_card (g₁ i) (Finset.mem_union_right _ (Finset.mem_image_of_mem g₁ (Finset.mem_univ i)))
  rw [← hu₁_eq, ← hv₁_eq, hP (T₁.orderEmbOfFin hT₁card)
      (fun r ↦ hT₁H₀ (Finset.mem_coe.mpr (T₁.orderEmbOfFin_mem hT₁card r))) u₁ v₁,
    hu_eq, hv_eq, ← hP (T₂.orderEmbOfFin hT₂card)
      (fun r ↦ hT₂H₀ (Finset.mem_coe.mpr (T₂.orderEmbOfFin_mem hT₂card r))) u₂ v₂, hu₂_eq, hv₂_eq]

private theorem strictMono_add_sub_le {k : ℕ} {u : Fin k → ℕ} (hu : StrictMono u)
    {p j : Fin k} (hpj : p ≤ j) : u p + (j.1 - p.1) ≤ u j := by
  have haux : ∀ d : ℕ, ∀ (j : Fin k), j.1 = p.1 + d → u p + d ≤ u j := by
    intro d; induction d with
    | zero => intro j hj; have hjp : j = p := Fin.ext (by omega); subst hjp; omega
    | succ d ih =>
      intro j hj
      let jp : Fin k := ⟨p.1 + d, by omega⟩
      have hstep : u jp < u j := hu (show p.1 + d < j.1 by omega)
      have hih : u p + d ≤ u jp := ih jp rfl
      omega
  exact haux (j.1 - p.1) j (by have : p.1 ≤ j.1 := hpj; omega)

private theorem strictMono_val_le {k : ℕ} {u : Fin k → ℕ} (hu : StrictMono u) (j : Fin k) :
    j.1 ≤ u j := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
  have h := strictMono_add_sub_le hu (show (⟨0, hk⟩ : Fin k) ≤ j from Nat.zero_le j.1)
  dsimp only at h; omega

/-- Erdős–Rado canonical Ramsey theorem for arbitrary tuple size `k` and arbitrary (possibly
infinite) color type `α`. -/
theorem erdosRado_canonicalRamsey_general {α : Type*} (k : ℕ) {A : Set ℕ} (hA : A.Infinite)
    (c : (Fin k ↪o ℕ) → α) :
    ∃ (H : Set ℕ) (I : Finset (Fin k)), H ⊆ A ∧ H.Infinite ∧ IsCanonicalColoringOn k c H I := by
  classical
  cases k with
  | zero =>
    refine ⟨A, ∅, Set.Subset.refl A, hA, fun f g _ _ ↦ ?_⟩
    have hfg : f = g := by ext i; exact Fin.elim0 i
    simp [hfg]
  | succ k' =>
    let k := k' + 1
    have hfinEmb : Finite (Fin k ↪o Fin (2 * k)) :=
      Finite.of_injective (fun u : Fin k ↪o Fin (2 * k) ↦ (u : Fin k → Fin (2 * k)))
        (fun _ _ h ↦ DFunLike.ext' h)
    let Pattern := (Fin k ↪o Fin (2 * k)) → (Fin k ↪o Fin (2 * k)) → Bool
    have _ : Finite Pattern := inferInstance
    let Φ : (Fin (2 * k) ↪o ℕ) → Pattern := fun h u v ↦ decide (c (u.trans h) = c (v.trans h))
    obtain ⟨H₀, P, hH₀A, hH₀inf, hH₀P⟩ := infiniteRamsey_finTuple_coloring (2 * k) hA Φ
    have hP : ∀ h : Fin (2 * k) ↪o ℕ, (∀ r, h r ∈ H₀) →
        ∀ u v : Fin k ↪o Fin (2 * k), c (u.trans h) = c (v.trans h) ↔ P u v = true := by
      intro h hh u v
      have hΦ := congrFun (congrFun (hH₀P h hh) u) v
      dsimp only [Φ] at hΦ
      rw [← hΦ, decide_eq_true_eq]
    let e : ℕ → ℕ := Nat.nth (· ∈ H₀)
    have he_mem : ∀ n, e n ∈ H₀ := fun n ↦ Nat.nth_mem_of_infinite hH₀inf n
    have he_strict : StrictMono e := Nat.nth_strictMono hH₀inf
    let idx : ℕ → ℕ := Nat.count (· ∈ H₀)
    have hidx_e : ∀ n, idx (e n) = n := fun n ↦ Nat.count_nth_of_infinite hH₀inf n
    have he_idx : ∀ {x}, x ∈ H₀ → e (idx x) = x := fun hx ↦ Nat.nth_count hx
    let gap : ℕ → ℕ := fun n ↦ (2 * k + 1) * n + k
    have hgap_strict : StrictMono gap := fun _ _ hn ↦
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hn (Nat.succ_pos _)) k
    let H : Set ℕ := Set.range (fun n ↦ e (gap n))
    have hH_sub_H₀ : H ⊆ H₀ := by rintro _ ⟨n, rfl⟩; exact he_mem (gap n)
    have hH_inf : H.Infinite :=
      Set.infinite_range_of_injective (he_strict.injective.comp hgap_strict.injective)
    have hH_gap : ∀ {x y}, x ∈ H → y ∈ H → x < y → idx x + (2 * k + 1) ≤ idx y := by
      rintro _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩ hlt
      rw [hidx_e, hidx_e]
      have hmul : (2 * k + 1) * (n₁ + 1) ≤ (2 * k + 1) * n₂ :=
        Nat.mul_le_mul_left _ ((he_strict.comp hgap_strict).lt_iff_lt.mp hlt)
      rw [Nat.mul_add_one] at hmul; dsimp only [gap]; omega
    have hH_ge_k : ∀ {x}, x ∈ H → k ≤ idx x := by
      rintro _ ⟨n, rfl⟩; rw [hidx_e]; dsimp only [gap]; omega
    let Inessential : Fin k → Prop := fun i ↦
      ∃ f g : Fin k ↪o ℕ, (∀ j, f j ∈ H₀) ∧ (∀ j, g j ∈ H₀) ∧
        (∀ j, j ≠ i → f j = g j) ∧ f i < g i ∧ c f = c g
    let I : Finset (Fin k) := Finset.univ.filter (fun i ↦ ¬ Inessential i)
    have hslide_lt : ∀ {i : Fin k}, Inessential i →
        ∀ f g : Fin k ↪o ℕ, (∀ j, f j ∈ H₀) → (∀ j, g j ∈ H₀) →
          (∀ j, j ≠ i → f j = g j) → f i < g i → c f = c g := by
      rintro i ⟨f₀, g₀, hf₀, hg₀, hagree₀, hlt₀, hc₀⟩ f g hf hg hagree hlt
      have hrel : ∀ (f' g' : Fin k ↪o ℕ) (a b : Fin k), (∀ j, j ≠ i → f' j = g' j) → f' i < g' i →
          (f' a < g' b ↔ a < b ∨ (a = b ∧ a = i)) ∧ (g' b < f' a ↔ b < a) := by
        intro f' g' a b hag hli
        have hle : ∀ j, f' j ≤ g' j := fun j ↦
          if hji : j = i then hji ▸ le_of_lt hli else (hag j hji).le
        refine ⟨⟨fun hfab ↦ (lt_trichotomy a b).elim Or.inl fun h ↦ h.elim
          (fun hEq ↦ Or.inr ⟨hEq, by_contra fun hai ↦ lt_irrefl _ (hEq ▸ hag a hai ▸ hfab)⟩)
          fun hba ↦ False.elim (by
            by_cases hbi : b = i
            · subst hbi; exact lt_asymm hfab (hag a (ne_of_gt hba) ▸ g'.strictMono hba)
            · exact lt_asymm hba (f'.strictMono.lt_iff_lt.mp (hag b hbi ▸ hfab))),
          fun h ↦ h.elim (fun hab ↦ lt_of_lt_of_le (f'.strictMono hab) (hle b))
            fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hli⟩,
          ⟨fun hgba ↦ (lt_trichotomy b a).elim id fun h ↦ h.elim
            (fun hEq ↦ False.elim (not_lt.mpr (hEq ▸ hle b) hgba))
            fun hab ↦ False.elim (lt_asymm hgba (lt_of_lt_of_le (f'.strictMono hab) (hle b))),
           fun hba ↦ by
            by_cases hbi : b = i
            · subst hbi; rw [hag a (ne_of_gt hba)]; exact g'.strictMono hba
            · rw [← hag b hbi]; exact f'.strictMono hba⟩⟩
      exact (sameRelOrder_color_iff hH₀inf hP hf₀ hg₀ hf hg fun a b ↦
        ⟨(hrel f₀ g₀ a b hagree₀ hlt₀).1.trans (hrel f g a b hagree hlt).1.symm,
         (hrel f₀ g₀ a b hagree₀ hlt₀).2.trans (hrel f g a b hagree hlt).2.symm⟩).mp hc₀
    have hslide : ∀ {i : Fin k}, Inessential i →
        ∀ f g : Fin k ↪o ℕ, (∀ j, f j ∈ H₀) → (∀ j, g j ∈ H₀) →
          (∀ j, j ≠ i → f j = g j) → c f = c g := fun hi f g hf hg hagree ↦
      (lt_trichotomy (f _) (g _)).elim (hslide_lt hi f g hf hg hagree) fun h ↦ h.elim
        (fun heq ↦ congrArg c (by ext j; exact if hji : j = _ then hji ▸ heq else hagree j hji))
        fun hgt ↦ (hslide_lt hi g f hg hf (fun j hj ↦ (hagree j hj).symm) hgt).symm
    have hidx_s : ∀ (u : Fin k ↪o ℕ), (∀ j, u j ∈ H) → StrictMono (fun r : Fin k ↦ idx (u r)) :=
      fun u hu r₁ r₂ hr ↦ he_strict.lt_iff_lt.mp
        (by rw [he_idx (hH_sub_H₀ (hu r₁)), he_idx (hH_sub_H₀ (hu r₂))]; exact u.strictMono hr)
    have hdir_bwd : ∀ f g : Fin k ↪o ℕ, (∀ j, f j ∈ H) → (∀ j, g j ∈ H) →
        (∀ i ∈ I, f i = g i) → c f = c g := by
      let targetIdx : (Fin k ↪o ℕ) → Fin k → ℕ := fun f j ↦
        if j ∈ I then idx (f j)
        else if h : (I.filter (· < j)).Nonempty then
          idx (f ((I.filter (· < j)).max' h)) + (j.1 - ((I.filter (· < j)).max' h).1)
        else j.1
      have htarget_le : ∀ (f : Fin k ↪o ℕ), (∀ j, f j ∈ H) →
          ∀ j : Fin k, targetIdx f j ≤ idx (f j) := fun f hf j ↦ by
        dsimp only [targetIdx]; split_ifs with hj hne
        · exact le_rfl
        · exact strictMono_add_sub_le (hidx_s f hf)
            (le_of_lt (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2)
        · exact strictMono_val_le (hidx_s f hf) j
      have htarget_strict : ∀ (f : Fin k ↪o ℕ), (∀ j, f j ∈ H) → StrictMono (targetIdx f) := by
        intro f hf j₁ j₂ hj₁₂
        by_cases hj₂I : j₂ ∈ I
        · rw [show targetIdx f j₂ = idx (f j₂) by simp [targetIdx, hj₂I]]
          dsimp only [targetIdx]; split_ifs with hj₁I hne₁
          · exact hidx_s f hf hj₁₂
          · set p₁ := (I.filter (· < j₁)).max' hne₁
            have := hH_gap (hf p₁) (hf j₂)
              (f.strictMono (lt_trans (Finset.mem_filter.mp (Finset.max'_mem _ hne₁)).2 hj₁₂))
            have : j₁.1 < k := j₁.2; omega
          · have := hH_ge_k (hf j₂); have : j₁.1 < k := j₁.2; omega
        · by_cases hne₂ : (I.filter (· < j₂)).Nonempty
          · set p₂ := (I.filter (· < j₂)).max' hne₂
            rw [show targetIdx f j₂ = idx (f p₂) + (j₂.1 - p₂.1) by
              simp [targetIdx, hj₂I, hne₂, p₂]]
            have hp₂_mem : p₂ ∈ I ∧ p₂ < j₂ := Finset.mem_filter.mp (Finset.max'_mem _ hne₂)
            rcases lt_trichotomy j₁ p₂ with hlt | heqp | hgt
            · have := htarget_le f hf j₁
              have : idx (f j₁) < idx (f p₂) := hidx_s f hf hlt; omega
            · rw [heqp, show targetIdx f p₂ = idx (f p₂) by simp [targetIdx, hp₂_mem.1]]
              have : p₂.1 < j₂.1 := hp₂_mem.2; omega
            · have hj₁I : j₁ ∉ I := fun hmem ↦
                not_lt.mpr (Finset.le_max' _ j₁ (Finset.mem_filter.mpr ⟨hmem, hj₁₂⟩)) hgt
              have hfeq : I.filter (· < j₁) = I.filter (· < j₂) := by
                ext x; simp only [Finset.mem_filter]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_trans h2 hj₁₂⟩, fun ⟨h1, h2⟩ ↦
                  ⟨h1, lt_of_le_of_lt (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨h1, h2⟩)) hgt⟩⟩
              have hne₁ : (I.filter (· < j₁)).Nonempty := hfeq.symm ▸ hne₂
              rw [show targetIdx f j₁ = idx (f p₂) + (j₁.1 - p₂.1) by
                simp only [targetIdx, hj₁I, ↓reduceIte, hne₁, ↓reduceDIte,
                  show (I.filter (· < j₁)).max' hne₁ = p₂ by simp only [p₂, hfeq]]]
              have : p₂.1 < j₁.1 := hgt; have : j₁.1 < j₂.1 := hj₁₂; omega
          · have hj₁I : j₁ ∉ I := fun hmem ↦ hne₂ ⟨j₁, Finset.mem_filter.mpr ⟨hmem, hj₁₂⟩⟩
            have hne₁ : ¬ (I.filter (· < j₁)).Nonempty := fun ⟨x, hx⟩ ↦
              hne₂ ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                lt_trans (Finset.mem_filter.mp hx).2 hj₁₂⟩⟩
            simp only [targetIdx, hj₁I, hj₂I, ↓reduceIte, hne₁, hne₂, ↓reduceDIte]; exact hj₁₂
      have hslide_to_target : ∀ (f : Fin k ↪o ℕ) (hf : ∀ j, f j ∈ H),
          c f = c (OrderEmbedding.ofStrictMono (fun j ↦ e (targetIdx f j))
            (he_strict.comp (htarget_strict f hf))) := fun f hf ↦ by
        let blend : (m : ℕ) → Fin k ↪o ℕ := fun m ↦
          OrderEmbedding.ofStrictMono (fun j ↦ e (if j.1 < m then targetIdx f j else idx (f j))) <|
            fun j₁ j₂ hj₁₂ ↦ he_strict <| by
              split_ifs with h₁ h₂ h₂
              · exact htarget_strict f hf hj₁₂
              · exact lt_of_le_of_lt (htarget_le f hf j₁) (hidx_s f hf hj₁₂)
              · exfalso; have : j₁.1 < j₂.1 := hj₁₂; omega
              · exact hidx_s f hf hj₁₂
        have hstep : ∀ m ≤ k, c f = c (blend m) := by
          intro m hm; induction m with
          | zero =>
            congr 1; ext j; change f j = e (if j.1 < 0 then targetIdx f j else idx (f j))
            simp only [Nat.not_lt_zero, ↓reduceIte]; exact (he_idx (hH_sub_H₀ (hf j))).symm
          | succ m ihm =>
            rw [ihm (Nat.le_of_succ_le hm)]
            let i₀ : Fin k := ⟨m, hm⟩
            by_cases hi₀ : i₀ ∈ I
            · congr 1; ext j
              change e (if j.1 < m then targetIdx f j else idx (f j)) =
                e (if j.1 < m + 1 then targetIdx f j else idx (f j))
              split_ifs with h₁ h₂ h₂
              · rfl
              · omega
              · have hji₀ : j = i₀ := Fin.ext (by change j.1 = m; omega)
                subst hji₀; rw [show targetIdx f i₀ = idx (f i₀) by simp [targetIdx, hi₀]]
              · rfl
            · have hiness : Inessential i₀ := by simpa [I] using hi₀
              refine hslide hiness (blend m) (blend (m + 1)) (fun _ ↦ he_mem _) (fun _ ↦ he_mem _)
                fun j hji₀ ↦ ?_
              change e (if j.1 < m then targetIdx f j else idx (f j)) =
                e (if j.1 < m + 1 then targetIdx f j else idx (f j))
              have hjne : j.1 ≠ m := fun h ↦ hji₀ (Fin.ext h)
              split_ifs with h₁ h₂ h₂ <;> first | rfl | omega
        rw [hstep k le_rfl]; congr 1; ext j
        change e (if j.1 < k then targetIdx f j else idx (f j)) = e (targetIdx f j)
        simp only [j.2, ↓reduceIte]
      intro f g hf hg hfg
      rw [hslide_to_target f hf, hslide_to_target g hg]; congr 1; ext j
      change e (targetIdx f j) = e (targetIdx g j); congr 1
      dsimp only [targetIdx]; split_ifs with hj hne
      · rw [hfg j hj]
      · rw [hfg _ (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1]
      · rfl
    have hdir_fwd_lt : ∀ d : ℕ, ∀ i : Fin k, k - 1 - i.1 = d →
        ∀ f g : Fin k ↪o ℕ, (∀ j, f j ∈ H) → (∀ j, g j ∈ H) →
          c f = c g → f i < g i → Inessential i := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ihd =>
        intro i hid f g hf hg hcfg hlt
        let a : Fin k → ℕ := fun j ↦ idx (f j)
        let b : Fin k → ℕ := fun j ↦ idx (g j)
        have ha_e : ∀ j, e (a j) = f j := fun j ↦ he_idx (hH_sub_H₀ (hf j))
        have hb_e : ∀ j, e (b j) = g j := fun j ↦ he_idx (hH_sub_H₀ (hg j))
        have ha_strict : StrictMono a := hidx_s f hf
        have hb_strict : StrictMono b := hidx_s g hg
        have hgap_ab : ∀ x y, x ∈ H → y ∈ H → idx x < idx y → idx x + 1 < idx y :=
          fun x y hx hy hxy ↦ by
            have := hH_gap hx hy
              (by rw [← he_idx (hH_sub_H₀ hx), ← he_idx (hH_sub_H₀ hy)]; exact he_strict hxy)
            omega
        have hshift_strict : ∀ (u : Fin k ↪o ℕ) (hu : ∀ j, u j ∈ H) (i₀ : Fin k),
            StrictMono (fun j ↦ if j = i₀ then idx (u i₀) + 1 else idx (u j)) := by
          intro u hu i₀ j₁ j₂ hj₁₂; dsimp only; split_ifs with h₁ h₂ h₂
          · subst h₁ h₂; exact False.elim (lt_irrefl _ hj₁₂)
          · subst h₁; exact hgap_ab _ _ (hu j₁) (hu j₂) (hidx_s u hu hj₁₂)
          · subst h₂; exact Nat.lt_succ_of_lt (hidx_s u hu hj₁₂)
          · exact hidx_s u hu hj₁₂
        let g' : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono
          (fun j ↦ e (if j = i then b i + 1 else b j)) (he_strict.comp (hshift_strict g hg i))
        have mkWitness : c g = c g' → Inessential i := fun hcg' ↦
          ⟨g, g', fun j ↦ hH_sub_H₀ (hg j), fun _ ↦ he_mem _, fun j hji ↦ by
              change g j = e (if j = i then b i + 1 else b j); simp only [hji, ↓reduceIte, hb_e],
            by change g i < e (if i = i then b i + 1 else b i); simp only [↓reduceIte]
               rw [← hb_e i]; exact he_strict (Nat.lt_succ_self _), hcg'⟩
        by_cases hhit : ∃ i' : Fin k, a i' = b i
        · rcases hhit with ⟨i', hi'⟩
          have hii' : i < i' := ha_strict.lt_iff_lt.mp
            (hi'.symm ▸ he_strict.lt_iff_lt.mp (by rw [ha_e, hb_e]; exact hlt))
          have hi'_iness : Inessential i' := ihd (k - 1 - i'.1)
            (by have : i.1 < i'.1 := hii'; have : i'.1 < k := i'.2; omega) i' rfl f g hf hg
            hcfg (by rw [← ha_e, ← hb_e]; exact he_strict (hi'.symm ▸ hb_strict hii'))
          let f' : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono
            (fun j ↦ e (if j = i' then a i' + 1 else a j)) (he_strict.comp (hshift_strict f hf i'))
          have hord : SameRelOrder f g f' g' := fun r s ↦ by
            rw [← ha_e r, ← hb_e s]; simp only [f', g', ofStrictMono_apply, he_strict.lt_iff_lt]
            split_ifs with hr hs hs
            · rw [hr, hs, hi']; simp
            · rw [hr]
              have hne : a i' ≠ b s := fun heq ↦ hs (hb_strict.injective (hi'.symm.trans heq)).symm
              exact ⟨⟨fun h ↦ hgap_ab _ _ (hf i') (hg s) h, fun h ↦ by omega⟩,
                ⟨Nat.lt_succ_of_lt, fun h ↦ lt_of_le_of_ne (Nat.le_of_lt_succ h) hne.symm⟩⟩
            · rw [hs]
              have hne : a r ≠ b i := fun heq ↦ hr (ha_strict.injective (heq.trans hi'.symm))
              exact ⟨⟨Nat.lt_succ_of_lt, fun h ↦ lt_of_le_of_ne (Nat.le_of_lt_succ h) hne⟩,
                ⟨fun h ↦ hgap_ab _ _ (hg i) (hf r) h, fun h ↦ by omega⟩⟩
            · exact ⟨Iff.rfl, Iff.rfl⟩
          exact mkWitness (hcfg.symm.trans ((hslide hi'_iness f f' (fun j ↦ hH_sub_H₀ (hf j))
            (fun _ ↦ he_mem _) fun j hji' ↦ by
              change f j = e (if j = i' then a i' + 1 else a j); simp only [hji', ↓reduceIte, ha_e]
            ).trans ((sameRelOrder_color_iff hH₀inf hP (fun j ↦ hH_sub_H₀ (hf j))
              (fun j ↦ hH_sub_H₀ (hg j)) (fun _ ↦ he_mem _) (fun _ ↦ he_mem _) hord).mp hcfg)))
        · push Not at hhit
          have hord : SameRelOrder f g f g' := fun r s ↦ by
            rw [← ha_e r, ← hb_e s]; simp only [g', ofStrictMono_apply, he_strict.lt_iff_lt]
            split_ifs with hs
            · rw [hs]; exact ⟨⟨Nat.lt_succ_of_lt, fun h ↦
                lt_of_le_of_ne (Nat.le_of_lt_succ h) (hhit r)⟩,
                ⟨fun h ↦ hgap_ab _ _ (hg i) (hf r) h, fun h ↦ by omega⟩⟩
            · exact ⟨Iff.rfl, Iff.rfl⟩
          exact mkWitness (hcfg.symm.trans ((sameRelOrder_color_iff hH₀inf hP
            (fun j ↦ hH_sub_H₀ (hf j)) (fun j ↦ hH_sub_H₀ (hg j)) (fun j ↦ hH_sub_H₀ (hf j))
            (fun _ ↦ he_mem _) hord).mp hcfg))
    refine ⟨H, I, hH_sub_H₀.trans hH₀A, hH_inf, fun f g hf hg ↦ ⟨fun hcfg i hi ↦ ?_,
      hdir_bwd f g hf hg⟩⟩
    have hnot : ¬ Inessential i := (Finset.mem_filter.mp hi).2
    exact (lt_trichotomy (f i) (g i)).elim
      (fun hlt ↦ False.elim (hnot (hdir_fwd_lt (k - 1 - i.1) i rfl f g hf hg hcfg hlt)))
      fun h ↦ h.elim id fun hgt ↦
        False.elim (hnot (hdir_fwd_lt (k - 1 - i.1) i rfl g f hg hf hcfg.symm hgt))

/-- Erdős–Rado canonical Ramsey theorem for pairs (`k = 2`): every coloring of strictly increasing
pairs in an infinite set `A ⊆ ℕ` admits an infinite subset `H ⊆ A` on which the coloring is
constant, injective, min-dependent, or max-dependent. -/
theorem erdosRado_canonicalRamsey_fourTypes {α : Type*} {A : Set ℕ} (hA : A.Infinite)
    (c : (Fin 2 ↪o ℕ) → α) :
    ∃ H : Set ℕ, H ⊆ A ∧ H.Infinite ∧
      ((∀ f g : Fin 2 ↪o ℕ, (∀ i, f i ∈ H) → (∀ i, g i ∈ H) → c f = c g) ∨
       (∀ f g : Fin 2 ↪o ℕ, (∀ i, f i ∈ H) → (∀ i, g i ∈ H) → (c f = c g ↔ f = g)) ∨
       (∀ f g : Fin 2 ↪o ℕ, (∀ i, f i ∈ H) → (∀ i, g i ∈ H) → (c f = c g ↔ f 0 = g 0)) ∨
       (∀ f g : Fin 2 ↪o ℕ, (∀ i, f i ∈ H) → (∀ i, g i ∈ H) → (c f = c g ↔ f 1 = g 1))) := by
  obtain ⟨H, I, hHA, hHinf, hcan⟩ := erdosRado_canonicalRamsey_general 2 hA c
  refine ⟨H, hHA, hHinf, ?_⟩
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · right; left; intro f g hf hg; rw [hcan f g hf hg]
    exact ⟨fun h ↦ by ext i; match i with | ⟨0, _⟩ => exact h 0 h0 | ⟨1, _⟩ => exact h 1 h1,
      fun h i _ ↦ by rw [h]⟩
  · right; right; left; intro f g hf hg; rw [hcan f g hf hg]
    exact ⟨fun h ↦ h 0 h0, fun h i hi ↦ match i with
      | ⟨0, _⟩ => h | ⟨1, _⟩ => False.elim (h1 hi)⟩
  · right; right; right; intro f g hf hg; rw [hcan f g hf hg]
    exact ⟨fun h ↦ h 1 h1, fun h i hi ↦ match i with
      | ⟨0, _⟩ => False.elim (h0 hi) | ⟨1, _⟩ => h⟩
  · left; intro f g hf hg; rw [hcan f g hf hg]
    exact fun i hi ↦ match i with | ⟨0, _⟩ => False.elim (h0 hi) | ⟨1, _⟩ => False.elim (h1 hi)

/-- Non-vacuity and separation witness for the four Erdős–Rado canonical patterns on `k = 2`:
constant, injective, min-dependent, and max-dependent colorings all occur on `Set.univ` and are
pairwise incompatible on every infinite subset `H ⊆ ℕ`. -/
private theorem erdosRado_fourTypes_witnesses :
    IsCanonicalColoringOn 2 (fun _ : Fin 2 ↪o ℕ ↦ (0 : ℕ)) Set.univ ∅ ∧
    IsCanonicalColoringOn 2 (fun f : Fin 2 ↪o ℕ ↦ (f 0, f 1)) Set.univ {0, 1} ∧
    IsCanonicalColoringOn 2 (fun f : Fin 2 ↪o ℕ ↦ f 0) Set.univ {0} ∧
    IsCanonicalColoringOn 2 (fun f : Fin 2 ↪o ℕ ↦ f 1) Set.univ {1} ∧
    (∀ {α : Type*} (c : (Fin 2 ↪o ℕ) → α) {H : Set ℕ} (_ : H.Infinite)
      {I₁ I₂ : Finset (Fin 2)},
      IsCanonicalColoringOn 2 c H I₁ → IsCanonicalColoringOn 2 c H I₂ → I₁ = I₂) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ hH _ _ h₁ h₂ ↦ h₁.pattern_unique hH h₂⟩
  · intro _ _ _ _; simp
  · intro f g _ _; simp [Prod.mk.injEq]
  · intro f g _ _; simp
  · intro f g _ _; simp

/-! ## Section 4: Nash–Williams Fronts, Barriers, Schreier Families, and Partition Theorem -/

/-- A family `ℱ` of finite sets of natural numbers is thin if no member is a proper initial segment
of another member. -/
def IsThinFamily (ℱ : Set (Finset ℕ)) : Prop :=
  ∀ s ∈ ℱ, ∀ t ∈ ℱ, ¬ IsProperInitialSegment s t

/-- Unapplied definition lemma for `IsThinFamily`. -/
theorem isThinFamily_def :
    IsThinFamily = fun ℱ ↦ ∀ s ∈ ℱ, ∀ t ∈ ℱ, ¬ IsProperInitialSegment s t := by rfl

/-- Characterization of `IsThinFamily`. -/
theorem isThinFamily_iff (ℱ : Set (Finset ℕ)) :
    IsThinFamily ℱ ↔ ∀ s ∈ ℱ, ∀ t ∈ ℱ, ¬ IsProperInitialSegment s t := Iff.rfl

/-- A family `ℱ` of finite sets of natural numbers is Sperner (an antichain) if no member is a
proper subset of another. -/
def IsSpernerFamily (ℱ : Set (Finset ℕ)) : Prop := ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ⊆ t → s = t

/-- Unapplied definition lemma for `IsSpernerFamily`. -/
theorem isSpernerFamily_def :
    IsSpernerFamily = fun ℱ ↦ ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ⊆ t → s = t := by rfl

/-- Characterization of `IsSpernerFamily`. -/
theorem isSpernerFamily_iff (ℱ : Set (Finset ℕ)) :
    IsSpernerFamily ℱ ↔ ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ⊆ t → s = t := Iff.rfl

/-- Every Sperner family is thin. -/
theorem IsSpernerFamily.isThinFamily {ℱ : Set (Finset ℕ)} (h : IsSpernerFamily ℱ) :
    IsThinFamily ℱ := fun s hs t ht hprop ↦ hprop.2 (h s hs t ht hprop.1.1)

/-- A family `ℱ` of finite subsets of an infinite set `M ⊆ ℕ` is a Nash–Williams front on `M` if
it is thin and every infinite subset `N ⊆ M` admits an initial segment in `ℱ`. -/
def IsNashWilliamsFront (ℱ : Set (Finset ℕ)) (M : Set ℕ) : Prop :=
  M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ IsThinFamily ℱ ∧
    ∀ N : Set ℕ, N ⊆ M → N.Infinite → ∃ s ∈ ℱ, IsInitialSegmentOf s N

/-- Unapplied definition lemma for `IsNashWilliamsFront`. -/
theorem isNashWilliamsFront_def :
    IsNashWilliamsFront = fun ℱ M ↦ M.Infinite ∧ (∀ s : Finset ℕ, s ∈ ℱ → (s : Set ℕ) ⊆ M) ∧
      IsThinFamily ℱ ∧ ∀ N : Set ℕ, N ⊆ M → N.Infinite → ∃ s ∈ ℱ, IsInitialSegmentOf s N := by rfl

/-- Characterization of `IsNashWilliamsFront`. -/
theorem isNashWilliamsFront_iff (ℱ : Set (Finset ℕ)) (M : Set ℕ) :
    IsNashWilliamsFront ℱ M ↔ M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ IsThinFamily ℱ ∧
      ∀ N : Set ℕ, N ⊆ M → N.Infinite → ∃ s ∈ ℱ, IsInitialSegmentOf s N := Iff.rfl

/-- A Nash–Williams barrier on `M` is a Sperner Nash–Williams front on `M`. -/
def IsNashWilliamsBarrier (ℱ : Set (Finset ℕ)) (M : Set ℕ) : Prop :=
  IsNashWilliamsFront ℱ M ∧ IsSpernerFamily ℱ

/-- Unapplied definition lemma for `IsNashWilliamsBarrier`. -/
theorem isNashWilliamsBarrier_def :
    IsNashWilliamsBarrier = fun ℱ M ↦ IsNashWilliamsFront ℱ M ∧ IsSpernerFamily ℱ := by rfl

/-- Characterization of `IsNashWilliamsBarrier`. -/
@[simp] theorem isNashWilliamsBarrier_iff (ℱ : Set (Finset ℕ)) (M : Set ℕ) :
    IsNashWilliamsBarrier ℱ M ↔ IsNashWilliamsFront ℱ M ∧ IsSpernerFamily ℱ := Iff.rfl

/-- Restricting a family `ℱ` of finite sets to those contained in `H : Set ℕ`. -/
def restrictFamily (ℱ : Set (Finset ℕ)) (H : Set ℕ) : Set (Finset ℕ) :=
  {s : Finset ℕ | s ∈ ℱ ∧ (s : Set ℕ) ⊆ H}

/-- Unapplied definition lemma for `restrictFamily`. -/
theorem restrictFamily_def :
    restrictFamily = fun ℱ H ↦ {s : Finset ℕ | s ∈ ℱ ∧ (s : Set ℕ) ⊆ H} := by rfl

/-- Membership characterization for `restrictFamily`. -/
@[simp] theorem mem_restrictFamily (ℱ : Set (Finset ℕ)) (H : Set ℕ) (s : Finset ℕ) :
    s ∈ restrictFamily ℱ H ↔ s ∈ ℱ ∧ (s : Set ℕ) ⊆ H := Iff.rfl

/-- Restricting a Nash–Williams front on `M` to an infinite subset `H ⊆ M` yields a front on `H`. -/
theorem IsNashWilliamsFront.restrict {ℱ : Set (Finset ℕ)} {M H : Set ℕ}
    (hℱ : IsNashWilliamsFront ℱ M) (hHM : H ⊆ M) (hH : H.Infinite) :
    IsNashWilliamsFront (restrictFamily ℱ H) H :=
  ⟨hH, fun _ hs ↦ hs.2, fun s hs t ht ↦ hℱ.2.2.1 s hs.1 t ht.1, fun N hNH hNinf ↦ by
    obtain ⟨s, hsℱ, hsN⟩ := hℱ.2.2.2 N (hNH.trans hHM) hNinf
    exact ⟨s, ⟨hsℱ, hsN.1.trans hNH⟩, hsN⟩⟩

/-- Restricting a Nash–Williams barrier on `M` to an infinite subset `H ⊆ M` yields a barrier
on `H`. -/
theorem IsNashWilliamsBarrier.restrict {ℱ : Set (Finset ℕ)} {M H : Set ℕ}
    (hℱ : IsNashWilliamsBarrier ℱ M) (hHM : H ⊆ M) (hH : H.Infinite) :
    IsNashWilliamsBarrier (restrictFamily ℱ H) H :=
  ⟨hℱ.1.restrict hHM hH, fun s hs t ht ↦ hℱ.2 s hs.1 t ht.1⟩

/-- The classical Schreier barrier `{s : Finset ℕ | s.Nonempty ∧ s.card = min s + 1}`. -/
def schreierFamily : Set (Finset ℕ) := {s : Finset ℕ | ∃ h : s.Nonempty, s.card = s.min' h + 1}

/-- Unapplied definition lemma for `schreierFamily`. -/
theorem schreierFamily_def :
    schreierFamily = {s : Finset ℕ | ∃ h : s.Nonempty, s.card = s.min' h + 1} := by rfl

/-- Membership characterization for `schreierFamily`. -/
@[simp] theorem mem_schreierFamily (s : Finset ℕ) :
    s ∈ schreierFamily ↔ ∃ h : s.Nonempty, s.card = s.min' h + 1 := Iff.rfl

/-- The Schreier family is a Nash–Williams barrier on `Set.univ`. -/
theorem schreierFamily_isNashWilliamsBarrier : IsNashWilliamsBarrier schreierFamily Set.univ := by
  classical
  have hsperner : IsSpernerFamily schreierFamily := by
    rintro s ⟨hs, hscard⟩ t ⟨ht, htcard⟩ hst
    have hmin : t.min' ht ≤ s.min' hs := Finset.min'_le t _ (hst (Finset.min'_mem s hs))
    exact Finset.eq_of_subset_of_card_le hst (by omega)
  refine ⟨⟨Set.infinite_univ, fun _ _ ↦ Set.subset_univ _, hsperner.isThinFamily, ?_⟩, hsperner⟩
  intro N _ hN
  let m : ℕ := Nat.nth (· ∈ N) 0
  have hmN : m ∈ N := Nat.nth_mem_of_infinite hN 0
  have hm_le : ∀ x ∈ N, m ≤ x := fun x hx ↦
    Nat.nth_count hx ▸ (Nat.nth_strictMono hN).monotone (Nat.zero_le _)
  obtain ⟨s, hsN, hscard⟩ := exists_isInitialSegmentOf_card hN (m + 1)
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hms : m ∈ s := by
    rcases hsne with ⟨b, hb⟩
    exact (lt_or_eq_of_le (hm_le b (hsN.1 (Finset.mem_coe.mpr hb)))).elim
      (hsN.2 m hmN b hb) (· ▸ hb)
  have hmin_eq : s.min' hsne = m := le_antisymm (Finset.min'_le s m hms)
    (hm_le (s.min' hsne) (hsN.1 (Finset.mem_coe.mpr (Finset.min'_mem s hsne))))
  exact ⟨s, ⟨hsne, by rw [hscard, hmin_eq]⟩, hsN⟩

/-- For any infinite set `M ⊆ ℕ` and `k : ℕ`, the `k`-element subsets of `M` form a
Nash–Williams barrier on `M`. -/
theorem kElementSubsets_isNashWilliamsBarrier {M : Set ℕ} (hM : M.Infinite) (k : ℕ) :
    IsNashWilliamsBarrier (kElementSubsets M k) M := by
  have hsperner : IsSpernerFamily (kElementSubsets M k) :=
    fun _ hs _ ht hst ↦ Finset.eq_of_subset_of_card_le hst (by rw [hs.2, ht.2])
  refine ⟨⟨hM, fun _ hs ↦ hs.1, hsperner.isThinFamily, fun N hNM hN ↦ ?_⟩, hsperner⟩
  obtain ⟨s, hsN, hscard⟩ := exists_isInitialSegmentOf_card hN k
  exact ⟨s, ⟨hsN.1.trans hNM, hscard⟩, hsN⟩

/-- Explicit sharpness family separating Nash–Williams fronts from Nash–Williams barriers:
`2`-element sets containing `0` together with singletons not containing `0`. -/
def frontNotBarrier : Set (Finset ℕ) :=
  {s : Finset ℕ | (0 ∈ s ∧ s.card = 2) ∨ (0 ∉ s ∧ s.card = 1)}

/-- Unapplied definition lemma for `frontNotBarrier`. -/
theorem frontNotBarrier_def :
    frontNotBarrier = {s : Finset ℕ | (0 ∈ s ∧ s.card = 2) ∨ (0 ∉ s ∧ s.card = 1)} := by rfl

/-- `frontNotBarrier` is a Nash–Williams front on `Set.univ`, but not a Nash–Williams barrier. -/
theorem frontNotBarrier_isFront_not_isBarrier :
    IsNashWilliamsFront frontNotBarrier Set.univ ∧
      ¬ IsNashWilliamsBarrier frontNotBarrier Set.univ := by
  refine ⟨⟨Set.infinite_univ, fun _ _ ↦ Set.subset_univ _, ?_, ?_⟩, fun ⟨_, hsperner⟩ ↦ ?_⟩
  · rintro s hs t ht hprop
    have hlt : s.card < t.card := hprop.card_lt
    rcases hs with ⟨_, hsc⟩ | ⟨hs0, hsc⟩ <;> rcases ht with ⟨ht0, htc⟩ | ⟨_, htc⟩ <;> try omega
    rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨b, hbs⟩
    exact hs0 (hprop.1.2 0 ht0 b hbs (Nat.pos_of_ne_zero fun hb0 ↦ hs0 (hb0 ▸ hbs)))
  · intro N _ hN
    by_cases h0 : 0 ∈ N
    · obtain ⟨s, hsN, hsc⟩ := exists_isInitialSegmentOf_card hN 2
      rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨b, hbs⟩
      exact ⟨s, Or.inl ⟨(Nat.eq_zero_or_pos b).elim (· ▸ hbs) (hsN.2 0 h0 b hbs), hsc⟩, hsN⟩
    · obtain ⟨s, hsN, hsc⟩ := exists_isInitialSegmentOf_card hN 1
      exact ⟨s, Or.inr ⟨fun h0s ↦ h0 (hsN.1 (Finset.mem_coe.mpr h0s)), hsc⟩, hsN⟩
  · have h1 : ({1} : Finset ℕ) ∈ frontNotBarrier := Or.inr ⟨by decide, rfl⟩
    have h01 : ({0, 1} : Finset ℕ) ∈ frontNotBarrier := Or.inl ⟨by decide, rfl⟩
    exact absurd (congrArg Finset.card (hsperner {1} h1 {0, 1} h01 (by decide))) (by decide)

private def tailAboveSet (a : Finset ℕ) (N : Set ℕ) : Set ℕ := {x ∈ N | ∀ y ∈ a, y < x}

private theorem tailAboveSet_infinite {a : Finset ℕ} {N : Set ℕ} (hN : N.Infinite) :
    (tailAboveSet a N).Infinite :=
  (tailAbove_infinite hN (a.sup id)).mono (show tailAbove N (a.sup id) ⊆ tailAboveSet a N from
    fun _ ⟨hxN, hxs⟩ ↦ ⟨hxN, fun _ hy ↦ lt_of_le_of_lt (Finset.le_sup (f := id) hy) hxs⟩)

private def Accepts (𝒢 : Set (Finset ℕ)) (a : Finset ℕ) (N : Set ℕ) : Prop :=
  ∀ P : Set ℕ, P ⊆ tailAboveSet a N → P.Infinite →
    ∃ s ∈ 𝒢, IsInitialSegmentOf s ((a : Set ℕ) ∪ P)

private def Rejects (𝒢 : Set (Finset ℕ)) (a : Finset ℕ) (N : Set ℕ) : Prop :=
  ∀ P : Set ℕ, P ⊆ tailAboveSet a N → P.Infinite → ¬ Accepts 𝒢 a P

private theorem nashWilliams_twoColor {ℱ 𝒢 : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsNashWilliamsFront ℱ M) (h𝒢ℱ : 𝒢 ⊆ ℱ) :
    ∃ H : Set ℕ, H ⊆ M ∧ H.Infinite ∧
      ((∀ s ∈ ℱ, (s : Set ℕ) ⊆ H → s ∈ 𝒢) ∨ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ H → s ∉ 𝒢)) := by
  classical
  have hacc_m : ∀ {a N P}, Accepts 𝒢 a N → P ⊆ N → Accepts 𝒢 a P :=
    fun h hPN Q hQ hQi ↦ h Q (hQ.trans fun _ hx ↦ ⟨hPN hx.1, hx.2⟩) hQi
  have hrej_m : ∀ {a N P}, Rejects 𝒢 a N → P ⊆ N → Rejects 𝒢 a P :=
    fun h hPN Q hQ hQi ↦ h Q (hQ.trans fun _ hx ↦ ⟨hPN hx.1, hx.2⟩) hQi
  have hdec_one : ∀ (a : Finset ℕ) {Q : Set ℕ}, Q.Infinite →
      ∃ Q' : Set ℕ, Q' ⊆ Q ∧ Q'.Infinite ∧ (Accepts 𝒢 a Q' ∨ Rejects 𝒢 a Q') := fun a Q hQ ↦ by
    by_cases hrej : Rejects 𝒢 a Q
    · exact ⟨Q, Set.Subset.refl Q, hQ, Or.inr hrej⟩
    · dsimp only [Rejects] at hrej; push Not at hrej
      rcases hrej with ⟨P, hPQ, hPinf, hPacc⟩
      exact ⟨P, hPQ.trans fun _ hx ↦ hx.1, hPinf, Or.inl hPacc⟩
  have hdec_list : ∀ (L : List (Finset ℕ)) {Q : Set ℕ}, Q.Infinite →
      ∃ Q' : Set ℕ, Q' ⊆ Q ∧ Q'.Infinite ∧ ∀ a ∈ L, Accepts 𝒢 a Q' ∨ Rejects 𝒢 a Q' := by
    intro L; induction L with
    | nil => intro Q hQ; exact ⟨Q, Set.Subset.refl Q, hQ, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | cons a L ih =>
      intro Q hQ; obtain ⟨Q₁, hQ₁Q, hQ₁i, hdec₁⟩ := hdec_one a hQ
      obtain ⟨Q₂, hQ₂Q₁, hQ₂i, hdec₂⟩ := ih hQ₁i
      refine ⟨Q₂, hQ₂Q₁.trans hQ₁Q, hQ₂i, fun b hb ↦ (List.mem_cons.mp hb).elim ?_ (hdec₂ b)⟩
      rintro rfl
      exact hdec₁.elim (fun h ↦ Or.inl (hacc_m h hQ₂Q₁)) (fun h ↦ Or.inr (hrej_m h hQ₂Q₁))
  obtain ⟨N₁, hN₁M, hN₁i, hdec₀⟩ := hdec_one ∅ hℱ.1
  let St := {p : Finset ℕ × Set ℕ // p.2.Infinite ∧ (∀ y ∈ p.1, ∀ x ∈ p.2, y < x) ∧
    (∀ a ⊆ p.1, Accepts 𝒢 a p.2 ∨ Rejects 𝒢 a p.2)}
  let step : St → St := fun s ↦
    let A' : Finset ℕ := insert s.2.1.nonempty.some s.1.1
    let h := hdec_list A'.powerset.toList (tailAboveSet_infinite s.2.1)
    ⟨(A', h.choose), h.choose_spec.2.1, fun y hy z hz ↦ (h.choose_spec.1 hz).2 y hy,
      fun a ha ↦ h.choose_spec.2.2 a (Finset.mem_toList.mpr (Finset.mem_powerset.mpr ha))⟩
  let seq : ℕ → St := fun n ↦ Nat.rec
    ⟨(∅, N₁), hN₁i, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun a ha ↦ (Finset.subset_empty.mp ha).symm ▸ hdec₀⟩ (fun _ prev ↦ step prev) n
  let x : ℕ → ℕ := fun n ↦ (seq n).2.1.nonempty.some
  have hx_mem : ∀ n, x n ∈ (seq n).1.2 := fun n ↦ (seq n).2.1.nonempty.some_mem
  have hN_anti : ∀ {n m}, n ≤ m → (seq m).1.2 ⊆ (seq n).1.2 := by
    intro n m hnm; induction hnm with
    | refl => exact Set.Subset.refl _
    | step _ ih => exact (((hdec_list (insert (x _) (seq _).1.1).powerset.toList
        (tailAboveSet_infinite (seq _).2.1)).choose_spec.1).trans fun _ h ↦ h.1).trans ih
  have hx_in_A : ∀ {j n}, j < n → x j ∈ (seq n).1.1 := by
    intro j n hjn; induction hjn with
    | refl => exact Finset.mem_insert_self (x j) (seq j).1.1
    | step _ ih => exact Finset.mem_insert_of_mem ih
  have hx_strict : StrictMono x := fun n m hnm ↦
    (seq (n + 1)).2.2.1 (x n) (hx_in_A (Nat.lt_succ_self n)) (x m) (hN_anti hnm (hx_mem m))
  let N₀ : Set ℕ := Set.range x
  have hN₀M : N₀ ⊆ M := by rintro _ ⟨n, rfl⟩; exact hN₁M (hN_anti (Nat.zero_le n) (hx_mem n))
  have hN₀i : N₀.Infinite := Set.infinite_range_of_injective hx_strict.injective
  have hN₀_dec : ∀ a : Finset ℕ, (a : Set ℕ) ⊆ N₀ → Accepts 𝒢 a N₀ ∨ Rejects 𝒢 a N₀ := fun a ha ↦ by
    by_cases hne : a.Nonempty
    · rcases ha (Finset.mem_coe.mpr (a.max'_mem hne)) with ⟨m, hm⟩
      have haA : a ⊆ (seq (m + 1)).1.1 := fun _ hy ↦ by
        rcases ha (Finset.mem_coe.mpr hy) with ⟨j, rfl⟩
        exact hx_in_A (Nat.lt_succ_of_le (hx_strict.le_iff_le.mp (hm.symm ▸ a.le_max' (x j) hy)))
      have hts : tailAboveSet a N₀ ⊆ (seq (m + 1)).1.2 := by
        rintro _ ⟨⟨j, rfl⟩, hgt⟩
        exact hN_anti (hx_strict.lt_iff_lt.mp (hm.symm ▸ hgt (a.max' hne) (a.max'_mem hne)))
          (hx_mem j)
      exact ((seq (m + 1)).2.2.2 a haA).elim
        (fun h ↦ Or.inl fun P hP hPi ↦ h P (fun _ hz ↦ ⟨hts (hP hz), (hP hz).2⟩) hPi)
        (fun h ↦ Or.inr fun P hP hPi ↦ h P (fun _ hz ↦ ⟨hts (hP hz), (hP hz).2⟩) hPi)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      have hN₀N₁ : N₀ ⊆ N₁ := by rintro _ ⟨n, rfl⟩; exact hN_anti (Nat.zero_le n) (hx_mem n)
      exact hdec₀.elim (fun h ↦ Or.inl (hacc_m h hN₀N₁)) (fun h ↦ Or.inr (hrej_m h hN₀N₁))
  rcases hN₀_dec ∅ (by simp) with hacc₀ | hrej₀
  · refine ⟨N₀, hN₀M, hN₀i, Or.inl fun s hsℱ hsN₀ ↦ ?_⟩
    obtain ⟨t, ht𝒢, htP⟩ := hacc₀ ((s : Set ℕ) ∪ tailAboveSet s N₀)
      (fun _ hz ↦ ⟨hz.elim (fun h ↦ hsN₀ h) (·.1), fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩)
      ((tailAboveSet_infinite hN₀i).mono Set.subset_union_right)
    have hsP : IsInitialSegmentOf s ((s : Set ℕ) ∪ tailAboveSet s N₀) :=
      ⟨Set.subset_union_left, fun _ ha b hb hab ↦
        ha.elim id fun h ↦ False.elim (lt_asymm hab (h.2 b hb))⟩
    exact (isInitialSegmentOf_total hsP (by simpa using htP)).elim
      (fun hst ↦ by_contra fun hnot ↦ hℱ.2.2.1 s hsℱ t (h𝒢ℱ ht𝒢) ⟨hst, fun h ↦ hnot (h ▸ ht𝒢)⟩)
      (fun hts ↦ by_contra fun hnot ↦ hℱ.2.2.1 t (h𝒢ℱ ht𝒢) s hsℱ ⟨hts, fun h ↦ hnot (h ▸ ht𝒢)⟩)
  · have hbad_fin : ∀ a : Finset ℕ, Rejects 𝒢 a N₀ →
        {z ∈ tailAboveSet a N₀ | Accepts 𝒢 (insert z a) N₀}.Finite := fun a hrej ↦ by
      by_contra hinf
      refine hrej {z ∈ tailAboveSet a N₀ | Accepts 𝒢 (insert z a) N₀} (fun _ h ↦ h.1) hinf
        fun Q hQ hQinf ↦ ?_
      let z : ℕ := Nat.nth (· ∈ Q) 0
      have hzQ : z ∈ Q := Nat.nth_mem_of_infinite hQinf 0
      have hz_le : ∀ w ∈ Q, z ≤ w := fun w hw ↦
        Nat.nth_count hw ▸ (Nat.nth_strictMono hQinf).monotone (Nat.zero_le _)
      obtain ⟨s, hs𝒢, hsseg⟩ := ((hQ hzQ).1).2 (tailAbove Q z)
        (fun _ hw ↦ ⟨((hQ hw.1).1).1.1, fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hw.2)
          fun hya ↦ ((hQ hw.1).1).1.2 y hya⟩) (tailAbove_infinite hQinf z)
      have hunion : ((insert z a : Finset ℕ) : Set ℕ) ∪ tailAbove Q z = (a : Set ℕ) ∪ Q := by
        ext w; simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, tailAbove,
          Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun h1 ↦ Or.inr (h1 ▸ hzQ)) Or.inl) (Or.inr ·.1),
          fun h ↦ h.elim (Or.inl ∘ Or.inr) fun hwQ ↦ (lt_or_eq_of_le (hz_le w hwQ)).elim
            (fun hlt ↦ Or.inr ⟨hwQ, hlt⟩) (fun heq ↦ Or.inl (Or.inl heq.symm))⟩
      exact ⟨s, hs𝒢, hunion ▸ hsseg⟩
    let StR := {B : Finset ℕ // (B : Set ℕ) ⊆ N₀ ∧ ∀ a ⊆ B, Rejects 𝒢 a N₀}
    have hnextR : ∀ B : StR, ∃ y ∈ tailAboveSet B.1 N₀,
        ∀ a ⊆ B.1, ¬ Accepts 𝒢 (insert y a) N₀ := fun B ↦ by
      rcases ((tailAboveSet_infinite hN₀i).sdiff (B.1.powerset.finite_toSet.biUnion fun a ha ↦
        hbad_fin a (B.2.2 a (Finset.mem_powerset.mp ha)))).nonempty with ⟨y, hyT, hyNot⟩
      exact ⟨y, hyT, fun a ha hacc ↦ hyNot (Set.mem_biUnion (Finset.mem_powerset.mpr ha)
        ⟨⟨hyT.1, fun u hu ↦ hyT.2 u (ha hu)⟩, hacc⟩)⟩
    let seqR : ℕ → StR := fun n ↦ Nat.rec ⟨∅, by simp, fun a ha ↦
      (Finset.subset_empty.mp ha).symm ▸ hrej₀⟩ (fun _ B ↦
        let y := (hnextR B).choose; let hy := (hnextR B).choose_spec
        ⟨insert y B.1, by rw [Finset.coe_insert]; exact Set.insert_subset hy.1.1 B.2.1, fun b hb ↦
          if hyb : y ∈ b then (hN₀_dec b ((Finset.coe_subset.mpr hb).trans (by
            rw [Finset.coe_insert]; exact Set.insert_subset hy.1.1 B.2.1))).resolve_left
            (Finset.insert_erase hyb ▸ hy.2 (b.erase y) fun _ hu ↦
              (Finset.mem_insert.mp (hb (Finset.mem_of_mem_erase hu))).resolve_left
                (Finset.ne_of_mem_erase hu))
          else B.2.2 b fun _ hu ↦
            (Finset.mem_insert.mp (hb hu)).resolve_left fun h ↦ hyb (h ▸ hu)⟩) n
    let y : ℕ → ℕ := fun n ↦ (hnextR (seqR n)).choose
    have hy_in : ∀ {j n}, j < n → y j ∈ (seqR n).1 := by
      intro j n hjn; induction hjn with
      | refl => exact Finset.mem_insert_self (y j) (seqR j).1
      | step _ ih => exact Finset.mem_insert_of_mem ih
    have hy_strict : StrictMono y := fun n m hnm ↦
      (hnextR (seqR m)).choose_spec.1.2 (y n) (hy_in hnm)
    refine ⟨Set.range y, by rintro _ ⟨n, rfl⟩; exact hN₀M (hnextR (seqR n)).choose_spec.1.1,
      Set.infinite_range_of_injective hy_strict.injective, Or.inr fun s _ hsH hs𝒢 ↦ ?_⟩
    let idxS : Finset ℕ := s.image fun u ↦ if h : ∃ j, y j = u then h.choose else 0
    have hsn : s ⊆ (seqR (idxS.sup id + 1)).1 := fun _ hu ↦ by
      rcases hsH (Finset.mem_coe.mpr hu) with ⟨j, rfl⟩
      have hex : ∃ j', y j' = y j := ⟨j, rfl⟩
      exact hy_in (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image.mpr
        ⟨y j, hu, by simp only [hex, ↓reduceDIte]; exact hy_strict.injective hex.choose_spec⟩)))
    exact (seqR (idxS.sup id + 1)).2.2 s hsn (tailAboveSet s N₀) (Set.Subset.refl _)
      (tailAboveSet_infinite hN₀i) (hacc_m (fun P hP _ ↦ ⟨s, hs𝒢, Set.subset_union_left,
        fun _ ha b hb hab ↦ ha.elim id fun haP ↦ False.elim (lt_asymm hab ((hP haP).2 b hb))⟩)
        fun _ h ↦ h.1)

/-- Nash–Williams partition theorem: for every finite coloring of a Nash–Williams front `ℱ` on an
infinite set `M ⊆ ℕ`, there exist an infinite subset `H ⊆ M` and a color `col` such that every
`s ∈ ℱ` contained in `H` receives color `col`. -/
theorem nashWilliams_frontPartition_monochromatic.{u} {κ : Type u} [Finite κ]
    {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsNashWilliamsFront ℱ M) (c : Finset ℕ → κ) :
    ∃ (H : Set ℕ) (col : κ), H ⊆ M ∧ H.Infinite ∧
      ∀ s ∈ ℱ, (s : Set ℕ) ⊆ H → c s = col := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have haux : ∀ n : ℕ, ∀ {ι : Type u} [Fintype ι], Fintype.card ι = n →
      ∀ {ℱ : Set (Finset ℕ)} {M : Set ℕ}, IsNashWilliamsFront ℱ M → ∀ col : Finset ℕ → ι,
        ∃ (H : Set ℕ) (j : ι), H ⊆ M ∧ H.Infinite ∧ ∀ s ∈ ℱ, (s : Set ℕ) ⊆ H → col s = j := by
    intro n; induction n with
    | zero =>
      intro ι _ hcard ℱ M hF col
      obtain ⟨s, _, _⟩ := hF.2.2.2 M (Set.Subset.refl M) hF.1
      exact False.elim (Nat.not_lt_zero _ (hcard ▸ Fintype.card_pos_iff.mpr ⟨col s⟩))
    | succ n ih =>
      intro ι _ hcard ℱ M hF col
      obtain ⟨j₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨H₁, hH₁M, hH₁i, hmono | havoid⟩ :=
        nashWilliams_twoColor hF (show {s ∈ ℱ | col s = j₀} ⊆ ℱ from fun _ h ↦ h.1)
      · exact ⟨H₁, j₀, hH₁M, hH₁i, fun s hs hsH ↦ (hmono s hs hsH).2⟩
      · cases n with
        | zero =>
          obtain ⟨s, hsℱ, hsH₁⟩ := hF.2.2.2 H₁ hH₁M hH₁i
          have := Fintype.one_lt_card_iff.mpr ⟨col s, j₀, fun h ↦ havoid s hsℱ hsH₁.1 ⟨hsℱ, h⟩⟩
          omega
        | succ m =>
          let ι' := {j : ι // j ≠ j₀}
          have hcard' : Fintype.card ι' = m + 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
          obtain ⟨j₁, hj₁⟩ : ∃ j : ι, j ≠ j₀ := by
            by_contra hall; push Not at hall
            have := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm; omega
          let col' : Finset ℕ → ι' := fun s ↦ if h : col s ≠ j₀ then ⟨col s, h⟩ else ⟨j₁, hj₁⟩
          obtain ⟨H₂, j, hH₂H₁, hH₂i, hH₂mono⟩ := ih hcard' (hF.restrict hH₁M hH₁i) col'
          refine ⟨H₂, j.1, hH₂H₁.trans hH₁M, hH₂i, fun s hsℱ hsH₂ ↦ ?_⟩
          have hne : col s ≠ j₀ := fun heq ↦ havoid s hsℱ (hsH₂.trans hH₂H₁) ⟨hsℱ, heq⟩
          exact congrArg Subtype.val (show (⟨col s, hne⟩ : ι') = j by
            simpa [col', hne] using hH₂mono s ⟨hsℱ, hsH₂.trans hH₂H₁⟩ hsH₂)
  exact haux (Fintype.card κ) rfl hℱ c

/-- Nash–Williams partition theorem specialized to Nash–Williams barriers. -/
theorem nashWilliams_barrierPartition_monochromatic {κ : Type*} [Finite κ]
    {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsNashWilliamsBarrier ℱ M) (c : Finset ℕ → κ) :
    ∃ (H : Set ℕ) (col : κ), H ⊆ M ∧ H.Infinite ∧ ∀ s ∈ ℱ, (s : Set ℕ) ⊆ H → c s = col :=
  nashWilliams_frontPartition_monochromatic hℱ.1 c

/-- Nash–Williams partition theorem specialized to the Schreier barrier. -/
theorem nashWilliams_schreierPartition_monochromatic {κ : Type*} [Finite κ] (c : Finset ℕ → κ) :
    ∃ (H : Set ℕ) (col : κ), H.Infinite ∧ ∀ s ∈ schreierFamily, (s : Set ℕ) ⊆ H → c s = col := by
  obtain ⟨H, col, _, hHinf, hmono⟩ :=
    nashWilliams_barrierPartition_monochromatic schreierFamily_isNashWilliamsBarrier c
  exact ⟨H, col, hHinf, hmono⟩

end

end PaperLib.SetTheory.Ramsey
