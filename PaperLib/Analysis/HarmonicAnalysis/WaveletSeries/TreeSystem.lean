module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# Tree Systems, Real Partitions, and Rearrangement Partial-Sum Bounds

Foundational theory of signed tree systems of real-valued functions on ordered index types,
bi-infinite partitions of $\mathbb{R}$, shifted dyadic partitions, the nested-partition tree
system construction, and the Kashin–Saakyan-type finite tree-system rearrangement maximal
partial-sum inequality.

## Main definitions

* `PaperLib.MeasureTheory.IsTreeSystemWith`, `PaperLib.MeasureTheory.IsLinearTreeSystem`,
  `PaperLib.MeasureTheory.IsFiniteTreeSystem`, `PaperLib.MeasureTheory.IsSeqTreeSystem`: tree
  systems of functions with disjoint positive/negative branch sets.
* `PaperLib.MeasureTheory.RealPartition`, `PaperLib.MeasureTheory.RealPartition.interval`,
  `PaperLib.MeasureTheory.RealPartition.index`, `PaperLib.MeasureTheory.RealPartition.Refines`,
  `PaperLib.MeasureTheory.IsSignPreservingOn`,
  `PaperLib.MeasureTheory.RealPartition.IsSignPreserving`,
  `PaperLib.MeasureTheory.shiftedDyadicPartition`: bi-infinite partitions of $\mathbb{R}$,
  refinement, sign preservation, and shifted dyadic partitions.
* `PaperLib.MeasureTheory.partitionSeqOrderRank`,
  `PaperLib.MeasureTheory.strictIntervalCounterexample`: sequential lexicographic rank and $N = 3$
  strict-interval counterexample.

## Main results

* `PaperLib.MeasureTheory.isLinearTreeSystem_of_partitions`,
  `PaperLib.MeasureTheory.isFiniteTreeSystem_of_partitions_finset`,
  `PaperLib.MeasureTheory.isSeqTreeSystem_of_partitions`,
  `PaperLib.MeasureTheory.exists_partitions_not_isSeqTreeSystem`: nested-partition tree systems and
  sequential obstruction.
* `PaperLib.MeasureTheory.exists_perm_max_interval_sum_ge_half_sum_abs_of_pos`,
  `PaperLib.MeasureTheory.exists_perm_max_interval_sum_ge_half_sum_abs`,
  `PaperLib.MeasureTheory.exists_perm_sup_interval_sum_ge_half_sum_abs`,
  `PaperLib.MeasureTheory.not_exists_perm_strict_interval_sum_ge_half_sum_abs`: rearrangement
  maximal partial-sum inequality and necessity of singletons $p = q$.

## References

* B. Kashin and A. Saakyan, *Orthogonal Series*, AMS, 2005, DOI `10.1090/mmono/075`.
* V. Kadets and M. Kadets, *Rearrangements of Series in Banach Spaces*, AMS, 1991,
  DOI `10.1090/mmono/086`.
* P. Wojtaszczyk, *A Mathematical Introduction to Wavelets*, CUP, 1997,
  DOI `10.1017/cbo9780511623790`.
* D. L. Donoho, *Unconditional Bases Are Optimal Bases for Data Compression and for Statistical
  Estimation*, Appl. Comput. Harmon. Anal. (1993), DOI `10.1006/acha.1993.1008`.
* R. Salem, *A new proof of a theorem of Menchoff*, Duke Math. J. 8 (1941), no. 2, 269–272,
  DOI `10.1215/s0012-7094-41-00820-7`.
-/

public section

open Set
open scoped BigOperators

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Tree Systems -/

/-- A family `f : ι → ℝ → ℝ` indexed by a type with `<` forms a tree system with branch sets
`Upos` and `Uneg` if `Upos i` and `Uneg i` are disjoint, any higher-indexed branch `Upos n ∪ Uneg n`
is either contained in `Upos k`, contained in `Uneg k`, or disjoint from `Upos k ∪ Uneg k` for
`k < n`, and `f i` can be positive only on `Upos i` and negative only on `Uneg i`. -/
@[expose] def IsTreeSystemWith {ι : Type*} [LT ι] (f : ι → ℝ → ℝ) (Upos Uneg : ι → Set ℝ) :
    Prop :=
  (∀ i, Disjoint (Upos i) (Uneg i)) ∧
  (∀ k n, k < n →
    (Upos n ∪ Uneg n ⊆ Upos k ∨ Upos n ∪ Uneg n ⊆ Uneg k ∨
      Disjoint (Upos n ∪ Uneg n) (Upos k ∪ Uneg k))) ∧
  (∀ i x, 0 < f i x → x ∈ Upos i) ∧
  (∀ i x, f i x < 0 → x ∈ Uneg i)

theorem isTreeSystemWith_def {ι : Type*} [LT ι] (f : ι → ℝ → ℝ) (Upos Uneg : ι → Set ℝ) :
    IsTreeSystemWith f Upos Uneg =
      ((∀ i, Disjoint (Upos i) (Uneg i)) ∧
      (∀ k n, k < n →
        (Upos n ∪ Uneg n ⊆ Upos k ∨ Upos n ∪ Uneg n ⊆ Uneg k ∨
          Disjoint (Upos n ∪ Uneg n) (Upos k ∪ Uneg k))) ∧
      (∀ i x, 0 < f i x → x ∈ Upos i) ∧
      (∀ i x, f i x < 0 → x ∈ Uneg i)) := rfl

theorem isTreeSystemWith_iff {ι : Type*} [LT ι] {f : ι → ℝ → ℝ} {Upos Uneg : ι → Set ℝ} :
    IsTreeSystemWith f Upos Uneg ↔
      (∀ i, Disjoint (Upos i) (Uneg i)) ∧
      (∀ k n, k < n →
        (Upos n ∪ Uneg n ⊆ Upos k ∨ Upos n ∪ Uneg n ⊆ Uneg k ∨
          Disjoint (Upos n ∪ Uneg n) (Upos k ∪ Uneg k))) ∧
      (∀ i x, 0 < f i x → x ∈ Upos i) ∧
      (∀ i x, f i x < 0 → x ∈ Uneg i) := Iff.rfl

section TreeSystemAPI

variable {ι : Type*} [LT ι] {f : ι → ℝ → ℝ} {Upos Uneg : ι → Set ℝ}

/-- Disjointness of positive and negative branch sets in a tree system. -/
theorem IsTreeSystemWith.disjoint (h : IsTreeSystemWith f Upos Uneg) (i : ι) :
    Disjoint (Upos i) (Uneg i) := h.1 i

/-- Nestedness or disjointness of branch supports for `k < n` in a tree system. -/
theorem IsTreeSystemWith.branch (h : IsTreeSystemWith f Upos Uneg) {k n : ι} (hkn : k < n) :
    Upos n ∪ Uneg n ⊆ Upos k ∨ Upos n ∪ Uneg n ⊆ Uneg k ∨
      Disjoint (Upos n ∪ Uneg n) (Upos k ∪ Uneg k) := h.2.1 k n hkn

/-- Positive values of `f i` occur only inside `Upos i`. -/
theorem IsTreeSystemWith.mem_pos_of_pos (h : IsTreeSystemWith f Upos Uneg) {i : ι} {x : ℝ}
    (hx : 0 < f i x) : x ∈ Upos i := h.2.2.1 i x hx

/-- Negative values of `f i` occur only inside `Uneg i`. -/
theorem IsTreeSystemWith.mem_neg_of_neg (h : IsTreeSystemWith f Upos Uneg) {i : ι} {x : ℝ}
    (hx : f i x < 0) : x ∈ Uneg i := h.2.2.2 i x hx

/-- On `Upos i`, the function `f i` is nonnegative. -/
theorem IsTreeSystemWith.nonneg_of_mem_pos (h : IsTreeSystemWith f Upos Uneg) {i : ι} {x : ℝ}
    (hx : x ∈ Upos i) : 0 ≤ f i x := by
  by_contra hneg; push Not at hneg
  exact (h.disjoint i).le_bot ⟨hx, h.mem_neg_of_neg hneg⟩

/-- On `Uneg i`, the function `f i` is nonpositive. -/
theorem IsTreeSystemWith.nonpos_of_mem_neg (h : IsTreeSystemWith f Upos Uneg) {i : ι} {x : ℝ}
    (hx : x ∈ Uneg i) : f i x ≤ 0 := by
  by_contra hpos; push Not at hpos
  exact (h.disjoint i).le_bot ⟨h.mem_pos_of_pos hpos, hx⟩

/-- Outside `Upos i ∪ Uneg i`, the function `f i` vanishes. -/
theorem IsTreeSystemWith.eq_zero_of_not_mem (h : IsTreeSystemWith f Upos Uneg) {i : ι} {x : ℝ}
    (hx : x ∉ Upos i ∪ Uneg i) : f i x = 0 := by
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun hl ↦ hx (Or.inr (h.mem_neg_of_neg hl)))
    (fun hg ↦ hx (Or.inl (h.mem_pos_of_pos hg)))

/-- Characterization of `IsTreeSystemWith` via sign constraints on `Upos`, `Uneg` and vanishing
outside `Upos ∪ Uneg`. -/
theorem isTreeSystemWith_iff_sign_and_eq_zero_outside :
    IsTreeSystemWith f Upos Uneg ↔
      (∀ i, Disjoint (Upos i) (Uneg i)) ∧
      (∀ k n, k < n →
        (Upos n ∪ Uneg n ⊆ Upos k ∨ Upos n ∪ Uneg n ⊆ Uneg k ∨
          Disjoint (Upos n ∪ Uneg n) (Upos k ∪ Uneg k))) ∧
      (∀ i x, x ∈ Upos i → 0 ≤ f i x) ∧
      (∀ i x, x ∈ Uneg i → f i x ≤ 0) ∧
      (∀ i x, x ∉ Upos i ∪ Uneg i → f i x = 0) := by
  refine ⟨fun h ↦ ⟨h.disjoint, h.2.1, fun _ _ hx ↦ h.nonneg_of_mem_pos hx,
    fun _ _ hx ↦ h.nonpos_of_mem_neg hx, fun _ _ hx ↦ h.eq_zero_of_not_mem hx⟩, ?_⟩
  rintro ⟨hdisj, hbr, hpos, hneg, hzero⟩
  refine ⟨hdisj, hbr, fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩
  · by_cases hm : x ∈ Upos i ∪ Uneg i
    · exact hm.resolve_right fun hn ↦ by linarith [hneg i x hn]
    · exfalso; linarith [hzero i x hm]
  · by_cases hm : x ∈ Upos i ∪ Uneg i
    · exact hm.resolve_left fun hp ↦ by linarith [hpos i x hp]
    · exfalso; linarith [hzero i x hm]

/-- Precomposition by an order-preserving map between `<`-types preserves `IsTreeSystemWith`. -/
theorem IsTreeSystemWith.comp_lt {κ : Type*} [LT κ] {e : κ → ι}
    (he : ∀ ⦃a b : κ⦄, a < b → e a < e b) (h : IsTreeSystemWith f Upos Uneg) :
    IsTreeSystemWith (f ∘ e) (Upos ∘ e) (Uneg ∘ e) :=
  ⟨fun i ↦ h.disjoint (e i), fun _ _ hkn ↦ h.branch (he hkn),
   fun _ _ hx ↦ h.mem_pos_of_pos hx, fun _ _ hx ↦ h.mem_neg_of_neg hx⟩

/-- Precomposition by a strictly monotone map preserves `IsTreeSystemWith`. -/
theorem IsTreeSystemWith.comp_strictMono {κ ι' : Type*} [Preorder κ] [Preorder ι']
    {f' : ι' → ℝ → ℝ} {Upos' Uneg' : ι' → Set ℝ} {e : κ → ι'}
    (he : StrictMono e) (h : IsTreeSystemWith f' Upos' Uneg') :
    IsTreeSystemWith (f' ∘ e) (Upos' ∘ e) (Uneg' ∘ e) :=
  h.comp_lt fun _ _ hlt ↦ he hlt

end TreeSystemAPI

/-- A family `f : ι → ℝ → ℝ` indexed by a linearly ordered type is a linear tree system if
there exist branch sets `Upos, Uneg : ι → Set ℝ` making `f` a tree system. -/
@[expose] def IsLinearTreeSystem {ι : Type*} [LinearOrder ι] (f : ι → ℝ → ℝ) : Prop :=
  ∃ Upos Uneg, IsTreeSystemWith f Upos Uneg

theorem isLinearTreeSystem_def {ι : Type*} [LinearOrder ι] (f : ι → ℝ → ℝ) :
    IsLinearTreeSystem f = ∃ Upos Uneg, IsTreeSystemWith f Upos Uneg := rfl

theorem isLinearTreeSystem_iff {ι : Type*} [LinearOrder ι] {f : ι → ℝ → ℝ} :
    IsLinearTreeSystem f ↔ ∃ Upos Uneg, IsTreeSystemWith f Upos Uneg := Iff.rfl

/-- Precomposition by a strictly monotone map preserves `IsLinearTreeSystem`. -/
theorem IsLinearTreeSystem.comp_strictMono {κ ι : Type*} [LinearOrder κ] [LinearOrder ι]
    {f : ι → ℝ → ℝ} {e : κ → ι} (he : StrictMono e) (h : IsLinearTreeSystem f) :
    IsLinearTreeSystem (f ∘ e) := by
  rcases h with ⟨Upos, Uneg, hU⟩
  exact ⟨Upos ∘ e, Uneg ∘ e, hU.comp_strictMono he⟩

/-- Invariance of `IsLinearTreeSystem` under order isomorphisms. -/
theorem isLinearTreeSystem_comp_orderIso_iff {κ ι : Type*} [LinearOrder κ] [LinearOrder ι]
    (f : ι → ℝ → ℝ) (e : κ ≃o ι) :
    IsLinearTreeSystem (f ∘ e) ↔ IsLinearTreeSystem f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_strictMono e.symm.strictMono,
   fun h ↦ h.comp_strictMono e.strictMono⟩

/-- Constructing a linear tree system from branch sets `Upos`, `Uneg` on which `f` is `≥ 0`,
`≤ 0`, and vanishes outside `Upos ∪ Uneg`. -/
theorem isLinearTreeSystem_of_eq_zero_outside {ι : Type*} [LinearOrder ι]
    {f : ι → ℝ → ℝ} (Upos Uneg : ι → Set ℝ)
    (hdisj : ∀ i, Disjoint (Upos i) (Uneg i))
    (hbr : ∀ k n, k < n →
      (Upos n ∪ Uneg n ⊆ Upos k ∨ Upos n ∪ Uneg n ⊆ Uneg k ∨
        Disjoint (Upos n ∪ Uneg n) (Upos k ∪ Uneg k)))
    (hpos : ∀ i x, x ∈ Upos i → 0 ≤ f i x)
    (hneg : ∀ i x, x ∈ Uneg i → f i x ≤ 0)
    (hzero : ∀ i x, x ∉ Upos i ∪ Uneg i → f i x = 0) :
    IsLinearTreeSystem f :=
  ⟨Upos, Uneg, isTreeSystemWith_iff_sign_and_eq_zero_outside.mpr
    ⟨hdisj, hbr, hpos, hneg, hzero⟩⟩

/-- A finite family `f : Fin N → ℝ → ℝ` is a finite tree system if it is a linear tree system on
`Fin N`. -/
@[expose] def IsFiniteTreeSystem (N : ℕ) (f : Fin N → ℝ → ℝ) : Prop :=
  IsLinearTreeSystem f

theorem isFiniteTreeSystem_def (N : ℕ) (f : Fin N → ℝ → ℝ) :
    IsFiniteTreeSystem N f = IsLinearTreeSystem f := rfl

theorem isFiniteTreeSystem_iff {N : ℕ} {f : Fin N → ℝ → ℝ} :
    IsFiniteTreeSystem N f ↔ ∃ Upos Uneg, IsTreeSystemWith f Upos Uneg := Iff.rfl

/-- Reindexing a finite tree system by an order isomorphism `Fin N ≃o Fin N`. -/
theorem IsFiniteTreeSystem.reindex {N : ℕ} {f : Fin N → ℝ → ℝ} (e : Fin N ≃o Fin N)
    (hf : IsFiniteTreeSystem N f) : IsFiniteTreeSystem N (f ∘ e) :=
  hf.comp_strictMono e.strictMono

@[simp]
theorem isFiniteTreeSystem_reindex_iff {N : ℕ} (f : Fin N → ℝ → ℝ) (e : Fin N ≃o Fin N) :
    IsFiniteTreeSystem N (f ∘ e) ↔ IsFiniteTreeSystem N f :=
  isLinearTreeSystem_comp_orderIso_iff f e

/-- Constructing a finite tree system from branch sets on which `f` is `≥ 0`, `≤ 0`, and vanishes
outside `Upos ∪ Uneg`. -/
theorem isFiniteTreeSystem_of_eq_zero_outside {N : ℕ} {f : Fin N → ℝ → ℝ}
    (Upos Uneg : Fin N → Set ℝ)
    (hdisj : ∀ i, Disjoint (Upos i) (Uneg i))
    (hbr : ∀ k n, k < n →
      (Upos n ∪ Uneg n ⊆ Upos k ∨ Upos n ∪ Uneg n ⊆ Uneg k ∨
        Disjoint (Upos n ∪ Uneg n) (Upos k ∪ Uneg k)))
    (hpos : ∀ i x, x ∈ Upos i → 0 ≤ f i x)
    (hneg : ∀ i x, x ∈ Uneg i → f i x ≤ 0)
    (hzero : ∀ i x, x ∉ Upos i ∪ Uneg i → f i x = 0) :
    IsFiniteTreeSystem N f :=
  isLinearTreeSystem_of_eq_zero_outside Upos Uneg hdisj hbr hpos hneg hzero

/-- Restricting a linear tree system to any finite subset `S : Finset ι` in increasing order yields
a finite tree system of size `S.card`. -/
theorem IsLinearTreeSystem.isFiniteTreeSystem_orderEmbOfFin {ι : Type*} [LinearOrder ι]
    {f : ι → ℝ → ℝ} (hf : IsLinearTreeSystem f) (S : Finset ι) :
    IsFiniteTreeSystem S.card (fun k ↦ f (S.orderEmbOfFin rfl k)) :=
  hf.comp_strictMono (S.orderEmbOfFin rfl).strictMono

/-- A countable sequence `f : ℕ → ℝ → ℝ` is a sequential tree system if it is a linear tree
system on `ℕ`. -/
@[expose] def IsSeqTreeSystem (f : ℕ → ℝ → ℝ) : Prop :=
  IsLinearTreeSystem f

theorem isSeqTreeSystem_def (f : ℕ → ℝ → ℝ) :
    IsSeqTreeSystem f = IsLinearTreeSystem f := rfl

theorem isSeqTreeSystem_iff {f : ℕ → ℝ → ℝ} :
    IsSeqTreeSystem f ↔ ∃ Upos Uneg, IsTreeSystemWith f Upos Uneg := Iff.rfl

/-- Restricting a sequential tree system to any finite index set `S : Finset ℕ` in increasing
order yields a finite tree system. -/
theorem IsSeqTreeSystem.isFiniteTreeSystem_orderEmbOfFin {f : ℕ → ℝ → ℝ}
    (hf : IsSeqTreeSystem f) (S : Finset ℕ) :
    IsFiniteTreeSystem S.card (fun k ↦ f (S.orderEmbOfFin rfl k)) :=
  IsLinearTreeSystem.isFiniteTreeSystem_orderEmbOfFin hf S

/-- If a family `f : ι → ℝ → ℝ` admits an `ℕ`-reordering `e : ℕ ≃ ι` into a sequential tree
system, then every finite subset `S : Finset ι` admits a bijection `emb : Fin S.card ≃ S` making
`fun k ↦ f (emb k)` a finite tree system. -/
theorem isFiniteTreeSystem_of_seq_equiv_finset {ι : Type*} {f : ι → ℝ → ℝ} (e : ℕ ≃ ι)
    (hf : IsSeqTreeSystem (f ∘ e)) (S : Finset ι) :
    ∃ emb : Fin S.card ≃ S, IsFiniteTreeSystem S.card (fun k ↦ f (emb k)) := by
  classical
  let T : Finset ℕ := S.map e.symm.toEmbedding
  have hTcard : T.card = S.card := Finset.card_map _
  let embN : Fin S.card ↪o ℕ := T.orderEmbOfFin hTcard
  have hemb_mem : ∀ k : Fin S.card, e (embN k) ∈ S := fun k ↦ by
    rcases Finset.mem_map.mp (T.orderEmbOfFin_mem hTcard k) with ⟨y, hyS, hy⟩
    have hy' : e (embN k) = y := by rw [← hy]; exact e.apply_symm_apply y
    exact hy' ▸ hyS
  have hemb_inj : Function.Injective (fun k : Fin S.card ↦ (⟨e (embN k), hemb_mem k⟩ : S)) :=
    fun _ _ hab ↦ embN.injective (e.injective (congrArg Subtype.val hab))
  let emb : Fin S.card ≃ S :=
    Equiv.ofBijective (fun k ↦ ⟨e (embN k), hemb_mem k⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hemb_inj, by simp [Fintype.card_coe]⟩)
  have hlin : IsLinearTreeSystem ((f ∘ e) ∘ embN) := hf.comp_strictMono embN.strictMono
  exact ⟨emb, hlin⟩

/-- If a family `f : ι → ℝ → ℝ` admits an `ℕ`-reordering `e : ℕ ≃ ι` into a sequential tree
system, then any injective finite subfamily `g : Fin N → ι` can be permuted into a finite tree
system. -/
theorem isFiniteTreeSystem_of_seq_equiv_injective {ι : Type*} {f : ι → ℝ → ℝ} (e : ℕ ≃ ι)
    (hf : IsSeqTreeSystem (f ∘ e)) {N : ℕ} {g : Fin N → ι} (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin N), IsFiniteTreeSystem N (fun k ↦ f (g (σ k))) := by
  classical
  let S : Finset ι := Finset.univ.image g
  have hScard : S.card = N := by rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  obtain ⟨emb, hemb⟩ := isFiniteTreeSystem_of_seq_equiv_finset e hf S
  let gSub : Fin N → S := fun k ↦ ⟨g k, Finset.mem_image_of_mem g (Finset.mem_univ k)⟩
  let eqvG : Fin N ≃ S :=
    Equiv.ofBijective gSub ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hab ↦ hg (congrArg Subtype.val hab), by simp [Fintype.card_coe, hScard]⟩)
  let σ : Equiv.Perm (Fin N) := (Fin.castOrderIso hScard.symm).toEquiv.trans (emb.trans eqvG.symm)
  refine ⟨σ, ?_⟩
  have hfun : (fun k : Fin N ↦ f (g (σ k))) =
      (fun k : Fin S.card ↦ f (emb k)) ∘ (Fin.castOrderIso hScard.symm) := by
    ext k x
    have hval := congrArg Subtype.val (eqvG.apply_symm_apply (emb (Fin.cast hScard.symm k)))
    change f (g (eqvG.symm (emb (Fin.cast hScard.symm k)))) x = f (emb (Fin.cast hScard.symm k)) x
    exact congrArg (fun z ↦ f z x) hval
  rw [hfun]
  exact hemb.comp_strictMono (Fin.castOrderIso hScard.symm).strictMono

/-- The zero family on any linearly ordered type is a linear tree system. -/
theorem isLinearTreeSystem_zero {ι : Type*} [LinearOrder ι] :
    IsLinearTreeSystem (fun (_ : ι) (_ : ℝ) ↦ (0 : ℝ)) :=
  isLinearTreeSystem_of_eq_zero_outside (fun _ ↦ ∅) (fun _ ↦ ∅)
    (fun _ ↦ disjoint_empty _) (fun _ _ _ ↦ Or.inl (by simp))
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ rfl)

/-! ### 2. Real Partitions and Sign-Preserving Intervals -/

/-- A bi-infinite partition of `ℝ` into half-open intervals `[endpoints (j - 1), endpoints j)`
determined by a strictly increasing sequence `endpoints : ℤ → ℝ` unbounded at both `±∞`. -/
@[ext]
structure RealPartition where
  /-- Strictly increasing sequence of partition endpoints indexed by `ℤ`. -/
  endpoints : ℤ → ℝ
  /-- Strict monotonicity of the partition endpoints. -/
  strictMono : StrictMono endpoints
  /-- The partition endpoints tend to `+∞` as `j → +∞`. -/
  tendsto_top : Filter.Tendsto endpoints Filter.atTop Filter.atTop
  /-- The partition endpoints tend to `-∞` as `j → -∞`. -/
  tendsto_bot : Filter.Tendsto endpoints Filter.atBot Filter.atBot

namespace RealPartition

@[simp]
theorem endpoints_lt_iff (F : RealPartition) {i j : ℤ} :
    F.endpoints i < F.endpoints j ↔ i < j := F.strictMono.lt_iff_lt

@[simp]
theorem endpoints_le_iff (F : RealPartition) {i j : ℤ} :
    F.endpoints i ≤ F.endpoints j ↔ i ≤ j := F.strictMono.le_iff_le

@[simp]
theorem endpoints_inj (F : RealPartition) {i j : ℤ} :
    F.endpoints i = F.endpoints j ↔ i = j := F.strictMono.injective.eq_iff

/-- The `j`-th half-open interval `[endpoints (j - 1), endpoints j)` of a `RealPartition`. -/
@[expose] def interval (F : RealPartition) (j : ℤ) : Set ℝ :=
  Set.Ico (F.endpoints (j - 1)) (F.endpoints j)

theorem interval_def (F : RealPartition) (j : ℤ) :
    F.interval j = Set.Ico (F.endpoints (j - 1)) (F.endpoints j) := rfl

@[simp, grind =]
theorem mem_interval (F : RealPartition) {j : ℤ} {x : ℝ} :
    x ∈ F.interval j ↔ F.endpoints (j - 1) ≤ x ∧ x < F.endpoints j := Iff.rfl

/-- Every interval `F.interval j` of a `RealPartition` is nonempty. -/
theorem nonempty_interval (F : RealPartition) (j : ℤ) : (F.interval j).Nonempty :=
  ⟨F.endpoints (j - 1), le_rfl, F.strictMono (sub_one_lt j)⟩

/-- Every interval `F.interval j` of a `RealPartition` is Borel measurable. -/
@[measurability]
theorem measurableSet_interval (F : RealPartition) (j : ℤ) : MeasurableSet (F.interval j) :=
  measurableSet_Ico

/-- Distinct intervals of a `RealPartition` are disjoint. -/
theorem pairwiseDisjoint_interval (F : RealPartition) :
    Pairwise (Function.onFun Disjoint F.interval) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : F.endpoints i ≤ F.endpoints (j - 1) :=
      (F.endpoints_le_iff).mpr (Int.le_sub_one_of_lt hlt)
    linarith [hxi.2, hxj.1]
  · have hle : F.endpoints j ≤ F.endpoints (i - 1) :=
      (F.endpoints_le_iff).mpr (Int.le_sub_one_of_lt hgt)
    linarith [hxj.2, hxi.1]

/-- Every real number `x` belongs to a unique interval `F.interval j`. -/
theorem existsUnique_mem_interval (F : RealPartition) (x : ℝ) :
    ∃! j : ℤ, x ∈ F.interval j := by
  classical
  obtain ⟨N, hN⟩ := (F.tendsto_top.eventually (Filter.eventually_gt_atTop x)).exists
  obtain ⟨M, hM⟩ := (F.tendsto_bot.eventually (Filter.eventually_le_atBot x)).exists
  have hMN : M < N := F.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hM hN)
  have hex : ∃ k : ℕ, x < F.endpoints (M + k) :=
    ⟨(N - M).toNat, by rwa [show M + ((N - M).toNat : ℤ) = N by omega]⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : x < F.endpoints (M + k₀) := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, Int.ofNat_zero, add_zero] at hk₀_spec
    exact not_lt_of_ge hM hk₀_spec
  let j : ℤ := M + k₀
  have hleft : F.endpoints (j - 1) ≤ x := by
    have hnot := Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one)
    push Not at hnot
    rwa [show M + ((k₀ - 1 : ℕ) : ℤ) = j - 1 by dsimp [j]; omega] at hnot
  refine ⟨j, ⟨hleft, hk₀_spec⟩, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact (F.pairwiseDisjoint_interval hne).le_bot ⟨hj', ⟨hleft, hk₀_spec⟩⟩

/-- The intervals of a `RealPartition` cover `ℝ`. -/
theorem iUnion_interval_eq_univ (F : RealPartition) : (⋃ j : ℤ, F.interval j) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact (F.existsUnique_mem_interval x).exists

/-- The unique interval index `j : ℤ` such that `x ∈ F.interval j`. -/
noncomputable def index (F : RealPartition) (x : ℝ) : ℤ :=
  (F.existsUnique_mem_interval x).choose

theorem mem_interval_index (F : RealPartition) (x : ℝ) : x ∈ F.interval (F.index x) :=
  (F.existsUnique_mem_interval x).choose_spec.1

@[simp]
theorem index_eq_iff (F : RealPartition) {x : ℝ} {j : ℤ} :
    F.index x = j ↔ x ∈ F.interval j :=
  ⟨fun h ↦ h ▸ F.mem_interval_index x,
   fun hx ↦ ((F.existsUnique_mem_interval x).choose_spec.2 j hx).symm⟩

/-- A partition `F` refines to `C` (equivalently `C` is finer than `F`) if every interval
`F.interval j` is a union of intervals of `C`. -/
@[expose] def Refines (F C : RealPartition) : Prop :=
  ∀ j : ℤ, ∃ S : Set ℤ, F.interval j = ⋃ i ∈ S, C.interval i

theorem refines_def (F C : RealPartition) :
    F.Refines C = ∀ j : ℤ, ∃ S : Set ℤ, F.interval j = ⋃ i ∈ S, C.interval i := rfl

/-- Characterization of `F.Refines C` by every interval `C.interval i` lying inside some
interval `F.interval j`. -/
theorem refines_iff_subset (F C : RealPartition) :
    F.Refines C ↔ ∀ i : ℤ, ∃ j : ℤ, C.interval i ⊆ F.interval j := by
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := C.nonempty_interval i
    let j := F.index x
    obtain ⟨S, hS⟩ := h j
    have hxj : x ∈ F.interval j := F.mem_interval_index x
    rw [hS, Set.mem_iUnion₂] at hxj
    rcases hxj with ⟨i', hi'S, hxi'⟩
    have hii' : i = i' := by
      by_contra hne; exact (C.pairwiseDisjoint_interval hne).le_bot ⟨hx, hxi'⟩
    subst hii'
    refine ⟨j, fun y hy ↦ ?_⟩
    rw [hS]; exact Set.mem_iUnion₂.mpr ⟨i, hi'S, hy⟩
  · intro h j
    refine ⟨{i : ℤ | C.interval i ⊆ F.interval j}, ?_⟩
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi, hxi⟩ ↦ hi hxi⟩
    let i := C.index x
    have hxi : x ∈ C.interval i := C.mem_interval_index x
    obtain ⟨j', hj'⟩ := h i
    have hjj' : j = j' := by
      by_contra hne; exact (F.pairwiseDisjoint_interval hne).le_bot ⟨hx, hj' hxi⟩
    subst hjj'; exact ⟨i, hj', hxi⟩

/-- Characterization of `F.Refines C` by endpoint inclusion `Set.range F.endpoints ⊆ Set.range
C.endpoints`. -/
theorem refines_iff_range_subset (F C : RealPartition) :
    F.Refines C ↔ Set.range F.endpoints ⊆ Set.range C.endpoints := by
  rw [F.refines_iff_subset C]
  constructor
  · rintro h y ⟨j, rfl⟩
    let i := C.index (F.endpoints j)
    have hmem : F.endpoints j ∈ C.interval i := C.mem_interval_index _
    obtain ⟨j', hj'⟩ := h i
    have hleft_mem := hj' ⟨le_rfl, C.strictMono (sub_one_lt i)⟩
    have hjj' : j < j' := (F.endpoints_lt_iff).mp (hj' hmem).2
    have hle' : F.endpoints j ≤ F.endpoints (j' - 1) :=
      (F.endpoints_le_iff).mpr (Int.le_sub_one_of_lt hjj')
    exact ⟨i - 1, le_antisymm hmem.1 (le_trans hle' hleft_mem.1)⟩
  · intro h i
    obtain ⟨x, hx⟩ := C.nonempty_interval i
    let j := F.index x
    have hxj : x ∈ F.interval j := F.mem_interval_index x
    obtain ⟨a, ha⟩ := h ⟨j - 1, rfl⟩
    obtain ⟨b, hb⟩ := h ⟨j, rfl⟩
    have hlta : C.endpoints a < C.endpoints i := by rw [ha]; exact lt_of_le_of_lt hxj.1 hx.2
    have hltb : C.endpoints (i - 1) < C.endpoints b := by rw [hb]; exact lt_of_le_of_lt hx.1 hxj.2
    have hai : a ≤ i - 1 := Int.le_sub_one_of_lt ((C.endpoints_lt_iff).mp hlta)
    have hib : i ≤ b := by have h1 := Int.le_sub_one_of_lt ((C.endpoints_lt_iff).mp hltb); omega
    refine ⟨j, fun y hy ↦ ⟨?_, ?_⟩⟩
    · rw [← ha]; exact le_trans ((C.endpoints_le_iff).mpr hai) hy.1
    · rw [← hb]; exact lt_of_lt_of_le hy.2 ((C.endpoints_le_iff).mpr hib)

theorem Refines.refl (F : RealPartition) : F.Refines F :=
  (F.refines_iff_range_subset F).mpr Subset.rfl

theorem Refines.trans {F C D : RealPartition} (hFC : F.Refines C) (hCD : C.Refines D) :
    F.Refines D := by
  rw [refines_iff_range_subset] at hFC hCD ⊢; exact hFC.trans hCD

/-- If `F.Refines C`, every interval `C.interval i` is contained in a unique interval
`F.interval j`. -/
theorem Refines.subset_unique {F C : RealPartition} (hFC : F.Refines C) (i : ℤ) :
    ∃! j : ℤ, C.interval i ⊆ F.interval j := by
  obtain ⟨j, hj⟩ := (F.refines_iff_subset C).mp hFC i
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  obtain ⟨x, hx⟩ := C.nonempty_interval i
  by_contra hne; exact (F.pairwiseDisjoint_interval hne).le_bot ⟨hj' hx, hj hx⟩

/-- If `F.Refines C`, every interval `C.interval i` is contained in some interval `F.interval j`. -/
theorem Refines.exists_subset {F C : RealPartition} (hFC : F.Refines C) (i : ℤ) :
    ∃ j : ℤ, C.interval i ⊆ F.interval j := (F.refines_iff_subset C).mp hFC i

/-- If `F.Refines C`, then each interval `C.interval i` is either contained in `F.interval j` or
disjoint from `F.interval j`. -/
theorem Refines.subset_or_disjoint {F C : RealPartition} (hFC : F.Refines C) (i j : ℤ) :
    C.interval i ⊆ F.interval j ∨ Disjoint (C.interval i) (F.interval j) := by
  obtain ⟨j', hj'⟩ := hFC.exists_subset i
  by_cases hjj' : j' = j
  · subst hjj'; exact Or.inl hj'
  · exact Or.inr ((F.pairwiseDisjoint_interval hjj').mono_left hj')

end RealPartition

/-- A function `f : ℝ → ℝ` is sign-preserving on a set `I` if either `0 ≤ f x` for all `x ∈ I`
or `f x ≤ 0` for all `x ∈ I`. -/
@[expose] def IsSignPreservingOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ f x) ∨ (∀ x ∈ I, f x ≤ 0)

theorem isSignPreservingOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsSignPreservingOn f I = ((∀ x ∈ I, 0 ≤ f x) ∨ (∀ x ∈ I, f x ≤ 0)) := rfl

theorem isSignPreservingOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsSignPreservingOn f I ↔ (∀ x ∈ I, 0 ≤ f x) ∨ (∀ x ∈ I, f x ≤ 0) := Iff.rfl

theorem IsSignPreservingOn.mono {f : ℝ → ℝ} {I J : Set ℝ} (hJI : J ⊆ I)
    (h : IsSignPreservingOn f I) : IsSignPreservingOn f J :=
  h.imp (fun hpos x hx ↦ hpos x (hJI hx)) (fun hneg x hx ↦ hneg x (hJI hx))

/-- A function `f : ℝ → ℝ` is sign-preserving with respect to a partition `C` if it is
sign-preserving on every interval `C.interval i`. -/
@[expose] def RealPartition.IsSignPreserving (C : RealPartition) (f : ℝ → ℝ) : Prop :=
  ∀ i : ℤ, IsSignPreservingOn f (C.interval i)

theorem RealPartition.isSignPreserving_def (C : RealPartition) (f : ℝ → ℝ) :
    C.IsSignPreserving f = ∀ i : ℤ, IsSignPreservingOn f (C.interval i) := rfl

theorem RealPartition.isSignPreserving_iff {C : RealPartition} {f : ℝ → ℝ} :
    C.IsSignPreserving f ↔ ∀ i : ℤ, IsSignPreservingOn f (C.interval i) := Iff.rfl

theorem RealPartition.IsSignPreserving.of_refines {D C : RealPartition} {f : ℝ → ℝ}
    (hDC : D.Refines C) (hDf : D.IsSignPreserving f) : C.IsSignPreserving f := fun i ↦ by
  obtain ⟨j, hj⟩ := hDC.exists_subset i; exact (hDf j).mono hj

/-- The shifted dyadic partition of `ℝ` at scale `m : ℤ` and shift `τ : ℝ`, with endpoints
`j * 2 ^ (-m) + τ`. -/
@[expose] noncomputable def shiftedDyadicPartition (τ : ℝ) (m : ℤ) : RealPartition where
  endpoints j := (j : ℝ) * (2 : ℝ) ^ (-m) + τ
  strictMono := fun _ _ hab ↦ by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (-m) := zpow_pos (by norm_num) _
    linarith [mul_lt_mul_of_pos_right (Int.cast_lt.mpr hab) hpow]
  tendsto_top := Filter.tendsto_atTop.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := exists_int_gt ((b - τ) * (2 : ℝ) ^ m)
    refine Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-m) := zpow_pos (by norm_num) (-m)
    have h1 : (b - τ) * (2 : ℝ) ^ m < (j : ℝ) := lt_of_lt_of_le hN (Int.cast_le.mpr hj)
    have h2 := mul_lt_mul_of_pos_right h1 hpow_pos
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at h2
    linarith
  tendsto_bot := Filter.tendsto_atBot.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := exists_int_lt ((b - τ) * (2 : ℝ) ^ m)
    refine Filter.eventually_atBot.mpr ⟨N, fun j hj ↦ ?_⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-m) := zpow_pos (by norm_num) (-m)
    have h1 : (j : ℝ) < (b - τ) * (2 : ℝ) ^ m := lt_of_le_of_lt (Int.cast_le.mpr hj) hN
    have h2 := mul_lt_mul_of_pos_right h1 hpow_pos
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at h2
    linarith

@[simp]
theorem shiftedDyadicPartition_endpoints (τ : ℝ) (m j : ℤ) :
    (shiftedDyadicPartition τ m).endpoints j = (j : ℝ) * (2 : ℝ) ^ (-m) + τ := rfl

/-- Explicit half-open interval formula for `shiftedDyadicPartition τ m`. -/
theorem shiftedDyadicPartition_interval (τ : ℝ) (m j : ℤ) :
    (shiftedDyadicPartition τ m).interval j =
      Set.Ico (((j : ℝ) - 1) * (2 : ℝ) ^ (-m) + τ) ((j : ℝ) * (2 : ℝ) ^ (-m) + τ) := by
  simp [RealPartition.interval, shiftedDyadicPartition]

/-- Refinement between shifted dyadic partitions when `m₁ ≤ m₂` and `τ₁ - τ₂ = k * 2 ^ (-m₂)`. -/
theorem shiftedDyadicPartition_refines_of_sub_eq {τ₁ τ₂ : ℝ} {m₁ m₂ k : ℤ} (hm : m₁ ≤ m₂)
    (hshift : τ₁ - τ₂ = (k : ℝ) * (2 : ℝ) ^ (-m₂)) :
    (shiftedDyadicPartition τ₁ m₁).Refines (shiftedDyadicPartition τ₂ m₂) := by
  rw [RealPartition.refines_iff_range_subset]
  rintro y ⟨j, rfl⟩
  let d : ℕ := (m₂ - m₁).toNat
  have hpow : (2 : ℝ) ^ (-m₁) = ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (-m₂) := by
    have hexp : -m₁ = (d : ℤ) + (-m₂) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_natCast]; norm_cast
  refine ⟨j * (2 ^ d : ℤ) + k, ?_⟩
  simp only [shiftedDyadicPartition_endpoints]
  have hτ : τ₁ = τ₂ + (k : ℝ) * (2 : ℝ) ^ (-m₂) := by linarith
  rw [hτ, hpow]; push_cast; ring

/-- Refinement between shifted dyadic partitions sharing the same shift `τ`. -/
theorem shiftedDyadicPartition_refines (τ : ℝ) {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) :
    (shiftedDyadicPartition τ m₁).Refines (shiftedDyadicPartition τ m₂) :=
  shiftedDyadicPartition_refines_of_sub_eq (k := 0) hm (by simp)

/-- Endpoint shift identity when `τ₁ - τ₂ = k * 2 ^ (-m)`. -/
theorem shiftedDyadicPartition_endpoints_shift_eq {τ₁ τ₂ : ℝ} {m k : ℤ}
    (hshift : τ₁ - τ₂ = (k : ℝ) * (2 : ℝ) ^ (-m)) (j : ℤ) :
    (shiftedDyadicPartition τ₁ m).endpoints j =
      (shiftedDyadicPartition τ₂ m).endpoints (j + k) := by
  simp only [shiftedDyadicPartition_endpoints]
  have hτ : τ₁ = τ₂ + (k : ℝ) * (2 : ℝ) ^ (-m) := by linarith
  rw [hτ]; push_cast; ring

/-- Interval shift equality when `τ₁ - τ₂ = k * 2 ^ (-m)`. -/
theorem shiftedDyadicPartition_shift_eq {τ₁ τ₂ : ℝ} {m k : ℤ}
    (hshift : τ₁ - τ₂ = (k : ℝ) * (2 : ℝ) ^ (-m)) (j : ℤ) :
    (shiftedDyadicPartition τ₁ m).interval j =
      (shiftedDyadicPartition τ₂ m).interval (j + k) := by
  simp only [RealPartition.interval]
  rw [shiftedDyadicPartition_endpoints_shift_eq hshift (j - 1),
    shiftedDyadicPartition_endpoints_shift_eq hshift j, show j - 1 + k = j + k - 1 by ring]

/-- Equality of interval ranges for shifted dyadic partitions differing by `k * 2 ^ (-m)`. -/
theorem shiftedDyadicPartition_range_interval_eq_of_shift {τ₁ τ₂ : ℝ} {m k : ℤ}
    (hshift : τ₁ - τ₂ = (k : ℝ) * (2 : ℝ) ^ (-m)) :
    Set.range (shiftedDyadicPartition τ₁ m).interval =
      Set.range (shiftedDyadicPartition τ₂ m).interval := by
  ext I
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j + k, hj ▸ (shiftedDyadicPartition_shift_eq hshift j).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨j - k, ?_⟩⟩
  rw [← hj, shiftedDyadicPartition_shift_eq hshift (j - k), sub_add_cancel]

/-! ### 3. Nested-Partition Tree Systems -/

private theorem isLinearTreeSystem_of_refines_chain {α : Type*} [LinearOrder α]
    (F C : α → RealPartition) (f : α → ℤ → ℝ → ℝ)
    (hFC : ∀ n, (F n).Refines (C n))
    (hCF : ∀ k n, k < n → (C k).Refines (F n))
    (hsupp : ∀ n j x, x ∉ (F n).interval j → f n j x = 0)
    (hsign : ∀ n j, (C n).IsSignPreserving (f n j)) :
    IsLinearTreeSystem (fun p : α ×ₗ ℤ ↦ f (ofLex p).1 (ofLex p).2) := by
  let Upos : α ×ₗ ℤ → Set ℝ := fun p ↦
    ⋃ i ∈ {i : ℤ | (C (ofLex p).1).interval i ⊆ (F (ofLex p).1).interval (ofLex p).2 ∧
      ∀ x ∈ (C (ofLex p).1).interval i, 0 ≤ f (ofLex p).1 (ofLex p).2 x},
      (C (ofLex p).1).interval i
  let Uneg : α ×ₗ ℤ → Set ℝ := fun p ↦
    ⋃ i ∈ {i : ℤ | (C (ofLex p).1).interval i ⊆ (F (ofLex p).1).interval (ofLex p).2 ∧
      ¬ ∀ x ∈ (C (ofLex p).1).interval i, 0 ≤ f (ofLex p).1 (ofLex p).2 x},
      (C (ofLex p).1).interval i
  have hU_union : ∀ p : α ×ₗ ℤ,
      Upos p ∪ Uneg p = (F (ofLex p).1).interval (ofLex p).2 := by
    intro p; obtain ⟨⟨n, j⟩, rfl⟩ := toLex.surjective p
    ext x; simp only [Upos, Uneg, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
      ofLex_toLex]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩) <;> exact hi.1 hxi
    · let i := (C n).index x
      have hxi : x ∈ (C n).interval i := (C n).mem_interval_index x
      obtain ⟨j', hj'⟩ := (hFC n).exists_subset i
      have hjj' : j = j' := by
        by_contra hne; exact ((F n).pairwiseDisjoint_interval hne).le_bot ⟨hx, hj' hxi⟩
      subst hjj'
      by_cases hpos : ∀ y ∈ (C n).interval i, 0 ≤ f n j y
      · exact Or.inl ⟨i, ⟨hj', hpos⟩, hxi⟩
      · exact Or.inr ⟨i, ⟨hj', hpos⟩, hxi⟩
  refine ⟨Upos, Uneg, ?_, ?_, ?_, ?_⟩
  · intro p; rw [Set.disjoint_left]; intro x hxp hxn
    simp only [Upos, Uneg, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hxp hxn
    rcases hxp with ⟨i₁, hi₁, hxi₁⟩; rcases hxn with ⟨i₂, hi₂, hxi₂⟩
    have hi : i₁ = i₂ := by
      by_contra hne; exact ((C (ofLex p).1).pairwiseDisjoint_interval hne).le_bot ⟨hxi₁, hxi₂⟩
    subst hi; exact hi₂.2 hi₁.2
  · intro p q hpq; rw [hU_union p, hU_union q]
    rcases (Prod.Lex.lt_iff.mp hpq) with hkn | ⟨hkn, hab⟩
    · obtain ⟨i, hi⟩ := (hCF (ofLex p).1 (ofLex q).1 hkn).exists_subset (ofLex q).2
      rcases (hFC (ofLex p).1).subset_or_disjoint i (ofLex p).2 with hsub | hdisj
      · by_cases hpos : ∀ x ∈ (C (ofLex p).1).interval i, 0 ≤ f (ofLex p).1 (ofLex p).2 x
        · exact Or.inl (fun y hy ↦ Set.mem_iUnion₂.mpr ⟨i, ⟨hsub, hpos⟩, hi hy⟩)
        · exact Or.inr (Or.inl (fun y hy ↦ Set.mem_iUnion₂.mpr ⟨i, ⟨hsub, hpos⟩, hi hy⟩))
      · exact Or.inr (Or.inr (hdisj.mono_left hi))
    · rw [hkn]; exact Or.inr (Or.inr ((F (ofLex q).1).pairwiseDisjoint_interval (ne_of_gt hab)))
  · intro p x hx
    have hxF : x ∈ (F (ofLex p).1).interval (ofLex p).2 := by
      by_contra hnot; linarith [hsupp (ofLex p).1 (ofLex p).2 x hnot]
    rw [← hU_union p] at hxF
    refine hxF.resolve_right fun hn ↦ ?_
    simp only [Uneg, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hn
    rcases hn with ⟨i, hi, hxi⟩
    rcases hsign (ofLex p).1 (ofLex p).2 i with hpos | hneg
    · exact hi.2 hpos
    · linarith [hneg x hxi]
  · intro p x hx
    have hxF : x ∈ (F (ofLex p).1).interval (ofLex p).2 := by
      by_contra hnot; linarith [hsupp (ofLex p).1 (ofLex p).2 x hnot]
    rw [← hU_union p] at hxF
    refine hxF.resolve_left fun hp ↦ ?_
    simp only [Upos, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hp
    rcases hp with ⟨i, hi, hxi⟩; linarith [hi.2 x hxi]

/-- **Nested-Partition Tree System**: given bi-infinite sequences of real partitions `F, C` with
`F n` refining to `C n` and `C n` refining to `F (n + 1)`, if each `f n j` vanishes outside
`(F n).interval j` and is sign-preserving on `C n`, then `f` indexed by `Lex (ℤ × ℤ)` is a
linear tree system. -/
theorem isLinearTreeSystem_of_partitions (F C : ℤ → RealPartition) (f : ℤ → ℤ → ℝ → ℝ)
    (href : ∀ n : ℤ, (F n).Refines (C n) ∧ (C n).Refines (F (n + 1)))
    (hsupp : ∀ n j : ℤ, ∀ x ∉ (F n).interval j, f n j x = 0)
    (hsign : ∀ n j : ℤ, (C n).IsSignPreserving (f n j)) :
    IsLinearTreeSystem (fun p : ℤ ×ₗ ℤ ↦ f (ofLex p).1 (ofLex p).2) := by
  refine isLinearTreeSystem_of_refines_chain F C f (fun n ↦ (href n).1) ?_ hsupp hsign
  intro k n hkn
  let d : ℕ := (n - (k + 1)).toNat
  have hd : k + 1 + d = n := by omega
  have hchain : ∀ m : ℕ, (C k).Refines (F (k + 1 + m)) := fun m ↦ by
    induction m with
    | zero => simpa using (href k).2
    | succ m ih =>
      rw [show k + 1 + ((m + 1 : ℕ) : ℤ) = (k + 1 + m) + 1 by omega]
      exact ih.trans ((href (k + 1 + m)).1.trans (href (k + 1 + m)).2)
  simpa [hd] using hchain d

/-- Any finite subset `S : Finset (ℤ × ℤ)` of a nested-partition family ordered lexicographically
forms a finite tree system of size `S.card`. -/
theorem isFiniteTreeSystem_of_partitions_finset (F C : ℤ → RealPartition)
    (f : ℤ → ℤ → ℝ → ℝ)
    (href : ∀ n : ℤ, (F n).Refines (C n) ∧ (C n).Refines (F (n + 1)))
    (hsupp : ∀ n j : ℤ, ∀ x ∉ (F n).interval j, f n j x = 0)
    (hsign : ∀ n j : ℤ, (C n).IsSignPreserving (f n j)) (S : Finset (ℤ × ℤ)) :
    let Slex : Finset (ℤ ×ₗ ℤ) := S.image toLex
    have hcard : Slex.card = S.card := Finset.card_image_of_injective S toLex.injective
    IsFiniteTreeSystem S.card
      (fun k ↦ let p := ofLex (Slex.orderEmbOfFin hcard k); f p.1 p.2) := by
  intro Slex hcard
  exact (isLinearTreeSystem_of_partitions F C f href hsupp hsign).comp_strictMono
    (Slex.orderEmbOfFin hcard).strictMono

/-- The sequential lexicographic rank of `(n, j)` in a family of finite index sets
`G : ℕ → Finset ℤ`. -/
@[expose] noncomputable def partitionSeqOrderRank (G : ℕ → Finset ℤ) (n : ℕ) (j : ℤ) : ℕ :=
  (∑ k ∈ Finset.range n, (G k).card) + ((G n).filter (· < j)).card

theorem partitionSeqOrderRank_def (G : ℕ → Finset ℤ) (n : ℕ) (j : ℤ) :
    partitionSeqOrderRank G n j =
      (∑ k ∈ Finset.range n, (G k).card) + ((G n).filter (· < j)).card := rfl

private theorem partitionSeqOrderRank_strictMono (G : ℕ → Finset ℤ)
    {n₁ n₂ : ℕ} {j₁ j₂ : ℤ} (hj₁ : j₁ ∈ G n₁) (hj₂ : j₂ ∈ G n₂)
    (hlt : (toLex (n₁, j₁) : ℕ ×ₗ ℤ) < toLex (n₂, j₂)) :
    partitionSeqOrderRank G n₁ j₁ < partitionSeqOrderRank G n₂ j₂ := by
  dsimp [partitionSeqOrderRank]
  rcases Prod.Lex.lt_iff.mp hlt with hn | ⟨hn, hj⟩
  · dsimp only [ofLex_toLex] at hn
    have hfilt : ((G n₁).filter (· < j₁)).card < (G n₁).card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by simpa using hsub hj₁⟩
    have hle : ∑ k ∈ Finset.range (n₁ + 1), (G k).card ≤ ∑ k ∈ Finset.range n₂, (G k).card :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hn)
    rw [Finset.sum_range_succ] at hle; omega
  · dsimp only [ofLex_toLex] at hn hj; subst hn
    have hsub : (G n₁).filter (· < j₁) ⊂ (G n₁).filter (· < j₂) := by
      refine ⟨fun x hx ↦ ?_, fun hnot ↦ ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hj⟩
      · simpa using hnot (Finset.mem_filter.mpr ⟨hj₁, hj⟩)
    exact Nat.add_lt_add_left (Finset.card_lt_card hsub) _

private theorem partitionSeqOrderRank_surj_lt (G : ℕ → Finset ℤ) {m n : ℕ}
    (hm : m < ∑ k ∈ Finset.range n, (G k).card) :
    ∃ n₀ : ℕ, ∃ j ∈ G n₀, partitionSeqOrderRank G n₀ j = m := by
  classical
  have hex : ∃ t : ℕ, m < ∑ k ∈ Finset.range (t + 1), (G k).card := by
    cases n with
    | zero => simp at hm
    | succ n => exact ⟨n, hm⟩
  let n₀ : ℕ := Nat.find hex
  have hn₀_lt : m < ∑ k ∈ Finset.range (n₀ + 1), (G k).card := Nat.find_spec hex
  have hn₀_le : ∑ k ∈ Finset.range n₀, (G k).card ≤ m := by
    cases h : n₀ with
    | zero => simp
    | succ t =>
      have hmin := Nat.find_min hex (by omega : t < n₀); push Not at hmin; exact hmin
  rw [Finset.sum_range_succ] at hn₀_lt
  let r : ℕ := m - ∑ k ∈ Finset.range n₀, (G k).card
  have hr : r < (G n₀).card := by omega
  let emb := (G n₀).orderEmbOfFin rfl
  let j : ℤ := emb ⟨r, hr⟩
  have hfilt : (G n₀).filter (· < j) =
      Finset.image (fun t : Fin r ↦ emb ⟨t.1, lt_trans t.2 hr⟩) Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hx, hxj⟩ ↦ ?_, fun ⟨t, ht⟩ ↦
      ⟨ht ▸ (G n₀).orderEmbOfFin_mem rfl _, ht ▸ emb.lt_iff_lt.mpr t.2⟩⟩
    have hxrange : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hxrange with ⟨k, rfl⟩
    exact ⟨⟨k.1, emb.lt_iff_lt.mp hxj⟩, rfl⟩
  have hfilt_card : ((G n₀).filter (· < j)).card = r := by
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ hab ↦
      Fin.ext (Fin.mk.inj (emb.injective hab))), Finset.card_fin]
  refine ⟨n₀, j, (G n₀).orderEmbOfFin_mem rfl ⟨r, hr⟩, ?_⟩
  dsimp [partitionSeqOrderRank]; rw [hfilt_card]; omega

/-- The `ℕ`-indexed version of the nested-partition construction: if `F, C : ℕ → RealPartition`
refine successively and `G : ℕ → Finset ℤ` selects finite active index sets at each scale on
which `f n j` is supported in `(F n).interval j` and sign-preserving on `C n`, then ordering the
active pairs lexicographically (and padding with `0` if finite) produces a sequential tree system
`g : ℕ → ℝ → ℝ`. -/
theorem isSeqTreeSystem_of_partitions (F C : ℕ → RealPartition) (G : ℕ → Finset ℤ)
    (f : ℕ → ℤ → ℝ → ℝ)
    (href : ∀ n : ℕ, (F n).Refines (C n) ∧ (C n).Refines (F (n + 1)))
    (hsupp : ∀ n : ℕ, ∀ j ∈ G n, ∀ x ∉ (F n).interval j, f n j x = 0)
    (hsign : ∀ n : ℕ, ∀ j ∈ G n, (C n).IsSignPreserving (f n j)) :
    ∃ g : ℕ → ℝ → ℝ, IsSeqTreeSystem g ∧
      (∀ n : ℕ, ∀ j ∈ G n, g (partitionSeqOrderRank G n j) = f n j) ∧
      (∀ m : ℕ, (∃ n : ℕ, ∃ j ∈ G n, partitionSeqOrderRank G n j = m ∧ g m = f n j) ∨
        g m = 0) := by
  classical
  let f' : ℕ → ℤ → ℝ → ℝ := fun n j x ↦ if j ∈ G n then f n j x else 0
  have hCF : ∀ k n : ℕ, k < n → (C k).Refines (F n) := fun k n hkn ↦ by
    induction n, hkn using Nat.le_induction with
    | base => exact (href k).2
    | succ m _ ih => exact ih.trans ((href m).1.trans (href m).2)
  obtain ⟨Upos, Uneg, hU⟩ := isLinearTreeSystem_of_refines_chain F C f' (fun n ↦ (href n).1) hCF
    (fun n j x hx ↦ by dsimp [f']; split_ifs with hj <;> [exact hsupp n j hj x hx; rfl])
    (fun n j i ↦ by
      dsimp [f']; split_ifs with hj <;> [exact hsign n j hj i; exact Or.inl fun _ _ ↦ le_rfl])
  let P : ℕ → Prop := fun m ↦ ∃ n : ℕ, ∃ j ∈ G n, partitionSeqOrderRank G n j = m
  let pickN : ∀ m, P m → ℕ := fun _ hm ↦ hm.choose
  let pickJ : ∀ m (hm : P m), ℤ := fun _ hm ↦ hm.choose_spec.choose
  have hpick_mem : ∀ m (hm : P m), pickJ m hm ∈ G (pickN m hm) :=
    fun _ hm ↦ hm.choose_spec.choose_spec.1
  have hpick_eq : ∀ m (hm : P m), partitionSeqOrderRank G (pickN m hm) (pickJ m hm) = m :=
    fun _ hm ↦ hm.choose_spec.choose_spec.2
  let g : ℕ → ℝ → ℝ := fun m ↦ if hm : P m then f (pickN m hm) (pickJ m hm) else 0
  let Upos' : ℕ → Set ℝ := fun m ↦ if hm : P m then Upos (toLex (pickN m hm, pickJ m hm)) else ∅
  let Uneg' : ℕ → Set ℝ := fun m ↦ if hm : P m then Uneg (toLex (pickN m hm, pickJ m hm)) else ∅
  have hpick_unique : ∀ {n₁ n₂ : ℕ} {j₁ j₂ : ℤ}, j₁ ∈ G n₁ → j₂ ∈ G n₂ →
      partitionSeqOrderRank G n₁ j₁ = partitionSeqOrderRank G n₂ j₂ →
      n₁ = n₂ ∧ j₁ = j₂ := by
    intro n₁ n₂ j₁ j₂ hj₁ hj₂ hr
    rcases lt_trichotomy (toLex (n₁, j₁) : ℕ ×ₗ ℤ) (toLex (n₂, j₂)) with hlt | heq | hgt
    · exact False.elim (ne_of_lt (partitionSeqOrderRank_strictMono G hj₁ hj₂ hlt) hr)
    · exact Prod.ext_iff.mp (toLex.injective heq)
    · exact False.elim (ne_of_gt (partitionSeqOrderRank_strictMono G hj₂ hj₁ hgt) hr)
  have hP_down : ∀ {k m : ℕ}, k < m → P m → P k := by
    rintro k m hkm ⟨n, j, hj, rfl⟩
    have hfilt_le : ((G n).filter (· < j)).card ≤ (G n).card := Finset.card_filter_le _ _
    have hlt_sum : k < ∑ t ∈ Finset.range (n + 1), (G t).card := by
      rw [Finset.sum_range_succ]; dsimp [partitionSeqOrderRank] at hkm; omega
    exact partitionSeqOrderRank_surj_lt G hlt_sum
  have hseq : IsSeqTreeSystem g := by
    refine ⟨Upos', Uneg', ?_, ?_, ?_, ?_⟩
    · intro m; dsimp [Upos', Uneg']; split_ifs <;> [exact hU.disjoint _; exact disjoint_empty _]
    · intro k m hkm; dsimp [Upos', Uneg']
      split_ifs with hm hk
      · have hlt_lex : (toLex (pickN k hk, pickJ k hk) : ℕ ×ₗ ℤ) <
            toLex (pickN m hm, pickJ m hm) := by
          rcases lt_trichotomy (toLex (pickN k hk, pickJ k hk) : ℕ ×ₗ ℤ)
              (toLex (pickN m hm, pickJ m hm)) with hlt | heq | hgt
          · exact hlt
          · have hpair := Prod.ext_iff.mp (toLex.injective heq)
            dsimp only at hpair
            have hk_eq := hpick_eq k hk
            rw [hpair.1, hpair.2, hpick_eq m hm] at hk_eq; omega
          · have hrlt := partitionSeqOrderRank_strictMono G (hpick_mem m hm) (hpick_mem k hk) hgt
            rw [hpick_eq m hm, hpick_eq k hk] at hrlt; omega
        exact hU.branch hlt_lex
      · exact False.elim (hk (hP_down hkm hm))
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
    · intro m x hx; dsimp [g, Upos'] at hx ⊢
      split_ifs at hx ⊢ with hm
      · exact hU.mem_pos_of_pos (by simpa [f', hpick_mem m hm] using hx)
      · exact False.elim (lt_irrefl (0 : ℝ) hx)
    · intro m x hx; dsimp [g, Uneg'] at hx ⊢
      split_ifs at hx ⊢ with hm
      · exact hU.mem_neg_of_neg (by simpa [f', hpick_mem m hm] using hx)
      · exact False.elim (lt_irrefl (0 : ℝ) hx)
  refine ⟨g, hseq, fun n j hj ↦ ?_, fun m ↦ ?_⟩
  · have hm : P (partitionSeqOrderRank G n j) := ⟨n, j, hj, rfl⟩
    dsimp [g]; split_ifs
    obtain ⟨hn_eq, hj_eq⟩ := hpick_unique (hpick_mem _ hm) hj (hpick_eq _ hm)
    rw [hn_eq, hj_eq]
  · by_cases hm : P m
    · exact Or.inl ⟨pickN m hm, pickJ m hm, hpick_mem m hm, hpick_eq m hm,
        by dsimp [g]; split_ifs; rfl⟩
    · exact Or.inr (by dsimp [g]; split_ifs; rfl)

/-- When infinitely many levels `G n` are nonempty, `partitionSeqOrderRank` yields a bijection
`e : ℕ ≃ Σ n : ℕ, ↥(G n)` for which `fun m ↦ f (e m).1 (e m).2` is a sequential tree system.
-/
theorem isSeqTreeSystem_of_partitions_infinite (F C : ℕ → RealPartition) (G : ℕ → Finset ℤ)
    (f : ℕ → ℤ → ℝ → ℝ)
    (href : ∀ n : ℕ, (F n).Refines (C n) ∧ (C n).Refines (F (n + 1)))
    (hsupp : ∀ n : ℕ, ∀ j ∈ G n, ∀ x ∉ (F n).interval j, f n j x = 0)
    (hsign : ∀ n : ℕ, ∀ j ∈ G n, (C n).IsSignPreserving (f n j))
    (hinf : ∀ N : ℕ, ∃ n ≥ N, (G n).Nonempty) :
    ∃ e : ℕ ≃ Σ n : ℕ, ↥(G n), IsSeqTreeSystem (fun m ↦ f (e m).1 (e m).2) := by
  classical
  let φ : (Σ n : ℕ, ↥(G n)) → ℕ := fun p ↦ partitionSeqOrderRank G p.1 p.2.1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨n₁, j₁, hj₁⟩ ⟨n₂, j₂, hj₂⟩ h
    rcases lt_trichotomy (toLex (n₁, j₁) : ℕ ×ₗ ℤ) (toLex (n₂, j₂)) with hlt | heq | hgt
    · exact False.elim (ne_of_lt (partitionSeqOrderRank_strictMono G hj₁ hj₂ hlt) h)
    · rcases Prod.ext_iff.mp (toLex.injective heq) with ⟨rfl, rfl⟩; rfl
    · exact False.elim (ne_of_gt (partitionSeqOrderRank_strictMono G hj₂ hj₁ hgt) h)
  have hφ_surj : Function.Surjective φ := fun m ↦ by
    have hex : ∃ n : ℕ, m < ∑ k ∈ Finset.range n, (G k).card := by
      induction m with
      | zero =>
        obtain ⟨n, _, hn⟩ := hinf 0
        have hpos : 0 < (G n).card := Finset.card_pos.mpr hn
        have hle : (G n).card ≤ ∑ k ∈ Finset.range (n + 1), (G k).card :=
          Finset.single_le_sum (f := fun k ↦ (G k).card) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_self n))
        exact ⟨n + 1, by omega⟩
      | succ m ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨n', hn'ge, hn'ne⟩ := hinf n
        have hpos : 0 < (G n').card := Finset.card_pos.mpr hn'ne
        have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ (G k).card) (Finset.range_mono hn'ge)
        have hsplit := Finset.sum_range_succ (fun k ↦ (G k).card) n'
        exact ⟨n' + 1, by omega⟩
    obtain ⟨n, hn⟩ := hex
    obtain ⟨n₀, j, hj, hr⟩ := partitionSeqOrderRank_surj_lt G hn
    exact ⟨⟨n₀, ⟨j, hj⟩⟩, hr⟩
  let e : ℕ ≃ Σ n : ℕ, ↥(G n) := (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
  obtain ⟨g, hg, hgrank, _⟩ := isSeqTreeSystem_of_partitions F C G f href hsupp hsign
  have heq : (fun m ↦ f (e m).1 (e m).2) = g := by
    ext m x
    have hφe : φ (e m) = m := (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).apply_symm_apply m
    have h1 := hgrank (e m).1 (e m).2.1 (e m).2.2
    dsimp [φ] at hφe; rw [hφe] at h1; exact (congrFun h1 x).symm
  exact ⟨e, by rwa [heq]⟩

/-- Negative witness: there exists a doubly-infinite `ℤ × ℤ` family satisfying all hypotheses of
`isLinearTreeSystem_of_partitions` that admits no surjective enumeration (and hence no bijection
`ℕ ≃ ℤ × ℤ`) into a sequential tree system. -/
theorem exists_partitions_not_isSeqTreeSystem :
    ∃ (F C : ℤ → RealPartition) (f : ℤ → ℤ → ℝ → ℝ),
      (∀ n : ℤ, (F n).Refines (C n) ∧ (C n).Refines (F (n + 1))) ∧
      (∀ n j : ℤ, ∀ x ∉ (F n).interval j, f n j x = 0) ∧
      (∀ n j : ℤ, (C n).IsSignPreserving (f n j)) ∧
      (∀ e : ℕ → ℤ × ℤ, Function.Surjective e →
        ¬ IsSeqTreeSystem (fun m ↦ f (e m).1 (e m).2)) := by
  classical
  let F : ℤ → RealPartition := fun n ↦ shiftedDyadicPartition 0 (2 * n)
  let C : ℤ → RealPartition := fun n ↦ shiftedDyadicPartition 0 (2 * n + 1)
  let f : ℤ → ℤ → ℝ → ℝ := fun n j x ↦
    if j = 1 then
      if x ∈ (C n).interval 1 then 1 else if x ∈ (C n).interval 2 then -1 else 0
    else 0
  have hf_pos : ∀ n x, x ∈ (C n).interval 1 → f n 1 x = 1 :=
    fun n x hx ↦ by dsimp [f]; split_ifs; rfl
  have hf_neg : ∀ n x, x ∉ (C n).interval 1 → x ∈ (C n).interval 2 → f n 1 x = -1 :=
    fun n x hx1 hx2 ↦ by dsimp [f]; split_ifs; rfl
  have htwo : ∀ n : ℤ, (2 : ℝ) ^ (-(2 * n)) = 2 * (2 : ℝ) ^ (-(2 * n + 1)) := fun n ↦ by
    rw [show -(2 * n) = (1 : ℤ) + (-(2 * n + 1)) by omega, zpow_add₀ (by norm_num), zpow_one]
  have hC1_sub : ∀ n : ℤ, (C n).interval 1 ⊆ (F n).interval 1 := fun n x hx ↦ by
    rw [shiftedDyadicPartition_interval] at hx ⊢
    simp only [Set.mem_Ico, Int.cast_one, sub_self, zero_mul, zero_add, one_mul] at hx ⊢
    have hpow := zpow_pos (by norm_num : (0 : ℝ) < 2) (-(2 * n + 1))
    exact ⟨hx.1, lt_of_lt_of_le hx.2 (by rw [htwo n]; linarith)⟩
  have hC2_sub : ∀ n : ℤ, (C n).interval 2 ⊆ (F n).interval 1 := fun n x hx ↦ by
    rw [shiftedDyadicPartition_interval] at hx ⊢
    simp only [Set.mem_Ico, Int.cast_ofNat, Int.cast_one, sub_self, zero_mul, zero_add,
      one_mul] at hx ⊢
    have hpow := zpow_pos (by norm_num : (0 : ℝ) < 2) (-(2 * n + 1))
    exact ⟨le_trans (by linarith) hx.1, by rw [htwo n]; linarith [hx.2]⟩
  refine ⟨F, C, f,
    fun n ↦ ⟨shiftedDyadicPartition_refines 0 (by omega),
      shiftedDyadicPartition_refines 0 (by omega)⟩,
    fun n j x hx ↦ ?_, fun n j i ↦ ?_, ?_⟩
  · dsimp [f]; split_ifs with hj hc1 hc2
    · exact False.elim (hx (hj ▸ hC1_sub n hc1))
    · exact False.elim (hx (hj ▸ hC2_sub n hc2))
    · rfl
    · rfl
  · by_cases hj : j = 1
    · subst hj
      by_cases hi1 : i = 1
      · left; intro x hx; rw [hi1] at hx; rw [hf_pos n x hx]; norm_num
      · by_cases hi2 : i = 2
        · right; intro x hx; rw [hi2] at hx
          have hx1 : x ∉ (C n).interval 1 :=
            fun h ↦ ((C n).pairwiseDisjoint_interval (by decide : (2 : ℤ) ≠ 1)).le_bot ⟨hx, h⟩
          rw [hf_neg n x hx1 hx]; norm_num
        · left; intro x hx
          have hx1 : x ∉ (C n).interval 1 :=
            fun h ↦ ((C n).pairwiseDisjoint_interval hi1).le_bot ⟨hx, h⟩
          have hx2 : x ∉ (C n).interval 2 :=
            fun h ↦ ((C n).pairwiseDisjoint_interval hi2).le_bot ⟨hx, h⟩
          dsimp [f]; split_ifs; exact le_rfl
    · left; intro x _; dsimp [f]; split_ifs; exact le_rfl
  · intro e he ⟨Upos, Uneg, hU⟩
    obtain ⟨m₀, hm₀⟩ := he (0, 1)
    have h0_pos_m0 : (0 : ℝ) ∈ Upos m₀ := by
      apply hU.mem_pos_of_pos
      have h0 : (0 : ℝ) ∈ (C 0).interval 1 := by rw [shiftedDyadicPartition_interval]; norm_num
      rw [hm₀, hf_pos 0 0 h0]; norm_num
    have hhalf_neg_m0 : (1 / 2 : ℝ) ∈ Uneg m₀ := by
      apply hU.mem_neg_of_neg
      have h01 : (1 / 2 : ℝ) ∉ (C 0).interval 1 := by rw [shiftedDyadicPartition_interval]; norm_num
      have h02 : (1 / 2 : ℝ) ∈ (C 0).interval 2 := by rw [shiftedDyadicPartition_interval]; norm_num
      rw [hm₀, hf_neg 0 (1 / 2) h01 h02]; norm_num
    have hk_lt : ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, e m = (-(k : ℤ), 1) → m < m₀ := by
      intro k hk m hm
      have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℤ) - 1) := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * (k : ℤ) - 1)
      have hexp : -(2 * -(k : ℤ) + 1) = 2 * (k : ℤ) - 1 := by ring
      have h0_mem : (0 : ℝ) ∈ (C (-(k : ℤ))).interval 1 := by
        rw [shiftedDyadicPartition_interval]
        simp only [Set.mem_Ico, Int.cast_one, sub_self, zero_mul, one_mul, add_zero, hexp]
        exact ⟨le_rfl, by linarith⟩
      have hhalf_mem : (1 / 2 : ℝ) ∈ (C (-(k : ℤ))).interval 1 := by
        rw [shiftedDyadicPartition_interval]
        simp only [Set.mem_Ico, Int.cast_one, sub_self, zero_mul, one_mul, add_zero, hexp]
        exact ⟨by norm_num, by linarith⟩
      have h0_pos_m : (0 : ℝ) ∈ Upos m := by
        apply hU.mem_pos_of_pos
        rw [hm, hf_pos (-(k : ℤ)) 0 h0_mem]; norm_num
      have hhalf_pos_m : (1 / 2 : ℝ) ∈ Upos m := by
        apply hU.mem_pos_of_pos
        rw [hm, hf_pos (-(k : ℤ)) (1 / 2) hhalf_mem]; norm_num
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · rw [hm₀] at hm; have hfst : -(k : ℤ) = 0 := congrArg Prod.fst hm.symm; omega
      · rcases hU.branch hlt with hsubPos | hsubNeg | hdisj
        · exact (hU.disjoint m₀).le_bot ⟨hsubPos (Or.inl hhalf_pos_m), hhalf_neg_m0⟩
        · exact (hU.disjoint m₀).le_bot ⟨h0_pos_m0, hsubNeg (Or.inl h0_pos_m)⟩
        · exact hdisj.le_bot ⟨Or.inl h0_pos_m, Or.inl h0_pos_m0⟩
    let pick : ℕ → ℕ := fun k ↦ (he (-(k : ℤ), 1)).choose
    have hpick_spec : ∀ k : ℕ, e (pick k) = (-(k : ℤ), 1) :=
      fun k ↦ (he (-(k : ℤ), 1)).choose_spec
    have hpick_inj : Function.Injective pick := fun a b hab ↦ by
      have h := (hpick_spec a).symm.trans (hab ▸ hpick_spec b)
      have hfst : -(a : ℤ) = -(b : ℤ) := congrArg Prod.fst h
      omega
    have himg_sub : (Finset.Icc 1 (m₀ + 1)).image pick ⊆ Finset.range m₀ := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (hk_lt k (Finset.mem_Icc.mp hk).1 (pick k) (hpick_spec k))
    have hcard := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ hpick_inj, Nat.card_Icc, Finset.card_range] at hcard
    omega

/-! ### 4. Rearrangement Maximal Partial-Sum Inequality -/

private def hasTrue {α : Type*} (P : α → Bool) : List α → Bool
  | [] => false
  | a :: l => P a || hasTrue P l

private theorem hasTrue_iff {α : Type*} (P : α → Bool) :
    ∀ l : List α, hasTrue P l = true ↔ ∃ x ∈ l, P x = true
  | [] => by simp [hasTrue]
  | a :: l => by simp [hasTrue, hasTrue_iff P l]

private def insertAfterLast {α : Type*} (P : α → Bool) (x : α) : List α → List α
  | [] => [x]
  | a :: l =>
    if hasTrue P l then a :: insertAfterLast P x l
    else if P a then a :: x :: l
    else x :: a :: l

private theorem insertAfterLast_length {α : Type*} (P : α → Bool) (x : α) :
    ∀ l : List α, (insertAfterLast P x l).length = l.length + 1
  | [] => rfl
  | a :: l => by dsimp [insertAfterLast]; split_ifs <;> simp [insertAfterLast_length P x l]

private theorem mem_insertAfterLast {α : Type*} (P : α → Bool) (x : α) :
    ∀ (l : List α) (y : α), y ∈ insertAfterLast P x l ↔ y = x ∨ y ∈ l
  | [], y => by simp [insertAfterLast]
  | a :: l, y => by
    dsimp [insertAfterLast]; split_ifs <;> simp [mem_insertAfterLast P x l y, or_left_comm]

private theorem nodup_insertAfterLast {α : Type*} (P : α → Bool) {x : α} :
    ∀ {l : List α}, l.Nodup → x ∉ l → (insertAfterLast P x l).Nodup
  | [], _, _ => by simp [insertAfterLast]
  | a :: l, hl, hx => by
    dsimp [insertAfterLast]
    have ha_l : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hxa : x ≠ a := fun h ↦ hx (by simp [h])
    have hxl : x ∉ l := fun h ↦ hx (by simp [h])
    split_ifs
    · rw [List.nodup_cons]
      refine ⟨?_, nodup_insertAfterLast P hl' hxl⟩
      rw [mem_insertAfterLast]; rintro (rfl | ha) <;> [exact hxa rfl; exact ha_l ha]
    · rw [List.nodup_cons, List.nodup_cons]; exact ⟨by simp [hxa.symm, ha_l], hxl, hl'⟩
    · rw [List.nodup_cons, List.nodup_cons]; exact ⟨by simp [hxa, hxl], ha_l, hl'⟩

private theorem sublist_insertAfterLast {α : Type*} (P : α → Bool) (x : α) :
    ∀ l : List α, l.Sublist (insertAfterLast P x l)
  | [] => by simp [insertAfterLast]
  | a :: l => by
    dsimp [insertAfterLast]; split_ifs
    · exact (sublist_insertAfterLast P x l).cons_cons a
    · exact ((List.Sublist.refl l).cons x).cons_cons a
    · exact (List.Sublist.refl (a :: l)).cons x

private theorem sublist_pair_of_insertAfterLast_pos {α : Type*} (P : α → Bool) (x : α) :
    ∀ {l : List α} {a : α}, a ∈ l → P a = true → List.Sublist [a, x] (insertAfterLast P x l)
  | [], _, ha, _ => by simp at ha
  | b :: l, a, ha, hPa => by
    dsimp [insertAfterLast]; split_ifs with h1 h2
    · rcases List.mem_cons.mp ha with rfl | hal
      · exact (List.singleton_sublist.mpr
          ((mem_insertAfterLast P x l x).mpr (Or.inl rfl))).cons_cons a
      · exact (sublist_pair_of_insertAfterLast_pos P x hal hPa).cons b
    · have hnot : ∀ y ∈ l, P y = false := fun y hy ↦ by
        by_contra hPy
        have : P y = true := by cases h : P y <;> simp_all
        have : hasTrue P l = true := (hasTrue_iff P l).mpr ⟨y, hy, this⟩
        exact h1 this
      rcases List.mem_cons.mp ha with rfl | hal
      · exact ((List.nil_sublist l).cons_cons x).cons_cons a
      · have := hnot a hal; simp_all
    · have hnot : ∀ y ∈ l, P y = false := fun y hy ↦ by
        by_contra hPy
        have : P y = true := by cases h : P y <;> simp_all
        have : hasTrue P l = true := (hasTrue_iff P l).mpr ⟨y, hy, this⟩
        exact h1 this
      rcases List.mem_cons.mp ha with rfl | hal
      · exact False.elim (h2 hPa)
      · have := hnot a hal; simp_all

private theorem sublist_pair_of_insertAfterLast_neg {α : Type*} (P Q : α → Bool) (x : α)
    (hdisj : ∀ y, P y = true → Q y = false) :
    ∀ {l : List α} {b : α},
      (∀ u ∈ l, ∀ v ∈ l, P u = true → Q v = true → ¬ List.Sublist [v, u] l) →
      b ∈ l → Q b = true → List.Sublist [x, b] (insertAfterLast P x l)
  | [], _, _, hb, _ => by simp at hb
  | a :: l, b, hord, hb, hQb => by
    dsimp [insertAfterLast]; split_ifs with h1 h2
    · obtain ⟨u, hul, hPu⟩ := (hasTrue_iff P l).mp h1
      have hQa : Q a = false := by
        by_contra hQ
        have hQa' : Q a = true := by cases h : Q a <;> simp_all
        exact hord u (List.mem_cons_of_mem a hul) a List.mem_cons_self hPu hQa'
          ((List.singleton_sublist.mpr hul).cons_cons a)
      rcases List.mem_cons.mp hb with rfl | hbl
      · simp_all
      · have hord_l : ∀ u' ∈ l, ∀ v' ∈ l, P u' = true → Q v' = true →
            ¬ List.Sublist [v', u'] l := fun u' hu' v' hv' hPu' hQv' hsub ↦
          hord u' (List.mem_cons_of_mem a hu') v' (List.mem_cons_of_mem a hv')
            hPu' hQv' (hsub.cons a)
        exact (sublist_pair_of_insertAfterLast_neg P Q x hdisj hord_l hbl hQb).cons a
    · rcases List.mem_cons.mp hb with rfl | hbl
      · have := hdisj b h2; simp_all
      · exact ((List.singleton_sublist.mpr hbl).cons_cons x).cons a
    · exact (List.singleton_sublist.mpr hb).cons_cons x

private theorem not_sublist_pair_both {α : Type*} {a b : α} :
    ∀ {l : List α}, l.Nodup → List.Sublist [a, b] l → List.Sublist [b, a] l → False
  | [], _, h1, _ => by cases h1
  | c :: l, hl, h1, h2 => by
    have hc : c ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact not_sublist_pair_both hl' h1' h2'
      | cons_cons _ _ => exact hc (h1'.subset (by simp))
    | cons_cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact hc (h2'.subset (by simp))
      | cons_cons _ _ => exact hc (List.singleton_sublist.mp h1')

private theorem sublist_pair_of_lt {α : Type*} :
    ∀ (l : List α) (i j : Fin l.length), i < j → List.Sublist [l[i], l[j]] l
  | [], i, _, _ => Fin.elim0 i
  | a :: l, ⟨0, _⟩, ⟨j + 1, hj⟩, _ =>
    (List.singleton_sublist.mpr
      (List.getElem_mem (l := l) (n := j) (Nat.lt_of_succ_lt_succ hj))).cons_cons a
  | a :: l, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij =>
    (sublist_pair_of_lt l ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      (Fin.mk_lt_mk.mpr (Nat.lt_of_succ_lt_succ (Fin.mk_lt_mk.mp hij)))).cons a

private theorem lt_of_sublist_pair {α : Type*} {l : List α} (hl : l.Nodup)
    {i j : Fin l.length} (hsub : List.Sublist [l[i], l[j]] l) : i < j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact False.elim (not_sublist_pair_both hl hsub hsub)
  · exact False.elim (not_sublist_pair_both hl hsub (sublist_pair_of_lt l j i hji))

private theorem exists_tree_ordering_list {N : ℕ} {f : Fin N → ℝ → ℝ}
    {Upos Uneg : Fin N → Set ℝ} (hU : IsTreeSystemWith f Upos Uneg) :
    ∀ m ≤ N, ∃ l : List (Fin N),
      l.length = m ∧ l.Nodup ∧ (∀ a : Fin N, a ∈ l ↔ a.1 < m) ∧
      (∀ k n : Fin N, k.1 < n.1 → n.1 < m →
        (((Upos n ∪ Uneg n).Nonempty ∧ Upos n ∪ Uneg n ⊆ Uneg k) → List.Sublist [k, n] l) ∧
        (((Upos n ∪ Uneg n).Nonempty ∧ Upos n ∪ Uneg n ⊆ Upos k) → List.Sublist [n, k] l)) := by
  classical
  intro m
  induction m with
  | zero => intro _; exact ⟨[], rfl, List.nodup_nil, fun a ↦ by simp, fun _ _ _ hn ↦ by omega⟩
  | succ m ih =>
    intro hmN
    obtain ⟨l, hlen, hnodup, hmem, hord⟩ := ih (Nat.le_of_succ_le hmN)
    let x : Fin N := ⟨m, hmN⟩
    let P : Fin N → Bool := fun k ↦ decide ((Upos x ∪ Uneg x).Nonempty ∧ Upos x ∪ Uneg x ⊆ Uneg k)
    let Q : Fin N → Bool := fun k ↦ decide ((Upos x ∪ Uneg x).Nonempty ∧ Upos x ∪ Uneg x ⊆ Upos k)
    have hdisj_PQ : ∀ y : Fin N, P y = true → Q y = false := fun y hPy ↦ by
      rw [Bool.eq_false_iff]; intro hQy
      simp only [P, Q, decide_eq_true_eq] at hPy hQy
      obtain ⟨z, hz⟩ := hPy.1; exact (hU.disjoint y).le_bot ⟨hQy.2 hz, hPy.2 hz⟩
    have hord_PQ : ∀ u ∈ l, ∀ v ∈ l, P u = true → Q v = true → ¬ List.Sublist [v, u] l := by
      intro u hu v hv hPu hQv hsub
      simp only [P, Q, decide_eq_true_eq] at hPu hQv
      obtain ⟨z, hz⟩ := hPu.1
      have hzu : z ∈ Uneg u := hPu.2 hz
      have hzv : z ∈ Upos v := hQv.2 hz
      have huv_ne : u ≠ v := fun heq ↦ (hU.disjoint u).le_bot ⟨heq ▸ hzv, hzu⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv_ne) with huv | hvu
      · rcases hU.branch (show u < v from huv) with hvp | hvn | hdisj
        · exact (hU.disjoint u).le_bot ⟨hvp (Or.inl hzv), hzu⟩
        · exact not_sublist_pair_both hnodup
            ((hord u v huv ((hmem v).mp hv)).1 ⟨⟨z, Or.inl hzv⟩, hvn⟩) hsub
        · exact hdisj.le_bot ⟨Or.inl hzv, Or.inr hzu⟩
      · rcases hU.branch (show v < u from hvu) with hup | hun | hdisj
        · exact not_sublist_pair_both hnodup
            ((hord v u hvu ((hmem u).mp hu)).2 ⟨⟨z, Or.inr hzu⟩, hup⟩) hsub
        · exact (hU.disjoint v).le_bot ⟨hzv, hun (Or.inr hzu)⟩
        · exact hdisj.le_bot ⟨Or.inr hzu, Or.inl hzv⟩
    refine ⟨insertAfterLast P x l, by rw [insertAfterLast_length, hlen],
      nodup_insertAfterLast P hnodup (by rw [hmem]; exact Nat.lt_irrefl m),
      fun a ↦ by
        rw [mem_insertAfterLast, hmem]
        exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ Nat.lt_succ_self m) Nat.lt_succ_of_lt,
          fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun h ↦ Or.inl (Fin.ext h))⟩,
      fun k n hkn hn ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn' | hn'
    · exact ⟨fun h ↦ ((hord k n hkn hn').1 h).trans (sublist_insertAfterLast P x l),
        fun h ↦ ((hord k n hkn hn').2 h).trans (sublist_insertAfterLast P x l)⟩
    · have hnx : n = x := Fin.ext hn'
      subst hnx
      refine ⟨fun h ↦ sublist_pair_of_insertAfterLast_pos P x ((hmem k).mpr hkn)
          (by simp only [P, decide_eq_true_eq]; exact h),
        fun h ↦ sublist_pair_of_insertAfterLast_neg P Q x hdisj_PQ hord_PQ ((hmem k).mpr hkn)
          (by simp only [Q, decide_eq_true_eq]; exact h)⟩

private theorem abs_sum_ge_half_of_split {N : ℕ} (a : Fin N → ℝ) (A B : Finset (Fin N))
    (hAB : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hA : (∀ j ∈ A, 0 ≤ a j) ∨ (∀ j ∈ A, a j ≤ 0))
    (hB : (∀ j ∈ B, 0 ≤ a j) ∨ (∀ j ∈ B, a j ≤ 0)) :
    (1 / 2 : ℝ) * ∑ j, |a j| ≤ |∑ j ∈ A, a j| ∨
      (1 / 2 : ℝ) * ∑ j, |a j| ≤ |∑ j ∈ B, a j| := by
  have hsum_split : ∑ j : Fin N, |a j| = ∑ j ∈ A, |a j| + ∑ j ∈ B, |a j| := by
    rw [← Finset.sum_union hAB, huniv]
  have habs_eq : ∀ S : Finset (Fin N),
      ((∀ j ∈ S, 0 ≤ a j) ∨ (∀ j ∈ S, a j ≤ 0)) → |∑ j ∈ S, a j| = ∑ j ∈ S, |a j| := by
    intro S hS
    rcases hS with hp | hn
    · rw [abs_of_nonneg (Finset.sum_nonneg hp)]
      exact Finset.sum_congr rfl fun j hj ↦ (abs_of_nonneg (hp j hj)).symm
    · rw [abs_of_nonpos (Finset.sum_nonpos hn), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ (abs_of_nonpos (hn j hj)).symm
  rw [hsum_split, ← habs_eq A hA, ← habs_eq B hB]
  rcases le_total |∑ j ∈ B, a j| |∑ j ∈ A, a j| with h | h <;> [left; right] <;> linarith

/-- **Rearrangement Maximal Partial-Sum Inequality** (positive-length existential form): for any
finite tree system `f : Fin N → ℝ → ℝ` with `0 < N`, there exists a permutation
`σ : Equiv.Perm (Fin N)` such that for every `x : ℝ`, some nonempty contiguous block
`Finset.Icc p q` (`p ≤ q`) achieves `|∑ k ∈ Finset.Icc p q, f (σ k) x| ≥ (1 / 2) * ∑ k, |f k x|`.
-/
theorem exists_perm_max_interval_sum_ge_half_sum_abs_of_pos {N : ℕ} (hN : 0 < N)
    {f : Fin N → ℝ → ℝ} (hf : IsFiniteTreeSystem N f) :
    ∃ σ : Equiv.Perm (Fin N), ∀ x : ℝ, ∃ p q : Fin N, p ≤ q ∧
      (1 / 2 : ℝ) * ∑ k : Fin N, |f k x| ≤ |∑ k ∈ Finset.Icc p q, f (σ k) x| := by
  classical
  rcases hf with ⟨Upos, Uneg, hU⟩
  obtain ⟨l, hlen, hnodup, _, hord⟩ := exists_tree_ordering_list hU N le_rfl
  let toFun : Fin N → Fin N := fun i ↦ l[i.1]'(by omega)
  have hinj : Function.Injective toFun := fun _ _ hab ↦ Fin.ext (hnodup.getElem_inj_iff.1 hab)
  let σ : Equiv.Perm (Fin N) :=
    Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hσ_eq : ∀ i : Fin N, σ i = l[i.1]'(by omega) := fun _ ↦ rfl
  refine ⟨σ, fun x ↦ ?_⟩
  by_cases hzero : ∀ k : Fin N, f k x = 0
  · exact ⟨⟨0, hN⟩, ⟨0, hN⟩, le_rfl, by simp [hzero]⟩
  · push Not at hzero
    let A : Finset (Fin N) := Finset.univ.filter (fun k ↦ f k x ≠ 0)
    have hAne : A.Nonempty := by
      rcases hzero with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k_r : Fin N := A.max' hAne
    have hk_r_ne : f k_r x ≠ 0 := (Finset.mem_filter.mp (A.max'_mem hAne)).2
    have hk_le : ∀ k : Fin N, f k x ≠ 0 → k ≤ k_r :=
      fun k hk ↦ A.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    let m_r : Fin N := σ.symm k_r
    have hm_r_spec : σ m_r = k_r := σ.apply_symm_apply k_r
    have hx_kr : x ∈ Upos k_r ∪ Uneg k_r := (lt_or_gt_of_ne hk_r_ne).elim
      (fun h ↦ Or.inr (hU.mem_neg_of_neg h)) (fun h ↦ Or.inl (hU.mem_pos_of_pos h))
    have hleft_neg : ∀ j : Fin N, j < m_r → f (σ j) x ≤ 0 := fun j hj ↦ by
      by_contra hpos; push Not at hpos
      have hlt_kr : σ j < k_r := lt_of_le_of_ne (hk_le (σ j) (ne_of_gt hpos))
        (fun heq ↦ ne_of_lt hj (σ.injective (heq.trans hm_r_spec.symm)))
      have hsub : Upos k_r ∪ Uneg k_r ⊆ Upos (σ j) := by
        rcases hU.branch hlt_kr with h1 | h2 | h3
        · exact h1
        · exact False.elim ((hU.disjoint (σ j)).le_bot ⟨hU.mem_pos_of_pos hpos, h2 hx_kr⟩)
        · exact False.elim (h3.le_bot ⟨hx_kr, Or.inl (hU.mem_pos_of_pos hpos)⟩)
      have hlist := (hord (σ j) k_r hlt_kr k_r.2).2 ⟨⟨x, hx_kr⟩, hsub⟩
      rw [← hm_r_spec, hσ_eq m_r, hσ_eq j] at hlist
      have hm_lt_j : (⟨m_r.1, by omega⟩ : Fin l.length) < ⟨j.1, by omega⟩ :=
        lt_of_sublist_pair hnodup hlist
      exact not_lt_of_gt hj hm_lt_j
    have hright_pos : ∀ j : Fin N, m_r < j → 0 ≤ f (σ j) x := fun j hj ↦ by
      by_contra hneg; push Not at hneg
      have hlt_kr : σ j < k_r := lt_of_le_of_ne (hk_le (σ j) (ne_of_lt hneg))
        (fun heq ↦ ne_of_gt hj (σ.injective (heq.trans hm_r_spec.symm)))
      have hsub : Upos k_r ∪ Uneg k_r ⊆ Uneg (σ j) := by
        rcases hU.branch hlt_kr with h1 | h2 | h3
        · exact False.elim ((hU.disjoint (σ j)).le_bot ⟨h1 hx_kr, hU.mem_neg_of_neg hneg⟩)
        · exact h2
        · exact False.elim (h3.le_bot ⟨hx_kr, Or.inr (hU.mem_neg_of_neg hneg)⟩)
      have hlist := (hord (σ j) k_r hlt_kr k_r.2).1 ⟨⟨x, hx_kr⟩, hsub⟩
      rw [← hm_r_spec, hσ_eq j, hσ_eq m_r] at hlist
      have hj_lt_m : (⟨j.1, by omega⟩ : Fin l.length) < ⟨m_r.1, by omega⟩ :=
        lt_of_sublist_pair hnodup hlist
      exact not_lt_of_gt hj hj_lt_m
    have hsum_abs : ∑ k : Fin N, |f k x| = ∑ j : Fin N, |f (σ j) x| :=
      (Equiv.sum_comp σ (fun k ↦ |f k x|)).symm
    let first : Fin N := ⟨0, hN⟩
    let last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hle_last : ∀ j : Fin N, j ≤ last := fun j ↦ Nat.le_sub_one_of_lt j.2
    rw [hsum_abs]
    rcases lt_or_gt_of_ne hk_r_ne with hkr_neg | hkr_pos
    · let I := Finset.Icc first m_r
      let J := Finset.univ \ I
      have hI : ∀ j ∈ I, f (σ j) x ≤ 0 := fun j hj ↦
        (eq_or_lt_of_le (Finset.mem_Icc.mp hj).2).elim
          (fun h ↦ h ▸ hm_r_spec ▸ hkr_neg.le) (hleft_neg j)
      have hJ : ∀ j ∈ J, 0 ≤ f (σ j) x := fun j hj ↦ hright_pos j (lt_of_not_ge fun h ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_Icc.mpr ⟨Nat.zero_le _, h⟩))
      rcases abs_sum_ge_half_of_split (fun j ↦ f (σ j) x) I J disjoint_sdiff_self_right
          (Finset.union_sdiff_of_subset (Finset.subset_univ _)) (Or.inr hI) (Or.inl hJ) with
          hle | hle
      · exact ⟨first, m_r, Nat.zero_le _, hle⟩
      · by_cases hJne : J.Nonempty
        · rcases hJne with ⟨j₀, hj₀⟩
          have hm_lt_j0 : m_r.1 < j₀.1 := lt_of_not_ge fun h ↦
            (Finset.mem_sdiff.mp hj₀).2 (Finset.mem_Icc.mpr ⟨Nat.zero_le _, h⟩)
          let mr1 : Fin N := ⟨m_r.1 + 1, Nat.lt_of_le_of_lt hm_lt_j0 j₀.2⟩
          have hJ_eq : J = Finset.Icc mr1 last := by
            ext j; simp only [J, I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_Icc, true_and,
              not_and, Fin.le_def, first, last, mr1]; omega
          exact ⟨mr1, last, hle_last mr1, hJ_eq ▸ hle⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hJne
          have hsum0 : ∑ j : Fin N, |f (σ j) x| = 0 := by
            have := Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ abs_nonneg (f (σ j) x))
            simp only [hJne, Finset.sum_empty, abs_zero] at hle; linarith
          exact ⟨first, m_r, Nat.zero_le _, by rw [hsum0, mul_zero]; exact abs_nonneg _⟩
    · let I := Finset.Icc m_r last
      let J := Finset.univ \ I
      have hI : ∀ j ∈ I, 0 ≤ f (σ j) x := fun j hj ↦
        (eq_or_lt_of_le (Finset.mem_Icc.mp hj).1).elim
          (fun h ↦ h ▸ hm_r_spec ▸ hkr_pos.le) (hright_pos j)
      have hJ : ∀ j ∈ J, f (σ j) x ≤ 0 := fun j hj ↦ hleft_neg j (lt_of_not_ge fun h ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_Icc.mpr ⟨h, hle_last j⟩))
      rcases abs_sum_ge_half_of_split (fun j ↦ f (σ j) x) I J disjoint_sdiff_self_right
          (Finset.union_sdiff_of_subset (Finset.subset_univ _)) (Or.inl hI) (Or.inr hJ) with
          hle | hle
      · exact ⟨m_r, last, hle_last m_r, hle⟩
      · by_cases hJne : J.Nonempty
        · rcases hJne with ⟨j₀, hj₀⟩
          have hj0_lt_mr : j₀ < m_r := lt_of_not_ge fun h ↦
            (Finset.mem_sdiff.mp hj₀).2 (Finset.mem_Icc.mpr ⟨h, hle_last j₀⟩)
          have hm_pos : 0 < m_r.1 := lt_of_le_of_lt (Nat.zero_le _) hj0_lt_mr
          let mr1 : Fin N := ⟨m_r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) m_r.2⟩
          have hJ_eq : J = Finset.Icc first mr1 := by
            ext j; simp only [J, I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_Icc, true_and,
              not_and, Fin.le_def, first, last, mr1]; omega
          exact ⟨first, mr1, Nat.zero_le _, hJ_eq ▸ hle⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hJne
          have hsum0 : ∑ j : Fin N, |f (σ j) x| = 0 := by
            have := Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ abs_nonneg (f (σ j) x))
            simp only [hJne, Finset.sum_empty, abs_zero] at hle; linarith
          exact ⟨m_r, last, hle_last m_r, by rw [hsum0, mul_zero]; exact abs_nonneg _⟩

/-- **Rearrangement Maximal Partial-Sum Inequality** (`iSup` form for all `N : ℕ`): for any
finite tree system `f : Fin N → ℝ → ℝ`, there exists `σ : Equiv.Perm (Fin N)` such that for every
`x : ℝ`, `(1 / 2) * ∑ k, |f k x| ≤ ⨆ p, ⨆ q, if p ≤ q then |∑ k ∈ Icc p q, f (σ k) x| else 0`.
-/
theorem exists_perm_max_interval_sum_ge_half_sum_abs {N : ℕ} {f : Fin N → ℝ → ℝ}
    (hf : IsFiniteTreeSystem N f) :
    ∃ σ : Equiv.Perm (Fin N), ∀ x : ℝ,
      (1 / 2 : ℝ) * ∑ k : Fin N, |f k x| ≤
        ⨆ p : Fin N, ⨆ q : Fin N,
          if p ≤ q then |∑ k ∈ Finset.Icc p q, f (σ k) x| else 0 := by
  by_cases hN : N = 0
  · subst hN; exact ⟨Equiv.refl _, fun _ ↦ by simp⟩
  · obtain ⟨σ, hσ⟩ := exists_perm_max_interval_sum_ge_half_sum_abs_of_pos (Nat.pos_of_ne_zero hN) hf
    refine ⟨σ, fun x ↦ ?_⟩
    obtain ⟨p, q, hpq, hle⟩ := hσ x
    let G : Fin N → Fin N → ℝ := fun p' q' ↦
      if p' ≤ q' then |∑ k ∈ Finset.Icc p' q', f (σ k) x| else 0
    have hq : |∑ k ∈ Finset.Icc p q, f (σ k) x| ≤ ⨆ q' : Fin N, G p q' := by
      have hite : G p q = |∑ k ∈ Finset.Icc p q, f (σ k) x| := by dsimp [G]; split_ifs; rfl
      rw [← hite]; exact le_ciSup (Finite.bddAbove_range (G p)) q
    have hp : (⨆ q' : Fin N, G p q') ≤ ⨆ p' : Fin N, ⨆ q' : Fin N, G p' q' :=
      le_ciSup (Finite.bddAbove_range (fun p' ↦ ⨆ q' : Fin N, G p' q')) p
    exact hle.trans (hq.trans hp)

/-- **Rearrangement Maximal Partial-Sum Inequality** (`Finset.sup'` form for `0 < N`). -/
theorem exists_perm_sup_interval_sum_ge_half_sum_abs {N : ℕ} (hN : 0 < N)
    {f : Fin N → ℝ → ℝ} (hf : IsFiniteTreeSystem N f) :
    ∃ σ : Equiv.Perm (Fin N), ∀ x : ℝ,
      let pairs : Finset (Fin N × Fin N) :=
        Finset.univ.filter (fun pq : Fin N × Fin N ↦ pq.1 ≤ pq.2)
      have hpne : pairs.Nonempty :=
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      (1 / 2 : ℝ) * ∑ k : Fin N, |f k x| ≤
        pairs.sup' hpne (fun pq ↦ |∑ k ∈ Finset.Icc pq.1 pq.2, f (σ k) x|) := by
  obtain ⟨σ, hσ⟩ := exists_perm_max_interval_sum_ge_half_sum_abs_of_pos hN hf
  refine ⟨σ, fun x ↦ ?_⟩
  dsimp only
  obtain ⟨p, q, hpq, hle⟩ := hσ x
  have hmem : (p, q) ∈ Finset.univ.filter (fun pq : Fin N × Fin N ↦ pq.1 ≤ pq.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hpq⟩
  exact hle.trans (Finset.le_sup' (fun pq : Fin N × Fin N ↦
    |∑ k ∈ Finset.Icc pq.1 pq.2, f (σ k) x|) hmem)

/-- Constant `N = 3` witness `![-10, 3, 3]` demonstrating that nonempty singletons `p = q` are
necessary in the rearrangement maximal partial-sum inequality. -/
@[expose] def strictIntervalCounterexample : Fin 3 → ℝ → ℝ :=
  fun k _ ↦ ![(-10 : ℝ), 3, 3] k

@[simp]
theorem strictIntervalCounterexample_apply (k : Fin 3) (x : ℝ) :
    strictIntervalCounterexample k x = ![(-10 : ℝ), 3, 3] k := rfl

/-- `strictIntervalCounterexample` is a finite tree system on `Fin 3`. -/
theorem isFiniteTreeSystem_strictIntervalCounterexample :
    IsFiniteTreeSystem 3 strictIntervalCounterexample := by
  let Upos : Fin 3 → Set ℝ := fun k ↦ if k = 0 then ∅ else Set.univ
  let Uneg : Fin 3 → Set ℝ := fun k ↦ if k = 0 then Set.univ else ∅
  refine isFiniteTreeSystem_of_eq_zero_outside Upos Uneg ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [Upos, Uneg]
  · intro k n hkn; fin_cases k <;> fin_cases n <;> simp_all [Upos, Uneg]
  · intro i x hx; fin_cases i <;> simp [Upos, strictIntervalCounterexample] at hx ⊢
  · intro i x hx; fin_cases i <;> simp [Uneg, strictIntervalCounterexample] at hx ⊢
  · intro i x hx; fin_cases i <;> simp [Upos, Uneg] at hx

/-- For `strictIntervalCounterexample`, every strict interval `p < q` under every permutation
`σ : Equiv.Perm (Fin 3)` has partial-sum absolute value strictly less than
`(1 / 2) * ∑ k, |f k 0| = 8`. -/
theorem not_exists_perm_strict_interval_sum_ge_half_sum_abs :
    ∀ σ : Equiv.Perm (Fin 3), ∀ p q : Fin 3, p < q →
      |∑ k ∈ Finset.Icc p q, strictIntervalCounterexample (σ k) 0| <
        (1 / 2 : ℝ) * ∑ k : Fin 3, |strictIntervalCounterexample k 0| := by
  have hrhs : (1 / 2 : ℝ) * ∑ k : Fin 3, |strictIntervalCounterexample k 0| = 8 := by
    simp [Fin.sum_univ_three, strictIntervalCounterexample]; norm_num
  rw [hrhs]
  intro σ p q hpq
  obtain ⟨s0, hs0⟩ : ∃ s0 : Fin 3, σ 0 = s0 := ⟨σ 0, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : Fin 3, σ 1 = s1 := ⟨σ 1, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : Fin 3, σ 2 = s2 := ⟨σ 2, rfl⟩
  have h01 : s0 ≠ s1 := fun h ↦ absurd (σ.injective (hs0.trans (h.trans hs1.symm))) (by decide)
  have h12 : s1 ≠ s2 := fun h ↦ absurd (σ.injective (hs1.trans (h.trans hs2.symm))) (by decide)
  fin_cases p <;> fin_cases q
  · exfalso; revert hpq; decide
  · change |∑ k ∈ Finset.Icc (0 : Fin 3) 1, strictIntervalCounterexample (σ k) 0| < 8
    rw [show (Finset.Icc (0 : Fin 3) 1) = {0, 1} by decide, Finset.sum_pair (by decide), hs0, hs1]
    fin_cases s0 <;> fin_cases s1 <;>
      first | exact absurd rfl h01 | (simp [strictIntervalCounterexample]; norm_num)
  · change |∑ k ∈ Finset.Icc (0 : Fin 3) 2, strictIntervalCounterexample (σ k) 0| < 8
    rw [show (Finset.Icc (0 : Fin 3) 2) = Finset.univ by decide,
      Equiv.sum_comp σ (fun k ↦ strictIntervalCounterexample k 0)]
    simp [Fin.sum_univ_three, strictIntervalCounterexample]; norm_num
  · exfalso; revert hpq; decide
  · exfalso; revert hpq; decide
  · change |∑ k ∈ Finset.Icc (1 : Fin 3) 2, strictIntervalCounterexample (σ k) 0| < 8
    rw [show (Finset.Icc (1 : Fin 3) 2) = {1, 2} by decide, Finset.sum_pair (by decide), hs1, hs2]
    fin_cases s1 <;> fin_cases s2 <;>
      first | exact absurd rfl h12 | (simp [strictIntervalCounterexample]; norm_num)
  · exfalso; revert hpq; decide
  · exfalso; revert hpq; decide
  · exfalso; revert hpq; decide

end PaperLib.MeasureTheory
