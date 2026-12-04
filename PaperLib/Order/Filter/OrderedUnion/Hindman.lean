module

public import PaperLib.Order.Filter.OrderedUnion.Basic
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Topology.Algebra.Semigroup

/-!
# Hindman's Finite-Unions Theorem via Ultrafilter Idempotents on `FIN`

This module constructs the Stone–Čech semigroup structure on `Ultrafilter PaperLib.Order.FinNat`
under `PaperLib.Order.FinNat.union` (`PaperLib.Order.unionMul`) and proves the finite-unions form
of Hindman's theorem (Hindman, 1974 `[MR0349574]`) both globally and relative to an arbitrary
infinite block sequence `B : PaperLib.Order.FinBlockSeq`:

1. **Stone–Čech union semigroup (`PaperLib.Order.unionMul`)**:
   - `PaperLib.Order.unionMul p q = p.bind fun a ↦ q.map fun b ↦ a.union b` satisfies
     `A ∈ unionMul p q ↔ {a | {b | a.union b ∈ A} ∈ q} ∈ p` (`PaperLib.Order.mem_unionMul_iff`),
     associativity (`PaperLib.Order.unionMul_assoc`), bundled semigroup structure
     (`PaperLib.Order.unionMulSemigroup`), and right-translation continuity
     (`PaperLib.Order.continuous_unionMul_const`) in the Stone–Čech topology on
     `Ultrafilter PaperLib.Order.FinNat`.
2. **Tail-cofinal subsemigroups and Ellis–Numakura idempotents**:
   - `PaperLib.Order.tailCofinalUltrafilters` (`{p | ∀ n : ℕ, {a : FinNat | n < a.min} ∈ p}`) and
     `PaperLib.Order.spanTailUltrafilters B`
     (`{p | B.span ∈ p ∧ ∀ n : ℕ, {a : FinNat | n < a.min} ∈ p}`).
   - Both are nonempty, closed (hence compact), and closed under `PaperLib.Order.unionMul`, so by
     `exists_idempotent_in_compact_subsemigroup` each admits a `unionMul`-idempotent ultrafilter
     (`PaperLib.Order.exists_idempotent_mem_spanTailUltrafilters`,
     `PaperLib.Order.exists_idempotent_mem_tailCofinalUltrafilters`).
3. **Hindman's Finite-Unions Theorem**:
   - Relative dichotomy (`PaperLib.Order.FinBlockSeq.exists_le_monochromatic`): for every
     `B : FinBlockSeq` and `C : Set FinNat`, there exists `A ≤ B` with `A.span ⊆ C` or
     `Disjoint A.span C`.
   - Global dichotomy (`PaperLib.Order.exists_finBlockSeq_monochromatic`): obtained from
     `FinBlockSeq.singletons`.
   - Finite-coloring forms (`PaperLib.Order.FinBlockSeq.exists_le_monochromatic_finite_coloring`,
     `PaperLib.Order.exists_finBlockSeq_monochromatic_finite_coloring`): for any coloring
     `c : FinNat → κ` into a finite type `κ` (`[Finite κ]`), there exist `A ≤ B` and `i : κ`
     such that `∀ s ∈ A.span, c s = i`.
4. **Concrete separation witnesses**:
   - Non-commutativity of `PaperLib.Order.unionMul` on `tailCofinalUltrafilters` via `evens` and
     `odds`, failure of `tailCofinalUltrafilters` for `pure (FinNat.singleton 0)`, and concrete
     separation of `singletons` from `evens`, `odds`, and `pairSum` on parity colorings of
     `a.min` and `a.1.card`.

## Main declarations

- `PaperLib.Order.unionMul`, `PaperLib.Order.unionMul_def`, `PaperLib.Order.mem_unionMul_iff`,
  `PaperLib.Order.unionMul_pure_left`, `PaperLib.Order.unionMul_pure_pure`,
  `PaperLib.Order.unionMul_assoc`, `PaperLib.Order.unionMulSemigroup`,
  `PaperLib.Order.unionMulSemigroup_def`, `PaperLib.Order.unionMulSemigroup_mul`,
  `PaperLib.Order.continuous_unionMul_const`, `PaperLib.Order.continuous_unionMul_pure`.
- `PaperLib.Order.tailCofinalUltrafilters`, `PaperLib.Order.spanTailUltrafilters`,
  `PaperLib.Order.isClosed_tailCofinalUltrafilters`,
  `PaperLib.Order.isClosed_spanTailUltrafilters`, `PaperLib.Order.isCompact_spanTailUltrafilters`,
  `PaperLib.Order.nonempty_spanTailUltrafilters`,
  `PaperLib.Order.unionMul_mem_tailCofinalUltrafilters`,
  `PaperLib.Order.unionMul_mem_spanTailUltrafilters`,
  `PaperLib.Order.exists_idempotent_mem_spanTailUltrafilters`,
  `PaperLib.Order.exists_idempotent_mem_tailCofinalUltrafilters`.
- `PaperLib.Order.FinBlockSeq.exists_le_monochromatic`,
  `PaperLib.Order.exists_finBlockSeq_monochromatic`,
  `PaperLib.Order.FinBlockSeq.exists_le_monochromatic_finite_coloring`,
  `PaperLib.Order.exists_finBlockSeq_monochromatic_finite_coloring`.
- `PaperLib.Order.pure_singleton_zero_notMem_tailCofinalUltrafilters`,
  `PaperLib.Order.exists_noncomm_tailCofinalUltrafilters`,
  `PaperLib.Order.FinBlockSeq.not_monochromatic_singletons_min_mod_two`,
  `PaperLib.Order.FinBlockSeq.evens_span_min_mod_two`,
  `PaperLib.Order.FinBlockSeq.odds_span_min_mod_two`,
  `PaperLib.Order.FinBlockSeq.pairSum_span_min_mod_two`,
  `PaperLib.Order.FinBlockSeq.not_monochromatic_singletons_even_card`,
  `PaperLib.Order.FinBlockSeq.pairSum_span_even_card`.
-/

public section

open Filter Set

namespace PaperLib.Order

/-! ### 1. Stone–Čech Semigroup on `Ultrafilter FinNat` -/

section UnionSemigroup

/-- Stone–Čech product `unionMul p q` on `Ultrafilter FinNat` induced by `FinNat.union`,
characterized by `A ∈ unionMul p q ↔ {a | {b | a.union b ∈ A} ∈ q} ∈ p`. -/
@[expose] def unionMul (p q : Ultrafilter FinNat) : Ultrafilter FinNat :=
  p.bind fun a ↦ q.map fun b ↦ a.union b

/-- Definitional unfolding of `PaperLib.Order.unionMul`. -/
lemma unionMul_def (p q : Ultrafilter FinNat) :
    unionMul p q = p.bind (fun a ↦ q.map fun b ↦ a.union b) := rfl

/-- Membership characterization for `PaperLib.Order.unionMul`. -/
@[simp, grind =]
lemma mem_unionMul_iff {p q : Ultrafilter FinNat} {A : Set FinNat} :
    A ∈ unionMul p q ↔ {a : FinNat | {b : FinNat | a.union b ∈ A} ∈ q} ∈ p :=
  Filter.mem_bind'

/-- Left principal ultrafilter evaluation for `PaperLib.Order.unionMul`. -/
@[simp, grind =]
lemma unionMul_pure_left (a : FinNat) (q : Ultrafilter FinNat) :
    unionMul (pure a) q = q.map (fun b ↦ a.union b) :=
  Ultrafilter.ext fun _ ↦ Iff.rfl

/-- Evaluation of `PaperLib.Order.unionMul` on two principal ultrafilters. -/
lemma unionMul_pure_pure (a b : FinNat) :
    unionMul (pure a) (pure b) = pure (a.union b) := by
  rw [unionMul_pure_left, Ultrafilter.map_pure]

/-- Associativity of `PaperLib.Order.unionMul`, inherited from `FinNat.union_assoc`. -/
theorem unionMul_assoc (p q r : Ultrafilter FinNat) :
    unionMul (unionMul p q) r = unionMul p (unionMul q r) :=
  Ultrafilter.ext fun _ ↦ by
    simp only [mem_unionMul_iff, Set.mem_ofPred_eq, FinNat.union_assoc]

/-- Semigroup structure on `Ultrafilter FinNat` under `PaperLib.Order.unionMul`, kept as an
explicit definition rather than a global instance to avoid an orphan instance on `Ultrafilter`. -/
@[expose, instance_reducible]
def unionMulSemigroup : Semigroup (Ultrafilter FinNat) where
  mul := unionMul
  mul_assoc := unionMul_assoc

/-- Definitional unfolding of `PaperLib.Order.unionMulSemigroup`. -/
lemma unionMulSemigroup_def :
    unionMulSemigroup = { mul := unionMul, mul_assoc := unionMul_assoc } := rfl

/-- Multiplication in `PaperLib.Order.unionMulSemigroup` equals `PaperLib.Order.unionMul`. -/
@[simp, grind =]
lemma unionMulSemigroup_mul (p q : Ultrafilter FinNat) :
    unionMulSemigroup.mul p q = unionMul p q := rfl

/-- Right translation `p ↦ unionMul p q` is continuous on `Ultrafilter FinNat`. -/
theorem continuous_unionMul_const (q : Ultrafilter FinNat) :
    Continuous (fun p : Ultrafilter FinNat ↦ unionMul p q) :=
  continuous_generateFrom_iff.mpr fun _ ⟨A, hs⟩ ↦
    hs ▸ ultrafilter_isOpen_basic {a : FinNat | {b : FinNat | a.union b ∈ A} ∈ q}

/-- Left translation by a principal ultrafilter `q ↦ unionMul (pure a) q` is continuous on
`Ultrafilter FinNat`. -/
theorem continuous_unionMul_pure (a : FinNat) :
    Continuous (fun q : Ultrafilter FinNat ↦ unionMul (pure a) q) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨A, rfl⟩
  convert ultrafilter_isOpen_basic ((a.union ·) ⁻¹' A) using 1
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, unionMul_pure_left, Ultrafilter.mem_map]

end UnionSemigroup

/-! ### 2. Tail-Cofinal Subsemigroups and Ellis–Numakura Idempotents -/

section TailSubsemigroup

/-- The tail-cofinal subsemigroup of `Ultrafilter FinNat`, consisting of ultrafilters containing
`{a : FinNat | n < a.min}` for every `n : ℕ`. -/
@[expose] def tailCofinalUltrafilters : Set (Ultrafilter FinNat) :=
  {p | ∀ n : ℕ, {a : FinNat | n < a.min} ∈ p}

lemma tailCofinalUltrafilters_def :
    tailCofinalUltrafilters =
      {p : Ultrafilter FinNat | ∀ n : ℕ, {a : FinNat | n < a.min} ∈ p} := rfl

@[grind =]
lemma mem_tailCofinalUltrafilters_iff {p : Ultrafilter FinNat} :
    p ∈ tailCofinalUltrafilters ↔ ∀ n : ℕ, {a : FinNat | n < a.min} ∈ p := Iff.rfl

/-- The subsemigroup of tail-cofinal ultrafilters on `FinNat` concentrated on `B.span` for a
given `B : FinBlockSeq`. -/
@[expose] def spanTailUltrafilters (B : FinBlockSeq) : Set (Ultrafilter FinNat) :=
  {p | B.span ∈ p ∧ ∀ n : ℕ, {a : FinNat | n < a.min} ∈ p}

lemma spanTailUltrafilters_def (B : FinBlockSeq) :
    spanTailUltrafilters B =
      {p : Ultrafilter FinNat | B.span ∈ p ∧ ∀ n : ℕ, {a : FinNat | n < a.min} ∈ p} := rfl

@[grind =]
lemma mem_spanTailUltrafilters_iff {B : FinBlockSeq} {p : Ultrafilter FinNat} :
    p ∈ spanTailUltrafilters B ↔ B.span ∈ p ∧ ∀ n : ℕ, {a : FinNat | n < a.min} ∈ p := Iff.rfl

lemma spanTailUltrafilters_eq_inter (B : FinBlockSeq) :
    spanTailUltrafilters B = {p : Ultrafilter FinNat | B.span ∈ p} ∩ tailCofinalUltrafilters := rfl

@[simp, grind =]
lemma spanTailUltrafilters_singletons :
    spanTailUltrafilters FinBlockSeq.singletons = tailCofinalUltrafilters := by
  ext p
  simp only [mem_spanTailUltrafilters_iff, FinBlockSeq.span_singletons,
    mem_tailCofinalUltrafilters_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Filter.univ_mem, h⟩⟩

lemma spanTailUltrafilters_mono {A B : FinBlockSeq} (h : A ≤ B) :
    spanTailUltrafilters A ⊆ spanTailUltrafilters B := fun _ ⟨hA, htail⟩ ↦
  ⟨Filter.mem_of_superset hA (FinBlockSeq.le_iff_span_subset.mp h), htail⟩

lemma mem_spanTailUltrafilters_iff_forall_tailAfter {B : FinBlockSeq} {p : Ultrafilter FinNat} :
    p ∈ spanTailUltrafilters B ↔ ∀ n : ℕ, (B.tailAfter n).span ∈ p := by
  refine ⟨fun ⟨hB, htail⟩ n ↦ ?_, fun h ↦ ⟨?_, fun n ↦ ?_⟩⟩
  · refine Filter.mem_of_superset (Filter.inter_mem hB (htail n)) fun s hs ↦ ?_
    exact B.mem_span_tailAfter_iff_lt_min.mpr hs
  · exact Filter.mem_of_superset (h 0) (B.tailAfter_le 0)
  · exact Filter.mem_of_superset (h n) fun s hs ↦ (B.mem_span_tailAfter_iff_lt_min.mp hs).2

/-- `PaperLib.Order.tailCofinalUltrafilters` is closed in `Ultrafilter FinNat`. -/
theorem isClosed_tailCofinalUltrafilters : IsClosed tailCofinalUltrafilters := by
  have h : tailCofinalUltrafilters =
      ⋂ n : ℕ, {p : Ultrafilter FinNat | {a : FinNat | n < a.min} ∈ p} := by
    ext p
    simp [mem_tailCofinalUltrafilters_iff]
  rw [h]
  exact isClosed_iInter fun n ↦ ultrafilter_isClosed_basic {a : FinNat | n < a.min}

/-- `PaperLib.Order.spanTailUltrafilters B` is closed in `Ultrafilter FinNat`. -/
theorem isClosed_spanTailUltrafilters (B : FinBlockSeq) : IsClosed (spanTailUltrafilters B) := by
  rw [spanTailUltrafilters_eq_inter]
  exact (ultrafilter_isClosed_basic B.span).inter isClosed_tailCofinalUltrafilters

/-- `PaperLib.Order.tailCofinalUltrafilters` is compact in `Ultrafilter FinNat`. -/
theorem isCompact_tailCofinalUltrafilters : IsCompact tailCofinalUltrafilters :=
  isClosed_tailCofinalUltrafilters.isCompact

/-- `PaperLib.Order.spanTailUltrafilters B` is compact in `Ultrafilter FinNat`. -/
theorem isCompact_spanTailUltrafilters (B : FinBlockSeq) : IsCompact (spanTailUltrafilters B) :=
  (isClosed_spanTailUltrafilters B).isCompact

/-- `PaperLib.Order.spanTailUltrafilters B` is nonempty for every `B : FinBlockSeq`. -/
theorem nonempty_spanTailUltrafilters (B : FinBlockSeq) : (spanTailUltrafilters B).Nonempty := by
  classical
  have hfin : ∀ T : Finset (Set FinNat),
      (↑T : Set (Set FinNat)) ⊆ Set.range (fun n : ℕ ↦ (B.tailAfter n).span) →
      (⋂₀ (↑T : Set (Set FinNat))).Nonempty := by
    intro T hT
    let idx : Set FinNat → ℕ := fun t ↦
      if h : ∃ n : ℕ, (B.tailAfter n).span = t then h.choose else 0
    let N : ℕ := T.sup idx
    refine ⟨(B.tailAfter N).blockFinNat 0, Set.mem_sInter.mpr fun t ht ↦ ?_⟩
    have htS : ∃ n : ℕ, (B.tailAfter n).span = t := hT ht
    rw [← htS.choose_spec]
    have hle : htS.choose ≤ N := by
      have hid : idx t = htS.choose := dite_eq_left htS
      rw [← hid]
      exact Finset.le_sup ht
    exact B.tailAfter_antitone hle ((B.tailAfter N).blockFinNat_mem_span 0)
  obtain ⟨p, hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    (Set.range fun n : ℕ ↦ (B.tailAfter n).span) hfin
  refine ⟨p, mem_spanTailUltrafilters_iff_forall_tailAfter.mpr fun n ↦ ?_⟩
  exact hp ⟨n, rfl⟩

/-- `PaperLib.Order.tailCofinalUltrafilters` is nonempty. -/
theorem nonempty_tailCofinalUltrafilters : tailCofinalUltrafilters.Nonempty := by
  simpa [spanTailUltrafilters_singletons] using
    nonempty_spanTailUltrafilters FinBlockSeq.singletons

private lemma FinBlockSeq.union_mem_span {B : FinBlockSeq} {a b : FinNat} (ha : a ∈ B.span)
    (hb : b ∈ B.span) : a.union b ∈ B.span := by
  rw [FinBlockSeq.mem_span_iff] at ha hb ⊢
  obtain ⟨I, hIne, haI⟩ := ha
  obtain ⟨J, hJne, hbJ⟩ := hb
  refine ⟨I ∪ J, hIne.mono Finset.subset_union_left, ?_⟩
  rw [FinNat.coe_union, haI, hbJ, Finset.union_biUnion]

private lemma FinNat.lt_min_union {a b : FinNat} {n : ℕ} (ha : n < a.min) (hb : n < b.min) :
    n < (a.union b).min := by
  rw [FinNat.min_union]
  exact lt_min ha hb

/-- `PaperLib.Order.tailCofinalUltrafilters` is closed under `PaperLib.Order.unionMul`. -/
theorem unionMul_mem_tailCofinalUltrafilters {p q : Ultrafilter FinNat}
    (hp : p ∈ tailCofinalUltrafilters) (hq : q ∈ tailCofinalUltrafilters) :
    unionMul p q ∈ tailCofinalUltrafilters := by
  intro n
  rw [mem_unionMul_iff]
  refine Filter.mem_of_superset (hp n) fun a ha ↦ ?_
  exact Filter.mem_of_superset (hq n) fun b hb ↦ FinNat.lt_min_union ha hb

/-- `PaperLib.Order.spanTailUltrafilters B` is closed under `PaperLib.Order.unionMul`. -/
theorem unionMul_mem_spanTailUltrafilters {B : FinBlockSeq} {p q : Ultrafilter FinNat}
    (hp : p ∈ spanTailUltrafilters B) (hq : q ∈ spanTailUltrafilters B) :
    unionMul p q ∈ spanTailUltrafilters B := by
  refine ⟨?_, unionMul_mem_tailCofinalUltrafilters hp.2 hq.2⟩
  rw [mem_unionMul_iff]
  refine Filter.mem_of_superset hp.1 fun a ha ↦ ?_
  exact Filter.mem_of_superset hq.1 fun b hb ↦ FinBlockSeq.union_mem_span ha hb

/-- Every `B : FinBlockSeq` admits a `unionMul`-idempotent ultrafilter
`e ∈ spanTailUltrafilters B`. -/
theorem exists_idempotent_mem_spanTailUltrafilters (B : FinBlockSeq) :
    ∃ e ∈ spanTailUltrafilters B, unionMul e e = e := by
  let : Semigroup (Ultrafilter FinNat) := unionMulSemigroup
  exact exists_idempotent_in_compact_subsemigroup continuous_unionMul_const
    (spanTailUltrafilters B) (nonempty_spanTailUltrafilters B)
    (isCompact_spanTailUltrafilters B)
    (fun _ hp _ hq ↦ unionMul_mem_spanTailUltrafilters hp hq)

/-- There exists a `unionMul`-idempotent ultrafilter `e ∈ tailCofinalUltrafilters`. -/
theorem exists_idempotent_mem_tailCofinalUltrafilters :
    ∃ e ∈ tailCofinalUltrafilters, unionMul e e = e := by
  simpa [spanTailUltrafilters_singletons] using
    exists_idempotent_mem_spanTailUltrafilters FinBlockSeq.singletons

end TailSubsemigroup

/-! ### 3. Hindman's Finite-Unions Theorem -/

section HindmanTheorem

private theorem exists_le_span_subset_of_idempotent {B : FinBlockSeq} {e : Ultrafilter FinNat}
    (he_mem : e ∈ spanTailUltrafilters B) (he_idem : unionMul e e = e)
    {S : Set FinNat} (hS : S ∈ e) :
    ∃ A : FinBlockSeq, A ≤ B ∧ A.span ⊆ S := by
  classical
  let T₀ : Set FinNat := S ∩ B.span
  have hT₀ : T₀ ∈ e := Filter.inter_mem hS he_mem.1
  have hstep : ∀ (T : Set FinNat), T ∈ e → ∀ m : ℕ,
      ∃ a : FinNat, a ∈ T ∧ m < a.min ∧ {b : FinNat | a.union b ∈ T} ∈ e := by
    intro T hT m
    have hstar : {a : FinNat | {b : FinNat | a.union b ∈ T} ∈ e} ∈ e := by
      rwa [← mem_unionMul_iff, he_idem]
    obtain ⟨a, haT, hastar, ham⟩ :=
      e.nonempty_of_mem (Filter.inter_mem hT (Filter.inter_mem hstar (he_mem.2 m)))
    exact ⟨a, haT, ham, hastar⟩
  let next (s : { x : FinNat × Set FinNat // x.2 ∈ e }) :
      { x : FinNat × Set FinNat // x.2 ∈ e } :=
    let h := hstep s.1.2 s.2 s.1.1.max
    ⟨(h.choose, s.1.2 ∩ {b : FinNat | h.choose.union b ∈ s.1.2}),
      Filter.inter_mem s.2 h.choose_spec.2.2⟩
  let h0 := hstep T₀ hT₀ 0
  let seq0 : { x : FinNat × Set FinNat // x.2 ∈ e } :=
    ⟨(h0.choose, T₀ ∩ {b : FinNat | h0.choose.union b ∈ T₀}),
      Filter.inter_mem hT₀ h0.choose_spec.2.2⟩
  let seq : ℕ → { x : FinNat × Set FinNat // x.2 ∈ e } :=
    Nat.rec seq0 fun _ prev ↦ next prev
  let a : ℕ → FinNat := fun k ↦ (seq k).1.1
  let T : ℕ → Set FinNat := fun k ↦ match k with
    | 0 => T₀
    | k + 1 => (seq k).1.2
  have ha_mem : ∀ k : ℕ, a k ∈ T k := fun k ↦ by
    cases k with
    | zero => exact h0.choose_spec.1
    | succ k => exact (hstep (seq k).1.2 (seq k).2 (seq k).1.1.max).choose_spec.1
  have ha_lt : ∀ k : ℕ, (a k).max < (a (k + 1)).min := fun k ↦
    (hstep (seq k).1.2 (seq k).2 (seq k).1.1.max).choose_spec.2.1
  have hT_succ : ∀ k : ℕ, T (k + 1) = T k ∩ {b : FinNat | (a k).union b ∈ T k} := fun k ↦ by
    cases k <;> rfl
  have hT_anti : ∀ {m n : ℕ}, m ≤ n → T n ⊆ T m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih => exact (hT_succ k ▸ Set.inter_subset_left).trans ih
  let A : FinBlockSeq :=
    { toFun := fun k ↦ (a k).1
      isFinBlockSeq' := ⟨fun k ↦ (a k).2, fun k x hx y hy ↦
        FinNat.lt_iff_forall.mp (FinNat.lt_iff.mpr (ha_lt k)) x hx y hy⟩ }
  have hfinUnion : ∀ (n : ℕ) (I : Finset ℕ), I.card = n → ∀ (hIne : I.Nonempty),
      (⟨I.biUnion A, hIne.biUnion fun i _ ↦ A.nonempty i⟩ : FinNat) ∈ T (I.min' hIne) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I hcard hIne
      let m : ℕ := I.min' hIne
      let J : Finset ℕ := I.erase m
      rcases J.eq_empty_or_nonempty with hJempty | hJne
      · have hIm : I = {m} := by
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hx ↦ hx ▸ Finset.min'_mem I hIne⟩
          have hxJ : x ∈ J := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [hJempty] at hxJ
          exact Finset.notMem_empty x hxJ
        have heq : (⟨I.biUnion A, hIne.biUnion fun i _ ↦ A.nonempty i⟩ : FinNat) = a m := by
          apply Subtype.ext
          change I.biUnion A = (a m).1
          rw [hIm, Finset.singleton_biUnion]
          rfl
        rw [heq]
        exact ha_mem m
      · let m' : ℕ := J.min' hJne
        have hm'J : m' ∈ J := Finset.min'_mem J hJne
        have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'J
        have hm'_le : m ≤ m' := Finset.min'_le I m' (Finset.mem_of_mem_erase hm'J)
        have hmm' : m + 1 ≤ m' := Nat.succ_le_of_lt (lt_of_le_of_ne hm'_le (Ne.symm hm'_ne))
        have hJcard : J.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem (Finset.min'_mem I hIne)
        have hu' : (⟨J.biUnion A, hJne.biUnion fun i _ ↦ A.nonempty i⟩ : FinNat) ∈ T m' :=
          ih J.card hJcard J rfl hJne
        have hu'_succ : (⟨J.biUnion A, hJne.biUnion fun i _ ↦ A.nonempty i⟩ : FinNat) ∈
            T (m + 1) := hT_anti hmm' hu'
        rw [hT_succ m] at hu'_succ
        have heq :
            (a m).union ⟨J.biUnion A, hJne.biUnion fun i _ ↦ A.nonempty i⟩ =
              (⟨I.biUnion A, hIne.biUnion fun i _ ↦ A.nonempty i⟩ : FinNat) := by
          apply Subtype.ext
          rw [FinNat.coe_union]
          change (a m).1 ∪ J.biUnion A = I.biUnion A
          have hIns : insert m J = I := Finset.insert_erase (Finset.min'_mem I hIne)
          conv_rhs => rw [← hIns, Finset.biUnion_insert]
          rfl
        exact heq ▸ hu'_succ.2
  have hsub : A.span ⊆ T₀ := fun s hs ↦ by
    obtain ⟨I, hIne, hsI⟩ := FinBlockSeq.mem_span_iff.mp hs
    have hs_eq : s = ⟨I.biUnion A, hIne.biUnion fun i _ ↦ A.nonempty i⟩ := Subtype.ext hsI
    rw [hs_eq]
    exact hT_anti (Nat.zero_le _) (hfinUnion I.card I rfl hIne)
  exact ⟨A, FinBlockSeq.le_iff_span_subset.mpr fun s hs ↦ (hsub hs).2,
    fun s hs ↦ (hsub hs).1⟩

namespace FinBlockSeq

/-- **Relative Hindman's Finite-Unions Theorem**: for every infinite block sequence
`B : FinBlockSeq` and every subset `C ⊆ FinNat`, there exists `A : FinBlockSeq` with `A ≤ B` such
that either `A.span ⊆ C` or `Disjoint A.span C`. -/
theorem exists_le_monochromatic (B : FinBlockSeq) (C : Set FinNat) :
    ∃ A : FinBlockSeq, A ≤ B ∧ (A.span ⊆ C ∨ Disjoint A.span C) := by
  obtain ⟨e, he_mem, he_idem⟩ := exists_idempotent_mem_spanTailUltrafilters B
  rcases e.mem_or_compl_mem C with hC | hCc
  · obtain ⟨A, hAB, hsub⟩ := exists_le_span_subset_of_idempotent he_mem he_idem hC
    exact ⟨A, hAB, Or.inl hsub⟩
  · obtain ⟨A, hAB, hsub⟩ := exists_le_span_subset_of_idempotent he_mem he_idem hCc
    exact ⟨A, hAB, Or.inr (Set.subset_compl_iff_disjoint_right.mp hsub)⟩

/-- **Relative Hindman's Finite-Unions Theorem (finite-coloring form)**: for every infinite block
sequence `B : FinBlockSeq` and every coloring `c : FinNat → κ` into a finite type `κ`
(`[Finite κ]`), there exist `A : FinBlockSeq` and `i : κ` such that `A ≤ B` and
`∀ s ∈ A.span, c s = i`. -/
theorem exists_le_monochromatic_finite_coloring {κ : Type*} [Finite κ] (B : FinBlockSeq)
    (c : FinNat → κ) :
    ∃ (A : FinBlockSeq) (i : κ), A ≤ B ∧ ∀ s ∈ A.span, c s = i := by
  obtain ⟨e, he_mem, he_idem⟩ := exists_idempotent_mem_spanTailUltrafilters B
  have hcol : ∃ i : κ, c ⁻¹' {i} ∈ e :=
    Ultrafilter.eventually_exists_iff.mp (Filter.Eventually.of_forall fun s ↦ ⟨c s, rfl⟩)
  obtain ⟨i, hi⟩ := hcol
  obtain ⟨A, hAB, hsub⟩ := exists_le_span_subset_of_idempotent he_mem he_idem hi
  exact ⟨A, i, hAB, fun s hs ↦ hsub hs⟩

end FinBlockSeq

/-- **Hindman's Finite-Unions Theorem**: for every subset `C ⊆ FinNat`, there exists an infinite
block sequence `A : FinBlockSeq` such that either `A.span ⊆ C` or `Disjoint A.span C`. -/
theorem exists_finBlockSeq_monochromatic (C : Set FinNat) :
    ∃ A : FinBlockSeq, A.span ⊆ C ∨ Disjoint A.span C := by
  obtain ⟨A, _, hmono⟩ := FinBlockSeq.singletons.exists_le_monochromatic C
  exact ⟨A, hmono⟩

/-- **Hindman's Finite-Unions Theorem (finite-coloring form)**: for every coloring
`c : FinNat → κ` into a finite type `κ` (`[Finite κ]`), there exist an infinite block sequence
`A : FinBlockSeq` and a color `i : κ` such that `∀ s ∈ A.span, c s = i`. -/
theorem exists_finBlockSeq_monochromatic_finite_coloring {κ : Type*} [Finite κ]
    (c : FinNat → κ) :
    ∃ (A : FinBlockSeq) (i : κ), ∀ s ∈ A.span, c s = i := by
  obtain ⟨A, i, _, hmono⟩ := FinBlockSeq.singletons.exists_le_monochromatic_finite_coloring c
  exact ⟨A, i, hmono⟩

end HindmanTheorem

/-! ### 4. Concrete Witnesses -/

section Witnesses

namespace FinBlockSeq

/-- `singletons.span` is not monochromatic for `a ↦ a.min % 2`. -/
theorem not_monochromatic_singletons_min_mod_two :
    ¬ ∃ i : ℕ, ∀ s ∈ singletons.span, s.min % 2 = i := by
  rintro ⟨i, hi⟩
  have h0 : (FinNat.singleton 0).min % 2 = i :=
    hi _ (blockFinNat_singletons 0 ▸ singletons.blockFinNat_mem_span 0)
  have h1 : (FinNat.singleton 1).min % 2 = i :=
    hi _ (blockFinNat_singletons 1 ▸ singletons.blockFinNat_mem_span 1)
  simp only [FinNat.min_singleton] at h0 h1
  omega

/-- Every element of `evens.span` has even minimum (`s.min % 2 = 0`). -/
theorem evens_span_min_mod_two : ∀ s ∈ evens.span, s.min % 2 = 0 := by
  intro s hs
  obtain ⟨I, _, hI⟩ := mem_span_iff.mp hs
  have hmin : s.min ∈ I.biUnion evens := hI ▸ s.min_mem
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hmin
  simp only [evens_apply, Finset.mem_singleton] at hk
  omega

/-- Every element of `odds.span` has odd minimum (`s.min % 2 = 1`). -/
theorem odds_span_min_mod_two : ∀ s ∈ odds.span, s.min % 2 = 1 := by
  intro s hs
  obtain ⟨I, _, hI⟩ := mem_span_iff.mp hs
  have hmin : s.min ∈ I.biUnion odds := hI ▸ s.min_mem
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hmin
  simp only [odds_apply, Finset.mem_singleton] at hk
  omega

/-- Every element of `pairSum.span` has even minimum (`s.min % 2 = 0`). -/
theorem pairSum_span_min_mod_two : ∀ s ∈ pairSum.span, s.min % 2 = 0 := by
  intro s hs
  obtain ⟨I, hIne, hI⟩ := mem_span_iff.mp hs
  let k : ℕ := I.min' hIne
  have hk_mem : 2 * k ∈ s.1 := by
    rw [hI]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.min'_mem I hIne, by simp⟩
  have hk_le : ∀ x ∈ s.1, 2 * k ≤ x := fun x hx ↦ by
    rw [hI, Finset.mem_biUnion] at hx
    obtain ⟨j, hjI, hxj⟩ := hx
    simp only [pairSum_apply, Finset.mem_insert, Finset.mem_singleton] at hxj
    have hkj : k ≤ j := Finset.min'_le I j hjI
    omega
  have hmin_eq : s.min = 2 * k := _root_.le_antisymm (s.min_le hk_mem) (s.le_min hk_le)
  omega

/-- `singletons.span` neither lies in `{a : FinNat | Even a.1.card}` nor is disjoint from it. -/
theorem not_monochromatic_singletons_even_card :
    ¬ (singletons.span ⊆ {a : FinNat | Even a.1.card} ∨
        Disjoint singletons.span {a : FinNat | Even a.1.card}) := by
  have h0 : FinNat.singleton 0 ∈ singletons.span :=
    blockFinNat_singletons 0 ▸ singletons.blockFinNat_mem_span 0
  have h01 : (FinNat.singleton 0).union (FinNat.singleton 1) ∈ singletons.span := by
    simp [span_singletons]
  rintro (hsub | hdisj)
  · have hev : Even (FinNat.singleton 0).1.card := hsub h0
    simp only [FinNat.coe_singleton, Finset.card_singleton] at hev
    exact (by decide : ¬ Even (1 : ℕ)) hev
  · have hev : Even ((FinNat.singleton 0).union (FinNat.singleton 1)).1.card := by
      rw [FinNat.coe_union, FinNat.coe_singleton, FinNat.coe_singleton]
      exact ⟨1, by decide⟩
    exact Set.disjoint_left.mp hdisj h01 hev

/-- Every element of `pairSum.span` has even cardinality. -/
theorem pairSum_span_even_card : pairSum.span ⊆ {a : FinNat | Even a.1.card} := by
  intro s hs
  obtain ⟨I, _, hI⟩ := mem_span_iff.mp hs
  rw [Set.mem_ofPred_eq, hI, Finset.card_biUnion]
  · simp only [pairSum_apply]
    have hcard : ∀ i ∈ I, ({2 * i, 2 * i + 1} : Finset ℕ).card = 2 := fun i _ ↦
      Finset.card_pair (by omega)
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
    exact ⟨I.card, by ring⟩
  · intro i _ j _ hij
    exact pairSum.disjoint hij

end FinBlockSeq

/-- The principal ultrafilter `pure (FinNat.singleton 0)` is not tail-cofinal. -/
theorem pure_singleton_zero_notMem_tailCofinalUltrafilters :
    (pure (FinNat.singleton 0) : Ultrafilter FinNat) ∉ tailCofinalUltrafilters := by
  intro h
  have h0 : {a : FinNat | 0 < a.min} ∈ (pure (FinNat.singleton 0) : Ultrafilter FinNat) := h 0
  rw [Ultrafilter.mem_pure, Set.mem_ofPred_eq, FinNat.min_singleton] at h0
  exact Nat.lt_irrefl 0 h0

/-- Non-commutativity of `PaperLib.Order.unionMul` on `PaperLib.Order.tailCofinalUltrafilters`,
witnessed by concentrating the factors on `FinBlockSeq.evens` and `FinBlockSeq.odds`. -/
theorem exists_noncomm_tailCofinalUltrafilters :
    ∃ p ∈ tailCofinalUltrafilters, ∃ q ∈ tailCofinalUltrafilters,
      unionMul p q ≠ unionMul q p := by
  obtain ⟨p, hp⟩ := nonempty_spanTailUltrafilters FinBlockSeq.evens
  obtain ⟨q, hq⟩ := nonempty_spanTailUltrafilters FinBlockSeq.odds
  refine ⟨p, hp.2, q, hq.2, fun heq ↦ ?_⟩
  let E : Set FinNat := {s : FinNat | s.min % 2 = 0}
  have hpq : E ∈ unionMul p q := by
    rw [mem_unionMul_iff]
    refine Filter.mem_of_superset hp.1 fun a ha ↦ ?_
    refine Filter.mem_of_superset (hq.2 a.min) fun b hb ↦ ?_
    change (a.union b).min % 2 = 0
    rw [FinNat.min_union, show Nat.min a.min b.min = a.min from min_eq_left (le_of_lt hb)]
    exact FinBlockSeq.evens_span_min_mod_two a ha
  have hqp : Eᶜ ∈ unionMul q p := by
    rw [mem_unionMul_iff]
    refine Filter.mem_of_superset hq.1 fun b hb ↦ ?_
    refine Filter.mem_of_superset (hp.2 b.min) fun a ha ↦ ?_
    change (b.union a).min % 2 ≠ 0
    rw [FinNat.min_union, show Nat.min b.min a.min = b.min from min_eq_left (le_of_lt ha),
      FinBlockSeq.odds_span_min_mod_two b hb]
    omega
  rw [heq] at hpq
  exact Filter.compl_notMem hpq hqp

end Witnesses

end PaperLib.Order
