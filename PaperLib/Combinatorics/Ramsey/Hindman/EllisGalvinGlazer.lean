module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Basic

/-!
# Ellis–Numakura Lemma, Galvin–Glazer Proof of Hindman's Theorem, and Milliken–Taylor Pairs

This module develops the Stone–Čech semigroup structure on ultrafilters and its combinatorial
applications to finite-sum Ramsey theory in arbitrary semigroups and the positive integers `ℕ+`.

## Main definitions

* `PaperLib.Combinatorics.HindmanRado.ultrafilterConv`: Stone–Čech convolution on `Ultrafilter S`
  for any type `S` with addition.
* `PaperLib.Combinatorics.HindmanRado.IsIdempotentUltrafilter`: predicate characterizing
  idempotent ultrafilters `ultrafilterConv p p = p`.
* `PaperLib.Combinatorics.HindmanRado.orderedFinsetSum`: ordered finite sum of `x : ℕ → S` over
  a nonempty `Finset ℕ` in an arbitrary additive semigroup without requiring a zero element.
* `PaperLib.Combinatorics.HindmanRado.FiniteNonemptySums`: the set `FS(x)` of all nonempty
  ordered finite sums of `x : ℕ → S`.
* `PaperLib.Combinatorics.HindmanRado.IsIPSet`: predicate for subsets containing `FS(x)` for
  some sequence `x : ℕ → S`.
* `PaperLib.Combinatorics.HindmanRado.OrderedSumPairs`: the set of ordered two-block finite-sum
  pairs `(u, v)` of a sequence `x : ℕ → S`.

## Main results

* `PaperLib.Combinatorics.HindmanRado.ultrafilterConv_assoc`,
  `PaperLib.Combinatorics.HindmanRado.continuous_ultrafilterConv_left`: right-topological
  semigroup structure on `Ultrafilter S`.
* `PaperLib.Combinatorics.HindmanRado.ellisNumakura_exists_idempotent_compact_t2`,
  `PaperLib.Combinatorics.HindmanRado.ellisNumakura_exists_idempotent`,
  `PaperLib.Combinatorics.HindmanRado.exists_idempotentUltrafilter`: Ellis–Numakura lemma for
  compact Hausdorff right-topological semigroups and existence of idempotent ultrafilters.
* `PaperLib.Combinatorics.HindmanRado.isIPSet_iff_exists_idempotentUltrafilter`: ultrafilter
  characterization of IP-sets via the Galvin–Glazer tail subsemigroup and extraction lemmas.
* `PaperLib.Combinatorics.HindmanRado.hindman_finiteSums_monochromatic_finite`,
  `PaperLib.Combinatorics.HindmanRado.hindman_finiteSums_monochromatic`,
  `PaperLib.Combinatorics.HindmanRado.isIPSet_partition_regular`: Hindman's finite-sums theorem
  and partition regularity of IP-sets.
* `PaperLib.Combinatorics.HindmanRado.millikenTaylor_pairs_monochromatic`,
  `PaperLib.Combinatorics.HindmanRado.millikenTaylor_pairs_pnat_strictMono`,
  `PaperLib.Combinatorics.HindmanRado.millikenTaylor_linearComb_pnat`: Milliken–Taylor
  two-block finite-sum theorem and linear-combination corollary on `ℕ+`.

## References

* N. Hindman, *Finite sums from sequences within cells of a partition of N*,
  Journal of Combinatorial Theory, Series A 17 (1974), 1–11,
  DOI: 10.1016/0097-3165(74)90023-5.
* K. R. Milliken, *Ramsey's theorem with sums or unions*,
  Journal of Combinatorial Theory, Series A 18 (1975), 276–290,
  DOI: 10.1016/0097-3165(75)90039-4.
* A. D. Taylor, *A canonical partition relation for finite subsets of ω*,
  Journal of Combinatorial Theory, Series A 21 (1976), 137–146,
  DOI: 10.1016/0097-3165(76)90058-3.
* B. M. Landman and A. Robertson, *Ramsey Theory on the Integers*,
  Student Mathematical Library, AMS, 2003, DOI: 10.1090/stml/024.
* N. Hindman and D. Strauss, *Algebra in the Stone–Čech Compactification*,
  De Gruyter Textbook, 2011, DOI: 10.1515/9783110258356.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace PaperLib.Combinatorics.HindmanRado

open Filter Set Topology

/-! ### Section 1: Stone–Čech Convolution on `Ultrafilter S` -/

/-- Stone–Čech convolution (right-topological semigroup addition) on `Ultrafilter S`: a set `A`
belongs to `ultrafilterConv p q` iff `{x | {y | x + y ∈ A} ∈ q} ∈ p`. -/
def ultrafilterConv {S : Type*} [Add S] (p q : Ultrafilter S) : Ultrafilter S :=
  p.bind fun x => q.map fun y => x + y

/-- Definitional unfolding of `ultrafilterConv`. -/
theorem ultrafilterConv_def {S : Type*} [Add S] (p q : Ultrafilter S) :
    ultrafilterConv p q = p.bind fun x => q.map fun y => x + y := by
  delta ultrafilterConv; rfl

/-- Membership characterization for Stone–Čech convolution of ultrafilters. -/
@[simp, grind =]
theorem mem_ultrafilterConv_iff {S : Type*} [Add S] {p q : Ultrafilter S} {A : Set S} :
    A ∈ ultrafilterConv p q ↔ {x | {y | x + y ∈ A} ∈ q} ∈ p :=
  Iff.rfl

/-- Filter-eventually characterization for Stone–Čech convolution of ultrafilters. -/
theorem eventually_ultrafilterConv_iff {S : Type*} [Add S] {p q : Ultrafilter S}
    {P : S → Prop} :
    (∀ᶠ z in ultrafilterConv p q, P z) ↔ ∀ᶠ x in p, ∀ᶠ y in q, P (x + y) :=
  Iff.rfl

/-- Convolution of two principal ultrafilters is the principal ultrafilter of their sum. -/
theorem pure_ultrafilterConv_pure {S : Type*} [Add S] (x y : S) :
    ultrafilterConv (pure x : Ultrafilter S) (pure y) = pure (x + y) := by
  delta ultrafilterConv; rfl

/-- Left convolution with a principal ultrafilter `pure x` shifts `q` by `x + ·`. -/
@[simp]
theorem pure_ultrafilterConv {S : Type*} [Add S] (x : S) (q : Ultrafilter S) :
    ultrafilterConv (pure x) q = q.map (x + ·) := by
  delta ultrafilterConv; rfl

/-- Right convolution with a principal ultrafilter `pure y` shifts `p` by `· + y`. -/
@[simp]
theorem ultrafilterConv_pure {S : Type*} [Add S] (p : Ultrafilter S) (y : S) :
    ultrafilterConv p (pure y) = p.map (· + y) := by
  delta ultrafilterConv; rfl

/-- Associativity of Stone–Čech convolution on any additive semigroup. -/
theorem ultrafilterConv_assoc {S : Type*} [AddSemigroup S] (p q r : Ultrafilter S) :
    ultrafilterConv (ultrafilterConv p q) r = ultrafilterConv p (ultrafilterConv q r) := by
  ext A
  simp only [mem_ultrafilterConv_iff, mem_ofPred_eq, add_assoc]

/-- Functoriality of Stone–Čech convolution under any additive homomorphism. -/
theorem map_ultrafilterConv {S T : Type*} [Add S] [Add T] (f : S → T)
    (hf : ∀ x y, f (x + y) = f x + f y) (p q : Ultrafilter S) :
    (ultrafilterConv p q).map f = ultrafilterConv (p.map f) (q.map f) := by
  ext A
  simp only [Ultrafilter.mem_map, mem_ultrafilterConv_iff, preimage_ofPred_eq, mem_preimage, hf]

/-- Right-topological continuity of Stone–Čech convolution: for every fixed `q`, the map
`p ↦ ultrafilterConv p q` is continuous in the Stone–Čech topology. -/
theorem continuous_ultrafilterConv_left {S : Type*} [Add S] (q : Ultrafilter S) :
    Continuous fun p : Ultrafilter S => ultrafilterConv p q := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨A, rfl⟩
  simpa [preimage_ofPred_eq, mem_ultrafilterConv_iff] using
    ultrafilter_isOpen_basic {x : S | {y : S | x + y ∈ A} ∈ q}

/-- Left continuity of Stone–Čech convolution at principal ultrafilters: for every fixed `x`,
the map `q ↦ ultrafilterConv (pure x) q` is continuous in the Stone–Čech topology. -/
theorem continuous_pure_ultrafilterConv {S : Type*} [Add S] (x : S) :
    Continuous fun q : Ultrafilter S => ultrafilterConv (pure x) q := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨A, rfl⟩
  convert ultrafilter_isOpen_basic {y : S | x + y ∈ A} using 1
  ext q
  simp only [mem_preimage, mem_ofPred_eq, pure_ultrafilterConv, Ultrafilter.mem_map]
  rfl

/-! ### Section 2: Idempotent Ultrafilters and the Ellis–Numakura Lemma -/

/-- An ultrafilter `p` on an additive structure is idempotent if `ultrafilterConv p p = p`. -/
def IsIdempotentUltrafilter {S : Type*} [Add S] (p : Ultrafilter S) : Prop :=
  ultrafilterConv p p = p

/-- Definitional unfolding of `IsIdempotentUltrafilter`. -/
theorem isIdempotentUltrafilter_def {S : Type*} [Add S] (p : Ultrafilter S) :
    IsIdempotentUltrafilter p = (ultrafilterConv p p = p) := by
  delta IsIdempotentUltrafilter; rfl

/-- Equivalence characterizing idempotent ultrafilters via convolution. -/
@[simp, grind =]
theorem isIdempotentUltrafilter_iff {S : Type*} [Add S] {p : Ultrafilter S} :
    IsIdempotentUltrafilter p ↔ ultrafilterConv p p = p :=
  Iff.rfl

/-- A principal ultrafilter `pure x` is idempotent iff `x + x = x`. -/
theorem isIdempotentUltrafilter_pure_iff {S : Type*} [Add S] (x : S) :
    IsIdempotentUltrafilter (pure x) ↔ x + x = x := by
  rw [isIdempotentUltrafilter_iff, pure_ultrafilterConv_pure]
  exact Ultrafilter.pure_injective.eq_iff

/-- The pushforward of an idempotent ultrafilter along an additive map is idempotent. -/
theorem isIdempotentUltrafilter_map {S T : Type*} [Add S] [Add T] (f : S → T)
    (hf : ∀ x y, f (x + y) = f x + f y) {p : Ultrafilter S} (hp : IsIdempotentUltrafilter p) :
    IsIdempotentUltrafilter (p.map f) := by
  rw [isIdempotentUltrafilter_iff, ← map_ultrafilterConv f hf p p, hp]

private theorem nonempty_sInter_of_chain_compact {T : Type*} [TopologicalSpace T]
    {K : Set T} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    {c : Set (Set T)} (hc_sub : ∀ s ∈ c, s ⊆ K) (hc_ne : ∀ s ∈ c, s.Nonempty)
    (hc_closed : ∀ s ∈ c, IsClosed s) (hc_chain : IsChain (· ⊆ ·) c) :
    (⋂₀ c).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  have hK_inter : Disjoint K (⋂ s : c, (s : Set T)) := Set.disjoint_left.2 fun x _ hx => by
    have : x ∈ ⋂₀ c := fun s hs => (mem_iInter.1 hx) ⟨s, hs⟩
    rwa [h_empty] at this
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subfamily_closed (fun s : c => (s : Set T))
    (fun s => hc_closed s s.2) hK_inter
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ] at ht
    exact Set.disjoint_left.1 ht hK_ne.some_mem (mem_univ _)
  · have hmin_aux : ∀ u : Finset c, u.Nonempty →
        ∃ m ∈ u, ∀ i ∈ u, (m : Set T) ⊆ (i : Set T) := by
      intro u hu
      induction u using Finset.induction_on with
      | empty => exact absurd rfl hu.ne_empty
      | @insert a s _ ih =>
        rcases s.eq_empty_or_nonempty with rfl | hs_ne
        · exact ⟨a, Finset.mem_singleton_self a,
            fun i hi => (Finset.mem_singleton.1 hi).symm ▸ Subset.rfl⟩
        · obtain ⟨m, hm, hsub⟩ := ih hs_ne
          rcases hc_chain.total a.2 m.2 with ham | hma
          · exact ⟨a, Finset.mem_insert_self a s, fun i hi =>
              (Finset.mem_insert.1 hi).elim (fun h => h ▸ Subset.rfl) fun h => ham.trans (hsub i h)⟩
          · exact ⟨m, Finset.mem_insert_of_mem hm, fun i hi =>
              (Finset.mem_insert.1 hi).elim (fun h => h ▸ hma) (hsub i)⟩
    obtain ⟨m, _, hm_sub⟩ := hmin_aux t ht_ne
    obtain ⟨x, hx⟩ := hc_ne m.1 m.2
    exact Set.disjoint_left.1 ht (hc_sub m.1 m.2 hx) (mem_iInter₂.2 fun i hi => hm_sub i hi hx)

/-- **Ellis–Numakura Lemma** (general topological semigroup version): every nonempty compact
subsemigroup `K` of a Hausdorff space `T` equipped with an associative binary operation `op` that
is continuous in its left argument (`p ↦ op p q`) contains an idempotent element `op p p = p`. -/
theorem ellisNumakura_exists_idempotent_compact_t2
    {T : Type*} [TopologicalSpace T] [T2Space T]
    (op : T → T → T)
    (hop_assoc : ∀ x y z : T, op (op x y) z = op x (op y z))
    (hop_cont : ∀ q : T, Continuous fun p : T => op p q)
    {K : Set T} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_sub : ∀ x ∈ K, ∀ y ∈ K, op x y ∈ K) :
    ∃ p ∈ K, op p p = p := by
  let ℱ : Set (Set T) :=
    {C : Set T | C ⊆ K ∧ C.Nonempty ∧ IsClosed C ∧ ∀ x ∈ C, ∀ y ∈ C, op x y ∈ C}
  have hK_in : K ∈ ℱ := ⟨Subset.rfl, hK_ne, hK_compact.isClosed, hK_sub⟩
  have hzorn : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ ℱ, ∀ s ∈ c, lb ⊆ s := by
    rintro c hc_sub hc_chain ⟨s₀, hs₀⟩
    exact ⟨⋂₀ c, ⟨(sInter_subset_of_mem hs₀).trans (hc_sub hs₀).1,
      nonempty_sInter_of_chain_compact hK_ne hK_compact (fun s hs => (hc_sub hs).1)
        (fun s hs => (hc_sub hs).2.1) (fun s hs => (hc_sub hs).2.2.1) hc_chain,
      isClosed_sInter fun s hs => (hc_sub hs).2.2.1,
      fun x hx y hy s hs => (hc_sub hs).2.2.2 x (hx s hs) y (hy s hs)⟩,
      fun s hs => sInter_subset_of_mem hs⟩
  obtain ⟨M, _, hM_min⟩ := zorn_superset_nonempty ℱ hzorn K hK_in
  obtain ⟨hM_subK, ⟨p, hpM⟩, hM_closed, hM_mul⟩ := hM_min.prop
  let Mp : Set T := (fun q => op q p) '' M
  have hMp_sub_M : Mp ⊆ M := by rintro _ ⟨q, hqM, rfl⟩; exact hM_mul q hqM p hpM
  have hMp_in : Mp ∈ ℱ := ⟨hMp_sub_M.trans hM_subK, ⟨op p p, p, hpM, rfl⟩,
    ((hK_compact.of_isClosed_subset hM_closed hM_subK).image (hop_cont p)).isClosed, by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    exact ⟨op (op q₁ p) q₂, hM_mul _ (hM_mul q₁ hq₁ p hpM) q₂ hq₂, by simp only [hop_assoc]⟩⟩
  obtain ⟨q₀, hq₀M, hq₀p⟩ := (hM_min.le_of_le hMp_in hMp_sub_M) hpM
  let M' : Set T := {q ∈ M | op q p = p}
  have hM'_sub : M' ⊆ M := fun _ h => h.1
  have hM'_in : M' ∈ ℱ := ⟨hM'_sub.trans hM_subK, ⟨q₀, hq₀M, hq₀p⟩,
    hM_closed.inter (isClosed_singleton.preimage (hop_cont p)),
    fun x hx y hy => ⟨hM_mul x hx.1 y hy.1, by rw [hop_assoc, hy.2, hx.2]⟩⟩
  exact ⟨p, hM_subK hpM, ((hM_min.le_of_le hM'_in hM'_sub) hpM).2⟩

/-- **Ellis–Numakura Lemma for Ultrafilters**: every nonempty compact subsemigroup `K` of
`Ultrafilter S` under `ultrafilterConv` contains an idempotent ultrafilter. -/
theorem ellisNumakura_exists_idempotent {S : Type*} [AddSemigroup S]
    {K : Set (Ultrafilter S)} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_sub : ∀ p ∈ K, ∀ q ∈ K, ultrafilterConv p q ∈ K) :
    ∃ p ∈ K, IsIdempotentUltrafilter p := by
  obtain ⟨p, hpK, hpp⟩ := ellisNumakura_exists_idempotent_compact_t2
    ultrafilterConv ultrafilterConv_assoc continuous_ultrafilterConv_left
    hK_ne hK_compact hK_sub
  exact ⟨p, hpK, hpp⟩

/-- Every nonempty additive semigroup admits at least one idempotent ultrafilter. -/
theorem exists_idempotentUltrafilter (S : Type*) [AddSemigroup S] [Nonempty S] :
    ∃ p : Ultrafilter S, IsIdempotentUltrafilter p := by
  obtain ⟨p, _, hp⟩ := ellisNumakura_exists_idempotent (K := (univ : Set (Ultrafilter S)))
    univ_nonempty isCompact_univ (fun _ _ _ _ => mem_univ _)
  exact ⟨p, hp⟩

private theorem Ici_mem_of_isIdempotentUltrafilter_pnat {p : Ultrafilter ℕ+}
    (hp : IsIdempotentUltrafilter p) (k : ℕ+) :
    {n : ℕ+ | k ≤ n} ∈ p := by
  induction k using PNat.recOn with
  | one => exact mem_of_superset univ_mem fun n _ => n.2
  | succ k ih =>
    rw [isIdempotentUltrafilter_iff] at hp
    rw [← hp, mem_ultrafilterConv_iff]
    refine mem_of_superset univ_mem fun x _ => mem_of_superset ih fun y hy => ?_
    change (k : ℕ) + 1 ≤ (x : ℕ) + (y : ℕ)
    have hx : 1 ≤ (x : ℕ) := x.2
    have hy' : (k : ℕ) ≤ (y : ℕ) := hy
    omega

/-- Every idempotent ultrafilter on `ℕ+` is nonprincipal and contains every cofinite tail
`{n : ℕ+ | N < n}`. -/
theorem isIdempotentUltrafilter_nonprincipal_pnat {p : Ultrafilter ℕ+}
    (hp : IsIdempotentUltrafilter p) :
    (∀ n : ℕ+, p ≠ pure n) ∧ ∀ N : ℕ+, {n : ℕ+ | N < n} ∈ p := by
  have htail : ∀ N : ℕ+, {n : ℕ+ | N < n} ∈ p := fun N => by
    convert Ici_mem_of_isIdempotentUltrafilter_pnat hp (N + 1) using 1
    ext n; change (N : ℕ) < (n : ℕ) ↔ (N : ℕ) + 1 ≤ (n : ℕ); omega
  exact ⟨fun n hpn => lt_irrefl n (hpn ▸ htail n : {m : ℕ+ | n < m} ∈ (pure n : Ultrafilter ℕ+)),
    htail⟩

/-- Positive witness: there exists a nonprincipal idempotent ultrafilter on `ℕ+` containing every
cofinite tail `{n : ℕ+ | N < n}`. -/
theorem exists_nonprincipal_idempotentUltrafilter_pnat :
    ∃ p : Ultrafilter ℕ+,
      IsIdempotentUltrafilter p ∧ (∀ n : ℕ+, p ≠ pure n) ∧ ∀ N : ℕ+, {n : ℕ+ | N < n} ∈ p := by
  obtain ⟨p, hp⟩ := exists_idempotentUltrafilter ℕ+
  exact ⟨p, hp, isIdempotentUltrafilter_nonprincipal_pnat hp⟩

/-- Positive witness: the principal ultrafilter `pure 0` on `ℕ` is idempotent. -/
theorem isIdempotentUltrafilter_pure_zero_nat :
    IsIdempotentUltrafilter (pure 0 : Ultrafilter ℕ) := by
  rw [isIdempotentUltrafilter_pure_iff]

/-- Negative witness: no principal ultrafilter `pure n` on `ℕ+` is idempotent. -/
theorem not_isIdempotentUltrafilter_pure_pnat (n : ℕ+) :
    ¬ IsIdempotentUltrafilter (pure n) := by
  rw [isIdempotentUltrafilter_pure_iff]
  intro h
  have hcoe : (n : ℕ) + (n : ℕ) = (n : ℕ) := congrArg PNat.val h
  have hpos : 0 < (n : ℕ) := n.2
  omega

/-! ### Section 3: Ordered Finite Sums, IP-Sets, and Galvin–Glazer Proof of Hindman's Theorem -/

private theorem sort_ne_nil_of_nonempty {F : Finset ℕ} (hF : F.Nonempty) :
    F.sort (· ≤ ·) ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, Finset.length_sort]
  exact hF.card_pos

/-- Ordered sum of `x : ℕ → S` over a nonempty finite index set `F : Finset ℕ`, summing elements
in strictly increasing index order without requiring a zero element in `S`. -/
def orderedFinsetSum {S : Type*} [AddSemigroup S] (x : ℕ → S) (F : Finset ℕ)
    (hF : F.Nonempty) : S :=
  ((F.sort (· ≤ ·)).tail.map x).foldl (· + ·)
    (x ((F.sort (· ≤ ·)).head (sort_ne_nil_of_nonempty hF)))

/-- Definitional unfolding of `orderedFinsetSum`. -/
theorem orderedFinsetSum_def {S : Type*} [AddSemigroup S] (x : ℕ → S) (F : Finset ℕ)
    (hF : F.Nonempty) :
    orderedFinsetSum x F hF =
      ((F.sort (· ≤ ·)).tail.map x).foldl (· + ·)
        (x ((F.sort (· ≤ ·)).head (by
          rw [← List.length_pos_iff_ne_nil, Finset.length_sort]
          exact hF.card_pos))) := by
  delta orderedFinsetSum
  rfl

private theorem list_foldl_add_init {S : Type*} [AddSemigroup S]
    (t : List S) (init a : S) :
    t.foldl (· + ·) (init + a) = init + t.foldl (· + ·) a := by
  induction t generalizing init a with
  | nil => rfl
  | cons b t ih => simp only [List.foldl_cons, add_assoc, ih]

private theorem list_foldl_append_cons {S : Type*} [AddSemigroup S] (x : ℕ → S)
    (a₁ : ℕ) (t₁ : List ℕ) (a₂ : ℕ) (t₂ : List ℕ) :
    ((t₁ ++ a₂ :: t₂).map x).foldl (· + ·) (x a₁) =
      (t₁.map x).foldl (· + ·) (x a₁) + (t₂.map x).foldl (· + ·) (x a₂) := by
  rw [List.map_append, List.map_cons, List.foldl_append, List.foldl_cons]
  exact list_foldl_add_init (t₂.map x) ((t₁.map x).foldl (· + ·) (x a₁)) (x a₂)

private theorem list_foldl_map_hom {S T : Type*} [AddSemigroup S] [AddSemigroup T]
    (f : S → T) (hf : ∀ a b, f (a + b) = f a + f b) (t : List S) (a : S) :
    f (t.foldl (· + ·) a) = (t.map f).foldl (· + ·) (f a) := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    rw [List.foldl_cons, ih (a + b), hf a b, List.map_cons, List.foldl_cons]

private theorem list_foldl_eq_add_sum {S : Type*} [AddCommMonoid S] (t : List S) (a : S) :
    t.foldl (· + ·) a = a + t.sum := by
  induction t generalizing a with
  | nil =>
    rw [List.foldl_nil, List.sum_nil, add_zero]
  | cons b t ih =>
    rw [List.foldl_cons, List.sum_cons, ih, add_assoc]

/-- On a singleton `{i}`, `orderedFinsetSum x {i} _` evaluates to `x i`. -/
@[simp, grind =]
theorem orderedFinsetSum_singleton {S : Type*} [AddSemigroup S] (x : ℕ → S) (i : ℕ) :
    orderedFinsetSum x {i} (Finset.singleton_nonempty i) = x i := by
  have hs : ({i} : Finset ℕ).sort (· ≤ ·) = [i] := Finset.sort_singleton (· ≤ ·) i
  unfold orderedFinsetSum
  simp [hs]

private theorem sort_union_of_lt {F G : Finset ℕ} (hlt : ∀ i ∈ F, ∀ j ∈ G, i < j) :
    (F ∪ G).sort (· ≤ ·) = F.sort (· ≤ ·) ++ G.sort (· ≤ ·) := by
  have hl₂ : (F.sort (· ≤ ·) ++ G.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_append.2 ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb =>
      (hlt a ((F.mem_sort _).1 ha) b ((G.mem_sort _).1 hb)).le⟩
  have hnd₂ : (F.sort (· ≤ ·) ++ G.sort (· ≤ ·)).Nodup :=
    List.nodup_append.2 ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb hab =>
      Nat.lt_irrefl a (hlt a ((F.mem_sort _).1 ha) a (hab ▸ (G.mem_sort _).1 hb))⟩
  have hperm : List.Perm ((F ∪ G).sort (· ≤ ·)) (F.sort (· ≤ ·) ++ G.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd₂).2 fun a => by
      simp only [Finset.mem_sort, List.mem_append, Finset.mem_union]
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba)
    (Finset.pairwise_sort _ _) hl₂

/-- Congruence lemma for `orderedFinsetSum` when index sets agree and sequences agree on `F`. -/
theorem orderedFinsetSum_congr {S : Type*} [AddSemigroup S] {x y : ℕ → S}
    {F G : Finset ℕ} (hFG : F = G) (hxy : ∀ i ∈ F, x i = y i)
    (hF : F.Nonempty) (hG : G.Nonempty) :
    orderedFinsetSum x F hF = orderedFinsetSum y G hG := by
  subst hFG
  unfold orderedFinsetSum
  have hne := sort_ne_nil_of_nonempty hF
  have hhead : x ((F.sort (· ≤ ·)).head hne) = y ((F.sort (· ≤ ·)).head hne) :=
    hxy _ ((F.mem_sort (· ≤ ·)).1 (List.head_mem hne))
  have hmap : (F.sort (· ≤ ·)).tail.map x = (F.sort (· ≤ ·)).tail.map y :=
    List.map_congr_left fun i hi => hxy i ((F.mem_sort (· ≤ ·)).1 (List.mem_of_mem_tail hi))
  rw [hhead, hmap]

private theorem orderedFinsetSum_of_sort_eq_cons {S : Type*} [AddSemigroup S]
    (x : ℕ → S) {F : Finset ℕ} (hF : F.Nonempty) {a : ℕ} {t : List ℕ}
    (ht : F.sort (· ≤ ·) = a :: t) :
    orderedFinsetSum x F hF = (t.map x).foldl (· + ·) (x a) := by
  unfold orderedFinsetSum
  have hhead : (F.sort (· ≤ ·)).head (sort_ne_nil_of_nonempty hF) = a := by simp [ht]
  have htail : (F.sort (· ≤ ·)).tail = t := by simp [ht]
  rw [hhead, htail]

/-- Ordered finite sum splits additively over a disjoint union `F ∪ G` whenever every index
in `F` is strictly less than every index in `G`. -/
theorem orderedFinsetSum_union_of_lt {S : Type*} [AddSemigroup S] (x : ℕ → S)
    {F G : Finset ℕ} (hF : F.Nonempty) (hG : G.Nonempty)
    (hlt : ∀ i ∈ F, ∀ j ∈ G, i < j) :
    orderedFinsetSum x (F ∪ G)
        (hF.mono (Finset.subset_union_left (s₁ := F) (s₂ := G))) =
      orderedFinsetSum x F hF + orderedFinsetSum x G hG := by
  obtain ⟨a₁, t₁, h₁⟩ := List.exists_cons_of_ne_nil (sort_ne_nil_of_nonempty hF)
  obtain ⟨a₂, t₂, h₂⟩ := List.exists_cons_of_ne_nil (sort_ne_nil_of_nonempty hG)
  have h₁₂ : (F ∪ G).sort (· ≤ ·) = a₁ :: (t₁ ++ a₂ :: t₂) := by
    rw [sort_union_of_lt hlt, h₁, h₂, List.cons_append]
  rw [orderedFinsetSum_of_sort_eq_cons x hF h₁, orderedFinsetSum_of_sort_eq_cons x hG h₂,
    orderedFinsetSum_of_sort_eq_cons x _ h₁₂]
  exact list_foldl_append_cons x a₁ t₁ a₂ t₂

/-- Inserting an index `i` strictly smaller than all elements of `F` prepends `x i` to the
ordered finite sum. -/
theorem orderedFinsetSum_insert_of_lt {S : Type*} [AddSemigroup S] (x : ℕ → S)
    {i : ℕ} {F : Finset ℕ} (hF : F.Nonempty) (hlt : ∀ j ∈ F, i < j) :
    orderedFinsetSum x (insert i F) (Finset.insert_nonempty i F) =
      x i + orderedFinsetSum x F hF := by
  have h := orderedFinsetSum_union_of_lt x (Finset.singleton_nonempty i) hF
    (fun a ha b hb => (Finset.mem_singleton.1 ha) ▸ hlt b hb)
  rw [orderedFinsetSum_singleton] at h
  exact (orderedFinsetSum_congr (Finset.singleton_union (x := i) (s := F)).symm
    (fun _ _ => rfl) (Finset.insert_nonempty i F)
    ((Finset.singleton_nonempty i).mono Finset.subset_union_left)).trans h

/-- Functoriality of `orderedFinsetSum` under any additive homomorphism. -/
theorem map_orderedFinsetSum {S T : Type*} [AddSemigroup S] [AddSemigroup T]
    (f : S → T) (hf : ∀ a b, f (a + b) = f a + f b)
    (x : ℕ → S) (F : Finset ℕ) (hF : F.Nonempty) :
    f (orderedFinsetSum x F hF) = orderedFinsetSum (f ∘ x) F hF := by
  unfold orderedFinsetSum
  rw [list_foldl_map_hom f hf, List.map_map]
  rfl

/-- On any additive commutative monoid, `orderedFinsetSum` coincides with `Finset.sum`. -/
theorem orderedFinsetSum_eq_sum {S : Type*} [AddCommMonoid S]
    (x : ℕ → S) (F : Finset ℕ) (hF : F.Nonempty) :
    orderedFinsetSum x F hF = ∑ i ∈ F, x i := by
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (sort_ne_nil_of_nonempty hF)
  rw [orderedFinsetSum_of_sort_eq_cons x hF ht, list_foldl_eq_add_sum]
  have hsum_list : x a + (t.map x).sum = ((F.sort (· ≤ ·)).map x).sum := by
    rw [ht, List.map_cons, List.sum_cons]
  rw [hsum_list, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- Coercion of an ordered finite sum in `ℕ+` to `ℕ` equals the standard finite sum of coercions. -/
theorem coe_orderedFinsetSum_pnat (x : ℕ → ℕ+) (F : Finset ℕ) (hF : F.Nonempty) :
    ((orderedFinsetSum x F hF : ℕ+) : ℕ) = ∑ i ∈ F, (x i : ℕ) := by
  rw [map_orderedFinsetSum PNat.val (fun _ _ => rfl) x F hF]
  exact orderedFinsetSum_eq_sum (fun i => (x i : ℕ)) F hF

/-- The set of all nonempty ordered finite sums of a sequence `x : ℕ → S`. -/
def FiniteNonemptySums {S : Type*} [AddSemigroup S] (x : ℕ → S) : Set S :=
  {s : S | ∃ (F : Finset ℕ) (hF : F.Nonempty), orderedFinsetSum x F hF = s}

/-- Definitional unfolding of `FiniteNonemptySums`. -/
theorem finiteNonemptySums_def {S : Type*} [AddSemigroup S] (x : ℕ → S) :
    FiniteNonemptySums x =
      {s : S | ∃ (F : Finset ℕ) (hF : F.Nonempty), orderedFinsetSum x F hF = s} := by
  ext s; rfl

/-- Membership characterization for `FiniteNonemptySums`. -/
@[grind =]
theorem mem_finiteNonemptySums_iff {S : Type*} [AddSemigroup S] {x : ℕ → S} {s : S} :
    s ∈ FiniteNonemptySums x ↔
      ∃ (F : Finset ℕ) (hF : F.Nonempty), orderedFinsetSum x F hF = s :=
  Iff.rfl

/-- Membership characterization for `FiniteNonemptySums` in `ℕ+` using natural-number sums. -/
theorem mem_finiteNonemptySums_pnat_iff {x : ℕ → ℕ+} {s : ℕ+} :
    s ∈ FiniteNonemptySums x ↔
      ∃ (F : Finset ℕ), F.Nonempty ∧ ∑ i ∈ F, (x i : ℕ) = (s : ℕ) := by
  rw [mem_finiteNonemptySums_iff]
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, (coe_orderedFinsetSum_pnat x F hF).symm⟩
  · rintro ⟨F, hF, hs⟩
    refine ⟨F, hF, PNat.eq ?_⟩
    rw [coe_orderedFinsetSum_pnat, hs]

/-- Every term `x n` belongs to `FiniteNonemptySums x`. -/
theorem apply_mem_finiteNonemptySums {S : Type*} [AddSemigroup S] (x : ℕ → S) (n : ℕ) :
    x n ∈ FiniteNonemptySums x :=
  ⟨{n}, Finset.singleton_nonempty n, orderedFinsetSum_singleton x n⟩

/-- The set of nonempty finite sums of any sequence is nonempty. -/
theorem finiteNonemptySums_nonempty {S : Type*} [AddSemigroup S] (x : ℕ → S) :
    (FiniteNonemptySums x).Nonempty :=
  ⟨x 0, apply_mem_finiteNonemptySums x 0⟩

private theorem orderedFinsetSum_image_add {S : Type*} [AddSemigroup S]
    (x : ℕ → S) (n : ℕ) (F : Finset ℕ) (hF : F.Nonempty) :
    orderedFinsetSum x (F.image (· + n)) (hF.image (· + n)) =
      orderedFinsetSum (fun k => x (k + n)) F hF := by
  have hsort : (F.image (· + n)).sort (· ≤ ·) = (F.sort (· ≤ ·)).map (· + n) := by
    have hl₁ : ((F.image (· + n)).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hl₂ : ((F.sort (· ≤ ·)).map (· + n)).Pairwise (· ≤ ·) :=
      (Finset.pairwise_sort _ _).map (· + n) (fun a b h => Nat.add_le_add_right h n)
    have hperm : List.Perm ((F.image (· + n)).sort (· ≤ ·))
        ((F.sort (· ≤ ·)).map (· + n)) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sort_eq,
        Finset.image_val_of_injOn (fun a _ b _ h => Nat.add_right_cancel h)]
    exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba) hl₁ hl₂
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (sort_ne_nil_of_nonempty hF)
  have ht₁ : (F.image (· + n)).sort (· ≤ ·) = (a + n) :: t.map (· + n) := by
    rw [hsort, ht, List.map_cons]
  rw [orderedFinsetSum_of_sort_eq_cons x (hF.image (· + n)) ht₁,
    orderedFinsetSum_of_sort_eq_cons (fun k => x (k + n)) hF ht, List.map_map]
  rfl

/-- Shifting a sequence by `n` produces a subset of `FiniteNonemptySums x`. -/
theorem finiteNonemptySums_drop_subset {S : Type*} [AddSemigroup S] (x : ℕ → S) (n : ℕ) :
    FiniteNonemptySums (fun k => x (k + n)) ⊆ FiniteNonemptySums x := by
  rintro s ⟨F, hF, rfl⟩
  exact ⟨F.image (· + n), hF.image (· + n), orderedFinsetSum_image_add x n F hF⟩

/-- Functoriality of `FiniteNonemptySums` under any additive homomorphism. -/
theorem finiteNonemptySums_map {S T : Type*} [AddSemigroup S] [AddSemigroup T]
    (f : S → T) (hf : ∀ a b, f (a + b) = f a + f b) (x : ℕ → S) :
    FiniteNonemptySums (f ∘ x) = f '' FiniteNonemptySums x := by
  ext t
  simp only [mem_finiteNonemptySums_iff, mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨orderedFinsetSum x F hF, ⟨F, hF, rfl⟩, map_orderedFinsetSum f hf x F hF⟩
  · rintro ⟨s, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨F, hF, (map_orderedFinsetSum f hf x F hF).symm⟩

/-- A subset `A` of an additive semigroup `S` is an IP-set if it contains all nonempty finite
sums of some infinite sequence `x : ℕ → S`. -/
def IsIPSet {S : Type*} [AddSemigroup S] (A : Set S) : Prop :=
  ∃ x : ℕ → S, FiniteNonemptySums x ⊆ A

/-- Definitional unfolding of `IsIPSet`. -/
theorem isIPSet_def {S : Type*} [AddSemigroup S] (A : Set S) :
    IsIPSet A = ∃ x : ℕ → S, FiniteNonemptySums x ⊆ A := by
  delta IsIPSet
  rfl

/-- Membership characterization for IP-sets. -/
@[grind =]
theorem isIPSet_iff {S : Type*} [AddSemigroup S] {A : Set S} :
    IsIPSet A ↔ ∃ x : ℕ → S, FiniteNonemptySums x ⊆ A :=
  Iff.rfl

/-- Monotonicity of `IsIPSet` under set inclusion. -/
theorem IsIPSet.mono {S : Type*} [AddSemigroup S] {A B : Set S}
    (hA : IsIPSet A) (hAB : A ⊆ B) : IsIPSet B :=
  let ⟨x, hx⟩ := hA
  ⟨x, hx.trans hAB⟩

/-- Every IP-set is nonempty. -/
theorem IsIPSet.nonempty {S : Type*} [AddSemigroup S] {A : Set S} (hA : IsIPSet A) :
    A.Nonempty :=
  let ⟨x, hx⟩ := hA
  ⟨x 0, hx (apply_mem_finiteNonemptySums x 0)⟩

/-- In any nonempty additive semigroup, `Set.univ` is an IP-set. -/
theorem isIPSet_univ (S : Type*) [AddSemigroup S] [Nonempty S] :
    IsIPSet (univ : Set S) :=
  ⟨fun _ => Classical.arbitrary S, subset_univ _⟩

/-- The empty set is never an IP-set. -/
theorem not_isIPSet_empty (S : Type*) [AddSemigroup S] :
    ¬ IsIPSet (∅ : Set S) :=
  fun h => h.nonempty.ne_empty rfl

/-- The image of an IP-set under an additive homomorphism is an IP-set. -/
theorem IsIPSet.image {S T : Type*} [AddSemigroup S] [AddSemigroup T] {A : Set S}
    (hA : IsIPSet A) (f : S → T) (hf : ∀ a b, f (a + b) = f a + f b) :
    IsIPSet (f '' A) := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨f ∘ x, ?_⟩
  rw [finiteNonemptySums_map f hf x]
  exact image_mono hx

/-- **Galvin–Glazer Tail Subsemigroup Lemma**: for every sequence `x : ℕ → S` in an additive
semigroup, there exists an idempotent ultrafilter `p` containing `FiniteNonemptySums (x ∘ (· + n))`
for every `n : ℕ`. -/
theorem exists_idempotentUltrafilter_tail_finiteNonemptySums {S : Type*} [AddSemigroup S]
    (x : ℕ → S) :
    ∃ p : Ultrafilter S, IsIdempotentUltrafilter p ∧
      ∀ n : ℕ, FiniteNonemptySums (fun k => x (k + n)) ∈ p := by
  let T : ℕ → Set S := fun n => FiniteNonemptySums (fun k => x (k + n))
  let K : Set (Ultrafilter S) := ⋂ n : ℕ, {p : Ultrafilter S | T n ∈ p}
  have hT_anti : Antitone T := fun m n hmn => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    simpa only [T, Nat.add_assoc, Nat.add_comm d m] using
      finiteNonemptySums_drop_subset (fun k => x (k + m)) d
  have hK_ne : K.Nonempty := by
    have hf_dir : Directed (· ≥ ·) fun n : ℕ => principal (T n) := fun m n =>
      ⟨max m n, principal_mono.2 (hT_anti (le_max_left m n)),
        principal_mono.2 (hT_anti (le_max_right m n))⟩
    have hf_neBot : NeBot (⨅ n : ℕ, principal (T n)) :=
      (iInf_neBot_iff_of_directed' hf_dir).2 fun n =>
        principal_neBot_iff.2 (finiteNonemptySums_nonempty _)
    obtain ⟨p, hp⟩ := Ultrafilter.exists_le (⨅ n : ℕ, principal (T n))
    refine ⟨p, mem_iInter.2 fun n => hp (mem_iInf_of_mem n (mem_principal_self (T n)))⟩
  have hK_sub : ∀ p ∈ K, ∀ q ∈ K, ultrafilterConv p q ∈ K := by
    intro p hpK q hqK
    rw [mem_iInter] at hpK hqK ⊢
    intro n
    change T n ∈ ultrafilterConv p q
    rw [mem_ultrafilterConv_iff]
    refine mem_of_superset (hpK n) ?_
    rintro a ⟨F, hF, rfl⟩
    let m : ℕ := F.max' hF + 1
    refine mem_of_superset (hqK (n + m)) ?_
    rintro b ⟨G, hG, rfl⟩
    let G' : Finset ℕ := G.image (· + m)
    have hlt : ∀ i ∈ F, ∀ j ∈ G', i < j := fun i hi j hj => by
      obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.1 hj
      have himax : i ≤ F.max' hF := F.le_max' i hi
      omega
    have himg : orderedFinsetSum (fun k => x (k + n)) G' (hG.image (· + m)) =
        orderedFinsetSum (fun k => x (k + (n + m))) G hG := by
      rw [orderedFinsetSum_image_add]
      refine orderedFinsetSum_congr rfl (fun k _ => ?_) hG hG
      have hkm : k + m + n = k + (n + m) := by omega
      rw [hkm]
    change orderedFinsetSum (fun k => x (k + n)) F hF +
      orderedFinsetSum (fun k => x (k + (n + m))) G hG ∈ T n
    rw [← himg, ← orderedFinsetSum_union_of_lt (fun k => x (k + n)) hF (hG.image (· + m)) hlt]
    exact ⟨F ∪ G', hF.mono (Finset.subset_union_left (s₁ := F) (s₂ := G')), rfl⟩
  obtain ⟨p, hpK, hp_idem⟩ := ellisNumakura_exists_idempotent hK_ne
    (isClosed_iInter fun n => ultrafilter_isClosed_basic (T n)).isCompact hK_sub
  exact ⟨p, hp_idem, mem_iInter.1 hpK⟩

private noncomputable def extendPrefix {S : Type*} (a₀ : S) (n : ℕ) (prev : Fin n → S) :
    ℕ → S :=
  fun k => if hk : k < n then prev ⟨k, hk⟩ else a₀

private structure ExtractionState {S : Type*} [Add S] (p : Ultrafilter S) (A : Set S)
    (step : ∀ n : ℕ, (Fin n → S) → Set S) (n : ℕ) where
  seq : Fin n → S
  sets : Fin (n + 1) → Set S
  sets_zero : sets 0 = A
  sets_mem : ∀ k : Fin (n + 1), sets k ∈ p
  sets_sub : ∀ k : Fin n,
    sets k.succ ⊆ sets k.castSucc ∩ step k.1 (fun j : Fin k.1 => seq ⟨j.1, lt_trans j.2 k.2⟩)
  seq_mem : ∀ k : Fin n,
    seq k ∈ sets k.castSucc ∩ step k.1 (fun j : Fin k.1 => seq ⟨j.1, lt_trans j.2 k.2⟩)
  add_mem : ∀ k : Fin n, ∀ b ∈ sets k.succ,
    seq k + b ∈ sets k.castSucc ∩ step k.1 (fun j : Fin k.1 => seq ⟨j.1, lt_trans j.2 k.2⟩)

private theorem sum_mem_of_extractionState {S : Type*} [AddSemigroup S]
    {p : Ultrafilter S} {A : Set S} (a₀ : S)
    {step : ∀ n : ℕ, (Fin n → S) → Set S} {n : ℕ} (st : ExtractionState p A step n)
    (m : ℕ) (hm : m ≤ n) (F : Finset ℕ) (hF : F.Nonempty) (hsub : F ⊆ Finset.range n)
    (hge : ∀ i ∈ F, m ≤ i) :
    orderedFinsetSum (extendPrefix a₀ n st.seq) F hF ∈
      st.sets ⟨m, Nat.lt_succ_of_le hm⟩ ∩
        step m (fun j : Fin m => st.seq ⟨j.1, lt_of_lt_of_le j.2 hm⟩) := by
  have hmono : ∀ a b : ℕ, ∀ ha : a ≤ n, ∀ hb : b ≤ n, a ≤ b →
      st.sets ⟨b, Nat.lt_succ_of_le hb⟩ ∩
        step b (fun j : Fin b => st.seq ⟨j.1, lt_of_lt_of_le j.2 hb⟩) ⊆
      st.sets ⟨a, Nat.lt_succ_of_le ha⟩ ∩
        step a (fun j : Fin a => st.seq ⟨j.1, lt_of_lt_of_le j.2 ha⟩) := by
    intro a b ha hb hab
    induction b generalizing a with
    | zero => obtain rfl : a = 0 := Nat.le_zero.1 hab; exact Subset.rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hab'
      · exact Subset.rfl
      · exact Subset.trans (fun y hy => st.sets_sub ⟨b, hb⟩ hy.1)
          (ih a ha (Nat.le_of_lt hb) (Nat.lt_succ_iff.1 hab'))
  induction hcard : F.card using Nat.strong_induction_on generalizing m F with
  | ind c ih =>
    let i₀ : ℕ := F.min' hF
    have hi₀_mem : i₀ ∈ F := Finset.min'_mem F hF
    have hi₀_lt : i₀ < n := Finset.mem_range.1 (hsub hi₀_mem)
    have hsub_good := hmono m i₀ hm (Nat.le_of_lt hi₀_lt) (hge i₀ hi₀_mem)
    rcases (F.erase i₀).eq_empty_or_nonempty with h_empty | hF'
    · have hsing : F = {i₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi₀_mem, fun z hz =>
        by_contra fun hne => by
          have hz' := Finset.mem_erase.2 ⟨hne, hz⟩
          rw [h_empty] at hz'; exact Finset.notMem_empty z hz'⟩
      have hsum_eq : orderedFinsetSum (extendPrefix a₀ n st.seq) F hF = st.seq ⟨i₀, hi₀_lt⟩ := by
        rw [orderedFinsetSum_congr hsing (fun _ _ => rfl) hF (Finset.singleton_nonempty i₀),
          orderedFinsetSum_singleton, extendPrefix, dite_eq_left hi₀_lt]
      rw [hsum_eq]; exact hsub_good (st.seq_mem ⟨i₀, hi₀_lt⟩)
    · have hlt_F' : ∀ j ∈ F.erase i₀, i₀ < j := fun j hj =>
        lt_of_le_of_ne (Finset.min'_le F j (Finset.mem_erase.1 hj).2)
          (Ne.symm (Finset.mem_erase.1 hj).1)
      have ih_F' := ih (F.erase i₀).card (hcard ▸ Finset.card_erase_lt_of_mem hi₀_mem)
        (i₀ + 1) hi₀_lt (F.erase i₀) hF' ((Finset.erase_subset i₀ F).trans hsub)
        (fun j hj => hlt_F' j hj) rfl
      have hsum_ins : orderedFinsetSum (extendPrefix a₀ n st.seq) F hF =
          st.seq ⟨i₀, hi₀_lt⟩ + orderedFinsetSum (extendPrefix a₀ n st.seq) (F.erase i₀) hF' := by
        rw [← orderedFinsetSum_congr (Finset.insert_erase hi₀_mem) (fun _ _ => rfl)
          (Finset.insert_nonempty i₀ (F.erase i₀)) hF,
          orderedFinsetSum_insert_of_lt _ hF' hlt_F', extendPrefix, dite_eq_left hi₀_lt]
      rw [hsum_ins]; exact hsub_good (st.add_mem ⟨i₀, hi₀_lt⟩ _ ih_F'.1)

private def snocSeq {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i => if h : i.1 < n then f ⟨i.1, h⟩ else x

private theorem snocSeq_lt {α : Type*} {n : ℕ} (f : Fin n → α) (x : α)
    (i : Fin (n + 1)) (hi : i.1 < n) : snocSeq f x i = f ⟨i.1, hi⟩ := dite_eq_left hi

private theorem snocSeq_self {α : Type*} {n : ℕ} (f : Fin n → α) (x : α)
    (i : Fin (n + 1)) (hi : ¬ i.1 < n) : snocSeq f x i = x := dite_eq_right hi

private noncomputable def buildExtractionState {S : Type*} [AddSemigroup S]
    {p : Ultrafilter S} (hp : IsIdempotentUltrafilter p)
    {A : Set S} (hA : A ∈ p) (a₀ : S)
    (step : ∀ n : ℕ, (Fin n → S) → Set S)
    (hstep_mem : ∀ (n : ℕ) (prev : Fin n → S),
      (∀ (F : Finset ℕ) (hF : F.Nonempty), F ⊆ Finset.range n →
        orderedFinsetSum (extendPrefix a₀ n prev) F hF ∈ A) →
      step n prev ∈ p) :
    ∀ n : ℕ, ExtractionState p A step n
  | 0 => ⟨Fin.elim0, fun _ => A, rfl, fun _ => hA,
      fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | n + 1 =>
    let st := buildExtractionState hp hA a₀ step hstep_mem n
    let hprefix : ∀ (F : Finset ℕ) (hF : F.Nonempty), F ⊆ Finset.range n →
        orderedFinsetSum (extendPrefix a₀ n st.seq) F hF ∈ A := fun F hF hsub => by
      have h := sum_mem_of_extractionState a₀ st 0 (Nat.zero_le n) F hF hsub
        (fun _ _ => Nat.zero_le _)
      rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0 from rfl,
        st.sets_zero] at h
      exact h.1
    let B' : Set S := st.sets ⟨n, Nat.lt_succ_self n⟩ ∩ step n st.seq
    have hB'_mem : B' ∈ p :=
      inter_mem (st.sets_mem ⟨n, Nat.lt_succ_self n⟩) (hstep_mem n st.seq hprefix)
    have hconv_mem : {a : S | {b : S | a + b ∈ B'} ∈ p} ∈ p := by
      rw [← mem_ultrafilterConv_iff, hp]; exact hB'_mem
    let hne_pair := Filter.nonempty_of_mem (inter_mem hB'_mem hconv_mem)
    let xn : S := Classical.choose hne_pair
    have hxn_spec : xn ∈ B' ∧ {b : S | xn + b ∈ B'} ∈ p := Classical.choose_spec hne_pair
    let B_next : Set S := B' ∩ {b : S | xn + b ∈ B'}
    have hB_next_mem : B_next ∈ p := inter_mem hB'_mem hxn_spec.2
    have hres_lt : ∀ (kv : ℕ) (hk : kv < n) (hkv : kv < n + 1),
        (fun j : Fin kv => snocSeq st.seq xn ⟨j.1, lt_trans j.2 hkv⟩) =
          fun j : Fin kv => st.seq ⟨j.1, lt_trans j.2 hk⟩ := fun kv hk _ => funext fun j =>
      snocSeq_lt st.seq xn ⟨j.1, Nat.lt_succ_of_lt (lt_trans j.2 hk)⟩ (lt_trans j.2 hk)
    have hres_last : ∀ (hkv : n < n + 1),
        (fun j : Fin n => snocSeq st.seq xn ⟨j.1, lt_trans j.2 hkv⟩) = st.seq := fun _ =>
      funext fun j => snocSeq_lt st.seq xn ⟨j.1, Nat.lt_succ_of_lt j.2⟩ j.2
    { seq := snocSeq st.seq xn
      sets := snocSeq st.sets B_next
      sets_zero := (snocSeq_lt st.sets B_next 0 (Nat.succ_pos n)).trans st.sets_zero
      sets_mem := fun k => by
        by_cases hk : k.1 < n + 1
        · rw [snocSeq_lt _ _ k hk]; exact st.sets_mem ⟨k.1, hk⟩
        · rw [snocSeq_self _ _ k hk]; exact hB_next_mem
      sets_sub := by
        rintro ⟨kv, hkv⟩ b hb
        by_cases hk : kv < n
        · rw [snocSeq_lt _ _ (⟨kv, hkv⟩ : Fin (n + 1)).succ (Nat.succ_lt_succ hk)] at hb
          rw [snocSeq_lt _ _ (⟨kv, hkv⟩ : Fin (n +
            1)).castSucc (Nat.lt_succ_of_lt hk), hres_lt kv hk hkv]
          exact st.sets_sub ⟨kv, hk⟩ hb
        · have hkn : kv = n := by omega
          subst kv
          rw [snocSeq_self _ _ (⟨n, hkv⟩ : Fin (n + 1)).succ (by simp)] at hb
          rw [snocSeq_lt _ _ (⟨n, hkv⟩ : Fin (n + 1)).castSucc (Nat.lt_succ_self n), hres_last hkv]
          exact hb.1
      seq_mem := by
        rintro ⟨kv, hkv⟩
        by_cases hk : kv < n
        · rw [snocSeq_lt _ _ ⟨kv, hkv⟩ hk,
            snocSeq_lt _ _ (⟨kv, hkv⟩ : Fin (n +
              1)).castSucc (Nat.lt_succ_of_lt hk), hres_lt kv hk hkv]
          exact st.seq_mem ⟨kv, hk⟩
        · have hkn : kv = n := by omega
          subst kv
          rw [snocSeq_self _ _ ⟨n, hkv⟩ hk,
            snocSeq_lt _ _ (⟨n, hkv⟩ : Fin (n + 1)).castSucc (Nat.lt_succ_self n), hres_last hkv]
          exact hxn_spec.1
      add_mem := by
        rintro ⟨kv, hkv⟩ b hb
        by_cases hk : kv < n
        · rw [snocSeq_lt _ _ (⟨kv, hkv⟩ : Fin (n + 1)).succ (Nat.succ_lt_succ hk)] at hb
          rw [snocSeq_lt _ _ ⟨kv, hkv⟩ hk,
            snocSeq_lt _ _ (⟨kv, hkv⟩ : Fin (n +
              1)).castSucc (Nat.lt_succ_of_lt hk), hres_lt kv hk hkv]
          exact st.add_mem ⟨kv, hk⟩ b hb
        · have hkn : kv = n := by omega
          subst kv
          rw [snocSeq_self _ _ (⟨n, hkv⟩ : Fin (n + 1)).succ (by simp)] at hb
          rw [snocSeq_self _ _ ⟨n, hkv⟩ hk,
            snocSeq_lt _ _ (⟨n, hkv⟩ : Fin (n + 1)).castSucc (Nat.lt_succ_self n), hres_last hkv]
          exact hb.2 }

private theorem buildState_agree {S : Type*} [AddSemigroup S]
    {p : Ultrafilter S} (hp : IsIdempotentUltrafilter p)
    {A : Set S} (hA : A ∈ p) (a₀ : S)
    (step : ∀ n : ℕ, (Fin n → S) → Set S)
    (hstep_mem : ∀ (n : ℕ) (prev : Fin n → S),
      (∀ (F : Finset ℕ) (hF : F.Nonempty), F ⊆ Finset.range n →
        orderedFinsetSum (extendPrefix a₀ n prev) F hF ∈ A) →
      step n prev ∈ p)
    (n m : ℕ) (hmn : m ≤ n) (k : ℕ) (hk : k < m) :
    (buildExtractionState hp hA a₀ step hstep_mem n).seq ⟨k, lt_of_lt_of_le hk hmn⟩ =
      (buildExtractionState hp hA a₀ step hstep_mem m).seq ⟨k, hk⟩ := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := Nat.le_zero.1 hmn; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hle := Nat.lt_succ_iff.1 hlt
      change snocSeq (buildExtractionState hp hA a₀ step hstep_mem n).seq _
        ⟨k, lt_of_lt_of_le hk hmn⟩ = _
      rw [snocSeq_lt _ _ _ (lt_of_lt_of_le hk hle)]; exact ih m hle hk

private theorem exists_idempotent_seq_with_step
    {S : Type*} [AddSemigroup S] {p : Ultrafilter S} (hp : IsIdempotentUltrafilter p)
    {A : Set S} (hA : A ∈ p) (a₀ : S)
    (step : ∀ n : ℕ, (Fin n → S) → Set S)
    (hstep_mem : ∀ (n : ℕ) (prev : Fin n → S),
      (∀ (F : Finset ℕ) (hF : F.Nonempty), F ⊆ Finset.range n →
        orderedFinsetSum (extendPrefix a₀ n prev) F hF ∈ A) →
      step n prev ∈ p) :
    ∃ x : ℕ → S,
      (∀ (F : Finset ℕ) (hF : F.Nonempty), orderedFinsetSum x F hF ∈ A) ∧
      (∀ (n : ℕ) (G : Finset ℕ) (hG : G.Nonempty), (∀ j ∈ G, n ≤ j) →
        orderedFinsetSum x G hG ∈ step n (fun k : Fin n => x k.1)) := by
  let hst := buildExtractionState hp hA a₀ step hstep_mem
  let x : ℕ → S := fun k => (hst (k + 1)).seq ⟨k, Nat.lt_succ_self k⟩
  have hx_eq : ∀ (n k : ℕ) (hk : k < n), x k = (hst n).seq ⟨k, hk⟩ := fun n k hk =>
    (buildState_agree hp hA a₀ step hstep_mem n (k + 1) hk k (Nat.lt_succ_self k)).symm
  have hcongr_aux : ∀ (N : ℕ) (S₀ : Finset ℕ) (hS₀ : S₀.Nonempty), S₀ ⊆ Finset.range N →
      orderedFinsetSum x S₀ hS₀ = orderedFinsetSum (extendPrefix a₀ N (hst N).seq) S₀ hS₀ :=
    fun N S₀ hS₀ hsub => orderedFinsetSum_congr rfl (fun i hi => by
      have hiN := Finset.mem_range.1 (hsub hi)
      rw [extendPrefix, dite_eq_left hiN]; exact hx_eq N i hiN) hS₀ hS₀
  refine ⟨x, fun F hF => ?_, fun n G hG hge => ?_⟩
  · let N := F.max' hF + 1
    have hsub : F ⊆ Finset.range N := fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (F.le_max' i hi))
    rw [hcongr_aux N F hF hsub]
    have h := sum_mem_of_extractionState a₀ (hst N) 0 (Nat.zero_le N) F hF hsub
      (fun _ _ => Nat.zero_le _)
    rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 from rfl,
      (hst N).sets_zero] at h
    exact h.1
  · let N := max n (G.max' hG + 1)
    have hnN : n ≤ N := le_max_left n _
    have hsub : G ⊆ Finset.range N := fun i hi =>
      Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_of_le (G.le_max' i hi)) (le_max_right n _))
    rw [hcongr_aux N G hG hsub]
    have h := sum_mem_of_extractionState a₀ (hst N) n hnN G hG hsub hge
    convert h.2 using 2; ext j; exact hx_eq N j.1 (lt_of_lt_of_le j.2 hnN)

/-- **Galvin–Glazer Extraction Lemma**: every member `A` of an idempotent ultrafilter `p` on an
additive semigroup contains `FiniteNonemptySums x` for some sequence `x : ℕ → S`. -/
theorem exists_finiteNonemptySums_subset_of_idempotent {S : Type*} [AddSemigroup S]
    {p : Ultrafilter S} (hp : IsIdempotentUltrafilter p) {A : Set S} (hA : A ∈ p) :
    ∃ x : ℕ → S, FiniteNonemptySums x ⊆ A := by
  obtain ⟨a₀, _⟩ := Filter.nonempty_of_mem hA
  obtain ⟨x, hx, _⟩ := exists_idempotent_seq_with_step hp hA a₀ (fun _ _ => univ)
    (fun _ _ _ => univ_mem)
  exact ⟨x, fun s ⟨F, hF, hs⟩ => hs ▸ hx F hF⟩

/-- **Strict-Monotone Extraction Lemma on `ℕ+`**: every member `A` of an idempotent ultrafilter
`p` on `ℕ+` contains `FiniteNonemptySums x` for some strictly increasing sequence `x : ℕ → ℕ+`. -/
theorem exists_strictMono_finiteNonemptySums_subset_of_idempotent_pnat
    {p : Ultrafilter ℕ+} (hp : IsIdempotentUltrafilter p) {A : Set ℕ+} (hA : A ∈ p) :
    ∃ x : ℕ → ℕ+, StrictMono x ∧ FiniteNonemptySums x ⊆ A := by
  have htail := (isIdempotentUltrafilter_nonprincipal_pnat hp).2
  let step : ∀ n : ℕ, (Fin n → ℕ+) → Set ℕ+ := fun n prev =>
    match n with
    | 0 => univ
    | m + 1 => {y : ℕ+ | prev ⟨m, Nat.lt_succ_self m⟩ < y}
  obtain ⟨x, hx_sum, hx_step⟩ := exists_idempotent_seq_with_step hp hA 1 step (by
    intro n prev _
    cases n with
    | zero => exact univ_mem
    | succ m => exact htail (prev ⟨m, Nat.lt_succ_self m⟩))
  refine ⟨x, strictMono_nat_of_lt_succ fun m => ?_, ?_⟩
  · have h := hx_step (m + 1) {m + 1} (Finset.singleton_nonempty (m + 1))
      (fun j hj => (Finset.mem_singleton.1 hj).ge)
    rw [orderedFinsetSum_singleton] at h
    exact h
  · rintro s ⟨F, hF, rfl⟩
    exact hx_sum F hF

/-- **Ultrafilter Characterization of IP-Sets**: a subset `A` of an additive semigroup `S` is an
IP-set iff it belongs to some idempotent ultrafilter on `S`. -/
theorem isIPSet_iff_exists_idempotentUltrafilter {S : Type*} [AddSemigroup S] {A : Set S} :
    IsIPSet A ↔ ∃ p : Ultrafilter S, IsIdempotentUltrafilter p ∧ A ∈ p := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp, hmem⟩ := exists_idempotentUltrafilter_tail_finiteNonemptySums x
    exact ⟨p, hp, mem_of_superset (hmem 0) hx⟩
  · rintro ⟨p, hp, hA⟩
    exact exists_finiteNonemptySums_subset_of_idempotent hp hA

private theorem exists_fiber_mem_of_finite {S κ : Type*} [Finite κ]
    (p : Ultrafilter S) (c : S → κ) : ∃ col : κ, c ⁻¹' {col} ∈ p := by
  obtain ⟨col, hcol⟩ := Ultrafilter.pure_surjective (p.map c)
  refine ⟨col, ?_⟩
  change {col} ∈ p.map c
  rw [← hcol]
  exact Ultrafilter.mem_pure.2 (mem_singleton col)

/-- **Hindman's Theorem** (general finite-type coloring version): for every finite coloring of `ℕ+`,
there exists a monochromatic strictly increasing sequence `x : ℕ → ℕ+` whose entire set of
nonempty finite sums is monochromatic. -/
theorem hindman_finiteSums_monochromatic_finite {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ (col : κ) (x : ℕ → ℕ+), StrictMono x ∧ ∀ s ∈ FiniteNonemptySums x, c s = col := by
  obtain ⟨p, hp⟩ := exists_idempotentUltrafilter ℕ+
  obtain ⟨col, hpre⟩ := exists_fiber_mem_of_finite p c
  obtain ⟨x, hx_mono, hx_sub⟩ :=
    exists_strictMono_finiteNonemptySums_subset_of_idempotent_pnat hp hpre
  exact ⟨col, x, hx_mono, fun s hs => hx_sub hs⟩

/-- **Hindman's Finite-Sums Theorem**: for every `k`-coloring `c : ℕ+ → Fin k`, there exist a
color `col : Fin k` and a strictly increasing sequence `x : ℕ → ℕ+` such that all nonempty finite
sums of `x` receive color `col`. -/
theorem hindman_finiteSums_monochromatic {k : ℕ} (c : ℕ+ → Fin k) :
    ∃ (col : Fin k) (x : ℕ → ℕ+), StrictMono x ∧ ∀ s ∈ FiniteNonemptySums x, c s = col :=
  hindman_finiteSums_monochromatic_finite c

/-- **Partition Regularity of IP-Sets**: if `A` is an IP-set in an additive semigroup `S` and
`c : S → κ` is a finite coloring, then `A ∩ c ⁻¹' {col}` is an IP-set for some color `col`. -/
theorem isIPSet_partition_regular {S κ : Type*} [AddSemigroup S] [Finite κ]
    {A : Set S} (hA : IsIPSet A) (c : S → κ) :
    ∃ col : κ, IsIPSet (A ∩ c ⁻¹' {col}) := by
  obtain ⟨p, hp, hAp⟩ := isIPSet_iff_exists_idempotentUltrafilter.1 hA
  obtain ⟨col, hpre⟩ := exists_fiber_mem_of_finite p c
  exact ⟨col, isIPSet_iff_exists_idempotentUltrafilter.2 ⟨p, hp, inter_mem hAp hpre⟩⟩

/-- **Strict-Monotone Partition Regularity of IP-Sets on `ℕ+`**: if `A : Set ℕ+` is an IP-set and
`c : ℕ+ → κ` is a finite coloring, then some color class `A ∩ c ⁻¹' {col}` contains all nonempty
finite sums of a strictly increasing sequence `x : ℕ → ℕ+`. -/
theorem isIPSet_partition_regular_pnat {κ : Type*} [Finite κ]
    {A : Set ℕ+} (hA : IsIPSet A) (c : ℕ+ → κ) :
    ∃ (col : κ) (x : ℕ → ℕ+), StrictMono x ∧ FiniteNonemptySums x ⊆ A ∩ c ⁻¹' {col} := by
  obtain ⟨p, hp, hAp⟩ := isIPSet_iff_exists_idempotentUltrafilter.1 hA
  obtain ⟨col, hpre⟩ := exists_fiber_mem_of_finite p c
  obtain ⟨x, hx_mono, hx_sub⟩ :=
    exists_strictMono_finiteNonemptySums_subset_of_idempotent_pnat hp (inter_mem hAp hpre)
  exact ⟨col, x, hx_mono, hx_sub⟩

/-! ### Section 4: Milliken–Taylor Pair Corollaries and Separation Witnesses -/

/-- The set of ordered pairs `(u, v)` of nonempty finite sums of `x : ℕ → S` where every index
contributing to `u` is strictly smaller than every index contributing to `v`. -/
def OrderedSumPairs {S : Type*} [AddSemigroup S] (x : ℕ → S) : Set (S × S) :=
  {p : S × S | ∃ (F : Finset ℕ) (hF : F.Nonempty) (G : Finset ℕ) (hG : G.Nonempty),
    (∀ i ∈ F, ∀ j ∈ G, i < j) ∧
      orderedFinsetSum x F hF = p.1 ∧ orderedFinsetSum x G hG = p.2}

/-- Definitional unfolding of `OrderedSumPairs`. -/
theorem orderedSumPairs_def {S : Type*} [AddSemigroup S] (x : ℕ → S) :
    OrderedSumPairs x =
      {p : S × S | ∃ (F : Finset ℕ) (hF : F.Nonempty) (G : Finset ℕ) (hG : G.Nonempty),
        (∀ i ∈ F, ∀ j ∈ G, i < j) ∧
          orderedFinsetSum x F hF = p.1 ∧ orderedFinsetSum x G hG = p.2} := by
  ext p
  rfl

/-- Membership characterization for `OrderedSumPairs`. -/
@[grind =]
theorem mem_orderedSumPairs_iff {S : Type*} [AddSemigroup S] {x : ℕ → S} {u v : S} :
    (u, v) ∈ OrderedSumPairs x ↔
      ∃ (F : Finset ℕ) (hF : F.Nonempty) (G : Finset ℕ) (hG : G.Nonempty),
        (∀ i ∈ F, ∀ j ∈ G, i < j) ∧
          orderedFinsetSum x F hF = u ∧ orderedFinsetSum x G hG = v :=
  Iff.rfl

/-- Every sequence `x : ℕ → S` has at least one ordered sum pair `(x 0, x 1)`. -/
theorem orderedSumPairs_nonempty {S : Type*} [AddSemigroup S] (x : ℕ → S) :
    (OrderedSumPairs x).Nonempty := by
  refine ⟨(x 0, x 1), {0}, Finset.singleton_nonempty 0, {1}, Finset.singleton_nonempty 1,
    fun i hi j hj => ?_, orderedFinsetSum_singleton x 0, orderedFinsetSum_singleton x 1⟩
  rw [Finset.mem_singleton.1 hi, Finset.mem_singleton.1 hj]
  exact Nat.zero_lt_one

private noncomputable def prefixPairTarget {S κ : Type*} [AddSemigroup S]
    (a₀ : S) (c : S × S → κ) (col : κ) (n : ℕ) (prev : Fin n → S) : Set S :=
  ⋂ F ∈ (Finset.range n).powerset,
    if hF : F.Nonempty then
      {y : S | c (orderedFinsetSum (extendPrefix a₀ n prev) F hF, y) = col}
    else univ

private theorem prefixPairTarget_mem {S κ : Type*} [AddSemigroup S]
    {p : Ultrafilter S} (a₀ : S) (c : S × S → κ) (col : κ)
    {A : Set S} (hAu : ∀ u ∈ A, {y : S | c (u, y) = col} ∈ p)
    (n : ℕ) (prev : Fin n → S)
    (hprev : ∀ (F : Finset ℕ) (hF : F.Nonempty), F ⊆ Finset.range n →
      orderedFinsetSum (extendPrefix a₀ n prev) F hF ∈ A) :
    prefixPairTarget a₀ c col n prev ∈ p := by
  refine (Filter.biInter_mem (Finset.range n).powerset.finite_toSet).2 fun F hF_pow => ?_
  by_cases hF : F.Nonempty
  · rw [dite_eq_left hF]
    exact hAu _ (hprev F hF (Finset.mem_powerset.1 hF_pow))
  · rw [dite_eq_right hF]
    exact univ_mem

private theorem mem_prefixPairTarget_apply {S κ : Type*} [AddSemigroup S]
    {a₀ : S} {c : S × S → κ} {col : κ} {n : ℕ} {prev : Fin n → S}
    {F : Finset ℕ} (hF : F.Nonempty) (hsub : F ⊆ Finset.range n)
    {y : S} (hy : y ∈ prefixPairTarget a₀ c col n prev) :
    c (orderedFinsetSum (extendPrefix a₀ n prev) F hF, y) = col := by
  have hmem := mem_iInter₂.1 hy F (Finset.mem_powerset.2 hsub)
  rw [dite_eq_left hF] at hmem
  exact hmem

private theorem orderedFinsetSum_eq_extendPrefix {S : Type*} [AddSemigroup S]
    (a₀ : S) (x : ℕ → S) {n : ℕ} {F : Finset ℕ} (hF : F.Nonempty) (hsub : F ⊆ Finset.range n) :
    orderedFinsetSum x F hF =
      orderedFinsetSum (extendPrefix a₀ n (fun k : Fin n => x k.1)) F hF := by
  refine orderedFinsetSum_congr rfl (fun i hi => ?_) hF hF
  rw [extendPrefix, dite_eq_left (Finset.mem_range.1 (hsub hi))]

private theorem exists_pair_mono_set_of_ultrafilter {S κ : Type*} [Finite κ]
    (p : Ultrafilter S) (c : S × S → κ) :
    ∃ (col : κ) (A : Set S), A ∈ p ∧ ∀ u ∈ A, {y : S | c (u, y) = col} ∈ p := by
  let f : S → κ := fun u => Classical.choose (exists_fiber_mem_of_finite p fun y => c (u, y))
  have hf : ∀ u : S, {y : S | c (u, y) = f u} ∈ p :=
    fun u => Classical.choose_spec (exists_fiber_mem_of_finite p fun y => c (u, y))
  obtain ⟨col, hA⟩ := exists_fiber_mem_of_finite p f
  refine ⟨col, f ⁻¹' {col}, hA, fun u hu => ?_⟩
  have hu' : f u = col := hu
  simpa only [hu'] using hf u

/-- **Milliken–Taylor Theorem for Ordered Pairs** (general semigroup version): for any finite
coloring `c : S × S → κ` of pairs in a nonempty additive semigroup `S`, there exist a color `col`
and a sequence `x : ℕ → S` such that `OrderedSumPairs x` is monochromatic of color `col`. -/
theorem millikenTaylor_pairs_monochromatic {S κ : Type*} [AddSemigroup S] [Nonempty S] [Finite κ]
    (c : S × S → κ) :
    ∃ (col : κ) (x : ℕ → S), ∀ p ∈ OrderedSumPairs x, c p = col := by
  obtain ⟨p, hp⟩ := exists_idempotentUltrafilter S
  obtain ⟨col, A, hA, hAu⟩ := exists_pair_mono_set_of_ultrafilter p c
  obtain ⟨a₀, _⟩ := Filter.nonempty_of_mem hA
  obtain ⟨x, _, hx_step⟩ := exists_idempotent_seq_with_step hp hA a₀
    (prefixPairTarget a₀ c col)
    (fun n prev hprev => prefixPairTarget_mem a₀ c col hAu n prev hprev)
  refine ⟨col, x, ?_⟩
  rintro ⟨u, v⟩ ⟨F, hF, G, hG, hlt, rfl, rfl⟩
  let n : ℕ := F.max' hF + 1
  have hF_sub : F ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (F.le_max' i hi))
  have hG_ge : ∀ j ∈ G, n ≤ j := fun j hj =>
    Nat.succ_le_of_lt (hlt (F.max' hF) (Finset.max'_mem F hF) j hj)
  rw [orderedFinsetSum_eq_extendPrefix a₀ x hF hF_sub]
  exact mem_prefixPairTarget_apply hF hF_sub (hx_step n G hG hG_ge)

/-- **Milliken–Taylor Theorem for Ordered Pairs on `ℕ+`**: for every `k`-coloring
`c : ℕ+ × ℕ+ → Fin k`, there exist a color `col : Fin k` and a strictly increasing sequence
`x : ℕ → ℕ+` such that all ordered sum pairs in `OrderedSumPairs x` receive color `col`. -/
theorem millikenTaylor_pairs_pnat_strictMono {k : ℕ} (c : ℕ+ × ℕ+ → Fin k) :
    ∃ (col : Fin k) (x : ℕ → ℕ+), StrictMono x ∧
      ∀ p ∈ OrderedSumPairs x, c p = col := by
  obtain ⟨p, hp⟩ := exists_idempotentUltrafilter ℕ+
  have htail := (isIdempotentUltrafilter_nonprincipal_pnat hp).2
  obtain ⟨col, A, hA, hAu⟩ := exists_pair_mono_set_of_ultrafilter p c
  let step : ∀ n : ℕ, (Fin n → ℕ+) → Set ℕ+ := fun n prev =>
    prefixPairTarget 1 c col n prev ∩
      match n with
      | 0 => univ
      | m + 1 => {y : ℕ+ | prev ⟨m, Nat.lt_succ_self m⟩ < y}
  obtain ⟨x, _, hx_step⟩ := exists_idempotent_seq_with_step hp hA 1 step (by
    intro n prev hprev
    refine inter_mem (prefixPairTarget_mem 1 c col hAu n prev hprev) ?_
    cases n with
    | zero => exact univ_mem
    | succ m => exact htail (prev ⟨m, Nat.lt_succ_self m⟩))
  refine ⟨col, x, strictMono_nat_of_lt_succ fun m => ?_, ?_⟩
  · have h := hx_step (m + 1) {m + 1} (Finset.singleton_nonempty (m + 1))
      (fun j hj => (Finset.mem_singleton.1 hj).ge)
    rw [orderedFinsetSum_singleton] at h
    exact h.2
  · rintro ⟨u, v⟩ ⟨F, hF, G, hG, hlt, rfl, rfl⟩
    let n : ℕ := F.max' hF + 1
    have hF_sub : F ⊆ Finset.range n := fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (F.le_max' i hi))
    have hG_ge : ∀ j ∈ G, n ≤ j := fun j hj =>
      Nat.succ_le_of_lt (hlt (F.max' hF) (Finset.max'_mem F hF) j hj)
    rw [orderedFinsetSum_eq_extendPrefix 1 x hF hF_sub]
    exact mem_prefixPairTarget_apply hF hF_sub (hx_step n G hG hG_ge).1

/-- **Milliken–Taylor Linear Combination Corollary on `ℕ+`**: for any positive integer weights
`a b : ℕ+` and any finite coloring `c : ℕ+ → Fin k`, there exist a color `col : Fin k` and a
strictly increasing sequence `x : ℕ → ℕ+` such that `a * u + b * v` has color `col` for all
`(u, v) ∈ OrderedSumPairs x`. -/
theorem millikenTaylor_linearComb_pnat (a b : ℕ+) {k : ℕ} (c : ℕ+ → Fin k) :
    ∃ (col : Fin k) (x : ℕ → ℕ+), StrictMono x ∧
      ∀ u v : ℕ+, (u, v) ∈ OrderedSumPairs x → c (a * u + b * v) = col := by
  obtain ⟨col, x, hx_mono, hx_pair⟩ :=
    millikenTaylor_pairs_pnat_strictMono (fun p : ℕ+ × ℕ+ => c (a * p.1 + b * p.2))
  exact ⟨col, x, hx_mono, fun u v huv => hx_pair (u, v) huv⟩

/-- Positive non-vacuity witness: the set of even positive integers is an IP-set in `ℕ+`. -/
theorem isIPSet_even_pnat : IsIPSet {n : ℕ+ | Even (n : ℕ)} := by
  let x : ℕ → ℕ+ := fun k => ⟨2 * (k + 1), Nat.mul_pos (by decide) (Nat.succ_pos k)⟩
  refine ⟨x, ?_⟩
  rintro s ⟨F, hF, rfl⟩
  change Even ((orderedFinsetSum x F hF : ℕ+) : ℕ)
  rw [coe_orderedFinsetSum_pnat]
  refine ⟨∑ i ∈ F, (i + 1), ?_⟩
  simp only [x, PNat.mk_coe, two_mul, Finset.sum_add_distrib]

/-- Negative non-vacuity witness: the set of odd positive integers is not an IP-set in `ℕ+`. -/
theorem not_isIPSet_odd_pnat : ¬ IsIPSet {n : ℕ+ | Odd (n : ℕ)} := by
  rintro ⟨x, hx⟩
  have h0 : Odd ((x 0 : ℕ+) : ℕ) := hx (apply_mem_finiteNonemptySums x 0)
  have h1 : Odd ((x 1 : ℕ+) : ℕ) := hx (apply_mem_finiteNonemptySums x 1)
  have hsum : orderedFinsetSum x {0, 1} (Finset.insert_nonempty 0 {1}) = x 0 + x 1 := by
    rw [orderedFinsetSum_insert_of_lt x (Finset.singleton_nonempty 1)
      (fun j hj => by rw [Finset.mem_singleton.1 hj]; exact Nat.zero_lt_one),
      orderedFinsetSum_singleton]
  have h01 : Odd ((x 0 + x 1 : ℕ+) : ℕ) :=
    hx ⟨{0, 1}, Finset.insert_nonempty 0 {1}, hsum⟩
  exact (Nat.not_odd_iff_even.2 (h0.add_odd h1)) h01

/-- Separation witness: `ℕ+` partitions into an IP-set and a non-IP-set. -/
theorem exists_nontrivial_isIPSet_separation :
    ∃ A B : Set ℕ+, Disjoint A B ∧ A ∪ B = univ ∧ IsIPSet A ∧ ¬ IsIPSet B :=
  ⟨{n : ℕ+ | Even (n : ℕ)}, {n : ℕ+ | Odd (n : ℕ)},
    Set.disjoint_left.2 fun _ heven hodd => (Nat.not_odd_iff_even.2 heven) hodd,
    by ext n; simp only [mem_union, mem_ofPred_eq, mem_univ,
      iff_true]; exact Nat.even_or_odd (n : ℕ),
    isIPSet_even_pnat, not_isIPSet_odd_pnat⟩

end PaperLib.Combinatorics.HindmanRado
