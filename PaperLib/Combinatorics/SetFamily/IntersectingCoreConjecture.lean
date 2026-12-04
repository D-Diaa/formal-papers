module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import Mathlib.Combinatorics.SetFamily.Intersecting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core-Partitioned Intersecting Set Families and Kupavskii's Conjecture

An intersecting set family $\mathcal{F} = \bigcup_{i=1}^m \mathcal{K}_i$ is *core-partitioned* if
there exist pairwise disjoint nonempty core sets $K_1, \dots, K_m$ and nonnegative excesses
$a_1, \dots, a_m \in \mathbb{N}$ such that every part $\mathcal{K}_i$ is nonempty, every member
$F \in \mathcal{K}_i$ contains $K_i$ with $|F| = |K_i| + a_i$, and the union hypergraph has vertex
cover (transversal) number $\tau(\mathcal{F}) = m$. Such decompositions arise naturally from
kernel decompositions of maximal intersecting uniform set families and from tournament-guided set
families generalizing the Erdős–Lovász construction.

A conjecture of Andrey Kupavskii asserts that whenever an intersecting family
$\mathcal{F} = \bigcup_{i=1}^n \mathcal{K}_i$ is core-partitioned into $n$ parts of full
transversal number $\tau(\mathcal{F}) = n$, the excess parameters satisfy
$\sum_{i=1}^n a_i \ge \binom{n}{2}$, both in the $n$-uniform regime $|K_i| = n - a_i$ and in full
$(|K_i| + a_i)$-uniform generality.

This module formalizes the core-partitioned intersecting family predicate on arbitrary ground
types, proves reindexing invariance, uniform specialization, and ground-set transfer from
$\mathbb{N}$ to arbitrary types, formulates Kupavskii's general and $n$-uniform conjectures as
canonical `Prop` predicates, establishes the conjecture unconditionally for all $n \le 3$, and
proves sharpness of the full-transversal hypothesis $\tau(\mathcal{F}) = m$, nonemptiness of the
cores $K_i$ (via affine/projective planes $\mathrm{PG}(2, \mathbb{F}_p)$ for primes $p \ge 5$),
and equality $\sum_i a_i = \binom{2}{2}$.

## Main declarations

- `Finset.IsCorePartitionedIntersecting`: predicate asserting that $\mathcal{F} = \bigcup_i
  \mathcal{K}_i$ is intersecting with pairwise disjoint nonempty cores $K_i$, nonempty
  $(|K_i| + a_i)$-sized parts $\mathcal{K}_i$, and hypergraph vertex cover number $m$.
- `Finset.isCorePartitionedIntersecting_iff_sized`: equivalence with $n$-uniform parts when
  $a_i \le n$ and $|K_i| = n - a_i$.
- `Finset.KupavskiiCoreConjectureAt`, `Finset.KupavskiiCoreConjecture`: Kupavskii's excess-sum
  conjecture $\sum_i a_i \ge \binom{n}{2}$ at fixed $n$ and for all $n$.
- `Finset.KupavskiiUniformCoreConjectureAt`, `Finset.KupavskiiUniformCoreConjecture`: the
  $n$-uniform specialization $|K_i| = n - a_i$ at fixed $n$ and for all $n$.
- `Finset.KupavskiiCoreConjectureAt.choose_two_le_sum` and
  `Finset.KupavskiiUniformCoreConjectureAt.choose_two_le_sum`: universe-polymorphic transfer from
  $\mathbb{N}$ to arbitrary ground types.
- `Finset.choose_two_le_sum_of_isCorePartitionedIntersecting_of_le_three` and
  `Finset.kupavskiiCoreConjectureAt_of_le_three`: unconditional proof for all $n \le 3$.
- `Finset.exists_fin_five_core_intersecting_vertexCoverNum_lt`,
  `Finset.exists_empty_core_uniform_partitioned_sum_eq`,
  `Finset.exists_empty_core_uniform_partitioned_sum_lt_choose_two`, and
  `Finset.exists_isCorePartitionedIntersecting_fin_three`: sharpness of $\tau(\mathcal{F}) = m$ at
  $m = 3$, necessity of nonempty cores $K_i$ at $n = p + 1$ for primes $p \ge 5$, and equality
  $\sum_i a_i = \binom{2}{2}$.
-/

public section

namespace Finset

section CorePartitioned

variable {α : Type*} [DecidableEq α]

/-- An indexed collection of set families `𝒦 : Fin m → Finset (Finset α)` with core sets
`K : Fin m → Finset α` and excess parameters `a : Fin m → ℕ` is *core-partitioned intersecting* if
the cores `K i` are pairwise disjoint and nonempty, every part `𝒦 i` is nonempty, every `F ∈ 𝒦 i`
contains `K i` and has cardinality `(K i).card + a i`, the union `⋃ i, 𝒦 i` is intersecting, and
its hypergraph vertex cover number equals `m`. -/
def IsCorePartitionedIntersecting {m : ℕ} (K : Fin m → Finset α) (a : Fin m → ℕ)
    (𝒦 : Fin m → Finset (Finset α)) : Prop :=
  (Pairwise fun i j ↦ Disjoint (K i) (K j)) ∧
    (∀ i, (K i).Nonempty) ∧
    (∀ i, (𝒦 i).Nonempty) ∧
    (∀ i, ∀ F ∈ 𝒦 i, K i ⊆ F ∧ F.card = (K i).card + a i) ∧
    ((Finset.univ.biUnion 𝒦 : Finset (Finset α)) : Set (Finset α)).Intersecting ∧
    (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = (m : ℕ∞)

lemma isCorePartitionedIntersecting_def {m : ℕ} (K : Fin m → Finset α) (a : Fin m → ℕ)
    (𝒦 : Fin m → Finset (Finset α)) :
    IsCorePartitionedIntersecting K a 𝒦 =
      ((Pairwise fun i j ↦ Disjoint (K i) (K j)) ∧
        (∀ i, (K i).Nonempty) ∧
        (∀ i, (𝒦 i).Nonempty) ∧
        (∀ i, ∀ F ∈ 𝒦 i, K i ⊆ F ∧ F.card = (K i).card + a i) ∧
        ((Finset.univ.biUnion 𝒦 : Finset (Finset α)) : Set (Finset α)).Intersecting ∧
        (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = (m : ℕ∞)) := by
  unfold IsCorePartitionedIntersecting; rfl

theorem isCorePartitionedIntersecting_iff {m : ℕ} {K : Fin m → Finset α} {a : Fin m → ℕ}
    {𝒦 : Fin m → Finset (Finset α)} :
    IsCorePartitionedIntersecting K a 𝒦 ↔
      (Pairwise fun i j ↦ Disjoint (K i) (K j)) ∧
        (∀ i, (K i).Nonempty) ∧
        (∀ i, (𝒦 i).Nonempty) ∧
        (∀ i, ∀ F ∈ 𝒦 i, K i ⊆ F ∧ F.card = (K i).card + a i) ∧
        ((Finset.univ.biUnion 𝒦 : Finset (Finset α)) : Set (Finset α)).Intersecting ∧
        (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = (m : ℕ∞) := by
  unfold IsCorePartitionedIntersecting; rfl

/-- Pairwise disjointness of the core sets in `IsCorePartitionedIntersecting`. -/
theorem IsCorePartitionedIntersecting.pairwise_disjoint {m : ℕ} {K : Fin m → Finset α}
    {a : Fin m → ℕ} {𝒦 : Fin m → Finset (Finset α)} (h : IsCorePartitionedIntersecting K a 𝒦) :
    Pairwise fun i j ↦ Disjoint (K i) (K j) :=
  (isCorePartitionedIntersecting_iff.mp h).1

/-- Nonemptiness of every core set `K i` in `IsCorePartitionedIntersecting`. -/
theorem IsCorePartitionedIntersecting.core_nonempty {m : ℕ} {K : Fin m → Finset α}
    {a : Fin m → ℕ} {𝒦 : Fin m → Finset (Finset α)} (h : IsCorePartitionedIntersecting K a 𝒦)
    (i : Fin m) : (K i).Nonempty :=
  (isCorePartitionedIntersecting_iff.mp h).2.1 i

/-- Nonemptiness of every part `𝒦 i` in `IsCorePartitionedIntersecting`. -/
theorem IsCorePartitionedIntersecting.part_nonempty {m : ℕ} {K : Fin m → Finset α}
    {a : Fin m → ℕ} {𝒦 : Fin m → Finset (Finset α)} (h : IsCorePartitionedIntersecting K a 𝒦)
    (i : Fin m) : (𝒦 i).Nonempty :=
  (isCorePartitionedIntersecting_iff.mp h).2.2.1 i

/-- Core containment and cardinality law for members of `𝒦 i`. -/
theorem IsCorePartitionedIntersecting.subset_and_card {m : ℕ} {K : Fin m → Finset α}
    {a : Fin m → ℕ} {𝒦 : Fin m → Finset (Finset α)} (h : IsCorePartitionedIntersecting K a 𝒦)
    {i : Fin m} {F : Finset α} (hF : F ∈ 𝒦 i) :
    K i ⊆ F ∧ F.card = (K i).card + a i :=
  (isCorePartitionedIntersecting_iff.mp h).2.2.2.1 i F hF

/-- The union family `Finset.univ.biUnion 𝒦` is pairwise intersecting. -/
theorem IsCorePartitionedIntersecting.intersecting {m : ℕ} {K : Fin m → Finset α}
    {a : Fin m → ℕ} {𝒦 : Fin m → Finset (Finset α)} (h : IsCorePartitionedIntersecting K a 𝒦) :
    ((Finset.univ.biUnion 𝒦 : Finset (Finset α)) : Set (Finset α)).Intersecting :=
  (isCorePartitionedIntersecting_iff.mp h).2.2.2.2.1

/-- The hypergraph vertex cover number of `Finset.univ.biUnion 𝒦` equals `m`. -/
theorem IsCorePartitionedIntersecting.vertexCoverNum_eq {m : ℕ} {K : Fin m → Finset α}
    {a : Fin m → ℕ} {𝒦 : Fin m → Finset (Finset α)} (h : IsCorePartitionedIntersecting K a 𝒦) :
    (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = (m : ℕ∞) :=
  (isCorePartitionedIntersecting_iff.mp h).2.2.2.2.2

/-- Reindexing invariance of `IsCorePartitionedIntersecting` along any equivalence of `Fin m`. -/
theorem IsCorePartitionedIntersecting.reindex {m : ℕ} {K : Fin m → Finset α}
    {a : Fin m → ℕ} {𝒦 : Fin m → Finset (Finset α)} (h : IsCorePartitionedIntersecting K a 𝒦)
    (e : Fin m ≃ Fin m) :
    IsCorePartitionedIntersecting (K ∘ e) (a ∘ e) (𝒦 ∘ e) := by
  have hU : Finset.univ.biUnion (𝒦 ∘ e) = Finset.univ.biUnion 𝒦 := by
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
  rw [isCorePartitionedIntersecting_iff]
  refine ⟨fun i j hij ↦ h.pairwise_disjoint (e.injective.ne hij),
    fun i ↦ h.core_nonempty (e i),
    fun i ↦ h.part_nonempty (e i),
    fun i F hF ↦ h.subset_and_card hF, ?_, ?_⟩
  · rw [hU]
    exact h.intersecting
  · rw [hU]
    exact h.vertexCoverNum_eq

/-- Under the uniform core-size relation `a i ≤ m ∧ (K i).card = m - a i`, core-partitioned
intersecting families are equivalently characterized by `m`-uniformity of every part `𝒦 i`. -/
theorem isCorePartitionedIntersecting_iff_sized {m : ℕ} {K : Fin m → Finset α} {a : Fin m → ℕ}
    {𝒦 : Fin m → Finset (Finset α)} (hcard : ∀ i, a i ≤ m ∧ (K i).card = m - a i) :
    IsCorePartitionedIntersecting K a 𝒦 ↔
      (Pairwise fun i j ↦ Disjoint (K i) (K j)) ∧
        (∀ i, (K i).Nonempty) ∧
        (∀ i, (𝒦 i).Nonempty) ∧
        (∀ i, (∀ F ∈ 𝒦 i, K i ⊆ F) ∧ (𝒦 i : Set (Finset α)).Sized m) ∧
        ((Finset.univ.biUnion 𝒦 : Finset (Finset α)) : Set (Finset α)).Intersecting ∧
        (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = (m : ℕ∞) := by
  rw [isCorePartitionedIntersecting_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left'
    ⟨fun h i ↦ ?_, fun h i F hF ↦ ?_⟩)))
  · refine ⟨fun F hF ↦ (h i F hF).1, fun F hF ↦ ?_⟩
    have hc := (h i F hF).2
    have hi := hcard i
    omega
  · refine ⟨(h i).1 F hF, ?_⟩
    have hc : F.card = m := (h i).2 hF
    have hi := hcard i
    omega

end CorePartitioned

/-! ### Kupavskii's Core-Partitioned Intersecting Family Conjecture and Ground-Set Transfer -/

/-- Kupavskii's core-partitioned intersecting family conjecture at parameter `n`: for every
core-partitioned intersecting family `⋃ i : Fin n, 𝒦 i` with cores `K i` and excesses `a i`, the
total excess satisfies `n.choose 2 ≤ ∑ i, a i`. -/
def KupavskiiCoreConjectureAt (n : ℕ) : Prop :=
  ∀ (K : Fin n → Finset ℕ) (a : Fin n → ℕ) (𝒦 : Fin n → Finset (Finset ℕ)),
    IsCorePartitionedIntersecting K a 𝒦 → n.choose 2 ≤ ∑ i : Fin n, a i

lemma kupavskiiCoreConjectureAt_def (n : ℕ) :
    KupavskiiCoreConjectureAt n =
      (∀ (K : Fin n → Finset ℕ) (a : Fin n → ℕ) (𝒦 : Fin n → Finset (Finset ℕ)),
        IsCorePartitionedIntersecting K a 𝒦 → n.choose 2 ≤ ∑ i : Fin n, a i) := by
  unfold KupavskiiCoreConjectureAt; rfl

theorem kupavskiiCoreConjectureAt_iff {n : ℕ} :
    KupavskiiCoreConjectureAt n ↔
      ∀ (K : Fin n → Finset ℕ) (a : Fin n → ℕ) (𝒦 : Fin n → Finset (Finset ℕ)),
        IsCorePartitionedIntersecting K a 𝒦 → n.choose 2 ≤ ∑ i : Fin n, a i := by
  unfold KupavskiiCoreConjectureAt; rfl

/-- Kupavskii's core-partitioned intersecting family conjecture across all parameters `n : ℕ`
(Andrey Kupavskii). -/
def KupavskiiCoreConjecture : Prop :=
  ∀ n : ℕ, KupavskiiCoreConjectureAt n

lemma kupavskiiCoreConjecture_def :
    KupavskiiCoreConjecture = ∀ n : ℕ, KupavskiiCoreConjectureAt n := by
  unfold KupavskiiCoreConjecture; rfl

theorem kupavskiiCoreConjecture_iff :
    KupavskiiCoreConjecture ↔ ∀ n : ℕ, KupavskiiCoreConjectureAt n := by
  unfold KupavskiiCoreConjecture; rfl

/-- The `n`-uniform specialization of Kupavskii's conjecture at parameter `n`, where every core
satisfies `(K i).card = n - a i` (`a i ≤ n`) so that each part `𝒦 i` is `n`-uniform. -/
def KupavskiiUniformCoreConjectureAt (n : ℕ) : Prop :=
  ∀ (K : Fin n → Finset ℕ) (a : Fin n → ℕ) (𝒦 : Fin n → Finset (Finset ℕ)),
    (∀ i, a i ≤ n ∧ (K i).card = n - a i) →
      IsCorePartitionedIntersecting K a 𝒦 → n.choose 2 ≤ ∑ i : Fin n, a i

lemma kupavskiiUniformCoreConjectureAt_def (n : ℕ) :
    KupavskiiUniformCoreConjectureAt n =
      (∀ (K : Fin n → Finset ℕ) (a : Fin n → ℕ) (𝒦 : Fin n → Finset (Finset ℕ)),
        (∀ i, a i ≤ n ∧ (K i).card = n - a i) →
          IsCorePartitionedIntersecting K a 𝒦 → n.choose 2 ≤ ∑ i : Fin n, a i) := by
  unfold KupavskiiUniformCoreConjectureAt; rfl

theorem kupavskiiUniformCoreConjectureAt_iff {n : ℕ} :
    KupavskiiUniformCoreConjectureAt n ↔
      ∀ (K : Fin n → Finset ℕ) (a : Fin n → ℕ) (𝒦 : Fin n → Finset (Finset ℕ)),
        (∀ i, a i ≤ n ∧ (K i).card = n - a i) →
          IsCorePartitionedIntersecting K a 𝒦 → n.choose 2 ≤ ∑ i : Fin n, a i := by
  unfold KupavskiiUniformCoreConjectureAt; rfl

/-- The `n`-uniform specialization of Kupavskii's conjecture across all parameters `n : ℕ`. -/
def KupavskiiUniformCoreConjecture : Prop :=
  ∀ n : ℕ, KupavskiiUniformCoreConjectureAt n

lemma kupavskiiUniformCoreConjecture_def :
    KupavskiiUniformCoreConjecture = ∀ n : ℕ, KupavskiiUniformCoreConjectureAt n := by
  unfold KupavskiiUniformCoreConjecture; rfl

theorem kupavskiiUniformCoreConjecture_iff :
    KupavskiiUniformCoreConjecture ↔ ∀ n : ℕ, KupavskiiUniformCoreConjectureAt n := by
  unfold KupavskiiUniformCoreConjecture; rfl

/-- `KupavskiiCoreConjectureAt n` implies its `n`-uniform specialization
`KupavskiiUniformCoreConjectureAt n`. -/
theorem kupavskiiUniformCoreConjectureAt_of_kupavskiiCoreConjectureAt {n : ℕ}
    (h : KupavskiiCoreConjectureAt n) : KupavskiiUniformCoreConjectureAt n :=
  fun K a 𝒦 _ hc ↦ h K a 𝒦 hc

/-- `KupavskiiCoreConjecture` implies `KupavskiiUniformCoreConjecture`. -/
theorem kupavskiiUniformCoreConjecture_of_kupavskiiCoreConjecture
    (h : KupavskiiCoreConjecture) : KupavskiiUniformCoreConjecture :=
  fun n ↦ kupavskiiUniformCoreConjectureAt_of_kupavskiiCoreConjectureAt (h n)

private noncomputable def mapSupportToNat {α : Type*} (S : Finset α) :
    ↥S ↪ ℕ :=
  S.equivFin.toEmbedding.trans Fin.valEmbedding

private noncomputable def pushFinsetToNat {α : Type*} [DecidableEq α] (S A : Finset α) :
    Finset ℕ :=
  (A.subtype (· ∈ S)).map (mapSupportToNat S)

private lemma mem_pushFinsetToNat_iff {α : Type*} [DecidableEq α] {S A : Finset α} {k : ℕ} :
    k ∈ pushFinsetToNat S A ↔ ∃ x : ↥S, x.1 ∈ A ∧ mapSupportToNat S x = k := by
  simp [pushFinsetToNat]

private lemma card_pushFinsetToNat_of_subset {α : Type*} [DecidableEq α] {S A : Finset α}
    (hA : A ⊆ S) : (pushFinsetToNat S A).card = A.card := by
  rw [pushFinsetToNat, Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem]
  exact fun x hx ↦ hA hx

private lemma subset_pushFinsetToNat_iff {α : Type*} [DecidableEq α] {S A B : Finset α}
    (hA : A ⊆ S) : pushFinsetToNat S A ⊆ pushFinsetToNat S B ↔ A ⊆ B := by
  constructor
  · intro hsub x hxA
    have hxS : x ∈ S := hA hxA
    have hmem : mapSupportToNat S ⟨x, hxS⟩ ∈ pushFinsetToNat S A :=
      mem_pushFinsetToNat_iff.mpr ⟨⟨x, hxS⟩, hxA, rfl⟩
    obtain ⟨y, hyB, hy⟩ := mem_pushFinsetToNat_iff.mp (hsub hmem)
    have hxy : y = ⟨x, hxS⟩ := (mapSupportToNat S).injective hy
    simpa [hxy] using hyB
  · intro hsub k hk
    obtain ⟨x, hxA, rfl⟩ := mem_pushFinsetToNat_iff.mp hk
    exact mem_pushFinsetToNat_iff.mpr ⟨x, hsub hxA, rfl⟩

private lemma disjoint_pushFinsetToNat_iff {α : Type*} [DecidableEq α] {S A B : Finset α}
    (hA : A ⊆ S) : Disjoint (pushFinsetToNat S A) (pushFinsetToNat S B) ↔ Disjoint A B := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro hd x hxA hxB
    have hxS : x ∈ S := hA hxA
    exact hd (mem_pushFinsetToNat_iff.mpr ⟨⟨x, hxS⟩, hxA, rfl⟩)
      (mem_pushFinsetToNat_iff.mpr ⟨⟨x, hxS⟩, hxB, rfl⟩)
  · intro hd k hkA hkB
    obtain ⟨x, hxA, rfl⟩ := mem_pushFinsetToNat_iff.mp hkA
    obtain ⟨y, hyB, hy⟩ := mem_pushFinsetToNat_iff.mp hkB
    have hxy : y = x := (mapSupportToNat S).injective hy
    exact hd hxA (hxy ▸ hyB)

private lemma vertexCoverNum_image_pushFinsetToNat {α : Type*} [DecidableEq α]
    {S : Finset α} {ℋ : Finset (Finset α)} (hℋ : ∀ F ∈ ℋ, F ⊆ S) :
    (ℋ.image (pushFinsetToNat S)).toSimpleHypergraph.vertexCoverNum =
      ℋ.toSimpleHypergraph.vertexCoverNum := by
  classical
  set ℋ' : Finset (Finset ℕ) := ℋ.image (pushFinsetToNat S)
  refine le_antisymm ?_ ?_
  · rw [Hypergraph.vertexCoverNum_def ℋ.toSimpleHypergraph]
    refine le_sInf ?_
    rintro _ ⟨T, hT, rfl⟩
    let TS : Finset α := S.filter (· ∈ T)
    let T' : Finset ℕ := pushFinsetToNat S TS
    have hT'vc : ℋ'.toSimpleHypergraph.IsVertexCover (T' : Set ℕ) := by
      rw [Finset.isVertexCover_toSimpleHypergraph_iff]
      intro E hE
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
      have hFe : (F : Set α) ∈ ℋ.toSimpleHypergraph.edgeSet :=
        Finset.coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hF
      obtain ⟨x, hxF, hxT⟩ := (Hypergraph.isVertexCover_iff.mp hT) (F : Set α) hFe
      have hxS : x ∈ S := hℋ F hF hxF
      have hxTS : x ∈ TS := Finset.mem_filter.mpr ⟨hxS, hxT⟩
      refine ⟨mapSupportToNat S ⟨x, hxS⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact mem_pushFinsetToNat_iff.mpr ⟨⟨x, hxS⟩, hxTS, rfl⟩
      · exact mem_pushFinsetToNat_iff.mpr ⟨⟨x, hxS⟩, hxF, rfl⟩
    have hcard : (T' : Set ℕ).encard ≤ T.encard := by
      rw [Set.encard_coe_eq_coe_finsetCard,
        card_pushFinsetToNat_of_subset (Finset.filter_subset _ _),
        ← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard fun x hx ↦ (Finset.mem_filter.mp hx).2
    exact hT'vc.vertexCoverNum_le_encard.trans hcard
  · rw [Hypergraph.vertexCoverNum_def ℋ'.toSimpleHypergraph]
    refine le_sInf ?_
    rintro _ ⟨U, hU, rfl⟩
    let TS : Finset α :=
      (S.attach.filter fun x ↦ mapSupportToNat S x ∈ U).map (Function.Embedding.subtype _)
    have hTSvc : ℋ.toSimpleHypergraph.IsVertexCover (TS : Set α) := by
      rw [Finset.isVertexCover_toSimpleHypergraph_iff]
      intro F hF
      have hF' : pushFinsetToNat S F ∈ ℋ' := Finset.mem_image_of_mem _ hF
      have hFe : ((pushFinsetToNat S F : Finset ℕ) : Set ℕ) ∈ ℋ'.toSimpleHypergraph.edgeSet :=
        Finset.coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hF'
      obtain ⟨k, hkF, hkU⟩ := (Hypergraph.isVertexCover_iff.mp hU) _ hFe
      obtain ⟨x, hxF, rfl⟩ := mem_pushFinsetToNat_iff.mp hkF
      refine ⟨x.1, Finset.mem_inter.mpr ⟨?_, hxF⟩⟩
      simp only [TS, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype]
      exact ⟨x, hkU, rfl⟩
    have hcard : (TS : Set α).encard ≤ U.encard := by
      refine Set.encard_le_encard_of_injOn
        (f := fun x ↦ if hx : x ∈ S then mapSupportToNat S ⟨x, hx⟩ else 0) ?_ ?_
      · intro x hx
        have hx' : x ∈ TS := hx
        simp only [TS, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coe_subtype] at hx'
        obtain ⟨⟨y, hyS⟩, hyU, rfl⟩ := hx'
        simpa [hyS] using hyU
      · intro x₁ hx₁ x₂ hx₂ heq
        have hS₁ : x₁ ∈ S := by
          have hx₁' : x₁ ∈ TS := hx₁
          simp only [TS, Finset.mem_map, Function.Embedding.coe_subtype] at hx₁'
          obtain ⟨y, _, rfl⟩ := hx₁'
          exact y.2
        have hS₂ : x₂ ∈ S := by
          have hx₂' : x₂ ∈ TS := hx₂
          simp only [TS, Finset.mem_map, Function.Embedding.coe_subtype] at hx₂'
          obtain ⟨y, _, rfl⟩ := hx₂'
          exact y.2
        simp only [hS₁, hS₂, ↓reduceDIte] at heq
        exact congrArg Subtype.val ((mapSupportToNat S).injective heq)
    exact hTSvc.vertexCoverNum_le_encard.trans hcard

private lemma isCorePartitionedIntersecting_pushToNat {α : Type*} [DecidableEq α] {m : ℕ}
    {K : Fin m → Finset α} {a : Fin m → ℕ} {𝒦 : Fin m → Finset (Finset α)}
    (hc : IsCorePartitionedIntersecting K a 𝒦) :
    let S : Finset α := Finset.univ.biUnion K ∪ (Finset.univ.biUnion 𝒦).biUnion id
    IsCorePartitionedIntersecting (fun i ↦ pushFinsetToNat S (K i)) a
      (fun i ↦ (𝒦 i).image (pushFinsetToNat S)) := by
  intro S
  have hKS : ∀ i, K i ⊆ S := fun i x hx ↦
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  have hFS : ∀ i, ∀ F ∈ 𝒦 i, F ⊆ S := fun i F hF x hx ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨F, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hF⟩, hx⟩)
  have hUS : ∀ F ∈ Finset.univ.biUnion 𝒦, F ⊆ S := by
    intro F hF
    obtain ⟨i, _, hFi⟩ := Finset.mem_biUnion.mp hF
    exact hFS i F hFi
  have hbiU : Finset.univ.biUnion (fun i ↦ (𝒦 i).image (pushFinsetToNat S)) =
      (Finset.univ.biUnion 𝒦).image (pushFinsetToNat S) := by
    ext E
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨i, F, hF, hE⟩ ↦ ⟨F, ⟨i, hF⟩, hE⟩, fun ⟨F, ⟨i, hF⟩, hE⟩ ↦ ⟨i, F, hF, hE⟩⟩
  rw [isCorePartitionedIntersecting_iff]
  refine ⟨fun i j hij ↦ (disjoint_pushFinsetToNat_iff (hKS i)).mpr (hc.pairwise_disjoint hij),
    fun i ↦ ?_,
    fun i ↦ (hc.part_nonempty i).image _,
    fun i E hE ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hc.core_nonempty i
    exact ⟨mapSupportToNat S ⟨x, hKS i hx⟩,
      mem_pushFinsetToNat_iff.mpr ⟨⟨x, hKS i hx⟩, hx, rfl⟩⟩
  · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hsub, hcard⟩ := hc.subset_and_card hF
    refine ⟨(subset_pushFinsetToNat_iff (hKS i)).mpr hsub, ?_⟩
    rw [card_pushFinsetToNat_of_subset (hFS i F hF), card_pushFinsetToNat_of_subset (hKS i), hcard]
  · rw [hbiU]
    intro E₁ hE₁ E₂ hE₂
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hE₁
    obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp hE₂
    rw [disjoint_pushFinsetToNat_iff (hUS F₁ hF₁)]
    exact hc.intersecting hF₁ hF₂
  · rw [hbiU, vertexCoverNum_image_pushFinsetToNat hUS]
    exact hc.vertexCoverNum_eq

/-- Ground-set transfer for `KupavskiiCoreConjectureAt n`: if the conjecture holds at `n` over `ℕ`,
then it holds at `n` over any ground type `α`. -/
theorem KupavskiiCoreConjectureAt.choose_two_le_sum {α : Type*} [DecidableEq α] {n : ℕ}
    (h : KupavskiiCoreConjectureAt n) {K : Fin n → Finset α} {a : Fin n → ℕ}
    {𝒦 : Fin n → Finset (Finset α)} (hc : IsCorePartitionedIntersecting K a 𝒦) :
    n.choose 2 ≤ ∑ i : Fin n, a i :=
  h _ a _ (isCorePartitionedIntersecting_pushToNat hc)

/-- Ground-set transfer for `KupavskiiCoreConjecture` across all parameters `n` and ground types
`α`. -/
theorem KupavskiiCoreConjecture.choose_two_le_sum {α : Type*} [DecidableEq α]
    (h : KupavskiiCoreConjecture) {n : ℕ} {K : Fin n → Finset α} {a : Fin n → ℕ}
    {𝒦 : Fin n → Finset (Finset α)} (hc : IsCorePartitionedIntersecting K a 𝒦) :
    n.choose 2 ≤ ∑ i : Fin n, a i :=
  (h n).choose_two_le_sum hc

/-- Ground-set transfer for `KupavskiiUniformCoreConjectureAt n`: if the uniform conjecture holds
at `n` over `ℕ`, then it holds at `n` over any ground type `α`. -/
theorem KupavskiiUniformCoreConjectureAt.choose_two_le_sum {α : Type*} [DecidableEq α] {n : ℕ}
    (h : KupavskiiUniformCoreConjectureAt n) {K : Fin n → Finset α} {a : Fin n → ℕ}
    {𝒦 : Fin n → Finset (Finset α)} (hcard : ∀ i, a i ≤ n ∧ (K i).card = n - a i)
    (hc : IsCorePartitionedIntersecting K a 𝒦) :
    n.choose 2 ≤ ∑ i : Fin n, a i := by
  let S : Finset α := Finset.univ.biUnion K ∪ (Finset.univ.biUnion 𝒦).biUnion id
  have hKS : ∀ i, K i ⊆ S := fun i x hx ↦
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  refine h (fun i ↦ pushFinsetToNat S (K i)) a (fun i ↦ (𝒦 i).image (pushFinsetToNat S))
    (fun i ↦ ⟨(hcard i).1, ?_⟩) (isCorePartitionedIntersecting_pushToNat hc)
  rw [card_pushFinsetToNat_of_subset (hKS i), (hcard i).2]

/-! ### Unconditional Proof of Kupavskii's Conjecture for `n ≤ 3` -/

private lemma choose_two_le_sum_of_isCorePartitionedIntersecting_two {α : Type*} [DecidableEq α]
    {K : Fin 2 → Finset α} {a : Fin 2 → ℕ} {𝒦 : Fin 2 → Finset (Finset α)}
    (hc : IsCorePartitionedIntersecting K a 𝒦) :
    (2 : ℕ).choose 2 ≤ ∑ i : Fin 2, a i := by
  rw [Fin.sum_univ_two]
  change 1 ≤ a 0 + a 1
  by_contra hlt
  have ha0 : a 0 = 0 := by omega
  have ha1 : a 1 = 0 := by omega
  obtain ⟨F₀, hF₀⟩ := hc.part_nonempty 0
  obtain ⟨F₁, hF₁⟩ := hc.part_nonempty 1
  obtain ⟨hsub₀, hcard₀⟩ := hc.subset_and_card hF₀
  obtain ⟨hsub₁, hcard₁⟩ := hc.subset_and_card hF₁
  have hF₀eq : K 0 = F₀ := Finset.eq_of_subset_of_card_le hsub₀ (by omega)
  have hF₁eq : K 1 = F₁ := Finset.eq_of_subset_of_card_le hsub₁ (by omega)
  have hm₀ : F₀ ∈ Finset.univ.biUnion 𝒦 := Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hF₀⟩
  have hm₁ : F₁ ∈ Finset.univ.biUnion 𝒦 := Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, hF₁⟩
  exact hc.intersecting hm₀ hm₁ (hF₀eq ▸ hF₁eq ▸ hc.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1))

private lemma choose_two_le_sum_of_isCorePartitionedIntersecting_three_zero {α : Type*}
    [DecidableEq α] {K : Fin 3 → Finset α} {a : Fin 3 → ℕ} {𝒦 : Fin 3 → Finset (Finset α)}
    (hc : IsCorePartitionedIntersecting K a 𝒦) (ha0 : a 0 = 0) :
    3 ≤ a 0 + a 1 + a 2 := by
  by_contra hlt
  obtain ⟨F₀, hF₀⟩ := hc.part_nonempty 0
  have hK₀eq : ∀ H ∈ 𝒦 0, H = K 0 := fun H hH ↦ by
    obtain ⟨hsub, hcard⟩ := hc.subset_and_card hH
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hK₀mem : K 0 ∈ Finset.univ.biUnion 𝒦 :=
    hK₀eq F₀ hF₀ ▸ Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hF₀⟩
  have h1le : ∀ j : Fin 3, j ≠ 0 → 1 ≤ a j := fun j hj0 ↦ by
    obtain ⟨F, hF⟩ := hc.part_nonempty j
    have hmF : F ∈ Finset.univ.biUnion 𝒦 := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hF⟩
    obtain ⟨x, hxF, hxK₀⟩ := Finset.not_disjoint_iff.mp (hc.intersecting hmF hK₀mem)
    have hxj : x ∉ K j :=
      Finset.disjoint_left.mp (hc.pairwise_disjoint hj0.symm) hxK₀
    obtain ⟨hsub, hcard⟩ := hc.subset_and_card hF
    have hssub : K j ⊂ F := hsub.ssubset_of_ne fun heq ↦ hxj (heq ▸ hxF)
    have hltc : (K j).card < F.card := Finset.card_lt_card hssub
    omega
  have ha1_ge : 1 ≤ a 1 := h1le 1 (by decide)
  have ha2_ge : 1 ≤ a 2 := h1le 2 (by decide)
  have ha1 : a 1 = 1 := by omega
  have ha2 : a 2 = 1 := by omega
  have hex : ∀ j : Fin 3, j ≠ 0 → a j = 1 → ∀ F ∈ 𝒦 j, ∃ x ∈ K 0, F = insert x (K j) := by
    intro j hj0 haj F hF
    obtain ⟨hsub, hcard⟩ := hc.subset_and_card hF
    have hsdc : (F \ K j).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard, haj]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdc
    have hFeq : F = insert x (K j) := by
      calc F = (F \ K j) ∪ K j := (Finset.sdiff_union_of_subset hsub).symm
        _ = {x} ∪ K j := by rw [hx]
        _ = insert x (K j) := Finset.singleton_union x (K j)
    have hmF : F ∈ Finset.univ.biUnion 𝒦 := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hF⟩
    obtain ⟨z, hzF, hzK₀⟩ := Finset.not_disjoint_iff.mp (hc.intersecting hmF hK₀mem)
    rw [hFeq, Finset.mem_insert] at hzF
    rcases hzF with rfl | hzKj
    · exact ⟨z, hzK₀, hFeq⟩
    · exact False.elim
        (Finset.disjoint_left.mp (hc.pairwise_disjoint hj0) hzKj hzK₀)
  have heq_xy : ∀ {x y : α}, x ∈ K 0 → y ∈ K 0 →
      insert x (K 1) ∈ Finset.univ.biUnion 𝒦 →
      insert y (K 2) ∈ Finset.univ.biUnion 𝒦 → x = y := by
    intro x y hx₀ hy₀ hm₁ hm₂
    obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp (hc.intersecting hm₁ hm₂)
    rw [Finset.mem_insert] at hz₁ hz₂
    rcases hz₁ with rfl | hzK₁
    · rcases hz₂ with rfl | hzK₂
      · rfl
      · exact False.elim
          (Finset.disjoint_left.mp (hc.pairwise_disjoint (by decide : (0 : Fin 3) ≠ 2)) hx₀ hzK₂)
    · rcases hz₂ with rfl | hzK₂
      · exact False.elim
          (Finset.disjoint_left.mp (hc.pairwise_disjoint (by decide : (1 : Fin 3) ≠ 0)) hzK₁ hy₀)
      · exact False.elim
          (Finset.disjoint_left.mp (hc.pairwise_disjoint (by decide : (1 : Fin 3) ≠ 2)) hzK₁ hzK₂)
  obtain ⟨F₁, hF₁⟩ := hc.part_nonempty 1
  obtain ⟨G₂, hG₂⟩ := hc.part_nonempty 2
  obtain ⟨x₀, hx₀, hF₁eq⟩ := hex 1 (by decide) ha1 F₁ hF₁
  obtain ⟨y₀, hy₀, hG₂eq⟩ := hex 2 (by decide) ha2 G₂ hG₂
  have hmF₁ : insert x₀ (K 1) ∈ Finset.univ.biUnion 𝒦 :=
    hF₁eq ▸ Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, hF₁⟩
  have hmG₂ : insert y₀ (K 2) ∈ Finset.univ.biUnion 𝒦 :=
    hG₂eq ▸ Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ 2, hG₂⟩
  have hxy₀ : x₀ = y₀ := heq_xy hx₀ hy₀ hmF₁ hmG₂
  have htr : (Finset.univ.biUnion 𝒦).IsTransversal ({x₀} : Finset α) := by
    intro E hE
    obtain ⟨i, -, hEi⟩ := Finset.mem_biUnion.mp hE
    fin_cases i
    · rw [hK₀eq E hEi]
      exact ⟨x₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x₀, hx₀⟩⟩
    · obtain ⟨x, hx, hEeq⟩ := hex 1 (by decide) ha1 E hEi
      have hmE : insert x (K 1) ∈ Finset.univ.biUnion 𝒦 :=
        hEeq ▸ Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, hEi⟩
      have hxx₀ : x = x₀ := (heq_xy hx hy₀ hmE hmG₂).trans hxy₀.symm
      rw [hEeq, hxx₀]
      exact ⟨x₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x₀, Finset.mem_insert_self _ _⟩⟩
    · obtain ⟨y, hy, hEeq⟩ := hex 2 (by decide) ha2 E hEi
      have hmE : insert y (K 2) ∈ Finset.univ.biUnion 𝒦 :=
        hEeq ▸ Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ 2, hEi⟩
      have hyx₀ : x₀ = y := heq_xy hx₀ hy hmF₁ hmE
      rw [hEeq, ← hyx₀]
      exact ⟨x₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x₀, Finset.mem_insert_self _ _⟩⟩
  have hvc : (Finset.univ.biUnion 𝒦).toSimpleHypergraph.IsVertexCover (({x₀} : Finset α) : Set α) :=
    Finset.isVertexCover_toSimpleHypergraph_iff.mpr htr
  have hle : (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum ≤ 1 := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hvc.vertexCoverNum_le_encard
  rw [hc.vertexCoverNum_eq] at hle
  exact absurd hle (by decide)

/-- Unconditional verification of Kupavskii's excess-sum bound `n.choose 2 ≤ ∑ i, a i` for all
`n ≤ 3` on any ground type `α`. -/
theorem choose_two_le_sum_of_isCorePartitionedIntersecting_of_le_three {α : Type*} [DecidableEq α]
    {n : ℕ} (hn : n ≤ 3) {K : Fin n → Finset α} {a : Fin n → ℕ} {𝒦 : Fin n → Finset (Finset α)}
    (hc : IsCorePartitionedIntersecting K a 𝒦) :
    n.choose 2 ≤ ∑ i : Fin n, a i := by
  rcases n with _ | _ | _ | _ | n
  · simp
  · simp
  · exact choose_two_le_sum_of_isCorePartitionedIntersecting_two hc
  · rw [Fin.sum_univ_three]
    change 3 ≤ a 0 + a 1 + a 2
    by_cases hpos : 1 ≤ a 0 ∧ 1 ≤ a 1 ∧ 1 ≤ a 2
    · omega
    · by_cases ha0 : a 0 = 0
      · exact choose_two_le_sum_of_isCorePartitionedIntersecting_three_zero hc ha0
      · by_cases ha1 : a 1 = 0
        · have hc' := hc.reindex (Equiv.swap 0 1)
          have h := choose_two_le_sum_of_isCorePartitionedIntersecting_three_zero hc'
            (by simpa using ha1)
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
              (by decide : (2 : Fin 3) ≠ 1)] at h
          omega
        · have ha2 : a 2 = 0 := by omega
          have hc' := hc.reindex (Equiv.swap 0 2)
          have h := choose_two_le_sum_of_isCorePartitionedIntersecting_three_zero hc'
            (by simpa using ha2)
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0)
              (by decide : (1 : Fin 3) ≠ 2)] at h
          omega
  · omega

/-- Kupavskii's conjecture holds unconditionally at `n = 0`. -/
theorem kupavskiiCoreConjectureAt_zero : KupavskiiCoreConjectureAt 0 :=
  fun _ _ _ hc ↦ choose_two_le_sum_of_isCorePartitionedIntersecting_of_le_three (by decide) hc

/-- Kupavskii's conjecture holds unconditionally at `n = 1`. -/
theorem kupavskiiCoreConjectureAt_one : KupavskiiCoreConjectureAt 1 :=
  fun _ _ _ hc ↦ choose_two_le_sum_of_isCorePartitionedIntersecting_of_le_three (by decide) hc

/-- Kupavskii's conjecture holds unconditionally at `n = 2`. -/
theorem kupavskiiCoreConjectureAt_two : KupavskiiCoreConjectureAt 2 :=
  fun _ _ _ hc ↦ choose_two_le_sum_of_isCorePartitionedIntersecting_of_le_three (by decide) hc

/-- Kupavskii's conjecture holds unconditionally at `n = 3`. -/
theorem kupavskiiCoreConjectureAt_three : KupavskiiCoreConjectureAt 3 :=
  fun _ _ _ hc ↦ choose_two_le_sum_of_isCorePartitionedIntersecting_of_le_three (by decide) hc

/-- Kupavskii's conjecture holds unconditionally for all `n ≤ 3`. -/
theorem kupavskiiCoreConjectureAt_of_le_three {n : ℕ} (hn : n ≤ 3) :
    KupavskiiCoreConjectureAt n :=
  fun _ _ _ hc ↦ choose_two_le_sum_of_isCorePartitionedIntersecting_of_le_three hn hc

/-- The `n`-uniform specialization of Kupavskii's conjecture holds unconditionally for all
`n ≤ 3`. -/
theorem kupavskiiUniformCoreConjectureAt_of_le_three {n : ℕ} (hn : n ≤ 3) :
    KupavskiiUniformCoreConjectureAt n :=
  kupavskiiUniformCoreConjectureAt_of_kupavskiiCoreConjectureAt
    (kupavskiiCoreConjectureAt_of_le_three hn)

/-! ### Sharpness of the Full-Transversal Hypothesis and Non-Vacuity Witness -/

/-- Sharpness of the hypothesis `vertexCoverNum = m` in `KupavskiiCoreConjectureAt` at `m = 3`:
on `Fin 5`, the pairwise disjoint cores `K 0 = {0}`, `K 1 = {1, 2}`, `K 2 = {3, 4}`, excesses
`a = ![0, 1, 1]`, and nonempty parts `𝒦 0 = {{0}}`, `𝒦 1 = {{0, 1, 2}}`, `𝒦 2 = {{0, 3, 4}}`
satisfy core containment, `F.card = (K i).card + a i`, and pairwise intersection, with
`vertexCoverNum = 1 < 3` and `∑ i, a i = 2 < (3 : ℕ).choose 2`. -/
theorem exists_fin_five_core_intersecting_vertexCoverNum_lt :
    ∃ (K : Fin 3 → Finset (Fin 5)) (a : Fin 3 → ℕ) (𝒦 : Fin 3 → Finset (Finset (Fin 5))),
      (Pairwise fun i j ↦ Disjoint (K i) (K j)) ∧
        (∀ i, (𝒦 i).Nonempty) ∧
        (∀ i, ∀ F ∈ 𝒦 i, K i ⊆ F ∧ F.card = (K i).card + a i) ∧
        ((Finset.univ.biUnion 𝒦 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))).Intersecting ∧
        (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = 1 ∧
        ∑ i : Fin 3, a i < (3 : ℕ).choose 2 := by
  let K : Fin 3 → Finset (Fin 5) := ![{0}, {1, 2}, {3, 4}]
  let a : Fin 3 → ℕ := ![0, 1, 1]
  let 𝒦 : Fin 3 → Finset (Finset (Fin 5)) := ![{{0}}, {{0, 1, 2}}, {{0, 3, 4}}]
  refine ⟨K, a, 𝒦, fun i j hij ↦ ?_, by decide, by decide, ?_, ?_, by decide⟩
  · revert i j hij; decide
  · intro A hA B hB
    rw [Finset.mem_coe] at hA hB
    revert A B hA hB
    decide
  · refine le_antisymm ?_ ?_
    · have htr : (Finset.univ.biUnion 𝒦).IsTransversal ({0} : Finset (Fin 5)) := by
        rw [Finset.isTransversal_iff]
        decide
      have hvc := Finset.isVertexCover_toSimpleHypergraph_iff.mpr htr
      have hle := hvc.vertexCoverNum_le_encard
      rwa [Set.encard_coe_eq_coe_finsetCard ({0} : Finset (Fin 5)), Finset.card_singleton,
        Nat.cast_one] at hle
    · rw [Hypergraph.vertexCoverNum_def]
      refine le_sInf ?_
      rintro _ ⟨T, hT, rfl⟩
      have h0mem : ({0} : Finset (Fin 5)) ∈ Finset.univ.biUnion 𝒦 := by decide
      have he : (({0} : Finset (Fin 5)) : Set (Fin 5)) ∈
          (Finset.univ.biUnion 𝒦).toSimpleHypergraph.edgeSet :=
        Finset.coe_mem_edgeSet_toSimpleHypergraph_iff.mpr h0mem
      obtain ⟨x, _, hxT⟩ := (Hypergraph.isVertexCover_iff.mp hT) _ he
      exact Set.one_le_encard_iff_nonempty.mpr ⟨x, hxT⟩

/-- Non-vacuity and sharpness of the bound `(2 : ℕ).choose 2 = 1`: on `Fin 3`, the `2`-uniform
family with cores `K 0 = {0, 1}`, `K 1 = {2}`, excesses `a = ![0, 1]`, and parts
`𝒦 0 = {{0, 1}}`, `𝒦 1 = {{0, 2}, {1, 2}}` satisfies `IsCorePartitionedIntersecting K a 𝒦` and
achieves equality `∑ i, a i = (2 : ℕ).choose 2`. -/
theorem exists_isCorePartitionedIntersecting_fin_three :
    ∃ (K : Fin 2 → Finset (Fin 3)) (a : Fin 2 → ℕ) (𝒦 : Fin 2 → Finset (Finset (Fin 3))),
      (∀ i, a i ≤ 2 ∧ (K i).card = 2 - a i) ∧
        IsCorePartitionedIntersecting K a 𝒦 ∧
        ∑ i : Fin 2, a i = (2 : ℕ).choose 2 := by
  let K : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
  let a : Fin 2 → ℕ := ![0, 1]
  let 𝒦 : Fin 2 → Finset (Finset (Fin 3)) := ![{{0, 1}}, {{0, 2}, {1, 2}}]
  refine ⟨K, a, 𝒦, by decide, ?_, by decide⟩
  rw [isCorePartitionedIntersecting_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> decide, by decide, by decide, ?_, ?_⟩
  · revert i j hij; decide
  · intro A hA B hB
    rw [Finset.mem_coe] at hA hB
    revert A B hA hB
    decide
  · refine le_antisymm ?_ ?_
    · have htr : (Finset.univ.biUnion 𝒦).IsTransversal ({0, 1} : Finset (Fin 3)) := by
        rw [Finset.isTransversal_iff]
        decide
      have hvc := Finset.isVertexCover_toSimpleHypergraph_iff.mpr htr
      have hle := hvc.vertexCoverNum_le_encard
      have hc2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      rwa [Set.encard_coe_eq_coe_finsetCard ({0, 1} : Finset (Fin 3)), hc2] at hle
    · rw [Hypergraph.vertexCoverNum_def]
      refine le_sInf ?_
      rintro _ ⟨T, hT, rfl⟩
      by_contra hlt
      have hle1 : T.encard ≤ 1 := Order.le_of_lt_add_one (not_le.mp hlt)
      have hTfin : T.Finite := Set.finite_of_encard_le_coe hle1
      let T₀ : Finset (Fin 3) := hTfin.toFinset
      have hT₀c : T₀.card ≤ 1 := by
        have hc : (T₀.card : ℕ∞) ≤ 1 := by
          rwa [← Set.encard_coe_eq_coe_finsetCard, hTfin.coe_toFinset]
        exact_mod_cast hc
      have hT₀tr : (Finset.univ.biUnion 𝒦).IsTransversal T₀ := by
        rw [← Finset.isVertexCover_toSimpleHypergraph_iff]
        simpa [T₀] using hT
      have h01 := hT₀tr {0, 1} (by decide)
      have h02 := hT₀tr {0, 2} (by decide)
      have h12 := hT₀tr {1, 2} (by decide)
      obtain ⟨x, hx⟩ := hT₀tr {0, 1} (by decide)
      have hxT : x ∈ T₀ := (Finset.mem_inter.mp hx).1
      have hTsub : T₀ ⊆ {x} := fun y hy ↦
        Finset.mem_singleton.mpr (Finset.card_le_one.mp hT₀c y hy x hxT)
      have hTeq : T₀ = {x} := Finset.eq_of_subset_of_card_le hTsub
        (by simpa using Finset.Nonempty.card_pos ⟨x, hxT⟩)
      rw [hTeq] at h01 h02 h12
      fin_cases x
      · exact (by decide : ¬ (({0} : Finset (Fin 3)) ∩ {1, 2}).Nonempty) h12
      · exact (by decide : ¬ (({1} : Finset (Fin 3)) ∩ {0, 2}).Nonempty) h02
      · exact (by decide : ¬ (({2} : Finset (Fin 3)) ∩ {0, 1}).Nonempty) h01

private def pgCore {p : ℕ} [Fact p.Prime] :
    Unit ⊕ ZMod p → Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)
  | .inl () => ∅
  | .inr i => (Finset.univ : Finset (ZMod p)).image fun y ↦ Sum.inl (i, y)

private def pgLine {p : ℕ} [Fact p.Prime] (m b : ZMod p) :
    Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit) :=
  insert (Sum.inr (Sum.inl m))
    ((Finset.univ : Finset (ZMod p)).image fun x ↦ Sum.inl (x, m * x + b))

private def pgPart {p : ℕ} [Fact p.Prime] :
    Unit ⊕ ZMod p → Finset (Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit))
  | .inl () => (Finset.univ : Finset (ZMod p × ZMod p)).image fun q ↦ pgLine q.1 q.2
  | .inr i => {insert (Sum.inr (Sum.inr ())) (pgCore (.inr i))}

private lemma card_pgCore_inr (p : ℕ) [Fact p.Prime] (i : ZMod p) :
    (pgCore (.inr i)).card = p := by
  dsimp [pgCore]
  rw [Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro y₁ y₂ h
    have h1 := Sum.inl.inj h
    exact (Prod.mk.inj h1).2

private lemma card_pgLine (p : ℕ) [Fact p.Prime] (m b : ZMod p) :
    (pgLine m b).card = p + 1 := by
  dsimp [pgLine]
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro x₁ x₂ h
    have h1 := Sum.inl.inj h
    exact (Prod.mk.inj h1).1
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨x, hx⟩
    exact Sum.inl_ne_inr hx

private lemma exists_empty_core_uniform_partitioned_sum_eq_aux (p : ℕ) [Fact p.Prime] :
    ∃ (K : Fin (p + 1) → Finset ℕ) (a : Fin (p + 1) → ℕ)
      (𝒦 : Fin (p + 1) → Finset (Finset ℕ)),
      (∀ i, a i ≤ p + 1 ∧ (K i).card = (p + 1) - a i) ∧
        (Pairwise fun i j ↦ Disjoint (K i) (K j)) ∧
        (∀ i, (𝒦 i).Nonempty) ∧
        (∀ i, ∀ F ∈ 𝒦 i, K i ⊆ F ∧ F.card = (K i).card + a i) ∧
        ((Finset.univ.biUnion 𝒦 : Finset (Finset ℕ)) : Set (Finset ℕ)).Intersecting ∧
        (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = ((p + 1 : ℕ) : ℕ∞) ∧
        ∑ i : Fin (p + 1), a i = 2 * (p + 1) - 1 := by
  classical
  let V := (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit
  let eIdx : Unit ⊕ ZMod p ≃ Fin (p + 1) :=
    Fintype.equivFinOfCardEq (by simp [ZMod.card, add_comm])
  let a₀ : Unit ⊕ ZMod p → ℕ
    | .inl () => p + 1
    | .inr _ => 1
  let U : Finset V := Finset.univ
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hdisj₀ : Pairwise fun u v : Unit ⊕ ZMod p ↦ Disjoint (pgCore u) (pgCore v) := by
    intro u v huv
    rcases u with ⟨⟩ | i <;> rcases v with ⟨⟩ | j
    · exact False.elim (huv rfl)
    · simp [pgCore]
    · simp [pgCore]
    · rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [pgCore, Finset.mem_image, Finset.mem_univ, true_and] at hxi hxj
      obtain ⟨y₁, rfl⟩ := hxi
      obtain ⟨y₂, hy₂⟩ := hxj
      have h1 := (Prod.mk.inj (Sum.inl.inj hy₂)).1
      exact huv (congrArg Sum.inr h1.symm)
  have hne₀ : ∀ u : Unit ⊕ ZMod p, (pgPart u).Nonempty := by
    rintro (⟨⟩ | i)
    · exact ⟨pgLine 0 0, Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩⟩
    · exact ⟨_, Finset.mem_singleton_self _⟩
  have hcard₀ : ∀ u : Unit ⊕ ZMod p, a₀ u ≤ p + 1 ∧ (pgCore u).card = (p + 1) - a₀ u := by
    rintro (⟨⟩ | i)
    · simp [a₀, pgCore]
    · simp [a₀, card_pgCore_inr]
  have hsub₀ : ∀ u : Unit ⊕ ZMod p, ∀ F ∈ pgPart u,
      pgCore u ⊆ F ∧ F.card = (pgCore u).card + a₀ u := by
    rintro (⟨⟩ | i) F hF
    · obtain ⟨⟨m, b⟩, -, rfl⟩ := Finset.mem_image.mp hF
      simp [pgCore, a₀, card_pgLine]
    · rw [pgPart] at hF
      rw [Finset.mem_singleton.mp hF]
      refine ⟨Finset.subset_insert _ _, ?_⟩
      rw [Finset.card_insert_of_notMem, card_pgCore_inr]
      simp [pgCore]
  have hint₀ : ((Finset.univ.biUnion (pgPart (p := p)) : Finset (Finset V)) :
      Set (Finset V)).Intersecting := by
    intro F₁ hF₁ F₂ hF₂
    obtain ⟨u₁, -, hF₁u⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hF₁)
    obtain ⟨u₂, -, hF₂u⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hF₂)
    rcases u₁ with ⟨⟩ | i <;> rcases u₂ with ⟨⟩ | j
    · obtain ⟨⟨m₁, b₁⟩, -, rfl⟩ := Finset.mem_image.mp hF₁u
      obtain ⟨⟨m₂, b₂⟩, -, rfl⟩ := Finset.mem_image.mp hF₂u
      by_cases hm : m₁ = m₂
      · subst hm
        exact Finset.not_disjoint_iff.mpr
          ⟨Sum.inr (Sum.inl m₁), Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · let x : ZMod p := (b₂ - b₁) * (m₁ - m₂)⁻¹
        have hne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
        have hx_mul : (m₁ - m₂) * x = b₂ - b₁ := by
          dsimp [x]
          rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
        have hy : m₁ * x + b₁ = m₂ * x + b₂ := by
          calc m₁ * x + b₁ = m₂ * x + (m₁ - m₂) * x + b₁ := by ring
            _ = m₂ * x + (b₂ - b₁) + b₁ := by rw [hx_mul]
            _ = m₂ * x + b₂ := by ring
        refine Finset.not_disjoint_iff.mpr ⟨Sum.inl (x, m₁ * x + b₁), ?_, ?_⟩
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by rw [hy]⟩)
    · obtain ⟨⟨m, b⟩, -, rfl⟩ := Finset.mem_image.mp hF₁u
      rw [pgPart, Finset.mem_singleton] at hF₂u
      rw [hF₂u]
      refine Finset.not_disjoint_iff.mpr ⟨Sum.inl (j, m * j + b), ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m * j + b, Finset.mem_univ _, rfl⟩)
    · obtain ⟨⟨m, b⟩, -, rfl⟩ := Finset.mem_image.mp hF₂u
      rw [pgPart, Finset.mem_singleton] at hF₁u
      rw [hF₁u]
      refine Finset.not_disjoint_iff.mpr ⟨Sum.inl (i, m * i + b), ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m * i + b, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · rw [pgPart, Finset.mem_singleton] at hF₁u hF₂u
      rw [hF₁u, hF₂u]
      exact Finset.not_disjoint_iff.mpr
        ⟨Sum.inr (Sum.inr ()), Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
  have hvc₀ : (Finset.univ.biUnion (pgPart (p := p))).toSimpleHypergraph.vertexCoverNum =
      ((p + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · have hLmem : pgLine (0 : ZMod p) 0 ∈ Finset.univ.biUnion (pgPart (p := p)) :=
        Finset.mem_biUnion.mpr ⟨.inl (), Finset.mem_univ _,
          Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩⟩
      have htr : (Finset.univ.biUnion (pgPart (p := p))).IsTransversal (pgLine (0 : ZMod p) 0) :=
        fun F hF ↦ by
          obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp (hint₀ hLmem hF)
          exact ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
      have hvc := Finset.isVertexCover_toSimpleHypergraph_iff.mpr htr
      have hle := hvc.vertexCoverNum_le_encard
      rwa [Set.encard_coe_eq_coe_finsetCard, card_pgLine] at hle
    · rw [Hypergraph.vertexCoverNum_def]
      refine le_sInf ?_
      rintro _ ⟨T, hT, rfl⟩
      by_contra hlt
      have hle : T.encard ≤ p := Order.le_of_lt_add_one (not_le.mp hlt)
      have hTfin : T.Finite := Set.finite_of_encard_le_coe hle
      let T₀ : Finset V := hTfin.toFinset
      have hT₀c : T₀.card ≤ p := by
        have hc : (T₀.card : ℕ∞) ≤ p := by
          rwa [← Set.encard_coe_eq_coe_finsetCard, hTfin.coe_toFinset]
        exact_mod_cast hc
      have hT₀tr : (Finset.univ.biUnion (pgPart (p := p))).IsTransversal T₀ := by
        rw [← Finset.isVertexCover_toSimpleHypergraph_iff]
        simpa [T₀] using hT
      by_cases hx₀ : Sum.inr (Sum.inr ()) ∈ T₀
      · let T' : Finset V := T₀.erase (Sum.inr (Sum.inr ()))
        have hT'c : T'.card ≤ p - 1 := by
          have hcard_er : T'.card = T₀.card - 1 := Finset.card_erase_of_mem hx₀
          omega
        let S : Finset (ZMod p) := Finset.univ.filter fun m ↦ Sum.inr (Sum.inl m) ∈ T'
        have hSc : S.card ≤ T'.card := by
          refine Finset.card_le_card_of_injOn (fun m ↦ Sum.inr (Sum.inl m)) ?_ ?_
          · intro m hm
            exact (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
          · intro m₁ _ m₂ _ h
            exact Sum.inl.inj (Sum.inr.inj h)
        have hSlt : S.card < (Finset.univ : Finset (ZMod p)).card := by
          rw [Finset.card_univ, ZMod.card]; omega
        obtain ⟨m, hmS⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
          Nat.not_lt.mpr (Finset.card_le_card hsub) hSlt
        have hmT' : Sum.inr (Sum.inl m) ∉ T' := fun hm ↦
          (Finset.mem_sdiff.mp hmS).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
        have hhit : ∀ b : ZMod p, ∃ x : ZMod p, Sum.inl (x, m * x + b) ∈ T' := fun b ↦ by
          have hLmem : pgLine m b ∈ Finset.univ.biUnion (pgPart (p := p)) :=
            Finset.mem_biUnion.mpr ⟨.inl (), Finset.mem_univ _,
              Finset.mem_image.mpr ⟨(m, b), Finset.mem_univ _, rfl⟩⟩
          obtain ⟨v, hv⟩ := hT₀tr (pgLine m b) hLmem
          obtain ⟨hvT₀, hvL⟩ := Finset.mem_inter.mp hv
          rcases Finset.mem_insert.mp hvL with rfl | hv_img
          · have hvne : (Sum.inr (Sum.inl m) : V) ≠ Sum.inr (Sum.inr ()) := by simp
            exact False.elim (hmT' (Finset.mem_erase.mpr ⟨hvne, hvT₀⟩))
          · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv_img
            exact ⟨x, Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, hvT₀⟩⟩
        choose fx hfx using hhit
        have hpc : p ≤ T'.card := by
          rw [← ZMod.card p, ← Finset.card_univ]
          refine Finset.card_le_card_of_injOn (fun b ↦ Sum.inl (fx b, m * fx b + b))
            (fun b _ ↦ hfx b) (fun b₁ _ b₂ _ heq ↦ ?_)
          have h1 := Prod.mk.inj (Sum.inl.inj heq)
          have h2 : m * fx b₁ + b₁ = m * fx b₂ + b₂ := h1.2
          rw [h1.1] at h2
          exact add_left_cancel h2
        omega
      · have hhit_K : ∀ i : ZMod p, ∃ v, v ∈ T₀ ∩ pgCore (.inr i) := fun i ↦ by
          have hmem : insert (Sum.inr (Sum.inr ())) (pgCore (.inr i)) ∈
              Finset.univ.biUnion (pgPart (p := p)) :=
            Finset.mem_biUnion.mpr ⟨.inr i, Finset.mem_univ _, Finset.mem_singleton_self _⟩
          obtain ⟨v, hv⟩ := hT₀tr _ hmem
          obtain ⟨hvT₀, hvK⟩ := Finset.mem_inter.mp hv
          rcases Finset.mem_insert.mp hvK with rfl | hvK'
          · exact False.elim (hx₀ hvT₀)
          · exact ⟨v, Finset.mem_inter.mpr ⟨hvT₀, hvK'⟩⟩
        choose v hv using hhit_K
        have hvinj : Function.Injective v := fun i j heq ↦ by
          by_contra hne
          have hdis := hdisj₀ (fun h ↦ hne (Sum.inr.inj h))
          exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp (hv i)).2
            (heq ▸ (Finset.mem_inter.mp (hv j)).2)
        have himg_sub : Finset.univ.image v ⊆ T₀ := by
          intro w hw
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
          exact (Finset.mem_inter.mp (hv i)).1
        have hT₀_eq : Finset.univ.image v = T₀ := by
          refine Finset.eq_of_subset_of_card_le himg_sub ?_
          rw [Finset.card_image_of_injective _ hvinj, Finset.card_univ, ZMod.card]
          exact hT₀c
        have hv_form : ∀ i : ZMod p, ∃ y : ZMod p, v i = Sum.inl (i, y) := fun i ↦ by
          have hmem := (Finset.mem_inter.mp (hv i)).2
          simp only [pgCore, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          exact hmem.imp fun _ hy ↦ hy.symm
        choose f hf using hv_form
        let m : ZMod p := f 1 - f 0
        let g : ZMod p → ZMod p := fun i ↦ f i - m * i
        have hg01 : g 0 = g 1 := by
          dsimp [g, m]; ring
        have hnot_inj : ¬ Function.Injective g := fun hinj ↦
          (zero_ne_one : (0 : ZMod p) ≠ 1) (hinj hg01)
        have hnot_surj : ¬ Function.Surjective g :=
          fun hsurj ↦ hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
        dsimp [Function.Surjective] at hnot_surj
        push Not at hnot_surj
        obtain ⟨b, hb⟩ := hnot_surj
        have hLmem : pgLine m b ∈ Finset.univ.biUnion (pgPart (p := p)) :=
          Finset.mem_biUnion.mpr ⟨.inl (), Finset.mem_univ _,
            Finset.mem_image.mpr ⟨(m, b), Finset.mem_univ _, rfl⟩⟩
        obtain ⟨w, hw⟩ := hT₀tr (pgLine m b) hLmem
        obtain ⟨hwT₀, hwL⟩ := Finset.mem_inter.mp hw
        rw [← hT₀_eq, Finset.mem_image] at hwT₀
        obtain ⟨i, -, rfl⟩ := hwT₀
        rw [hf i] at hwL
        rcases Finset.mem_insert.mp hwL with h | h
        · exact Sum.inl_ne_inr h
        · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
          have hx' := Prod.mk.inj (Sum.inl.inj hx)
          have hfx : f i = m * i + b := by rw [← hx'.2, hx'.1]
          exact hb i (by dsimp [g]; rw [hfx]; ring)
  let K : Fin (p + 1) → Finset ℕ := fun i ↦ pushFinsetToNat U (pgCore (eIdx.symm i))
  let a : Fin (p + 1) → ℕ := fun i ↦ a₀ (eIdx.symm i)
  let 𝒦 : Fin (p + 1) → Finset (Finset ℕ) :=
    fun i ↦ (pgPart (eIdx.symm i)).image (pushFinsetToNat U)
  have hbiU : Finset.univ.biUnion 𝒦 =
      (Finset.univ.biUnion (pgPart (p := p))).image (pushFinsetToNat U) := by
    ext E
    simp only [𝒦, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, F, hF, rfl⟩
      exact ⟨F, ⟨eIdx.symm i, hF⟩, rfl⟩
    · rintro ⟨F, ⟨u, hF⟩, rfl⟩
      exact ⟨eIdx u, F, by simpa using hF, rfl⟩
  refine ⟨K, a, 𝒦, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ (hne₀ _).image _,
    fun i E hE ↦ ?_, ?_, ?_, ?_⟩
  · refine ⟨(hcard₀ _).1, ?_⟩
    rw [card_pushFinsetToNat_of_subset (Finset.subset_univ _), (hcard₀ _).2]
  · exact (disjoint_pushFinsetToNat_iff (Finset.subset_univ _)).mpr
      (hdisj₀ (eIdx.symm.injective.ne hij))
  · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hs, hc⟩ := hsub₀ _ F hF
    refine ⟨(subset_pushFinsetToNat_iff (Finset.subset_univ _)).mpr hs, ?_⟩
    rw [card_pushFinsetToNat_of_subset (Finset.subset_univ _),
      card_pushFinsetToNat_of_subset (Finset.subset_univ _), hc]
  · rw [hbiU]
    intro E₁ hE₁ E₂ hE₂
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₁)
    obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₂)
    rw [disjoint_pushFinsetToNat_iff (Finset.subset_univ _)]
    exact hint₀ hF₁ hF₂
  · rw [hbiU, vertexCoverNum_image_pushFinsetToNat fun _ _ ↦ Finset.subset_univ _]
    exact hvc₀
  · rw [Equiv.sum_comp eIdx.symm a₀, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton]
    simp only [a₀, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    omega

/-- Necessity of the core-nonemptiness condition `(∀ i, (K i).Nonempty)` in
`IsCorePartitionedIntersecting`: for every prime `p` (`n = p + 1`), the non-vertical lines of the
projective plane `PG(2, ZMod p)` together with `p` singleton parts around a shared apex yield an
`n`-uniform intersecting family partitioned into `n` cores (with one empty core `K_0 = ∅`,
excesses `(n, 1, ..., 1)`) having vertex cover number `n` and excess sum `2 * n - 1`. -/
theorem exists_empty_core_uniform_partitioned_sum_eq (p : ℕ) (hp : p.Prime) :
    ∃ (K : Fin (p + 1) → Finset ℕ) (a : Fin (p + 1) → ℕ)
      (𝒦 : Fin (p + 1) → Finset (Finset ℕ)),
      (∀ i, a i ≤ p + 1 ∧ (K i).card = (p + 1) - a i) ∧
        (Pairwise fun i j ↦ Disjoint (K i) (K j)) ∧
        (∀ i, (𝒦 i).Nonempty) ∧
        (∀ i, ∀ F ∈ 𝒦 i, K i ⊆ F ∧ F.card = (K i).card + a i) ∧
        ((Finset.univ.biUnion 𝒦 : Finset (Finset ℕ)) : Set (Finset ℕ)).Intersecting ∧
        (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = ((p + 1 : ℕ) : ℕ∞) ∧
        ∑ i : Fin (p + 1), a i = 2 * (p + 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact exists_empty_core_uniform_partitioned_sum_eq_aux p

/-- For every prime `p ≥ 5` (in particular `p = 5`, `n = 6`), allowing an empty core yields an
`n`-uniform core-partitioned intersecting family with vertex cover number `n` and
`∑ i, a i = 2 * n - 1 < n.choose 2`. -/
theorem exists_empty_core_uniform_partitioned_sum_lt_choose_two (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) :
    ∃ (K : Fin (p + 1) → Finset ℕ) (a : Fin (p + 1) → ℕ)
      (𝒦 : Fin (p + 1) → Finset (Finset ℕ)),
      (∀ i, a i ≤ p + 1 ∧ (K i).card = (p + 1) - a i) ∧
        (Pairwise fun i j ↦ Disjoint (K i) (K j)) ∧
        (∀ i, (𝒦 i).Nonempty) ∧
        (∀ i, ∀ F ∈ 𝒦 i, K i ⊆ F ∧ F.card = (K i).card + a i) ∧
        ((Finset.univ.biUnion 𝒦 : Finset (Finset ℕ)) : Set (Finset ℕ)).Intersecting ∧
        (Finset.univ.biUnion 𝒦).toSimpleHypergraph.vertexCoverNum = ((p + 1 : ℕ) : ℕ∞) ∧
        ∑ i : Fin (p + 1), a i = 2 * (p + 1) - 1 ∧
        ∑ i : Fin (p + 1), a i < (p + 1).choose 2 := by
  obtain ⟨K, a, 𝒦, hcard, hdisj, hne, hsub, hint, hvc, hsum⟩ :=
    exists_empty_core_uniform_partitioned_sum_eq p hp
  refine ⟨K, a, 𝒦, hcard, hdisj, hne, hsub, hint, hvc, hsum, ?_⟩
  rw [hsum, Nat.choose_two_right, Nat.add_sub_cancel]
  have hp_sq : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp5
  have hmul : 2 * (2 * (p + 1) - 1) < (p + 1) * p := by
    rw [add_mul, one_mul]
    omega
  have hdvd : 2 ∣ (p + 1) * p := by
    simpa [Nat.pred_eq_sub_one, add_tsub_cancel_right] using
      (Nat.even_mul_pred_self (p + 1)).two_dvd
  have := Nat.div_mul_cancel hdvd
  omega

end Finset
