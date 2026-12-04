module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Finite-Mesh Set Families and the Erdős–Jackson–Mauldin Decomposition Theorem

This module develops the combinatorial theory of degree-bounded (locally finite) indexed set
families and finite $r$-tuple intersections across distinct index classes, establishes the
cardinal-preserving and directed-continuity properties of the associated $\omega$-iterated
$r$-intersection closure operator on $s$-heavy subfamilies, and proves the transfinite covering
theorem of Erdős, Jackson, and Mauldin for sets of cardinality at most $\aleph_{\delta + n}$.

## Main declarations

- `PaperLib.Set.IsDegreeBoundedFamily`, `PaperLib.Set.isDegreeBoundedFamily_def`,
  `PaperLib.Set.isDegreeBoundedFamily_iff`, `PaperLib.Set.IsDegreeBoundedFamily.one_le`,
  `PaperLib.Set.IsDegreeBoundedFamily.comp_injective`,
  `PaperLib.Set.IsDegreeBoundedFamily.preimage_image`, `PaperLib.Set.IsDegreeBoundedFamily.trace`,
  `PaperLib.Set.isDegreeBoundedFamily_iff_iUnion_of_pairwise_disjoint`,
  `PaperLib.Set.isDegreeBoundedFamily_iff_iUnion_of_finite`: $s$-degree-bounded indexed
  hypergraphs, their permanence under injective reindexing and injective preimage traces, and
  characterizations via $\bigcup_i \mathcal{H}_i$ under pairwise disjointness or finite index sets.
- `PaperLib.Set.IsLocallyFiniteHypergraph`, `PaperLib.Set.isLocallyFiniteHypergraph_def`,
  `PaperLib.Set.isLocallyFiniteHypergraph_iff`,
  `PaperLib.Set.IsLocallyFiniteHypergraph.comp_injective`,
  `PaperLib.Set.IsLocallyFiniteHypergraph.preimage_image`,
  `PaperLib.Set.IsLocallyFiniteHypergraph.trace`: locally finite indexed hypergraphs (existence of
  some degree bound $s \ge 1$).
- `PaperLib.Set.HasFiniteTupleIntersections`, `PaperLib.Set.hasFiniteTupleIntersections_def`,
  `PaperLib.Set.hasFiniteTupleIntersections_iff`,
  `PaperLib.Set.HasFiniteTupleIntersections.comp_injective`,
  `PaperLib.Set.HasFiniteTupleIntersections.mono`,
  `PaperLib.Set.HasFiniteTupleIntersections.preimage_image`,
  `PaperLib.Set.HasFiniteTupleIntersections.trace`: finiteness of all $r$-fold intersections across
  $r$ distinct index classes.
- `PaperLib.Set.HasMesh`, `PaperLib.Set.hasMesh_def`, `PaperLib.Set.hasMesh_iff`,
  `PaperLib.Set.HasMesh.two_le`, `PaperLib.Set.HasMesh.hasFiniteTupleIntersections`,
  `PaperLib.Set.HasMesh.exists_infinite_iInter`, `PaperLib.Set.HasMesh.eq_of_hasMesh`,
  `PaperLib.Set.hasMesh_two_iff`: exact mesh $r \ge 2$ of an indexed set family and uniqueness of
  the mesh invariant.
- `PaperLib.Set.heavySubfamily`, `PaperLib.Set.tupleInterStep`, `PaperLib.Set.tupleInterClosure`,
  `PaperLib.Set.heavyIndexSet`: $s$-heavy subfamilies $\mathcal{G}_i(Y)$, one-step $r$-intersection
  closure $\mathrm{cl}(Y)$, $\omega$-closure $\mathrm{cl}^\omega(Y)$, and heavy index sets
  $B_Y(x)$, together with infinite cardinal bounds (`PaperLib.Set.mk_heavySubfamily_le`,
  `PaperLib.Set.mk_tupleInterStep_le`, `PaperLib.Set.mk_tupleInterClosure_le`), closure axioms
  (`PaperLib.Set.subset_tupleInterClosure`, `PaperLib.Set.tupleInterClosure_mono`,
  `PaperLib.Set.tupleInterStep_tupleInterClosure_eq`), directed-union and limit-ordinal continuity
  (`PaperLib.Set.tupleInterStep_iUnion_eq_of_directed`, `PaperLib.Set.tupleInterClosure_empty_eq`,
  `PaperLib.Set.tupleInterClosure_image_Iio_eq_biUnion_of_isSuccLimit`), and the heavy-index bound
  `Nat.card (PaperLib.Set.heavyIndexSet s ℋ Y x) ≤ r - 1` outside $\mathrm{cl}(Y)$
  (`PaperLib.Set.natCard_heavyIndexSet_le_sub_one`, `PaperLib.Set.mk_heavyIndexSet_le_sub_one`).
- `PaperLib.Set.exists_cover_card_inter_lt_aleph_of_hasFiniteTupleIntersections`,
  `PaperLib.Set.exists_cover_card_inter_lt_aleph_of_hasMesh`: the Erdős–Jackson–Mauldin
  decomposition theorem covering any set $X$ with $\#X \le \aleph_{\delta + n}$ by
  $(n + 1)(r - 1) + 1$ pieces whose intersections with every member of the corresponding family
  have cardinality strictly below $\aleph_\delta$.
- `PaperLib.Set.prodLineFamily`, `PaperLib.Set.isDegreeBoundedFamily_one_prodLineFamily`,
  `PaperLib.Set.hasMesh_two_prodLineFamily`,
  `PaperLib.Set.not_hasFiniteTupleIntersections_one_prodLineFamily`,
  `PaperLib.Set.exists_finite_fiber_cover_nat_prod`: unconditional benchmark witness under standard
  Lean axioms of mesh $2$ and $1$-degree-boundedness formed by vertical and horizontal fibers on
  product spaces and $\mathbb{N} \times \mathbb{N}$.

## References

- P. Erdős, S. Jackson, R. D. Mauldin, *On partitions of lines and space*, Fundamenta Mathematicae
  145 (1994), no. 2, 101–119.
- P. Erdős, S. Jackson, R. D. Mauldin, *On infinite partitions of lines and space*, Fundamenta
  Mathematicae 152 (1997), no. 1, 75–95.
- P. Komjáth, V. Totik, *Problems and Theorems in Classical Set Theory*, Problem Books in
  Mathematics, Springer, New York, 2006. DOI: `10.1007/0-387-36219-3`.
-/

public section

open Function Set
open scoped Cardinal Ordinal

universe u v w

namespace PaperLib.Set

/-! ### Locally finite hypergraphs, finite tuple intersections, and mesh -/

section Definitions

variable {X : Type u} {I : Type v} {J : Type w}

/-- An indexed family $\mathcal{H} = (\mathcal{H}_i)_{i \in I}$ of collections of subsets of $X$ is
*$s$-degree-bounded* if $s \ge 1$ and every $s$-element finite subset $F \subseteq X$ is contained
in at most finitely many indexed members $(i, H)$ with $H \in \mathcal{H}_i$. -/
def IsDegreeBoundedFamily (s : ℕ) (ℋ : I → Set (Set X)) : Prop :=
  1 ≤ s ∧ ∀ F : Finset X, F.card = s → {p : I × Set X | p.2 ∈ ℋ p.1 ∧ (F : Set X) ⊆ p.2}.Finite

theorem isDegreeBoundedFamily_def (s : ℕ) (ℋ : I → Set (Set X)) :
    IsDegreeBoundedFamily s ℋ =
      (1 ≤ s ∧
        ∀ F : Finset X, F.card = s → {p : I × Set X | p.2 ∈ ℋ p.1 ∧ (F : Set X) ⊆ p.2}.Finite) := by
  rfl

@[grind =]
theorem isDegreeBoundedFamily_iff {s : ℕ} {ℋ : I → Set (Set X)} :
    IsDegreeBoundedFamily s ℋ ↔
      1 ≤ s ∧
        ∀ F : Finset X, F.card = s → {p : I × Set X | p.2 ∈ ℋ p.1 ∧ (F : Set X) ⊆ p.2}.Finite :=
  Iff.rfl

/-- Positivity $1 \le s$ of the degree-bound parameter in `PaperLib.Set.IsDegreeBoundedFamily`. -/
theorem IsDegreeBoundedFamily.one_le {s : ℕ} {ℋ : I → Set (Set X)}
    (h : IsDegreeBoundedFamily s ℋ) : 1 ≤ s :=
  h.1

/-- Elimination of `PaperLib.Set.IsDegreeBoundedFamily` on an $s$-element `Finset`. -/
theorem IsDegreeBoundedFamily.finite_pairs {s : ℕ} {ℋ : I → Set (Set X)}
    (h : IsDegreeBoundedFamily s ℋ) {F : Finset X} (hF : F.card = s) :
    {p : I × Set X | p.2 ∈ ℋ p.1 ∧ (F : Set X) ⊆ p.2}.Finite :=
  h.2 F hF

/-- In an $s$-degree-bounded family, every $s$-element subset of $X$ lies in at most finitely many
members of each individual collection $\mathcal{H}_i$. -/
theorem IsDegreeBoundedFamily.finite_of_card_eq {s : ℕ} {ℋ : I → Set (Set X)}
    (h : IsDegreeBoundedFamily s ℋ) (i : I) {F : Finset X} (hF : F.card = s) :
    {H ∈ ℋ i | (F : Set X) ⊆ H}.Finite :=
  (h.finite_pairs hF).preimage (Prod.mk_right_injective i).injOn

/-- Monotonicity of $s$-degree-boundedness in the threshold $s \le s'$. -/
theorem IsDegreeBoundedFamily.mono_nat {s s' : ℕ} {ℋ : I → Set (Set X)}
    (h : IsDegreeBoundedFamily s ℋ) (hss' : s ≤ s') : IsDegreeBoundedFamily s' ℋ := by
  refine ⟨h.one_le.trans hss', fun F' hF' ↦ ?_⟩
  obtain ⟨F, hFF', hF⟩ := Finset.exists_subset_card_eq (hF' ▸ hss')
  exact (h.finite_pairs hF).subset fun p hp ↦ ⟨hp.1, Subset.trans (Finset.coe_subset.mpr hFF') hp.2⟩

/-- Injective reindexing preserves $s$-degree-boundedness. -/
theorem IsDegreeBoundedFamily.comp_injective {s : ℕ} {ℋ : I → Set (Set X)} {f : J → I}
    (hf : Injective f) (h : IsDegreeBoundedFamily s ℋ) :
    IsDegreeBoundedFamily s (ℋ ∘ f) :=
  ⟨h.one_le, fun _ hF ↦ (h.finite_pairs hF).preimage (hf.prodMap injective_id).injOn⟩

/-- Pulling back an $s$-degree-bounded family along an injective map $g : Y \to X$ preserves
$s$-degree-boundedness. -/
theorem IsDegreeBoundedFamily.preimage_image {Y : Type*} {s : ℕ} {ℋ : I → Set (Set X)}
    {g : Y → X} (hg : Injective g) (h : IsDegreeBoundedFamily s ℋ) :
    IsDegreeBoundedFamily s (fun i ↦ (fun H ↦ g ⁻¹' H) '' ℋ i) := by
  refine ⟨h.one_le, fun F hF ↦ ?_⟩
  let F' : Finset X := F.map ⟨g, hg⟩
  have hF' : F'.card = s := by rw [Finset.card_map, hF]
  refine ((h.finite_pairs hF').image (Prod.map id fun H ↦ g ⁻¹' H)).subset ?_
  rintro ⟨i, K⟩ ⟨⟨H, hH, rfl⟩, hFK⟩
  refine ⟨(i, H), ⟨hH, ?_⟩, rfl⟩
  intro x hx
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
  exact hFK (Finset.mem_coe.mpr hy)

/-- Restricting an $s$-degree-bounded family to traces on a subset $L \subseteq X$ preserves
$s$-degree-boundedness. -/
theorem IsDegreeBoundedFamily.trace {s : ℕ} {ℋ : I → Set (Set X)} (L : Set X)
    (h : IsDegreeBoundedFamily s ℋ) :
    IsDegreeBoundedFamily s (fun i ↦ (fun H ↦ (Subtype.val : L → X) ⁻¹' H) '' ℋ i) :=
  h.preimage_image Subtype.val_injective

private lemma finite_iUnion_of_isDegreeBoundedFamily {s : ℕ} {ℋ : I → Set (Set X)}
    (h : IsDegreeBoundedFamily s ℋ) {F : Finset X} (hF : F.card = s) :
    {H ∈ ⋃ i, ℋ i | (F : Set X) ⊆ H}.Finite := by
  refine ((h.finite_pairs hF).image Prod.snd).subset ?_
  rintro H ⟨hH, hFH⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hH
  exact ⟨(i, H), ⟨hi, hFH⟩, rfl⟩

/-- When the collections $\mathcal{H}_i$ are pairwise disjoint, $s$-degree-boundedness is
equivalent to requiring $s \ge 1$ and that every $s$-element subset of $X$ lies in finitely many
sets of $\bigcup_i \mathcal{H}_i$. -/
theorem isDegreeBoundedFamily_iff_iUnion_of_pairwise_disjoint {s : ℕ} {ℋ : I → Set (Set X)}
    (hdisj : Pairwise (Disjoint on ℋ)) :
    IsDegreeBoundedFamily s ℋ ↔
      1 ≤ s ∧ ∀ F : Finset X, F.card = s → {H ∈ ⋃ i, ℋ i | (F : Set X) ⊆ H}.Finite := by
  refine ⟨fun h ↦ ⟨h.one_le, fun _ hF ↦ finite_iUnion_of_isDegreeBoundedFamily h hF⟩,
    fun ⟨hs, h⟩ ↦ ⟨hs, fun F hF ↦ ?_⟩⟩
  refine Finite.of_finite_image (f := Prod.snd) ((h F hF).subset ?_) ?_
  · rintro H ⟨⟨i, H'⟩, ⟨hi, hFH⟩, rfl⟩
    exact ⟨mem_iUnion_of_mem i hi, hFH⟩
  · rintro ⟨i₁, H₁⟩ ⟨hi₁, -⟩ ⟨i₂, H₂⟩ ⟨hi₂, -⟩ hH
    dsimp only at hH
    subst hH
    have hi : i₁ = i₂ := by
      by_contra hne
      exact disjoint_left.mp (hdisj hne) hi₁ hi₂
    rw [hi]

/-- When the index type $I$ is finite, $s$-degree-boundedness is equivalent to requiring $s \ge 1$
and that every $s$-element subset of $X$ lies in finitely many sets of $\bigcup_i \mathcal{H}_i$. -/
theorem isDegreeBoundedFamily_iff_iUnion_of_finite [Finite I] {s : ℕ} {ℋ : I → Set (Set X)} :
    IsDegreeBoundedFamily s ℋ ↔
      1 ≤ s ∧ ∀ F : Finset X, F.card = s → {H ∈ ⋃ i, ℋ i | (F : Set X) ⊆ H}.Finite := by
  refine ⟨fun h ↦ ⟨h.one_le, fun _ hF ↦ finite_iUnion_of_isDegreeBoundedFamily h hF⟩,
    fun ⟨hs, h⟩ ↦ ⟨hs, fun F hF ↦ ?_⟩⟩
  refine (finite_univ.prod (h F hF)).subset ?_
  rintro ⟨i, H⟩ ⟨hi, hFH⟩
  exact ⟨mem_univ i, mem_iUnion_of_mem i hi, hFH⟩

/-- An indexed hypergraph $\mathcal{H} = (\mathcal{H}_i)_{i \in I}$ is *locally finite* if it is
$s$-degree-bounded for some integer $s \ge 1$. -/
def IsLocallyFiniteHypergraph (ℋ : I → Set (Set X)) : Prop :=
  ∃ s : ℕ, IsDegreeBoundedFamily s ℋ

theorem isLocallyFiniteHypergraph_def (ℋ : I → Set (Set X)) :
    IsLocallyFiniteHypergraph ℋ = (∃ s : ℕ, IsDegreeBoundedFamily s ℋ) := by
  rfl

@[grind =]
theorem isLocallyFiniteHypergraph_iff {ℋ : I → Set (Set X)} :
    IsLocallyFiniteHypergraph ℋ ↔ ∃ s : ℕ, IsDegreeBoundedFamily s ℋ :=
  Iff.rfl

/-- Any $s$-degree-bounded family is a locally finite hypergraph. -/
theorem IsDegreeBoundedFamily.isLocallyFiniteHypergraph {s : ℕ} {ℋ : I → Set (Set X)}
    (h : IsDegreeBoundedFamily s ℋ) : IsLocallyFiniteHypergraph ℋ :=
  ⟨s, h⟩

/-- Injective reindexing preserves local finiteness of hypergraphs. -/
theorem IsLocallyFiniteHypergraph.comp_injective {ℋ : I → Set (Set X)} {f : J → I}
    (hf : Injective f) (h : IsLocallyFiniteHypergraph ℋ) :
    IsLocallyFiniteHypergraph (ℋ ∘ f) :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.comp_injective hf⟩

/-- Pulling back a locally finite hypergraph along an injective map preserves local finiteness. -/
theorem IsLocallyFiniteHypergraph.preimage_image {Y : Type*} {ℋ : I → Set (Set X)} {g : Y → X}
    (hg : Injective g) (h : IsLocallyFiniteHypergraph ℋ) :
    IsLocallyFiniteHypergraph (fun i ↦ (fun H ↦ g ⁻¹' H) '' ℋ i) :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.preimage_image hg⟩

/-- Restricting a locally finite hypergraph to a subset $L \subseteq X$ preserves local
finiteness. -/
theorem IsLocallyFiniteHypergraph.trace {ℋ : I → Set (Set X)} (L : Set X)
    (h : IsLocallyFiniteHypergraph ℋ) :
    IsLocallyFiniteHypergraph (fun i ↦ (fun H ↦ (Subtype.val : L → X) ⁻¹' H) '' ℋ i) :=
  h.preimage_image Subtype.val_injective

/-- An indexed family $\mathcal{H} = (\mathcal{H}_i)_{i \in I}$ has *finite $r$-intersections* if
$r \ge 1$ and for every injective selection of indices $\sigma : \mathrm{Fin}\,r \hookrightarrow I$
and sets $H_m \in \mathcal{H}_{\sigma(m)}$, the intersection $\bigcap_{m} H_m$ is finite. -/
def HasFiniteTupleIntersections (r : ℕ) (ℋ : I → Set (Set X)) : Prop :=
  1 ≤ r ∧ ∀ (σ : Fin r → I), Injective σ →
    ∀ (H : Fin r → Set X), (∀ m, H m ∈ ℋ (σ m)) → (⋂ m, H m).Finite

theorem hasFiniteTupleIntersections_def (r : ℕ) (ℋ : I → Set (Set X)) :
    HasFiniteTupleIntersections r ℋ =
      (1 ≤ r ∧ ∀ (σ : Fin r → I), Injective σ →
        ∀ (H : Fin r → Set X), (∀ m, H m ∈ ℋ (σ m)) → (⋂ m, H m).Finite) := by
  rfl

@[grind =]
theorem hasFiniteTupleIntersections_iff {r : ℕ} {ℋ : I → Set (Set X)} :
    HasFiniteTupleIntersections r ℋ ↔
      1 ≤ r ∧ ∀ (σ : Fin r → I), Injective σ →
        ∀ (H : Fin r → Set X), (∀ m, H m ∈ ℋ (σ m)) → (⋂ m, H m).Finite :=
  Iff.rfl

/-- Positivity $1 \le r$ of the arity parameter in `PaperLib.Set.HasFiniteTupleIntersections`. -/
theorem HasFiniteTupleIntersections.one_le {r : ℕ} {ℋ : I → Set (Set X)}
    (h : HasFiniteTupleIntersections r ℋ) : 1 ≤ r :=
  h.1

/-- Elimination of `PaperLib.Set.HasFiniteTupleIntersections` on an injective $r$-tuple of
indices. -/
theorem HasFiniteTupleIntersections.finite_iInter {r : ℕ} {ℋ : I → Set (Set X)}
    (h : HasFiniteTupleIntersections r ℋ) {σ : Fin r → I} (hσ : Injective σ)
    {H : Fin r → Set X} (hH : ∀ m, H m ∈ ℋ (σ m)) :
    (⋂ m, H m).Finite :=
  h.2 σ hσ H hH

/-- Injective reindexing preserves finite $r$-intersections. -/
theorem HasFiniteTupleIntersections.comp_injective {r : ℕ} {ℋ : I → Set (Set X)} {f : J → I}
    (hf : Injective f) (h : HasFiniteTupleIntersections r ℋ) :
    HasFiniteTupleIntersections r (ℋ ∘ f) :=
  ⟨h.one_le, fun _ hσ _ hH ↦ h.finite_iInter (hf.comp hσ) hH⟩

/-- Monotonicity of finite $r$-intersections in the arity $r \le r'$. -/
theorem HasFiniteTupleIntersections.mono {r r' : ℕ} {ℋ : I → Set (Set X)}
    (h : HasFiniteTupleIntersections r ℋ) (hrr' : r ≤ r') :
    HasFiniteTupleIntersections r' ℋ := by
  refine ⟨h.one_le.trans hrr', fun σ hσ H hH ↦ ?_⟩
  let ι : Fin r ↪ Fin r' := Fin.castLEEmb hrr'
  refine (h.finite_iInter (hσ.comp ι.injective) (fun m ↦ hH (ι m))).subset ?_
  exact fun _ hx ↦ mem_iInter.mpr fun m ↦ mem_iInter.mp hx (ι m)

/-- Pulling back a family with finite $r$-intersections along an injective map $g : Y \to X$
preserves finite $r$-intersections. -/
theorem HasFiniteTupleIntersections.preimage_image {Y : Type*} {r : ℕ} {ℋ : I → Set (Set X)}
    {g : Y → X} (hg : Injective g) (h : HasFiniteTupleIntersections r ℋ) :
    HasFiniteTupleIntersections r (fun i ↦ (fun H ↦ g ⁻¹' H) '' ℋ i) := by
  refine ⟨h.one_le, fun _ hσ K hK ↦ ?_⟩
  choose H hH_mem hH_pre using hK
  have heq : (⋂ m, K m) = g ⁻¹' (⋂ m, H m) := by
    ext y
    simp only [mem_iInter, mem_preimage, ← hH_pre]
  rw [heq]
  exact (h.finite_iInter hσ hH_mem).preimage hg.injOn

/-- Restricting a family with finite $r$-intersections to traces on $L \subseteq X$ preserves
finite $r$-intersections. -/
theorem HasFiniteTupleIntersections.trace {r : ℕ} {ℋ : I → Set (Set X)} (L : Set X)
    (h : HasFiniteTupleIntersections r ℋ) :
    HasFiniteTupleIntersections r (fun i ↦ (fun H ↦ (Subtype.val : L → X) ⁻¹' H) '' ℋ i) :=
  h.preimage_image Subtype.val_injective

/-- An indexed family $\mathcal{H} = (\mathcal{H}_i)_{i \in I}$ has *mesh $r$* if $r \ge 2$,
$\mathcal{H}$ has finite $r$-intersections, and for every integer $k$ with $2 \le k < r$,
$\mathcal{H}$ does not have finite $k$-intersections. -/
def HasMesh (r : ℕ) (ℋ : I → Set (Set X)) : Prop :=
  2 ≤ r ∧ HasFiniteTupleIntersections r ℋ ∧
    ∀ k : ℕ, 2 ≤ k → k < r → ¬ HasFiniteTupleIntersections k ℋ

theorem hasMesh_def (r : ℕ) (ℋ : I → Set (Set X)) :
    HasMesh r ℋ =
      (2 ≤ r ∧ HasFiniteTupleIntersections r ℋ ∧
        ∀ k : ℕ, 2 ≤ k → k < r → ¬ HasFiniteTupleIntersections k ℋ) := by
  rfl

@[grind =]
theorem hasMesh_iff {r : ℕ} {ℋ : I → Set (Set X)} :
    HasMesh r ℋ ↔
      2 ≤ r ∧ HasFiniteTupleIntersections r ℋ ∧
        ∀ k : ℕ, 2 ≤ k → k < r → ¬ HasFiniteTupleIntersections k ℋ :=
  Iff.rfl

/-- Lower bound $2 \le r$ when $\mathcal{H}$ has mesh $r$. -/
theorem HasMesh.two_le {r : ℕ} {ℋ : I → Set (Set X)} (h : HasMesh r ℋ) : 2 ≤ r :=
  h.1

/-- Extraction of `PaperLib.Set.HasFiniteTupleIntersections r ℋ` from
`PaperLib.Set.HasMesh r ℋ`. -/
theorem HasMesh.hasFiniteTupleIntersections {r : ℕ} {ℋ : I → Set (Set X)} (h : HasMesh r ℋ) :
    HasFiniteTupleIntersections r ℋ :=
  h.2.1

/-- Minimality of the mesh $r$: for every $k$ with $2 \le k < r$, $\mathcal{H}$ fails to have
finite $k$-intersections. -/
theorem HasMesh.not_hasFiniteTupleIntersections {r k : ℕ} {ℋ : I → Set (Set X)}
    (h : HasMesh r ℋ) (hk : 2 ≤ k) (hkr : k < r) :
    ¬ HasFiniteTupleIntersections k ℋ :=
  h.2.2 k hk hkr

/-- If $\mathcal{H}$ has mesh $r$ and $2 \le k < r$, there exist $k$ distinct indices and members
whose intersection is infinite. -/
theorem HasMesh.exists_infinite_iInter {r k : ℕ} {ℋ : I → Set (Set X)}
    (h : HasMesh r ℋ) (hk : 2 ≤ k) (hkr : k < r) :
    ∃ σ : Fin k → I, Injective σ ∧ ∃ H : Fin k → Set X,
      (∀ m, H m ∈ ℋ (σ m)) ∧ (⋂ m, H m).Infinite := by
  have hnot := h.not_hasFiniteTupleIntersections hk hkr
  rw [hasFiniteTupleIntersections_iff] at hnot
  push Not at hnot
  exact hnot (by omega)

/-- Uniqueness of the mesh invariant: if $\mathcal{H}$ has both mesh $r_1$ and mesh $r_2$, then
$r_1 = r_2$. -/
theorem HasMesh.eq_of_hasMesh {r₁ r₂ : ℕ} {ℋ : I → Set (Set X)}
    (h₁ : HasMesh r₁ ℋ) (h₂ : HasMesh r₂ ℋ) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (h₂.not_hasFiniteTupleIntersections h₁.two_le hlt h₁.hasFiniteTupleIntersections).elim
  · rfl
  · exact (h₁.not_hasFiniteTupleIntersections h₂.two_le hgt h₂.hasFiniteTupleIntersections).elim

/-- Having mesh $2$ is equivalent to having finite $2$-intersections. -/
theorem hasMesh_two_iff {ℋ : I → Set (Set X)} :
    HasMesh 2 ℋ ↔ HasFiniteTupleIntersections 2 ℋ := by
  rw [hasMesh_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨le_rfl, h, fun k hk hlt ↦ by omega⟩⟩

end Definitions

/-! ### Bounded heavy subfamilies and the $r$-intersection closure operator -/

section ClosureOperator

variable {X : Type u} {I : Type v}

/-- The *$s$-heavy subfamily* $\mathcal{G}_i(Y)$ consisting of all sets $H \in \mathcal{H}_i$
whose intersection with $Y$ contains at least $s$ distinct points. -/
def heavySubfamily (s : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) (i : I) : Set (Set X) :=
  {H ∈ ℋ i | ∃ F : Finset X, F.card = s ∧ (F : Set X) ⊆ H ∩ Y}

theorem heavySubfamily_def (s : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) (i : I) :
    heavySubfamily s ℋ Y i =
      {H ∈ ℋ i | ∃ F : Finset X, F.card = s ∧ (F : Set X) ⊆ H ∩ Y} := by
  rfl

@[grind =]
theorem mem_heavySubfamily_iff {s : ℕ} {ℋ : I → Set (Set X)} {Y : Set X} {i : I} {H : Set X} :
    H ∈ heavySubfamily s ℋ Y i ↔
      H ∈ ℋ i ∧ ∃ F : Finset X, F.card = s ∧ (F : Set X) ⊆ H ∩ Y :=
  Iff.rfl

/-- Cardinal characterization of `PaperLib.Set.heavySubfamily`: a set $H \in \mathcal{H}_i$
belongs to $\mathcal{G}_i(Y)$ if and only if $(s : \mathrm{Cardinal}) \le \#(H \cap Y)$. -/
theorem mem_heavySubfamily_iff_natCast_le_mk {s : ℕ} {ℋ : I → Set (Set X)} {Y : Set X}
    {i : I} {H : Set X} :
    H ∈ heavySubfamily s ℋ Y i ↔ H ∈ ℋ i ∧ (s : Cardinal.{u}) ≤ #(H ∩ Y : Set X) := by
  rw [mem_heavySubfamily_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨F, hcard, hsub⟩
    calc (s : Cardinal.{u})
      _ = (F.card : Cardinal.{u}) := by rw [hcard]
      _ = #(F : Set X) := Cardinal.mk_coe_finset.symm
      _ ≤ #(H ∩ Y : Set X) := Cardinal.mk_le_mk_of_subset hsub
  · intro hle
    rcases (H ∩ Y).finite_or_infinite with hfin | hinf
    · classical
      let T : Finset X := hfin.toFinset
      have hcardT : s ≤ T.card := by
        have hmk : #(H ∩ Y : Set X) = (T.card : Cardinal.{u}) := by
          rw [← hfin.coe_toFinset, Finset.coe_sort_coe, Cardinal.mk_coe_finset]
        exact Nat.cast_le.mp (hle.trans_eq hmk)
      obtain ⟨F, hFT, hFcard⟩ := Finset.exists_subset_card_eq hcardT
      exact ⟨F, hFcard, Subset.trans (Finset.coe_subset.mpr hFT) hfin.coe_toFinset.subset⟩
    · obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq s
      exact ⟨F, hFcard, hFsub⟩

/-- Every $s$-heavy subfamily $\mathcal{G}_i(Y)$ is a subset of $\mathcal{H}_i$. -/
theorem heavySubfamily_subset (s : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) (i : I) :
    heavySubfamily s ℋ Y i ⊆ ℋ i :=
  fun _ hH ↦ hH.1

/-- Monotonicity of `PaperLib.Set.heavySubfamily` in the set $Y$. -/
theorem heavySubfamily_mono {s : ℕ} {ℋ : I → Set (Set X)} {Y₁ Y₂ : Set X} (hY : Y₁ ⊆ Y₂)
    (i : I) : heavySubfamily s ℋ Y₁ i ⊆ heavySubfamily s ℋ Y₂ i :=
  fun _ ⟨hH, F, hcard, hsub⟩ ↦ ⟨hH, F, hcard, Subset.trans hsub (inter_subset_inter_right _ hY)⟩

/-- When $s \ge 1$, the $s$-heavy subfamily over $\emptyset$ is empty. -/
theorem heavySubfamily_empty_of_one_le {s : ℕ} (hs : 1 ≤ s) (ℋ : I → Set (Set X)) (i : I) :
    heavySubfamily s ℋ ∅ i = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun H ⟨_, F, hcard, hsub⟩ ↦ ?_
  rw [inter_empty, subset_empty_iff, Finset.coe_eq_empty] at hsub
  subst hsub
  simp only [Finset.card_empty] at hcard
  omega

/-- The one-step $r$-intersection closure operator
$\mathrm{cl}(Y) = Y \cup \bigcup \{\bigcap_{m=1}^r H_m \mid \sigma \text{ injective},\;
H_m \in \mathcal{G}_{\sigma(m)}(Y)\}$. -/
def tupleInterStep (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) : Set X :=
  Y ∪ {x : X | ∃ σ : Fin r → I, Injective σ ∧
    ∃ H : Fin r → Set X, (∀ m, H m ∈ heavySubfamily s ℋ Y (σ m)) ∧ x ∈ ⋂ m, H m}

theorem tupleInterStep_def (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) :
    tupleInterStep s r ℋ Y =
      (Y ∪ {x : X | ∃ σ : Fin r → I, Injective σ ∧
        ∃ H : Fin r → Set X, (∀ m, H m ∈ heavySubfamily s ℋ Y (σ m)) ∧ x ∈ ⋂ m, H m}) := by
  rfl

@[grind =]
theorem mem_tupleInterStep_iff {s r : ℕ} {ℋ : I → Set (Set X)} {Y : Set X} {x : X} :
    x ∈ tupleInterStep s r ℋ Y ↔
      x ∈ Y ∨ ∃ σ : Fin r → I, Injective σ ∧
        ∃ H : Fin r → Set X, (∀ m, H m ∈ heavySubfamily s ℋ Y (σ m)) ∧ x ∈ ⋂ m, H m :=
  Iff.rfl

/-- Extensiveness of one-step $r$-intersection closure: $Y \subseteq \mathrm{cl}(Y)$. -/
theorem subset_tupleInterStep (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) :
    Y ⊆ tupleInterStep s r ℋ Y :=
  subset_union_left

/-- Any $r$-fold intersection of sets from distinct $s$-heavy subfamilies lies in
`PaperLib.Set.tupleInterStep s r ℋ Y`. -/
theorem iInter_subset_tupleInterStep {s r : ℕ} {ℋ : I → Set (Set X)} {Y : Set X}
    {σ : Fin r → I} (hσ : Injective σ) {H : Fin r → Set X}
    (hH : ∀ m, H m ∈ heavySubfamily s ℋ Y (σ m)) :
    (⋂ m, H m) ⊆ tupleInterStep s r ℋ Y :=
  fun _ hx ↦ Or.inr ⟨σ, hσ, H, hH, hx⟩

/-- Monotonicity of `PaperLib.Set.tupleInterStep` in $Y$. -/
theorem tupleInterStep_mono {s r : ℕ} {ℋ : I → Set (Set X)} {Y₁ Y₂ : Set X} (hY : Y₁ ⊆ Y₂) :
    tupleInterStep s r ℋ Y₁ ⊆ tupleInterStep s r ℋ Y₂ := by
  rintro x (hx | ⟨σ, hσ, H, hH, hx⟩)
  · exact Or.inl (hY hx)
  · exact Or.inr ⟨σ, hσ, H, fun m ↦ heavySubfamily_mono hY (σ m) (hH m), hx⟩

/-- When $s \ge 1$ and $r \ge 1$, the one-step closure of $\emptyset$ is $\emptyset$. -/
theorem tupleInterStep_empty_eq {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (ℋ : I → Set (Set X)) :
    tupleInterStep s r ℋ ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rcases hx with hx | ⟨σ, -, H, hH, -⟩
  · exact hx
  · have hmem := hH ⟨0, hr⟩
    rw [heavySubfamily_empty_of_one_le hs] at hmem
    exact hmem

/-- The $\omega$-iterated $r$-intersection closure
$\mathrm{cl}^\omega(Y) = \bigcup_{k \in \mathbb{N}} \mathrm{cl}^k(Y)$. -/
def tupleInterClosure (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) : Set X :=
  ⋃ k : ℕ, (tupleInterStep s r ℋ)^[k] Y

theorem tupleInterClosure_def (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) :
    tupleInterClosure s r ℋ Y = ⋃ k : ℕ, (tupleInterStep s r ℋ)^[k] Y := by
  rfl

@[grind =]
theorem mem_tupleInterClosure_iff {s r : ℕ} {ℋ : I → Set (Set X)} {Y : Set X} {x : X} :
    x ∈ tupleInterClosure s r ℋ Y ↔ ∃ k : ℕ, x ∈ (tupleInterStep s r ℋ)^[k] Y :=
  mem_iUnion

private lemma iterate_tupleInterStep_mono (s r : ℕ) (ℋ : I → Set (Set X)) :
    ∀ (k : ℕ) {Y₁ Y₂ : Set X}, Y₁ ⊆ Y₂ →
      (tupleInterStep s r ℋ)^[k] Y₁ ⊆ (tupleInterStep s r ℋ)^[k] Y₂
  | 0, _, _, hY => hY
  | k + 1, _, _, hY => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact tupleInterStep_mono (iterate_tupleInterStep_mono s r ℋ k hY)

private lemma iterate_tupleInterStep_mono_nat (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) :
    Monotone (fun k : ℕ ↦ (tupleInterStep s r ℋ)^[k] Y) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact subset_tupleInterStep s r ℋ _

/-- Extensiveness of the $\omega$-closure: $Y \subseteq \mathrm{cl}^\omega(Y)$. -/
theorem subset_tupleInterClosure (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) :
    Y ⊆ tupleInterClosure s r ℋ Y :=
  fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩

/-- Monotonicity of `PaperLib.Set.tupleInterClosure` in $Y$. -/
theorem tupleInterClosure_mono {s r : ℕ} {ℋ : I → Set (Set X)} {Y₁ Y₂ : Set X} (hY : Y₁ ⊆ Y₂) :
    tupleInterClosure s r ℋ Y₁ ⊆ tupleInterClosure s r ℋ Y₂ :=
  iUnion_mono fun k ↦ iterate_tupleInterStep_mono s r ℋ k hY

/-- Minimality of `PaperLib.Set.tupleInterClosure`: if $Y \subseteq W$ and $\mathrm{cl}(W) = W$,
then $\mathrm{cl}^\omega(Y) \subseteq W$. -/
theorem tupleInterClosure_minimal {s r : ℕ} {ℋ : I → Set (Set X)} {Y W : Set X}
    (hYW : Y ⊆ W) (hW : tupleInterStep s r ℋ W = W) :
    tupleInterClosure s r ℋ Y ⊆ W := by
  refine iUnion_subset fun k ↦ ?_
  induction k with
  | zero => exact hYW
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hW]
    exact tupleInterStep_mono ih

private lemma exists_superset_of_directed {Γ : Type*} [Nonempty Γ] {Z : Γ → Set X}
    (hdir : Directed (· ⊆ ·) Z) (S : Finset Γ) :
    ∃ γ₀ : Γ, ∀ γ ∈ S, Z γ ⊆ Z γ₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary Γ, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert γ₁ S' _ ih =>
    obtain ⟨γ₂, hγ₂⟩ := ih
    obtain ⟨γ₀, h₁, h₂⟩ := hdir γ₁ γ₂
    refine ⟨γ₀, fun γ hγ ↦ ?_⟩
    rcases Finset.mem_insert.mp hγ with rfl | hγ'
    · exact h₁
    · exact Subset.trans (hγ₂ γ hγ') h₂

/-- Continuity of `PaperLib.Set.tupleInterStep` over nonempty directed unions of subsets of $X$. -/
theorem tupleInterStep_iUnion_of_directed {Γ : Type*} [Nonempty Γ] (s r : ℕ)
    (ℋ : I → Set (Set X)) {Z : Γ → Set X} (hdir : Directed (· ⊆ ·) Z) :
    tupleInterStep s r ℋ (⋃ γ, Z γ) = ⋃ γ, tupleInterStep s r ℋ (Z γ) := by
  apply Subset.antisymm
  · rintro x (hx | ⟨σ, hσ, H, hH, hx⟩)
    · obtain ⟨γ, hγ⟩ := mem_iUnion.mp hx
      exact mem_iUnion_of_mem γ (subset_tupleInterStep s r ℋ (Z γ) hγ)
    · classical
      choose F hFcard hFsub using fun m ↦ (hH m).2
      let U : Finset X := Finset.univ.biUnion F
      have hU : ∀ z : U, ∃ γ : Γ, z.1 ∈ Z γ := by
        rintro ⟨z, hz⟩
        obtain ⟨m, -, hzm⟩ := Finset.mem_biUnion.mp hz
        exact mem_iUnion.mp ((hFsub m (Finset.mem_coe.mpr hzm)).2)
      choose g hg using hU
      obtain ⟨γ₀, hγ₀⟩ := exists_superset_of_directed hdir (Finset.univ.image g)
      have hHγ₀ : ∀ m, H m ∈ heavySubfamily s ℋ (Z γ₀) (σ m) := fun m ↦
        ⟨(hH m).1, F m, hFcard m, fun z hz ↦ ⟨(hFsub m hz).1, by
          have hzU : z ∈ U := Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, Finset.mem_coe.mp hz⟩
          exact hγ₀ (g ⟨z, hzU⟩) (Finset.mem_image_of_mem g (Finset.mem_univ _)) (hg ⟨z, hzU⟩)⟩⟩
      exact mem_iUnion_of_mem γ₀ (iInter_subset_tupleInterStep hσ hHγ₀ hx)
  · exact iUnion_subset fun γ ↦ tupleInterStep_mono (subset_iUnion Z γ)

/-- Stability of $\mathrm{cl}(Z) = Z$ under nonempty directed unions. -/
theorem tupleInterStep_iUnion_eq_of_directed {Γ : Type*} [Nonempty Γ] {s r : ℕ}
    {ℋ : I → Set (Set X)} {Z : Γ → Set X} (hdir : Directed (· ⊆ ·) Z)
    (hclosed : ∀ γ, tupleInterStep s r ℋ (Z γ) = Z γ) :
    tupleInterStep s r ℋ (⋃ γ, Z γ) = ⋃ γ, Z γ := by
  rw [tupleInterStep_iUnion_of_directed s r ℋ hdir]
  exact iUnion_congr hclosed

/-- The $\omega$-closure $\mathrm{cl}^\omega(Y)$ is closed under one-step $r$-intersection closure:
$\mathrm{cl}(\mathrm{cl}^\omega(Y)) = \mathrm{cl}^\omega(Y)$. -/
@[simp]
theorem tupleInterStep_tupleInterClosure_eq (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) :
    tupleInterStep s r ℋ (tupleInterClosure s r ℋ Y) = tupleInterClosure s r ℋ Y := by
  apply Subset.antisymm
  · rw [tupleInterClosure_def,
      tupleInterStep_iUnion_of_directed s r ℋ
        (iterate_tupleInterStep_mono_nat s r ℋ Y).directed_le]
    refine iUnion_subset fun k ↦ ?_
    rw [← Function.iterate_succ_apply' (tupleInterStep s r ℋ) k Y]
    exact subset_iUnion (fun n : ℕ ↦ (tupleInterStep s r ℋ)^[n] Y) (k + 1)
  · exact subset_tupleInterStep s r ℋ _

/-- Idempotence of the $\omega$-closure operator:
$\mathrm{cl}^\omega(\mathrm{cl}^\omega(Y)) = \mathrm{cl}^\omega(Y)$. -/
@[simp]
theorem tupleInterClosure_idem (s r : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) :
    tupleInterClosure s r ℋ (tupleInterClosure s r ℋ Y) = tupleInterClosure s r ℋ Y :=
  Subset.antisymm
    (tupleInterClosure_minimal Subset.rfl (tupleInterStep_tupleInterClosure_eq s r ℋ Y))
    (subset_tupleInterClosure s r ℋ _)

/-- When $s \ge 1$ and $r \ge 1$, the $\omega$-closure of $\emptyset$ is $\emptyset$. -/
theorem tupleInterClosure_empty_eq {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (ℋ : I → Set (Set X)) :
    tupleInterClosure s r ℋ ∅ = ∅ :=
  subset_empty_iff.mp (tupleInterClosure_minimal Subset.rfl (tupleInterStep_empty_eq hs hr ℋ))

/-- Continuity of the ordinal prefix closures
$Y_\alpha = \mathrm{cl}^\omega(\{x_\beta \mid \beta < \alpha\})$ at every limit ordinal
$\lambda$: $Y_\lambda = \bigcup_{\beta < \lambda} Y_\beta$. -/
theorem tupleInterClosure_image_Iio_eq_biUnion_of_isSuccLimit (s r : ℕ) (ℋ : I → Set (Set X))
    (x : Ordinal.{u} → X) {lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam) :
    tupleInterClosure s r ℋ (x '' Iio lam) =
      ⋃ β < lam, tupleInterClosure s r ℋ (x '' Iio β) := by
  apply Subset.antisymm
  · let Z : Iio lam → Set X := fun β ↦ tupleInterClosure s r ℋ (x '' Iio β.1)
    have hne : Nonempty (Iio lam) := ⟨⟨0, hlam.bot_lt⟩⟩
    have hmono : Monotone Z := fun _ _ hβ ↦ tupleInterClosure_mono (image_mono (Iio_subset_Iio hβ))
    have hclosed : tupleInterStep s r ℋ (⋃ β : Iio lam, Z β) = ⋃ β : Iio lam, Z β :=
      tupleInterStep_iUnion_eq_of_directed hmono.directed_le fun _ ↦
        tupleInterStep_tupleInterClosure_eq s r ℋ _
    have hsub : x '' Iio lam ⊆ ⋃ β : Iio lam, Z β := by
      rintro _ ⟨β, hβ, rfl⟩
      refine mem_iUnion_of_mem ⟨Order.succ β, hlam.succ_lt hβ⟩ ?_
      exact subset_tupleInterClosure s r ℋ _ ⟨β, Order.lt_succ β, rfl⟩
    refine Subset.trans (tupleInterClosure_minimal hsub hclosed) fun z hz ↦ ?_
    obtain ⟨⟨β, hβ⟩, hzβ⟩ := mem_iUnion.mp hz
    exact mem_biUnion hβ hzβ
  · exact iUnion₂_subset fun β hβ ↦ tupleInterClosure_mono (image_mono (Iio_subset_Iio hβ.le))

/-- Uniform predecessor-successor representation of ordinal prefix closures when $s \ge 1$ and
$r \ge 1$: for every ordinal $\alpha$, $Y_\alpha = \bigcup_{\beta < \alpha} Y_{\beta + 1}$. -/
theorem tupleInterClosure_image_Iio_eq_biUnion_add_one {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (ℋ : I → Set (Set X)) (x : Ordinal.{u} → X) (α : Ordinal.{u}) :
    tupleInterClosure s r ℋ (x '' Iio α) =
      ⋃ β < α, tupleInterClosure s r ℋ (x '' Iio (β + 1)) := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [tupleInterClosure_empty_eq hs hr ℋ]
  | add_one γ _ =>
    have hlt : γ < γ + 1 := Order.succ_eq_add_one γ ▸ Order.lt_succ γ
    refine Subset.antisymm (fun _ hz ↦ mem_iUnion₂.mpr ⟨γ, hlt, hz⟩) ?_
    exact iUnion₂_subset fun β hβ ↦
      tupleInterClosure_mono (image_mono (Iio_subset_Iio (Order.add_one_le_of_lt hβ)))
  | limit α hlim _ =>
    rw [tupleInterClosure_image_Iio_eq_biUnion_of_isSuccLimit s r ℋ x hlim]
    refine Subset.antisymm (iUnion₂_subset fun β hβ ↦ ?_) (iUnion₂_subset fun β hβ ↦ ?_)
    · have hle : β ≤ β + 1 := Order.succ_eq_add_one β ▸ Order.le_succ β
      exact fun _ hz ↦ mem_iUnion₂.mpr
        ⟨β, hβ, tupleInterClosure_mono (image_mono (Iio_subset_Iio hle)) hz⟩
    · have hsucc : β + 1 < α := Order.succ_eq_add_one β ▸ hlim.succ_lt hβ
      exact fun _ hz ↦ mem_iUnion₂.mpr ⟨β + 1, hsucc, hz⟩

/-! #### Infinite cardinal preservation bounds -/

private lemma mk_iUnion_le_of_le {α ι : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hι : #ι ≤ μ) (A : ι → Set α) (hA : ∀ j, #(A j) ≤ μ) :
    #(⋃ j, A j) ≤ μ :=
  calc #(⋃ j, A j)
    _ ≤ Cardinal.sum fun j ↦ #(A j) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum fun _ : ι ↦ μ := Cardinal.sum_le_sum _ _ hA
    _ = #ι * μ := by simp
    _ ≤ μ := Cardinal.mul_le_of_le hμ hι le_rfl

private lemma mk_pi_fin_le :
    ∀ (r : ℕ) {β : Fin r → Type u} {μ : Cardinal.{u}},
      ℵ₀ ≤ μ → (∀ m, #(β m) ≤ μ) → #(∀ m, β m) ≤ μ
  | 0, β, μ, hμ, _ =>
      (Cardinal.mk_eq_one (∀ m : Fin 0, β m)).trans_le (Cardinal.one_le_aleph0.trans hμ)
  | r + 1, β, μ, hμ, hβ => by
      let e : (∀ m : Fin (r + 1), β m) ≃ β 0 × (∀ m : Fin r, β m.succ) :=
        { toFun := fun f ↦ (f 0, fun m ↦ f m.succ)
          invFun := fun p ↦ Fin.cases p.1 p.2
          left_inv := fun f ↦ funext fun m ↦ Fin.cases rfl (fun _ ↦ rfl) m
          right_inv := fun _ ↦ rfl }
      rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.mul_le_of_le hμ (hβ 0) (mk_pi_fin_le r hμ fun m ↦ hβ m.succ)

/-- If $\mathcal{H}$ is $s$-degree-bounded, $\mu$ is an infinite cardinal, and $\#Y \le \mu$, then
every $s$-heavy subfamily $\mathcal{G}_i(Y)$ has cardinality at most $\mu$. -/
theorem mk_heavySubfamily_le {s : ℕ} {ℋ : I → Set (Set X)} (hdeg : IsDegreeBoundedFamily s ℋ)
    {Y : Set X} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hY : #Y ≤ μ) (i : I) :
    #(heavySubfamily s ℋ Y i) ≤ μ := by
  let EmbY := {f : Fin s → Y // Injective f}
  let finsetOf : EmbY → Finset X := fun f ↦
    Finset.univ.map ⟨fun k ↦ (f.1 k).1, Subtype.val_injective.comp f.2⟩
  have hcov : heavySubfamily s ℋ Y i ⊆
      ⋃ f : EmbY, {H ∈ ℋ i | (finsetOf f : Set X) ⊆ H} := by
    rintro H ⟨hH, F, hcard, hsub⟩
    have hFY : (F : Set X) ⊆ Y := Subset.trans hsub inter_subset_right
    let e : Fin s ≃ F := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
    let f : EmbY := ⟨fun k ↦ ⟨(e k).1, hFY (e k).2⟩, fun k₁ k₂ hk ↦ by
      dsimp only at hk
      exact e.injective (Subtype.ext (congrArg (Subtype.val : Y → X) hk))⟩
    have hfeq : finsetOf f = F := by
      ext x
      simp only [finsetOf, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, ?_⟩⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    exact mem_iUnion_of_mem f ⟨hH, hfeq ▸ Subset.trans hsub inter_subset_left⟩
  have hEmb : #EmbY ≤ μ :=
    (Cardinal.mk_subtype_le _).trans (mk_pi_fin_le s hμ fun _ ↦ hY)
  refine (Cardinal.mk_le_mk_of_subset hcov).trans (mk_iUnion_le_of_le hμ hEmb _ fun f ↦ ?_)
  have hcard_f : (finsetOf f).card = s := by simp [finsetOf]
  exact (hdeg.finite_of_card_eq i hcard_f).lt_aleph0.le.trans hμ

/-- If $I$ is finite, $\mathcal{H}$ is $s$-degree-bounded with finite $r$-intersections, $\mu$ is
an infinite cardinal, and $\#Y \le \mu$, then $\#\mathrm{cl}(Y) \le \mu$. -/
theorem mk_tupleInterStep_le [Finite I] {s r : ℕ} {ℋ : I → Set (Set X)}
    (hdeg : IsDegreeBoundedFamily s ℋ) (hfin : HasFiniteTupleIntersections r ℋ)
    {Y : Set X} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hY : #Y ≤ μ) :
    #(tupleInterStep s r ℋ Y) ≤ μ := by
  obtain ⟨N, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  let InjTuple := ULift.{u} {τ : Fin r → Fin N // Injective τ}
  let HeavyChoice : InjTuple → Type u := fun τ ↦
    ∀ m : Fin r, heavySubfamily s ℋ Y (eI.symm (τ.down.1 m))
  let Param : Type u := Σ τ : InjTuple, HeavyChoice τ
  let piece : Param → Set X := fun p ↦ ⋂ m : Fin r, (p.2 m).1
  have hsub : tupleInterStep s r ℋ Y ⊆ Y ∪ ⋃ p : Param, piece p := by
    rintro x (hx | ⟨σ, hσ, H, hH, hx⟩)
    · exact Or.inl hx
    · let τ : InjTuple := ULift.up ⟨eI ∘ σ, eI.injective.comp hσ⟩
      let c : HeavyChoice τ := fun m ↦ ⟨H m, by simpa [τ] using hH m⟩
      exact Or.inr (mem_iUnion_of_mem ⟨τ, c⟩ hx)
  have hParam : #Param ≤ μ := by
    rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun τ : InjTuple ↦ #(HeavyChoice τ))
      _ ≤ Cardinal.sum (fun _ : InjTuple ↦ μ) :=
          Cardinal.sum_le_sum _ _ fun _ ↦
            mk_pi_fin_le r hμ fun _ ↦ mk_heavySubfamily_le hdeg hμ hY _
      _ = #InjTuple * μ := by simp
      _ ≤ μ := Cardinal.mul_le_of_le hμ
          ((Cardinal.lt_aleph0_of_finite InjTuple).le.trans hμ) le_rfl
  have hUnion : #(⋃ p : Param, piece p) ≤ μ :=
    mk_iUnion_le_of_le hμ hParam piece fun p ↦
      (hfin.finite_iInter (eI.symm.injective.comp p.1.down.2)
        fun m ↦ (p.2 m).2.1).lt_aleph0.le.trans hμ
  exact (Cardinal.mk_le_mk_of_subset hsub).trans
    ((Cardinal.mk_union_le Y _).trans (Cardinal.add_le_of_le hμ hY hUnion))

/-- If $I$ is finite, $\mathcal{H}$ is $s$-degree-bounded with finite $r$-intersections, $\mu$ is
an infinite cardinal, and $\#Y \le \mu$, then $\#\mathrm{cl}^\omega(Y) \le \mu$. -/
theorem mk_tupleInterClosure_le [Finite I] {s r : ℕ} {ℋ : I → Set (Set X)}
    (hdeg : IsDegreeBoundedFamily s ℋ) (hfin : HasFiniteTupleIntersections r ℋ)
    {Y : Set X} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hY : #Y ≤ μ) :
    #(tupleInterClosure s r ℋ Y) ≤ μ := by
  have hiter : ∀ k : ℕ, #((tupleInterStep s r ℋ)^[k] Y) ≤ μ := fun k ↦ by
    induction k with
    | zero => exact hY
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mk_tupleInterStep_le hdeg hfin hμ ih
  have heq : tupleInterClosure s r ℋ Y =
      ⋃ k : ULift.{u} ℕ, (tupleInterStep s r ℋ)^[k.down] Y := by
    ext x
    simp only [mem_tupleInterClosure_iff, mem_iUnion, ULift.exists]
  rw [heq]
  have hnat : #(ULift.{u} ℕ) ≤ μ := by simpa using hμ
  exact mk_iUnion_le_of_le hμ hnat _ fun k ↦ hiter k.down

/-! #### Heavy index sets outside one-step closure -/

/-- The *heavy index set* $B_Y(x) = \{i \in I \mid \exists H \in \mathcal{G}_i(Y),\; x \in H\}$ of
indices whose $s$-heavy subfamily over $Y$ covers the point $x$. -/
def heavyIndexSet (s : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) (x : X) : Set I :=
  {i : I | ∃ H ∈ heavySubfamily s ℋ Y i, x ∈ H}

theorem heavyIndexSet_def (s : ℕ) (ℋ : I → Set (Set X)) (Y : Set X) (x : X) :
    heavyIndexSet s ℋ Y x = {i : I | ∃ H ∈ heavySubfamily s ℋ Y i, x ∈ H} := by
  rfl

@[grind =]
theorem mem_heavyIndexSet_iff {s : ℕ} {ℋ : I → Set (Set X)} {Y : Set X} {x : X} {i : I} :
    i ∈ heavyIndexSet s ℋ Y x ↔ ∃ H ∈ heavySubfamily s ℋ Y i, x ∈ H :=
  Iff.rfl

private lemma isEmpty_embedding_heavyIndexSet {s r : ℕ} {ℋ : I → Set (Set X)} {Y : Set X}
    {x : X} (hx : x ∉ tupleInterStep s r ℋ Y) :
    IsEmpty (Fin r ↪ heavyIndexSet s ℋ Y x) := by
  refine ⟨fun e ↦ hx ?_⟩
  choose H hH_heavy hxH using fun m : Fin r ↦ (e m).2
  exact iInter_subset_tupleInterStep (Subtype.val_injective.comp e.injective) hH_heavy
    (mem_iInter.mpr hxH)

/-- For every $x \notin \mathrm{cl}(Y)$, the heavy index set $B_Y(x)$ has cardinal at most $r - 1$
when $r \ge 1$. -/
theorem mk_heavyIndexSet_le_sub_one {s r : ℕ} (hr : 1 ≤ r) {ℋ : I → Set (Set X)} {Y : Set X}
    {x : X} (hx : x ∉ tupleInterStep s r ℋ Y) :
    #(heavyIndexSet s ℋ Y x) ≤ (r - 1 : ℕ) := by
  have hlt : #(heavyIndexSet s ℋ Y x) < (r : Cardinal.{v}) := by
    by_contra! hge
    have hle_lift : Cardinal.lift.{v} #(Fin r) ≤ Cardinal.lift.{0} #(heavyIndexSet s ℋ Y x) := by
      simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using hge
    obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle_lift
    exact (isEmpty_embedding_heavyIndexSet hx).false e
  have hr_eq : ((r - 1 : ℕ) : Cardinal.{v}) + 1 = (r : Cardinal.{v}) := by
    exact_mod_cast Nat.sub_add_cancel hr
  rwa [← hr_eq, ← Cardinal.succ_natCast, Order.lt_succ_iff] at hlt

/-- For every $x \notin \mathrm{cl}(Y)$, the heavy index set $B_Y(x)$ is finite. -/
theorem finite_heavyIndexSet {s r : ℕ} {ℋ : I → Set (Set X)} {Y : Set X}
    {x : X} (hx : x ∉ tupleInterStep s r ℋ Y) :
    (heavyIndexSet s ℋ Y x).Finite := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ((isEmpty_embedding_heavyIndexSet hx).false ⟨Fin.elim0, fun m ↦ m.elim0⟩).elim
  · exact Cardinal.lt_aleph0_iff_finite.mp
      ((mk_heavyIndexSet_le_sub_one hr hx).trans_lt Cardinal.natCast_lt_aleph0)

/-- For every $x \notin \mathrm{cl}(Y)$ and $r \ge 1$, the natural cardinality of $B_Y(x)$ is at
most $r - 1$. -/
theorem natCard_heavyIndexSet_le_sub_one {s r : ℕ} (hr : 1 ≤ r) {ℋ : I → Set (Set X)} {Y : Set X}
    {x : X} (hx : x ∉ tupleInterStep s r ℋ Y) :
    Nat.card (heavyIndexSet s ℋ Y x) ≤ r - 1 := by
  have hfin : Finite (heavyIndexSet s ℋ Y x) := (finite_heavyIndexSet hx).to_subtype
  have hmk := mk_heavyIndexSet_le_sub_one hr hx
  rw [← Nat.cast_card] at hmk
  exact Nat.cast_le.mp hmk

end ClosureOperator

/-! ### Erdős–Jackson–Mauldin decomposition theorem -/

section ErdosJacksonMauldin

private lemma mk_iUnion_lt_of_finite :
    ∀ (m : ℕ) {α : Type u} {κ : Cardinal.{u}}, ℵ₀ ≤ κ →
      ∀ (S : Fin m → Set α), (∀ b, #(S b) < κ) → #(⋃ b, S b) < κ
  | 0, _, _, hκ, _, _ => by simpa using Cardinal.aleph0_pos.trans_le hκ
  | m + 1, _, κ, hκ, S, hS => by
      have heq : (⋃ b : Fin (m + 1), S b) = S 0 ∪ ⋃ b : Fin m, S b.succ := by
        ext x
        simp [Fin.exists_fin_succ]
      rw [heq]
      exact (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hκ (hS 0) (mk_iUnion_lt_of_finite m hκ _ fun b ↦ hS b.succ))

private lemma mk_iUnion_lt_of_finite_type {α : Type u} {ι : Type*} [Finite ι] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (S : ι → Set α) (hS : ∀ b, #(S b) < κ) :
    #(⋃ b, S b) < κ := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have heq : (⋃ b : ι, S b) = ⋃ j : Fin m, S (e.symm j) := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨e b, by simpa using hb⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩⟩
  rw [heq]
  exact mk_iUnion_lt_of_finite m hκ _ fun j ↦ hS (e.symm j)

private lemma mk_inter_lt_of_not_mem_heavySubfamily {X : Type u} {I : Type v} {s : ℕ}
    {ℋ : I → Set (Set X)} {Y A : Set X} {i : I} {H : Set X} (hH : H ∈ ℋ i)
    (hnot : H ∉ heavySubfamily s ℋ Y i) (hsub : A ⊆ Y) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    #(H ∩ A : Set X) < κ := by
  rw [mem_heavySubfamily_iff_natCast_le_mk] at hnot
  push Not at hnot
  exact ((Cardinal.mk_le_mk_of_subset (inter_subset_inter_right H hsub)).trans_lt
    (hnot hH)).trans (Cardinal.natCast_lt_aleph0.trans_le hκ)

private lemma exists_cover_base {X : Type u} (δ : Ordinal.{u}) {s r : ℕ} (hr : 2 ≤ r)
    (hX : #X ≤ Cardinal.aleph δ) (ℋ : Fin r → Set (Set X))
    (hdeg : IsDegreeBoundedFamily s ℋ) (hfin : HasFiniteTupleIntersections r ℋ) :
    ∃ A : Fin r → Set X, (⋃ i, A i) = Set.univ ∧
      ∀ (i : Fin r) (H : Set X), H ∈ ℋ i → #(H ∩ A i : Set X) < Cardinal.aleph δ := by
  classical
  let κ : Cardinal.{u} := Cardinal.aleph δ
  have hκ_inf : ℵ₀ ≤ κ := Cardinal.aleph0_le_aleph δ
  let θ : Ordinal.{u} := κ.ord
  have hθ_mk : #θ.ToType = κ := Cardinal.mk_ord_toType κ
  have hEnum_exists : ∀ i : Fin r, ∃ g : θ.ToType → Set X,
      (∀ a, g a = ∅ ∨ g a ∈ ℋ i) ∧
      ∀ H ∈ heavySubfamily s ℋ Set.univ i, ∃ a : θ.ToType, g a = H := fun i ↦ by
    by_cases hne : (heavySubfamily s ℋ Set.univ i).Nonempty
    · obtain ⟨H₀, hH₀⟩ := hne
      have hG_le : #(heavySubfamily s ℋ Set.univ i) ≤ #θ.ToType := by
        rw [hθ_mk]
        exact mk_heavySubfamily_le hdeg hκ_inf (by simpa only [Cardinal.mk_univ] using hX) i
      obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hG_le
      let g : θ.ToType → Set X := fun a ↦
        if ha : ∃ S : heavySubfamily s ℋ Set.univ i, e S = a then ha.choose.1 else H₀
      refine ⟨g, fun a ↦ ?_, fun H hH ↦ ⟨e ⟨H, hH⟩, ?_⟩⟩
      · by_cases ha : ∃ S : heavySubfamily s ℋ Set.univ i, e S = a
        · exact Or.inr (by simpa only [g, ha, ↓reduceDIte] using ha.choose.2.1)
        · exact Or.inr (by simpa only [g, ha, ↓reduceDIte] using hH₀.1)
      · have hex : ∃ S : heavySubfamily s ℋ Set.univ i, e S = e ⟨H, hH⟩ := ⟨⟨H, hH⟩, rfl⟩
        simp only [g, hex, ↓reduceDIte]
        exact congrArg Subtype.val (e.injective hex.choose_spec)
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨fun _ ↦ ∅, fun _ ↦ Or.inl rfl, fun _ hH ↦ (hne ▸ hH).elim⟩
  choose H_enum hH_mem_or hH_surj using hEnum_exists
  let ρ : Fin r → X → WithTop θ.ToType := fun i x ↦
    if hx : ∃ a : θ.ToType, x ∈ H_enum i a then
      ↑(wellFounded_lt.min {a : θ.ToType | x ∈ H_enum i a} hx)
    else
      ⊤
  have hρ_le_of_mem : ∀ (i : Fin r) (x : X) (b : θ.ToType),
      x ∈ H_enum i b → ρ i x ≤ (b : WithTop θ.ToType) := fun i x b hxb ↦ by
    have hx : ∃ a : θ.ToType, x ∈ H_enum i a := ⟨b, hxb⟩
    simp only [ρ, hx, ↓reduceDIte, WithTop.coe_le_coe]
    exact not_lt.mp fun hlt ↦ wellFounded_lt.not_lt_min {a : θ.ToType | x ∈ H_enum i a} hxb hlt
  have hexists_of_ρ_le : ∀ (i : Fin r) (x : X) (b : θ.ToType),
      ρ i x ≤ (b : WithTop θ.ToType) → ∃ c ≤ b, x ∈ H_enum i c ∧ H_enum i c ∈ ℋ i :=
    fun i x b hle ↦ by
      by_cases hx : ∃ a : θ.ToType, x ∈ H_enum i a
      · simp only [ρ, hx, ↓reduceDIte, WithTop.coe_le_coe] at hle
        let c := wellFounded_lt.min {a : θ.ToType | x ∈ H_enum i a} hx
        have hxc : x ∈ H_enum i c := wellFounded_lt.min_mem {a : θ.ToType | x ∈ H_enum i a} hx
        exact (hH_mem_or i c).elim (fun hemp ↦ (hemp ▸ hxc).elim) fun hmem ↦ ⟨c, hle, hxc, hmem⟩
      · simp only [ρ, hx, ↓reduceDIte, top_le_iff, WithTop.coe_ne_top] at hle
  have hFin_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let idx : X → Fin r := fun x ↦
    (Finset.exists_max_image Finset.univ (fun j ↦ ρ j x) hFin_ne).choose
  have hidx_max : ∀ (x : X) (j : Fin r), ρ j x ≤ ρ (idx x) x := fun x j ↦
    (Finset.exists_max_image Finset.univ (fun j ↦ ρ j x) hFin_ne).choose_spec.2 j
      (Finset.mem_univ j)
  refine ⟨fun i ↦ {x : X | idx x = i}, eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨idx x, rfl⟩,
    fun i H hH ↦ ?_⟩
  by_cases hheavy : H ∈ heavySubfamily s ℋ Set.univ i
  · obtain ⟨b, hbH⟩ := hH_surj i H hheavy
    let Seg := Iic b
    let ValidTuple := {c : Fin r → Seg // ∀ j, H_enum j (c j).1 ∈ ℋ j}
    have hsub : H ∩ {x : X | idx x = i} ⊆ ⋃ c : ValidTuple, ⋂ j : Fin r, H_enum j (c.1 j).1 := by
      rintro x ⟨hxH, hxi⟩
      have hxi_eq : idx x = i := hxi
      have hρi : ρ i x ≤ (b : WithTop θ.ToType) := hρ_le_of_mem i x b (hbH ▸ hxH)
      choose c hc_le hxc hc_mem using fun j : Fin r ↦
        hexists_of_ρ_le j x b ((hidx_max x j).trans (hxi_eq ▸ hρi))
      exact mem_iUnion_of_mem ⟨fun j ↦ ⟨c j, hc_le j⟩, hc_mem⟩ (mem_iInter.mpr hxc)
    have hord_type : Cardinal.ord #θ.ToType = typeLT θ.ToType := by
      rw [hθ_mk, Ordinal.type_toType]
    have hSeg_lt : #Seg < κ := by
      have hlt := Cardinal.mk_Iic_lt b hord_type (hθ_mk.symm ▸ hκ_inf)
      rwa [hθ_mk] at hlt
    have hpiece_fin : ∀ c : ValidTuple, (⋂ j : Fin r, H_enum j (c.1 j).1).Finite :=
      fun c ↦ hfin.finite_iInter injective_id c.2
    rcases lt_or_ge #Seg ℵ₀ with hSeg_fin | hSeg_inf
    · have hfin_seg : Finite Seg := Cardinal.lt_aleph0_iff_finite.mp hSeg_fin
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        (mk_iUnion_lt_of_finite_type hκ_inf _ fun c ↦ (hpiece_fin c).lt_aleph0.trans_le hκ_inf)
    · have hValid_le : #ValidTuple ≤ #Seg :=
        (Cardinal.mk_subtype_le _).trans (mk_pi_fin_le r hSeg_inf fun _ ↦ le_rfl)
      have hUnion_le : #(⋃ c : ValidTuple, ⋂ j : Fin r, H_enum j (c.1 j).1) ≤ #Seg :=
        mk_iUnion_le_of_le hSeg_inf hValid_le _ fun c ↦
          (hpiece_fin c).lt_aleph0.le.trans hSeg_inf
      exact ((Cardinal.mk_le_mk_of_subset hsub).trans hUnion_le).trans_lt hSeg_lt
  · exact mk_inter_lt_of_not_mem_heavySubfamily hH hheavy (subset_univ _) hκ_inf

private lemma exists_lt_of_finset_subset_biUnion {X : Type u} {θ : Ordinal.{u}} (hθ : 0 < θ)
    {Z : Ordinal.{u} → Set X} (hmono : Monotone Z) {F : Finset X}
    (hF : (F : Set X) ⊆ ⋃ α < θ, Z α) :
    ∃ α < θ, (F : Set X) ⊆ Z α := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, hθ, by simp⟩
  | @insert z F' _ ih =>
    obtain ⟨α₁, hα₁, hz₁⟩ := mem_iUnion₂.mp (hF (Finset.mem_coe.mpr (Finset.mem_insert_self z F')))
    obtain ⟨α₂, hα₂, hF'₂⟩ :=
      ih (Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert z F')) hF)
    refine ⟨max α₁ α₂, max_lt hα₁ hα₂, ?_⟩
    rw [Finset.coe_insert, insert_subset_iff]
    exact ⟨hmono (le_max_left α₁ α₂) hz₁, Subset.trans hF'₂ (hmono (le_max_right α₁ α₂))⟩

private lemma exists_inj_avoiding_small_set {Nn k : ℕ} {B : Set (Fin (Nn + k))}
    (hB : Nat.card B ≤ k) :
    ∃ τ : Fin Nn → Fin (Nn + k), Injective τ ∧ ∀ j : Fin Nn, τ j ∉ B := by
  classical
  obtain ⟨m, ⟨e_compl⟩⟩ := Finite.exists_equiv_fin (Bᶜ : Set (Fin (Nn + k)))
  have hm : Nat.card (Bᶜ : Set (Fin (Nn + k))) = m := Nat.card_eq_of_equiv_fin e_compl
  have hsum : Nat.card B + m = Nn + k := by
    rw [← hm, ← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl B), Nat.card_fin]
  have hNn_le : Nn ≤ m := by omega
  exact ⟨fun j ↦ (e_compl.symm (Fin.castLE hNn_le j)).1,
    Subtype.val_injective.comp (e_compl.symm.injective.comp (Fin.castLE_injective hNn_le)),
    fun j ↦ (e_compl.symm (Fin.castLE hNn_le j)).2⟩

private lemma lift_subcover_along_inj {X : Type u} {Nn Nsucc : ℕ} {κ : Cardinal.{u}} (hκ : 0 < κ)
    {ℋ : Fin Nsucc → Set (Set X)} {B : Set (Fin Nsucc)} {L : Set X}
    {τ : Fin Nn → Fin Nsucc} (hτ_inj : Injective τ) (hτ_notMem : ∀ j, τ j ∉ B)
    {C : Fin Nn → Set L} (hC_cov : (⋃ j, C j) = Set.univ)
    (hC_lt : ∀ (j : Fin Nn) (K : Set L),
      K ∈ (fun H ↦ (Subtype.val : L → X) ⁻¹' H) '' ℋ (τ j) → #(K ∩ C j : Set L) < κ) :
    ∃ Asub : Fin Nsucc → Set X,
      (∀ i, Asub i ⊆ L) ∧ (⋃ i, Asub i) = L ∧ (∀ i ∈ B, Asub i = ∅) ∧
      ∀ (i : Fin Nsucc) (H : Set X), H ∈ ℋ i → #(H ∩ Asub i : Set X) < κ := by
  classical
  let Asub : Fin Nsucc → Set X := fun i ↦
    if hi : ∃ j : Fin Nn, τ j = i then Subtype.val '' C hi.choose else ∅
  have hsub : ∀ i, Asub i ⊆ L := fun i ↦ by
    by_cases hi : ∃ j : Fin Nn, τ j = i
    · simp only [Asub, hi, ↓reduceDIte]
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    · simp [Asub, hi]
  refine ⟨Asub, hsub, Subset.antisymm (iUnion_subset hsub) fun z hz ↦ ?_,
    fun i hiB ↦ ?_, fun i H hH ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (hC_cov ▸ mem_univ (⟨z, hz⟩ : L))
    have hex : ∃ j' : Fin Nn, τ j' = τ j := ⟨j, rfl⟩
    refine mem_iUnion_of_mem (τ j) ?_
    simp only [Asub, hex, ↓reduceDIte, hτ_inj hex.choose_spec]
    exact ⟨⟨z, hz⟩, hj, rfl⟩
  · have hnot : ¬ ∃ j : Fin Nn, τ j = i := fun ⟨j, hj⟩ ↦ hτ_notMem j (hj ▸ hiB)
    simp [Asub, hnot]
  · by_cases hi : ∃ j : Fin Nn, τ j = i
    · simp only [Asub, hi, ↓reduceDIte]
      let K : Set L := Subtype.val ⁻¹' H
      have hinter_eq : H ∩ Subtype.val '' C hi.choose = Subtype.val '' (K ∩ C hi.choose) := by
        ext z
        simp only [K, mem_inter_iff, mem_image, mem_preimage]
        exact ⟨fun ⟨hzH, y, hyC, hyz⟩ ↦ ⟨y, ⟨hyz ▸ hzH, hyC⟩, hyz⟩,
          fun ⟨y, ⟨hyH, hyC⟩, hyz⟩ ↦ ⟨hyz ▸ hyH, y, hyC, hyz⟩⟩
      rw [hinter_eq]
      exact Cardinal.mk_image_le.trans_lt (hC_lt hi.choose K ⟨H, hi.choose_spec.symm ▸ hH, rfl⟩)
    · simpa [Asub, hi] using hκ

private lemma exists_cover_step {X : Type u} (δ : Ordinal.{u}) {s r n : ℕ}
    (ih : ∀ {Y : Type u}, #Y ≤ Cardinal.aleph (δ + n) →
      ∀ (ℋ' : Fin ((n + 1) * (r - 1) + 1) → Set (Set Y)),
        IsDegreeBoundedFamily s ℋ' → HasFiniteTupleIntersections r ℋ' →
        ∃ C : Fin ((n + 1) * (r - 1) + 1) → Set Y,
          (⋃ j, C j) = Set.univ ∧
          ∀ (j : Fin ((n + 1) * (r - 1) + 1)) (K : Set Y),
            K ∈ ℋ' j → #(K ∩ C j : Set Y) < Cardinal.aleph δ)
    (hX : #X ≤ Cardinal.aleph (δ + (n + 1 : ℕ)))
    (ℋ : Fin ((n + 1) * (r - 1) + 1 + (r - 1)) → Set (Set X))
    (hdeg : IsDegreeBoundedFamily s ℋ) (hfin : HasFiniteTupleIntersections r ℋ) :
    ∃ A : Fin ((n + 1) * (r - 1) + 1 + (r - 1)) → Set X,
      (⋃ i, A i) = Set.univ ∧
      ∀ (i : Fin ((n + 1) * (r - 1) + 1 + (r - 1))) (H : Set X),
        H ∈ ℋ i → #(H ∩ A i : Set X) < Cardinal.aleph δ := by
  classical
  have hκ_inf : ℵ₀ ≤ Cardinal.aleph δ := Cardinal.aleph0_le_aleph δ
  rcases isEmpty_or_nonempty X with hemp | hneX
  · exact ⟨fun _ ↦ ∅, eq_univ_of_forall fun x ↦ (hemp.false x).elim,
      fun _ _ _ ↦ by simpa using Cardinal.aleph_pos δ⟩
  let Nn : ℕ := (n + 1) * (r - 1) + 1
  let Nsucc : ℕ := Nn + (r - 1)
  let μ : Cardinal.{u} := Cardinal.aleph (δ + n)
  have hμ_inf : ℵ₀ ≤ μ := Cardinal.aleph0_le_aleph _
  have hX_succ : #X ≤ Order.succ μ := by
    have haleph : Cardinal.aleph (δ + ((n + 1 : ℕ) : Ordinal.{u})) = Order.succ μ := by
      rw [Nat.cast_add_one, ← add_assoc, Cardinal.succ_aleph]
    rwa [haleph] at hX
  let θ : Ordinal.{u} := (Order.succ μ).ord
  have hθ_pos : 0 < θ :=
    Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le (hμ_inf.trans (Order.le_succ μ)))
  have hθ_lim : Order.IsSuccLimit θ :=
    Cardinal.isSuccLimit_ord (hμ_inf.trans (Order.le_succ μ))
  have hX_le_θ : #X ≤ #θ.ToType := by rwa [Cardinal.mk_ord_toType]
  obtain ⟨eX⟩ := (Cardinal.le_def _ _).mp hX_le_θ
  let d₀ : X := Classical.arbitrary X
  let xSeq : Ordinal.{u} → X := fun β ↦
    if hβ : ∃ z : X, (Ordinal.ToType.mk.symm (eX z)).1 = β then hβ.choose else d₀
  have hxSeq_mem : ∀ z : X, ∃ β < θ, xSeq β = z := fun z ↦ by
    have hex : ∃ w : X, (Ordinal.ToType.mk.symm (eX w)).1 =
        (Ordinal.ToType.mk.symm (eX z)).1 := ⟨z, rfl⟩
    refine ⟨(Ordinal.ToType.mk.symm (eX z)).1, (Ordinal.ToType.mk.symm (eX z)).2, ?_⟩
    simp only [xSeq, hex, ↓reduceDIte]
    exact eX.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext hex.choose_spec))
  let Y : Ordinal.{u} → Set X := fun α ↦ tupleInterClosure s r ℋ (xSeq '' Iio α)
  let L : Ordinal.{u} → Set X := fun α ↦ Y (α + 1) \ Y α
  have hY_mono : Monotone Y := fun _ _ hα ↦ tupleInterClosure_mono (image_mono (Iio_subset_Iio hα))
  have hY_le_μ : ∀ α < θ, #(Y (α + 1)) ≤ μ := fun α hα ↦ by
    have hα1_lt : α + 1 < θ := by rw [← Order.succ_eq_add_one]; exact hθ_lim.succ_lt hα
    have hcard_le : (α + 1).card ≤ μ := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hα1_lt)
    let f_pre : (α + 1).ToType → xSeq '' Iio (α + 1) := fun b ↦
      ⟨xSeq (Ordinal.ToType.mk.symm b).1, (Ordinal.ToType.mk.symm b).1,
        (Ordinal.ToType.mk.symm b).2, rfl⟩
    have hf_surj : Surjective f_pre := fun ⟨_, β, hβ, hβeq⟩ ↦
      ⟨Ordinal.ToType.mk ⟨β, hβ⟩, Subtype.ext (by simpa [f_pre] using hβeq)⟩
    have himg_le : #(xSeq '' Iio (α + 1) : Set X) ≤ μ :=
      (Cardinal.mk_le_of_surjective hf_surj).trans
        ((Cardinal.mk_toType (α + 1)).trans_le hcard_le)
    exact mk_tupleInterClosure_le hdeg hfin hμ_inf himg_le
  have hL_univ : (⋃ α < θ, L α) = Set.univ := by
    refine eq_univ_of_forall fun z ↦ mem_iUnion₂.mpr ?_
    obtain ⟨β, hβ, rfl⟩ := hxSeq_mem z
    have hz_mem : xSeq β ∈ Y (β + 1) :=
      subset_tupleInterClosure s r ℋ _ ⟨β, Order.succ_eq_add_one β ▸ Order.lt_succ β, rfl⟩
    let S_ord := {γ : Ordinal.{u} | xSeq β ∈ Y (γ + 1)}
    let α := wellFounded_lt.min S_ord ⟨β, hz_mem⟩
    have hα_mem : xSeq β ∈ Y (α + 1) := wellFounded_lt.min_mem S_ord ⟨β, hz_mem⟩
    have hα_le : α ≤ β := not_lt.mp fun hlt ↦ wellFounded_lt.not_lt_min S_ord hz_mem hlt
    refine ⟨α, hα_le.trans_lt hβ, hα_mem, fun hz_α ↦ ?_⟩
    dsimp only [Y] at hz_α
    rw [tupleInterClosure_image_Iio_eq_biUnion_add_one hdeg.one_le hfin.one_le] at hz_α
    obtain ⟨γ, hγα, hz_γ⟩ := mem_iUnion₂.mp hz_α
    exact wellFounded_lt.not_lt_min S_ord hz_γ hγα
  let SmallIdx := {B : Set (Fin Nsucc) // Nat.card B ≤ r - 1}
  let Lsub : Ordinal.{u} → SmallIdx → Set X := fun α B ↦
    {z ∈ L α | heavyIndexSet s ℋ (Y α) z = B.1}
  have hL_decomp : ∀ α : Ordinal.{u}, L α = ⋃ B : SmallIdx, Lsub α B := fun α ↦ by
    ext z
    simp only [mem_iUnion]
    refine ⟨fun hz ↦ ?_, fun ⟨_, hz⟩ ↦ hz.1⟩
    have hz_not_cl : z ∉ tupleInterStep s r ℋ (Y α) := by
      rw [tupleInterStep_tupleInterClosure_eq]
      exact hz.2
    exact ⟨⟨_, natCard_heavyIndexSet_le_sub_one hfin.one_le hz_not_cl⟩, hz, rfl⟩
  choose τ hτ_inj hτ_notMem using fun B : SmallIdx ↦ exists_inj_avoiding_small_set B.2
  have hSubCover : ∀ (α : Ordinal.{u}) (_ : α < θ) (B : SmallIdx),
      ∃ Asub : Fin Nsucc → Set X,
        (∀ i, Asub i ⊆ Lsub α B) ∧ (⋃ i, Asub i) = Lsub α B ∧
        (∀ i ∈ B.1, Asub i = ∅) ∧
        ∀ (i : Fin Nsucc) (H : Set X), H ∈ ℋ i →
          #(H ∩ Asub i : Set X) < Cardinal.aleph δ := fun α hα B ↦ by
    have hLsub_le : #(Lsub α B) ≤ μ :=
      (Cardinal.mk_le_mk_of_subset (s := Lsub α B) (t := Y (α + 1))
        fun _ hz ↦ hz.1.1).trans (hY_le_μ α hα)
    obtain ⟨C, hC_cov, hC_lt⟩ := ih hLsub_le
      (fun j ↦ (fun H ↦ (Subtype.val : Lsub α B → X) ⁻¹' H) '' ℋ (τ B j))
      ((hdeg.comp_injective (hτ_inj B)).trace (Lsub α B))
      ((hfin.comp_injective (hτ_inj B)).trace (Lsub α B))
    exact lift_subcover_along_inj (Cardinal.aleph_pos δ) (hτ_inj B) (hτ_notMem B) hC_cov hC_lt
  choose Asub hAsub_sub hAsub_cov hAsub_empty hAsub_lt using hSubCover
  let Alayer : ∀ α < θ, Fin Nsucc → Set X := fun α hα i ↦ ⋃ B : SmallIdx, Asub α hα B i
  let A : Fin Nsucc → Set X := fun i ↦ ⋃ (α : Ordinal.{u}) (hα : α < θ), Alayer α hα i
  have hAlayer_sub : ∀ (α : Ordinal.{u}) (hα : α < θ) (i : Fin Nsucc),
      Alayer α hα i ⊆ L α := fun α hα i ↦
    iUnion_subset fun B ↦ Subset.trans (hAsub_sub α hα B i) fun _ hz ↦ hz.1
  have hAlayer_lt : ∀ (α : Ordinal.{u}) (hα : α < θ) (i : Fin Nsucc) (H : Set X),
      H ∈ ℋ i → #(H ∩ Alayer α hα i : Set X) < Cardinal.aleph δ := fun α hα i H hH ↦ by
    rw [inter_iUnion]
    exact mk_iUnion_lt_of_finite_type hκ_inf _ fun B ↦ hAsub_lt α hα B i H hH
  refine ⟨A, eq_univ_of_forall fun z ↦ ?_, fun i H hH ↦ ?_⟩
  · obtain ⟨α, hα, hzα⟩ := mem_iUnion₂.mp (hL_univ ▸ mem_univ z)
    obtain ⟨B, hzB⟩ := mem_iUnion.mp (hL_decomp α ▸ hzα)
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hAsub_cov α hα B ▸ hzB)
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨α, hα, mem_iUnion.mpr ⟨B, hzi⟩⟩⟩
  · by_cases hheavy_univ : H ∈ heavySubfamily s ℋ Set.univ i
    · obtain ⟨F, hFcard, hFsub⟩ := hheavy_univ.2
      have hF_cov : (F : Set X) ⊆ ⋃ α < θ, Y (α + 1) := fun z _ ↦ by
        obtain ⟨α, hα, hzα⟩ := mem_iUnion₂.mp (hL_univ ▸ mem_univ z)
        exact mem_iUnion₂.mpr ⟨α, hα, hzα.1⟩
      obtain ⟨α₁, hα₁, hF_α₁⟩ :=
        exists_lt_of_finset_subset_biUnion hθ_pos
          (fun _ _ hle ↦ hY_mono (add_le_add_left hle 1)) hF_cov
      have hH_α₁ : H ∈ heavySubfamily s ℋ (Y (α₁ + 1)) i :=
        ⟨hH, F, hFcard, fun z hz ↦ ⟨(hFsub hz).1, hF_α₁ hz⟩⟩
      let HeavyOrd := {α : Ordinal.{u} | H ∈ heavySubfamily s ℋ (Y (α + 1)) i}
      let α₀ : Ordinal.{u} := wellFounded_lt.min HeavyOrd ⟨α₁, hH_α₁⟩
      have hα₀_lt : α₀ < θ :=
        (not_lt.mp fun hlt ↦ wellFounded_lt.not_lt_min HeavyOrd hH_α₁ hlt).trans_lt hα₁
      have hα₀_mem : H ∈ heavySubfamily s ℋ (Y (α₀ + 1)) i :=
        wellFounded_lt.min_mem HeavyOrd ⟨α₁, hH_α₁⟩
      have hnot_heavy_α₀ : H ∉ heavySubfamily s ℋ (Y α₀) i := fun ⟨_, F', hF'card, hF'sub⟩ ↦ by
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (hF'card ▸ hdeg.one_le)
        have hz₀_Y : z₀ ∈ Y α₀ := (hF'sub (Finset.mem_coe.mpr hz₀)).2
        dsimp only [Y] at hz₀_Y
        rw [tupleInterClosure_image_Iio_eq_biUnion_add_one hdeg.one_le hfin.one_le] at hz₀_Y
        obtain ⟨γ₀, hγ₀_lt, -⟩ := mem_iUnion₂.mp hz₀_Y
        have hα₀_pos : 0 < α₀ := bot_lt_iff_ne_bot.mpr (ne_bot_of_gt hγ₀_lt)
        have hF'_cov : (F' : Set X) ⊆ ⋃ γ < α₀, Y (γ + 1) := by
          dsimp only [Y]
          rw [← tupleInterClosure_image_Iio_eq_biUnion_add_one hdeg.one_le hfin.one_le]
          exact Subset.trans hF'sub inter_subset_right
        obtain ⟨γ, hγ_lt, hF'_γ⟩ :=
          exists_lt_of_finset_subset_biUnion hα₀_pos
            (fun _ _ hle ↦ hY_mono (add_le_add_left hle 1)) hF'_cov
        exact wellFounded_lt.not_lt_min HeavyOrd
          ⟨hH, F', hF'card, fun z hz ↦ ⟨(hF'sub hz).1, hF'_γ hz⟩⟩ hγ_lt
      have hsub_decomp : H ∩ A i ⊆ (H ∩ Y α₀) ∪ (H ∩ Alayer α₀ hα₀_lt i) := by
        rintro z ⟨hzH, hzA⟩
        obtain ⟨α, hα, hzα⟩ := mem_iUnion₂.mp hzA
        rcases lt_trichotomy α α₀ with hlt | rfl | hgt
        · exact Or.inl ⟨hzH,
            hY_mono (Order.add_one_le_of_lt hlt) (hAlayer_sub α hα i hzα).1⟩
        · exact Or.inr ⟨hzH, hzα⟩
        · obtain ⟨B, hzB⟩ := mem_iUnion.mp hzα
          have hz_sub : z ∈ Lsub α B := hAsub_sub α hα B i hzB
          have hH_α : H ∈ heavySubfamily s ℋ (Y α) i :=
            heavySubfamily_mono (hY_mono (Order.add_one_le_of_lt hgt)) i hα₀_mem
          have hiB : i ∈ B.1 := hz_sub.2 ▸ ⟨H, hH_α, hzH⟩
          exact ((hAsub_empty α hα B i hiB) ▸ hzB).elim
      have hYα₀_lt : #(H ∩ Y α₀ : Set X) < Cardinal.aleph δ :=
        mk_inter_lt_of_not_mem_heavySubfamily hH hnot_heavy_α₀ Subset.rfl hκ_inf
      exact (Cardinal.mk_le_mk_of_subset hsub_decomp).trans_lt
        ((Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt hκ_inf hYα₀_lt (hAlayer_lt α₀ hα₀_lt i H hH)))
    · exact mk_inter_lt_of_not_mem_heavySubfamily hH hheavy_univ (subset_univ _) hκ_inf

private lemma exists_cover_reindex {X : Type u} {M N : ℕ} (hMN : M = N) {κ : Cardinal.{u}}
    {ℋ : Fin M → Set (Set X)}
    (h : ∃ A' : Fin N → Set X, (⋃ j, A' j) = Set.univ ∧
      ∀ (j : Fin N) (H : Set X), H ∈ ℋ (Fin.cast hMN.symm j) → #(H ∩ A' j : Set X) < κ) :
    ∃ A : Fin M → Set X, (⋃ i, A i) = Set.univ ∧
      ∀ (i : Fin M) (H : Set X), H ∈ ℋ i → #(H ∩ A i : Set X) < κ := by
  obtain ⟨A', hA'_cov, hA'_lt⟩ := h
  refine ⟨fun i ↦ A' (Fin.cast hMN i), eq_univ_of_forall fun x ↦ ?_, fun i H hH ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (hA'_cov ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨Fin.cast hMN.symm j, by simpa using hj⟩
  · exact hA'_lt (Fin.cast hMN i) H (by simpa using hH)

private lemma exists_cover_of_isDegreeBoundedFamily (δ : Ordinal.{u}) {s r : ℕ} (hr : 2 ≤ r) :
    ∀ (n : ℕ) {X : Type u}, #X ≤ Cardinal.aleph (δ + n) →
      ∀ (ℋ : Fin ((n + 1) * (r - 1) + 1) → Set (Set X)),
        IsDegreeBoundedFamily s ℋ → HasFiniteTupleIntersections r ℋ →
        ∃ A : Fin ((n + 1) * (r - 1) + 1) → Set X,
          (⋃ i, A i) = Set.univ ∧
          ∀ (i : Fin ((n + 1) * (r - 1) + 1)) (H : Set X),
            H ∈ ℋ i → #(H ∩ A i : Set X) < Cardinal.aleph δ
  | 0, X, hX, ℋ, hdeg, hfin => by
      have hN₀ : (0 + 1) * (r - 1) + 1 = r := by
        rw [Nat.zero_add, Nat.one_mul]
        exact Nat.sub_add_cancel (Nat.one_le_of_lt hr)
      have hX₀ : #X ≤ Cardinal.aleph δ := by simpa only [Nat.cast_zero, add_zero] using hX
      exact exists_cover_reindex hN₀ (exists_cover_base δ hr hX₀ (ℋ ∘ Fin.cast hN₀.symm)
        (hdeg.comp_injective (Fin.cast_injective hN₀.symm))
        (hfin.comp_injective (Fin.cast_injective hN₀.symm)))
  | n + 1, X, hX, ℋ, hdeg, hfin => by
      have hNsucc : (n + 1 + 1) * (r - 1) + 1 = (n + 1) * (r - 1) + 1 + (r - 1) := by
        rw [Nat.succ_mul]
        omega
      exact exists_cover_reindex hNsucc
        (exists_cover_step δ (exists_cover_of_isDegreeBoundedFamily δ hr n) hX
          (ℋ ∘ Fin.cast hNsucc.symm)
          (hdeg.comp_injective (Fin.cast_injective hNsucc.symm))
          (hfin.comp_injective (Fin.cast_injective hNsucc.symm)))

/-- **Erdős–Jackson–Mauldin Decomposition Theorem** (finite $r$-intersections form): for every
ordinal $\delta$, integers $n \ge 0$ and $r \ge 2$, set $X$ with $\#X \le \aleph_{\delta + n}$, and
locally finite family $\mathcal{H} = (\mathcal{H}_i)_{i < (n + 1)(r - 1) + 1}$ on $X$ having finite
$r$-intersections, there exists a covering $\bigcup_i A_i = X$ such that
$\#(H \cap A_i) < \aleph_\delta$ for every index $i$ and every $H \in \mathcal{H}_i$. -/
theorem exists_cover_card_inter_lt_aleph_of_hasFiniteTupleIntersections
    {X : Type u} (δ : Ordinal.{u}) (n r : ℕ) (hr : 2 ≤ r)
    (hX : #X ≤ Cardinal.aleph (δ + n))
    (ℋ : Fin ((n + 1) * (r - 1) + 1) → Set (Set X))
    (hloc : IsLocallyFiniteHypergraph ℋ)
    (hfin : HasFiniteTupleIntersections r ℋ) :
    ∃ A : Fin ((n + 1) * (r - 1) + 1) → Set X,
      (⋃ i, A i) = Set.univ ∧
      ∀ (i : Fin ((n + 1) * (r - 1) + 1)) (H : Set X),
        H ∈ ℋ i → #(H ∩ A i : Set X) < Cardinal.aleph δ := by
  obtain ⟨s, hdeg⟩ := hloc
  exact exists_cover_of_isDegreeBoundedFamily δ hr n hX ℋ hdeg hfin

/-- **Erdős–Jackson–Mauldin Decomposition Theorem** (mesh-$r$ form): for every ordinal $\delta$,
integer $n \ge 0$, set $X$ with $\#X \le \aleph_{\delta + n}$, and locally finite family
$\mathcal{H} = (\mathcal{H}_i)_{i < (n + 1)(r - 1) + 1}$ of mesh $r$, there exists a covering
$\bigcup_i A_i = X$ such that $\#(H \cap A_i) < \aleph_\delta$ for every index $i$ and every
$H \in \mathcal{H}_i$. -/
theorem exists_cover_card_inter_lt_aleph_of_hasMesh
    {X : Type u} (δ : Ordinal.{u}) (n r : ℕ)
    (hX : #X ≤ Cardinal.aleph (δ + n))
    (ℋ : Fin ((n + 1) * (r - 1) + 1) → Set (Set X))
    (hloc : IsLocallyFiniteHypergraph ℋ)
    (hm : HasMesh r ℋ) :
    ∃ A : Fin ((n + 1) * (r - 1) + 1) → Set X,
      (⋃ i, A i) = Set.univ ∧
      ∀ (i : Fin ((n + 1) * (r - 1) + 1)) (H : Set X),
        H ∈ ℋ i → #(H ∩ A i : Set X) < Cardinal.aleph δ :=
  exists_cover_card_inter_lt_aleph_of_hasFiniteTupleIntersections
    δ n r hm.two_le hX ℋ hloc hm.hasFiniteTupleIntersections

end ErdosJacksonMauldin

/-! ### Unconditional benchmark witness: vertical and horizontal line families on products -/

section BenchmarkWitness

/-- The $2$-indexed family of vertical fibers $\{\{a\} \times \beta \mid a \in \alpha\}$ and
horizontal fibers $\{\alpha \times \{b\} \mid b \in \beta\}$ on a Cartesian product
$\alpha \times \beta$. -/
def prodLineFamily (α β : Type u) : Fin 2 → Set (Set (α × β))
  | 0 => range fun a : α ↦ {p : α × β | p.1 = a}
  | 1 => range fun b : β ↦ {p : α × β | p.2 = b}

@[simp, grind =]
theorem prodLineFamily_zero (α β : Type u) :
    prodLineFamily α β 0 = range fun a : α ↦ {p : α × β | p.1 = a} := by
  rfl

@[simp, grind =]
theorem prodLineFamily_one (α β : Type u) :
    prodLineFamily α β 1 = range fun b : β ↦ {p : α × β | p.2 = b} := by
  rfl

/-- The vertical/horizontal fiber family `PaperLib.Set.prodLineFamily α β` is
$1$-degree-bounded: every point $(a_0, b_0)$ belongs to at most one vertical fiber and one
horizontal fiber. -/
theorem isDegreeBoundedFamily_one_prodLineFamily (α β : Type u) :
    IsDegreeBoundedFamily 1 (prodLineFamily α β) := by
  refine ⟨le_rfl, fun F hF ↦ ?_⟩
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := Finset.card_eq_one.mp hF
  refine (({(0, {p : α × β | p.1 = a₀}), (1, {p : α × β | p.2 = b₀})} :
      Set (Fin 2 × Set (α × β)))).toFinite.subset ?_
  rintro ⟨⟨_ | _ | k, hk⟩, H⟩ ⟨hH, hsub⟩
  · have hmem : (a₀, b₀) ∈ H := hsub (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
    obtain ⟨a, rfl⟩ := hH
    have ha : a₀ = a := hmem
    subst ha
    exact Or.inl rfl
  · have hmem : (a₀, b₀) ∈ H := hsub (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
    obtain ⟨b, rfl⟩ := hH
    have hb : b₀ = b := hmem
    subst hb
    exact Or.inr rfl
  · omega

/-- The vertical/horizontal fiber family `PaperLib.Set.prodLineFamily α β` is locally finite. -/
theorem isLocallyFiniteHypergraph_prodLineFamily (α β : Type u) :
    IsLocallyFiniteHypergraph (prodLineFamily α β) :=
  (isDegreeBoundedFamily_one_prodLineFamily α β).isLocallyFiniteHypergraph

/-- The vertical/horizontal fiber family `PaperLib.Set.prodLineFamily α β` has mesh $2$: any
vertical fiber and horizontal fiber meet in a single point. -/
theorem hasMesh_two_prodLineFamily (α β : Type u) :
    HasMesh 2 (prodLineFamily α β) := by
  rw [hasMesh_two_iff]
  refine ⟨by omega, fun σ hσ H hH ↦ ?_⟩
  have hsurj : Surjective σ := Finite.surjective_of_injective hσ
  obtain ⟨m₀, hm₀⟩ := hsurj 0
  obtain ⟨m₁, hm₁⟩ := hsurj 1
  obtain ⟨a, ha⟩ := (hm₀ ▸ hH m₀ : H m₀ ∈ prodLineFamily α β 0)
  obtain ⟨b, hb⟩ := (hm₁ ▸ hH m₁ : H m₁ ∈ prodLineFamily α β 1)
  refine (finite_singleton (a, b)).subset fun p hp ↦ ?_
  have hp0 : p ∈ H m₀ := mem_iInter.mp hp m₀
  have hp1 : p ∈ H m₁ := mem_iInter.mp hp m₁
  rw [← ha] at hp0
  rw [← hb] at hp1
  exact mem_singleton_iff.mpr (Prod.ext hp0 hp1)

/-- When $\alpha$ is nonempty and $\beta$ is infinite, `PaperLib.Set.prodLineFamily α β` does not
have finite $1$-intersections, witnessing that individual fibers are genuinely infinite. -/
theorem not_hasFiniteTupleIntersections_one_prodLineFamily (α β : Type u)
    [Nonempty α] [Infinite β] :
    ¬ HasFiniteTupleIntersections 1 (prodLineFamily α β) := by
  intro hfin
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have h := hfin.finite_iInter (σ := fun _ : Fin 1 ↦ 0) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (H := fun _ ↦ {p : α × β | p.1 = a₀}) (fun _ ↦ ⟨a₀, rfl⟩)
  have heq : (⋂ _ : Fin 1, {p : α × β | p.1 = a₀}) = range (fun b : β ↦ (a₀, b)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [heq] at h
  exact infinite_range_of_injective (Prod.mk_right_injective a₀) h

/-- Unconditional benchmark instance under standard Lean axioms of the Erdős–Jackson–Mauldin
theorem on $\mathbb{N} \times \mathbb{N}$: there exists a $2$-set cover
$A_0 \cup A_1 = \mathbb{N} \times \mathbb{N}$ whose intersections with every vertical line in
$A_0$ and every horizontal line in $A_1$ are finite. -/
theorem exists_finite_fiber_cover_nat_prod :
    ∃ A : Fin 2 → Set (ℕ × ℕ),
      (⋃ i, A i) = Set.univ ∧
      ∀ (i : Fin 2) (H : Set (ℕ × ℕ)),
        H ∈ prodLineFamily ℕ ℕ i → (H ∩ A i).Finite := by
  have hcard : #(ℕ × ℕ) ≤ Cardinal.aleph (0 + (0 : ℕ)) := by
    simp only [Nat.cast_zero, add_zero, Cardinal.aleph_zero, Cardinal.mk_prod, Cardinal.mk_nat,
      Cardinal.lift_id, Cardinal.mul_eq_self le_rfl, le_rfl]
  obtain ⟨A, hcov, hlt⟩ := exists_cover_card_inter_lt_aleph_of_hasMesh 0 0 2 hcard
    (prodLineFamily ℕ ℕ) (isLocallyFiniteHypergraph_prodLineFamily ℕ ℕ)
    (hasMesh_two_prodLineFamily ℕ ℕ)
  refine ⟨A, hcov, fun i H hH ↦ Cardinal.lt_aleph0_iff_finite.mp ?_⟩
  simpa only [Cardinal.aleph_zero] using hlt i H hH

end BenchmarkWitness

end PaperLib.Set
