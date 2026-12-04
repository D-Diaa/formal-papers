module

public import PaperLib.GroupTheory.RightAngledArtin.Functoriality
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import PaperLib.GroupTheory.Braid.GarsideTwist

/-!
# Distant-Generator Braid Graphs and Right-Angled Artin Homomorphisms into Artin Braid Groups

On `n` strands, elementary Artin half-twists `BraidGroup.sigma i` and `BraidGroup.sigma j`
(`i, j : Fin (n - 1)`) have disjoint geometric supports whenever `1 < |(i : ℤ) - (j : ℤ)|` and
commute in `TauCeti.BraidGroup n`, whereas consecutive generators share a strand and satisfy the
length-`3` Yang--Baxter braid relation. Encoding distant commutation as a simple graph
`TauCeti.BraidGroup.distantGraph n` on `Fin (n - 1)` produces canonical homomorphisms from its
Right-Angled Artin Group `(distantGraph n).RightAngledArtinGroup` into `BraidGroup n` and, for even
exponents, into the pure braid subgroup `BraidGroup.pureSubgroup n`.

We establish:
1. The distant-generator braid graph `distantGraph n`, uniform power lifts `distantRaagPowHom n k`
   (`(distantGraph n).raagGen i ↦ sigma i ^ k`), the canonical distant-braid homomorphism
   `distantRaagHom n` (`k = 1`), and pullback homomorphisms `distantIndexingHom` and
   `distantIndexingPowHom` along arbitrary distant indexings `ν : V → Fin (n - 1)`.
2. Exact strand-count regimes (`distantGraph n = ⊥ ↔ n ≤ 3`, `distantGraph n = ⊤ ↔ n ≤ 2`, and
   `distantGraph n ≠ ⊥ ∧ distantGraph n ≠ ⊤` for `4 ≤ n`), bottom and top induced-subgraph
   embeddings `distantGraphCastAddEmbedding` and `distantGraphNatAddEmbedding` intertwining
   `distantRaagPowHom` with `BraidGroup.castAdd` and `BraidGroup.natAdd`, and the abelianization
   isomorphism `abelianizationEquivInt : Abelianization (BraidGroup n) ≃* Multiplicative ℤ` for
   `2 ≤ n` via `ArtinGroup.exponentSum` (sharp against `Subsingleton (BraidGroup n)` for `n ≤ 1`).
3. Compatibility with `BraidGroup.permHom`, the pure-braid image parity criterion
   `(distantRaagPowHom n k).range ≤ pureSubgroup n ↔ Even k` (`2 ≤ n`), the exact injectivity
   threshold `Function.Injective (distantRaagHom n) ↔ n ≤ 2` (with two-strand isomorphism
   `distantRaagEquivTwo` and explicit Yang--Baxter kernel witness for `3 ≤ n`), and the
   four-strand partial-commutativity invariants of `distantGraph 4` (empty universal vertex set,
   distinct commuting outer generators `0` and `2`, non-commuting adjacent indices, and explicit
   free-product decomposition `(distantGraph 4).RightAngledArtinGroup ≃* (ℤ² ∗ ℤ)`).

## Main declarations

* `TauCeti.BraidGroup.distantGraph`, `TauCeti.BraidGroup.distantRaagPowHom`,
  `TauCeti.BraidGroup.distantRaagHom`: distant-generator simple graph on `Fin (n - 1)` and uniform
  power homomorphisms `(distantGraph n).RightAngledArtinGroup →* BraidGroup n`.
* `TauCeti.BraidGroup.distantIndexingGraphHom`, `TauCeti.BraidGroup.distantIndexingHom`,
  `TauCeti.BraidGroup.distantIndexingPowHom`: graph homomorphisms and pullback RAAG homomorphisms
  into `BraidGroup n` induced by distant indexings `ν : V → Fin (n - 1)`.
* `TauCeti.BraidGroup.distantGraph_eq_bot_iff`, `TauCeti.BraidGroup.distantGraph_eq_top_iff`,
  `TauCeti.BraidGroup.distantGraphCastAddEmbedding`,
  `TauCeti.BraidGroup.distantGraphNatAddEmbedding`,
  `TauCeti.BraidGroup.distantRaagPowHom_comp_mapHom_castAdd`,
  `TauCeti.BraidGroup.distantRaagPowHom_comp_mapHom_natAdd`: strand-count regimes and bottom/top
  strand-inclusion intertwining.
* `TauCeti.BraidGroup.abelianizationEquivInt`, `TauCeti.BraidGroup.subsingleton_of_le_one`,
  `TauCeti.BraidGroup.isEmpty_abelianization_mulEquiv_int_of_le_one`: writhe abelianization
  isomorphism `Abelianization (BraidGroup n) ≃* Multiplicative ℤ` for `2 ≤ n` and sharpness at
  `n ≤ 1`.
* `TauCeti.BraidGroup.range_distantRaagPowHom_le_pureSubgroup_iff`,
  `TauCeti.BraidGroup.distantRaagEquivTwo`,
  `TauCeti.BraidGroup.exists_ne_distantRaagHom_eq_of_three_le`,
  `TauCeti.BraidGroup.distantRaagHom_injective_iff`: pure-braid image parity criterion and exact
  `n ≤ 2` injectivity threshold for `distantRaagHom n`.
* `TauCeti.BraidGroup.universalVerts_distantGraph_four`,
  `TauCeti.BraidGroup.commute_distantGraph_four_raagGen_zero_two`,
  `TauCeti.BraidGroup.not_commute_distantGraph_four_raagGen_zero_one`,
  `TauCeti.BraidGroup.distantRaagFourEquivCoprod`: four-strand partial-commutativity invariants and
  `ℤ² ∗ ℤ` decomposition.
-/

public section

namespace TauCeti

namespace BraidGroup

/-! ### Distant-generator braid graph, power lifts, and distant indexings -/

section DefsAndLifts

/-- For natural numbers `a` and `b`, their integer distance strictly exceeds `1` if and only if
`a + 2 ≤ b` or `b + 2 ≤ a`. -/
theorem one_lt_abs_sub_iff {a b : ℕ} :
    1 < |(a : ℤ) - (b : ℤ)| ↔ a + 2 ≤ b ∨ b + 2 ≤ a := by
  rw [lt_abs]
  omega

/-- The distant-generator braid graph `Γ_dist(n)` on the generator index set `Fin (n - 1)` of
`BraidGroup n`, in which `i` and `j` are adjacent if and only if `1 < |(i : ℤ) - (j : ℤ)|`. -/
def distantGraph (n : ℕ) : SimpleGraph (Fin (n - 1)) where
  Adj i j := 1 < |(i : ℤ) - (j : ℤ)|
  symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional unfolding of `TauCeti.BraidGroup.distantGraph`. -/
theorem distantGraph_def (n : ℕ) :
    distantGraph n =
      { Adj := fun i j : Fin (n - 1) ↦ 1 < |(i : ℤ) - (j : ℤ)|
        symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
        loopless := ⟨fun _ h ↦ by simp at h⟩ } :=
  (rfl)

/-- Adjacency in `distantGraph n` holds if and only if `1 < |(i : ℤ) - (j : ℤ)|`. -/
@[simp, grind =]
theorem distantGraph_adj_iff_abs {n : ℕ} {i j : Fin (n - 1)} :
    (distantGraph n).Adj i j ↔ 1 < |(i : ℤ) - (j : ℤ)| :=
  Iff.rfl

/-- Two generator indices `i, j : Fin (n - 1)` are adjacent in `distantGraph n` if and only if
`(i : ℕ) + 2 ≤ (j : ℕ)` or `(j : ℕ) + 2 ≤ (i : ℕ)`. -/
theorem distantGraph_adj_iff {n : ℕ} {i j : Fin (n - 1)} :
    (distantGraph n).Adj i j ↔ (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ) :=
  distantGraph_adj_iff_abs.trans one_lt_abs_sub_iff

/-- Elementary braids indexed by adjacent vertices of `distantGraph n` commute in `BraidGroup n`. -/
theorem commute_sigma_of_distantGraph_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (distantGraph n).Adj i j) :
    Commute (sigma i) (sigma j) :=
  sigma_mul_sigma_comm (distantGraph_adj_iff.mp h)

/-- Uniform `k`-th power homomorphism `A(Γ_dist(n)) →* BraidGroup n` sending each vertex generator
`(distantGraph n).raagGen i` to `sigma i ^ k`. -/
noncomputable def distantRaagPowHom (n : ℕ) (k : ℤ) :
    (distantGraph n).RightAngledArtinGroup →* BraidGroup n :=
  (distantGraph n).raagLift (fun i ↦ sigma i ^ k) fun h ↦
    (commute_sigma_of_distantGraph_adj h).zpow_zpow k k

/-- Definitional unfolding of `TauCeti.BraidGroup.distantRaagPowHom`. -/
theorem distantRaagPowHom_def (n : ℕ) (k : ℤ) :
    distantRaagPowHom n k =
      (distantGraph n).raagLift (fun i ↦ sigma i ^ k)
        (fun h ↦ (commute_sigma_of_distantGraph_adj h).zpow_zpow k k) :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantRaagPowHom` on a vertex generator `raagGen i`. -/
@[simp, grind =]
theorem distantRaagPowHom_raagGen (n : ℕ) (k : ℤ) (i : Fin (n - 1)) :
    distantRaagPowHom n k ((distantGraph n).raagGen i) = sigma i ^ k := by
  rw [distantRaagPowHom_def, SimpleGraph.raagLift_raagGen]

/-- Canonical distant-braid homomorphism `A(Γ_dist(n)) →* BraidGroup n` sending each vertex
generator `(distantGraph n).raagGen i` to the elementary braid `sigma i`. -/
noncomputable def distantRaagHom (n : ℕ) :
    (distantGraph n).RightAngledArtinGroup →* BraidGroup n :=
  (distantGraph n).raagLift sigma fun h ↦ commute_sigma_of_distantGraph_adj h

/-- Definitional unfolding of `TauCeti.BraidGroup.distantRaagHom`. -/
theorem distantRaagHom_def (n : ℕ) :
    distantRaagHom n =
      (distantGraph n).raagLift sigma (fun h ↦ commute_sigma_of_distantGraph_adj h) :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantRaagHom` on a vertex generator `raagGen i`. -/
@[simp, grind =]
theorem distantRaagHom_raagGen (n : ℕ) (i : Fin (n - 1)) :
    distantRaagHom n ((distantGraph n).raagGen i) = sigma i := by
  rw [distantRaagHom_def, SimpleGraph.raagLift_raagGen]

/-- At exponent `k = 1`, the uniform power lift `distantRaagPowHom n 1` equals
`distantRaagHom n`. -/
@[simp]
theorem distantRaagPowHom_one (n : ℕ) :
    distantRaagPowHom n 1 = distantRaagHom n :=
  (distantGraph n).raag_hom_ext fun i ↦ by simp

/-- At exponent `k = 0`, the uniform power lift `distantRaagPowHom n 0` is the trivial
homomorphism. -/
@[simp]
theorem distantRaagPowHom_zero (n : ℕ) :
    distantRaagPowHom n 0 = 1 :=
  (distantGraph n).raag_hom_ext fun i ↦ by simp

section DistantIndexing

variable {V : Type*} {Γ : SimpleGraph V} {n : ℕ}

/-- Graph homomorphism `Γ →g distantGraph n` induced by a distant indexing `ν : V → Fin (n - 1)`
sending adjacent vertices of `Γ` to indices at integer distance strictly greater than `1`. -/
def distantIndexingGraphHom (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) :
    Γ →g distantGraph n where
  toFun := ν
  map_rel' hadj := distantGraph_adj_iff_abs.mpr (hν hadj)

/-- Definitional unfolding of `TauCeti.BraidGroup.distantIndexingGraphHom`. -/
theorem distantIndexingGraphHom_def (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) :
    distantIndexingGraphHom ν hν =
      { toFun := ν, map_rel' := fun hadj ↦ distantGraph_adj_iff_abs.mpr (hν hadj) } :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantIndexingGraphHom` at a vertex `v`. -/
@[simp, grind =]
theorem distantIndexingGraphHom_apply (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) (v : V) :
    distantIndexingGraphHom ν hν v = ν v :=
  (rfl)

/-- Pullback homomorphism `Γ.RightAngledArtinGroup →* BraidGroup n` along a distant indexing
`ν : V → Fin (n - 1)`, sending `Γ.raagGen v` to `sigma (ν v)`. -/
noncomputable def distantIndexingHom (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) :
    Γ.RightAngledArtinGroup →* BraidGroup n :=
  (distantRaagHom n).comp
    (SimpleGraph.RightAngledArtinGroup.mapHom (distantIndexingGraphHom ν hν))

/-- Definitional unfolding of `TauCeti.BraidGroup.distantIndexingHom`. -/
theorem distantIndexingHom_def (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) :
    distantIndexingHom ν hν =
      (distantRaagHom n).comp
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantIndexingGraphHom ν hν)) :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantIndexingHom` on a vertex generator `Γ.raagGen v`. -/
@[simp, grind =]
theorem distantIndexingHom_raagGen (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) (v : V) :
    distantIndexingHom ν hν (Γ.raagGen v) = sigma (ν v) := by
  rw [distantIndexingHom_def, MonoidHom.comp_apply,
    SimpleGraph.RightAngledArtinGroup.mapHom_raagGen, distantIndexingGraphHom_apply,
    distantRaagHom_raagGen]

/-- Uniform `k`-th power pullback homomorphism `Γ.RightAngledArtinGroup →* BraidGroup n` along a
distant indexing `ν : V → Fin (n - 1)`, sending `Γ.raagGen v` to `sigma (ν v) ^ k`. -/
noncomputable def distantIndexingPowHom (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) (k : ℤ) :
    Γ.RightAngledArtinGroup →* BraidGroup n :=
  (distantRaagPowHom n k).comp
    (SimpleGraph.RightAngledArtinGroup.mapHom (distantIndexingGraphHom ν hν))

/-- Definitional unfolding of `TauCeti.BraidGroup.distantIndexingPowHom`. -/
theorem distantIndexingPowHom_def (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) (k : ℤ) :
    distantIndexingPowHom ν hν k =
      (distantRaagPowHom n k).comp
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantIndexingGraphHom ν hν)) :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantIndexingPowHom` on a vertex generator `Γ.raagGen v`. -/
@[simp, grind =]
theorem distantIndexingPowHom_raagGen (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) (k : ℤ) (v : V) :
    distantIndexingPowHom ν hν k (Γ.raagGen v) = sigma (ν v) ^ k := by
  rw [distantIndexingPowHom_def, MonoidHom.comp_apply,
    SimpleGraph.RightAngledArtinGroup.mapHom_raagGen, distantIndexingGraphHom_apply,
    distantRaagPowHom_raagGen]

/-- At exponent `k = 1`, `TauCeti.BraidGroup.distantIndexingPowHom` equals
`TauCeti.BraidGroup.distantIndexingHom`. -/
@[simp]
theorem distantIndexingPowHom_one (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) :
    distantIndexingPowHom ν hν 1 = distantIndexingHom ν hν :=
  Γ.raag_hom_ext fun v ↦ by simp

/-- At exponent `k = 0`, `TauCeti.BraidGroup.distantIndexingPowHom` is the trivial homomorphism. -/
@[simp]
theorem distantIndexingPowHom_zero (ν : V → Fin (n - 1))
    (hν : ∀ ⦃u v : V⦄, Γ.Adj u v → 1 < |(ν u : ℤ) - (ν v : ℤ)|) :
    distantIndexingPowHom ν hν 0 = 1 :=
  Γ.raag_hom_ext fun v ↦ by simp

end DistantIndexing

end DefsAndLifts

/-! ### Strand-count regimes, strand-inclusion embeddings, and abelianization -/

section RegimesAndStrandInclusions

/-- The distant-generator braid graph `distantGraph n` is edgeless (`⊥`) if and only if `n ≤ 3`. -/
@[simp]
theorem distantGraph_eq_bot_iff {n : ℕ} :
    distantGraph n = ⊥ ↔ n ≤ 3 := by
  refine ⟨fun hbot ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hlt
    have hadj :
        (distantGraph n).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
      distantGraph_adj_iff.mpr (Or.inl (by simp))
    rw [hbot] at hadj
    exact hadj
  · ext i j
    simp only [distantGraph_adj_iff, SimpleGraph.bot_adj, iff_false]
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- The distant-generator braid graph `distantGraph n` is complete (`⊤`) if and only if `n ≤ 2`. -/
@[simp]
theorem distantGraph_eq_top_iff {n : ℕ} :
    distantGraph n = ⊤ ↔ n ≤ 2 := by
  refine ⟨fun htop ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hlt
    have hne : (⟨0, by omega⟩ : Fin (n - 1)) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hadj : (distantGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [htop]
      exact (SimpleGraph.top_adj _ _).mpr hne
    have hdist := distantGraph_adj_iff.mp hadj
    simp at hdist
  · ext i j
    have hi := i.isLt
    have hj := j.isLt
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp

/-- For every `n ≥ 4`, the distant-generator braid graph `distantGraph n` is neither edgeless nor
complete (`distantGraph n ≠ ⊥ ∧ distantGraph n ≠ ⊤`). -/
theorem distantGraph_ne_bot_and_ne_top_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    distantGraph n ≠ ⊥ ∧ distantGraph n ≠ ⊤ := by
  rw [ne_eq, distantGraph_eq_bot_iff, ne_eq, distantGraph_eq_top_iff]
  omega

/-- Bottom generator-index inclusion `Fin.castAdd m` as an induced-subgraph embedding
`distantGraph (n + 1) ↪g distantGraph (n + m + 1)`. -/
def distantGraphCastAddEmbedding (n m : ℕ) :
    distantGraph (n + 1) ↪g distantGraph (n + m + 1) where
  toFun := Fin.castAdd m
  inj' := Fin.castAdd_injective n m
  map_rel_iff' {i j} := by
    simp only [Function.Embedding.coeFn_mk, distantGraph_adj_iff, Fin.val_castAdd]

/-- Definitional unfolding of `TauCeti.BraidGroup.distantGraphCastAddEmbedding`. -/
theorem distantGraphCastAddEmbedding_def (n m : ℕ) :
    distantGraphCastAddEmbedding n m =
      { toFun := Fin.castAdd m
        inj' := Fin.castAdd_injective n m
        map_rel_iff' := fun {i j} ↦ by
          simp only [Function.Embedding.coeFn_mk, distantGraph_adj_iff, Fin.val_castAdd] } :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantGraphCastAddEmbedding` at an index `i`. -/
@[simp, grind =]
theorem distantGraphCastAddEmbedding_apply (n m : ℕ) (i : Fin n) :
    @DFunLike.coe (@SimpleGraph.Embedding (Fin n) (Fin (n + m))
        (distantGraph (n + 1)) (distantGraph (n + m + 1)))
      (Fin n) (fun _ ↦ Fin (n + m)) RelEmbedding.instFunLike
      (distantGraphCastAddEmbedding n m) i = Fin.castAdd m i :=
  (rfl)

/-- The RAAG homomorphism induced by the bottom strand-index embedding
`distantGraphCastAddEmbedding n m` is injective. -/
theorem mapHom_distantGraphCastAddEmbedding_injective (n m : ℕ) :
    Function.Injective
      (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphCastAddEmbedding n m).toHom) :=
  SimpleGraph.RightAngledArtinGroup.mapHom_toHom_injective (distantGraphCastAddEmbedding n m)

/-- Top shifted generator-index inclusion `Fin.natAdd n` as an induced-subgraph embedding
`distantGraph (m + 1) ↪g distantGraph (n + m + 1)`. -/
def distantGraphNatAddEmbedding (n m : ℕ) :
    distantGraph (m + 1) ↪g distantGraph (n + m + 1) where
  toFun := Fin.natAdd n
  inj' := Fin.natAdd_injective m n
  map_rel_iff' {i j} := by
    simp only [Function.Embedding.coeFn_mk, distantGraph_adj_iff, Fin.val_natAdd]
    omega

/-- Definitional unfolding of `TauCeti.BraidGroup.distantGraphNatAddEmbedding`. -/
theorem distantGraphNatAddEmbedding_def (n m : ℕ) :
    distantGraphNatAddEmbedding n m =
      { toFun := Fin.natAdd n
        inj' := Fin.natAdd_injective m n
        map_rel_iff' := fun {i j} ↦ by
          simp only [Function.Embedding.coeFn_mk, distantGraph_adj_iff, Fin.val_natAdd]
          omega } :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantGraphNatAddEmbedding` at an index `j`. -/
@[simp, grind =]
theorem distantGraphNatAddEmbedding_apply (n m : ℕ) (j : Fin m) :
    @DFunLike.coe (@SimpleGraph.Embedding (Fin m) (Fin (n + m))
        (distantGraph (m + 1)) (distantGraph (n + m + 1)))
      (Fin m) (fun _ ↦ Fin (n + m)) RelEmbedding.instFunLike
      (distantGraphNatAddEmbedding n m) j = Fin.natAdd n j :=
  (rfl)

/-- The RAAG homomorphism induced by the top shifted strand-index embedding
`distantGraphNatAddEmbedding n m` is injective. -/
theorem mapHom_distantGraphNatAddEmbedding_injective (n m : ℕ) :
    Function.Injective
      (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphNatAddEmbedding n m).toHom) :=
  SimpleGraph.RightAngledArtinGroup.mapHom_toHom_injective (distantGraphNatAddEmbedding n m)

/-- Bottom strand-inclusion intertwining: composing `distantRaagPowHom (n + m + 1) k` with the
induced homomorphism of `distantGraphCastAddEmbedding n m` equals composing `BraidGroup.castAdd m`
with `distantRaagPowHom (n + 1) k`. -/
theorem distantRaagPowHom_comp_mapHom_castAdd (n m : ℕ) (k : ℤ) :
    (distantRaagPowHom (n + m + 1) k).comp
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphCastAddEmbedding n m).toHom) =
      (castAdd m).comp (distantRaagPowHom (n + 1) k) :=
  (distantGraph (n + 1)).raag_hom_ext fun i ↦ by
    simp only [MonoidHom.comp_apply, SimpleGraph.RightAngledArtinGroup.mapHom_raagGen,
      SimpleGraph.Embedding.coe_toHom, Nat.add_one_sub_one, distantGraphCastAddEmbedding_apply]
    rw [distantRaagPowHom_raagGen, distantRaagPowHom_raagGen, map_zpow, castAdd_sigma]

/-- Pointwise bottom strand-inclusion intertwining for `TauCeti.BraidGroup.distantRaagPowHom`. -/
@[simp, grind =]
theorem distantRaagPowHom_mapHom_castAdd_apply (n m : ℕ) (k : ℤ)
    (x : (distantGraph (n + 1)).RightAngledArtinGroup) :
    distantRaagPowHom (n + m + 1) k
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphCastAddEmbedding n m).toHom x) =
      castAdd m (distantRaagPowHom (n + 1) k x) :=
  DFunLike.congr_fun (distantRaagPowHom_comp_mapHom_castAdd n m k) x

/-- Bottom strand-inclusion intertwining for the canonical distant-braid homomorphism
`distantRaagHom`. -/
theorem distantRaagHom_comp_mapHom_castAdd (n m : ℕ) :
    (distantRaagHom (n + m + 1)).comp
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphCastAddEmbedding n m).toHom) =
      (castAdd m).comp (distantRaagHom (n + 1)) := by
  simpa only [distantRaagPowHom_one] using distantRaagPowHom_comp_mapHom_castAdd n m 1

/-- Pointwise bottom strand-inclusion intertwining for `TauCeti.BraidGroup.distantRaagHom`. -/
@[simp, grind =]
theorem distantRaagHom_mapHom_castAdd_apply (n m : ℕ)
    (x : (distantGraph (n + 1)).RightAngledArtinGroup) :
    distantRaagHom (n + m + 1)
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphCastAddEmbedding n m).toHom x) =
      castAdd m (distantRaagHom (n + 1) x) :=
  DFunLike.congr_fun (distantRaagHom_comp_mapHom_castAdd n m) x

/-- Top strand-inclusion intertwining: composing `distantRaagPowHom (n + m + 1) k` with the
induced homomorphism of `distantGraphNatAddEmbedding n m` equals composing `BraidGroup.natAdd n`
with `distantRaagPowHom (m + 1) k`. -/
theorem distantRaagPowHom_comp_mapHom_natAdd (n m : ℕ) (k : ℤ) :
    (distantRaagPowHom (n + m + 1) k).comp
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphNatAddEmbedding n m).toHom) =
      (natAdd n).comp (distantRaagPowHom (m + 1) k) :=
  (distantGraph (m + 1)).raag_hom_ext fun j ↦ by
    simp only [MonoidHom.comp_apply, SimpleGraph.RightAngledArtinGroup.mapHom_raagGen,
      SimpleGraph.Embedding.coe_toHom, Nat.add_one_sub_one, distantGraphNatAddEmbedding_apply]
    rw [distantRaagPowHom_raagGen, distantRaagPowHom_raagGen, map_zpow, natAdd_sigma]

/-- Pointwise top strand-inclusion intertwining for `TauCeti.BraidGroup.distantRaagPowHom`. -/
@[simp, grind =]
theorem distantRaagPowHom_mapHom_natAdd_apply (n m : ℕ) (k : ℤ)
    (x : (distantGraph (m + 1)).RightAngledArtinGroup) :
    distantRaagPowHom (n + m + 1) k
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphNatAddEmbedding n m).toHom x) =
      natAdd n (distantRaagPowHom (m + 1) k x) :=
  DFunLike.congr_fun (distantRaagPowHom_comp_mapHom_natAdd n m k) x

/-- Top strand-inclusion intertwining for the canonical distant-braid homomorphism
`distantRaagHom`. -/
theorem distantRaagHom_comp_mapHom_natAdd (n m : ℕ) :
    (distantRaagHom (n + m + 1)).comp
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphNatAddEmbedding n m).toHom) =
      (natAdd n).comp (distantRaagHom (m + 1)) := by
  simpa only [distantRaagPowHom_one] using distantRaagPowHom_comp_mapHom_natAdd n m 1

/-- Pointwise top strand-inclusion intertwining for `TauCeti.BraidGroup.distantRaagHom`. -/
@[simp, grind =]
theorem distantRaagHom_mapHom_natAdd_apply (n m : ℕ)
    (x : (distantGraph (m + 1)).RightAngledArtinGroup) :
    distantRaagHom (n + m + 1)
        (SimpleGraph.RightAngledArtinGroup.mapHom (distantGraphNatAddEmbedding n m).toHom x) =
      natAdd n (distantRaagHom (m + 1) x) :=
  DFunLike.congr_fun (distantRaagHom_comp_mapHom_natAdd n m) x

end RegimesAndStrandInclusions

section BraidAbelianization

private def intToBraidAbelianizationHom {n : ℕ} (hn : 2 ≤ n) :
    Multiplicative ℤ →* Group.Abelianization (BraidGroup n) where
  toFun m := Group.Abelianization.of (sigma ⟨0, by omega⟩) ^ m.toAdd
  map_one' := zpow_zero _
  map_mul' x y := by rw [toAdd_mul, zpow_add]

/-- For `n ≥ 2`, the exponent-sum (writhe) homomorphism `ArtinGroup.exponentSum` descends to a
canonical multiplicative isomorphism `Abelianization (BraidGroup n) ≃* Multiplicative ℤ` sending
each `[sigma i]` to `Multiplicative.ofAdd 1`. -/
def abelianizationEquivInt {n : ℕ} (hn : 2 ≤ n) :
    Group.Abelianization (BraidGroup n) ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))))
    (intToBraidAbelianizationHom hn)
    (Group.Abelianization.hom_ext _ _ <| hom_ext fun i ↦ by
      simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of, exponentSum_sigma,
        intToBraidAbelianizationHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one,
        MonoidHom.id_apply]
      exact abelianization_of_sigma_eq ⟨0, by omega⟩ i)
    (MonoidHom.ext fun m ↦ by
      simp only [MonoidHom.comp_apply, intToBraidAbelianizationHom, MonoidHom.coe_mk,
        OneHom.coe_mk, map_zpow, Group.Abelianization.lift_apply_of, exponentSum_sigma,
        MonoidHom.id_apply]
      exact Multiplicative.toAdd.injective (by simp))

/-- Definitional unfolding of `TauCeti.BraidGroup.abelianizationEquivInt` as a monoid
homomorphism. -/
theorem abelianizationEquivInt_def {n : ℕ} (hn : 2 ≤ n) :
    (abelianizationEquivInt hn).toMonoidHom =
      Group.Abelianization.lift (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))) :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.abelianizationEquivInt` on `Abelianization.of (sigma i)`. -/
@[simp, grind =]
theorem abelianizationEquivInt_of_sigma {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    abelianizationEquivInt hn (Group.Abelianization.of (sigma i)) = Multiplicative.ofAdd 1 := by
  change (abelianizationEquivInt hn).toMonoidHom (Group.Abelianization.of (sigma i)) = _
  rw [abelianizationEquivInt_def, Group.Abelianization.lift_apply_of, exponentSum_sigma]

/-- Evaluating the inverse of `TauCeti.BraidGroup.abelianizationEquivInt` on
`Multiplicative.ofAdd m`. -/
@[simp, grind =]
theorem abelianizationEquivInt_symm_ofAdd {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    (abelianizationEquivInt hn).symm (Multiplicative.ofAdd m) =
      Group.Abelianization.of (sigma ⟨0, by omega⟩) ^ m := by
  apply (abelianizationEquivInt hn).injective
  simp only [MulEquiv.apply_symm_apply, map_zpow, abelianizationEquivInt_of_sigma]
  exact Multiplicative.toAdd.injective (by simp)

/-- Sharpness of `2 ≤ n` in `abelianizationEquivInt`: when `n ≤ 1`, `Abelianization (BraidGroup n)`
is trivial and admits no multiplicative isomorphism with the nontrivial group
`Multiplicative ℤ`. -/
theorem isEmpty_abelianization_mulEquiv_int_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsEmpty (Group.Abelianization (BraidGroup n) ≃* Multiplicative ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  have _ : Subsingleton (BraidGroup n) := subsingleton_of_le_one hn
  have hsub : Subsingleton (Group.Abelianization (BraidGroup n)) :=
    QuotientGroup.mk_surjective.subsingleton
  have hsymm : e.symm (Multiplicative.ofAdd 0) = e.symm (Multiplicative.ofAdd 1) :=
    @Subsingleton.elim _ hsub _ _
  have h01 : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    e.symm.injective hsymm
  exact absurd (congrArg Multiplicative.toAdd h01) (by decide)

end BraidAbelianization

/-! ### Pure-braid power lifts, exact injectivity threshold, and four-strand structure -/

section PureLiftsAndInjectivity

/-- Composing `permHom n` with `distantRaagHom n` sends the `i`-th RAAG vertex generator to the
adjacent strand transposition `transposition i`. -/
@[grind =]
theorem permHom_distantRaagHom_raagGen (n : ℕ) (i : Fin (n - 1)) :
    permHom n (distantRaagHom n ((distantGraph n).raagGen i)) = transposition i := by
  rw [distantRaagHom_raagGen, permHom_sigma]

/-- Composing `permHom n` with `distantRaagPowHom n k` sends the `i`-th RAAG vertex generator to
`transposition i ^ k`. -/
@[grind =]
theorem permHom_distantRaagPowHom_raagGen (n : ℕ) (k : ℤ) (i : Fin (n - 1)) :
    permHom n (distantRaagPowHom n k ((distantGraph n).raagGen i)) = transposition i ^ k := by
  rw [distantRaagPowHom_raagGen, map_zpow, permHom_sigma]

private lemma raag_induction_on {V : Type*} (Γ : SimpleGraph V)
    {p : Γ.RightAngledArtinGroup → Prop} (x : Γ.RightAngledArtinGroup)
    (gen : ∀ v : V, p (Γ.raagGen v)) (one : p 1)
    (mul : ∀ a b : Γ.RightAngledArtinGroup, p a → p b → p (a * b))
    (inv : ∀ a : Γ.RightAngledArtinGroup, p a → p a⁻¹) : p x :=
  ArtinGroup.gen_induction_on Γ.rightAngledCoxeterMatrix x
    (fun v ↦ Γ.raagGen_def v ▸ gen v) one mul inv

/-- For every `n : ℕ` and every even integer `k : ℤ`, the image of the uniform power lift
`distantRaagPowHom n k` is contained in the pure braid subgroup `pureSubgroup n`. -/
theorem range_distantRaagPowHom_le_pureSubgroup_of_even {n : ℕ} {k : ℤ} (hk : Even k) :
    (distantRaagPowHom n k).range ≤ pureSubgroup n := by
  rintro _ ⟨x, rfl⟩
  refine raag_induction_on (p := fun y ↦ distantRaagPowHom n k y ∈ pureSubgroup n)
    (distantGraph n) x
    (fun i ↦ by
      rw [distantRaagPowHom_raagGen, sigma_zpow_mem_pureSubgroup_iff]
      exact hk)
    (by rw [map_one]; exact one_mem _)
    (fun a b ha hb ↦ by rw [map_mul]; exact mul_mem ha hb)
    (fun a ha ↦ by rw [map_inv]; exact inv_mem ha)

/-- Exact parity criterion for pure-braid power lifts (`2 ≤ n`): the image of
`distantRaagPowHom n k` lies in `pureSubgroup n` if and only if `k` is even. -/
@[simp]
theorem range_distantRaagPowHom_le_pureSubgroup_iff {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    (distantRaagPowHom n k).range ≤ pureSubgroup n ↔ Even k := by
  refine ⟨fun hle ↦ ?_, range_distantRaagPowHom_le_pureSubgroup_of_even⟩
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hmem : distantRaagPowHom n k ((distantGraph n).raagGen i₀) ∈ pureSubgroup n :=
    hle ⟨(distantGraph n).raagGen i₀, rfl⟩
  rwa [distantRaagPowHom_raagGen, sigma_zpow_mem_pureSubgroup_iff] at hmem

/-- Sharpness of `2 ≤ n` in `range_distantRaagPowHom_le_pureSubgroup_iff`: for `n ≤ 1`, the image
of `distantRaagPowHom n k` lies in `pureSubgroup n` for every integer `k` (even when `k` is
odd). -/
theorem range_distantRaagPowHom_le_pureSubgroup_of_le_one {n : ℕ} (hn : n ≤ 1) (k : ℤ) :
    (distantRaagPowHom n k).range ≤ pureSubgroup n := by
  rintro _ ⟨x, rfl⟩
  rw [eq_one_of_le_one hn (distantRaagPowHom n k x)]
  exact one_mem _

/-- When `n ≤ 1`, `(distantGraph n).RightAngledArtinGroup` has empty vertex set and is trivial
(`Subsingleton`). -/
theorem subsingleton_distantRaag_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (distantGraph n).RightAngledArtinGroup := by
  have hid : MonoidHom.id (distantGraph n).RightAngledArtinGroup = 1 :=
    (distantGraph n).raag_hom_ext fun i ↦ absurd i.isLt (by omega)
  exact ⟨fun x y ↦ (DFunLike.congr_fun hid x).trans (DFunLike.congr_fun hid y).symm⟩

/-- On `2` strands, the canonical homomorphism `distantRaagHom 2` is a multiplicative isomorphism
`(distantGraph 2).RightAngledArtinGroup ≃* BraidGroup 2`. -/
noncomputable def distantRaagEquivTwo :
    (distantGraph 2).RightAngledArtinGroup ≃* BraidGroup 2 :=
  MonoidHom.toMulEquiv
    (distantRaagHom 2)
    (lift (fun i : Fin 1 ↦ (distantGraph 2).raagGen i)
      (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega)
      (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega))
    ((distantGraph 2).raag_hom_ext fun i ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [distantRaagHom_raagGen 2 i, lift_sigma])
    (hom_ext fun i ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [lift_sigma, distantRaagHom_raagGen 2 i])

/-- Definitional unfolding of `TauCeti.BraidGroup.distantRaagEquivTwo` as a monoid
homomorphism. -/
theorem distantRaagEquivTwo_def :
    distantRaagEquivTwo.toMonoidHom = distantRaagHom 2 :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantRaagEquivTwo` yields `distantRaagHom 2`. -/
@[simp, grind =]
theorem distantRaagEquivTwo_apply (x : (distantGraph 2).RightAngledArtinGroup) :
    distantRaagEquivTwo x = distantRaagHom 2 x :=
  (rfl)

/-- Evaluating `TauCeti.BraidGroup.distantRaagEquivTwo` on a vertex generator `raagGen i`. -/
theorem distantRaagEquivTwo_raagGen (i : Fin 1) :
    distantRaagEquivTwo ((distantGraph 2).raagGen i) = sigma i :=
  distantRaagHom_raagGen 2 i

/-- Evaluating the inverse of `TauCeti.BraidGroup.distantRaagEquivTwo` on `sigma i`. -/
@[simp, grind =]
theorem distantRaagEquivTwo_symm_sigma (i : Fin 1) :
    distantRaagEquivTwo.symm (sigma i) = (distantGraph 2).raagGen i := by
  apply distantRaagEquivTwo.injective
  rw [MulEquiv.apply_symm_apply, distantRaagEquivTwo_apply, distantRaagHom_raagGen 2 i]

/-- For `n ≥ 3`, the length-`3` alternating words `ι(0) * ι(1) * ι(0)` and `ι(1) * ι(0) * ι(1)` on
the first two generators are distinct in `(distantGraph n).RightAngledArtinGroup`. -/
theorem distantGraph_raagGen_braid_ne {n : ℕ} (hn : 3 ≤ n) :
    (distantGraph n).raagGen ⟨0, by omega⟩ * (distantGraph n).raagGen ⟨1, by omega⟩ *
        (distantGraph n).raagGen ⟨0, by omega⟩ ≠
      (distantGraph n).raagGen ⟨1, by omega⟩ * (distantGraph n).raagGen ⟨0, by omega⟩ *
        (distantGraph n).raagGen ⟨1, by omega⟩ := by
  intro heq
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  have hcoord :=
    congrArg (fun z ↦ ((distantGraph n).toFinsuppInt z).toAdd i₀) heq
  simp only [map_mul, SimpleGraph.toFinsuppInt_raagGen, toAdd_mul, toAdd_ofAdd,
    Finsupp.add_apply] at hcoord
  change (Finsupp.single i₀ (1 : ℤ) i₀ + Finsupp.single i₁ 1 i₀ + Finsupp.single i₀ 1 i₀) =
      (Finsupp.single i₁ 1 i₀ + Finsupp.single i₀ 1 i₀ + Finsupp.single i₁ 1 i₀) at hcoord
  simp [h10] at hcoord

/-- For `n ≥ 3`, the distinct RAAG elements `ι(0) * ι(1) * ι(0)` and `ι(1) * ι(0) * ι(1)` have
equal image `sigma 0 * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1` under `distantRaagHom n`. -/
theorem distantRaagHom_raagGen_braid_eq {n : ℕ} (hn : 3 ≤ n) :
    distantRaagHom n
        ((distantGraph n).raagGen ⟨0, by omega⟩ * (distantGraph n).raagGen ⟨1, by omega⟩ *
          (distantGraph n).raagGen ⟨0, by omega⟩) =
      distantRaagHom n
        ((distantGraph n).raagGen ⟨1, by omega⟩ * (distantGraph n).raagGen ⟨0, by omega⟩ *
          (distantGraph n).raagGen ⟨1, by omega⟩) := by
  simp only [map_mul, distantRaagHom_raagGen]
  exact sigma_braid (Or.inl rfl)

/-- Whenever `n ≥ 3`, there exist distinct elements of `(distantGraph n).RightAngledArtinGroup`
with equal image under `distantRaagHom n`. -/
theorem exists_ne_distantRaagHom_eq_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ x y : (distantGraph n).RightAngledArtinGroup,
      x ≠ y ∧ distantRaagHom n x = distantRaagHom n y :=
  ⟨_, _, distantGraph_raagGen_braid_ne hn, distantRaagHom_raagGen_braid_eq hn⟩

/-- Exact injectivity threshold: the canonical distant-braid homomorphism `distantRaagHom n` is
injective if and only if `n ≤ 2`. -/
@[simp]
theorem distantRaagHom_injective_iff (n : ℕ) :
    Function.Injective (distantRaagHom n) ↔ n ≤ 2 := by
  refine ⟨fun hinj ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hlt
    obtain ⟨x, y, hxy, heq⟩ := exists_ne_distantRaagHom_eq_of_three_le (by omega : 3 ≤ n)
    exact hxy (hinj heq)
  · rcases eq_or_lt_of_le hn with rfl | hlt
    · exact distantRaagEquivTwo.injective
    · have _ : Subsingleton (distantGraph n).RightAngledArtinGroup :=
        subsingleton_distantRaag_of_le_one (by omega)
      exact fun _ _ _ ↦ Subsingleton.elim _ _

end PureLiftsAndInjectivity

/-! ### Four-strand partial-commutativity structure -/

section FourStrands

/-- On `4` strands (`Fin 3 = {0, 1, 2}`), generator indices `0` and `2` are adjacent in
`distantGraph 4`. -/
theorem distantGraph_four_adj_zero_two :
    (distantGraph 4).Adj 0 2 :=
  distantGraph_adj_iff.mpr (Or.inl (by decide))

/-- On `4` strands, consecutive generator indices `0` and `1` are not adjacent in
`distantGraph 4`. -/
theorem not_distantGraph_four_adj_zero_one :
    ¬ (distantGraph 4).Adj 0 1 := by
  simp

/-- On `4` strands, consecutive generator indices `1` and `2` are not adjacent in
`distantGraph 4`. -/
theorem not_distantGraph_four_adj_one_two :
    ¬ (distantGraph 4).Adj 1 2 := by
  simp

/-- On `4` strands, `distantGraph 4` has no universal vertices
(`(distantGraph 4).universalVerts = ∅`). -/
@[simp]
theorem universalVerts_distantGraph_four :
    (distantGraph 4).universalVerts = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
  have huniv : ∀ ⦃w : Fin 3⦄, v ≠ w → (distantGraph 4).Adj v w := hv
  fin_cases v
  · exact not_distantGraph_four_adj_zero_one (huniv (by decide))
  · exact not_distantGraph_four_adj_one_two (huniv (by decide))
  · exact not_distantGraph_four_adj_one_two (huniv (by decide)).symm

/-- In `(distantGraph 4).RightAngledArtinGroup`, vertex generators `0` and `2` are distinct. -/
theorem distantGraph_four_raagGen_zero_ne_two :
    (distantGraph 4).raagGen 0 ≠ (distantGraph 4).raagGen 2 :=
  fun h ↦ absurd ((distantGraph 4).raagGen_injective h) (by decide)

/-- In `(distantGraph 4).RightAngledArtinGroup`, the distant generators `0` and `2` commute. -/
theorem commute_distantGraph_four_raagGen_zero_two :
    Commute ((distantGraph 4).raagGen 0) ((distantGraph 4).raagGen 2) :=
  (distantGraph 4).commute_raagGen_of_adj distantGraph_four_adj_zero_two

/-- In `(distantGraph 4).RightAngledArtinGroup`, the consecutive generators `0` and `1` do not
commute. -/
theorem not_commute_distantGraph_four_raagGen_zero_one :
    ¬ Commute ((distantGraph 4).raagGen 0) ((distantGraph 4).raagGen 1) := by
  rw [SimpleGraph.RightAngledArtinGroup.commute_raagGen_iff]
  rintro (h | hadj)
  · exact absurd h (by decide)
  · exact not_distantGraph_four_adj_zero_one hadj

/-- In `(distantGraph 4).RightAngledArtinGroup`, the consecutive generators `1` and `2` do not
commute. -/
theorem not_commute_distantGraph_four_raagGen_one_two :
    ¬ Commute ((distantGraph 4).raagGen 1) ((distantGraph 4).raagGen 2) := by
  rw [SimpleGraph.RightAngledArtinGroup.commute_raagGen_iff]
  rintro (h | hadj)
  · exact absurd h (by decide)
  · exact not_distantGraph_four_adj_one_two hadj

private def finThreeEquivFinTwoSumUnit : Fin 3 ≃ Fin 2 ⊕ Unit where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr ()
    | 2 => Sum.inl 1
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 2
    | Sum.inr () => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by
    rcases y with j | u
    · fin_cases j <;> rfl
    · cases u
      rfl

/-- Graph isomorphism identifying `distantGraph 4` (single edge `{0, 2}` plus isolated vertex `1`)
with the disjoint sum `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph Unit)`. -/
def distantGraphFourSumIso :
    distantGraph 4 ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph Unit) where
  toEquiv := finThreeEquivFinTwoSumUnit
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> simp [finThreeEquivFinTwoSumUnit]

/-- Definitional unfolding of `TauCeti.BraidGroup.distantGraphFourSumIso`. -/
theorem distantGraphFourSumIso_def :
    distantGraphFourSumIso.toEquiv =
      { toFun := fun
          | 0 => Sum.inl 0
          | 1 => Sum.inr ()
          | 2 => Sum.inl 1
        invFun := fun
          | Sum.inl 0 => 0
          | Sum.inl 1 => 2
          | Sum.inr () => 1
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun y ↦ by
          rcases y with j | u
          · fin_cases j <;> rfl
          · cases u
            rfl } :=
  (rfl)

/-- `TauCeti.BraidGroup.distantGraphFourSumIso` sends vertex `0` to `Sum.inl 0`. -/
@[simp, grind =]
theorem distantGraphFourSumIso_zero :
    distantGraphFourSumIso 0 = Sum.inl 0 :=
  (rfl)

/-- `TauCeti.BraidGroup.distantGraphFourSumIso` sends vertex `1` to `Sum.inr ()`. -/
@[simp, grind =]
theorem distantGraphFourSumIso_one :
    distantGraphFourSumIso 1 = Sum.inr () :=
  (rfl)

/-- `TauCeti.BraidGroup.distantGraphFourSumIso` sends vertex `2` to `Sum.inl 1`. -/
@[simp, grind =]
theorem distantGraphFourSumIso_two :
    distantGraphFourSumIso 2 = Sum.inl 1 :=
  (rfl)

/-- Explicit group isomorphism `(distantGraph 4).RightAngledArtinGroup ≃* (ℤ² ∗ ℤ)` decomposing the
four-strand distant RAAG into the free product of `Multiplicative (Fin 2 → ℤ)` (generated by `0`
and `2`) and `Multiplicative ℤ` (generated by `1`). -/
noncomputable def distantRaagFourEquivCoprod :
    (distantGraph 4).RightAngledArtinGroup ≃*
      Monoid.Coprod (Multiplicative (Fin 2 → ℤ)) (Multiplicative ℤ) :=
  (SimpleGraph.RightAngledArtinGroup.mapEquiv distantGraphFourSumIso).trans <|
    (SimpleGraph.RightAngledArtinGroup.sumEquivCoprod
        (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph Unit)).trans <|
      MulEquiv.coprodCongr
        (SimpleGraph.completeRightAngledArtinEquiv.trans
          (AddEquiv.toMultiplicative (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).toAddEquiv))
        (SimpleGraph.completeRightAngledArtinEquiv.trans
          (AddEquiv.toMultiplicative
            { toFun := fun f : Unit →₀ ℤ ↦ f ()
              invFun := fun m : ℤ ↦ Finsupp.single () m
              left_inv := fun f ↦ Finsupp.ext fun u ↦ by cases u; simp
              right_inv := fun m ↦ by simp
              map_add' := fun _ _ ↦ Finsupp.add_apply _ _ () }))

/-- Definitional unfolding of `TauCeti.BraidGroup.distantRaagFourEquivCoprod`. -/
theorem distantRaagFourEquivCoprod_def :
    distantRaagFourEquivCoprod =
      (SimpleGraph.RightAngledArtinGroup.mapEquiv distantGraphFourSumIso).trans
        ((SimpleGraph.RightAngledArtinGroup.sumEquivCoprod
            (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph Unit)).trans
          (MulEquiv.coprodCongr
            (SimpleGraph.completeRightAngledArtinEquiv.trans
              (AddEquiv.toMultiplicative (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).toAddEquiv))
            (SimpleGraph.completeRightAngledArtinEquiv.trans
              (AddEquiv.toMultiplicative
                { toFun := fun f : Unit →₀ ℤ ↦ f ()
                  invFun := fun m : ℤ ↦ Finsupp.single () m
                  left_inv := fun f ↦ Finsupp.ext fun u ↦ by cases u; simp
                  right_inv := fun m ↦ by simp
                  map_add' := fun _ _ ↦ Finsupp.add_apply _ _ () })))) :=
  (rfl)

/-- Image of generator `0` under `TauCeti.BraidGroup.distantRaagFourEquivCoprod`. -/
@[simp, grind =]
theorem distantRaagFourEquivCoprod_raagGen_zero :
    distantRaagFourEquivCoprod ((distantGraph 4).raagGen 0) =
      Monoid.Coprod.inl (Multiplicative.ofAdd (Pi.single 0 1)) := by
  rw [distantRaagFourEquivCoprod_def, MulEquiv.trans_apply, MulEquiv.trans_apply,
    SimpleGraph.RightAngledArtinGroup.mapEquiv_raagGen, distantGraphFourSumIso_zero,
    SimpleGraph.RightAngledArtinGroup.sumEquivCoprod_raagGen_inl, MulEquiv.coprodCongr_apply,
    Monoid.Coprod.map_apply_inl]
  apply congrArg Monoid.Coprod.inl
  simp

/-- Image of generator `1` under `TauCeti.BraidGroup.distantRaagFourEquivCoprod`. -/
@[simp, grind =]
theorem distantRaagFourEquivCoprod_raagGen_one :
    distantRaagFourEquivCoprod ((distantGraph 4).raagGen 1) =
      Monoid.Coprod.inr (Multiplicative.ofAdd 1) := by
  rw [distantRaagFourEquivCoprod_def, MulEquiv.trans_apply, MulEquiv.trans_apply,
    SimpleGraph.RightAngledArtinGroup.mapEquiv_raagGen, distantGraphFourSumIso_one,
    SimpleGraph.RightAngledArtinGroup.sumEquivCoprod_raagGen_inr, MulEquiv.coprodCongr_apply,
    Monoid.Coprod.map_apply_inr]
  apply congrArg Monoid.Coprod.inr
  simp

/-- Image of generator `2` under `TauCeti.BraidGroup.distantRaagFourEquivCoprod`. -/
@[simp, grind =]
theorem distantRaagFourEquivCoprod_raagGen_two :
    distantRaagFourEquivCoprod ((distantGraph 4).raagGen 2) =
      Monoid.Coprod.inl (Multiplicative.ofAdd (Pi.single 1 1)) := by
  rw [distantRaagFourEquivCoprod_def, MulEquiv.trans_apply, MulEquiv.trans_apply,
    SimpleGraph.RightAngledArtinGroup.mapEquiv_raagGen, distantGraphFourSumIso_two,
    SimpleGraph.RightAngledArtinGroup.sumEquivCoprod_raagGen_inl, MulEquiv.coprodCongr_apply,
    Monoid.Coprod.map_apply_inl]
  apply congrArg Monoid.Coprod.inl
  simp

end FourStrands

end BraidGroup

end TauCeti
