/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import PaperLib.InformationTheory.Coding.SymplecticAdditive

/-!
# Quaternary Graph Codes, Symplectic Self-Duality, and Type II Parity

This module constructs additive graph codes $C(G, \omega) \le F^V$ associated to finite simple
graphs $G = (V, E)$ over a commutative ring $F$ of characteristic two (and specifically a finite
field $F$ of cardinality four), establishes symplectic self-duality, proves the Danielsen–Parker
vertex-degree parity criterion for Type II graph codes, establishes permutation and additive
equivalence under graph isomorphisms and inverse adjacency matrices over $\mathbb{Z}/2\mathbb{Z}$,
and evaluates exact parameters on empty and complete graphs.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `SimpleGraph.graphCodeGeneratorMatrix`: the symmetric generator matrix
  $\Gamma(G, \omega) = A_G + \omega I \in M_{V \times V}(F)$.
* `SimpleGraph.graphCodeEncode`: the additive encoding homomorphism
  $(V \to \mathbb{Z}/2\mathbb{Z}) \to^+ (V \to F)$ given by $x \mapsto \iota(x)\Gamma(G, \omega)$.
* `SimpleGraph.graphCode`: the additive graph code $C(G, \omega) \le F^V$ defined as the range of
  `SimpleGraph.graphCodeEncode`.

## Main results

* `SimpleGraph.graphCodeGeneratorMatrix_def`, `SimpleGraph.graphCodeGeneratorMatrix_apply_self`,
  `SimpleGraph.graphCodeGeneratorMatrix_apply_of_ne`,
  `SimpleGraph.graphCodeGeneratorMatrix_transpose`: entry formulas and symmetry of
  `graphCodeGeneratorMatrix`.
* `SimpleGraph.graphCodeEncode_def`, `SimpleGraph.graphCodeEncode_apply`,
  `SimpleGraph.graphCodeEncode_apply_coord`, `SimpleGraph.graphCode_def`,
  `SimpleGraph.mem_graphCode_iff`, `SimpleGraph.graphCodeEncode_single_mem`,
  `SimpleGraph.graphCode_eq_closure_single`: coordinatewise encoding formula and additive subgroup
  generation by standard basis vertex rows.
* `SimpleGraph.graphCodeEncode_injective`, `SimpleGraph.natCard_graphCode`,
  `SimpleGraph.hammingNorm_graphCodeEncode`,
  `SimpleGraph.hammingNorm_le_hammingNorm_graphCodeEncode`,
  `SimpleGraph.hammingNorm_graphCodeEncode_single`,
  `SimpleGraph.hammingMinDist_graphCode_le_one_add_degree`: injectivity, cardinality
  $2^{\lvert V\rvert}$, combinatorial support-union weight formula, row weights `1 + G.degree v`,
  and vertex-degree upper bound on minimum Hamming distance.
* `SimpleGraph.isSymplecticSelfOrthogonal_graphCode`, `SimpleGraph.isSymplecticSelfDual_graphCode`,
  `SimpleGraph.isTypeII_graphCode_iff_forall_odd_degree`,
  `SimpleGraph.isTypeII_graphCode_of_isRegularOfDegree`: symplectic self-duality and the
  Danielsen–Parker odd-degree characterization of Type II graph codes.
* `SimpleGraph.Iso.isPermutationEquivalent_graphCode`,
  `SimpleGraph.Iso.isAdditiveEquivalent_graphCode`,
  `SimpleGraph.isAdditiveEquivalent_graphCode_of_adjMatrix_mul_eq_one`: permutation equivalence from
  graph isomorphisms and additive equivalence from mutually inverse binary adjacency matrices.
* `SimpleGraph.isTypeI_graphCode_bot`, `SimpleGraph.hammingNorm_graphCodeEncode_top`,
  `SimpleGraph.hammingMinDist_graphCode_top`, `SimpleGraph.isTypeII_graphCode_top_iff`: exact
  benchmarks on empty and complete graphs.

## References

* D. Schlingemann and R. F. Werner, *Quantum error-correcting codes associated with graphs*,
  Physical Review A **65** (2001), no. 1, 012308, `doi:10.1103/physreva.65.012308`.
* L. E. Danielsen and M. G. Parker, *On the classification of all self-dual additive codes over
  GF(4) of length up to 12*, Journal of Combinatorial Theory, Series A **113** (2006), no. 7,
  1351–1367, `doi:10.1016/j.jcta.2005.12.004`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN `978-0-521-78280-7`, `Zbl 1099.94030`.

## Tags

graph code, additive code, quaternary code, symplectic self-dual, Type II code, simple graph,
adjacency matrix
-/

public section

namespace SimpleGraph

private lemma zmodTwo_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 :=
  Fin.cases (Or.inl rfl) (fun j ↦ Or.inr (Fin.eq_zero j ▸ rfl)) z

private lemma zmodCast_sq {F : Type*} [CommRing F] [CharP F 2] (a : ZMod 2) :
    ZMod.castHom (dvd_refl 2) F a ^ 2 = ZMod.castHom (dvd_refl 2) F a := by
  have ha : a ^ 2 = a := by
    rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;> rfl
  rw [← map_pow, ha]

private lemma zmodCast_eq_natCast {F : Type*} [CommRing F] [CharP F 2] (a : ZMod 2) :
    ZMod.castHom (dvd_refl 2) F a = (a.val : F) := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;> simp

private lemma adjMatrix_apply_eq_adjMatrix_apply_symm {R V : Type*} [Zero R] [One R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.adjMatrix R u v = G.adjMatrix R v u := by
  rw [adjMatrix_apply, adjMatrix_apply]
  by_cases huv : G.Adj u v
  · have hvu : G.Adj v u := (G.adj_comm _ _).mp huv
    simp [huv, hvu]
  · have hvu : ¬ G.Adj v u := fun h ↦ huv ((G.adj_comm _ _).mp h)
    simp [huv, hvu]

/-! ### Graph-code generator matrix -/

section GeneratorMatrix

/-- The graph-code generator matrix $\Gamma(G, \omega) = A_G + \omega I \in M_{V \times V}(F)$ of a
simple graph `G` with diagonal parameter `ω`. -/
@[expose] def graphCodeGeneratorMatrix (F : Type*) [CommRing F] {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) : Matrix V V F :=
  G.adjMatrix F + Matrix.diagonal fun _ ↦ ω

/-- Definitional formula for `SimpleGraph.graphCodeGeneratorMatrix`. -/
theorem graphCodeGeneratorMatrix_def (F : Type*) [CommRing F] {V : Type*}
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) :
    G.graphCodeGeneratorMatrix F ω = G.adjMatrix F + Matrix.diagonal fun _ ↦ ω := rfl

/-- The diagonal entry `(v, v)` of `G.graphCodeGeneratorMatrix F ω` equals `ω`. -/
@[simp] theorem graphCodeGeneratorMatrix_apply_self {F V : Type*} [CommRing F]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) (v : V) :
    G.graphCodeGeneratorMatrix F ω v v = ω := by
  simp [graphCodeGeneratorMatrix_def]

/-- For distinct vertices `u ≠ v`, entry `(u, v)` of `G.graphCodeGeneratorMatrix F ω` is `1` if
`G.Adj u v` and `0` otherwise. -/
@[simp] theorem graphCodeGeneratorMatrix_apply_of_ne {F V : Type*} [CommRing F]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) {u v : V} (huv : u ≠ v) :
    G.graphCodeGeneratorMatrix F ω u v = if G.Adj u v then 1 else 0 := by
  simp [graphCodeGeneratorMatrix_def, huv]

/-- The generator matrix $\Gamma(G, \omega) = A_G + \omega I$ is symmetric. -/
theorem graphCodeGeneratorMatrix_transpose {F V : Type*} [CommRing F] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) :
    Matrix.transpose (G.graphCodeGeneratorMatrix F ω) = G.graphCodeGeneratorMatrix F ω := by
  rw [graphCodeGeneratorMatrix_def, Matrix.transpose_add, G.isSymm_adjMatrix,
    Matrix.diagonal_transpose]

end GeneratorMatrix

/-! ### Graph-code encoding homomorphism and additive code -/

section Encoding

variable {F V : Type*} [CommRing F] [CharP F 2] [Fintype V] [DecidableEq V]

/-- The additive encoding homomorphism $(V \to \mathbb{Z}/2\mathbb{Z}) \to^+ (V \to F)$ sending a
binary vector `x` to $\iota(x) \Gamma(G, \omega)$, where $\iota \colon \mathbb{Z}/2\mathbb{Z} \to+*
F$ is the canonical prime-ring embedding. -/
@[expose] def graphCodeEncode (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) :
    (V → ZMod 2) →+ (V → F) where
  toFun x :=
    (G.graphCodeGeneratorMatrix F ω).vecMul fun v ↦ ZMod.castHom (dvd_refl 2) F (x v)
  map_zero' := by
    ext v
    have hzero : (fun u : V ↦ ZMod.castHom (dvd_refl 2) F ((0 : V → ZMod 2) u)) = 0 := by
      ext u; simp
    change Matrix.vecMul (fun u ↦ ZMod.castHom (dvd_refl 2) F ((0 : V → ZMod 2) u))
        (G.graphCodeGeneratorMatrix F ω) v = 0
    rw [hzero, Matrix.zero_vecMul, Pi.zero_apply]
  map_add' x y := by
    ext v
    have hfun : (fun u ↦ ZMod.castHom (dvd_refl 2) F ((x + y) u)) =
        (fun u ↦ ZMod.castHom (dvd_refl 2) F (x u)) +
          (fun u ↦ ZMod.castHom (dvd_refl 2) F (y u)) := by
      ext u; simp [map_add]
    change Matrix.vecMul (fun u ↦ ZMod.castHom (dvd_refl 2) F ((x + y) u))
        (G.graphCodeGeneratorMatrix F ω) v =
      Matrix.vecMul (fun u ↦ ZMod.castHom (dvd_refl 2) F (x u))
          (G.graphCodeGeneratorMatrix F ω) v +
        Matrix.vecMul (fun u ↦ ZMod.castHom (dvd_refl 2) F (y u))
          (G.graphCodeGeneratorMatrix F ω) v
    rw [hfun, Matrix.add_vecMul, Pi.add_apply]

/-- Definitional formula for `SimpleGraph.graphCodeEncode`. -/
theorem graphCodeEncode_def (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) (x : V → ZMod 2) :
    G.graphCodeEncode ω x =
      (G.graphCodeGeneratorMatrix F ω).vecMul fun v ↦ ZMod.castHom (dvd_refl 2) F (x v) :=
  rfl

/-- Evaluation of `G.graphCodeEncode ω x` at vertex `v`. -/
@[simp] theorem graphCodeEncode_apply (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F)
    (x : V → ZMod 2) (v : V) :
    G.graphCodeEncode ω x v =
      (G.graphCodeGeneratorMatrix F ω).vecMul
        (fun u ↦ ZMod.castHom (dvd_refl 2) F (x u)) v :=
  rfl

/-- Coordinatewise decomposition of graph-code encoding:
$(G.\mathrm{graphCodeEncode}\;\omega\;x)_v = \iota(x_v)\omega + \iota((A_G x)_v)$. -/
theorem graphCodeEncode_apply_coord (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F)
    (x : V → ZMod 2) (v : V) :
    G.graphCodeEncode ω x v =
      ZMod.castHom (dvd_refl 2) F (x v) * ω +
        ZMod.castHom (dvd_refl 2) F ((G.adjMatrix (ZMod 2)).mulVec x v) := by
  rw [graphCodeEncode_apply, Matrix.vecMul, dotProduct, Matrix.mulVec, dotProduct, map_sum]
  -- Step 1: Isolate the diagonal term `u = v` contributing `ι(x v) * ω`.
  have hdiag : (∑ u : V, ZMod.castHom (dvd_refl 2) F (x u) *
      (if u = v then ω else 0)) = ZMod.castHom (dvd_refl 2) F (x v) * ω := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [huv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  -- Step 2: Convert the off-diagonal adjacency sum into `ι ((A_G *ᵥ x) v)` by symmetry of `A_G`.
  have hadj : (∑ u : V, ZMod.castHom (dvd_refl 2) F (x u) *
      (if G.Adj u v then (1 : F) else 0)) =
      ∑ u : V, ZMod.castHom (dvd_refl 2) F (G.adjMatrix (ZMod 2) v u * x u) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsym : (if G.Adj u v then (1 : F) else 0) = G.adjMatrix F v u := by
      simpa [adjMatrix_apply] using adjMatrix_apply_eq_adjMatrix_apply_symm (R := F) G u v
    rw [hsym, adjMatrix_apply, adjMatrix_apply]
    by_cases hvu : G.Adj v u <;> simp [hvu]
  -- Step 3: Split `G.graphCodeGeneratorMatrix F ω u v` into its diagonal and adjacency parts.
  calc
    (∑ u : V, ZMod.castHom (dvd_refl 2) F (x u) * G.graphCodeGeneratorMatrix F ω u v)
        = ∑ u : V, (ZMod.castHom (dvd_refl 2) F (x u) * (if u = v then ω else 0) +
            ZMod.castHom (dvd_refl 2) F (x u) * (if G.Adj u v then (1 : F) else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv]
    _ = (∑ u : V, ZMod.castHom (dvd_refl 2) F (x u) * (if u = v then ω else 0)) +
          (∑ u : V, ZMod.castHom (dvd_refl 2) F (x u) * (if G.Adj u v then (1 : F) else 0)) :=
          Finset.sum_add_distrib
    _ = ZMod.castHom (dvd_refl 2) F (x v) * ω +
          ∑ u : V, ZMod.castHom (dvd_refl 2) F (G.adjMatrix (ZMod 2) v u * x u) := by
          rw [hdiag, hadj]

/-- The additive graph code $C(G, \omega) \le F^V$ generated by the rows of
$\Gamma(G, \omega) = A_G + \omega I$. -/
@[expose] def graphCode (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) :
    TauCeti.AdditiveCode F V :=
  (G.graphCodeEncode ω).range

/-- Definitional formula for `SimpleGraph.graphCode`. -/
theorem graphCode_def (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) :
    G.graphCode ω = (G.graphCodeEncode ω).range := rfl

/-- Membership characterization of `G.graphCode ω` as the range of `G.graphCodeEncode ω`. -/
@[simp] theorem mem_graphCode_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ω : F} {c : V → F} :
    c ∈ G.graphCode ω ↔ ∃ x : V → ZMod 2, G.graphCodeEncode ω x = c :=
  Iff.rfl

/-- Each standard basis row `G.graphCodeEncode ω (Pi.single v 1)` belongs to `G.graphCode ω`. -/
theorem graphCodeEncode_single_mem (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) (v : V) :
    G.graphCodeEncode ω (Pi.single v 1) ∈ G.graphCode ω :=
  ⟨Pi.single v 1, rfl⟩

/-- `G.graphCode ω` is generated as an additive subgroup by the vertex generator rows
`G.graphCodeEncode ω (Pi.single v 1)`. -/
theorem graphCode_eq_closure_single (G : SimpleGraph V) [DecidableRel G.Adj] (ω : F) :
    G.graphCode ω =
      AddSubgroup.closure (Set.range fun v ↦ G.graphCodeEncode ω (Pi.single v 1)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx : x = ∑ v : V, if x v = 0 then (0 : V → ZMod 2) else Pi.single v 1 := by
      ext u
      rw [Finset.sum_apply, Finset.sum_eq_single u]
      · by_cases hxu : x u = 0
        · simp [hxu]
        · have h1 : x u = 1 :=
            (zmodTwo_eq_zero_or_one (x u)).elim (fun h0 ↦ absurd h0 hxu) id
          simp [h1]
      · intro v _ hvu
        by_cases hxv : x v = 0 <;> simp [hvu, hxv]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [hx, map_sum]
    refine AddSubgroup.sum_mem _ fun v _ ↦ ?_
    by_cases hxv : x v = 0
    · simp [hxv]
    · simp only [hxv, ↓reduceIte]
      exact AddSubgroup.subset_closure ⟨v, rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨v, rfl⟩
    exact G.graphCodeEncode_single_mem ω v

end Encoding

/-! ### Injectivity, cardinality, and Hamming weight over a field of order four -/

section WeightAndDistance

private lemma zmodCast_mul_omega_add_eq_zero_iff {F : Type*} [Field F] [CharP F 2]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (a b : ZMod 2) :
    ZMod.castHom (dvd_refl 2) F a * ω + ZMod.castHom (dvd_refl 2) F b = 0 ↔ a = 0 ∧ b = 0 := by
  have hω01 := (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mp hω
  have hω1 : ω + 1 ≠ 0 := fun h ↦ hω01.2 (CharTwo.add_eq_zero.mp h)
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp [hω01.1]
  · simp [hω1]

private lemma zmodCast_mul_omega_add_ne_zero_iff {F : Type*} [Field F] [CharP F 2]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (a b : ZMod 2) :
    ZMod.castHom (dvd_refl 2) F a * ω + ZMod.castHom (dvd_refl 2) F b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [ne_eq, zmodCast_mul_omega_add_eq_zero_iff hF hω, not_and_or]

/-- Over a field of order four with $\omega^2 + \omega + 1 = 0$, the graph-code encoder is
injective. -/
theorem graphCodeEncode_injective {F V : Type*} [Field F] [CharP F 2] [Fintype V] [DecidableEq V]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (G.graphCodeEncode ω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext v
  have hv : G.graphCodeEncode ω x v = 0 := congrFun hx v
  rw [graphCodeEncode_apply_coord, zmodCast_mul_omega_add_eq_zero_iff hF hω] at hv
  exact hv.1

/-- Over a field of order four with $\omega^2 + \omega + 1 = 0$, the graph code of `G` on `V` has
cardinality $2^{\lvert V\rvert}$. -/
theorem natCard_graphCode {F V : Type*} [Field F] [CharP F 2] [Fintype V] [DecidableEq V]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (G.graphCode ω) = 2 ^ Fintype.card V := by
  have hinj := G.graphCodeEncode_injective hF hω
  have hbij : Function.Bijective (G.graphCodeEncode ω).rangeRestrict :=
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), (G.graphCodeEncode ω).rangeRestrict_surjective⟩
  rw [graphCode_def, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fun]
  simp

/-- **Combinatorial Hamming weight formula**: the Hamming weight of the codeword encoded from
`x : V → ZMod 2` equals the number of vertices `v` where either $x_v \neq 0$ or $(A_G x)_v \neq 0$.
-/
theorem hammingNorm_graphCodeEncode {F V : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype V] [DecidableEq V] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ZMod 2) :
    hammingNorm (G.graphCodeEncode ω x) =
      (Finset.univ.filter fun v ↦ x v ≠ 0 ∨ (G.adjMatrix (ZMod 2)).mulVec x v ≠ 0).card := by
  change (Finset.univ.filter fun v ↦ G.graphCodeEncode ω x v ≠ 0).card = _
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [graphCodeEncode_apply_coord, zmodCast_mul_omega_add_ne_zero_iff hF hω]

/-- Every codeword encoded from `x : V → ZMod 2` has Hamming weight at least `hammingNorm x`. -/
theorem hammingNorm_le_hammingNorm_graphCodeEncode {F V : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Fintype V] [DecidableEq V] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ZMod 2) :
    hammingNorm x ≤ hammingNorm (G.graphCodeEncode ω x) := by
  rw [hammingNorm_graphCodeEncode hF hω]
  change (Finset.univ.filter fun v ↦ x v ≠ 0).card ≤ _
  exact Finset.card_le_card fun v hv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact Or.inl hv

/-- The generator row associated with vertex `v` has Hamming weight `1 + G.degree v`. -/
theorem hammingNorm_graphCodeEncode_single {F V : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype V] [DecidableEq V] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    hammingNorm (G.graphCodeEncode ω (Pi.single v 1)) = 1 + G.degree v := by
  rw [hammingNorm_graphCodeEncode hF hω]
  have hmul (u : V) :
      (G.adjMatrix (ZMod 2)).mulVec (Pi.single v 1) u ≠ 0 ↔ u ∈ G.neighborFinset v := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v]
    · rw [Pi.single_eq_same, mul_one, adjMatrix_apply, mem_neighborFinset]
      by_cases huv : G.Adj u v
      · have hvu : G.Adj v u := (G.adj_comm _ _).mp huv
        simp [huv, hvu]
      · have hvu : ¬ G.Adj v u := fun h ↦ huv ((G.adj_comm _ _).mp h)
        simp [huv, hvu]
    · intro w _ hwv; simp [hwv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hset : (Finset.univ.filter fun u ↦
      (Pi.single v (1 : ZMod 2) : V → ZMod 2) u ≠ 0 ∨
        (G.adjMatrix (ZMod 2)).mulVec (Pi.single v 1) u ≠ 0) =
      insert v (G.neighborFinset v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmul, Finset.mem_insert]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  rw [hset, Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, Nat.add_comm]

/-- **Upper bound on minimum distance by vertex degree**: for every vertex `v`, the minimum
Hamming distance of `G.graphCode ω` is at most `1 + G.degree v`. -/
theorem hammingMinDist_graphCode_le_one_add_degree {F V : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Fintype V] [DecidableEq V] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Set.hammingMinDist (G.graphCode ω : Set (V → F)) ≤ 1 + G.degree v := by
  let c : V → F := G.graphCodeEncode ω (Pi.single v 1)
  have hc : c ∈ (G.graphCode ω : Set (V → F)) := G.graphCodeEncode_single_mem ω v
  have h0 : (0 : V → F) ∈ (G.graphCode ω : Set (V → F)) := (G.graphCode ω).zero_mem
  have hc0 : c ≠ 0 := by
    intro h
    have hsingle : (Pi.single v (1 : ZMod 2) : V → ZMod 2) = 0 :=
      G.graphCodeEncode_injective hF hω (h.trans (map_zero (G.graphCodeEncode ω)).symm)
    have h1 : (1 : ZMod 2) = 0 := by
      have hv := congrFun hsingle v
      rwa [Pi.single_eq_same, Pi.zero_apply] at hv
    exact one_ne_zero h1
  calc
    Set.hammingMinDist (G.graphCode ω : Set (V → F)) ≤ hammingDist c 0 :=
      Set.hammingMinDist_le hc h0 hc0
    _ = hammingNorm c := hammingDist_zero_right c
    _ = 1 + G.degree v := G.hammingNorm_graphCodeEncode_single hF hω v

end WeightAndDistance

/-! ### Symplectic self-duality and the Danielsen–Parker Type II theorem -/

section SymplecticAndTypeII

private lemma coord_symplectic_pairing_graphCodeEncode {F V : Type*} [Field F] [CharP F 2]
    [Fintype V] [DecidableEq V] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ZMod 2) (v : V) :
    G.graphCodeEncode ω x v * G.graphCodeEncode ω y v ^ 2 +
        G.graphCodeEncode ω x v ^ 2 * G.graphCodeEncode ω y v =
      ZMod.castHom (dvd_refl 2) F
        (x v * (G.adjMatrix (ZMod 2)).mulVec y v +
          (G.adjMatrix (ZMod 2)).mulVec x v * y v) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  let ι : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  rw [graphCodeEncode_apply_coord, graphCodeEncode_apply_coord]
  set a : ZMod 2 := x v
  set b : ZMod 2 := (G.adjMatrix (ZMod 2)).mulVec x v
  set c : ZMod 2 := y v
  set d : ZMod 2 := (G.adjMatrix (ZMod 2)).mulVec y v
  have hsq (u w : ZMod 2) : (ι u * ω + ι w) ^ 2 = ι u * ω ^ 2 + ι w := by
    rw [add_sq, h2, zero_mul, zero_mul, add_zero, mul_pow, zmodCast_sq, zmodCast_sq]
  change (ι a * ω + ι b) * (ι c * ω + ι d) ^ 2 + (ι a * ω + ι b) ^ 2 * (ι c * ω + ι d) =
    ι (a * d + b * c)
  rw [hsq a b, hsq c d, map_add, map_mul, map_mul]
  have h1 : ι a * ι c * ω ^ 3 + ι a * ι c * ω ^ 3 = 0 := CharTwo.add_self_eq_zero _
  have h2' : ι b * ι d + ι b * ι d = 0 := CharTwo.add_self_eq_zero _
  have hω_sum : ω ^ 2 + ω = 1 := by linear_combination hω - h2
  calc
    (ι a * ω + ι b) * (ι c * ω ^ 2 + ι d) + (ι a * ω ^ 2 + ι b) * (ι c * ω + ι d)
        = (ι a * ι c * ω ^ 3 + ι a * ι c * ω ^ 3) + (ι b * ι d + ι b * ι d) +
            (ι a * ι d + ι b * ι c) * (ω ^ 2 + ω) := by ring
    _ = ι a * ι d + ι b * ι c := by rw [h1, h2', hω_sum, zero_add, zero_add, mul_one]

private lemma traceInnerProd_graphCodeEncode {F V : Type*} [Field F] [CharP F 2] [Fintype V]
    [DecidableEq V] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ZMod 2) :
    TauCeti.AdditiveCode.traceInnerProd (G.graphCodeEncode ω x) (G.graphCodeEncode ω y) = 0 := by
  let ι : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  -- Step 1: Collapse the coordinatewise pairing to `ι (x^T (A_G y) + (A_G x)^T y)`.
  rw [TauCeti.AdditiveCode.traceInnerProd_def]
  simp_rw [coord_symplectic_pairing_graphCodeEncode hω G x y]
  rw [← map_sum, ← map_zero ι]
  congr 1
  -- Step 2: Cancel the two sums using symmetry of `A_G` and characteristic two.
  simp only [Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun v u ↦ G.adjMatrix (ZMod 2) v u * x u * y v)]
  have hsymm : (∑ u : V, ∑ v : V, G.adjMatrix (ZMod 2) v u * x u * y v) =
      ∑ u : V, ∑ v : V, x u * (G.adjMatrix (ZMod 2) u v * y v) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [adjMatrix_apply_eq_adjMatrix_apply_symm (R := ZMod 2) G v u]
    ring
  rw [hsymm]
  exact CharTwo.add_self_eq_zero _

/-- Every graph code over a field of order four is symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_graphCode {F V : Type*} [Field F] [CharP F 2] [Fintype V]
    [DecidableEq V] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    TauCeti.AdditiveCode.IsSymplecticSelfOrthogonal (G.graphCode ω) := by
  rw [TauCeti.AdditiveCode.isSymplecticSelfOrthogonal_iff_forall]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact G.traceInnerProd_graphCodeEncode hω x y

/-- **Symplectic self-duality of graph codes**: over a field of order four with
$\omega^2 + \omega + 1 = 0$, every graph code $C(G, \omega)$ is symplectic self-dual. -/
theorem isSymplecticSelfDual_graphCode {F V : Type*} [Field F] [CharP F 2] [Fintype V]
    [DecidableEq V] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    TauCeti.AdditiveCode.IsSymplecticSelfDual (G.graphCode ω) :=
  TauCeti.AdditiveCode.isSymplecticSelfDual_of_isSymplecticSelfOrthogonal_of_natCard_eq
    hF (G.isSymplecticSelfOrthogonal_graphCode hω) (G.natCard_graphCode hF hω)

/-- **Danielsen–Parker vertex-degree parity theorem**: over a field of order four with
$\omega^2 + \omega + 1 = 0$, the graph code $C(G, \omega)$ is Type II if and only if every vertex
of `G` has odd degree. -/
theorem isTypeII_graphCode_iff_forall_odd_degree {F V : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Fintype V] [DecidableEq V] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (G : SimpleGraph V) [DecidableRel G.Adj] :
    TauCeti.AdditiveCode.IsTypeII (G.graphCode ω) ↔ ∀ v, Odd (G.degree v) := by
  rw [TauCeti.AdditiveCode.isTypeII_iff]
  refine ⟨fun ⟨_, heven⟩ v ↦ ?_, fun hodd ↦ ⟨G.isSymplecticSelfDual_graphCode hF hω, ?_⟩⟩
  · have hrow := heven _ (G.graphCodeEncode_single_mem ω v)
    rw [G.hammingNorm_graphCodeEncode_single hF hω v, Nat.add_comm 1, Nat.even_add_one] at hrow
    exact Nat.not_even_iff_odd.mp hrow
  · rw [G.graphCode_eq_closure_single]
    refine TauCeti.AdditiveCode.forall_even_hammingNorm_closure_of_traceInnerProd_eq_zero hF
      ?_ ?_
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      exact G.traceInnerProd_graphCodeEncode hω (Pi.single u 1) (Pi.single v 1)
    · rintro _ ⟨v, rfl⟩
      rw [G.hammingNorm_graphCodeEncode_single hF hω v, Nat.add_comm 1, Nat.even_add_one]
      exact Nat.not_even_iff_odd.mpr (hodd v)

/-- For a nonempty `d`-regular graph `G`, `G.graphCode ω` is Type II if and only if `d` is odd. -/
theorem isTypeII_graphCode_of_isRegularOfDegree {F V : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Fintype V] [DecidableEq V] [Nonempty V] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    TauCeti.AdditiveCode.IsTypeII (G.graphCode ω) ↔ Odd d := by
  rw [G.isTypeII_graphCode_iff_forall_odd_degree hF hω]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨fun h ↦ hreg.degree_eq v₀ ▸ h v₀, fun hd v ↦ (hreg.degree_eq v).symm ▸ hd⟩

end SymplecticAndTypeII

/-! ### Graph isomorphisms and matrix-inverse additive equivalences -/

section Equivalences

private lemma graphCodeEncode_comp_iso_symm {F V₁ V₂ : Type*} [CommRing F] [CharP F 2]
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : G₁ ≃g G₂) (ω : F) (x : V₁ → ZMod 2) :
    G₁.graphCodeEncode ω x ∘ f.symm = G₂.graphCodeEncode ω (x ∘ f.symm) := by
  ext w
  simp only [Function.comp_apply, graphCodeEncode_apply_coord]
  congr 2
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    ← f.toEquiv.sum_comp fun u ↦ G₂.adjMatrix (ZMod 2) w u * (x ∘ f.symm) u]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hadj : G₁.Adj (f.symm w) v ↔ G₂.Adj w (f v) := by
    have h1 : G₁.Adj (f.symm w) (f.symm (f v)) ↔ G₂.Adj w (f v) := f.symm.map_rel_iff
    simpa [RelIso.symm_apply_apply] using h1
  rw [adjMatrix_apply, adjMatrix_apply]
  by_cases h1 : G₁.Adj (f.symm w) v
  · simp [h1, hadj.mp h1]
  · have h2 : ¬ G₂.Adj w (f v) := fun h ↦ h1 (hadj.mpr h)
    simp [h1, h2]

/-- Isomorphic simple graphs produce permutation-equivalent graph codes. -/
theorem Iso.isPermutationEquivalent_graphCode {F V₁ V₂ : Type*} [CommRing F] [CharP F 2]
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : G₁ ≃g G₂) (ω : F) :
    TauCeti.AdditiveCode.IsPermutationEquivalent (G₁.graphCode ω) (G₂.graphCode ω) := by
  rw [TauCeti.AdditiveCode.isPermutationEquivalent_iff]
  refine ⟨f.symm.toEquiv, ?_⟩
  ext y
  rw [TauCeti.AdditiveCode.mem_reindex, mem_graphCode_iff, mem_graphCode_iff]
  refine ⟨?_, ?_⟩
  · -- Step 1: Forward transport reindexes a codeword `G₁.graphCodeEncode ω x` by `f.symm`.
    rintro ⟨x, hx⟩
    refine ⟨x ∘ f.symm, ?_⟩
    rw [← graphCodeEncode_comp_iso_symm f ω x, hx]
    ext w
    change y (f (f.symm w)) = y w
    rw [f.apply_symm_apply]
  · -- Step 2: Inverse transport pulls `z` back to `z ∘ f`.
    rintro ⟨z, rfl⟩
    refine ⟨z ∘ f, ?_⟩
    have hz : (z ∘ f) ∘ f.symm = z := by
      ext w; simp [Function.comp_apply]
    have hcomp := graphCodeEncode_comp_iso_symm f ω (z ∘ f)
    rw [hz] at hcomp
    ext w
    have hw := congrFun hcomp (f w)
    simp only [Function.comp_apply, RelIso.symm_apply_apply] at hw
    change G₁.graphCodeEncode ω (z ∘ f) w = G₂.graphCodeEncode ω z (f.symm.symm w)
    simpa [RelIso.symm_symm] using hw

/-- Isomorphic simple graphs produce additively equivalent graph codes. -/
theorem Iso.isAdditiveEquivalent_graphCode {F V₁ V₂ : Type*} [CommRing F] [CharP F 2]
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : G₁ ≃g G₂) (ω : F) :
    TauCeti.AdditiveCode.IsAdditiveEquivalent (G₁.graphCode ω) (G₂.graphCode ω) :=
  (f.isPermutationEquivalent_graphCode ω).isAdditiveEquivalent

private noncomputable def fourFieldSwapAddEquiv {F : Type*} [Field F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : F ≃+ F :=
  have _ : Finite F := Nat.finite_of_card_ne_zero (by omega)
  (TauCeti.zmodTwoProdAddEquiv hF hω).symm.trans
    ((AddEquiv.prodComm (M := ZMod 2) (N := ZMod 2)).trans (TauCeti.zmodTwoProdAddEquiv hF hω))

private lemma fourFieldSwapAddEquiv_apply {F : Type*} [Field F] [CharP F 2] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (a b : ZMod 2) :
    fourFieldSwapAddEquiv hF hω
        (ZMod.castHom (dvd_refl 2) F a * ω + ZMod.castHom (dvd_refl 2) F b) =
      ZMod.castHom (dvd_refl 2) F b * ω + ZMod.castHom (dvd_refl 2) F a := by
  have _ : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have hpair (u v : ZMod 2) :
      ZMod.castHom (dvd_refl 2) F u * ω + ZMod.castHom (dvd_refl 2) F v =
        TauCeti.zmodTwoProdAddEquiv hF hω (v, u) := by
    rw [TauCeti.zmodTwoProdAddEquiv_apply, zmodCast_eq_natCast, zmodCast_eq_natCast, add_comm]
  rw [hpair a b, hpair b a]
  simp [fourFieldSwapAddEquiv]

/-- **Matrix-inverse additive equivalence**: if two graphs `G₁` and `G₂` on the same vertex set
have mutually inverse adjacency matrices over $\mathbb{Z}/2\mathbb{Z}$
($A_{G_1} A_{G_2} = I$), then their quaternary graph codes are additively equivalent. -/
theorem isAdditiveEquivalent_graphCode_of_adjMatrix_mul_eq_one {F V : Type*} [Field F] [CharP F 2]
    [Fintype V] [DecidableEq V] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hadj : G₁.adjMatrix (ZMod 2) * G₂.adjMatrix (ZMod 2) = 1) :
    TauCeti.AdditiveCode.IsAdditiveEquivalent (G₁.graphCode ω) (G₂.graphCode ω) := by
  rw [TauCeti.AdditiveCode.isAdditiveEquivalent_iff]
  -- Step 1: Deduce `A_{G₂} A_{G₁} = I` by taking transposes of `A_{G₁} A_{G₂} = I`.
  have hadj_rev : G₂.adjMatrix (ZMod 2) * G₁.adjMatrix (ZMod 2) = 1 := by
    calc
      G₂.adjMatrix (ZMod 2) * G₁.adjMatrix (ZMod 2)
          = Matrix.transpose (G₂.adjMatrix (ZMod 2)) *
              Matrix.transpose (G₁.adjMatrix (ZMod 2)) := by
            rw [G₁.transpose_adjMatrix, G₂.transpose_adjMatrix]
      _ = Matrix.transpose (G₁.adjMatrix (ZMod 2) * G₂.adjMatrix (ZMod 2)) :=
            (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [hadj, Matrix.transpose_one]
  -- Step 2: Apply the basis-swapping additive automorphism `σ : F ≃+ F` coordinatewise.
  let σ : F ≃+ F := fourFieldSwapAddEquiv hF hω
  refine ⟨Equiv.refl V, fun _ ↦ σ, ?_⟩
  ext y
  rw [TauCeti.AdditiveCode.mem_mapAdditiveMonomial_iff, mem_graphCode_iff, mem_graphCode_iff]
  have hmap (x : V → ZMod 2) :
      TauCeti.AdditiveCode.additiveMonomialEquiv (Equiv.refl V) (fun _ ↦ σ)
        (G₁.graphCodeEncode ω x) =
      G₂.graphCodeEncode ω ((G₁.adjMatrix (ZMod 2)).mulVec x) := by
    ext v
    rw [TauCeti.AdditiveCode.additiveMonomialEquiv_apply, Equiv.refl_apply,
      graphCodeEncode_apply_coord, graphCodeEncode_apply_coord, Matrix.mulVec_mulVec,
      hadj_rev, Matrix.one_mulVec]
    exact fourFieldSwapAddEquiv_apply hF hω (x v) ((G₁.adjMatrix (ZMod 2)).mulVec x v)
  -- Step 3: Conclude set equality using bijectivity of `x ↦ A_{G₁} *ᵥ x`.
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    refine ⟨(G₁.adjMatrix (ZMod 2)).mulVec x, ?_⟩
    rw [← hmap x, hx, AddEquiv.apply_symm_apply]
  · rintro ⟨z, rfl⟩
    refine ⟨(G₂.adjMatrix (ZMod 2)).mulVec z, ?_⟩
    have hz : (G₁.adjMatrix (ZMod 2)).mulVec ((G₂.adjMatrix (ZMod 2)).mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, hadj, Matrix.one_mulVec]
    apply (TauCeti.AdditiveCode.additiveMonomialEquiv (Equiv.refl V) (fun _ ↦ σ)).injective
    rw [hmap, hz, AddEquiv.apply_symm_apply]

end Equivalences

/-! ### Benchmarks on empty and complete graphs over fields of order four -/

section Benchmarks

private lemma sum_zmodTwo_eq_hammingNorm {V : Type*} [Fintype V] (x : V → ZMod 2) :
    (∑ u : V, x u) = (hammingNorm x : ZMod 2) := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases zmodTwo_eq_zero_or_one (x u) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma adjMatrix_top_mulVec_apply {n : ℕ} (x : Fin n → ZMod 2) (v : Fin n) :
    ((⊤ : SimpleGraph (Fin n)).adjMatrix (ZMod 2)).mulVec x v = (hammingNorm x : ZMod 2) + x v := by
  rw [Matrix.mulVec, dotProduct, ← sum_zmodTwo_eq_hammingNorm]
  have hsplit : (∑ u : Fin n, x u) = x v + ∑ u ∈ Finset.univ.erase v, x u :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)).symm
  have herase :
      (∑ u : Fin n, (⊤ : SimpleGraph (Fin n)).adjMatrix (ZMod 2) v u * x u) =
        ∑ u ∈ Finset.univ.erase v, x u := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v)]
    simp only [adjMatrix_apply, top_adj, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hvu : v ≠ u := (Finset.ne_of_mem_erase hu).symm
    simp [hvu]
  rw [herase, hsplit, add_assoc]
  have hxx : x v + x v = 0 := CharTwo.add_self_eq_zero (x v)
  rw [add_comm (∑ u ∈ Finset.univ.erase v, x u) (x v), ← add_assoc, hxx, zero_add]

/-- On the empty graph $\bot$ on `Fin n` with `1 ≤ n`, the quaternary graph code over a field `F`
of order four is Type I (odd symplectic self-dual). -/
theorem isTypeI_graphCode_bot {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    (hF : Nat.card F = 4) {n : ℕ} (hn : 1 ≤ n) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    TauCeti.AdditiveCode.IsTypeI ((⊥ : SimpleGraph (Fin n)).graphCode ω) := by
  rw [TauCeti.AdditiveCode.isTypeI_iff]
  refine ⟨(⊥ : SimpleGraph (Fin n)).isSymplecticSelfDual_graphCode hF hω, ?_⟩
  rw [(⊥ : SimpleGraph (Fin n)).isTypeII_graphCode_iff_forall_odd_degree hF hω]
  intro hodd
  have h0 : Odd ((⊥ : SimpleGraph (Fin n)).degree ⟨0, by omega⟩) := hodd ⟨0, by omega⟩
  simp at h0

/-- On the complete graph $K_n = \top$ on `Fin n` over a field `F` of order four, encoding
`x : Fin n → ZMod 2` yields Hamming weight `hammingNorm x` when `hammingNorm x` is even, and `n`
when `hammingNorm x` is odd. -/
theorem hammingNorm_graphCodeEncode_top {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    (hF : Nat.card F = 4) {n : ℕ} {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (x : Fin n → ZMod 2) :
    hammingNorm ((⊤ : SimpleGraph (Fin n)).graphCodeEncode ω x) =
      if Even (hammingNorm x) then hammingNorm x else n := by
  rw [(⊤ : SimpleGraph (Fin n)).hammingNorm_graphCodeEncode hF hω x]
  split_ifs with heven
  · -- Step 1: When `hammingNorm x` is even, `(A_{K_n} x)_v = x_v`, matching the support of `x`.
    have hcast : (hammingNorm x : ZMod 2) = 0 := by
      rwa [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff] at heven
    change (Finset.univ.filter fun v : Fin n ↦
        x v ≠ 0 ∨ ((⊤ : SimpleGraph (Fin n)).adjMatrix (ZMod 2)).mulVec x v ≠ 0).card =
      (Finset.univ.filter fun v : Fin n ↦ x v ≠ 0).card
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjMatrix_top_mulVec_apply, hcast,
      zero_add, or_self]
  · -- Step 2: When `hammingNorm x` is odd, `x_v ≠ 0` or `1 + x_v ≠ 0` at every coordinate.
    have hodd : Odd (hammingNorm x) := Nat.not_even_iff_odd.mp heven
    have hcast : (hammingNorm x : ZMod 2) = 1 := by
      rcases hodd with ⟨k, hk⟩
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [hk, Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add, Nat.cast_one]
    have huniv : (Finset.univ.filter fun v : Fin n ↦
        x v ≠ 0 ∨ ((⊤ : SimpleGraph (Fin n)).adjMatrix (ZMod 2)).mulVec x v ≠ 0) =
        Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        adjMatrix_top_mulVec_apply, hcast]
      rcases zmodTwo_eq_zero_or_one (x v) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ n`, the quaternary graph code of the complete graph $K_n = \top$ over a field `F` of
order four has minimum Hamming distance $2$. -/
theorem hammingMinDist_graphCode_top {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    (hF : Nat.card F = 4) {n : ℕ} (hn : 2 ≤ n) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    Set.hammingMinDist (((⊤ : SimpleGraph (Fin n)).graphCode ω : Set (Fin n → F))) = 2 := by
  let C : TauCeti.AdditiveCode F (Fin n) := (⊤ : SimpleGraph (Fin n)).graphCode ω
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hv01 : v₀ ≠ v₁ := by simp [v₀, v₁]
  let x₂ : Fin n → ZMod 2 := Pi.single v₀ 1 + Pi.single v₁ 1
  -- Step 1: Exhibit the weight-2 codeword encoded from `e_{v₀} + e_{v₁}`.
  have hx₂_wt : hammingNorm x₂ = 2 := by
    have hsupp : (Finset.univ.filter fun v : Fin n ↦ x₂ v ≠ 0) = {v₀, v₁} := by
      ext v
      simp only [x₂, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : v = v₀
      · subst h0; simp [hv01]
      · by_cases h1 : v = v₁
        · subst h1; simp [Ne.symm hv01]
        · simp [h0, h1]
    change (Finset.univ.filter fun v : Fin n ↦ x₂ v ≠ 0).card = 2
    rw [hsupp, Finset.card_pair hv01]
  let c₂ : Fin n → F := (⊤ : SimpleGraph (Fin n)).graphCodeEncode ω x₂
  have hc₂_wt : hammingNorm c₂ = 2 := by
    rw [hammingNorm_graphCodeEncode_top hF hω x₂, hx₂_wt]
    simp
  have hc₂_ne : c₂ ≠ 0 := by
    intro h
    rw [h, hammingNorm_zero] at hc₂_wt
    omega
  -- Step 2: Combine the upper bound `≤ 2` with the parity-case lower bound `≥ 2`.
  apply le_antisymm
  · calc
      Set.hammingMinDist (C : Set (Fin n → F)) ≤ hammingDist c₂ 0 :=
        Set.hammingMinDist_le ⟨x₂, rfl⟩ C.zero_mem hc₂_ne
      _ = hammingNorm c₂ := hammingDist_zero_right c₂
      _ = 2 := hc₂_wt
  · rw [Set.hammingMinDist_def]
    refine le_csInf
      ⟨2, c₂, ⟨x₂, rfl⟩, 0, C.zero_mem, hc₂_ne, by rw [hammingDist_zero_right, hc₂_wt]⟩ ?_
    rintro d ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hne, rfl⟩
    have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
    have hneg_add : -(⊤ : SimpleGraph (Fin n)).graphCodeEncode ω x +
        (⊤ : SimpleGraph (Fin n)).graphCodeEncode ω y =
        (⊤ : SimpleGraph (Fin n)).graphCodeEncode ω (-x + y) := by
      rw [← map_neg, ← map_add]
    have hneg_x_eq : -x + y = y - x := neg_add_eq_sub x y
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hwt_pos : 1 ≤ hammingNorm (y - x) := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, hammingNorm_eq_zero]
      exact hyx
    have hdist : hammingDist ((⊤ : SimpleGraph (Fin n)).graphCodeEncode ω x)
        ((⊤ : SimpleGraph (Fin n)).graphCodeEncode ω y) =
        hammingNorm ((⊤ : SimpleGraph (Fin n)).graphCodeEncode ω (y - x)) := by
      rw [hammingDist_eq_hammingNorm, hneg_add, hneg_x_eq]
    rw [hdist, hammingNorm_graphCodeEncode_top hF hω (y - x)]
    split_ifs with heven
    · rcases heven with ⟨k, hk⟩
      omega
    · exact hn

/-- For `1 ≤ n`, the quaternary graph code of the complete graph $K_n = \top$ over a field `F` of
order four is Type II if and only if `n` is even. -/
theorem isTypeII_graphCode_top_iff {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    (hF : Nat.card F = 4) {n : ℕ} (hn : 1 ≤ n) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    TauCeti.AdditiveCode.IsTypeII ((⊤ : SimpleGraph (Fin n)).graphCode ω) ↔ Even n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isTypeII_graphCode_of_isRegularOfDegree hF hω (IsRegularOfDegree.top (V := Fin n)),
    Fintype.card_fin]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨k - 1, by omega⟩⟩
  · subst hk
    have hnot_odd : ¬ Odd (2 * k + 1 - 1) := by
      rw [Nat.add_sub_cancel, Nat.not_odd_iff_even]
      exact even_two_mul k
    have hnot_even : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    exact ⟨fun h ↦ absurd h hnot_odd, fun h ↦ absurd h hnot_even⟩

end Benchmarks

end SimpleGraph
