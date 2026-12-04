module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.ZMod.Basic

/-!
# Discrete Graph Laplacians and Modular Laplacian Dynamical Systems

This module develops discrete graph Laplacian operators on locally finite simple graphs,
translation-invariant finite-stencil Laplacian operators on additive commutative groups, and
non-autonomous modular Laplacian dynamical systems.

## Main declarations

* `PaperLib.Dynamics.graphLaplacian`: discrete graph Laplacian on locally finite simple graphs,
  bridged to `SimpleGraph.lapMatrix` via `PaperLib.Dynamics.graphLaplacian_eq_neg_lapMatrix_mulVec`.
* `PaperLib.Dynamics.stencilLaplacian`, `PaperLib.Dynamics.stencilGraph`,
  `PaperLib.Dynamics.translateCfg`: translation-invariant offset-stencil Laplacian on additive
  commutative groups, the associated symmetric stencil graph, translation equivariance, and support
  propagation.
* `PaperLib.Dynamics.modReduce`, `PaperLib.Dynamics.modLaplacianStep`,
  `PaperLib.Dynamics.modLaplacianEvol`: nonnegative modular reduction, single-step modular Laplacian
  operators, and non-autonomous modular Laplacian evolution for arbitrary modulus sequences
  `mods : ℕ → ℕ`.
* `PaperLib.Dynamics.intCast_modLaplacianEvol_const`,
  `PaperLib.Dynamics.modLaplacianEvol_const_eq_zmod_val_of_pos`,
  `PaperLib.Dynamics.modLaplacianEvol_const_eq_zmod_val`: constant-modulus quotient projection to
  `ZMod m`.
* `PaperLib.Dynamics.modLaplacianStep_eq_zero_iff_of_card_lt`,
  `PaperLib.Dynamics.intCast_zmod2_modLaplacianStep_eq_of_odd_of_card_lt`,
  `PaperLib.Dynamics.modLaplacianStep_two_modLaplacianStep_eq_of_odd_of_card_lt`: large-modulus
  support invariance and odd-modulus `mod 2` rigidity on binary configurations.
* `PaperLib.Dynamics.stencilLaplacian_pow_two_iterate_zmod2`,
  `PaperLib.Dynamics.stencilLaplacian_pow_two_iterate_zmod2_of_even`: characteristic-`2` Frobenius
  power-of-`2` scale duplication over `ZMod 2`.
* Non-vacuity and sharpness witnesses on `ℤ` with stencil `{-1, 1}`.
-/

public section

namespace PaperLib.Dynamics

/-! ### 1. Discrete graph Laplacian on locally finite simple graphs -/

section GraphLaplacian

variable {V R : Type*} [AddCommGroup R] (G : SimpleGraph V)

/-- Discrete graph Laplacian of `ν : V → R` at a locally finite vertex `v : V`, given by the sum
of neighbor differences `∑ w ∈ G.neighborFinset v, (ν w - ν v)`. -/
def graphLaplacian (ν : V → R) (v : V) [Fintype (G.neighborSet v)] : R :=
  ∑ w ∈ G.neighborFinset v, (ν w - ν v)

/-- Definitional expansion of `graphLaplacian`. -/
theorem graphLaplacian_def (ν : V → R) (v : V) [Fintype (G.neighborSet v)] :
    graphLaplacian G ν v = ∑ w ∈ G.neighborFinset v, (ν w - ν v) := by rfl

/-- `graphLaplacian` vanishes on the zero configuration. -/
@[simp, grind =]
theorem graphLaplacian_zero (v : V) [Fintype (G.neighborSet v)] :
    graphLaplacian G (0 : V → R) v = 0 := by
  simp [graphLaplacian]

/-- `graphLaplacian` vanishes on constant configurations `fun _ ↦ c`. -/
@[simp]
theorem graphLaplacian_const (c : R) (v : V) [Fintype (G.neighborSet v)] :
    graphLaplacian G (fun _ ↦ c) v = 0 := by
  simp [graphLaplacian]

/-- `graphLaplacian` vanishes on `Function.const V c`. -/
@[simp, grind =]
theorem graphLaplacian_function_const (c : R) (v : V) [Fintype (G.neighborSet v)] :
    graphLaplacian G (Function.const V c) v = 0 := by
  simp [graphLaplacian]

/-- Additivity of `graphLaplacian` in the configuration argument. -/
theorem graphLaplacian_add (ν₁ ν₂ : V → R) (v : V) [Fintype (G.neighborSet v)] :
    graphLaplacian G (ν₁ + ν₂) v = graphLaplacian G ν₁ v + graphLaplacian G ν₂ v := by
  simp only [graphLaplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  abel

/-- Negation equivariance of `graphLaplacian`. -/
theorem graphLaplacian_neg (ν : V → R) (v : V) [Fintype (G.neighborSet v)] :
    graphLaplacian G (-ν) v = -graphLaplacian G ν v := by
  simp only [graphLaplacian, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  abel

/-- Subtraction linearity of `graphLaplacian`. -/
theorem graphLaplacian_sub (ν₁ ν₂ : V → R) (v : V) [Fintype (G.neighborSet v)] :
    graphLaplacian G (ν₁ - ν₂) v = graphLaplacian G ν₁ v - graphLaplacian G ν₂ v := by
  rw [sub_eq_add_neg, graphLaplacian_add, graphLaplacian_neg, ← sub_eq_add_neg]

/-- Scalar multiplication linearity of `graphLaplacian` for any `[Semiring S] [Module S R]`. -/
theorem graphLaplacian_smul {S : Type*} [Semiring S] [Module S R] (c : S) (ν : V → R) (v : V)
    [Fintype (G.neighborSet v)] :
    graphLaplacian G (c • ν) v = c • graphLaplacian G ν v := by
  simp only [graphLaplacian, Pi.smul_apply, Finset.smul_sum, smul_sub]

/-- Decomposition of `graphLaplacian` into neighbor sum minus `G.degree v • ν v`. -/
theorem graphLaplacian_eq_sum_sub_nsmul (ν : V → R) (v : V) [Fintype (G.neighborSet v)] :
    graphLaplacian G ν v = (∑ w ∈ G.neighborFinset v, ν w) - G.degree v • ν v := by
  rw [graphLaplacian, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- `graphLaplacian` commutes with any additive group homomorphism `f : R →+ R'`. -/
theorem map_graphLaplacian {R' : Type*} [AddCommGroup R'] (f : R →+ R') (ν : V → R) (v : V)
    [Fintype (G.neighborSet v)] :
    f (graphLaplacian G ν v) = graphLaplacian G (f ∘ ν) v := by
  simp [graphLaplacian, map_sum, map_sub]

/-- Equivariance of `graphLaplacian` under graph isomorphisms `e : G ≃g G'`. -/
theorem graphLaplacian_comp_iso {V' : Type*} {G' : SimpleGraph V'} (e : G ≃g G') (ν : V' → R)
    (v : V) [Fintype (G.neighborSet v)] [Fintype (G'.neighborSet (e v))] :
    graphLaplacian G (ν ∘ e) v = graphLaplacian G' ν (e v) := by
  simp only [graphLaplacian, Function.comp_apply]
  refine Finset.sum_bij (fun w _ ↦ e w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ e.injective h)
    (fun w' hw' ↦ ⟨e.symm w', ?_, e.apply_symm_apply w'⟩) (fun _ _ ↦ rfl)
  · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact e.map_adj_iff.mpr hw
  · rw [SimpleGraph.mem_neighborFinset] at hw' ⊢
    rwa [← e.map_adj_iff, e.apply_symm_apply]

end GraphLaplacian

section LapMatrixBridge

open scoped Matrix

/-- On a finite simple graph over a ring `R`, `graphLaplacian` equals the negation of
`SimpleGraph.lapMatrix R *ᵥ ν`. -/
theorem graphLaplacian_eq_neg_lapMatrix_mulVec {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Ring R] (ν : V → R) (v : V) :
    graphLaplacian G ν v = -((G.lapMatrix R *ᵥ ν) v) := by
  rw [graphLaplacian, G.lapMatrix_mulVec_apply', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [neg_sub]

end LapMatrixBridge

/-! ### 2. Translation-invariant offset-stencil Laplacian on additive commutative groups -/

section StencilLaplacian

variable {Γ R : Type*} [AddCommGroup Γ] [AddCommGroup R]

/-- Finite-stencil discrete Laplacian on an additive commutative group `Γ`, summing differences
`ν (p + u) - ν p` over offsets `u ∈ S`. -/
def stencilLaplacian (S : Finset Γ) (ν : Γ → R) (p : Γ) : R :=
  ∑ u ∈ S, (ν (p + u) - ν p)

/-- Definitional expansion of `stencilLaplacian`. -/
theorem stencilLaplacian_def (S : Finset Γ) (ν : Γ → R) (p : Γ) :
    stencilLaplacian S ν p = ∑ u ∈ S, (ν (p + u) - ν p) := by rfl

/-- `stencilLaplacian` with the empty stencil vanishes identically. -/
@[simp, grind =]
theorem stencilLaplacian_empty (ν : Γ → R) (p : Γ) :
    stencilLaplacian (∅ : Finset Γ) ν p = 0 := by
  simp [stencilLaplacian]

/-- `stencilLaplacian` vanishes on the zero configuration. -/
@[simp, grind =]
theorem stencilLaplacian_zero (S : Finset Γ) (p : Γ) :
    stencilLaplacian S (0 : Γ → R) p = 0 := by
  simp [stencilLaplacian]

/-- `stencilLaplacian` vanishes on constant configurations `fun _ ↦ c`. -/
@[simp]
theorem stencilLaplacian_const (S : Finset Γ) (c : R) (p : Γ) :
    stencilLaplacian S (fun _ ↦ c) p = 0 := by
  simp [stencilLaplacian]

/-- `stencilLaplacian` vanishes on `Function.const Γ c`. -/
@[simp, grind =]
theorem stencilLaplacian_function_const (S : Finset Γ) (c : R) (p : Γ) :
    stencilLaplacian S (Function.const Γ c) p = 0 := by
  simp [stencilLaplacian]

/-- Additivity of `stencilLaplacian` in the configuration argument. -/
theorem stencilLaplacian_add (S : Finset Γ) (ν₁ ν₂ : Γ → R) (p : Γ) :
    stencilLaplacian S (ν₁ + ν₂) p = stencilLaplacian S ν₁ p + stencilLaplacian S ν₂ p := by
  simp only [stencilLaplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  abel

/-- Negation equivariance of `stencilLaplacian`. -/
theorem stencilLaplacian_neg (S : Finset Γ) (ν : Γ → R) (p : Γ) :
    stencilLaplacian S (-ν) p = -stencilLaplacian S ν p := by
  simp only [stencilLaplacian, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  abel

/-- Subtraction linearity of `stencilLaplacian`. -/
theorem stencilLaplacian_sub (S : Finset Γ) (ν₁ ν₂ : Γ → R) (p : Γ) :
    stencilLaplacian S (ν₁ - ν₂) p = stencilLaplacian S ν₁ p - stencilLaplacian S ν₂ p := by
  rw [sub_eq_add_neg, stencilLaplacian_add, stencilLaplacian_neg, ← sub_eq_add_neg]

/-- Scalar multiplication linearity of `stencilLaplacian` for any `[Semiring K] [Module K R]`. -/
theorem stencilLaplacian_smul {K : Type*} [Semiring K] [Module K R] (S : Finset Γ) (c : K)
    (ν : Γ → R) (p : Γ) :
    stencilLaplacian S (c • ν) p = c • stencilLaplacian S ν p := by
  simp only [stencilLaplacian, Pi.smul_apply, Finset.smul_sum, smul_sub]

/-- Decomposition of `stencilLaplacian` into shifted neighbor sum minus `S.card • ν p`. -/
theorem stencilLaplacian_eq_sum_sub_nsmul (S : Finset Γ) (ν : Γ → R) (p : Γ) :
    stencilLaplacian S ν p = (∑ u ∈ S, ν (p + u)) - S.card • ν p := by
  rw [stencilLaplacian, Finset.sum_sub_distrib, Finset.sum_const]

/-- `stencilLaplacian` commutes with any additive group homomorphism `f : R →+ R'`. -/
theorem map_stencilLaplacian {R' : Type*} [AddCommGroup R'] (f : R →+ R') (S : Finset Γ)
    (ν : Γ → R) (p : Γ) :
    f (stencilLaplacian S ν p) = stencilLaplacian S (f ∘ ν) p := by
  simp [stencilLaplacian, map_sum, map_sub]

/-- Pointwise functional version of `map_stencilLaplacian`. -/
theorem comp_map_stencilLaplacian {R' : Type*} [AddCommGroup R'] (f : R →+ R') (S : Finset Γ)
    (ν : Γ → R) :
    f ∘ stencilLaplacian S ν = stencilLaplacian S (f ∘ ν) :=
  funext (map_stencilLaplacian f S ν)

/-- Translation of a configuration `ν : Γ → α` by offset `t : Γ`, defined by
`p ↦ ν (p - t)`. -/
def translateCfg {α : Type*} (t : Γ) (ν : Γ → α) (p : Γ) : α :=
  ν (p - t)

/-- Definitional expansion of `translateCfg`. -/
theorem translateCfg_def {α : Type*} (t : Γ) (ν : Γ → α) :
    translateCfg t ν = fun p ↦ ν (p - t) := by rfl

/-- Pointwise evaluation of `translateCfg`. -/
@[simp, grind =]
theorem translateCfg_apply {α : Type*} (t : Γ) (ν : Γ → α) (p : Γ) :
    translateCfg t ν p = ν (p - t) := by rfl

/-- Translating a configuration by `0` is the identity. -/
@[simp, grind =]
theorem translateCfg_zero {α : Type*} (ν : Γ → α) :
    translateCfg (0 : Γ) ν = ν := by
  funext p
  simp

/-- Composition of translations corresponds to addition of translation vectors. -/
theorem translateCfg_add {α : Type*} (t₁ t₂ : Γ) (ν : Γ → α) :
    translateCfg (t₁ + t₂) ν = translateCfg t₁ (translateCfg t₂ ν) := by
  funext p
  simp [sub_add_eq_sub_sub]

/-- Translation equivariance of `stencilLaplacian` at a point `p : Γ`. -/
theorem stencilLaplacian_translateCfg_apply (S : Finset Γ) (t : Γ) (ν : Γ → R) (p : Γ) :
    stencilLaplacian S (translateCfg t ν) p = translateCfg t (stencilLaplacian S ν) p := by
  simp only [stencilLaplacian, translateCfg_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [add_sub_right_comm]

/-- Translation equivariance of `stencilLaplacian`. -/
theorem stencilLaplacian_translateCfg (S : Finset Γ) (t : Γ) (ν : Γ → R) :
    stencilLaplacian S (translateCfg t ν) = translateCfg t (stencilLaplacian S ν) :=
  funext (stencilLaplacian_translateCfg_apply S t ν)

/-- Symmetric loopless Cayley stencil graph on `Γ` associated with a finite offset stencil `S`
satisfying `0 ∉ S` and `∀ u ∈ S, -u ∈ S`, with adjacency `q - p ∈ S`. -/
def stencilGraph (S : Finset Γ) (h0 : 0 ∉ S) (hsym : ∀ u ∈ S, -u ∈ S) : SimpleGraph Γ where
  Adj p q := q - p ∈ S
  symm := ⟨fun _ _ hpq ↦ by
    have hneg : -(_ - _) ∈ S := hsym _ hpq
    rwa [neg_sub] at hneg⟩
  loopless := ⟨fun p hp ↦ h0 (by simpa using hp)⟩

/-- Adjacency characterization for `stencilGraph`. -/
@[simp, grind =]
theorem stencilGraph_adj (S : Finset Γ) (h0 : 0 ∉ S) (hsym : ∀ u ∈ S, -u ∈ S) (p q : Γ) :
    (stencilGraph S h0 hsym).Adj p q ↔ q - p ∈ S := Iff.rfl

/-- Decidable adjacency on `stencilGraph` when `[DecidableEq Γ]`. -/
instance instDecidableRelStencilGraphAdj [DecidableEq Γ] (S : Finset Γ) (h0 : 0 ∉ S)
    (hsym : ∀ u ∈ S, -u ∈ S) :
    DecidableRel (stencilGraph S h0 hsym).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (q - p ∈ S))

/-- Explicit `Fintype` instance on every neighbor set of `stencilGraph`, given by translating `S`
by `p`. -/
instance instFintypeStencilGraphNeighborSet (S : Finset Γ) (h0 : 0 ∉ S)
    (hsym : ∀ u ∈ S, -u ∈ S) (p : Γ) :
    Fintype ((stencilGraph S h0 hsym).neighborSet p) where
  elems := (S.attach).map
    ⟨fun u ↦ ⟨p + u.1, by simp [stencilGraph_adj, u.2]⟩,
      fun u₁ u₂ h ↦ Subtype.ext (add_left_cancel (Subtype.mk.inj h))⟩
  complete := by
    rintro ⟨q, hq⟩
    rw [SimpleGraph.mem_neighborSet, stencilGraph_adj] at hq
    rw [Finset.mem_map]
    exact ⟨⟨q - p, hq⟩, Finset.mem_attach _ _, Subtype.ext (add_sub_cancel p q)⟩

/-- The `neighborFinset` of `p` in `stencilGraph S h0 hsym` is `S.map (p + ·)`. -/
@[simp]
theorem neighborFinset_stencilGraph (S : Finset Γ) (h0 : 0 ∉ S) (hsym : ∀ u ∈ S, -u ∈ S) (p : Γ) :
    (stencilGraph S h0 hsym).neighborFinset p =
      S.map ⟨fun u ↦ p + u, add_right_injective p⟩ := by
  ext q
  simp only [SimpleGraph.mem_neighborFinset, stencilGraph_adj, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  exact ⟨fun hq ↦ ⟨q - p, hq, add_sub_cancel p q⟩,
    by rintro ⟨u, hu, rfl⟩; simpa using hu⟩

/-- Every vertex in `stencilGraph S h0 hsym` has degree `S.card`. -/
@[simp, grind =]
theorem degree_stencilGraph (S : Finset Γ) (h0 : 0 ∉ S) (hsym : ∀ u ∈ S, -u ∈ S) (p : Γ) :
    (stencilGraph S h0 hsym).degree p = S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_stencilGraph, Finset.card_map]

/-- `stencilGraph S h0 hsym` is regular of degree `S.card`. -/
theorem isRegularOfDegree_stencilGraph (S : Finset Γ) (h0 : 0 ∉ S) (hsym : ∀ u ∈ S, -u ∈ S) :
    (stencilGraph S h0 hsym).IsRegularOfDegree S.card :=
  degree_stencilGraph S h0 hsym

/-- On `stencilGraph S h0 hsym`, `graphLaplacian` agrees identically with `stencilLaplacian S`. -/
@[simp, grind =]
theorem graphLaplacian_stencilGraph (S : Finset Γ) (h0 : 0 ∉ S) (hsym : ∀ u ∈ S, -u ∈ S)
    (ν : Γ → R) (p : Γ) :
    graphLaplacian (stencilGraph S h0 hsym) ν p = stencilLaplacian S ν p := by
  rw [graphLaplacian, neighborFinset_stencilGraph, Finset.sum_map]
  rfl

/-- Finite-support propagation for `stencilLaplacian`: if `ν` vanishes outside `A : Finset Γ`,
then `stencilLaplacian S ν` vanishes outside `A ∪ A.biUnion (fun a ↦ S.image (fun u ↦ a - u))`. -/
theorem stencilLaplacian_eq_zero_of_notMem_support [DecidableEq Γ] (S A : Finset Γ) (ν : Γ → R)
    (hν : ∀ q, q ∉ A → ν q = 0) {p : Γ}
    (hp : p ∉ A ∪ A.biUnion (fun a ↦ S.image (fun u ↦ a - u))) :
    stencilLaplacian S ν p = 0 := by
  rw [Finset.mem_union, not_or] at hp
  rw [stencilLaplacian]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hp0 : ν p = 0 := hν p hp.1
  have hpu : p + u ∉ A := by
    intro hmem
    apply hp.2
    rw [Finset.mem_biUnion]
    refine ⟨p + u, hmem, Finset.mem_image.mpr ⟨u, hu, ?_⟩⟩
    abel
  rw [hν (p + u) hpu, hp0, sub_zero]

/-- Box-support propagation on `ℤ × ℤ`: if `ν` vanishes outside `{p | |p.1| ≤ r ∧ |p.2| ≤ r}` and
every offset `u ∈ S` satisfies `|u.1| ≤ 1 ∧ |u.2| ≤ 1`, then `stencilLaplacian S ν` vanishes
outside `{p | |p.1| ≤ r + 1 ∧ |p.2| ≤ r + 1}`. -/
theorem stencilLaplacian_eq_zero_outside_box (S : Finset (ℤ × ℤ)) (r : ℤ) (ν : ℤ × ℤ → R)
    (hS : ∀ u ∈ S, |u.1| ≤ 1 ∧ |u.2| ≤ 1)
    (hν : ∀ q : ℤ × ℤ, ¬(|q.1| ≤ r ∧ |q.2| ≤ r) → ν q = 0)
    (p : ℤ × ℤ) (hp : ¬(|p.1| ≤ r + 1 ∧ |p.2| ≤ r + 1)) :
    stencilLaplacian S ν p = 0 := by
  rw [stencilLaplacian]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  obtain ⟨hu1, hu2⟩ := hS u hu
  have hp0 : ν p = 0 := hν p fun ⟨h1, h2⟩ ↦ hp ⟨by grind, by grind⟩
  have hpu0 : ν (p + u) = 0 := hν (p + u) fun ⟨h1, h2⟩ ↦ by
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    exact hp ⟨by grind, by grind⟩
  rw [hpu0, hp0, sub_zero]

end StencilLaplacian

/-! ### 3. Modular reduction and non-autonomous modular Laplacian evolution -/

section ModularEvolution

/-- Nonnegative modular reduction of an integer `z : ℤ` modulo `m : ℕ`, defined as `z % (m : ℤ)`. -/
def modReduce (m : ℕ) (z : ℤ) : ℤ :=
  z % (m : ℤ)

/-- Definitional expansion of `modReduce`. -/
theorem modReduce_def (m : ℕ) (z : ℤ) : modReduce m z = z % (m : ℤ) := by rfl

/-- Modular reduction of `0` is `0`. -/
@[simp, grind =]
theorem modReduce_zero (m : ℕ) : modReduce m 0 = 0 :=
  Int.zero_emod (m : ℤ)

/-- For `0 < m`, `modReduce m z` is nonnegative. -/
theorem modReduce_nonneg {m : ℕ} (hm : 0 < m) (z : ℤ) : 0 ≤ modReduce m z :=
  Int.emod_nonneg z (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))

/-- For `0 < m`, `modReduce m z` is strictly less than `m`. -/
theorem modReduce_lt {m : ℕ} (hm : 0 < m) (z : ℤ) : modReduce m z < m :=
  Int.emod_lt_of_pos z (Nat.cast_pos.mpr hm)

/-- Casting `modReduce m z` to `ZMod m` recovers `(z : ZMod m)`. -/
@[simp]
theorem intCast_modReduce (m : ℕ) (z : ℤ) : ((modReduce m z : ℤ) : ZMod m) = (z : ZMod m) :=
  ZMod.intCast_mod z m

/-- For `0 < m`, `modReduce m z` equals the canonical representative `((z : ZMod m).val : ℤ)`. -/
theorem modReduce_eq_zmod_val {m : ℕ} (hm : 0 < m) (z : ℤ) :
    modReduce m z = ((z : ZMod m).val : ℤ) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  exact (ZMod.val_intCast z).symm

variable {Γ : Type*} [AddCommGroup Γ]

/-- Single-step modular Laplacian operator on `Γ → ℤ` with finite stencil `S : Finset Γ` and
modulus `m : ℕ`, reducing `stencilLaplacian S ν p` modulo `m`. -/
def modLaplacianStep (S : Finset Γ) (m : ℕ) (ν : Γ → ℤ) (p : Γ) : ℤ :=
  modReduce m (stencilLaplacian S ν p)

/-- Definitional expansion of `modLaplacianStep`. -/
theorem modLaplacianStep_def (S : Finset Γ) (m : ℕ) (ν : Γ → ℤ) :
    modLaplacianStep S m ν = fun p ↦ modReduce m (stencilLaplacian S ν p) := by rfl

/-- Pointwise evaluation of `modLaplacianStep`. -/
@[simp, grind =]
theorem modLaplacianStep_apply (S : Finset Γ) (m : ℕ) (ν : Γ → ℤ) (p : Γ) :
    modLaplacianStep S m ν p = modReduce m (stencilLaplacian S ν p) := by rfl

/-- `modLaplacianStep` maps the zero configuration to `0`. -/
@[simp, grind =]
theorem modLaplacianStep_zero (S : Finset Γ) (m : ℕ) :
    modLaplacianStep S m (0 : Γ → ℤ) = 0 := by
  funext p
  simp

/-- Translation equivariance of `modLaplacianStep`. -/
theorem modLaplacianStep_translateCfg (S : Finset Γ) (m : ℕ) (t : Γ) (ν : Γ → ℤ) :
    modLaplacianStep S m (translateCfg t ν) = translateCfg t (modLaplacianStep S m ν) := by
  funext p
  simp [stencilLaplacian_translateCfg_apply]

/-- For `0 < m`, `modLaplacianStep S m ν p` is nonnegative. -/
theorem modLaplacianStep_nonneg (S : Finset Γ) {m : ℕ} (hm : 0 < m) (ν : Γ → ℤ) (p : Γ) :
    0 ≤ modLaplacianStep S m ν p :=
  modReduce_nonneg hm _

/-- For `0 < m`, `modLaplacianStep S m ν p` is strictly less than `m`. -/
theorem modLaplacianStep_lt (S : Finset Γ) {m : ℕ} (hm : 0 < m) (ν : Γ → ℤ) (p : Γ) :
    modLaplacianStep S m ν p < m :=
  modReduce_lt hm _

/-- Binary output dichotomy for `modLaplacianStep` at modulus `m = 2`. -/
theorem modLaplacianStep_eq_zero_or_one (S : Finset Γ) (ν : Γ → ℤ) (p : Γ) :
    modLaplacianStep S 2 ν p = 0 ∨ modLaplacianStep S 2 ν p = 1 := by
  have h0 := modLaplacianStep_nonneg S (by decide : 0 < 2) ν p
  have h2 := modLaplacianStep_lt S (by decide : 0 < 2) ν p
  omega

/-- Non-autonomous modular Laplacian trajectory driven by a modulus sequence `mods : ℕ → ℕ`,
where `mods t` is the modulus applied at transition `t → t + 1`. -/
def modLaplacianEvol (S : Finset Γ) (mods : ℕ → ℕ) (ν₀ : Γ → ℤ) : ℕ → Γ → ℤ
  | 0 => ν₀
  | t + 1 => modLaplacianStep S (mods t) (modLaplacianEvol S mods ν₀ t)

/-- Definitional recursion unfolding for `modLaplacianEvol`. -/
theorem modLaplacianEvol_def (S : Finset Γ) (mods : ℕ → ℕ) (ν₀ : Γ → ℤ) (t : ℕ) :
    modLaplacianEvol S mods ν₀ t =
      match t with
      | 0 => ν₀
      | s + 1 => modLaplacianStep S (mods s) (modLaplacianEvol S mods ν₀ s) := by
  cases t <;> rfl

/-- Initial state of `modLaplacianEvol` at `t = 0`. -/
@[simp, grind =]
theorem modLaplacianEvol_zero (S : Finset Γ) (mods : ℕ → ℕ) (ν₀ : Γ → ℤ) :
    modLaplacianEvol S mods ν₀ 0 = ν₀ := by rfl

/-- Successor step of `modLaplacianEvol` at `t + 1`. -/
@[simp, grind =]
theorem modLaplacianEvol_succ (S : Finset Γ) (mods : ℕ → ℕ) (ν₀ : Γ → ℤ) (t : ℕ) :
    modLaplacianEvol S mods ν₀ (t + 1) =
      modLaplacianStep S (mods t) (modLaplacianEvol S mods ν₀ t) := by rfl

/-- Starting from the zero configuration, `modLaplacianEvol` stays zero for all `t : ℕ`. -/
@[simp, grind =]
theorem modLaplacianEvol_zero_cfg (S : Finset Γ) (mods : ℕ → ℕ) (t : ℕ) :
    modLaplacianEvol S mods (0 : Γ → ℤ) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Translation equivariance of `modLaplacianEvol` for every `t : ℕ`. -/
theorem modLaplacianEvol_translateCfg (S : Finset Γ) (mods : ℕ → ℕ) (t : Γ) (ν₀ : Γ → ℤ)
    (n : ℕ) :
    modLaplacianEvol S mods (translateCfg t ν₀) n =
      translateCfg t (modLaplacianEvol S mods ν₀ n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, modLaplacianStep_translateCfg]

/-- For a constant modulus sequence `fun _ ↦ m`, `modLaplacianEvol` agrees with `t`-fold iteration
of `modLaplacianStep S m`. -/
theorem modLaplacianEvol_const_eq_iterate (S : Finset Γ) (m : ℕ) (ν₀ : Γ → ℤ) (t : ℕ) :
    modLaplacianEvol S (fun _ ↦ m) ν₀ t = (modLaplacianStep S m)^[t] ν₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [modLaplacianEvol_succ, ih, Function.iterate_succ_apply']

/-- Constant-modulus quotient projection: casting `modLaplacianEvol S (fun _ ↦ m) ν₀ t` to
`ZMod m` equals the `t`-th iterate of `stencilLaplacian S` over `ZMod m` applied to the cast
initial configuration. -/
theorem intCast_modLaplacianEvol_const (S : Finset Γ) (m : ℕ) (ν₀ : Γ → ℤ) (t : ℕ) (p : Γ) :
    ((modLaplacianEvol S (fun _ ↦ m) ν₀ t p : ℤ) : ZMod m) =
      ((stencilLaplacian S)^[t] (fun q ↦ (ν₀ q : ZMod m)) p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [modLaplacianEvol_succ, modLaplacianStep_apply, intCast_modReduce,
      Function.iterate_succ_apply']
    have hcast :
        ((stencilLaplacian S (modLaplacianEvol S (fun _ ↦ m) ν₀ t) p : ℤ) : ZMod m) =
          stencilLaplacian S (fun q ↦ (modLaplacianEvol S (fun _ ↦ m) ν₀ t q : ZMod m)) p :=
      map_stencilLaplacian (Int.castAddHom (ZMod m)) S _ p
    rw [hcast]
    exact congrFun (congrArg (stencilLaplacian S) (funext ih)) p

/-- For `0 < m` and `1 ≤ t`, `modLaplacianEvol` with constant modulus `m` equals the canonical
`ZMod.val` lift of the `t`-th iterate of `stencilLaplacian S` over `ZMod m`. -/
theorem modLaplacianEvol_const_eq_zmod_val_of_pos (S : Finset Γ) {m : ℕ} (hm : 0 < m)
    (ν₀ : Γ → ℤ) {t : ℕ} (ht : 1 ≤ t) (p : Γ) :
    modLaplacianEvol S (fun _ ↦ m) ν₀ t p =
      (((stencilLaplacian S)^[t] (fun q ↦ (ν₀ q : ZMod m)) p).val : ℤ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm 1 s, modLaplacianEvol_succ, modLaplacianStep_apply, modReduce_eq_zmod_val hm]
  have hproj := intCast_modLaplacianEvol_const S m ν₀ (s + 1) p
  rw [modLaplacianEvol_succ, modLaplacianStep_apply, intCast_modReduce] at hproj
  rw [hproj]

/-- If `0 < m` and the initial configuration `ν₀` already takes values in `[0, m)`, then
`modLaplacianEvol` with constant modulus `m` equals the `ZMod.val` lift of
`(stencilLaplacian S)^[t]` over `ZMod m` for all `t : ℕ` (including `t = 0`). -/
theorem modLaplacianEvol_const_eq_zmod_val (S : Finset Γ) {m : ℕ} (hm : 0 < m) (ν₀ : Γ → ℤ)
    (hν₀ : ∀ q, 0 ≤ ν₀ q ∧ ν₀ q < m) (t : ℕ) (p : Γ) :
    modLaplacianEvol S (fun _ ↦ m) ν₀ t p =
      (((stencilLaplacian S)^[t] (fun q ↦ (ν₀ q : ZMod m)) p).val : ℤ) := by
  rcases t with _ | s
  · simp only [modLaplacianEvol_zero, Function.iterate_zero, id_eq]
    rw [← modReduce_eq_zmod_val hm, modReduce_def, Int.emod_eq_of_lt (hν₀ p).1 (hν₀ p).2]
  · exact modLaplacianEvol_const_eq_zmod_val_of_pos S hm ν₀ (Nat.succ_pos s) p

/-! ### Large-modulus support invariance and odd-modulus `mod 2` rigidity -/

/-- For any binary-valued configuration `ν : Γ → ℤ` (`∀ q, ν q = 0 ∨ ν q = 1`),
`stencilLaplacian S ν p` lies in `[-(S.card : ℤ), (S.card : ℤ)]`. -/
theorem stencilLaplacian_bounds_of_binary (S : Finset Γ) {ν : Γ → ℤ}
    (hν : ∀ q, ν q = 0 ∨ ν q = 1) (p : Γ) :
    -(S.card : ℤ) ≤ stencilLaplacian S ν p ∧ stencilLaplacian S ν p ≤ S.card := by
  have hlow : ∀ u ∈ S, (-1 : ℤ) ≤ ν (p + u) - ν p := by
    intro u _
    rcases hν (p + u) with h1 | h1 <;> rcases hν p with h2 | h2 <;> omega
  have hhigh : ∀ u ∈ S, ν (p + u) - ν p ≤ (1 : ℤ) := by
    intro u _
    rcases hν (p + u) with h1 | h1 <;> rcases hν p with h2 | h2 <;> omega
  constructor
  · calc
      -(S.card : ℤ) = ∑ _u ∈ S, (-1 : ℤ) := by simp
      _ ≤ ∑ u ∈ S, (ν (p + u) - ν p) := Finset.sum_le_sum hlow
  · calc
      ∑ u ∈ S, (ν (p + u) - ν p) ≤ ∑ _u ∈ S, (1 : ℤ) := Finset.sum_le_sum hhigh
      _ = S.card := by simp

/-- On a binary configuration `ν`, if `S.card < m` and `0 ≤ stencilLaplacian S ν p`, then modular
reduction modulo `m` acts as the identity at `p`. -/
theorem modLaplacianStep_eq_self_of_nonneg_of_card_lt (S : Finset Γ) {m : ℕ} (hm : S.card < m)
    {ν : Γ → ℤ} (hν : ∀ q, ν q = 0 ∨ ν q = 1) {p : Γ} (hnonneg : 0 ≤ stencilLaplacian S ν p) :
    modLaplacianStep S m ν p = stencilLaplacian S ν p := by
  have hlt : stencilLaplacian S ν p < m :=
    lt_of_le_of_lt (stencilLaplacian_bounds_of_binary S hν p).2 (Nat.cast_lt.mpr hm)
  exact Int.emod_eq_of_lt hnonneg hlt

/-- On a binary configuration `ν`, if `S.card < m` and `stencilLaplacian S ν p < 0`, then modular
reduction modulo `m` shifts `stencilLaplacian S ν p` by `+ m`. -/
theorem modLaplacianStep_eq_add_of_neg_of_card_lt (S : Finset Γ) {m : ℕ} (hm : S.card < m)
    {ν : Γ → ℤ} (hν : ∀ q, ν q = 0 ∨ ν q = 1) {p : Γ} (hneg : stencilLaplacian S ν p < 0) :
    modLaplacianStep S m ν p = stencilLaplacian S ν p + m := by
  have hlow := (stencilLaplacian_bounds_of_binary S hν p).1
  have hm_cast : (S.card : ℤ) < m := Nat.cast_lt.mpr hm
  rw [modLaplacianStep_apply, modReduce_def]
  have h1 : 0 ≤ stencilLaplacian S ν p + m := by omega
  have h2 : stencilLaplacian S ν p + m < m := by omega
  calc
    stencilLaplacian S ν p % (m : ℤ) = (stencilLaplacian S ν p + 1 * (m : ℤ)) % (m : ℤ) := by
      rw [Int.add_mul_emod_self_right]
    _ = (stencilLaplacian S ν p + m) % (m : ℤ) := by rw [one_mul]
    _ = stencilLaplacian S ν p + m := Int.emod_eq_of_lt h1 h2

/-- Support invariance for large moduli: when `ν` is binary-valued and `S.card < m`,
`modLaplacianStep S m ν p = 0` holds if and only if the unreduced integer Laplacian
`stencilLaplacian S ν p` vanishes. -/
theorem modLaplacianStep_eq_zero_iff_of_card_lt (S : Finset Γ) {m : ℕ} (hm : S.card < m)
    {ν : Γ → ℤ} (hν : ∀ q, ν q = 0 ∨ ν q = 1) (p : Γ) :
    modLaplacianStep S m ν p = 0 ↔ stencilLaplacian S ν p = 0 := by
  rcases le_or_gt 0 (stencilLaplacian S ν p) with hnonneg | hneg
  · rw [modLaplacianStep_eq_self_of_nonneg_of_card_lt S hm hν hnonneg]
  · rw [modLaplacianStep_eq_add_of_neg_of_card_lt S hm hν hneg]
    have hlow := (stencilLaplacian_bounds_of_binary S hν p).1
    have hm_cast : (S.card : ℤ) < m := Nat.cast_lt.mpr hm
    omega

/-- Any two moduli `m₁, m₂ > S.card` produce identical nonzero supports after one modular
Laplacian step from a binary configuration `ν`. -/
theorem support_modLaplacianStep_eq_of_card_lt (S : Finset Γ) {m₁ m₂ : ℕ} (hm₁ : S.card < m₁)
    (hm₂ : S.card < m₂) {ν : Γ → ℤ} (hν : ∀ q, ν q = 0 ∨ ν q = 1) :
    {p | modLaplacianStep S m₁ ν p ≠ 0} = {p | modLaplacianStep S m₂ ν p ≠ 0} := by
  ext p
  simp only [Set.mem_ofPred_eq, ne_eq, modLaplacianStep_eq_zero_iff_of_card_lt S hm₁ hν p,
    modLaplacianStep_eq_zero_iff_of_card_lt S hm₂ hν p]

/-- Explicit parity formula for `modLaplacianStep S m ν p` in `ZMod 2` when `S.card < m`,
`Odd m`, and `ν` is binary-valued. -/
theorem intCast_zmod2_modLaplacianStep_of_odd_of_card_lt (S : Finset Γ) {m : ℕ} (hm : S.card < m)
    (hodd : Odd m) {ν : Γ → ℤ} (hν : ∀ q, ν q = 0 ∨ ν q = 1) (p : Γ) :
    ((modLaplacianStep S m ν p : ℤ) : ZMod 2) =
      if 0 ≤ stencilLaplacian S ν p then ((stencilLaplacian S ν p : ℤ) : ZMod 2)
      else ((stencilLaplacian S ν p : ℤ) : ZMod 2) + 1 := by
  obtain ⟨k, rfl⟩ := hodd
  have hm2 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
    have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one]
  split_ifs with hnonneg
  · rw [modLaplacianStep_eq_self_of_nonneg_of_card_lt S hm hν hnonneg]
  · push Not at hnonneg
    rw [modLaplacianStep_eq_add_of_neg_of_card_lt S hm hν hnonneg, Int.cast_add, Int.cast_natCast,
      hm2]

/-- Odd-modulus `mod 2` rigidity: for any two odd moduli `m₁, m₂ > S.card` and any binary
configuration `ν`, `modLaplacianStep S m₁ ν` and `modLaplacianStep S m₂ ν` have identical
pointwise `ZMod 2` reductions. -/
theorem intCast_zmod2_modLaplacianStep_eq_of_odd_of_card_lt (S : Finset Γ) {m₁ m₂ : ℕ}
    (hm₁ : S.card < m₁) (hm₂ : S.card < m₂) (hodd₁ : Odd m₁) (hodd₂ : Odd m₂) {ν : Γ → ℤ}
    (hν : ∀ q, ν q = 0 ∨ ν q = 1) (p : Γ) :
    ((modLaplacianStep S m₁ ν p : ℤ) : ZMod 2) = ((modLaplacianStep S m₂ ν p : ℤ) : ZMod 2) := by
  rw [intCast_zmod2_modLaplacianStep_of_odd_of_card_lt S hm₁ hodd₁ hν p,
    intCast_zmod2_modLaplacianStep_of_odd_of_card_lt S hm₂ hodd₂ hν p]

/-- Two-step odd-then-binary rigidity: for any two odd moduli `m₁, m₂ > S.card` and any binary
configuration `ν`, following a `mod m₁` step by a `mod 2` step produces the exact same
configuration on `Γ → ℤ` as following a `mod m₂` step by a `mod 2` step. -/
theorem modLaplacianStep_two_modLaplacianStep_eq_of_odd_of_card_lt (S : Finset Γ) {m₁ m₂ : ℕ}
    (hm₁ : S.card < m₁) (hm₂ : S.card < m₂) (hodd₁ : Odd m₁) (hodd₂ : Odd m₂) {ν : Γ → ℤ}
    (hν : ∀ q, ν q = 0 ∨ ν q = 1) :
    modLaplacianStep S 2 (modLaplacianStep S m₁ ν) =
      modLaplacianStep S 2 (modLaplacianStep S m₂ ν) := by
  funext p
  have hpos : 0 < 2 := by decide
  rw [modLaplacianStep_apply, modLaplacianStep_apply, modReduce_eq_zmod_val hpos,
    modReduce_eq_zmod_val hpos]
  congr 2
  have hmap₁ := map_stencilLaplacian (Int.castAddHom (ZMod 2)) S (modLaplacianStep S m₁ ν) p
  have hmap₂ := map_stencilLaplacian (Int.castAddHom (ZMod 2)) S (modLaplacianStep S m₂ ν) p
  simp only [Int.coe_castAddHom] at hmap₁ hmap₂
  rw [hmap₁, hmap₂]
  have hfun :
      ((↑) : ℤ → ZMod 2) ∘ modLaplacianStep S m₁ ν =
        ((↑) : ℤ → ZMod 2) ∘ modLaplacianStep S m₂ ν :=
    funext fun q ↦ intCast_zmod2_modLaplacianStep_eq_of_odd_of_card_lt S hm₁ hm₂ hodd₁ hodd₂ hν q
  rw [hfun]

end ModularEvolution

/-! ### 4. Characteristic-2 Frobenius power-of-2 scale duplication -/

section FrobeniusDuplication

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma sum_symm_eq_diag_zmod2 {α : Type*} (S : Finset α) {f : α → α → ZMod 2}
    (hf : ∀ u v, f u v = f v u) :
    ∑ u ∈ S, ∑ v ∈ S, f u v = ∑ u ∈ S, f u u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hrow : ∑ v ∈ T, f a v + ∑ u ∈ T, ∑ v ∈ insert a T, f u v =
        ∑ u ∈ T, ∑ v ∈ T, f u v := by
      have hsplit : ∑ u ∈ T, ∑ v ∈ insert a T, f u v =
          ∑ u ∈ T, f u a + ∑ u ∈ T, ∑ v ∈ T, f u v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_insert ha
      have hsym : ∑ u ∈ T, f u a = ∑ v ∈ T, f a v :=
        Finset.sum_congr rfl fun u _ ↦ hf u a
      rw [hsplit, hsym, ← add_assoc, zmod2_add_self, zero_add]
    rw [add_assoc, hrow, ih, Finset.sum_insert ha]

variable {Γ : Type*} [AddCommGroup Γ]

private def scaledStencil (S : Finset Γ) (m : ℕ) (ν : Γ → ZMod 2) (p : Γ) : ZMod 2 :=
  ∑ u ∈ S, (ν (p + m • u) - ν p)

private lemma scaledStencil_comp_self (S : Finset Γ) (m : ℕ) (ν : Γ → ZMod 2) :
    scaledStencil S m (scaledStencil S m ν) = scaledStencil S (2 * m) ν := by
  funext p
  simp only [scaledStencil, ZModModule.sub_eq_add]
  have hsym :
      ∑ u ∈ S, (∑ v ∈ S, (ν (p + m • u + m • v) + ν (p + m • u)) +
        ∑ v ∈ S, (ν (p + m • v) + ν p)) =
      ∑ u ∈ S, ∑ v ∈ S,
        ((ν (p + m • u + m • v) + ν (p + m • u)) + (ν (p + m • v) + ν p)) := by
    simp_rw [← Finset.sum_add_distrib]
  rw [hsym, sum_symm_eq_diag_zmod2 S]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcancel :
        (ν (p + m • u + m • u) + ν (p + m • u)) + (ν (p + m • u) + ν p) =
          ν (p + (2 * m) • u) + ν p := by
      rw [add_assoc (ν (p + m • u + m • u)), ← add_assoc (ν (p + m • u)), zmod2_add_self, zero_add,
        add_assoc p, ← add_nsmul, ← two_mul]
    exact hcancel
  · intro u v
    have hcomm : p + m • u + m • v = p + m • v + m • u := by abel
    rw [hcomm]
    abel

/-- Characteristic-`2` Frobenius scale duplication for `stencilLaplacian` over `ZMod 2`: the
`2 ^ k`-th iterate replaces every stencil offset `u ∈ S` by `(2 ^ k) • u`. -/
theorem stencilLaplacian_pow_two_iterate_zmod2 (S : Finset Γ) (k : ℕ) (ν : Γ → ZMod 2) (p : Γ) :
    ((stencilLaplacian S)^[2 ^ k] ν) p = ∑ u ∈ S, (ν (p + (2 ^ k) • u) - ν p) := by
  suffices h : (stencilLaplacian S)^[2 ^ k] ν = scaledStencil S (2 ^ k) ν from
    congrFun h p
  have h1 : stencilLaplacian S = scaledStencil S 1 := by
    funext φ q
    simp [stencilLaplacian, scaledStencil]
  rw [h1]
  induction k generalizing ν with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', two_mul, Function.iterate_add_apply, ih, ih, scaledStencil_comp_self, ← two_mul]

/-- When `Even S.card`, the center terms `- ν p` cancel modulo `2`, so the `2 ^ k`-th iterate of
`stencilLaplacian S` over `ZMod 2` equals `∑ u ∈ S, ν (p + (2 ^ k) • u)`. -/
theorem stencilLaplacian_pow_two_iterate_zmod2_of_even (S : Finset Γ) (hEven : Even S.card)
    (k : ℕ) (ν : Γ → ZMod 2) (p : Γ) :
    ((stencilLaplacian S)^[2 ^ k] ν) p = ∑ u ∈ S, ν (p + (2 ^ k) • u) := by
  rw [stencilLaplacian_pow_two_iterate_zmod2, Finset.sum_sub_distrib, Finset.sum_const]
  obtain ⟨m, hm⟩ := hEven
  have hzero : S.card • ν p = 0 := by
    rw [hm, ← two_mul, mul_nsmul', two_nsmul, zmod2_add_self]
  rw [hzero, sub_zero]

end FrobeniusDuplication

/-! ### 5. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Standard symmetric nearest-neighbor stencil `{-1, 1}` on `ℤ`. -/
def intUnitStencil : Finset ℤ := {-1, 1}

/-- Definitional expansion of `intUnitStencil`. -/
theorem intUnitStencil_def : intUnitStencil = ({-1, 1} : Finset ℤ) := by rfl

/-- Impulse seed configuration on `ℤ`, equal to `1` at `0` and `0` elsewhere. -/
def intImpulseSeed (p : ℤ) : ℤ :=
  if p = 0 then 1 else 0

/-- Definitional expansion of `intImpulseSeed`. -/
theorem intImpulseSeed_def : intImpulseSeed = fun p : ℤ ↦ if p = 0 then 1 else 0 := by rfl

/-- Pointwise evaluation of `intImpulseSeed`. -/
@[simp, grind =]
theorem intImpulseSeed_apply (p : ℤ) : intImpulseSeed p = if p = 0 then 1 else 0 := by rfl

/-- Non-vacuity witness on `ℤ` with stencil `S = {-1, 1}`: constant-modulus evolutions for `m = 2`
and `m = 3` from the single-site impulse seed `intImpulseSeed` diverge at step `t = 2` (taking
values `0` and `2` respectively at `p = 1`). -/
theorem modLaplacianEvol_two_ne_three_on_intImpulseSeed :
    modLaplacianEvol intUnitStencil (fun _ ↦ 2) intImpulseSeed 2 1 = 0 ∧
      modLaplacianEvol intUnitStencil (fun _ ↦ 3) intImpulseSeed 2 1 = 2 ∧
      modLaplacianEvol intUnitStencil (fun _ ↦ 2) intImpulseSeed 2 ≠
        modLaplacianEvol intUnitStencil (fun _ ↦ 3) intImpulseSeed 2 := by
  have hcard : (-1 : ℤ) ≠ 1 := by decide
  have step_eval : ∀ (ν : ℤ → ℤ) (p : ℤ),
      stencilLaplacian intUnitStencil ν p = (ν (p + -1) - ν p) + (ν (p + 1) - ν p) := by
    intro ν p
    rw [stencilLaplacian_def, intUnitStencil_def, Finset.sum_pair hcard]
  have h2 : modLaplacianEvol intUnitStencil (fun _ ↦ 2) intImpulseSeed 2 1 = 0 := by
    simp only [modLaplacianEvol_succ, modLaplacianEvol_zero, modLaplacianStep_apply, modReduce_def,
      step_eval, intImpulseSeed_apply]
    decide
  have h3 : modLaplacianEvol intUnitStencil (fun _ ↦ 3) intImpulseSeed 2 1 = 2 := by
    simp only [modLaplacianEvol_succ, modLaplacianEvol_zero, modLaplacianStep_apply, modReduce_def,
      step_eval, intImpulseSeed_apply]
    decide
  refine ⟨h2, h3, fun heq ↦ ?_⟩
  have h1 := congrFun heq 1
  omega

/-- Hypothesis-sharpness witness for `modLaplacianStep_eq_zero_iff_of_card_lt`: when `m = S.card`
(`S = {-1, 1}` on `ℤ`, `m = 2`), the binary configuration `ν(p) = 1` on `{-1, 1}` and `0` elsewhere
satisfies `stencilLaplacian S ν 0 = 2 ≠ 0` while `modLaplacianStep S 2 ν 0 = 0`. -/
theorem not_modLaplacianStep_eq_zero_iff_at_card_eq :
    let ν : ℤ → ℤ := fun p ↦ if p = -1 ∨ p = 1 then 1 else 0
    intUnitStencil.card = 2 ∧
      (∀ q, ν q = 0 ∨ ν q = 1) ∧
      modLaplacianStep intUnitStencil 2 ν 0 = 0 ∧
      stencilLaplacian intUnitStencil ν 0 = 2 ∧
      ¬(modLaplacianStep intUnitStencil 2 ν 0 = 0 ↔ stencilLaplacian intUnitStencil ν 0 = 0) := by
  dsimp only
  have hne : (-1 : ℤ) ≠ 1 := by decide
  have hcard : intUnitStencil.card = 2 := by
    rw [intUnitStencil_def, Finset.card_pair hne]
  have hbin : ∀ q : ℤ, (if q = -1 ∨ q = 1 then (1 : ℤ) else 0) = 0 ∨
      (if q = -1 ∨ q = 1 then (1 : ℤ) else 0) = 1 := by
    intro q
    split_ifs <;> simp
  have hlap : stencilLaplacian intUnitStencil (fun p ↦ if p = -1 ∨ p = 1 then (1 : ℤ) else 0) 0 =
      2 := by
    rw [stencilLaplacian_def, intUnitStencil_def, Finset.sum_pair hne]
    decide
  have hmod : modLaplacianStep intUnitStencil 2 (fun p ↦ if p = -1 ∨ p = 1 then (1 : ℤ) else 0) 0 =
      0 := by
    rw [modLaplacianStep_apply, hlap, modReduce_def]
    decide
  exact ⟨hcard, hbin, hmod, hlap, by rw [hmod, hlap]; decide⟩

end Witnesses

end PaperLib.Dynamics
