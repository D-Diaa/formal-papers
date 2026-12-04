module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Field.ZMod

/-!
# Near-Perfect Matchings in Regular Linear Uniform Hypergraphs (Gould--Kelly)

This module formalizes the linear specialization of Gould and Kelly's near-perfect-matching
theorem for `(n, a, ε)`-regular `k`-uniform hypergraphs (`Gould and Kelly (2025),
arXiv:2511.11375, Theorem 1.4`), together with unconditional base cases, a sharpness
counterexample when the `B * ε ≤ 1` hypothesis is omitted, and ergonomic
`@[megatheorem_corollary]` interfaces for arbitrary finite vertex types `V : Type u` and
set-based `Hypergraph V`.

## Main declarations

- `TauCeti.UniformHypergraph.gouldKelly_base_case_B_one`: unconditional `B = 1` base case
  via the empty matching.
- `TauCeti.UniformHypergraph.gouldKelly_base_case_affineLine`: unconditional perfect-matching
  base case via `exists_regular_linear_uniformHypergraph`.
- `TauCeti.UniformHypergraph.gouldKelly_sharpness_without_eps_bound`: unconditional sharpness
  counterexample showing the theorem fails without `B * ε ≤ 1`.
- `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching`: canonical `megatheorem` stating
  the linear specialization of Gould--Kelly Theorem 1.4 on `UniformHypergraph k (Fin n)`.
- `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching_fintype`: universe-polymorphic
  `@[megatheorem_corollary]` interface for `UniformHypergraph k V` on arbitrary `[Fintype V]`.
- `Hypergraph.gouldKelly_nearPerfectMatching`: universe-polymorphic `@[megatheorem_corollary]`
  interface for set-based `Hypergraph V` with `V(H).Finite`, `H.IsUniform k`, and `H.IsLinear`.

- `Gould and Kelly (2025), arXiv:2511.11375, Theorem 1.4`:
  - `\label{sec:hg-gould-kelly}`: section overview.
  - `\label{prop:hg-gould-kelly-base}`: `TauCeti.UniformHypergraph.gouldKelly_base_case_B_one`,
    `TauCeti.UniformHypergraph.gouldKelly_base_case_affineLine`.
  - `\label{prop:hg-gould-kelly-sharpness}`:
    `TauCeti.UniformHypergraph.gouldKelly_sharpness_without_eps_bound`.
  - `\label{thm:hg-gould-kelly}`: `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching`.
  - `\label{cor:hg-gould-kelly-interfaces}`:
    `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching_fintype`,
    `Hypergraph.gouldKelly_nearPerfectMatching`.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### 1. Logarithm Helpers and Unconditional Base Cases -/

section BaseCases

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : ((6 / 5 : ℝ)⁻¹) ≤ Real.exp (-1 / 6 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [show (1 / 6 : ℝ) = -(-1 / 6) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) h1
  have h3 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc Real.exp 1
      = (Real.exp (1 / 6 : ℝ)) ^ 6 := h3
    _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    _ < 3 := by norm_num

private lemma one_le_log_of_three_le {a : ℝ} (ha : 3 ≤ a) : 1 ≤ Real.log a := by
  have hexp : Real.exp 1 ≤ a := exp_one_lt_three.le.trans ha
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hexp

private lemma one_le_log_rpow {a A : ℝ} (ha : 3 ≤ a) (hA : 0 ≤ A) :
    1 ≤ (Real.log a) ^ A :=
  Real.one_le_rpow (one_le_log_of_three_le ha) hA

/-- Unconditional `B = 1` base case of the Gould--Kelly matching bound: for any `k`, `n`,
`A ≥ 0`, `θ : ℝ`, `a ≥ 3`, and `H : UniformHypergraph k (Fin n)`, the empty matching `M = ∅`
satisfies `(n : ℝ) - k * #M ≤ n * 1 ^ (-1 + θ) * (Real.log a) ^ A`. -/
theorem gouldKelly_base_case_B_one {k n : ℕ} {A : ℝ} (hA : 0 ≤ A) (θ : ℝ) {a : ℝ}
    (ha : 3 ≤ a) (H : UniformHypergraph k (Fin n)) :
    ∃ M : Finset (Finset (Fin n)),
      M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
          (n : ℝ) * (1 : ℝ) ^ (-1 + θ) * (Real.log a) ^ A := by
  refine ⟨∅, Finset.empty_subset H.edges, by simp, ?_⟩
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, Real.one_rpow, mul_one]
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_log_rpow ha hA)

/-- Unconditional perfect-matching base case via `exists_regular_linear_uniformHypergraph`: for
every `k ≥ 2`, `d ≥ 1`, `A ≥ 0`, `θ : ℝ`, `a ≥ 3`, and `B ≥ 1`, there exist `n ≥ 1` and a
`d`-regular linear `k`-uniform hypergraph `H` on `Fin n` admitting a matching `M` with `0`
uncovered vertices, hence satisfying the Gould--Kelly uncovered-vertex bound. -/
theorem gouldKelly_base_case_affineLine {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {A : ℝ} (hA : 0 ≤ A) (θ : ℝ) {a B : ℝ} (ha : 3 ≤ a) (hB : 1 ≤ B) :
    ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      1 ≤ n ∧ H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧
        ∃ M : Finset (Finset (Fin n)),
          M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) = 0 ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
              (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
  obtain ⟨n, H, hn, hne, hlin, hdeg, M, hM, hdisj, hperfect⟩ :=
    exists_regular_linear_uniformHypergraph k d hk hd
  refine ⟨n, H, hn, hne, hlin, hdeg, M, hM, hdisj, ?_, ?_⟩
  · have hcast : (k : ℝ) * (#M : ℝ) = (n : ℝ) := by exact_mod_cast hperfect
    linarith
  · have hcast : (k : ℝ) * (#M : ℝ) = (n : ℝ) := by exact_mod_cast hperfect
    have hzero : (n : ℝ) - (k : ℝ) * (#M : ℝ) = 0 := by linarith
    rw [hzero]
    have hB_nonneg : 0 ≤ B ^ (-1 + θ) := Real.rpow_nonneg (zero_le_one.trans hB) (-1 + θ)
    have hlog_nonneg : 0 ≤ (Real.log a) ^ A := zero_le_one.trans (one_le_log_rpow ha hA)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hB_nonneg) hlog_nonneg

end BaseCases

/-! ### 2. Sharpness Counterexample Without the `B * ε ≤ 1` Condition -/

section Sharpness

private abbrev SharpV (k q : ℕ) := (Fin 3 ⊕ (Fin (k - 1) × Fin 5)) × ZMod q

private def sharpCoeff (m : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m) : ℕ :=
  (u.1 * 5 + v.1) * m + s.1 + 1

private lemma sharpCoeff_lt (m : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m) :
    sharpCoeff m u v s < 15 * m + 1 := by
  have h1 : (u.1 * 5 + v.1) * m ≤ 14 * m := Nat.mul_le_mul_right m (by omega)
  have h2 : s.1 < m := s.2
  unfold sharpCoeff; omega

private lemma sharpCoeff_injective (m : ℕ) :
    Function.Injective (fun t : Fin 3 × Fin 5 × Fin m ↦ sharpCoeff m t.1 t.2.1 t.2.2) := by
  rintro ⟨u₁, v₁, s₁⟩ ⟨u₂, v₂, s₂⟩ hEq
  dsimp only [sharpCoeff] at hEq
  have hbase : (u₁.1 * 5 + v₁.1) * m + s₁.1 = (u₂.1 * 5 + v₂.1) * m + s₂.1 := by omega
  have hdiv : u₁.1 * 5 + v₁.1 = u₂.1 * 5 + v₂.1 := by nlinarith [s₁.2, s₂.2]
  rw [hdiv] at hbase
  have hu : u₁ = u₂ := Fin.ext (by omega)
  have hv : v₁ = v₂ := Fin.ext (by omega)
  have hs : s₁ = s₂ := Fin.ext (by omega)
  rw [hu, hv, hs]

private lemma sharp_natCast_zmod_injOn {q a b : ℕ} (ha : a < q) (hb : b < q)
    (heq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma eq_of_sharpCoeff_zmod_eq {m q : ℕ} (hmq : 15 * m + 1 ≤ q)
    {u₁ u₂ : Fin 3} {v₁ v₂ : Fin 5} {s₁ s₂ : Fin m}
    (h : (sharpCoeff m u₁ v₁ s₁ : ZMod q) = (sharpCoeff m u₂ v₂ s₂ : ZMod q)) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ s₁ = s₂ := by
  have hcoeff := sharp_natCast_zmod_injOn ((sharpCoeff_lt m u₁ v₁ s₁).trans_le hmq)
    ((sharpCoeff_lt m u₂ v₂ s₂).trans_le hmq) h
  change (fun t : Fin 3 × Fin 5 × Fin m ↦ sharpCoeff m t.1 t.2.1 t.2.2) (u₁, v₁, s₁) =
    (fun t : Fin 3 × Fin 5 × Fin m ↦ sharpCoeff m t.1 t.2.1 t.2.2) (u₂, v₂, s₂) at hcoeff
  have huvs := sharpCoeff_injective m hcoeff
  exact ⟨(Prod.mk.inj huvs).1, (Prod.mk.inj (Prod.mk.inj huvs).2).1,
    (Prod.mk.inj (Prod.mk.inj huvs).2).2⟩

private def sharpEdgeFun (k m q : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m) (x : ZMod q) :
    Option (Fin (k - 1)) → SharpV k q
  | none => (Sum.inl u, x)
  | some j =>
    (Sum.inr (j, v), x + ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u v s : ℕ) : ZMod q))

private lemma sharpEdgeFun_injective (k m q : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m)
    (x : ZMod q) : Function.Injective (sharpEdgeFun k m q u v s x) := by
  intro a b hEq
  rcases a with _ | j₁ <;> rcases b with _ | j₂
  · rfl
  · simp [sharpEdgeFun] at hEq
  · simp [sharpEdgeFun] at hEq
  · simp only [sharpEdgeFun, Prod.mk.injEq, Sum.inr.injEq] at hEq
    exact congrArg some hEq.1.1

private def sharpEdge (k m q : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m) (x : ZMod q) :
    Finset (SharpV k q) :=
  Finset.univ.map ⟨sharpEdgeFun k m q u v s x, sharpEdgeFun_injective k m q u v s x⟩

private lemma card_sharpEdge {k : ℕ} (hk : 3 ≤ k) (m q : ℕ) (u : Fin 3) (v : Fin 5)
    (s : Fin m) (x : ZMod q) : #(sharpEdge k m q u v s x) = k := by
  rw [sharpEdge, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  omega

private lemma mem_sharpEdge_inl {k m q : ℕ} {u u' : Fin 3} {v : Fin 5} {s : Fin m}
    {x y : ZMod q} :
    (Sum.inl u', y) ∈ sharpEdge k m q u v s x ↔ u' = u ∧ y = x := by
  rw [sharpEdge, Finset.mem_map]
  constructor
  · rintro ⟨a, _, ha⟩
    rcases a with _ | j
    · simp only [sharpEdgeFun, Function.Embedding.coeFn_mk, Prod.mk.injEq, Sum.inl.injEq] at ha
      exact ⟨ha.1.symm, ha.2.symm⟩
    · simp [sharpEdgeFun] at ha
  · rintro ⟨rfl, rfl⟩
    exact ⟨none, Finset.mem_univ _, rfl⟩

private lemma mem_sharpEdge_inr {k m q : ℕ} {u : Fin 3} {v v' : Fin 5} {s : Fin m}
    {j : Fin (k - 1)} {x y : ZMod q} :
    (Sum.inr (j, v'), y) ∈ sharpEdge k m q u v s x ↔
      v' = v ∧ y = x + ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u v s : ℕ) : ZMod q) := by
  rw [sharpEdge, Finset.mem_map]
  constructor
  · rintro ⟨a, _, ha⟩
    rcases a with _ | j'
    · simp [sharpEdgeFun] at ha
    · simp only [sharpEdgeFun, Function.Embedding.coeFn_mk, Prod.mk.injEq, Sum.inr.injEq,
        Prod.mk.injEq] at ha
      rcases ha with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨some j, Finset.mem_univ _, rfl⟩

private lemma sharpEdge_injective {k m q : ℕ} (hk : 3 ≤ k) (hq : max k (15 * m + 1) ≤ q) :
    Function.Injective
      (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨u₁, v₁, s₁, x₁⟩ ⟨u₂, v₂, s₂, x₂⟩ hEq
  dsimp only at hEq
  have hinl : (Sum.inl u₁, x₁) ∈ sharpEdge k m q u₂ v₂ s₂ x₂ :=
    hEq ▸ mem_sharpEdge_inl.mpr ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp hinl
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  have hinr : (Sum.inr (j₀, v₁),
      x₁ + ((j₀.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q)) ∈
      sharpEdge k m q u₁ v₂ s₂ x₁ :=
    hEq ▸ mem_sharpEdge_inr.mpr ⟨rfl, rfl⟩
  obtain ⟨rfl, hy⟩ := mem_sharpEdge_inr.mp hinr
  have hcoeff_mod : (sharpCoeff m u₁ v₁ s₁ : ZMod q) = (sharpCoeff m u₁ v₁ s₂ : ZMod q) := by
    simpa [j₀] using add_left_cancel hy
  obtain ⟨_, _, rfl⟩ := eq_of_sharpCoeff_zmod_eq ((le_max_right _ _).trans hq) hcoeff_mod
  rfl

private def sharpHypergraph (k m q : ℕ) [NeZero q] (hk : 3 ≤ k) :
    UniformHypergraph k (SharpV k q) where
  edges := (Finset.univ : Finset (Fin 3 × Fin 5 × Fin m × ZMod q)).image
    fun p ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact card_sharpEdge hk m q p.1 p.2.1 p.2.2.1 p.2.2.2

private lemma mem_edges_sharpHypergraph_iff {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    {e : Finset (SharpV k q)} :
    e ∈ (sharpHypergraph k m q hk).edges ↔
      ∃ (u : Fin 3) (v : Fin 5) (s : Fin m) (x : ZMod q), sharpEdge k m q u v s x = e := by
  simp [sharpHypergraph]

private lemma sharpHypergraph_eq_of_inl_inr {k m q : ℕ} (hq_prime : Nat.Prime q)
    (hkq : k ≤ q) (hmq : 15 * m + 1 ≤ q) {u₁ u₂ : Fin 3} {v₁ v₂ : Fin 5} {s₁ s₂ : Fin m}
    {x₁ x₂ : ZMod q} {a : Fin 3} {y₁ y₂ : ZMod q} {j : Fin (k - 1)} {b : Fin 5}
    (h1a : (Sum.inl a, y₁) ∈ sharpEdge k m q u₁ v₁ s₁ x₁)
    (h1b : (Sum.inl a, y₁) ∈ sharpEdge k m q u₂ v₂ s₂ x₂)
    (h2a : (Sum.inr (j, b), y₂) ∈ sharpEdge k m q u₁ v₁ s₁ x₁)
    (h2b : (Sum.inr (j, b), y₂) ∈ sharpEdge k m q u₂ v₂ s₂ x₂) :
    sharpEdge k m q u₁ v₁ s₁ x₁ = sharpEdge k m q u₂ v₂ s₂ x₂ := by
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp h1a
  obtain ⟨hu, hx⟩ := mem_sharpEdge_inl.mp h1b
  subst hu; subst hx
  obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inr.mp h2a
  obtain ⟨hv, hy⟩ := mem_sharpEdge_inr.mp h2b
  subst hv
  have hmul : ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m a b s₁ : ℕ) : ZMod q) =
      ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m a b s₂ : ℕ) : ZMod q) := add_left_cancel hy
  have hj_ne : ((j.1 + 1 : ℕ) : ZMod q) ≠ 0 := fun h0 ↦ by
    have h0' : ((j.1 + 1 : ℕ) : ZMod q) = ((0 : ℕ) : ZMod q) := by simpa using h0
    have h0'' := sharp_natCast_zmod_injOn ((by omega : j.1 + 1 < k).trans_le hkq) hq_prime.pos h0'
    omega
  obtain ⟨_, _, rfl⟩ := eq_of_sharpCoeff_zmod_eq hmq (mul_left_cancel₀ hj_ne hmul)
  rfl

private lemma isLinear_sharpHypergraph {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    (hq_prime : Nat.Prime q) (hq : max k (15 * m + 1) ≤ q) :
    (sharpHypergraph k m q hk).IsLinear := by
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  have hkq : k ≤ q := (le_max_left _ _).trans hq
  have hmq : 15 * m + 1 ≤ q := (le_max_right _ _).trans hq
  rw [isLinear_iff]
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨u₁, v₁, s₁, x₁, rfl⟩ := (mem_edges_sharpHypergraph_iff hk).mp he₁
  obtain ⟨u₂, v₂, s₂, x₂, rfl⟩ := (mem_edges_sharpHypergraph_iff hk).mp he₂
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [Finset.mem_inter] at hw₁ hw₂
  rcases w₁ with ⟨p₁, y₁⟩; rcases w₂ with ⟨p₂, y₂⟩
  rcases p₁ with a₁ | ⟨j₁, b₁⟩ <;> rcases p₂ with a₂ | ⟨j₂, b₂⟩
  · obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp hw₁.1
    obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp hw₂.1
    rfl
  · exact absurd (sharpHypergraph_eq_of_inl_inr hq_prime hkq hmq
      hw₁.1 hw₁.2 hw₂.1 hw₂.2) hne
  · exact absurd (sharpHypergraph_eq_of_inl_inr hq_prime hkq hmq
      hw₂.1 hw₂.2 hw₁.1 hw₁.2) hne
  · obtain ⟨hb₁, rfl⟩ := mem_sharpEdge_inr.mp hw₁.1
    obtain ⟨_, hy1⟩ := mem_sharpEdge_inr.mp hw₁.2
    obtain ⟨hb₃, rfl⟩ := mem_sharpEdge_inr.mp hw₂.1
    obtain ⟨_, hy2⟩ := mem_sharpEdge_inr.mp hw₂.2
    by_cases hj : j₁ = j₂
    · rw [hj, hb₁, hb₃]
    · have hj_ne : ((j₁.1 + 1 : ℕ) : ZMod q) - ((j₂.1 + 1 : ℕ) : ZMod q) ≠ 0 := fun h0 ↦ by
        have heq := sharp_natCast_zmod_injOn ((by omega : j₁.1 + 1 < k).trans_le hkq)
          ((by omega : j₂.1 + 1 < k).trans_le hkq) (sub_eq_zero.mp h0)
        exact hj (Fin.ext (by omega))
      have hmul : (((j₁.1 + 1 : ℕ) : ZMod q) - ((j₂.1 + 1 : ℕ) : ZMod q)) *
          (((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q) -
            ((sharpCoeff m u₂ v₂ s₂ : ℕ) : ZMod q)) = 0 := by
        calc (((j₁.1 + 1 : ℕ) : ZMod q) - ((j₂.1 + 1 : ℕ) : ZMod q)) *
              (((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q) - ((sharpCoeff m u₂ v₂ s₂ : ℕ) : ZMod q))
            = (x₁ + ((j₁.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q) -
                (x₂ + ((j₁.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u₂ v₂ s₂ : ℕ) : ZMod q))) -
              (x₁ + ((j₂.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q) -
                (x₂ + ((j₂.1 + 1 : ℕ) : ZMod q) *
                  ((sharpCoeff m u₂ v₂ s₂ : ℕ) : ZMod q))) := by ring
          _ = 0 := by rw [hy1, hy2, sub_self, sub_self, sub_zero]
      have hcoeff_mod : (sharpCoeff m u₁ v₁ s₁ : ZMod q) = (sharpCoeff m u₂ v₂ s₂ : ZMod q) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hj_ne)
      obtain ⟨rfl, rfl, rfl⟩ := eq_of_sharpCoeff_zmod_eq hmq hcoeff_mod
      have hx : x₁ = x₂ := add_right_cancel hy1
      subst hx
      exact (hne rfl).elim

private lemma degree_sharpHypergraph_inl {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    (hq : max k (15 * m + 1) ≤ q) (u : Fin 3) (x : ZMod q) :
    (sharpHypergraph k m q hk).degree (Sum.inl u, x) = 5 * m := by
  let f : Fin 5 × Fin m → Finset (SharpV k q) := fun p ↦ sharpEdge k m q u p.1 p.2 x
  have hfinj : Function.Injective f := fun p₁ p₂ hEq ↦ by
    change (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (u, p₁.1, p₁.2, x) =
      (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (u, p₂.1, p₂.2, x) at hEq
    have h := sharpEdge_injective hk hq hEq
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  have hinc : (sharpHypergraph k m q hk).incEdges (Sum.inl u, x) = Finset.univ.image f := by
    ext e
    simp only [mem_incEdges_iff, mem_edges_sharpHypergraph_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u', v', s', x', rfl⟩, hin⟩
      obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp hin
      exact ⟨(v', s'), rfl⟩
    · rintro ⟨⟨v', s'⟩, rfl⟩
      exact ⟨⟨u, v', s', x, rfl⟩, mem_sharpEdge_inl.mpr ⟨rfl, rfl⟩⟩
  rw [degree_def, hinc, Finset.card_image_of_injective _ hfinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma degree_sharpHypergraph_inr {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    (hq : max k (15 * m + 1) ≤ q) (j : Fin (k - 1)) (v : Fin 5) (y : ZMod q) :
    (sharpHypergraph k m q hk).degree (Sum.inr (j, v), y) = 3 * m := by
  let f : Fin 3 × Fin m → Finset (SharpV k q) := fun p ↦
    sharpEdge k m q p.1 v p.2
      (y - ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m p.1 v p.2 : ℕ) : ZMod q))
  have hfinj : Function.Injective f := fun p₁ p₂ hEq ↦ by
    change (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (p₁.1, v, p₁.2, _) =
      (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (p₂.1, v, p₂.2, _) at hEq
    have h := sharpEdge_injective hk hq hEq
    exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  have hinc : (sharpHypergraph k m q hk).incEdges (Sum.inr (j, v), y) = Finset.univ.image f := by
    ext e
    simp only [mem_incEdges_iff, mem_edges_sharpHypergraph_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u', v', s', x', rfl⟩, hin⟩
      obtain ⟨rfl, hy⟩ := mem_sharpEdge_inr.mp hin
      exact ⟨(u', s'), by dsimp only [f]; rw [← eq_sub_of_add_eq hy.symm]⟩
    · rintro ⟨⟨u', s'⟩, rfl⟩
      exact ⟨⟨u', v, s', _, rfl⟩, mem_sharpEdge_inr.mpr ⟨rfl, by ring⟩⟩
  rw [degree_def, hinc, Finset.card_image_of_injective _ hfinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma matching_card_le_sharpHypergraph {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    {M : Finset (Finset (SharpV k q))} (hM : M ⊆ (sharpHypergraph k m q hk).edges)
    (hdisj : (M : Set (Finset (SharpV k q))).PairwiseDisjoint id) : #M ≤ 3 * q := by
  let S : Finset (SharpV k q) :=
    (Finset.univ : Finset (Fin 3 × ZMod q)).image fun p ↦ (Sum.inl p.1, p.2)
  have hS_inj : Function.Injective (fun p : Fin 3 × ZMod q ↦ ((Sum.inl p.1, p.2) : SharpV k q)) :=
    fun _ _ h ↦ Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hS_card : #S = 3 * q := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card q]
  have hmeet : ∀ e ∈ M, 1 ≤ #(e ∩ S) := fun e he ↦ by
    obtain ⟨u, v, s, x, rfl⟩ := (mem_edges_sharpHypergraph_iff hk).mp (hM he)
    exact Finset.card_pos.mpr ⟨(Sum.inl u, x), Finset.mem_inter.mpr
      ⟨mem_sharpEdge_inl.mpr ⟨rfl, rfl⟩,
        Finset.mem_image.mpr ⟨(u, x), Finset.mem_univ _, rfl⟩⟩⟩
  have hdisj_inter : (M : Set (Finset (SharpV k q))).PairwiseDisjoint (fun e ↦ e ∩ S) :=
    fun _ he₁ _ he₂ hne ↦ (hdisj he₁ he₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  calc #M = ∑ _e ∈ M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ e ∈ M, #(e ∩ S) := Finset.sum_le_sum hmeet
    _ = #(M.biUnion fun e ↦ e ∩ S) := (Finset.card_biUnion hdisj_inter).symm
    _ ≤ #S := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    _ = 3 * q := hS_card

private lemma exists_large_mul_four_for_sharpness {k : ℕ} (hk : 3 ≤ k) {A θ : ℝ} (hA : 0 ≤ A)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (a₀ : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧
      let a : ℝ := 4 * (m : ℝ)
      let B : ℝ := a ^ (((k : ℝ) - 1)⁻¹)
      a₀ ≤ a ∧ 3 ≤ a ∧ 1 ≤ B ∧ ¬ B * (1 / 4 : ℝ) ≤ 1 ∧
        B ^ (-1 + θ) * (Real.log a) ^ A < 1 / 5 := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let δ : ℝ := (1 - θ) / ((k : ℝ) - 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hθ₁) hk1
  let α : ℝ := δ / (2 * (A + 1))
  have hα : 0 < α := div_pos hδ (by positivity)
  let C : ℝ := α⁻¹ ^ A
  have hC : 0 < C := Real.rpow_pos_of_pos (inv_pos.mpr hα) A
  let R : ℝ := max a₀ (max ((4 : ℝ) ^ k) (max 3 ((5 * C + 1) ^ (2 / δ))))
  obtain ⟨m, hmR⟩ := exists_nat_gt (R / 4)
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have h3le : 3 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [hm_zero, Nat.cast_zero] at hmR
    linarith
  refine ⟨m, hm1, ?_⟩
  dsimp only
  set a : ℝ := 4 * (m : ℝ)
  set B : ℝ := a ^ (((k : ℝ) - 1)⁻¹)
  have ha_ge_R : R ≤ a := by linarith
  have ha0 : a₀ ≤ a := (le_max_left _ _).trans ha_ge_R
  have ha_4k : (4 : ℝ) ^ k ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha_ge_R)
  have ha3 : 3 ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha_ge_R))
  have ha_pos : 0 < a := by linarith
  have ha_gt_4k1 : (4 : ℝ) ^ (k - 1) < a := by
    have h4pow : (4 : ℝ) ^ (k - 1) < (4 : ℝ) ^ k := by
      have : k = (k - 1) + 1 := by omega
      nth_rw 2 [this]; rw [pow_succ]; linarith [show (0 : ℝ) < (4 : ℝ) ^ (k - 1) by positivity]
    exact h4pow.trans_le ha_4k
  have hB_gt_4 : 4 < B := by
    have h4_eq : ((4 : ℝ) ^ (k - 1)) ^ (((k : ℝ) - 1)⁻¹) = 4 := by
      have hcast : ((4 : ℝ) ^ (k - 1)) = (4 : ℝ) ^ ((k : ℝ) - 1) := by
        rw [← Real.rpow_natCast (4 : ℝ) (k - 1), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hk1.ne', Real.rpow_one]
    exact h4_eq ▸ Real.rpow_lt_rpow (by positivity) ha_gt_4k1 (inv_pos.mpr hk1)
  have ha_gt_pow : (5 * C) ^ (2 / δ) < a := by
    have hlt := Real.rpow_lt_rpow (by positivity) (by linarith : 5 * C < 5 * C + 1)
      (div_pos zero_lt_two hδ)
    exact hlt.trans_le
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha_ge_R)
  have ha_rpow_gt : 5 * C < a ^ (δ / 2) := by
    have h1 := Real.rpow_lt_rpow (by positivity) ha_gt_pow (half_pos hδ)
    have hexp_eq : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
    rwa [← Real.rpow_mul (by positivity), hexp_eq, Real.rpow_one] at h1
  have hlog_le : Real.log a ≤ α⁻¹ * a ^ α := by
    have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha_pos α)
    rw [Real.log_rpow ha_pos] at h0
    have h1 : α * Real.log a ≤ a ^ α := by linarith
    calc Real.log a = α⁻¹ * (α * Real.log a) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      _ ≤ α⁻¹ * a ^ α := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hα).le
  have hlog_pow : (Real.log a) ^ A ≤ C * a ^ (α * A) := by
    have hlog_nonneg : 0 ≤ Real.log a := zero_le_one.trans (one_le_log_of_three_le ha3)
    calc (Real.log a) ^ A ≤ (α⁻¹ * a ^ α) ^ A := Real.rpow_le_rpow hlog_nonneg hlog_le hA
      _ = α⁻¹ ^ A * (a ^ α) ^ A := Real.mul_rpow (inv_pos.mpr hα).le (Real.rpow_nonneg ha_pos.le α)
      _ = C * a ^ (α * A) := by rw [← Real.rpow_mul ha_pos.le]
  have hB_exp : B ^ (-1 + θ) = a ^ (-δ) := by
    dsimp only [B, δ]; rw [← Real.rpow_mul ha_pos.le]; congr 1; ring
  have hexp_le : α * A - δ ≤ -(δ / 2) := by
    have hmul : α * A ≤ α * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
    have hhalf : α * (A + 1) = δ / 2 := by
      dsimp only [α]
      have hne : A + 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith
  have hbound : B ^ (-1 + θ) * (Real.log a) ^ A < 1 / 5 := by
    calc B ^ (-1 + θ) * (Real.log a) ^ A
        = a ^ (-δ) * (Real.log a) ^ A := by rw [hB_exp]
      _ ≤ a ^ (-δ) * (C * a ^ (α * A)) :=
          mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg ha_pos.le _)
      _ = C * a ^ (α * A - δ) := by
          rw [mul_left_comm, ← Real.rpow_add ha_pos, sub_eq_add_neg, add_comm]
      _ ≤ C * a ^ (-(δ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le) hC.le
      _ = C / a ^ (δ / 2) := by rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv]
      _ < C / (5 * C) := div_lt_div_of_pos_left hC (by positivity) ha_rpow_gt
      _ = 1 / 5 := by have hCne : C ≠ 0 := hC.ne'; field_simp [hCne]
  exact ⟨ha0, ha3, by linarith, by linarith, hbound⟩

/-- **Sharpness counterexample without the `B * ε ≤ 1` hypothesis**: for every `k ≥ 3`, `A ≥ 0`,
`0 < θ < 1`, and `a₀ : ℝ`, taking `ε = 1 / 4` and `B = a ^ ((k - 1)⁻¹)`, there exist `a ≥ a₀`,
`n ≥ 1`, and a linear `k`-uniform hypergraph `H` on `Fin n` that is `(n, a, ε)`-regular with
`1 ≤ B ≤ a ^ ((k - 1)⁻¹)` (while `B * ε ≤ 1` fails), such that every matching `M ⊆ H.edges`
leaves strictly more than `n * B ^ (-1 + θ) * (Real.log a) ^ A` vertices uncovered. -/
theorem gouldKelly_sharpness_without_eps_bound {k : ℕ} (hk : 3 ≤ k)
    {A θ : ℝ} (hA : 0 ≤ A) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (a₀ : ℝ) :
    ∃ (a ε B : ℝ),
      0 < ε ∧ ε < 1 ∧ a₀ ≤ a ∧ 1 ≤ B ∧ B ≤ a ^ (((k : ℝ) - 1)⁻¹) ∧ ¬ B * ε ≤ 1 ∧
        ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
          1 ≤ n ∧ H.IsLinear ∧
            (∀ v : Fin n, (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) ∧
            ∀ M : Finset (Finset (Fin n)),
              M ⊆ H.edges → (M : Set (Finset (Fin n))).PairwiseDisjoint id →
                (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A < ((n : ℝ) - (k : ℝ) * (#M : ℝ)) := by
  obtain ⟨m, hm, ha₀, _, hB1, hBeps, hbound⟩ :=
    exists_large_mul_four_for_sharpness hk hA hθ₀ hθ₁ a₀
  obtain ⟨q, hq, hq_prime⟩ := Nat.exists_infinite_primes (max k (15 * m + 1))
  have hq_ne : NeZero q := ⟨hq_prime.ne_zero⟩
  let H₀ : UniformHypergraph k (SharpV k q) := sharpHypergraph k m q hk
  let n : ℕ := Fintype.card (SharpV k q)
  let φ : SharpV k q ≃ Fin n := Fintype.equivFin (SharpV k q)
  let H : UniformHypergraph k (Fin n) := H₀.mapEquiv φ
  have hn_eq : n = (3 + 5 * (k - 1)) * q := by
    simp only [n, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ZMod.card q]
    ring_nf
  have hn_pos : 1 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_pos (by omega) hq_prime.pos
  have hlin : H.IsLinear := (isLinear_sharpHypergraph hk hq_prime hq).mapEquiv φ
  have hdeg : ∀ v : Fin n,
      (1 - (1 / 4 : ℝ)) * (4 * (m : ℝ)) ≤ (H.degree v : ℝ) ∧
        (H.degree v : ℝ) ≤ (1 + (1 / 4 : ℝ)) * (4 * (m : ℝ)) := fun v ↦ by
    have hdeg_eq := (H₀.isoMapEquiv φ).degree_eq (φ.symm v)
    simp only [isoMapEquiv_apply, Equiv.apply_symm_apply] at hdeg_eq
    rw [hdeg_eq]
    rcases φ.symm v with ⟨p, y⟩
    rcases p with u | ⟨j, v'⟩
    · rw [degree_sharpHypergraph_inl hk hq u y]; push_cast; constructor <;> linarith
    · rw [degree_sharpHypergraph_inr hk hq j v' y]; push_cast; constructor <;> linarith
  refine ⟨4 * (m : ℝ), 1 / 4, (4 * (m : ℝ)) ^ (((k : ℝ) - 1)⁻¹), by norm_num, by norm_num,
    ha₀, hB1, le_rfl, hBeps, n, H, hn_pos, hlin, hdeg, ?_⟩
  intro M hM hdisj
  let emb : Finset (Fin n) ↪ Finset (SharpV k q) :=
    (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding
  let M₀ : Finset (Finset (SharpV k q)) := M.map emb
  have hM₀ : M₀ ⊆ H₀.edges := fun e he ↦ by
    rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
    exact mem_mapEquiv_edges_iff.mp (hM hf)
  have hM₀_disj : (M₀ : Set (Finset (SharpV k q))).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨f₂, hf₂, rfl⟩
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    dsimp only [id, emb] at hu₁ hu₂
    rcases Finset.mem_map.mp hu₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_map.mp hu₂ with ⟨v₂, hv₂, hv₂_eq⟩
    obtain rfl := φ.symm.injective hv₂_eq
    exact Finset.disjoint_left.mp (hdisj hf₁ hf₂ fun hEq ↦ hne (congrArg emb hEq)) hv₁ hv₂
  have hM_le : #M ≤ 3 * q := by
    simpa [M₀, Finset.card_map] using matching_card_le_sharpHypergraph hk hM₀ hM₀_disj
  let c : ℕ := #M
  have hk_mul_le : k * c ≤ k * (3 * q) := Nat.mul_le_mul_left k hM_le
  have hgap_nat : 5 * (n - k * c) ≥ n := by
    rw [hn_eq]
    have h2 : k * c ≤ 3 * k * q := by linarith
    have h3 := Nat.sub_le_sub_left h2 ((3 + 5 * (k - 1)) * q)
    calc 5 * ((3 + 5 * (k - 1)) * q - k * c)
        ≥ 5 * ((3 + 5 * (k - 1)) * q - 3 * k * q) := Nat.mul_le_mul_left 5 h3
      _ = (5 * ((3 + 5 * (k - 1)) - 3 * k)) * q := by rw [← Nat.sub_mul, mul_assoc]
      _ ≥ (3 + 5 * (k - 1)) * q := Nat.mul_le_mul_right q (by omega)
  have hgap_real : (n : ℝ) / 5 ≤ (n : ℝ) - (k : ℝ) * (#M : ℝ) := by
    have hle_n : k * #M ≤ n := by
      change k * c ≤ n; rw [hn_eq]
      exact hk_mul_le.trans (by nlinarith [show 3 * k ≤ 3 + 5 * (k - 1) by omega])
    have hcast : ((5 * (n - k * c) : ℕ) : ℝ) ≥ (n : ℝ) := by exact_mod_cast hgap_nat
    change ((5 * (n - k * #M) : ℕ) : ℝ) ≥ (n : ℝ) at hcast
    rw [Nat.cast_mul, Nat.cast_sub hle_n, Nat.cast_mul] at hcast
    push_cast at hcast; linarith
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  calc (n : ℝ) * ((4 * (m : ℝ)) ^ (((k : ℝ) - 1)⁻¹)) ^ (-1 + θ) * (Real.log (4 * (m : ℝ))) ^ A
      = (n : ℝ) * (((4 * (m : ℝ)) ^ (((k : ℝ) - 1)⁻¹)) ^ (-1 + θ) *
          (Real.log (4 * (m : ℝ))) ^ A) := by ring
    _ < (n : ℝ) * (1 / 5 : ℝ) := mul_lt_mul_of_pos_left hbound hn_real_pos
    _ = (n : ℝ) / 5 := by ring
    _ ≤ (n : ℝ) - (k : ℝ) * (#M : ℝ) := hgap_real

end Sharpness

/-! ### 3. Gould--Kelly Theorem (`megatheorem`) and Ergonomic Corollaries -/

section GouldKellyTheorem

/-- **Gould--Kelly near-perfect-matching hypothesis** (Gould and Kelly 2025, `arXiv:2511.11375`,
Theorem 1.4, linear specialization): explicit `Prop` hypothesis for uniformity `k` asserting that
when `3 ≤ k`, there exist `A ≥ 1` and `θ₀ ∈ (0, 1)` such that for every `θ ∈ (0, θ₀)` there is a
degree threshold `a₀ ≥ 10` (independent of `n`) such that any `(n, a, ε)`-regular linear
`k`-uniform hypergraph on `Fin n` with `a ≥ a₀`, `1 ≤ B ≤ a ^ (1 / (k - 1))`, and `B * ε ≤ 1`
admits a matching leaving at most `n * B ^ (-1 + θ) * (log a) ^ A` vertices uncovered. -/
def GouldKellyNearPerfectMatchingHypothesis (k : ℕ) : Prop :=
  3 ≤ k →
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {n : ℕ} (H : UniformHypergraph k (Fin n)),
                H.IsLinear →
                (∀ v : Fin n,
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Finset (Finset (Fin n)),
                  M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                    ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                      (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A

/-- Unfolding characterization of `GouldKellyNearPerfectMatchingHypothesis`. -/
@[simp]
theorem gouldKellyNearPerfectMatchingHypothesis_zero :
    GouldKellyNearPerfectMatchingHypothesis 0 := fun h ↦ absurd h (by omega)

/-- Universe-polymorphic Gould--Kelly near-perfect-matching consequence under `hGK`. -/
theorem gouldKelly_nearPerfectMatching_fintype.{u} (k : ℕ) (hk : 3 ≤ k)
    (hGK : GouldKellyNearPerfectMatchingHypothesis k) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
                H.IsLinear →
                (∀ v : V,
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Finset (Finset V),
                  M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
                    ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (#(Finset.univ \ M.biUnion id) : ℝ) ≤
                      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (Fintype.card V : ℝ) / (k : ℝ) ≤
                      (#M : ℝ) := by
  obtain ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, hgk⟩ := hGK hk
  refine ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, fun θ hθ_pos hθ_lt ↦ ?_⟩
  obtain ⟨a₀, ha₀, hgkθ⟩ := hgk θ hθ_pos hθ_lt
  refine ⟨a₀, ha₀, fun a ε B ha hε hB hBa hBε {V} _ _ H hlin hdeg ↦ ?_⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : UniformHypergraph k (Fin (Fintype.card V)) := H.mapEquiv φ
  have hlin' : H'.IsLinear := hlin.mapEquiv φ
  have hdeg' : ∀ u : Fin (Fintype.card V),
      (1 - ε) * a ≤ (H'.degree u : ℝ) ∧ (H'.degree u : ℝ) ≤ (1 + ε) * a := fun u ↦ by
    have hEq := (H.isoMapEquiv φ).degree_eq (φ.symm u)
    simp only [isoMapEquiv_apply, Equiv.apply_symm_apply] at hEq
    change (1 - ε) * a ≤ (H'.degree u : ℝ) ∧ (H'.degree u : ℝ) ≤ (1 + ε) * a
    rw [hEq]
    exact hdeg (φ.symm u)
  obtain ⟨M', hM', hdisj', hbound⟩ := hgkθ a ε B ha hε hB hBa hBε H' hlin' hdeg'
  let emb : Finset (Fin (Fintype.card V)) ↪ Finset V :=
    (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding
  let M : Finset (Finset V) := M'.map emb
  have hM : M ⊆ H.edges := fun e he ↦ by
    rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
    exact mem_mapEquiv_edges_iff.mp (hM' hf)
  have hdisj : (M : Set (Finset V)).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨f₂, hf₂, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    dsimp only [id, emb] at hv₁ hv₂
    rcases Finset.mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
    obtain rfl := φ.symm.injective hu₂_eq
    exact Finset.disjoint_left.mp (hdisj' hf₁ hf₂ fun hEq ↦ hne (congrArg emb hEq)) hu₁ hu₂
  have hcardM : #M = #M' := Finset.card_map emb
  have hmain : ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
    rw [hcardM]
    exact hbound
  have hsdiff_eq : (#(Finset.univ \ M.biUnion id) : ℝ) =
      (Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ) := by
    rw [card_sdiff_biUnion_of_pairwiseDisjoint hM hdisj]
    have hle := mul_card_le_card_of_pairwiseDisjoint hM hdisj
    rw [Nat.cast_sub hle, Nat.cast_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlower :
      (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (Fintype.card V : ℝ) / (k : ℝ) ≤ (#M : ℝ) := by
    rw [div_le_iff₀ hkpos, mul_comm (#M : ℝ) (k : ℝ)]
    linarith
  exact ⟨M, hM, hdisj, hmain, hsdiff_eq ▸ hmain, hlower⟩

end GouldKellyTheorem

end TauCeti.UniformHypergraph

namespace Hypergraph

section GouldKellyCorollaries

/-- Universe-polymorphic Gould--Kelly near-perfect-matching theorem for set-based
`Hypergraph V` with finite vertex set `V(H).Finite`, `k`-uniformity `H.IsUniform k` (`k ≥ 3`),
linearity `H.IsLinear`, and `(1 ± ε)a`-degree-regularity on `V(H)`. -/
theorem gouldKelly_nearPerfectMatching.{u} (k : ℕ) (hk : 3 ≤ k)
    (hGK : TauCeti.UniformHypergraph.GouldKellyNearPerfectMatchingHypothesis k) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {V : Type u} (H : Hypergraph V),
                V(H).Finite → H.IsUniform k → H.IsLinear →
                (∀ v ∈ V(H),
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Set (Set V),
                  M ⊆ E(H) ∧ M.Pairwise Disjoint ∧
                    ((V(H).ncard : ℝ) - (k : ℝ) * (M.ncard : ℝ)) ≤
                      (V(H).ncard : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    ((V(H) \ ⋃₀ M).ncard : ℝ) ≤
                      (V(H).ncard : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (V(H).ncard : ℝ) / (k : ℝ) ≤
                      (M.ncard : ℝ) := by
  obtain ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, hgk⟩ :=
    TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching_fintype.{u} k hk hGK
  refine ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, fun θ hθ_pos hθ_lt ↦ ?_⟩
  obtain ⟨a₀, ha₀, hgkθ⟩ := hgk θ hθ_pos hθ_lt
  refine ⟨a₀, ha₀, fun a ε B ha hε hB hBa hBε {V} H hV hu hlin hdeg ↦ ?_⟩
  classical
  have hfinU : Finite ↥V(H) := hV.to_subtype
  let _ : Fintype ↥V(H) := Fintype.ofFinite ↥V(H)
  let liftSet : Finset ↥V(H) → Set V := fun s ↦ Subtype.val '' (s : Set ↥V(H))
  have hlift_inj : Function.Injective liftSet := fun s₁ s₂ hEq ↦
    Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective hEq)
  let H₀ : TauCeti.UniformHypergraph k ↥V(H) :=
    { edges := Finset.univ.filter fun s : Finset ↥V(H) ↦ liftSet s ∈ E(H)
      edge_card := fun s hs ↦ by
        have hsE : liftSet s ∈ E(H) := (Finset.mem_filter.mp hs).2
        rw [← hu.ncard_eq hsE, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_coe_finset] }
  have hH₀_lin : H₀.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff]
    intro s₁ hs₁ s₂ hs₂ hne
    have he₁ : liftSet s₁ ∈ E(H) := (Finset.mem_filter.mp hs₁).2
    have he₂ : liftSet s₂ ∈ E(H) := (Finset.mem_filter.mp hs₂).2
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_inter] at hx hy
    have hsub := hlin.inter_subsingleton he₁ he₂ (fun hEq ↦ hne (hlift_inj hEq))
    have hxy := hsub
      ⟨Set.mem_image_of_mem Subtype.val hx.1, Set.mem_image_of_mem Subtype.val hx.2⟩
      ⟨Set.mem_image_of_mem Subtype.val hy.1, Set.mem_image_of_mem Subtype.val hy.2⟩
    exact Subtype.ext hxy
  have hH₀_deg : ∀ v : ↥V(H),
      (1 - ε) * a ≤ (H₀.degree v : ℝ) ∧ (H₀.degree v : ℝ) ≤ (1 + ε) * a := fun v ↦ by
    have himg : H.incEdges v.1 = liftSet '' (H₀.incEdges v : Set (Finset ↥V(H))) := by
      ext e
      simp only [mem_incEdges_iff, Set.mem_image, Finset.mem_coe,
        TauCeti.UniformHypergraph.mem_incEdges_iff, H₀, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨he, hv⟩
        let s : Finset ↥V(H) := (Set.toFinite (Subtype.val ⁻¹' e)).toFinset
        have hs_lift : liftSet s = e := by
          ext x; dsimp only [s]
          simp only [liftSet, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
            Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨H.mem_vertexSet_of_mem_edgeSet he hx, hx⟩⟩
        refine ⟨s, ⟨hs_lift.symm ▸ he, ?_⟩, hs_lift⟩
        dsimp only [s]; simp only [Set.Finite.mem_toFinset, Set.mem_preimage]; exact hv
      · rintro ⟨s, ⟨hsE, hvs⟩, rfl⟩
        exact ⟨hsE, Set.mem_image_of_mem Subtype.val hvs⟩
    have hdeg_eq : H.degree v.1 = H₀.degree v := by
      rw [degree_def, himg, Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset,
        TauCeti.UniformHypergraph.degree_def]
    rw [← hdeg_eq]; exact hdeg v.1 v.2
  obtain ⟨M₀, hM₀, hdisj₀, hmain₀, hsdiff₀, hlower₀⟩ :=
    hgkθ a ε B ha hε hB hBa hBε H₀ hH₀_lin hH₀_deg
  have hcardV : Fintype.card ↥V(H) = V(H).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let M : Set (Set V) := liftSet '' (M₀ : Set (Finset ↥V(H)))
  have hM : M ⊆ E(H) := by rintro e ⟨s, hs, rfl⟩; exact (Finset.mem_filter.mp (hM₀ hs)).2
  have hdisj : M.Pairwise Disjoint := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun x ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ ↦ ?_
    obtain rfl := Subtype.ext (h₁.trans h₂.symm)
    exact Finset.disjoint_left.mp (hdisj₀ hs₁ hs₂ fun hEq ↦ hne (congrArg liftSet hEq)) hv₁ hv₂
  have hM_card : M.ncard = #M₀ := by
    rw [Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset]
  have hsdiff_set : V(H) \ ⋃₀ M = liftSet (Finset.univ \ M₀.biUnion id) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_sUnion, liftSet, Set.mem_image, Finset.mem_coe,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, id_eq, true_and, not_exists,
      not_and, M]
    constructor
    · rintro ⟨hxV, hnot⟩
      exact ⟨⟨x, hxV⟩, fun s hs hxs ↦ hnot (liftSet s) ⟨s, hs, rfl⟩ ⟨⟨x, hxV⟩, hxs, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hyV⟩, hnot, rfl⟩
      refine ⟨hyV, ?_⟩
      rintro _ ⟨s, hs, rfl⟩ ⟨⟨z, hzV⟩, hzs, hzy⟩
      obtain rfl : z = y := hzy
      exact hnot s hs (by convert hzs)
  have hsdiff_card : (V(H) \ ⋃₀ M).ncard = #(Finset.univ \ M₀.biUnion id) := by
    rw [hsdiff_set, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  rw [hcardV] at hmain₀ hsdiff₀ hlower₀
  rw [← hM_card] at hmain₀ hlower₀
  rw [← hsdiff_card] at hsdiff₀
  exact ⟨M, hM, hdisj, hmain₀, hsdiff₀, hlower₀⟩

end GouldKellyCorollaries

end Hypergraph
