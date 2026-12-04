/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteRegularity
import Mathlib.Analysis.Complex.Exponential

/-!
# Spanning Factor Definitions, Probabilistic Helpers, and Almost-Spanning `K_k`-Tilings

Defines the permutation representation `SimpleGraph.IsSpanningCliqueFactor` /
`SimpleGraph.factorGraph` of spanning `K_k`-factors on `Fin k × Fin m`, proves elementary
probabilistic and sequential-counting helpers, and establishes the regularity-based almost-spanning
`K_k`-tiling theorem above minimum cross-degree `(1 - 1 / k + α) m`.

## Main declarations

* `SimpleGraph.IsSpanningCliqueFactor`, `SimpleGraph.factorGraph`: permutation representation of a
  spanning `K_k`-factor and its subgraph properties.
* `SimpleGraph.exists_poly_exp_lt`, `SimpleGraph.prob_markov`,
  `SimpleGraph.sum_prodDistWeight_bernoulli_pair`, `SimpleGraph.card_filter_pi_ge_pow`: reusable
  elementary probabilistic and counting helpers.
* `SimpleGraph.exists_almost_spanning_clique_tiling`: regularity + fractional-factor almost
  spanning `K_k`-tiling above `(1 - 1 / k + α) m`.
-/

namespace SimpleGraph

@[expose] public section

section FactorDef

/-- A family of permutations `π : Fin k → Equiv.Perm (Fin m)` is a spanning `K_k`-factor of
`G` on `Fin k × Fin m` if for each index `t : Fin m`, the transversal `{ (i, π i t) }` is a
clique in `G`. -/
def IsSpanningCliqueFactor {k m : ℕ} (G : SimpleGraph (Fin k × Fin m))
    (π : Fin k → Equiv.Perm (Fin m)) : Prop :=
  ∀ (t : Fin m) (i j : Fin k), i ≠ j → G.Adj (i, π i t) (j, π j t)

/-- The subgraph of `Fin k × Fin m` formed by the disjoint union of the `m` transversal
`k`-cliques `t ↦ { (i, π i t) | i : Fin k }`. -/
def factorGraph {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m)) :
    SimpleGraph (Fin k × Fin m) where
  Adj u v := u.1 ≠ v.1 ∧ (π u.1).symm u.2 = (π v.1).symm v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma factorGraph_adj {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m)) (u v : Fin k × Fin m) :
    (factorGraph π).Adj u v ↔ u.1 ≠ v.1 ∧ (π u.1).symm u.2 = (π v.1).symm v.2 := Iff.rfl

lemma factorGraph_le_iff {k m : ℕ} {G : SimpleGraph (Fin k × Fin m)}
    {π : Fin k → Equiv.Perm (Fin m)} :
    factorGraph π ≤ G ↔ IsSpanningCliqueFactor G π := by
  constructor
  · intro hle t i j hij
    exact hle ⟨hij, by simp⟩
  · intro hfac u v huv
    rcases huv with ⟨hij, hsymm⟩
    have hu : u = (u.1, π u.1 ((π u.1).symm u.2)) := by simp
    have hv : v = (v.1, π v.1 ((π u.1).symm u.2)) := by rw [hsymm]; simp
    rw [hu, hv]
    exact hfac _ u.1 v.1 hij

lemma factorGraph_crossDegree {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m))
    [DecidableRel (factorGraph π).Adj] {i j : Fin k} (hij : i ≠ j)
    {v : Fin k × Fin m} (hv : v ∈ multipartitePart k m i) :
    (factorGraph π).crossDegree (multipartitePart k m j) v = 1 := by
  have hvi : v.1 = i := mem_multipartitePart_iff.mp hv
  rw [crossDegree_def]
  have hEq : (factorGraph π).crossNeighbors (multipartitePart k m j) v =
      {(j, π j ((π i).symm v.2))} := by
    ext w
    simp only [mem_crossNeighbors_iff, mem_multipartitePart_iff, factorGraph_adj,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hwj, _, hsymm⟩
      refine Prod.ext hwj ?_
      rw [hvi, hwj] at hsymm
      rw [hsymm]
      simp
    · rintro rfl
      refine ⟨rfl, ?_, ?_⟩
      · rw [hvi]; exact hij
      · rw [hvi]; simp
  rw [hEq, Finset.card_singleton]

lemma factorGraph_hasPureCliqueDecomp {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m)) :
    (factorGraph π).HasPureCliqueDecomp k := by
  let K (t : Fin m) : Finset (Fin k × Fin m) :=
    Finset.univ.image fun i : Fin k ↦ (i, π i t)
  have hEq : factorGraph π = Finset.univ.sup (fun t : Fin m ↦ cliqueGraph (K t)) := by
    ext u v
    rw [factorGraph_adj, finsetSup_adj]
    simp only [Finset.mem_univ, true_and, cliqueGraph_adj, K, Finset.mem_image]
    constructor
    · rintro ⟨hne, hsymm⟩
      refine ⟨(π u.1).symm u.2, fun heq ↦ hne (congrArg Prod.fst heq),
        ⟨u.1, by simp⟩, ⟨v.1, by rw [hsymm]; simp⟩⟩
    · rintro ⟨t, hne, ⟨i, hi⟩, ⟨j, hj⟩⟩
      subst hi; subst hj
      refine ⟨fun hij ↦ hne (by subst hij; rfl), by simp⟩
  rw [hEq]
  refine hasPureCliqueDecomp_finsetSup Finset.univ (fun t ↦ cliqueGraph (K t)) ?_ ?_
  · intro t _
    refine hasPureCliqueDecomp_cliqueGraph ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_iff_not_adj]
    intro u v ⟨⟨_, hu1, _⟩, ⟨_, hu2, _⟩⟩
    rcases Finset.mem_image.mp hu1 with ⟨i₁, _, hi1⟩
    rcases Finset.mem_image.mp hu2 with ⟨i₂, _, hi2⟩
    have hfst : i₁ = i₂ := congrArg Prod.fst (hi1.trans hi2.symm)
    subst hfst
    have hsnd : π i₁ t₁ = π i₁ t₂ := congrArg Prod.snd (hi1.trans hi2.symm)
    exact hne ((π i₁).injective hsnd)

end FactorDef

section TilingHelpers

/-- Elementary exponential decay: `m ^ k * exp (- c * m) < ε` for all sufficiently large `m`. -/
lemma exists_poly_exp_lt (k : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (m : ℝ) ^ k * Real.exp (-c * (m : ℝ)) < ε := by
  let M : ℝ := ((k + 1).factorial : ℝ) / (c ^ (k + 1) * ε)
  refine ⟨max 1 (Nat.ceil M + 1), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hmM : M < (m : ℝ) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : Nat.ceil M + 1 ≤ m := (le_max_right _ _).trans hm
    have h3 : (Nat.ceil M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hcm_nn : 0 ≤ c * (m : ℝ) := mul_nonneg hc.le hm_pos.le
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  have hpow_le : (c * (m : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
      Real.exp (c * (m : ℝ)) := Real.pow_div_factorial_le_exp (c * (m : ℝ)) hcm_nn (k + 1)
  have hexp_pos : 0 < Real.exp (c * (m : ℝ)) := Real.exp_pos _
  have hpow_pos : 0 < (c * (m : ℝ)) ^ (k + 1) := pow_pos (mul_pos hc hm_pos) (k + 1)
  have hexp_inv : Real.exp (-c * (m : ℝ)) ≤
      ((k + 1).factorial : ℝ) / (c * (m : ℝ)) ^ (k + 1) := by
    have hneg : -c * (m : ℝ) = -(c * (m : ℝ)) := by ring
    rw [hneg, Real.exp_neg, le_div_iff₀ hpow_pos]
    have h1 := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hexp_pos.le)
    rw [inv_mul_cancel₀ hexp_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hfac_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hfac_pos.ne', one_mul] at h2
    exact h2
  have hmk_le : (m : ℝ) ^ k * Real.exp (-c * (m : ℝ)) ≤
      ((k + 1).factorial : ℝ) / (c ^ (k + 1) * (m : ℝ)) := by
    calc (m : ℝ) ^ k * Real.exp (-c * (m : ℝ))
        ≤ (m : ℝ) ^ k * (((k + 1).factorial : ℝ) / (c * (m : ℝ)) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hexp_inv (pow_nonneg hm_pos.le k)
      _ = ((k + 1).factorial : ℝ) / (c ^ (k + 1) * (m : ℝ)) := by
          rw [mul_pow, pow_succ (m : ℝ) k]
          field_simp [hm_pos.ne', (pow_pos hc (k + 1)).ne']
  have hlt : ((k + 1).factorial : ℝ) / (c ^ (k + 1) * (m : ℝ)) < ε := by
    have hden : 0 < c ^ (k + 1) * (m : ℝ) := mul_pos (pow_pos hc (k + 1)) hm_pos
    rw [div_lt_iff₀ hden]
    have hM' := (div_lt_iff₀ (mul_pos (pow_pos hc (k + 1)) hε)).mp hmM
    linarith
  exact lt_of_le_of_lt hmk_le hlt

/-- Finite Markov inequality for product distributions. -/
lemma prob_markov {M : ℕ} {α : Fin M → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i, α i → ℝ} (hw0 : ∀ i a, 0 ≤ w i a)
    (f : (∀ i, α i) → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) {T : ℝ} (hT : 0 < T)
    [DecidablePred fun ω ↦ T ≤ f ω] :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ T ≤ f ω), prodDistWeight w ω ≤
      (∑ ω, prodDistWeight w ω * f ω) / T := by
  rw [le_div_iff₀ hT, Finset.sum_mul]
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦ T ≤ f ω), prodDistWeight w ω * T
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ T ≤ f ω), prodDistWeight w ω * f ω :=
        Finset.sum_le_sum fun ω hω ↦
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (prodDistWeight_nonneg hw0 ω)
    _ ≤ ∑ ω : ∀ i, α i, prodDistWeight w ω * f ω :=
        Finset.sum_le_univ_sum_of_nonneg fun ω ↦ mul_nonneg (prodDistWeight_nonneg hw0 ω) (hf0 ω)

/-- Expectation of a pairwise Bernoulli product indicator `1_{ω i ∧ ω j}` for `i ≠ j`. -/
lemma sum_prodDistWeight_bernoulli_pair {M : ℕ} (q : Fin M → ℝ)
    {i j : Fin M} (hij : i ≠ j) :
    let w : ∀ _ : Fin M, Bool → ℝ := fun t ↦ bernoulliBoolWeight (q t)
    ∑ ω : Fin M → Bool, prodDistWeight w ω * (if ω i ∧ ω j then (1 : ℝ) else 0) =
      q i * q j := by
  intro w
  let g (t : Fin M) (b : Bool) : ℝ :=
    if t = i then (if b then q i else 0)
    else if t = j then (if b then q j else 0)
    else w t b
  have hpt : ∀ ω : Fin M → Bool,
      prodDistWeight w ω * (if ω i ∧ ω j then (1 : ℝ) else 0) =
        ∏ t : Fin M, g t (ω t) := fun ω ↦ by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    simp only [prodDistWeight_def]
    rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ w t (ω t)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun t ↦ w t (ω t)) hj_mem,
      ← Finset.mul_prod_erase Finset.univ (fun t ↦ g t (ω t)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun t ↦ g t (ω t)) hj_mem]
    have hrest : ∏ t ∈ (Finset.univ.erase i).erase j, g t (ω t) =
        ∏ t ∈ (Finset.univ.erase i).erase j, w t (ω t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        have htj : t ≠ j := (Finset.mem_erase.mp ht).1
        have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [g, hti, htj]
    rw [hrest]
    have hgi : g i (ω i) = if ω i then q i else 0 := by simp [g]
    have hgj : g j (ω j) = if ω j then q j else 0 := by simp [g, hij.symm]
    rw [hgi, hgj]
    cases ω i <;> cases ω j <;> simp [w, bernoulliBoolWeight_def]
  simp_rw [hpt]
  rw [(Fintype.prod_sum g).symm]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hrest : ∏ t ∈ (Finset.univ.erase i).erase j, ∑ b : Bool, g t b = 1 :=
    Finset.prod_eq_one fun t ht ↦ by
      have htj : t ≠ j := (Finset.mem_erase.mp ht).1
      have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have heq : (∑ b : Bool, g t b) = ∑ b : Bool, bernoulliBoolWeight (q t) b :=
        Finset.sum_congr rfl fun b _ ↦ by simp [g, hti, htj, w]
      rw [heq, sum_bernoulliBoolWeight]
  rw [hrest, mul_one]
  have hsi : ∑ b : Bool, g i b = q i := by simp [g]
  have hsj : ∑ b : Bool, g j b = q j := by simp [g, hij.symm]
  rw [hsi, hsj]

/-- Sequential extension counting lemma: if every valid prefix of length `t < n` has at least `c`
valid extensions, then there are at least `c ^ n` valid tuples of length `n`. -/
lemma card_filter_pi_ge_pow {α : Type*} [Fintype α]
    (n c : ℕ) (P : ∀ t : ℕ, (Fin t → α) → Prop) [∀ t, DecidablePred (P t)]
    (hstep : ∀ (t : ℕ), t < n → ∀ f : Fin t → α, P t f →
      c ≤ (Finset.univ.filter fun a : α ↦ P (t + 1) (Fin.snoc f a)).card)
    (h0 : P 0 Fin.elim0) :
    c ^ n ≤ (Finset.univ.filter fun f : Fin n → α ↦ P n f).card := by
  classical
  have hind : ∀ t : ℕ, t ≤ n →
      c ^ t ≤ (Finset.univ.filter fun f : Fin t → α ↦ P t f).card := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [pow_zero]
      exact Finset.card_pos.mpr ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    | succ t ih =>
      intro ht
      let S : Finset (Fin t → α) := Finset.univ.filter (P t)
      let Ext (f : Fin t → α) : Finset α := Finset.univ.filter fun a ↦ P (t + 1) (Fin.snoc f a)
      have hle_sig : (S.sigma Ext).card ≤
          (Finset.univ.filter fun g : Fin (t + 1) → α ↦ P (t + 1) g).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ Fin.snoc p.1 p.2) (fun p hp ↦ ?_)
          (fun p₁ _ p₂ _ heq ↦ ?_)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp
            (Finset.mem_sigma.mp hp).2).2⟩
        · have ha : p₁.2 = p₂.2 := by
            have := congrFun heq (Fin.last t)
            simpa using this
          have hf : p₁.1 = p₂.1 := funext fun i ↦ by
            have := congrFun heq i.castSucc
            simpa using this
          exact Sigma.ext hf (heq_of_eq ha)
      have hsig_ge : S.card * c ≤ (S.sigma Ext).card := by
        rw [Finset.card_sigma]
        calc S.card * c = ∑ _f ∈ S, c := by simp
          _ ≤ ∑ f ∈ S, (Ext f).card :=
              Finset.sum_le_sum fun f hf ↦ hstep t (by omega) f (Finset.mem_filter.mp hf).2
      calc c ^ (t + 1) = c ^ t * c := pow_succ c t
        _ ≤ S.card * c := Nat.mul_le_mul_right c (ih (by omega))
        _ ≤ (S.sigma Ext).card := hsig_ge
        _ ≤ (Finset.univ.filter fun g : Fin (t + 1) → α ↦ P (t + 1) g).card := hle_sig
  exact hind n le_rfl

/-- Real-valued lower bound on `multipartiteMinDegree` from a uniform cross-degree lower bound. -/
lemma real_le_multipartiteMinDegree_factor {k L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    (G : SimpleGraph (Fin k × Fin L)) [DecidableRel G.Adj] {c : ℝ}
    (h : ∀ i j : Fin k, i ≠ j → ∀ v ∈ multipartitePart k L i,
      c ≤ (G.crossDegree (multipartitePart k L j) v : ℝ)) :
    c ≤ (G.multipartiteMinDegree (multipartitePart k L) : ℝ) := by
  have hcs : (G.multipartiteCrossDegreeSet (multipartitePart k L)).Nonempty :=
    ⟨_, (G.mem_multipartiteCrossDegreeSet_iff (multipartitePart k L) _).mpr
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
        (⟨0, by omega⟩, ⟨0, by omega⟩), mem_multipartitePart_iff.mpr rfl, rfl⟩⟩
  rw [multipartiteMinDegree_def, dite_eq_left_of_eq_true (eq_true hcs)]
  rcases (G.mem_multipartiteCrossDegreeSet_iff _ _).mp (Finset.min'_mem _ hcs) with
    ⟨i, j, hij, v, hv, hdeg⟩
  exact hdeg ▸ h i j hij v hv

/-- Extract cross-degree lower bound from a real lower bound on `multipartiteMinDegree`. -/
lemma crossDegree_ge_of_real_minDegree {k m : ℕ}
    {G : SimpleGraph (Fin k × Fin m)} [DecidableRel G.Adj] {c : ℝ}
    (hmin : c ≤ (G.multipartiteMinDegree (multipartitePart k m) : ℝ))
    {i j : Fin k} (hij : i ≠ j) (x : Fin m) :
    c ≤ (G.crossDegree (multipartitePart k m j) (i, x) : ℝ) := by
  have hcs : (G.multipartiteCrossDegreeSet (multipartitePart k m)).Nonempty :=
    ⟨_, (G.mem_multipartiteCrossDegreeSet_iff _ _).mpr
      ⟨i, j, hij, (i, x), mem_multipartitePart_iff.mpr rfl, rfl⟩⟩
  have hmem : G.crossDegree (multipartitePart k m j) (i, x) ∈
      G.multipartiteCrossDegreeSet (multipartitePart k m) :=
    (G.mem_multipartiteCrossDegreeSet_iff _ _).mpr
      ⟨i, j, hij, (i, x), mem_multipartitePart_iff.mpr rfl, rfl⟩
  have hle : G.multipartiteMinDegree (multipartitePart k m) ≤
      G.crossDegree (multipartitePart k m j) (i, x) := by
    rw [multipartiteMinDegree_def, dite_eq_left_of_eq_true (eq_true hcs)]
    exact Finset.min'_le _ _ hmem
  exact hmin.trans (by exact_mod_cast hle)

/-- Common-neighbor count inside a single part `col` for a finset `S` of vertices outside part
`col`, avoiding a finset `F` of forbidden indices in `Fin m`. -/
lemma card_common_neighbors_avoiding_ge {k m : ℕ}
    {G : SimpleGraph (Fin k × Fin m)} [DecidableRel G.Adj] {μ : ℝ}
    (hmin : μ * (m : ℝ) ≤ (G.multipartiteMinDegree (multipartitePart k m) : ℝ))
    (col : Fin k) (S : Finset (Fin k × Fin m)) (hS : ∀ u ∈ S, u.1 ≠ col)
    (F : Finset (Fin m)) :
    (m : ℝ) - (S.card : ℝ) * ((1 - μ) * (m : ℝ)) - (F.card : ℝ) ≤
      ((Finset.univ.filter fun v : Fin m ↦
        v ∉ F ∧ ∀ u ∈ S, G.Adj u (col, v)).card : ℝ) := by
  let Bad (u : Fin k × Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun v : Fin m ↦ ¬ G.Adj u (col, v)
  have hBad_card : ∀ u ∈ S, ((Bad u).card : ℝ) ≤ (1 - μ) * (m : ℝ) := fun u hu ↦ by
    have hdeg := crossDegree_ge_of_real_minDegree hmin (hS u hu) u.2
    have hbij : (Finset.univ.filter fun v : Fin m ↦ G.Adj u (col, v)).card =
        G.crossDegree (multipartitePart k m col) u := by
      rw [crossDegree_def]
      refine Finset.card_bij (fun v _ ↦ (col, v)) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (fun w hw ↦ ?_)
      · exact (G.mem_crossNeighbors_iff _ _ _).mpr
          ⟨mem_multipartitePart_iff.mpr rfl, (Finset.mem_filter.mp hv).2⟩
      · rcases (G.mem_crossNeighbors_iff _ _ _).mp hw with ⟨hwP, hadj⟩
        rcases w with ⟨c', v⟩
        have hc' : c' = col := mem_multipartitePart_iff.mp hwP
        subst c'
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    have hpart : (Bad u).card +
        (Finset.univ.filter fun v : Fin m ↦ G.Adj u (col, v)).card = m := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun v ↦ G.Adj u (col, v))
      rw [Finset.card_univ, Fintype.card_fin] at h
      dsimp only [Bad]
      omega
    have hR : ((Bad u).card : ℝ) + (G.crossDegree (multipartitePart k m col) u : ℝ) = (m : ℝ) := by
      rw [← hbij]; exact_mod_cast hpart
    linarith
  let Good : Finset (Fin m) :=
    Finset.univ.filter fun v : Fin m ↦ v ∉ F ∧ ∀ u ∈ S, G.Adj u (col, v)
  have hcov : (Finset.univ : Finset (Fin m)) ⊆ Good ∪ F ∪ S.biUnion Bad := fun v _ ↦ by
    by_cases hvF : v ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvF)
    · by_cases hall : ∀ u ∈ S, G.Adj u (col, v)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvF, hall⟩))
      · push Not at hall
        rcases hall with ⟨u, hu, hnadj⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnadj⟩⟩)
  have hcard : m ≤ Good.card + F.card + ∑ u ∈ S, (Bad u).card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ (Good ∪ F ∪ S.biUnion Bad).card := Finset.card_le_card hcov
      _ ≤ (Good ∪ F).card + (S.biUnion Bad).card := Finset.card_union_le _ _
      _ ≤ Good.card + F.card + ∑ u ∈ S, (Bad u).card :=
          Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
  have hcardR : (m : ℝ) ≤ (Good.card : ℝ) + (F.card : ℝ) + ∑ u ∈ S, ((Bad u).card : ℝ) := by
    exact_mod_cast hcard
  have hsum_le : ∑ u ∈ S, ((Bad u).card : ℝ) ≤ (S.card : ℝ) * ((1 - μ) * (m : ℝ)) := by
    calc ∑ u ∈ S, ((Bad u).card : ℝ)
        ≤ ∑ _u ∈ S, ((1 - μ) * (m : ℝ)) := Finset.sum_le_sum hBad_card
      _ = (S.card : ℝ) * ((1 - μ) * (m : ℝ)) := by simp
  linarith

private lemma card_fin_filter_get_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun idx : Fin l.length ↦ p (l.get idx) = true).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons]
    let S := Finset.univ.filter fun idx : Fin (a :: l).length ↦ p ((a :: l).get idx) = true
    let S_tail := (Finset.univ.filter fun idx : Fin l.length ↦ p (l.get idx) = true).image Fin.succ
    have htail_card : S_tail.card = l.countP p := by
      rw [Finset.card_image_of_injective _ (Fin.succ_injective _), ih]
    have h0_not : (0 : Fin (a :: l).length) ∉ S_tail := by
      simp [S_tail]
    by_cases hp : p a = true
    · have hEq : S = insert 0 S_tail := by
        ext idx
        refine Fin.cases ?_ ?_ idx
        · simp [S, hp]
        · intro idx'; simp [S, S_tail]
      rw [show (Finset.univ.filter fun idx : Fin (a :: l).length ↦
          p ((a :: l).get idx) = true) = S from rfl, hEq,
        Finset.card_insert_of_notMem h0_not, htail_card, hp]
      simp
    · have hpF : p a = false := Bool.eq_false_iff.mpr hp
      have hEq : S = S_tail := by
        ext idx
        refine Fin.cases ?_ ?_ idx
        · simp [S, hpF, h0_not]
        · intro idx'; simp [S, S_tail]
      rw [show (Finset.univ.filter fun idx : Fin (a :: l).length ↦
          p ((a :: l).get idx) = true) = S from rfl, hEq, htail_card, hpF]
      simp

private lemma list_map_toList_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

end TilingHelpers

section AlmostSpanning

/-- Greedy extraction of vertex-disjoint `k`-cliques inside balanced regular clusters following a
list of reduced-graph cliques whose cluster multiplicities leave density `β` unused in every
cluster. -/
private lemma greedy_extract_cliques {k m L' s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    {δ d_th β : ℝ} (hδ : 0 < δ) (hδd : 2 * δ < d_th) (hβ : 0 < β)
    (hcond : (k : ℝ) * (2 * δ) < (d_th - 2 * δ) ^ (k - 1) * β)
    {G : SimpleGraph (Fin k × Fin m)} [DecidableRel G.Adj]
    {C : Fin k → Fin L' → Finset (Fin k × Fin m)}
    (hC_part : ∀ i a, C i a ⊆ multipartitePart k m i ∧ (C i a).card = s)
    (hC_disj : ∀ i a j b, (i, a) ≠ (j, b) → Disjoint (C i a) (C j b))
    {R : SimpleGraph (Fin k × Fin L')}
    (hR : ∀ i a j b, R.Adj (i, a) (j, b) →
      i ≠ j ∧ G.IsUniform (2 * δ) (C i a) (C j b) ∧
      d_th ≤ (G.edgeDensity (C i a) (C j b) : ℝ)) :
    ∀ (qs : List (Fin k → Fin L')),
      (∀ q ∈ qs, ∀ i j, i ≠ j → R.Adj (i, q i) (j, q j)) →
      (∀ i a, (qs.countP (fun q ↦ decide (q i = a)) : ℝ) ≤ (1 - β) * (s : ℝ)) →
      ∃ g : Fin qs.length → Fin k → Fin m,
        (∀ idx i, (i, g idx i) ∈ C i (qs.get idx i)) ∧
        (∀ a b : Fin qs.length, a ≠ b → ∀ i, g a i ≠ g b i) ∧
        (∀ idx i j, i ≠ j → G.Adj (i, g idx i) (j, g idx j)) := by
  intro qs
  induction qs with
  | nil =>
    intro _ _
    exact ⟨Fin.elim0, fun idx ↦ Fin.elim0 idx, fun a ↦ Fin.elim0 a, fun idx ↦ Fin.elim0 idx⟩
  | cons q qs ih =>
    intro hcl hcnt
    have hcl_tail : ∀ q' ∈ qs, ∀ i j, i ≠ j → R.Adj (i, q' i) (j, q' j) :=
      fun q' hq' ↦ hcl q' (List.mem_cons_of_mem q hq')
    have hcnt_tail : ∀ i a, (qs.countP (fun q' ↦ decide (q' i = a)) : ℝ) ≤ (1 - β) * (s : ℝ) :=
      fun i a ↦ by
        have hle : qs.countP (fun q' ↦ decide (q' i = a)) ≤
            (q :: qs).countP (fun q' ↦ decide (q' i = a)) := by
          rw [List.countP_cons]; split_ifs <;> omega
        exact (by exact_mod_cast hle : (_ : ℝ) ≤ _).trans (hcnt i a)
    obtain ⟨g, hg_mem, hg_disj, hg_adj⟩ := ih hcl_tail hcnt_tail
    let Used (i : Fin k) : Finset (Fin k × Fin m) :=
      (Finset.univ.filter fun idx : Fin qs.length ↦ qs.get idx i = q i).image
        fun idx ↦ (i, g idx i)
    let U (i : Fin k) : Finset (Fin k × Fin m) := C i (q i) \ Used i
    have hUsed_sub : ∀ i, Used i ⊆ C i (q i) := fun i v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨idx, hidx, rfl⟩
      rw [← (Finset.mem_filter.mp hidx).2]
      exact hg_mem idx i
    have hUsed_card : ∀ i, (Used i).card ≤ qs.countP (fun q' ↦ decide (q' i = q i)) := fun i ↦ by
      have h1 : (Used i).card ≤
          (Finset.univ.filter fun idx : Fin qs.length ↦ qs.get idx i = q i).card :=
        Finset.card_image_le
      have h2 : (Finset.univ.filter fun idx : Fin qs.length ↦ qs.get idx i = q i).card =
          qs.countP (fun q' ↦ decide (q' i = q i)) := by
        simpa [decide_eq_true_eq] using
          card_fin_filter_get_eq_countP qs (fun q' ↦ decide (q' i = q i))
      omega
    have hU_card : ∀ i, β * (s : ℝ) ≤ ((U i).card : ℝ) := fun i ↦ by
      have hsd := Finset.card_sdiff_add_card_eq_card (hUsed_sub i)
      rw [(hC_part i (q i)).2] at hsd
      have hcnt_q : (qs.countP (fun q' ↦ decide (q' i = q i)) : ℝ) + 1 ≤ (1 - β) * (s : ℝ) := by
        have hcons : (q :: qs).countP (fun q' ↦ decide (q' i = q i)) =
            qs.countP (fun q' ↦ decide (q' i = q i)) + 1 := by simp
        have := hcnt i (q i)
        rw [hcons] at this
        exact_mod_cast this
      have h1 : ((Used i).card : ℝ) ≤ (qs.countP (fun q' ↦ decide (q' i = q i)) : ℝ) := by
        exact_mod_cast hUsed_card i
      have h2 : ((U i).card : ℝ) + ((Used i).card : ℝ) = (s : ℝ) := by exact_mod_cast hsd
      linarith
    obtain ⟨v, hv_mem, hv_adj⟩ := exists_clique_in_regular_subsets hk (by omega : 0 < s)
      (by linarith : 0 < 2 * δ) hδd hβ (C := fun i ↦ C i (q i)) (U := U)
      (fun i ↦ Finset.sdiff_subset) (fun i ↦ (hC_part i (q i)).2) hU_card
      (fun i j hij ↦ ⟨(hR i (q i) j (q j) (hcl q List.mem_cons_self i j hij)).2.1,
        (hR i (q i) j (q j) (hcl q List.mem_cons_self i j hij)).2.2⟩) hcond
    have hv_fst : ∀ i, (v i).1 = i := fun i ↦
      mem_multipartitePart_iff.mp ((hC_part i (q i)).1 (Finset.mem_sdiff.mp (hv_mem i)).1)
    have hv_eq : ∀ i, (i, (v i).2) = v i := fun i ↦ Prod.ext (hv_fst i).symm rfl
    let g' : Fin (q :: qs).length → Fin k → Fin m :=
      Fin.cases (fun i ↦ (v i).2) g
    refine ⟨g', fun idx i ↦ ?_, fun a b hab i ↦ ?_, fun idx i j hij ↦ ?_⟩
    · refine Fin.cases ?_ ?_ idx
      · change (i, (v i).2) ∈ C i (q i)
        rw [hv_eq i]
        exact (Finset.mem_sdiff.mp (hv_mem i)).1
      · intro idx'; simpa [g'] using hg_mem idx' i
    · revert hab
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases (fun h ↦ absurd rfl h) (fun b' _ heq ↦ ?_) b
        have hv_not : v i ∉ Used i := (Finset.mem_sdiff.mp (hv_mem i)).2
        have hv_inC : v i ∈ C i (q i) := (Finset.mem_sdiff.mp (hv_mem i)).1
        have hgb_inC : (i, g b' i) ∈ C i (qs.get b' i) := hg_mem b' i
        have hveq' : v i = (i, g b' i) :=
          (hv_eq i).symm.trans (by simpa [g'] using congrArg (i, ·) heq)
        by_cases hqeq : qs.get b' i = q i
        · exact hv_not (hveq'.symm ▸ Finset.mem_image.mpr
            ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqeq⟩, rfl⟩)
        · exact Finset.disjoint_left.mp
            (hC_disj i (q i) i (qs.get b' i) fun h ↦ hqeq (Prod.mk.inj h).2.symm)
            hv_inC (hveq' ▸ hgb_inC)
      · intro a'
        refine Fin.cases (fun _ heq ↦ ?_) (fun b' hab' ↦ ?_) b
        · have hv_not : v i ∉ Used i := (Finset.mem_sdiff.mp (hv_mem i)).2
          have hv_inC : v i ∈ C i (q i) := (Finset.mem_sdiff.mp (hv_mem i)).1
          have hga_inC : (i, g a' i) ∈ C i (qs.get a' i) := hg_mem a' i
          have hveq' : v i = (i, g a' i) :=
            (hv_eq i).symm.trans (by simpa [g'] using congrArg (i, ·) heq.symm)
          by_cases hqeq : qs.get a' i = q i
          · exact hv_not (hveq'.symm ▸ Finset.mem_image.mpr
              ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqeq⟩, rfl⟩)
          · exact Finset.disjoint_left.mp
              (hC_disj i (q i) i (qs.get a' i) fun h ↦ hqeq (Prod.mk.inj h).2.symm)
              hv_inC (hveq' ▸ hga_inC)
        · exact hg_disj a' b' (fun h ↦ hab' (congrArg Fin.succ h)) i
    · refine Fin.cases ?_ ?_ idx
      · simpa [g', hv_eq i, hv_eq j] using hv_adj i j hij
      · intro idx'; simpa [g'] using hg_adj idx' i j hij

/-- **Almost-spanning `K_k`-tiling** above minimum cross-degree `(1 - 1 / k + α) m`: covers all
but at most `γ m` vertices in every part using vertex-disjoint transversal `k`-cliques. -/
theorem exists_almost_spanning_clique_tiling {k : ℕ} (hk : 2 ≤ k)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ {m : ℕ}, N₀ ≤ m →
      ∀ (G : SimpleGraph (Fin k × Fin m)) [DecidableRel G.Adj],
        (1 - 1 / (k : ℝ) + α) * (m : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart k m) : ℝ) →
        ∃ (t : ℕ) (f : Fin t → Fin k → Fin m),
          t ≤ m ∧
          ((m - t : ℕ) : ℝ) ≤ γ * (m : ℝ) ∧
          (∀ a b : Fin t, a ≠ b → ∀ i : Fin k, f a i ≠ f b i) ∧
          (∀ (a : Fin t) (i j : Fin k), i ≠ j → G.Adj (i, f a i) (j, f a j)) := by
  let γ' : ℝ := min γ (1 / 2)
  have hγ'_pos : 0 < γ' := lt_min hγ (by norm_num)
  have hγ'_le : γ' ≤ γ := min_le_left _ _
  have hγ'_half : γ' ≤ 1 / 2 := min_le_right _ _
  let d_th : ℝ := min (α / 4) (1 / 2)
  have hd_pos : 0 < d_th := lt_min (by linarith) (by norm_num)
  have hd_le_α : d_th ≤ α / 4 := min_le_left _ _
  let c₁ : ℝ := min (min (α / 24) (γ' / 8)) (1 / 2)
  have hc₁_pos : 0 < c₁ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let δ : ℝ := min (1 / 4) (min ((c₁ / (k : ℝ)) ^ 2)
    (min (d_th / 4) ((d_th / 2) ^ (k - 1) * (γ' / 4) / (4 * (k : ℝ)))))
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) (lt_min (pow_pos (div_pos hc₁_pos hk_pos) 2)
      (lt_min (by linarith) (div_pos (mul_pos (pow_pos (by linarith) _) (by linarith))
        (by positivity))))
  have hδ_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hsqrt_le : Real.sqrt δ * (k : ℝ) ≤ c₁ := by
    have h1 : δ ≤ (c₁ / (k : ℝ)) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : Real.sqrt δ ≤ c₁ / (k : ℝ) :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (div_nonneg hc₁_pos.le hk_pos.le))
    exact (mul_le_mul_of_nonneg_right h2 hk_pos.le).trans_eq (div_mul_cancel₀ _ hk_pos.ne')
  have hδk_half : Real.sqrt δ * (k : ℝ) ≤ 1 / 2 := hsqrt_le.trans (min_le_right _ _)
  have h6δk : 6 * Real.sqrt δ * (k : ℝ) ≤ α / 4 := by
    have : Real.sqrt δ * (k : ℝ) ≤ α / 24 :=
      hsqrt_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have h2δk : 2 * Real.sqrt δ * (k : ℝ) ≤ γ' / 4 := by
    have : Real.sqrt δ * (k : ℝ) ≤ γ' / 8 :=
      hsqrt_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have h2δ_le : 2 * δ ≤ d_th / 2 := by
    have : δ ≤ d_th / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h2δ_lt : 2 * δ < d_th := by linarith
  have hcond : (k : ℝ) * (2 * δ) < (d_th - 2 * δ) ^ (k - 1) * (γ' / 4) := by
    have h1 : δ ≤ (d_th / 2) ^ (k - 1) * (γ' / 4) / (4 * (k : ℝ)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (k : ℝ) * (2 * δ) ≤ (1 / 2) * ((d_th / 2) ^ (k - 1) * (γ' / 4)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      have hsimp : 2 * (k : ℝ) * ((d_th / 2) ^ (k - 1) * (γ' / 4) / (4 * (k : ℝ))) =
          (1 / 2) * ((d_th / 2) ^ (k - 1) * (γ' / 4)) := by field_simp [hk_pos.ne']; ring
      linarith
    have h3 : (d_th / 2) ^ (k - 1) ≤ (d_th - 2 * δ) ^ (k - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hpos : 0 < (d_th / 2) ^ (k - 1) * (γ' / 4) :=
      mul_pos (pow_pos (by linarith) _) (by linarith)
    nlinarith
  have hμ_nn : 0 ≤ 1 - 1 / (k : ℝ) + α := by
    have : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
      hk_pos.le
    linarith
  obtain ⟨N_reg, B, _hB_ge, hreg_part⟩ :=
    exists_balanced_regular_partition (k := k) (L₀ := 1) hk le_rfl hδ_pos hδ_half hδk_half
      hμ_nn hd_pos
  let N₀ : ℕ := max N_reg (Nat.ceil (4 * ((B : ℝ) ^ k) / γ') + 1)
  refine ⟨N₀, fun {m} hm G _ hmin ↦ ?_⟩
  classical
  obtain ⟨L', s, C, R, hL'_ge, hL'_le, hs_pos, hL's_m, hm_drop, hC_part, hC_disj, hR, hRmin⟩ :=
    hreg_part ((le_max_left _ _).trans hm) G hmin
  have hRmin' : (1 - 1 / (k : ℝ)) * (L' : ℝ) ≤
      (R.multipartiteMinDegree (multipartitePart k L') : ℝ) := by
    have h1 := hRmin
    have hcoeff : 1 - 1 / (k : ℝ) ≤
        1 - 1 / (k : ℝ) + α - d_th - 6 * Real.sqrt δ * (k : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg L')).trans h1
  obtain ⟨w, hw0, hw_clq, hw_sum⟩ := exists_fractional_clique_factor hk hL'_ge R hRmin'
  let mult (f : Fin k → Fin L') : ℕ := Nat.floor (w f * ((1 - γ' / 4) * (s : ℝ)))
  have hmult_le : ∀ f, (mult f : ℝ) ≤ w f * ((1 - γ' / 4) * (s : ℝ)) := fun f ↦
    Nat.floor_le (mul_nonneg (hw0 f) (mul_nonneg (by linarith) (Nat.cast_nonneg s)))
  have hmult_gt : ∀ f, w f * ((1 - γ' / 4) * (s : ℝ)) - 1 < (mult f : ℝ) := fun f ↦
    Nat.sub_one_lt_floor _
  let qs : List (Fin k → Fin L') :=
    (Finset.univ : Finset (Fin k → Fin L')).toList.flatMap fun f ↦ List.replicate (mult f) f
  have hqs_mem : ∀ q ∈ qs, 0 < mult q := fun q hq ↦ by
    rcases List.mem_flatMap.mp hq with ⟨f, _, hf⟩
    rcases List.mem_replicate.mp hf with ⟨hne, rfl⟩
    omega
  have hqs_clq : ∀ q ∈ qs, ∀ i j, i ≠ j → R.Adj (i, q i) (j, q j) := fun q hq ↦ by
    have hpos : 0 < w q := by
      have hm1 : (1 : ℝ) ≤ (mult q : ℝ) := by exact_mod_cast hqs_mem q hq
      have hle := hmult_le q
      have hfac : 0 < (1 - γ' / 4) * (s : ℝ) :=
        mul_pos (by linarith) (by exact_mod_cast hs_pos)
      by_contra hnp
      push Not at hnp
      have : w q * ((1 - γ' / 4) * (s : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hnp hfac.le
      linarith
    exact hw_clq q hpos
  have hqs_count : ∀ i a, qs.countP (fun q ↦ decide (q i = a)) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i = a), mult f := fun i a ↦ by
    rw [List.countP_flatMap, list_map_toList_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Function.comp_apply, List.countP_replicate]
    by_cases h : f i = a <;> simp [h]
  have hqs_cnt_le : ∀ i a, (qs.countP (fun q ↦ decide (q i = a)) : ℝ) ≤
      (1 - γ' / 4) * (s : ℝ) := fun i a ↦ by
    rw [hqs_count i a, Nat.cast_sum]
    calc ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i = a), (mult f : ℝ)
        ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i = a),
            w f * ((1 - γ' / 4) * (s : ℝ)) := Finset.sum_le_sum fun f _ ↦ hmult_le f
      _ = (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i = a), w f) *
            ((1 - γ' / 4) * (s : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = (1 - γ' / 4) * (s : ℝ) := by rw [hw_sum i a, one_mul]
  obtain ⟨g, _, hg_disj, hg_adj⟩ := greedy_extract_cliques hk hs_pos hδ_pos h2δ_lt
    (by linarith : 0 < γ' / 4) hcond hC_part hC_disj hR qs hqs_clq hqs_cnt_le
  have hqs_len : qs.length = ∑ f : Fin k → Fin L', mult f := by
    rw [List.length_flatMap, list_map_toList_sum]
    exact Finset.sum_congr rfl fun f _ ↦ List.length_replicate
  have hlen_le_m : qs.length ≤ m := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have hsplit : qs.length = ∑ a : Fin L',
        ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i₀ = a), mult f := by
      rw [hqs_len]
      simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun f : Fin k → Fin L' ↦ f i₀) (fun _ _ ↦ Finset.mem_univ _) mult).symm
    have hle_s : ∀ a : Fin L',
        ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i₀ = a), mult f ≤ s := fun a ↦ by
      have hR : ((∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i₀ = a),
          mult f : ℕ) : ℝ) ≤ (s : ℝ) := by
        rw [← hqs_count i₀ a]
        have h1 := hqs_cnt_le i₀ a
        have h2 : (1 - γ' / 4) * (s : ℝ) ≤ (s : ℝ) := by nlinarith
        exact h1.trans h2
      exact_mod_cast hR
    calc qs.length
        = ∑ a : Fin L', ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i₀ = a),
            mult f := hsplit
      _ ≤ ∑ _a : Fin L', s := Finset.sum_le_sum fun a _ ↦ hle_s a
      _ = L' * s := by simp
      _ ≤ m := hL's_m
  have hw_total : ∑ f : Fin k → Fin L', w f = (L' : ℝ) := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have hsplit : ∑ f : Fin k → Fin L', w f =
        ∑ a : Fin L', ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L' ↦ f i₀ = a), w f := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun f : Fin k → Fin L' ↦ f i₀) (fun _ _ ↦ Finset.mem_univ _) w).symm
    rw [hsplit]
    simp [hw_sum]
  have hlen_ge : (1 - γ) * (m : ℝ) ≤ (qs.length : ℝ) := by
    have h1 : ((L' : ℝ) * ((1 - γ' / 4) * (s : ℝ))) - (L' : ℝ) ^ k ≤ (qs.length : ℝ) := by
      rw [hqs_len, Nat.cast_sum]
      calc (L' : ℝ) * ((1 - γ' / 4) * (s : ℝ)) - (L' : ℝ) ^ k
          = ∑ f : Fin k → Fin L', (w f * ((1 - γ' / 4) * (s : ℝ)) - 1) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_total, Finset.sum_const,
                Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin,
                nsmul_eq_mul, mul_one, Nat.cast_pow]
        _ ≤ ∑ f : Fin k → Fin L', (mult f : ℝ) :=
              Finset.sum_le_sum fun f _ ↦ (hmult_gt f).le
    have hL's_ge : (1 - γ' / 4) * (m : ℝ) ≤ (L' : ℝ) * (s : ℝ) := by
      have hdrop : ((m - L' * s : ℕ) : ℝ) ≤ (γ' / 4) * (m : ℝ) :=
        hm_drop.trans (mul_le_mul_of_nonneg_right h2δk (Nat.cast_nonneg m))
      have heq : ((m - L' * s : ℕ) : ℝ) + (L' : ℝ) * (s : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hL's_m
      linarith
    have hLk_le : (L' : ℝ) ^ k ≤ (γ' / 4) * (m : ℝ) := by
      have h1' : (L' : ℝ) ^ k ≤ (B : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hL'_le) k
      have hm_ge : 4 * (B : ℝ) ^ k / γ' ≤ (m : ℝ) := by
        have hceil : 4 * (B : ℝ) ^ k / γ' ≤ (Nat.ceil (4 * (B : ℝ) ^ k / γ') : ℝ) :=
          Nat.le_ceil _
        have h2 : Nat.ceil (4 * (B : ℝ) ^ k / γ') ≤ m := by
          have := (le_max_right _ _).trans hm; omega
        exact hceil.trans (by exact_mod_cast h2)
      have hmul := (div_le_iff₀ hγ'_pos).mp hm_ge
      linarith
    have hprod : (1 - γ' / 2) * (m : ℝ) ≤ (L' : ℝ) * ((1 - γ' / 4) * (s : ℝ)) := by
      have hsq : (1 - γ' / 4) * ((1 - γ' / 4) * (m : ℝ)) ≤
          (1 - γ' / 4) * ((L' : ℝ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hL's_ge (by linarith)
      have hquad_eq : (1 - γ' / 4) * ((1 - γ' / 4) * (m : ℝ)) - (1 - γ' / 2) * (m : ℝ) =
          (γ' / 4) ^ 2 * (m : ℝ) := by ring
      have hnn : 0 ≤ (γ' / 4) ^ 2 * (m : ℝ) := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg m)
      linarith
    have hγm : (1 - γ) * (m : ℝ) ≤ (1 - γ') * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right hγ'_le (Nat.cast_nonneg m)
      linarith
    have hγ'm : 0 ≤ γ' * (m : ℝ) := mul_nonneg hγ'_pos.le (Nat.cast_nonneg m)
    linarith
  refine ⟨qs.length, g, hlen_le_m, ?_, hg_disj, hg_adj⟩
  have heq : ((m - qs.length : ℕ) : ℝ) + (qs.length : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hlen_le_m
  linarith

end AlmostSpanning

end

end SimpleGraph
