module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Perfect Matchings in Uniform Random Bipartite Graphs

This module constructs the uniform random bipartite graph $G_{n,n}(1/2)$ on
`Fin n ⊕ Fin n` via a uniform `PMF` on `Fin n → Fin n → Bool`, proves the
equivalence between left-perfect and perfect matchings on equal-size bipartite
graphs, establishes the symmetric Hall-violator reduction and exact cross-edge
avoidance probabilities, and derives the non-asymptotic union bound
$\mathbb{P}(G_{n,n}(1/2) \text{ has no perfect matching}) \le 138\, n^3\, 2^{-n}$
together with the asymptotic limit
$\mathbb{P}(G_{n,n}(1/2) \text{ has a perfect matching}) \to 1$.

All results in this module are proved under standard Lean axioms.
-/

open scoped BigOperators ENNReal

namespace SimpleGraph

public noncomputable section

/-! ### Uniform random bipartite graph model -/

/-- The bipartite simple graph on `Fin n ⊕ Fin n` associated to a Boolean
biadjacency matrix `M : Fin n → Fin n → Bool`. -/
def bipartiteAdjGraph {n : ℕ} (M : Fin n → Fin n → Bool) :
    SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => M i j = true
    | Sum.inr j, Sum.inl i => M i j = true
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

@[simp]
theorem bipartiteAdjGraph_adj_inl_inr {n : ℕ} (M : Fin n → Fin n → Bool) (i j : Fin n) :
    (bipartiteAdjGraph M).Adj (Sum.inl i) (Sum.inr j) ↔ M i j = true := by rfl

@[simp]
theorem bipartiteAdjGraph_adj_inr_inl {n : ℕ} (M : Fin n → Fin n → Bool) (j i : Fin n) :
    (bipartiteAdjGraph M).Adj (Sum.inr j) (Sum.inl i) ↔ M i j = true := by rfl

@[simp]
theorem bipartiteAdjGraph_not_adj_inl_inl {n : ℕ} (M : Fin n → Fin n → Bool) (i₁ i₂ : Fin n) :
    ¬ (bipartiteAdjGraph M).Adj (Sum.inl i₁) (Sum.inl i₂) := by exact id

@[simp]
theorem bipartiteAdjGraph_not_adj_inr_inr {n : ℕ} (M : Fin n → Fin n → Bool) (j₁ j₂ : Fin n) :
    ¬ (bipartiteAdjGraph M).Adj (Sum.inr j₁) (Sum.inr j₂) := by exact id

instance instDecidableRelBipartiteAdjGraphAdj {n : ℕ} (M : Fin n → Fin n → Bool) :
    DecidableRel (bipartiteAdjGraph M).Adj := fun x y ↦
  match x, y with
  | Sum.inl i, Sum.inr j => decidable_of_iff (M i j =
    true) (bipartiteAdjGraph_adj_inl_inr M i j).symm
  | Sum.inr j, Sum.inl i => decidable_of_iff (M i j =
    true) (bipartiteAdjGraph_adj_inr_inl M j i).symm
  | Sum.inl i₁, Sum.inl i₂ => isFalse (bipartiteAdjGraph_not_adj_inl_inl M i₁ i₂)
  | Sum.inr j₁, Sum.inr j₂ => isFalse (bipartiteAdjGraph_not_adj_inr_inr M j₁ j₂)

/-- The graph `bipartiteAdjGraph M` is bipartite with parts `Set.range Sum.inl`
and `Set.range Sum.inr`. -/
theorem bipartiteAdjGraph_isBipartiteWith {n : ℕ} (M : Fin n → Fin n → Bool) :
    (bipartiteAdjGraph M).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, h⟩; exact Sum.inl_ne_inr h.symm
  · rintro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl i' => exact False.elim (bipartiteAdjGraph_not_adj_inl_inl M i i' hxy)
      | inr j => exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    | inr j =>
      cases y with
      | inl i => exact Or.inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
      | inr j' => exact False.elim (bipartiteAdjGraph_not_adj_inr_inr M j j' hxy)

/-- Distinct Boolean biadjacency matrices define distinct bipartite graphs. -/
theorem bipartiteAdjGraph_injective {n : ℕ} : Function.Injective (@bipartiteAdjGraph n) := by
  intro M₁ M₂ h
  funext i j
  have hiff : (bipartiteAdjGraph M₁).Adj (Sum.inl i) (Sum.inr j) ↔
      (bipartiteAdjGraph M₂).Adj (Sum.inl i) (Sum.inr j) := by rw [h]
  simp only [bipartiteAdjGraph_adj_inl_inr] at hiff
  cases h₁ : M₁ i j <;> cases h₂ : M₂ i j <;> simp_all

private theorem card_biadj_matrix (n : ℕ) :
    Fintype.card (Fin n → Fin n → Bool) = 2 ^ (n * n) := by
  simp [Fintype.card_bool, Fintype.card_fin, pow_mul]

/-- The uniform probability mass function on `n × n` Boolean biadjacency matrices. -/
def bipartiteUniformPMF (n : ℕ) : PMF (Fin n → Fin n → Bool) :=
  PMF.ofFintype (fun _ ↦ ((2 : ℝ≥0∞) ^ (n * n))⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, card_biadj_matrix, nsmul_eq_mul]
    have hne0 : ((2 : ℝ≥0∞) ^ (n * n)) ≠ 0 := by positivity
    have hnetop : ((2 : ℝ≥0∞) ^ (n * n)) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    simpa [Nat.cast_pow] using ENNReal.mul_inv_cancel hne0 hnetop

@[simp]
theorem bipartiteUniformPMF_apply (n : ℕ) (M : Fin n → Fin n → Bool) :
    bipartiteUniformPMF n M = ((2 : ℝ≥0∞) ^ (n * n))⁻¹ := by
  exact PMF.ofFintype_apply _ M

theorem bipartiteUniformPMF_apply_toReal (n : ℕ) (M : Fin n → Fin n → Bool) :
    (bipartiteUniformPMF n M).toReal = (1 / 2 : ℝ) ^ (n * n) := by
  rw [bipartiteUniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, one_div, inv_pow]

/-- The uniform probability mass function on bipartite graphs on `Fin n ⊕ Fin n`,
obtained by pushing `bipartiteUniformPMF n` forward along `bipartiteAdjGraph`. -/
def bipartiteUniformGraphPMF (n : ℕ) : PMF (SimpleGraph (Fin n ⊕ Fin n)) :=
  (bipartiteUniformPMF n).map bipartiteAdjGraph

theorem bipartiteUniformGraphPMF_def (n : ℕ) :
    bipartiteUniformGraphPMF n = (bipartiteUniformPMF n).map bipartiteAdjGraph := by rfl

@[simp]
theorem bipartiteUniformGraphPMF_apply_bipartiteAdjGraph {n : ℕ}
    (M : Fin n → Fin n → Bool) :
    bipartiteUniformGraphPMF n (bipartiteAdjGraph M) = bipartiteUniformPMF n M := by
  rw [bipartiteUniformGraphPMF_def, PMF.map_apply, tsum_eq_single M]
  · simp
  · intro M' hM'
    simp [show bipartiteAdjGraph M ≠ bipartiteAdjGraph M' from
      fun heq ↦ hM' (bipartiteAdjGraph_injective heq.symm)]

theorem bipartiteUniformGraphPMF_apply_of_not_mem_range {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hG : G ∉ Set.range (@bipartiteAdjGraph n)) :
    bipartiteUniformGraphPMF n G = 0 := by
  rw [bipartiteUniformGraphPMF_def, PMF.map_apply, tsum_eq_zero_iff]
  intro M
  simp [show G ≠ bipartiteAdjGraph M from fun heq ↦ hG ⟨M, heq.symm⟩]

/-- The probability of any graph event `P` under `bipartiteUniformGraphPMF n`
equals the normalized count of Boolean biadjacency matrices satisfying `P`. -/
theorem bipartiteUniformGraphPMF_tsum_ite_toReal (n : ℕ)
    (P : SimpleGraph (Fin n ⊕ Fin n) → Prop) [DecidablePred P] :
    (∑' G, if P G then (bipartiteUniformGraphPMF n G).toReal else 0) =
      ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
        P (bipartiteAdjGraph M)).card : ℝ) / (2 ^ (n * n) : ℝ) := by
  classical
  have hsupp : Function.support
      (fun G ↦ if P G then (bipartiteUniformGraphPMF n G).toReal else 0) ⊆
      (Finset.univ.image (@bipartiteAdjGraph n) : Set (SimpleGraph (Fin n ⊕ Fin n))) := by
    intro G hG
    rw [Function.mem_support] at hG
    by_contra hnot
    have hnr : G ∉ Set.range (@bipartiteAdjGraph n) := by
      rintro ⟨M, rfl⟩
      exact hnot (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ M)))
    simp [bipartiteUniformGraphPMF_apply_of_not_mem_range hnr] at hG
  rw [tsum_eq_sum (s := Finset.univ.image (@bipartiteAdjGraph n))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ bipartiteAdjGraph_injective h)]
    simp only [bipartiteUniformGraphPMF_apply_bipartiteAdjGraph,
      bipartiteUniformPMF_apply_toReal]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      one_div, inv_pow, div_eq_mul_inv]
  · intro G hG
    by_contra hne
    exact hG (Finset.mem_coe.mp (hsupp (Function.mem_support.mpr hne)))

/-! ### Perfect matchings on equal-size bipartite graphs -/

/-- On a bipartite graph on `Fin n ⊕ Fin n`, admitting a left-perfect matching
is equivalent to admitting a perfect matching. -/
theorem hasLeftPerfectMatching_iff_exists_isPerfectMatching {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.HasLeftPerfectMatching ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · intro hL
    rw [hasLeftPerfectMatching_iff_exists_injective G hbip] at hL
    rcases hL with ⟨f, hfinj, hfadj⟩
    let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    let M : G.Subgraph :=
      { verts := Set.univ
        Adj := fun x y ↦
          (∃ u : Fin n, x = Sum.inl u ∧ y = Sum.inr (e u)) ∨
          (∃ u : Fin n, x = Sum.inr (e u) ∧ y = Sum.inl u)
        adj_sub := by
          rintro x y (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
          · exact hfadj u
          · exact G.symm.symm _ _ (hfadj u)
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨by
          rintro x y (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
          · exact Or.inr ⟨u, rfl, rfl⟩
          · exact Or.inl ⟨u, rfl, rfl⟩⟩ }
    refine ⟨M, ?_, fun _ ↦ Set.mem_univ _⟩
    intro v _
    cases v with
    | inl u =>
      refine ⟨Sum.inr (e u), Or.inl ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', hu', hy⟩ | ⟨u', hu', _⟩)
      · cases Sum.inl.inj hu'; exact hy
      · exact False.elim (Sum.inl_ne_inr hu')
    | inr w =>
      refine ⟨Sum.inl (e.symm w), Or.inr ⟨e.symm w, by simp, rfl⟩, ?_⟩
      rintro y (⟨u', hu', _⟩ | ⟨u', hu', hy⟩)
      · exact False.elim (Sum.inr_ne_inl hu')
      · have heu : e u' = w := (Sum.inr.inj hu').symm
        rw [hy, ← heu, e.symm_apply_apply]
  · rintro ⟨M, hMmatch, hMspan⟩
    rw [hasLeftPerfectMatching_iff]
    exact ⟨M, hMmatch, fun u ↦ hMspan (Sum.inl u)⟩

/-! ### Symmetric Hall violator bound and cross-edge counting -/

/-- If a bipartite graph on `Fin n ⊕ Fin n` has no left-perfect matching, then
there is a Hall violator of size at most `(n + 1) / 2` on either the left or
the right bipartition class. -/
theorem exists_small_hall_violator_of_not_hasLeftPerfectMatching {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hno : ¬ G.HasLeftPerfectMatching) :
    (∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ (n + 1) / 2 ∧
      (Finset.univ.filter fun v : Fin n ↦
        ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)).card ≤ S.card - 1) ∨
    (∃ T : Finset (Fin n), 1 ≤ T.card ∧ T.card ≤ (n + 1) / 2 ∧
      (Finset.univ.filter fun u : Fin n ↦
        ∃ v ∈ T, G.Adj (Sum.inl u) (Sum.inr v)).card ≤ T.card - 1) := by
  rw [hasLeftPerfectMatching_iff_hall_finset G hbip] at hno
  push Not at hno
  rcases hno with ⟨S, hS⟩
  set NS : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n ↦ ∃ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)
  have hNS_eq : (S.biUnion fun u ↦
      Finset.univ.filter fun v : Fin n ↦ G.Adj (Sum.inl u) (Sum.inr v)) = NS := by
    ext v; simp [NS]
  rw [hNS_eq] at hS
  by_cases hle : S.card ≤ (n + 1) / 2
  · exact Or.inl ⟨S, by omega, hle, by change NS.card ≤ S.card - 1; omega⟩
  · right
    have hSn : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hNS_compl : n - S.card + 1 ≤ NSᶜ.card := by
      have : NSᶜ.card = n - NS.card := by simp [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hNS_compl
    refine ⟨T, by omega, by omega, ?_⟩
    have hNT_sub : (Finset.univ.filter fun u : Fin n ↦
        ∃ v ∈ T, G.Adj (Sum.inl u) (Sum.inr v)) ⊆ Sᶜ := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨v, hvT, huv⟩
      rw [Finset.mem_compl]
      intro huS
      exact Finset.mem_compl.mp (hTsub hvT)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, huv⟩)
    have hScompl : Sᶜ.card = n - S.card := by simp [Finset.card_compl, Fintype.card_fin]
    have hcard_le := Finset.card_le_card hNT_sub
    omega

/-- The fraction of `n × n` Boolean biadjacency matrices that vanish on `S ×ˢ T`
is `(1 / 2) ^ (S.card * T.card)`. -/
theorem card_bipartiteAdj_eq_false_div {n : ℕ} (S T : Finset (Fin n)) :
    ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
        ∀ u ∈ S, ∀ v ∈ T, M u v = false).card : ℝ) / (2 ^ (n * n) : ℝ) =
      (1 / 2 : ℝ) ^ (S.card * T.card) := by
  classical
  let P : (Fin n → Fin n → Bool) → Prop := fun M ↦ ∀ u ∈ S, ∀ v ∈ T, M u v = false
  let R : Finset (Fin n × Fin n) := Finset.univ \ (S ×ˢ T)
  let e : {M : Fin n → Fin n → Bool // P M} ≃ ({p : Fin n × Fin n // p ∈ R} → Bool) :=
    { toFun := fun M p ↦ M.1 p.1.1 p.1.2
      invFun := fun f ↦
        ⟨fun u v ↦
          if h : (u, v) ∈ S ×ˢ T then false
          else f ⟨(u, v), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩,
          fun u hu v hv ↦ by
            have hmem : (u, v) ∈ S ×ˢ T := Finset.mem_product.mpr ⟨hu, hv⟩
            simp [hmem]⟩
      left_inv := fun M ↦ by
        ext u v
        by_cases h : (u, v) ∈ S ×ˢ T
        · rcases Finset.mem_product.mp h with ⟨hu, hv⟩; simp [h, M.2 u hu v hv]
        · simp [h]
      right_inv := fun f ↦ by
        ext ⟨⟨u, v⟩, hp⟩; simp [(Finset.mem_sdiff.mp hp).2] }
  have hcard_eq : (Finset.univ.filter P).card = 2 ^ (n * n - S.card * T.card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    simp [R, Finset.card_sdiff, Finset.card_product, Fintype.card_fin]
  have hle : S.card * T.card ≤ n * n :=
    Nat.mul_le_mul (by simpa [Fintype.card_fin] using Finset.card_le_univ S)
      (by simpa [Fintype.card_fin] using Finset.card_le_univ T)
  change ((Finset.univ.filter P).card : ℝ) / (2 ^ (n * n) : ℝ) = _
  rw [hcard_eq, one_div, inv_pow, div_eq_iff (by positivity)]
  have hpow : (2 : ℝ) ^ (n * n - S.card * T.card) * (2 : ℝ) ^ (S.card * T.card) =
      (2 : ℝ) ^ (n * n) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [← hpow, show ((2 ^ (n * n - S.card * T.card) : ℕ) : ℝ) =
      (2 : ℝ) ^ (n * n - S.card * T.card) by norm_cast]
  field_simp

/-! ### Non-asymptotic union bound and asymptotic limit -/

private theorem choose_le_two_pow_real (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have hnat : n.choose k ≤ 2 ^ n := by
    by_cases hkn : k ≤ n
    · calc
        n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ n := Nat.sum_range_choose n
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  exact_mod_cast hnat

private theorem union_bound_term_le {n k : ℕ} (hn : 12 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (n + 1) / 2) :
    ((n.choose k : ℝ) * (n.choose (n - k + 1) : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k + 1))) ≤
      (if k = 1 then (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n
       else if k = 2 then (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n
       else if k = 3 then 64 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n
       else (1 / 2 : ℝ) ^ n) := by
  have hkn : k ≤ n := by omega
  rw [show n.choose (n - k + 1) = n.choose (k - 1) by
    rw [show n - k + 1 = n - (k - 1) by omega, Nat.choose_symm (by omega)]]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases h1 : k = 1
  · subst h1
    simp only [↓reduceIte, Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, one_mul, show n - 1 + 1 = n by omega]
    exact mul_le_mul_of_nonneg_right (by nlinarith [show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith])
      (by positivity)
  · by_cases h2 : k = 2
    · subst h2
      simp only [h1, ↓reduceIte, Nat.reduceSub, Nat.choose_one_right]
      have hpow : (1 / 2 : ℝ) ^ (2 * (n - 2 + 1)) ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hc2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
      calc
        (n.choose 2 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (2 * (n - 2 + 1))
            ≤ (n : ℝ) ^ 2 * (n : ℝ) * (1 / 2 : ℝ) ^ n := by gcongr
        _ = (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by ring
    · by_cases h3 : k = 3
      · subst h3
        simp only [h1, h2, ↓reduceIte, Nat.reduceSub]
        have hc3 : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow n 3
        have hc2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
        have hpow_eq : (1 / 2 : ℝ) ^ (3 * (n - 3 + 1)) =
            64 * ((1 / 2 : ℝ) ^ (2 * n)) * (1 / 2 : ℝ) ^ n := by
          rw [show 3 * (n - 3 + 1) = 3 * n - 6 by omega]
          have h1' : (1 / 2 : ℝ) ^ (3 * n - 6) * (1 / 2 : ℝ) ^ 6 = (1 / 2 : ℝ) ^ (3 * n) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h2' : (1 / 2 : ℝ) ^ (3 * n) = (1 / 2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ n := by
            rw [← pow_add, show 2 * n + n = 3 * n by omega]
          have h6 : (1 / 2 : ℝ) ^ 6 = 1 / 64 := by norm_num
          linarith
        have hn2_mul : (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 * n) ≤ 1 := by
          have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
          have hsq : (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by nlinarith
          have hinv : ((2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ (2 * n) = 1 := by
            rw [← pow_mul, mul_comm n 2, ← mul_pow]; norm_num
          calc
            (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 * n)
                ≤ ((2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ (2 * n) := by gcongr
            _ = 1 := hinv
        calc
          (n.choose 3 : ℝ) * (n.choose 2 : ℝ) * (1 / 2 : ℝ) ^ (3 * (n - 3 + 1))
              ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 2 *
                  (64 * (1 / 2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ n) := by rw [hpow_eq]; gcongr
          _ = 64 * (n : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 * n)) *
                (1 / 2 : ℝ) ^ n := by ring
          _ ≤ 64 * (n : ℝ) ^ 3 * 1 * (1 / 2 : ℝ) ^ n := by gcongr
          _ = 64 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by ring
      · simp only [h1, h2, h3, ↓reduceIte]
        have hquad : 3 * n ≤ k * (n - k + 1) := by
          have h3' : ((k : ℤ) - 4) * ((n : ℤ) - 3 - k) ≥ 0 := mul_nonneg (by omega) (by omega)
          have h4' : 3 * (n : ℤ) ≤ (k : ℤ) * ((n : ℤ) - k + 1) := by nlinarith
          have hcast : ((k * (n - k + 1) : ℕ) : ℤ) = (k : ℤ) * ((n : ℤ) - k + 1) := by
            push_cast [Nat.cast_sub hkn]; ring
          omega
        have hpow : (1 / 2 : ℝ) ^ (k * (n - k + 1)) ≤ (1 / 2 : ℝ) ^ (3 * n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hquad
        have hc1 := choose_le_two_pow_real n k
        have hc2 := choose_le_two_pow_real n (k - 1)
        have hcancel : (2 : ℝ) ^ n * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (3 * n) = (1 / 2 : ℝ) ^ n := by
          rw [← pow_add, show n + n = 2 * n by omega, show 3 * n = 2 * n + n by omega,
            pow_add, ← mul_assoc, ← mul_pow]
          norm_num
        calc
          (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k + 1))
              ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (3 * n) := by gcongr
          _ = (1 / 2 : ℝ) ^ n := hcancel

private theorem sum_union_bound_le {n : ℕ} (hn : 12 ≤ n) :
    2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose k : ℝ) * (n.choose (n - k + 1) : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k + 1)) ≤
      138 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by
  set m := (n + 1) / 2
  let g : ℕ → ℝ := fun k ↦
    if k = 1 then (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n
    else if k = 2 then (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n
    else if k = 3 then 64 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n
    else (1 / 2 : ℝ) ^ n
  have hsum_le : ∑ k ∈ Finset.Icc 1 m,
      (n.choose k : ℝ) * (n.choose (n - k + 1) : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k + 1)) ≤
      ∑ k ∈ Finset.Icc 1 m, g k :=
    Finset.sum_le_sum fun k hk ↦
      union_bound_term_le hn (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hsplit : ∑ k ∈ Finset.Icc 1 m, g k = g 1 + g 2 + g 3 + ∑ k ∈ Finset.Icc 4 m, g k := by
    have h1 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by ext x; simp; omega
    have h2 : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by ext x; simp; omega
    have h3 : Finset.Icc 3 m = insert 3 (Finset.Icc 4 m) := by ext x; simp; omega
    rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp),
      h3, Finset.sum_insert (by simp)]
    ring
  have htail : ∑ k ∈ Finset.Icc 4 m, g k = ((Finset.Icc 4 m).card : ℝ) * (1 / 2 : ℝ) ^ n := by
    have hcongr : ∑ k ∈ Finset.Icc 4 m, g k = ∑ _k ∈ Finset.Icc 4 m, (1 / 2 : ℝ) ^ n :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        simp [g, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hg1 : g 1 = (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by simp [g]
  have hg2 : g 2 = (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by simp [g]
  have hg3 : g 3 = 64 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by simp [g]
  have hcard_le : ((Finset.Icc 4 m).card : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h1 : ((Finset.Icc 4 m).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show (Finset.Icc 4 m).card ≤ n by rw [Nat.card_Icc]; omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith]
  have htail_le : ((Finset.Icc 4 m).card : ℝ) * (1 / 2 : ℝ) ^ n ≤
      (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hn3_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by positivity
  linarith

private def vanishUnion (n : ℕ) (flip : Bool) : Finset (Fin n → Fin n → Bool) :=
  (Finset.Icc 1 ((n + 1) / 2)).biUnion fun k ↦
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion fun A ↦
      (Finset.powersetCard (n - k + 1) (Finset.univ : Finset (Fin n))).biUnion fun B ↦
        Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
          if flip then ∀ u ∈ B, ∀ v ∈ A, M u v = false
          else ∀ u ∈ A, ∀ v ∈ B, M u v = false

private theorem card_vanishUnion_div_le (n : ℕ) (flip : Bool) :
    ((vanishUnion n flip).card : ℝ) / (2 ^ (n * n) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose k : ℝ) * (n.choose (n - k + 1) : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k + 1)) := by
  let ev (A B : Finset (Fin n)) : Finset (Fin n → Fin n → Bool) :=
    Finset.univ.filter fun M ↦
      if flip then ∀ u ∈ B, ∀ v ∈ A, M u v = false
      else ∀ u ∈ A, ∀ v ∈ B, M u v = false
  have h1 : ((vanishUnion n flip).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ B ∈ Finset.powersetCard (n - k + 1) (Finset.univ : Finset (Fin n)),
            ((ev A B).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le).trans <| Finset.sum_le_sum fun k _ ↦
      (Finset.card_biUnion_le).trans <| Finset.sum_le_sum fun A _ ↦ Finset.card_biUnion_le
  calc
    ((vanishUnion n flip).card : ℝ) / (2 ^ (n * n) : ℝ)
        ≤ (∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
            ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
              ∑ B ∈ Finset.powersetCard (n - k + 1) (Finset.univ : Finset (Fin n)),
                ((ev A B).card : ℝ)) / (2 ^ (n * n) : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
    _ = ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ B ∈ Finset.powersetCard (n - k + 1) (Finset.univ : Finset (Fin n)),
              ((ev A B).card : ℝ) / (2 ^ (n * n) : ℝ) := by simp only [Finset.sum_div]
    _ = ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose k : ℝ) * (n.choose (n - k + 1) : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k + 1)) := by
          apply Finset.sum_congr rfl; intro k _
          have hinner : ∀ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
              ∑ B ∈ Finset.powersetCard (n - k + 1) (Finset.univ : Finset (Fin n)),
                ((ev A B).card : ℝ) / (2 ^ (n * n) : ℝ) =
                (n.choose (n - k + 1) : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k + 1)) := by
            intro A hA; rw [Finset.mem_powersetCard] at hA
            have hterm : ∀ B ∈ Finset.powersetCard (n - k + 1) (Finset.univ : Finset (Fin n)),
                ((ev A B).card : ℝ) / (2 ^ (n * n) : ℝ) = (1 / 2 : ℝ) ^ (k * (n - k + 1)) := by
              intro B hB; rw [Finset.mem_powersetCard] at hB
              cases flip
              · have hfeq : (ev A B).card = (Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
                    ∀ u ∈ A, ∀ v ∈ B, M u v = false).card := by simp [ev]
                rw [hfeq, card_bipartiteAdj_eq_false_div A B, hA.2, hB.2]
              · have hfeq : (ev A B).card = (Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
                    ∀ u ∈ B, ∀ v ∈ A, M u v = false).card := by simp [ev]
                rw [hfeq, card_bipartiteAdj_eq_false_div B A, hB.2, hA.2, mul_comm]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Classical decidability of possessing a perfect matching on `Fin n ⊕ Fin n`. -/
local instance instDecidableExistsPerfectMatching {n : ℕ}
    (G : SimpleGraph (Fin n ⊕ Fin n)) :
    Decidable (∃ N : G.Subgraph, N.IsPerfectMatching) :=
  Classical.dec _

private theorem bad_matrix_union_bound (n : ℕ) :
    ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
        ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card : ℝ) /
        (2 ^ (n * n) : ℝ) ≤
      2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose k : ℝ) * (n.choose (n - k + 1) : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k + 1)) := by
  have hsub : (Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
      ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching) ⊆
      vanishUnion n false ∪ vanishUnion n true := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hnoL : ¬ (bipartiteAdjGraph M).HasLeftPerfectMatching := by
      rwa [hasLeftPerfectMatching_iff_exists_isPerfectMatching
        (bipartiteAdjGraph_isBipartiteWith M)]
    rcases exists_small_hall_violator_of_not_hasLeftPerfectMatching
      (bipartiteAdjGraph_isBipartiteWith M) hnoL with
      ⟨S, hS1, hS2, hSN⟩ | ⟨T, hT1, hT2, hTN⟩
    · apply Finset.mem_union_left
      set NS : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
        ∃ u ∈ S, (bipartiteAdjGraph M).Adj (Sum.inl u) (Sum.inr v)
      have hcompl : n - S.card + 1 ≤ NSᶜ.card := by
        have : NSᶜ.card = n - NS.card := by simp [Finset.card_compl, Fintype.card_fin]
        have : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        omega
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcompl
      simp only [vanishUnion, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter, Finset.mem_univ]
      refine ⟨S.card, ⟨hS1, hS2⟩, S, rfl, U, hUcard, fun u hu v hv ↦ ?_⟩
      have hna : ¬ (bipartiteAdjGraph M).Adj (Sum.inl u) (Sum.inr v) := fun hadj ↦
        Finset.mem_compl.mp (hUsub hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hadj⟩)
      simpa only [bipartiteAdjGraph_adj_inl_inr, Bool.not_eq_true] using hna
    · apply Finset.mem_union_right
      set NT : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
        ∃ v ∈ T, (bipartiteAdjGraph M).Adj (Sum.inl u) (Sum.inr v)
      have hcompl : n - T.card + 1 ≤ NTᶜ.card := by
        have : NTᶜ.card = n - NT.card := by simp [Finset.card_compl, Fintype.card_fin]
        have : T.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ T
        omega
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcompl
      simp only [vanishUnion, ↓reduceIte, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter, Finset.mem_univ]
      refine ⟨T.card, ⟨hT1, hT2⟩, T, rfl, U, hUcard, fun u hu v hv ↦ ?_⟩
      have hna : ¬ (bipartiteAdjGraph M).Adj (Sum.inl u) (Sum.inr v) := fun hadj ↦
        Finset.mem_compl.mp (hUsub hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hadj⟩)
      simpa only [bipartiteAdjGraph_adj_inl_inr, Bool.not_eq_true] using hna
  have hleft_le := card_vanishUnion_div_le n false
  have hright_le := card_vanishUnion_div_le n true
  have hcard_union : ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
      ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card : ℝ) ≤
      ((vanishUnion n false).card : ℝ) + ((vanishUnion n true).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc
    ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
        ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card : ℝ) /
        (2 ^ (n * n) : ℝ)
        ≤ (((vanishUnion n false).card : ℝ) + ((vanishUnion n true).card : ℝ)) /
            (2 ^ (n * n) : ℝ) := div_le_div_of_nonneg_right hcard_union (by positivity)
    _ = ((vanishUnion n false).card : ℝ) / (2 ^ (n * n) : ℝ) +
          ((vanishUnion n true).card : ℝ) / (2 ^ (n * n) : ℝ) := add_div _ _ _
    _ ≤ _ := by linarith

/-- Non-asymptotic upper bound on the fraction of `n × n` Boolean biadjacency
matrices whose bipartite graph has no perfect matching. -/
theorem bipartiteUniformPMF_no_perfectMatching_le (n : ℕ) :
    ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
        ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card : ℝ) /
        (2 ^ (n * n) : ℝ) ≤
      138 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by
  by_cases h0 : n = 0
  · subst h0
    have hempty : (Finset.univ.filter fun M : Fin 0 → Fin 0 → Bool ↦
        ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro M _; push Not
      exact ⟨⊥, fun v hv ↦ False.elim hv, fun v ↦ Fin.elim0 (Sum.elim id id v)⟩
    rw [hempty]; simp
  · by_cases h12 : 12 ≤ n
    · exact (bad_matrix_union_bound n).trans (sum_union_bound_le h12)
    · have hle1 : ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
          ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card : ℝ) /
          (2 ^ (n * n) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq
          (by rw [Finset.card_univ, card_biadj_matrix])
      have hsmall : (1 : ℝ) ≤ 138 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by
        have hnat : 2 ^ n ≤ 138 * n ^ 3 := by
          have : 1 ≤ n := by omega
          have : n ≤ 11 := by omega
          interval_cases n <;> norm_num
        have hreal : (2 : ℝ) ^ n ≤ 138 * (n : ℝ) ^ 3 := by exact_mod_cast hnat
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact hreal
      exact hle1.trans hsmall

/-- Non-asymptotic upper bound on the probability that `G_{n,n}(1/2)` has no
perfect matching. -/
theorem bipartiteUniformGraphPMF_no_perfectMatching_le (n : ℕ) :
    (∑' G, if ¬ ∃ N : G.Subgraph, N.IsPerfectMatching then
        (bipartiteUniformGraphPMF n G).toReal else 0) ≤
      138 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by
  rw [bipartiteUniformGraphPMF_tsum_ite_toReal n
    (fun G ↦ ¬ ∃ N : G.Subgraph, N.IsPerfectMatching)]
  exact bipartiteUniformPMF_no_perfectMatching_le n

/-- The probabilities that `G_{n,n}(1/2)` does and does not admit a perfect
matching sum to `1`. -/
theorem bipartiteUniformGraphPMF_perfectMatching_add_no_perfectMatching (n : ℕ) :
    (∑' G, if ∃ N : G.Subgraph, N.IsPerfectMatching then
        (bipartiteUniformGraphPMF n G).toReal else 0) +
      (∑' G, if ¬ ∃ N : G.Subgraph, N.IsPerfectMatching then
        (bipartiteUniformGraphPMF n G).toReal else 0) = 1 := by
  rw [bipartiteUniformGraphPMF_tsum_ite_toReal n (fun G ↦ ∃ N : G.Subgraph, N.IsPerfectMatching),
    bipartiteUniformGraphPMF_tsum_ite_toReal n
      (fun G ↦ ¬ ∃ N : G.Subgraph, N.IsPerfectMatching), ← add_div]
  have hsum : ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
      ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card +
      (Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
      ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card) = 2 ^ (n * n) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq, Finset.card_univ, card_biadj_matrix]
  have hreal : ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
      ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card : ℝ) +
      ((Finset.univ.filter fun M : Fin n → Fin n → Bool ↦
      ¬ ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching).card : ℝ) =
      (2 ^ (n * n) : ℝ) := by exact_mod_cast hsum
  rw [hreal, div_self (by positivity)]

/-- As `n → ∞`, the probability that the uniform random bipartite graph
`G_{n,n}(1/2)` admits a perfect matching tends to `1`. -/
theorem tendsto_bipartiteUniformGraphPMF_perfectMatching :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑' G, if ∃ N : G.Subgraph, N.IsPerfectMatching then
        (bipartiteUniformGraphPMF n G).toReal else 0)
      Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 138 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num) (by norm_num)
    simpa [mul_assoc] using hpow.const_mul (138 : ℝ)
  have hlower : Filter.Tendsto (fun n : ℕ ↦ 1 - 138 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro n
    linarith [bipartiteUniformGraphPMF_perfectMatching_add_no_perfectMatching n,
      bipartiteUniformGraphPMF_no_perfectMatching_le n]
  · intro n
    have hnn : 0 ≤ ∑' G, if ¬ ∃ N : G.Subgraph, N.IsPerfectMatching then
        (bipartiteUniformGraphPMF n G).toReal else 0 :=
      tsum_nonneg fun G ↦ by split_ifs <;> positivity
    linarith [bipartiteUniformGraphPMF_perfectMatching_add_no_perfectMatching n]

/-! ### Explicit small-size witnesses -/

/-- For `n = 1`, the probability that `G_{1,1}(1/2)` has a perfect matching is
exactly `1 / 2`. -/
theorem bipartiteUniformGraphPMF_perfectMatching_one :
    (∑' G, if ∃ N : G.Subgraph, N.IsPerfectMatching then
        (bipartiteUniformGraphPMF 1 G).toReal else 0) = 1 / 2 := by
  rw [bipartiteUniformGraphPMF_tsum_ite_toReal 1
    (fun G ↦ ∃ N : G.Subgraph, N.IsPerfectMatching)]
  have hfilter : (Finset.univ.filter fun M : Fin 1 → Fin 1 → Bool ↦
      ∃ N : (bipartiteAdjGraph M).Subgraph, N.IsPerfectMatching) = {fun _ _ ↦ true} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← hasLeftPerfectMatching_iff_exists_isPerfectMatching
        (bipartiteAdjGraph_isBipartiteWith M),
      hasLeftPerfectMatching_iff_exists_injective _ (bipartiteAdjGraph_isBipartiteWith M)]
    constructor
    · rintro ⟨f, _, hf⟩
      funext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      have h0 := hf 0; rw [Fin.eq_zero (f 0)] at h0; simpa using h0
    · rintro rfl; exact ⟨id, Function.injective_id, fun _ ↦ by simp⟩
  rw [hfilter]; norm_num

/-- For `n = 2`, the identity biadjacency matrix yields a bipartite graph with a
perfect matching, while the all-false matrix yields one without a perfect matching. -/
theorem bipartiteAdjGraph_two_witnesses :
    (∃ N : (bipartiteAdjGraph (fun i j : Fin 2 ↦ decide (i = j))).Subgraph,
      N.IsPerfectMatching) ∧
    (¬ ∃ N : (bipartiteAdjGraph (fun _ _ : Fin 2 ↦ false)).Subgraph,
      N.IsPerfectMatching) := by
  constructor
  · rw [← hasLeftPerfectMatching_iff_exists_isPerfectMatching
        (bipartiteAdjGraph_isBipartiteWith _),
      hasLeftPerfectMatching_iff_exists_injective _ (bipartiteAdjGraph_isBipartiteWith _)]
    exact ⟨id, Function.injective_id, fun i ↦ by simp⟩
  · rw [← hasLeftPerfectMatching_iff_exists_isPerfectMatching
        (bipartiteAdjGraph_isBipartiteWith _),
      hasLeftPerfectMatching_iff_exists_injective _ (bipartiteAdjGraph_isBipartiteWith _)]
    rintro ⟨f, _, hf⟩
    have h0 := hf 0; simp at h0

end

end SimpleGraph
