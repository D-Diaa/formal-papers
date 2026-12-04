module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kruskal–Katona Clique Bounds and Erdős–Bollobás–Nikiforov Joint Supersaturation

Quantitative clique and joint supersaturation above the Turán edge threshold on `SimpleGraph`,
building on `PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph`:

1. Kruskal–Katona upper bounds on clique counts:
   $|K_t(G)| \le (2 e(G))^{t/2} / t! \le (2^t / t!) e(G)^{t/2}$.
2. Deterministic joint-to-book double counting for $r = 2$ and $r \ge 4$, together with the
   $r = 3$ barrier family $K_2 \vee s K_2$ (`SimpleGraph.joinMatchingGraph`) satisfying
   $\mathrm{js}_4(K_2 \vee s K_2) \ge s$ while $\mathrm{bk}_3(K_2 \vee s K_2) \le 1$.
3. Quantitative clique supersaturation (`SimpleGraph.cliqueSupersat_card_cliqueFinset`): for
   $r \ge 1$ and $\varepsilon > 0$, $e(G) \ge (1 - 1/r + \varepsilon) n^2 / 2$ implies
   $|K_{r+1}(G)| \ge c_{\mathrm{cl}}(r, \varepsilon) n^{r+1}$.
4. Erdős–Bollobás–Nikiforov joint supersaturation (`SimpleGraph.jointConst_mul_le_jointSize`): for
   every $r \ge 2$, $e(G) > (1 - 1/r) n^2 / 2$ implies $\mathrm{js}_{r+1}(G) \ge c_r n^{r-1}$.
5. Concrete nontrivial witnesses on `⊤ : SimpleGraph (Fin 5)` and `joinMatchingGraph 2`.
-/

@[expose] public section

open Finset
open scoped FinsetFamily

namespace SimpleGraph

private lemma card_coe_set {V : Type*} (S : Finset V) : Fintype.card (S : Set V) = #S := by simp

private lemma insert_map_injective {V α : Type*} [DecidableEq V] (emb : α ↪ V) (x : V)
    {C₁ C₂ : Finset α} (h₁ : x ∉ C₁.map emb) (h₂ : x ∉ C₂.map emb)
    (heq : insert x (C₁.map emb) = insert x (C₂.map emb)) : C₁ = C₂ :=
  Finset.map_injective emb (by rw [← erase_insert h₁, ← erase_insert h₂, heq])

/-! ### 1. Kruskal–Katona Clique Bound and Joint-to-Book Double Counting -/

section KruskalKatonaCliquesAndJoints

/-- Every simple graph has a unique $0$-clique, namely the empty finset. -/
@[simp]
theorem card_cliqueFinset_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : #(G.cliqueFinset 0) = 1 := by
  have h : G.cliqueFinset 0 = {∅} := by
    ext C; simp only [mem_cliqueFinset_iff, isNClique_iff, card_eq_zero, mem_singleton]
    exact ⟨fun ⟨_, h0⟩ ↦ h0, by rintro rfl; exact ⟨by simp, rfl⟩⟩
  rw [h, card_singleton]

private lemma card_cliqueFinset_two_eq_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : #(G.cliqueFinset 2) = #G.edgeFinset := by
  have h2 : 2 * #(G.cliqueFinset 2) = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    let E2 := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
    have hE2 : #E2 = ∑ v : V, G.degree v := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
      congr 1; ext; simp [mem_neighborFinset]
    rw [← hE2]
    have hmaps : ∀ p ∈ E2, ({p.1, p.2} : Finset V) ∈ G.cliqueFinset 2 := fun p hp ↦
      mem_cliqueFinset_iff.mpr (isNClique_insert_of_adj (isNClique_singleton.mpr rfl) fun x hx ↦ by
        rw [mem_singleton.mp hx]; exact (mem_filter.mp hp).2)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ C ∈ G.cliqueFinset 2, #(E2.filter fun p ↦ ({p.1, p.2} : Finset V) = C) = 2 := by
      intro C hC; have hCcl := mem_cliqueFinset_iff.mp hC
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hCcl.card_eq
      have hadj : G.Adj a b := hCcl.isClique (by simp) (by simp) hab
      have hset : E2.filter (fun p ↦ ({p.1, p.2} : Finset V) = {a, b}) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩; simp only [E2, mem_filter, mem_product, mem_univ, true_and, mem_insert,
          mem_singleton, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro ⟨hxy, heq⟩
          have hx : x ∈ ({a, b} : Finset V) := heq ▸ by simp
          have hy : y ∈ ({a, b} : Finset V) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          all_goals first
            | exact (hxy.ne rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hadj, rfl⟩
          · exact ⟨hadj.symm, by ext w; simp; tauto⟩
      rw [hset, card_pair (by intro h; exact hab (congrArg Prod.fst h))]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma shadow_iterate_cliqueFinset_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t k : ℕ} (hkt : k ≤ t) :
    ∂^[k] (G.cliqueFinset t) ⊆ G.cliqueFinset (t - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']; intro S hS
    obtain ⟨C, hC, x, hxC, rfl⟩ := mem_shadow_iff.mp hS
    have hCcl := mem_cliqueFinset_iff.mp (ih (Nat.le_of_succ_le hkt) hC)
    exact mem_cliqueFinset_iff.mpr ⟨hCcl.isClique.subset (by simp),
      by rw [card_erase_of_mem hxC, hCcl.card_eq]; omega⟩

/-- **Kruskal–Katona clique count bound** (sharp form): for every integer $t \ge 2$,
$|K_t(G)| \le (2 e(G))^{t / 2} / t!$. -/
theorem card_cliqueFinset_le_two_mul_edges_rpow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    (#(G.cliqueFinset t) : ℝ) ≤
      ((2 * (#G.edgeFinset : ℝ)) ^ ((t : ℝ) / 2)) / (t.factorial : ℝ) := by
  by_cases h0 : #(G.cliqueFinset t) = 0
  · rw [h0, Nat.cast_zero]; positivity
  have hpos : (1 : ℝ) ≤ (#(G.cliqueFinset t) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  obtain ⟨x, hx_sub, hx_eq⟩ := Ring.exists_choose_real_eq (r := t) (by omega)
    (Nat.cast_nonneg #(G.cliqueFinset t))
  have htx : (t : ℝ) ≤ x := by
    by_contra! hlt
    have hlt_ch := Ring.strictMonoOn_choose_real (r := t) (by omega)
      (Set.mem_Ici.mpr hx_sub) (Set.mem_Ici.mpr (by exact_mod_cast Nat.sub_le t 1)) hlt
    dsimp only at hlt_ch
    rw [hx_eq, Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at hlt_ch; linarith
  have hsized : (G.cliqueFinset t : Set (Finset V)).Sized t := fun C hC ↦
    (mem_cliqueFinset_iff.mp (mem_coe.mp hC)).card_eq
  have hshad := Finset.choose_sub_le_card_shadow_iterate (k := t - 2) (by omega) htx hsized hx_eq.le
  rw [show t - (t - 2) = 2 by omega] at hshad
  have hsub2 : ∂^[t - 2] (G.cliqueFinset t) ⊆ G.cliqueFinset 2 := by
    have h := shadow_iterate_cliqueFinset_subset G (t := t) (k := t - 2) (Nat.sub_le t 2)
    rwa [show t - (t - 2) = 2 by omega] at h
  have hshad_le : (#(∂^[t - 2] (G.cliqueFinset t)) : ℝ) ≤ (#G.edgeFinset : ℝ) := by
    rw [← card_cliqueFinset_two_eq_card_edgeFinset]; exact_mod_cast card_le_card hsub2
  have hch2 : Ring.choose x 2 = x * (x - 1) / 2 := by
    rw [Ring.choose_real_eq_prod, Finset.prod_range_succ, Finset.prod_range_one]
    simp [Nat.factorial]
  set u : ℝ := x * (x - 1)
  have hu_le : u ≤ 2 * (#G.edgeFinset : ℝ) := by
    have := hshad.trans hshad_le; rw [hch2] at this; dsimp only [u]; linarith
  have hx2 : (2 : ℝ) ≤ x := le_trans (by exact_mod_cast ht) htx
  have hu_nonneg : 0 ≤ u := by dsimp only [u]; nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range (k + 2), (x - (i : ℝ)) :=
    Finset.prod_nonneg fun i hi ↦ by
      have : (i : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (mem_range.mp hi).le
      linarith
  have hprod_sq : (∏ i ∈ Finset.range (k + 2), (x - (i : ℝ))) ^ 2 ≤ u ^ (k + 2) := by
    have hsplit : ∏ i ∈ Finset.range (k + 2), (x - (i : ℝ)) =
        u * ∏ i ∈ Finset.range k, (x - ((i + 2 : ℕ) : ℝ)) := by
      rw [Finset.prod_range_succ', Finset.prod_range_succ']
      have hstep : ∏ i ∈ Finset.range k, (x - ((i + 1 + 1 : ℕ) : ℝ)) =
          ∏ i ∈ Finset.range k, (x - ((i + 2 : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      simp only [u, hstep]; ring
    rw [hsplit, mul_pow, ← Finset.prod_pow, pow_add, mul_comm (u ^ k)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
    calc ∏ i ∈ Finset.range k, (x - ((i + 2 : ℕ) : ℝ)) ^ 2
        ≤ ∏ _ ∈ Finset.range k, u := Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i hi ↦ by
          have hi' : ((i + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (mem_range.mp hi).le 2
          have : (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 2)
          have h1 : (x - ((i + 2 : ℕ) : ℝ)) ^ 2 ≤ (x - 1) ^ 2 := by nlinarith
          exact h1.trans (by dsimp only [u]; nlinarith)
      _ = u ^ k := by rw [Finset.prod_const, Finset.card_range]
  have hrpow_sq : ((2 * (#G.edgeFinset : ℝ)) ^ (((k + 2 : ℕ) : ℝ) / 2)) ^ 2 =
      (2 * (#G.edgeFinset : ℝ)) ^ (k + 2) := by
    have heq : (((k + 2 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), heq, Real.rpow_natCast]
  have hprod_le : ∏ i ∈ Finset.range (k + 2), (x - (i : ℝ)) ≤
      (2 * (#G.edgeFinset : ℝ)) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
    have hsq : (∏ i ∈ Finset.range (k + 2), (x - (i : ℝ))) ^ 2 ≤
        ((2 * (#G.edgeFinset : ℝ)) ^ (((k + 2 : ℕ) : ℝ) / 2)) ^ 2 :=
      hrpow_sq ▸ hprod_sq.trans (pow_le_pow_left₀ hu_nonneg hu_le (k + 2))
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (#G.edgeFinset : ℝ))
      (((k + 2 : ℕ) : ℝ) / 2)]
  rw [← hx_eq, Ring.choose_real_eq_prod]
  exact div_le_div_of_nonneg_right hprod_le (Nat.cast_nonneg _)

/-- **Kruskal–Katona clique count bound**: for $t \ge 2$,
$|K_t(G)| \le (2^t / t!) e(G)^{t / 2}$. -/
theorem card_cliqueFinset_le_two_pow_div_factorial_mul_edges_rpow {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    (#(G.cliqueFinset t) : ℝ) ≤
      ((2 : ℝ) ^ t / (t.factorial : ℝ)) * (#G.edgeFinset : ℝ) ^ ((t : ℝ) / 2) := by
  have h1 := card_cliqueFinset_le_two_mul_edges_rpow G ht
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _), mul_div_right_comm] at h1
  have h2 : (2 : ℝ) ^ ((t : ℝ) / 2) ≤ (2 : ℝ) ^ t := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma pairCliqueFinset_double_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) {u v : V} (huv : G.Adj u v) :
    (r - 1) * #(G.pairCliqueFinset (r + 1) u v) ≤
      #((G.induce (G.neighborSet u ∩ G.neighborSet v)).cliqueFinset (r - 2)) * G.genBookSize r := by
  let S : Set V := G.neighborSet u ∩ G.neighborSet v; let H : SimpleGraph S := G.induce S
  rw [show r + 1 = (r - 1) + 2 by omega, card_pairCliqueFinset_eq_card_cliqueFinset_induce G huv]
  change (r - 1) * #(H.cliqueFinset (r - 1)) ≤ #(H.cliqueFinset (r - 2)) * G.genBookSize r
  let pairs := ((H.cliqueFinset (r - 2)) ×ˢ (H.cliqueFinset (r - 1))).filter fun p ↦ p.1 ⊆ p.2
  have hleft : #pairs = (r - 1) * #(H.cliqueFinset (r - 1)) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hinner : ∀ C ∈ H.cliqueFinset (r - 1),
        (∑ A ∈ H.cliqueFinset (r - 2), if A ⊆ C then 1 else 0) = r - 1 := fun C hC ↦ by
      have hCcl := mem_cliqueFinset_iff.mp hC; rw [← Finset.card_filter]
      have hfilt : (H.cliqueFinset (r - 2)).filter (· ⊆ C) = C.powersetCard (r - 2) := by
        ext A; simp only [mem_filter, mem_cliqueFinset_iff, mem_powersetCard]
        exact ⟨fun ⟨hAcl, hAC⟩ ↦ ⟨hAC, hAcl.card_eq⟩,
          fun ⟨hAC, hc⟩ ↦ ⟨⟨hCcl.isClique.subset hAC, hc⟩, hAC⟩⟩
      rw [hfilt, card_powersetCard, hCcl.card_eq]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r - 1)
      rw [hm, show r - 2 = m by omega, Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hright : #pairs ≤ #(H.cliqueFinset (r - 2)) * G.genBookSize r := by
    rw [Finset.card_filter, Finset.sum_product]
    calc ∑ A ∈ H.cliqueFinset (r - 2), ∑ C ∈ H.cliqueFinset (r - 1), (if A ⊆ C then 1 else 0)
        ≤ ∑ _ ∈ H.cliqueFinset (r - 2), G.genBookSize r := Finset.sum_le_sum fun A hA ↦ by
          rw [← Finset.card_filter]; have hAcl := mem_cliqueFinset_iff.mp hA
          let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          have hKcl : G.IsNClique r (insert u (insert v (A.map emb))) := by
            have h1 := isNClique_insert_of_adj (isNClique_map_induce hAcl) fun x hx ↦ by
              obtain ⟨a, -, rfl⟩ := mem_map.mp hx; exact a.2.2
            have h2 := isNClique_insert_of_adj h1 fun x hx ↦ by
              rcases mem_insert.mp hx with rfl | hx
              · exact huv
              · obtain ⟨a, -, rfl⟩ := mem_map.mp hx; exact a.2.1
            simpa [show r - 2 + 1 + 1 = r by omega] using h2
          refine (Finset.card_le_card_of_injOn
            (fun C ↦ if h : (C \ A).Nonempty then h.choose.1 else u) (fun C hC ↦ ?_)
            (fun C₁ hC₁ C₂ hC₂ heq ↦ ?_)).trans (card_commonNeighbors_le_genBookSize hKcl)
          · obtain ⟨hCcl, hAC⟩ := mem_filter.mp (mem_coe.mp hC)
            have hCcl' := mem_cliqueFinset_iff.mp hCcl
            have hne : (C \ A).Nonempty := card_pos.mp (by
              rw [card_sdiff_of_subset hAC, hCcl'.card_eq, hAcl.card_eq]; omega)
            simp only [hne, ↓reduceDIte]; set w := hne.choose
            refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun x hxK ↦ ?_⟩)
            simp only [mem_insert, mem_map, emb, Function.Embedding.coeFn_mk] at hxK
            rcases hxK with rfl | rfl | ⟨a, ha, rfl⟩
            · exact w.2.1
            · exact w.2.2
            · exact hCcl'.isClique (hAC ha) (mem_sdiff.mp hne.choose_spec).1 fun h ↦
                (mem_sdiff.mp hne.choose_spec).2 (h.symm ▸ ha)
          · obtain ⟨hC₁, hAC₁⟩ := mem_filter.mp (mem_coe.mp hC₁)
            obtain ⟨hC₂, hAC₂⟩ := mem_filter.mp (mem_coe.mp hC₂)
            have hsd₁ : #(C₁ \ A) = 1 := by
              rw [card_sdiff_of_subset hAC₁, (mem_cliqueFinset_iff.mp hC₁).card_eq, hAcl.card_eq]
              omega
            have hsd₂ : #(C₂ \ A) = 1 := by
              rw [card_sdiff_of_subset hAC₂, (mem_cliqueFinset_iff.mp hC₂).card_eq, hAcl.card_eq]
              omega
            have hne₁ : (C₁ \ A).Nonempty := card_pos.mp (by omega)
            have hne₂ : (C₂ \ A).Nonempty := card_pos.mp (by omega)
            simp only [hne₁, hne₂, ↓reduceDIte] at heq
            have hw : hne₁.choose = hne₂.choose := Subtype.ext heq
            have h1 : C₁ \ A = {hne₁.choose} := (eq_of_subset_of_card_le
              (singleton_subset_iff.mpr hne₁.choose_spec) (by rw [hsd₁, card_singleton])).symm
            have h2 : C₂ \ A = {hne₂.choose} := (eq_of_subset_of_card_le
              (singleton_subset_iff.mpr hne₂.choose_spec) (by rw [hsd₂, card_singleton])).symm
            rw [← sdiff_union_of_subset hAC₁, ← sdiff_union_of_subset hAC₂, h1, h2, hw]
      _ = #(H.cliqueFinset (r - 2)) * G.genBookSize r := by rw [Finset.sum_const, smul_eq_mul]
  exact hleft ▸ hright

/-- At $r = 2$, the number of triangles containing an adjacent pair `(u, v)` is at most
`G.genBookSize 2`. -/
theorem card_pairCliqueFinset_three_le_genBookSize_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    #(G.pairCliqueFinset 3 u v) ≤ G.genBookSize 2 := by
  simpa using pairCliqueFinset_double_count G (r := 2) le_rfl huv

/-- Deterministic Kruskal–Katona double-counting bound for $r \ge 4$: if an adjacent pair
`(u, v)` lies in at least $M$ cliques of order $r + 1$, then
$\mathrm{bk}_r(G) \ge \frac{(r - 1)!}{2^{r - 2}} \cdot \frac{M}{e(G)^{(r - 2)/2}}$. -/
theorem le_genBookSize_of_pairCliqueFinset_ge_four_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r M : ℕ} (hr : 4 ≤ r) {u v : V} (huv : G.Adj u v)
    (hM : M ≤ #(G.pairCliqueFinset (r + 1) u v)) :
    (((r - 1).factorial : ℝ) / (2 : ℝ) ^ (r - 2)) * (M : ℝ) /
        (#G.edgeFinset : ℝ) ^ (((r - 2 : ℕ) : ℝ) / 2) ≤ (G.genBookSize r : ℝ) := by
  let H := G.induce (G.neighborSet u ∩ G.neighborSet v)
  have hM_dc : ((r - 1 : ℕ) : ℝ) * (M : ℝ) ≤
      (#(H.cliqueFinset (r - 2)) : ℝ) * (G.genBookSize r : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left (r - 1) hM).trans
      (pairCliqueFinset_double_count G (by omega) huv)
  have hH_edges : #H.edgeFinset ≤ #G.edgeFinset :=
    card_le_card_of_injOn (Sym2.map Subtype.val) (fun e he ↦ by
      rw [mem_coe, mem_edgeFinset] at he ⊢; induction e with | h _ _ => exact he)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
  have hkk_G : (#(H.cliqueFinset (r - 2)) : ℝ) ≤ ((2 : ℝ) ^ (r - 2) / ((r - 2).factorial : ℝ)) *
      (#G.edgeFinset : ℝ) ^ (((r - 2 : ℕ) : ℝ) / 2) :=
    (card_cliqueFinset_le_two_pow_div_factorial_mul_edges_rpow H (t := r - 2) (by omega)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hH_edges) (by positivity))
        (by positivity))
  have hm_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨s(u, v), mem_edgeFinset.mpr huv⟩
  have hrpow_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) ^ (((r - 2 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos hm_pos _
  have hcomb := hM_dc.trans (mul_le_mul_of_nonneg_right hkk_G (Nat.cast_nonneg _))
  have hfact : ((r - 1).factorial : ℝ) = ((r - 1 : ℕ) : ℝ) * ((r - 2).factorial : ℝ) := by
    rw [show r - 1 = (r - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  rw [div_le_iff₀ hrpow_pos, hfact]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r - 2) := by positivity
  have hfpos : (0 : ℝ) < ((r - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hscaled := mul_le_mul_of_nonneg_left hcomb (div_nonneg hfpos.le h2pos.le)
  have hrhs : ((r - 2).factorial : ℝ) / (2 : ℝ) ^ (r - 2) *
      (((2 : ℝ) ^ (r - 2) / ((r - 2).factorial : ℝ)) *
        (#G.edgeFinset : ℝ) ^ (((r - 2 : ℕ) : ℝ) / 2) * (G.genBookSize r : ℝ)) =
      (G.genBookSize r : ℝ) * (#G.edgeFinset : ℝ) ^ (((r - 2 : ℕ) : ℝ) / 2) := by
    field_simp [h2pos.ne', hfpos.ne']
  linarith [show ((r - 2).factorial : ℝ) / (2 : ℝ) ^ (r - 2) * (((r - 1 : ℕ) : ℝ) * (M : ℝ)) =
    ((r - 1 : ℕ) : ℝ) * ((r - 2).factorial : ℝ) / (2 : ℝ) ^ (r - 2) * (M : ℝ) by ring]

/-- The $r = 3$ barrier graph $K_2 \vee s K_2$, constructed via `SimpleGraph.joinCliqueUnion`. -/
def joinMatchingGraph (s : ℕ) : SimpleGraph (Fin 2 ⊕ Σ _ : Fin s, Fin 2) :=
  joinCliqueUnion 2 (fun _ : Fin s ↦ 2)

/-- Definitional unfolding of `SimpleGraph.joinMatchingGraph`. -/
theorem joinMatchingGraph_def (s : ℕ) :
    joinMatchingGraph s = joinCliqueUnion 2 (fun _ : Fin s ↦ 2) := rfl

/-- Decidability of adjacency in `SimpleGraph.joinMatchingGraph`. -/
instance instDecidableRelJoinMatchingGraphAdj (s : ℕ) : DecidableRel (joinMatchingGraph s).Adj :=
  instDecidableRelJoinCliqueUnionAdj 2 (fun _ : Fin s ↦ 2)

/-- The graph $K_2 \vee s K_2$ has exactly $1 + 5s$ edges. -/
theorem card_edgeFinset_joinMatchingGraph (s : ℕ) :
    #(joinMatchingGraph s).edgeFinset = 1 + 5 * s := by
  have h := card_edgeFinset_joinCliqueUnion 2 (fun _ : Fin s ↦ 2)
  change #(joinMatchingGraph s).edgeFinset = _ at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.choose_self] at h
  omega

/-- The spine edge of $K_2 \vee s K_2$ lies in at least $s$ cliques of order $4$. -/
theorem le_jointSize_four_joinMatchingGraph (s : ℕ) :
    s ≤ (joinMatchingGraph s).jointSize 4 := by
  have hadj : (joinMatchingGraph s).Adj (.inl 0) (.inl 1) := by simp [joinMatchingGraph_def]
  let mk4 (i : Fin s) : Finset (Fin 2 ⊕ Σ _ : Fin s, Fin 2) :=
    {.inl 0, .inl 1, .inr ⟨i, 0⟩, .inr ⟨i, 1⟩}
  have hle : #(Finset.univ : Finset (Fin s)) ≤
      #((joinMatchingGraph s).pairCliqueFinset 4 (.inl 0) (.inl 1)) := by
    refine Finset.card_le_card_of_injOn mk4 (fun i _ ↦ ?_) (fun i _ j _ h ↦ ?_)
    · refine mem_coe.mpr (mem_pairCliqueFinset.mpr ⟨⟨fun x hx y hy hxy ↦ ?_, ?_⟩,
        by simp [mk4], by simp [mk4]⟩)
      · simp only [mk4, coe_insert, coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals first
          | exact (hxy rfl).elim | exact joinCliqueUnion_adj_inl_inr _ _
          | exact joinCliqueUnion_adj_inr_inl _ _ | exact joinCliqueUnion_adj_inl.mpr (by decide)
          | exact joinCliqueUnion_adj_inr.mpr ⟨by simp, rfl⟩
      · dsimp only [mk4]; repeat rw [card_insert_of_notMem (by simp)]
        rw [card_singleton]
    · have hmem : (Sum.inr ⟨i, 0⟩ : Fin 2 ⊕ Σ _ : Fin s, Fin 2) ∈ mk4 j := h ▸ by simp [mk4]
      simp only [mk4, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Sigma.mk.injEq,
        false_or] at hmem
      rcases hmem with ⟨hij, _⟩ | ⟨hij, _⟩ <;> exact hij
  rw [card_univ, Fintype.card_fin] at hle
  exact hle.trans (card_pairCliqueFinset_le_jointSize hadj)

/-- Every $3$-clique of $K_2 \vee s K_2$ has at most $1$ common neighbor, so
$\mathrm{bk}_3(K_2 \vee s K_2) \le 1$. -/
theorem genBookSize_three_joinMatchingGraph_le_one (s : ℕ) :
    (joinMatchingGraph s).genBookSize 3 ≤ 1 := by
  refine Finset.sup_le fun K hK ↦ Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  have hKcl := mem_cliqueFinset_iff.mp hK
  have hw₁_adj := (mem_filter.mp hw₁).2; have hw₂_adj := (mem_filter.mp hw₂).2
  have hw₁_n : w₁ ∉ K := fun h ↦ (joinMatchingGraph s).loopless.irrefl w₁ (hw₁_adj w₁ h)
  have hw₂_n : w₂ ∉ K := fun h ↦ (joinMatchingGraph s).loopless.irrefl w₂ (hw₂_adj w₂ h)
  have hex_inr : ∃ u ∈ K, ∃ i : Fin s, ∃ a : Fin 2, u = .inr ⟨i, a⟩ := by
    by_contra! hall
    have hsub : K ⊆ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := fun x hx ↦ by
      rcases x with u | ⟨i, a⟩
      · exact mem_map.mpr ⟨u, mem_univ u, rfl⟩
      · exact (hall _ hx i a rfl).elim
    have hle : #K ≤ 2 := (card_le_card hsub).trans (by simp)
    rw [hKcl.card_eq] at hle; omega
  obtain ⟨u₀, hu₀K, i₀, a₀, rfl⟩ := hex_inr
  have hK_fib : ∀ x ∈ K, ∀ j : Fin s, ∀ b : Fin 2, x = .inr ⟨j, b⟩ → j = i₀ := fun x hx j b hxb ↦ by
    by_cases hxe : x = .inr ⟨i₀, a₀⟩
    · rw [hxb] at hxe; exact (Sigma.mk.inj_iff.mp (Sum.inr.inj hxe)).1
    · have hadj := hKcl.isClique hx hu₀K hxe; rw [hxb] at hadj; exact hadj.2
  rcases w₁ with u₁ | ⟨i₁, b₁⟩ <;> rcases w₂ with u₂ | ⟨i₂, b₂⟩
  · by_cases h12 : u₁ = u₂
    · rw [h12]
    · exfalso
      have hsub : K ⊆ ({.inr ⟨i₀, 0⟩, .inr ⟨i₀, 1⟩} : Finset _) := fun x hx ↦ by
        rcases x with c | ⟨j, b⟩
        · have : c ≠ u₁ := fun h ↦ hw₁_n (h ▸ hx); have : c ≠ u₂ := fun h ↦ hw₂_n (h ▸ hx)
          fin_cases u₁ <;> fin_cases u₂ <;> fin_cases c <;> simp_all
        · obtain rfl := hK_fib _ hx j b rfl; fin_cases b <;> simp
      have hle := (card_le_card hsub).trans card_le_two; rw [hKcl.card_eq] at hle; omega
  · exfalso; obtain rfl : i₂ = i₀ := (hw₂_adj _ hu₀K).2.symm
    have hsub : K ⊆ ({.inl (1 - u₁), .inr ⟨i₂, 1 - b₂⟩} : Finset _) := fun x hx ↦ by
      rcases x with c | ⟨j, b⟩
      · have : c ≠ u₁ := fun h ↦ hw₁_n (h ▸ hx); fin_cases u₁ <;> fin_cases c <;> simp_all
      · obtain rfl := hK_fib _ hx j b rfl
        have : b ≠ b₂ := fun h ↦ hw₂_n (h ▸ hx); fin_cases b₂ <;> fin_cases b <;> simp_all
    have hle := (card_le_card hsub).trans card_le_two; rw [hKcl.card_eq] at hle; omega
  · exfalso; obtain rfl : i₁ = i₀ := (hw₁_adj _ hu₀K).2.symm
    have hsub : K ⊆ ({.inl (1 - u₂), .inr ⟨i₁, 1 - b₁⟩} : Finset _) := fun x hx ↦ by
      rcases x with c | ⟨j, b⟩
      · have : c ≠ u₂ := fun h ↦ hw₂_n (h ▸ hx); fin_cases u₂ <;> fin_cases c <;> simp_all
      · obtain rfl := hK_fib _ hx j b rfl
        have : b ≠ b₁ := fun h ↦ hw₁_n (h ▸ hx); fin_cases b₁ <;> fin_cases b <;> simp_all
    have hle := (card_le_card hsub).trans card_le_two; rw [hKcl.card_eq] at hle; omega
  · obtain rfl : i₁ = i₀ := (hw₁_adj _ hu₀K).2.symm
    obtain rfl : i₂ = i₁ := (hw₂_adj _ hu₀K).2.symm
    have : b₁ ≠ a₀ := fun h ↦ hw₁_n (h ▸ hu₀K); have : b₂ ≠ a₀ := fun h ↦ hw₂_n (h ▸ hu₀K)
    have : b₁ = b₂ := by fin_cases a₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp_all
    rw [this]

end KruskalKatonaCliquesAndJoints

/-! ### 2. Clique and Erdős–Bollobás–Nikiforov Joint Supersaturation -/

section JointSupersaturation

private lemma card_edgeFinset_induce_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    #((G.induce ((S.erase v : Finset V) : Set V)).edgeFinset) +
      (G.induce (S : Set V)).degree ⟨v, hv⟩ = #((G.induce (S : Set V)).edgeFinset) := by
  let H := G.induce (S : Set V); let H' := G.induce ((S.erase v : Finset V) : Set V)
  let v₀ : (S : Set V) := ⟨v, hv⟩
  let inc : Finset (Sym2 (S : Set V)) := H.edgeFinset.filter fun e ↦ v₀ ∈ e
  let noninc : Finset (Sym2 (S : Set V)) := H.edgeFinset.filter fun e ↦ v₀ ∉ e
  have h1 : #inc = H.degree v₀ := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_nbij (fun w : (S : Set V) ↦ s(v₀, w))
      (fun w hw ↦ by
        dsimp only; exact mem_coe.mpr (mem_filter.mpr
          ⟨mem_edgeFinset.mpr ((mem_neighborFinset H v₀ w).mp (mem_coe.mp hw)), by simp⟩))
      (fun w₁ _ w₂ _ h ↦ by
        dsimp only at h; simp only [Sym2.eq_iff] at h
        exact h.elim (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, h2⟩ ↦ h2.trans h1)) (fun e he ↦ ?_)).symm
    obtain ⟨heE, hve⟩ := mem_filter.mp (mem_coe.mp he)
    rw [mem_edgeFinset] at heE; induction e with | h a b =>
    rcases Sym2.mem_iff.mp hve with ha | hb
    · subst ha; exact ⟨b, mem_coe.mpr ((mem_neighborFinset H v₀ b).mpr heE), rfl⟩
    · subst hb; exact ⟨a, mem_coe.mpr ((mem_neighborFinset H v₀ a).mpr heE.symm), Sym2.eq_swap⟩
  have h2 : #noninc = #H'.edgeFinset := by
    let emb : ((S.erase v : Finset V) : Set V) ↪ (S : Set V) :=
      ⟨fun x ↦ ⟨x.1, mem_of_mem_erase x.2⟩,
        fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    refine (card_nbij (Sym2.map emb) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective emb.injective h) (fun e he ↦ ?_)).symm
    · rw [mem_coe, mem_edgeFinset] at he; induction e with | h a b =>
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun hm ↦ ?_⟩)
      rcases Sym2.mem_iff.mp hm with h | h
      · exact ne_of_mem_erase a.2 (congrArg Subtype.val h.symm)
      · exact ne_of_mem_erase b.2 (congrArg Subtype.val h.symm)
    · obtain ⟨heE, hve⟩ := mem_filter.mp (mem_coe.mp he)
      rw [mem_edgeFinset] at heE; induction e with | h a b =>
      have hav : a.1 ≠ v := fun h ↦ hve (by
        have : a = v₀ := Subtype.ext h; rw [this]; exact Sym2.mem_mk_left _ _)
      have hbv : b.1 ≠ v := fun h ↦ hve (by
        have : b = v₀ := Subtype.ext h; rw [this]; exact Sym2.mem_mk_right _ _)
      exact ⟨s(⟨a.1, mem_erase.mpr ⟨hav, a.2⟩⟩, ⟨b.1, mem_erase.mpr ⟨hbv, b.2⟩⟩),
        mem_coe.mpr (mem_edgeFinset.mpr heE), rfl⟩
  rw [← h1, ← h2, add_comm, card_filter_add_card_filter_not]

/-- Explicit positive constant for inductive clique supersaturation above density
$1 - 1 / r + \varepsilon$. -/
noncomputable def cliqueSupersatConst : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, ε => ε / 2
  | r + 2, ε => (ε / (4 : ℝ) ^ (r + 3)) * cliqueSupersatConst (r + 1) (ε / 2)

/-- Positivity of `SimpleGraph.cliqueSupersatConst r ε` for all `r : ℕ` and `ε > 0`. -/
theorem cliqueSupersatConst_pos (r : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < cliqueSupersatConst r ε := by
  induction r generalizing ε with
  | zero => norm_num [cliqueSupersatConst]
  | succ r ih =>
    cases r with
    | zero => dsimp only [cliqueSupersatConst]; linarith
    | succ r =>
      dsimp only [cliqueSupersatConst]
      exact mul_pos (by positivity) (ih (by linarith))

/-- **Clique supersaturation above the Turán threshold**: for $r \ge 1$ and $\varepsilon > 0$,
every graph on $n$ vertices with $e(G) \ge (1 - 1 / r + \varepsilon) n^2 / 2$ contains at least
`cliqueSupersatConst r ε * n ^ (r + 1)` cliques of order $r + 1$. -/
theorem cliqueSupersat_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (hm : (1 - 1 / (r : ℝ) + ε) * (Fintype.card V : ℝ) ^ 2 / 2 ≤ (#G.edgeFinset : ℝ)) :
    cliqueSupersatConst r ε * (Fintype.card V : ℝ) ^ (r + 1) ≤ (#(G.cliqueFinset (r + 1)) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k generalizing V ε with
  | zero =>
    rw [Nat.zero_add, show (1 + 1 : ℕ) = 2 by rfl, card_cliqueFinset_two_eq_card_edgeFinset]
    dsimp only [cliqueSupersatConst]; norm_num at hm; linarith
  | succ k ih =>
    set r' : ℕ := k + 1; set n := Fintype.card V
    rw [show k + 1 + 1 = r' + 1 by omega] at hm ⊢
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, Nat.cast_zero, zero_pow (Nat.succ_ne_zero _), mul_zero]; exact Nat.cast_nonneg _
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hε_le : ε ≤ 1 / 2 := by
      have he_le : (#G.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have h1 : 2 * #G.edgeFinset ≤ n * (n - 1) := by
          have := Nat.mul_le_mul_left 2 G.card_edgeFinset_le_card_choose_two
          rwa [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd] at this
        have h2 : (2 * #G.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast h1.trans ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm)
        linarith
      have h1r : (1 / ((r' + 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ r' + 1))
      nlinarith [sq_pos_of_pos hn_posR]
    set t : ℕ := Nat.floor (ε * (n : ℝ) / 4) + 1
    have ht_gt : ε * (n : ℝ) / 4 < (t : ℝ) := by
      dsimp only [t]; push_cast; exact Nat.lt_floor_add_one _
    have ht_le : ((t - 1 : ℕ) : ℝ) ≤ ε * (n : ℝ) / 4 := by
      dsimp only [t]; rw [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
    have hpeel : ∀ m : ℕ, ∀ S : Finset V, m + (n - #S) ≤ t →
        (#G.edgeFinset : ℝ) - ((n - #S : ℕ) : ℝ) * (n : ℝ) ≤
          (#((G.induce (S : Set V)).edgeFinset) : ℝ) →
        (m : ℝ) * (cliqueSupersatConst r' (ε / 2) * ((n : ℝ) / 4) ^ (r' + 1)) ≤
          (#((G.induce (S : Set V)).cliqueFinset (r' + 2)) : ℝ) := by
      intro m; induction m with
      | zero => intro _ _ _; rw [Nat.cast_zero, zero_mul]; exact Nat.cast_nonneg _
      | succ m ihm =>
        intro S hmS hSe
        have hdrop : ((n - #S : ℕ) : ℝ) ≤ ε * (n : ℝ) / 4 :=
          (Nat.cast_le.mpr (by omega : n - #S ≤ t - 1)).trans ht_le
        have hS_ge : (n : ℝ) / 2 ≤ (#S : ℝ) := by
          have hle : #S ≤ n := card_le_univ S
          have : ((n - #S : ℕ) : ℝ) = (n : ℝ) - (#S : ℝ) := Nat.cast_sub hle
          nlinarith
        have hS_pos : 0 < #S := by
          have : (0 : ℝ) < (#S : ℝ) := by linarith
          exact_mod_cast this
        set H := G.induce (S : Set V)
        have hcardH : Fintype.card (S : Set V) = #S := card_coe_set S
        have : Nonempty (S : Set V) := Fintype.card_pos_iff.mp (hcardH ▸ hS_pos)
        obtain ⟨x, -, hx_max⟩ :=
          Finset.exists_max_image Finset.univ (fun v ↦ H.degree v) Finset.univ_nonempty
        set D := H.degree x; set B := H.neighborFinset x; set HB := H.induce (B : Set (S : Set V))
        have hcardHB : Fintype.card (B : Set (S : Set V)) = D := by
          rw [card_coe_set, card_neighborFinset_eq_degree]
        have hH_e :
            (1 - 1 / ((r' + 1 : ℕ) : ℝ) + ε / 2) * (#S : ℝ) ^ 2 / 2 ≤ (#H.edgeFinset : ℝ) := by
          have hSn2 : (#S : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_univ S) 2
          have hcoef : (0 : ℝ) ≤ 1 - 1 / ((r' + 1 : ℕ) : ℝ) + ε / 2 := by
            have : 1 / ((r' + 1 : ℕ) : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ r' + 1)) (by positivity)
            linarith
          nlinarith
        have hD_ge : (n : ℝ) / 4 ≤ (D : ℝ) := by
          have h2m : (2 * #H.edgeFinset : ℝ) ≤ (#S : ℝ) * (D : ℝ) := by
            exact_mod_cast (by
              rw [← H.sum_degrees_eq_twice_card_edges, ← hcardH]
              exact (Finset.sum_le_sum fun v _ ↦ hx_max v (mem_univ v)).trans_eq (by simp [D]) :
              2 * #H.edgeFinset ≤ #S * D)
          have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / ((r' + 1 : ℕ) : ℝ) := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
              (show (2 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ r' + 1))
            linarith
          have : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS_pos
          nlinarith
        have hHB_e : (1 - 1 / (r' : ℝ) + ε / 2) * (Fintype.card (B : Set (S : Set V)) : ℝ) ^ 2 / 2 ≤
            (#HB.edgeFinset : ℝ) := by
          have hpar := edgeFinset_induce_neighbor_excess H (r := r') (by omega) x
            fun w ↦ hx_max w (mem_univ w)
          rw [hcardH] at hpar; rw [hcardHB]
          have hDS : (D : ℝ) ^ 2 ≤ (#S : ℝ) ^ 2 := by
            have : D ≤ #S := by
              dsimp only [D]; rw [← hcardH, ← card_neighborFinset_eq_degree]; exact card_le_univ _
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast this) 2
          have hsq : 0 ≤ (((r' + 1 : ℕ) : ℝ) / (2 * (r' : ℝ))) *
              ((D : ℝ) - (r' : ℝ) / ((r' + 1 : ℕ) : ℝ) * (#S : ℝ)) ^ 2 := by positivity
          nlinarith
        have hIH_HB := ih HB (by linarith : 0 < ε / 2) (by omega) hHB_e
        rw [hcardHB] at hIH_HB
        have hHB_lb : cliqueSupersatConst r' (ε / 2) * ((n : ℝ) / 4) ^ (r' + 1) ≤
            (#(HB.cliqueFinset (r' + 1)) : ℝ) :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD_ge _)
            (cliqueSupersatConst_pos r' (by linarith)).le).trans hIH_HB
        let S' := S.erase x.1; set H' := G.induce (S' : Set V)
        have hS'_e :
            (#G.edgeFinset : ℝ) - ((n - #S' : ℕ) : ℝ) * (n : ℝ) ≤ (#H'.edgeFinset : ℝ) := by
          have hR : (#H'.edgeFinset : ℝ) + (D : ℝ) = (#H.edgeFinset : ℝ) := by
            exact_mod_cast card_edgeFinset_induce_erase G x.2
          have hDn : (D : ℝ) ≤ (n : ℝ) := by
            have : D ≤ #S := by
              dsimp only [D]; rw [← hcardH, ← card_neighborFinset_eq_degree]; exact card_le_univ _
            exact_mod_cast this.trans (card_le_univ S)
          have hleS : #S ≤ n := card_le_univ S
          have hsub : ((n - #S' : ℕ) : ℝ) = ((n - #S : ℕ) : ℝ) + 1 := by
            have : #S' = #S - 1 := card_erase_of_mem x.2
            exact_mod_cast (by omega : n - #S' = n - #S + 1)
          rw [hsub]; nlinarith
        have hS'_ih := ihm S' (by rw [card_erase_of_mem x.2]; omega) hS'_e
        have hsplit : #(HB.cliqueFinset (r' + 1)) + #(H'.cliqueFinset (r' + 2)) ≤
            #(H.cliqueFinset (r' + 2)) := by
          have h1 : #(HB.cliqueFinset (r' + 1)) ≤ #((H.cliqueFinset (r' + 2)).filter (x ∈ ·)) := by
            let embB : (B : Set (S : Set V)) ↪ (S : Set V) := ⟨Subtype.val, Subtype.val_injective⟩
            have hx_n : ∀ C : Finset (B : Set (S : Set V)), x ∉ C.map embB := fun C h ↦ by
              obtain ⟨y, -, hy⟩ := mem_map.mp h
              exact H.loopless.irrefl x (hy ▸ (mem_neighborFinset H x y.1).mp y.2)
            refine Finset.card_le_card_of_injOn (fun C ↦ insert x (C.map embB)) (fun C hC ↦ ?_)
              (fun C₁ _ C₂ _ heq ↦ insert_map_injective embB x (hx_n C₁) (hx_n C₂) heq)
            have hcl := isNClique_insert_of_adj
              (isNClique_map_induce (mem_cliqueFinset_iff.mp (mem_coe.mp hC))) fun u hu ↦ by
                obtain ⟨v, -, rfl⟩ := mem_map.mp hu; exact (mem_neighborFinset H x v.1).mp v.2
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hcl, mem_insert_self x _⟩)
          have h2 : #(H'.cliqueFinset (r' + 2)) ≤ #((H.cliqueFinset (r' + 2)).filter (x ∉ ·)) := by
            let emb' : (S' : Set V) ↪ (S : Set V) :=
              ⟨fun z ↦ ⟨z.1, mem_of_mem_erase z.2⟩,
                fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
            refine Finset.card_le_card_of_injOn (fun C ↦ C.map emb') (fun C hC ↦ ?_)
              (fun _ _ _ _ h ↦ Finset.map_injective emb' h)
            have hCcl := mem_cliqueFinset_iff.mp (mem_coe.mp hC)
            refine mem_coe.mpr (mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ ?_,
              by rw [card_map, hCcl.card_eq]⟩, fun hxC ↦ ?_⟩)
            · simp only [coe_map, Set.mem_image, mem_coe, emb'] at ha hb
              obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
              exact hCcl.isClique hu hv fun h ↦ hab (congrArg emb' h)
            · obtain ⟨z, -, hz⟩ := mem_map.mp hxC
              exact ne_of_mem_erase z.2 (congrArg Subtype.val hz)
          calc #(HB.cliqueFinset (r' + 1)) + #(H'.cliqueFinset (r' + 2))
              ≤ #((H.cliqueFinset (r' + 2)).filter (x ∈ ·)) +
                  #((H.cliqueFinset (r' + 2)).filter (x ∉ ·)) := Nat.add_le_add h1 h2
            _ = #(H.cliqueFinset (r' + 2)) := card_filter_add_card_filter_not _
        have hsplitR : (#(HB.cliqueFinset (r' + 1)) : ℝ) + (#(H'.cliqueFinset (r' + 2)) : ℝ) ≤
            (#(H.cliqueFinset (r' + 2)) : ℝ) := by exact_mod_cast hsplit
        push_cast; linarith
    have htot := hpeel t Finset.univ (by simp [n]) (by rw [card_edgeFinset_induce_univ]; simp [n])
    have huniv_cl : #((G.induce ((Finset.univ : Finset V) : Set V)).cliqueFinset (r' + 2)) ≤
        #(G.cliqueFinset (r' + 2)) :=
      Finset.card_le_card_of_injOn (fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩)
        (fun C hC ↦ mem_coe.mpr (mem_cliqueFinset_iff.mpr
          (isNClique_map_induce (mem_cliqueFinset_iff.mp (mem_coe.mp hC)))))
        (fun _ _ _ _ h ↦ Finset.map_injective _ h)
    have hunivR : (#((G.induce ((Finset.univ : Finset V) : Set V)).cliqueFinset (r' + 2)) : ℝ) ≤
        (#(G.cliqueFinset (r' + 2)) : ℝ) := by exact_mod_cast huniv_cl
    have hconst : cliqueSupersatConst (r' + 1) ε * (n : ℝ) ^ (r' + 2) =
        (ε * (n : ℝ) / 4) * (cliqueSupersatConst r' (ε / 2) * ((n : ℝ) / 4) ^ (r' + 1)) := by
      have : cliqueSupersatConst (r' + 1) ε =
          (ε / (4 : ℝ) ^ (r' + 2)) * cliqueSupersatConst r' (ε / 2) := by
        dsimp only [r']; rfl
      rw [this, div_pow]; ring
    have hcpos : 0 ≤ cliqueSupersatConst r' (ε / 2) * ((n : ℝ) / 4) ^ (r' + 1) :=
      mul_nonneg (cliqueSupersatConst_pos r' (by linarith)).le (by positivity)
    rw [hconst]; nlinarith

private lemma not_cliqueFree_of_turan_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hm : (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 < (#G.edgeFinset : ℝ)) :
    ¬ G.CliqueFree (r + 1) := fun hcf ↦ by
  have h2 : (2 * r * #G.edgeFinset : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul_left (2 * r) hcf.card_edgeFinset_le).trans mul_turanNumber_le
  rw [Nat.cast_sub hr, Nat.cast_one] at h2
  have hr0 : (0 : ℝ) < r := by positivity
  have hm' := mul_lt_mul_of_pos_left hm (by positivity : (0 : ℝ) < 2 * r)
  have hsimp : 2 * (r : ℝ) * ((1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2) =
      ((r : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by field_simp [hr0.ne']
  linarith

/-- Explicit positive constant `jointConst r` for the Erdős–Bollobás–Nikiforov joint
supersaturation theorem. -/
noncomputable def jointConst : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1 / 6
  | r + 1 =>
    let δ : ℝ := 1 / (8 * ((r + 1 : ℕ) : ℝ) ^ 2)
    min (1 / ((32 * (r + 1) ^ 2 : ℕ) : ℝ) ^ r)
      (min (cliqueSupersatConst (r + 1) (δ / 8) * (1 / 6 : ℝ) ^ r)
        (min (cliqueSupersatConst r (δ ^ 2) * (1 / 6 : ℝ) ^ r)
          (min (cliqueSupersatConst (r - 1) (δ ^ 2) * (1 / 6 : ℝ) ^ r)
            (jointConst r * (1 / (8 * ((r + 1 : ℕ) : ℝ))) * (1 / 6 : ℝ) ^ (r - 1)))))

/-- Positivity of `SimpleGraph.jointConst r` for every `r : ℕ`. -/
theorem jointConst_pos (r : ℕ) : 0 < jointConst r := by
  induction r with
  | zero => norm_num [jointConst]
  | succ r ih =>
    cases r with
    | zero => norm_num [jointConst]
    | succ r =>
      cases r with
      | zero => norm_num [jointConst]
      | succ r =>
        unfold jointConst
        have hδ : (0 : ℝ) < 1 / (8 * ((r + 3 : ℕ) : ℝ) ^ 2) := by positivity
        have h1 := cliqueSupersatConst_pos (r + 3) (by positivity :
          0 < 1 / (8 * ((r + 3 : ℕ) : ℝ) ^ 2) / 8)
        have h2 := cliqueSupersatConst_pos (r + 2) (sq_pos_of_pos hδ)
        have h3 := cliqueSupersatConst_pos (r + 1) (sq_pos_of_pos hδ)
        exact lt_min (by positivity) (lt_min (mul_pos h1 (by positivity))
          (lt_min (mul_pos h2 (by positivity)) (lt_min (mul_pos h3 (by positivity))
            (mul_pos (mul_pos ih (by positivity)) (by positivity)))))

private lemma jointSize_induce_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (s : ℕ) :
    (G.induce (S : Set V)).jointSize s ≤ G.jointSize s := by
  refine Finset.sup_le fun p hp ↦ ?_
  let emb : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine (Finset.card_le_card_of_injOn (fun C ↦ C.map emb) (fun C hC ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective emb h)).trans
      (card_pairCliqueFinset_le_jointSize (mem_filter.mp hp).2)
  obtain ⟨hCcl, h1, h2⟩ := mem_pairCliqueFinset.mp (mem_coe.mp hC)
  exact mem_coe.mpr (mem_pairCliqueFinset.mpr ⟨isNClique_map_induce hCcl,
    mem_map.mpr ⟨p.1, h1, rfl⟩, mem_map.mpr ⟨p.2, h2, rfl⟩⟩)

private lemma card_cliqueFinset_le_sq_mul_jointSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : 2 ≤ s) :
    #(G.cliqueFinset s) ≤ Fintype.card V ^ 2 * G.jointSize s := by
  let E := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  calc #(G.cliqueFinset s) = ∑ _ ∈ G.cliqueFinset s, 1 := by simp
    _ ≤ ∑ C ∈ G.cliqueFinset s, #(E.filter fun p ↦ p.1 ∈ C ∧ p.2 ∈ C) :=
        Finset.sum_le_sum fun C hC ↦ by
          have hCcl := mem_cliqueFinset_iff.mp hC
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hCcl.card_eq]; omega)
          exact card_pos.mpr ⟨(u, v), mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hCcl.isClique hu hv huv⟩,
              hu, hv⟩⟩
    _ = ∑ p ∈ E, #(G.pairCliqueFinset s p.1 p.2) := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [pairCliqueFinset_def, Finset.card_filter]
    _ ≤ ∑ _ ∈ E, G.jointSize s := Finset.sum_le_sum fun p hp ↦
        card_pairCliqueFinset_le_jointSize (mem_filter.mp hp).2
    _ = #E * G.jointSize s := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card V ^ 2 * G.jointSize s := Nat.mul_le_mul_right _
        ((card_le_card (filter_subset _ _)).trans_eq (by simp [sq]))

private lemma exists_peeled_subset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hm : (1 - 1 / ((r + 1 : ℕ) : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 < (#G.edgeFinset : ℝ))
    (hn : 32 * (r + 1) ^ 2 ≤ Fintype.card V) :
    let δ : ℝ := 1 / (8 * ((r + 1 : ℕ) : ℝ) ^ 2)
    ∃ S : Finset V, Fintype.card V / 2 ≤ #S ∧
      (1 - 1 / ((r + 1 : ℕ) : ℝ)) * (#S : ℝ) ^ 2 / 2 < (#((G.induce (S : Set V)).edgeFinset) : ℝ) ∧
      ((1 - 1 / ((r + 1 : ℕ) : ℝ) + δ / 8) * (#S : ℝ) ^ 2 / 2 ≤
          (#((G.induce (S : Set V)).edgeFinset) : ℝ) ∨
        (Fintype.card V ≤ 2 * #S ∧ ∀ v : (S : Set V),
          ((r : ℝ) / ((r + 1 : ℕ) : ℝ) - δ / 2) * (#S : ℝ) <
            ((G.induce (S : Set V)).degree v : ℝ))) := by
  classical
  intro δ; set α : ℝ := δ / 2; set n := Fintype.card V
  let Δ (S : Finset V) : ℝ :=
    (#((G.induce (S : Set V)).edgeFinset) : ℝ) - (1 - 1 / ((r + 1 : ℕ) : ℝ)) * (#S : ℝ) ^ 2 / 2
  let ℱ : Finset (Finset V) := (Finset.univ.powerset).filter fun S ↦
    n / 2 ≤ #S ∧ 0 < Δ S ∧ ((n - #S : ℕ) : ℝ) * (α * (n : ℝ) / 4) ≤ Δ S
  have huniv : Finset.univ ∈ ℱ := mem_filter.mpr ⟨mem_powerset.mpr subset_rfl,
    Nat.div_le_self n 2, by dsimp only [Δ]; rw [card_edgeFinset_induce_univ, card_univ]; linarith,
    by rw [card_univ, Nat.sub_self, Nat.cast_zero, zero_mul]
       dsimp only [Δ]; rw [card_edgeFinset_induce_univ, card_univ]; linarith⟩
  obtain ⟨S, hSℱ, hSmin⟩ := Finset.exists_min_image ℱ Finset.card ⟨Finset.univ, huniv⟩
  obtain ⟨-, hS_ge, hΔpos, hΔlb⟩ := mem_filter.mp hSℱ
  refine ⟨S, hS_ge, by dsimp only [Δ] at hΔpos; linarith, ?_⟩
  by_cases hEq : #S = n / 2
  · left
    have hsub : (n : ℝ) / 2 ≤ ((n - #S : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n - #S : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - #S))
      linarith
    have hS2 : (#S : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_univ S) 2
    have hαpos : 0 ≤ α := by positivity
    have hstep1 : (α / 8) * (n : ℝ) ^ 2 ≤ Δ S := by
      have := mul_le_mul_of_nonneg_right hsub (show 0 ≤ α * (n : ℝ) / 4 by positivity)
      linarith [show (n : ℝ) / 2 * (α * (n : ℝ) / 4) = (α / 8) * (n : ℝ) ^ 2 by ring]
    have hstep2 : (α / 8) * (#S : ℝ) ^ 2 ≤ (α / 8) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    dsimp only [Δ] at hstep1; dsimp only [α] at hstep1 hstep2; linarith
  · right; refine ⟨by omega, fun v ↦ ?_⟩
    by_contra! hdeg
    let S' := S.erase v.1
    have hS'_card : #S' = #S - 1 := card_erase_of_mem v.2
    have hedge : (#((G.induce (S' : Set V)).edgeFinset) : ℝ) =
        (#((G.induce (S : Set V)).edgeFinset) : ℝ) - ((G.induce (S : Set V)).degree v : ℝ) := by
      have hR : (#((G.induce (S' : Set V)).edgeFinset) : ℝ) +
          ((G.induce (S : Set V)).degree v : ℝ) = (#((G.induce (S : Set V)).edgeFinset) : ℝ) := by
        exact_mod_cast card_edgeFinset_induce_erase G v.2
      linarith
    have hS_pos : 1 ≤ #S := by omega
    have hΔstep : Δ S + α * (n : ℝ) / 4 ≤ Δ S' := by
      have h1 : 1 - 1 / ((r + 1 : ℕ) : ℝ) = (r : ℝ) / ((r + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      have h2 : (2 : ℝ) ≤ α * (n : ℝ) := by
        have h3 : (32 * ((r + 1 : ℕ) : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast hn
        have h4 : (0 : ℝ) < 16 * ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hαeq : α = 1 / (16 * ((r + 1 : ℕ) : ℝ) ^ 2) := by dsimp only [α, δ]; ring
        rw [hαeq, one_div_mul_eq_div, le_div_iff₀ h4]; linarith
      have hSn2 : (n : ℝ) / 2 ≤ (#S : ℝ) := by
        have : (n : ℝ) ≤ 2 * (#S : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * #S)
        linarith
      have hr_le : (r : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; push_cast; linarith
      have hdiff : Δ S' - Δ S = ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * ((#S : ℝ) - 1 / 2) -
          ((G.induce (S : Set V)).degree v : ℝ) := by
        dsimp only [Δ]; rw [hedge, hS'_card, Nat.cast_sub hS_pos, Nat.cast_one, h1]; ring
      have hαpos : 0 < α := by positivity
      nlinarith
    have hS'ℱ : S' ∈ ℱ := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by omega, by
      have : 0 ≤ α * (n : ℝ) / 4 := by positivity
      linarith, by
      have hleS : #S ≤ n := card_le_univ S
      have hsub' : ((n - #S' : ℕ) : ℝ) = ((n - #S : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n - #S' = n - #S + 1)
      rw [hsub']; linarith⟩
    have := hSmin S' hS'ℱ; omega

private lemma card_cliqueFinset_neighbor_le_deg_mul_jointSize {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) {s : ℕ} (hs : 1 ≤ s) :
    #((G.induce (G.neighborFinset x : Set V)).cliqueFinset s) ≤
      G.degree x * G.jointSize (s + 1) := by
  let B := G.neighborFinset x; let HB := G.induce (B : Set V)
  let emb : (B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hx_not : ∀ C : Finset (B : Set V), x ∉ C.map emb := fun C h ↦ by
    obtain ⟨y, -, hy⟩ := mem_map.mp h
    exact G.loopless.irrefl x (hy ▸ (mem_neighborFinset G x y.1).mp y.2)
  calc #(HB.cliqueFinset s) = ∑ _ ∈ HB.cliqueFinset s, 1 := by simp
    _ ≤ ∑ C ∈ HB.cliqueFinset s, #C := Finset.sum_le_sum fun C hC ↦ by
        rw [(mem_cliqueFinset_iff.mp hC).card_eq]; exact hs
    _ = ∑ y : (B : Set V), #((HB.cliqueFinset s).filter (y ∈ ·)) := by
        have hrew : ∀ C : Finset (B : Set V), #C = ∑ y : (B : Set V), if y ∈ C then 1 else 0 :=
          fun C ↦ by rw [← Finset.card_filter]; congr 1; ext; simp
        simp_rw [hrew]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.card_filter _ _).symm
    _ ≤ ∑ _ : (B : Set V), G.jointSize (s + 1) := Finset.sum_le_sum fun y _ ↦ by
        refine (Finset.card_le_card_of_injOn (fun C ↦ insert x (C.map emb)) (fun C hC ↦ ?_)
          (fun C₁ _ C₂ _ heq ↦ insert_map_injective emb x (hx_not C₁) (hx_not C₂) heq)).trans
            (card_pairCliqueFinset_le_jointSize ((mem_neighborFinset G x y.1).mp y.2))
        obtain ⟨hCcl, hyC⟩ := mem_filter.mp (mem_coe.mp hC)
        have hcl := isNClique_insert_of_adj (isNClique_map_induce (mem_cliqueFinset_iff.mp hCcl))
          fun u hu ↦ by
            obtain ⟨v, -, rfl⟩ := mem_map.mp hu; exact (mem_neighborFinset G x v.1).mp v.2
        exact mem_coe.mpr (mem_pairCliqueFinset.mpr ⟨hcl, mem_insert_self x _,
          mem_insert_of_mem (mem_map.mpr ⟨y, hyC, rfl⟩)⟩)
    _ = G.degree x * G.jointSize (s + 1) := by
        rw [Finset.sum_const, card_univ, card_coe_set, card_neighborFinset_eq_degree, smul_eq_mul]

private lemma jointSize_step_case_A {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) {x : V}
    (hx_max : ∀ w : V, H.degree w ≤ H.degree x)
    (hH_e : (1 - 1 / ((r + 1 : ℕ) : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 < (#H.edgeFinset : ℝ))
    (hA : ((r : ℝ) / ((r + 1 : ℕ) : ℝ) + δ) * (Fintype.card V : ℝ) ≤ (H.degree x : ℝ)) :
    cliqueSupersatConst r (δ ^ 2) * (H.degree x : ℝ) ^ r ≤ (H.jointSize (r + 2) : ℝ) := by
  set k := Fintype.card V; set D := H.degree x
  set B := H.neighborFinset x; set HB := H.induce (B : Set V)
  have hcardHB : Fintype.card (B : Set V) = D := by rw [card_coe_set, card_neighborFinset_eq_degree]
  have hD_le_k : (D : ℝ) ≤ (k : ℝ) := by
    have : D ≤ k := by dsimp only [D]; rw [← card_neighborFinset_eq_degree]; exact card_le_univ _
    exact_mod_cast this
  have hpar := edgeFinset_induce_neighbor_excess H (r := r) (by omega) x hx_max
  have hHB_sup_e : (1 - 1 / (r : ℝ) + δ ^ 2) * (Fintype.card (B : Set V) : ℝ) ^ 2 / 2 ≤
      (#HB.edgeFinset : ℝ) := by
    rw [hcardHB]
    have h2 : (δ * (k : ℝ)) ^ 2 ≤ ((D : ℝ) - (r : ℝ) / ((r + 1 : ℕ) : ℝ) * (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : (1 / 2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (2 * (r : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith
    have hDk2 : (D : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_k 2
    nlinarith [sq_nonneg δ]
  have hsup := cliqueSupersat_card_cliqueFinset HB (by omega) (sq_pos_of_pos hδ) hHB_sup_e
  rw [hcardHB] at hsup
  have havg : (#(HB.cliqueFinset (r + 1)) : ℝ) ≤ (D : ℝ) * (H.jointSize (r + 2) : ℝ) := by
    exact_mod_cast card_cliqueFinset_neighbor_le_deg_mul_jointSize H x (s := r + 1) (by omega)
  rcases Nat.eq_zero_or_pos D with hD0 | hD_pos
  · rw [hD0, Nat.cast_zero, zero_pow (by omega), mul_zero]; exact Nat.cast_nonneg _
  · have hpow : (D : ℝ) ^ r * (D : ℝ) = (D : ℝ) ^ (r + 1) := (pow_succ (D : ℝ) r).symm
    have hmul : cliqueSupersatConst r (δ ^ 2) * (D : ℝ) ^ r * (D : ℝ) ≤
        (H.jointSize (r + 2) : ℝ) * (D : ℝ) := by rw [mul_assoc, hpow]; linarith
    exact le_of_mul_le_mul_right hmul (Nat.cast_pos.mpr hD_pos)

private lemma jointSize_step_case_B1 {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) {x : V}
    (y₀ : (H.neighborFinset x : Set V))
    (hy₀_max : ∀ w : (H.neighborFinset x : Set V),
      (H.induce (H.neighborFinset x : Set V)).degree w ≤
        (H.induce (H.neighborFinset x : Set V)).degree y₀)
    (hHB_e : (1 - 1 / (r : ℝ)) * (H.degree x : ℝ) ^ 2 / 2 <
      (#((H.induce (H.neighborFinset x : Set V)).edgeFinset) : ℝ))
    (hB1 : (1 - 1 / (r : ℝ) + δ) * (H.degree x : ℝ) ≤
      ((H.induce (H.neighborFinset x : Set V)).degree y₀ : ℝ)) :
    cliqueSupersatConst (r - 1) (δ ^ 2) *
        ((H.induce (H.neighborFinset x : Set V)).degree y₀ : ℝ) ^ r ≤
      (H.jointSize (r + 2) : ℝ) := by
  let B := H.neighborFinset x; let HB := H.induce (B : Set V)
  let D := H.degree x; let DB := HB.degree y₀
  let B₂ := HB.neighborFinset y₀; let HB₂ := HB.induce (B₂ : Set (B : Set V))
  have hcardHB : Fintype.card (B : Set V) = D := by rw [card_coe_set, card_neighborFinset_eq_degree]
  have hcardHB₂ : Fintype.card (B₂ : Set (B : Set V)) = DB := by
    rw [card_coe_set, card_neighborFinset_eq_degree]
  have hparB := edgeFinset_induce_neighbor_excess HB (r := r - 1) (by omega) y₀ hy₀_max
  rw [hcardHB, show r - 1 + 1 = r by omega] at hparB
  have hDB_le : (DB : ℝ) ≤ (D : ℝ) := by
    have : DB ≤ D := by
      dsimp only [DB]; rw [← hcardHB, ← card_neighborFinset_eq_degree]; exact card_le_univ _
    exact_mod_cast this
  have hHB₂_e : (1 - 1 / ((r - 1 : ℕ) : ℝ) + δ ^ 2) *
      (Fintype.card (B₂ : Set (B : Set V)) : ℝ) ^ 2 / 2 ≤ (#HB₂.edgeFinset : ℝ) := by
    rw [hcardHB₂]
    have hrsub : ((r - 1 : ℕ) : ℝ) / (r : ℝ) = 1 - 1 / (r : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; field_simp
    have h2 : (δ * (D : ℝ)) ^ 2 ≤ ((DB : ℝ) - ((r - 1 : ℕ) : ℝ) / (r : ℝ) * (D : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rw [hrsub]; linarith) 2
    have h3 : (1 / 2 : ℝ) ≤ (r : ℝ) / (2 * ((r - 1 : ℕ) : ℝ)) := by
      have : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      linarith
    have hDB2 : (DB : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDB_le 2
    nlinarith [sq_nonneg δ]
  have hsup := cliqueSupersat_card_cliqueFinset HB₂ (r := r - 1) (by omega)
    (sq_pos_of_pos hδ) hHB₂_e
  rw [hcardHB₂, show r - 1 + 1 = r by omega] at hsup
  have hcl_le : #(HB₂.cliqueFinset r) ≤ H.jointSize (r + 2) := by
    have hxy₀ : H.Adj x y₀.1 := (mem_neighborFinset H x y₀.1).mp y₀.2
    let emb : (B₂ : Set (B : Set V)) ↪ V :=
      ⟨fun z ↦ z.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
    have hx_n : ∀ C : Finset (B₂ : Set (B : Set V)), x ∉ C.map emb := fun C h ↦ by
      obtain ⟨z, -, hz⟩ := mem_map.mp h
      have hadj : H.Adj x z.1.1 := (mem_neighborFinset H x z.1.1).mp z.1.2
      have hz' : z.1.1 = x := hz
      rw [hz'] at hadj; exact H.loopless.irrefl x hadj
    have hy_n : ∀ C : Finset (B₂ : Set (B : Set V)), y₀.1 ∉ C.map emb := fun C h ↦ by
      obtain ⟨z, -, hz⟩ := mem_map.mp h
      have hadj : H.Adj y₀.1 z.1.1 := (mem_neighborFinset HB y₀ z.1).mp z.2
      have hz' : z.1.1 = y₀.1 := hz
      rw [hz'] at hadj; exact H.loopless.irrefl y₀.1 hadj
    refine (Finset.card_le_card_of_injOn (fun C ↦ insert x (insert y₀.1 (C.map emb)))
      (fun C hC ↦ ?_) (fun C₁ _ C₂ _ heq ↦ ?_)).trans (card_pairCliqueFinset_le_jointSize hxy₀)
    · have hCcl :=
        isNClique_map_induce (isNClique_map_induce (mem_cliqueFinset_iff.mp (mem_coe.mp hC)))
      have hmap_eq : (C.map ⟨Subtype.val, Subtype.val_injective⟩).map
          ⟨Subtype.val, Subtype.val_injective⟩ = C.map emb := by ext; simp [emb]
      rw [hmap_eq] at hCcl
      have h1 := isNClique_insert_of_adj hCcl fun u hu ↦ by
        obtain ⟨z, -, hz⟩ := mem_map.mp hu; rw [← hz]; exact (mem_neighborFinset HB y₀ z.1).mp z.2
      have h2 := isNClique_insert_of_adj h1 fun u hu ↦ by
        rcases mem_insert.mp hu with rfl | hu
        · exact hxy₀
        · obtain ⟨z, -, hz⟩ := mem_map.mp hu; rw [← hz]
          exact (mem_neighborFinset H x z.1.1).mp z.1.2
      exact mem_coe.mpr (mem_pairCliqueFinset.mpr ⟨h2, mem_insert_self x _,
        mem_insert_of_mem (mem_insert_self y₀.1 _)⟩)
    · dsimp only at heq
      have hx1 : x ∉ insert y₀.1 (C₁.map emb) := fun h ↦ (mem_insert.mp h).elim hxy₀.ne (hx_n C₁)
      have hx2 : x ∉ insert y₀.1 (C₂.map emb) := fun h ↦ (mem_insert.mp h).elim hxy₀.ne (hx_n C₂)
      exact insert_map_injective emb y₀.1 (hy_n C₁) (hy_n C₂)
        (by rw [← erase_insert hx1, ← erase_insert hx2, heq])
  exact hsup.trans (Nat.cast_le.mpr hcl_le)

private lemma jointSize_step_case_B2 {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {r : ℕ} (hr : 2 ≤ r) {x : V}
    (hmin_deg : ∀ v : V, ((r : ℝ) / ((r + 1 : ℕ) : ℝ) - 1 / (8 * ((r + 1 : ℕ) : ℝ) ^ 2) / 2) *
      (Fintype.card V : ℝ) < (H.degree v : ℝ))
    (hD_gt : (r : ℝ) / ((r + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) < (H.degree x : ℝ))
    (hA : (H.degree x : ℝ) <
      ((r : ℝ) / ((r + 1 : ℕ) : ℝ) + 1 / (8 * ((r + 1 : ℕ) : ℝ) ^ 2)) * (Fintype.card V : ℝ))
    (hB_deg : ∀ y : (H.neighborFinset x : Set V),
      ((H.induce (H.neighborFinset x : Set V)).degree y : ℝ) <
        (1 - 1 / (r : ℝ) + 1 / (8 * ((r + 1 : ℕ) : ℝ) ^ 2)) * (H.degree x : ℝ)) :
    ((H.induce (H.neighborFinset x : Set V)).jointSize (r + 1) : ℝ) *
        ((1 / (4 * ((r + 1 : ℕ) : ℝ))) * (Fintype.card V : ℝ)) ≤
      (H.jointSize (r + 2) : ℝ) := by
  set k := Fintype.card V; set D := H.degree x
  set B := H.neighborFinset x; set HB := H.induce (B : Set V)
  set δ : ℝ := 1 / (8 * ((r + 1 : ℕ) : ℝ) ^ 2); set α : ℝ := δ / 2
  rcases Nat.eq_zero_or_pos (HB.jointSize (r + 1)) with hjs0 | hHB_js_pos
  · rw [hjs0, Nat.cast_zero, zero_mul]; exact Nat.cast_nonneg _
  let EB := ((Finset.univ : Finset (B : Set V)) ×ˢ Finset.univ).filter fun p ↦ HB.Adj p.1 p.2
  have hEB_ne : EB.Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
    have : HB.jointSize (r + 1) = 0 := by
      rw [jointSize_def]; change EB.sup _ = 0; rw [h0, Finset.sup_empty]; rfl
    omega
  obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ := exists_mem_eq_sup EB hEB_ne
    fun p ↦ #(HB.pairCliqueFinset (r + 1) p.1 p.2)
  have huv_adj : H.Adj u.1 v.1 := (mem_filter.mp huv_mem).2
  let A : Finset V := Finset.univ \ B
  have hA_card : (#A : ℝ) = (k : ℝ) - (D : ℝ) := by
    have hD_nat : D ≤ k := by
      dsimp only [D]; rw [← card_neighborFinset_eq_degree]; exact card_le_univ _
    have : #A = k - D := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_neighborFinset_eq_degree]
    rw [this, Nat.cast_sub hD_nat]
  have hrB_ub : ∀ y : (B : Set V),
      (#(A \ H.neighborFinset y.1) : ℝ) < (α + δ * (r : ℝ) / ((r + 1 : ℕ) : ℝ)) * (k : ℝ) := by
    intro y
    have hdeg_split : H.degree y.1 = HB.degree y + #(A ∩ H.neighborFinset y.1) := by
      rw [degree_induce_eq H B y, ← card_neighborFinset_eq_degree,
        ← card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).2)]
      congr 1; ext; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hdegR : (H.degree y.1 : ℝ) = (HB.degree y : ℝ) + (#(A ∩ H.neighborFinset y.1) : ℝ) := by
      exact_mod_cast hdeg_split
    have hAR :
        (#A : ℝ) = (#(A \ H.neighborFinset y.1) : ℝ) + (#(A ∩ H.neighborFinset y.1) : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_inter A (H.neighborFinset y.1)).symm
    have hy_HB := hB_deg y; have hy_H := hmin_deg y.1
    have hδ_lt : δ < 1 / (r : ℝ) := by
      dsimp only [δ]; rw [one_div_lt_one_div (by positivity) (by positivity)]
      have hr1 : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
      nlinarith [show (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ r + 1)]
    have hD_term := mul_lt_mul_of_pos_left hD_gt (by linarith : 0 < 1 / (r : ℝ) - δ)
    have hid : (1 / (r : ℝ) - δ) * ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) =
        1 / ((r + 1 : ℕ) : ℝ) - δ * (r : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      field_simp [hr0]
    have hid2 : (1 : ℝ) - (r : ℝ) / ((r + 1 : ℕ) : ℝ) = 1 / ((r + 1 : ℕ) : ℝ) := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hr1]; ring
    nlinarith
  let W (C : Finset (B : Set V)) : Finset V := A.filter fun w ↦ ∀ y ∈ C, H.Adj y.1 w
  have hW_lb : ∀ C ∈ HB.pairCliqueFinset (r + 1) u v,
      (1 / (4 * ((r + 1 : ℕ) : ℝ))) * (k : ℝ) ≤ (#(W C) : ℝ) := fun C hC ↦ by
    have hCcard : #C = r + 1 := (mem_pairCliqueFinset.mp hC).1.card_eq
    have hdiff_sub : A \ W C ⊆ C.biUnion fun y ↦ A \ H.neighborFinset y.1 := fun w hw ↦ by
      obtain ⟨hwA, hw_not⟩ := mem_sdiff.mp hw
      rw [mem_filter] at hw_not; push Not at hw_not
      obtain ⟨y, hyC, hnot_adj⟩ := hw_not hwA
      exact mem_biUnion.mpr
        ⟨y, hyC, mem_sdiff.mpr ⟨hwA, by simpa [mem_neighborFinset] using hnot_adj⟩⟩
    have hAwR : (#A : ℝ) = (#(W C) : ℝ) + (#(A \ W C) : ℝ) := by
      exact_mod_cast (by
        rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (mem_sdiff.mp h2).2 h1), union_sdiff_of_subset (filter_subset _ _)] :
        #A = #(W C) + #(A \ W C))
    have hbad : (#(A \ W C) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) *
        ((α + δ * (r : ℝ) / ((r + 1 : ℕ) : ℝ)) * (k : ℝ)) := by
      have h2 : (#(A \ W C) : ℝ) ≤ ∑ y ∈ C, (#(A \ H.neighborFinset y.1) : ℝ) := by
        exact_mod_cast (card_le_card hdiff_sub).trans card_biUnion_le
      refine h2.trans ((Finset.sum_le_sum fun y _ ↦ (hrB_ub y).le).trans_eq ?_)
      rw [Finset.sum_const, hCcard, nsmul_eq_mul]
    have hcoef_id : (1 / ((r + 1 : ℕ) : ℝ) - δ) -
        ((r + 1 : ℕ) : ℝ) * (α + δ * (r : ℝ) / ((r + 1 : ℕ) : ℝ)) =
        (13 / 16 : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [α, δ]; push_cast; field_simp [hr1]; ring
    have h1k : (1 / ((r + 1 : ℕ) : ℝ) - δ) * (k : ℝ) < (#A : ℝ) := by
      rw [hA_card]
      have : (1 : ℝ) - (r : ℝ) / ((r + 1 : ℕ) : ℝ) = 1 / ((r + 1 : ℕ) : ℝ) := by
        have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hr1]; ring
      nlinarith
    have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have h413 : (1 / (4 * ((r + 1 : ℕ) : ℝ))) ≤ (13 / 16 : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hr1]; linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hcomb : (13 / 16 : ℝ) / ((r + 1 : ℕ) : ℝ) * (k : ℝ) ≤ (#(W C) : ℝ) := by nlinarith
    exact (mul_le_mul_of_nonneg_right h413 hk0).trans hcomb
  let emb : (B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsum_inj : ∑ C ∈ HB.pairCliqueFinset (r + 1) u v, #(W C) ≤
      #(H.pairCliqueFinset (r + 2) u.1 v.1) := by
    rw [← card_sigma]
    refine Finset.card_le_card_of_injOn (fun p ↦ insert p.2 (p.1.map emb))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · obtain ⟨hC, hw⟩ := mem_sigma.mp (mem_coe.mp hp)
      obtain ⟨hCcl, huC, hvC⟩ := mem_pairCliqueFinset.mp hC
      obtain ⟨_, hw_adj⟩ := mem_filter.mp hw
      have hcl := isNClique_insert_of_adj (isNClique_map_induce hCcl) fun a ha ↦ by
        obtain ⟨y, hy, rfl⟩ := mem_map.mp ha; exact (hw_adj y hy).symm
      exact mem_coe.mpr (mem_pairCliqueFinset.mpr ⟨hcl,
        mem_insert_of_mem (mem_map.mpr ⟨u, huC, rfl⟩),
        mem_insert_of_mem (mem_map.mpr ⟨v, hvC, rfl⟩)⟩)
    · dsimp only at heq
      obtain ⟨_, hw₁⟩ := mem_sigma.mp (mem_coe.mp hp₁)
      obtain ⟨_, hw₂⟩ := mem_sigma.mp (mem_coe.mp hp₂)
      have hw₁_n : p₁.2 ∉ p₁.1.map emb := fun h ↦ by
        obtain ⟨y, -, hy⟩ := mem_map.mp h; exact (mem_sdiff.mp (mem_filter.mp hw₁).1).2 (hy ▸ y.2)
      have hw₂_n : p₂.2 ∉ p₂.1.map emb := fun h ↦ by
        obtain ⟨y, -, hy⟩ := mem_map.mp h; exact (mem_sdiff.mp (mem_filter.mp hw₂).1).2 (hy ▸ y.2)
      have h2eq : p₁.2 = p₂.2 := by
        have hmem : p₁.2 ∈ insert p₂.2 (p₂.1.map emb) := heq ▸ mem_insert_self p₁.2 _
        rcases mem_insert.mp hmem with h | h
        · exact h
        · obtain ⟨y, -, hy⟩ := mem_map.mp h
          exact ((mem_sdiff.mp (mem_filter.mp hw₁).1).2 (hy ▸ y.2)).elim
      have h1eq : p₁.1 = p₂.1 :=
        insert_map_injective emb p₁.2 hw₁_n (h2eq ▸ hw₂_n) (by rw [heq, h2eq])
      exact Sigma.ext h1eq (heq_of_eq h2eq)
  have h1 : (HB.jointSize (r + 1) : ℝ) * ((1 / (4 * ((r + 1 : ℕ) : ℝ))) * (k : ℝ)) ≤
      ∑ C ∈ HB.pairCliqueFinset (r + 1) u v, (#(W C) : ℝ) := by
    calc (HB.jointSize (r + 1) : ℝ) * ((1 / (4 * ((r + 1 : ℕ) : ℝ))) * (k : ℝ))
        = ∑ _ ∈ HB.pairCliqueFinset (r + 1) u v, ((1 / (4 * ((r + 1 : ℕ) : ℝ))) * (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← huv_max]; rfl
      _ ≤ _ := Finset.sum_le_sum hW_lb
  have h2 : ∑ C ∈ HB.pairCliqueFinset (r + 1) u v, (#(W C) : ℝ) ≤ (H.jointSize (r + 2) : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (hsum_inj.trans (card_pairCliqueFinset_le_jointSize huv_adj))
  exact h1.trans h2

private lemma mul_pow_sixth_le {c a x y : ℝ} {r : ℕ} (hc : c ≤ a * (1 / 6 : ℝ) ^ r)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x / 6 ≤ y) : c * x ^ r ≤ a * y ^ r :=
  calc c * x ^ r ≤ (a * (1 / 6 : ℝ) ^ r) * x ^ r := mul_le_mul_of_nonneg_right hc (pow_nonneg hx r)
    _ = a * (x / 6) ^ r := by rw [mul_assoc, ← mul_pow]; ring_nf
    _ ≤ a * y ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hxy r) ha

/-- **Erdős–Bollobás–Nikiforov Joint Supersaturation Theorem**: for every $r \ge 2$, every finite
simple graph $G$ on $n$ vertices with $e(G) > (1 - 1 / r) n^2 / 2$ satisfies
$\mathrm{js}_{r + 1}(G) \ge \mathrm{jointConst}(r) \cdot n^{r - 1}$. -/
theorem jointConst_mul_le_jointSize {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hm : (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 < (#G.edgeFinset : ℝ)) :
    jointConst r * (Fintype.card V : ℝ) ^ (r - 1) ≤ (G.jointSize (r + 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m generalizing V with
  | zero =>
    rw [Nat.zero_add, jointSize_three_eq_bookSize]
    have := card_div_six_lt_bookSize_of_sq_div_four_lt_card_edgeFinset G
      (by push_cast at hm; linarith)
    simp only [jointConst]; linarith
  | succ m ih =>
    set r' : ℕ := m + 2; set n := Fintype.card V
    have hr'2 : 2 ≤ r' := by omega
    rw [show m + 1 + 2 = r' + 1 by omega] at hm ⊢; rw [Nat.add_sub_cancel]
    set δ : ℝ := 1 / (8 * ((r' + 1 : ℕ) : ℝ) ^ 2); set N₀ : ℕ := 32 * (r' + 1) ^ 2
    have hδ_pos : 0 < δ := by positivity
    have hjc_eq : jointConst (r' + 1) =
        min (1 / (N₀ : ℝ) ^ r')
          (min (cliqueSupersatConst (r' + 1) (δ / 8) * (1 / 6 : ℝ) ^ r')
            (min (cliqueSupersatConst r' (δ ^ 2) * (1 / 6 : ℝ) ^ r')
              (min (cliqueSupersatConst (r' - 1) (δ ^ 2) * (1 / 6 : ℝ) ^ r')
                (jointConst r' * (1 / (8 * ((r' + 1 : ℕ) : ℝ))) * (1 / 6 : ℝ) ^ (r' - 1))))) := by
      conv_lhs => rw [show r' + 1 = (m + 2) + 1 by omega]; unfold jointConst
      rfl
    by_cases hn_small : n < N₀
    · have hnc := not_cliqueFree_of_turan_lt G (by omega : 1 ≤ r' + 1) hm
      rw [CliqueFree] at hnc; push Not at hnc; obtain ⟨C, hC⟩ := hnc
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hC.card_eq]; omega)
      have h1 : (1 : ℝ) ≤ (G.jointSize (r' + 2) : ℝ) := by
        exact_mod_cast (card_pos.mpr ⟨C, mem_pairCliqueFinset.mpr ⟨hC, hu, hv⟩⟩).trans_le
          (card_pairCliqueFinset_le_jointSize (hC.isClique hu hv huv))
      have hNpow : (0 : ℝ) < (N₀ : ℝ) ^ r' := by positivity
      calc jointConst (r' + 1) * (n : ℝ) ^ r'
          ≤ (1 / (N₀ : ℝ) ^ r') * (N₀ : ℝ) ^ r' := mul_le_mul (hjc_eq ▸ min_le_left _ _)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn_small.le) _)
            (by positivity) (by positivity)
        _ = 1 := by field_simp [hNpow.ne']
        _ ≤ (G.jointSize (r' + 2) : ℝ) := h1
    · push Not at hn_small
      obtain ⟨S, hS_ge, hS_e, hP⟩ := exists_peeled_subset G hr'2 hm hn_small
      set H := G.induce (S : Set V); set k := #S
      have hcardH : Fintype.card (S : Set V) = k := card_coe_set S
      have h9 : 9 ≤ (r' + 1) ^ 2 := by nlinarith
      have hn_ge : 288 ≤ n := by dsimp only [N₀] at hn_small; omega
      have hkn6 : (n : ℝ) / 6 ≤ (k : ℝ) := by
        have : (n : ℝ) ≤ 6 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 6 * k)
        linarith
      have hH_le_G : (H.jointSize (r' + 2) : ℝ) ≤ (G.jointSize (r' + 2) : ℝ) :=
        Nat.cast_le.mpr (jointSize_induce_le G S (r' + 2))
      rcases hP with hP2 | ⟨hn2k, hmin_deg⟩
      · have hsup := cliqueSupersat_card_cliqueFinset H (r := r' + 1) (by omega)
          (by linarith : 0 < δ / 8) (by rwa [hcardH])
        rw [hcardH, show r' + 1 + 1 = r' + 2 by omega] at hsup
        have havg :
            (#(H.cliqueFinset (r' + 2)) : ℝ) ≤ (k : ℝ) ^ 2 * (H.jointSize (r' + 2) : ℝ) := by
          have := card_cliqueFinset_le_sq_mul_jointSize H (by omega : 2 ≤ r' + 2)
          rw [hcardH] at this; exact_mod_cast this
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hjs :
            cliqueSupersatConst (r' + 1) (δ / 8) * (k : ℝ) ^ r' ≤ (H.jointSize (r' + 2) : ℝ) := by
          have hkpow : (k : ℝ) ^ r' * (k : ℝ) ^ 2 = (k : ℝ) ^ (r' + 2) := (pow_add _ _ _).symm
          have hmul : cliqueSupersatConst (r' + 1) (δ / 8) * (k : ℝ) ^ r' * (k : ℝ) ^ 2 ≤
              (H.jointSize (r' + 2) : ℝ) * (k : ℝ) ^ 2 := by
            rw [mul_assoc, hkpow]; linarith
          exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hk_pos)
        exact (mul_pow_sixth_le (hjc_eq ▸ (min_le_right _ _).trans (min_le_left _ _))
          (cliqueSupersatConst_pos _ (by linarith)).le (Nat.cast_nonneg _) hkn6).trans
          (hjs.trans hH_le_G)
      · have hkn2 : (n : ℝ) / 2 ≤ (k : ℝ) := by
          have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn2k
          linarith
        have hk_pos : 0 < k := by omega
        have : Nonempty (S : Set V) := Fintype.card_pos_iff.mp (hcardH ▸ hk_pos)
        obtain ⟨x, -, hx_max⟩ :=
          Finset.exists_max_image Finset.univ (fun v ↦ H.degree v) Finset.univ_nonempty
        set D := H.degree x; set B := H.neighborFinset x; set HB := H.induce (B : Set (S : Set V))
        have hcardHB : Fintype.card (B : Set (S : Set V)) = D := by
          rw [card_coe_set, card_neighborFinset_eq_degree]
        have hD_gt : (r' : ℝ) / ((r' + 1 : ℕ) : ℝ) * (k : ℝ) < (D : ℝ) := by
          have h2m : (2 * #H.edgeFinset : ℝ) ≤ (k : ℝ) * (D : ℝ) := by
            exact_mod_cast (by
              rw [← H.sum_degrees_eq_twice_card_edges, ← hcardH]
              exact (Finset.sum_le_sum fun v _ ↦ hx_max v (mem_univ v)).trans_eq (by simp [D]) :
              2 * #H.edgeFinset ≤ k * D)
          have h1 : 1 - 1 / ((r' + 1 : ℕ) : ℝ) = (r' : ℝ) / ((r' + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          rw [h1] at hS_e; have : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos; nlinarith
        have hD_ge_n3 : (n : ℝ) / 3 ≤ (D : ℝ) := by
          have h23 : (2 / 3 : ℝ) ≤ (r' : ℝ) / ((r' + 1 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have : (2 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'2
            push_cast; linarith
          nlinarith
        have hpar := edgeFinset_induce_neighbor_excess H (r := r') (by omega) x fun w ↦
          hx_max w (mem_univ w)
        rw [hcardH] at hpar
        have hHB_e : (1 - 1 / (r' : ℝ)) * (D : ℝ) ^ 2 / 2 < (#HB.edgeFinset : ℝ) := by
          have hsq : 0 ≤ (((r' + 1 : ℕ) : ℝ) / (2 * (r' : ℝ))) *
              ((D : ℝ) - (r' : ℝ) / ((r' + 1 : ℕ) : ℝ) * (k : ℝ)) ^ 2 := by positivity
          linarith
        have hD_pos : (0 : ℝ) < D := lt_of_le_of_lt (by positivity) hD_gt
        by_cases hA : ((r' : ℝ) / ((r' + 1 : ℕ) : ℝ) + δ) * (k : ℝ) ≤ (D : ℝ)
        · have hjs := jointSize_step_case_A H hr'2 hδ_pos (fun w ↦ hx_max w (mem_univ w))
            (by rwa [hcardH]) (by rwa [hcardH])
          exact (mul_pow_sixth_le
            (hjc_eq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            (cliqueSupersatConst_pos _ (sq_pos_of_pos hδ_pos)).le (Nat.cast_nonneg _)
            (by linarith)).trans (hjs.trans hH_le_G)
        · push Not at hA
          have hB_ne : (Finset.univ : Finset (B : Set (S : Set V))).Nonempty := by
            rw [← card_pos, card_univ, hcardHB]; exact_mod_cast hD_pos
          obtain ⟨y₀, -, hy₀_max⟩ :=
            Finset.exists_max_image Finset.univ (fun v ↦ HB.degree v) hB_ne
          set DB := HB.degree y₀
          by_cases hB1 : (1 - 1 / (r' : ℝ) + δ) * (D : ℝ) ≤ (DB : ℝ)
          · have hjs := jointSize_step_case_B1 H hr'2 hδ_pos y₀
              (fun w ↦ hy₀_max w (mem_univ w)) hHB_e hB1
            have hDB_ge : (n : ℝ) / 6 ≤ (DB : ℝ) := by
              have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (r' : ℝ) := by
                have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
                  (show (2 : ℝ) ≤ (r' : ℝ) by exact_mod_cast hr'2)
                linarith
              nlinarith
            exact (mul_pow_sixth_le
              (hjc_eq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_right _ _).trans (min_le_left _ _))))
              (cliqueSupersatConst_pos _ (sq_pos_of_pos hδ_pos)).le
              (Nat.cast_nonneg _) hDB_ge).trans
              (hjs.trans hH_le_G)
          · push Not at hB1
            have hIH := ih HB hr'2 (by rwa [hcardHB]); rw [hcardHB] at hIH
            have hB2 := jointSize_step_case_B2 H hr'2 (by simpa [hcardH] using hmin_deg)
              (by rwa [hcardH]) (by rwa [hcardH]) fun y ↦
                lt_of_le_of_lt (by exact_mod_cast hy₀_max y (mem_univ y)) hB1
            rw [hcardH] at hB2
            have hjs_lb : (HB.jointSize (r' + 1) : ℝ) *
                ((1 / (8 * ((r' + 1 : ℕ) : ℝ))) * (n : ℝ)) ≤ (H.jointSize (r' + 2) : ℝ) := by
              have hscale : (1 / (8 * ((r' + 1 : ℕ) : ℝ))) * (n : ℝ) ≤
                  (1 / (4 * ((r' + 1 : ℕ) : ℝ))) * (k : ℝ) := by
                have := mul_le_mul_of_nonneg_left hkn2
                  (show (0 : ℝ) ≤ 1 / (4 * ((r' + 1 : ℕ) : ℝ)) by positivity)
                linarith [show (1 / (8 * ((r' + 1 : ℕ) : ℝ))) * (n : ℝ) =
                  (1 / (4 * ((r' + 1 : ℕ) : ℝ))) * ((n : ℝ) / 2) by ring]
              exact (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)).trans hB2
            have hmin : jointConst (r' + 1) ≤
                (jointConst r' * (1 / (8 * ((r' + 1 : ℕ) : ℝ)))) * (1 / 6 : ℝ) ^ (r' - 1) :=
              hjc_eq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_right _ _).trans (min_le_right _ _)))
            have hnr : (n : ℝ) ^ r' = (n : ℝ) ^ (r' - 1) * (n : ℝ) := by
              rw [← pow_succ, show r' - 1 + 1 = r' by omega]
            have hstep := mul_pow_sixth_le hmin
              (mul_nonneg (jointConst_pos r').le (by positivity)) (Nat.cast_nonneg n)
              (by linarith : (n : ℝ) / 6 ≤ (D : ℝ))
            have hstep' : jointConst (r' + 1) * (n : ℝ) ^ r' ≤
                (jointConst r' * (D : ℝ) ^ (r' - 1)) *
                  ((1 / (8 * ((r' + 1 : ℕ) : ℝ))) * (n : ℝ)) := by
              rw [hnr, ← mul_assoc]
              have := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg n)
              linarith
            exact hstep'.trans ((mul_le_mul_of_nonneg_right hIH (by positivity)).trans
              (hjs_lb.trans hH_le_G))

end JointSupersaturation

/-! ### 3. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Witness on `⊤ : SimpleGraph (Fin 5)`: it has `10` edges, `10` triangles, and
`jointSize 4 = 3` (strictly exceeding the $r = 3$ Turán edge threshold $25 / 3$). -/
theorem completeGraph_fin_five_joint_witness :
    #(⊤ : SimpleGraph (Fin 5)).edgeFinset = 10 ∧
      #((⊤ : SimpleGraph (Fin 5)).cliqueFinset 3) = 10 ∧
      (⊤ : SimpleGraph (Fin 5)).jointSize 4 = 3 :=
  ⟨by decide, by decide, by decide⟩

/-- Witness on $K_2 \vee 2 K_2$ (`joinMatchingGraph 2`): `11` edges, `jointSize 4 ≥ 2`, yet
`genBookSize 3 ≤ 1`. -/
theorem joinMatchingGraph_two_witness :
    #(joinMatchingGraph 2).edgeFinset = 11 ∧
      2 ≤ (joinMatchingGraph 2).jointSize 4 ∧
      (joinMatchingGraph 2).genBookSize 3 ≤ 1 :=
  ⟨card_edgeFinset_joinMatchingGraph 2, le_jointSize_four_joinMatchingGraph 2,
    genBookSize_three_joinMatchingGraph_le_one 2⟩

end Witnesses

end SimpleGraph
