module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.LinearRemovalCounting

/-!
# Upper Bounds (`1 / 2` and `1 / 3`) for `3`-Chromatic Linear Removal

This module proves the first two upper bounds in the Gishboliner–Jin–Sudakov three-case theorem on
`3`-chromatic linear removal thresholds:
1. **Universal `3`-chromatic upper bound**:
   `linRemovalThreshold_le_half_of_chromaticNumber_eq_three` proves `H.linRemovalThreshold ≤ 1 / 2`
   for every finite `3`-chromatic graph `H` via iterated Jensen counting of complete `3`-partite
   blowups.
2. **Triangle-containing critical-edge upper bound**:
   `linRemovalThreshold_le_third_of_isCriticalEdge_and_triangle` proves
   `H.linRemovalThreshold ≤ 1 / 3` via `IsPopularEdgeAdmissible` whenever `H.chromaticNumber = 3`,
   `∃ e, H.IsCriticalEdge e`, and `(⊤ : SimpleGraph (Fin 3)) ⊑ H`.

## Main declarations

* `PaperLib.SimpleGraph.linRemovalThreshold_le_half_of_chromaticNumber_eq_three`
* `PaperLib.SimpleGraph.linRemovalThreshold_le_third_of_isCriticalEdge_and_triangle`

## References

* L. Gishboliner, Z. Jin, and B. Sudakov, *The minimum degree removal lemma threshold*, J. Combin.
  Theory Ser. B **166** (2024), 203–221.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

section CaseOneUpper

/-- **Case 1 upper bound**: every finite `3`-chromatic graph `H` satisfies
`H.linRemovalThreshold ≤ 1 / 2`. -/
theorem linRemovalThreshold_le_half_of_chromaticNumber_eq_three {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3) :
    H.linRemovalThreshold ≤ 1 / 2 := by
  classical
  have hcol3 : H.Colorable 3 := chromaticNumber_le_iff_colorable.mp (hchi ▸ le_rfl)
  obtain ⟨col⟩ := hcol3
  let C : Fin 3 → Finset W := fun i ↦ Finset.univ.filter fun w ↦ col w = i
  have hC_pos : ∀ i : Fin 3, 1 ≤ #(C i) := fun i ↦ by
    by_contra h0
    have hCi : C i = ∅ := Finset.card_eq_zero.mp (by omega)
    have hno : ∀ w : W, col w ≠ i := fun w hw ↦
      Finset.notMem_empty w (hCi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
    let f2 : Fin 3 → Fin 2 := fun c ↦
      if i = 0 then (if c = 1 then 0 else 1)
      else if i = 1 then (if c = 0 then 0 else 1)
      else (if c = 0 then 0 else 1)
    have h2 : H.Colorable 2 := ⟨Coloring.mk (fun w ↦ f2 (col w)) fun {u v} huv ↦ by
      have hne := col.valid huv
      have hu := hno u; have hv := hno v
      dsimp only [f2]
      generalize col u = cu at hne hu
      generalize col v = cv at hne hv
      revert hne hu hv
      fin_cases i <;> fin_cases cu <;> fin_cases cv <;> decide⟩
    have hle : H.chromaticNumber ≤ 2 := h2.chromaticNumber_le
    rw [hchi] at hle
    norm_num at hle
  set a : ℕ := #(C 0)
  set b : ℕ := #(C 1)
  set c : ℕ := #(C 2)
  have ha : 1 ≤ a := hC_pos 0
  have hb : 1 ≤ b := hC_pos 1
  have hc : 1 ≤ c := hC_pos 2
  have habc : a + b + c = Fintype.card W := by
    have hpart : ∑ i : Fin 3, #(C i) = Fintype.card W := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
    simpa [a, b, c, Fin.sum_univ_three, add_assoc] using hpart
  set h : ℕ := Fintype.card W
  -- Show `1 / 2 + η` is linear-removal admissible for every `η > 0`
  refine le_of_forall_pos_le_add fun η hη ↦ csInf_le H.bddBelow_isLinRemovalAdmissible ?_
  have hγ_nonneg : 0 ≤ (1 : ℝ) / 2 + η := by linarith
  -- Choose explicit threshold `N₀` and constant `μ` depending only on `(η, a, b, c)`
  let c1 : ℝ := η ^ c / ((Nat.factorial c : ℝ) * (2 : ℝ) ^ c)
  have hc1_pos : 0 < c1 := by positivity
  let c2 : ℝ := c1 ^ b / ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b)
  have hc2_pos : 0 < c2 := by positivity
  let c3 : ℝ := c2 ^ a / ((Nat.factorial a : ℝ) * (2 : ℝ) ^ a)
  have hc3_pos : 0 < c3 := by positivity
  let N₀ : ℕ := max (Nat.ceil (2 * (c : ℝ) / η) + 1)
    (max (Nat.ceil (2 * (b : ℝ) / c1) + 1) (Nat.ceil (2 * (a : ℝ) / c2) + 1))
  have hN₀_pos : 1 ≤ N₀ := by omega
  let μ : ℝ := min (min (c3 / ((2 ^ h) ^ 3 : ℝ)) (1 / (N₀ : ℝ) ^ h)) 1
  have hμ_pos : 0 < μ := by positivity
  refine ⟨hγ_nonneg, μ, hμ_pos, fun ε hε0 hε1 ↦ (H.isGreatest_isRemovalDelta ε _).2 ?_⟩
  have hμε_le1 : μ * ε ≤ 1 := by
    have hμ1 : μ ≤ 1 := min_le_right _ _
    nlinarith
  refine ⟨mul_nonneg hμ_pos.le hε0.le, hμε_le1, fun n G _ hdeg ⟨k, hk, f, _⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hh_pos : 0 < h := by omega
    rw [Nat.cast_zero, zero_pow hh_pos.ne', mul_zero]
    exact Nat.cast_nonneg _
  by_cases hn_small : n < N₀
  · have hk_pos : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this
    have hcopy1 : 1 ≤ G.copyCount H := one_le_copyCount_of_copy (f ⟨0, hk_pos⟩)
    have hn_le : (n : ℝ) ^ h ≤ (N₀ : ℝ) ^ h :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hn_small.le) h
    have hμ_le : μ ≤ 1 / (N₀ : ℝ) ^ h := (min_le_left _ _).trans (min_le_right _ _)
    calc
      μ * ε * (n : ℝ) ^ h ≤ μ * 1 * (n : ℝ) ^ h := by gcongr
      _ = μ * (n : ℝ) ^ h := by ring
      _ ≤ (1 / (N₀ : ℝ) ^ h) * (N₀ : ℝ) ^ h :=
        mul_le_mul hμ_le hn_le (by positivity) (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
      _ ≤ (G.copyCount H : ℝ) := by exact_mod_cast hcopy1
  · push Not at hn_small
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hdeg_v : ∀ v : Fin n, ((1 : ℝ) / 2 + η) * (n : ℝ) ≤ (#(G.neighborFinset v) : ℝ) :=
      fun v ↦ by
        have h1 := hdeg.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
        simpa [G.card_neighborFinset_eq_degree] using h1
    have hcodeg :
        ∀ v u : Fin n, 2 * η * (n : ℝ) ≤ (#(G.neighborFinset v ∩ G.neighborFinset u) : ℝ) := by
      intro v u
      have h1 := hdeg_v v; have h2 := hdeg_v u
      have hun := Finset.card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset u)
      have hle : #(G.neighborFinset v ∪ G.neighborFinset u) ≤ n := by
        simpa using Finset.card_le_univ (G.neighborFinset v ∪ G.neighborFinset u)
      have hunR : (#(G.neighborFinset v ∪ G.neighborFinset u) : ℝ) +
          (#(G.neighborFinset v ∩ G.neighborFinset u) : ℝ) =
          (#(G.neighborFinset v) : ℝ) + (#(G.neighborFinset u) : ℝ) := by exact_mod_cast hun
      have hleR : (#(G.neighborFinset v ∪ G.neighborFinset u) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hle
      linarith
    -- Step 1 & 2: for each `v`, count complete bipartite `(S_1, S_2)` inside `N(v)`
    let P_bc : Finset (Finset (Fin n) × Finset (Fin n)) :=
      (Finset.univ.powersetCard b ×ˢ Finset.univ.powersetCard c).filter fun p ↦
        ∀ x ∈ p.1, ∀ y ∈ p.2, G.Adj x y
    have hstep12 : ∀ v : Fin n,
        c2 * (n : ℝ) ^ (b + c) ≤
          ∑ p ∈ P_bc,
            if (∀ x ∈ p.1, G.Adj v x) ∧ (∀ y ∈ p.2, G.Adj v y) then (1 : ℝ) else 0 := by
      intro v
      have hn_c : 2 * (c : ℝ) / η ≤ (n : ℝ) := by
        have h1 : Nat.ceil (2 * (c : ℝ) / η) ≤ N₀ := le_trans (Nat.le_succ _) (le_max_left _ _)
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn_small))
      have hn_b : 2 * (b : ℝ) / c1 ≤ (n : ℝ) := by
        have h1 : Nat.ceil (2 * (b : ℝ) / c1) ≤ N₀ :=
          le_trans (Nat.le_succ _) ((le_max_left _ _).trans (le_max_right _ _))
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn_small))
      -- Step 1: sum `(N(v) ∩ N(u)).choose c` over `u ∈ N(v)`
      have hs1_sum : η * (n : ℝ) ^ 2 ≤
          ∑ u ∈ G.neighborFinset v, (#(G.neighborFinset v ∩ G.neighborFinset u) : ℝ) := by
        calc
          η * (n : ℝ) ^ 2 = ((1 : ℝ) / 2 * (n : ℝ)) * (2 * η * (n : ℝ)) := by ring
          _ ≤ (#(G.neighborFinset v) : ℝ) * (2 * η * (n : ℝ)) := by
            have := hdeg_v v; gcongr; nlinarith
          _ = ∑ _u ∈ G.neighborFinset v, (2 * η * (n : ℝ)) := by simp [Finset.sum_const]
          _ ≤ ∑ u ∈ G.neighborFinset v, (#(G.neighborFinset v ∩ G.neighborFinset u) : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ hcodeg v u
      have hNv_le : (#(G.neighborFinset v) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (G.neighborFinset v)).trans_eq (Fintype.card_fin n)
      have hs1 : c1 * (n : ℝ) ^ (c + 1) ≤
          ∑ u ∈ G.neighborFinset v,
            ((#(G.neighborFinset v ∩ G.neighborFinset u)).choose c : ℝ) := by
        have hJ := sum_choose_ge_of_sum_ge (G.neighborFinset v)
          (fun u ↦ #(G.neighborFinset v ∩ G.neighborFinset u)) hc hnR_pos hNv_le
          (by
            have : 2 * (c : ℝ) ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hn_c
            nlinarith)
          hs1_sum
        refine le_trans ?_ hJ
        have heq :
            (η * (n : ℝ) ^ 2) ^ c / ((Nat.factorial c : ℝ) * (2 : ℝ) ^ c * (n : ℝ) ^ (c - 1)) =
            c1 * (n : ℝ) ^ (c + 1) := by
          dsimp only [c1]
          rw [mul_pow, ← pow_mul]
          have hpow : (n : ℝ) ^ (2 * c) = (n : ℝ) ^ (c + 1) * (n : ℝ) ^ (c - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          have hne : (n : ℝ) ^ (c - 1) ≠ 0 := (pow_pos hnR_pos _).ne'
          field_simp [hne]
        exact heq.ge
      -- Double-count Step 1 as sum over `S_2 ∈ (N(v)).powersetCard c`
      let S2set := (G.neighborFinset v).powersetCard c
      let deg2 : Finset (Fin n) → ℕ := fun S2 ↦
        #((G.neighborFinset v).filter fun u ↦ S2 ⊆ G.neighborFinset u)
      have hdc1 :
          ∑ u ∈ G.neighborFinset v, (#(G.neighborFinset v ∩ G.neighborFinset u)).choose c =
          ∑ S2 ∈ S2set, deg2 S2 := by
        calc
          ∑ u ∈ G.neighborFinset v, (#(G.neighborFinset v ∩ G.neighborFinset u)).choose c
            = ∑ u ∈ G.neighborFinset v,
                #((G.neighborFinset v ∩ G.neighborFinset u).powersetCard c) :=
              Finset.sum_congr rfl fun u _ ↦ (Finset.card_powersetCard c _).symm
          _ = ∑ u ∈ G.neighborFinset v,
                ∑ S2 ∈ S2set, if S2 ⊆ G.neighborFinset u then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext S2
              simp [S2set, Finset.mem_powersetCard, Finset.subset_inter_iff]
              tauto
          _ = ∑ S2 ∈ S2set,
                ∑ u ∈ G.neighborFinset v, if S2 ⊆ G.neighborFinset u then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ S2 ∈ S2set, deg2 S2 :=
              Finset.sum_congr rfl fun S2 _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
      have hS2_card : (#S2set : ℝ) ≤ (n : ℝ) ^ c := by
        have h1 : #S2set ≤ (n : ℕ).choose c := by
          rw [Finset.card_powersetCard]
          exact Nat.choose_le_choose c ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        have h2 : n.choose c ≤ n ^ c :=
          (by rw [Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos c) :
            n.choose c ≤ n.descFactorial c).trans (Nat.descFactorial_le_pow n c)
        exact_mod_cast h1.trans h2
      have hdc1R : c1 * (n : ℝ) ^ (c + 1) ≤ ∑ S2 ∈ S2set, (deg2 S2 : ℝ) := by
        have :
            (∑ u ∈ G.neighborFinset v,
              ((#(G.neighborFinset v ∩ G.neighborFinset u)).choose c : ℝ)) =
            ∑ S2 ∈ S2set, (deg2 S2 : ℝ) := by exact_mod_cast hdc1
        linarith
      -- Step 2: apply Jensen over `S2 ∈ S2set` with `k = b`
      have hs2 : c2 * (n : ℝ) ^ (b + c) ≤ ∑ S2 ∈ S2set, ((deg2 S2).choose b : ℝ) := by
        have hJ := sum_choose_ge_of_sum_ge S2set deg2 hb (pow_pos hnR_pos c) hS2_card
          (by
            have : 2 * (b : ℝ) ≤ (n : ℝ) * c1 := (div_le_iff₀ hc1_pos).mp hn_b
            have hpow : (n : ℝ) ^ (c + 1) = (n : ℝ) * (n : ℝ) ^ c := by rw [pow_succ, mul_comm]
            rw [hpow]
            nlinarith [pow_pos hnR_pos c])
          hdc1R
        refine le_trans ?_ hJ
        have heq : (c1 * (n : ℝ) ^ (c + 1)) ^ b /
            ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b * ((n : ℝ) ^ c) ^ (b - 1)) =
            c2 * (n : ℝ) ^ (b + c) := by
          dsimp only [c2]
          rw [mul_pow, ← pow_mul, ← pow_mul]
          have hpow : (n : ℝ) ^ ((c + 1) * b) = (n : ℝ) ^ (b + c) * (n : ℝ) ^ (c * (b - 1)) := by
            rw [← pow_add]; congr 1
            obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
            rw [hb', Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
          rw [hpow]
          have hne : (n : ℝ) ^ (c * (b - 1)) ≠ 0 := (pow_pos hnR_pos _).ne'
          field_simp [hne]
        exact heq.ge
      -- Identify `∑ S2 ∈ S2set, (deg2 S2).choose b` with the count over `P_bc`
      have hmatch : (∑ S2 ∈ S2set, ((deg2 S2).choose b : ℝ)) =
          ∑ p ∈ P_bc, if (∀ x ∈ p.1, G.Adj v x) ∧ (∀ y ∈ p.2, G.Adj v y) then (1 : ℝ) else 0 := by
        suffices hnat : ∑ S2 ∈ S2set, (deg2 S2).choose b =
            #(P_bc.filter fun p ↦ (∀ x ∈ p.1, G.Adj v x) ∧ (∀ y ∈ p.2, G.Adj v y)) by
          rw [Finset.sum_boole]
          exact_mod_cast hnat
        calc
          ∑ S2 ∈ S2set, (deg2 S2).choose b
            = ∑ S2 ∈ S2set,
                #(((G.neighborFinset v).filter fun u ↦ S2 ⊆ G.neighborFinset u).powersetCard b) :=
              Finset.sum_congr rfl fun S2 _ ↦ (Finset.card_powersetCard b _).symm
          _ = #(S2set.sigma fun S2 ↦
                ((G.neighborFinset v).filter fun u ↦ S2 ⊆ G.neighborFinset u).powersetCard b) :=
              (Finset.card_sigma _ _).symm
          _ = #(P_bc.filter fun p ↦ (∀ x ∈ p.1, G.Adj v x) ∧ (∀ y ∈ p.2, G.Adj v y)) := by
              refine Finset.card_bij (fun x _ ↦ (x.2, x.1)) (fun x hx ↦ ?_)
                (fun x _ y _ h ↦ ?_) (fun p hp ↦ ?_)
              · obtain ⟨hS2, hS1⟩ := Finset.mem_sigma.mp hx
                obtain ⟨hS2sub, hS2card⟩ := Finset.mem_powersetCard.mp hS2
                obtain ⟨hS1sub, hS1card⟩ := Finset.mem_powersetCard.mp hS1
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS1card⟩,
                     Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS2card⟩⟩,
                    fun u hu w hw ↦ (G.mem_neighborFinset u w).mp
                      ((Finset.mem_filter.mp (hS1sub hu)).2 hw)⟩,
                  fun u hu ↦ (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp (hS1sub hu)).1,
                  fun w hw ↦ (G.mem_neighborFinset v w).mp (hS2sub hw)⟩
              · cases x; cases y; simp only [Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩; rfl
              · obtain ⟨hpP, hp1, hp2⟩ := Finset.mem_filter.mp hp
                obtain ⟨hpProd, hpAdj⟩ := Finset.mem_filter.mp hpP
                obtain ⟨h1c, h2c⟩ := Finset.mem_product.mp hpProd
                refine ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
                · exact Finset.mem_powersetCard.mpr
                    ⟨fun w hw ↦ (G.mem_neighborFinset v w).mpr (hp2 w hw),
                      (Finset.mem_powersetCard.mp h2c).2⟩
                · exact Finset.mem_powersetCard.mpr
                    ⟨fun u hu ↦ Finset.mem_filter.mpr
                      ⟨(G.mem_neighborFinset v u).mpr (hp1 u hu),
                        fun w hw ↦ (G.mem_neighborFinset u w).mpr (hpAdj u hu w hw)⟩,
                      (Finset.mem_powersetCard.mp h1c).2⟩
      linarith
    -- Step 3: sum over `v` and apply Jensen over `P_bc` with `k = a`
    let degP : Finset (Fin n) × Finset (Fin n) → ℕ := fun p ↦
      #(Finset.univ.filter fun v : Fin n ↦ (∀ x ∈ p.1, G.Adj v x) ∧ (∀ y ∈ p.2, G.Adj v y))
    have hsumP : c2 * (n : ℝ) ^ (b + c + 1) ≤ ∑ p ∈ P_bc, (degP p : ℝ) := by
      have h1 : c2 * (n : ℝ) ^ (b + c + 1) ≤
          ∑ v : Fin n, ∑ p ∈ P_bc,
            if (∀ x ∈ p.1, G.Adj v x) ∧ (∀ y ∈ p.2, G.Adj v y) then (1 : ℝ) else 0 := by
        calc
          c2 * (n : ℝ) ^ (b + c + 1) = (n : ℝ) * (c2 * (n : ℝ) ^ (b + c)) := by
            rw [pow_succ]; ring
          _ = ∑ _v : Fin n, (c2 * (n : ℝ) ^ (b + c)) := by simp [Finset.sum_const]
          _ ≤ ∑ v : Fin n, ∑ p ∈ P_bc,
              if (∀ x ∈ p.1, G.Adj v x) ∧ (∀ y ∈ p.2, G.Adj v y) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun v _ ↦ hstep12 v
      rw [Finset.sum_comm] at h1
      refine h1.trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
      rw [Finset.sum_boole]
    have hP_card : (#P_bc : ℝ) ≤ (n : ℝ) ^ (b + c) := by
      have hsub : #P_bc ≤ #(Finset.univ.powersetCard b ×ˢ Finset.univ.powersetCard c) :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin] at hsub
      have hnb : n.choose b ≤ n ^ b :=
        (by rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos b) :
          n.choose b ≤ n.descFactorial b).trans (Nat.descFactorial_le_pow n b)
      have hnc : n.choose c ≤ n ^ c :=
        (by rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos c) :
          n.choose c ≤ n.descFactorial c).trans (Nat.descFactorial_le_pow n c)
      have hmul : n.choose b * n.choose c ≤ n ^ (b + c) := by
        rw [pow_add]; exact Nat.mul_le_mul hnb hnc
      exact_mod_cast hsub.trans hmul
    have hn_a : 2 * (a : ℝ) / c2 ≤ (n : ℝ) := by
      have h1 : Nat.ceil (2 * (a : ℝ) / c2) ≤ N₀ :=
        le_trans (Nat.le_succ _) ((le_max_right _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn_small))
    have hs3 : c3 * (n : ℝ) ^ h ≤ ∑ p ∈ P_bc, ((degP p).choose a : ℝ) := by
      have hJ := sum_choose_ge_of_sum_ge P_bc degP ha (pow_pos hnR_pos (b + c)) hP_card
        (by
          have : 2 * (a : ℝ) ≤ (n : ℝ) * c2 := (div_le_iff₀ hc2_pos).mp hn_a
          have hpow : (n : ℝ) ^ (b + c + 1) = (n : ℝ) * (n : ℝ) ^ (b + c) := by
            rw [pow_succ, mul_comm]
          rw [hpow]
          nlinarith [pow_pos hnR_pos (b + c)])
        hsumP
      refine le_trans ?_ hJ
      have heq : (c2 * (n : ℝ) ^ (b + c + 1)) ^ a /
          ((Nat.factorial a : ℝ) * (2 : ℝ) ^ a * ((n : ℝ) ^ (b + c)) ^ (a - 1)) =
          c3 * (n : ℝ) ^ h := by
        dsimp only [c3]
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have hpow :
            (n : ℝ) ^ ((b + c + 1) * a) = (n : ℝ) ^ h * (n : ℝ) ^ ((b + c) * (a - 1)) := by
          rw [← pow_add]; congr 1
          have h1 : h = a + b + c := habc.symm
          rw [h1]
          obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
          rw [ha', Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
        rw [hpow]
        have hne : (n : ℝ) ^ ((b + c) * (a - 1)) ≠ 0 := (pow_pos hnR_pos _).ne'
        field_simp [hne]
      exact heq.ge
    -- Step 4: convert to blowup tuples `T : Finset (Fin 3 → Finset (Fin n))`
    let sigT := P_bc.sigma fun p ↦
      (Finset.univ.filter fun v : Fin n ↦
        (∀ x ∈ p.1, G.Adj v x) ∧ (∀ y ∈ p.2, G.Adj v y)).powersetCard a
    let toTuple : (Σ _ : Finset (Fin n) × Finset (Fin n), Finset (Fin n)) →
        (Fin 3 → Finset (Fin n)) := fun ⟨⟨S1, S2⟩, S0⟩ i ↦
      match i with | 0 => S0 | 1 => S1 | 2 => S2
    let T : Finset (Fin 3 → Finset (Fin n)) := sigT.image toTuple
    have hT_card : #sigT = #T := by
      symm
      refine Finset.card_image_of_injOn fun x _ y _ hxy ↦ ?_
      rcases x with ⟨⟨x1, x2⟩, x0⟩
      rcases y with ⟨⟨y1, y2⟩, y0⟩
      have h0 : x0 = y0 := congrFun hxy 0
      have h1 : x1 = y1 := congrFun hxy 1
      have h2 : x2 = y2 := congrFun hxy 2
      subst h0; subst h1; subst h2; rfl
    have hsig_eq : (#sigT : ℝ) = ∑ p ∈ P_bc, ((degP p).choose a : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_powersetCard]
    have hT_bound : #T ≤ G.copyCount H * (2 ^ h) ^ 3 := by
      refine card_blowup_le_copyCount_mul_pow H G col T ?_ ?_ ?_
      · intro A hA i
        obtain ⟨⟨⟨S1, S2⟩, S0⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hp, hS0⟩ := Finset.mem_sigma.mp hmem
        obtain ⟨hpProd, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1c, h2c⟩ := Finset.mem_product.mp hpProd
        fin_cases i
        · exact (Finset.mem_powersetCard.mp hS0).2
        · exact (Finset.mem_powersetCard.mp h1c).2
        · exact (Finset.mem_powersetCard.mp h2c).2
      · intro A hA i j hij
        obtain ⟨⟨⟨S1, S2⟩, S0⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hp, hS0⟩ := Finset.mem_sigma.mp hmem
        have h12 := (Finset.mem_filter.mp hp).2
        have h0 := (Finset.mem_powersetCard.mp hS0).1
        rw [Finset.disjoint_left]
        intro x hxi hxj
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · exact G.loopless.irrefl x ((Finset.mem_filter.mp (h0 hxi)).2.1 x hxj)
        · exact G.loopless.irrefl x ((Finset.mem_filter.mp (h0 hxi)).2.2 x hxj)
        · exact G.loopless.irrefl x ((Finset.mem_filter.mp (h0 hxj)).2.1 x hxi)
        · exact hij rfl
        · exact G.loopless.irrefl x (h12 x hxi x hxj)
        · exact G.loopless.irrefl x ((Finset.mem_filter.mp (h0 hxj)).2.2 x hxi)
        · exact G.loopless.irrefl x (h12 x hxj x hxi)
        · exact hij rfl
      · intro A hA u v huv x hx y hy
        obtain ⟨⟨⟨S1, S2⟩, S0⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hp, hS0⟩ := Finset.mem_sigma.mp hmem
        have h12 := (Finset.mem_filter.mp hp).2
        have h0 := (Finset.mem_powersetCard.mp hS0).1
        have hne : col u ≠ col v := col.valid huv
        generalize hcu : col u = cu at hx hne
        generalize hcv : col v = cv at hy hne
        fin_cases cu <;> fin_cases cv
        · exact (hne rfl).elim
        · exact (Finset.mem_filter.mp (h0 hx)).2.1 y hy
        · exact (Finset.mem_filter.mp (h0 hx)).2.2 y hy
        · exact ((Finset.mem_filter.mp (h0 hy)).2.1 x hx).symm
        · exact (hne rfl).elim
        · exact h12 x hx y hy
        · exact ((Finset.mem_filter.mp (h0 hy)).2.2 x hx).symm
        · exact (h12 y hy x hx).symm
        · exact (hne rfl).elim
    have hcopy_ge : (c3 / ((2 ^ h) ^ 3 : ℝ)) * (n : ℝ) ^ h ≤ (G.copyCount H : ℝ) := by
      have h1 : c3 * (n : ℝ) ^ h ≤ (G.copyCount H : ℝ) * ((2 ^ h) ^ 3 : ℝ) := by
        have hT_R : (#T : ℝ) ≤ (G.copyCount H : ℝ) * ((2 ^ h) ^ 3 : ℝ) := by exact_mod_cast hT_bound
        rw [← hT_card, hsig_eq] at hT_R
        exact hs3.trans hT_R
      have hpos : (0 : ℝ) < ((2 ^ h) ^ 3 : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      exact h1
    have hμ_le : μ ≤ c3 / ((2 ^ h) ^ 3 : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
    calc
      μ * ε * (n : ℝ) ^ h ≤ μ * 1 * (n : ℝ) ^ h := by gcongr
      _ = μ * (n : ℝ) ^ h := by ring
      _ ≤ (c3 / ((2 ^ h) ^ 3 : ℝ)) * (n : ℝ) ^ h :=
        mul_le_mul_of_nonneg_right hμ_le (by positivity)
      _ ≤ (G.copyCount H : ℝ) := hcopy_ge

end CaseOneUpper

section CaseTwoUpper

/-- **Case 2 upper bound**: every finite `3`-chromatic graph `H` having a critical edge and
containing a triangle satisfies `H.linRemovalThreshold ≤ 1 / 3` (proved via
`IsPopularEdgeAdmissible`). -/
theorem linRemovalThreshold_le_third_of_isCriticalEdge_and_triangle {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3)
    (hcrit : ∃ e, H.IsCriticalEdge e) (htri : (⊤ : SimpleGraph (Fin 3)) ⊑ H) :
    H.linRemovalThreshold ≤ 1 / 3 := by
  classical
  obtain ⟨e₀, he₀_crit⟩ := hcrit
  induction e₀ using Sym2.ind with | _ u₀ v₀
  have huv₀ : H.Adj u₀ v₀ := he₀_crit.1
  have hne_uv₀ : u₀ ≠ v₀ := H.ne_of_adj huv₀
  have hcol2 : (H.deleteEdges {s(u₀, v₀)}).Colorable 2 := by
    have hlt := he₀_crit.chromaticNumber_deleteEdges_eq_sub_one hchi
    exact chromaticNumber_le_iff_colorable.mp (hlt.trans_le (by norm_num))
  obtain ⟨col0⟩ := hcol2
  have hsame : col0 u₀ = col0 v₀ := by
    by_contra hne
    have h2 : H.Colorable 2 := ⟨Coloring.mk col0 fun {x y} hxy ↦ by
      by_cases hse : s(x, y) = s(u₀, v₀)
      · rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact Ne.symm hne
      · exact col0.valid (deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hse⟩)⟩
    have hle := h2.chromaticNumber_le
    rw [hchi] at hle
    norm_num at hle
  -- Normalize color so `col2 u₀ = col2 v₀ = 0`
  let col2 : W → Fin 2 := fun w ↦ if col0 u₀ = 0 then col0 w else 1 - col0 w
  have hcol2_u₀ : col2 u₀ = 0 := by
    dsimp only [col2]
    split_ifs with h
    · exact h
    · revert h; generalize col0 u₀ = x; fin_cases x <;> decide
  have hcol2_v₀ : col2 v₀ = 0 := by rw [show col2 v₀ = col2 u₀ by simp [col2, hsame], hcol2_u₀]
  have hcol2_valid : ∀ {x y : W}, H.Adj x y → s(x, y) ≠ s(u₀, v₀) → col2 x ≠ col2 y := by
    intro x y hxy hse
    have hne := col0.valid (deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hse⟩)
    dsimp only [col2]
    split_ifs
    · exact hne
    · revert hne; generalize col0 x = cx; generalize col0 y = cy
      fin_cases cx <;> fin_cases cy <;> decide
  -- 4-part decomposition: `0 ↦ {u₀}`, `1 ↦ {v₀}`, `2 ↦ A`, `3 ↦ B`
  let part : W → Fin 4 := fun w ↦
    if w = u₀ then 0 else if w = v₀ then 1 else if col2 w = 0 then 2 else 3
  have hu₀_uniq : ∀ w : W, part w = part u₀ → w = u₀ := fun w hw ↦ by
    dsimp only [part] at hw
    simp only [ite_true] at hw
    by_contra hwu
    simp only [hwu, ite_false] at hw
    split_ifs at hw <;> exact absurd hw (by decide)
  have hv₀_uniq : ∀ w : W, part w = part v₀ → w = v₀ := fun w hw ↦ by
    dsimp only [part] at hw
    simp only [hne_uv₀.symm, ite_false, ite_true] at hw
    by_contra hwv
    by_cases hwu : w = u₀
    · simp only [hwu, ite_true] at hw; exact absurd hw (by decide)
    · simp only [hwu, hwv, ite_false] at hw
      split_ifs at hw <;> exact absurd hw (by decide)
  let A_set : Finset W := Finset.univ.filter fun w ↦ part w = 2
  let B_set : Finset W := Finset.univ.filter fun w ↦ part w = 3
  set a : ℕ := #A_set
  set b : ℕ := #B_set
  set h : ℕ := Fintype.card W
  have hb_pos : 1 ≤ b := by
    by_contra h0
    have hB0 : B_set = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨φ⟩ := htri
    have hcol_all : ∀ w : W, col2 w = 0 := fun w ↦ by
      by_contra hne
      have hw1 : col2 w = 1 := by revert hne; generalize col2 w = x; fin_cases x <;> decide
      have hwu : w ≠ u₀ := fun h ↦ by rw [h, hcol2_u₀] at hw1; exact absurd hw1 (by decide)
      have hwv : w ≠ v₀ := fun h ↦ by rw [h, hcol2_v₀] at hw1; exact absurd hw1 (by decide)
      have hmem : w ∈ B_set :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, by simp [part, hwu, hwv, hne]⟩
      exact Finset.notMem_empty w (hB0 ▸ hmem)
    have h01 : H.Adj (φ 0) (φ 1) := φ.toHom.map_adj (by decide)
    have h12 : H.Adj (φ 1) (φ 2) := φ.toHom.map_adj (by decide)
    by_cases he1 : s(φ 0, φ 1) = s(u₀, v₀)
    · have he2 : s(φ 1, φ 2) ≠ s(u₀, v₀) := by
        rw [← he1]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (φ.injective h1) (by decide)
        · exact absurd (φ.injective h2) (by decide)
      exact hcol2_valid h12 he2 ((hcol_all _).trans (hcol_all _).symm)
    · exact hcol2_valid h01 he1 ((hcol_all _).trans (hcol_all _).symm)
  have hab_eq : a + b = h - 2 := by
    have hsum : ∑ i : Fin 4, #(Finset.univ.filter fun w : W ↦ part w = i) = h := by
      dsimp only [h]
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := part) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
    have h0 : #(Finset.univ.filter fun w : W ↦ part w = 0) = 1 := by
      have : (Finset.univ.filter fun w : W ↦ part w = 0) = {u₀} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw ↦ hu₀_uniq w (by simpa [part] using hw), fun hw ↦ by simp [hw, part]⟩
      rw [this, Finset.card_singleton]
    have h1 : #(Finset.univ.filter fun w : W ↦ part w = 1) = 1 := by
      have : (Finset.univ.filter fun w : W ↦ part w = 1) = {v₀} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw ↦ hv₀_uniq w (by simpa [part, hne_uv₀.symm] using hw),
          fun hw ↦ by simp [hw, part, hne_uv₀.symm]⟩
      rw [this, Finset.card_singleton]
    rw [Fin.sum_univ_four, h0, h1] at hsum
    change 1 + 1 + a + b = h at hsum
    omega
  -- Show `1 / 3 + η` is popular-edge admissible for every `η > 0`
  refine le_of_forall_pos_le_add fun η hη ↦ csInf_le H.bddBelow_isLinRemovalAdmissible ?_
  have hH_nonempty : H.edgeSet.Nonempty := ⟨s(u₀, v₀), huv₀⟩
  refine IsPopularEdgeAdmissible.isLinRemovalAdmissible hH_nonempty ?_
  have hγ_nonneg : 0 ≤ (1 : ℝ) / 3 + η := by linarith
  let c1 : ℝ := (η / 3) ^ a / ((Nat.factorial a : ℝ) * (2 : ℝ) ^ a)
  have hc1_pos : 0 < c1 := by positivity
  let c2 : ℝ :=
    if a = 0 then η ^ b / ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b)
    else c1 ^ b / ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b)
  have hc2_pos : 0 < c2 := by dsimp only [c2]; split_ifs <;> positivity
  let N₀ : ℕ := max (Nat.ceil (2 / η) + 1)
    (max (Nat.ceil (2 * (b : ℝ) / η) + 1)
      (max (Nat.ceil (6 * (a : ℝ) / η) + 1) (Nat.ceil (2 * (b : ℝ) / c1) + 1)))
  have hN₀_pos : 1 ≤ N₀ := by omega
  let β : ℝ := min (c2 / ((2 ^ h) ^ 4 : ℝ)) (1 / (N₀ : ℝ) ^ (h - 2))
  have hβ_pos : 0 < β := by positivity
  refine ⟨hγ_nonneg, β, hβ_pos, fun n G _ hdeg φ ↦ ?_⟩
  -- Pick a triangle `(x, y, z)` inside `φ`, so one of its 3 edges has `≥ η n` common neighbors
  obtain ⟨tri⟩ := htri
  let x : Fin n := φ (tri 0)
  let y : Fin n := φ (tri 1)
  let z : Fin n := φ (tri 2)
  have hxy_edge : s(x, y) ∈ copyEdgeSet φ :=
    ⟨s(tri 0, tri 1), tri.toHom.map_adj (by decide), rfl⟩
  have hyz_edge : s(y, z) ∈ copyEdgeSet φ :=
    ⟨s(tri 1, tri 2), tri.toHom.map_adj (by decide), rfl⟩
  have hzx_edge : s(z, x) ∈ copyEdgeSet φ :=
    ⟨s(tri 2, tri 0), tri.toHom.map_adj (by decide), rfl⟩
  have hdeg_v : ∀ v : Fin n, ((1 : ℝ) / 3 + η) * (n : ℝ) ≤ (#(G.neighborFinset v) : ℝ) :=
    fun v ↦ by
      have h1 := hdeg.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
      simpa [G.card_neighborFinset_eq_degree] using h1
  -- Pigeonhole on `N(x), N(y), N(z)`: sum of pairwise intersections is `≥ 3 η n`
  have hex_good : ∃ p q : Fin n, s(p, q) ∈ copyEdgeSet φ ∧ G.Adj p q ∧
      η * (n : ℝ) ≤ (#(G.neighborFinset p ∩ G.neighborFinset q) : ℝ) := by
    have hsum_ge : 3 * η * (n : ℝ) ≤
        (#(G.neighborFinset x ∩ G.neighborFinset y) : ℝ) +
        (#(G.neighborFinset y ∩ G.neighborFinset z) : ℝ) +
        (#(G.neighborFinset z ∩ G.neighborFinset x) : ℝ) := by
      have hnat : #(G.neighborFinset x) + #(G.neighborFinset y) + #(G.neighborFinset z) ≤
          n + #(G.neighborFinset x ∩ G.neighborFinset y) +
            #(G.neighborFinset y ∩ G.neighborFinset z) +
            #(G.neighborFinset z ∩ G.neighborFinset x) := by
        have h1 := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
        have h2 := Finset.card_union_add_card_inter
          (G.neighborFinset x ∪ G.neighborFinset y) (G.neighborFinset z)
        have h3 : (G.neighborFinset x ∪ G.neighborFinset y) ∩ G.neighborFinset z =
            (G.neighborFinset x ∩ G.neighborFinset z) ∪ (G.neighborFinset y ∩ G.neighborFinset z) :=
          Finset.union_inter_distrib_right _ _ _
        have h4 : #((G.neighborFinset x ∩ G.neighborFinset z) ∪
            (G.neighborFinset y ∩ G.neighborFinset z)) ≤
            #(G.neighborFinset x ∩ G.neighborFinset z) +
            #(G.neighborFinset y ∩ G.neighborFinset z) := Finset.card_union_le _ _
        have h5 : #((G.neighborFinset x ∪ G.neighborFinset y) ∪ G.neighborFinset z) ≤ n := by
          simpa using Finset.card_le_univ
            ((G.neighborFinset x ∪ G.neighborFinset y) ∪ G.neighborFinset z)
        have h6 : G.neighborFinset x ∩ G.neighborFinset z =
            G.neighborFinset z ∩ G.neighborFinset x := Finset.inter_comm _ _
        rw [h3, h6] at h2
        rw [h6] at h4
        omega
      have hR : (#(G.neighborFinset x) : ℝ) + (#(G.neighborFinset y) : ℝ) +
          (#(G.neighborFinset z) : ℝ) ≤ (n : ℝ) +
            (#(G.neighborFinset x ∩ G.neighborFinset y) : ℝ) +
            (#(G.neighborFinset y ∩ G.neighborFinset z) : ℝ) +
            (#(G.neighborFinset z ∩ G.neighborFinset x) : ℝ) := by exact_mod_cast hnat
      linarith [hdeg_v x, hdeg_v y, hdeg_v z]
    by_cases h1 : η * (n : ℝ) ≤ (#(G.neighborFinset x ∩ G.neighborFinset y) : ℝ)
    · exact ⟨x, y, hxy_edge, φ.toHom.map_adj (tri.toHom.map_adj (by decide)), h1⟩
    · by_cases h2 : η * (n : ℝ) ≤ (#(G.neighborFinset y ∩ G.neighborFinset z) : ℝ)
      · exact ⟨y, z, hyz_edge, φ.toHom.map_adj (tri.toHom.map_adj (by decide)), h2⟩
      · exact ⟨z, x, hzx_edge, φ.toHom.map_adj (tri.toHom.map_adj (by decide)), by linarith⟩
  obtain ⟨p, q, hpq_mem, hpq_adj, hpq_cn⟩ := hex_good
  refine ⟨s(p, q), hpq_mem, ?_⟩
  by_cases hn_small : n < N₀
  · have hcopy1 : 1 ≤ copyCountContainingEdge H G s(p, q) := by
      have hne : Nonempty {K : G.Subgraph // Nonempty (K.coe ≃g H) ∧ s(p, q) ∈ K.edgeSet} :=
        ⟨⟨φ.toSubgraph, ⟨φ.isoToSubgraph.symm⟩,
          by rwa [edgeSet_toSubgraph_eq_copyEdgeSet]⟩⟩
      rw [copyCountContainingEdge_def, Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    have hn_le : (n : ℝ) ^ (h - 2) ≤ (N₀ : ℝ) ^ (h - 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hn_small.le) (h - 2)
    have hβ_le : β ≤ 1 / (N₀ : ℝ) ^ (h - 2) := min_le_right _ _
    calc
      β * (n : ℝ) ^ (h - 2) ≤ (1 / (N₀ : ℝ) ^ (h - 2)) * (N₀ : ℝ) ^ (h - 2) :=
        mul_le_mul hβ_le hn_le (by positivity) (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
      _ ≤ (copyCountContainingEdge H G s(p, q) : ℝ) := by exact_mod_cast hcopy1
  · push Not at hn_small
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn_small
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let Y : Finset (Fin n) := G.neighborFinset p ∩ G.neighborFinset q
    have hY_ge : η * (n : ℝ) ≤ (#Y : ℝ) := hpq_cn
    let base : Finset (Fin n) := Finset.univ \ {p, q}
    let T_pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
      (base.powersetCard a ×ˢ Y.powersetCard b).filter fun P ↦
        ∀ x ∈ P.1, ∀ y ∈ P.2, G.Adj x y
    let toTuple : Finset (Fin n) × Finset (Fin n) → (Fin 4 → Finset (Fin n)) := fun ⟨SA, SB⟩ i ↦
      match i with | 0 => {p} | 1 => {q} | 2 => SA | 3 => SB
    let T : Finset (Fin 4 → Finset (Fin n)) := T_pairs.image toTuple
    have hT_card : #T_pairs = #T := by
      symm
      refine Finset.card_image_of_injOn fun x _ y _ hxy ↦ ?_
      rcases x with ⟨xA, xB⟩; rcases y with ⟨yA, yB⟩
      have hA : xA = yA := congrFun hxy 2
      have hB : xB = yB := congrFun hxy 3
      subst hA; subst hB; rfl
    have hT_bound : #T ≤ copyCountContainingEdge H G s(p, q) * (2 ^ h) ^ 4 := by
      refine card_blowup_le_copyCountContainingEdge_mul_pow H G part huv₀ p q T ?_ ?_ ?_ ?_
      · intro A hA i
        obtain ⟨⟨SA, SB⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hSA, hSB⟩ := Finset.mem_product.mp hprod
        fin_cases i
        · have : (Finset.univ.filter fun w : W ↦ part w = 0) = {u₀} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hw ↦ hu₀_uniq w (by simpa [part] using hw), fun hw ↦ by simp [hw, part]⟩
          simp [toTuple, this]
        · have : (Finset.univ.filter fun w : W ↦ part w = 1) = {v₀} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hw ↦ hv₀_uniq w (by simpa [part, hne_uv₀.symm] using hw),
              fun hw ↦ by simp [hw, part, hne_uv₀.symm]⟩
          simp [toTuple, this]
        · exact (Finset.mem_powersetCard.mp hSA).2
        · exact (Finset.mem_powersetCard.mp hSB).2
      · intro A hA i j hij
        obtain ⟨⟨SA, SB⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hprod, hAB⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hSA, hSB⟩ := Finset.mem_product.mp hprod
        have hSAsub := (Finset.mem_powersetCard.mp hSA).1
        have hSBsub := (Finset.mem_powersetCard.mp hSB).1
        rw [Finset.disjoint_left]
        intro w hwi hwj
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · rw [Finset.mem_singleton] at hwi hwj
          exact G.ne_of_adj hpq_adj (hwi.symm.trans hwj)
        · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj
          exact (Finset.mem_sdiff.mp (hSAsub hwj)).2 (by simp)
        · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj
          exact G.loopless.irrefl p
            ((G.mem_neighborFinset p p).mp (Finset.mem_inter.mp (hSBsub hwj)).1)
        · rw [Finset.mem_singleton] at hwi hwj
          exact G.ne_of_adj hpq_adj (hwj.symm.trans hwi)
        · exact hij rfl
        · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj
          exact (Finset.mem_sdiff.mp (hSAsub hwj)).2 (by simp)
        · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj
          exact G.loopless.irrefl q
            ((G.mem_neighborFinset q q).mp (Finset.mem_inter.mp (hSBsub hwj)).2)
        · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi
          exact (Finset.mem_sdiff.mp (hSAsub hwi)).2 (by simp)
        · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi
          exact (Finset.mem_sdiff.mp (hSAsub hwi)).2 (by simp)
        · exact hij rfl
        · exact G.loopless.irrefl w (hAB w hwi w hwj)
        · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi
          exact G.loopless.irrefl p
            ((G.mem_neighborFinset p p).mp (Finset.mem_inter.mp (hSBsub hwi)).1)
        · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi
          exact G.loopless.irrefl q
            ((G.mem_neighborFinset q q).mp (Finset.mem_inter.mp (hSBsub hwi)).2)
        · exact G.loopless.irrefl w (hAB w hwj w hwi)
        · exact hij rfl
      · intro A hA u v huv x hx y hy
        obtain ⟨⟨SA, SB⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hprod, hAB⟩ := Finset.mem_filter.mp hmem
        obtain ⟨_, hSB⟩ := Finset.mem_product.mp hprod
        have hSBsub := (Finset.mem_powersetCard.mp hSB).1
        have hc0 : ∀ w, part w = 0 ∨ part w = 1 ∨ part w = 2 → col2 w = 0 := fun w hw ↦ by
          rcases hw with h | h | h
          · rw [hu₀_uniq w (by simpa [part] using h), hcol2_u₀]
          · rw [hv₀_uniq w (by simpa [part, hne_uv₀.symm] using h), hcol2_v₀]
          · dsimp only [part] at h
            by_cases h1 : w = u₀
            · rw [h1, hcol2_u₀]
            · by_cases h2 : w = v₀
              · rw [h2, hcol2_v₀]
              · simp only [h1, h2, ite_false] at h
                split_ifs at h with h3
                · exact h3
                · exact absurd h (by decide)
        have hc1 : ∀ w, part w = 3 → col2 w = 1 := fun w hw ↦ by
          dsimp only [part] at hw
          split_ifs at hw with h1 h2 h3
          · exact absurd hw (by decide)
          · exact absurd hw (by decide)
          · exact absurd hw (by decide)
          · revert h3; generalize col2 w = cw; fin_cases cw <;> decide
        have hbad0 : ∀ (i j : Fin 4), part u = i → part v = j →
            (i = 0 ∨ i = 1 ∨ i = 2) → (j = 0 ∨ j = 1 ∨ j = 2) →
            ¬ (i = 0 ∧ j = 1) → ¬ (i = 1 ∧ j = 0) → False := by
          intro i j hi hj hi0 hj0 h01 h10
          have hse : s(u, v) ≠ s(u₀, v₀) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h01 ⟨by simp [← hi, part], by simp [← hj, part, hne_uv₀.symm]⟩
            · exact h10 ⟨by simp [← hi, part, hne_uv₀.symm], by simp [← hj, part]⟩
          exact hcol2_valid huv hse ((hc0 u (hi ▸ hi0)).trans (hc0 v (hj ▸ hj0)).symm)
        generalize hiu : part u = iu at hx
        generalize hiv : part v = iv at hy
        fin_cases iu <;> fin_cases iv
        · exact (hbad0 0 0 hiu hiv (Or.inl rfl) (Or.inl rfl) (by decide) (by decide)).elim
        · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hpq_adj
        · exact (hbad0 0 2 hiu hiv (Or.inl rfl) (Or.inr (Or.inr rfl))
            (by decide) (by decide)).elim
        · rw [Finset.mem_singleton.mp hx]
          exact (G.mem_neighborFinset p y).mp (Finset.mem_inter.mp (hSBsub hy)).1
        · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hpq_adj.symm
        · exact (hbad0 1 1 hiu hiv (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
            (by decide) (by decide)).elim
        · exact (hbad0 1 2 hiu hiv (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            (by decide) (by decide)).elim
        · rw [Finset.mem_singleton.mp hx]
          exact (G.mem_neighborFinset q y).mp (Finset.mem_inter.mp (hSBsub hy)).2
        · exact (hbad0 2 0 hiu hiv (Or.inr (Or.inr rfl)) (Or.inl rfl)
            (by decide) (by decide)).elim
        · exact (hbad0 2 1 hiu hiv (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
            (by decide) (by decide)).elim
        · exact (hbad0 2 2 hiu hiv (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
            (by decide) (by decide)).elim
        · exact hAB x hx y hy
        · rw [Finset.mem_singleton.mp hy]
          exact ((G.mem_neighborFinset p x).mp (Finset.mem_inter.mp (hSBsub hx)).1).symm
        · rw [Finset.mem_singleton.mp hy]
          exact ((G.mem_neighborFinset q x).mp (Finset.mem_inter.mp (hSBsub hx)).2).symm
        · exact (hAB y hy x hx).symm
        · have hse : s(u, v) ≠ s(u₀, v₀) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · simp [part] at hiu
            · simp [part, hne_uv₀.symm] at hiu
          exact (hcol2_valid huv hse ((hc1 u hiu).trans (hc1 v hiv).symm)).elim
      · intro A hA
        obtain ⟨⟨SA, SB⟩, _, rfl⟩ := Finset.mem_image.mp hA
        simp [toTuple, part, hne_uv₀.symm]
    -- Lower bound `#T_pairs ≥ c2 * n ^ (h - 2)`
    have hTpairs_ge : c2 * (n : ℝ) ^ (h - 2) ≤ (#T_pairs : ℝ) := by
      by_cases ha0 : a = 0
      · have hb_eq : b = h - 2 := by omega
        have hT_eq : #T_pairs = (#Y).choose b := by
          rw [← Finset.card_powersetCard]
          refine Finset.card_bij (fun P _ ↦ P.2) (fun P hP ↦ ?_)
            (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun SB hSB ↦ ?_)
          · exact (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).2
          · have h1 := (Finset.mem_powersetCard.mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hP₁).1).1).2
            have h2 := (Finset.mem_powersetCard.mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hP₂).1).1).2
            rw [ha0, Finset.card_eq_zero] at h1 h2
            exact Prod.ext (h1.trans h2.symm) heq
          · refine ⟨(∅, SB), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, by simp [ha0]⟩, hSB⟩,
              fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩, rfl⟩
        rw [hT_eq, ← hb_eq]
        have hc2_eq : c2 = η ^ b / ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b) := by simp [c2, ha0]
        rw [hc2_eq]
        have hn_b : 2 * (b : ℝ) / η ≤ (n : ℝ) := by
          have h1 : Nat.ceil (2 * (b : ℝ) / η) ≤ N₀ :=
            le_trans (Nat.le_succ _) ((le_max_left _ _).trans (le_max_right _ _))
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn_small))
        have hchoose := max_sub_pow_le_factorial_mul_choose (#Y) b hb_pos
        have hY_sub : (η * (n : ℝ)) / 2 ≤ max ((#Y : ℝ) - (b : ℝ)) 0 := by
          have : 2 * (b : ℝ) ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hn_b
          exact le_trans (by linarith) (le_max_left _ _)
        have hpow : ((η * (n : ℝ)) / 2) ^ b ≤ (Nat.factorial b : ℝ) * ((#Y).choose b : ℝ) :=
          (pow_le_pow_left₀ (by positivity) hY_sub b).trans hchoose
        have hfac_pos : (0 : ℝ) < (Nat.factorial b : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
        rw [div_pow, mul_pow] at hpow
        have : η ^ b / ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b) * (n : ℝ) ^ b =
            (η ^ b * (n : ℝ) ^ b / (2 : ℝ) ^ b) / (Nat.factorial b : ℝ) := by ring
        rw [this, div_le_iff₀ hfac_pos]
        linarith
      · have ha_pos : 1 ≤ a := by omega
        have hc2_eq : c2 = c1 ^ b / ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b) := by simp [c2, ha0]
        rw [hc2_eq, ← hab_eq]
        have hn_2 : 2 / η ≤ (n : ℝ) := by
          have h1 : Nat.ceil (2 / η) ≤ N₀ := le_trans (Nat.le_succ _) (le_max_left _ _)
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn_small))
        have hn_a : 6 * (a : ℝ) / η ≤ (n : ℝ) := by
          have h1 : Nat.ceil (6 * (a : ℝ) / η) ≤ N₀ :=
            le_trans (Nat.le_succ _)
              ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn_small))
        have hn_b : 2 * (b : ℝ) / c1 ≤ (n : ℝ) := by
          have h1 : Nat.ceil (2 * (b : ℝ) / c1) ≤ N₀ :=
            le_trans (Nat.le_succ _)
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn_small))
        have hny_ge : ∀ y ∈ Y, (1 : ℝ) / 3 * (n : ℝ) ≤ (#(G.neighborFinset y ∩ base) : ℝ) := by
          intro y _
          have h1 := hdeg_v y
          have h2 : #(G.neighborFinset y) ≤ #(G.neighborFinset y ∩ base) + 2 := by
            have hsub :
                G.neighborFinset y ⊆ (G.neighborFinset y ∩ base) ∪ ({p, q} : Finset (Fin n)) :=
              fun w hw ↦ by
                by_cases hpq : w ∈ ({p, q} : Finset (Fin n))
                · exact Finset.mem_union_right _ hpq
                · exact Finset.mem_union_left _
                    (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hpq⟩⟩)
            exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left Finset.card_le_two _))
          have h2R : (#(G.neighborFinset y) : ℝ) ≤ (#(G.neighborFinset y ∩ base) : ℝ) + 2 := by
            exact_mod_cast h2
          have h2_le : 2 ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hn_2
          linarith
        have hY_le : (#Y : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ Y).trans_eq (Fintype.card_fin n)
        have hsum1 : (η / 3) * (n : ℝ) ^ 2 ≤ ∑ y ∈ Y, (#(G.neighborFinset y ∩ base) : ℝ) := by
          calc
            (η / 3) * (n : ℝ) ^ 2 = (η * (n : ℝ)) * ((1 : ℝ) / 3 * (n : ℝ)) := by ring
            _ ≤ (#Y : ℝ) * ((1 : ℝ) / 3 * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hY_ge (by positivity)
            _ = ∑ _y ∈ Y, ((1 : ℝ) / 3 * (n : ℝ)) := by simp [Finset.sum_const]
            _ ≤ ∑ y ∈ Y, (#(G.neighborFinset y ∩ base) : ℝ) := Finset.sum_le_sum hny_ge
        have hs1 :
            c1 * (n : ℝ) ^ (a + 1) ≤ ∑ y ∈ Y, ((#(G.neighborFinset y ∩ base)).choose a : ℝ) := by
          have hJ := sum_choose_ge_of_sum_ge Y (fun y ↦ #(G.neighborFinset y ∩ base)) ha_pos
            hnR_pos hY_le
            (by
              have : 6 * (a : ℝ) ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hn_a
              nlinarith)
            hsum1
          refine le_trans ?_ hJ
          have heq : ((η / 3) * (n : ℝ) ^ 2) ^ a /
              ((Nat.factorial a : ℝ) * (2 : ℝ) ^ a * (n : ℝ) ^ (a - 1)) =
              c1 * (n : ℝ) ^ (a + 1) := by
            dsimp only [c1]
            rw [mul_pow, ← pow_mul]
            have hpow : (n : ℝ) ^ (2 * a) = (n : ℝ) ^ (a + 1) * (n : ℝ) ^ (a - 1) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            have hne : (n : ℝ) ^ (a - 1) ≠ 0 := (pow_pos hnR_pos _).ne'
            field_simp [hne]
          exact heq.ge
        let SAset := base.powersetCard a
        let degA : Finset (Fin n) → ℕ := fun SA ↦ #(Y.filter fun y ↦ SA ⊆ G.neighborFinset y)
        have hdc : ∑ y ∈ Y, (#(G.neighborFinset y ∩ base)).choose a = ∑ SA ∈ SAset, degA SA := by
          calc
            ∑ y ∈ Y, (#(G.neighborFinset y ∩ base)).choose a
              = ∑ y ∈ Y, #((G.neighborFinset y ∩ base).powersetCard a) :=
                Finset.sum_congr rfl fun y _ ↦ (Finset.card_powersetCard a _).symm
            _ = ∑ y ∈ Y, ∑ SA ∈ SAset, if SA ⊆ G.neighborFinset y then 1 else 0 := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext SA
                simp [SAset, Finset.mem_powersetCard, Finset.subset_inter_iff]
                tauto
            _ = ∑ SA ∈ SAset, ∑ y ∈ Y, if SA ⊆ G.neighborFinset y then 1 else 0 := Finset.sum_comm
            _ = ∑ SA ∈ SAset, degA SA :=
                Finset.sum_congr rfl fun SA _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
        have hSA_card : (#SAset : ℝ) ≤ (n : ℝ) ^ a := by
          have h1 : #SAset ≤ n.choose a := by
            rw [Finset.card_powersetCard]
            exact Nat.choose_le_choose a ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
          have h2 : n.choose a ≤ n ^ a :=
            (by rw [Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos a) :
              n.choose a ≤ n.descFactorial a).trans (Nat.descFactorial_le_pow n a)
          exact_mod_cast h1.trans h2
        have hsum2 : c1 * (n : ℝ) ^ (a + 1) ≤ ∑ SA ∈ SAset, (degA SA : ℝ) := by
          have : (∑ y ∈ Y, ((#(G.neighborFinset y ∩ base)).choose a : ℝ)) =
              ∑ SA ∈ SAset, (degA SA : ℝ) := by exact_mod_cast hdc
          linarith
        have hs2 : c1 ^ b / ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b) * (n : ℝ) ^ (a + b) ≤
            ∑ SA ∈ SAset, ((degA SA).choose b : ℝ) := by
          have hJ := sum_choose_ge_of_sum_ge SAset degA hb_pos (pow_pos hnR_pos a) hSA_card
            (by
              have : 2 * (b : ℝ) ≤ (n : ℝ) * c1 := (div_le_iff₀ hc1_pos).mp hn_b
              have hpow : (n : ℝ) ^ (a + 1) = (n : ℝ) * (n : ℝ) ^ a := by rw [pow_succ, mul_comm]
              rw [hpow]
              nlinarith [pow_pos hnR_pos a])
            hsum2
          refine le_trans ?_ hJ
          have heq : (c1 * (n : ℝ) ^ (a + 1)) ^ b /
              ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b * ((n : ℝ) ^ a) ^ (b - 1)) =
              c1 ^ b / ((Nat.factorial b : ℝ) * (2 : ℝ) ^ b) * (n : ℝ) ^ (a + b) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            have hpow :
                (n : ℝ) ^ ((a + 1) * b) = (n : ℝ) ^ (a + b) * (n : ℝ) ^ (a * (b - 1)) := by
              rw [← pow_add]; congr 1
              obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
              rw [hb', Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
            rw [hpow]
            have hne : (n : ℝ) ^ (a * (b - 1)) ≠ 0 := (pow_pos hnR_pos _).ne'
            field_simp [hne]
          exact heq.ge
        have hmatch : ∑ SA ∈ SAset, (degA SA).choose b = #T_pairs := by
          calc
            ∑ SA ∈ SAset, (degA SA).choose b
              = ∑ SA ∈ SAset, #((Y.filter fun y ↦ SA ⊆ G.neighborFinset y).powersetCard b) :=
                Finset.sum_congr rfl fun SA _ ↦ (Finset.card_powersetCard b _).symm
            _ = #(SAset.sigma fun SA ↦
                  (Y.filter fun y ↦ SA ⊆ G.neighborFinset y).powersetCard b) :=
                (Finset.card_sigma _ _).symm
            _ = #T_pairs := by
                refine Finset.card_bij (fun x _ ↦ (x.1, x.2)) (fun x hx ↦ ?_)
                  (fun x _ y _ h ↦ ?_) (fun P hP ↦ ?_)
                · obtain ⟨hSA, hSB⟩ := Finset.mem_sigma.mp hx
                  obtain ⟨hSBsub, hSBcard⟩ := Finset.mem_powersetCard.mp hSB
                  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hSA,
                    Finset.mem_powersetCard.mpr
                      ⟨fun y hy ↦ (Finset.mem_filter.mp (hSBsub hy)).1, hSBcard⟩⟩,
                    fun u hu v hv ↦ ((G.mem_neighborFinset v u).mp
                      ((Finset.mem_filter.mp (hSBsub hv)).2 hu)).symm⟩
                · cases x; cases y; simp only [Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; rfl
                · obtain ⟨hprod, hAB⟩ := Finset.mem_filter.mp hP
                  obtain ⟨hSA, hSB⟩ := Finset.mem_product.mp hprod
                  obtain ⟨hSBsub, hSBcard⟩ := Finset.mem_powersetCard.mp hSB
                  exact ⟨⟨P.1, P.2⟩, Finset.mem_sigma.mpr ⟨hSA, Finset.mem_powersetCard.mpr
                    ⟨fun v hv ↦ Finset.mem_filter.mpr ⟨hSBsub hv,
                      fun u hu ↦ (G.mem_neighborFinset v u).mpr (hAB u hu v hv).symm⟩,
                      hSBcard⟩⟩, rfl⟩
        exact hs2.trans_eq (by exact_mod_cast hmatch)
    have hcopy_ge : (c2 / ((2 ^ h) ^ 4 : ℝ)) * (n : ℝ) ^ (h - 2) ≤
        (copyCountContainingEdge H G s(p, q) : ℝ) := by
      have h1 : c2 * (n : ℝ) ^ (h - 2) ≤
          (copyCountContainingEdge H G s(p, q) : ℝ) * ((2 ^ h) ^ 4 : ℝ) := by
        have hT_R : (#T : ℝ) ≤ (copyCountContainingEdge H G s(p, q) : ℝ) * ((2 ^ h) ^ 4 : ℝ) := by
          exact_mod_cast hT_bound
        rw [← hT_card] at hT_R
        exact hTpairs_ge.trans hT_R
      have hpos : (0 : ℝ) < ((2 ^ h) ^ 4 : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      exact h1
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hcopy_ge

end CaseTwoUpper

end SimpleGraph
end PaperLib
