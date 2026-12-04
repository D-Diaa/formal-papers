module

public import PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.HHRFlows

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Harrelson–Hildrum–Rao Hierarchical Oblivious Routing Assembly

This module constructs per-cluster DOWN-flows, assembles the LCA-local hub-flow routing on the
HHR cluster tree, and proves the main Harrelson–Hildrum–Rao Räcke-decomposition theorem
`exists_hhr_rackeDecomposition_of_two_le` under standard Lean axioms.

## References

- C. Harrelson, K. Hildrum, and S. Rao, *A polynomial-time tree decomposition to minimize
  congestion*, Proc. 15th Annual ACM Symposium on Parallelism in Algorithms and Architectures
  (SPAA), 2003, pp. 34–43, `doi:10.1145/777412.777419`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function
open scoped BigOperators

section RoutingAssembly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Existence of DOWN-flows `g_B` (for every child `B` of a non-leaf cluster `C`) supported in
`G[C]` routing `bDist G B` to `hubDist T C` with total child-weighted congestion at most
`4 + 10 * Λ₀`. -/
private lemma exists_downFlows {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (T : ClusterTree G Finset.univ) {K : ℕ} (hK : 1 ≤ K)
    (hKpow : 4 * (Fintype.card V : ℝ) ^ 2 < (2 : ℝ) ^ (2 ^ K))
    {C : Finset V} (hC : C ∈ T.clusters) (hc : 2 ≤ C.card) :
    let sw := T.step C hC hc
    let Λ₀ : ℝ := 96 * (K : ℝ) / hhrBeta (Fintype.card V)
    ∃ g : Finset V → V → V → ℝ,
      (∀ B ∈ sw.children, G.IsGraphFlow (g B)) ∧
      (∀ B ∈ sw.children, ∀ x y, g B x y ≠ 0 → x ∈ C ∧ y ∈ C) ∧
      (∀ B ∈ sw.children, ∀ x, flowDiv (g B) x = bDist G B x - hubDist T C x) ∧
      (∀ x y, ∑ B ∈ sw.children, ((G.edgeBoundaryFinset B).card : ℝ) * |g B x y| ≤
        4 + 10 * Λ₀) := by
  let sw := T.step C hC hc
  let s1 := sw.step1
  set Λ₀ : ℝ := 96 * (K : ℝ) / hhrBeta (Fintype.card V)
  have hΛ₀_nn : 0 ≤ Λ₀ := div_nonneg (by positivity) (hhrBeta_pos hn).le
  set N0 : ℝ := ∑ v ∈ C, s1.nu0 v
  have hN0_pos : 0 < N0 := s1.sum_nu0_pos
  have hCne := T.nonempty_of_mem C hC
  -- Step A: Apply exists_perSource_sink_flow_of_cut_le on H_C = G.induce C
  let μH : ↥(C : Set V) → ℝ := fun u ↦ sw.mu u.1
  let cH : ↥(C : Set V) → ℝ := fun u ↦ 2 * bWeight G C u.1 + 2 * s1.nu0 u.1
  have hμ_nn : ∀ u, 0 ≤ μH u := fun u ↦ sw.mu_nonneg u.1
  have hc_nn : ∀ u, 0 ≤ cH u := fun u ↦ by
    dsimp only [cH]; linarith [bWeight_nonneg G C u.1, s1.nu0_nonneg u.1]
  have hcut_sink : ∀ S : Finset (C : Set V),
      ∑ u ∈ S, μH u ≤ (∑ u ∈ S, cH u) +
        4 * (((G.induce (C : Set V)).edgeBoundaryFinset S).card : ℝ) := by
    intro S
    rw [card_edgeBoundaryFinset_induce_eq]
    have h1 : ∑ u ∈ S, μH u = ∑ u ∈ subImg C S, sw.mu u := sum_subImg C S sw.mu
    have h2 : ∑ u ∈ S, cH u = 2 * (∑ u ∈ subImg C S, bWeight G C u) +
        2 * (∑ u ∈ subImg C S, s1.nu0 u) := by
      dsimp only [cH]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_subImg C S (bWeight G C), sum_subImg C S s1.nu0]
    rw [h1, h2]
    exact sw.mu_cut_le (subImg C S) (subImg_subset C S)
  obtain ⟨f₁, s, hf₁_flow, hf₁_div, hs_nn, hs_sum_v, hf₁_cong⟩ :=
    exists_perSource_sink_flow_of_cut_le (T.connected C hC) μH cH hμ_nn hc_nn (M := 4)
      (by norm_num) hcut_sink
  have hs_sum_u : ∀ u, ∑ v, s u v = μH u := fun u ↦ by
    have h0 := sum_flowDiv_eq_zero (hf₁_flow u).1
    simp only [hf₁_div u, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h0
    linarith
  -- Step B: Split sink shares s u v = s_w u v + s_nu u v
  let s_w : ↥(C : Set V) → ↥(C : Set V) → ℝ := fun u v ↦
    if cH v = 0 then 0 else s u v * (2 * bWeight G C v.1 / cH v)
  let s_nu : ↥(C : Set V) → ↥(C : Set V) → ℝ := fun u v ↦
    if cH v = 0 then 0 else s u v * (2 * s1.nu0 v.1 / cH v)
  have hsw_nn : ∀ u v, 0 ≤ s_w u v := fun u v ↦ by
    dsimp only [s_w]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hs_nn u v) (div_nonneg (by linarith [bWeight_nonneg G C v.1]) (hc_nn v))
  have hsnu_nn : ∀ u v, 0 ≤ s_nu u v := fun u v ↦ by
    dsimp only [s_nu]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hs_nn u v) (div_nonneg (by linarith [s1.nu0_nonneg v.1]) (hc_nn v))
  have hs_split : ∀ u v, s_w u v + s_nu u v = s u v := fun u v ↦ by
    dsimp only [s_w, s_nu]
    split_ifs with h0
    · have hs0 : s u v = 0 := by
        have hle : s u v ≤ cH v := (Finset.single_le_sum (fun u' _ ↦ hs_nn u' v)
          (Finset.mem_univ u)).trans (hs_sum_v v)
        linarith [hs_nn u v]
      linarith
    · have hc_eq : 2 * bWeight G C v.1 + 2 * s1.nu0 v.1 = cH v := rfl
      field_simp [h0]; nlinarith
  have hsw_cap : ∀ v, ∑ u, s_w u v ≤ 2 * bWeight G C v.1 := fun v ↦ by
    dsimp only [s_w]
    split_ifs with h0
    · simp; linarith [bWeight_nonneg G C v.1]
    · rw [← Finset.sum_mul]
      have hpos : 0 < cH v := lt_of_le_of_ne (hc_nn v) (Ne.symm h0)
      calc (∑ u, s u v) * (2 * bWeight G C v.1 / cH v)
          ≤ cH v * (2 * bWeight G C v.1 / cH v) :=
            mul_le_mul_of_nonneg_right (hs_sum_v v)
              (div_nonneg (by linarith [bWeight_nonneg G C v.1]) hpos.le)
        _ = 2 * bWeight G C v.1 := mul_div_cancel₀ _ h0
  have hsnu_cap : ∀ v, ∑ u, s_nu u v ≤ 2 * s1.nu0 v.1 := fun v ↦ by
    dsimp only [s_nu]
    split_ifs with h0
    · simp; linarith [s1.nu0_nonneg v.1]
    · rw [← Finset.sum_mul]
      have hpos : 0 < cH v := lt_of_le_of_ne (hc_nn v) (Ne.symm h0)
      calc (∑ u, s u v) * (2 * s1.nu0 v.1 / cH v)
          ≤ cH v * (2 * s1.nu0 v.1 / cH v) :=
            mul_le_mul_of_nonneg_right (hs_sum_v v)
              (div_nonneg (by linarith [s1.nu0_nonneg v.1]) hpos.le)
        _ = 2 * s1.nu0 v.1 := mul_div_cancel₀ _ h0
  -- Step C: Build per-source routing flows f_src : C → C → C → ℝ sending μH u from u to hubDist T C
  have hex_fsrc : ∃ f_src : ↥(C : Set V) → ↥(C : Set V) → ↥(C : Set V) → ℝ,
      (∀ u, (G.induce (C : Set V)).IsGraphFlow (f_src u)) ∧
      (∀ u x, flowDiv (f_src u) x = (if x = u then μH u else 0) - μH u * hubDist T C x.1) ∧
      (∀ x y, ∑ u, |f_src u x y| ≤ 4 + 10 * Λ₀) := by
    -- Helper: nu0 flow on H_C (always available!)
    have hnu_sum : ∑ u : (C : Set V), s1.nu0 u.1 = N0 := by
      rw [sum_subtype_eq_sum_dite, ← Finset.sum_subset (Finset.subset_univ C)
        (fun u _ hu ↦ by simp [hu])]
      exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
    have hnu_min_K : ∀ u : (C : Set V), 0 < s1.nu0 u.1 →
        (∑ v : (C : Set V), s1.nu0 v.1) / (2 : ℝ) ^ (2 ^ K) < s1.nu0 u.1 := by
      intro u hpos
      rw [hnu_sum]
      obtain ⟨k, hk⟩ := s1.nu0_is_nat u.1
      have hge1 : (1 : ℝ) ≤ s1.nu0 u.1 := by
        rw [hk] at hpos ⊢; exact_mod_cast (Nat.cast_pos.mp hpos : 0 < k)
      have hN0_le : N0 ≤ (Fintype.card V : ℝ) ^ 2 := by
        have h1 : N0 = (twoCut G C s1.parts : ℝ) := s1.sum_nu0_eq_twoCut
        rw [h1, twoCut_eq_double_sum G s1.isPart]
        have hnat : (∑ a ∈ C, ∑ b ∈ C,
            if G.Adj a b ∧ (∃ A ∈ s1.parts, a ∈ A ∧ b ∉ A) then 1 else 0) ≤
            Fintype.card V * Fintype.card V := by
          calc _ ≤ ∑ _a ∈ C, ∑ _b ∈ C, 1 := Finset.sum_le_sum fun _ _ ↦
                Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
            _ = C.card * C.card := by simp
            _ ≤ Fintype.card V * Fintype.card V :=
                Nat.mul_le_mul (Finset.card_le_univ C) (Finset.card_le_univ C)
        have hcast : ((∑ a ∈ C, ∑ b ∈ C,
            if G.Adj a b ∧ (∃ A ∈ s1.parts, a ∈ A ∧ b ∉ A) then 1 else 0 : ℕ) : ℝ) ≤
            (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hnat
        nlinarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hKpow, hN0_le, hge1]
    obtain ⟨F_nu, hFnu_unit, hFnu_cong⟩ := exists_flow_of_log_cut_bound (T.connected C hC)
      (fun u : (C : Set V) ↦ s1.nu0 u.1) (fun u ↦ s1.nu0_nonneg u.1)
      (hnu_sum.symm ▸ hN0_pos) hK hnu_min_K (hhrBeta_pos hn) (nu0_log_cut_bound hn s1)
    by_cases hCuniv : C = Finset.univ
    · -- Root cluster C = univ: bWeight G univ = 0, so s_w = 0, route s_nu via F_nu!
      have hbw0 : ∀ v : (C : Set V), bWeight G C v.1 = 0 := fun v ↦ by
        have hv : G.neighborFinset v.1 \ C = ∅ :=
          Finset.sdiff_eq_empty_iff_subset.mpr fun x _ ↦ hCuniv ▸ Finset.mem_univ x
        rw [bWeight_eq, hv]; simp
      have hsw0 : ∀ u v, s_w u v = 0 := fun u v ↦ by
        dsimp only [s_w]; split_ifs <;> simp [hbw0 v]
      have hsnu_eq : ∀ u v, s_nu u v = s u v := fun u v ↦ by
        have := hs_split u v; rw [hsw0 u v, zero_add] at this; exact this
      let f_src : ↥(C : Set V) → ↥(C : Set V) → ↥(C : Set V) → ℝ := fun u x y ↦
        f₁ u x y + ∑ v : (C : Set V), ∑ w : (C : Set V),
          s_nu u v * (s1.nu0 w.1 / N0) * F_nu v w x y
      refine ⟨f_src, ?_, ?_, ?_⟩
      · intro u
        exact (hf₁_flow u).add (isGraphFlow_sum Finset.univ _ fun v _ ↦
          isGraphFlow_sum Finset.univ _ fun w _ ↦ (hFnu_unit v w).1.smul _)
      · intro u x
        change flowDiv (f₁ u + fun a b ↦ ∑ v, ∑ w,
          s_nu u v * (s1.nu0 w.1 / N0) * F_nu v w a b) x = _
        rw [flowDiv_add, hf₁_div u x, flowDiv_sum]
        have hinner : ∀ v : (C : Set V), flowDiv (fun a b ↦ ∑ w,
            s_nu u v * (s1.nu0 w.1 / N0) * F_nu v w a b) x =
            ∑ w, s_nu u v * (s1.nu0 w.1 / N0) *
              ((if x = v then (1 : ℝ) else 0) - (if x = w then 1 else 0)) := fun v ↦ by
          rw [flowDiv_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          change flowDiv ((s_nu u v * (s1.nu0 w.1 / N0)) • F_nu v w) x = _
          rw [flowDiv_smul, (hFnu_unit v w).2 x]
        simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
        have hnu1 : ∑ w : (C : Set V), s1.nu0 w.1 / N0 = 1 := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hnu_sum]; exact mul_inv_cancel₀ hN0_pos.ne'
        have h1 : ∑ v : (C : Set V), ∑ w : (C : Set V),
            s_nu u v * (s1.nu0 w.1 / N0) * (if x = v then 1 else 0) = s u x := by
          rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte, mul_one, ← Finset.mul_sum, hnu1, mul_one, hsnu_eq]
          · intro v _ hv; simp [hv.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : ∑ v : (C : Set V), ∑ w : (C : Set V),
            s_nu u v * (s1.nu0 w.1 / N0) * (if x = w then 1 else 0) =
            μH u * (s1.nu0 x.1 / N0) := by
          have hin : ∀ v, ∑ w : (C : Set V),
              s_nu u v * (s1.nu0 w.1 / N0) * (if x = w then 1 else 0) =
              s_nu u v * (s1.nu0 x.1 / N0) := fun v ↦ by
            rw [Finset.sum_eq_single x]; · simp
            · intro w _ hw; simp [hw.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [hin, ← Finset.sum_mul, hsnu_eq, hs_sum_u u]
        rw [h1, h2]
        have hhub : hubDist T C x.1 = s1.nu0 x.1 / N0 := by
          rw [hubDist_eq]; simp only [hC, hc, ↓reduceDIte]; split_ifs; rfl
        rw [hhub]; ring
      · intro x y
        have htri : ∑ u : (C : Set V), |f_src u x y| ≤
            (∑ u, |f₁ u x y|) +
            ∑ v : (C : Set V), ∑ w : (C : Set V),
              (∑ u, s_nu u v) * (s1.nu0 w.1 / N0) * |F_nu v w x y| := by
          have hpt : ∀ u, |f_src u x y| ≤ |f₁ u x y| +
              ∑ v, ∑ w, s_nu u v * (s1.nu0 w.1 / N0) * |F_nu v w x y| := fun u ↦ by
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_))
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hsnu_nn u v)
              (div_nonneg (s1.nu0_nonneg w.1) hN0_pos.le))]
          calc ∑ u, |f_src u x y|
              ≤ ∑ u, (|f₁ u x y| + ∑ v, ∑ w, s_nu u v * (s1.nu0 w.1 / N0) * |F_nu v w x y|) :=
                Finset.sum_le_sum fun u _ ↦ hpt u
            _ = (∑ u, |f₁ u x y|) + ∑ u, ∑ v, ∑ w,
                  s_nu u v * (s1.nu0 w.1 / N0) * |F_nu v w x y| := Finset.sum_add_distrib
            _ = (∑ u, |f₁ u x y|) + ∑ v, ∑ w,
                  (∑ u, s_nu u v) * (s1.nu0 w.1 / N0) * |F_nu v w x y| := by
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ ↦ by
                  simp_rw [Finset.sum_mul]
        have hnu_cong_bound : ∑ v : (C : Set V), ∑ w : (C : Set V),
            (∑ u, s_nu u v) * (s1.nu0 w.1 / N0) * |F_nu v w x y| ≤ 2 * Λ₀ := by
          calc ∑ v, ∑ w, (∑ u, s_nu u v) * (s1.nu0 w.1 / N0) * |F_nu v w x y|
              ≤ ∑ v, ∑ w, (2 * s1.nu0 v.1) * (s1.nu0 w.1 / N0) * |F_nu v w x y| :=
                Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hsnu_cap v)
                      (div_nonneg (s1.nu0_nonneg w.1) hN0_pos.le)) (abs_nonneg _)
            _ = 2 * ∑ v, ∑ w, (s1.nu0 v.1 * s1.nu0 w.1 / ∑ z : (C : Set V), s1.nu0 z.1) *
                  |F_nu v w x y| := by
                rw [hnu_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
            _ ≤ 2 * Λ₀ := mul_le_mul_of_nonneg_left (hFnu_cong x y) (by norm_num)
        linarith [hf₁_cong x y]
    · -- Proper non-leaf cluster C ≠ univ: build mixed flow F_mix and w_C flow F_w
      set WC : ℝ := ((G.edgeBoundaryFinset C).card : ℝ)
      have hWC_pos : 0 < WC := by
        dsimp only [WC]
        exact_mod_cast one_le_card_edgeBoundaryFinset_of_ssubset hconn hCne hCuniv
      have hmix := mixed_log_cut_bound hconn hn hCne hCuniv (T.prop1 C hC hCuniv)
        (T.prop2 C hC hCuniv) s1
      rcases hmix with ⟨hq_nn, hsum_q, hM_pos, hq_min, hcut_mix⟩
      set M : ℝ := min WC N0
      let q : ↥(C : Set V) → ℝ := fun u ↦ (M / 2) * (bWeight G C u.1 / WC + s1.nu0 u.1 / N0)
      have hq_min_K : ∀ u, 0 < q u → (∑ v, q v) / (2 : ℝ) ^ (2 ^ K) < q u := fun u hpos ↦ by
        rw [hsum_q]
        exact lt_of_lt_of_le (div_lt_div_of_pos_left hM_pos (by positivity) hKpow) (hq_min u hpos)
      obtain ⟨F_mix, hFmix_unit, hFmix_cong⟩ := exists_flow_of_log_cut_bound (T.connected C hC)
        q hq_nn (hsum_q.symm ▸ hM_pos) hK hq_min_K (hhrBeta_pos hn)
        (fun S h1 h2 ↦ by rw [hsum_q] at h2 ⊢; exact hcut_mix S h1 h2)
      by_cases hcase : WC < N0
      · -- Case I: WC < N0, hubDist T C = nu0 / N0, M = WC
        have hM_eq : M = WC := min_eq_left hcase.le
        let f_src : ↥(C : Set V) → ↥(C : Set V) → ↥(C : Set V) → ℝ := fun u x y ↦
          f₁ u x y +
          (∑ v : (C : Set V), ∑ w : (C : Set V), s_nu u v * (s1.nu0 w.1 / N0) * F_nu v w x y) +
          (∑ v : (C : Set V), ∑ w : (C : Set V), s_w u v * (s1.nu0 w.1 / N0) * F_mix v w x y)
        refine ⟨f_src, ?_, ?_, ?_⟩
        · intro u
          exact ((hf₁_flow u).add (isGraphFlow_sum Finset.univ _ fun v _ ↦
            isGraphFlow_sum Finset.univ _ fun w _ ↦ (hFnu_unit v w).1.smul _)).add
            (isGraphFlow_sum Finset.univ _ fun v _ ↦
              isGraphFlow_sum Finset.univ _ fun w _ ↦ (hFmix_unit v w).1.smul _)
        · intro u x
          have hdiv_gen : ∀ (a : ↥(C : Set V) → ℝ)
              (F : ↥(C : Set V) → ↥(C : Set V) → ↥(C : Set V) → ↥(C : Set V) → ℝ),
              (∀ v w, (G.induce (C : Set V)).IsUnitFlow v w (F v w)) →
              flowDiv (fun p q' ↦ ∑ v, ∑ w, a v * (s1.nu0 w.1 / N0) * F v w p q') x =
              a x - (∑ v, a v) * (s1.nu0 x.1 / N0) := by
            intro a F hF
            rw [flowDiv_sum]
            have hnu1 : ∑ w : (C : Set V), s1.nu0 w.1 / N0 = 1 := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hnu_sum]; exact mul_inv_cancel₀ hN0_pos.ne'
            have hin : ∀ v, flowDiv (fun p q' ↦ ∑ w, a v * (s1.nu0 w.1 / N0) * F v w p q') x =
                ∑ w, a v * (s1.nu0 w.1 / N0) *
                  ((if x = v then (1 : ℝ) else 0) - (if x = w then 1 else 0)) := fun v ↦ by
              rw [flowDiv_sum]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              change flowDiv ((a v * (s1.nu0 w.1 / N0)) • F v w) x = _
              rw [flowDiv_smul, (hF v w).2 x]
            simp_rw [hin, mul_sub, Finset.sum_sub_distrib]
            have h1 : ∑ v : (C : Set V), ∑ w : (C : Set V),
                a v * (s1.nu0 w.1 / N0) * (if x = v then 1 else 0) = a x := by
              rw [Finset.sum_eq_single x]
              · simp only [↓reduceIte, mul_one, ← Finset.mul_sum, hnu1, mul_one]
              · intro v _ hv; simp [hv.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have h2 : ∑ v : (C : Set V), ∑ w : (C : Set V),
                a v * (s1.nu0 w.1 / N0) * (if x = w then 1 else 0) =
                (∑ v, a v) * (s1.nu0 x.1 / N0) := by
              have h2' : ∀ v, ∑ w : (C : Set V),
                  a v * (s1.nu0 w.1 / N0) * (if x = w then 1 else 0) =
                  a v * (s1.nu0 x.1 / N0) := fun v ↦ by
                rw [Finset.sum_eq_single x]; · simp
                · intro w _ hw; simp [hw.symm]
                · intro h; exact (h (Finset.mem_univ _)).elim
              simp_rw [h2', ← Finset.sum_mul]
            rw [h1, h2]
          change flowDiv
            ((f₁ u + fun p q' ↦ ∑ v, ∑ w, s_nu u v * (s1.nu0 w.1 / N0) * F_nu v w p q') +
              fun p q' ↦ ∑ v, ∑ w, s_w u v * (s1.nu0 w.1 / N0) * F_mix v w p q') x = _
          rw [flowDiv_add, flowDiv_add, hf₁_div u x, hdiv_gen (s_nu u) F_nu hFnu_unit,
            hdiv_gen (s_w u) F_mix hFmix_unit]
          have hsum_ab : (∑ v, s_nu u v) + (∑ v, s_w u v) = μH u := by
            rw [← Finset.sum_add_distrib]
            have : ∀ v, s_nu u v + s_w u v = s u v := fun v ↦ by linarith [hs_split u v]
            simp_rw [this, hs_sum_u u]
          have hhub : hubDist T C x.1 = s1.nu0 x.1 / N0 := by
            rw [hubDist_eq]; simp only [hC, hc, ↓reduceDIte]; split_ifs; rfl
          rw [hhub, ← hsum_ab, ← hs_split u x]; ring
        · intro x y
          have hpt : ∀ u, |f_src u x y| ≤ |f₁ u x y| +
              (∑ v, ∑ w, s_nu u v * (s1.nu0 w.1 / N0) * |F_nu v w x y|) +
              (∑ v, ∑ w, s_w u v * (s1.nu0 w.1 / N0) * |F_mix v w x y|) := fun u ↦ by
            refine (abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_))
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hsnu_nn u v)
                (div_nonneg (s1.nu0_nonneg w.1) hN0_pos.le))]
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_))
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hsw_nn u v)
                (div_nonneg (s1.nu0_nonneg w.1) hN0_pos.le))]
          have hsum_tri : ∑ u, |f_src u x y| ≤ (∑ u, |f₁ u x y|) +
              (∑ v, ∑ w, (∑ u, s_nu u v) * (s1.nu0 w.1 / N0) * |F_nu v w x y|) +
              (∑ v, ∑ w, (∑ u, s_w u v) * (s1.nu0 w.1 / N0) * |F_mix v w x y|) := by
            calc ∑ u, |f_src u x y|
                ≤ ∑ u, (|f₁ u x y| +
                    (∑ v, ∑ w, s_nu u v * (s1.nu0 w.1 / N0) * |F_nu v w x y|) +
                    (∑ v, ∑ w, s_w u v * (s1.nu0 w.1 / N0) * |F_mix v w x y|)) :=
                  Finset.sum_le_sum fun u _ ↦ hpt u
              _ = _ := by
                  simp_rw [Finset.sum_add_distrib]
                  congr 1
                  · congr 1
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun w _ ↦ by simp_rw [Finset.sum_mul]
                  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun w _ ↦ by simp_rw [Finset.sum_mul]
          have hb_nu : ∑ v, ∑ w, (∑ u, s_nu u v) * (s1.nu0 w.1 / N0) * |F_nu v w x y| ≤ 2 * Λ₀ := by
            calc _ ≤ ∑ v, ∑ w, (2 * s1.nu0 v.1) * (s1.nu0 w.1 / N0) * |F_nu v w x y| :=
                  Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsnu_cap v)
                      (div_nonneg (s1.nu0_nonneg w.1) hN0_pos.le)) (abs_nonneg _)
              _ = 2 * ∑ v, ∑ w, (s1.nu0 v.1 * s1.nu0 w.1 / ∑ z : (C : Set V), s1.nu0 z.1) *
                    |F_nu v w x y| := by
                  rw [hnu_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
              _ ≤ 2 * Λ₀ := mul_le_mul_of_nonneg_left (hFnu_cong x y) (by norm_num)
          have hb_mix : ∑ v, ∑ w,
              (∑ u, s_w u v) * (s1.nu0 w.1 / N0) * |F_mix v w x y| ≤ 8 * Λ₀ := by
            have hterm : ∀ v w : (C : Set V),
                (2 * bWeight G C v.1) * (s1.nu0 w.1 / N0) ≤
                  8 * (q v * q w / ∑ z, q z) := fun v w ↦ by
              rw [hsum_q, hM_eq]
              have hqv : (WC / 2) * (bWeight G C v.1 / WC) ≤ q v := by
                have h0 : 0 ≤ (WC / 2) * (s1.nu0 v.1 / N0) :=
                  mul_nonneg (by linarith) (div_nonneg (s1.nu0_nonneg v.1) hN0_pos.le)
                dsimp only [q]; rw [hM_eq]; linarith
              have hqw : (WC / 2) * (s1.nu0 w.1 / N0) ≤ q w := by
                have h0 : 0 ≤ (WC / 2) * (bWeight G C w.1 / WC) :=
                  mul_nonneg (by linarith) (div_nonneg (bWeight_nonneg G C w.1) hWC_pos.le)
                dsimp only [q]; rw [hM_eq]; linarith
              have hqw_nn : 0 ≤ (WC / 2) * (s1.nu0 w.1 / N0) :=
                mul_nonneg (by linarith) (div_nonneg (s1.nu0_nonneg w.1) hN0_pos.le)
              have hprod := mul_le_mul hqv hqw hqw_nn (hq_nn v)
              have hdiv := div_le_div_of_nonneg_right hprod hWC_pos.le
              have halg : 8 * ((((WC / 2) * (bWeight G C v.1 / WC)) *
                  ((WC / 2) * (s1.nu0 w.1 / N0))) / WC) =
                  (2 * bWeight G C v.1) * (s1.nu0 w.1 / N0) := by
                field_simp [hWC_pos.ne']; ring
              linarith
            calc _ ≤ ∑ v, ∑ w, (2 * bWeight G C v.1) * (s1.nu0 w.1 / N0) * |F_mix v w x y| :=
                  Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsw_cap v)
                      (div_nonneg (s1.nu0_nonneg w.1) hN0_pos.le)) (abs_nonneg _)
              _ ≤ ∑ v, ∑ w, (8 * (q v * q w / ∑ z, q z)) * |F_mix v w x y| :=
                  Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦
                    mul_le_mul_of_nonneg_right (hterm v w) (abs_nonneg _)
              _ = 8 * ∑ v, ∑ w, (q v * q w / ∑ z, q z) * |F_mix v w x y| := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
              _ ≤ 8 * Λ₀ := mul_le_mul_of_nonneg_left (hFmix_cong x y) (by norm_num)
          linarith [hf₁_cong x y]
      · -- Case II: N0 ≤ WC, hubDist T C = bDist G C = w_C / WC, M = N0
        have hM_eq : M = N0 := min_eq_right (not_lt.mp hcase)
        -- Build w_C flow F_w on H_C using Property 1
        have hw_sum : ∑ u : (C : Set V), bWeight G C u.1 = WC := by
          rw [sum_subtype_eq_sum_dite]
          trans ∑ u ∈ C, bWeight G C u
          · rw [← Finset.sum_subset (Finset.subset_univ C)]
            · refine Finset.sum_congr rfl fun u hu ↦ by simp [hu]
            · intro u _ hu; simp [hu]
          · exact sum_bWeight_eq_card_edgeBoundaryFinset G C
        have hw_min_K : ∀ u : (C : Set V), 0 < bWeight G C u.1 →
            (∑ v : (C : Set V), bWeight G C v.1) / (2 : ℝ) ^ (2 ^ K) < bWeight G C u.1 := by
          intro u hpos
          rw [hw_sum]
          have hge1 : (1 : ℝ) ≤ bWeight G C u.1 := by
            rw [bWeight_eq] at hpos ⊢
            exact_mod_cast (Nat.cast_pos.mp hpos : 0 < (G.neighborFinset u.1 \ C).card)
          have hWC_le : WC ≤ (Fintype.card V : ℝ) ^ 2 := by
            have h1 : WC ≤ (C.card : ℝ) * (Fintype.card V : ℝ) := by
              dsimp only [WC]
              exact_mod_cast card_edgeBoundaryFinset_le_card_mul G C
            have h2 : (C.card : ℝ) ≤ (Fintype.card V : ℝ) := by
              exact_mod_cast Finset.card_le_univ C
            nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [hKpow, hWC_le, hge1]
        have hw_cut : ∀ S : Finset (C : Set V), 0 < ∑ u ∈ S, bWeight G C u.1 →
            ∑ u ∈ S, bWeight G C u.1 ≤ (∑ v : (C : Set V), bWeight G C v.1) / 2 →
            hhrBeta (Fintype.card V) * (∑ u ∈ S, bWeight G C u.1) *
              Real.log (2 * (∑ v : (C : Set V), bWeight G C v.1) / ∑ u ∈ S, bWeight G C u.1) ≤
              (((G.induce (C : Set V)).edgeBoundaryFinset S).card : ℝ) := by
          intro S hpos hle
          rw [hw_sum, sum_subImg C S (bWeight G C), card_edgeBoundaryFinset_induce_eq]
          rw [sum_subImg C S (bWeight G C)] at hpos
          rw [hw_sum, sum_subImg C S (bWeight G C)] at hle
          have hp1 := T.prop1 C hC hCuniv (subImg C S) (subImg_subset C S) hpos hle
          have hβ_le : hhrBeta (Fintype.card V) ≤ hhrAlpha (Fintype.card V) := by
            rw [hhrBeta_eq]; linarith [hhrAlpha_pos hn]
          have hlog_nn : 0 ≤ Real.log (2 * WC / ∑ u ∈ subImg C S, bWeight G C u) :=
            Real.log_nonneg (by rw [one_le_div hpos]; linarith)
          exact le_trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hβ_le hpos.le) hlog_nn) hp1
        obtain ⟨F_w, hFw_unit, hFw_cong⟩ := exists_flow_of_log_cut_bound (T.connected C hC)
          (fun u : (C : Set V) ↦ bWeight G C u.1) (fun u ↦ bWeight_nonneg G C u.1)
          (hw_sum.symm ▸ hWC_pos) hK hw_min_K (hhrBeta_pos hn) hw_cut
        let f_src : ↥(C : Set V) → ↥(C : Set V) → ↥(C : Set V) → ℝ := fun u x y ↦
          f₁ u x y +
          (∑ v : (C : Set V), ∑ w : (C : Set V), s_w u v * (bWeight G C w.1 / WC) * F_w v w x y) +
          (∑ v : (C : Set V), ∑ w : (C : Set V), s_nu u v * (bWeight G C w.1 / WC) * F_mix v w x y)
        refine ⟨f_src, ?_, ?_, ?_⟩
        · intro u
          exact ((hf₁_flow u).add (isGraphFlow_sum Finset.univ _ fun v _ ↦
            isGraphFlow_sum Finset.univ _ fun w _ ↦ (hFw_unit v w).1.smul _)).add
            (isGraphFlow_sum Finset.univ _ fun v _ ↦
              isGraphFlow_sum Finset.univ _ fun w _ ↦ (hFmix_unit v w).1.smul _)
        · intro u x
          have hdiv_gen : ∀ (a : ↥(C : Set V) → ℝ)
              (F : ↥(C : Set V) → ↥(C : Set V) → ↥(C : Set V) → ↥(C : Set V) → ℝ),
              (∀ v w, (G.induce (C : Set V)).IsUnitFlow v w (F v w)) →
              flowDiv (fun p q' ↦ ∑ v, ∑ w, a v * (bWeight G C w.1 / WC) * F v w p q') x =
              a x - (∑ v, a v) * (bWeight G C x.1 / WC) := by
            intro a F hF
            rw [flowDiv_sum]
            have hw1 : ∑ w : (C : Set V), bWeight G C w.1 / WC = 1 := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hw_sum]; exact mul_inv_cancel₀ hWC_pos.ne'
            have hin : ∀ v, flowDiv (fun p q' ↦ ∑ w, a v * (bWeight G C w.1 / WC) * F v w p q') x =
                ∑ w, a v * (bWeight G C w.1 / WC) *
                  ((if x = v then (1 : ℝ) else 0) - (if x = w then 1 else 0)) := fun v ↦ by
              rw [flowDiv_sum]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              change flowDiv ((a v * (bWeight G C w.1 / WC)) • F v w) x = _
              rw [flowDiv_smul, (hF v w).2 x]
            simp_rw [hin, mul_sub, Finset.sum_sub_distrib]
            have h1 : ∑ v : (C : Set V), ∑ w : (C : Set V),
                a v * (bWeight G C w.1 / WC) * (if x = v then 1 else 0) = a x := by
              rw [Finset.sum_eq_single x]
              · simp only [↓reduceIte, mul_one, ← Finset.mul_sum, hw1, mul_one]
              · intro v _ hv; simp [hv.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have h2 : ∑ v : (C : Set V), ∑ w : (C : Set V),
                a v * (bWeight G C w.1 / WC) * (if x = w then 1 else 0) =
                (∑ v, a v) * (bWeight G C x.1 / WC) := by
              have h2' : ∀ v, ∑ w : (C : Set V),
                  a v * (bWeight G C w.1 / WC) * (if x = w then 1 else 0) =
                  a v * (bWeight G C x.1 / WC) := fun v ↦ by
                rw [Finset.sum_eq_single x]; · simp
                · intro w _ hw; simp [hw.symm]
                · intro h; exact (h (Finset.mem_univ _)).elim
              simp_rw [h2', ← Finset.sum_mul]
            rw [h1, h2]
          change flowDiv
            ((f₁ u + fun p q' ↦ ∑ v, ∑ w, s_w u v * (bWeight G C w.1 / WC) * F_w v w p q') +
              fun p q' ↦ ∑ v, ∑ w, s_nu u v * (bWeight G C w.1 / WC) * F_mix v w p q') x = _
          rw [flowDiv_add, flowDiv_add, hf₁_div u x, hdiv_gen (s_w u) F_w hFw_unit,
            hdiv_gen (s_nu u) F_mix hFmix_unit]
          have hsum_ab : (∑ v, s_w u v) + (∑ v, s_nu u v) = μH u := by
            rw [← Finset.sum_add_distrib]
            simp_rw [hs_split, hs_sum_u u]
          have hhub : hubDist T C x.1 = bWeight G C x.1 / WC := by
            rw [hubDist_eq]; simp only [hC, hc, ↓reduceDIte, bDist_eq]
            split_ifs with h1
            · rfl
            · exact (h1 x.2).elim
          rw [hhub, ← hsum_ab, ← hs_split u x]; ring
        · intro x y
          have hpt : ∀ u, |f_src u x y| ≤ |f₁ u x y| +
              (∑ v, ∑ w, s_w u v * (bWeight G C w.1 / WC) * |F_w v w x y|) +
              (∑ v, ∑ w, s_nu u v * (bWeight G C w.1 / WC) * |F_mix v w x y|) := fun u ↦ by
            refine (abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_))
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hsw_nn u v)
                (div_nonneg (bWeight_nonneg G C w.1) hWC_pos.le))]
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_))
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hsnu_nn u v)
                (div_nonneg (bWeight_nonneg G C w.1) hWC_pos.le))]
          have hsum_tri : ∑ u, |f_src u x y| ≤ (∑ u, |f₁ u x y|) +
              (∑ v, ∑ w, (∑ u, s_w u v) * (bWeight G C w.1 / WC) * |F_w v w x y|) +
              (∑ v, ∑ w, (∑ u, s_nu u v) * (bWeight G C w.1 / WC) * |F_mix v w x y|) := by
            calc ∑ u, |f_src u x y|
                ≤ ∑ u, (|f₁ u x y| +
                    (∑ v, ∑ w, s_w u v * (bWeight G C w.1 / WC) * |F_w v w x y|) +
                    (∑ v, ∑ w, s_nu u v * (bWeight G C w.1 / WC) * |F_mix v w x y|)) :=
                  Finset.sum_le_sum fun u _ ↦ hpt u
              _ = _ := by
                  simp_rw [Finset.sum_add_distrib]
                  congr 1
                  · congr 1
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun w _ ↦ by simp_rw [Finset.sum_mul]
                  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun w _ ↦ by simp_rw [Finset.sum_mul]
          have hb_w : ∑ v, ∑ w,
              (∑ u, s_w u v) * (bWeight G C w.1 / WC) * |F_w v w x y| ≤ 2 * Λ₀ := by
            calc _ ≤ ∑ v, ∑ w, (2 * bWeight G C v.1) * (bWeight G C w.1 / WC) * |F_w v w x y| :=
                  Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsw_cap v)
                      (div_nonneg (bWeight_nonneg G C w.1) hWC_pos.le)) (abs_nonneg _)
              _ = 2 * ∑ v, ∑ w,
                    (bWeight G C v.1 * bWeight G C w.1 / ∑ z : (C : Set V), bWeight G C z.1) *
                    |F_w v w x y| := by
                  rw [hw_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
              _ ≤ 2 * Λ₀ := mul_le_mul_of_nonneg_left (hFw_cong x y) (by norm_num)
          have hb_mix : ∑ v, ∑ w,
              (∑ u, s_nu u v) * (bWeight G C w.1 / WC) * |F_mix v w x y| ≤ 8 * Λ₀ := by
            have hterm : ∀ v w : (C : Set V),
                (2 * s1.nu0 v.1) * (bWeight G C w.1 / WC) ≤
                  8 * (q v * q w / ∑ z, q z) := fun v w ↦ by
              rw [hsum_q, hM_eq]
              have hqv : (N0 / 2) * (s1.nu0 v.1 / N0) ≤ q v := by
                have h0 : 0 ≤ (N0 / 2) * (bWeight G C v.1 / WC) :=
                  mul_nonneg (by linarith) (div_nonneg (bWeight_nonneg G C v.1) hWC_pos.le)
                dsimp only [q]; rw [hM_eq]; linarith
              have hqw : (N0 / 2) * (bWeight G C w.1 / WC) ≤ q w := by
                have h0 : 0 ≤ (N0 / 2) * (s1.nu0 w.1 / N0) :=
                  mul_nonneg (by linarith) (div_nonneg (s1.nu0_nonneg w.1) hN0_pos.le)
                dsimp only [q]; rw [hM_eq]; linarith
              have hqw_nn : 0 ≤ (N0 / 2) * (bWeight G C w.1 / WC) :=
                mul_nonneg (by linarith) (div_nonneg (bWeight_nonneg G C w.1) hWC_pos.le)
              have hprod := mul_le_mul hqv hqw hqw_nn (hq_nn v)
              have hdiv := div_le_div_of_nonneg_right hprod hN0_pos.le
              have halg : 8 * ((((N0 / 2) * (s1.nu0 v.1 / N0)) *
                  ((N0 / 2) * (bWeight G C w.1 / WC))) / N0) =
                  (2 * s1.nu0 v.1) * (bWeight G C w.1 / WC) := by
                field_simp [hN0_pos.ne']; ring
              linarith
            calc _ ≤ ∑ v, ∑ w, (2 * s1.nu0 v.1) * (bWeight G C w.1 / WC) * |F_mix v w x y| :=
                  Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsnu_cap v)
                      (div_nonneg (bWeight_nonneg G C w.1) hWC_pos.le)) (abs_nonneg _)
              _ ≤ ∑ v, ∑ w, (8 * (q v * q w / ∑ z, q z)) * |F_mix v w x y| :=
                  Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦
                    mul_le_mul_of_nonneg_right (hterm v w) (abs_nonneg _)
              _ = 8 * ∑ v, ∑ w, (q v * q w / ∑ z, q z) * |F_mix v w x y| := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
              _ ≤ 8 * Λ₀ := mul_le_mul_of_nonneg_left (hFmix_cong x y) (by norm_num)
          linarith [hf₁_cong x y]
  -- Step D: Average f_src over each child B ∈ sw.children
  obtain ⟨f_src, hfsrc_flow, hfsrc_div, hfsrc_cong⟩ := hex_fsrc
  let g : Finset V → V → V → ℝ := fun B x y ↦
    (1 / ((G.edgeBoundaryFinset B).card : ℝ)) *
      ∑ u : (C : Set V), if u.1 ∈ B then liftFlow C (f_src u) x y else 0
  have hWB_pos : ∀ B ∈ sw.children, (0 : ℝ) < ((G.edgeBoundaryFinset B).card : ℝ) := fun B hB ↦ by
    have hBne := sw.isPart.1 B hB
    have hBuniv : B ≠ Finset.univ := fun heq ↦ by
      have hbal := sw.balanced B hB
      have hle : C.card ≤ Fintype.card V := Finset.card_le_univ C
      rw [heq, Finset.card_univ] at hbal; omega
    exact_mod_cast one_le_card_edgeBoundaryFinset_of_ssubset hconn hBne hBuniv
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro B _
    refine (isGraphFlow_sum Finset.univ _ fun u _ ↦ ?_).smul _
    split_ifs
    · exact isGraphFlow_liftFlow (hfsrc_flow u)
    · exact isGraphFlow_zero G
  · intro B _ x y hne
    by_contra hnot
    apply hne
    dsimp only [g]
    rw [Finset.sum_eq_zero fun u _ ↦ by split_ifs <;> simp [liftFlow_eq_zero_of_not_mem C _ hnot],
      mul_zero]
  · intro B hB x
    have hWpos := hWB_pos B hB
    have hBsub : B ⊆ C := sw.isPart.subset hB
    have h1 : flowDiv (g B) x = (1 / ((G.edgeBoundaryFinset B).card : ℝ)) *
        ∑ u : (C : Set V), if u.1 ∈ B then flowDiv (liftFlow C (f_src u)) x else 0 := by
      change flowDiv ((1 / ((G.edgeBoundaryFinset B).card : ℝ)) •
        fun a b ↦ ∑ u : (C : Set V), if u.1 ∈ B then liftFlow C (f_src u) a b else 0) x = _
      rw [flowDiv_smul, flowDiv_sum]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs
      · rfl
      · exact flowDiv_zero x
    rw [h1]
    by_cases hx : x ∈ C
    · have hpt : ∀ u : (C : Set V),
          (if u.1 ∈ B then flowDiv (liftFlow C (f_src u)) x else 0) =
          if u.1 ∈ B then (if ⟨x, hx⟩ = u then bWeight G B u.1 else 0) -
            bWeight G B u.1 * hubDist T C x else 0 := fun u ↦ by
        by_cases huB : u.1 ∈ B
        · simp only [huB, ↓reduceIte, flowDiv_liftFlow, hx, ↓reduceDIte, hfsrc_div u ⟨x, hx⟩, μH,
            sw.mu_eq B hB u.1 huB]
        · simp only [huB, ↓reduceIte]
      simp_rw [hpt]
      have hsplit : (∑ u : (C : Set V), if u.1 ∈ B then
            (if ⟨x, hx⟩ = u then bWeight G B u.1 else 0) -
              bWeight G B u.1 * hubDist T C x else 0) =
          (∑ u : (C : Set V), if u.1 ∈ B then
            (if ⟨x, hx⟩ = u then bWeight G B u.1 else 0) else 0) -
          (∑ u : (C : Set V), if u.1 ∈ B then bWeight G B u.1 else 0) * hubDist T C x := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
      rw [hsplit]
      have hterm1 : (∑ u : (C : Set V), if u.1 ∈ B then
            (if ⟨x, hx⟩ = u then bWeight G B u.1 else 0) else 0) =
          if x ∈ B then bWeight G B x else 0 := by
        rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro u _ hu; split_ifs with h1' h2'
          · exact (hu h2'.symm).elim
          · rfl
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hterm2 : ∑ u : (C : Set V), (if u.1 ∈ B then bWeight G B u.1 else 0) =
          ((G.edgeBoundaryFinset B).card : ℝ) := by
        rw [sum_subtype_eq_sum_dite]
        trans ∑ u ∈ B, bWeight G B u
        · rw [← Finset.sum_subset (Finset.subset_univ B)]
          · refine Finset.sum_congr rfl fun u hu ↦ by simp [hBsub hu, hu]
          · intro u _ hu; split_ifs <;> simp
        · exact sum_bWeight_eq_card_edgeBoundaryFinset G B
      rw [hterm1, hterm2, bDist_eq]
      split_ifs with hxB
      · rw [one_div, mul_sub, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hWpos.ne', one_mul]
      · rw [one_div, zero_sub, mul_neg, ← mul_assoc, inv_mul_cancel₀ hWpos.ne', one_mul, zero_sub]
    · have hnotB : x ∉ B := fun hxB ↦ hx (hBsub hxB)
      have hzero_sum : ∑ u : (C : Set V),
          (if u.1 ∈ B then flowDiv (liftFlow C (f_src u)) x else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by split_ifs <;> simp [flowDiv_liftFlow, hx]
      have hhub0 : hubDist T C x = 0 := by
        have hnu0x : (T.step C hC hc).step1.nu0 x = 0 := s1.nu0_zero_of_not_mem x hx
        rw [hubDist_eq]
        simp only [hC, hc, ↓reduceDIte, bDist_eq]
        split_ifs <;> simp only [hnu0x, zero_div]
      rw [hzero_sum, mul_zero, hhub0, bDist_eq]
      simp [hnotB]
  · intro x y
    by_cases hxy : x ∈ C ∧ y ∈ C
    · rcases hxy with ⟨hx, hy⟩
      have hB_le : ∀ B ∈ sw.children, ((G.edgeBoundaryFinset B).card : ℝ) * |g B x y| ≤
          ∑ u : (C : Set V), if u.1 ∈ B then |f_src u ⟨x, hx⟩ ⟨y, hy⟩| else 0 := fun B hB ↦ by
        have hWpos := hWB_pos B hB
        dsimp only [g]
        rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hWpos.le), ← mul_assoc,
          mul_one_div_cancel hWpos.ne', one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        split_ifs
        · rw [abs_liftFlow_le]; simp [hx, hy]
        · simp
      calc ∑ B ∈ sw.children, ((G.edgeBoundaryFinset B).card : ℝ) * |g B x y|
          ≤ ∑ B ∈ sw.children, ∑ u : (C : Set V),
              if u.1 ∈ B then |f_src u ⟨x, hx⟩ ⟨y, hy⟩| else 0 := Finset.sum_le_sum hB_le
        _ = ∑ u : (C : Set V), ∑ B ∈ sw.children,
              if u.1 ∈ B then |f_src u ⟨x, hx⟩ ⟨y, hy⟩| else 0 := Finset.sum_comm
        _ = ∑ u : (C : Set V), |f_src u ⟨x, hx⟩ ⟨y, hy⟩| := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            obtain ⟨B₀, ⟨hB₀, huB₀⟩, huniq⟩ := sw.isPart.exists_unique_mem u.2
            rw [Finset.sum_eq_single B₀]
            · simp [huB₀]
            · intro B hB hne
              have hnot : u.1 ∉ B := fun huB ↦ hne (huniq B ⟨hB, huB⟩)
              simp [hnot]
            · intro h; exact (h hB₀).elim
        _ ≤ 4 + 10 * Λ₀ := hfsrc_cong ⟨x, hx⟩ ⟨y, hy⟩
    · have h0 : ∀ B ∈ sw.children, g B x y = 0 := fun B _ ↦ by
        dsimp only [g]
        rw [Finset.sum_eq_zero fun u _ ↦ by
          split_ifs <;> simp [liftFlow_eq_zero_of_not_mem C _ hxy], mul_zero]
      rw [Finset.sum_eq_zero fun B hB ↦ by rw [h0 B hB, abs_zero, mul_zero]]
      linarith

/-- Least common ancestor in `T : ClusterTree G Finset.univ`. -/
private noncomputable def treeLca {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) (u v : V) : Finset V :=
  (Finset.exists_min_image (T.clusters.filter fun C ↦ u ∈ C ∧ v ∈ C) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨T.root_mem, Finset.mem_univ u, Finset.mem_univ v⟩⟩).choose

private lemma treeLca_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) (u v : V) :
    (treeLca T u v ∈ T.clusters ∧ u ∈ treeLca T u v ∧ v ∈ treeLca T u v) ∧
      ∀ C ∈ T.clusters, u ∈ C → v ∈ C → treeLca T u v ⊆ C := by
  have h := (Finset.exists_min_image (T.clusters.filter fun C ↦ u ∈ C ∧ v ∈ C) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨T.root_mem, Finset.mem_univ u, Finset.mem_univ v⟩⟩).choose_spec
  have hmem := Finset.mem_filter.mp h.1
  refine ⟨hmem, fun C hC hu hv ↦ ?_⟩
  rcases T.laminar (treeLca T u v) hmem.1 C hC with hdisj | hsub | hsup
  · exact (Finset.disjoint_left.mp hdisj hmem.2.1 hu).elim
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsup
      (h.2 C (Finset.mem_filter.mpr ⟨hC, hu, hv⟩))).symm.subset

private lemma treeLca_symm {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) (u v : V) : treeLca T u v = treeLca T v u :=
  Finset.Subset.antisymm
    ((treeLca_spec T u v).2 _ (treeLca_spec T v u).1.1 (treeLca_spec T v u).1.2.2
      (treeLca_spec T v u).1.2.1)
    ((treeLca_spec T v u).2 _ (treeLca_spec T u v).1.1 (treeLca_spec T u v).1.2.2
      (treeLca_spec T u v).1.2.1)

/-- Unique parent cluster of any proper cluster `B ∈ T.clusters` (`B ≠ Finset.univ`). -/
private noncomputable def treeParent {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) (B : Finset V) : Finset V :=
  if h : (T.clusters.filter fun A ↦ B ⊂ A).Nonempty then
    (Finset.exists_min_image (T.clusters.filter fun A ↦ B ⊂ A) Finset.card h).choose
  else Finset.univ

private lemma treeParent_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) {B : Finset V} (hB : B ∈ T.clusters)
    (hBuniv : B ≠ Finset.univ) :
    let P := treeParent T B
    ∃ (hP : P ∈ T.clusters) (hPc : 2 ≤ P.card),
      B ∈ (T.step P hP hPc).children ∧
      (∀ A ∈ T.clusters, B ⊂ A → P ⊆ A) := by
  have hne : (T.clusters.filter fun A ↦ B ⊂ A).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨T.root_mem, (Finset.subset_univ B).ssubset_of_ne hBuniv⟩⟩
  have hdef : treeParent T B =
      (Finset.exists_min_image (T.clusters.filter fun A ↦ B ⊂ A) Finset.card hne).choose := by
    unfold treeParent; simp [hne]
  have hspec :=
    (Finset.exists_min_image (T.clusters.filter fun A ↦ B ⊂ A) Finset.card hne).choose_spec
  rw [← hdef] at hspec
  obtain ⟨hP, hBP⟩ := Finset.mem_filter.mp hspec.1
  have hPc : 2 ≤ (treeParent T B).card := by
    have hB1 : 1 ≤ B.card := (T.nonempty_of_mem B hB).card_pos
    have hlt : B.card < (treeParent T B).card := Finset.card_lt_card hBP
    omega
  have hmin : ∀ A ∈ T.clusters, B ⊂ A → treeParent T B ⊆ A := by
    intro A hA hBA
    rcases T.laminar (treeParent T B) hP A hA with hdisj | hsub | hsup
    · exfalso; obtain ⟨x, hx⟩ := T.nonempty_of_mem B hB
      exact Finset.disjoint_left.mp hdisj (hBP.subset hx) (hBA.subset hx)
    · exact hsub
    · exact (Finset.eq_of_subset_of_card_le hsup
        (hspec.2 A (Finset.mem_filter.mpr ⟨hA, hBA⟩))).symm.subset
  obtain ⟨B', hB'ch, hBB'⟩ := T.subset_child (treeParent T B) hP hPc B hB hBP
  have hBeq : B = B' := by
    by_contra hne'
    have hssub : B ⊂ B' := hBB'.ssubset_of_ne hne'
    have hPB' := hmin B' (T.children_mem (treeParent T B) hP hPc B' hB'ch) hssub
    have hbal := (T.step (treeParent T B) hP hPc).balanced B' hB'ch
    have hle := Finset.card_le_card hPB'
    omega
  exact ⟨hP, hPc, hBeq ▸ hB'ch, hmin⟩

/-- If `B ∈ (T.step C hC hc).children`, then `treeParent T B = C`. -/
private lemma treeParent_eq_of_mem_children {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) {C : Finset V} (hC : C ∈ T.clusters) (hc : 2 ≤ C.card)
    {B : Finset V} (hBch : B ∈ (T.step C hC hc).children) :
    treeParent T B = C := by
  have hBmem : B ∈ T.clusters := T.children_mem C hC hc B hBch
  have hBC_ssub : B ⊂ C := by
    have hsub := (T.step C hC hc).isPart.subset hBch
    have hbal := (T.step C hC hc).balanced B hBch
    exact hsub.ssubset_of_ne fun heq ↦ by rw [heq] at hbal; omega
  have hBuniv : B ≠ Finset.univ := fun heq ↦ by
    have := Finset.card_lt_card hBC_ssub
    have := Finset.card_le_univ C
    rw [heq, Finset.card_univ] at *; omega
  obtain ⟨hP, _, hBP_ch, hmin⟩ := treeParent_spec T hBmem hBuniv
  have hPC : treeParent T B ⊆ C := hmin C hC hBC_ssub
  by_contra hne
  have hssub : treeParent T B ⊂ C := hPC.ssubset_of_ne hne
  obtain ⟨B', hB'ch, hPB'⟩ := T.subset_child C hC hc (treeParent T B) hP hssub
  have hP_sup_B : B ⊂ treeParent T B := by
    have hsub := (T.step (treeParent T B) hP _).isPart.subset hBP_ch
    have hbal := (T.step (treeParent T B) hP _).balanced B hBP_ch
    have hPne := T.nonempty_of_mem _ hP
    exact hsub.ssubset_of_ne fun heq ↦ by
      have hcard := congrArg Finset.card heq; have := hPne.card_pos; omega
  have hB_eq_B' : B = B' := by
    by_contra hne'
    obtain ⟨x, hx⟩ := T.nonempty_of_mem B hBmem
    exact Finset.disjoint_left.mp ((T.step C hC hc).isPart.2.1 hBch hB'ch hne') hx
      (hPB' (hP_sup_B.subset hx))
  subst hB_eq_B'
  exact hP_sup_B.not_subset hPB'

/-- **Main HHR Theorem for `2 ≤ |V|`** (under standard Lean axioms): every finite connected
simple graph `G : SimpleGraph V` with `2 ≤ Fintype.card V` admits a `(3/4)`-ratio-balanced,
LCA-local, connected-cluster `RackeDecomposition` of height at most `4 * log (|V| + 2)` and
congestion at most `20736000 * (log (|V| + 2))^2 * log (log (|V| + 2) + 2)`. -/
theorem exists_hhr_rackeDecomposition_of_two_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    ∃ R : G.RackeDecomposition,
      R.IsRatioBalanced (3 / 4) ∧ R.IsLCALocal ∧
      RackeDecomposition.HasConnectedClusters R ∧
      (R.height : ℝ) ≤ 4 * Real.log ((Fintype.card V : ℝ) + 2) ∧
      R.congestion ≤ 20736000 * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
        Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := by
  classical
  let T := buildClusterTree hconn hn
  obtain ⟨K, hK1, hKpow, hK_le⟩ := exists_hhr_phaseCount hn
  set Λ₀ : ℝ := 96 * (K : ℝ) / hhrBeta (Fintype.card V)
  have hΛ₀_pos : 0 < Λ₀ := div_pos (by positivity) (hhrBeta_pos hn)
  -- Choose UP-flow h_B for every proper cluster B ∈ T.clusters
  let upFlow : Finset V → V → V → ℝ := fun B ↦
    if h : B ∈ T.clusters ∧ B ≠ Finset.univ then
      (exists_upFlow hconn hn T hK1 hKpow h.1 h.2).choose
    else 0
  have hup_spec : ∀ B ∈ T.clusters, B ≠ Finset.univ →
      G.IsGraphFlow (upFlow B) ∧
      (∀ x y, upFlow B x y ≠ 0 → x ∈ B ∧ y ∈ B) ∧
      (∀ x, flowDiv (upFlow B) x = hubDist T B x - bDist G B x) ∧
      (∀ x y, ((G.edgeBoundaryFinset B).card : ℝ) * |upFlow B x y| ≤ 4 * Λ₀) := by
    intro B hB hBuniv
    have h : B ∈ T.clusters ∧ B ≠ Finset.univ := ⟨hB, hBuniv⟩
    simpa [upFlow, h] using (exists_upFlow hconn hn T hK1 hKpow hB hBuniv).choose_spec
  -- Choose DOWN-flows g_C B for every non-leaf cluster C ∈ T.clusters
  let downFlow : Finset V → Finset V → V → V → ℝ := fun C B ↦
    if h : C ∈ T.clusters ∧ 2 ≤ C.card then
      (exists_downFlows hconn hn T hK1 hKpow h.1 h.2).choose B
    else 0
  have hdown_spec : ∀ (C : Finset V) (hC : C ∈ T.clusters) (hc : 2 ≤ C.card),
      (∀ B ∈ (T.step C hC hc).children, G.IsGraphFlow (downFlow C B)) ∧
      (∀ B ∈ (T.step C hC hc).children, ∀ x y, downFlow C B x y ≠ 0 → x ∈ C ∧ y ∈ C) ∧
      (∀ B ∈ (T.step C hC hc).children, ∀ x,
        flowDiv (downFlow C B) x = bDist G B x - hubDist T C x) ∧
      (∀ x y, ∑ B ∈ (T.step C hC hc).children,
        ((G.edgeBoundaryFinset B).card : ℝ) * |downFlow C B x y| ≤ 4 + 10 * Λ₀) := by
    intro C hC hc
    have h : C ∈ T.clusters ∧ 2 ≤ C.card := ⟨hC, hc⟩
    simpa [downFlow, h] using (exists_downFlows hconn hn T hK1 hKpow hC hc).choose_spec
  -- Step flow for every proper cluster B: stepFlow B = upFlow B + downFlow (treeParent T B) B
  let stepFlow : Finset V → V → V → ℝ := fun B ↦ upFlow B + downFlow (treeParent T B) B
  have hstep_props : ∀ B ∈ T.clusters, B ≠ Finset.univ →
      G.IsGraphFlow (stepFlow B) ∧
      (∀ x y, stepFlow B x y ≠ 0 → x ∈ treeParent T B ∧ y ∈ treeParent T B) ∧
      (∀ x, flowDiv (stepFlow B) x = hubDist T B x - hubDist T (treeParent T B) x) := by
    intro B hB hBuniv
    obtain ⟨hP, hPc, hBch, _⟩ := treeParent_spec T hB hBuniv
    have hu := hup_spec B hB hBuniv
    have hd := hdown_spec (treeParent T B) hP hPc
    have hBP : B ⊆ treeParent T B := (T.step (treeParent T B) hP hPc).isPart.subset hBch
    refine ⟨hu.1.add (hd.1 B hBch), fun x y hne ↦ ?_, fun x ↦ ?_⟩
    · by_contra hnot
      have h1 : upFlow B x y = 0 := by
        by_contra hne'; exact hnot ⟨hBP (hu.2.1 x y hne').1, hBP (hu.2.1 x y hne').2⟩
      have h2 : downFlow (treeParent T B) B x y = 0 := by
        by_contra hne'; exact hnot (hd.2.1 B hBch x y hne')
      exact hne (by simp [stepFlow, h1, h2])
    · rw [flowDiv_add, hu.2.2.1 x, hd.2.2.1 B hBch x]; ring
  have hstep_child_cong : ∀ (C : Finset V) (hC : C ∈ T.clusters) (hc : 2 ≤ C.card) (x y : V),
      ∑ B ∈ (T.step C hC hc).children,
        ((G.edgeBoundaryFinset B).card : ℝ) * |stepFlow B x y| ≤ 4 + 14 * Λ₀ := by
    intro C hC hc x y
    let sw := T.step C hC hc
    have htri : ∑ B ∈ sw.children, ((G.edgeBoundaryFinset B).card : ℝ) * |stepFlow B x y| ≤
        (∑ B ∈ sw.children, ((G.edgeBoundaryFinset B).card : ℝ) * |upFlow B x y|) +
        (∑ B ∈ sw.children, ((G.edgeBoundaryFinset B).card : ℝ) * |downFlow C B x y|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun B hB ↦ ?_
      have hpar := treeParent_eq_of_mem_children T hC hc hB
      have h1 : |stepFlow B x y| ≤ |upFlow B x y| + |downFlow C B x y| := by
        dsimp only [stepFlow]; rw [hpar]; exact abs_add_le _ _
      have hW_nn : (0 : ℝ) ≤ ((G.edgeBoundaryFinset B).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hup_sum : ∑ B ∈ sw.children, ((G.edgeBoundaryFinset B).card : ℝ) * |upFlow B x y| ≤
        4 * Λ₀ := by
      by_cases hx : x ∈ C
      · obtain ⟨B₀, ⟨hB₀, hxB₀⟩, huniq⟩ := sw.isPart.exists_unique_mem hx
        have hB₀_mem := T.children_mem C hC hc B₀ hB₀
        have hB₀_univ : B₀ ≠ Finset.univ := fun heq ↦ by
          have hbal := sw.balanced B₀ hB₀
          have hle := Finset.card_le_univ C
          rw [heq, Finset.card_univ] at hbal; omega
        rw [Finset.sum_eq_single B₀]
        · exact (hup_spec B₀ hB₀_mem hB₀_univ).2.2.2 x y
        · intro B hB hne
          have hxnot : x ∉ B := fun hxB ↦ hne (huniq B ⟨hB, hxB⟩)
          have hBmem := T.children_mem C hC hc B hB
          have hBuniv : B ≠ Finset.univ := fun heq ↦ by
            have hbal := sw.balanced B hB; have hle := Finset.card_le_univ C
            rw [heq, Finset.card_univ] at hbal; omega
          have h0 : upFlow B x y = 0 := by
            by_contra hne'; exact hxnot ((hup_spec B hBmem hBuniv).2.1 x y hne').1
          simp [h0]
        · intro h; exact (h hB₀).elim
      · have h0 : ∀ B ∈ sw.children, upFlow B x y = 0 := fun B hB ↦ by
          have hBmem := T.children_mem C hC hc B hB
          have hBuniv : B ≠ Finset.univ := fun heq ↦ by
            have hbal := sw.balanced B hB; have hle := Finset.card_le_univ C
            rw [heq, Finset.card_univ] at hbal; omega
          by_contra hne'
          exact hx (sw.isPart.subset hB ((hup_spec B hBmem hBuniv).2.1 x y hne').1)
        rw [Finset.sum_eq_zero fun B hB ↦ by simp [h0 B hB]]; positivity
    have hdown_sum := (hdown_spec C hC hc).2.2.2 x y
    linarith
  -- Hub flow: direct telescoping sum over strict subclusters B ⊂ C containing u
  let hubFlow : V → Finset V → V → V → ℝ := fun u C x y ↦
    ∑ B ∈ T.clusters.filter (fun B ↦ u ∈ B ∧ B ⊂ C), stepFlow B x y
  have hhub_flow : ∀ u C, G.IsGraphFlow (hubFlow u C) := fun u C ↦
    isGraphFlow_sum _ _ fun B hB ↦ by
      obtain ⟨hBm, _, hBC⟩ := Finset.mem_filter.mp hB
      have hBuniv : B ≠ Finset.univ := fun heq ↦ hBC.not_subset (heq ▸ Finset.subset_univ C)
      exact (hstep_props B hBm hBuniv).1
  have hhub_supp : ∀ u C, C ∈ T.clusters → ∀ x y, hubFlow u C x y ≠ 0 → x ∈ C ∧ y ∈ C := by
    intro u C hC x y hne
    by_contra hnot
    apply hne
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    obtain ⟨hBm, _, hBC⟩ := Finset.mem_filter.mp hB
    have hBuniv : B ≠ Finset.univ := fun heq ↦ hBC.not_subset (heq ▸ Finset.subset_univ C)
    obtain ⟨_, _, _, hmin⟩ := treeParent_spec T hBm hBuniv
    have hPC : treeParent T B ⊆ C := hmin C hC hBC
    by_contra hne'
    have hxy := (hstep_props B hBm hBuniv).2.1 x y hne'
    exact hnot ⟨hPC hxy.1, hPC hxy.2⟩
  have hhub_div : ∀ (m : ℕ) (C : Finset V), C.card ≤ m → C ∈ T.clusters → ∀ u ∈ C, ∀ x,
      flowDiv (hubFlow u C) x = (if x = u then 1 else 0) - hubDist T C x := by
    intro m
    induction m with
    | zero =>
      intro C hm hC
      have := (T.nonempty_of_mem C hC).card_pos; omega
    | succ m ih =>
      intro C hm hC u hu x
      by_cases hc : 2 ≤ C.card
      · let sw := T.step C hC hc
        obtain ⟨B₀, ⟨hB₀ch, huB₀⟩, huniq⟩ := sw.isPart.exists_unique_mem hu
        have hB₀_mem := T.children_mem C hC hc B₀ hB₀ch
        have hB₀_par : treeParent T B₀ = C := treeParent_eq_of_mem_children T hC hc hB₀ch
        have hB₀_ssub : B₀ ⊂ C := by
          have hbal := sw.balanced B₀ hB₀ch
          exact (sw.isPart.subset hB₀ch).ssubset_of_ne fun heq ↦ by rw [heq] at hbal; omega
        have hB₀_univ : B₀ ≠ Finset.univ := fun heq ↦
          hB₀_ssub.not_subset (heq ▸ Finset.subset_univ C)
        have hfilt_eq : (T.clusters.filter fun B ↦ u ∈ B ∧ B ⊂ C) =
            insert B₀ (T.clusters.filter fun B ↦ u ∈ B ∧ B ⊂ B₀) := by
          ext B
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · intro ⟨hB, huB, hBC⟩
            obtain ⟨B', hB'ch, hBB'⟩ := T.subset_child C hC hc B hB hBC
            have hB'eq : B' = B₀ := huniq B' ⟨hB'ch, hBB' huB⟩
            subst hB'eq
            rcases hBB'.eq_or_ssubset with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hB, huB, hlt⟩
          · rintro (rfl | ⟨hB, huB, hBB₀⟩)
            · exact ⟨hB₀_mem, huB₀, hB₀_ssub⟩
            · exact ⟨hB, huB, hBB₀.trans hB₀_ssub⟩
        have hB₀_not_in : B₀ ∉ T.clusters.filter (fun B ↦ u ∈ B ∧ B ⊂ B₀) := by
          simp
        have hhub_split : hubFlow u C = stepFlow B₀ + hubFlow u B₀ := by
          ext a b
          dsimp only [hubFlow, Pi.add_apply]
          rw [hfilt_eq, Finset.sum_insert hB₀_not_in]
        have hB₀_card : B₀.card ≤ m := by
          have := Finset.card_lt_card hB₀_ssub; omega
        rw [hhub_split, flowDiv_add, (hstep_props B₀ hB₀_mem hB₀_univ).2.2 x, hB₀_par,
          ih B₀ hB₀_card hB₀_mem u huB₀ x]
        ring
      · have hcard1 : C.card = 1 := by have := (T.nonempty_of_mem C hC).card_pos; omega
        obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard1
        have huv : u = v₀ := Finset.mem_singleton.mp (hv₀ ▸ hu)
        subst huv
        have hempty : (T.clusters.filter fun B ↦ u ∈ B ∧ B ⊂ C) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro B hB ⟨_, hBC⟩
          have h1 := (T.nonempty_of_mem B hB).card_pos
          have h2 := Finset.card_lt_card hBC
          omega
        have h0 : hubFlow u C = 0 := by ext a b; simp [hubFlow, hempty]
        rw [h0, flowDiv_zero, hv₀, hubDist_leaf T u x]
        ring
  -- Oblivious routing
  let routing : G.ObliviousRouting :=
    { flow := fun u v ↦ hubFlow u (treeLca T u v) - hubFlow v (treeLca T u v)
      isUnitFlow := fun u v ↦ by
        refine ⟨(hhub_flow u _).sub (hhub_flow v _), fun x ↦ ?_⟩
        have hlca := (treeLca_spec T u v).1
        rw [flowDiv_sub, hhub_div _ _ le_rfl hlca.1 u hlca.2.1 x,
          hhub_div _ _ le_rfl hlca.1 v hlca.2.2 x]
        ring
      flow_self := fun u ↦ sub_self _
      flow_swap := fun u v ↦ by rw [treeLca_symm T v u]; exact (neg_sub _ _).symm }
  -- Congestion constant
  set H_max : ℕ := T.clusters.sup fun C ↦ (T.clusters.filter fun A ↦ C ⊂ A).card
  set cong : ℝ := ((H_max : ℝ) + 1) * (4 + 14 * Λ₀)
  have hcong_nn : 0 ≤ cong := mul_nonneg (by positivity) (by linarith)
  -- Build RackeDecomposition
  let R : G.RackeDecomposition :=
    { clusters := T.clusters
      nonempty_of_mem := T.nonempty_of_mem
      univ_mem := fun _ ↦ T.root_mem
      singleton_mem := fun v ↦ T.singleton_mem v (Finset.mem_univ v)
      laminar := T.laminar
      routing := routing
      congestion := cong
      congestion_nonneg := hcong_nn
      edgeLoad_le := fun D L hD hL hcut x y ↦ by
        -- Step 1: Bound |routing.flow u v x y| by sum of |stepFlow B x y| over cut clusters B
        let propCl := T.clusters.filter fun B ↦ B ≠ Finset.univ
        have hflow_le : ∀ u v : V, |routing.flow u v x y| ≤
            ∑ B ∈ propCl,
              (if (u ∈ B ∧ v ∉ B) ∨ (u ∉ B ∧ v ∈ B) then (1 : ℝ) else 0) * |stepFlow B x y| := by
          intro u v
          have h1 : |routing.flow u v x y| ≤
              |hubFlow u (treeLca T u v) x y| + |hubFlow v (treeLca T u v) x y| := by
            dsimp only [routing]; exact abs_sub _ _
          have h2 : |hubFlow u (treeLca T u v) x y| ≤
              ∑ B ∈ propCl, if u ∈ B ∧ v ∉ B then |stepFlow B x y| else 0 := by
            dsimp only [hubFlow]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
            intro B hB
            obtain ⟨hBm, huB, hBlca⟩ := Finset.mem_filter.mp hB
            have hBuniv : B ≠ Finset.univ := fun heq ↦
              hBlca.not_subset (heq ▸ Finset.subset_univ _)
            have hvB : v ∉ B := fun hv ↦
              hBlca.not_subset ((treeLca_spec T u v).2 B hBm huB hv)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hBm, hBuniv⟩, huB, hvB⟩
          have h3 : |hubFlow v (treeLca T u v) x y| ≤
              ∑ B ∈ propCl, if u ∉ B ∧ v ∈ B then |stepFlow B x y| else 0 := by
            dsimp only [hubFlow]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
            intro B hB
            obtain ⟨hBm, hvB, hBlca⟩ := Finset.mem_filter.mp hB
            have hBuniv : B ≠ Finset.univ := fun heq ↦
              hBlca.not_subset (heq ▸ Finset.subset_univ _)
            have huB : u ∉ B := fun hu ↦
              hBlca.not_subset ((treeLca_spec T u v).2 B hBm hu hvB)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hBm, hBuniv⟩, huB, hvB⟩
          calc |routing.flow u v x y|
              ≤ (∑ B ∈ propCl, if u ∈ B ∧ v ∉ B then |stepFlow B x y| else 0) +
                (∑ B ∈ propCl, if u ∉ B ∧ v ∈ B then |stepFlow B x y| else 0) := by linarith
            _ = ∑ B ∈ propCl,
                  ((if u ∈ B ∧ v ∉ B then |stepFlow B x y| else 0) +
                   (if u ∉ B ∧ v ∈ B then |stepFlow B x y| else 0)) :=
                Finset.sum_add_distrib.symm
            _ = ∑ B ∈ propCl,
                  (if (u ∈ B ∧ v ∉ B) ∨ (u ∉ B ∧ v ∈ B) then (1 : ℝ) else 0) *
                    |stepFlow B x y| := by
                refine Finset.sum_congr rfl fun B _ ↦ ?_
                by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv]
        -- Step 2: Swap sums and apply sum_mul_cut_indicator + hcut
        have hload1 : routing.edgeLoad D x y ≤
            ∑ B ∈ propCl, (L * ((G.edgeBoundaryFinset B).card : ℝ)) * |stepFlow B x y| := by
          rw [ObliviousRouting.edgeLoad_def]
          calc ∑ u, ∑ v, D u v * |routing.flow u v x y|
              ≤ ∑ u, ∑ v, D u v * ∑ B ∈ propCl,
                  (if (u ∈ B ∧ v ∉ B) ∨ (u ∉ B ∧ v ∈ B) then (1 : ℝ) else 0) *
                    |stepFlow B x y| :=
                Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
                  mul_le_mul_of_nonneg_left (hflow_le u v) (hD u v)
            _ = ∑ B ∈ propCl, cutDemand D B * |stepFlow B x y| := by
                simp_rw [Finset.mul_sum]
                conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun B _ ↦ ?_
                rw [← sum_mul_cut_indicator D B, Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun v _ ↦ by ring
            _ ≤ ∑ B ∈ propCl, (L * ((G.edgeBoundaryFinset B).card : ℝ)) * |stepFlow B x y| :=
                Finset.sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_right
                  (hcut B (Finset.mem_filter.mp hB).1) (abs_nonneg _)
        -- Step 3: Group by C = treeParent T B (only clusters containing both x and y contribute)
        let activeCl := T.clusters.filter fun C ↦ x ∈ C ∧ y ∈ C
        have hgroup : ∑ B ∈ propCl, ((G.edgeBoundaryFinset B).card : ℝ) * |stepFlow B x y| ≤
            ∑ C ∈ activeCl, (4 + 14 * Λ₀) := by
          have hsub_sum : ∑ B ∈ propCl, ((G.edgeBoundaryFinset B).card : ℝ) * |stepFlow B x y| =
              ∑ C ∈ activeCl, ∑ B ∈ propCl.filter (fun B ↦ treeParent T B = C),
                ((G.edgeBoundaryFinset B).card : ℝ) * |stepFlow B x y| := by
            rw [← Finset.sum_biUnion]
            · refine (Finset.sum_subset ?_ fun B hB hnot ↦ ?_).symm
              · intro B hB
                rcases Finset.mem_biUnion.mp hB with ⟨_, _, hBf⟩
                exact (Finset.mem_filter.mp hBf).1
              · obtain ⟨hBm, hBuniv⟩ := Finset.mem_filter.mp hB
                obtain ⟨hP, _, _, _⟩ := treeParent_spec T hBm hBuniv
                have h0 : stepFlow B x y = 0 := by
                  by_contra hne
                  have hxy := (hstep_props B hBm hBuniv).2.1 x y hne
                  exact hnot (Finset.mem_biUnion.mpr ⟨treeParent T B,
                    Finset.mem_filter.mpr ⟨hP, hxy⟩, Finset.mem_filter.mpr ⟨hB, rfl⟩⟩)
                simp [h0]
            · intro C₁ _ C₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro B h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hsub_sum]
          refine Finset.sum_le_sum fun C hCact ↦ ?_
          have hCm : C ∈ T.clusters := (Finset.mem_filter.mp hCact).1
          by_cases hc : 2 ≤ C.card
          · have hsub_ch : propCl.filter (fun B ↦ treeParent T B = C) ⊆
                (T.step C hCm hc).children := by
              intro B hB
              obtain ⟨hBp, hpar⟩ := Finset.mem_filter.mp hB
              obtain ⟨hBm, hBuniv⟩ := Finset.mem_filter.mp hBp
              obtain ⟨hP, hPc, hch, _⟩ := treeParent_spec T hBm hBuniv
              have htrans : ∀ (P : Finset V) (hP : P ∈ T.clusters) (hPc : 2 ≤ P.card),
                  P = C → B ∈ (T.step P hP hPc).children → B ∈ (T.step C hCm hc).children :=
                fun _ _ _ h hmem ↦ by cases h; exact hmem
              exact htrans _ hP hPc hpar hch
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_ch fun _ _ _ ↦ by positivity).trans
              (hstep_child_cong C hCm hc x y)
          · have hempty : propCl.filter (fun B ↦ treeParent T B = C) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro B hBp hpar
              obtain ⟨hBm, hBuniv⟩ := Finset.mem_filter.mp hBp
              obtain ⟨_, hPc, _, _⟩ := treeParent_spec T hBm hBuniv
              rw [hpar] at hPc; exact hc hPc
            rw [hempty, Finset.sum_empty]; linarith
        -- Step 4: Bound |activeCl| ≤ H_max + 1
        have hact_card : (activeCl.card : ℝ) ≤ (H_max : ℝ) + 1 := by
          -- Same proof as card_clusters_containing_pair_le
          have hsub : activeCl ⊆ insert (treeLca T x y)
              (T.clusters.filter fun A ↦ treeLca T x y ⊂ A) := by
            intro C hC
            obtain ⟨hCm, hxC, hyC⟩ := Finset.mem_filter.mp hC
            rw [Finset.mem_insert, Finset.mem_filter]
            exact ((treeLca_spec T x y).2 C hCm hxC hyC).eq_or_ssubset.imp Eq.symm (⟨hCm, ·⟩)
          have hcard_nat : activeCl.card ≤ H_max + 1 :=
            ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
              (Nat.add_le_add_right (Finset.le_sup (f := fun C ↦
                (T.clusters.filter fun A ↦ C ⊂ A).card) (treeLca_spec T x y).1.1) 1)
          exact_mod_cast hcard_nat
        calc routing.edgeLoad D x y
            ≤ ∑ B ∈ propCl, (L * ((G.edgeBoundaryFinset B).card : ℝ)) * |stepFlow B x y| :=
              hload1
          _ = L * ∑ B ∈ propCl, ((G.edgeBoundaryFinset B).card : ℝ) * |stepFlow B x y| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ L * ∑ _C ∈ activeCl, (4 + 14 * Λ₀) := mul_le_mul_of_nonneg_left hgroup hL
          _ = L * ((activeCl.card : ℝ) * (4 + 14 * Λ₀)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ L * (((H_max : ℝ) + 1) * (4 + 14 * Λ₀)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hact_card (by linarith)) hL
          _ = cong * L := by dsimp only [cong]; ring }
  -- Verify all 5 conclusions for R
  have hlca_eq : ∀ u v, R.lca u v = treeLca T u v := fun u v ↦
    Finset.Subset.antisymm
      (R.lca_subset (treeLca_spec T u v).1.1 (treeLca_spec T u v).1.2.1 (treeLca_spec T u v).1.2.2)
      ((treeLca_spec T u v).2 (R.lca u v) (R.lca_mem u v)
        (R.left_mem_lca u v) (R.right_mem_lca u v))
  have hloc : R.IsLCALocal := fun u v x y hne ↦ by
    rw [hlca_eq u v]
    by_contra hnot
    have h1 : hubFlow u (treeLca T u v) x y = 0 := by
      by_contra hne'; exact hnot (hhub_supp u _ (treeLca_spec T u v).1.1 x y hne')
    have h2 : hubFlow v (treeLca T u v) x y = 0 := by
      by_contra hne'; exact hnot (hhub_supp v _ (treeLca_spec T u v).1.1 x y hne')
    exact hne (by simp [R, routing, h1, h2])
  have hH_le : (R.height : ℝ) ≤ 4 * Real.log ((Fintype.card V : ℝ) + 2) :=
    height_le_four_log T.nonempty_of_mem T.laminar T.ratio_balanced hn
  have hcong_le : R.congestion ≤ 20736000 * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
      Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := by
    have hlog1 := one_le_log_add_two hn
    have hlog2 := one_le_log_log_add_two hn
    have hL_le := hhrLog_le_four_log hn
    have hL3 := three_lt_hhrLog hn
    have hH_eq : (R.height : ℝ) = (H_max : ℝ) := rfl
    have hH1 : (H_max : ℝ) + 1 ≤ 5 * Real.log ((Fintype.card V : ℝ) + 2) := by linarith
    have hΛ₀_eq : Λ₀ = 6912 * (K : ℝ) * hhrLog (Fintype.card V) := by
      dsimp only [Λ₀]; rw [hhrBeta_eq, hhrAlpha_eq]; field_simp [(hhrLog_pos hn).ne']; ring
    have hΛ₀_ge4 : 4 ≤ Λ₀ := by
      have hK1' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      rw [hΛ₀_eq]; nlinarith
    have hΛ₀_le : Λ₀ ≤ 6912 * 36 * Real.log ((Fintype.card V : ℝ) + 2) *
        Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := by
      rw [hΛ₀_eq]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
      have hL_nn : 0 ≤ hhrLog (Fintype.card V) := (hhrLog_pos hn).le
      have hprod : (K : ℝ) * hhrLog (Fintype.card V) ≤
          (9 * Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2)) *
          (4 * Real.log ((Fintype.card V : ℝ) + 2)) :=
        mul_le_mul hK_le hL_le hL_nn (by positivity)
      nlinarith
    change cong ≤ _
    dsimp only [cong]
    have h15 : 4 + 14 * Λ₀ ≤ 15 * Λ₀ := by linarith
    have hprod_le : ((H_max : ℝ) + 1) * (4 + 14 * Λ₀) ≤
        (5 * Real.log ((Fintype.card V : ℝ) + 2)) *
        (15 * (6912 * 36 * Real.log ((Fintype.card V : ℝ) + 2) *
          Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2))) :=
      mul_le_mul hH1 (by linarith) (by linarith) (by positivity)
    have hconst : (5 * Real.log ((Fintype.card V : ℝ) + 2)) *
        (15 * (6912 * 36 * Real.log ((Fintype.card V : ℝ) + 2) *
          Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2))) =
        18662400 * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
          Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := by ring
    have hpos_rhs : 0 ≤ (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
        Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := by positivity
    nlinarith
  exact ⟨R, T.ratio_balanced, hloc, T.connected, hH_le, hcong_le⟩

end RoutingAssembly

end PaperLib.SimpleGraph
