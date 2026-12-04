module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Analysis.Convex.Jensen

/-!
# Shifted Asymmetric Kővári–Sós–Turán Bounds and Boundary Sharpness

This module establishes the shifted asymmetric Kővári–Sós–Turán upper bound on the edge count of
$K_{s, t}$-free bipartite graphs and on the Zarankiewicz function, together with its unconditional
clamped extension and boundary sharpness when $|V| < s - 1$:

1. **Shifted asymmetric Kővári–Sós–Turán bounds**: for integers `1 ≤ s`, `1 ≤ t`, finite types `V`
   and `W` with `s - 1 ≤ Fintype.card V`, and any $K_{s, t}$-free bipartite graph
   `G ≤ completeBipartiteGraph V W`,
   `#G.edgeFinset ≤ (t - 1)^(1/s) * (|V| - s + 1) * |W|^(1 - 1/s) + (s - 1) * |W|`, proved via a
   calculus-free algebraic convexity argument on the shifted falling factorial
   `∏ i ∈ Finset.range s, (max (x - (s - 1)) 0 + i)`, along with the matching bound on
   `SimpleGraph.zarankiewicz m n s t` and the unconditional `max (|V| - s + 1) 0` formulations.
2. **Boundary necessity of `s - 1 ≤ |V|`**: general $K_{s, t}$-freeness of subgraphs of
   `completeBipartiteGraph V W` whenever `|V| < s` and either `|V| < t` or `|W| < s` (`1 ≤ t`), and
   the explicit counterexample `G = completeBipartiteGraph (Fin 2) (Fin 2)` at `s = t = 5`, which
   is $K_{5, 5}$-free with `4` edges while the unclamped shifted expression evaluates to
   `8 - 4 * 2^(1/5) < 4`.

## Main declarations

- `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_sub`
- `SimpleGraph.zarankiewicz_le_sub`
- `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_max`
- `SimpleGraph.zarankiewicz_le_max`
- `SimpleGraph.free_completeBipartiteGraph_of_card_lt_left`
- `SimpleGraph.lt_card_edgeFinset_completeBipartiteGraph_two_two_unclamped_five`

## References

- T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57.
- Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press (2023), §1.4.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Shifted Falling Factorial and Shifted Asymmetric Kővári–Sós–Turán Bounds -/

section ShiftedKovariSosTuran

private def shiftedFalling (s : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range s, (max (x - ((s : ℝ) - 1)) 0 + (i : ℝ))

private lemma nonneg_mono_convexOn_mul {F G : ℝ → ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hFm : Monotone F) (hFc : ConvexOn ℝ Set.univ F)
    (hG0 : ∀ x, 0 ≤ G x) (hGm : Monotone G) (hGc : ConvexOn ℝ Set.univ G) :
    (∀ x, 0 ≤ F x * G x) ∧ Monotone (fun x ↦ F x * G x) ∧
      ConvexOn ℝ Set.univ (fun x ↦ F x * G x) := by
  refine ⟨fun x ↦ mul_nonneg (hF0 x) (hG0 x), ?_, ?_⟩
  · intro x y hxy
    exact mul_le_mul (hFm hxy) (hGm hxy) (hG0 x) (hF0 y)
  · refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hFxy : F (a * x + b * y) ≤ a * F x + b * F y := by
      simpa only [smul_eq_mul] using hFc.2 hx hy ha hb hab
    have hGxy : G (a * x + b * y) ≤ a * G x + b * G y := by
      simpa only [smul_eq_mul] using hGc.2 hx hy ha hb hab
    have hprod_le :
        F (a * x + b * y) * G (a * x + b * y) ≤ (a * F x + b * F y) * (a * G x + b * G y) :=
      mul_le_mul hFxy hGxy (hG0 (a * x + b * y))
        (add_nonneg (mul_nonneg ha (hF0 x)) (mul_nonneg hb (hF0 y)))
    have hdiff_nonneg : 0 ≤ (F x - F y) * (G x - G y) := by
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hFm hxy)) (sub_nonpos.mpr (hGm hxy))
      · exact mul_nonneg (sub_nonneg.mpr (hFm hyx)) (sub_nonneg.mpr (hGm hyx))
    have hab_diff : 0 ≤ a * b * ((F x - F y) * (G x - G y)) :=
      mul_nonneg (mul_nonneg ha hb) hdiff_nonneg
    have hident :
        (a * F x + b * F y) * (a * G x + b * G y) =
          (a + b) * (a * (F x * G x) + b * (F y * G y)) -
            a * b * ((F x - F y) * (G x - G y)) := by
      ring
    rw [hab, one_mul] at hident
    linarith

private lemma nonneg_mono_convexOn_shiftedFactor (c : ℝ) (i : ℕ) :
    (∀ x, 0 ≤ max (x - c) 0 + (i : ℝ)) ∧
      Monotone (fun x ↦ max (x - c) 0 + (i : ℝ)) ∧
      ConvexOn ℝ Set.univ (fun x ↦ max (x - c) 0 + (i : ℝ)) := by
  refine ⟨fun x ↦ add_nonneg (le_max_right _ _) (Nat.cast_nonneg i), ?_, ?_⟩
  · intro x y hxy
    have hsub : x - c ≤ y - c := sub_le_sub_right hxy c
    exact add_le_add_left (max_le_max_right 0 hsub) (i : ℝ)
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
      calc
        a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
        _ = a * (x - c) + b * (y - c) := by ring
    have hmax : max (a * x + b * y - c) 0 ≤ a * max (x - c) 0 + b * max (y - c) 0 := by
      rw [hlin]
      refine max_le ?_ ?_
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    have hi : (i : ℝ) = a * (i : ℝ) + b * (i : ℝ) := by
      calc
        (i : ℝ) = (a + b) * (i : ℝ) := by rw [hab, one_mul]
        _ = a * (i : ℝ) + b * (i : ℝ) := by ring
    linarith

private lemma nonneg_mono_convexOn_prod_range (c : ℝ) (k : ℕ) :
    (∀ x, 0 ≤ ∏ i ∈ Finset.range k, (max (x - c) 0 + (i : ℝ))) ∧
      Monotone (fun x ↦ ∏ i ∈ Finset.range k, (max (x - c) 0 + (i : ℝ))) ∧
      ConvexOn ℝ Set.univ (fun x ↦ ∏ i ∈ Finset.range k, (max (x - c) 0 + (i : ℝ))) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact ⟨fun _ ↦ zero_le_one, monotone_const, convexOn_const 1 convex_univ⟩
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    obtain ⟨h0, hm, hc⟩ := ih
    obtain ⟨hf0, hfm, hfc⟩ := nonneg_mono_convexOn_shiftedFactor c k
    exact nonneg_mono_convexOn_mul h0 hm hc hf0 hfm hfc

private lemma convexOn_shiftedFalling (s : ℕ) : ConvexOn ℝ Set.univ (shiftedFalling s) :=
  (nonneg_mono_convexOn_prod_range ((s : ℝ) - 1) s).2.2

private lemma shiftedFalling_natCast {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    shiftedFalling s (d : ℝ) = (s.factorial : ℝ) * (d.choose s : ℝ) := by
  by_cases hd : d < s
  · rw [Nat.choose_eq_zero_of_lt hd, Nat.cast_zero, mul_zero]
    unfold shiftedFalling
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hs) ?_
    have hds : d + 1 ≤ s := hd
    have hds_real : (d : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hds
    have hmax : max ((d : ℝ) - ((s : ℝ) - 1)) 0 = 0 := max_eq_right (by linarith)
    simp [hmax]
  · push Not at hd
    have hds_real : (s : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    have hmax : max ((d : ℝ) - ((s : ℝ) - 1)) 0 = (d : ℝ) - ((s : ℝ) - 1) :=
      max_eq_left (by linarith)
    unfold shiftedFalling
    have hcongr :
        ∏ i ∈ Finset.range s, (max ((d : ℝ) - ((s : ℝ) - 1)) 0 + (i : ℝ)) =
          ∏ i ∈ Finset.range s, ((d - (s - 1 - i) : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hmax]
      have hi_lt : i < s := Finset.mem_range.mp hi
      have hnat : (d - (s - 1 - i)) + s = d + i + 1 := by omega
      have hreal : ((d - (s - 1 - i) : ℕ) : ℝ) + (s : ℝ) = (d : ℝ) + (i : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    rw [hcongr, ← Nat.cast_prod, Finset.prod_range_reflect (fun j ↦ d - j) s,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma degree_inr_le_card_left {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V W) (w : W) :
    G.degree (Sum.inr w) ≤ Fintype.card V := by
  have hcard_V : Fintype.card V =
      #((Finset.univ : Finset V).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W)) := by
    simp
  rw [← G.card_neighborFinset_eq_degree, hcard_V]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [mem_neighborFinset] at hx
  have hadj := hG hx
  cases x with
  | inl v => simp
  | inr w' => simp [completeBipartiteGraph_adj] at hadj

private lemma rpow_shifted_kst_algebra {s : ℕ} (hs : 1 ≤ s) {a M n X : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hn : 0 < n) (hX : 0 ≤ X)
    (hpow : n * X ^ s ≤ a * M ^ s) :
    n * X ≤ a ^ ((1 : ℝ) / (s : ℝ)) * M * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hXs_le : X ^ s ≤ a * M ^ s * n⁻¹ := by
    calc
      X ^ s = n⁻¹ * (n * X ^ s) := by field_simp
      _ ≤ n⁻¹ * (a * M ^ s) := by gcongr
      _ = a * M ^ s * n⁻¹ := by ring
  have hroot : (X ^ s) ^ ((1 : ℝ) / (s : ℝ)) ≤ (a * M ^ s * n⁻¹) ^ ((1 : ℝ) / (s : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hX s) hXs_le (by positivity)
  have hlhs : (X ^ s) ^ ((1 : ℝ) / (s : ℝ)) = X := by
    rw [← Real.rpow_natCast X s, ← Real.rpow_mul hX, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have hrhs :
      (a * M ^ s * n⁻¹) ^ ((1 : ℝ) / (s : ℝ)) =
        a ^ ((1 : ℝ) / (s : ℝ)) * M * n ^ (-((1 : ℝ) / (s : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ha (by positivity),
      ← Real.rpow_natCast M s, ← Real.rpow_mul hM, mul_one_div_cancel hs_pos.ne', Real.rpow_one,
      Real.inv_rpow hn.le, ← Real.rpow_neg hn.le]
  rw [hlhs, hrhs] at hroot
  have hnpow : n * n ^ (-((1 : ℝ) / (s : ℝ))) = n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn, sub_eq_add_neg]
  calc
    n * X ≤ n * (a ^ ((1 : ℝ) / (s : ℝ)) * M * n ^ (-((1 : ℝ) / (s : ℝ)))) :=
      mul_le_mul_of_nonneg_left hroot hn.le
    _ = a ^ ((1 : ℝ) / (s : ℝ)) * M * (n * n ^ (-((1 : ℝ) / (s : ℝ)))) := by ring
    _ = a ^ ((1 : ℝ) / (s : ℝ)) * M * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by rw [hnpow]

/-- Shifted asymmetric Kővári–Sós–Turán upper bound: for integers `1 ≤ s`, `1 ≤ t`, finite types
`V` and `W` with `s - 1 ≤ Fintype.card V`, and any $K_{s, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W`,
`#G.edgeFinset ≤ (t - 1)^(1/s) * (|V| - s + 1) * |W|^(1 - 1/s) + (s - 1) * |W|`. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph_sub {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hV : s - 1 ≤ Fintype.card V)
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * ((Fintype.card V : ℝ) - (s : ℝ) + 1) *
        (Fintype.card W : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (Fintype.card W : ℝ) := by
  have hs_sub_nonneg : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    linarith
  have ht_sub_nonneg : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  have hV_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) - (s : ℝ) + 1 := by
    have hV_nat : s ≤ Fintype.card V + 1 := by omega
    have hV_real : (s : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast hV_nat
    linarith
  by_cases hn : Fintype.card W = 0
  · have hEmpty : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    have he0 : #G.edgeFinset = 0 := by
      rw [← sum_degree_inr_eq_card_edgeFinset hG]
      simp
    rw [he0, Nat.cast_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (Fintype.card W : ℝ) ≠ 0 := hn_pos.ne'
    by_cases hsmall : (#G.edgeFinset : ℝ) ≤ ((s : ℝ) - 1) * (Fintype.card W : ℝ)
    · have hterm_nonneg :
          0 ≤ ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * ((Fintype.card V : ℝ) - (s : ℝ) + 1) *
            (Fintype.card W : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
        positivity
      linarith
    · push Not at hsmall
      set m : ℕ := Fintype.card V
      set n : ℕ := Fintype.card W
      set dbar : ℝ := (#G.edgeFinset : ℝ) / (n : ℝ)
      have he_le_nm_nat : #G.edgeFinset ≤ n * m := by
        rw [← sum_degree_inr_eq_card_edgeFinset hG]
        calc
          ∑ w : W, G.degree (Sum.inr w) ≤ ∑ _w : W, m :=
            Finset.sum_le_sum fun w _ ↦ degree_inr_le_card_left hG w
          _ = n * m := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have he_le_nm : (#G.edgeFinset : ℝ) ≤ (n : ℝ) * (m : ℝ) := by exact_mod_cast he_le_nm_nat
      have hdbar_gt : (s : ℝ) - 1 < dbar := (lt_div_iff₀ hn_pos).mpr hsmall
      have hdbar_le : dbar ≤ (m : ℝ) :=
        (div_le_iff₀ hn_pos).mpr (by linarith)
      have hsm : s ≤ m := by
        by_contra! hlt
        have hm_le : m + 1 ≤ s := hlt
        have hm_real : (m : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hm_le
        linarith
      have hsm_real : (s : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hsm
      have hsum_deg : ∑ w : W, (G.degree (Sum.inr w) : ℝ) = (#G.edgeFinset : ℝ) := by
        exact_mod_cast sum_degree_inr_eq_card_edgeFinset hG
      have hmean : ∑ w : W, (n : ℝ)⁻¹ * (G.degree (Sum.inr w) : ℝ) = dbar := by
        simp only [← Finset.mul_sum, hsum_deg, dbar, div_eq_inv_mul]
      have hjensen :
          shiftedFalling s dbar ≤
            ∑ w : W, (n : ℝ)⁻¹ * shiftedFalling s (G.degree (Sum.inr w) : ℝ) := by
        have hj := (convexOn_shiftedFalling s).map_sum_le
          (t := Finset.univ) (w := fun _ : W ↦ (n : ℝ)⁻¹)
          (p := fun w : W ↦ (G.degree (Sum.inr w) : ℝ))
          (fun _ _ ↦ by positivity)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_ne])
          (fun _ _ ↦ Set.mem_univ _)
        simpa only [smul_eq_mul, hmean] using hj
      have hn_jensen :
          (n : ℝ) * shiftedFalling s dbar ≤
            ∑ w : W, shiftedFalling s (G.degree (Sum.inr w) : ℝ) := by
        rw [← Finset.mul_sum] at hjensen
        calc
          (n : ℝ) * shiftedFalling s dbar
            ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ w : W, shiftedFalling s (G.degree (Sum.inr w) : ℝ)) :=
              mul_le_mul_of_nonneg_left hjensen hn_pos.le
          _ = ∑ w : W, shiftedFalling s (G.degree (Sum.inr w) : ℝ) := by field_simp
      have hstar :
          ∑ w : W, shiftedFalling s (G.degree (Sum.inr w) : ℝ) ≤
            ((t : ℝ) - 1) * shiftedFalling s (m : ℝ) := by
        have hchoose :
            ∑ w : W, ((G.degree (Sum.inr w)).choose s : ℝ) ≤
              ((t : ℝ) - 1) * (m.choose s : ℝ) := by
          have hcast :
              ∑ w : W, ((G.degree (Sum.inr w)).choose s : ℝ) ≤
                ((t - 1 : ℕ) : ℝ) * (m.choose s : ℝ) := by
            exact_mod_cast sum_choose_degree_inr_le_of_free_completeBipartiteGraph hG hfree
          rwa [Nat.cast_sub ht, Nat.cast_one] at hcast
        calc
          ∑ w : W, shiftedFalling s (G.degree (Sum.inr w) : ℝ)
            = ∑ w : W, (s.factorial : ℝ) * ((G.degree (Sum.inr w)).choose s : ℝ) := by
              refine Finset.sum_congr rfl fun w _ ↦ shiftedFalling_natCast hs _
          _ = (s.factorial : ℝ) * ∑ w : W, ((G.degree (Sum.inr w)).choose s : ℝ) :=
              (Finset.mul_sum ..).symm
          _ ≤ (s.factorial : ℝ) * (((t : ℝ) - 1) * (m.choose s : ℝ)) := by gcongr
          _ = ((t : ℝ) - 1) * ((s.factorial : ℝ) * (m.choose s : ℝ)) := by ring
          _ = ((t : ℝ) - 1) * shiftedFalling s (m : ℝ) := by rw [← shiftedFalling_natCast hs m]
      set X : ℝ := dbar - ((s : ℝ) - 1)
      set M : ℝ := (m : ℝ) - ((s : ℝ) - 1)
      have hX_pos : 0 < X := by linarith
      have hM_pos : 0 < M := by linarith
      have hXM : X ≤ M := by linarith
      have hsf_dbar : shiftedFalling s dbar = ∏ i ∈ Finset.range s, (X + (i : ℝ)) := by
        unfold shiftedFalling
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [max_eq_left hX_pos.le]
      have hsf_m : shiftedFalling s (m : ℝ) = ∏ i ∈ Finset.range s, (M + (i : ℝ)) := by
        unfold shiftedFalling
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [max_eq_left hM_pos.le]
      have hsf_m_pos : 0 < shiftedFalling s (m : ℝ) := by
        rw [hsf_m]
        exact Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg hM_pos (Nat.cast_nonneg i)
      have hprod_cmp :
          X ^ s * shiftedFalling s (m : ℝ) ≤ shiftedFalling s dbar * M ^ s := by
        rw [hsf_m, hsf_dbar]
        have hl : X ^ s * ∏ i ∈ Finset.range s, (M + (i : ℝ)) =
            ∏ i ∈ Finset.range s, (X * (M + (i : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        have hr : (∏ i ∈ Finset.range s, (X + (i : ℝ))) * M ^ s =
            ∏ i ∈ Finset.range s, ((X + (i : ℝ)) * M) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        rw [hl, hr]
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hdiff : 0 ≤ (i : ℝ) * (M - X) := mul_nonneg hi0 (sub_nonneg.mpr hXM)
        nlinarith
      have hmul_sf :
          ((n : ℝ) * X ^ s) * shiftedFalling s (m : ℝ) ≤
            (((t : ℝ) - 1) * M ^ s) * shiftedFalling s (m : ℝ) := by
        calc
          ((n : ℝ) * X ^ s) * shiftedFalling s (m : ℝ)
            = (n : ℝ) * (X ^ s * shiftedFalling s (m : ℝ)) := by ring
          _ ≤ (n : ℝ) * (shiftedFalling s dbar * M ^ s) :=
              mul_le_mul_of_nonneg_left hprod_cmp hn_pos.le
          _ = ((n : ℝ) * shiftedFalling s dbar) * M ^ s := by ring
          _ ≤ (((t : ℝ) - 1) * shiftedFalling s (m : ℝ)) * M ^ s :=
              mul_le_mul_of_nonneg_right (hn_jensen.trans hstar) (pow_nonneg hM_pos.le s)
          _ = (((t : ℝ) - 1) * M ^ s) * shiftedFalling s (m : ℝ) := by ring
      have hnXs : (n : ℝ) * X ^ s ≤ ((t : ℝ) - 1) * M ^ s :=
        le_of_mul_le_mul_right hmul_sf hsf_m_pos
      have hnX_eq : (n : ℝ) * X = (#G.edgeFinset : ℝ) - ((s : ℝ) - 1) * (n : ℝ) := by
        dsimp [X, dbar]
        field_simp
      have hM_eq : M = (m : ℝ) - (s : ℝ) + 1 := by ring
      have halg := rpow_shifted_kst_algebra hs ht_sub_nonneg hM_pos.le hn_pos hX_pos.le hnXs
      rw [hnX_eq, hM_eq] at halg
      linarith

/-- Shifted asymmetric Kővári–Sós–Turán upper bound on the Zarankiewicz function: for all natural
numbers `m, n` and integers `1 ≤ s`, `1 ≤ t` with `s - 1 ≤ m`,
`zarankiewicz m n s t ≤ (t - 1)^(1/s) * (m - s + 1) * n^(1 - 1/s) + (s - 1) * n`. -/
theorem zarankiewicz_le_sub (m n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (hm : s - 1 ≤ m) :
    (zarankiewicz m n s t : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * ((m : ℝ) - (s : ℝ) + 1) *
        (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (n : ℝ) := by
  have hs_sub : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    linarith
  have ht_sub : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  have hm_sub : (0 : ℝ) ≤ (m : ℝ) - (s : ℝ) + 1 := by
    have hm_nat : s ≤ m + 1 := by omega
    have hm_real : (s : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm_nat
    linarith
  rw [zarankiewicz_le_iff_of_nonneg (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin s) (Fintype.card_fin t) (by positivity)]
  intro G _ hG hfree
  have hV : s - 1 ≤ Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hm
  simpa only [Fintype.card_fin] using
    card_edgeFinset_le_of_free_completeBipartiteGraph_sub hs ht hV hG hfree

/-- Unconditional clamped shifted asymmetric Kővári–Sós–Turán upper bound: for any integers
`1 ≤ s`, `1 ≤ t`, any finite types `V` and `W`, and any $K_{s, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W`,
`#G.edgeFinset ≤ (t - 1)^(1/s) * max (|V| - s + 1) 0 * |W|^(1 - 1/s) + (s - 1) * |W|`. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph_max {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * max ((Fintype.card V : ℝ) - (s : ℝ) + 1) 0 *
        (Fintype.card W : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (Fintype.card W : ℝ) := by
  by_cases hV : s - 1 ≤ Fintype.card V
  · have hV_nat : s ≤ Fintype.card V + 1 := by omega
    have hV_real : (s : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast hV_nat
    rw [max_eq_left (by linarith)]
    exact card_edgeFinset_le_of_free_completeBipartiteGraph_sub hs ht hV hG hfree
  · have ht_sub : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
      linarith
    have he_nat : #G.edgeFinset ≤ (s - 1) * Fintype.card W := by
      rw [← sum_degree_inr_eq_card_edgeFinset hG]
      calc
        ∑ w : W, G.degree (Sum.inr w) ≤ ∑ _w : W, (s - 1) :=
          Finset.sum_le_sum fun w _ ↦ (degree_inr_le_card_left hG w).trans (by omega)
        _ = (s - 1) * Fintype.card W := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have he_real : (#G.edgeFinset : ℝ) ≤ ((s : ℝ) - 1) * (Fintype.card W : ℝ) := by
      have hcast : (#G.edgeFinset : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * (Fintype.card W : ℝ) := by
        exact_mod_cast he_nat
      rwa [Nat.cast_sub hs, Nat.cast_one] at hcast
    have hfirst_nonneg :
        0 ≤ ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * max ((Fintype.card V : ℝ) - (s : ℝ) + 1) 0 *
          (Fintype.card W : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      positivity
    linarith

/-- Unconditional clamped shifted asymmetric Kővári–Sós–Turán upper bound on the Zarankiewicz
function: for all natural numbers `m, n` and integers `1 ≤ s`, `1 ≤ t`,
`zarankiewicz m n s t ≤ (t - 1)^(1/s) * max (m - s + 1) 0 * n^(1 - 1/s) + (s - 1) * n`. -/
theorem zarankiewicz_le_max (m n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (zarankiewicz m n s t : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * max ((m : ℝ) - (s : ℝ) + 1) 0 *
        (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (n : ℝ) := by
  have hs_sub : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    linarith
  have ht_sub : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  rw [zarankiewicz_le_iff_of_nonneg (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin s) (Fintype.card_fin t) (by positivity)]
  intro G _ hG hfree
  simpa only [Fintype.card_fin] using
    card_edgeFinset_le_of_free_completeBipartiteGraph_max hs ht hG hfree

end ShiftedKovariSosTuran

/-! ### 2. Boundary Necessity of `s - 1 ≤ |V|` -/

section BoundarySharpness

/-- For any bipartite graph `G ≤ completeBipartiteGraph V W` and integers `s`, `1 ≤ t`, if
`Fintype.card V < s` and either `Fintype.card V < t` or `Fintype.card W < s`, then `G` is
$K_{s, t}$-free. -/
theorem free_completeBipartiteGraph_of_card_lt_left {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} {s t : ℕ} (ht : 1 ≤ t) (hG : G ≤ completeBipartiteGraph V W)
    (hVs : Fintype.card V < s) (h : Fintype.card V < t ∨ Fintype.card W < s) :
    (completeBipartiteGraph (Fin s) (Fin t)).Free G := by
  intro hcont
  rw [completeBipartiteGraph_isContained_iff] at hcont
  rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
  simp only [Fintype.card_fin] at hLcard hRcard
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hLne
  obtain ⟨y₀, hy₀⟩ := hRne
  cases hx₀' : x₀ with
  | inl v₀ =>
    have hy₀_inr : ∃ w₀ : W, y₀ = Sum.inr w₀ := by
      have hadj := hG (hcomp hx₀ hy₀)
      rw [hx₀'] at hadj
      cases y₀ with
      | inl v => simp [completeBipartiteGraph_adj] at hadj
      | inr w => exact ⟨w, rfl⟩
    obtain ⟨w₀, hw₀⟩ := hy₀_inr
    have hL_le : #L ≤ Fintype.card V := by
      have hcard_V : Fintype.card V =
          #((Finset.univ : Finset V).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W)) := by
        simp
      rw [hcard_V]
      refine Finset.card_le_card fun x hx ↦ ?_
      have hadj := hG (hcomp hx hy₀)
      rw [hw₀] at hadj
      cases x with
      | inl v => simp
      | inr w => simp [completeBipartiteGraph_adj] at hadj
    omega
  | inr w₀ =>
    have hy₀_inl : ∃ v₀ : V, y₀ = Sum.inl v₀ := by
      have hadj := hG (hcomp hx₀ hy₀)
      rw [hx₀'] at hadj
      cases y₀ with
      | inl v => exact ⟨v, rfl⟩
      | inr w => simp [completeBipartiteGraph_adj] at hadj
    obtain ⟨v₀, hv₀⟩ := hy₀_inl
    have hL_le : #L ≤ Fintype.card W := by
      have hcard_W : Fintype.card W =
          #((Finset.univ : Finset W).map (⟨Sum.inr, Sum.inr_injective⟩ : W ↪ V ⊕ W)) := by
        simp
      rw [hcard_W]
      refine Finset.card_le_card fun x hx ↦ ?_
      have hadj := hG (hcomp hx hy₀)
      rw [hv₀] at hadj
      cases x with
      | inl v => simp [completeBipartiteGraph_adj] at hadj
      | inr w => simp
    have hR_le : #R ≤ Fintype.card V := by
      have hcard_V : Fintype.card V =
          #((Finset.univ : Finset V).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W)) := by
        simp
      rw [hcard_V]
      refine Finset.card_le_card fun y hy ↦ ?_
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl v => simp
      | inr w => simp [completeBipartiteGraph_adj] at hadj
    omega

/-- Boundary sharpness of the hypothesis `s - 1 ≤ Fintype.card V` in the shifted asymmetric
Kővári–Sós–Turán bound: at `s = t = 5` and `V = W = Fin 2`, the complete bipartite graph
`completeBipartiteGraph (Fin 2) (Fin 2)` is $K_{5, 5}$-free and has `4` edges, whereas the
unclamped shifted expression evaluates to `8 - 4 * 2^(1/5) < 4`. -/
theorem lt_card_edgeFinset_completeBipartiteGraph_two_two_unclamped_five
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 5) (Fin 5)).Free (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      #(completeBipartiteGraph (Fin 2) (Fin 2)).edgeFinset = 4 ∧
      ((5 : ℝ) - 1) ^ ((1 : ℝ) / (5 : ℝ)) * ((Fintype.card (Fin 2) : ℝ) - (5 : ℝ) + 1) *
          (Fintype.card (Fin 2) : ℝ) ^ (1 - (1 : ℝ) / (5 : ℝ)) +
        ((5 : ℝ) - 1) * (Fintype.card (Fin 2) : ℝ) <
        (#(completeBipartiteGraph (Fin 2) (Fin 2)).edgeFinset : ℝ) := by
  have hfree :
      (completeBipartiteGraph (Fin 5) (Fin 5)).Free (completeBipartiteGraph (Fin 2) (Fin 2)) :=
    free_completeBipartiteGraph_of_card_lt_left (by norm_num) le_rfl (by simp) (Or.inl (by simp))
  have hcard : #(completeBipartiteGraph (Fin 2) (Fin 2)).edgeFinset = 4 := by
    rw [← sum_degree_inl_eq_card_edgeFinset
      (le_rfl : completeBipartiteGraph (Fin 2) (Fin 2) ≤ completeBipartiteGraph (Fin 2) (Fin 2))]
    have hdeg : ∀ v : Fin 2,
        (completeBipartiteGraph (Fin 2) (Fin 2)).degree (Sum.inl v) = 2 := fun v ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (completeBipartiteGraph (Fin 2) (Fin 2)).neighborFinset (Sum.inl v) =
          (Finset.univ : Finset (Fin 2)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        cases x <;> simp [completeBipartiteGraph_adj]
      rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [hdeg]
  refine ⟨hfree, hcard, ?_⟩
  rw [hcard, Fintype.card_fin]
  push_cast
  set A : ℝ := (4 : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) * (2 : ℝ) ^ ((4 : ℝ) / (5 : ℝ))
  have hlhs :
      ((5 : ℝ) - 1) ^ ((1 : ℝ) / (5 : ℝ)) * ((2 : ℝ) - (5 : ℝ) + 1) *
          (2 : ℝ) ^ (1 - (1 : ℝ) / (5 : ℝ)) + ((5 : ℝ) - 1) * (2 : ℝ) =
        8 - 2 * A := by
    have h4 : (5 : ℝ) - 1 = 4 := by norm_num
    have h45 : (1 : ℝ) - (1 : ℝ) / (5 : ℝ) = (4 : ℝ) / (5 : ℝ) := by norm_num
    rw [h4, h45]
    dsimp [A]
    ring
  have hA_nonneg : 0 ≤ A := by positivity
  have hA5 : A ^ 5 = 64 := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) 5,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ) / (5 : ℝ))) 5,
      ← Real.rpow_mul (by positivity)]
    have he1 : ((1 : ℝ) / (5 : ℝ)) * ((5 : ℕ) : ℝ) = 1 := by norm_num
    have he2 : ((4 : ℝ) / (5 : ℝ)) * ((5 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [he1, he2, Real.rpow_one, Real.rpow_natCast]
    norm_num
  have h2_lt_A : 2 < A := by
    by_contra! hle
    have hpow : A ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ hA_nonneg hle 5
    linarith
  rw [hlhs]
  linarith

end BoundarySharpness

end SimpleGraph
