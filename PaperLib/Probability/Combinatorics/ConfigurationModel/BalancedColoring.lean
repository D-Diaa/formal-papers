module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Probability.Combinatorics.ConfigurationModel.BalancedColoringAnalytic
import PaperLib.Probability.Combinatorics.ConfigurationModel.BalancedColoringPair
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Balanced Proper Colorings in the Regular Configuration Model

Establishes the Paley--Zygmund second-moment lower bound on
`(configPairingMeasure (fun _ : Fin n ↦ r)).real {σ | (G(σ)[U₀]).Colorable q₀}`
(`PaperLib.SimpleGraph.configPairingMeasure_real_induce_colorable_lower`), combining the analytic
Stirling and entropy-quadratic bounds of `BalancedColoringAnalytic` with the pair-overlap upper
bound of `BalancedColoringPair`.

All theorems in this module are proved strictly under standard Lean axioms.

## Main results

- `PaperLib.SimpleGraph.configPairingMeasure_real_induce_colorable_lower`:
  Paley--Zygmund second-moment lower bound for balanced `q₀`-colorings of `G(σ)[U₀]` under
  `configPairingMeasure (fun _ : Fin n ↦ r)`.

## References

- A. M. Frieze and T. Łuczak, *On the independence and chromatic numbers of random regular
  graphs*, J. Combin. Theory Ser. B **54** (1992), 123–132,
  doi:10.1016/0095-8956(92)90070-E.
- C. Cooper, A. M. Frieze, B. Reed, and O. Riordan, *Random regular graphs of non-constant
  degree: independence and chromatic number*, Combin. Probab. Comput. **11** (2002), 323–341,
  doi:10.1017/S0963548302005254.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

namespace PaperLib.SimpleGraph

section BalancedSecondMoment

/-- Regular-pairing predicate for a coloring `c : U₀ → Fin q₀` with cross-block pair count `a`
on `HalfEdge (fun _ : U₀ ↦ r)`. -/
private def isRegPairing {U₀ : Type*} [Fintype U₀] {r q₀ : ℕ}
    (a : ℕ) (c : U₀ → Fin q₀)
    (σ : Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r))) : Prop :=
  ∀ i j : Fin q₀,
    #(Finset.univ.filter fun x : _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r) ↦
      c x.1 = i ∧ c (σ x).1 = j) = if i = j then 0 else a

private instance instDecidablePredIsRegPairing {U₀ : Type*} [Fintype U₀]
    {r q₀ : ℕ} (a : ℕ) (c : U₀ → Fin q₀) : DecidablePred (isRegPairing (r := r) a c) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _i _j : Fin q₀, _))

/-- Every regular pairing for `c` yields a proper `q₀`-coloring of `pairingToSimpleGraph σ`. -/
private theorem isRegPairing_colorable
    {U₀ : Type*} [Fintype U₀] {r q₀ a : ℕ}
    {c : U₀ → Fin q₀} {σ : Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r))}
    (hσP : _root_.SimpleGraph.IsPairing σ) (hσr : isRegPairing a c σ) :
    (_root_.SimpleGraph.pairingToSimpleGraph σ).Colorable q₀ := by
  classical
  refine ⟨_root_.SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩
  obtain ⟨_, j₁, hpair⟩ := hσP.pairingToSimpleGraph_adj.mp huv
  intro hce
  let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
  have hmem : (⟨u, j₁⟩ : H') ∈
      Finset.univ.filter (fun x : H' ↦ c x.1 = c u ∧ c (σ x).1 = c u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by rw [hpair, hce]⟩
  have hpos := Finset.card_pos.mpr ⟨(⟨u, j₁⟩ : H'), hmem⟩
  rw [hσr (c u) (c u)] at hpos
  simp at hpos

/-- Lower bound on the fraction of pairings on `H'` that are `c`-regular for a balanced coloring
`c : U₀ → Fin q₀`. -/
private theorem reg_pairing_card_lower
    {U₀ : Type*} [Fintype U₀] [DecidableEq U₀]
    {r q₀ k₀ a hM' : ℕ} {B : ℝ}
    (hr : 1 ≤ r) (hq₀ : 4 ≤ q₀) (hk₀ : 1 ≤ k₀)
    (hU₀ : Fintype.card U₀ = q₀ * k₀)
    (hM'_eq : q₀ * k₀ * r = 2 * hM')
    (ha_mul : (q₀ - 1) * a = k₀ * r)
    (hB_pos : 0 < B)
    (hB_bound : ∀ x : ℕ, x ≤ q₀ * k₀ * r → Real.exp 1 * ((x : ℝ) + 1) ≤ B)
    {c : U₀ → Fin q₀}
    (hc : ∀ i : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c v = i) = k₀) :
    let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
    let P_U := _root_.SimpleGraph.pairingFinset H'
    (B ^ (q₀ * (q₀ - 1) / 2 + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM' ≤
      (#(P_U.filter (isRegPairing a c)) : ℝ) / (#P_U : ℝ) := by
  dsimp only
  set n' : ℕ := q₀ * k₀
  set M' : ℕ := n' * r
  set m : ℕ := k₀ * r
  let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
  let P_U := _root_.SimpleGraph.pairingFinset H'
  let b_reg : Fin q₀ → Fin q₀ → ℕ := fun i j ↦ if i = j then 0 else a
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hn'_pos : 0 < n' := Nat.mul_pos (by omega) hk₀
  have hM'_pos : 0 < M' := Nat.mul_pos hn'_pos hr
  have hhM'_pos : 1 ≤ hM' := by omega
  have hcard_H' : Fintype.card H' = M' := by simp [H', hU₀, M', n']
  have hP_U_pos : 0 < #P_U :=
    Finset.Nonempty.card_pos ((_root_.SimpleGraph.pairingFinset_nonempty_iff).mpr
      ⟨hM', by omega⟩)
  have hcard_gcol : ∀ i : Fin q₀, #(Finset.univ.filter fun x : H' ↦ c x.1 = i) = m := by
    intro i
    rw [← Fintype.card_subtype]
    have hbij : {x : H' // c x.1 = i} ≃ {v : U₀ // c v = i} × Fin r :=
      { toFun := fun ⟨⟨v, j⟩, hv⟩ ↦ (⟨v, hv⟩, j)
        invFun := fun ⟨⟨v, hv⟩, j⟩ ↦ ⟨⟨v, j⟩, hv⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, hc i]
  have hlt_card :
      #(Finset.univ.filter fun p : Fin q₀ × Fin q₀ ↦ p.1 < p.2) = q₀ * (q₀ - 1) / 2 := by
    let Slt := Finset.univ.filter (fun p : Fin q₀ × Fin q₀ ↦ p.1 < p.2)
    let Sgt := Finset.univ.filter (fun p : Fin q₀ × Fin q₀ ↦ p.2 < p.1)
    let Seq := Finset.univ.filter (fun p : Fin q₀ × Fin q₀ ↦ p.1 = p.2)
    have hgt_eq : #Sgt = #Slt :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq ↦ ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
    have heq_card : #Seq = q₀ := by
      have hbij : #Seq = #(Finset.univ : Finset (Fin q₀)) :=
        Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h (by
            rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]))
          (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      simpa using hbij
    have hd1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have heq := (Finset.mem_filter.mp hp2).2
      rcases Finset.mem_union.mp hp1 with h1 | h2
      · exact (ne_of_lt (Finset.mem_filter.mp h1).2) heq
      · exact (ne_of_gt (Finset.mem_filter.mp h2).2) heq
    have hu : (Finset.univ : Finset (Fin q₀ × Fin q₀)) = (Slt ∪ Sgt) ∪ Seq := by
      ext ⟨i, j⟩
      simp only [Slt, Sgt, Seq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have htot : q₀ * q₀ = 2 * #Slt + q₀ := by
      have := congrArg Finset.card hu
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        hgt_eq, heq_card] at this
      omega
    have hsub : q₀ * q₀ = q₀ * (q₀ - 1) + q₀ := by
      calc q₀ * q₀ = q₀ * ((q₀ - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ q₀)]
        _ = q₀ * (q₀ - 1) + q₀ := by ring
    have h2 : 2 * #Slt = q₀ * (q₀ - 1) := by omega
    have hdiv := congrArg (· / 2) h2
    simpa [Nat.mul_div_cancel_left _ (by omega : 0 < 2)] using hdiv
  have hP_reg_card :
      #(P_U.filter (isRegPairing a c)) * (a.factorial) ^ (q₀ * (q₀ - 1) / 2) =
        (m.factorial) ^ q₀ := by
    have hrow : ∀ i : Fin q₀, ∑ j : Fin q₀, b_reg i j =
        #(Finset.univ.filter fun x : H' ↦ c x.1 = i) := by
      intro i
      rw [hcard_gcol i]
      have hsum : ∑ j : Fin q₀, b_reg i j = ∑ _j ∈ Finset.univ.erase i, a := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [b_reg, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hne]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, ha_mul]
    have hmat := card_pairingFinset_matrix_eq (fun x : H' ↦ c x.1) b_reg
      (fun i ↦ by simp [b_reg])
      (fun i j ↦ by by_cases h : i = j <;> simp [b_reg, h, eq_comm]) hrow
    have hprod_lt :
        (∏ p ∈ Finset.univ.filter (fun p : Fin q₀ × Fin q₀ ↦ p.1 < p.2),
          (b_reg p.1 p.2).factorial) = (a.factorial) ^ (q₀ * (q₀ - 1) / 2) := by
      have hcongr : ∀ p ∈ Finset.univ.filter (fun p : Fin q₀ × Fin q₀ ↦ p.1 < p.2),
          (b_reg p.1 p.2).factorial = a.factorial := fun p hp ↦ by
        simp [b_reg, ne_of_lt (Finset.mem_filter.mp hp).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hlt_card]
    have hprod_rhs :
        (∏ i : Fin q₀, (#(Finset.univ.filter fun x : H' ↦ c x.1 = i)).factorial) =
          (m.factorial) ^ q₀ := by
      simp_rw [hcard_gcol]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_lt, hprod_rhs] at hmat
    have hfilt :
        P_U.filter (isRegPairing a c) =
          (_root_.SimpleGraph.pairingFinset H').filter fun σ ↦
            ∀ u v : Fin q₀,
              #(Finset.univ.filter fun x : H' ↦ c x.1 = u ∧ c (σ x).1 = v) = b_reg u v := by
      ext σ; simp only [Finset.mem_filter, P_U, isRegPairing, b_reg]; exact Iff.rfl
    rwa [hfilt]
  have hreg_R : (#(P_U.filter (isRegPairing a c)) : ℝ) *
      (a.factorial : ℝ) ^ (q₀ * (q₀ - 1) / 2) = (m.factorial : ℝ) ^ q₀ := by
    exact_mod_cast hP_reg_card
  have hm_lo : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) :=
    config_pow_div_exp_le_factorial m
  have ha_hi : (a.factorial : ℝ) ≤ B * ((a : ℝ) / Real.exp 1) ^ a := by
    have ha_le_M' : a ≤ M' := by
      have h1 : a ≤ m := by rw [← ha_mul]; exact Nat.le_mul_of_pos_left a (by omega)
      have h2 : m ≤ M' := by
        dsimp only [m, M', n']; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact (factorial_le_exp_mul_succ_mul a).trans
      (mul_le_mul_of_nonneg_right (hB_bound a ha_le_M') (by positivity))
  have hPU_hi : (#P_U : ℝ) ≤ B * ((M' : ℝ) / Real.exp 1) ^ hM' := by
    have h := (card_pairingFinset_bounds hhM'_pos (hcard_H'.trans hM'_eq)).2
    rw [← hM'_eq] at h
    have hBM' : Real.exp 1 * (M' : ℝ) ≤ B := by
      have h1 : Real.exp 1 * (M' : ℝ) ≤ Real.exp 1 * ((M' : ℝ) + 1) := by
        nlinarith [Real.exp_pos 1]
      exact h1.trans (hB_bound M' le_rfl)
    exact h.trans (mul_le_mul_of_nonneg_right hBM' (by positivity))
  set E_q : ℕ := q₀ * (q₀ - 1) / 2
  have h2Eq : 2 * E_q = q₀ * (q₀ - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self q₀).two_dvd
  have hEq_a : E_q * a = hM' := by
    have h2 : 2 * (E_q * a) = 2 * hM' := by
      calc 2 * (E_q * a) = (2 * E_q) * a := by ring
        _ = q₀ * ((q₀ - 1) * a) := by rw [h2Eq]; ring
        _ = q₀ * m := by rw [ha_mul]
        _ = M' := by dsimp only [m, M', n']; ring
        _ = 2 * hM' := hM'_eq
    omega
  have hqm : q₀ * m = 2 * hM' := by
    calc q₀ * m = M' := by dsimp only [m, M', n']; ring
      _ = 2 * hM' := hM'_eq
  have hm_R : (m : ℝ) = (M' : ℝ) / (q₀ : ℝ) := by
    have : (q₀ : ℝ) * (m : ℝ) = (M' : ℝ) := by
      exact_mod_cast (show q₀ * m = M' by dsimp only [m, M', n']; ring)
    field_simp [hq₀_pos.ne']; linarith
  have hq1_pos : (0 : ℝ) < (q₀ : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    linarith
  have ha_R : (a : ℝ) = (M' : ℝ) / ((q₀ : ℝ) * ((q₀ : ℝ) - 1)) := by
    have h1 : ((q₀ : ℝ) - 1) * (a : ℝ) = (m : ℝ) := by
      have hcast : (((q₀ - 1) * a : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast ha_mul
      rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q₀), Nat.cast_one] at hcast
    rw [hm_R] at h1
    field_simp [hq₀_pos.ne', hq1_pos.ne'] at h1 ⊢
    linarith
  have hpow_identity :
      ((m : ℝ) / Real.exp 1) ^ (q₀ * m) =
        (((a : ℝ) / Real.exp 1) ^ (E_q * a) * ((M' : ℝ) / Real.exp 1) ^ hM') *
          (1 - 1 / (q₀ : ℝ)) ^ hM' := by
    rw [hqm, hEq_a, two_mul, pow_add, ← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    rw [hm_R, ha_R]
    field_simp [hq₀_pos.ne', hq1_pos.ne', (Real.exp_pos 1).ne']
  have hden_le :
      (a.factorial : ℝ) ^ E_q * (#P_U : ℝ) ≤
        B ^ (E_q + 1) *
          (((a : ℝ) / Real.exp 1) ^ (E_q * a) * ((M' : ℝ) / Real.exp 1) ^ hM') := by
    have h1 : (a.factorial : ℝ) ^ E_q ≤ B ^ E_q * ((a : ℝ) / Real.exp 1) ^ (E_q * a) := by
      calc (a.factorial : ℝ) ^ E_q
          ≤ (B * ((a : ℝ) / Real.exp 1) ^ a) ^ E_q :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) ha_hi E_q
        _ = B ^ E_q * ((a : ℝ) / Real.exp 1) ^ (E_q * a) := by
            rw [mul_pow, ← pow_mul, mul_comm a E_q]
    calc (a.factorial : ℝ) ^ E_q * (#P_U : ℝ)
        ≤ (B ^ E_q * ((a : ℝ) / Real.exp 1) ^ (E_q * a)) *
            (B * ((M' : ℝ) / Real.exp 1) ^ hM') :=
          mul_le_mul h1 hPU_hi (Nat.cast_nonneg _) (by positivity)
      _ = B ^ (E_q + 1) * (((a : ℝ) / Real.exp 1) ^ (E_q * a) *
            ((M' : ℝ) / Real.exp 1) ^ hM') := by
          rw [pow_succ]; ring
  have hnum_ge : ((m : ℝ) / Real.exp 1) ^ (q₀ * m) ≤ (m.factorial : ℝ) ^ q₀ := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm_lo q₀
  have h1q_pos : (0 : ℝ) < 1 - 1 / (q₀ : ℝ) := by
    have hlt : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 1 < q₀)
    have : 1 / (q₀ : ℝ) < 1 := (div_lt_one hq₀_pos).mpr hlt
    linarith
  have hmid : (B ^ (E_q + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM' *
      ((a.factorial : ℝ) ^ E_q * (#P_U : ℝ)) ≤ (m.factorial : ℝ) ^ q₀ := by
    calc (B ^ (E_q + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM' *
          ((a.factorial : ℝ) ^ E_q * (#P_U : ℝ))
        ≤ (B ^ (E_q + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM' *
            (B ^ (E_q + 1) * (((a : ℝ) / Real.exp 1) ^ (E_q * a) *
              ((M' : ℝ) / Real.exp 1) ^ hM')) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = ((m : ℝ) / Real.exp 1) ^ (q₀ * m) := by
          rw [hpow_identity]
          field_simp [(pow_pos hB_pos (E_q + 1)).ne']
      _ ≤ (m.factorial : ℝ) ^ q₀ := hnum_ge
  rw [← hreg_R] at hmid
  have hPU_pos_R : (0 : ℝ) < (#P_U : ℝ) := Nat.cast_pos.mpr hP_U_pos
  have hafac_pos : (0 : ℝ) < (a.factorial : ℝ) ^ E_q :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos a)) E_q
  rw [le_div_iff₀ hPU_pos_R]
  refine le_of_mul_le_mul_right ?_ hafac_pos
  linarith [show (B ^ (E_q + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM' * (#P_U : ℝ) *
        (a.factorial : ℝ) ^ E_q =
      (B ^ (E_q + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM' *
        ((a.factorial : ℝ) ^ E_q * (#P_U : ℝ)) by ring]

/-- Entropy-quadratic cancellation for a doubly-stochastic overlap matrix `s` on
`Fin q₀ × Fin q₀` with row sums `k₀`. -/
private theorem overlap_entropy_cancel
    {r q₀ k₀ hM' : ℕ}
    (hr : 1 ≤ r) (hq₀ : 4 ≤ q₀) (hk₀ : 1 ≤ k₀)
    (hM'_eq : q₀ * k₀ * r = 2 * hM')
    (hA1 : (r : ℝ) / ((q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) < (q₀ : ℝ))
    (hA2 : (r : ℝ) / (2 * (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) + 1 ≤
      Real.log (q₀ : ℝ))
    (s : Fin q₀ → Fin q₀ → Fin (k₀ + 1))
    (hs_row : ∀ i : Fin q₀, ∑ j : Fin q₀, (s i j).1 = k₀) :
    let n' : ℕ := q₀ * k₀
    let p : Fin q₀ → Fin q₀ → ℝ := fun i j ↦ ((s i j).1 : ℝ) / (n' : ℝ)
    Real.exp (-(n' : ℝ) *
        ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) *
      (1 - 2 / (q₀ : ℝ) + ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2) ^ hM' ≤
      (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := by
  dsimp only
  set n' : ℕ := q₀ * k₀
  set p : Fin q₀ → Fin q₀ → ℝ := fun i j ↦ ((s i j).1 : ℝ) / (n' : ℝ)
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
  have hn'_R : (n' : ℝ) = (q₀ : ℝ) * (k₀ : ℝ) := by exact_mod_cast rfl
  have hn'_pos_R : (0 : ℝ) < (n' : ℝ) := by rw [hn'_R]; positivity
  have h1q_pos : (0 : ℝ) < 1 - 1 / (q₀ : ℝ) := by
    have hlt : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 1 < q₀)
    have : 1 / (q₀ : ℝ) < 1 := (div_lt_one hq₀_pos).mpr hlt
    linarith
  set Δ : ℝ := ∑ i : Fin q₀, ∑ j : Fin q₀, ((p i j) ^ 2 - 1 / (q₀ : ℝ) ^ 4)
  have hS_decomp :
      1 - 2 / (q₀ : ℝ) + ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2 =
        (1 - 1 / (q₀ : ℝ)) ^ 2 * (1 + Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) := by
    have hsum_const :
        ∑ _i : Fin q₀, ∑ _j : Fin q₀, (1 / (q₀ : ℝ) ^ 4) = 1 / (q₀ : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hq₀_pos.ne']
    have hΔ_eq :
        Δ = (∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2) - 1 / (q₀ : ℝ) ^ 2 := by
      dsimp only [Δ]
      simp_rw [Finset.sum_sub_distrib, hsum_const]
    have h1q_sq_ne : (1 - 1 / (q₀ : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 h1q_pos.ne'
    rw [mul_add, mul_one, mul_div_cancel₀ _ h1q_sq_ne, hΔ_eq]
    ring
  rw [hS_decomp, mul_pow, ← pow_mul]
  have h1_ratio :
      Real.exp (-(n' : ℝ) *
        ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) *
        (1 + Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) ^ hM' ≤ 1 := by
    have h1u_pos : 0 < 1 + Δ / (1 - 1 / (q₀ : ℝ)) ^ 2 := by
      have hS_pos : 0 < 1 - 2 / (q₀ : ℝ) + ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2 := by
        have hsq_nn : 0 ≤ ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h2q : 2 / (q₀ : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hq₀_pos zero_lt_two]
          have : (4 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
          linarith
        linarith
      rw [hS_decomp] at hS_pos
      exact pos_of_mul_pos_right hS_pos (sq_nonneg _)
    have h1u_exp : (1 + Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) ^ hM' ≤
        Real.exp ((hM' : ℝ) * (Δ / (1 - 1 / (q₀ : ℝ)) ^ 2)) := by
      have hstep := Real.add_one_le_exp (Δ / (1 - 1 / (q₀ : ℝ)) ^ 2)
      calc (1 + Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) ^ hM'
          ≤ (Real.exp (Δ / (1 - 1 / (q₀ : ℝ)) ^ 2)) ^ hM' :=
            pow_le_pow_left₀ h1u_pos.le (by linarith) hM'
        _ = Real.exp ((hM' : ℝ) * (Δ / (1 - 1 / (q₀ : ℝ)) ^ 2)) :=
            (Real.exp_nat_mul _ _).symm
    calc Real.exp (-(n' : ℝ) *
          ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) *
          (1 + Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) ^ hM'
        ≤ Real.exp (-(n' : ℝ) *
          ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) *
          Real.exp ((hM' : ℝ) * (Δ / (1 - 1 / (q₀ : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1u_exp (Real.exp_pos _).le
      _ = Real.exp ((hM' : ℝ) * (Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) -
          (n' : ℝ) * ∑ i : Fin q₀, ∑ j : Fin q₀,
            p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr <| by
          set A : ℝ := (r : ℝ) / (2 * (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2)
          have hA_pos : 0 < A := by dsimp only [A]; positivity
          have h2A : 2 * A < (q₀ : ℝ) := by
            dsimp only [A]
            have hEq2 : 2 * ((r : ℝ) / (2 * (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2)) =
                (r : ℝ) / ((q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) := by
              field_simp [hq₀_pos.ne', h1q_pos.ne']
            rwa [hEq2]
          have hq2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ q₀)
          have hterm_ge : ∀ i j : Fin q₀,
              0 ≤ ((q₀ : ℝ) * p i j) * Real.log ((q₀ : ℝ) * ((q₀ : ℝ) * p i j)) -
                (1 - 2 * A / (q₀ : ℝ)) * ((q₀ : ℝ) * p i j - 1 / (q₀ : ℝ)) -
                A * (((q₀ : ℝ) * p i j) ^ 2 - 1 / (q₀ : ℝ) ^ 2) := by
            intro i j
            have hx0 : 0 ≤ (q₀ : ℝ) * p i j := by dsimp only [p]; positivity
            have hx1 : (q₀ : ℝ) * p i j ≤ 1 := by
              dsimp only [p]
              rw [hn'_R, mul_div_assoc', div_le_one (mul_pos hq₀_pos hk₀_pos)]
              have hle : ((s i j).1 : ℝ) ≤ (k₀ : ℝ) := by
                exact_mod_cast (Nat.lt_succ_iff.mp (s i j).2)
              nlinarith
            exact single_var_entropy_quad_nonneg hq2 hA_pos h2A hA2 hx0 hx1
          have hsum_ge : 0 ≤ ∑ i : Fin q₀, ∑ j : Fin q₀,
              (((q₀ : ℝ) * p i j) * Real.log ((q₀ : ℝ) * ((q₀ : ℝ) * p i j)) -
                (1 - 2 * A / (q₀ : ℝ)) * ((q₀ : ℝ) * p i j - 1 / (q₀ : ℝ)) -
                A * (((q₀ : ℝ) * p i j) ^ 2 - 1 / (q₀ : ℝ) ^ 2)) :=
            Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_ge i j
          have hlin_zero : ∑ i : Fin q₀, ∑ j : Fin q₀,
              ((q₀ : ℝ) * p i j - 1 / (q₀ : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hpi : ∑ j : Fin q₀, p i j = 1 / (q₀ : ℝ) := by
              dsimp only [p]
              rw [← Finset.sum_div, ← Nat.cast_sum, hs_row i, hn'_R]
              field_simp [hq₀_pos.ne', hk₀_pos.ne']
            rw [hpi]; field_simp [hq₀_pos.ne']; ring
          have hsum_ident :
              ((n' : ℝ) / (q₀ : ℝ)) * ∑ i : Fin q₀, ∑ j : Fin q₀,
                (((q₀ : ℝ) * p i j) * Real.log ((q₀ : ℝ) * ((q₀ : ℝ) * p i j)) -
                  (1 - 2 * A / (q₀ : ℝ)) * ((q₀ : ℝ) * p i j - 1 / (q₀ : ℝ)) -
                  A * (((q₀ : ℝ) * p i j) ^ 2 - 1 / (q₀ : ℝ) ^ 2)) =
              (n' : ℝ) * ∑ i : Fin q₀, ∑ j : Fin q₀,
                  p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j) -
                (hM' : ℝ) * (Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) := by
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hlin_zero, mul_zero,
              sub_zero]
            have hterm1 : ∑ i : Fin q₀, ∑ j : Fin q₀,
                ((q₀ : ℝ) * p i j) * Real.log ((q₀ : ℝ) * ((q₀ : ℝ) * p i j)) =
                (q₀ : ℝ) * ∑ i : Fin q₀, ∑ j : Fin q₀,
                  p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [show (q₀ : ℝ) * ((q₀ : ℝ) * p i j) = (q₀ : ℝ) ^ 2 * p i j by ring]
              ring
            have hterm2 : ∑ i : Fin q₀, ∑ j : Fin q₀,
                (((q₀ : ℝ) * p i j) ^ 2 - 1 / (q₀ : ℝ) ^ 2) = (q₀ : ℝ) ^ 2 * Δ := by
              dsimp only [Δ]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by field_simp [hq₀_pos.ne']
            rw [hterm1, hterm2]
            have hhM'_R : (hM' : ℝ) = (n' : ℝ) * (r : ℝ) / 2 := by
              have : 2 * (hM' : ℝ) = (n' : ℝ) * (r : ℝ) := by exact_mod_cast hM'_eq.symm
              linarith
            rw [hhM'_R]
            dsimp only [A]
            field_simp [hq₀_pos.ne', h1q_pos.ne']
          have hnonneg : 0 ≤ (n' : ℝ) * ∑ i : Fin q₀, ∑ j : Fin q₀,
              p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j) -
              (hM' : ℝ) * (Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) := by
            rw [← hsum_ident]
            exact mul_nonneg (div_nonneg hn'_pos_R.le hq₀_pos.le) hsum_ge
          linarith
      _ = 1 := Real.exp_zero
  calc Real.exp (-(n' : ℝ) *
        ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) *
        ((1 - 1 / (q₀ : ℝ)) ^ (2 * hM') * (1 + Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) ^ hM')
      = (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') *
          (Real.exp (-(n' : ℝ) *
            ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) *
            (1 + Δ / (1 - 1 / (q₀ : ℝ)) ^ 2) ^ hM') := by ring
    _ ≤ (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') * 1 :=
        mul_le_mul_of_nonneg_left h1_ratio (by positivity)
    _ = (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := mul_one _

/-- Stirling upper bound on the fraction of balanced colorings `c₂` having overlap matrix `s`
with a fixed balanced coloring `c₁`. -/
private theorem overlap_fiber_ratio_upper
    {q₀ k₀ Ncol BalCard : ℕ} {B : ℝ}
    (hq₀ : 4 ≤ q₀) (hk₀ : 1 ≤ k₀) (hB_pos : 0 < B)
    (hB_k₀ : Real.exp 1 * ((k₀ : ℝ) + 1) ≤ B)
    (hBal_pos : 0 < BalCard)
    (hBal_mul : BalCard * (k₀.factorial) ^ q₀ = (q₀ * k₀).factorial)
    (s : Fin q₀ → Fin q₀ → Fin (k₀ + 1))
    (hs_row : ∀ i : Fin q₀, ∑ j : Fin q₀, (s i j).1 = k₀)
    (hNcol_eq : Ncol * (∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1).factorial) =
      (k₀.factorial) ^ q₀) :
    let n' : ℕ := q₀ * k₀
    let p : Fin q₀ → Fin q₀ → ℝ := fun i j ↦ ((s i j).1 : ℝ) / (n' : ℝ)
    (Ncol : ℝ) / (BalCard : ℝ) ≤
      B ^ (2 * q₀) * Real.exp (-(n' : ℝ) *
        ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) := by
  dsimp only
  set n' : ℕ := q₀ * k₀
  set p : Fin q₀ → Fin q₀ → ℝ := fun i j ↦ ((s i j).1 : ℝ) / (n' : ℝ)
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
  have hn'_R : (n' : ℝ) = (q₀ : ℝ) * (k₀ : ℝ) := by exact_mod_cast rfl
  have hn'_pos_R : (0 : ℝ) < (n' : ℝ) := by rw [hn'_R]; positivity
  have hN_R : (Ncol : ℝ) * (∏ i : Fin q₀, ∏ j : Fin q₀, (((s i j).1).factorial : ℝ)) =
      (k₀.factorial : ℝ) ^ q₀ := by
    have := congrArg (Nat.cast (R := ℝ)) hNcol_eq
    simpa [Nat.cast_prod] using this
  have hBal_R : (BalCard : ℝ) * (k₀.factorial : ℝ) ^ q₀ = (n'.factorial : ℝ) := by
    exact_mod_cast hBal_mul
  have hprod_s_pos : 0 < ∏ i : Fin q₀, ∏ j : Fin q₀, (((s i j).1).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hBal_pos_R : (0 : ℝ) < (BalCard : ℝ) := Nat.cast_pos.mpr hBal_pos
  have hratio_eq : (Ncol : ℝ) / (BalCard : ℝ) =
      ((k₀.factorial : ℝ) ^ (2 * q₀)) /
        ((n'.factorial : ℝ) *
          ∏ i : Fin q₀, ∏ j : Fin q₀, (((s i j).1).factorial : ℝ)) := by
    have hkfac_pos : (0 : ℝ) < (k₀.factorial : ℝ) ^ q₀ :=
      pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k₀)) q₀
    rw [two_mul, pow_add, ← hBal_R, ← hN_R]
    field_simp [hBal_pos_R.ne', hkfac_pos.ne', hprod_s_pos.ne']
  rw [hratio_eq]
  have hk_hi : (k₀.factorial : ℝ) ^ (2 * q₀) ≤
      B ^ (2 * q₀) * ((k₀ : ℝ) / Real.exp 1) ^ (2 * n') := by
    have h1 : (k₀.factorial : ℝ) ≤ B * ((k₀ : ℝ) / Real.exp 1) ^ k₀ :=
      (factorial_le_exp_mul_succ_mul k₀).trans
        (mul_le_mul_of_nonneg_right hB_k₀ (by positivity))
    calc (k₀.factorial : ℝ) ^ (2 * q₀)
        ≤ (B * ((k₀ : ℝ) / Real.exp 1) ^ k₀) ^ (2 * q₀) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (2 * q₀)
      _ = B ^ (2 * q₀) * ((k₀ : ℝ) / Real.exp 1) ^ (2 * n') := by
          rw [mul_pow, ← pow_mul]; congr 2; dsimp only [n']; ring
  have hs_sum : ∑ i : Fin q₀, ∑ j : Fin q₀, (s i j).1 = n' := by
    simp_rw [hs_row]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hs_lo :
      (Real.exp 1) ^ (-((n' : ℝ))) *
        ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1 ≤
      ∏ i : Fin q₀, ∏ j : Fin q₀, (((s i j).1).factorial : ℝ) := by
    have hprod_div :
        ∏ i : Fin q₀, ∏ j : Fin q₀, (((s i j).1 : ℝ) / Real.exp 1) ^ (s i j).1 =
          (Real.exp 1) ^ (-((n' : ℝ))) *
            ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1 := by
      have hinner : ∀ i : Fin q₀,
          ∏ j : Fin q₀, (((s i j).1 : ℝ) / Real.exp 1) ^ (s i j).1 =
            (∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1) / (Real.exp 1) ^ k₀ := fun i ↦ by
        simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hs_row i]
      simp_rw [hinner, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, mul_comm k₀ q₀]
      rw [Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_natCast, inv_mul_eq_div]
    rw [← hprod_div]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun j _ ↦ config_pow_div_exp_le_factorial _
  have hn'_lo : ((n' : ℝ) / Real.exp 1) ^ n' ≤ (n'.factorial : ℝ) :=
    config_pow_div_exp_le_factorial n'
  have hprod_s_pow_pos :
      0 < ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1 :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ by
      rcases Nat.eq_zero_or_pos (s i j).1 with h0 | hp
      · simp [h0]
      · exact pow_pos (Nat.cast_pos.mpr hp) _
  have hmain_eq :
      ((k₀ : ℝ) / Real.exp 1) ^ (2 * n') /
        (((n' : ℝ) / Real.exp 1) ^ n' *
          ((Real.exp 1) ^ (-((n' : ℝ))) *
            ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1)) =
      Real.exp (-(n' : ℝ) *
        ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) := by
    have hlhs_pos : 0 < ((k₀ : ℝ) / Real.exp 1) ^ (2 * n') /
        (((n' : ℝ) / Real.exp 1) ^ n' *
          ((Real.exp 1) ^ (-((n' : ℝ))) *
            ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1)) := by positivity
    rw [← Real.log_injOn_pos.eq_iff hlhs_pos (Real.exp_pos _), Real.log_exp]
    have hsimp :
        ((k₀ : ℝ) / Real.exp 1) ^ (2 * n') /
          (((n' : ℝ) / Real.exp 1) ^ n' *
            ((Real.exp 1) ^ (-((n' : ℝ))) *
              ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1)) =
        ((k₀ : ℝ) ^ (2 * n')) /
          ((n' : ℝ) ^ n' *
            ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1) := by
      rw [div_pow, div_pow, Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_natCast,
        two_mul, pow_add (Real.exp 1) n' n']
      field_simp [(Real.exp_pos 1).ne', hn'_pos_R.ne', hprod_s_pow_pos.ne']
    rw [hsimp, Real.log_div (pow_pos hk₀_pos _).ne'
        (mul_pos (pow_pos hn'_pos_R _) hprod_s_pow_pos).ne',
      Real.log_mul (pow_pos hn'_pos_R _).ne' hprod_s_pow_pos.ne',
      Real.log_pow, Real.log_pow, Real.log_prod fun i _ ↦ (Finset.prod_pos fun j _ ↦ by
        rcases Nat.eq_zero_or_pos (s i j).1 with h0 | hp
        · simp [h0]
        · exact pow_pos (Nat.cast_pos.mpr hp) _).ne']
    have hinner_log : ∀ i : Fin q₀,
        Real.log (∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1) =
          ∑ j : Fin q₀, ((s i j).1 : ℝ) * Real.log ((s i j).1 : ℝ) := fun i ↦ by
      rw [Real.log_prod fun j _ ↦ by
        rcases Nat.eq_zero_or_pos (s i j).1 with h0 | hp
        · simp [h0]
        · exact (pow_pos (Nat.cast_pos.mpr hp) _).ne']
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_pow]
    simp_rw [hinner_log]
    have hrhs_expand :
        -(n' : ℝ) *
            ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j) =
          2 * (n' : ℝ) * Real.log (k₀ : ℝ) - (n' : ℝ) * Real.log (n' : ℝ) -
            ∑ i : Fin q₀, ∑ j : Fin q₀, ((s i j).1 : ℝ) * Real.log ((s i j).1 : ℝ) := by
      have hterm : ∀ i j : Fin q₀,
          (n' : ℝ) * (p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) =
            ((s i j).1 : ℝ) * Real.log ((s i j).1 : ℝ) +
              ((s i j).1 : ℝ) * (2 * Real.log (q₀ : ℝ) - Real.log (n' : ℝ)) := by
        intro i j
        rcases Nat.eq_zero_or_pos (s i j).1 with h0 | hp
        · simp [p, h0]
        · have hs_pos : (0 : ℝ) < ((s i j).1 : ℝ) := Nat.cast_pos.mpr hp
          dsimp only [p]
          rw [mul_div_assoc',
            Real.log_div (mul_pos (pow_pos hq₀_pos 2) hs_pos).ne' hn'_pos_R.ne',
            Real.log_mul (pow_pos hq₀_pos 2).ne' hs_pos.ne', Real.log_pow]
          field_simp [hn'_pos_R.ne']; ring
      rw [neg_mul, Finset.mul_sum]
      have hsum_all :
          ∑ i : Fin q₀, (n' : ℝ) *
              ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j) =
            (∑ i : Fin q₀, ∑ j : Fin q₀, ((s i j).1 : ℝ) * Real.log ((s i j).1 : ℝ)) +
              (n' : ℝ) * (2 * Real.log (q₀ : ℝ) - Real.log (n' : ℝ)) := by
        simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        have : (∑ i : Fin q₀, ∑ j : Fin q₀, ((s i j).1 : ℝ)) = (n' : ℝ) := by
          exact_mod_cast hs_sum
        rw [this]
      rw [hsum_all]
      have hlog_n' : Real.log (n' : ℝ) = Real.log (q₀ : ℝ) + Real.log (k₀ : ℝ) := by
        rw [hn'_R, Real.log_mul hq₀_pos.ne' hk₀_pos.ne']
      rw [hlog_n']; ring
    rw [hrhs_expand]; push_cast; ring
  have hden_ge :
      ((n' : ℝ) / Real.exp 1) ^ n' *
        ((Real.exp 1) ^ (-((n' : ℝ))) *
          ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1) ≤
      (n'.factorial : ℝ) * ∏ i : Fin q₀, ∏ j : Fin q₀, (((s i j).1).factorial : ℝ) :=
    mul_le_mul hn'_lo hs_lo (by positivity) (Nat.cast_nonneg _)
  calc ((k₀.factorial : ℝ) ^ (2 * q₀)) /
        ((n'.factorial : ℝ) * ∏ i : Fin q₀, ∏ j : Fin q₀, (((s i j).1).factorial : ℝ))
      ≤ (B ^ (2 * q₀) * ((k₀ : ℝ) / Real.exp 1) ^ (2 * n')) /
        (((n' : ℝ) / Real.exp 1) ^ n' *
          ((Real.exp 1) ^ (-((n' : ℝ))) *
            ∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1 : ℝ) ^ (s i j).1)) :=
        div_le_div₀ (by positivity) hk_hi (by positivity) hden_ge
    _ = B ^ (2 * q₀) * Real.exp (-(n' : ℝ) *
          ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) := by
        rw [mul_div_assoc, hmain_eq]

/-- Row sum bound for the second moment of balanced regular pairings on `H'`. -/
private theorem row_overlap_sum_upper
    {U₀ : Type*} [Fintype U₀] [DecidableEq U₀]
    {r q₀ k₀ a hM' : ℕ} {B : ℝ}
    (hr : 1 ≤ r) (hq₀ : 4 ≤ q₀) (hk₀ : 1 ≤ k₀)
    (hU₀ : Fintype.card U₀ = q₀ * k₀)
    (hM'_eq : q₀ * k₀ * r = 2 * hM')
    (hB_pos : 0 < B)
    (hB_M' : ((q₀ * k₀ * r + 1 : ℕ) : ℝ) ≤ B)
    (hB_bound : ∀ x : ℕ, x ≤ q₀ * k₀ * r → Real.exp 1 * ((x : ℝ) + 1) ≤ B)
    (hA1 : (r : ℝ) / ((q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) < (q₀ : ℝ))
    (hA2 : (r : ℝ) / (2 * (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) + 1 ≤
      Real.log (q₀ : ℝ))
    {c₁ : U₀ → Fin q₀}
    (hc₁ : ∀ i : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c₁ v = i) = k₀) :
    let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
    let P_U := _root_.SimpleGraph.pairingFinset H'
    let Bal : Finset (U₀ → Fin q₀) := Finset.univ.filter fun c : U₀ → Fin q₀ ↦
      ∀ i : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c v = i) = k₀
    ∑ c₂ ∈ Bal,
        (#(P_U.filter (isRegPairing a c₁) ∩ P_U.filter (isRegPairing a c₂)) : ℝ) /
          (#P_U : ℝ) ≤
      (#Bal : ℝ) * B ^ (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) *
        (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := by
  dsimp only
  set n' : ℕ := q₀ * k₀
  set M' : ℕ := n' * r
  let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
  let P_U := _root_.SimpleGraph.pairingFinset H'
  let Bal : Finset (U₀ → Fin q₀) := Finset.univ.filter fun c : U₀ → Fin q₀ ↦
    ∀ i : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c v = i) = k₀
  let P_reg (c : U₀ → Fin q₀) : Finset (Equiv.Perm H') := P_U.filter (isRegPairing a c)
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hBal_card_mul : #Bal * (k₀.factorial) ^ q₀ = n'.factorial := by
    have hsum : ∑ _i : Fin q₀, k₀ = Fintype.card U₀ := by simp [hU₀, n']
    have h := card_fun_fiber_eq (α := U₀) (fun _ : Fin q₀ ↦ k₀) hsum
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hU₀] at h
    convert h using 2
    congr 1; ext f; simp [Bal]
  have hBal_pos : 0 < #Bal := by
    by_contra h0
    have hze : #Bal = 0 := by omega
    rw [hze, zero_mul] at hBal_card_mul
    exact (Nat.factorial_pos n').ne' hBal_card_mul.symm
  have hpair_upper : ∀ c₂ ∈ Bal,
      let p : Fin q₀ → Fin q₀ → ℝ := fun i j ↦
        (#(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j) : ℝ) / (n' : ℝ)
      (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ) ≤
        B ^ (q₀ ^ 4 + q₀ ^ 2 + 1) *
          (1 - 2 / (q₀ : ℝ) + ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2) ^ hM' := by
    intro c₂ hc₂
    dsimp only
    have hup := pair_proper_inter_card_upper hr hq₀ hk₀ hU₀ hM'_eq hB_pos hB_M' hB_bound
      hc₁ (Finset.mem_filter.mp hc₂).2
    dsimp only at hup
    have hsub : P_reg c₁ ∩ P_reg c₂ ⊆
        P_U.filter fun σ ↦
          ∀ x : H', c₁ x.1 ≠ c₁ (σ x).1 ∧ c₂ x.1 ≠ c₂ (σ x).1 := by
      intro σ hσ
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hσ
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, fun x ↦ ⟨?_, ?_⟩⟩
      · intro hEq
        have hpos : 0 < #(Finset.univ.filter fun y : H' ↦
            c₁ y.1 = c₁ x.1 ∧ c₁ (σ y).1 = c₁ x.1) :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hEq.symm⟩⟩
        rw [(Finset.mem_filter.mp h1).2 (c₁ x.1) (c₁ x.1)] at hpos
        simp at hpos
      · intro hEq
        have hpos : 0 < #(Finset.univ.filter fun y : H' ↦
            c₂ y.1 = c₂ x.1 ∧ c₂ (σ y).1 = c₂ x.1) :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hEq.symm⟩⟩
        rw [(Finset.mem_filter.mp h2).2 (c₂ x.1) (c₂ x.1)] at hpos
        simp at hpos
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (Nat.cast_nonneg _)).trans ?_
    simpa [n'] using hup
  let ValidS : Finset (Fin q₀ → Fin q₀ → Fin (k₀ + 1)) :=
    Finset.univ.filter fun s ↦
      (∀ i : Fin q₀, ∑ j : Fin q₀, (s i j).1 = k₀) ∧
      (∀ j : Fin q₀, ∑ i : Fin q₀, (s i j).1 = k₀)
  let ovOf : (U₀ → Fin q₀) → Fin q₀ → Fin q₀ → Fin (k₀ + 1) := fun c₂ i j ↦
    ⟨#(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j),
      Nat.lt_succ_of_le <| by
        calc #(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j)
            ≤ #(Finset.univ.filter fun v : U₀ ↦ c₁ v = i) :=
              Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
          _ = k₀ := hc₁ i⟩
  have hov_valid : ∀ c₂ ∈ Bal, ovOf c₂ ∈ ValidS := by
    intro c₂ hc₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [ovOf]
      rw [← hc₁ i]
      have := Finset.card_eq_sum_card_fiberwise (f := c₂)
        (s := Finset.univ.filter fun v : U₀ ↦ c₁ v = i) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [this]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext v; simp [Finset.mem_filter]
    · dsimp only [ovOf]
      rw [← (Finset.mem_filter.mp hc₂).2 j]
      have := Finset.card_eq_sum_card_fiberwise (f := c₁)
        (s := Finset.univ.filter fun v : U₀ ↦ c₂ v = j) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [this]
      exact Finset.sum_congr rfl fun i _ ↦ by
        congr 1; ext v; simp [Finset.mem_filter, and_comm]
  have hNcol_eq : ∀ s ∈ ValidS,
      #(Bal.filter fun c₂ ↦ ovOf c₂ = s) *
        (∏ i : Fin q₀, ∏ j : Fin q₀, ((s i j).1).factorial) =
      (k₀.factorial) ^ q₀ := by
    intro s hs
    obtain ⟨_, hs_row, hs_col⟩ := Finset.mem_filter.mp hs
    let Vi : Fin q₀ → Type _ := fun i ↦ {v : U₀ // c₁ v = i}
    let Fi : ∀ i : Fin q₀, Finset (Vi i → Fin q₀) := fun i ↦
      Finset.univ.filter fun f : Vi i → Fin q₀ ↦
        ∀ j : Fin q₀, #(Finset.univ.filter fun x : Vi i ↦ f x = j) = (s i j).1
    have hbij : (Bal.filter fun c₂ ↦ ovOf c₂ = s) ≃ (∀ i : Fin q₀, Fi i) :=
      { toFun := fun ⟨c₂, hc₂⟩ i ↦
          ⟨fun v ↦ c₂ v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
            have hEq : (ovOf c₂ i j).1 = (s i j).1 :=
              congrArg (fun f ↦ (f i j).1) (Finset.mem_filter.mp hc₂).2
            rw [← hEq]
            refine Finset.card_bij (fun x _ ↦ x.1)
              (fun x hx ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2.1⟩,
                Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩, rfl⟩)⟩⟩
        invFun := fun f ↦
          let c₂ : U₀ → Fin q₀ := fun v ↦ (f (c₁ v)).1 ⟨v, rfl⟩
          have hov_ij : ∀ i j : Fin q₀,
              #(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j) = (s i j).1 := by
            intro i j
            rw [← (Finset.mem_filter.mp (f i).2).2 j]
            refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2.1⟩)
              (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h1 := (Finset.mem_filter.mp hv).2.1
                have h2 := (Finset.mem_filter.mp hv).2.2
                dsimp only [c₂] at h2; subst h1; exact h2⟩)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun x hx ↦ by
                rcases x with ⟨v, hv⟩
                refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, ?_⟩, rfl⟩
                dsimp only [c₂]; subst hv; exact (Finset.mem_filter.mp hx).2)
          have hc₂_bal : c₂ ∈ Bal :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
              have := Finset.card_eq_sum_card_fiberwise (f := c₁)
                (s := Finset.univ.filter fun v : U₀ ↦ c₂ v = j) (t := Finset.univ)
                (fun _ _ ↦ Finset.mem_univ _)
              rw [this, ← hs_col j]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← hov_ij i j]; congr 1; ext v; simp [Finset.mem_filter, and_comm]⟩
          ⟨c₂, Finset.mem_filter.mpr
            ⟨hc₂_bal, funext fun i ↦ funext fun j ↦ Fin.ext (hov_ij i j)⟩⟩
        left_inv := fun ⟨c₂, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
        right_inv := fun f ↦ funext fun i ↦
          Subtype.ext (funext fun ⟨v, hv⟩ ↦ by subst hv; rfl) }
    have hcard_prod : #(Bal.filter fun c₂ ↦ ovOf c₂ = s) = ∏ i : Fin q₀, #(Fi i) := by
      rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_pi]
      simp_rw [Fintype.card_coe]
    rw [hcard_prod, ← Finset.prod_mul_distrib]
    have hprod_k : (k₀.factorial) ^ q₀ = ∏ _i : Fin q₀, k₀.factorial := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_k]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcard_Vi : Fintype.card (Vi i) = k₀ := by
      rw [Fintype.card_subtype]; exact hc₁ i
    have h := card_fun_fiber_eq (α := Vi i) (fun j ↦ (s i j).1)
      (by rw [hcard_Vi]; exact hs_row i)
    rw [hcard_Vi] at h
    convert h using 2
    congr 1; ext f; simp [Fi]
  have hk₀_le_M' : k₀ ≤ M' := by
    have h1 : k₀ ≤ n' := Nat.le_mul_of_pos_left k₀ (by omega)
    have h2 : n' ≤ M' := Nat.le_mul_of_pos_right n' hr
    omega
  have hs_term : ∀ s ∈ ValidS,
      ∑ c₂ ∈ Bal.filter (fun c₂ ↦ ovOf c₂ = s),
          (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ) ≤
        (#Bal : ℝ) * B ^ (q₀ ^ 4 + q₀ ^ 2 + 2 * q₀ + 1) *
          (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := by
    intro s hs
    obtain ⟨_, hs_row, _⟩ := Finset.mem_filter.mp hs
    set p : Fin q₀ → Fin q₀ → ℝ := fun i j ↦ ((s i j).1 : ℝ) / (n' : ℝ)
    set S_val : ℝ := 1 - 2 / (q₀ : ℝ) + ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2
    have hS_term_le : ∀ c₂ ∈ Bal.filter (fun c₂ ↦ ovOf c₂ = s),
        (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ) ≤
          B ^ (q₀ ^ 4 + q₀ ^ 2 + 1) * S_val ^ hM' := by
      intro c₂ hc₂
      have hc₂_bal := (Finset.mem_filter.mp hc₂).1
      have hov_eq := (Finset.mem_filter.mp hc₂).2
      have hp_match : ∀ i j : Fin q₀,
          (#(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j) : ℝ) / (n' : ℝ) =
            p i j := by
        intro i j
        have hEq : (ovOf c₂ i j).1 = (s i j).1 := congrArg (fun f ↦ (f i j).1) hov_eq
        dsimp only [p, ovOf] at hEq ⊢; rw [hEq]
      simpa only [hp_match, S_val] using hpair_upper c₂ hc₂_bal
    have hNcol_ratio := overlap_fiber_ratio_upper hq₀ hk₀ hB_pos
      (hB_bound k₀ hk₀_le_M') hBal_pos hBal_card_mul s hs_row (hNcol_eq s hs)
    have hexp_cancel := overlap_entropy_cancel hr hq₀ hk₀ hM'_eq hA1 hA2 s hs_row
    dsimp only at hNcol_ratio hexp_cancel
    have hBal_pos_R : (0 : ℝ) < (#Bal : ℝ) := Nat.cast_pos.mpr hBal_pos
    have hNcol_mul : (#(Bal.filter fun c₂ ↦ ovOf c₂ = s) : ℝ) ≤
        (#Bal : ℝ) * (B ^ (2 * q₀) * Real.exp (-(n' : ℝ) *
          ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j))) :=
      (div_le_iff₀ hBal_pos_R).mp hNcol_ratio |>.trans_eq (mul_comm _ _)
    have hS_nn : 0 ≤ S_val := by
      have hsq_nn : 0 ≤ ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2q : 2 / (q₀ : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hq₀_pos zero_lt_two]
        have : (4 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
        linarith
      dsimp only [S_val]; linarith
    calc ∑ c₂ ∈ Bal.filter (fun c₂ ↦ ovOf c₂ = s),
          (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ)
        ≤ ∑ _c₂ ∈ Bal.filter (fun c₂ ↦ ovOf c₂ = s),
            (B ^ (q₀ ^ 4 + q₀ ^ 2 + 1) * S_val ^ hM') :=
          Finset.sum_le_sum hS_term_le
      _ = (#(Bal.filter fun c₂ ↦ ovOf c₂ = s) : ℝ) *
            (B ^ (q₀ ^ 4 + q₀ ^ 2 + 1) * S_val ^ hM') := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (#Bal : ℝ) * (B ^ (2 * q₀) * Real.exp (-(n' : ℝ) *
            ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j))) *
            (B ^ (q₀ ^ 4 + q₀ ^ 2 + 1) * S_val ^ hM') :=
          mul_le_mul_of_nonneg_right hNcol_mul
            (mul_nonneg (pow_nonneg hB_pos.le _) (pow_nonneg hS_nn _))
      _ = (#Bal : ℝ) * B ^ (q₀ ^ 4 + q₀ ^ 2 + 2 * q₀ + 1) *
            (Real.exp (-(n' : ℝ) *
              ∑ i : Fin q₀, ∑ j : Fin q₀, p i j * Real.log ((q₀ : ℝ) ^ 2 * p i j)) *
              S_val ^ hM') := by
          have hpow : B ^ (2 * q₀) * B ^ (q₀ ^ 4 + q₀ ^ 2 + 1) =
              B ^ (q₀ ^ 4 + q₀ ^ 2 + 2 * q₀ + 1) := by rw [← pow_add]; congr 1; ring
          rw [← hpow]; ring
      _ ≤ (#Bal : ℝ) * B ^ (q₀ ^ 4 + q₀ ^ 2 + 2 * q₀ + 1) *
            (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') :=
          mul_le_mul_of_nonneg_left hexp_cancel (by positivity)
  have hValidS_card : (#ValidS : ℝ) ≤ B ^ (q₀ ^ 2) := by
    have hle : #ValidS ≤ (k₀ + 1) ^ (q₀ ^ 2) := by
      calc #ValidS ≤ #(Finset.univ : Finset (Fin q₀ → Fin q₀ → Fin (k₀ + 1))) :=
            Finset.card_filter_le _ _
        _ = (k₀ + 1) ^ (q₀ ^ 2) := by
            simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            rw [← pow_mul, sq]
    have hkB : ((k₀ + 1 : ℕ) : ℝ) ≤ B := by
      have hle' : k₀ + 1 ≤ M' + 1 := by omega
      have hR : ((k₀ + 1 : ℕ) : ℝ) ≤ ((M' + 1 : ℕ) : ℝ) := by exact_mod_cast hle'
      exact hR.trans hB_M'
    calc (#ValidS : ℝ) ≤ (((k₀ + 1 : ℕ) : ℝ)) ^ (q₀ ^ 2) := by exact_mod_cast hle
      _ ≤ B ^ (q₀ ^ 2) := pow_le_pow_left₀ (by positivity) hkB _
  have hpart : ∑ c₂ ∈ Bal, (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ) =
      ∑ s ∈ ValidS, ∑ c₂ ∈ Bal.filter (fun c₂ ↦ ovOf c₂ = s),
        (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (fun c₂ hc₂ ↦ hov_valid c₂ hc₂) _).symm
  have h1q_pos : (0 : ℝ) < 1 - 1 / (q₀ : ℝ) := by
    have hlt : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 1 < q₀)
    have : 1 / (q₀ : ℝ) < 1 := (div_lt_one hq₀_pos).mpr hlt
    linarith
  rw [hpart]
  calc ∑ s ∈ ValidS, ∑ c₂ ∈ Bal.filter (fun c₂ ↦ ovOf c₂ = s),
          (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ)
      ≤ ∑ _s ∈ ValidS, ((#Bal : ℝ) * B ^ (q₀ ^ 4 + q₀ ^ 2 + 2 * q₀ + 1) *
          (1 - 1 / (q₀ : ℝ)) ^ (2 * hM')) := Finset.sum_le_sum hs_term
    _ = (#ValidS : ℝ) * ((#Bal : ℝ) * B ^ (q₀ ^ 4 + q₀ ^ 2 + 2 * q₀ + 1) *
          (1 - 1 / (q₀ : ℝ)) ^ (2 * hM')) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B ^ (q₀ ^ 2) * ((#Bal : ℝ) * B ^ (q₀ ^ 4 + q₀ ^ 2 + 2 * q₀ + 1) *
          (1 - 1 / (q₀ : ℝ)) ^ (2 * hM')) :=
        mul_le_mul_of_nonneg_right hValidS_card (by positivity)
    _ = (#Bal : ℝ) * B ^ (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) *
          (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := by
        have hpow : B ^ (q₀ ^ 2) * B ^ (q₀ ^ 4 + q₀ ^ 2 + 2 * q₀ + 1) =
            B ^ (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) := by rw [← pow_add]; congr 1; ring
        rw [← hpow]; ring

/-- Paley--Zygmund lower bound on the fraction of pairings on `H' = HalfEdge (fun _ : U₀ ↦ r)`
producing a `q₀`-colorable graph. -/
private theorem uniform_pairing_colorable_lower
    {U₀ : Type*} [Fintype U₀] [DecidableEq U₀]
    {r q₀ k₀ a hM' : ℕ} {B : ℝ}
    (hr : 1 ≤ r) (hq₀ : 4 ≤ q₀) (hk₀ : 1 ≤ k₀)
    (hU₀ : Fintype.card U₀ = q₀ * k₀)
    (hM'_eq : q₀ * k₀ * r = 2 * hM')
    (ha_mul : (q₀ - 1) * a = k₀ * r)
    (hB_ge1 : (1 : ℝ) ≤ B)
    (hB_M' : ((q₀ * k₀ * r + 1 : ℕ) : ℝ) ≤ B)
    (hB_bound : ∀ x : ℕ, x ≤ q₀ * k₀ * r → Real.exp 1 * ((x : ℝ) + 1) ≤ B)
    (hA1 : (r : ℝ) / ((q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) < (q₀ : ℝ))
    (hA2 : (r : ℝ) / (2 * (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) + 1 ≤
      Real.log (q₀ : ℝ))
    (P_U_col : Finset (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r))))
    (hsub_col : P_U_col ⊆ _root_.SimpleGraph.pairingFinset
      (_root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)))
    (hmem_col : ∀ σ ∈ _root_.SimpleGraph.pairingFinset
      (_root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)),
      (_root_.SimpleGraph.pairingToSimpleGraph σ).Colorable q₀ → σ ∈ P_U_col) :
    let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
    let P_U := _root_.SimpleGraph.pairingFinset H'
    (B ^ (2 * q₀ ^ 4))⁻¹ ≤ (#P_U_col : ℝ) / (#P_U : ℝ) := by
  dsimp only
  set n' : ℕ := q₀ * k₀
  let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
  let P_U := _root_.SimpleGraph.pairingFinset H'
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hB_pos : 0 < B := by linarith
  have h1q_pos : (0 : ℝ) < 1 - 1 / (q₀ : ℝ) := by
    have hlt : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 1 < q₀)
    have : 1 / (q₀ : ℝ) < 1 := (div_lt_one hq₀_pos).mpr hlt
    linarith
  let Bal : Finset (U₀ → Fin q₀) := Finset.univ.filter fun c : U₀ → Fin q₀ ↦
    ∀ i : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c v = i) = k₀
  have hBal_card_mul : #Bal * (k₀.factorial) ^ q₀ = n'.factorial := by
    have hsum : ∑ _i : Fin q₀, k₀ = Fintype.card U₀ := by simp [hU₀, n']
    have h := card_fun_fiber_eq (α := U₀) (fun _ : Fin q₀ ↦ k₀) hsum
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hU₀] at h
    convert h using 2
    congr 1; ext f; simp [Bal]
  have hBal_pos : 0 < #Bal := by
    by_contra h0
    have hze : #Bal = 0 := by omega
    rw [hze, zero_mul] at hBal_card_mul
    exact (Nat.factorial_pos n').ne' hBal_card_mul.symm
  let P_reg (c : U₀ → Fin q₀) : Finset (Equiv.Perm H') := P_U.filter (isRegPairing a c)
  have hp_reg_lower : ∀ c ∈ Bal,
      (B ^ (q₀ * (q₀ - 1) / 2 + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM' ≤
        (#(P_reg c) : ℝ) / (#P_U : ℝ) := fun c hc ↦
    reg_pairing_card_lower hr hq₀ hk₀ hU₀ hM'_eq ha_mul hB_pos hB_bound
      (Finset.mem_filter.mp hc).2
  let Z : Equiv.Perm H' → ℝ := fun σ ↦ #(Bal.filter fun c ↦ isRegPairing a c σ)
  set M₁ : ℝ := ∑ σ ∈ P_U, Z σ / (#P_U : ℝ)
  set M₂ : ℝ := ∑ σ ∈ P_U, (Z σ) ^ 2 / (#P_U : ℝ)
  have hM₁_eq : M₁ = ∑ c ∈ Bal, (#(P_reg c) : ℝ) / (#P_U : ℝ) := by
    dsimp only [M₁, Z]
    rw [← Finset.sum_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [P_reg]
    rw [Finset.card_filter, Nat.cast_sum]
  have hM₂_eq :
      M₂ = ∑ c₁ ∈ Bal, ∑ c₂ ∈ Bal,
        (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ) := by
    dsimp only [M₂, Z]
    rw [← Finset.sum_div]
    have hsq : ∀ σ ∈ P_U, (Z σ) ^ 2 =
        ∑ c₁ ∈ Bal, ∑ c₂ ∈ Bal,
          if isRegPairing a c₁ σ ∧ isRegPairing a c₂ σ then (1 : ℝ) else 0 := by
      intro σ _
      dsimp only [Z]
      rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      by_cases h1 : isRegPairing a c₁ σ <;> by_cases h2 : isRegPairing a c₂ σ <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    conv_lhs => arg 1; arg 2; ext c₁; rw [Finset.sum_comm]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    congr 1
    have hinter : P_reg c₁ ∩ P_reg c₂ =
        P_U.filter (fun σ ↦ isRegPairing a c₁ σ ∧ isRegPairing a c₂ σ) := by
      ext σ; simp only [Finset.mem_inter, Finset.mem_filter, P_reg]; tauto
    rw [hinter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> simp
  have hM₁_lower :
      (#Bal : ℝ) *
        ((B ^ (q₀ * (q₀ - 1) / 2 + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM') ≤ M₁ := by
    rw [hM₁_eq]
    calc (#Bal : ℝ) * ((B ^ (q₀ * (q₀ - 1) / 2 + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM')
        = ∑ _c ∈ Bal,
            ((B ^ (q₀ * (q₀ - 1) / 2 + 1))⁻¹ * (1 - 1 / (q₀ : ℝ)) ^ hM') := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ Bal, (#(P_reg c) : ℝ) / (#P_U : ℝ) := Finset.sum_le_sum hp_reg_lower
  have hrow_M₂ : ∀ c₁ ∈ Bal,
      ∑ c₂ ∈ Bal, (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ) ≤
        (#Bal : ℝ) * B ^ (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) *
          (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := fun c₁ hc₁ ↦
    row_overlap_sum_upper hr hq₀ hk₀ hU₀ hM'_eq hB_pos hB_M' hB_bound hA1 hA2
      (Finset.mem_filter.mp hc₁).2
  have hM₂_le_M₁ : M₂ ≤ B ^ (2 * q₀ ^ 4) * M₁ ^ 2 := by
    have hM₂_ub : M₂ ≤ (#Bal : ℝ) ^ 2 * B ^ (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) *
        (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := by
      rw [hM₂_eq]
      calc ∑ c₁ ∈ Bal, ∑ c₂ ∈ Bal, (#(P_reg c₁ ∩ P_reg c₂) : ℝ) / (#P_U : ℝ)
          ≤ ∑ _c₁ ∈ Bal, ((#Bal : ℝ) * B ^ (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) *
              (1 - 1 / (q₀ : ℝ)) ^ (2 * hM')) := Finset.sum_le_sum hrow_M₂
        _ = (#Bal : ℝ) ^ 2 * B ^ (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) *
              (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := by
            rw [Finset.sum_const, nsmul_eq_mul, sq]; ring
    set E_q : ℕ := q₀ * (q₀ - 1) / 2
    have h2Eq : 2 * E_q = q₀ * (q₀ - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self q₀).two_dvd
    have hexp_le : (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) + 2 * (E_q + 1) ≤ 2 * q₀ ^ 4 := by
      have hEq_le : 2 * E_q ≤ q₀ ^ 2 := by
        rw [h2Eq, sq]; exact Nat.mul_le_mul_left q₀ (Nat.sub_le q₀ 1)
      have h3 : 3 * q₀ ^ 2 + 2 * q₀ + 3 ≤ q₀ ^ 4 := by
        have hq4 : 4 ≤ q₀ := hq₀
        have h16 : 16 * q₀ ^ 2 ≤ q₀ ^ 4 := by
          have : 16 ≤ q₀ ^ 2 := by nlinarith
          have : 16 * q₀ ^ 2 ≤ q₀ ^ 2 * q₀ ^ 2 := Nat.mul_le_mul_right _ this
          linarith [show q₀ ^ 2 * q₀ ^ 2 = q₀ ^ 4 by ring]
        nlinarith
      omega
    have hM₁_sq_lb :
        (#Bal : ℝ) ^ 2 * (B ^ (2 * (E_q + 1)))⁻¹ *
          (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') ≤ M₁ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hM₁_lower 2
      refine (le_of_eq ?_).trans hsq
      rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (E_q + 1) 2,
        mul_comm hM' 2]
      ring
    calc M₂
        ≤ (#Bal : ℝ) ^ 2 * B ^ (q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) *
            (1 - 1 / (q₀ : ℝ)) ^ (2 * hM') := hM₂_ub
      _ = B ^ ((q₀ ^ 4 + 2 * q₀ ^ 2 + 2 * q₀ + 1) + 2 * (E_q + 1)) *
            ((#Bal : ℝ) ^ 2 * (B ^ (2 * (E_q + 1)))⁻¹ *
              (1 - 1 / (q₀ : ℝ)) ^ (2 * hM')) := by
          have hne : B ^ (2 * (E_q + 1)) ≠ 0 := (pow_pos hB_pos _).ne'
          rw [pow_add]
          field_simp [hne]
          ring
      _ ≤ B ^ (2 * q₀ ^ 4) * M₁ ^ 2 :=
          mul_le_mul (pow_le_pow_right₀ hB_ge1 hexp_le) hM₁_sq_lb
            (by positivity) (by positivity)
  have hZ_supp : ∀ σ ∈ P_U, Z σ ≠ 0 → σ ∈ P_U_col := by
    intro σ hσ hne
    have hpos : 0 < #(Bal.filter fun c ↦ isRegPairing a c σ) := by
      by_contra h0; have hze : #(Bal.filter fun c ↦ isRegPairing a c σ) = 0 := by omega
      exact hne (by simp [Z, hze])
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    exact hmem_col σ hσ
      (isRegPairing_colorable (_root_.SimpleGraph.mem_pairingFinset.mp hσ)
        (Finset.mem_filter.mp hc).2)
  have hCS : M₁ ^ 2 ≤ ((#P_U_col : ℝ) / (#P_U : ℝ)) * M₂ := by
    have hM₁_sub : M₁ = ∑ σ ∈ P_U_col, Z σ / (#P_U : ℝ) := by
      dsimp only [M₁]
      refine (Finset.sum_subset hsub_col fun σ hσ hnot ↦ ?_).symm
      by_contra hne
      have hZne : Z σ ≠ 0 := fun h0 ↦ hne (by simp [h0])
      exact hnot (hZ_supp σ hσ hZne)
    have hcs_fin :=
      sq_sum_le_card_mul_sum_sq (s := P_U_col) (f := fun σ ↦ Z σ / (#P_U : ℝ))
    have hM₂_ge : (∑ σ ∈ P_U_col, (Z σ / (#P_U : ℝ)) ^ 2) ≤ M₂ / (#P_U : ℝ) := by
      dsimp only [M₂]
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_col
        (fun _ _ _ ↦ by positivity)).trans_eq' ?_
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    calc M₁ ^ 2 = (∑ σ ∈ P_U_col, Z σ / (#P_U : ℝ)) ^ 2 := by rw [hM₁_sub]
      _ ≤ (#P_U_col : ℝ) * ∑ σ ∈ P_U_col, (Z σ / (#P_U : ℝ)) ^ 2 := hcs_fin
      _ ≤ (#P_U_col : ℝ) * (M₂ / (#P_U : ℝ)) :=
          mul_le_mul_of_nonneg_left hM₂_ge (Nat.cast_nonneg _)
      _ = ((#P_U_col : ℝ) / (#P_U : ℝ)) * M₂ := by ring
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (by positivity) hM₁_lower
  have hM₁_sq_pos : 0 < M₁ ^ 2 := pow_pos hM₁_pos 2
  have hcomb :
      M₁ ^ 2 ≤ (((#P_U_col : ℝ) / (#P_U : ℝ)) * B ^ (2 * q₀ ^ 4)) * M₁ ^ 2 := by
    calc M₁ ^ 2 ≤ ((#P_U_col : ℝ) / (#P_U : ℝ)) * M₂ := hCS
      _ ≤ ((#P_U_col : ℝ) / (#P_U : ℝ)) * (B ^ (2 * q₀ ^ 4) * M₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hM₂_le_M₁ (by positivity)
      _ = (((#P_U_col : ℝ) / (#P_U : ℝ)) * B ^ (2 * q₀ ^ 4)) * M₁ ^ 2 := by ring
  have h1 : 1 ≤ ((#P_U_col : ℝ) / (#P_U : ℝ)) * B ^ (2 * q₀ ^ 4) :=
    le_of_mul_le_mul_right (by rwa [one_mul]) hM₁_sq_pos
  exact (inv_le_iff_one_le_mul₀ (pow_pos hB_pos _)).mpr (by linarith)

/-- **Paley--Zygmund second-moment lower bound for balanced `q₀`-colorings in the `r`-regular
configuration model**: for `r ≥ 1`, `Even (n * r)`, even `q₀ ≥ 4`, `k₀ ≥ 1` with
`(q₀ - 1) ∣ k₀`, `n' = q₀ * k₀ ≤ n`, and `A = r / (2 * q₀ * (1 - 1 / q₀) ^ 2)`
satisfying `2 * A < q₀` and `A + 1 ≤ Real.log q₀`, the `r`-regular configuration pairing
measure on `Fin n` assigns probability at least
`((4 * ((n * r + 1 : ℕ) : ℝ)) ^ (2 * q₀ ^ 4 + (n - q₀ * k₀) * r))⁻¹` to the event that
the induced subgraph on `U₀ = {v : Fin n | v.1 < q₀ * k₀}` is `q₀`-colorable. -/
theorem configPairingMeasure_real_induce_colorable_lower
    {n r q₀ k₀ : ℕ}
    [instMS : MeasurableSpace (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)))]
    [instMSC : MeasurableSingletonClass
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)))]
    (hr : 1 ≤ r) (heven_nr : Even (n * r))
    (hq₀ : 4 ≤ q₀) (hq₀_even : Even q₀)
    (hk₀ : 1 ≤ k₀) (hdvd : (q₀ - 1) ∣ k₀)
    (hn' : q₀ * k₀ ≤ n)
    (hA1 : (r : ℝ) / ((q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) < (q₀ : ℝ))
    (hA2 : (r : ℝ) / (2 * (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) + 1 ≤
      Real.log (q₀ : ℝ)) :
    let U₀ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < q₀ * k₀
    ((4 * ((n * r + 1 : ℕ) : ℝ)) ^ (2 * q₀ ^ 4 + (n - q₀ * k₀) * r))⁻¹ ≤
      (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
        {σ | ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (U₀ : Set (Fin n))).Colorable q₀} := by
  classical
  dsimp only
  set n' : ℕ := q₀ * k₀
  set M : ℕ := n * r
  set M' : ℕ := n' * r
  set L_rem : ℕ := (n - n') * r
  set B : ℝ := 4 * ((M + 1 : ℕ) : ℝ)
  set U₀ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < n'
  have hU₀_card : #U₀ = n' := by
    have hbij : U₀.card = (Finset.range n').card := by
      refine Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hn'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hn'_pos : 0 < n' := Nat.mul_pos (by omega) hk₀
  have hM'_pos : 0 < M' := Nat.mul_pos hn'_pos hr
  have hM'_le_M : M' ≤ M := Nat.mul_le_mul_right r hn'
  have hB_ge1 : (1 : ℝ) ≤ B := by
    have : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
    dsimp only [B]; linarith
  have hB_bound : ∀ x : ℕ, x ≤ M → Real.exp 1 * ((x : ℝ) + 1) ≤ B := fun x hx ↦ by
    have hle : x + 1 ≤ M + 1 := by omega
    have hxR : (x : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    dsimp only [B]
    exact mul_le_mul config_exp_one_le_four hxR (by positivity) (by norm_num)
  let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)
  let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
  let Hc := _root_.SimpleGraph.HalfEdge (fun _ : (U₀ᶜ : Finset (Fin n)) ↦ r)
  have hcard_H : Fintype.card H = M := by simp [H, M]
  have hcard_H' : Fintype.card H' = M' := by simp [H', hU₀_card, M']
  have hcard_Hc : Fintype.card Hc = L_rem := by
    have hcompl : #U₀ᶜ = n - n' := by rw [Finset.card_compl, Fintype.card_fin, hU₀_card]
    simp [Hc, hcompl, L_rem]
  obtain ⟨hM, hM_eq⟩ : ∃ h : ℕ, M = 2 * h := by
    obtain ⟨h, hh⟩ := heven_nr; exact ⟨h, by omega⟩
  obtain ⟨hM', hM'_eq⟩ : ∃ h : ℕ, M' = 2 * h := by
    obtain ⟨hq_half, hq_eq⟩ := hq₀_even
    exact ⟨hq_half * k₀ * r, by dsimp only [M', n']; rw [hq_eq]; ring⟩
  have hhM'_le : hM' ≤ hM := by omega
  have heven_Lrem : Even L_rem := by
    have hadd : M' + L_rem = M := by
      dsimp only [M', L_rem, M]
      rw [← Nat.add_mul, Nat.add_sub_of_le hn']
    exact ⟨hM - hM', by omega⟩
  obtain ⟨a_k, ha_k⟩ := hdvd
  set a : ℕ := a_k * r
  have ha_mul : (q₀ - 1) * a = k₀ * r := by
    dsimp only [a]; rw [← mul_assoc, ← ha_k]
  let P_all := _root_.SimpleGraph.pairingFinset H
  let P_U := _root_.SimpleGraph.pairingFinset H'
  let P_c := _root_.SimpleGraph.pairingFinset Hc
  let P_U_col : Finset (Equiv.Perm H') :=
    P_U.filter fun σ ↦ (_root_.SimpleGraph.pairingToSimpleGraph σ).Colorable q₀
  have hP_all_pos : 0 < #P_all :=
    Finset.Nonempty.card_pos ((_root_.SimpleGraph.pairingFinset_nonempty_iff).mpr
      (hcard_H ▸ heven_nr))
  have hP_c_pos : 0 < #P_c :=
    Finset.Nonempty.card_pos ((_root_.SimpleGraph.pairingFinset_nonempty_iff).mpr
      (hcard_Hc ▸ heven_Lrem))
  have hB_M' : ((q₀ * k₀ * r + 1 : ℕ) : ℝ) ≤ B := by
    have h1 : q₀ * k₀ * r + 1 ≤ M + 1 := Nat.add_le_add_right hM'_le_M 1
    have hR : ((q₀ * k₀ * r + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    dsimp only [B]; linarith
  have hPZ : (B ^ (2 * q₀ ^ 4))⁻¹ ≤ (#P_U_col : ℝ) / (#P_U : ℝ) :=
    uniform_pairing_colorable_lower hr hq₀ hk₀ (by rw [Fintype.card_coe, hU₀_card]) hM'_eq
      ha_mul hB_ge1 hB_M' (fun x hx ↦ hB_bound x (hx.trans hM'_le_M)) hA1 hA2
      P_U_col (Finset.filter_subset _ _) (fun σ hσ hcol ↦ Finset.mem_filter.mpr ⟨hσ, hcol⟩)
  -- Embed `P_U_col × P_c` into `P_all ∩ {σ | (G(σ)[U₀]).Colorable q₀}`.
  let eSum : H ≃ H' ⊕ Hc :=
    { toFun := fun ⟨v, j⟩ ↦
        if hv : v ∈ U₀ then Sum.inl ⟨⟨v, hv⟩, j⟩
        else Sum.inr ⟨⟨v, Finset.mem_compl.mpr hv⟩, j⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨v, j⟩ => ⟨v.1, j⟩
        | Sum.inr ⟨v, j⟩ => ⟨v.1, j⟩
      left_inv := fun ⟨v, j⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟨v, hv⟩, j⟩ | ⟨⟨v, hv⟩, j⟩
        · simp [hv]
        · have hnv : v ∉ U₀ := Finset.mem_compl.mp hv
          simp [hnv] }
  let embPair : Equiv.Perm H' × Equiv.Perm Hc → Equiv.Perm H := fun ⟨σ₁, σ₂⟩ ↦
    (eSum.trans (Equiv.sumCongr σ₁ σ₂)).trans eSum.symm
  have hemb_inj : Function.Injective embPair := by
    rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ hEq
    refine Prod.ext (Equiv.ext fun x ↦ ?_) (Equiv.ext fun y ↦ ?_)
    · have := congrArg (fun ρ : Equiv.Perm H ↦ eSum (ρ (eSum.symm (Sum.inl x)))) hEq
      simpa [embPair] using this
    · have := congrArg (fun ρ : Equiv.Perm H ↦ eSum (ρ (eSum.symm (Sum.inr y)))) hEq
      simpa [embPair] using this
  let Target : Finset (Equiv.Perm H) := P_all.filter fun σ ↦
    ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce (U₀ : Set (Fin n))).Colorable q₀
  have hemb_maps : ∀ p ∈ P_U_col ×ˢ P_c, embPair p ∈ Target := by
    rintro ⟨σ₁, σ₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1P, h1C⟩ := Finset.mem_filter.mp h1
    have hσ₁P := _root_.SimpleGraph.mem_pairingFinset.mp h1P
    have hσ₂P := _root_.SimpleGraph.mem_pairingFinset.mp h2
    have hpair : _root_.SimpleGraph.IsPairing (embPair (σ₁, σ₂)) := by
      refine ⟨fun x ↦ ?_, fun x hfix ↦ ?_⟩
      · dsimp only [embPair]
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        cases hx : eSum x with
        | inl a =>
          simp only [Equiv.sumCongr_apply, Sum.map_inl, hσ₁P.1 a]
          rw [← hx, Equiv.symm_apply_apply]
        | inr b =>
          simp only [Equiv.sumCongr_apply, Sum.map_inr, hσ₂P.1 b]
          rw [← hx, Equiv.symm_apply_apply]
      · have h2fix := congrArg eSum hfix
        dsimp only [embPair] at h2fix
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h2fix
        cases hx : eSum x with
        | inl a =>
          rw [hx] at h2fix
          exact hσ₁P.2 a (Sum.inl.inj h2fix)
        | inr b =>
          rw [hx] at h2fix
          exact hσ₂P.2 b (Sum.inr.inj h2fix)
    refine Finset.mem_filter.mpr ⟨_root_.SimpleGraph.mem_pairingFinset.mpr hpair, ?_⟩
    obtain ⟨C⟩ := h1C
    refine ⟨_root_.SimpleGraph.Coloring.mk C fun {u v} huv ↦ ?_⟩
    have huv' :
        (_root_.SimpleGraph.pairingToSimpleGraph (embPair (σ₁, σ₂))).Adj u.1 v.1 := huv
    obtain ⟨hne, j₁, hstep⟩ := hpair.pairingToSimpleGraph_adj.mp huv'
    have hstep1 : (σ₁ ⟨u, j₁⟩).1 = v := by
      have hu_mem : u.1 ∈ U₀ := u.2
      have he1 : eSum ⟨u.1, j₁⟩ = Sum.inl ⟨u, j₁⟩ := by simp [eSum, hu_mem]
      have hval : (embPair (σ₁, σ₂) ⟨u.1, j₁⟩).1 = (σ₁ ⟨u, j₁⟩).1.1 := by
        dsimp only [embPair]
        rw [Equiv.trans_apply, Equiv.trans_apply, he1, Equiv.sumCongr_apply, Sum.map_inl]
        rfl
      exact Subtype.ext (hval.symm.trans hstep)
    have hadj₁ : (_root_.SimpleGraph.pairingToSimpleGraph σ₁).Adj u v :=
      hσ₁P.pairingToSimpleGraph_adj.mpr
        ⟨fun h ↦ hne (congrArg Subtype.val h), j₁, hstep1⟩
    exact C.valid hadj₁
  have hTarget_card : #P_U_col * #P_c ≤ #Target := by
    calc #P_U_col * #P_c = #(P_U_col ×ˢ P_c) := (Finset.card_product _ _).symm
      _ = #((P_U_col ×ˢ P_c).image embPair) := (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ #Target := Finset.card_le_card (Finset.image_subset_iff.mpr hemb_maps)
  have hPall_div : (#P_all : ℝ) ≤ (#P_U : ℝ) * B ^ L_rem := by
    have hnat :=
      card_pairingFinset_div_le_pow (hcard_H.trans hM_eq) (hcard_H'.trans hM'_eq) hhM'_le
    have hM_le_B : ((2 * hM : ℕ) : ℝ) ≤ B := by
      rw [← hM_eq]; dsimp only [B]; push_cast; linarith
    have hdiff_le : hM - hM' ≤ L_rem := by
      have : M' + L_rem = M := by
        dsimp only [M', L_rem, M]; rw [← Nat.add_mul, Nat.add_sub_of_le hn']
      omega
    calc (#P_all : ℝ) ≤ (#P_U : ℝ) * (((2 * hM : ℕ) : ℝ) ^ (hM - hM')) := by
          exact_mod_cast hnat
      _ ≤ (#P_U : ℝ) * B ^ (hM - hM') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_B _)
            (Nat.cast_nonneg _)
      _ ≤ (#P_U : ℝ) * B ^ L_rem :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB_ge1 hdiff_le) (Nat.cast_nonneg _)
  have hmeas_eq :
      (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
        {σ | ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (U₀ : Set (Fin n))).Colorable q₀} =
      (#Target : ℝ) / (#P_all : ℝ) := by
    have hset :
        ({σ : Equiv.Perm H | ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (U₀ : Set (Fin n))).Colorable q₀} : Set (Equiv.Perm H)) =
        ((Finset.univ.filter fun σ : Equiv.Perm H ↦
          ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
            (U₀ : Set (Fin n))).Colorable q₀ :
            Finset (Equiv.Perm H)) : Set (Equiv.Perm H)) := by
      ext σ; simp
    have hinter : P_all ∩ Finset.univ.filter (fun σ : Equiv.Perm H ↦
        ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (U₀ : Set (Fin n))).Colorable q₀) = Target := by
      ext σ; simp [Target, P_all]
    rw [measureReal_def, _root_.SimpleGraph.configPairingMeasure_def, hset,
      ProbabilityTheory.uniformOn_apply_finset, hinter, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [hmeas_eq]
  have hPc_ge1 : (1 : ℝ) ≤ (#P_c : ℝ) := by exact_mod_cast hP_c_pos
  have hPall_pos_R : (0 : ℝ) < (#P_all : ℝ) := Nat.cast_pos.mpr hP_all_pos
  calc (B ^ (2 * q₀ ^ 4 + L_rem))⁻¹
      = (B ^ (2 * q₀ ^ 4))⁻¹ * (B ^ L_rem)⁻¹ := by rw [pow_add, mul_inv]
    _ ≤ ((#P_U_col : ℝ) / (#P_U : ℝ)) * (B ^ L_rem)⁻¹ :=
        mul_le_mul_of_nonneg_right hPZ (by positivity)
    _ = (#P_U_col : ℝ) / ((#P_U : ℝ) * B ^ L_rem) := by ring
    _ ≤ (#P_U_col : ℝ) / (#P_all : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hPall_pos_R hPall_div
    _ ≤ ((#P_U_col : ℝ) * (#P_c : ℝ)) / (#P_all : ℝ) :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hPc_ge1)
          hPall_pos_R.le
    _ ≤ (#Target : ℝ) / (#P_all : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hTarget_card) hPall_pos_R.le

end BalancedSecondMoment

end PaperLib.SimpleGraph
