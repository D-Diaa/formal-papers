module

public import PaperLib.NumberTheory.DiophantineApproximation.WeightRounding

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.NumberTheory.Height.Twisted.Determinant

/-!
# Single-Number-Field Quantitative Subspace Covering

Proves `NumberField.exists_hyperplanes_subspace_numberField`: for every dimension `n ≥ 2`,
place-count bound `s_G ≥ 1`, and slack `0 < ε < 1`, there exist universal constants `t₀ ≥ 1` and
`B₀ ≥ 2` depending only on `(n, s_G, ε)` such that all large-height solutions over any number field
`G` to the determinant-normalized Subspace inequality are covered by at most `t₀` proper
`G`-rational hyperplanes. Combines zero-form hyperplanes, the large-height regime
(`exists_hyperplanes_twisted_large`), and the intermediate log-grid regime
(`exists_nonzero_dual_of_twistedHeight_le`).
-/

public noncomputable section

open AbsoluteValue Finset Function Module NumberField Real Set Submodule TauCeti
open TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

section SingleNumberField

/-- Bounds `twistedHeight L_G c_s Q x ≤ Q * ∏ u ∈ S_G, F u` from pointwise local bounds on `S_G`. -/
private theorem twistedHeight_le_mul_prod_of_local {G : Type*} [Field G] [NumberField G]
    {n : ℕ} {S_G : Finset (Place G)} {L_G : Place G → Fin n → Fin n → G}
    (c_s : Place G → Fin n → ℝ) (F : Place G → ℝ) {x : Fin n → G}
    (hL : ∀ u, LinearIndependent G (L_G u))
    (hLout : ∀ u ∉ S_G, L_G u = coordForms G n u)
    (hc_out : ∀ u ∉ S_G, c_s u = 0)
    (hx : x ≠ 0)
    (hQpos : 0 < twistedHeight (coordForms G n) 0 1 x)
    (hF_nn : ∀ u ∈ S_G, 0 ≤ F u)
    (hloc : ∀ u ∈ S_G, ∀ i : Fin n,
      normAbs u (L_G u i ⬝ᵥ x) * twistedHeight (coordForms G n) 0 1 x ^ (-c_s u i) ≤
        (⨆ j : Fin n, normAbs u (x j)) * F u) :
    twistedHeight L_G c_s (twistedHeight (coordForms G n) 0 1 x) x ≤
      twistedHeight (coordForms G n) 0 1 x * ∏ u ∈ S_G, F u := by
  classical
  set Q : ℝ := twistedHeight (coordForms G n) 0 1 x
  let X : Place G → ℝ := fun u ↦ ⨆ j : Fin n, normAbs u (x j)
  have hX_nn (u : Place G) : 0 ≤ X u := Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _
  have hQ_finprod : ∏ᶠ u : Place G, X u = Q := by
    simp only [Q, twistedHeight_of_ne_zero hx, twistedLocalHeight_coordForms_zero, X]
  have hLfin : (Set.range L_G).Finite :=
    finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : G)) fun u hu ↦ by
      rw [hLout u hu]; ext i j; exact congrFun (coordForms_apply u i) j
  have hsupc : Function.HasFiniteSupport c_s := S_G.finite_toSet.subset fun u hu ↦ by
    by_contra huS; exact hu (hc_out u huS)
  have hfinc := hasFiniteMulSupport_twistedLocalHeight (Q := Q) hL hLfin hsupc hx
  have hfinX : Function.HasFiniteMulSupport X := hasFiniteMulSupport_iSup_normAbs hx
  let F' : Place G → ℝ := fun u ↦ if u ∈ S_G then F u else 1
  let Tfin : Finset (Place G) := S_G ∪ (hfinc.toFinset ∪ hfinX.toFinset)
  have hprodX : ∏ u ∈ Tfin, X u = Q := by
    rw [← hQ_finprod]
    exact (finprod_eq_prod_of_mulSupport_subset X fun u hu ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_union_right _ (hfinX.mem_toFinset.mpr hu)))).symm
  have hprodF : ∏ u ∈ Tfin, F' u = ∏ u ∈ S_G, F u := by
    have hsupF : Function.mulSupport F' ⊆ (S_G : Set (Place G)) := fun u hu ↦ by
      by_contra huS
      have huS' : u ∉ S_G := by simpa using huS
      exact hu (by simp [F', huS'])
    rw [← finprod_eq_prod_of_mulSupport_subset F'
        (hsupF.trans (Finset.coe_subset.mpr Finset.subset_union_left)),
      finprod_eq_prod_of_mulSupport_subset F' hsupF]
    exact Finset.prod_congr rfl fun u hu ↦ by simp [F', hu]
  calc twistedHeight L_G c_s Q x
      = ∏ u ∈ Tfin, twistedLocalHeight L_G c_s Q u x := by
        rw [twistedHeight_of_ne_zero hx]
        exact finprod_eq_prod_of_mulSupport_subset _ fun u hu ↦ Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_union_left _ (hfinc.mem_toFinset.mpr hu)))
    _ ≤ ∏ u ∈ Tfin, (X u * F' u) := by
        refine Finset.prod_le_prod₀ (fun u _ ↦ twistedLocalHeight_nonneg hQpos.le u x) fun u _ ↦ ?_
        by_cases hu : u ∈ S_G
        · simp only [F', hu, ↓reduceIte, twistedLocalHeight_def]
          exact Real.iSup_le (fun i ↦ hloc u hu i) (mul_nonneg (hX_nn u) (hF_nn u hu))
        · simp only [F', hu, ↓reduceIte, mul_one, twistedLocalHeight_def, hLout u hu,
            hc_out u hu, Pi.zero_apply, neg_zero, Real.rpow_zero]
          have hcoord (i : Fin n) : coordForms G n u i ⬝ᵥ x = x i := by
            rw [coordForms_apply]; simp
          simp_rw [hcoord]
          exact le_rfl
    _ = (∏ u ∈ Tfin, X u) * ∏ u ∈ Tfin, F' u := Finset.prod_mul_distrib
    _ = Q * ∏ u ∈ S_G, F u := by rw [hprodX, hprodF]

/-- Log-deficit lower bound from the determinant-normalized Subspace inequality. -/
private theorem log_deficit_sum_gt {G : Type*} [Field G] [NumberField G]
    {n : ℕ} {S_G : Finset (Place G)} {L_G : Place G → Fin n → Fin n → G}
    {N : Place G → ℝ} {x : Fin n → G} {ε : ℝ}
    (hx : x ≠ 0)
    (hzero : ∀ u ∈ S_G, ∀ i : Fin n, L_G u i ⬝ᵥ x ≠ 0)
    (hN_ge1 : ∀ u ∈ S_G, 1 ≤ N u)
    (hdeltaL_pos : 0 < deltaL (fun u ↦ Matrix.of (L_G u)))
    (hQpos : 0 < twistedHeight (coordForms G n) 0 1 x)
    (hineq : (∏ u ∈ S_G, ∏ i : Fin n,
      normAbs u (L_G u i ⬝ᵥ x) / ⨆ j : Fin n, normAbs u (x j)) <
      deltaL (fun u ↦ Matrix.of (L_G u)) *
        twistedHeight (coordForms G n) 0 1 x ^ (-(n : ℝ) - ε)) :
    ((n : ℝ) + ε) * Real.log (twistedHeight (coordForms G n) 0 1 x) +
        Real.log ((∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u))) <
      ∑ u ∈ S_G, ∑ i : Fin n,
        -Real.log (normAbs u (L_G u i ⬝ᵥ x) / ((⨆ j : Fin n, normAbs u (x j)) * N u)) := by
  set Q : ℝ := twistedHeight (coordForms G n) 0 1 x
  let X : Place G → ℝ := fun u ↦ ⨆ j : Fin n, normAbs u (x j)
  let Y : Place G → Fin n → ℝ := fun u i ↦ normAbs u (L_G u i ⬝ᵥ x)
  have hX_pos (u : Place G) : 0 < X u := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact (normAbs_pos u hj).trans_le
      (le_ciSup (f := fun k ↦ normAbs u (x k)) (Set.finite_range _).bddAbove j)
  have hY_pos (u : Place G) (hu : u ∈ S_G) (i : Fin n) : 0 < Y u i :=
    normAbs_pos u (hzero u hu i)
  have hprod_div_pos : 0 < ∏ u ∈ S_G, ∏ i : Fin n, (Y u i / (X u * N u)) :=
    Finset.prod_pos fun u hu ↦ Finset.prod_pos fun i _ ↦
      div_pos (hY_pos u hu i) (mul_pos (hX_pos u) (zero_lt_one.trans_le (hN_ge1 u hu)))
  have hprodN_n_pos : 0 < ∏ u ∈ S_G, N u ^ n :=
    Finset.prod_pos fun u hu ↦ pow_pos (zero_lt_one.trans_le (hN_ge1 u hu)) n
  have hdiv_ineq :
      ∏ u ∈ S_G, ∏ i : Fin n, (Y u i / (X u * N u)) <
        (deltaL (fun u ↦ Matrix.of (L_G u)) / ∏ u ∈ S_G, N u ^ n) * Q ^ (-(n : ℝ) - ε) := by
    have hlhs_eq :
        ∏ u ∈ S_G, ∏ i : Fin n, (Y u i / (X u * N u)) =
          (∏ u ∈ S_G, ∏ i : Fin n, (Y u i / X u)) / ∏ u ∈ S_G, N u ^ n := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hpow : N u ^ n = ∏ _i : Fin n, N u := by simp
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [div_div]
    rw [hlhs_eq, div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right hprodN_n_pos).mpr hineq
  have hlog_lt := Real.log_lt_log hprod_div_pos hdiv_ineq
  have hlog_lhs :
      Real.log (∏ u ∈ S_G, ∏ i : Fin n, (Y u i / (X u * N u))) =
        -(∑ u ∈ S_G, ∑ i : Fin n, -Real.log (Y u i / (X u * N u))) := by
    rw [Real.log_prod fun u hu ↦ (Finset.prod_pos fun i _ ↦
        div_pos (hY_pos u hu i) (mul_pos (hX_pos u) (zero_lt_one.trans_le (hN_ge1 u hu)))).ne']
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Real.log_prod fun i _ ↦
      (div_pos (hY_pos u hu i) (mul_pos (hX_pos u) (zero_lt_one.trans_le (hN_ge1 u hu)))).ne',
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (neg_neg _).symm
  have hlog_rhs :
      Real.log ((deltaL (fun u ↦ Matrix.of (L_G u)) / ∏ u ∈ S_G, N u ^ n) *
          Q ^ (-(n : ℝ) - ε)) =
        -Real.log ((∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u))) +
          (-(n : ℝ) - ε) * Real.log Q := by
    rw [Real.log_mul (div_pos hdeltaL_pos hprodN_n_pos).ne' (Real.rpow_pos_of_pos hQpos _).ne',
      Real.log_rpow hQpos, Real.log_div hdeltaL_pos.ne' hprodN_n_pos.ne',
      Real.log_div hprodN_n_pos.ne' hdeltaL_pos.ne']
    ring
  rw [hlog_lhs, hlog_rhs] at hlog_lt
  linarith

/-- Large-regime weight rounding: constructs a bounded zero-sum grid weight `c` at which
`twistedHeight L_G c Q x ≤ Q ^ (-(ε / (8 * n)))`. -/
private theorem large_regime_grid_weight {G : Type*} [Field G] [NumberField G]
    [DecidableEq (Place G)]
    {n s_G : ℕ} (hn : 2 ≤ n) (hsG : 1 ≤ s_G) {ε η_lg : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη_eq : η_lg = ε / (8 * (n : ℝ) * (s_G : ℝ)))
    {S_G : Finset (Place G)} (hSG_ne : S_G.Nonempty) (hSG_card : S_G.card ≤ s_G)
    {L_G : Place G → Fin n → Fin n → G} {N : Place G → ℝ} {x : Fin n → G} {W_tot : ℝ}
    (hL : ∀ u, LinearIndependent G (L_G u))
    (hLout : ∀ u ∉ S_G, L_G u = coordForms G n u)
    (hx : x ≠ 0)
    (hzero : ∀ u ∈ S_G, ∀ i : Fin n, L_G u i ⬝ᵥ x ≠ 0)
    (hN_ge1 : ∀ u ∈ S_G, 1 ≤ N u)
    (hY_le : ∀ u ∈ S_G, ∀ i : Fin n,
      normAbs u (L_G u i ⬝ᵥ x) ≤ N u * ⨆ j : Fin n, normAbs u (x j))
    (hQ_ge2 : 2 ≤ twistedHeight (coordForms G n) 0 1 x)
    (hW_nonneg : 0 ≤ W_tot)
    (hT_gt : ((n : ℝ) + ε) * Real.log (twistedHeight (coordForms G n) 0 1 x) + W_tot <
      ∑ u ∈ S_G, ∑ i : Fin n,
        -Real.log (normAbs u (L_G u i ⬝ᵥ x) / ((⨆ j : Fin n, normAbs u (x j)) * N u)))
    (hprodN_le_Q : ∏ u ∈ S_G, N u ≤ twistedHeight (coordForms G n) 0 1 x ^ (ε / (4 * (n : ℝ)))) :
    ∃ k : S_G → Fin n → ℤ,
      let c : Place G → Fin n → ℝ :=
        fun u i ↦ if hu : u ∈ S_G then (k ⟨u, hu⟩ i : ℝ) * η_lg else 0
      (∀ (u : S_G) (i : Fin n), |(k u i : ℝ)| ≤ (2 * (n : ℝ) + 2) / η_lg) ∧
      (∑ u ∈ S_G, ∑ i : Fin n, c u i = 0) ∧
      (∑ u ∈ S_G, ∑ i : Fin n, |c u i| ≤ 2 * (n : ℝ) + 4) ∧
      twistedHeight L_G c (twistedHeight (coordForms G n) 0 1 x) x ≤
        twistedHeight (coordForms G n) 0 1 x ^ (-(ε / (8 * (n : ℝ)))) := by
  set Q : ℝ := twistedHeight (coordForms G n) 0 1 x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsG_pos : (0 : ℝ) < (s_G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSG_pos : (0 : ℝ) < (S_G.card : ℝ) := Nat.cast_pos.mpr hSG_ne.card_pos
  have hSG_le_r : (S_G.card : ℝ) ≤ (s_G : ℝ) := by exact_mod_cast hSG_card
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hη_lg_pos : 0 < η_lg := by rw [hη_eq]; positivity
  let X : Place G → ℝ := fun u ↦ ⨆ j : Fin n, normAbs u (x j)
  let Y : Place G → Fin n → ℝ := fun u i ↦ normAbs u (L_G u i ⬝ᵥ x)
  have hX_pos (u : Place G) : 0 < X u := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact (normAbs_pos u hj).trans_le
      (le_ciSup (f := fun k ↦ normAbs u (x k)) (Set.finite_range _).bddAbove j)
  have hY_pos (u : Place G) (hu : u ∈ S_G) (i : Fin n) : 0 < Y u i :=
    normAbs_pos u (hzero u hu i)
  let t : Place G → Fin n → ℝ := fun u i ↦ -Real.log (Y u i / (X u * N u))
  have ht_nonneg (u : Place G) (hu : u ∈ S_G) (i : Fin n) : 0 ≤ t u i := by
    have hden_pos : 0 < X u * N u := mul_pos (hX_pos u) (zero_lt_one.trans_le (hN_ge1 u hu))
    have hle1 : Y u i / (X u * N u) ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hY_le u hu i])
    exact neg_nonneg.mpr (Real.log_nonpos (div_pos (hY_pos u hu i) hden_pos).le hle1)
  let T : ℝ := ∑ u ∈ S_G, ∑ i : Fin n, t u i
  let R_lg : ℝ := ((n : ℝ) + ε / 2) * Real.log Q
  have hRlg_pos : 0 < R_lg := mul_pos (by positivity) hlogQ_pos
  have hRlg_lt_T : R_lg < T := by
    have h1 : R_lg < ((n : ℝ) + ε) * Real.log Q + W_tot := by
      simp only [R_lg]; nlinarith [hlogQ_pos, hW_nonneg]
    exact h1.trans hT_gt
  have hT_pos : 0 < T := hRlg_pos.trans hRlg_lt_T
  let s : Place G → Fin n → ℝ := fun u i ↦ (R_lg / T) * t u i
  have hs_nonneg (u : Place G) (hu : u ∈ S_G) (i : Fin n) : 0 ≤ s u i :=
    mul_nonneg (div_pos hRlg_pos hT_pos).le (ht_nonneg u hu i)
  have hs_le_t (u : Place G) (hu : u ∈ S_G) (i : Fin n) : s u i ≤ t u i :=
    mul_le_of_le_one_left (ht_nonneg u hu i) ((div_le_one hT_pos).mpr hRlg_lt_T.le)
  have hs_sum : ∑ u ∈ S_G, ∑ i : Fin n, s u i = R_lg := by
    simp only [s, ← Finset.mul_sum]
    exact div_mul_cancel₀ R_lg hT_pos.ne'
  let c_star : Place G → Fin n → ℝ := fun u i ↦
    if u ∈ S_G then (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ) - s u i / Real.log Q else 0
  have hc_star_sum : ∑ u ∈ S_G, ∑ i : Fin n, c_star u i = 0 := by
    have h1 :
        ∑ u ∈ S_G, ∑ i : Fin n, c_star u i =
          (∑ u ∈ S_G, ∑ _i : Fin n, (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) -
            (∑ u ∈ S_G, ∑ i : Fin n, s u i) / Real.log Q := by
      rw [Finset.sum_div]
      simp_rw [Finset.sum_div]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [c_star, hu]
    rw [h1, hs_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, R_lg]
    field_simp [hSG_pos.ne', hlogQ_pos.ne', hn_pos.ne']
    ring
  have hc_star_abs : ∑ u ∈ S_G, ∑ i : Fin n, |c_star u i| ≤ 2 * (n : ℝ) + 1 := by
    calc ∑ u ∈ S_G, ∑ i : Fin n, |c_star u i|
        ≤ ∑ u ∈ S_G, ∑ i : Fin n,
            ((1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ) + s u i / Real.log Q) := by
          refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun i _ ↦ ?_
          simp only [c_star, hu, ↓reduceIte]
          have h1 : 0 ≤ (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ) := by positivity
          have h2 : 0 ≤ s u i / Real.log Q := div_nonneg (hs_nonneg u hu i) hlogQ_pos.le
          calc |(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ) - s u i / Real.log Q|
              ≤ |(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)| + |s u i / Real.log Q| := abs_sub _ _
            _ = (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ) + s u i / Real.log Q := by
                rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ = (S_G.card : ℝ) * ((n : ℝ) * ((1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ))) +
            (∑ u ∈ S_G, ∑ i : Fin n, s u i) / Real.log Q := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fin, ← Finset.sum_div]
      _ = 2 * (n : ℝ) + ε := by
          rw [hs_sum]
          simp only [R_lg]
          field_simp [hSG_pos.ne', hlogQ_pos.ne', hn_pos.ne']
          ring
      _ ≤ 2 * (n : ℝ) + 1 := by linarith
  have htw_star : twistedHeight L_G c_star Q x ≤ Q ^ (-ε / (4 * (n : ℝ))) := by
    have h1 := twistedHeight_le_mul_prod_of_local c_star
      (fun u ↦ N u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)))
      hL hLout (fun u hu ↦ by ext i; simp [c_star, hu]) hx hQpos
      (fun u hu ↦ mul_nonneg (zero_le_one.trans (hN_ge1 u hu)) (Real.rpow_nonneg hQpos.le _))
      (fun u hu i ↦ by
        have hden_pos : 0 < X u * N u :=
          mul_pos (hX_pos u) (zero_lt_one.trans_le (hN_ge1 u hu))
        have hY_eq : Y u i = X u * N u * Real.exp (-t u i) := by
          simp only [t, neg_neg, Real.exp_log (div_pos (hY_pos u hu i) hden_pos)]
          exact (mul_div_cancel₀ _ hden_pos.ne').symm
        have hQ_eq :
            Q ^ (-c_star u i) =
              Real.exp (s u i) * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) := by
          simp only [c_star, hu, ↓reduceIte, neg_sub]
          rw [Real.rpow_def_of_pos hQpos, Real.rpow_def_of_pos hQpos, ← Real.exp_add]
          congr 1
          field_simp [hlogQ_pos.ne']
          ring
        change Y u i * Q ^ (-c_star u i) ≤
          X u * (N u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)))
        rw [hY_eq, hQ_eq]
        have hexp_le : Real.exp (-t u i) * Real.exp (s u i) ≤ 1 := by
          rw [← Real.exp_add]
          exact Real.exp_le_one_iff.mpr (by linarith [hs_le_t u hu i])
        calc X u * N u * Real.exp (-t u i) *
                (Real.exp (s u i) * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)))
            = X u * (N u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ))) *
                (Real.exp (-t u i) * Real.exp (s u i)) := by ring
          _ ≤ X u * (N u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg (hX_pos u).le (mul_nonneg (zero_le_one.trans (hN_ge1 u hu))
                  (Real.rpow_nonneg hQpos.le _)))
          _ = X u * (N u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ))) := mul_one _)
    have hprod_Q :
        ∏ _u ∈ S_G, Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) =
          Q ^ (-(1 + ε / (2 * (n : ℝ)))) := by
      rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
      congr 1
      field_simp [hSG_pos.ne']
    calc twistedHeight L_G c_star Q x
        ≤ Q * ∏ u ∈ S_G, (N u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ))) := h1
      _ = Q * ((∏ u ∈ S_G, N u) * Q ^ (-(1 + ε / (2 * (n : ℝ))))) := by
          rw [Finset.prod_mul_distrib, hprod_Q]
      _ ≤ Q * (Q ^ (ε / (4 * (n : ℝ))) * Q ^ (-(1 + ε / (2 * (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprodN_le_Q (Real.rpow_nonneg hQpos.le _)) hQpos.le
      _ = Q ^ (-ε / (4 * (n : ℝ))) := by
          rw [← Real.rpow_add hQpos]
          conv_lhs => arg 1; rw [← Real.rpow_one Q]
          rw [← Real.rpow_add hQpos]
          congr 1
          ring
  obtain ⟨k, hksum0, hksub, hkabs, hkbound⟩ :=
    exists_zero_sum_grid_approx (by omega : 1 ≤ n) hSG_ne c_star hη_lg_pos hc_star_sum hc_star_abs
  let c : Place G → Fin n → ℝ :=
    fun u i ↦ if hu : u ∈ S_G then (k ⟨u, hu⟩ i : ℝ) * η_lg else 0
  have h2eta : 2 * ((S_G.card : ℝ) * (n : ℝ)) * η_lg ≤ 1 := by
    calc 2 * ((S_G.card : ℝ) * (n : ℝ)) * η_lg
        ≤ 2 * ((s_G : ℝ) * (n : ℝ)) * η_lg := by gcongr
      _ = ε / 4 := by rw [hη_eq]; field_simp [hn_pos.ne', hsG_pos.ne']; ring
      _ ≤ 1 := by linarith
  have htw_k : twistedHeight L_G c Q x ≤ Q ^ (-(ε / (8 * (n : ℝ)))) := by
    have hpert := twistedHeight_le_rpow_mul_of_sub_le hL hLout
      (fun u hu ↦ by ext i; simp [c_star, hu]) (fun u hu ↦ by ext i; simp [hu])
      hQ1 hksub hx
    have hSeta : (S_G.card : ℝ) * η_lg ≤ ε / (8 * (n : ℝ)) := by
      calc (S_G.card : ℝ) * η_lg ≤ (s_G : ℝ) * η_lg :=
            mul_le_mul_of_nonneg_right hSG_le_r hη_lg_pos.le
        _ = ε / (8 * (n : ℝ)) := by rw [hη_eq]; field_simp [hsG_pos.ne']
    calc twistedHeight L_G c Q x
        ≤ Q ^ ((S_G.card : ℝ) * η_lg) * twistedHeight L_G c_star Q x := hpert
      _ ≤ Q ^ (ε / (8 * (n : ℝ))) * Q ^ (-ε / (4 * (n : ℝ))) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hQ1 hSeta) htw_star
            (twistedHeight_nonneg hQpos.le _) (Real.rpow_nonneg hQpos.le _)
      _ = Q ^ (-(ε / (8 * (n : ℝ)))) := by
          rw [← Real.rpow_add hQpos]; congr 1; ring
  refine ⟨k, fun u i ↦ ?_, hksum0, by linarith, htw_k⟩
  calc |(k u i : ℝ)| ≤ (2 * (n : ℝ) + 1 + 2 * ((S_G.card : ℝ) * (n : ℝ)) * η_lg) / η_lg :=
        hkbound u i
    _ ≤ (2 * (n : ℝ) + 2) / η_lg := div_le_div_of_nonneg_right (by linarith) hη_lg_pos.le

/-- Continuous weight `c_star` for the intermediate regime: vanishes outside `S_G`, has total sum
`log (deltaL L_G) / log Q`, L¹-norm `≤ C_int0`, and `twistedHeight L_G c_star Q x ≤ Q ^ (-ε/(2n))`.
-/
private theorem intermediate_c_star_exists {G : Type*} [Field G] [NumberField G]
    {n s_G : ℕ} (hn : 2 ≤ n)
    {ε M B₀ K_W C_int0 : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hM1 : 1 ≤ M) (hB₀_ge2 : 2 ≤ B₀)
    (hKW1 : 1 ≤ K_W)
    (hCint0_eq : C_int0 = Real.log ((n : ℝ) ^ n) / Real.log 2 + Real.log K_W / Real.log 2 +
      3 * (n : ℝ) * (s_G : ℝ) + 2 * (n : ℝ) + 1)
    {S_G : Finset (Place G)} (hSG_ne : S_G.Nonempty)
    {L_G : Place G → Fin n → Fin n → G} {N : Place G → ℝ} {x : Fin n → G}
    (hL : ∀ u, LinearIndependent G (L_G u))
    (hLout : ∀ u ∉ S_G, L_G u = coordForms G n u)
    (hx : x ≠ 0)
    (hzero : ∀ u ∈ S_G, ∀ i : Fin n, L_G u i ⬝ᵥ x ≠ 0)
    (hN_ge1 : ∀ u ∈ S_G, 1 ≤ N u)
    (hprodN_ge1 : 1 ≤ ∏ u ∈ S_G, N u)
    (hprodN_le : ∏ u ∈ S_G, N u ≤ (n : ℝ) * M ^ s_G)
    (hY_le : ∀ u ∈ S_G, ∀ i : Fin n,
      normAbs u (L_G u i ⬝ᵥ x) ≤ N u * ⨆ j : Fin n, normAbs u (x j))
    (hdeltaL_pos : 0 < deltaL (fun u ↦ Matrix.of (L_G u)))
    (hW_nonneg : 0 ≤ Real.log ((∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u))))
    (hW_le : Real.log ((∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u))) ≤
      Real.log K_W + (2 * (n : ℝ) * (s_G : ℝ)) * Real.log M)
    (hT_gt : ((n : ℝ) + ε) * Real.log (twistedHeight (coordForms G n) 0 1 x) +
        Real.log ((∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u))) <
      ∑ u ∈ S_G, ∑ i : Fin n,
        -Real.log (normAbs u (L_G u i ⬝ᵥ x) / ((⨆ j : Fin n, normAbs u (x j)) * N u)))
    (hBM : B₀ * M ≤ twistedHeight (coordForms G n) 0 1 x) :
    ∃ c_star : Place G → Fin n → ℝ,
      (∀ u ∉ S_G, c_star u = 0) ∧
      (∑ u ∈ S_G, ∑ i : Fin n, c_star u i =
        Real.log (deltaL (fun u ↦ Matrix.of (L_G u))) /
          Real.log (twistedHeight (coordForms G n) 0 1 x)) ∧
      (∑ u ∈ S_G, ∑ i : Fin n, |c_star u i| ≤ C_int0) ∧
      twistedHeight L_G c_star (twistedHeight (coordForms G n) 0 1 x) x ≤
        twistedHeight (coordForms G n) 0 1 x ^ (-ε / (2 * (n : ℝ))) := by
  classical
  set Q : ℝ := twistedHeight (coordForms G n) 0 1 x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSG_pos : (0 : ℝ) < (S_G.card : ℝ) := Nat.cast_pos.mpr hSG_ne.card_pos
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hBM_ge2 : 2 ≤ B₀ * M := by nlinarith
  have hQ_ge2 : 2 ≤ Q := hBM_ge2.trans hBM
  have hQpos : 0 < Q := by linarith
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  let X : Place G → ℝ := fun u ↦ ⨆ j : Fin n, normAbs u (x j)
  let Y : Place G → Fin n → ℝ := fun u i ↦ normAbs u (L_G u i ⬝ᵥ x)
  have hX_pos (u : Place G) : 0 < X u := by
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hx
    exact (normAbs_pos u hm).trans_le
      (le_ciSup (f := fun i ↦ normAbs u (x i)) (Set.finite_range _).bddAbove m)
  have hY_pos (u : Place G) (hu : u ∈ S_G) (i : Fin n) : 0 < Y u i :=
    normAbs_pos u (hzero u hu i)
  let t : Place G → Fin n → ℝ := fun u i ↦ -Real.log (Y u i / (X u * N u))
  have ht_nonneg (u : Place G) (hu : u ∈ S_G) (i : Fin n) : 0 ≤ t u i := by
    have hden_pos : 0 < X u * N u := mul_pos (hX_pos u) (zero_lt_one.trans_le (hN_ge1 u hu))
    have hle1 : Y u i / (X u * N u) ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hY_le u hu i])
    exact neg_nonneg.mpr (Real.log_nonpos (div_pos (hY_pos u hu i) hden_pos).le hle1)
  let T : ℝ := ∑ u ∈ S_G, ∑ i : Fin n, t u i
  let W_tot : ℝ := Real.log ((∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u)))
  let R_mid : ℝ := ((n : ℝ) + ε / 2) * Real.log Q + W_tot
  have hRmid_pos : 0 < R_mid := by
    have h1 : 0 < ((n : ℝ) + ε / 2) * Real.log Q := mul_pos (by positivity) hlogQ_pos
    change 0 < ((n : ℝ) + ε / 2) * Real.log Q + W_tot
    linarith [hW_nonneg]
  have hRmid_lt_T : R_mid < T := by
    have h1 : R_mid < ((n : ℝ) + ε) * Real.log Q + W_tot := by
      simp only [R_mid]; nlinarith [hlogQ_pos]
    exact h1.trans hT_gt
  have hT_pos : 0 < T := hRmid_pos.trans hRmid_lt_T
  let s : Place G → Fin n → ℝ := fun u i ↦ (R_mid / T) * t u i
  have hs_nonneg (u : Place G) (hu : u ∈ S_G) (i : Fin n) : 0 ≤ s u i :=
    mul_nonneg (div_pos hRmid_pos hT_pos).le (ht_nonneg u hu i)
  have hs_le_t (u : Place G) (hu : u ∈ S_G) (i : Fin n) : s u i ≤ t u i :=
    mul_le_of_le_one_left (ht_nonneg u hu i) ((div_le_one hT_pos).mpr hRmid_lt_T.le)
  have hs_sum : ∑ u ∈ S_G, ∑ i : Fin n, s u i = R_mid := by
    simp only [s, ← Finset.mul_sum]
    exact div_mul_cancel₀ R_mid hT_pos.ne'
  let c_star : Place G → Fin n → ℝ := fun u i ↦
    if u ∈ S_G then
      (Real.log (N u) - s u i) / Real.log Q + (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)
    else 0
  have hlog_prodN :
      ∑ u ∈ S_G, (n : ℝ) * Real.log (N u) = Real.log (∏ u ∈ S_G, N u ^ n) := by
    rw [Real.log_prod fun u hu ↦ (pow_pos (zero_lt_one.trans_le (hN_ge1 u hu)) n).ne']
    exact Finset.sum_congr rfl fun u _ ↦ by rw [Real.log_pow]
  have hc_star_sum :
      ∑ u ∈ S_G, ∑ i : Fin n, c_star u i =
        Real.log (deltaL (fun u ↦ Matrix.of (L_G u))) / Real.log Q := by
    have h1 :
        ∑ u ∈ S_G, ∑ i : Fin n, c_star u i =
          (∑ u ∈ S_G, (n : ℝ) * Real.log (N u)) / Real.log Q -
            (∑ u ∈ S_G, ∑ i : Fin n, s u i) / Real.log Q + ((n : ℝ) + ε / 2) := by
      have hpart1 :
          ∑ u ∈ S_G, ∑ i : Fin n, c_star u i =
            (∑ u ∈ S_G, ∑ _i : Fin n, Real.log (N u) / Real.log Q) -
              (∑ u ∈ S_G, ∑ i : Fin n, s u i / Real.log Q) +
              ∑ u ∈ S_G, ∑ _i : Fin n, (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [c_star, hu, ↓reduceIte, sub_div]
      rw [hpart1]
      have ha : (∑ u ∈ S_G, ∑ _i : Fin n, Real.log (N u) / Real.log Q) =
          (∑ u ∈ S_G, (n : ℝ) * Real.log (N u)) / Real.log Q := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          ← mul_div_assoc, ← Finset.sum_div]
      have hb : (∑ u ∈ S_G, ∑ i : Fin n, s u i / Real.log Q) =
          (∑ u ∈ S_G, ∑ i : Fin n, s u i) / Real.log Q := by
        simp only [← Finset.sum_div]
      have hc : (∑ u ∈ S_G, ∑ _i : Fin n, (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) =
          (n : ℝ) + ε / 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        field_simp [hSG_pos.ne', hn_pos.ne']
      rw [ha, hb, hc]
    rw [h1, hlog_prodN, hs_sum]
    have hprodN_n_pos : 0 < ∏ u ∈ S_G, N u ^ n :=
      Finset.prod_pos fun u hu ↦ pow_pos (zero_lt_one.trans_le (hN_ge1 u hu)) n
    simp only [R_mid, W_tot, Real.log_div hprodN_n_pos.ne' hdeltaL_pos.ne']
    field_simp [hlogQ_pos.ne']
    ring
  have hc_star_abs : ∑ u ∈ S_G, ∑ i : Fin n, |c_star u i| ≤ C_int0 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ_ge2
    have hlogM_le : Real.log M ≤ Real.log Q :=
      Real.log_le_log hMpos ((by nlinarith : M ≤ B₀ * M).trans hBM)
    have hlogM_div : Real.log M / Real.log Q ≤ 1 := (div_le_one hlogQ_pos).mpr hlogM_le
    have hlog_prodN_le :
        Real.log (∏ u ∈ S_G, N u ^ n) ≤
          Real.log ((n : ℝ) ^ n) + (n : ℝ) * (s_G : ℝ) * Real.log M := by
      have h1 : ∏ u ∈ S_G, N u ^ n ≤ (n : ℝ) ^ n * M ^ (n * s_G) := by
        rw [Finset.prod_pow]
        calc (∏ u ∈ S_G, N u) ^ n ≤ ((n : ℝ) * M ^ s_G) ^ n :=
              pow_le_pow_left₀ (zero_le_one.trans hprodN_ge1) hprodN_le n
          _ = (n : ℝ) ^ n * M ^ (n * s_G) := by rw [mul_pow, ← pow_mul, mul_comm s_G n]
      have hpos : 0 < ∏ u ∈ S_G, N u ^ n :=
        Finset.prod_pos fun u hu ↦ pow_pos (zero_lt_one.trans_le (hN_ge1 u hu)) n
      calc Real.log (∏ u ∈ S_G, N u ^ n)
          ≤ Real.log ((n : ℝ) ^ n * M ^ (n * s_G)) := Real.log_le_log hpos h1
        _ = Real.log ((n : ℝ) ^ n) + (n : ℝ) * (s_G : ℝ) * Real.log M := by
            rw [Real.log_mul (pow_pos hn_pos n).ne' (pow_pos hMpos _).ne', Real.log_pow M]
            push_cast; ring
    have hlogN_div :
        Real.log (∏ u ∈ S_G, N u ^ n) / Real.log Q ≤
          Real.log ((n : ℝ) ^ n) / Real.log 2 + (n : ℝ) * (s_G : ℝ) := by
      have hln0 : 0 ≤ Real.log ((n : ℝ) ^ n) :=
        Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)))
      calc Real.log (∏ u ∈ S_G, N u ^ n) / Real.log Q
          ≤ (Real.log ((n : ℝ) ^ n) + (n : ℝ) * (s_G : ℝ) * Real.log M) / Real.log Q :=
            div_le_div_of_nonneg_right hlog_prodN_le hlogQ_pos.le
        _ = Real.log ((n : ℝ) ^ n) / Real.log Q +
              (n : ℝ) * (s_G : ℝ) * (Real.log M / Real.log Q) := by ring
        _ ≤ Real.log ((n : ℝ) ^ n) / Real.log 2 + (n : ℝ) * (s_G : ℝ) * 1 :=
            add_le_add (div_le_div_of_nonneg_left hln0 hlog2_pos hlog2_le)
              (mul_le_mul_of_nonneg_left hlogM_div (by positivity))
        _ = Real.log ((n : ℝ) ^ n) / Real.log 2 + (n : ℝ) * (s_G : ℝ) := by ring
    have hW_div : W_tot / Real.log Q ≤ Real.log K_W / Real.log 2 + 2 * (n : ℝ) * (s_G : ℝ) := by
      calc W_tot / Real.log Q
          ≤ (Real.log K_W + 2 * (n : ℝ) * (s_G : ℝ) * Real.log M) / Real.log Q :=
            div_le_div_of_nonneg_right hW_le hlogQ_pos.le
        _ = Real.log K_W / Real.log Q +
              2 * (n : ℝ) * (s_G : ℝ) * (Real.log M / Real.log Q) := by ring
        _ ≤ Real.log K_W / Real.log 2 + 2 * (n : ℝ) * (s_G : ℝ) * 1 :=
            add_le_add (div_le_div_of_nonneg_left (Real.log_nonneg hKW1) hlog2_pos hlog2_le)
              (mul_le_mul_of_nonneg_left hlogM_div (by positivity))
        _ = Real.log K_W / Real.log 2 + 2 * (n : ℝ) * (s_G : ℝ) := by ring
    have hsum_tri :
        ∑ u ∈ S_G, ∑ i : Fin n, |c_star u i| ≤
          Real.log (∏ u ∈ S_G, N u ^ n) / Real.log Q +
            W_tot / Real.log Q + 2 * ((n : ℝ) + ε / 2) := by
      calc ∑ u ∈ S_G, ∑ i : Fin n, |c_star u i|
          ≤ ∑ u ∈ S_G, ∑ i : Fin n,
              (Real.log (N u) / Real.log Q + s u i / Real.log Q +
                (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) := by
            refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun i _ ↦ ?_
            simp only [c_star, hu, ↓reduceIte, sub_div]
            have h1 : 0 ≤ Real.log (N u) / Real.log Q :=
              div_nonneg (Real.log_nonneg (hN_ge1 u hu)) hlogQ_pos.le
            have h2 : 0 ≤ s u i / Real.log Q := div_nonneg (hs_nonneg u hu i) hlogQ_pos.le
            have h3 : 0 ≤ (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ) := by positivity
            calc |Real.log (N u) / Real.log Q - s u i / Real.log Q +
                    (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)|
                ≤ |Real.log (N u) / Real.log Q - s u i / Real.log Q| +
                    |(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)| := abs_add_le _ _
              _ ≤ (|Real.log (N u) / Real.log Q| + |s u i / Real.log Q|) +
                    |(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)| := by gcongr; exact abs_sub _ _
              _ = Real.log (N u) / Real.log Q + s u i / Real.log Q +
                    (1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ) := by
                  rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
        _ = (∑ u ∈ S_G, (n : ℝ) * Real.log (N u)) / Real.log Q +
              (∑ u ∈ S_G, ∑ i : Fin n, s u i) / Real.log Q + ((n : ℝ) + ε / 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
              Fintype.card_fin, ← mul_div_assoc, ← Finset.sum_div]
            congr 1
            field_simp [hSG_pos.ne', hn_pos.ne']
        _ = Real.log (∏ u ∈ S_G, N u ^ n) / Real.log Q + W_tot / Real.log Q +
              2 * ((n : ℝ) + ε / 2) := by
            rw [hlog_prodN, hs_sum]
            simp only [R_mid]
            field_simp [hlogQ_pos.ne']
            ring
    calc ∑ u ∈ S_G, ∑ i : Fin n, |c_star u i|
        ≤ Real.log (∏ u ∈ S_G, N u ^ n) / Real.log Q + W_tot / Real.log Q +
            2 * ((n : ℝ) + ε / 2) := hsum_tri
      _ ≤ (Real.log ((n : ℝ) ^ n) / Real.log 2 + (n : ℝ) * (s_G : ℝ)) +
            (Real.log K_W / Real.log 2 + 2 * (n : ℝ) * (s_G : ℝ)) + (2 * (n : ℝ) + 1) := by
          linarith
      _ = C_int0 := by rw [hCint0_eq]; ring
  have htw_star : twistedHeight L_G c_star Q x ≤ Q ^ (-ε / (2 * (n : ℝ))) := by
    have h1 := twistedHeight_le_mul_prod_of_local c_star
      (fun _ ↦ Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)))
      hL hLout (fun u hu ↦ by ext i; simp [c_star, hu]) hx hQpos
      (fun _ _ ↦ Real.rpow_nonneg hQpos.le _)
      (fun u hu i ↦ by
        have hNu_pos : 0 < N u := zero_lt_one.trans_le (hN_ge1 u hu)
        have hden_pos : 0 < X u * N u := mul_pos (hX_pos u) hNu_pos
        have hY_eq : Y u i = X u * N u * Real.exp (-t u i) := by
          simp only [t, neg_neg, Real.exp_log (div_pos (hY_pos u hu i) hden_pos)]
          exact (mul_div_cancel₀ _ hden_pos.ne').symm
        have hNinv : (N u)⁻¹ = Real.exp (-Real.log (N u)) := by
          rw [Real.exp_neg, Real.exp_log hNu_pos]
        have hQ_eq :
            Q ^ (-c_star u i) =
              (N u)⁻¹ * Real.exp (s u i) * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) := by
          simp only [c_star, hu, ↓reduceIte]
          rw [hNinv, Real.rpow_def_of_pos hQpos, Real.rpow_def_of_pos hQpos,
            ← Real.exp_add, ← Real.exp_add]
          congr 1
          field_simp [hlogQ_pos.ne']
          ring
        change Y u i * Q ^ (-c_star u i) ≤
          X u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ))
        rw [hY_eq, hQ_eq]
        have hexp_le : Real.exp (-t u i) * Real.exp (s u i) ≤ 1 := by
          rw [← Real.exp_add]
          exact Real.exp_le_one_iff.mpr (by linarith [hs_le_t u hu i])
        calc X u * N u * Real.exp (-t u i) *
                ((N u)⁻¹ * Real.exp (s u i) *
                  Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)))
            = X u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) *
                (Real.exp (-t u i) * Real.exp (s u i)) := by
              have hNne : N u ≠ 0 := hNu_pos.ne'
              field_simp [hNne]
          _ ≤ X u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg (hX_pos u).le (Real.rpow_nonneg hQpos.le _))
          _ = X u * Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) := mul_one _)
    have hprod_Q :
        ∏ _u ∈ S_G, Q ^ (-(1 + ε / (2 * (n : ℝ))) / (S_G.card : ℝ)) =
          Q ^ (-(1 + ε / (2 * (n : ℝ)))) := by
      rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
      congr 1
      field_simp [hSG_pos.ne']
    calc twistedHeight L_G c_star Q x
        ≤ Q * Q ^ (-(1 + ε / (2 * (n : ℝ)))) := by rwa [hprod_Q] at h1
      _ = Q ^ (-ε / (2 * (n : ℝ))) := by
          conv_lhs => arg 1; rw [← Real.rpow_one Q]
          rw [← Real.rpow_add hQpos]; congr 1; ring
  exact ⟨c_star, fun u hu ↦ by ext i; simp [c_star, hu], hc_star_sum, hc_star_abs, htw_star⟩

/-- Intermediate-regime floor discretization and log-grid transfer from `Q` to `Rj`. -/
private theorem intermediate_grid_step {G : Type*} [Field G] [NumberField G]
    [DecidableEq (Place G)]
    {n s_G K_mid : ℕ} (hn : 2 ≤ n) (hsG : 1 ≤ s_G) (hK_mid1 : 1 ≤ K_mid)
    {ε M B₀ C_int0 C_int η_mid γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hM1 : 1 ≤ M) (hB₀_ge2 : 2 ≤ B₀)
    (hB₀_fac : (2 * (n.factorial : ℝ)) ^ (4 / ε) ≤ B₀)
    (hCint0_ge1 : 1 ≤ C_int0) (hCint_eq : C_int = C_int0 + 1)
    (hη_eq : η_mid = ε / (12 * (n : ℝ) * (s_G : ℝ)))
    (hγ_eq : γ = ε / (24 * (n : ℝ) * C_int))
    {S_G : Finset (Place G)} (hSG_card : S_G.card ≤ s_G)
    {L_G : Place G → Fin n → Fin n → G} {c_star : Place G → Fin n → ℝ} {x : Fin n → G}
    (hL : ∀ u, LinearIndependent G (L_G u))
    (hLout : ∀ u ∉ S_G, L_G u = coordForms G n u)
    (hx : x ≠ 0)
    (hdeltaL_pos : 0 < deltaL (fun u ↦ Matrix.of (L_G u)))
    (hc_star_out : ∀ u ∉ S_G, c_star u = 0)
    (hc_star_sum : ∑ u ∈ S_G, ∑ i : Fin n, c_star u i =
      Real.log (deltaL (fun u ↦ Matrix.of (L_G u))) /
        Real.log (twistedHeight (coordForms G n) 0 1 x))
    (hc_star_abs : ∑ u ∈ S_G, ∑ i : Fin n, |c_star u i| ≤ C_int0)
    (htw_star : twistedHeight L_G c_star (twistedHeight (coordForms G n) 0 1 x) x ≤
      twistedHeight (coordForms G n) 0 1 x ^ (-ε / (2 * (n : ℝ))))
    (hBM : B₀ * M ≤ twistedHeight (coordForms G n) 0 1 x)
    (hQ_le_top : twistedHeight (coordForms G n) 0 1 x ≤ (B₀ * M) ^ ((1 + γ) ^ K_mid)) :
    ∃ (j : Fin K_mid) (k : S_G → Fin n → ℤ),
      let c : Place G → Fin n → ℝ :=
        fun u i ↦ if hu : u ∈ S_G then (k ⟨u, hu⟩ i : ℝ) * η_mid else 0
      let Rj : ℝ := (B₀ * M) ^ ((1 + γ) ^ j.1)
      (∀ (u : S_G) (i : Fin n), |(k u i : ℝ)| ≤ C_int / η_mid) ∧
      (n.factorial : ℝ) * (Rj ^ (-3 * ε / (8 * (n : ℝ)))) ^ n <
        twistedSubspaceDet L_G c Rj ⊤ ∧
      twistedHeight L_G c Rj x ≤ Rj ^ (-3 * ε / (8 * (n : ℝ))) := by
  set Q : ℝ := twistedHeight (coordForms G n) 0 1 x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsG_pos : (0 : ℝ) < (s_G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSG_le_r : (S_G.card : ℝ) ≤ (s_G : ℝ) := by exact_mod_cast hSG_card
  have hBM_ge2 : 2 ≤ B₀ * M := by nlinarith
  have hBM_ge1 : 1 ≤ B₀ * M := by linarith
  have hQ_ge2 : 2 ≤ Q := hBM_ge2.trans hBM
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hCint_pos : 0 < C_int := by linarith
  have hη_mid_pos : 0 < η_mid := by rw [hη_eq]; positivity
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  obtain ⟨j, hj_lo, hj_hi⟩ := exists_fin_rpow_interval hBM_ge1 hK_mid1 hBM hQ_le_top
  set Rj : ℝ := (B₀ * M) ^ ((1 + γ) ^ j.1)
  have hRj_ge_BM : B₀ * M ≤ Rj := by
    have h1 : (1 : ℝ) ≤ (1 + γ) ^ j.1 := one_le_pow₀ (by linarith)
    calc B₀ * M = (B₀ * M) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (B₀ * M) ^ ((1 + γ) ^ j.1) := Real.rpow_le_rpow_of_exponent_le hBM_ge1 h1
  have hRj_ge_B₀ : B₀ ≤ Rj := (by nlinarith : B₀ ≤ B₀ * M).trans hRj_ge_BM
  have hRj1 : 1 ≤ Rj := by linarith
  have hRj_pos : 0 < Rj := by linarith
  obtain ⟨k, hkle, hksub, hkabs, hkbound⟩ :=
    exists_floor_grid_approx c_star hη_mid_pos hc_star_abs
  let c : Place G → Fin n → ℝ :=
    fun u i ↦ if hu : u ∈ S_G then (k ⟨u, hu⟩ i : ℝ) * η_mid else 0
  have hc_out : ∀ u ∉ S_G, c u = 0 := fun u hu ↦ by ext i; simp [c, hu]
  have hSeta_le1 : ((S_G.card : ℝ) * (n : ℝ)) * η_mid ≤ 1 := by
    calc ((S_G.card : ℝ) * (n : ℝ)) * η_mid
        ≤ ((s_G : ℝ) * (n : ℝ)) * η_mid := by gcongr
      _ = ε / 12 := by rw [hη_eq]; field_simp [hn_pos.ne', hsG_pos.ne']
      _ ≤ 1 := by linarith
  have hk_abs_le : ∑ u ∈ S_G, ∑ i : Fin n, |c u i| ≤ C_int := by linarith
  have htw_kQ : twistedHeight L_G c Q x ≤ Q ^ (-5 * ε / (12 * (n : ℝ))) := by
    have hpert := twistedHeight_le_rpow_mul_of_sub_le hL hLout hc_star_out hc_out hQ1 hksub hx
    have hSeta : (S_G.card : ℝ) * η_mid ≤ ε / (12 * (n : ℝ)) := by
      calc (S_G.card : ℝ) * η_mid ≤ (s_G : ℝ) * η_mid :=
            mul_le_mul_of_nonneg_right hSG_le_r hη_mid_pos.le
        _ = ε / (12 * (n : ℝ)) := by rw [hη_eq]; field_simp [hsG_pos.ne']
    calc twistedHeight L_G c Q x
        ≤ Q ^ ((S_G.card : ℝ) * η_mid) * twistedHeight L_G c_star Q x := hpert
      _ ≤ Q ^ (ε / (12 * (n : ℝ))) * Q ^ (-ε / (2 * (n : ℝ))) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hQ1 hSeta) htw_star
            (twistedHeight_nonneg hQpos.le _) (Real.rpow_nonneg hQpos.le _)
      _ = Q ^ (-5 * ε / (12 * (n : ℝ))) := by
          rw [← Real.rpow_add hQpos]; congr 1; ring
  have htw_kRj : twistedHeight L_G c Rj x ≤ Rj ^ (-3 * ε / (8 * (n : ℝ))) := by
    have hscale := twistedHeight_le_rpow_mul_twistedHeight hL hLout hc_out hk_abs_le hRj1
      hγ_pos.le hj_lo hj_hi hx
    have hQ_to_Rj : Q ^ (-5 * ε / (12 * (n : ℝ))) ≤ Rj ^ (-5 * ε / (12 * (n : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hRj_pos hj_lo (by
        have hpos : 0 ≤ 5 * ε / (12 * (n : ℝ)) := by positivity
        rw [neg_mul, neg_div]
        linarith)
    have hγC : γ * C_int = ε / (24 * (n : ℝ)) := by
      rw [hγ_eq]; field_simp [hCint_pos.ne']
    calc twistedHeight L_G c Rj x
        ≤ Rj ^ (γ * C_int) * twistedHeight L_G c Q x := hscale
      _ ≤ Rj ^ (ε / (24 * (n : ℝ))) * Rj ^ (-5 * ε / (12 * (n : ℝ))) := by
          rw [hγC]
          exact mul_le_mul_of_nonneg_left (htw_kQ.trans hQ_to_Rj) (Real.rpow_nonneg hRj_pos.le _)
      _ = Rj ^ (-3 * ε / (8 * (n : ℝ))) := by
          rw [← Real.rpow_add hRj_pos]; congr 1; ring
  have hdet_Q_ge1 : 1 ≤ twistedSubspaceDet L_G c Q ⊤ := by
    rw [twistedSubspaceDet_top hL hLout hc_out hQpos]
    have hsum_le : ∑ u ∈ S_G, ∑ i : Fin n, c u i ≤
        Real.log (deltaL (fun u ↦ Matrix.of (L_G u))) / Real.log Q := by
      rw [← hc_star_sum]
      exact Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun i _ ↦ hkle u hu i
    calc (1 : ℝ) = deltaL (fun u ↦ Matrix.of (L_G u)) *
            Q ^ (-(Real.log (deltaL (fun u ↦ Matrix.of (L_G u))) / Real.log Q)) := by
          rw [Real.rpow_def_of_pos hQpos]
          have h1 : Real.log Q * -(Real.log (deltaL (fun u ↦ Matrix.of (L_G u))) / Real.log Q) =
              -Real.log (deltaL (fun u ↦ Matrix.of (L_G u))) := by
            field_simp [hlogQ_pos.ne']
          rw [h1, Real.exp_neg, Real.exp_log hdeltaL_pos, mul_inv_cancel₀ hdeltaL_pos.ne']
      _ ≤ deltaL (fun u ↦ Matrix.of (L_G u)) * Q ^ (-∑ u ∈ S_G, ∑ i : Fin n, c u i) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hQ1 (neg_le_neg hsum_le)) hdeltaL_pos.le
  have hdet_Rj_ge : Rj ^ (-ε / (24 * (n : ℝ))) ≤ twistedSubspaceDet L_G c Rj ⊤ := by
    rw [twistedSubspaceDet_top hL hLout hc_out hRj_pos]
    rw [twistedSubspaceDet_top hL hLout hc_out hQpos] at hdet_Q_ge1
    set S_c : ℝ := ∑ u ∈ S_G, ∑ i : Fin n, c u i
    have hSc_ge : -C_int ≤ S_c := by
      have h1 : |S_c| ≤ C_int := by
        calc |S_c| ≤ ∑ u ∈ S_G, |∑ i : Fin n, c u i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u ∈ S_G, ∑ i : Fin n, |c u i| :=
              Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ C_int := hk_abs_le
      linarith [(abs_le.mp h1).1]
    have hratio_ge1 : 1 ≤ Q / Rj := (one_le_div hRj_pos).mpr hj_lo
    have hratio_le : Q / Rj ≤ Rj ^ γ := by
      rw [div_le_iff₀ hRj_pos, mul_comm, ← Real.rpow_one_add' hRj_pos.le (by linarith)]
      exact hj_hi
    have hratio_rpow : Rj ^ (-ε / (24 * (n : ℝ))) ≤ (Q / Rj) ^ S_c := by
      have hγC : -(γ * C_int) = -ε / (24 * (n : ℝ)) := by
        rw [hγ_eq]; field_simp [hCint_pos.ne']
      calc Rj ^ (-ε / (24 * (n : ℝ))) = (Rj ^ γ) ^ (-C_int) := by
            rw [← Real.rpow_mul hRj_pos.le, mul_neg, hγC]
        _ ≤ (Q / Rj) ^ (-C_int) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hQpos hRj_pos) hratio_le (by linarith)
        _ ≤ (Q / Rj) ^ S_c := Real.rpow_le_rpow_of_exponent_le hratio_ge1 hSc_ge
    have hrel :
        deltaL (fun u ↦ Matrix.of (L_G u)) * Rj ^ (-S_c) =
          (Q / Rj) ^ S_c * (deltaL (fun u ↦ Matrix.of (L_G u)) * Q ^ (-S_c)) := by
      rw [Real.div_rpow hQpos.le hRj_pos.le, Real.rpow_neg hRj_pos.le, Real.rpow_neg hQpos.le]
      have hQne : Q ^ S_c ≠ 0 := (Real.rpow_pos_of_pos hQpos _).ne'
      have hRne : Rj ^ S_c ≠ 0 := (Real.rpow_pos_of_pos hRj_pos _).ne'
      field_simp [hQne, hRne]
    rw [hrel]
    calc Rj ^ (-ε / (24 * (n : ℝ))) = Rj ^ (-ε / (24 * (n : ℝ))) * 1 := (mul_one _).symm
      _ ≤ (Q / Rj) ^ S_c * (deltaL (fun u ↦ Matrix.of (L_G u)) * Q ^ (-S_c)) :=
          mul_le_mul hratio_rpow hdet_Q_ge1 zero_le_one
            (Real.rpow_nonneg (div_pos hQpos hRj_pos).le _)
  have hdet_strict :
      (n.factorial : ℝ) * (Rj ^ (-3 * ε / (8 * (n : ℝ)))) ^ n <
        twistedSubspaceDet L_G c Rj ⊤ := by
    have hfac_lt : (n.factorial : ℝ) < Rj ^ (ε / 4) := by
      have h2fac : 2 * (n.factorial : ℝ) ≤ Rj ^ (ε / 4) := by
        calc 2 * (n.factorial : ℝ)
            = ((2 * (n.factorial : ℝ)) ^ (4 / ε)) ^ (ε / 4) := by
              rw [← Real.rpow_mul (by positivity)]
              have h1 : (4 / ε) * (ε / 4) = 1 := by field_simp
              rw [h1, Real.rpow_one]
          _ ≤ B₀ ^ (ε / 4) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hB₀_fac (by positivity)
          _ ≤ Rj ^ (ε / 4) := Real.rpow_le_rpow (by linarith) hRj_ge_B₀ (by positivity)
      have hfp : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      linarith
    have hpow_eq : (Rj ^ (-3 * ε / (8 * (n : ℝ)))) ^ n = Rj ^ (-3 * ε / 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRj_pos.le]
      congr 1; field_simp [hn_pos.ne']
    have hexp_le : ε / 4 + (-3 * ε / 8) ≤ -ε / (24 * (n : ℝ)) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : ε / (24 * (n : ℝ)) ≤ ε / 48 :=
        div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
      rw [neg_div]
      linarith
    calc (n.factorial : ℝ) * (Rj ^ (-3 * ε / (8 * (n : ℝ)))) ^ n
        = (n.factorial : ℝ) * Rj ^ (-3 * ε / 8) := by rw [hpow_eq]
      _ < Rj ^ (ε / 4) * Rj ^ (-3 * ε / 8) :=
          mul_lt_mul_of_pos_right hfac_lt (Real.rpow_pos_of_pos hRj_pos _)
      _ = Rj ^ (ε / 4 + (-3 * ε / 8)) := (Real.rpow_add hRj_pos _ _).symm
      _ ≤ Rj ^ (-ε / (24 * (n : ℝ))) := Real.rpow_le_rpow_of_exponent_le hRj1 hexp_le
      _ ≤ twistedSubspaceDet L_G c Rj ⊤ := hdet_Rj_ge
  refine ⟨j, k, fun u i ↦ ?_, hdet_strict, htw_kRj⟩
  calc |(k u i : ℝ)| ≤ (C_int0 + ((S_G.card : ℝ) * (n : ℝ)) * η_mid) / η_mid := hkbound u i
    _ ≤ C_int / η_mid := div_le_div_of_nonneg_right (by linarith) hη_mid_pos.le

/-- **Single-number-field Quantitative Subspace Covering**: for every `n ≥ 2`, `s_G ≥ 1`, and
`0 < ε < 1`, there exist constants `t₀ ≥ 1` and `B₀ ≥ 2` depending only on `(n, s_G, ε)` such that
for every number field `G : Type w`, every nonempty finite set `S_G` of places with
`S_G.card ≤ s_G`, every `M ≥ 1`, and every normalized invertible system `L_G` supported on `S_G`
with row heights `≤ M`, all nonzero `x ∈ G^n` with `B₀ * M ≤ H(x)` satisfying the determinant-
normalized Subspace inequality lie in at most `t₀` nonzero `G`-hyperplanes. -/
theorem exists_hyperplanes_subspace_numberField.{w}
    {n s_G : ℕ} (hn : 2 ≤ n) (hsG : 1 ≤ s_G) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (t₀ : ℕ) (B₀ : ℝ), 1 ≤ t₀ ∧ 2 ≤ B₀ ∧
      ∀ (G : Type w) [Field G] [NumberField G]
        (S_G : Finset (Place G)), S_G.Nonempty → S_G.card ≤ s_G →
        ∀ (M : ℝ), 1 ≤ M →
        ∀ (L_G : Place G → Fin n → Fin n → G),
          (∀ u, LinearIndependent G (L_G u)) →
          (∀ u ∉ S_G, L_G u = coordForms G n u) →
          (∀ u ∈ S_G, ∀ i : Fin n, ∃ j : Fin n, L_G u i j = 1) →
          (∀ u ∈ S_G, ∀ i : Fin n, twistedHeight (coordForms G n) 0 1 (L_G u i) ≤ M) →
          ∃ ℋ : Finset (Module.Dual G (Fin n → G)),
            ℋ.card ≤ t₀ ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
            ∀ x : Fin n → G, x ≠ 0 →
              B₀ * M ≤ twistedHeight (coordForms G n) 0 1 x →
              (∏ u ∈ S_G, ∏ i : Fin n,
                normAbs u (L_G u i ⬝ᵥ x) / ⨆ j : Fin n, normAbs u (x j)) <
                deltaL (fun u ↦ Matrix.of (L_G u)) *
                  twistedHeight (coordForms G n) 0 1 x ^ (-(n : ℝ) - ε) →
              ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_lg : 0 < ε / (8 * (n : ℝ)) := by positivity
  have hCc_lg : (1 : ℝ) ≤ 2 * (n : ℝ) + 4 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨t_lg, C_lg, E_lg, ht_lg1, hClg2, hElg0, hlarge_thm⟩ :=
    exists_hyperplanes_twisted_large.{w} (n := n) (s := s_G) hn hCc_lg hδ_lg
  set η_lg : ℝ := ε / (8 * (n : ℝ) * (s_G : ℝ)) with hη_lg_def
  set B_lg : ℕ := Nat.ceil ((2 * (n : ℝ) + 2) / η_lg) with hB_lg_def
  set C_cut : ℝ := max C_lg ((n : ℝ) ^ (4 * (n : ℝ) / ε)) with hC_cut_def
  set E_cut : ℝ := max E_lg (4 * (n : ℝ) * (s_G : ℝ) / ε) with hE_cut_def
  have hCcut2 : 2 ≤ C_cut := hClg2.trans (le_max_left _ _)
  have hEcut0 : 0 ≤ E_cut := hElg0.trans (le_max_left _ _)
  set K_W : ℝ := (n : ℝ) ^ n * (n.factorial : ℝ) ^ s_G with hK_W_def
  have hKW1 : 1 ≤ K_W := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)))
    (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos n)))
  set C_int0 : ℝ :=
    Real.log ((n : ℝ) ^ n) / Real.log 2 + Real.log K_W / Real.log 2 +
      3 * (n : ℝ) * (s_G : ℝ) + 2 * (n : ℝ) + 1 with hC_int0_def
  have hCint0_ge1 : 1 ≤ C_int0 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ Real.log ((n : ℝ) ^ n) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)))) hlog2.le
    have h2 : 0 ≤ Real.log K_W / Real.log 2 := div_nonneg (Real.log_nonneg hKW1) hlog2.le
    have h3 : 0 ≤ 3 * (n : ℝ) * (s_G : ℝ) := by positivity
    linarith only [h1, h2, h3, hn_pos, hC_int0_def]
  set η_mid : ℝ := ε / (12 * (n : ℝ) * (s_G : ℝ)) with hη_mid_def
  set C_int : ℝ := C_int0 + 1 with hC_int_def
  have hCint_pos : 0 < C_int := by linarith only [hCint0_ge1, hC_int_def]
  set B_mid : ℕ := Nat.ceil (C_int / η_mid) with hB_mid_def
  set γ : ℝ := ε / (24 * (n : ℝ) * C_int) with hγ_def
  have hγ_pos : 0 < γ := by rw [hγ_def]; positivity
  obtain ⟨K_mid_raw, hK_mid_raw⟩ :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by linarith : (1 : ℝ) < 1 + γ))
      (E_cut + 1)).exists
  set K_mid : ℕ := max 1 K_mid_raw with hK_mid_def
  have hK_mid1 : 1 ≤ K_mid := le_max_left 1 _
  have hK_mid_ge : E_cut + 1 ≤ (1 + γ) ^ K_mid :=
    hK_mid_raw.trans (pow_le_pow_right₀ (by linarith) (le_max_right 1 _))
  set B₀ : ℝ := max C_cut ((2 * (n.factorial : ℝ)) ^ (4 / ε)) with hB₀_def
  have hB₀_ge2 : 2 ≤ B₀ := hCcut2.trans (le_max_left _ _)
  let t₀ : ℕ :=
    max 1 (s_G * n + ((2 * B_lg + 1) ^ n) ^ s_G * t_lg +
      K_mid * ((2 * B_mid + 1) ^ n) ^ s_G)
  refine ⟨t₀, B₀, le_max_left 1 _, hB₀_ge2, ?_⟩
  intro G _ _ S_G hSG_ne hSG_card M hM1 L_G hL hLout hLnorm hM
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  -- Local normalization factors `N u` for `u ∈ S_G`
  let N : Place G → ℝ := fun u ↦
    placeArchFactor (n : ℝ) u * ⨆ i : Fin n, ⨆ j : Fin n, normAbs u (L_G u i j)
  have hN_ge1 (u : Place G) (hu : u ∈ S_G) : 1 ≤ N u := by
    refine one_le_mul_of_one_le_of_one_le
      (one_le_placeArchFactor (by exact_mod_cast (by omega : 1 ≤ n)) u) ?_
    let i0 : Fin n := ⟨0, by omega⟩
    exact (one_le_iSup_normAbs_of_exists_eq_one (hLnorm u hu i0) u).trans
      (le_ciSup (f := fun i : Fin n ↦ ⨆ j : Fin n, normAbs u (L_G u i j))
        (Set.finite_range _).bddAbove i0)
  have hN_le (u : Place G) (hu : u ∈ S_G) : N u ≤ placeArchFactor (n : ℝ) u * M := by
    refine mul_le_mul_of_nonneg_left ?_
      (zero_le_one.trans (one_le_placeArchFactor (by exact_mod_cast (by omega : 1 ≤ n)) u))
    refine Real.iSup_le (fun i ↦ ?_) hMpos.le
    exact (iSup_normAbs_le_twistedHeight_of_exists_eq_one (hLnorm u hu i) u).trans (hM u hu i)
  have hprodN_ge1 : 1 ≤ ∏ u ∈ S_G, N u := one_le_finset_prod fun u hu ↦ hN_ge1 u hu
  have hprodN_le : ∏ u ∈ S_G, N u ≤ (n : ℝ) * M ^ s_G := by
    calc ∏ u ∈ S_G, N u
        ≤ ∏ u ∈ S_G, (placeArchFactor (n : ℝ) u * M) :=
          Finset.prod_le_prod₀ (fun u hu ↦ zero_le_one.trans (hN_ge1 u hu)) fun u hu ↦ hN_le u hu
      _ = (∏ u ∈ S_G, placeArchFactor (n : ℝ) u) * M ^ S_G.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ (n : ℝ) * M ^ s_G :=
          mul_le_mul (prod_placeArchFactor_le (by exact_mod_cast (by omega : 1 ≤ n)) S_G)
            (pow_le_pow_right₀ hM1 hSG_card) (by positivity) (by positivity)
  -- Determinant bounds for `L_G`
  have hdet_ne (u : Place G) : (Matrix.of (L_G u)).det ≠ 0 := by
    rw [← Pi.basisFun_det_apply]
    exact ((Module.Basis.is_basis_iff_det (Pi.basisFun G (Fin n))).mp
      ⟨hL u, (hL u).span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have hdeltaL_eq :
      deltaL (fun u ↦ Matrix.of (L_G u)) = ∏ u ∈ S_G, normAbs u (Matrix.of (L_G u)).det := by
    rw [deltaL_def]
    refine finprod_eq_prod_of_mulSupport_subset _ fun u hu ↦ ?_
    by_contra huS
    have hmat : Matrix.of (L_G u) = (1 : Matrix (Fin n) (Fin n) G) := by
      ext i j
      rw [Matrix.of_apply, hLout u huS, coordForms_apply, Matrix.one_apply, Pi.single_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    exact hu (by simp [hmat])
  have hdeltaL_pos : 0 < deltaL (fun u ↦ Matrix.of (L_G u)) := by
    rw [hdeltaL_eq]
    exact Finset.prod_pos fun u _ ↦ normAbs_pos u (hdet_ne u)
  have hdeltaL_le : deltaL (fun u ↦ Matrix.of (L_G u)) ≤ ∏ u ∈ S_G, N u ^ n := by
    rw [hdeltaL_eq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ normAbs_nonneg _ _) fun u _ ↦ ?_
    have hle1 := normAbs_det_le_prod_iSup u (L_G u)
    have hpf_le : placeArchFactor (n.factorial : ℝ) u ≤ placeArchFactor (n : ℝ) u ^ n := by
      rw [← placeArchFactor_pow (Nat.cast_nonneg n) n u]
      refine placeArchFactor_mono (Nat.cast_nonneg _) ?_ u
      exact_mod_cast nat_factorial_le_pow n
    have hrow_le :
        (∏ i : Fin n, ⨆ j : Fin n, normAbs u (L_G u i j)) ≤
          (⨆ i : Fin n, ⨆ j : Fin n, normAbs u (L_G u i j)) ^ n := by
      calc ∏ i : Fin n, ⨆ j : Fin n, normAbs u (L_G u i j)
          ≤ ∏ _i : Fin n, ⨆ i' : Fin n, ⨆ j : Fin n, normAbs u (L_G u i' j) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
              fun i _ ↦ le_ciSup (f := fun i' ↦ ⨆ j, normAbs u (L_G u i' j))
                (Set.finite_range _).bddAbove i
        _ = (⨆ i : Fin n, ⨆ j : Fin n, normAbs u (L_G u i j)) ^ n := by simp
    calc normAbs u (Matrix.of (L_G u)).det
        ≤ placeArchFactor (n.factorial : ℝ) u *
            ∏ i : Fin n, ⨆ j : Fin n, normAbs u (L_G u i j) := hle1
      _ ≤ placeArchFactor (n : ℝ) u ^ n *
            (⨆ i : Fin n, ⨆ j : Fin n, normAbs u (L_G u i j)) ^ n :=
          mul_le_mul hpf_le hrow_le
            (Finset.prod_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
            (pow_nonneg (zero_le_one.trans (one_le_placeArchFactor
              (by exact_mod_cast (by omega : 1 ≤ n)) u)) n)
      _ = N u ^ n := by simp [N, mul_pow]
  have hdeltaL_ge :
      ((n.factorial : ℝ) * M ^ n) ^ (-(s_G : ℝ)) ≤ deltaL (fun u ↦ Matrix.of (L_G u)) := by
    have hbase1 : 1 ≤ (n.factorial : ℝ) * M ^ n :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos n)) (one_le_pow₀ hM1)
    have hbase_pos : 0 < (n.factorial : ℝ) * M ^ n := zero_lt_one.trans_le hbase1
    have hSG_le_r : (S_G.card : ℝ) ≤ (s_G : ℝ) := by exact_mod_cast hSG_card
    rw [hdeltaL_eq]
    calc ((n.factorial : ℝ) * M ^ n) ^ (-(s_G : ℝ))
        ≤ ((n.factorial : ℝ) * M ^ n) ^ (-(S_G.card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith only [hSG_le_r])
      _ = (((n.factorial : ℝ) * M ^ n)⁻¹) ^ S_G.card := by
          rw [Real.rpow_neg hbase_pos.le, Real.rpow_natCast, inv_pow]
      _ = ∏ _u ∈ S_G, ((n.factorial : ℝ) * M ^ n)⁻¹ := (Finset.prod_const _).symm
      _ ≤ ∏ u ∈ S_G, normAbs u (Matrix.of (L_G u)).det :=
          Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr hbase_pos.le) fun u hu ↦
            inv_factorial_mul_pow_le_normAbs_det u hM1 (hdet_ne u) (hLnorm u hu) (hM u hu)
  let W_tot : ℝ := Real.log ((∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u)))
  have hW_nonneg : 0 ≤ W_tot := Real.log_nonneg ((one_le_div hdeltaL_pos).mpr hdeltaL_le)
  have hW_le : W_tot ≤ Real.log K_W + (2 * (n : ℝ) * (s_G : ℝ)) * Real.log M := by
    have hratio_le :
        (∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u)) ≤
          K_W * M ^ (2 * n * s_G) := by
      have hnum : ∏ u ∈ S_G, N u ^ n ≤ (n : ℝ) ^ n * M ^ (n * s_G) := by
        rw [Finset.prod_pow]
        calc (∏ u ∈ S_G, N u) ^ n ≤ ((n : ℝ) * M ^ s_G) ^ n :=
              pow_le_pow_left₀ (zero_le_one.trans hprodN_ge1) hprodN_le n
          _ = (n : ℝ) ^ n * M ^ (n * s_G) := by rw [mul_pow, ← pow_mul, mul_comm s_G n]
      have hden_inv :
          (deltaL (fun u ↦ Matrix.of (L_G u)))⁻¹ ≤ ((n.factorial : ℝ) * M ^ n) ^ s_G := by
        have hpos1 : 0 < ((n.factorial : ℝ) * M ^ n) ^ (-(s_G : ℝ)) :=
          Real.rpow_pos_of_pos (by positivity) _
        have hinv := inv_anti₀ hpos1 hdeltaL_ge
        rwa [← Real.rpow_neg (by positivity), neg_neg, Real.rpow_natCast] at hinv
      rw [div_eq_mul_inv]
      calc (∏ u ∈ S_G, N u ^ n) * (deltaL (fun u ↦ Matrix.of (L_G u)))⁻¹
          ≤ ((n : ℝ) ^ n * M ^ (n * s_G)) * ((n.factorial : ℝ) * M ^ n) ^ s_G :=
            mul_le_mul hnum hden_inv (inv_nonneg.mpr hdeltaL_pos.le) (by positivity)
        _ = K_W * M ^ (2 * n * s_G) := by
            rw [hK_W_def, mul_pow, ← pow_mul]
            have hexp : M ^ (n * s_G) * M ^ (n * s_G) = M ^ (2 * n * s_G) := by
              rw [← pow_add]; congr 1; ring
            calc (n : ℝ) ^ n * M ^ (n * s_G) * ((n.factorial : ℝ) ^ s_G * M ^ (n * s_G))
                = ((n : ℝ) ^ n * (n.factorial : ℝ) ^ s_G) * (M ^ (n * s_G) * M ^ (n * s_G)) := by
                  ring
              _ = (n : ℝ) ^ n * (n.factorial : ℝ) ^ s_G * M ^ (2 * n * s_G) := by rw [hexp]
    have hratio_pos : 0 < (∏ u ∈ S_G, N u ^ n) / deltaL (fun u ↦ Matrix.of (L_G u)) :=
      div_pos (Finset.prod_pos fun u hu ↦ pow_pos (zero_lt_one.trans_le (hN_ge1 u hu)) n)
        hdeltaL_pos
    calc W_tot ≤ Real.log (K_W * M ^ (2 * n * s_G)) := Real.log_le_log hratio_pos hratio_le
      _ = Real.log K_W + Real.log (M ^ (2 * n * s_G)) :=
          Real.log_mul (zero_lt_one.trans_le hKW1).ne' (pow_pos hMpos _).ne'
      _ = Real.log K_W + (2 * (n : ℝ) * (s_G : ℝ)) * Real.log M := by
          rw [Real.log_pow]; push_cast; ring
  -- Part 1: Zero-form hyperplanes `ℋ₁`
  let ℋ₁ : Finset (Module.Dual G (Fin n → G)) :=
    (S_G ×ˢ (Finset.univ : Finset (Fin n))).image fun p ↦ dotForm (L_G p.1 p.2)
  have hℋ₁_card : ℋ₁.card ≤ s_G * n := by
    calc ℋ₁.card ≤ (S_G ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
      _ = S_G.card * n := by simp
      _ ≤ s_G * n := Nat.mul_le_mul_right n hSG_card
  have hℋ₁_ne : ∀ φ ∈ ℋ₁, φ ≠ 0 := by
    intro φ hφ
    obtain ⟨⟨u, i⟩, -, rfl⟩ := Finset.mem_image.mp hφ
    intro h0
    apply (hL u).ne_zero i
    ext j
    have hj := LinearMap.congr_fun h0 (Pi.single j 1)
    simpa [dotForm_apply, dotProduct_single] using hj
  -- Integer grid `mkGrid B` on `S_G → Fin n → ℤ`
  let mkGrid (B : ℕ) : Finset (S_G → Fin n → ℤ) :=
    Fintype.piFinset fun _ : S_G ↦ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hcard_grid (B : ℕ) : (mkGrid B).card ≤ ((2 * B + 1) ^ n) ^ s_G := by
    have hIcc : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
      rw [Int.card_Icc]; omega
    simp only [mkGrid, Fintype.card_piFinset, Finset.prod_const, hIcc, Finset.card_univ,
      Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hSG_card
  -- Part 2: Large-regime hyperplanes `ℋ₂`
  let cLg (k : S_G → Fin n → ℤ) : Place G → Fin n → ℝ :=
    fun u i ↦ if hu : u ∈ S_G then (k ⟨u, hu⟩ i : ℝ) * η_lg else 0
  have hLg_ex (k : S_G → Fin n → ℤ) :
      ∃ ℋk : Finset (Module.Dual G (Fin n → G)),
        ℋk.card ≤ t_lg ∧ (∀ φ ∈ ℋk, φ ≠ 0) ∧
        ((∑ u ∈ S_G, ∑ i : Fin n, cLg k u i = 0 ∧
          ∑ u ∈ S_G, ∑ i : Fin n, |cLg k u i| ≤ 2 * (n : ℝ) + 4) →
          ∀ x : Fin n → G, x ≠ 0 →
            (∃ Q : ℝ, C_lg * M ^ E_lg ≤ Q ∧
              twistedHeight L_G (cLg k) Q x ≤ Q ^ (-(ε / (8 * (n : ℝ))))) →
            ∃ φ ∈ ℋk, φ x = 0) := by
    by_cases hcond : ∑ u ∈ S_G, ∑ i : Fin n, cLg k u i = 0 ∧
        ∑ u ∈ S_G, ∑ i : Fin n, |cLg k u i| ≤ 2 * (n : ℝ) + 4
    · obtain ⟨ℋk, hcard, hne, hcov⟩ := hlarge_thm G S_G hSG_card L_G (cLg k) M hM1
        hL hLout hLnorm hM (fun u hu ↦ by ext i; simp [cLg, hu]) hcond.1 hcond.2
      exact ⟨ℋk, hcard, hne, fun _ ↦ hcov⟩
    · exact ⟨∅, Nat.zero_le _, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun h ↦ (hcond h).elim⟩
  choose ℋLg hℋLg_card hℋLg_ne hℋLg_cov using hLg_ex
  let ℋ₂ : Finset (Module.Dual G (Fin n → G)) := (mkGrid B_lg).biUnion ℋLg
  have hℋ₂_card : ℋ₂.card ≤ ((2 * B_lg + 1) ^ n) ^ s_G * t_lg := by
    calc ℋ₂.card ≤ ∑ k ∈ mkGrid B_lg, (ℋLg k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ mkGrid B_lg, t_lg := Finset.sum_le_sum fun k _ ↦ hℋLg_card k
      _ = (mkGrid B_lg).card * t_lg := by simp
      _ ≤ ((2 * B_lg + 1) ^ n) ^ s_G * t_lg := Nat.mul_le_mul_right t_lg (hcard_grid B_lg)
  have hℋ₂_ne : ∀ φ ∈ ℋ₂, φ ≠ 0 := by
    intro φ hφ
    obtain ⟨k, -, hφk⟩ := Finset.mem_biUnion.mp hφ
    exact hℋLg_ne k φ hφk
  -- Part 3: Intermediate-regime hyperplanes `ℋ₃`
  let cMid (k : S_G → Fin n → ℤ) : Place G → Fin n → ℝ :=
    fun u i ↦ if hu : u ∈ S_G then (k ⟨u, hu⟩ i : ℝ) * η_mid else 0
  let RStep (j : Fin K_mid) : ℝ := (B₀ * M) ^ ((1 + γ) ^ j.1)
  have hMid_ex (p : Fin K_mid × (S_G → Fin n → ℤ)) :
      ∃ ℋp : Finset (Module.Dual G (Fin n → G)),
        ℋp.card ≤ 1 ∧ (∀ φ ∈ ℋp, φ ≠ 0) ∧
        ((n.factorial : ℝ) * (RStep p.1 ^ (-3 * ε / (8 * (n : ℝ)))) ^ n <
            twistedSubspaceDet L_G (cMid p.2) (RStep p.1) ⊤ →
          ∀ x : Fin n → G, x ≠ 0 →
            twistedHeight L_G (cMid p.2) (RStep p.1) x ≤ RStep p.1 ^ (-3 * ε / (8 * (n : ℝ))) →
            ∃ φ ∈ ℋp, φ x = 0) := by
    by_cases hdet_ok : (n.factorial : ℝ) * (RStep p.1 ^ (-3 * ε / (8 * (n : ℝ)))) ^ n <
        twistedSubspaceDet L_G (cMid p.2) (RStep p.1) ⊤
    · have hRpos : 0 < RStep p.1 :=
        Real.rpow_pos_of_pos (mul_pos (by linarith only [hB₀_ge2] : (0 : ℝ) < B₀) hMpos) _
      obtain ⟨φ, hφ_ne, hφ_cov⟩ := exists_nonzero_dual_of_twistedHeight_le (by omega : 1 ≤ n) hL
        hLout (fun u hu ↦ by ext i; simp [cMid, hu]) hRpos (Real.rpow_nonneg hRpos.le _) hdet_ok
      exact ⟨{φ}, by simp, fun ψ hψ ↦ by simpa [Finset.mem_singleton.mp hψ] using hφ_ne,
        fun _ x hx hht ↦ ⟨φ, Finset.mem_singleton_self φ, hφ_cov x hx hht⟩⟩
    · exact ⟨∅, Nat.zero_le _, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun h ↦ (hdet_ok h).elim⟩
  choose ℋMid hℋMid_card hℋMid_ne hℋMid_cov using hMid_ex
  let ℋ₃ : Finset (Module.Dual G (Fin n → G)) :=
    ((Finset.univ : Finset (Fin K_mid)) ×ˢ mkGrid B_mid).biUnion ℋMid
  have hℋ₃_card : ℋ₃.card ≤ K_mid * ((2 * B_mid + 1) ^ n) ^ s_G := by
    calc ℋ₃.card
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin K_mid)) ×ˢ mkGrid B_mid, (ℋMid p).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin K_mid)) ×ˢ mkGrid B_mid, 1 :=
          Finset.sum_le_sum fun p _ ↦ hℋMid_card p
      _ = K_mid * (mkGrid B_mid).card := by simp
      _ ≤ K_mid * ((2 * B_mid + 1) ^ n) ^ s_G := Nat.mul_le_mul_left K_mid (hcard_grid B_mid)
  have hℋ₃_ne : ∀ φ ∈ ℋ₃, φ ≠ 0 := by
    intro φ hφ
    obtain ⟨p, -, hφp⟩ := Finset.mem_biUnion.mp hφ
    exact hℋMid_ne p φ hφp
  -- Combine `ℋ := ℋ₁ ∪ ℋ₂ ∪ ℋ₃`
  let ℋ : Finset (Module.Dual G (Fin n → G)) := (ℋ₁ ∪ ℋ₂) ∪ ℋ₃
  have hℋ_card : ℋ.card ≤ t₀ := by
    have h12 : (ℋ₁ ∪ ℋ₂).card ≤ ℋ₁.card + ℋ₂.card := Finset.card_union_le ℋ₁ ℋ₂
    have h123 : ℋ.card ≤ (ℋ₁ ∪ ℋ₂).card + ℋ₃.card := Finset.card_union_le _ _
    exact (h123.trans (Nat.add_le_add_right h12 _)).trans
      ((Nat.add_le_add (Nat.add_le_add hℋ₁_card hℋ₂_card) hℋ₃_card).trans (le_max_right 1 _))
  have hℋ_ne : ∀ φ ∈ ℋ, φ ≠ 0 := fun φ hφ ↦ by
    rcases Finset.mem_union.mp hφ with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hℋ₁_ne φ h1
      · exact hℋ₂_ne φ h2
    · exact hℋ₃_ne φ h3
  refine ⟨ℋ, hℋ_card, hℋ_ne, fun x hx hBM hineq ↦ ?_⟩
  -- Case 1: Some linear form vanishes at `x`
  by_cases hzero : ∃ u ∈ S_G, ∃ i : Fin n, L_G u i ⬝ᵥ x = 0
  · obtain ⟨u, hu, i, hzi⟩ := hzero
    refine ⟨dotForm (L_G u i), Finset.mem_union_left _ (Finset.mem_union_left _ ?_), ?_⟩
    · exact Finset.mem_image.mpr ⟨(u, i), Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩, rfl⟩
    · simpa [dotForm_apply] using hzi
  push Not at hzero
  set Q : ℝ := twistedHeight (coordForms G n) 0 1 x
  have hBM_ge2 : 2 ≤ B₀ * M := by
    calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ B₀ * M := mul_le_mul hB₀_ge2 hM1 zero_le_one (by linarith only [hB₀_ge2])
  have hQ_ge2 : 2 ≤ Q := hBM_ge2.trans hBM
  have hQpos : 0 < Q := by linarith only [hQ_ge2]
  have hY_le (u : Place G) (_hu : u ∈ S_G) (i : Fin n) :
      normAbs u (L_G u i ⬝ᵥ x) ≤ N u * ⨆ j : Fin n, normAbs u (x j) := by
    calc normAbs u (L_G u i ⬝ᵥ x)
        ≤ placeArchFactor (n : ℝ) u * (⨆ j : Fin n, normAbs u (L_G u i j)) *
            (⨆ j : Fin n, normAbs u (x j)) :=
          normAbs_dotProduct_le (by omega) u (L_G u i) x
      _ ≤ N u * ⨆ j : Fin n, normAbs u (x j) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
          exact mul_le_mul_of_nonneg_left
            (le_ciSup (f := fun i' ↦ ⨆ j, normAbs u (L_G u i' j))
              (Set.finite_range _).bddAbove i)
            (zero_le_one.trans (one_le_placeArchFactor (by exact_mod_cast (by omega : 1 ≤ n)) u))
  have hT_gt := log_deficit_sum_gt hx hzero hN_ge1 hdeltaL_pos hQpos hineq
  -- Split into Large Regime (`C_cut * M ^ E_cut ≤ Q`) vs Intermediate Regime
  by_cases hLarge : C_cut * M ^ E_cut ≤ Q
  · have hClg_le_Q : C_lg * M ^ E_lg ≤ Q := by
      calc C_lg * M ^ E_lg ≤ C_cut * M ^ E_cut :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hM1 (le_max_left _ _))
              (Real.rpow_nonneg hMpos.le _) (by linarith only [hCcut2])
        _ ≤ Q := hLarge
    have hprodN_le_Q : ∏ u ∈ S_G, N u ≤ Q ^ (ε / (4 * (n : ℝ))) := by
      have hC_part : (n : ℝ) ≤ C_cut ^ (ε / (4 * (n : ℝ))) := by
        calc (n : ℝ) = ((n : ℝ) ^ (4 * (n : ℝ) / ε)) ^ (ε / (4 * (n : ℝ))) := by
              rw [← Real.rpow_mul hn_pos.le]
              have h1 : 4 * (n : ℝ) / ε * (ε / (4 * (n : ℝ))) = 1 := by field_simp
              rw [h1, Real.rpow_one]
          _ ≤ C_cut ^ (ε / (4 * (n : ℝ))) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) (le_max_right _ _) (by positivity)
      have hM_part : M ^ s_G ≤ (M ^ E_cut) ^ (ε / (4 * (n : ℝ))) := by
        rw [← Real.rpow_natCast M s_G, ← Real.rpow_mul hMpos.le]
        refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
        have h1 : (s_G : ℝ) = (4 * (n : ℝ) * (s_G : ℝ) / ε) * (ε / (4 * (n : ℝ))) := by
          field_simp
        rw [h1]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      calc ∏ u ∈ S_G, N u ≤ (n : ℝ) * M ^ s_G := hprodN_le
        _ ≤ C_cut ^ (ε / (4 * (n : ℝ))) * (M ^ E_cut) ^ (ε / (4 * (n : ℝ))) :=
            mul_le_mul hC_part hM_part (by positivity) (by positivity)
        _ = (C_cut * M ^ E_cut) ^ (ε / (4 * (n : ℝ))) :=
            (Real.mul_rpow (by linarith only [hCcut2]) (Real.rpow_nonneg hMpos.le _)).symm
        _ ≤ Q ^ (ε / (4 * (n : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hLarge (by positivity)
    obtain ⟨k, hk_bnd, hksum0, hkabs, htw_k⟩ :=
      large_regime_grid_weight hn hsG hε0 hε1 hη_lg_def hSG_ne hSG_card hL hLout hx hzero hN_ge1
        hY_le hQ_ge2 hW_nonneg hT_gt hprodN_le_Q
    have hk_mem : k ∈ mkGrid B_lg := by
      simp only [mkGrid, Fintype.mem_piFinset, Finset.mem_Icc]
      intro u i
      have hB_le : (2 * (n : ℝ) + 2) / η_lg ≤ (B_lg : ℝ) := Nat.le_ceil _
      have h2 := abs_le.mp ((hk_bnd u i).trans hB_le)
      exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    obtain ⟨φ, hφk, hφx⟩ := hℋLg_cov k ⟨hksum0, hkabs⟩ x hx ⟨Q, hClg_le_Q, htw_k⟩
    exact ⟨φ, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, hk_mem, hφk⟩)), hφx⟩
  · push Not at hLarge
    have hBM_ge1 : 1 ≤ B₀ * M := by linarith only [hBM_ge2]
    have hBM_pos : 0 < B₀ * M := by linarith only [hBM_ge2]
    have hQ_le_top : Q ≤ (B₀ * M) ^ ((1 + γ) ^ K_mid) := by
      have h1 : C_cut * M ^ E_cut ≤ (B₀ * M) ^ (E_cut + 1) := by
        rw [Real.rpow_add hBM_pos, Real.rpow_one]
        have hM_le_BM : M ≤ B₀ * M := le_mul_of_one_le_left hMpos.le (by linarith only [hB₀_ge2])
        have hM_le : M ^ E_cut ≤ (B₀ * M) ^ E_cut :=
          Real.rpow_le_rpow hMpos.le hM_le_BM hEcut0
        have hC_le : C_cut ≤ B₀ * M :=
          (le_max_left _ _ : C_cut ≤ B₀).trans
            (le_mul_of_one_le_right (by linarith only [hB₀_ge2]) hM1)
        calc C_cut * M ^ E_cut ≤ (B₀ * M) * (B₀ * M) ^ E_cut :=
              mul_le_mul hC_le hM_le (Real.rpow_nonneg hMpos.le _) hBM_pos.le
          _ = (B₀ * M) ^ E_cut * (B₀ * M) := mul_comm _ _
      exact hLarge.le.trans (h1.trans (Real.rpow_le_rpow_of_exponent_le hBM_ge1 hK_mid_ge))
    obtain ⟨c_star, hc_out, hc_sum, hc_abs, htw_star⟩ :=
      intermediate_c_star_exists hn hε0 hε1 hM1 hB₀_ge2 hKW1 hC_int0_def hSG_ne hL hLout hx
        hzero hN_ge1 hprodN_ge1 hprodN_le hY_le hdeltaL_pos hW_nonneg hW_le hT_gt hBM
    obtain ⟨j, k, hk_bnd, hdet_strict, htw_kRj⟩ :=
      intermediate_grid_step hn hsG hK_mid1 hε0 hε1 hM1 hB₀_ge2 (le_max_right _ _) hCint0_ge1
        hC_int_def hη_mid_def hγ_def hSG_card hL hLout hx hdeltaL_pos hc_out hc_sum hc_abs
        htw_star hBM hQ_le_top
    have hk_mem : k ∈ mkGrid B_mid := by
      simp only [mkGrid, Fintype.mem_piFinset, Finset.mem_Icc]
      intro u i
      have hB_le : C_int / η_mid ≤ (B_mid : ℝ) := Nat.le_ceil _
      have h2 := abs_le.mp ((hk_bnd u i).trans hB_le)
      exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    obtain ⟨φ, hφp, hφx⟩ := hℋMid_cov (j, k) hdet_strict x hx htw_kRj
    exact ⟨φ, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(j, k), Finset.mem_product.mpr ⟨Finset.mem_univ j, hk_mem⟩, hφp⟩),
      hφx⟩

end SingleNumberField

end NumberField
