/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostLagrangeSummands
public import PaperLib.RingTheory.PowerSeries.WeierstrassInterpolation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Lagrange Newton-Polygon Equality Criterion

This module defines open-disk evaluation `evalOpenDisk` on `𝒪_K⟦w⟧` and Hermite–Lagrange
coefficients `ghostLagrangeCoeff` along ghost polynomials, and proves the global Lagrange reduction
criterion equating `NP(C^{(s)}(w_⋆, -))` with `NP(G_{a, s}(w_⋆, -))` on `{‖w_⋆‖ < 1}`.

## Main declarations

* `ModularForm.GhostSeries.isRestricted_of_coeff_norm_le_one`
* `ModularForm.GhostSeries.evalOpenDisk`, `ModularForm.GhostSeries.evalOpenDisk_eq`,
  `ModularForm.GhostSeries.evalOpenDisk_eq_evalHom`
* `ModularForm.GhostSeries.ghostLagrangeCoeff`, `ModularForm.GhostSeries.ghostLagrangeCoeff_eq`
* `ModularForm.GhostSeries.newtonPolygon_eq_ghostNewtonPolygon_of_lagrange_bounds`
-/

public section

open Polynomial
open scoped BigOperators

namespace ModularForm.GhostSeries

/-- Every integral formal power series `f ∈ 𝒪_K⟦w⟧` (`∀ m, ‖f.coeff m‖ ≤ 1`) is restricted at any
radius `0 < r < 1`. -/
theorem isRestricted_of_coeff_norm_le_one {K : Type*} [NormedField K]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : PowerSeries K} (hf : ∀ m : ℕ, ‖f.coeff m‖ ≤ 1) :
    PowerSeries.IsRestricted r f := by
  have hhas : f.HasGaussNorm norm 1 :=
    ⟨1, Set.forall_mem_range.mpr fun m ↦ by simpa using hf m⟩
  exact hhas.isRestricted_of_abs_lt (by rw [abs_of_pos hr0]; exact hr1)

/-- Point evaluation `f(w_⋆) ∈ K` of an integral formal power series `f ∈ 𝒪_K⟦w⟧`
(`∀ m, ‖f.coeff m‖ ≤ 1`) at any open-disk point `w_⋆ ∈ K` (`‖w_⋆‖ < 1`), defined via Weierstrass
evaluation on `K⟨w; max(1/2, ‖w_⋆‖)⟩`. -/
noncomputable def evalOpenDisk {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {w_star : K} (hw : ‖w_star‖ < 1) (f : PowerSeries K) (hf : ∀ m : ℕ, ‖f.coeff m‖ ≤ 1) : K :=
  let r : ℝ := max ((1 : ℝ) / 2) ‖w_star‖
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) hw
  PowerSeries.IsRestricted.evalHom hr0 (le_max_right _ _)
    ⟨f, isRestricted_of_coeff_norm_le_one hr0 hr1 hf⟩

theorem evalOpenDisk_eq {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {w_star : K} (hw : ‖w_star‖ < 1) (f : PowerSeries K) (hf : ∀ m : ℕ, ‖f.coeff m‖ ≤ 1) :
    evalOpenDisk hw f hf =
      PowerSeries.IsRestricted.evalHom
        (lt_of_lt_of_le (by norm_num) (le_max_left ((1 : ℝ) / 2) ‖w_star‖))
        (le_max_right ((1 : ℝ) / 2) ‖w_star‖)
        ⟨f, isRestricted_of_coeff_norm_le_one
          (lt_of_lt_of_le (by norm_num) (le_max_left ((1 : ℝ) / 2) ‖w_star‖))
          (max_lt (by norm_num) hw) hf⟩ := by
  rfl

/-- Compatibility of `evalOpenDisk` with `PowerSeries.IsRestricted.evalHom` across nested radii:
whenever `0 < c < 1`, `‖w_star‖ ≤ c`, and `f ∈ K⟨w; c⟩ ∩ 𝒪_K⟦w⟧`, `evalOpenDisk` agrees with
`evalHom hc hw_c f`. -/
theorem evalOpenDisk_eq_evalHom {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {w_star : K} (hw_c : ‖w_star‖ ≤ c)
    (f : PowerSeries.IsRestricted.subring (R := K) c)
    (hf : ∀ m : ℕ, ‖(f : PowerSeries K).coeff m‖ ≤ 1) :
    evalOpenDisk (hw_c.trans_lt hc1) (f : PowerSeries K) hf =
      PowerSeries.IsRestricted.evalHom hc0 hw_c f := by
  set r : ℝ := max ((1 : ℝ) / 2) ‖w_star‖
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (hw_c.trans_lt hc1)
  set c_min : ℝ := min c r
  have hcmin0 : 0 < c_min := lt_min hc0 hr0
  have hw_min : ‖w_star‖ ≤ c_min := le_min hw_c (le_max_right _ _)
  let f_r : PowerSeries.IsRestricted.subring (R := K) r :=
    ⟨(f : PowerSeries K), isRestricted_of_coeff_norm_le_one hr0 hr1 hf⟩
  let f_min : PowerSeries.IsRestricted.subring (R := K) c_min :=
    ⟨(f : PowerSeries K), TauCeti.PowerSeries.isRestricted_of_abs_le f.2
      (by rw [abs_of_pos hcmin0, abs_of_pos hc0]; exact min_le_left c r)⟩
  have h_to_min : ∀ {ρ : ℝ} (hρ : 0 < ρ) (hw_ρ : ‖w_star‖ ≤ ρ) (hle : c_min ≤ ρ)
      (g : PowerSeries.IsRestricted.subring (R := K) ρ),
      (g : PowerSeries K) = (f : PowerSeries K) →
      PowerSeries.IsRestricted.evalHom hρ hw_ρ g =
        PowerSeries.IsRestricted.evalHom hcmin0 hw_min f_min := by
    intro ρ hρ hw_ρ hle g hg_coe
    have hspec := PowerSeries.IsRestricted.weierstrassQuotLinear_spec hρ hw_ρ g
    set q_ρ := PowerSeries.IsRestricted.weierstrassQuotLinear hρ hw_ρ g
    let q_min : PowerSeries.IsRestricted.subring (R := K) c_min :=
      ⟨(q_ρ : PowerSeries K), TauCeti.PowerSeries.isRestricted_of_abs_le q_ρ.2
        (by rw [abs_of_pos hcmin0, abs_of_pos hρ]; exact hle)⟩
    have hmin_eq : q_min * PowerSeries.IsRestricted.polyToSubring c_min
        (Polynomial.X - Polynomial.C w_star) +
        PowerSeries.IsRestricted.constToSubring c_min
          (PowerSeries.IsRestricted.evalHom hρ hw_ρ g) = f_min := by
      apply Subtype.ext
      have hval := congrArg Subtype.val hspec
      simpa [q_min, f_min, hg_coe] using hval
    rw [PowerSeries.IsRestricted.evalHom_def hcmin0 hw_min]
    exact (PowerSeries.IsRestricted.eq_weierstrassQuotLinear_and_eval_of_eq hcmin0 hw_min
      hmin_eq).2
  rw [evalOpenDisk_eq]
  exact (h_to_min hr0 (le_max_right _ _) (min_le_right c r) f_r rfl).trans
    (h_to_min hc0 hw_c (min_le_left c r) f rfl).symm

/-- The `i`-th Hermite–Lagrange coefficient `A_{k, i}^{(n, s)}(f) ∈ K` of a restricted power series
`f ∈ K⟨w / p⟩` along the ghost polynomial `g_n^{(s)}` at the classical weight `w_k`. -/
noncomputable def ghostLagrangeCoeff (p : ℕ) [Fact p.Prime] (a s n k_bullet i : ℕ)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
    (f : PowerSeries.IsRestricted.subring (R := K) ((p : ℝ)⁻¹)) : K :=
  if h2 : p = 2 then 0
  else
    have hc : 0 < ((p : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    let w_k : K :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    have hwk : ‖w_k‖ ≤ ((p : ℝ)⁻¹) := by
      dsimp [w_k]; rw [norm_algebraMap']; exact norm_weightPoint_le h2 _
    let ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
    let g_hat := PowerSeries.IsRestricted.polyToSubring ((p : ℝ)⁻¹)
      ((ghostHatFactor p a s n {k_bullet}).map ι_K)
    PowerSeries.coeff i
      (PowerSeries.IsRestricted.taylorAt hc hwk f *
        Ring.inverse (PowerSeries.IsRestricted.taylorAt hc hwk g_hat))

theorem ghostLagrangeCoeff_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a s n k_bullet i : ℕ)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
    (f : PowerSeries.IsRestricted.subring (R := K) ((p : ℝ)⁻¹)) :
    ghostLagrangeCoeff p a s n k_bullet i f =
      let hc : 0 < ((p : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
      let w_k : K :=
        algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
      have hwk : ‖w_k‖ ≤ ((p : ℝ)⁻¹) := by
        dsimp [w_k]; rw [norm_algebraMap']; exact norm_weightPoint_le hp2 _
      let ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
      PowerSeries.coeff i
        (PowerSeries.IsRestricted.taylorAt hc hwk f *
          Ring.inverse (PowerSeries.IsRestricted.taylorAt hc hwk
            (PowerSeries.IsRestricted.polyToSubring ((p : ℝ)⁻¹)
              ((ghostHatFactor p a s n {k_bullet}).map ι_K)))) := by
  simp only [ghostLagrangeCoeff, hp2, ↓reduceDIte]

private lemma padicNormAddVal_algebraMap_padic_cr {p : ℕ} [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (x : ℚ_[p]) :
    padicNormAddVal p K (algebraMap ℚ_[p] K x) = padicNormAddVal p ℚ_[p] x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxK : algebraMap ℚ_[p] K x ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ_[p] K) (RingHom.injective _)).mpr hx
    rw [padicNormAddVal_apply_of_ne_zero hxK, padicNormAddVal_apply_of_ne_zero hx, norm_algebraMap']

private lemma norm_lt_of_padicNormAddVal_lt_cr {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : (padicNormAddVal p K y).untop₀ < (padicNormAddVal p K x).untop₀) :
    ‖x‖ < ‖y‖ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [padicNormAddVal_apply_of_ne_zero hx, padicNormAddVal_apply_of_ne_zero hy,
    WithTop.untop₀_coe, WithTop.untop₀_coe, div_lt_div_iff_of_pos_right hlogp, neg_lt_neg_iff]
    at hlt
  exact (Real.log_lt_log_iff (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)).mp hlt

private lemma norm_add_eq_right_of_norm_lt_cr {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (hlt : ‖a‖ < ‖b‖) : ‖a + b‖ = ‖b‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_eq_right hlt.le).le) ?_
  have h := IsUltrametricDist.norm_add_le_max (-a) (a + b)
  rw [neg_add_cancel_left, norm_neg] at h
  rcases max_cases ‖a‖ ‖a + b‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith

private lemma isAdmissible_ghostSeq_cr {p : ℕ} [Fact p.Prime] (a s : ℕ) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1) :
    TauCeti.IsAdmissible
      (fun j ↦ padicNormAddVal p K
        ((evalGhostSeries p a s ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p]))
          w_star).coeff j)) := by
  refine TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun j ↦ ?_⟩
  rw [coeff_evalGhostSeries]
  set ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  set cj := Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s j)
  by_cases hcj : cj = 0
  · simp [hcj]
  · rw [padicNormAddVal_apply_of_ne_zero hcj, zero_mul, add_zero, WithTop.coe_le_coe]
    have hnorm_cj : ‖cj‖ ≤ 1 := by
      dsimp [cj]; rw [ghostCoeffPoly_eq]
      let φ := Polynomial.eval₂RingHom ι_K w_star
      change ‖φ _‖ ≤ 1
      rw [map_prod, norm_prod]
      have h1 : ∀ S : Finset ℕ,
          (∏ kb ∈ S, ‖φ ((Polynomial.X -
              Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
                ghostExp p a s j kb)‖) ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert kb S hkb ih =>
          rw [Finset.prod_insert hkb]
          have hfk : ‖φ ((Polynomial.X -
              Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
                ghostExp p a s j kb)‖ ≤ 1 := by
            dsimp [φ]
            simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
              Polynomial.eval₂_C, norm_pow]
            refine pow_le_one₀ (norm_nonneg _) ?_
            rw [sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw.le ?_)
            rw [norm_neg]; dsimp [ι_K]
            rw [norm_algebraMap', PadicInt.norm_coe]
            exact PadicInt.norm_le_one _
          exact (mul_le_mul hfk ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            zero_le_one).trans (by norm_num)
      exact h1 _
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg cj) hnorm_cj))
      (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).le

private lemma exists_noncong_iwahori_eq {p a s n : ℕ} (hp : 7 ≤ p) (ha2 : 2 ≤ a)
    (ha4 : a ≤ p - 4) (hs : s < p - 1) (hn1 : 1 ≤ n) :
    ∃ k : ℤ, 2 ≤ k ∧ (k - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0 ∧
      iwahoriClassicalRank p a s k = (n : ℤ) := by
  have hp2 : 2 < p := by omega
  set q_p : ℕ := p - 1
  set u : ℕ := modSubOne p ((a : ℤ) + (s : ℤ))
  have hu_lt : u < q_p := modSubOne_lt hp2 _
  set r_base : ℕ := modSubOne p ((a : ℤ) + 2 * (s : ℤ))
  have hrb_lt : r_base < q_p := modSubOne_lt hp2 _
  have hgap : 2 ≤ max s u - min s u ∧ max s u - min s u ≤ q_p - 2 := by
    have hu_mod := coe_modSubOne_eq_emod hp2 ((a : ℤ) + (s : ℤ))
    rcases lt_or_ge (a + s) q_p with hlt | hge
    · have hu_eq : u = a + s := by
        have hlt_z : (a : ℤ) + (s : ℤ) < (p : ℤ) - 1 := by dsimp [q_p] at hlt; omega
        have : ((a : ℤ) + (s : ℤ)) % ((p : ℤ) - 1) = (a : ℤ) + (s : ℤ) :=
          Int.emod_eq_of_lt (by omega) hlt_z
        rw [this] at hu_mod; exact_mod_cast hu_mod
      rw [max_eq_right (by omega : s ≤ u), min_eq_left (by omega : s ≤ u), hu_eq]
      dsimp [q_p]; omega
    · have hu_eq : u + q_p = a + s := by
        change (u : ℤ) = ((a : ℤ) + (s : ℤ)) % ((p : ℤ) - 1) at hu_mod
        have hlt_sub : (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) < (p : ℤ) - 1 := by
          dsimp [q_p] at hs; omega
        have hnn_sub : 0 ≤ (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) := by dsimp [q_p] at hge; omega
        have hsum : (a : ℤ) + (s : ℤ) =
            ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) + 1 * ((p : ℤ) - 1) := by ring
        rw [hsum, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hnn_sub hlt_sub] at hu_mod
        dsimp [q_p]; omega
      have hu_le_s : u ≤ s := by dsimp [q_p] at hu_eq; omega
      rw [max_eq_left hu_le_s, min_eq_right hu_le_s]
      dsimp [q_p] at hu_eq ⊢; omega
  set m_lo := min s u
  set m_hi := max s u
  have hiw_eval : ∀ (r q_quot : ℕ), r < q_p →
      iwahoriClassicalRank p a s (2 + (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ)) =
        2 * (q_quot : ℤ) + ((r : ℤ) - (m_lo : ℤ)) / (q_p : ℤ) +
          ((r : ℤ) - (m_hi : ℤ)) / (q_p : ℤ) + 2 := by
    intro r q_quot _
    rw [iwahoriClassicalRank_eq]
    have hqp_c : ((q_p : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hq_ne : ((p : ℤ) - 1) ≠ 0 := by omega
    have he1 : 2 + (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ) - 2 - (s : ℤ) =
        ((r : ℤ) - (s : ℤ)) + (q_quot : ℤ) * ((p : ℤ) - 1) := by rw [hqp_c]; ring
    have he2 : 2 + (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ) - 2 - (u : ℤ) =
        ((r : ℤ) - (u : ℤ)) + (q_quot : ℤ) * ((p : ℤ) - 1) := by rw [hqp_c]; ring
    change (2 + (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ) - 2 - (s : ℤ)) / ((p : ℤ) - 1) +
        (2 + (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ) - 2 - (u : ℤ)) / ((p : ℤ) - 1) + 2 = _
    rw [he1, he2, Int.add_mul_ediv_right _ _ hq_ne, Int.add_mul_ediv_right _ _ hq_ne, ← hqp_c]
    rcases le_total s u with hsu | hus
    · simp [m_lo, m_hi, min_eq_left hsu, max_eq_right hsu]; ring
    · simp [m_lo, m_hi, min_eq_right hus, max_eq_left hus]; ring
  have hk_ge2 : ∀ r q_quot : ℕ, 2 ≤ 2 + (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ) := fun r q_quot ↦ by
    have : 0 ≤ (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ) := by positivity
    linarith
  have hnoncong : ∀ (r q_quot : ℕ), r < q_p → r ≠ r_base →
      ((2 + (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ)) - (ghostBaseWeight p a s : ℤ)) %
        ((p : ℤ) - 1) ≠ 0 := by
    intro r q_quot hr_lt hr_ne hmod0
    rw [ghostBaseWeight_eq] at hmod0
    have hqp_c : ((q_p : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hsub : (2 + (r : ℤ) + (q_p : ℤ) * (q_quot : ℤ)) - ((2 + r_base : ℕ) : ℤ) =
        ((r : ℤ) - (r_base : ℤ)) + (q_quot : ℤ) * ((p : ℤ) - 1) := by
      rw [hqp_c]; push_cast; ring
    rw [hsub, Int.add_mul_emod_self_right] at hmod0
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hmod0
    have hbds : -((p : ℤ) - 1) < (r : ℤ) - (r_base : ℤ) ∧
        (r : ℤ) - (r_base : ℤ) < (p : ℤ) - 1 := by dsimp [q_p] at hr_lt hrb_lt; omega
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    exact hr_ne (by omega)
  have hmhi_lt : m_hi < q_p := max_lt hs hu_lt
  have hmlo_le_mhi : m_lo ≤ m_hi := min_le_max
  rcases Nat.even_or_odd' n with ⟨q_half, rfl | rfl⟩
  · set q0 : ℕ := q_half - 1
    have hcand1_iw : iwahoriClassicalRank p a s (2 + (m_hi : ℤ) + (q_p : ℤ) * (q0 : ℤ)) =
        ((2 * q_half : ℕ) : ℤ) := by
      rw [hiw_eval m_hi q0 hmhi_lt,
        Int.ediv_eq_zero_of_lt (by omega) (by omega), sub_self, Int.zero_ediv]
      dsimp [q0]; omega
    by_cases h1 : m_hi ≠ r_base
    · exact ⟨2 + (m_hi : ℤ) + (q_p : ℤ) * (q0 : ℤ), hk_ge2 m_hi q0,
        hnoncong m_hi q0 hmhi_lt h1, hcand1_iw⟩
    · push Not at h1
      rcases lt_or_eq_of_le (by omega : m_hi + 1 ≤ q_p) with hlt_qp | heq_qp
      · refine ⟨2 + ((m_hi + 1 : ℕ) : ℤ) + (q_p : ℤ) * (q0 : ℤ), hk_ge2 (m_hi + 1) q0,
          hnoncong (m_hi + 1) q0 hlt_qp (by omega), ?_⟩
        rw [hiw_eval (m_hi + 1) q0 hlt_qp,
          Int.ediv_eq_zero_of_lt (by omega) (by omega),
          Int.ediv_eq_zero_of_lt (by omega) (by omega)]
        dsimp [q0]; omega
      · have hmlo_pos : 1 ≤ m_lo := by omega
        refine ⟨2 + ((0 : ℕ) : ℤ) + (q_p : ℤ) * ((q0 + 1 : ℕ) : ℤ), hk_ge2 0 (q0 + 1),
          hnoncong 0 (q0 + 1) (by dsimp [q_p]; omega) (by omega), ?_⟩
        rw [hiw_eval 0 (q0 + 1) (by dsimp [q_p]; omega)]
        have hd1 : (((0 : ℕ) : ℤ) - (m_lo : ℤ)) / (q_p : ℤ) = -1 := by
          have : (((0 : ℕ) : ℤ) - (m_lo : ℤ)) = ((q_p - m_lo : ℕ) : ℤ) + (-1) * (q_p : ℤ) := by
            omega
          rw [this, Int.add_mul_ediv_right _ _ (by dsimp [q_p]; omega),
            Int.ediv_eq_zero_of_lt (by omega) (by omega)]; ring
        have hd2 : (((0 : ℕ) : ℤ) - (m_hi : ℤ)) / (q_p : ℤ) = -1 := by
          have : (((0 : ℕ) : ℤ) - (m_hi : ℤ)) = 1 + (-1) * (q_p : ℤ) := by omega
          rw [this, Int.add_mul_ediv_right _ _ (by dsimp [q_p]; omega),
            Int.ediv_eq_zero_of_lt (by omega) (by dsimp [q_p]; omega)]; ring
        rw [hd1, hd2]; dsimp [q0]; omega
  · let r_choice : ℕ := if m_lo ≠ r_base then m_lo else m_lo + 1
    have hr_lt_hi : r_choice < m_hi := by dsimp [r_choice]; split_ifs <;> omega
    have hr_ge_lo : m_lo ≤ r_choice := by dsimp [r_choice]; split_ifs <;> omega
    have hr_lt : r_choice < q_p := hr_lt_hi.trans hmhi_lt
    have hr_ne : r_choice ≠ r_base := by dsimp [r_choice]; split_ifs with h <;> omega
    refine ⟨2 + (r_choice : ℤ) + (q_p : ℤ) * (q_half : ℤ), hk_ge2 r_choice q_half,
      hnoncong r_choice q_half hr_lt hr_ne, ?_⟩
    rw [hiw_eval r_choice q_half hr_lt]
    have hd1 : ((r_choice : ℤ) - (m_lo : ℤ)) / (q_p : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hd2 : ((r_choice : ℤ) - (m_hi : ℤ)) / (q_p : ℤ) = -1 := by
      have : (r_choice : ℤ) - (m_hi : ℤ) =
          ((q_p + r_choice - m_hi : ℕ) : ℤ) + (-1) * (q_p : ℤ) := by omega
      rw [this, Int.add_mul_ediv_right _ _ (by dsimp [q_p]; omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega)]; ring
    rw [hd1, hd2]; omega

private lemma iwahori_and_noncong_companion_al {p a s : ℕ} (hp : 7 ≤ p) (hs : s < p - 1)
    {k : ℤ} (hcong : (k - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) :
    let s'' : ℕ := modSubOne p (k - 2 - (a : ℤ) - (s : ℤ))
    (k - (ghostBaseWeight p a s'' : ℤ)) % ((p : ℤ) - 1) ≠ 0 ∧
      iwahoriClassicalRank p a s'' k = iwahoriClassicalRank p a s k := by
  intro s''
  have hp2 : 2 < p := by omega
  set q : ℤ := (p : ℤ) - 1
  have hq_pos : 0 < q := by omega
  have hs''_mod : (s'' : ℤ) = (k - 2 - (a : ℤ) - (s : ℤ)) % q := coe_modSubOne_eq_emod hp2 _
  refine ⟨?_, ?_⟩
  · intro h0
    apply hcong
    rw [ghostBaseWeight_eq] at h0 ⊢
    push_cast at h0 ⊢
    have hbw'' := coe_modSubOne_eq_emod hp2 ((a : ℤ) + 2 * (s'' : ℤ))
    have hbw := coe_modSubOne_eq_emod hp2 ((a : ℤ) + 2 * (s : ℤ))
    have hd0 : q ∣ k - (2 + (modSubOne p ((a : ℤ) + 2 * (s'' : ℤ)) : ℤ)) :=
      Int.dvd_of_emod_eq_zero h0
    have hds'' : q ∣ (s'' : ℤ) - (k - 2 - (a : ℤ) - (s : ℤ)) := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, hs''_mod, Int.emod_emod, sub_self, Int.zero_emod]
    have hdbw'' : q ∣ (modSubOne p ((a : ℤ) + 2 * (s'' : ℤ)) : ℤ) -
        ((a : ℤ) + 2 * (s'' : ℤ)) := by
      refine Int.dvd_of_emod_eq_zero ?_
      dsimp [q]; rw [Int.sub_emod, hbw'', Int.emod_emod, sub_self, Int.zero_emod]
    have hdbw : q ∣ (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) - ((a : ℤ) + 2 * (s : ℤ)) := by
      refine Int.dvd_of_emod_eq_zero ?_
      dsimp [q]; rw [Int.sub_emod, hbw, Int.emod_emod, sub_self, Int.zero_emod]
    rcases hd0 with ⟨c1, hc1⟩
    rcases hds'' with ⟨c2, hc2⟩
    rcases hdbw'' with ⟨c3, hc3⟩
    rcases hdbw with ⟨c4, hc4⟩
    refine Int.emod_eq_zero_of_dvd ⟨-(c1 + c3 + 2 * c2 + c4), ?_⟩
    linear_combination -hc1 - hc3 - 2 * hc2 - hc4
  · rw [iwahoriClassicalRank_eq, iwahoriClassicalRank_eq]
    set u : ℕ := modSubOne p ((a : ℤ) + (s : ℤ))
    have hu_lt : u < p - 1 := modSubOne_lt hp2 _
    have hu_mod : (u : ℤ) = ((a : ℤ) + (s : ℤ)) % q := coe_modSubOne_eq_emod hp2 _
    set u'' : ℕ := modSubOne p ((a : ℤ) + (s'' : ℤ))
    have hu''_mod : (u'' : ℤ) = ((a : ℤ) + (s'' : ℤ)) % q := coe_modSubOne_eq_emod hp2 _
    set r : ℤ := (k - 2) % q
    set qq : ℤ := (k - 2) / q
    have hk2 : k - 2 = r + q * qq := (Int.emod_add_mul_ediv (k - 2) q).symm
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hq_pos.ne'
    have hr_lt : r < q := Int.emod_lt_of_pos _ hq_pos
    have hdiv_match : ∀ t : ℕ, (t : ℤ) < q →
        (k - 2 - (t : ℤ)) / q = (k - 2 - ((k - 2 - (t : ℤ)) % q)) / q := by
      intro t ht_lt
      have hr_t_mod : (k - 2 - (t : ℤ)) % q = (r - (t : ℤ)) % q := by
        rw [hk2, mul_comm q qq, show r + qq * q - (t : ℤ) = (r - (t : ℤ)) + qq * q by ring,
          Int.add_mul_emod_self_right]
      rw [hr_t_mod, hk2, mul_comm q qq]
      have he1 : r + qq * q - (t : ℤ) = (r - (t : ℤ)) + qq * q := by ring
      have he2 : r + qq * q - (r - (t : ℤ)) % q = (r - (r - (t : ℤ)) % q) + qq * q := by ring
      rw [he1, he2, Int.add_mul_ediv_right _ _ hq_pos.ne', Int.add_mul_ediv_right _ _ hq_pos.ne']
      congr 1
      rcases le_or_gt (t : ℤ) r with hle | hgt
      · have hm : (r - (t : ℤ)) % q = r - (t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hm, sub_sub_cancel, Int.ediv_eq_zero_of_lt (by omega) (by omega),
          Int.ediv_eq_zero_of_lt (by positivity) ht_lt]
      · have hm : (r - (t : ℤ)) % q = r - (t : ℤ) + q := by
          have hrew : r - (t : ℤ) = (r - (t : ℤ) + q) + (-1) * q := by ring
          conv_lhs => rw [hrew]
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hm]
        have hd1 : (r - (t : ℤ)) / q = -1 := by
          have hrew : r - (t : ℤ) = (r - (t : ℤ) + q) + (-1) * q := by ring
          conv_lhs => rw [hrew]
          rw [Int.add_mul_ediv_right _ _ hq_pos.ne',
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        have hd2 : (r - (r - (t : ℤ) + q)) / q = -1 := by
          have hrew : r - (r - (t : ℤ) + q) = (t : ℤ) + (-1) * q := by ring
          rw [hrew, Int.add_mul_ediv_right _ _ hq_pos.ne',
            Int.ediv_eq_zero_of_lt (by positivity) ht_lt, zero_add]
        rw [hd1, hd2]
    have hs''_eq_u : (s'' : ℤ) = (k - 2 - (u : ℤ)) % q := by
      rw [hs''_mod, hu_mod]
      conv_rhs => rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      congr 1; ring
    have hu''_eq_s : (u'' : ℤ) = (k - 2 - (s : ℤ)) % q := by
      rw [hu''_mod, hs''_mod]
      conv_lhs => rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring
    change (k - 2 - (s'' : ℤ)) / q + (k - 2 - (u'' : ℤ)) / q + 2 =
      (k - 2 - (s : ℤ)) / q + (k - 2 - (u : ℤ)) / q + 2
    rw [hs''_eq_u, hu''_eq_s, ← hdiv_match u (by dsimp [q]; omega),
      ← hdiv_match s (by dsimp [q]; omega)]
    ring

/-- **Global Lagrange Newton-polygon equality criterion** (`P:Lagrange general`): for `p ≥ 7` and
`2 ≤ a ≤ p - 4`, over any complete ultrametric normed `ℚ_[p]`-field `K`, if a family of restricted
power series `c_ser s hs n ∈ 𝒪_K⟦w⟧ ∩ K⟨w / p⟩` (`c_ser s hs 0 = 1`) satisfies the classical
Atkin–Lehner determinant-valuation sum at non-congruent weights with `d_k^Iw = n` and its
Hermite–Lagrange coefficients `ghostLagrangeCoeff` satisfy the `Δ - Δ'` bound, then
`NP(C^{(s)}(w_⋆, -)) = NP(G_{a, s}(w_⋆, -))` for every `s < p - 1` and `‖w_⋆‖ < 1`. -/
theorem newtonPolygon_eq_ghostNewtonPolygon_of_lagrange_bounds {p : ℕ} [Fact p.Prime] {a : ℕ}
    (hp : 7 ≤ p) (ha2 : 2 ≤ a) (ha4 : a ≤ p - 4) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
    (c_ser : ∀ s < p - 1, ℕ → PowerSeries.IsRestricted.subring (R := K) ((p : ℝ)⁻¹))
    (hc0 : ∀ s (hs : s < p - 1), c_ser s hs 0 = 1)
    (hc_int : ∀ s (hs : s < p - 1) (n m : ℕ),
      ‖((c_ser s hs n : PowerSeries K)).coeff m‖ ≤ 1)
    (hAL : ∀ (s : ℕ) (hs : s < p - 1) (n : ℕ) (k : ℤ),
      1 ≤ n → 2 ≤ k → (k - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0 →
      iwahoriClassicalRank p a s k = (n : ℤ) →
      let w_k : K := algebraMap ℚ_[p] K ((weightPoint p k : ℤ_[p]) : ℚ_[p])
      have hwk_lt1 : ‖w_k‖ < 1 := by
        dsimp [w_k]; rw [norm_algebraMap']
        exact (norm_weightPoint_le (by omega) k).trans_lt
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
      let s'' : ℕ := modSubOne p (k - 2 - (a : ℤ) - (s : ℤ))
      have hs'' : s'' < p - 1 := modSubOne_lt (by omega) _
      padicNormAddVal p K (evalOpenDisk hwk_lt1 (c_ser s hs n : PowerSeries K) (hc_int s hs n)) +
        padicNormAddVal p K
          (evalOpenDisk hwk_lt1 (c_ser s'' hs'' n : PowerSeries K) (hc_int s'' hs'' n)) =
          (((n : ℝ) * ((k : ℝ) - 1) : ℝ) : WithTop ℝ))
    (hbound : ∀ (s : ℕ) (hs : s < p - 1) (n k_bullet i : ℕ),
      i < ghostExp p a s n k_bullet →
      ((ghostDelta p a s k_bullet
          (((newClassicalRank p a s k_bullet / 2).toNat - i : ℕ) : ℤ) -
        ghostDeltaPrime p a s k_bullet
          (((newClassicalRank p a s k_bullet / 2).toNat -
            ghostExp p a s n k_bullet : ℕ) : ℤ) : ℝ) : WithTop ℝ) ≤
        padicNormAddVal p K (ghostLagrangeCoeff p a s n k_bullet i (c_ser s hs n))) :
    ∀ (s : ℕ) (hs : s < p - 1) {w_star : K} (hw : ‖w_star‖ < 1),
      (PowerSeries.mk fun n ↦
        evalOpenDisk hw (c_ser s hs n : PowerSeries K) (hc_int s hs n)).newtonPolygon
          (padicNormAddVal p K) =
        ghostNewtonPolygon p a s w_star := by
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  have ha1 : 1 ≤ a := by omega
  have hc_p : 0 < ((p : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  have : Fact (0 < ((p : ℝ)⁻¹)) := ⟨hc_p⟩
  set ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  have heval_norm_le : ∀ {w : K} (hw : ‖w‖ < 1) (f : PowerSeries K)
      (hf : ∀ m, ‖f.coeff m‖ ≤ 1), ‖evalOpenDisk hw f hf‖ ≤ 1 := by
    intro w hw f hf
    rw [evalOpenDisk_eq]
    set r := max ((1 : ℝ) / 2) ‖w‖
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) hw
    have : Fact (0 < r) := ⟨hr0⟩
    let f_r : PowerSeries.IsRestricted.subring (R := K) r :=
      ⟨f, isRestricted_of_coeff_norm_le_one hr0 hr1 hf⟩
    have h0 := PowerSeries.IsRestricted.norm_coeff_taylorAt_mul_pow_le hr0 (le_max_right _ _) f_r 0
    rw [pow_zero, mul_one, PowerSeries.IsRestricted.coeff_zero_taylorAt] at h0
    refine h0.trans ?_
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm, PowerSeries.gaussNorm_eq]
    refine Real.iSup_le (fun m ↦ ?_) zero_le_one
    calc
      ‖f.coeff m‖ * r ^ m ≤ 1 * 1 ^ m :=
        mul_le_mul (hf m) (pow_le_pow_left₀ hr0.le hr1.le m) (pow_nonneg hr0.le m) zero_le_one
      _ = 1 := by simp
  have heval_split_const_X : ∀ {w : K} (hw : ‖w‖ < 1) (f : PowerSeries K)
      (hf : ∀ m, ‖f.coeff m‖ ≤ 1),
      ∃ t_val : K, ‖t_val‖ ≤ 1 ∧ evalOpenDisk hw f hf = f.coeff 0 + w * t_val := by
    intro w hw f hf
    let f_tail : PowerSeries K := PowerSeries.mk fun m ↦ f.coeff (m + 1)
    have htail_int : ∀ m, ‖f_tail.coeff m‖ ≤ 1 := fun m ↦ by
      dsimp [f_tail]; rw [PowerSeries.coeff_mk]; exact hf (m + 1)
    have hf_decomp : f = PowerSeries.C (f.coeff 0) + PowerSeries.X * f_tail := by
      refine PowerSeries.ext fun m ↦ ?_
      rcases m with _ | m
      · simp
      · simp [f_tail]
    set r := max ((1 : ℝ) / 2) ‖w‖
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) hw
    let φ := PowerSeries.IsRestricted.evalHom (R := K) hr0 (le_max_right ((1 : ℝ) / 2) ‖w‖)
    let f_r : PowerSeries.IsRestricted.subring (R := K) r :=
      ⟨f, isRestricted_of_coeff_norm_le_one hr0 hr1 hf⟩
    let tail_r : PowerSeries.IsRestricted.subring (R := K) r :=
      ⟨f_tail, isRestricted_of_coeff_norm_le_one hr0 hr1 htail_int⟩
    have hf_r_eq : f_r = PowerSeries.IsRestricted.constToSubring r (f.coeff 0) +
        PowerSeries.IsRestricted.polyToSubring r Polynomial.X * tail_r := by
      apply Subtype.ext; simpa [f_r, tail_r, Polynomial.coe_X] using hf_decomp
    refine ⟨evalOpenDisk hw f_tail htail_int, heval_norm_le hw f_tail htail_int, ?_⟩
    rw [evalOpenDisk_eq, evalOpenDisk_eq]
    change φ f_r = f.coeff 0 + w * φ tail_r
    rw [hf_r_eq, map_add, map_mul, PowerSeries.IsRestricted.evalHom_constToSubring,
      PowerSeries.IsRestricted.evalHom_polyToSubring, Polynomial.eval_X]
  have hHL : ∀ (s : ℕ) (hs : s < p - 1) (n : ℕ), 1 ≤ n →
      ∃ (h : PowerSeries K) (hh : ∀ m, ‖h.coeff m‖ ≤ 1),
        ∀ {w : K} (hw : ‖w‖ < 1),
          evalOpenDisk hw (c_ser s hs n : PowerSeries K) (hc_int s hs n) =
            (∑ kb ∈ (Finset.range (ghostSupportBound p n)).filter (0 < ghostExp p a s n ·),
              ∑ i ∈ Finset.range (ghostExp p a s n kb),
                ghostLagrangeCoeff p a s n kb i (c_ser s hs n) *
                  (w - algebraMap ℚ_[p] K
                    ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])) ^ i *
                  Polynomial.eval₂ ι_K w (ghostHatFactor p a s n {kb})) +
            evalOpenDisk hw h hh * Polynomial.eval₂ ι_K w (ghostCoeffPoly p a s n) := by
    intro s hs n _
    let S_rt := (Finset.range (ghostSupportBound p n)).filter (0 < ghostExp p a s n ·)
    let r_fn : ℕ → K := fun kb ↦
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])
    let m_fn : ℕ → ℕ := ghostExp p a s n
    have hr_inj : Set.InjOn r_fn (S_rt : Set ℕ) := by
      intro x _ y _ hxy
      have hw_eq := weightPoint_injective hp2_ne
        (PadicInt.coe_inj.mp ((RingHom.injective (algebraMap ℚ_[p] K)) hxy))
      rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
      have hmul : ((p - 1 : ℕ) : ℤ) * (x : ℤ) = ((p - 1 : ℕ) : ℤ) * (y : ℤ) := by
        push_cast at hw_eq ⊢; linarith
      exact Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul)
    have hr_norm : ∀ kb ∈ S_rt, ‖r_fn kb‖ ≤ ((p : ℝ)⁻¹) := fun kb _ ↦ by
      dsimp [r_fn]; rw [norm_algebraMap']; exact norm_weightPoint_le hp2_ne _
    have hm_pos : ∀ kb ∈ S_rt, 0 < m_fn kb := fun kb hkb ↦ (Finset.mem_filter.mp hkb).2
    have hprod_eq : Polynomial.prodRootPow S_rt r_fn m_fn = (ghostCoeffPoly p a s n).map ι_K := by
      rw [Polynomial.prodRootPow_eq, ghostCoeffPoly_eq, Polynomial.map_prod]
      simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change ∏ i ∈ S_rt, (Polynomial.X - Polynomial.C (r_fn i)) ^ m_fn i =
        ∏ i ∈ Finset.range (ghostSupportBound p n),
          (Polynomial.X - Polynomial.C (r_fn i)) ^ m_fn i
      refine Finset.prod_subset (Finset.filter_subset _ _) fun kb hkb hnot ↦ ?_
      have h0 : m_fn kb = 0 := by
        by_contra hpos
        exact hnot (Finset.mem_filter.mpr ⟨hkb, Nat.pos_of_ne_zero hpos⟩)
      simp [h0]
    have hhat_eq : ∀ kb ∈ S_rt,
        Polynomial.lagrangeHatFactor S_rt r_fn m_fn kb =
          (ghostHatFactor p a s n {kb}).map ι_K := by
      intro kb hkb
      rw [Polynomial.lagrangeHatFactor_eq, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase,
        Polynomial.map_prod]
      simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change ∏ i ∈ S_rt.erase kb, (Polynomial.X - Polynomial.C (r_fn i)) ^ m_fn i =
        ∏ i ∈ (Finset.range (ghostSupportBound p n)).erase kb,
          (Polynomial.X - Polynomial.C (r_fn i)) ^ m_fn i
      have hsub : S_rt.erase kb ⊆ (Finset.range (ghostSupportBound p n)).erase kb :=
        Finset.erase_subset_erase kb (Finset.filter_subset _ _)
      refine Finset.prod_subset hsub fun j hj hnot ↦ ?_
      obtain ⟨hj_ne, hj_r⟩ := Finset.mem_erase.mp hj
      have h0 : m_fn j = 0 := by
        by_contra hpos
        exact hnot (Finset.mem_erase.mpr
          ⟨hj_ne, Finset.mem_filter.mpr ⟨hj_r, Nat.pos_of_ne_zero hpos⟩⟩)
      simp [h0]
    obtain ⟨_, h_sub, ⟨hh_eq, _, hh_int_fn⟩, _⟩ :=
      PowerSeries.IsRestricted.existsUnique_weierstrassMultiplicityInterpolation S_rt r_fn m_fn
        hr_inj hr_norm hm_pos (c_ser s hs n)
    have hh_int : ∀ m, ‖(h_sub : PowerSeries K).coeff m‖ ≤ 1 :=
      hh_int_fn (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
        (hc_int s hs n)
    refine ⟨(h_sub : PowerSeries K), hh_int, fun {w} hw ↦ ?_⟩
    set r := max ((1 : ℝ) / 2) ‖w‖
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) hw
    let φ := PowerSeries.IsRestricted.evalHom (R := K) hr0 (le_max_right ((1 : ℝ) / 2) ‖w‖)
    let c_r : PowerSeries.IsRestricted.subring (R := K) r :=
      ⟨(c_ser s hs n : PowerSeries K), isRestricted_of_coeff_norm_le_one hr0 hr1 (hc_int s hs n)⟩
    let h_r : PowerSeries.IsRestricted.subring (R := K) r :=
      ⟨(h_sub : PowerSeries K), isRestricted_of_coeff_norm_le_one hr0 hr1 hh_int⟩
    let polyTerm : {kb // kb ∈ S_rt} → Polynomial K := fun j ↦
      (∑ i ∈ Finset.range (m_fn j.1),
        Polynomial.C (ghostLagrangeCoeff p a s n j.1 i (c_ser s hs n)) *
          (Polynomial.X - Polynomial.C (r_fn j.1)) ^ i) *
        (ghostHatFactor p a s n {j.1}).map ι_K
    have hcr_eq : c_r =
        (∑ j ∈ S_rt.attach, PowerSeries.IsRestricted.polyToSubring r (polyTerm j)) +
          h_r * PowerSeries.IsRestricted.polyToSubring r ((ghostCoeffPoly p a s n).map ι_K) := by
      rw [← map_sum] at hh_eq ⊢
      apply Subtype.ext
      have hval := congrArg Subtype.val hh_eq
      simp only [Subring.coe_add, Subring.coe_mul,
        PowerSeries.IsRestricted.coe_polyToSubring] at hval ⊢
      rw [hval, hprod_eq]
      congr 1
      norm_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [polyTerm]
      rw [hhat_eq j.1 j.2]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [ghostLagrangeCoeff_eq hp2_ne]
    rw [evalOpenDisk_eq, evalOpenDisk_eq]
    change φ c_r = _ + φ h_r * _
    rw [hcr_eq, map_add, map_sum, map_mul, PowerSeries.IsRestricted.evalHom_polyToSubring,
      Polynomial.eval_map]
    congr 1
    rw [← Finset.sum_attach S_rt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.IsRestricted.evalHom_polyToSubring]
    dsimp [polyTerm]
    rw [Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [r_fn]
  choose h_fam hh_fam_int hh_fam_eq using hHL
  have hunit_fam : ∀ (s : ℕ) (hs : s < p - 1) (n : ℕ) (hn1 : 1 ≤ n),
      ‖(h_fam s hs n hn1).coeff 0‖ = 1 := by
    intro s hs n hn1
    obtain ⟨k, hk2, hcong, hiw_eq⟩ := exists_noncong_iwahori_eq hp ha2 ha4 hs hn1
    obtain ⟨hcong'', hiw_eq''⟩ := iwahori_and_noncong_companion_al hp hs hcong
    set s'' : ℕ := modSubOne p (k - 2 - (a : ℤ) - (s : ℤ))
    have hs'' : s'' < p - 1 := modSubOne_lt hp2 _
    set wk_qp : ℚ_[p] := ((weightPoint p k : ℤ_[p]) : ℚ_[p])
    set w_k : K := algebraMap ℚ_[p] K wk_qp
    have hwk_lt1 : ‖w_k‖ < 1 := by
      dsimp [w_k]; rw [norm_algebraMap']
      exact (norm_weightPoint_le hp2_ne k).trans_lt
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    have hNP_wk_eq : ∀ t < p - 1,
        ghostNewtonPolygon p a t w_k = ghostNewtonPolygon p a t wk_qp := by
      intro t _
      rw [ghostNewtonPolygon_eq, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
        PowerSeries.newtonPolygon_def]
      congr 1; funext j
      rw [coeff_evalGhostSeries, coeff_evalGhostSeries]
      have hev : Polynomial.eval₂ ι_K w_k (ghostCoeffPoly p a t j) =
          algebraMap ℚ_[p] K
            (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk_qp
              (ghostCoeffPoly p a t j)) := by
        simpa [ι_K, w_k] using (Polynomial.hom_eval₂ (ghostCoeffPoly p a t j)
          (algebraMap ℤ_[p] ℚ_[p]) (algebraMap ℚ_[p] K) wk_qp).symm
      rw [hev, padicNormAddVal_algebraMap_padic_cr]
    have hval_ge_at_wk : ∀ (t : ℕ) (ht : t < p - 1),
        (k - (ghostBaseWeight p a t : ℤ)) % ((p : ℤ) - 1) ≠ 0 →
        iwahoriClassicalRank p a t k = (n : ℤ) →
        let gn_wk := Polynomial.eval₂ ι_K w_k (ghostCoeffPoly p a t n)
        gn_wk ≠ 0 ∧
          (padicNormAddVal p K gn_wk).untop₀ ≤
            (padicNormAddVal p K
              (evalOpenDisk hwk_lt1 (c_ser t ht n : PowerSeries K) (hc_int t ht n))).untop₀ ∧
          (‖(h_fam t ht n hn1).coeff 0‖ < 1 →
            (padicNormAddVal p K gn_wk).untop₀ <
              (padicNormAddVal p K
                (evalOpenDisk hwk_lt1 (c_ser t ht n : PowerSeries K) (hc_int t ht n))).untop₀) ∧
          (padicNormAddVal p K gn_wk).untop₀ =
            ∑ i ∈ Finset.range n, ghostClassicalSlope p a t k i := by
      intro t ht hcong_t hiw_t gn_wk
      have hvtx_qp := isGhostPolygonVertex_at_iwahoriRank hp ha1 ha4 ht hk2 (by omega)
      have hn_toNat : (iwahoriClassicalRank p a t k).toNat = n := by omega
      rw [hn_toNat] at hvtx_qp
      have hvtx_K : IsGhostPolygonVertex p a t w_k n := by
        rw [isGhostPolygonVertex_iff, hNP_wk_eq t ht]
        exact (isGhostPolygonVertex_iff p a t wk_qp n).mp hvtx_qp
      have hgn_ne : gn_wk ≠ 0 := by
        intro h0
        have htop := ghostNewtonPolygon_eq_at_vertex hvtx_K
        dsimp [gn_wk] at h0
        rw [h0, AddValuation.map_zero] at htop
        obtain ⟨_, hp_prev, hp_next, _⟩ := (isGhostPolygonVertex_iff p a t w_k n).mp hvtx_K
        have hconv : TauCeti.IsConvexSeq (ghostNewtonPolygon p a t w_k) := by
          rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
          exact TauCeti.isConvexSeq_lowerConvexEnvelope _
        exact hconv.ne_top_of_le_of_le hp_prev hp_next (by omega) (by omega) htop
      have hsum_gt : padicNormAddVal p K gn_wk <
          padicNormAddVal p K
            (∑ kb ∈ (Finset.range (ghostSupportBound p n)).filter (0 < ghostExp p a t n ·),
              ∑ i ∈ Finset.range (ghostExp p a t n kb),
                ghostLagrangeCoeff p a t n kb i (c_ser t ht n) *
                  (w_k - algebraMap ℚ_[p] K
                    ((weightPoint p (ghostWeight p a t kb : ℤ) : ℤ_[p]) : ℚ_[p])) ^ i *
                  Polynomial.eval₂ ι_K w_k (ghostHatFactor p a t n {kb})) := by
        have hfin_sum : ∀ (F : Finset ℕ) (term : ℕ → K),
            (∀ x ∈ F, padicNormAddVal p K gn_wk < padicNormAddVal p K (term x)) →
            padicNormAddVal p K gn_wk < padicNormAddVal p K (∑ x ∈ F, term x) := by
          intro F term hterm
          induction F using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, AddValuation.map_zero, padicNormAddVal_apply_of_ne_zero hgn_ne]
            exact WithTop.coe_lt_top _
          | @insert x F hx ih =>
            rw [Finset.sum_insert hx]
            exact (lt_min (hterm x (Finset.mem_insert_self x F))
              (ih fun y hy ↦ hterm y (Finset.mem_insert_of_mem hy))).trans_le
              (AddValuation.map_add _ _ _)
        refine hfin_sum _ _ fun kb _ ↦ hfin_sum _ _ fun i hi ↦ ?_
        exact (ghostLagrangeSummand_above_newtonPolygon hp ha1 ha4 ht hwk_lt1
          (Finset.mem_range.mp hi) (hbound t ht n kb i (Finset.mem_range.mp hi))).2 hvtx_K
      have hh_norm_le1 := heval_norm_le hwk_lt1 (h_fam t ht n hn1) (hh_fam_int t ht n hn1)
      have hh_val_nn : padicNormAddVal p K gn_wk ≤
          padicNormAddVal p K (evalOpenDisk hwk_lt1 (h_fam t ht n hn1) (hh_fam_int t ht n hn1) *
            gn_wk) := by
        by_cases hh0 : evalOpenDisk hwk_lt1 (h_fam t ht n hn1) (hh_fam_int t ht n hn1) = 0
        · rw [hh0, zero_mul, AddValuation.map_zero]; exact le_top
        · rw [AddValuation.map_mul, padicNormAddVal_apply_of_ne_zero hh0,
            padicNormAddVal_apply_of_ne_zero hgn_ne, ← WithTop.coe_add, WithTop.coe_le_coe]
          have hv_nn : 0 ≤ -Real.log ‖evalOpenDisk hwk_lt1 (h_fam t ht n hn1)
              (hh_fam_int t ht n hn1)‖ / Real.log (p : ℝ) :=
            div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hh_norm_le1))
              (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).le
          linarith
      have hc_val_ge : padicNormAddVal p K gn_wk ≤
          padicNormAddVal p K
            (evalOpenDisk hwk_lt1 (c_ser t ht n : PowerSeries K) (hc_int t ht n)) := by
        rw [hh_fam_eq t ht n hn1 hwk_lt1]
        exact (le_min hsum_gt.le hh_val_nn).trans (AddValuation.map_add _ _ _)
      have hsl_sum : (padicNormAddVal p K gn_wk).untop₀ =
          ∑ i ∈ Finset.range n, ghostClassicalSlope p a t k i := by
        have htop_eq := (ghostNewtonPolygon_eq_at_vertex hvtx_K).symm
        rw [htop_eq, hNP_wk_eq t ht]
        have h0_eq : ghostNewtonPolygon p a t wk_qp 0 = 0 := by
          rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
            TauCeti.lowerConvexEnvelope_eq_of_forall_lt (isAdmissible_ghostSeq_cr (p := p) a t
              (by dsimp [wk_qp]; exact (norm_weightPoint_le hp2_ne k).trans_lt
                    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))))
              (fun j hj ↦ by omega),
            coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one, AddValuation.map_one]
        suffices ∀ m ≤ n, (ghostNewtonPolygon p a t wk_qp m).untop₀ =
            ∑ i ∈ Finset.range m, ghostClassicalSlope p a t k i by
          exact this n le_rfl
        intro m
        induction m with
        | zero => intro _; simp [h0_eq]
        | succ m ih =>
          intro hm_le
          rw [Finset.sum_range_succ, ← ih (by omega), ghostClassicalSlope_eq,
            TauCeti.unitSlope_def]
          dsimp [wk_qp]; ring
      have hc_t_ne : evalOpenDisk hwk_lt1 (c_ser t ht n : PowerSeries K) (hc_int t ht n) ≠ 0 := by
        intro h0
        have hal_t := hAL t ht n k hn1 hk2 hcong_t hiw_t
        dsimp only at hal_t
        rw [h0, AddValuation.map_zero, WithTop.top_add] at hal_t
        exact WithTop.top_ne_coe hal_t
      refine ⟨hgn_ne,
        WithTop.untop₀_le_untop₀
          (by rw [padicNormAddVal_apply_of_ne_zero hc_t_ne]; exact WithTop.coe_ne_top) hc_val_ge,
        fun hh_lt1 ↦ ?_, hsl_sum⟩
      obtain ⟨t_val, ht_le1, hsplit_h⟩ :=
        heval_split_const_X hwk_lt1 (h_fam t ht n hn1) (hh_fam_int t ht n hn1)
      have hh_eval_lt1 :
          ‖evalOpenDisk hwk_lt1 (h_fam t ht n hn1) (hh_fam_int t ht n hn1)‖ < 1 := by
        rw [hsplit_h]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hh_lt1 ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left ht_le1 (norm_nonneg w_k)).trans_lt (by linarith)
      have hh_prod_gt : padicNormAddVal p K gn_wk <
          padicNormAddVal p K
            (evalOpenDisk hwk_lt1 (h_fam t ht n hn1) (hh_fam_int t ht n hn1) * gn_wk) := by
        by_cases hh0 : evalOpenDisk hwk_lt1 (h_fam t ht n hn1) (hh_fam_int t ht n hn1) = 0
        · rw [hh0, zero_mul, AddValuation.map_zero, padicNormAddVal_apply_of_ne_zero hgn_ne]
          exact WithTop.coe_lt_top _
        · rw [AddValuation.map_mul, padicNormAddVal_apply_of_ne_zero hh0,
            padicNormAddVal_apply_of_ne_zero hgn_ne, ← WithTop.coe_add, WithTop.coe_lt_coe]
          have hv_pos : 0 < -Real.log ‖evalOpenDisk hwk_lt1 (h_fam t ht n hn1)
              (hh_fam_int t ht n hn1)‖ / Real.log (p : ℝ) :=
            div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hh0) hh_eval_lt1))
              (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt))
          linarith
      have hc_gt : padicNormAddVal p K gn_wk <
          padicNormAddVal p K
            (evalOpenDisk hwk_lt1 (c_ser t ht n : PowerSeries K) (hc_int t ht n)) := by
        rw [hh_fam_eq t ht n hn1 hwk_lt1]
        exact (lt_min hsum_gt hh_prod_gt).trans_le (AddValuation.map_add _ _ _)
      rw [padicNormAddVal_apply_of_ne_zero hgn_ne, padicNormAddVal_apply_of_ne_zero hc_t_ne]
        at hc_gt ⊢
      rwa [WithTop.untop₀_coe, WithTop.untop₀_coe, ← WithTop.coe_lt_coe]
    obtain ⟨_, hge_s, hstrict_s, hsl_s⟩ := hval_ge_at_wk s hs hcong hiw_eq
    obtain ⟨_, hge_s'', _, hsl_s''⟩ := hval_ge_at_wk s'' hs'' hcong'' (hiw_eq''.trans hiw_eq)
    have hal_c := hAL s hs n k hn1 hk2 hcong hiw_eq
    dsimp only at hal_c
    have hc_s_ne : evalOpenDisk hwk_lt1 (c_ser s hs n : PowerSeries K) (hc_int s hs n) ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero, WithTop.top_add] at hal_c
      exact WithTop.top_ne_coe hal_c
    have hc_s''_ne :
        evalOpenDisk hwk_lt1 (c_ser s'' hs'' n : PowerSeries K) (hc_int s'' hs'' n) ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero, WithTop.add_top] at hal_c
      exact WithTop.top_ne_coe hal_c
    have hal_c_real :
        (padicNormAddVal p K
          (evalOpenDisk hwk_lt1 (c_ser s hs n : PowerSeries K) (hc_int s hs n))).untop₀ +
        (padicNormAddVal p K
          (evalOpenDisk hwk_lt1 (c_ser s'' hs'' n : PowerSeries K) (hc_int s'' hs'' n))).untop₀ =
        (n : ℝ) * ((k : ℝ) - 1) := by
      rw [padicNormAddVal_apply_of_ne_zero hc_s_ne, padicNormAddVal_apply_of_ne_zero hc_s''_ne,
        ← WithTop.coe_add, WithTop.coe_eq_coe] at hal_c
      rwa [padicNormAddVal_apply_of_ne_zero hc_s_ne, padicNormAddVal_apply_of_ne_zero hc_s''_ne,
        WithTop.untop₀_coe, WithTop.untop₀_coe]
    have hal_g_real :
        (padicNormAddVal p K (Polynomial.eval₂ ι_K w_k (ghostCoeffPoly p a s n))).untop₀ +
        (padicNormAddVal p K (Polynomial.eval₂ ι_K w_k (ghostCoeffPoly p a s'' n))).untop₀ =
        (n : ℝ) * ((k : ℝ) - 1) := by
      rw [hsl_s, hsl_s'', ← Finset.sum_range_reflect (fun i ↦ ghostClassicalSlope p a s'' k i) n,
        ← Finset.sum_add_distrib]
      have hpair : ∀ i ∈ Finset.range n,
          ghostClassicalSlope p a s k i + ghostClassicalSlope p a s'' k (n - 1 - i) =
            (k : ℝ) - 1 := by
        intro i hi
        have htn : (iwahoriClassicalRank p a s k).toNat = n := by omega
        have hal_i := (ltxz_ghost_al_gouvea_and_duality p hp ha1 ha4 hs).1 k i hk2 hcong
          (by rw [htn]; exact Finset.mem_range.mp hi)
        rwa [htn] at hal_i
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_antisymm (hh_fam_int s hs n hn1 0) ?_
    by_contra hlt1
    push Not at hlt1
    have hgt := hstrict_s hlt1
    linarith
  intro s hs w_star hw
  let a_C : ℕ → WithTop ℝ := fun n ↦
    padicNormAddVal p K (evalOpenDisk hw (c_ser s hs n : PowerSeries K) (hc_int s hs n))
  let a_G : ℕ → WithTop ℝ := fun n ↦
    padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n))
  have ha_C0 : a_C 0 = 0 := by
    dsimp [a_C]
    have h1 : (c_ser s hs 0 : PowerSeries K) = 1 := congrArg Subtype.val (hc0 s hs)
    have hev1 : evalOpenDisk hw (c_ser s hs 0 : PowerSeries K) (hc_int s hs 0) = 1 := by
      rw [evalOpenDisk_eq]
      set r := max ((1 : ℝ) / 2) ‖w_star‖
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have heq_one : (⟨(c_ser s hs 0 : PowerSeries K),
          isRestricted_of_coeff_norm_le_one hr0 (max_lt (by norm_num) hw) (hc_int s hs 0)⟩ :
          PowerSeries.IsRestricted.subring (R := K) r) = 1 := Subtype.ext h1
      rw [heq_one, map_one]
    rw [hev1, AddValuation.map_one]
  have hadm_C : TauCeti.IsAdmissible a_C := by
    refine TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun n ↦ ?_⟩
    set cn := evalOpenDisk hw (c_ser s hs n : PowerSeries K) (hc_int s hs n)
    change _ ≤ padicNormAddVal p K cn
    by_cases hcn : cn = 0
    · simp [hcn]
    · rw [padicNormAddVal_apply_of_ne_zero hcn, zero_mul, add_zero, WithTop.coe_le_coe]
      exact div_nonneg
        (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg cn)
          (heval_norm_le hw (c_ser s hs n : PowerSeries K) (hc_int s hs n))))
        (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).le
  have hadm_G := isAdmissible_ghostSeq_cr (p := p) a s hw
  have hclaim : ∀ n : ℕ, ghostNewtonPolygon p a s w_star n ≤ a_C n ∧
      (IsGhostPolygonVertex p a s w_star n → a_C n = a_G n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn_ne0
    · refine ⟨?_, fun hvtx ↦
        False.elim (by have := ((isGhostPolygonVertex_iff p a s w_star 0).mp hvtx).1; omega)⟩
      rw [ha_C0, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
        TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm_G (fun j hj ↦ by omega),
        coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one, AddValuation.map_one]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn_ne0
      obtain ⟨t_val, ht_le1, hsplit_h⟩ :=
        heval_split_const_X hw (h_fam s hs n hn1) (hh_fam_int s hs n hn1)
      have hh_norm1 : ‖evalOpenDisk hw (h_fam s hs n hn1) (hh_fam_int s hs n hn1)‖ = 1 := by
        rw [hsplit_h, add_comm]
        have hlt_wt : ‖w_star * t_val‖ < ‖(h_fam s hs n hn1).coeff 0‖ := by
          rw [hunit_fam s hs n hn1, norm_mul]
          exact (mul_le_mul_of_nonneg_left ht_le1 (norm_nonneg w_star)).trans_lt (by linarith)
        rw [norm_add_eq_right_of_norm_lt_cr hlt_wt, hunit_fam s hs n hn1]
      have hh_val_eq : padicNormAddVal p K
          (evalOpenDisk hw (h_fam s hs n hn1) (hh_fam_int s hs n hn1) *
            Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n)) = a_G n := by
        have hh_ne : evalOpenDisk hw (h_fam s hs n hn1) (hh_fam_int s hs n hn1) ≠ 0 :=
          norm_pos_iff.mp (by rw [hh_norm1]; exact zero_lt_one)
        rw [AddValuation.map_mul, padicNormAddVal_apply_of_ne_zero hh_ne, hh_norm1, Real.log_one,
          neg_zero, zero_div, WithTop.coe_zero, zero_add]
      set sum_HL : K :=
        ∑ kb ∈ (Finset.range (ghostSupportBound p n)).filter (0 < ghostExp p a s n ·),
          ∑ i ∈ Finset.range (ghostExp p a s n kb),
            ghostLagrangeCoeff p a s n kb i (c_ser s hs n) *
              (w_star - algebraMap ℚ_[p] K
                ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])) ^ i *
              Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n {kb})
      have hsum_ge : ghostNewtonPolygon p a s w_star n ≤ padicNormAddVal p K sum_HL := by
        have hfin : ∀ (F : Finset ℕ) (term : ℕ → K),
            (∀ x ∈ F, ghostNewtonPolygon p a s w_star n ≤ padicNormAddVal p K (term x)) →
            ghostNewtonPolygon p a s w_star n ≤ padicNormAddVal p K (∑ x ∈ F, term x) := by
          intro F term hterm
          induction F using Finset.induction_on with
          | empty => rw [Finset.sum_empty, AddValuation.map_zero]; exact le_top
          | @insert x F hx ih =>
            rw [Finset.sum_insert hx]
            exact (le_min (hterm x (Finset.mem_insert_self x F))
              (ih fun y hy ↦ hterm y (Finset.mem_insert_of_mem hy))).trans
              (AddValuation.map_add _ _ _)
        exact hfin _ _ fun kb _ ↦ hfin _ _ fun i hi ↦
          (ghostLagrangeSummand_above_newtonPolygon hp ha1 ha4 hs hw
            (Finset.mem_range.mp hi) (hbound s hs n kb i (Finset.mem_range.mp hi))).1
      have hNP_le_aG : ghostNewtonPolygon p a s w_star n ≤ a_G n := by
        rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
        simpa [a_G, coeff_evalGhostSeries] using TauCeti.lowerConvexEnvelope_le hadm_G n
      refine ⟨?_, fun hvtx ↦ ?_⟩
      · dsimp [a_C]; rw [hh_fam_eq s hs n hn1 hw]
        exact (le_min hsum_ge (hh_val_eq.symm ▸ hNP_le_aG)).trans (AddValuation.map_add _ _ _)
      · have hgn_ne : Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n) ≠ 0 := by
          intro h0
          have htop := ghostNewtonPolygon_eq_at_vertex hvtx
          rw [h0, AddValuation.map_zero] at htop
          obtain ⟨_, hp_prev, hp_next, _⟩ := (isGhostPolygonVertex_iff p a s w_star n).mp hvtx
          have hconv : TauCeti.IsConvexSeq (ghostNewtonPolygon p a s w_star) := by
            rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
            exact TauCeti.isConvexSeq_lowerConvexEnvelope _
          exact hconv.ne_top_of_le_of_le hp_prev hp_next (by omega) (by omega) htop
        have hsum_gt : a_G n < padicNormAddVal p K sum_HL := by
          have hfin : ∀ (F : Finset ℕ) (term : ℕ → K),
              (∀ x ∈ F, a_G n < padicNormAddVal p K (term x)) →
              a_G n < padicNormAddVal p K (∑ x ∈ F, term x) := by
            intro F term hterm
            induction F using Finset.induction_on with
            | empty =>
              dsimp [a_G]
              rw [AddValuation.map_zero, padicNormAddVal_apply_of_ne_zero hgn_ne]
              exact WithTop.coe_lt_top _
            | @insert x F hx ih =>
              rw [Finset.sum_insert hx]
              exact (lt_min (hterm x (Finset.mem_insert_self x F))
                (ih fun y hy ↦ hterm y (Finset.mem_insert_of_mem hy))).trans_le
                (AddValuation.map_add _ _ _)
          exact hfin _ _ fun kb _ ↦ hfin _ _ fun i hi ↦
            (ghostLagrangeSummand_above_newtonPolygon hp ha1 ha4 hs hw
              (Finset.mem_range.mp hi) (hbound s hs n kb i (Finset.mem_range.mp hi))).2 hvtx
        dsimp [a_C]; rw [hh_fam_eq s hs n hn1 hw]
        set hg_term := evalOpenDisk hw (h_fam s hs n hn1) (hh_fam_int s hs n hn1) *
          Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n)
        have hhg_ne : hg_term ≠ 0 := by
          dsimp [hg_term]
          exact mul_ne_zero (norm_pos_iff.mp (by rw [hh_norm1]; exact zero_lt_one)) hgn_ne
        by_cases hs0 : sum_HL = 0
        · change padicNormAddVal p K (sum_HL + hg_term) = a_G n
          rw [hs0, zero_add]; exact hh_val_eq
        · have hlt_norm : ‖sum_HL‖ < ‖hg_term‖ := by
            refine norm_lt_of_padicNormAddVal_lt_cr (p := p) hs0 hhg_ne ?_
            rw [hh_val_eq]
            rw [padicNormAddVal_apply_of_ne_zero hs0] at hsum_gt ⊢
            dsimp [a_G] at hsum_gt ⊢
            rw [padicNormAddVal_apply_of_ne_zero hgn_ne] at hsum_gt ⊢
            exact WithTop.coe_lt_coe.mp hsum_gt
          change padicNormAddVal p K (sum_HL + hg_term) = a_G n
          have hadd_ne : sum_HL + hg_term ≠ 0 :=
            norm_pos_iff.mp (by rw [norm_add_eq_right_of_norm_lt_cr hlt_norm]
                                exact norm_pos_iff.mpr hhg_ne)
          rw [← hh_val_eq, padicNormAddVal_apply_of_ne_zero hadd_ne,
            padicNormAddVal_apply_of_ne_zero hhg_ne, norm_add_eq_right_of_norm_lt_cr hlt_norm]
  have hNP_G_fin : ∀ m : ℕ, ghostNewtonPolygon p a s w_star m ≠ ⊤ := by
    intro m
    rcases m with _ | m'
    · rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
        TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm_G (fun j hj ↦ by omega),
        coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one, AddValuation.map_one]
      exact WithTop.coe_ne_top
    · obtain ⟨N, hN_ge, P, Q, hPQ⟩ :=
        exists_isCoprime_ghostCoeffPoly (a := a) (s := s) hp2 (by omega) hs (m' + 1)
      have hor_ne : Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s (m' + 1)) ≠ 0 ∨
          Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s N) ≠ 0 := by
        by_contra hboth; push Not at hboth
        have hb1 : Polynomial.eval₂ (algebraMap ℚ_[p] K) w_star
            (Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) (ghostCoeffPoly p a s (m' + 1))) = 0 := by
          rw [Polynomial.eval₂_map]; exact hboth.1
        have hb2 : Polynomial.eval₂ (algebraMap ℚ_[p] K) w_star
            (Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) (ghostCoeffPoly p a s N)) = 0 := by
          rw [Polynomial.eval₂_map]; exact hboth.2
        have hPQ' := congrArg (Polynomial.eval₂ (algebraMap ℚ_[p] K) w_star) hPQ
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one,
          hb1, hb2, mul_zero, add_zero] at hPQ'
        exact zero_ne_one hPQ'
      rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
        TauCeti.lowerConvexEnvelope_ne_top_iff hadm_G]
      rcases hor_ne with hne1 | hneN
      · refine ⟨0, Nat.zero_le _, m' + 1, le_rfl, by simp, ?_⟩
        rw [coeff_evalGhostSeries, padicNormAddVal_apply_of_ne_zero hne1]; exact WithTop.coe_ne_top
      · refine ⟨0, Nat.zero_le _, N, hN_ge, by simp, ?_⟩
        rw [coeff_evalGhostSeries, padicNormAddVal_apply_of_ne_zero hneN]; exact WithTop.coe_ne_top
  funext n
  rw [PowerSeries.newtonPolygon_def]
  simp_rw [PowerSeries.coeff_mk]
  have hle_G_C : ghostNewtonPolygon p a s w_star n ≤ TauCeti.lowerConvexEnvelope a_C n := by
    refine TauCeti.le_lowerConvexEnvelope ?_ (fun m ↦ ?_) n
    · rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
      exact TauCeti.isConvexSeq_lowerConvexEnvelope _
    · simpa [a_C] using (hclaim m).1
  refine le_antisymm ?_ hle_G_C
  change TauCeti.lowerConvexEnvelope a_C n ≤ ghostNewtonPolygon p a s w_star n
  rcases eq_or_ne n 0 with rfl | hn_ne0
  · refine (TauCeti.lowerConvexEnvelope_le hadm_C 0).trans ?_
    rw [ha_C0, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
      TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm_G (fun j hj ↦ by omega),
      coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one, AddValuation.map_one]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn_ne0
    by_cases hvtx : IsGhostPolygonVertex p a s w_star n
    · exact (TauCeti.lowerConvexEnvelope_le hadm_C n).trans_eq
        (((hclaim n).2 hvtx).trans (ghostNewtonPolygon_eq_at_vertex hvtx).symm)
    · have hex_ns : ∃ k' : ℕ, True ∧ (n : ℝ) ∈ nearSteinbergInterval p a s w_star k' := by
        obtain ⟨k', hk'⟩ := not_not.mp
          (((ltxz_ghost_near_steinberg_vertices p hp ha1 ha4 hs hw).2.1 n hn1).not.mp hvtx)
        exact ⟨k', trivial, hk'⟩
      obtain ⟨k', _, hn_in_k', hL'_pos, hc'_nn, hnm_lt, hnp_gt, hend_not_ns⟩ :=
        exists_max_nearSteinberg_endpoints hp ha1 ha4 hs hw hn1 (fun _ ↦ True) hex_ns
      set L' : ℕ := nearSteinbergRadius p a s w_star k'
      set c_k' : ℤ := (k' : ℤ) + 1 - deltaShift p a s
      set n_minus : ℕ := (c_k' - (L' : ℤ)).toNat
      set n_plus : ℕ := (c_k' + (L' : ℤ)).toNat
      have hend_eq : ∀ n_e : ℕ, (n_e = n_minus ∨ n_e = n_plus) →
          a_C n_e = ghostNewtonPolygon p a s w_star n_e := by
        intro n_e hne_or
        rcases eq_or_ne n_e 0 with rfl | hne0
        · rw [ha_C0, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
            TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm_G (fun j hj ↦ by omega),
            coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one, AddValuation.map_one]
        · have hvtx_e : IsGhostPolygonVertex p a s w_star n_e :=
            ((ltxz_ghost_near_steinberg_vertices p hp ha1 ha4 hs hw).2.1 n_e
              (Nat.pos_of_ne_zero hne0)).mpr
              fun ⟨k'', hk''⟩ ↦ hend_not_ns n_e hne_or k'' trivial hk''
          exact ((hclaim n_e).2 hvtx_e).trans (ghostNewtonPolygon_eq_at_vertex hvtx_e).symm
      have ha_Cm_ne : a_C n_minus ≠ ⊤ := by rw [hend_eq n_minus (Or.inl rfl)]; exact hNP_G_fin _
      have ha_Cp_ne : a_C n_plus ≠ ⊤ := by rw [hend_eq n_plus (Or.inr rfl)]; exact hNP_G_fin _
      refine (lowerConvexEnvelope_le_chord hadm_C hnm_lt hnp_gt ha_Cm_ne ha_Cp_ne).trans_eq ?_
      rw [hend_eq n_minus (Or.inl rfl), hend_eq n_plus (Or.inr rfl),
        ← WithTop.coe_untop₀_of_ne_top (hNP_G_fin n), WithTop.coe_eq_coe]
      have hconst_sl : ∀ m : ℕ, n_minus < m → m < n_plus →
          TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) (m - 1) =
            TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) m := by
        intro m hm1 hm2
        have hconv : TauCeti.IsConvexSeq (ghostNewtonPolygon p a s w_star) := by
          rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
          exact TauCeti.isConvexSeq_lowerConvexEnvelope _
        obtain ⟨_, htwo⟩ := TauCeti.isConvexSeq_iff_two_mul_le.mp hconv
        have hle_sl : TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) (m - 1) ≤
            TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) m := by
          rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]
          have hmid := htwo (m - 1) (hNP_G_fin (m - 1))
            (by rw [show m - 1 + 2 = m + 1 by omega]; exact hNP_G_fin (m + 1))
          rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hmid
          rw [show m - 1 + 1 = m by omega]
          linarith
        by_contra hne_sl
        have hvtx_m : IsGhostPolygonVertex p a s w_star m :=
          (isGhostPolygonVertex_iff p a s w_star m).mpr
            ⟨by omega, hNP_G_fin (m - 1), hNP_G_fin (m + 1), lt_of_le_of_ne hle_sl hne_sl⟩
        have hm_in : (m : ℝ) ∈ nearSteinbergInterval p a s w_star k' := by
          rw [nearSteinbergInterval_eq]
          simp only [L', show L' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
          have hnm_z : (n_minus : ℤ) = c_k' - (L' : ℤ) := Int.toNat_of_nonneg hc'_nn
          have hnp_z : (n_plus : ℤ) = c_k' + (L' : ℤ) := Int.toNat_of_nonneg (by omega)
          exact ⟨by exact_mod_cast (by omega : c_k' - (L' : ℤ) < (m : ℤ)),
            by exact_mod_cast (by omega : (m : ℤ) < c_k' + (L' : ℤ))⟩
        exact ((ltxz_ghost_near_steinberg_vertices p hp ha1 ha4 hs hw).2.1 m (by omega)).mp
          hvtx_m ⟨k', hm_in⟩
      set μ := TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) n_minus
      have hsl_μ : ∀ j : ℕ, n_minus ≤ j → j < n_plus →
          TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) j = μ := by
        intro j hj1 hj2
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
        induction d with
        | zero => rfl
        | succ d ih =>
          have ih' := ih (by omega) (by omega)
          have hst := hconst_sl (n_minus + d + 1) (by omega) hj2
          rw [show n_minus + d + 1 - 1 = n_minus + d by omega] at hst
          exact hst.symm.trans ih'
      have haff : ∀ d : ℕ, n_minus + d ≤ n_plus →
          (ghostNewtonPolygon p a s w_star (n_minus + d)).untop₀ =
            (ghostNewtonPolygon p a s w_star n_minus).untop₀ + (d : ℝ) * μ := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd_le
          have ih' := ih (by omega)
          have hsl := hsl_μ (n_minus + d) (by omega) (by omega)
          rw [TauCeti.unitSlope_def] at hsl
          have : n_minus + (d + 1) = n_minus + d + 1 := by omega
          rw [this]; push_cast; linarith
      have hn_val := haff (n - n_minus) (by omega)
      have hp_val := haff (n_plus - n_minus) (by omega)
      rw [show n_minus + (n - n_minus) = n by omega] at hn_val
      rw [show n_minus + (n_plus - n_minus) = n_plus by omega] at hp_val
      rw [hn_val, hp_val]
      have hd_sum : ((n_plus - n_minus : ℕ) : ℝ) =
          ((n - n_minus : ℕ) : ℝ) + ((n_plus - n : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n_plus - n_minus = (n - n_minus) + (n_plus - n))
      have hd_pos : 0 < ((n_plus - n_minus : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n_plus - n_minus)
      rw [div_eq_iff hd_pos.ne', hd_sum]
      ring

end ModularForm.GhostSeries
