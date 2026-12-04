module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicBounds
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLocal
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicParams

import PaperLib.NumberTheory.DiophantineApproximation.YuPadicBaker
import PaperLib.NumberTheory.DiophantineApproximation.YuPadicBox
import PaperLib.NumberTheory.DiophantineApproximation.YuPadicCases
import PaperLib.NumberTheory.DiophantineApproximation.YuPadicCovolume
import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLattice

/-!
# Proof Assembly for Kunrui Yu's $p$-Adic Linear Forms in Logarithms Bound

This module assembles the complete proof under standard Lean axioms of Kunrui Yu's (2007) explicit
$\mathfrak{p}$-adic
valuation bound `NumberField.YuPadic.yu_padicLogarithms_bound_core` by combining:

1. The trivial small-order branch (`yu_trivial_bound_le`) when $e \ge (p - 1)\mathrm{ord}_v$.
2. Optimal sublattice selection (`exists_optimal_sublattice`, `optimal_weighted_covolume_le`) inside
   the arithmetic lattice `yuArithLattice v α hα`.
3. The rank-`1` base case (`localOrder_le_of_finrank_eq_one`, `yu_r1_bound_le`).
4. For rank $r \ge 2$, the Baker–Yu multiplicity obstruction (`yu_baker_multiplicity_obstruction`)
   instantiated with Minkowski box bounds (`weightedBox_minkowski_bounds`, `yu_hcov_holds`,
   `yu_hcount_holds`) and the step-bound inequality (`yu_hstep_bound_holds`), followed by refutation
   of all four multiplicity cases (`yu_not_case1`–`yu_not_case4`).
-/

public section

open IsDedekindDomain BigOperators
open scoped NumberField WithZero

namespace NumberField.YuPadic

section Assembly

private theorem valued_algebraMap_eq {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

private theorem localOrder_eq_neg_log {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    localOrder v x = -WithZero.log (v.valuation K x) := by
  have hy : algebraMap K (v.adicCompletion K) x ≠ 0 :=
    (map_ne_zero (algebraMap K (v.adicCompletion K))).mpr hx
  have hval := valued_eq_exp_neg_compOrder v hy
  rw [valued_algebraMap_eq v x, compOrder_algebraMap v x] at hval
  rw [hval, WithZero.log_exp, neg_neg]

/-- Complete (under standard Lean axioms) core theorem for Kunrui Yu's $p$-adic linear forms in
logarithms bound. -/
theorem yu_padicLogarithms_bound_core
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → K) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (hb : b ≠ 0)
    (hΞ : (∏ j, α j ^ b j) - 1 ≠ 0) :
    ((-WithZero.log (v.valuation K ((∏ j, α j ^ b j) - 1)) : ℤ) : ℝ) ≤
      yuTargetConst n (Module.finrank ℚ K) (v.asIdeal.ramificationIdx ℤ)
          (v.asIdeal.inertiaDeg ℤ) p *
        Real.log ((max (Finset.univ.sup fun j ↦ (b j).natAbs) 3 : ℕ) : ℝ) *
        ∏ j, max (NumberField.absLogHeight₁ (α j))
          (max
            ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ) / (Module.finrank ℚ K : ℝ))
            (1 / (Module.finrank ℚ K : ℝ))) := by
  rw [← localOrder_eq_neg_log v hΞ]
  set d := Module.finrank ℚ K
  set e := v.asIdeal.ramificationIdx ℤ
  set f := v.asIdeal.inertiaDeg ℤ
  set B := max (Finset.univ.sup fun j ↦ (b j).natAbs) 3
  set δ : ℝ := max ((f : ℝ) * Real.log (p : ℝ) / (d : ℝ)) (1 / (d : ℝ))
  let h : Fin n → ℝ := fun j ↦ max (NumberField.absLogHeight₁ (α j)) δ
  set H_prod : ℝ := ∏ j, h j
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))
  have he : 1 ≤ e := v.asIdeal.ramificationIdx_pos ℤ
  have hf : 1 ≤ f := v.asIdeal.inertiaDeg_pos ℤ
  have hB3 : 3 ≤ B := le_max_right _ _
  have hB : ∀ j, (b j).natAbs ≤ B := fun j ↦
    le_trans (Finset.le_sup (f := fun j ↦ (b j).natAbs) (Finset.mem_univ j)) (le_max_left _ _)
  have hδ_ge : 1 / (d : ℝ) ≤ δ := le_max_right _ _
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  have hh : ∀ j, δ ≤ h j := fun j ↦ le_max_right _ _
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ_pos (hh j)
  have hH : ∀ j, NumberField.absLogHeight₁ (α j) ≤ h j := fun j ↦ le_max_left _ _
  have hH_prod_ge : (1 / (d : ℝ)) ^ n ≤ H_prod := by
    have h1 : ∀ j : Fin n, 1 / (d : ℝ) ≤ h j := fun j ↦ hδ_ge.trans (hh j)
    calc (1 / (d : ℝ)) ^ n
        = ∏ _j : Fin n, (1 / (d : ℝ)) := by simp
      _ ≤ ∏ j : Fin n, h j :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ h1 j)
  by_cases hlt : (e : ℤ) < ((p : ℤ) - 1) * localOrder v ((∏ j, α j ^ b j) - 1)
  · have hbM : b ∈ yuArithLattice v α hα := by
      rw [mem_yuArithLattice]
      have hord_pos : 0 < localOrder v ((∏ j, α j ^ b j) - 1) := by
        have hp1 : (1 : ℤ) ≤ (p : ℤ) - 1 := by have := hp.two_le; omega
        have heZ : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
        nlinarith
      have hy : algebraMap K (v.adicCompletion K) ((∏ j, α j ^ b j) - 1) ≠ 0 :=
        (map_ne_zero (algebraMap K (v.adicCompletion K))).mpr hΞ
      have hval := valued_eq_exp_neg_compOrder v hy
      rw [valued_algebraMap_eq v _, compOrder_algebraMap v _] at hval
      rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hApos : 0 < yuAVal n d := yuAVal_pos
    obtain ⟨Λ₀, hΛ₀, hbΛ₀, hr1, hopt_all, _hsatM, hpsat⟩ :=
      exists_optimal_sublattice v hp hv hα hhpos hbM hb hApos
    set r := Module.finrank ℤ Λ₀
    have hrn : r ≤ n := by
      have hle : Module.finrank ℤ Λ₀ ≤ Module.finrank ℤ (Fin n → ℤ) :=
        Submodule.finrank_le Λ₀
      rwa [Module.finrank_fin_fun] at hle
    have hopt_covol : yuAVal n d ^ r * latCovolume h Λ₀ ≤
        yuAVal n d ^ n * ((p : ℝ) ^ f - 1) * H_prod :=
      optimal_weighted_covolume_le v hp hv hα hhpos hH hbM
        (yuAVal_ge_sqrt_mul_div hn hd hf hp) hopt_all
    rcases eq_or_lt_of_le hr1 with hr_eq | hr_gt
    · have hr_one : Module.finrank ℤ Λ₀ = 1 := hr_eq.symm
      have hord_le := localOrder_le_of_finrank_eq_one v hp hv hα hhpos hH hΛ₀ hr_one
        hbΛ₀ hb hΞ hlt hB
      have hopt1 : yuAVal n d ^ 1 * latCovolume h Λ₀ ≤
          yuAVal n d ^ n * ((p : ℝ) ^ f - 1) * H_prod := by
        simpa only [r, hr_one] using hopt_covol
      exact hord_le.trans (yu_r1_bound_le hn hd he hf hp hB3 hH_prod_ge hopt1)
    · have hr2 : 2 ≤ r := hr_gt
      have hn2 : 2 ≤ n := le_trans hr2 hrn
      by_contra hnot
      replace hnot := lt_of_not_ge hnot
      set cvol := cubeSliceVol h Λ₀
      set covol := latCovolume h Λ₀
      set volRatio := cvol / covol
      have hcvol_pos : 0 < cvol := cubeSliceVol_pos hhpos Λ₀
      have hcovol_pos : 0 < covol := latCovolume_pos hhpos Λ₀
      have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
      have hcvol_ge : (2 : ℝ) ^ r ≤ cvol := two_pow_finrank_le_cubeSliceVol hhpos Λ₀
      have hcvol_le : cvol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r :=
        cubeSliceVol_le_unitBallVol_mul_sqrt_pow hhpos Λ₀
      have hcovol_ge : δ ^ r ≤ covol := pow_le_latCovolume hδ_pos hh Λ₀
      have hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r := by
        have hδr_pos : 0 < δ ^ r := pow_pos hδ_pos r
        have hball_nn : 0 ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r := by
          have := (unitBallVol_pos r).le; positivity
        exact (div_le_div_of_nonneg_right hcvol_le hcovol_pos.le).trans
          (div_le_div_of_nonneg_left hball_nn hδr_pos hcovol_ge)
      have hcov : (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * covol / δ ^ (r - 1) ≤
          yuEps r * yuU n d B r volRatio :=
        yu_hcov_holds hn2 hd hr2 hδ_ge hcvol_pos hcovol_pos hcvol_le
      have hε0 : 0 ≤ yuEps r := yuEps_nonneg r
      have hε1 : yuEps r < 1 := yuEps_lt_one (by omega)
      obtain ⟨hncard_ge, hncard_le, _, _⟩ :=
        weightedBox_minkowski_bounds hδ_pos hh Λ₀ (by omega : 0 < r) hε0 hε1 hcov
      set m := r - 1
      have hm : m + 1 = r := by omega
      have hm2 : m + 2 = r + 1 := by omega
      have hcount_r := yu_hcount_holds hn2 hd hr2 hδ_ge hcvol_pos hcovol_pos
        hcovol_ge hcvol_le hncard_ge
      have hcount : 2 * d * (yuS d B 0 * (yuT n d B r volRatio 0 + m + 1).choose (m + 1)) ≤
          yuL0 n d B r volRatio * (weightedBox h Λ₀ (yuU n d B r volRatio)).ncard := by
        rwa [Nat.add_assoc, hm]
      have hopt_sub : ∀ K' : Submodule ℤ (Fin n → ℤ), K' ≤ Λ₀ → b ∈ K' →
          yuAVal n d ^ (r - Module.finrank ℤ K') * covol ≤ latCovolume h K' := by
        intro K' hK' hbK'
        have hrk_le : Module.finrank ℤ K' ≤ r := Submodule.finrank_mono hK'
        have hK'M : K' ≤ yuArithLattice v α hα := hK'.trans hΛ₀
        have hmin := hopt_all K' hK'M hbK'
        have hpow : yuAVal n d ^ r =
            yuAVal n d ^ Module.finrank ℤ K' * yuAVal n d ^ (r - Module.finrank ℤ K') := by
          rw [← pow_add, Nat.add_sub_of_le hrk_le]
        have hmul : yuAVal n d ^ Module.finrank ℤ K' *
            (yuAVal n d ^ (r - Module.finrank ℤ K') * covol) ≤
            yuAVal n d ^ Module.finrank ℤ K' * latCovolume h K' := by
          have : yuAVal n d ^ Module.finrank ℤ K' *
              (yuAVal n d ^ (r - Module.finrank ℤ K') * covol) =
              yuAVal n d ^ r * covol := by rw [hpow]; ring
          linarith only [this, hmin]
        exact le_of_mul_le_mul_left hmul (pow_pos hApos _)
      have hL₀ : 2 ≤ yuL0 n d B r volRatio :=
        yuL0_ge_two n d B r volRatio (yuY0_pos hd (by omega) hvr_pos)
      have hkF : 1 ≤ yuKF B := le_trans (by norm_num) (yuKF_ge_two B)
      have hU_nn : 0 ≤ yuU n d B r volRatio :=
        (yuU_pos (B := B) hn2 hd hr2 hδ_ge hvr_pos hvr_le).le
      have hS₀ : 1 ≤ yuS d B 0 := yuS_pos d B 0
      have hT₀ : 1 ≤ yuT n d B r volRatio 0 := by
        rw [yuT_zero]
        exact yuT0_pos (B := B) hn2 hd hr2 hδ_ge hvr_pos hvr_le
      have hstep : ∀ k < yuKSteps d r,
          yuT n d B r volRatio (k + 1) + yuM n d B r volRatio k ≤ yuT n d B r volRatio k :=
        yuT_step (B := B) hn2 hd hr2 hδ_ge hvr_pos hvr_le
      have hSK : (m + 2) * yuS' d B r < yuS d B (yuKSteps d r) := by
        rw [hm2]; exact yuS'_lt
      have hTK : (m + 2) * yuT' n d B r volRatio ≤ yuT n d B r volRatio (yuKSteps d r) := by
        rw [hm2]; exact yuT'_le
      have hstep_raw := yu_hstep_bound_holds hn2 hd he hf hr2 hrn hp hB3 hδ_ge hcvol_pos
        hcovol_pos hcvol_ge hvr_le hncard_le hH_prod_ge hopt_covol hnot
      have hobs := yu_baker_multiplicity_obstruction
        (m := m) (L₀ := yuL0 n d B r volRatio) (kF := yuKF B) (K_steps := yuKSteps d r)
        (S' := yuS' d B r) (T' := yuT' n d B r volRatio) (B := B)
        v hp hv hm hα hδ_pos hh hH hΛ₀ hpsat hbΛ₀ hb hΞ hlt hB hB3 hL₀ hkF
        hε0 hε1 hApos hU_nn hcov hopt_sub
        (yuS d B) (yuT n d B r volRatio) (yuM n d B r volRatio)
        hS₀ hT₀ hstep hSK hTK hcount (by simpa only [yuT_zero] using hstep_raw)
      rcases hobs with ⟨dT, _hdT1, hdT2, hcase1⟩ | ⟨dT, _hdT1, hdT2, hcase2⟩ |
          ⟨r', dT, hr', hdT, hcase3⟩ | ⟨r', dT, hr', hdT, hcase4⟩
      · exact yu_not_case1 hn2 hd hr2 hrn hδ_ge hvr_pos hvr_le hdT2 hcase1
      · exact yu_not_case2 hn2 hd hr2 hrn hδ_ge hvr_pos hvr_le hdT2 hcase2
      · exact yu_not_case3 hn2 hd hr2 hrn hδ_ge hcvol_pos hcovol_pos hvr_le hr' hdT hcase3
      · exact yu_not_case4 hn2 hd hr2 hrn hδ_ge hcvol_pos hcovol_pos hvr_le hr' hdT hcase4
  · exact yu_trivial_bound_le hn hd hf hp hB3 hH_prod_ge hlt

end Assembly

end NumberField.YuPadic
