/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HerzSpace.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential

import PaperLib.Analysis.HerzSpace.Maximal
import Mathlib.Analysis.PSeries

/-!
# Power-Law Sharpness of Riesz Potentials on Herz Spaces

This module proves the power-law and logarithmic sharpness of Riesz potential boundedness on Herz
spaces under standard Lean axioms (complementing `PaperLib.Analysis.HerzSpace.RieszPotential`),
constructing explicit nonnegative radial and dyadic-shell witnesses on any nontrivial
finite-dimensional real normed space `E` with additive Haar measure `μ` that refute boundedness of
`TauCeti.rieszPotential` outside the open Li–Yang weight window
$\lambda - n / p < \alpha < n - n / p$:

1. **Strict lower region** ($\alpha < \lambda - n / p$): a power-law outer tail in
   $\dot{K}_p^{\alpha, q_0} \cap K_p^{\alpha, q_0}$ with $\mathcal{I}_\lambda f \equiv \infty$
   on `E`.
2. **Critical lower endpoint, $1 < q_0$** ($\alpha = \lambda - n / p$): a logarithmic outer tail in
   $\dot{K}_p^{\lambda - n / p, q_0} \cap K_p^{\lambda - n / p, q_0}$ with
   $\mathcal{I}_\lambda f \equiv \infty$ on `E`.
3. **Critical lower endpoint, $q_0 = 1$, $0 < q_1 < \infty$** ($\alpha = \lambda - n / p$): the
   shell indicator $\mathbf{1}_{R_1} \in \dot{K}_p^{\lambda - n / p, 1}$ has non-$\ell^{q_1}$ inner
   shell norms as $k \to -\infty$.
4. **Upper region** ($\alpha \ge n - n / p$): the ball indicator
   $\mathbf{1}_{B_0} \in \dot{K}_p^{\alpha, q_0} \cap K_p^{\alpha, q_0}$ has diverging outer shell
   norms in both $\dot{K}_{p^*}^{\alpha, q_1}$ and $K_{p^*}^{\alpha, q_1}$ for $0 < q_1 < \infty$
   (and also for $q_1 = \infty$ when $\alpha > n - n / p$).
5. **Critical upper endpoint, $1 < q_0$** ($\alpha = n - n / p$): a logarithmic origin singularity
   in $\dot{K}_p^{n - n / p, q_0}$ forces $\mathcal{I}_\lambda f \equiv \infty$ on $R_1$, excluding
   even $q_1 = \infty$ in the homogeneous Herz space.

## Main results

* `PaperLib.MeasureTheory.exists_memHerz_rieszPotential_eq_top_of_weight_lt`: strict lower weight
  sharpness ($\alpha < \lambda - n / p$).
* `PaperLib.MeasureTheory.exists_memHerz_rieszPotential_eq_top_of_weight_eq_lower`: critical lower
  endpoint sharpness ($\alpha = \lambda - n / p$, $1 < q_0$).
* `PaperLib.MeasureTheory.exists_memHomHerz_not_memHomHerz_rieszPotential_of_weight_eq_lower`:
  critical lower endpoint sharpness ($\alpha = \lambda - n / p$, $q_0 = 1$, $0 < q_1 < \infty$).
* `PaperLib.MeasureTheory.exists_memHerz_not_memHerz_rieszPotential_of_weight_ge_upper`: upper
  weight sharpness ($n - n / p \le \alpha$).
* `PaperLib.MeasureTheory.exists_memHomHerz_rieszPotential_eq_top_on_shell_of_weight_eq_upper`:
  critical upper endpoint sharpness ($\alpha = n - n / p$, $1 < q_0$).

## References

* S. Lu, D. Yang, and G. Hu, *Herz Type Spaces and Their Applications*, Science Press, Beijing,
  2008.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters 3
  and 8, ISBN 0-07-100276-6.
* [J. Heinonen, *Lectures on Analysis on Metric Spaces*][heinonen2001] (2001), Springer-Verlag, New
  York, Chapters 1 and 10, doi:10.1007/978-1-4613-0131-8, ISBN 0-387-95104-0, MR1800917.
* [V. I. Bogachev, *Measure Theory, Vol. I*][bogachev2007] (2007), Springer-Verlag, Berlin, Chapters
  2--3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

Herz space, Riesz potential, Hardy-Littlewood-Sobolev, sharpness, counterexample
-/

public section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Elementary and Sequence-Norm Helpers -/

section ElementaryHelpers

private lemma ofReal_rpow_le_enorm_sub_rpow {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} {r s : ℝ} (hpos : 0 < ‖x - y‖) (hub : ‖x - y‖ ≤ r) (hs : s ≤ 0) :
    ENNReal.ofReal (r ^ s) ≤ ‖x - y‖ₑ ^ s := by
  have h1 : ‖x - y‖ₑ = ENNReal.ofReal ‖x - y‖ := by
    rw [← eNorm_norm, Real.eNorm_of_nonneg hpos.le]
  rw [h1, ENNReal.ofReal_rpow_of_pos hpos]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hub hs)

private lemma eFamLpNorm_inv_nat_lt_top {q : ℝ≥0∞} (hq1 : 1 < q) :
    eFamLpNorm q (fun m : ℕ ↦ ENNReal.ofReal (((m + 2 : ℕ) : ℝ)⁻¹)) < ∞ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eFamLpNorm_exponent_top]
    refine (iSup_le fun m ↦ ?_).trans_lt ENNReal.one_lt_top
    refine ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ ?_)
    exact_mod_cast (by omega : 1 ≤ m + 2)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
    have hqr : 1 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
    rw [eFamLpNorm_eq_tsum hq0 hq_top]
    have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) ^ q.toReal)⁻¹) := by
      simpa only [one_div] using Real.summable_nat_rpow_inv.mpr hqr
    have hshift : Summable (fun m : ℕ ↦ (((m + 2 : ℕ) : ℝ) ^ q.toReal)⁻¹) :=
      hsum.comp_injective (fun _ _ h ↦ by omega)
    have hterm_eq (m : ℕ) :
        ENNReal.ofReal (((m + 2 : ℕ) : ℝ)⁻¹) ^ q.toReal =
          ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ q.toReal)⁻¹) := by
      have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hm_pos), Real.inv_rpow hm_pos.le]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hshift]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

private lemma tsum_inv_nat_ennreal_eq_top (N : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal (((m + N + 2 : ℕ) : ℝ)⁻¹)) = ∞ := by
  by_contra hlt
  have hfin : ∑' m : ℕ, ENNReal.ofReal (((m + N + 2 : ℕ) : ℝ)⁻¹) < ∞ := lt_top_iff_ne_top.mpr hlt
  have hsum_real : Summable (fun m : ℕ ↦ ((m + N + 2 : ℕ) : ℝ)⁻¹) := by
    refine ENNReal.summable_toReal hfin.ne |>.congr fun m ↦ ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hharm : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (summable_nat_add_iff (N + 2)).mp (hsum_real.congr fun m ↦ by push_cast; ring_nf)
  exact Real.not_summable_natCast_inv hharm

private lemma eFamLpNorm_eq_top_of_const_le {q : ℝ≥0∞} (hq0 : 0 < q) (hq_top : q ≠ ∞)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) {u : ℕ → ℝ≥0∞} (h : ∀ m : ℕ, c ≤ u m) :
    eFamLpNorm q u = ∞ := by
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_top
  have hc_rpow : c ^ q.toReal ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hc_top).ne'
  rw [← top_le_iff]
  calc ∞ = (∑' _ : ℕ, c ^ q.toReal) ^ (1 / q.toReal) := by
        rw [ENNReal.tsum_const_eq_top_of_ne_zero hc_rpow, ENNReal.top_rpow_of_pos (by positivity)]
    _ = eFamLpNorm q (fun _ : ℕ ↦ c) := (eFamLpNorm_eq_tsum hq0.ne' hq_top _).symm
    _ ≤ eFamLpNorm q u := eFamLpNorm_mono h

end ElementaryHelpers

/-! ### Dyadic-Shell Series and Haar-Measure Helpers -/

section ShellHelpers

section ShellSeries

private noncomputable def shellSeries (E : Type*) [PseudoMetricSpace E] [Zero E]
    (idx : ℕ → ℤ) (coeff : ℕ → ℝ) (x : E) : ℝ :=
  ∑' m : ℕ, (herzShell E (idx m)).indicator (fun _ ↦ coeff m) x

section BasicShellSeries

variable {E : Type*} [PseudoMetricSpace E] [Zero E]

private lemma shellSeries_eq_zero_of_notMem {idx : ℕ → ℤ} {coeff : ℕ → ℝ} {x : E}
    (hx : x ∉ ⋃ m : ℕ, herzShell E (idx m)) : shellSeries E idx coeff x = 0 := by
  dsimp only [shellSeries]
  have h0 (m : ℕ) : (herzShell E (idx m)).indicator (fun _ ↦ coeff m) x = 0 :=
    Set.indicator_of_notMem (fun hm ↦ hx (mem_iUnion.mpr ⟨m, hm⟩)) _
  simp_rw [h0, tsum_zero]

private lemma shellSeries_eq_of_mem {idx : ℕ → ℤ} (hidx : Injective idx) {coeff : ℕ → ℝ}
    {m : ℕ} {x : E} (hx : x ∈ herzShell E (idx m)) : shellSeries E idx coeff x = coeff m := by
  dsimp only [shellSeries]
  rw [tsum_eq_single m fun m' hm' ↦ by
    have hdisj := pairwiseDisjoint_herzShell (E := E) trivial trivial (hidx.ne hm')
    exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hx) _]
  exact Set.indicator_of_mem hx _

private lemma shellSeries_nonneg {idx : ℕ → ℤ} (hidx : Injective idx) {coeff : ℕ → ℝ}
    (hcoeff : ∀ m, 0 ≤ coeff m) (x : E) : 0 ≤ shellSeries E idx coeff x := by
  by_cases hx : x ∈ ⋃ m : ℕ, herzShell E (idx m)
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    rw [shellSeries_eq_of_mem hidx hm]
    exact hcoeff m
  · rw [shellSeries_eq_zero_of_notMem hx]

private lemma shellSeries_eq_zero_on_herzShell_of_notMem_range {idx : ℕ → ℤ}
    (coeff : ℕ → ℝ) {k : ℤ} (hk : k ∉ Set.range idx) {x : E} (hx : x ∈ herzShell E k) :
    shellSeries E idx coeff x = 0 := by
  refine shellSeries_eq_zero_of_notMem fun hU ↦ ?_
  obtain ⟨m, hm⟩ := mem_iUnion.mp hU
  have hne : k ≠ idx m := fun h ↦ hk ⟨m, h.symm⟩
  exact Set.disjoint_left.mp (pairwiseDisjoint_herzShell (E := E) trivial trivial hne) hx hm

end BasicShellSeries

private lemma measurable_shellSeries {E : Type*} [PseudoMetricSpace E] [Zero E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {idx : ℕ → ℤ} (hidx : Injective idx)
    {coeff : ℕ → ℝ} (hcoeff : ∀ m, 0 ≤ coeff m) : Measurable (shellSeries E idx coeff) := by
  let F_enn : E → ℝ≥0∞ := fun x ↦
    ∑' m : ℕ, (herzShell E (idx m)).indicator (fun _ ↦ ENNReal.ofReal (coeff m)) x
  have hF_meas : Measurable F_enn :=
    Measurable.tsum fun m ↦ measurable_const.indicator (measurableSet_herzShell _)
  have hfeq : shellSeries E idx coeff = fun x ↦ (F_enn x).toReal := by
    ext x
    by_cases hx : x ∈ ⋃ m : ℕ, herzShell E (idx m)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      dsimp only [F_enn]
      rw [tsum_eq_single m fun m' hm' ↦ by
        have hdisj := pairwiseDisjoint_herzShell (E := E) trivial trivial (hidx.ne hm')
        exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hm) _]
      rw [shellSeries_eq_of_mem hidx hm, Set.indicator_of_mem hm,
        ENNReal.toReal_ofReal (hcoeff m)]
    · have h0 (m : ℕ) : x ∉ herzShell E (idx m) := fun hm ↦ hx (mem_iUnion.mpr ⟨m, hm⟩)
      have hF0 : F_enn x = 0 := by
        dsimp only [F_enn]
        simp_rw [Set.indicator_of_notMem (h0 _), tsum_zero]
      rw [shellSeries_eq_zero_of_notMem hx, hF0, ENNReal.toReal_zero]
  rw [hfeq]
  exact hF_meas.ennreal_toReal

end ShellSeries

section HaarShells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measure_herzShell_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (k : ℤ) :
    μ (herzShell E k) ^ (1 / p.toReal) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((finrank ℝ E : ℝ) / p.toReal))) *
        μ (Metric.ball (0 : E) 1) ^ (1 / p.toReal) := by
  have h1 : μ (herzShell E k) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * finrank ℝ E)) * μ (Metric.ball (0 : E) 1) := by
    simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
      measure_herzShell_le μ k
  have hpr : 0 ≤ 1 / p.toReal := by have := ENNReal.toReal_pos hp0 hp_top; positivity
  refine (ENNReal.rpow_le_rpow h1 hpr).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpr,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
    ← Real.rpow_mul two_pos.le]
  congr 3; ring

private lemma eLpNorm_ennreal_const_herzShell_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (k : ℤ) (c : ℝ≥0∞) :
    eLpNorm (fun _ : E ↦ c) p (μ.restrict (herzShell E k)) =
      c * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((finrank ℝ E : ℝ) / p.toReal))) *
        (ENNReal.ofReal (1 - (2 : ℝ) ^ (-(finrank ℝ E : ℝ))) *
          μ (Metric.ball (0 : E) 1)) ^ (1 / p.toReal)) := by
  have hn_nonneg : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  rw [eLpNorm_const' c hp0 hp_top, eNorm_eq_self, Measure.restrict_apply_univ,
    measure_herzShell_eq μ k]
  congr 1
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hn_nonneg))),
    mul_right_comm _ _ (μ _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
    ← Real.rpow_mul two_pos.le]
  have hexp :
      (k : ℝ) * (finrank ℝ E : ℝ) * (1 / p.toReal) =
        (k : ℝ) * ((finrank ℝ E : ℝ) / p.toReal) := by ring
  rw [hexp, mul_comm]

private lemma eHomHerzNorm_shellSeries_lt_top_of_inv_nat (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q₀ : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hq₀1 : 1 < q₀)
    {idx : ℕ → ℤ} (hidx : Injective idx) {coeff : ℕ → ℝ} (hcoeff : ∀ m, 0 ≤ coeff m)
    (hpow : ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((idx m : ℝ) * α)) * ENNReal.ofReal (coeff m) *
      ENNReal.ofReal ((2 : ℝ) ^ ((idx m : ℝ) * ((finrank ℝ E : ℝ) / p.toReal))) =
      ENNReal.ofReal (((m + 2 : ℕ) : ℝ)⁻¹)) :
    eHomHerzNorm μ α p q₀ (shellSeries E idx coeff) < ∞ := by
  have hq₀ : 0 < q₀ := zero_lt_one.trans hq₀1
  let n : ℝ := (finrank ℝ E : ℝ)
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  rw [eHomHerzNorm_eq_eFamLpNorm]
  have hsupp_le : eFamLpNorm q₀ (fun k : ℤ ↦
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm (shellSeries E idx coeff) p (μ.restrict (herzShell E k))) ≤
      eFamLpNorm q₀ (fun m : ℕ ↦ ω ^ (1 / p.toReal) * ENNReal.ofReal (((m + 2 : ℕ) : ℝ)⁻¹)) := by
    refine eFamLpNorm_support_subset_le hidx (fun k hk ↦ ?_) (fun m ↦ ?_)
    · have hae : shellSeries E idx coeff =ᵐ[μ.restrict (herzShell E k)] 0 := by
        filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
        exact shellSeries_eq_zero_on_herzShell_of_notMem_range coeff hk hx
      simp [eLpNorm_congr_ae hae]
    · have hae : shellSeries E idx coeff =ᵐ[μ.restrict (herzShell E (idx m))]
          fun _ ↦ coeff m := by
        filter_upwards [ae_restrict_mem (measurableSet_herzShell _)] with x hx
        exact shellSeries_eq_of_mem hidx hx
      rw [eLpNorm_congr_ae hae, eLpNorm_const' _ hp0 hp_top,
        Real.eNorm_of_nonneg (hcoeff m), Measure.restrict_apply_univ]
      have hμ_le : μ (herzShell E (idx m)) ^ (1 / p.toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((idx m : ℝ) * (n / p.toReal))) * ω ^ (1 / p.toReal) :=
        measure_herzShell_rpow_le μ hp0 hp_top (idx m)
      calc ENNReal.ofReal ((2 : ℝ) ^ ((idx m : ℝ) * α)) *
            (ENNReal.ofReal (coeff m) * μ (herzShell E (idx m)) ^ (1 / p.toReal))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((idx m : ℝ) * α)) *
              (ENNReal.ofReal (coeff m) *
                (ENNReal.ofReal ((2 : ℝ) ^ ((idx m : ℝ) * (n / p.toReal))) *
                  ω ^ (1 / p.toReal))) :=
            mul_le_mul_right (mul_le_mul_right hμ_le _) _
        _ = (ENNReal.ofReal ((2 : ℝ) ^ ((idx m : ℝ) * α)) *
              ENNReal.ofReal (coeff m) *
              ENNReal.ofReal ((2 : ℝ) ^ ((idx m : ℝ) * (n / p.toReal)))) *
              ω ^ (1 / p.toReal) := by ring
        _ = ω ^ (1 / p.toReal) * ENNReal.ofReal (((m + 2 : ℕ) : ℝ)⁻¹) := by
            rw [hpow m, mul_comm]
  have hcm := eFamLpNorm_const_mul q₀ (ω ^ (1 / p.toReal))
    (fun m : ℕ ↦ ENNReal.ofReal (((m + 2 : ℕ) : ℝ)⁻¹))
  rw [ite_eq_right hq₀.ne'] at hcm
  refine hsupp_le.trans_lt (hcm.trans_lt ?_)
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by have := ENNReal.toReal_pos hp0 hp_top; positivity)
      measure_ball_lt_top.ne)
    (eFamLpNorm_inv_nat_lt_top hq₀1)

private lemma shell_riesz_lintegral_lb (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam : ℝ} {f : E → ℝ} {x : E} {k : ℤ} {A w : ℝ} (hA : 0 ≤ A) (hw : 0 ≤ w)
    (hpt : ∀ y ∈ herzShell E k,
      ENNReal.ofReal (A * w * (2 : ℝ) ^ (-((k : ℝ) * finrank ℝ E))) ≤
        ‖x - y‖ₑ ^ (lam - finrank ℝ E) * ‖f y‖ₑ) :
    (ENNReal.ofReal (A * (1 - (2 : ℝ) ^ (-(finrank ℝ E : ℝ)))) * μ (Metric.ball (0 : E) 1)) *
        ENNReal.ofReal w ≤
      ∫⁻ y in herzShell E k, ‖x - y‖ₑ ^ (lam - finrank ℝ E) * ‖f y‖ₑ ∂μ := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hnonneg_1 : 0 ≤ 1 - (2 : ℝ) ^ (-n) := sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _)))
  calc (ENNReal.ofReal (A * (1 - (2 : ℝ) ^ (-n))) * μ (Metric.ball (0 : E) 1)) *
        ENNReal.ofReal w
    _ = ENNReal.ofReal (A * w * (2 : ℝ) ^ (-((k : ℝ) * n))) * μ (herzShell E k) := by
        rw [measure_herzShell_eq μ k, mul_right_comm _ (μ _),
          ← ENNReal.ofReal_mul (mul_nonneg hA hnonneg_1), ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA hw) (by positivity))]
        congr 2
        rw [show A * w * (2 : ℝ) ^ (-((k : ℝ) * n)) *
            ((1 - (2 : ℝ) ^ (-n)) * (2 : ℝ) ^ ((k : ℝ) * n)) =
            A * (1 - (2 : ℝ) ^ (-n)) * w *
              ((2 : ℝ) ^ (-((k : ℝ) * n)) * (2 : ℝ) ^ ((k : ℝ) * n)) by ring,
          ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ = ∫⁻ _ in herzShell E k, ENNReal.ofReal (A * w * (2 : ℝ) ^ (-((k : ℝ) * n))) ∂μ := by
        simp
    _ ≤ ∫⁻ y in herzShell E k, ‖x - y‖ₑ ^ (lam - n) * ‖f y‖ₑ ∂μ :=
        setLIntegral_mono' (measurableSet_herzShell k) hpt

end HaarShells

private lemma rieszPotential_eq_top_of_disjoint_shells {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    {lam : ℝ} {f : E → ℝ} {x : E} {idx : ℕ → ℤ} (hidx : Injective idx)
    {c_sh : ℝ≥0∞} (hc_pos : c_sh ≠ 0) {w : ℕ → ℝ≥0∞} (hw_top : ∑' j : ℕ, w j = ∞)
    (hlb : ∀ j : ℕ, c_sh * w j ≤
      ∫⁻ y in herzShell E (idx j), ‖x - y‖ₑ ^ (lam - finrank ℝ E) * ‖f y‖ₑ ∂μ) :
    TauCeti.rieszPotential μ lam f x = ∞ := by
  have hdisj : Pairwise (Disjoint on fun j : ℕ ↦ herzShell E (idx j)) :=
    fun _ _ hij ↦ pairwiseDisjoint_herzShell trivial trivial (hidx.ne hij)
  rw [← top_le_iff]
  calc ∞ = c_sh * ∞ := (ENNReal.mul_top hc_pos).symm
    _ = c_sh * ∑' j : ℕ, w j := by rw [hw_top]
    _ = ∑' j : ℕ, c_sh * w j := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' j : ℕ, ∫⁻ y in herzShell E (idx j),
          ‖x - y‖ₑ ^ (lam - finrank ℝ E) * ‖f y‖ₑ ∂μ := tsum_le_tsum hlb
    _ = ∫⁻ y in ⋃ j : ℕ, herzShell E (idx j),
          ‖x - y‖ₑ ^ (lam - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
        (lintegral_iUnion (fun _ ↦ measurableSet_herzShell _) hdisj _).symm
    _ ≤ TauCeti.rieszPotential μ lam f x := by
        rw [TauCeti.rieszPotential_def]; exact setLIntegral_le_lintegral _ _

end ShellHelpers

/-! ### Power-Law Sharpness Counterexamples -/

section Sharpness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **Strict lower weight sharpness (`α < lam - n / p`)**:
there exists a nonnegative function `f : E → ℝ` belonging to both `MemHomHerz μ α p q₀` and
`MemInhomHerz μ α p q₀` whose Riesz potential `TauCeti.rieszPotential μ lam f x` equals `∞` at
every point `x : E`. -/
theorem exists_memHerz_rieszPotential_eq_top_of_weight_lt (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p q₀ : ℝ≥0∞} (hlam_n : lam < finrank ℝ E)
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hq₀ : 0 < q₀)
    (hα : α < lam - (finrank ℝ E : ℝ) / p.toReal) :
    ∃ f : E → ℝ, (∀ x, 0 ≤ f x) ∧ MemHomHerz μ α p q₀ f ∧ MemInhomHerz μ α p q₀ f ∧
      ∀ x : E, TauCeti.rieszPotential μ lam f x = ∞ := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  let idx : ℕ → ℤ := fun m ↦ (m : ℤ) + 1
  have hidx : Injective idx := fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)
  let coeff : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * lam)
  let f : E → ℝ := shellSeries E idx coeff
  have hf_out {x : E} (hx : x ∉ (herzBall E 0)ᶜ) : f x = 0 :=
    shellSeries_eq_zero_of_notMem fun hU ↦
      hx ((iUnion_herzShell_succ_eq_compl_herzBall_zero (E := E)) ▸ hU)
  have hf_shell {m : ℕ} {x : E} (hx : x ∈ herzShell E ((m : ℤ) + 1)) : f x = coeff m :=
    shellSeries_eq_of_mem hidx hx
  have hf_meas : Measurable f := measurable_shellSeries hidx (fun _ ↦ by positivity)
  -- Step 1: Membership in both inhomogeneous and homogeneous Herz spaces.
  have hf_B0 : eLpNorm f p (μ.restrict (herzBall E 0)) = 0 := by
    have hae : f =ᵐ[μ.restrict (herzBall E 0)] 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_herzBall 0)] with x hx
      exact hf_out (not_not.mpr hx)
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  let δ : ℝ := (lam - n / p.toReal) - α
  have hδ : 0 < δ := sub_pos.mpr hα
  let r : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-δ))
  have hr_lt : r < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ))
  have htail_lt : eFamLpNorm q₀ (fun m : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) < ∞ := by
    let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
    have hterm (m : ℕ) :
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1))) ≤
          ω ^ (1 / p.toReal) * r ^ (m + 1) := by
      have hae : f =ᵐ[μ.restrict (herzShell E ((m : ℤ) + 1))] fun _ ↦ coeff m := by
        filter_upwards [ae_restrict_mem (measurableSet_herzShell _)] with x hx
        exact hf_shell hx
      rw [eLpNorm_congr_ae hae, eLpNorm_const' _ hp0 hp_top,
        Real.eNorm_of_nonneg (by positivity), Measure.restrict_apply_univ]
      have hμ_le : μ (herzShell E ((m : ℤ) + 1)) ^ (1 / p.toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (n / p.toReal))) * ω ^ (1 / p.toReal) := by
        simpa [n] using measure_herzShell_rpow_le μ hp0 hp_top ((m : ℤ) + 1)
      have hpow : ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          ENNReal.ofReal (coeff m) *
          ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (n / p.toReal))) = r ^ (m + 1) := by
        dsimp [r, coeff]
        rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul two_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 2; dsimp [δ]; ring
      calc ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            (ENNReal.ofReal (coeff m) * μ (herzShell E ((m : ℤ) + 1)) ^ (1 / p.toReal))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
              (ENNReal.ofReal (coeff m) *
                (ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (n / p.toReal))) *
                  ω ^ (1 / p.toReal))) :=
            mul_le_mul_right (mul_le_mul_right hμ_le _) _
        _ = (ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
              ENNReal.ofReal (coeff m) *
              ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (n / p.toReal)))) *
              ω ^ (1 / p.toReal) := by ring
        _ = ω ^ (1 / p.toReal) * r ^ (m + 1) := by rw [hpow, mul_comm]
    have hcm := eFamLpNorm_const_mul q₀ (ω ^ (1 / p.toReal)) (fun m : ℕ ↦ r ^ (m + 1))
    rw [ite_eq_right hq₀.ne'] at hcm
    refine (eFamLpNorm_mono hterm).trans_lt (hcm.trans_lt ?_)
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by have := ENNReal.toReal_pos hp0 hp_top; positivity)
        measure_ball_lt_top.ne)
      (eFamLpNorm_geom_succ_lt_top hr_lt hq₀)
  have hf_inhom : MemInhomHerz μ α p q₀ f := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [eInhomHerzNorm_eq_add_eFamLpNorm, hf_B0, zero_add]
    exact htail_lt
  have hf_hom : MemHomHerz μ α p q₀ f := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have h1 := eHomHerzNorm_compl_ball_zero_le μ α p q₀ hf_meas.aestronglyMeasurable
    have h2 : eHomHerzNorm μ α p q₀ f =
        eHomHerzNorm μ α p q₀ ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) := by
      rw [eHomHerzNorm_eq_eFamLpNorm, eHomHerzNorm_eq_eFamLpNorm]
      congr 1; ext k; congr 1
      rw [← eLpNorm_eNorm f hf_meas.aestronglyMeasurable.restrict]
      refine eLpNorm_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (herzBall E 0)ᶜ
      · simp [hx]
      · simp [hx, hf_out hx]
    exact (h2.trans_le h1).trans_lt htail_lt
  refine ⟨f, shellSeries_nonneg hidx (fun _ ↦ by positivity), hf_hom, hf_inhom, fun x ↦ ?_⟩
  -- Step 2: Uniform positive shell lower bounds force divergence everywhere.
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hpow_N : ‖x‖ < (2 : ℝ) ^ N := hN.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)
  let c_sh : ℝ≥0∞ :=
    ENNReal.ofReal ((3 : ℝ) ^ (lam - n) * (1 - (2 : ℝ) ^ (-n))) * μ (Metric.ball (0 : E) 1)
  have hc_pos : c_sh ≠ 0 := by
    refine mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) ?_)).ne'
      (Metric.measure_ball_pos μ 0 one_pos).ne'
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hn_pos))
  let idx_x : ℕ → ℤ := fun j ↦ ((j + N + 1 : ℕ) : ℤ)
  have hidx_x : Injective idx_x := fun _ _ h ↦ by dsimp [idx_x] at h; omega
  have hshell_lb (j : ℕ) :
      c_sh * (1 : ℝ≥0∞) ≤
        ∫⁻ y in herzShell E (idx_x j), ‖x - y‖ₑ ^ (lam - n) * ‖f y‖ₑ ∂μ := by
    rw [← ENNReal.ofReal_one]
    refine shell_riesz_lintegral_lb μ (by positivity) zero_le_one fun y hy ↦ ?_
    let k : ℤ := idx_x j
    have hy_sh : y ∈ herzShell E (((j + N : ℕ) : ℤ) + 1) := hy
    have hfy : ‖f y‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * lam))) := by
      rw [hf_shell hy_sh, Real.eNorm_of_nonneg (by positivity)]
      congr 2; dsimp [coeff, k, idx_x]; push_cast; ring_nf
    rw [mem_herzShell_iff, dist_zero_right] at hy
    have hxy_pos : 0 < ‖x - y‖ := by
      have h2N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (k - 1) := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by dsimp [k, idx_x]; omega)
      have hsub : 0 < ‖y‖ - ‖x‖ := sub_pos.mpr ((hpow_N.trans_le h2N).trans_le hy.1)
      exact hsub.trans_le (by simpa only [norm_sub_rev] using norm_sub_norm_le y x)
    have hxy_ub : ‖x - y‖ ≤ 3 * (2 : ℝ) ^ k := by
      have h2N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by dsimp [k, idx_x]; omega)
      linarith [norm_sub_le x y, hpow_N, h2N, hy.2, zpow_pos (two_pos : (0 : ℝ) < 2) k]
    have hker : ENNReal.ofReal ((3 * (2 : ℝ) ^ k) ^ (lam - n)) ≤ ‖x - y‖ₑ ^ (lam - n) :=
      ofReal_rpow_le_enorm_sub_rpow hxy_pos hxy_ub (sub_nonpos.mpr hlam_n.le)
    refine (le_of_eq ?_).trans (mul_le_mul_left hker _)
    rw [hfy, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_one, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_intCast,
      ← Real.rpow_mul two_pos.le, mul_assoc, ← Real.rpow_add two_pos]
    congr 2; ring
  exact rieszPotential_eq_top_of_disjoint_shells μ hidx_x hc_pos
    (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero) hshell_lb

/-- **Critical lower endpoint (`α = lam - n / p`, `1 < q₀`)**:
there exists a nonnegative function `f : E → ℝ` in both `MemHomHerz μ (lam - n / p) p q₀` and
`MemInhomHerz μ (lam - n / p) p q₀` whose Riesz potential equals `∞` everywhere on `E`. -/
theorem exists_memHerz_rieszPotential_eq_top_of_weight_eq_lower (μ : Measure E)
    [μ.IsAddHaarMeasure] {lam : ℝ} {p q₀ : ℝ≥0∞} (hlam_n : lam < finrank ℝ E)
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hq₀1 : 1 < q₀) :
    ∃ f : E → ℝ, (∀ x, 0 ≤ f x) ∧
      MemHomHerz μ (lam - (finrank ℝ E : ℝ) / p.toReal) p q₀ f ∧
      MemInhomHerz μ (lam - (finrank ℝ E : ℝ) / p.toReal) p q₀ f ∧
      ∀ x : E, TauCeti.rieszPotential μ lam f x = ∞ := by
  let n : ℝ := (finrank ℝ E : ℝ)
  let α : ℝ := lam - n / p.toReal
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  have hq₀ : 0 < q₀ := zero_lt_one.trans hq₀1
  let idx : ℕ → ℤ := fun m ↦ (m : ℤ) + 2
  have hidx : Injective idx := fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)
  let coeff : ℕ → ℝ := fun m ↦ (((m + 2 : ℕ) : ℝ)⁻¹) * (2 : ℝ) ^ (-((m + 2 : ℕ) : ℝ) * lam)
  let f : E → ℝ := shellSeries E idx coeff
  have hf_shell {m : ℕ} {x : E} (hx : x ∈ herzShell E ((m : ℤ) + 2)) : f x = coeff m :=
    shellSeries_eq_of_mem hidx hx
  have hf_meas : Measurable f := measurable_shellSeries hidx (fun _ ↦ by positivity)
  -- Step 1: Membership in `MemHomHerz` and `MemInhomHerz` via `p`-series summability (`q₀ > 1`).
  have hf_B0 : eLpNorm f p (μ.restrict (herzBall E 0)) = 0 := by
    have hae : f =ᵐ[μ.restrict (herzBall E 0)] 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_herzBall 0)] with x hx
      refine shellSeries_eq_zero_of_notMem fun hU ↦ ?_
      obtain ⟨m, hm⟩ := mem_iUnion.mp hU
      rw [mem_herzBall_iff, dist_zero_right, zpow_zero] at hx
      rw [mem_herzShell_iff, dist_zero_right] at hm
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℤ) + 2 - 1) := one_le_zpow₀ one_le_two (by omega)
      linarith
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  have hhom_lt : eHomHerzNorm μ α p q₀ f < ∞ := by
    refine eHomHerzNorm_shellSeries_lt_top_of_inv_nat μ hp0 hp_top hq₀1 hidx
      (fun _ ↦ by positivity) fun m ↦ ?_
    dsimp [coeff, idx]
    rw [ENNReal.ofReal_mul (by positivity), mul_left_comm _ (ENNReal.ofReal _⁻¹),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
      mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    have hexp : (((m : ℤ) + 2 : ℤ) : ℝ) * α + -((m + 2 : ℕ) : ℝ) * lam +
        (((m : ℤ) + 2 : ℤ) : ℝ) * (n / p.toReal) = 0 := by
      dsimp [α]; push_cast; ring
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  have hf_hom : MemHomHerz μ α p q₀ f := ⟨hf_meas.aestronglyMeasurable, hhom_lt⟩
  have hf_inhom : MemInhomHerz μ α p q₀ f := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [eInhomHerzNorm_eq_add_eFamLpNorm, hf_B0, zero_add]
    have heq_f : eFamLpNorm q₀ (fun m : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) =
        eFamLpNorm q₀ (fun m : ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (fun x ↦ ‖f x‖ₑ) p (μ.restrict (herzShell E ((m : ℤ) + 1)))) := by
      congr 1; ext m; rw [eLpNorm_eNorm _ hf_meas.aestronglyMeasurable.restrict]
    rw [heq_f]
    refine (eFamLpNorm_tail_le_eHomHerzNorm μ α p q₀ (fun x ↦ ‖f x‖ₑ)).trans_lt ?_
    have heq2 : eHomHerzNorm μ α p q₀ (fun x ↦ ‖f x‖ₑ) = eHomHerzNorm μ α p q₀ f := by
      rw [eHomHerzNorm_eq_eFamLpNorm, eHomHerzNorm_eq_eFamLpNorm]
      congr 1; ext k; rw [eLpNorm_eNorm _ hf_meas.aestronglyMeasurable.restrict]
    rwa [heq2]
  refine ⟨f, shellSeries_nonneg hidx (fun _ ↦ by positivity), hf_hom, hf_inhom, fun x ↦ ?_⟩
  -- Step 2: Shifted harmonic shell lower bounds force divergence everywhere.
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hpow_N : ‖x‖ < (2 : ℝ) ^ N := hN.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)
  let c_sh : ℝ≥0∞ :=
    ENNReal.ofReal ((3 : ℝ) ^ (lam - n) * (1 - (2 : ℝ) ^ (-n))) * μ (Metric.ball (0 : E) 1)
  have hc_pos : c_sh ≠ 0 := by
    refine mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) ?_)).ne'
      (Metric.measure_ball_pos μ 0 one_pos).ne'
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hn_pos))
  let idx_x : ℕ → ℤ := fun j ↦ ((j + N + 2 : ℕ) : ℤ)
  have hidx_x : Injective idx_x := fun _ _ h ↦ by dsimp [idx_x] at h; omega
  have hshell_lb (j : ℕ) :
      c_sh * ENNReal.ofReal (((j + N + 2 : ℕ) : ℝ)⁻¹) ≤
        ∫⁻ y in herzShell E (idx_x j), ‖x - y‖ₑ ^ (lam - n) * ‖f y‖ₑ ∂μ := by
    refine shell_riesz_lintegral_lb μ (by positivity) (by positivity) fun y hy ↦ ?_
    let k : ℤ := idx_x j
    have hy_sh : y ∈ herzShell E (((j + N : ℕ) : ℤ) + 2) := hy
    have hfy : ‖f y‖ₑ =
        ENNReal.ofReal ((((j + N + 2 : ℕ) : ℝ)⁻¹) * (2 : ℝ) ^ (-((k : ℝ) * lam))) := by
      rw [hf_shell hy_sh, Real.eNorm_of_nonneg (by positivity)]
      congr 2; dsimp [coeff, k, idx_x]; push_cast; ring_nf
    rw [mem_herzShell_iff, dist_zero_right] at hy
    have hxy_pos : 0 < ‖x - y‖ := by
      have h2N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (k - 1) := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by dsimp [k, idx_x]; omega)
      have hsub : 0 < ‖y‖ - ‖x‖ := sub_pos.mpr ((hpow_N.trans_le h2N).trans_le hy.1)
      exact hsub.trans_le (by simpa only [norm_sub_rev] using norm_sub_norm_le y x)
    have hxy_ub : ‖x - y‖ ≤ 3 * (2 : ℝ) ^ k := by
      have h2N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by dsimp [k, idx_x]; omega)
      linarith [norm_sub_le x y, hpow_N, h2N, hy.2, zpow_pos (two_pos : (0 : ℝ) < 2) k]
    have hker : ENNReal.ofReal ((3 * (2 : ℝ) ^ k) ^ (lam - n)) ≤ ‖x - y‖ₑ ^ (lam - n) :=
      ofReal_rpow_le_enorm_sub_rpow hxy_pos hxy_ub (sub_nonpos.mpr hlam_n.le)
    refine (le_of_eq ?_).trans (mul_le_mul_left hker _)
    rw [hfy, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_intCast,
      ← Real.rpow_mul two_pos.le,
      show (3 : ℝ) ^ (lam - n) * (2 : ℝ) ^ ((k : ℝ) * (lam - n)) *
          ((((j + N + 2 : ℕ) : ℝ)⁻¹) * (2 : ℝ) ^ (-((k : ℝ) * lam))) =
          (3 : ℝ) ^ (lam - n) * (((j + N + 2 : ℕ) : ℝ)⁻¹) *
            ((2 : ℝ) ^ ((k : ℝ) * (lam - n)) * (2 : ℝ) ^ (-((k : ℝ) * lam))) by ring,
      ← Real.rpow_add two_pos]
    congr 2; ring
  exact rieszPotential_eq_top_of_disjoint_shells μ hidx_x hc_pos
    (tsum_inv_nat_ennreal_eq_top N) hshell_lb

/-- **Critical lower endpoint (`α = lam - n / p`, `q₀ = 1`, `0 < q₁ < ∞`)**:
taking `f = (herzShell E 1).indicator 1` gives `MemHomHerz μ (lam - n / p) p 1 f`, while
`eHomHerzNorm μ (lam - n / p) p_star q₁ (TauCeti.rieszPotential μ lam f) = ∞` for every
`0 < q₁ < ∞`. -/
theorem exists_memHomHerz_not_memHomHerz_rieszPotential_of_weight_eq_lower (μ : Measure E)
    [μ.IsAddHaarMeasure] {lam : ℝ} {p p_star q₁ : ℝ≥0∞} (hlam_n : lam < finrank ℝ E)
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₁0 : 0 < q₁) (hq₁_top : q₁ ≠ ∞) :
    ∃ f : E → ℝ, (∀ x, 0 ≤ f x) ∧
      MemHomHerz μ (lam - (finrank ℝ E : ℝ) / p.toReal) p 1 f ∧
      eHomHerzNorm μ (lam - (finrank ℝ E : ℝ) / p.toReal) p_star q₁
        (TauCeti.rieszPotential μ lam f) = ∞ := by
  let n : ℝ := (finrank ℝ E : ℝ)
  let α : ℝ := lam - n / p.toReal
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  have hps_mul : n / p_star.toReal = n / p.toReal - lam := by
    calc n / p_star.toReal = (1 / p_star.toReal) * n := (one_div_mul_eq_div _ _).symm
      _ = (1 / p.toReal - lam / n) * n := by rw [hp_star]
      _ = n / p.toReal - lam := by rw [sub_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn_pos.ne']
  -- Step 1: Shell indicator `1_{R₁}` lies in `MemHomHerz μ α p 1`.
  let f : E → ℝ := (herzShell E 1).indicator fun _ ↦ 1
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_herzShell 1)
  have hf_hom : MemHomHerz μ α p 1 f := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [eHomHerzNorm_eq_eFamLpNorm, eFamLpNorm_eq_tsum one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, one_div, inv_one, ENNReal.rpow_one]
    rw [tsum_eq_single (1 : ℤ) fun k hk ↦ by
      have hdisj := pairwiseDisjoint_herzShell (E := E) trivial trivial hk.symm
      have hae : f =ᵐ[μ.restrict (herzShell E k)] 0 := by
        filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
        exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hx) _
      simp [eLpNorm_congr_ae hae]]
    have hae1 : f =ᵐ[μ.restrict (herzShell E 1)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem (measurableSet_herzShell 1)] with x hx
      exact Set.indicator_of_mem hx _
    rw [eLpNorm_congr_ae hae1, eLpNorm_const' _ hp0 hp_top, eNorm_one,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.one_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by have := ENNReal.toReal_pos hp0 hp_top; positivity)
        ((measure_herzShell_le μ 1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          measure_ball_lt_top)).ne))
  refine ⟨f, fun x ↦ by by_cases hx : x ∈ herzShell E 1 <;> simp [f, hx], hf_hom, ?_⟩
  -- Step 2: Uniform positive lower bound on inner shells `k ≤ -1` forces `ℓ^{q₁}` divergence.
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) * μ (herzShell E 1) *
    (ENNReal.ofReal (1 - (2 : ℝ) ^ (-n)) * μ (Metric.ball (0 : E) 1)) ^ (1 / p_star.toReal)
  have hc₀_pos : c₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (measure_herzShell_pos μ 1).ne') ?_
    refine (ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ?_).ne'
      (Metric.measure_ball_pos μ 0 one_pos).ne') (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        measure_ball_lt_top.ne)).ne'
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hn_pos))
  have hc₀_top : c₀ ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_herzShell_le μ 1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        measure_ball_lt_top)).ne) ?_
    exact ENNReal.rpow_ne_top_of_nonneg (by have := ENNReal.toReal_pos hps0 hps_top; positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  let u_full : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm (TauCeti.rieszPotential μ lam f) p_star (μ.restrict (herzShell E k))
  have hk_lb (m : ℕ) : c₀ ≤ u_full (-((m + 1 : ℕ) : ℤ)) := by
    let k : ℤ := -((m + 1 : ℕ) : ℤ)
    have hpt_lb (x : E) (hx : x ∈ herzShell E k) :
        ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) * μ (herzShell E 1) ≤
          TauCeti.rieszPotential μ lam f x := by
      rw [mem_herzShell_iff, dist_zero_right] at hx
      have hx_le : ‖x‖ < 1 / 2 := hx.2.trans_le (by
        have : k ≤ -1 := by dsimp [k]; omega
        exact (zpow_le_zpow_right₀ one_le_two this).trans_eq (by norm_num))
      calc ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) * μ (herzShell E 1)
        _ = ∫⁻ _ in herzShell E 1, ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) ∂μ := by simp
        _ ≤ ∫⁻ y in herzShell E 1, ‖x - y‖ₑ ^ (lam - n) * ‖f y‖ₑ ∂μ := by
            refine setLIntegral_mono' (measurableSet_herzShell 1) fun y hy ↦ ?_
            have hfy : ‖f y‖ₑ = 1 := by simp [f, hy]
            rw [mem_herzShell_iff, dist_zero_right] at hy
            have hy_ge : 1 ≤ ‖y‖ := by simpa using hy.1
            have hlt_xy : ‖x‖ < ‖y‖ := hx_le.trans_le (by linarith)
            have hxy_pos : 0 < ‖x - y‖ :=
              (sub_pos.mpr hlt_xy).trans_le
                (by simpa only [norm_sub_rev] using norm_sub_norm_le y x)
            have hxy_ub : ‖x - y‖ ≤ 5 / 2 := by
              have hy_lt : ‖y‖ < 2 := by simpa using hy.2
              linarith [norm_sub_le x y]
            rw [hfy, mul_one]
            exact ofReal_rpow_le_enorm_sub_rpow hxy_pos hxy_ub (sub_nonpos.mpr hlam_n.le)
        _ ≤ TauCeti.rieszPotential μ lam f x := by
            rw [TauCeti.rieszPotential_def]; exact setLIntegral_le_lintegral _ _
    have hconst_le : eLpNorm (fun _ : E ↦ ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) *
          μ (herzShell E 1)) p_star (μ.restrict (herzShell E k)) ≤
        eLpNorm (TauCeti.rieszPotential μ lam f) p_star (μ.restrict (herzShell E k)) := by
      refine eLpNorm_mono_eNorm_ae aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
      simpa only [eNorm_eq_self] using hpt_lb x hx
    have hconst_eq := eLpNorm_ennreal_const_herzShell_eq μ hps0 hps_top k
      (ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) * μ (herzShell E 1))
    have hcancel : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (n / p_star.toReal))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      have hexp : (k : ℝ) * α + (k : ℝ) * (n / p_star.toReal) = 0 := by
        rw [hps_mul]; dsimp [α]; ring
      rw [hexp, Real.rpow_zero, ENNReal.ofReal_one]
    calc c₀
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            (ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) * μ (herzShell E 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (n / p_star.toReal))) *
                (ENNReal.ofReal (1 - (2 : ℝ) ^ (-n)) * μ (Metric.ball (0 : E) 1)) ^
                  (1 / p_star.toReal))) := by
          dsimp [c₀]; rw [show ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            (ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) * μ (herzShell E 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (n / p_star.toReal))) *
                (ENNReal.ofReal (1 - (2 : ℝ) ^ (-n)) * μ (Metric.ball (0 : E) 1)) ^
                  (1 / p_star.toReal))) =
            (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (n / p_star.toReal)))) *
              (ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) * μ (herzShell E 1) *
                (ENNReal.ofReal (1 - (2 : ℝ) ^ (-n)) * μ (Metric.ball (0 : E) 1)) ^
                  (1 / p_star.toReal)) by ring, hcancel, one_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm (TauCeti.rieszPotential μ lam f) p_star (μ.restrict (herzShell E k)) := by
          rw [← hconst_eq]; exact mul_le_mul_right hconst_le _
  have hinj : Function.Injective (fun m : ℕ ↦ -((m + 1 : ℕ) : ℤ)) :=
    fun _ _ h ↦ Nat.succ_injective (Nat.cast_injective (neg_injective h))
  rw [← top_le_iff, eHomHerzNorm_eq_eFamLpNorm]
  have hsub_top : eFamLpNorm q₁ (u_full ∘ fun m : ℕ ↦ -((m + 1 : ℕ) : ℤ)) = ∞ :=
    eFamLpNorm_eq_top_of_const_le hq₁0 hq₁_top hc₀_pos hc₀_top hk_lb
  exact hsub_top ▸ eFamLpNorm_comp_injective_le hinj q₁ u_full

/-- **Upper weight sharpness (`n - n / p ≤ α`)**:
taking `f = (herzBall E 0).indicator 1` gives `MemHomHerz μ α p q₀ f` and `MemInhomHerz μ α p q₀ f`
whenever `1 < p < ∞` and `n - n / p ≤ α`, while both
`eHomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) = ∞` and
`eInhomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) = ∞` for every `0 < q₁ < ∞` (and
also for `q₁ = ∞` when `n - n / p < α`). -/
theorem exists_memHerz_not_memHerz_rieszPotential_of_weight_ge_upper (μ : Measure E)
    [μ.IsAddHaarMeasure] {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞}
    (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq₁0 : 0 < q₁)
    (hα : (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal ≤ α)
    (hq₁_cond : q₁ ≠ ∞ ∨ (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal < α) :
    ∃ f : E → ℝ, (∀ x, 0 ≤ f x) ∧ MemHomHerz μ α p q₀ f ∧ MemInhomHerz μ α p q₀ f ∧
      eHomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) = ∞ ∧
      eInhomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) = ∞ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  have hps_mul : n / p_star.toReal = n / p.toReal - lam := by
    calc n / p_star.toReal = (1 / p_star.toReal) * n := (one_div_mul_eq_div _ _).symm
      _ = (1 / p.toReal - lam / n) * n := by rw [hp_star]
      _ = n / p.toReal - lam := by rw [sub_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn_pos.ne']
  -- Step 1: Ball indicator `1_{B₀}` belongs to both `K_p^{α, q₀}` and `K̇_p^{α, q₀}`.
  let f : E → ℝ := (herzBall E 0).indicator fun _ ↦ 1
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_herzBall 0)
  have hf_inhom : MemInhomHerz μ α p q₀ f := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    have htail0 : eFamLpNorm q₀ (fun m : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) = 0 := by
      have hterm0 : (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) = 0 := by
        ext m
        have hae : f =ᵐ[μ.restrict (herzShell E ((m : ℤ) + 1))] 0 := by
          filter_upwards [ae_restrict_mem (measurableSet_herzShell _)] with x hx
          rw [mem_herzShell_iff, dist_zero_right] at hx
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℤ) + 1 - 1) := one_le_zpow₀ one_le_two (by omega)
          exact Set.indicator_of_notMem (by
            rw [mem_herzBall_iff, dist_zero_right, zpow_zero]; linarith) _
        simp [eLpNorm_congr_ae hae]
      rw [hterm0, eFamLpNorm_eq_eLpNorm_count, eLpNorm_zero]
    rw [htail0, add_zero]
    have hae0 : f =ᵐ[μ.restrict (herzBall E 0)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem (measurableSet_herzBall 0)] with x hx
      exact Set.indicator_of_mem hx _
    rw [eLpNorm_congr_ae hae0, eLpNorm_const' _ hp0 hp_top, eNorm_one,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.one_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by have := ENNReal.toReal_pos hp0 hp_top; positivity)
        (by simp [herzBall_def, measure_ball_lt_top.ne]))
  have hf_hom : MemHomHerz μ α p q₀ f := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
    have hα_pos : 0 < α := by
      have hlt : n / p.toReal < n := div_lt_self hn_pos hpr
      linarith
    obtain ⟨C, _, hC⟩ := eHomHerzNorm_le_mul_eInhomHerzNorm (E := E) (F := ℝ) hα_pos p hq₀
    exact (hC μ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf_inhom.eInhomHerzNorm_lt_top)
  refine ⟨f, fun x ↦ by by_cases hx : x ∈ herzBall E 0 <;> simp [f, hx], hf_hom, hf_inhom, ?_⟩
  -- Step 2: Outer shell lower bounds force divergence of both Herz norms.
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (lam - n)) * ω *
    (ENNReal.ofReal (1 - (2 : ℝ) ^ (-n)) * ω) ^ (1 / p_star.toReal)
  have hc₀_pos : c₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (Metric.measure_ball_pos μ 0 one_pos).ne') ?_
    refine (ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ?_).ne'
      (Metric.measure_ball_pos μ 0 one_pos).ne')
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)).ne'
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hn_pos))
  have hc₀_top : c₀ ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) ?_
    exact ENNReal.rpow_ne_top_of_nonneg (by have := ENNReal.toReal_pos hps0 hps_top; positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  let β : ℝ := α - (n - n / p.toReal)
  have hβ_nonneg : 0 ≤ β := sub_nonneg.mpr hα
  have hk_lb (m : ℕ) :
      c₀ * ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * β)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm (TauCeti.rieszPotential μ lam f) p_star
            (μ.restrict (herzShell E ((m : ℤ) + 1))) := by
    let k : ℤ := (m : ℤ) + 1
    have hpt_lb (x : E) (hx : x ∈ herzShell E k) :
        ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * (lam - n))) * ω ≤
          TauCeti.rieszPotential μ lam f x := by
      rw [mem_herzShell_iff, dist_zero_right] at hx
      calc ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * (lam - n))) * ω
        _ = ∫⁻ _ in herzBall E 0,
              ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * (lam - n))) ∂μ := by
            simp [herzBall_def, ω]
        _ ≤ ∫⁻ y in herzBall E 0, ‖x - y‖ₑ ^ (lam - n) * ‖f y‖ₑ ∂μ := by
            refine setLIntegral_mono' (measurableSet_herzBall 0) fun y hy ↦ ?_
            have hfy : ‖f y‖ₑ = 1 := by simp [f, hy]
            rw [hfy, mul_one]
            rcases eq_or_ne x y with rfl | hxy
            · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr hlam_n)]
              exact le_top
            · have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
              rw [mem_herzBall_iff, dist_zero_right, zpow_zero] at hy
              have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_zpow₀ one_le_two (by dsimp [k]; omega)
              have hk1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by
                rw [zpow_add_one₀ two_ne_zero]; ring
              have hxy_ub : ‖x - y‖ ≤ (2 : ℝ) ^ (k + 1) := by
                linarith [norm_sub_le x y, hx.2, hy, h1_le, hk1]
              have hle :=
                ofReal_rpow_le_enorm_sub_rpow hxy_pos hxy_ub (sub_nonpos.mpr hlam_n.le)
              simpa only [Real.rpow_mul two_pos.le, Real.rpow_intCast] using hle
        _ ≤ TauCeti.rieszPotential μ lam f x := by
            rw [TauCeti.rieszPotential_def]; exact setLIntegral_le_lintegral _ _
    have hconst_le : eLpNorm (fun _ : E ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * (lam - n))) * ω) p_star
          (μ.restrict (herzShell E k)) ≤
        eLpNorm (TauCeti.rieszPotential μ lam f) p_star (μ.restrict (herzShell E k)) := by
      refine eLpNorm_mono_eNorm_ae aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
      simpa only [eNorm_eq_self] using hpt_lb x hx
    have hconst_eq := eLpNorm_ennreal_const_herzShell_eq μ hps0 hps_top k
      (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * (lam - n))) * ω)
    have hpow : ENNReal.ofReal ((2 : ℝ) ^ (lam - n)) *
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * β)) =
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * (lam - n))) *
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (n / p_star.toReal))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 2; rw [hps_mul]; dsimp [k, β]; push_cast; ring
    calc c₀ * ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * β))
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (lam - n)) *
            ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * β))) *
            (ω * (ENNReal.ofReal (1 - (2 : ℝ) ^ (-n)) * ω) ^ (1 / p_star.toReal)) := by
          dsimp [c₀]; ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * (lam - n))) * ω *
              (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (n / p_star.toReal))) *
                (ENNReal.ofReal (1 - (2 : ℝ) ^ (-n)) * ω) ^ (1 / p_star.toReal))) := by
          rw [hpow]; ring
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (TauCeti.rieszPotential μ lam f) p_star (μ.restrict (herzShell E k)) := by
          rw [← hconst_eq]; exact mul_le_mul_right hconst_le _
  have h1_le (m : ℕ) : c₀ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (TauCeti.rieszPotential μ lam f) p_star
          (μ.restrict (herzShell E ((m : ℤ) + 1))) :=
    (le_mul_of_one_le_right zero_le
      (ENNReal.one_le_ofReal.mpr (Real.one_le_rpow one_le_two (by positivity)))).trans (hk_lb m)
  have htail_top : eFamLpNorm q₁ (fun m : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (TauCeti.rieszPotential μ lam f) p_star
          (μ.restrict (herzShell E ((m : ℤ) + 1)))) = ∞ := by
    rcases hq₁_cond with hq₁_top | hα_strict
    · exact eFamLpNorm_eq_top_of_const_le hq₁0 hq₁_top hc₀_pos hc₀_top h1_le
    · have hβ_pos : 0 < β := sub_pos.mpr hα_strict
      rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
      · rw [← top_le_iff, eFamLpNorm_exponent_top]
        refine le_of_forall_lt fun M hM ↦ ?_
        have ha1 : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow one_lt_two hβ_pos
        obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / c₀).toReal ha1
        have hc₀_inv : M / c₀ ≠ ∞ := ENNReal.div_ne_top hM.ne hc₀_pos
        have hpow_N : ((2 : ℝ) ^ β) ^ N ≤ (2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) * β) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
        have hlt_pow : M / c₀ < ENNReal.ofReal ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) * β)) := by
          rw [← ENNReal.ofReal_toReal hc₀_inv]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hN.trans_le hpow_N)
        have hM_lt : M < c₀ * ENNReal.ofReal ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) * β)) := by
          calc M = (M / c₀) * c₀ := (ENNReal.div_mul_cancel hc₀_pos hc₀_top).symm
            _ < ENNReal.ofReal ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) * β)) * c₀ :=
                ENNReal.mul_lt_mul_left hc₀_pos hc₀_top hlt_pow
            _ = c₀ * ENNReal.ofReal ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) * β)) := mul_comm _ _
        let u_nat : ℕ → ℝ≥0∞ := fun m ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (TauCeti.rieszPotential μ lam f) p_star
              (μ.restrict (herzShell E ((m : ℤ) + 1)))
        exact hM_lt.trans_le ((hk_lb N).trans (le_iSup u_nat N))
      · exact eFamLpNorm_eq_top_of_const_le hq₁0 hq₁_top hc₀_pos hc₀_top h1_le
  exact ⟨le_top.antisymm (htail_top ▸ eFamLpNorm_tail_le_eHomHerzNorm μ α p_star q₁ _),
    le_top.antisymm (by rw [eInhomHerzNorm_eq_add_eFamLpNorm, htail_top, add_top])⟩

/-- **Critical upper endpoint (`α = n - n / p`, `1 < q₀`)**:
there exists a nonnegative function `f : E → ℝ` in `MemHomHerz μ (n - n / p) p q₀` whose Riesz
potential `TauCeti.rieszPotential μ lam f x` equals `∞` for every `x ∈ herzShell E 1`, so
`eHomHerzNorm μ (n - n / p) p_star q₁ (TauCeti.rieszPotential μ lam f) = ∞` for **every**
`0 < q₁ ≤ ∞` (including `q₁ = ∞`). -/
theorem exists_memHomHerz_rieszPotential_eq_top_on_shell_of_weight_eq_upper (μ : Measure E)
    [μ.IsAddHaarMeasure] {lam : ℝ} {p p_star q₀ q₁ : ℝ≥0∞}
    (hlam_n : lam < finrank ℝ E) (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hps0 : p_star ≠ 0) (hq₀1 : 1 < q₀) (hq₁0 : 0 < q₁) :
    ∃ f : E → ℝ, (∀ x, 0 ≤ f x) ∧
      MemHomHerz μ ((finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal) p q₀ f ∧
      (∀ x ∈ herzShell E 1, TauCeti.rieszPotential μ lam f x = ∞) ∧
      eHomHerzNorm μ ((finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal) p_star q₁
        (TauCeti.rieszPotential μ lam f) = ∞ := by
  let n : ℝ := (finrank ℝ E : ℝ)
  let α : ℝ := n - n / p.toReal
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  let idx : ℕ → ℤ := fun m ↦ -((m + 2 : ℕ) : ℤ)
  have hidx : Injective idx :=
    fun _ _ h ↦ Nat.add_right_cancel (Nat.cast_injective (neg_injective h))
  let coeff : ℕ → ℝ := fun m ↦ (((m + 2 : ℕ) : ℝ)⁻¹) * (2 : ℝ) ^ (((m + 2 : ℕ) : ℝ) * n)
  let f : E → ℝ := shellSeries E idx coeff
  have hf_shell {m : ℕ} {x : E} (hx : x ∈ herzShell E (idx m)) : f x = coeff m :=
    shellSeries_eq_of_mem hidx hx
  -- Step 1: Membership in `MemHomHerz μ α p q₀` via `p`-series summability (`q₀ > 1`).
  have hf_hom : MemHomHerz μ α p q₀ f := by
    refine ⟨(measurable_shellSeries hidx fun _ ↦ by positivity).aestronglyMeasurable, ?_⟩
    refine eHomHerzNorm_shellSeries_lt_top_of_inv_nat μ hp0 hp_top hq₀1 hidx
      (fun _ ↦ by positivity) fun m ↦ ?_
    dsimp [coeff]
    rw [ENNReal.ofReal_mul (by positivity), mul_left_comm _ (ENNReal.ofReal _⁻¹),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
      mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    have hexp : ((idx m : ℝ) * α + ((m + 2 : ℕ) : ℝ) * n +
        (idx m : ℝ) * ((finrank ℝ E : ℝ) / p.toReal)) = 0 := by
      dsimp [idx, α, n]; push_cast; ring
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  -- Step 2: Harmonic divergence on `herzShell E 1` forces infinite homogeneous norm for `q₁ > 0`.
  have htop_shell (x : E) (hx : x ∈ herzShell E 1) : TauCeti.rieszPotential μ lam f x = ∞ := by
    rw [mem_herzShell_iff, dist_zero_right] at hx
    have hx_ge : 1 ≤ ‖x‖ := by simpa using hx.1
    have hx_lt : ‖x‖ < 2 := by simpa using hx.2
    let c_sh : ℝ≥0∞ :=
      ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n) * (1 - (2 : ℝ) ^ (-n))) * μ (Metric.ball (0 : E) 1)
    have hc_pos : c_sh ≠ 0 := by
      refine mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) ?_)).ne'
        (Metric.measure_ball_pos μ 0 one_pos).ne'
      exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hn_pos))
    have hlb (m : ℕ) :
        c_sh * ENNReal.ofReal (((m + 2 : ℕ) : ℝ)⁻¹) ≤
          ∫⁻ y in herzShell E (idx m), ‖x - y‖ₑ ^ (lam - n) * ‖f y‖ₑ ∂μ := by
      refine shell_riesz_lintegral_lb μ (by positivity) (by positivity) fun y hy ↦ ?_
      let k : ℤ := idx m
      have hfy : ‖f y‖ₑ =
          ENNReal.ofReal ((((m + 2 : ℕ) : ℝ)⁻¹) * (2 : ℝ) ^ (-((k : ℝ) * n))) := by
        rw [hf_shell hy, Real.eNorm_of_nonneg (by positivity)]
        congr 2; dsimp [coeff, k, idx]; push_cast; ring_nf
      rw [mem_herzShell_iff, dist_zero_right] at hy
      have hy_lt : ‖y‖ < 1 / 2 := hy.2.trans_le (by
        have : k ≤ -1 := by dsimp [k, idx]; omega
        exact (zpow_le_zpow_right₀ one_le_two this).trans_eq (by norm_num))
      have hlt_yx : ‖y‖ < ‖x‖ := hy_lt.trans_le (by linarith)
      have hxy_pos : 0 < ‖x - y‖ :=
        (sub_pos.mpr hlt_yx).trans_le (norm_sub_norm_le x y)
      have hxy_ub : ‖x - y‖ ≤ 5 / 2 := by linarith [norm_sub_le x y]
      have hker : ENNReal.ofReal ((5 / 2 : ℝ) ^ (lam - n)) ≤ ‖x - y‖ₑ ^ (lam - n) :=
        ofReal_rpow_le_enorm_sub_rpow hxy_pos hxy_ub (sub_nonpos.mpr hlam_n.le)
      refine (le_of_eq ?_).trans (mul_le_mul_left hker _)
      rw [hfy, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hw_top : (∑' m : ℕ, ENNReal.ofReal (((m + 2 : ℕ) : ℝ)⁻¹)) = ∞ := by
      simpa only [add_zero] using tsum_inv_nat_ennreal_eq_top 0
    exact rieszPotential_eq_top_of_disjoint_shells μ hidx hc_pos hw_top hlb
  refine ⟨f, shellSeries_nonneg hidx (fun _ ↦ by positivity), hf_hom, htop_shell, ?_⟩
  rw [← top_le_iff, eHomHerzNorm_eq_eFamLpNorm]
  refine le_trans ?_ (le_eFamLpNorm hq₁0 _ (1 : ℤ))
  have hae_top : TauCeti.rieszPotential μ lam f =ᵐ[μ.restrict (herzShell E 1)] fun _ ↦ ∞ := by
    filter_upwards [ae_restrict_mem (measurableSet_herzShell 1)] with x hx
    exact htop_shell x hx
  have hsh_pos : μ.restrict (herzShell E 1) ≠ 0 := by
    intro h0
    have := congrArg (fun ν : Measure E ↦ ν Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
    exact (measure_herzShell_pos μ 1).ne' this
  have heLp_top :
      eLpNorm (TauCeti.rieszPotential μ lam f) p_star (μ.restrict (herzShell E 1)) = ∞ := by
    rw [eLpNorm_congr_ae hae_top, eLpNorm_const (∞ : ℝ≥0∞) hps0 hsh_pos]
    rcases eq_or_ne p_star ∞ with rfl | hps_top
    · simp
    · simp only [eNorm_eq_self, Measure.restrict_apply_univ, one_div]
      have hrpow_pos : μ (herzShell E 1) ^ p_star.toReal⁻¹ ≠ 0 :=
        (ENNReal.rpow_pos (measure_herzShell_pos μ 1)
          (((measure_herzShell_le μ 1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            measure_ball_lt_top)).ne)).ne'
      exact ENNReal.top_mul hrpow_pos
  rw [heLp_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']

end Sharpness

end PaperLib.MeasureTheory
