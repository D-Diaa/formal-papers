module

public import PaperLib.Analysis.Sobolev.CriticalRellichSobolev

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unweighted Biharmonic Gagliardo–Nirenberg Interpolation on $H^2(\mathbb{R}^N)$

This module establishes the unweighted Gagliardo–Nirenberg interpolation inequality on Mathlib's
complex Bessel-potential space `H^{2}(E, ℂ)` at the critical weighted Rellich–Sobolev exponent
`p(n, b) = rellichSobolevExp n b = 2 (n - b) / (n - 4)` over any finite-dimensional real inner
product space `E` of dimension `n = Module.finrank ℝ E ≥ 5` with `0 ≤ b ≤ 4`:

1. **`L^{p(n, b)}` membership and integrability**:
   by interpolating between `L²(E, ℂ)` and the critical second-order Sobolev exponent
   `2 n / (n - 4)`, every `u : H^{2}(E, ℂ)` belongs to `L^{p(n, b)}(E, ℂ)`.
2. **Unweighted biharmonic Gagliardo–Nirenberg inequality**:
   for `5 ≤ n` and `0 ≤ b ≤ 4`, there exists `C > 0` such that every `u : H^{2}(E, ℂ)` obeys
   `∫ x, ‖sobolevH2Value u x‖ ^ p(n, b) ≤ C * ‖Δ u‖_{L²}^{n(4-b)/(2(n-4))} * ‖u‖_{L²}^{b/2}`.
3. **Range sharpness (`b < 0` and `4 < b < n`)**:
   explicit disjoint two-scale bump witnesses for `b < 0` (`p > 2n/(n-4)`) and finite-sum
   disjoint translated bump witnesses for `4 < b < n` (`p < 2`) prove the inequality fails outside
   `0 ≤ b ≤ 4`.

## Main declarations

* `BiharmonicSchrodinger.memLp_rellichSobolevExp_of_h2`
* `BiharmonicSchrodinger.integrable_rpow_rellichSobolevExp_of_h2`
* `BiharmonicSchrodinger.exists_const_integral_rellichSobolevExp_le_laplacian_mul_value`
* `BiharmonicSchrodinger.not_biharmonicGagliardoNirenberg_of_neg`
* `BiharmonicSchrodinger.not_biharmonicGagliardoNirenberg_of_four_lt`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped BesselPotentialSpace ENNReal Laplacian Real Topology

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `5 ≤ finrank ℝ E` and `0 ≤ b ≤ 4`, every `u : H^{2}(E, ℂ)` belongs to
`L^{p(n, b)}(E, ℂ)`, where `p(n, b) = rellichSobolevExp (finrank ℝ E) b`. -/
theorem memLp_rellichSobolevExp_of_h2 (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (u : H^{2}(E, ℂ)) :
    MemLp (sobolevH2Value u)
      (ENNReal.ofReal (rellichSobolevExp (Module.finrank ℝ E) b)) volume := by
  have h2 : MemLp (sobolevH2Value u) (2 : ℝ≥0∞) volume := Lp.memLp (sobolevH2Value u)
  have hcrit := memLp_sobolevCritical_of_h2 hn u
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (rellichSobolevExp (Module.finrank ℝ E) b) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (two_le_rellichSobolevExp hn hb4)
  have hpc : ENNReal.ofReal (rellichSobolevExp (Module.finrank ℝ E) b) ≤
      ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)) :=
    ENNReal.ofReal_le_ofReal (rellichSobolevExp_le_critical hn hb0)
  exact h2.of_le_of_le hcrit two_ne_zero hp2 hpc

/-- For `5 ≤ finrank ℝ E` and `0 ≤ b ≤ 4`, `‖sobolevH2Value u ·‖ ^ rellichSobolevExp n b` is
Lebesgue integrable on `E` for every `u : H^{2}(E, ℂ)`. -/
theorem integrable_rpow_rellichSobolevExp_of_h2 (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (u : H^{2}(E, ℂ)) :
    Integrable (fun x : E ↦
      ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) volume := by
  have hp_pos : 0 < rellichSobolevExp (Module.finrank ℝ E) b := rellichSobolevExp_pos hn hb4
  have hm := memLp_rellichSobolevExp_of_h2 hn hb0 hb4 u
  simpa only [ENNReal.toReal_ofReal hp_pos.le] using
    hm.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top

private lemma rpow_toReal_eLpNorm_of_memLp {f : E → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ p = ∫ x : E, ‖f x‖ ^ p := by
  have hnn : 0 ≤ ∫ x : E, ‖f x‖ ^ p := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
    Real.rpow_inv_rpow hnn hp.ne']

/-- **Unweighted biharmonic Gagliardo–Nirenberg inequality on `H^{2}(E, ℂ)`**:
for `5 ≤ n = finrank ℝ E` and `0 ≤ b ≤ 4`, there exists `C > 0` depending only on `E` and `b`
such that every `u : H^{2}(E, ℂ)` satisfies
`∫ x, ‖sobolevH2Value u x‖ ^ p(n, b) ≤ C * ‖Δ u‖_{L²}^{n(4-b)/(2(n-4))} * ‖u‖_{L²}^{b/2}`. -/
theorem exists_const_integral_rellichSobolevExp_le_laplacian_mul_value
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H^{2}(E, ℂ),
      ∫ x : E, ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b ≤
        C * ‖sobolevH2Laplacian u‖ ^
            ((Module.finrank ℝ E : ℝ) * (4 - b) / (2 * ((Module.finrank ℝ E : ℝ) - 4))) *
          ‖sobolevH2Value u‖ ^ (b / 2) := by
  obtain ⟨C_S, hC_S_pos, hSob⟩ :=
    exists_const_eLpNorm_sobolevCritical_le_laplacian_of_h2 (E := E) hn
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  set pstar : ℝ := 2 * n / (n - 4)
  set α : ℝ := n * (4 - b) / (2 * (n - 4))
  set β : ℝ := b / 2
  set θ : ℝ := n * (4 - b) / (4 * (n - b))
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hne4 : (Module.finrank ℝ E : ℝ) - 4 ≠ 0 := by linarith
  have hneb : (Module.finrank ℝ E : ℝ) - b ≠ 0 := by linarith
  have hn4 : 0 < n - 4 := by dsimp [n]; linarith
  have hnb : 0 < n - b := by dsimp [n]; linarith
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4
  have hθ0 : 0 ≤ θ :=
    div_nonneg (mul_nonneg (by dsimp [n]; linarith) (sub_nonneg.2 hb4)) (by positivity)
  have h1θ0 : 0 ≤ 1 - θ := by
    have hθ_le : θ ≤ 1 := by
      dsimp [θ]
      rw [div_le_one (by positivity)]
      dsimp [n] at *; nlinarith
    linarith
  have hα_eq : p * θ = α := by
    dsimp [p, α, θ, n]
    rw [rellichSobolevExp_def]
    field_simp [hne4, hneb]
    ring
  have hβ_eq : p * (1 - θ) = β := by
    dsimp [p, β, θ, n]
    rw [rellichSobolevExp_def]
    field_simp [hne4, hneb]
    ring
  have hexp : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (ENNReal.ofReal pstar)⁻¹ := by
    have hpstar_pos : 0 < pstar := div_pos (by dsimp [n]; linarith) hn4
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_mul h1θ0,
      ← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [p, pstar, θ, n]
    rw [rellichSobolevExp_def]
    field_simp [hne4, hneb]
    ring
  refine ⟨C_S ^ α, Real.rpow_pos_of_pos hC_S_pos _, fun u ↦ ?_⟩
  have hm_p := memLp_rellichSobolevExp_of_h2 hn hb0 hb4 u
  have hm_2 : MemLp (sobolevH2Value u) 2 volume := Lp.memLp (sobolevH2Value u)
  have hm_crit := memLp_sobolevCritical_of_h2 hn u
  have hinterp := MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (μ := (volume : Measure E)) (f := (sobolevH2Value u : E → ℂ)) (p₀ := 2)
    (p₁ := ENNReal.ofReal pstar) (p := ENNReal.ofReal p) ⟨hθ0, sub_nonneg.1 h1θ0⟩ hexp
  have htop2 : eLpNorm (sobolevH2Value u) 2 volume ^ (1 - θ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg h1θ0 hm_2.eLpNorm_ne_top
  have htop_crit : eLpNorm (sobolevH2Value u) (ENNReal.ofReal pstar) volume ^ θ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hθ0 hm_crit.eLpNorm_ne_top
  have htoReal : (eLpNorm (sobolevH2Value u) (ENNReal.ofReal p) volume).toReal ≤
      ‖sobolevH2Value u‖ ^ (1 - θ) * (C_S * ‖sobolevH2Laplacian u‖) ^ θ := by
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top htop2 htop_crit) hinterp
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hr
    have h2eq : (eLpNorm (sobolevH2Value u) 2 volume).toReal = ‖sobolevH2Value u‖ := by
      rw [Lp.norm_def]
    have hcrit_le : (eLpNorm (sobolevH2Value u) (ENNReal.ofReal pstar) volume).toReal ≤
        C_S * ‖sobolevH2Laplacian u‖ := by
      have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
        (hSob u)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_S_pos.le, toReal_eNorm] at hs
    have hpow_le : (eLpNorm (sobolevH2Value u) (ENNReal.ofReal pstar) volume).toReal ^ θ ≤
        (C_S * ‖sobolevH2Laplacian u‖) ^ θ :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hcrit_le hθ0
    rw [h2eq] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (norm_nonneg _) _))
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal hp_pos.le
  rw [rpow_toReal_eLpNorm_of_memLp hp_pos hm_p,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (by positivity),
    mul_comm (1 - θ) p, mul_comm θ p, hβ_eq, hα_eq,
    Real.mul_rpow hC_S_pos.le (norm_nonneg _)] at hrpow
  exact hrpow.trans_eq (by ring)

end Interpolation

section Sharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_finsetSum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : WithTop ℕ∞} (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, ContDiff ℝ m (f i)) :
    ContDiff ℝ m (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact contDiff_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_finsetSum {ι F : Type*} [AddCommMonoid F]
    (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_disjoint_sum_bump_h2 (hn : 5 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 0 < p) {N : ℕ} (_hN : 1 ≤ N) :
    ∃ u : H^{2}(E, ℂ),
      (∫ x : E, ‖sobolevH2Value u x‖ ^ p) =
        (N : ℝ) * ∫ x : E, |(⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : E)) x| ^ p ∧
      ‖sobolevH2Value u‖ =
        √(N : ℝ) * √(∫ x : E, |(⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : E)) x| ^ 2) ∧
      ‖sobolevH2Laplacian u‖ =
        √(N : ℝ) *
          √(∫ x : E,
            (Δ ((⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : E)) : E → ℝ) x) ^ 2) := by
  classical
  have hn1 : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  obtain ⟨e₀, he₀, -⟩ :=
    TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (E := E) ∅
      (by simpa using hn1)
  let bump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let c : Fin N → E := fun k ↦ ((10 * (k : ℝ)) • e₀)
  let g_real : Fin N → E → ℝ := fun k x ↦ bump (x - c k)
  let f : E → ℂ := fun x ↦ ((∑ k ∈ (Finset.univ : Finset (Fin N)), g_real k x : ℝ) : ℂ)
  have hf_cd : ContDiff ℝ 2 f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      ((bump.contDiff (n := (2 : ℕ∞))).comp (contDiff_id.sub contDiff_const)))
  have hg_supp (k : Fin N) : HasCompactSupport (g_real k) :=
    bump.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (c k))
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.comp_left ?_ Complex.ofReal_zero
    exact hasCompactSupport_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ hg_supp k
  have hfL2 : MemLp f 2 volume :=
    (hf_cd.continuous.memLp_of_hasCompactSupport hf_supp)
  have hΔfL2 : MemLp (Δ f) 2 volume :=
    hf_cd.continuous_laplacian.memLp_of_hasCompactSupport hf_supp.laplacian
  let u : H^{2}(E, ℂ) := ofContDiffMemLpH2 hf_cd hfL2 hΔfL2
  have hdisj : ∀ j k : Fin N, j ≠ k → ∀ x : E, g_real j x = 0 ∨ g_real k x = 0 := by
    intro j k hjk x
    by_contra hboth
    push Not at hboth
    have hj : ‖x - c j‖ < 2 := by
      by_contra hge
      exact hboth.1 (bump.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hge))
    have hk : ‖x - c k‖ < 2 := by
      by_contra hge
      exact hboth.2 (bump.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hge))
    have hdist : ‖c j - c k‖ < 4 := by
      calc ‖c j - c k‖ = ‖(x - c k) - (x - c j)‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ ‖x - c k‖ + ‖x - c j‖ := norm_sub_le _ _
        _ < 4 := by linarith
    have hc_norm : ‖c j - c k‖ = |10 * ((j : ℝ) - (k : ℝ))| := by
      dsimp [c]
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]; congr 1; ring
    have habs : 10 ≤ |10 * ((j : ℝ) - (k : ℝ))| := by
      have hjkz : (j : ℤ) ≠ k := by exact_mod_cast Fin.val_ne_of_ne hjk
      have hji : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hjkz)
      have hjr : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by exact_mod_cast hji
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      nlinarith
    linarith [hc_norm ▸ hdist]
  have hf_rpow (q : ℝ) (hq : 0 < q) (x : E) :
      ‖f x‖ ^ q = ∑ k ∈ (Finset.univ : Finset (Fin N)), |g_real k x| ^ q := by
    dsimp [f]
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hex : ∃ k : Fin N, g_real k x ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hex
      have hzero : ∀ j : Fin N, j ≠ k₀ → g_real j x = 0 := fun j hj ↦ by
        rcases hdisj j k₀ hj x with hj0 | hk0
        · exact hj0
        · exact False.elim (hk₀ hk0)
      rw [Finset.sum_eq_single k₀ (fun j _ hj ↦ hzero j hj) (by simp),
        Finset.sum_eq_single k₀ (fun j _ hj ↦ by simp [hzero j hj, Real.zero_rpow hq.ne'])
          (by simp)]
    · push Not at hex
      simp [hex, Real.zero_rpow hq.ne']
  have hg_int (q : ℝ) (hq : 0 < q) (k : Fin N) :
      ∫ x : E, |g_real k x| ^ q = ∫ x : E, |bump x| ^ q := by
    have heq : (fun x : E ↦ |g_real k x| ^ q) = fun x ↦ |bump (x + (-c k))| ^ q := by
      ext x; simp [g_real, sub_eq_add_neg]
    rw [heq]
    exact integral_add_right_eq_self (fun y : E ↦ |bump y| ^ q) (-c k)
  have hint_g (q : ℝ) (hq : 0 < q) (k : Fin N) :
      Integrable (fun x : E ↦ |g_real k x| ^ q) volume :=
    ((Real.continuous_rpow_const hq.le).comp
      ((bump.continuous.comp
        (continuous_id.sub continuous_const)).abs)).integrable_of_hasCompactSupport
          ((hg_supp k).mono' fun x hx ↦ by
            rw [Function.mem_support] at hx
            by_contra hx0
            have hz : g_real k x = 0 := image_eq_zero_of_notMem_tsupport hx0
            exact hx (by change |g_real k x| ^ q = 0; rw [hz, abs_zero, Real.zero_rpow hq.ne']))
  have hint_Δ_g (k : Fin N) : Integrable (fun x : E ↦ (Δ (g_real k) x) ^ 2) volume := by
    have hcd : ContDiff ℝ 2 (g_real k) :=
      (bump.contDiff (n := (2 : ℕ∞))).comp (contDiff_id.sub contDiff_const)
    exact (hcd.continuous_laplacian.pow 2).integrable_of_hasCompactSupport
      ((hg_supp k).laplacian.comp_left (zero_pow two_ne_zero))
  have hΔ_int_g (k : Fin N) :
      ∫ x : E, (Δ (g_real k) x) ^ 2 = ∫ x : E, (Δ (bump : E → ℝ) x) ^ 2 := by
    have heq : (fun x : E ↦ (Δ (g_real k) x) ^ 2) =
        fun x ↦ (Δ (bump : E → ℝ) (x + (-c k))) ^ 2 := by
      ext x
      have h1 := congrFun (TauCeti.laplacian_comp_add_right (bump : E → ℝ) (-c k)) x
      simpa [g_real, sub_eq_add_neg] using congrArg (· ^ 2) h1
    rw [heq]
    exact integral_add_right_eq_self (fun y : E ↦ (Δ (bump : E → ℝ) y) ^ 2) (-c k)
  have hΔ_sq (x : E) :
      ‖Δ f x‖ ^ 2 = ∑ k ∈ (Finset.univ : Finset (Fin N)), (Δ (g_real k) x) ^ 2 := by
    have hcd_k (k : Fin N) : ContDiff ℝ 2 (g_real k) :=
      (bump.contDiff (n := (2 : ℕ∞))).comp (contDiff_id.sub contDiff_const)
    have hΔ_sum : Δ (fun y ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)), g_real k y) x =
        ∑ k ∈ (Finset.univ : Finset (Fin N)), Δ (g_real k) x := by
      have hgen (s : Finset (Fin N)) :
          Δ (fun y ↦ ∑ k ∈ s, g_real k y) x = ∑ k ∈ s, Δ (g_real k) x := by
        induction s using Finset.induction_on with
        | empty => simp [InnerProductSpace.laplacian_const]
        | @insert k s hk ih =>
          have hsum_add : (fun y ↦ ∑ j ∈ insert k s, g_real j y) =
              g_real k + fun y ↦ ∑ j ∈ s, g_real j y := by
            ext y; simp [Finset.sum_insert hk]
          have hcd_s : ContDiffAt ℝ 2 (fun y ↦ ∑ j ∈ s, g_real j y) x :=
            (contDiff_finsetSum s fun j _ ↦ hcd_k j).contDiffAt
          rw [hsum_add, (hcd_k k).contDiffAt.laplacian_add hcd_s, Finset.sum_insert hk, ih]
      exact hgen Finset.univ
    have hΔf_eq : Δ f x =
        ((Δ (fun y ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)), g_real k y) x : ℝ) : ℂ) :=
      (contDiff_finsetSum (Finset.univ : Finset (Fin N))
        fun k _ ↦ hcd_k k).contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    rw [hΔf_eq, hΔ_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hdisj_Δ : ∀ j k : Fin N, j ≠ k → Δ (g_real j) x = 0 ∨ Δ (g_real k) x = 0 := by
      intro j k hjk
      by_cases hj : x ∈ closedBall (c j) 2
      · by_cases hk : x ∈ closedBall (c k) 2
        · exfalso
          rw [mem_closedBall, dist_eq_norm] at hj hk
          have hdist : ‖c j - c k‖ ≤ 4 := by
            calc ‖c j - c k‖ = ‖(x - c k) - (x - c j)‖ := by rw [sub_sub_sub_cancel_left]
              _ ≤ ‖x - c k‖ + ‖x - c j‖ := norm_sub_le _ _
              _ ≤ 4 := by linarith
          have hc_norm : ‖c j - c k‖ = |10 * ((j : ℝ) - (k : ℝ))| := by
            dsimp [c]; rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]; congr 1; ring
          have habs : 10 ≤ |10 * ((j : ℝ) - (k : ℝ))| := by
            have hjkz : (j : ℤ) ≠ k := by exact_mod_cast Fin.val_ne_of_ne hjk
            have hji : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hjkz)
            have hjr : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by exact_mod_cast hji
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
            nlinarith
          linarith
        · right
          rw [mem_closedBall, dist_eq_norm, not_le] at hk
          have hzero : g_real k =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_const
              (continuous_id.sub continuous_const).norm).mem_nhds hk] with y hy
            exact bump.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
          simpa [InnerProductSpace.laplacian_const] using
            (InnerProductSpace.laplacian_congr_nhds (f₁ := g_real k)
              (f₂ := fun _ : E ↦ (0 : ℝ)) hzero).eq_of_nhds
      · left
        rw [mem_closedBall, dist_eq_norm, not_le] at hj
        have hzero : g_real j =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_const
            (continuous_id.sub continuous_const).norm).mem_nhds hj] with y hy
          exact bump.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
        simpa [InnerProductSpace.laplacian_const] using
          (InnerProductSpace.laplacian_congr_nhds (f₁ := g_real j)
            (f₂ := fun _ : E ↦ (0 : ℝ)) hzero).eq_of_nhds
    by_cases hex : ∃ k : Fin N, Δ (g_real k) x ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hex
      have hzero : ∀ j : Fin N, j ≠ k₀ → Δ (g_real j) x = 0 := fun j hj ↦ by
        rcases hdisj_Δ j k₀ hj with h1 | h2
        · exact h1
        · exact False.elim (hk₀ h2)
      rw [Finset.sum_eq_single k₀ (fun j _ hj ↦ hzero j hj) (by simp),
        Finset.sum_eq_single k₀ (fun j _ hj ↦ by simp [hzero j hj]) (by simp)]
    · push Not at hex
      simp [hex]
  refine ⟨u, ?_, ?_, ?_⟩
  · have hae : (fun x : E ↦ ‖sobolevH2Value u x‖ ^ p) =ᵐ[volume] fun x ↦ ‖f x‖ ^ p :=
      (sobolevH2Value_ofContDiffMemLpH2_ae hf_cd hfL2 hΔfL2).mono fun x hx ↦ by dsimp [u]; rw [hx]
    rw [integral_congr_ae hae]
    simp_rw [hf_rpow p hp, integral_finsetSum Finset.univ fun k _ ↦ hint_g p hp k,
      hg_int p hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · have hsq : ‖sobolevH2Value u‖ ^ 2 = (N : ℝ) * ∫ x : E, |bump x| ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hae : (fun x : E ↦ ‖sobolevH2Value u x‖ ^ 2) =ᵐ[volume] fun x ↦ ‖f x‖ ^ 2 :=
        (sobolevH2Value_ofContDiffMemLpH2_ae hf_cd hfL2 hΔfL2).mono fun x hx ↦ by dsimp [u]; rw [hx]
      rw [integral_congr_ae hae]
      have hpow2 : ∀ x, ‖f x‖ ^ 2 =
          ∑ k ∈ (Finset.univ : Finset (Fin N)), |g_real k x| ^ (2 : ℝ) := fun x ↦ by
        simpa only [Real.rpow_two] using hf_rpow 2 two_pos x
      simp_rw [hpow2, integral_finsetSum Finset.univ fun k _ ↦ hint_g 2 two_pos k,
        hg_int 2 two_pos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.rpow_two]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (Nat.cast_nonneg _)]
  · have hsq : ‖sobolevH2Laplacian u‖ ^ 2 = (N : ℝ) * ∫ x : E, (Δ (bump : E → ℝ) x) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hae : (fun x : E ↦ ‖sobolevH2Laplacian u x‖ ^ 2) =ᵐ[volume] fun x ↦ ‖Δ f x‖ ^ 2 :=
        (sobolevH2Laplacian_ofContDiffMemLpH2_ae hf_cd hfL2 hΔfL2).mono fun x hx ↦ by
          dsimp [u]; rw [hx]
      rw [integral_congr_ae hae]
      simp_rw [hΔ_sq, integral_finsetSum Finset.univ fun k _ ↦ hint_Δ_g k,
        hΔ_int_g, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- **Negative-weight range sharpness (`b < 0`)** for the unweighted biharmonic
Gagliardo–Nirenberg inequality: when `5 ≤ finrank ℝ E` and `b < 0`, no finite constant `C` bounds
`∫ ‖u‖^{p(n, b)} ≤ C * ‖Δ u‖_{L²}^{n(4-b)/(2(n-4))} * ‖u‖_{L²}^{b/2}`. -/
theorem not_biharmonicGagliardoNirenberg_of_neg (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb : b < 0) (C : ℝ) :
    ∃ u : H^{2}(E, ℂ),
      C * ‖sobolevH2Laplacian u‖ ^
          ((Module.finrank ℝ E : ℝ) * (4 - b) / (2 * ((Module.finrank ℝ E : ℝ) - 4))) *
        ‖sobolevH2Value u‖ ^ (b / 2) <
      ∫ x : E, ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hp_pos : 0 < p := by
    change 0 < rellichSobolevExp (Module.finrank ℝ E) b
    rw [rellichSobolevExp_def]; exact div_pos (by linarith) (by linarith)
  have hdim_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  obtain ⟨e₀, he₀, -⟩ :=
    TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (E := E) ∅
      (by simpa using hdim_pos)
  let bump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hB0_pos : 0 < ∫ x : E, |bump x| ^ p := by
    have hcont : Continuous (fun x : E ↦ |bump x| ^ p) :=
      (Real.continuous_rpow_const hp_pos.le).comp bump.continuous.abs
    have hint : Integrable (fun x : E ↦ |bump x| ^ p) volume :=
      hcont.integrable_of_hasCompactSupport (bump.hasCompactSupport.mono' fun x hx ↦ by
        rw [Function.mem_support] at hx
        by_contra hx0
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hx0, Real.zero_rpow hp_pos.ne']))
    have hball : 0 < ∫ x in closedBall (0 : E) 1, |bump x| ^ p := by
      have heq : ∫ x in closedBall (0 : E) 1, |bump x| ^ p =
          ∫ _ in closedBall (0 : E) 1, (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ ?_
        rw [bump.one_of_mem_closedBall hx]; simp
      rw [heq, setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos (Metric.measure_closedBall_pos (μ := volume) 0 zero_lt_one).ne'
        measure_closedBall_lt_top.ne
    exact hball.trans_le (setIntegral_le_integral hint (.of_forall fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _))
  have hB2_pos : 0 < ∫ x : E, |bump x| ^ 2 := by
    have hint : Integrable (fun x : E ↦ |bump x| ^ 2) volume :=
      (bump.continuous.abs.pow 2).integrable_of_hasCompactSupport
        ((bump.hasCompactSupport.comp_left (by simp : |(0 : ℝ)| = 0)).comp_left
          (zero_pow two_ne_zero))
    have hball : 0 < ∫ x in closedBall (0 : E) 1, |bump x| ^ 2 := by
      have heq : ∫ x in closedBall (0 : E) 1, |bump x| ^ 2 =
          ∫ _ in closedBall (0 : E) 1, (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ ?_
        rw [bump.one_of_mem_closedBall hx]; simp
      rw [heq, setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos (Metric.measure_closedBall_pos (μ := volume) 0 zero_lt_one).ne'
        measure_closedBall_lt_top.ne
    exact hball.trans_le (setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _))
  let ψ1 : ℝ → E → ℝ := fun r x ↦ r ^ ((n - 4) / 2) * bump (r • x)
  let ψ2 : E → ℝ := fun x ↦ bump (x - (10 : ℝ) • e₀)
  let f : ℝ → E → ℂ := fun r x ↦ ((ψ1 r x + ψ2 x : ℝ) : ℂ)
  have hf_cd (r : ℝ) : ContDiff ℝ 2 (f r) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
      ((bump.contDiff (n := (2 : ℕ∞))).comp (contDiff_const.smul contDiff_id))).add
      ((bump.contDiff (n := (2 : ℕ∞))).comp (contDiff_id.sub contDiff_const)))
  have h1_supp (r : ℝ) (hr : 1 ≤ r) : HasCompactSupport (ψ1 r) := by
    have h0 : HasCompactSupport (fun x : E ↦ bump (r • x)) :=
      bump.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero r (by linarith))
    exact h0.comp_left (mul_zero _)
  have h2_supp : HasCompactSupport ψ2 :=
    bump.hasCompactSupport.comp_homeomorph (Homeomorph.subRight ((10 : ℝ) • e₀))
  have hf_supp (r : ℝ) (hr : 1 ≤ r) : HasCompactSupport (f r) :=
    ((h1_supp r hr).add h2_supp).comp_left Complex.ofReal_zero
  have hfL2 (r : ℝ) (hr : 1 ≤ r) : MemLp (f r) 2 volume :=
    (hf_cd r).continuous.memLp_of_hasCompactSupport (hf_supp r hr)
  have hΔfL2 (r : ℝ) (hr : 1 ≤ r) : MemLp (Δ (f r)) 2 volume :=
    (hf_cd r).continuous_laplacian.memLp_of_hasCompactSupport (hf_supp r hr).laplacian
  have hdisj (r : ℝ) (hr : 1 ≤ r) (x : E) : ψ1 r x = 0 ∨ ψ2 x = 0 := by
    by_cases hx : ‖x‖ < 2
    · right
      dsimp only [bump, ψ2]
      refine bump.zero_of_le_dist ?_
      dsimp only [bump]
      rw [dist_zero_right]
      have h10 : ‖(10 : ℝ) • e₀‖ = 10 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
      linarith [norm_sub_norm_le ((10 : ℝ) • e₀) x, norm_sub_rev ((10 : ℝ) • e₀) x]
    · left
      have hrx : 2 ≤ ‖r • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [not_lt.mp hx]
      simp [ψ1, bump.zero_of_le_dist (by dsimp only [bump]; rw [dist_zero_right]; exact hrx)]
  have hdisj_Δ (r : ℝ) (hr : 1 ≤ r) (x : E) : Δ (ψ1 r) x = 0 ∨ Δ ψ2 x = 0 := by
    by_cases hx : ‖x‖ < 3
    · right
      have hzero : ψ2 =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))] with y hy
        have hy_dist : 2 ≤ ‖y - (10 : ℝ) • e₀‖ := by
          have h10 : ‖(10 : ℝ) • e₀‖ = 10 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
          linarith [norm_sub_norm_le ((10 : ℝ) • e₀) y, norm_sub_rev ((10 : ℝ) • e₀) y,
            mem_ball_zero_iff.1 hy]
        exact bump.zero_of_le_dist (by dsimp only [bump]; rw [dist_zero_right]; exact hy_dist)
      simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply] using
        (InnerProductSpace.laplacian_congr_nhds (f₁ := ψ2)
          (f₂ := fun _ : E ↦ (0 : ℝ)) hzero).eq_of_nhds
    · left
      have hzero : ψ1 r =ᶠ[𝓝 x] 0 := by
        have hx' : (2 : ℝ) < ‖x‖ := by linarith [not_lt.mp hx]
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx'] with y hy
        have hry : 2 ≤ ‖r • y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          nlinarith
        simp [ψ1, bump.zero_of_le_dist (by dsimp only [bump]; rw [dist_zero_right]; exact hry)]
      simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply] using
        (InnerProductSpace.laplacian_congr_nhds (f₁ := ψ1 r)
          (f₂ := fun _ : E ↦ (0 : ℝ)) hzero).eq_of_nhds
  let u (r : ℝ) (hr : 1 ≤ r) : H^{2}(E, ℂ) :=
    ofContDiffMemLpH2 (hf_cd r) (hfL2 r hr) (hΔfL2 r hr)
  have hval_ge (r : ℝ) (hr : 1 ≤ r) : √(∫ x : E, |bump x| ^ 2) ≤ ‖sobolevH2Value (u r hr)‖ := by
    have hae : (fun x : E ↦ ‖sobolevH2Value (u r hr) x‖ ^ 2) =ᵐ[volume]
        fun x ↦ |ψ1 r x| ^ 2 + |ψ2 x| ^ 2 := by
      filter_upwards [sobolevH2Value_ofContDiffMemLpH2_ae (hf_cd r) (hfL2 r hr) (hΔfL2 r hr)]
        with x hx
      dsimp only [u]
      rw [hx]
      dsimp [f]; rw [Complex.norm_real, Real.norm_eq_abs]
      rcases hdisj r hr x with h1 | h2
      · simp [h1]
      · simp [h2]
    have hi2 : Integrable (fun x : E ↦ |ψ2 x| ^ 2) volume :=
      ((bump.continuous.comp
        (continuous_id.sub continuous_const)).abs.pow 2).integrable_of_hasCompactSupport
          (h2_supp.mono' fun x hx ↦ by
            rw [Function.mem_support] at hx
            by_contra hx0
            have hz : ψ2 x = 0 := image_eq_zero_of_notMem_tsupport hx0
            exact hx (by change |ψ2 x| ^ 2 = 0; rw [hz, abs_zero, zero_pow two_ne_zero]))
    have hsq : ∫ x : E, |bump x| ^ 2 ≤ ‖sobolevH2Value (u r hr)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae hae]
      have hint_f : Integrable (fun x : E ↦ |ψ1 r x| ^ 2 + |ψ2 x| ^ 2) volume := by
        have h1 : Integrable (fun x : E ↦ |ψ1 r x| ^ 2) volume :=
          (((continuous_const.mul (bump.continuous.comp
            (continuous_const.smul continuous_id))).abs.pow 2).integrable_of_hasCompactSupport
            ((h1_supp r hr).mono' fun x hx ↦ by
              rw [Function.mem_support] at hx
              by_contra hx0
              have hz : ψ1 r x = 0 := image_eq_zero_of_notMem_tsupport hx0
              exact hx (by change |ψ1 r x| ^ 2 = 0; rw [hz, abs_zero, zero_pow two_ne_zero])))
        exact h1.add hi2
      have hle : ∫ x : E, |ψ2 x| ^ 2 ≤ ∫ x : E, |ψ1 r x| ^ 2 + |ψ2 x| ^ 2 :=
        integral_mono_ae hi2 hint_f
          (Eventually.of_forall fun x ↦ by dsimp only; linarith [sq_nonneg |ψ1 r x|])
      have hψ2_eq : ∫ x : E, |ψ2 x| ^ 2 = ∫ x : E, |bump x| ^ 2 := by
        have : (fun x : E ↦ |ψ2 x| ^ 2) = fun x ↦ |bump (x + (-((10 : ℝ) • e₀)))| ^ 2 := by
          ext x; simp [ψ2, sub_eq_add_neg]
        rw [this]
        exact integral_add_right_eq_self (fun y : E ↦ |bump y| ^ 2) (-((10 : ℝ) • e₀))
      exact hψ2_eq.symm.trans_le hle
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
  let L₀ : ℝ := √(2 * ∫ x : E, (Δ (bump : E → ℝ) x) ^ 2)
  have hΔ_le (r : ℝ) (hr : 1 ≤ r) : ‖sobolevH2Laplacian (u r hr)‖ ≤ L₀ := by
    have hcd1 : ContDiff ℝ 2 (ψ1 r) :=
      contDiff_const.mul ((bump.contDiff (n := (2 : ℕ∞))).comp (contDiff_const.smul contDiff_id))
    have hcd2 : ContDiff ℝ 2 ψ2 :=
      (bump.contDiff (n := (2 : ℕ∞))).comp (contDiff_id.sub contDiff_const)
    have hΔ1_int : ∫ x : E, (Δ (ψ1 r) x) ^ 2 = ∫ x : E, (Δ (bump : E → ℝ) x) ^ 2 := by
      have hr0 : 0 < r := by linarith
      have heq : (fun x : E ↦ (Δ (ψ1 r) x) ^ 2) =
          fun x ↦ (r ^ (n / 2)) ^ 2 * (Δ (bump : E → ℝ) (r • x)) ^ 2 := by
        ext x
        have hsm := congrFun (TauCeti.laplacian_comp_smul_right r (bump : E → ℝ)) x
        have hcd_sc : ContDiff ℝ 2 (fun y : E ↦ bump (r • y)) :=
          (bump.contDiff (n := (2 : ℕ∞))).comp (contDiff_const.smul contDiff_id)
        have hcm := InnerProductSpace.laplacian_smul (𝕜 := ℝ) (r ^ ((n - 4) / 2))
          (hcd_sc.contDiffAt (x := x))
        have hmul : (r ^ ((n - 4) / 2)) * r ^ 2 = r ^ (n / 2) := by
          rw [← Real.rpow_two r, ← Real.rpow_add hr0]; congr 1; ring
        have h1 : Δ (ψ1 r) x = r ^ (n / 2) * Δ (bump : E → ℝ) (r • x) := by
          change Δ ((r ^ ((n - 4) / 2)) • (fun y ↦ bump (r • y))) x = _
          rw [hcm, hsm]
          simp only [smul_eq_mul]
          calc r ^ ((n - 4) / 2) * (r ^ 2 * Δ (bump : E → ℝ) (r • x))
              = (r ^ ((n - 4) / 2) * r ^ 2) * Δ (bump : E → ℝ) (r • x) := by ring
            _ = r ^ (n / 2) * Δ (bump : E → ℝ) (r • x) := by rw [hmul]
        rw [h1, mul_pow]
      rw [heq, integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume (fun y ↦ (Δ (bump : E → ℝ) y) ^ 2) r
          (hR := hr0.le),
        smul_eq_mul, ← Real.rpow_natCast r (Module.finrank ℝ E),
        ← Real.rpow_two (r ^ (n / 2)), ← Real.rpow_mul hr0.le]
      have hexp_eq : (n / 2) * 2 = (Module.finrank ℝ E : ℝ) := by dsimp [n]; ring
      rw [hexp_eq, show (r ^ (Module.finrank ℝ E : ℝ)) *
          ((r ^ (Module.finrank ℝ E : ℝ))⁻¹ * ∫ y : E, (Δ (bump : E → ℝ) y) ^ 2) =
          ∫ y : E, (Δ (bump : E → ℝ) y) ^ 2 by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr0 _).ne', one_mul]]
    have hΔ2_int : ∫ x : E, (Δ ψ2 x) ^ 2 = ∫ x : E, (Δ (bump : E → ℝ) x) ^ 2 := by
      have : (fun x : E ↦ (Δ ψ2 x) ^ 2) =
          fun x ↦ (Δ (bump : E → ℝ) (x + (-((10 : ℝ) • e₀)))) ^ 2 := by
        ext x
        have h1 :=
          congrFun (TauCeti.laplacian_comp_add_right (bump : E → ℝ) (-((10 : ℝ) • e₀))) x
        simpa [ψ2, sub_eq_add_neg] using congrArg (· ^ 2) h1
      rw [this]
      exact integral_add_right_eq_self (fun y : E ↦ (Δ (bump : E → ℝ) y) ^ 2) (-((10 : ℝ) • e₀))
    have hae : (fun x : E ↦ ‖sobolevH2Laplacian (u r hr) x‖ ^ 2) =ᵐ[volume]
        fun x ↦ (Δ (ψ1 r) x) ^ 2 + (Δ ψ2 x) ^ 2 := by
      filter_upwards [sobolevH2Laplacian_ofContDiffMemLpH2_ae (hf_cd r) (hfL2 r hr) (hΔfL2 r hr)]
        with x hx
      dsimp only [u]
      have hΔadd : Δ (f r) x = ((Δ (ψ1 r) x + Δ ψ2 x : ℝ) : ℂ) := by
        have hadd := (hcd1.contDiffAt (x := x)).laplacian_add (hcd2.contDiffAt (x := x))
        have hcm := (hcd1.add hcd2).contDiffAt.laplacian_CLM_comp_left
          (l := Complex.ofRealCLM) (x := x)
        change Δ (⇑Complex.ofRealCLM ∘ fun y ↦ ψ1 r y + ψ2 y) x = _
        rw [hcm]
        exact congrArg Complex.ofReal hadd
      rw [hx, hΔadd, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rcases hdisj_Δ r hr x with h1 | h2
      · simp [h1]
      · simp [h2]
    have hint1 : Integrable (fun x : E ↦ (Δ (ψ1 r) x) ^ 2) volume :=
      (hcd1.continuous_laplacian.pow 2).integrable_of_hasCompactSupport
        ((h1_supp r hr).laplacian.comp_left (zero_pow two_ne_zero))
    have hint2 : Integrable (fun x : E ↦ (Δ ψ2 x) ^ 2) volume :=
      (hcd2.continuous_laplacian.pow 2).integrable_of_hasCompactSupport
        (h2_supp.laplacian.comp_left (zero_pow two_ne_zero))
    have hsq : ‖sobolevH2Laplacian (u r hr)‖ ^ 2 = 2 * ∫ x : E, (Δ (bump : E → ℝ) x) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae hae, integral_add hint1 hint2,
        hΔ1_int, hΔ2_int, two_mul]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hint_lhs_ge (r : ℝ) (hr : 1 ≤ r) :
      r ^ (-b) * (∫ x : E, |bump x| ^ p) ≤ ∫ x : E, ‖sobolevH2Value (u r hr) x‖ ^ p := by
    have hr0 : 0 < r := by linarith
    have hae : (fun x : E ↦ ‖sobolevH2Value (u r hr) x‖ ^ p) =ᵐ[volume]
        fun x ↦ |ψ1 r x| ^ p + |ψ2 x| ^ p := by
      filter_upwards [sobolevH2Value_ofContDiffMemLpH2_ae (hf_cd r) (hfL2 r hr) (hΔfL2 r hr)]
        with x hx
      dsimp only [u]
      rw [hx]
      dsimp [f]; rw [Complex.norm_real, Real.norm_eq_abs]
      rcases hdisj r hr x with h1 | h2
      · simp [h1, Real.zero_rpow hp_pos.ne']
      · simp [h2, Real.zero_rpow hp_pos.ne']
    have hint1 : Integrable (fun x : E ↦ |ψ1 r x| ^ p) volume :=
      ((Real.continuous_rpow_const hp_pos.le).comp
        ((continuous_const.mul (bump.continuous.comp
          (continuous_const.smul continuous_id))).abs)).integrable_of_hasCompactSupport
        ((h1_supp r hr).mono' fun x hx ↦ by
          rw [Function.mem_support] at hx
          by_contra hx0
          have hz : ψ1 r x = 0 := image_eq_zero_of_notMem_tsupport hx0
          exact hx (by change |ψ1 r x| ^ p = 0; rw [hz, abs_zero, Real.zero_rpow hp_pos.ne']))
    have hint2 : Integrable (fun x : E ↦ |ψ2 x| ^ p) volume :=
      ((Real.continuous_rpow_const hp_pos.le).comp
        ((bump.continuous.comp
          (continuous_id.sub continuous_const)).abs)).integrable_of_hasCompactSupport
        (h2_supp.mono' fun x hx ↦ by
          rw [Function.mem_support] at hx
          by_contra hx0
          have hz : ψ2 x = 0 := image_eq_zero_of_notMem_tsupport hx0
          exact hx (by change |ψ2 x| ^ p = 0; rw [hz, abs_zero, Real.zero_rpow hp_pos.ne']))
    have h1eq : ∫ x : E, |ψ1 r x| ^ p = r ^ (-b) * ∫ x : E, |bump x| ^ p := by
      have heq : (fun x : E ↦ |ψ1 r x| ^ p) =
          fun x ↦ (r ^ ((n - 4) / 2)) ^ p * |bump (r • x)| ^ p := by
        ext x
        dsimp [ψ1]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _),
          Real.mul_rpow (Real.rpow_pos_of_pos hr0 _).le (abs_nonneg _)]
      rw [heq, integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume (fun y ↦ |bump y| ^ p) r (hR := hr0.le),
        smul_eq_mul, ← Real.rpow_natCast r (Module.finrank ℝ E), ← Real.rpow_mul hr0.le,
        ← mul_assoc, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0]
      congr 2
      dsimp [p, n]
      rw [rellichSobolevExp_def]
      have hne4 : (Module.finrank ℝ E : ℝ) - 4 ≠ 0 := by linarith
      field_simp [hne4]
      ring
    rw [integral_congr_ae hae, integral_add hint1 hint2, h1eq]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  set α : ℝ := n * (4 - b) / (2 * (n - 4))
  have hα_nn : 0 ≤ α := by
    dsimp [α]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  set B : ℝ := max C 0 * L₀ ^ α * (√(∫ x : E, |bump x| ^ 2)) ^ (b / 2)
  have htendsto : Tendsto (fun r : ℝ ↦ r ^ (-b) * ∫ x : E, |bump x| ^ p) atTop atTop :=
    (tendsto_rpow_atTop (neg_pos.2 hb)).atTop_mul_const hB0_pos
  obtain ⟨r, hr_gt, hr1⟩ := ((tendsto_atTop.1 htendsto (B + 1)).and
    (Filter.eventually_ge_atTop (1 : ℝ))).exists
  refine ⟨u r hr1, ?_⟩
  have hrhs_le :
      C * ‖sobolevH2Laplacian (u r hr1)‖ ^ α * ‖sobolevH2Value (u r hr1)‖ ^ (b / 2) ≤ B := by
    have h1 : C * ‖sobolevH2Laplacian (u r hr1)‖ ^ α ≤ max C 0 * L₀ ^ α := by
      refine mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow (norm_nonneg _) (hΔ_le r hr1) hα_nn)
        (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right _ _)
    have h2 : ‖sobolevH2Value (u r hr1)‖ ^ (b / 2) ≤ (√(∫ x : E, |bump x| ^ 2)) ^ (b / 2) :=
      Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hB2_pos) (hval_ge r hr1) (by linarith)
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  exact hrhs_le.trans_lt (lt_of_lt_of_le (by linarith) (hr_gt.trans (hint_lhs_ge r hr1)))

/-- **Super-Rellich range sharpness (`4 < b < finrank ℝ E`)** for the unweighted biharmonic
Gagliardo–Nirenberg inequality: for `5 ≤ finrank ℝ E` and `4 < b < finrank ℝ E`, disjoint
translated bumps violate `∫ ‖u‖^{p(n, b)} ≤ C * ‖Δ u‖_{L²}^{n(4-b)/(2(n-4))} * ‖u‖_{L²}^{b/2}`. -/
theorem not_biharmonicGagliardoNirenberg_of_four_lt (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb4 : 4 < b) (hbn : b < Module.finrank ℝ E) (C : ℝ) :
    ∃ u : H^{2}(E, ℂ),
      C * ‖sobolevH2Laplacian u‖ ^
          ((Module.finrank ℝ E : ℝ) * (4 - b) / (2 * ((Module.finrank ℝ E : ℝ) - 4))) *
        ‖sobolevH2Value u‖ ^ (b / 2) <
      ∫ x : E, ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hp_pos : 0 < p := by
    change 0 < rellichSobolevExp (Module.finrank ℝ E) b
    rw [rellichSobolevExp_def]; exact div_pos (by linarith) (by linarith)
  have hp_lt2 : p < 2 := by
    change rellichSobolevExp (Module.finrank ℝ E) b < 2
    rw [rellichSobolevExp_def, div_lt_iff₀ (by linarith)]; linarith
  let bump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hBp_pos : 0 < ∫ x : E, |bump x| ^ p := by
    have hcont : Continuous (fun x : E ↦ |bump x| ^ p) :=
      (Real.continuous_rpow_const hp_pos.le).comp bump.continuous.abs
    have hint : Integrable (fun x : E ↦ |bump x| ^ p) volume :=
      hcont.integrable_of_hasCompactSupport (bump.hasCompactSupport.mono' fun x hx ↦ by
        rw [Function.mem_support] at hx
        by_contra hx0
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hx0, Real.zero_rpow hp_pos.ne']))
    have hball : 0 < ∫ x in closedBall (0 : E) 1, |bump x| ^ p := by
      have heq : ∫ x in closedBall (0 : E) 1, |bump x| ^ p =
          ∫ _ in closedBall (0 : E) 1, (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ ?_
        rw [bump.one_of_mem_closedBall hx]; simp
      rw [heq, setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos (Metric.measure_closedBall_pos (μ := volume) 0 zero_lt_one).ne'
        measure_closedBall_lt_top.ne
    exact hball.trans_le (setIntegral_le_integral hint (.of_forall fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _))
  set α : ℝ := n * (4 - b) / (2 * (n - 4))
  set β : ℝ := b / 2
  set γ : ℝ := (α + β) / 2
  have hγ_eq : γ = p / 2 := by
    dsimp [γ, α, β, p, n]; rw [rellichSobolevExp_def]
    field_simp [show (Module.finrank ℝ E : ℝ) - 4 ≠ 0 by linarith]; ring
  set K₀ : ℝ := max C 0 * (√(∫ x : E, (Δ (bump : E → ℝ) x) ^ 2)) ^ α *
    (√(∫ x : E, |bump x| ^ 2)) ^ β
  have htendsto : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - p / 2) * (∫ x : E, |bump x| ^ p))
      atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - p / 2)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_const hBp_pos
  obtain ⟨N, hN_gt, hN1⟩ := ((tendsto_atTop.1 htendsto (K₀ + 1)).and
    (Filter.eventually_ge_atTop (1 : ℕ))).exists
  obtain ⟨u, hu_p, hu_v, hu_Δ⟩ := integral_disjoint_sum_bump_h2 (E := E) hn hp_pos hN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hrhs : C * ‖sobolevH2Laplacian u‖ ^ α * ‖sobolevH2Value u‖ ^ β ≤
      (N : ℝ) ^ (p / 2) * K₀ := by
    have h1 : C * ‖sobolevH2Laplacian u‖ ^ α * ‖sobolevH2Value u‖ ^ β ≤
        max C 0 * ‖sobolevH2Laplacian u‖ ^ α * ‖sobolevH2Value u‖ ^ β :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hL2 : ‖sobolevH2Laplacian u‖ ^ α =
        (N : ℝ) ^ (α / 2) * (√(∫ x : E, (Δ (bump : E → ℝ) x) ^ 2)) ^ α := by
      rw [hu_Δ, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, one_div_mul_eq_div]
    have hV2 : ‖sobolevH2Value u‖ ^ β =
        (N : ℝ) ^ (β / 2) * (√(∫ x : E, |bump x| ^ 2)) ^ β := by
      rw [hu_v, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, one_div_mul_eq_div]
    refine h1.trans_eq ?_
    rw [hL2, hV2]
    have hpow : (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (β / 2) = (N : ℝ) ^ (p / 2) := by
      rw [← Real.rpow_add hN_pos, ← add_div, ← hγ_eq]
    dsimp [K₀]
    calc max C 0 * ((N : ℝ) ^ (α / 2) * (√(∫ x : E, (Δ (bump : E → ℝ) x) ^ 2)) ^ α) *
          ((N : ℝ) ^ (β / 2) * (√(∫ x : E, |bump x| ^ 2)) ^ β)
        = ((N : ℝ) ^ (α / 2) * (N : ℝ) ^ (β / 2)) *
            (max C 0 * (√(∫ x : E, (Δ (bump : E → ℝ) x) ^ 2)) ^ α *
              (√(∫ x : E, |bump x| ^ 2)) ^ β) := by ring
      _ = (N : ℝ) ^ (p / 2) * _ := by rw [hpow]
  refine ⟨u, ?_⟩
  have hNp_pos : (0 : ℝ) < (N : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos hN_pos _
  have hstrict : (N : ℝ) ^ (p / 2) * K₀ < (N : ℝ) * ∫ x : E, |bump x| ^ p := by
    have hlt : K₀ < (N : ℝ) ^ (1 - p / 2) * ∫ x : E, |bump x| ^ p :=
      (lt_add_one K₀).trans_le hN_gt
    have hsplit : (N : ℝ) ^ (p / 2) * (N : ℝ) ^ (1 - p / 2) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; simp
    calc (N : ℝ) ^ (p / 2) * K₀
        < (N : ℝ) ^ (p / 2) * ((N : ℝ) ^ (1 - p / 2) * ∫ x : E, |bump x| ^ p) :=
          mul_lt_mul_of_pos_left hlt hNp_pos
      _ = ((N : ℝ) ^ (p / 2) * (N : ℝ) ^ (1 - p / 2)) * ∫ x : E, |bump x| ^ p := by ring
      _ = (N : ℝ) * ∫ x : E, |bump x| ^ p := by rw [hsplit]
  exact hrhs.trans_lt (hstrict.trans_eq hu_p.symm)

end Sharpness

end BiharmonicSchrodinger
