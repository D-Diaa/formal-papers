/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff
import PaperLib.Analysis.Sobolev.CompactBesselPotential.CompactEmbedding

/-!
# Subcritical Regime for Bessel Capacity and Wolff Potential Testing

In the subcritical regime $((N - p) q < N (p - 1)$ with $1 < p$ and $p - 1 < q)$, every finite
Borel measure $\mu$ on $\Omega \subseteq \mathbb{R}^N$ unconditionally satisfies both the Phuc–
Verbitsky Bessel capacity domination condition `SatisfiesBesselCapacityCond` and the localized
truncated Wolff potential testing condition `SatisfiesWolffTestingCond`.

1. **Bessel capacity domination (`satisfiesBesselCapacityCond_of_subcritical`)**:
   Setting $s = q / (q - p + 1) > 1$ and its Hölder conjugate $s' = q / (p - 1) > 1$, the
   subcritical condition $((N - p) q < N (p - 1))$ is equivalent to $N (1 - 1 / s') < p$, so
   `PaperLib.Sobolev.memLp_besselKernel` yields $G_p \in L^{s'}(\mathbb{R}^N)$. Representing any
   Schwartz test function dominating $1$ on a nonempty compact $E \subseteq \Omega$ as
   $G_p \star g$ via `exists_lp_ae_eq_convolution_besselKernel_of_besselPotentialNorm_lt_top` (in
   `PaperLib.TemperedDistribution`) and applying Hölder's inequality with translation invariance
   forces a uniform positive lower bound on the $H^{p, s}$ norm, yielding
   $\mu(E) \le \mu(\Omega) \le C_1\,\mathrm{Cap}_{p, s}(E)$.
2. **Localized Wolff testing (`satisfiesWolffTestingCond_of_subcritical`)**:
   When $\mathrm{diam}(\Omega) = 0$ (including unbounded or empty $\Omega$ and $N = 0$), the
   truncation radius vanishes and the bound holds with $C_2 = 0$. When $0 < \mathrm{diam}(\Omega)$,
   splitting $(0, R_0]$ into dyadic shells $I_k = (R_0 2^{-(k+1)}, R_0 2^{-k}]$ ($R_0 = 2\,
   \mathrm{diam}(\Omega)$), applying subadditivity for $q \le 1$ or discrete Hölder with weight
   $2^{-\varepsilon k}$ for $1 < q$, bounding $\nu(B(x, t_k))^{q/(p-1)} \le \mu(\Omega)^{q/(p-1)-1}
   \nu(B(x, t_k))$, and swapping integrals via Tonelli yields a convergent geometric series
   uniform in $x_0$ and $r > 0$.
3. **Subcritical Dirac witnesses on $\mathbb{R}^3$**:
   $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ satisfies both `SatisfiesBesselCapacityCond` and
   `SatisfiesWolffTestingCond` at $(p, q) = (2, 2)$, contrasting with the supercritical obstruction
   at $(p, q) = (2, 4)$ in
   `PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff`.

## Main declarations

* `TauCeti.PDE.satisfiesBesselCapacityCond_of_subcritical`
* `TauCeti.PDE.satisfiesWolffTestingCond_of_subcritical`
* `TauCeti.PDE.satisfiesBesselCapacityCond_dirac_subcritical`
* `TauCeti.PDE.satisfiesWolffTestingCond_dirac_subcritical`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal NNReal SchwartzMap

namespace TauCeti.PDE

/-! ### 1. Subcritical Bessel Capacity Domination -/

section SubcriticalBessel

private lemma subcritical_holder_exponents {N : ℕ} {p q : ℝ} (hp : 1 < p) (hq : p - 1 < q)
    (hsub : ((N : ℝ) - p) * q < (N : ℝ) * (p - 1)) :
    let s : ℝ := q / (q - p + 1)
    let s' : ℝ := q / (p - 1)
    1 < s ∧ 1 < s' ∧ s'.HolderConjugate s ∧ (N : ℝ) * (1 - 1 / s') < p := by
  intro s s'
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hqp : 0 < q - p + 1 := by linarith
  have hq0 : 0 < q := hp1.trans hq
  have hs : 1 < s := (one_lt_div hqp).mpr (by linarith)
  have hs' : 1 < s' := (one_lt_div hp1).mpr hq
  have hconj : s'.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨hs', ?_⟩
    dsimp only [s, s']
    field_simp [hq0.ne', hp1.ne', hqp.ne']
    ring
  have hdim : (N : ℝ) * (1 - 1 / s') < p := by
    have h1 : (N : ℝ) * (1 - 1 / s') = (N : ℝ) * (q - p + 1) / q := by
      dsimp only [s']
      field_simp [hq0.ne', hp1.ne']
      ring
    rw [h1, div_lt_iff₀ hq0]
    linarith
  exact ⟨hs, hs', hconj, hdim⟩

private lemma one_le_eLpNorm_besselKernel_mul_toBesselPotentialSpaceCLM {N : ℕ} {p q : ℝ}
    (hp : 1 < p) (hq : p - 1 < q) (hsub : ((N : ℝ) - p) * q < (N : ℝ) * (p - 1))
    [Fact (1 ≤ ENNReal.ofReal (q / (q - p + 1)))]
    (x₀ : EuclideanSpace ℝ (Fin N)) (φ : 𝓢(EuclideanSpace ℝ (Fin N), ℝ))
    (hx₀ : 1 ≤ φ x₀) :
    1 ≤ eLpNorm (TauCeti.besselKernel p : EuclideanSpace ℝ (Fin N) → ℝ)
        (ENNReal.ofReal (q / (p - 1))) volume *
      ‖SchwartzMap.toBesselPotentialSpaceCLM p (ENNReal.ofReal (q / (q - p + 1)))
        (φ.postcompCLM Complex.ofRealCLM)‖ₑ := by
  obtain ⟨hs, hs', hconj, hdim⟩ := subcritical_holder_exponents hp hq hsub
  let E := EuclideanSpace ℝ (Fin N)
  let s : ℝ := q / (q - p + 1)
  let s' : ℝ := q / (p - 1)
  let sE : ℝ≥0∞ := ENNReal.ofReal s
  let s'E : ℝ≥0∞ := ENNReal.ofReal s'
  let Gp : E → ℝ := TauCeti.besselKernel p
  let φC : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  let u := SchwartzMap.toBesselPotentialSpaceCLM p sE φC
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs'0 : 0 < s' := zero_lt_one.trans hs'
  have hsE0 : sE ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
  have hsE_top : sE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs'E0 : s'E ≠ 0 := (ENNReal.ofReal_pos.mpr hs'0).ne'
  have hs'E_top : s'E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm_u : TemperedDistribution.besselPotentialNorm sE p (φC : E → ℂ) = ‖u‖ₑ :=
    TemperedDistribution.besselPotentialNorm_schwartzMap_eq p φC
  open PaperLib.TemperedDistribution in
  obtain ⟨g, hg_norm, hconv_ae⟩ :=
    exists_lp_ae_eq_convolution_besselKernel_of_besselPotentialNorm_lt_top
      hsE_top (zero_lt_one.trans hp) (hnorm_u ▸ eNorm_lt_top)
  have hg_eLp : eLpNorm (g : E → ℂ) sE volume = ‖u‖ₑ := hg_norm.trans hnorm_u
  have hGp_mem : MemLp Gp s'E volume := by
    have hfr : Module.finrank ℝ E = N := by simp [E]
    have hfin : (Module.finrank ℝ E : ℝ) * (1 - 1 / s'E.toReal) < p := by
      rw [hfr, ENNReal.toReal_ofReal hs'0.le]
      exact hdim
    exact PaperLib.Sobolev.memLp_besselKernel (zero_lt_one.trans hp)
      (ENNReal.one_le_ofReal.mpr hs'.le) hs'E_top hfin
  have hGp_eLp :
      (∫⁻ t : E, ‖Gp t‖ₑ ^ s' ∂volume) ^ (1 / s') = eLpNorm Gp s'E volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs'E0 hs'E_top hGp_mem.aestronglyMeasurable,
      ENNReal.toReal_ofReal hs'0.le]
  have hg_int : ∀ y : E,
      (∫⁻ t : E, ‖(g : E → ℂ) (y - t)‖ₑ ^ s ∂volume) ^ (1 / s) = ‖u‖ₑ := fun y ↦ by
    rw [lintegral_sub_left_eq_self (fun z : E ↦ ‖(g : E → ℂ) z‖ₑ ^ s) y,
      ← ENNReal.toReal_ofReal hs0.le,
      ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hsE0 hsE_top (Lp.memLp g).aestronglyMeasurable]
    exact hg_eLp
  have hpt : ∀ y : E,
      ‖(Gp ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) y‖ₑ ≤
        eLpNorm Gp s'E volume * ‖u‖ₑ := fun y ↦ by
    have h1 :
        ‖(Gp ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) y‖ₑ ≤
          ∫⁻ t : E, ‖Gp t‖ₑ * ‖(g : E → ℂ) (y - t)‖ₑ ∂volume := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
      rw [ContinuousLinearMap.lsmul_apply, Complex.real_smul, eNorm_mul, ← ofReal_norm (Gp t : ℂ),
        Complex.norm_real, ofReal_norm]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E) hconj
      hGp_mem.aestronglyMeasurable.eNorm
      ((Lp.memLp g).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving).eNorm
    dsimp only [Function.comp_def] at hholder
    refine h1.trans (hholder.trans_eq ?_)
    rw [hGp_eLp, hg_int y]
  have hae_le : ∀ᵐ y ∂(volume : Measure E), ‖φC y‖ₑ ≤ eLpNorm Gp s'E volume * ‖u‖ₑ := by
    filter_upwards [hconv_ae] with y hy
    rw [hy]
    exact hpt y
  by_contra! hlt
  set C : ℝ≥0∞ := eLpNorm Gp s'E volume * ‖u‖ₑ
  have hC_top : C < ⊤ := hlt.trans ENNReal.one_lt_top
  set U : Set E := {y : E | C.toReal < ‖φC y‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const φC.continuous.norm
  have hx₀_mem : x₀ ∈ U := by
    change C.toReal < ‖φC x₀‖
    have hC_lt1 : C.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal hC_top.ne ENNReal.one_ne_top).mpr hlt
    have h1_le : 1 ≤ ‖φC x₀‖ := by
      simpa [φC, SchwartzMap.postcompCLM_apply] using hx₀.trans (le_abs_self (φ x₀))
    exact hC_lt1.trans_le h1_le
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hx₀_mem⟩
  have hU_zero : volume U = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae_le)
    change C.toReal < ‖φC y‖ at hy
    change ¬ ‖φC y‖ₑ ≤ C
    rw [not_le, ← ENNReal.ofReal_toReal hC_top.ne, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero] at hy
      linarith [ENNReal.toReal_nonneg (a := C)])).mpr hy
  exact hU_pos.ne' hU_zero

private lemma eLpNorm_besselKernel_ne_zero {N : ℕ} {p q : ℝ} (hp : 1 < p) (hq : p - 1 < q)
    (hsub : ((N : ℝ) - p) * q < (N : ℝ) * (p - 1)) :
    eLpNorm (TauCeti.besselKernel p : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal (q / (p - 1))) volume ≠ 0 := by
  have hs := (subcritical_holder_exponents hp hq hsub).1
  have : Fact (1 ≤ ENNReal.ofReal (q / (q - p + 1))) := ⟨ENNReal.one_le_ofReal.mpr hs.le⟩
  let E := EuclideanSpace ℝ (Fin N)
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓢(E, ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  have h0 : 1 ≤ φ 0 :=
    (χ.one_of_mem_closedBall (by simp : (0 : E) ∈ Metric.closedBall (0 : E) 1)).ge
  have h1 := one_le_eLpNorm_besselKernel_mul_toBesselPotentialSpaceCLM hp hq hsub 0 φ h0
  intro hzero
  rw [hzero, zero_mul] at h1
  exact one_ne_zero (nonpos_iff_eq_zero.mp h1)

/-- In the subcritical regime $((N - p) q < N (p - 1)$ with $1 < p$ and $p - 1 < q)$, any finite
Borel measure $\mu$ on $\Omega \subseteq \mathbb{R}^N$ satisfies `SatisfiesBesselCapacityCond`. -/
theorem satisfiesBesselCapacityCond_of_subcritical {N : ℕ} {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) (hq : p - 1 < q) (hsub : ((N : ℝ) - p) * q < (N : ℝ) * (p - 1))
    (hμΩ : μ Ω < ⊤) :
    SatisfiesBesselCapacityCond p q Ω μ := by
  obtain ⟨hs, hs', _, hdim⟩ := subcritical_holder_exponents hp hq hsub
  let E_sp := EuclideanSpace ℝ (Fin N)
  let s : ℝ := q / (q - p + 1)
  let s' : ℝ := q / (p - 1)
  let sE : ℝ≥0∞ := ENNReal.ofReal s
  let s'E : ℝ≥0∞ := ENNReal.ofReal s'
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs'0 : 0 < s' := zero_lt_one.trans hs'
  have : Fact (1 ≤ sE) := ⟨ENNReal.one_le_ofReal.mpr hs.le⟩
  let M : ℝ≥0∞ := eLpNorm (TauCeti.besselKernel p : E_sp → ℝ) s'E volume
  have hM_lt_top : M < ⊤ := by
    have hfr : Module.finrank ℝ E_sp = N := by simp [E_sp]
    have hfin : (Module.finrank ℝ E_sp : ℝ) * (1 - 1 / s'E.toReal) < p := by
      rw [hfr, ENNReal.toReal_ofReal hs'0.le]
      exact hdim
    exact (PaperLib.Sobolev.memLp_besselKernel (zero_lt_one.trans hp)
      (ENNReal.one_le_ofReal.mpr hs'.le) ENNReal.ofReal_ne_top hfin).eLpNorm_lt_top
  have hM_ne_zero : M ≠ 0 := eLpNorm_besselKernel_ne_zero hp hq hsub
  have hMs_ne_zero : M ^ s ≠ 0 := by
    simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and, not_lt]
    exact ⟨fun h ↦ absurd h hM_ne_zero, fun h ↦ absurd h hM_lt_top.ne⟩
  have hMs_ne_top : M ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le hM_lt_top.ne
  let C₁ : ℝ := (μ Ω).toReal * M.toReal ^ s
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg s)
  rw [satisfiesBesselCapacityCond_iff]
  refine ⟨C₁, hC₁_nn, fun E _ hEΩ ↦ ?_⟩
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hcap : 1 ≤ M ^ s * besselCapacity p s E := by
      rw [besselCapacity_def]
      split_ifs with hs_le
      · rw [sInf_image, ENNReal.mul_iInf_of_ne hMs_ne_zero hMs_ne_top, le_iInf_iff]
        intro φ
        rw [ENNReal.mul_iInf_of_ne hMs_ne_zero hMs_ne_top, le_iInf_iff]
        intro hφE
        have h1 := one_le_eLpNorm_besselKernel_mul_toBesselPotentialSpaceCLM hp hq hsub x₀ φ
          (hφE x₀ hx₀)
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ s := (ENNReal.one_rpow s).symm
          _ ≤ (M * ‖SchwartzMap.toBesselPotentialSpaceCLM p sE
                (φ.postcompCLM Complex.ofRealCLM)‖ₑ) ^ s := ENNReal.rpow_le_rpow h1 hs0.le
          _ = M ^ s * ‖SchwartzMap.toBesselPotentialSpaceCLM p sE
                (φ.postcompCLM Complex.ofRealCLM)‖ₑ ^ s :=
              ENNReal.mul_rpow_of_nonneg _ _ hs0.le
      · exact absurd hs.le hs_le
    calc μ E ≤ μ Ω := measure_mono hEΩ
      _ = ENNReal.ofReal (μ Ω).toReal * 1 := by rw [ENNReal.ofReal_toReal hμΩ.ne, mul_one]
      _ ≤ ENNReal.ofReal (μ Ω).toReal * (M ^ s * besselCapacity p s E) :=
          mul_le_mul_of_nonneg_left hcap zero_le
      _ = ENNReal.ofReal C₁ * besselCapacity p s E := by
          rw [← mul_assoc, ← ENNReal.ofReal_toReal hM_lt_top.ne,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs0.le,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

end SubcriticalBessel

/-! ### 2. Subcritical Localized Wolff Testing -/

section SubcriticalWolff

private lemma tsum_rpow_le_of_le_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) ^ θ ≤ ∑' k : ℕ, (f k) ^ θ := by
  have hfin : ∀ s : Finset ℕ, (∑ k ∈ s, f k) ^ θ ≤ ∑ k ∈ s, (f k) ^ θ := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [hθ0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hθ0.le hθ1).trans (add_le_add_right ih _)
  have hsum : ∀ s : Finset ℕ, ∑ k ∈ s, f k ≤ (∑' k : ℕ, (f k) ^ θ) ^ (1 / θ) := fun s ↦ by
    have hle : (∑ k ∈ s, f k) ^ θ ≤ ∑' k : ℕ, (f k) ^ θ :=
      (hfin s).trans (sum_le_tsum s)
    calc ∑ k ∈ s, f k = ((∑ k ∈ s, f k) ^ θ) ^ (1 / θ) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
      _ ≤ (∑' k : ℕ, (f k) ^ θ) ^ (1 / θ) := ENNReal.rpow_le_rpow hle (by positivity)
  have htsum : ∑' k : ℕ, f k ≤ (∑' k : ℕ, (f k) ^ θ) ^ (1 / θ) := by
    rw [tsum_eq_iSup_sum]
    exact iSup_le hsum
  calc (∑' k : ℕ, f k) ^ θ ≤ ((∑' k : ℕ, (f k) ^ θ) ^ (1 / θ)) ^ θ :=
        ENNReal.rpow_le_rpow htsum hθ0.le
    _ = ∑' k : ℕ, (f k) ^ θ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hθ0.ne', ENNReal.rpow_one]

private lemma exists_tsum_rpow_le_weighted {q δ : ℝ} (hq0 : 0 < q) (hδ : 0 < δ) :
    ∃ (ε B : ℝ), 0 ≤ ε ∧ ε * q < δ ∧ 0 ≤ B ∧ ∀ f : ℕ → ℝ≥0∞,
      (∑' k : ℕ, f k) ^ q ≤
        ENNReal.ofReal B * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ))) * f k ^ q := by
  rcases le_or_gt q 1 with hq1 | hq1
  · refine ⟨0, 1, le_rfl, by simpa using hδ, zero_le_one, fun f ↦ ?_⟩
    simpa [ENNReal.ofReal_one, one_mul] using tsum_rpow_le_of_le_one hq0 hq1 f
  · set ε : ℝ := δ / (2 * q)
    have hε : 0 < ε := by positivity
    have hεq : ε * q < δ := by
      have hhalf : ε * q = δ / 2 := by dsimp only [ε]; field_simp [hq0.ne']
      linarith
    set q' : ℝ := q / (q - 1)
    have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
    have hq' : 1 < q' := (one_lt_div hq1_pos).mpr (by linarith)
    have hconj : q'.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq', ?_⟩
      dsimp only [q']
      field_simp [hq0.ne', hq1_pos.ne']
      ring
    set r : ℝ := (2 : ℝ) ^ (-ε * q')
    have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
    have hgeom : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * (k : ℝ))) ^ q') =
        ENNReal.ofReal (1 - r)⁻¹ := by
      have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * (k : ℝ))) ^ q' =
          (ENNReal.ofReal r) ^ k := fun k ↦ by
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
          ← ENNReal.ofReal_pow hr_pos.le]
        congr 1
        rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast r k,
          show r = (2 : ℝ) ^ (-ε * q') from rfl, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      simp_rw [hterm, ENNReal.tsum_geometric]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_pos.le,
        ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_lt1)]
    set B₀ : ℝ≥0∞ := (ENNReal.ofReal (1 - r)⁻¹) ^ (q / q')
    have hB₀_top : B₀ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    refine ⟨ε, B₀.toReal, hε.le, hεq, ENNReal.toReal_nonneg, fun f ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hB₀_top]
    let b : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (-ε * (k : ℝ)))
    let c : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (ε * (k : ℝ))) * f k
    have hbc : ∀ k : ℕ, b k * c k = f k := fun k ↦ by
      dsimp only [b, c]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
        ← Real.rpow_add two_pos, neg_mul, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one,
        one_mul]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ) hconj
      (f := b) (g := c) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    rw [lintegral_count, lintegral_count, lintegral_count] at hhold
    simp_rw [Pi.mul_apply, hbc] at hhold
    dsimp only [b] at hhold
    rw [hgeom] at hhold
    have hc_pow : ∀ k : ℕ, c k ^ q =
        ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ))) * f k ^ q := fun k ↦ by
      dsimp only [c]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _), ← Real.rpow_mul two_pos.le]
      congr 3; ring
    calc (∑' k : ℕ, f k) ^ q
        ≤ (((ENNReal.ofReal (1 - r)⁻¹) ^ (1 / q')) *
            (∑' k : ℕ, c k ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow hhold hq0.le
      _ = B₀ * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ))) * f k ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
          congr 1
          exact tsum_congr hc_pow

private lemma Ioc_eq_iUnion_dyadic {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Ioc (0 : ℝ) R₀ =
      ⋃ k : ℕ, Ioc (R₀ * (2 : ℝ) ^ (-(k + 1 : ℤ))) (R₀ * (2 : ℝ) ^ (-(k : ℤ))) := by
  ext r
  simp only [mem_Ioc, mem_iUnion]
  constructor
  · rintro ⟨hr0, hrR⟩
    have hratio : 1 ≤ R₀ / r := (one_le_div hr0).mpr hrR
    obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow (by positivity : 0 < R₀ / r) one_lt_two
    have hm_nn : 0 ≤ m := by
      have hlt : (1 : ℝ) < (2 : ℝ) ^ (m + 1) := hratio.trans_lt hm2
      by_contra! hm_neg
      have hm1_le : m + 1 ≤ 0 := by omega
      have : (2 : ℝ) ^ (m + 1) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hm1_le
      linarith
    have hk : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
    refine ⟨m.toNat, ?_, ?_⟩
    · rw [hk, show -(m + 1 : ℤ) = -m + (-1 : ℤ) by ring, zpow_add₀ two_ne_zero, zpow_neg_one]
      have hdiv : R₀ < (2 : ℝ) ^ (m + 1) * r := (div_lt_iff₀ hr0).mp hm2
      rw [zpow_add_one₀ two_ne_zero] at hdiv
      have hpos : 0 < (2 : ℝ) ^ m := by positivity
      calc R₀ * ((2 : ℝ) ^ (-m) * (2 : ℝ)⁻¹)
          = R₀ / ((2 : ℝ) ^ m * 2) := by rw [zpow_neg]; ring
        _ < r := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    · rw [hk, zpow_neg]
      have hle : (2 : ℝ) ^ m * r ≤ R₀ := (le_div_iff₀ hr0).mp hm1
      rw [mul_comm] at hle
      exact (le_mul_inv_iff₀ (by positivity)).mpr hle
  · rintro ⟨k, hk1, hk2⟩
    have hpos : 0 < R₀ * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
    refine ⟨hpos.trans hk1, hk2.trans ?_⟩
    have hle : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    nlinarith

private lemma truncatedWolffPotential_le_tsum_dyadic {N : ℕ} {p R₀ : ℝ} (hp : 1 < p)
    (hR₀ : 0 < R₀) (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R₀ x ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) *
        ∑' k : ℕ,
          (ν (Metric.ball x (R₀ * (2 : ℝ) ^ (-(k : ℤ)))) *
            ENNReal.ofReal ((R₀ * (2 : ℝ) ^ (-(k : ℤ))) ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
  set Cpow : ℝ := max 1 ((2 : ℝ) ^ ((N : ℝ) - p))
  have hCpow_pos : 0 < Cpow := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ : 0 < 1 / (p - 1) := div_pos one_pos hp1
  rw [TauCeti.truncatedWolffPotential_def, Ioc_eq_iUnion_dyadic hR₀]
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  set tk : ℝ := R₀ * (2 : ℝ) ^ (-(k : ℤ))
  have htk : 0 < tk := by positivity
  have hhalf : R₀ * (2 : ℝ) ^ (-(k + 1 : ℤ)) = tk / 2 := by
    dsimp only [tk]
    rw [show -((k : ℤ) + 1) = -(k : ℤ) + (-1 : ℤ) by ring, zpow_add₀ two_ne_zero, zpow_neg_one]
    ring
  rw [hhalf]
  have hpt : ∀ r ∈ Ioc (tk / 2) tk,
      TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r ≤
        ENNReal.ofReal (Cpow ^ (1 / (p - 1))) *
          (ν (Metric.ball x tk) * ENNReal.ofReal (tk ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) *
          (ENNReal.ofReal (tk / 2))⁻¹ := fun r hr ↦ by
    have hr_pos : 0 < r := (half_pos htk).trans hr.1
    have hball : ν (Metric.ball x r) ≤ ν (Metric.ball x tk) :=
      measure_mono (Metric.ball_subset_ball hr.2)
    have hrpow : r ^ (1 * p - (N : ℝ)) ≤ Cpow * tk ^ (p - (N : ℝ)) := by
      rw [one_mul]
      rcases le_or_gt (p - (N : ℝ)) 0 with hneg | hpos
      · calc r ^ (p - (N : ℝ)) ≤ (tk / 2) ^ (p - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos htk) hr.1.le hneg
          _ = (2 : ℝ) ^ ((N : ℝ) - p) * tk ^ (p - (N : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow htk.le (by positivity),
                ← Real.rpow_neg_one, ← Real.rpow_mul two_pos.le]
              ring_nf
          _ ≤ Cpow * tk ^ (p - (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg htk.le _)
      · calc r ^ (p - (N : ℝ)) ≤ tk ^ (p - (N : ℝ)) :=
              Real.rpow_le_rpow hr_pos.le hr.2 hpos.le
          _ = 1 * tk ^ (p - (N : ℝ)) := (one_mul _).symm
          _ ≤ Cpow * tk ^ (p - (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg htk.le _)
    have hinv : (ENNReal.ofReal r)⁻¹ ≤ (ENNReal.ofReal (tk / 2))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hr.1.le)
    rw [TauCeti.wolffIntegrand_def, div_eq_mul_inv]
    calc (ν (Metric.ball x r) * ENNReal.ofReal (r ^ (1 * p - (N : ℝ)))) ^ (1 / (p - 1)) *
            (ENNReal.ofReal r)⁻¹
        ≤ (ν (Metric.ball x tk) * ENNReal.ofReal (Cpow * tk ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) *
            (ENNReal.ofReal (tk / 2))⁻¹ := by
          gcongr
      _ = ENNReal.ofReal (Cpow ^ (1 / (p - 1))) *
            (ν (Metric.ball x tk) * ENNReal.ofReal (tk ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) *
            (ENNReal.ofReal (tk / 2))⁻¹ := by
          rw [ENNReal.ofReal_mul hCpow_pos.le, mul_left_comm,
            ENNReal.mul_rpow_of_nonneg _ _ hβ.le,
            ENNReal.ofReal_rpow_of_pos hCpow_pos]
  calc ∫⁻ r in Ioc (tk / 2) tk, TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r
      ≤ ∫⁻ _ in Ioc (tk / 2) tk,
          ENNReal.ofReal (Cpow ^ (1 / (p - 1))) *
            (ν (Metric.ball x tk) * ENNReal.ofReal (tk ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) *
            (ENNReal.ofReal (tk / 2))⁻¹ := setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (Cpow ^ (1 / (p - 1))) *
          (ν (Metric.ball x tk) * ENNReal.ofReal (tk ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) *
          ((ENNReal.ofReal (tk / 2))⁻¹ * volume (Ioc (tk / 2) tk)) := by
        rw [setLIntegral_const, mul_assoc]
    _ = ENNReal.ofReal (Cpow ^ (1 / (p - 1))) *
          (ν (Metric.ball x tk) * ENNReal.ofReal (tk ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
        rw [Real.volume_Ioc, show tk - tk / 2 = tk / 2 by ring,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (half_pos htk)).ne' ENNReal.ofReal_ne_top,
          mul_one]

private lemma lintegral_measure_ball_eq {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) [SFinite ν] :
    Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ν (Metric.ball x t)) ∧
      ∫⁻ x : EuclideanSpace ℝ (Fin N), ν (Metric.ball x t) =
        ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) * t ^ N) *
          ν univ := by
  set E := EuclideanSpace ℝ (Fin N)
  set S : Set (E × E) := {z : E × E | dist z.1 z.2 < t}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  let F : E → E → ℝ≥0∞ := fun x y ↦ S.indicator 1 (x, y)
  have hF_meas : Measurable (Function.uncurry F) := measurable_const.indicator hS
  have hball_eq : ∀ x : E, ν (Metric.ball x t) = ∫⁻ y : E, F x y ∂ν := fun x ↦ by
    have hset : (fun y : E ↦ F x y) = (Metric.ball x t).indicator 1 := by
      ext y
      by_cases hy : y ∈ Metric.ball x t
      · have hy' : (x, y) ∈ S := by simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [F, hy, hy']
      · have hy' : (x, y) ∉ S := by simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [F, hy, hy']
    rw [hset, lintegral_indicator_one measurableSet_ball]
  have hmeas : Measurable (fun x : E ↦ ν (Metric.ball x t)) := by
    simp_rw [hball_eq]
    exact hF_meas.lintegral_prod_right
  have hint : ∫⁻ x : E, ν (Metric.ball x t) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) * t ^ N) * ν univ := by
    simp_rw [hball_eq]
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hinner : ∀ y : E,
        ∫⁻ x : E, F x y = ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) * t ^ N) := by
      intro y
      have hset : (fun x : E ↦ F x y) = (Metric.ball y t).indicator 1 := by
        ext x
        by_cases hx : x ∈ Metric.ball y t
        · have hx' : (x, y) ∈ S := by simpa [S, Metric.mem_ball] using hx
          simp [F, hx, hx']
        · have hx' : (x, y) ∉ S := by simpa [S, Metric.mem_ball] using hx
          simp [F, hx, hx']
      have : Nontrivial E :=
        ⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1,
          fun h ↦ by simpa using congrArg (· ⟨0, NeZero.pos N⟩) h⟩
      have hd : Module.finrank ℝ E = N := by simp [E]
      rw [hset, lintegral_indicator_one measurableSet_ball, Measure.addHaar_ball volume y ht, hd,
        ← ofReal_measureReal (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne,
        ← ENNReal.ofReal_mul (pow_nonneg ht N), mul_comm]
    simp_rw [hinner]
    rw [lintegral_const]
  exact ⟨hmeas, hint⟩

private lemma tsum_dyadic_subcritical_eq {R₀ δ ε q : ℝ} (hR₀ : 0 < R₀) (hεq : ε * q < δ) :
    (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ)) *
        (R₀ * (2 : ℝ) ^ (-(k : ℤ))) ^ δ)) =
      ENNReal.ofReal (R₀ ^ δ * (1 - (2 : ℝ) ^ (-(δ - ε * q)))⁻¹) := by
  set r : ℝ := (2 : ℝ) ^ (-(δ - ε * q))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hεq))
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ)) * (R₀ * (2 : ℝ) ^ (-(k : ℤ))) ^ δ) =
        ENNReal.ofReal (R₀ ^ δ) * (ENNReal.ofReal r) ^ k := fun k ↦ by
    rw [show (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k : ℝ)) by rw [← Real.rpow_intCast]; norm_cast,
      Real.mul_rpow hR₀.le (Real.rpow_nonneg two_pos.le _), ← Real.rpow_mul two_pos.le,
      mul_left_comm, ← Real.rpow_add two_pos,
      ENNReal.ofReal_mul (Real.rpow_nonneg hR₀.le _), ← ENNReal.ofReal_pow hr_pos.le]
    congr 2
    rw [← Real.rpow_natCast r k, show r = (2 : ℝ) ^ (-(δ - ε * q)) from rfl,
      ← Real.rpow_mul two_pos.le]
    congr 1; ring
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_pos.le,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_lt1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR₀.le _)]

private lemma wolffTesting_pointwise_bound {N : ℕ} {p q R₀ ε B : ℝ} (hp : 1 < p) (hq : p - 1 < q)
    (hR₀ : 0 < R₀) {M : ℝ≥0∞} {ν : Measure (EuclideanSpace ℝ (Fin N))} (hν_le : ν univ ≤ M)
    [IsFiniteMeasure ν]
    (hweight : ∀ f : ℕ → ℝ≥0∞, (∑' k : ℕ, f k) ^ q ≤
      ENNReal.ofReal B * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ))) * f k ^ q)
    (x : EuclideanSpace ℝ (Fin N)) :
    (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R₀ x) ^ q ≤
      ENNReal.ofReal ((max 1 ((2 : ℝ) ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) ^ q * B) *
        M ^ (q / (p - 1) - 1) *
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ)) *
          (R₀ * (2 : ℝ) ^ (-(k : ℤ))) ^ (q / (p - 1) * (p - (N : ℝ)))) *
          ν (Metric.ball x (R₀ * (2 : ℝ) ^ (-(k : ℤ)))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := hp1.trans hq
  let γ : ℝ := q / (p - 1)
  have hγ1 : 1 < γ := (one_lt_div hp1).mpr hq
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  let Cpow : ℝ := max 1 ((2 : ℝ) ^ ((N : ℝ) - p))
  have hCpow_pos : 0 < Cpow := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A : ℝ := Cpow ^ (1 / (p - 1))
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hCpow_pos.le _
  let tk : ℕ → ℝ := fun k ↦ R₀ * (2 : ℝ) ^ (-(k : ℤ))
  have htk_pos : ∀ k : ℕ, 0 < tk k := fun k ↦ by dsimp only [tk]; positivity
  let a : ℕ → ℝ≥0∞ := fun k ↦
    (ν (Metric.ball x (tk k)) * ENNReal.ofReal ((tk k) ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
  have ha_pow : ∀ k : ℕ,
      a k ^ q = (ν (Metric.ball x (tk k))) ^ γ * ENNReal.ofReal ((tk k) ^ (γ * (p - (N : ℝ)))) :=
    fun k ↦ by
      dsimp only [a]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hp1.le),
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (htk_pos k) _),
        ← Real.rpow_mul (htk_pos k).le]
      congr 2 <;> [ (dsimp only [γ]; ring); (congr 1; dsimp only [γ]; ring) ]
  have hν_rpow : ∀ k : ℕ,
      (ν (Metric.ball x (tk k))) ^ γ ≤ M ^ (γ - 1) * ν (Metric.ball x (tk k)) := fun k ↦ by
    by_cases h0 : ν (Metric.ball x (tk k)) = 0
    · rw [h0, ENNReal.zero_rpow_of_pos hγ_pos, mul_zero]
    have hlt_top : ν (Metric.ball x (tk k)) ≠ ⊤ := measure_ne_top ν _
    have hle_M : ν (Metric.ball x (tk k)) ≤ M := (measure_mono (subset_univ _)).trans hν_le
    calc (ν (Metric.ball x (tk k))) ^ γ
        = (ν (Metric.ball x (tk k))) ^ (γ - 1 + 1) := by congr 1; ring
      _ = (ν (Metric.ball x (tk k))) ^ (γ - 1) * (ν (Metric.ball x (tk k))) ^ (1 : ℝ) :=
          ENNReal.rpow_add _ _ h0 hlt_top
      _ = (ν (Metric.ball x (tk k))) ^ (γ - 1) * ν (Metric.ball x (tk k)) := by
          rw [ENNReal.rpow_one]
      _ ≤ M ^ (γ - 1) * ν (Metric.ball x (tk k)) := by gcongr
  have hW_q : (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R₀ x) ^ q ≤
      ENNReal.ofReal (A ^ q) * (∑' k : ℕ, a k) ^ q := by
    calc (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R₀ x) ^ q
        ≤ (ENNReal.ofReal A * ∑' k : ℕ, a k) ^ q :=
          ENNReal.rpow_le_rpow (truncatedWolffPotential_le_tsum_dyadic hp hR₀ ν x) hq0.le
      _ = ENNReal.ofReal (A ^ q) * (∑' k : ℕ, a k) ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg hA_nn hq0.le]
  calc (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R₀ x) ^ q
      ≤ ENNReal.ofReal (A ^ q) * (∑' k : ℕ, a k) ^ q := hW_q
    _ ≤ ENNReal.ofReal (A ^ q) * (ENNReal.ofReal B *
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ))) * a k ^ q) :=
        mul_le_mul_of_nonneg_left (hweight a) zero_le
    _ = ENNReal.ofReal (A ^ q * B) *
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ))) *
            ((ν (Metric.ball x (tk k))) ^ γ * ENNReal.ofReal ((tk k) ^ (γ * (p - (N : ℝ))))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA_nn q)]
        simp_rw [ha_pow]
    _ ≤ ENNReal.ofReal (A ^ q * B) *
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ))) *
            ((M ^ (γ - 1) * ν (Metric.ball x (tk k))) *
              ENNReal.ofReal ((tk k) ^ (γ * (p - (N : ℝ))))) := by
        gcongr with k; exact hν_rpow k
    _ = ENNReal.ofReal (A ^ q * B) * M ^ (γ - 1) *
          ∑' k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ)) * (tk k) ^ (γ * (p - (N : ℝ)))) *
              ν (Metric.ball x (tk k)) := by
        rw [mul_assoc (ENNReal.ofReal (A ^ q * B))]; congr 1
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
        ring

/-- In the subcritical regime $((N - p) q < N (p - 1)$ with $1 < p$ and $p - 1 < q)$, any finite
Borel measure $\mu$ on $\Omega \subseteq \mathbb{R}^N$ satisfies `SatisfiesWolffTestingCond`. -/
theorem satisfiesWolffTestingCond_of_subcritical {N : ℕ} {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) (hq : p - 1 < q) (hsub : ((N : ℝ) - p) * q < (N : ℝ) * (p - 1))
    (hμΩ : μ Ω < ⊤) :
    SatisfiesWolffTestingCond p q Ω μ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := hp1.trans hq
  rw [satisfiesWolffTestingCond_iff]
  by_cases hdiam0 : Metric.diam Ω = 0
  · refine ⟨0, le_rfl, fun x₀ r _ ↦ ?_⟩
    simp [hdiam0, TauCeti.truncatedWolffPotential_of_nonpos, ENNReal.zero_rpow_of_pos hq0]
  have hdiam_pos : 0 < Metric.diam Ω :=
    lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hdiam0)
  have hN_ne : N ≠ 0 := by
    rintro rfl
    exact hdiam0 (Metric.diam_subsingleton Set.subsingleton_of_subsingleton)
  have : NeZero N := ⟨hN_ne⟩
  let E_sp := EuclideanSpace ℝ (Fin N)
  let R₀ : ℝ := 2 * Metric.diam Ω
  have hR₀ : 0 < R₀ := mul_pos two_pos hdiam_pos
  let γ : ℝ := q / (p - 1)
  have hγ1 : 1 < γ := (one_lt_div hp1).mpr hq
  let δ : ℝ := (N : ℝ) + γ * (p - (N : ℝ))
  have hδ : 0 < δ := by
    have hnum : 0 < (N : ℝ) * (p - 1) - ((N : ℝ) - p) * q := sub_pos.mpr hsub
    have heq : δ = ((N : ℝ) * (p - 1) - ((N : ℝ) - p) * q) / (p - 1) := by
      dsimp only [δ, γ]; field_simp [hp1.ne']; ring
    exact heq ▸ div_pos hnum hp1
  obtain ⟨ε, B, _, hεq, hB, hweight⟩ := exists_tsum_rpow_le_weighted hq0 hδ
  let A : ℝ := (max 1 ((2 : ℝ) ^ ((N : ℝ) - p))) ^ (1 / (p - 1))
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  let v₁ : ℝ := volume.real (Metric.ball (0 : E_sp) 1)
  have hv₁ : 0 ≤ v₁ := ENNReal.toReal_nonneg
  let geom : ℝ := R₀ ^ δ * (1 - (2 : ℝ) ^ (-(δ - ε * q)))⁻¹
  have hgeom_nn : 0 ≤ geom :=
    mul_nonneg (Real.rpow_nonneg hR₀.le _)
      (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.mpr (sub_nonneg.mpr hεq.le)))))
  let C₂ : ℝ := A ^ q * B * (μ Ω).toReal ^ (γ - 1) * v₁ * geom
  have hC₂_nn : 0 ≤ C₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA_nn q) hB)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hv₁) hgeom_nn
  refine ⟨C₂, hC₂_nn, fun x₀ r _ ↦ ?_⟩
  let ν : Measure E_sp := μ.restrict (Metric.ball x₀ r ∩ Ω)
  have hν_le : ν univ ≤ μ Ω := by
    rw [Measure.restrict_apply_univ]
    exact measure_mono inter_subset_right
  have : IsFiniteMeasure ν := ⟨hν_le.trans_lt hμΩ⟩
  let tk : ℕ → ℝ := fun k ↦ R₀ * (2 : ℝ) ^ (-(k : ℤ))
  have htk_pos : ∀ k : ℕ, 0 < tk k := fun k ↦ by dsimp only [tk]; positivity
  have hball_res : ∀ k : ℕ,
      Measurable (fun x : E_sp ↦ ν (Metric.ball x (tk k))) ∧
        ∫⁻ x : E_sp, ν (Metric.ball x (tk k)) =
          ENNReal.ofReal (v₁ * (tk k) ^ N) * ν univ := fun k ↦
    lintegral_measure_ball_eq (htk_pos k).le ν
  let c_k : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ)) * (tk k) ^ (γ * (p - (N : ℝ))))
  have hlint_swap :
      ∫⁻ x : E_sp, ENNReal.ofReal (A ^ q * B) * (μ Ω) ^ (γ - 1) *
          ∑' k : ℕ, c_k k * ν (Metric.ball x (tk k)) =
        ENNReal.ofReal (A ^ q * B) * (μ Ω) ^ (γ - 1) *
          ∑' k : ℕ, c_k k * ∫⁻ x : E_sp, ν (Metric.ball x (tk k)) := by
    have hm : ∀ k : ℕ, Measurable fun x : E_sp ↦ c_k k * ν (Metric.ball x (tk k)) := fun k ↦
      measurable_const.mul (hball_res k).1
    rw [lintegral_const_mul _ (Measurable.tsum hm), lintegral_tsum fun k ↦ (hm k).aemeasurable]
    congr 1; exact tsum_congr fun k ↦ lintegral_const_mul _ (hball_res k).1
  calc ∫⁻ x in Metric.ball x₀ r, (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R₀ x) ^ q
      ≤ ∫⁻ x : E_sp, (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R₀ x) ^ q :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x : E_sp, ENNReal.ofReal (A ^ q * B) * (μ Ω) ^ (γ - 1) *
          ∑' k : ℕ, c_k k * ν (Metric.ball x (tk k)) :=
        lintegral_mono (wolffTesting_pointwise_bound hp hq hR₀ hν_le hweight)
    _ = ENNReal.ofReal (A ^ q * B) * (μ Ω) ^ (γ - 1) *
          ∑' k : ℕ, c_k k * ∫⁻ x : E_sp, ν (Metric.ball x (tk k)) := hlint_swap
    _ = ENNReal.ofReal (A ^ q * B) * (μ Ω) ^ (γ - 1) *
          (ENNReal.ofReal v₁ *
            (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ε * q * (k : ℝ)) * (tk k) ^ δ)) * ν univ) := by
        congr 1; rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun k ↦ ?_
        rw [(hball_res k).2, ← mul_assoc]; congr 1; dsimp only [c_k]
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg two_pos.le _)
            (Real.rpow_nonneg (htk_pos k).le _)), ← ENNReal.ofReal_mul hv₁]
        congr 1
        rw [← Real.rpow_natCast (tk k) N, show δ = (N : ℝ) + γ * (p - (N : ℝ)) by rfl,
          Real.rpow_add (htk_pos k)]
        ring
    _ = ENNReal.ofReal C₂ * μ (Metric.ball x₀ r ∩ Ω) := by
        rw [tsum_dyadic_subcritical_eq hR₀ hεq, ← Measure.restrict_apply_univ (μ := μ)
          (s := Metric.ball x₀ r ∩ Ω), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_toReal hμΩ.ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hγ1.le),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hA_nn q) hB),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA_nn q) hB)
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA_nn q) hB)
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hv₁)]

end SubcriticalWolff

/-! ### 3. Subcritical Dirac Witnesses on $\mathbb{R}^3$ -/

section SubcriticalWitnesses

/-- The unit Dirac mass $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ satisfies Bessel capacity
domination in the subcritical regime $(p, q) = (2, 2)$. -/
theorem satisfiesBesselCapacityCond_dirac_subcritical :
    SatisfiesBesselCapacityCond (N := 3) 2 2
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (Measure.dirac 0) :=
  satisfiesBesselCapacityCond_of_subcritical (by norm_num) (by norm_num) (by norm_num) (by simp)

/-- The unit Dirac mass $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ satisfies localized Wolff
testing in the subcritical regime $(p, q) = (2, 2)$. -/
theorem satisfiesWolffTestingCond_dirac_subcritical :
    SatisfiesWolffTestingCond (N := 3) 2 2
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (Measure.dirac 0) :=
  satisfiesWolffTestingCond_of_subcritical (by norm_num) (by norm_num) (by norm_num) (by simp)

end SubcriticalWitnesses

end TauCeti.PDE
