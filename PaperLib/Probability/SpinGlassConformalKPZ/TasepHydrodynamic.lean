module

public import PaperLib.Probability.SpinGlassConformalKPZ.BurgersHopfLax
public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
import PaperLib.Probability.SpinGlassConformalKPZ.TasepBoxCoupling
import PaperLib.Probability.SpinGlassConformalKPZ.TasepStepDuality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.Compact

/-!
# Rost–Liggett–Rezakhanlou Hydrodynamic Limit of TASEP

Variational hydrodynamic limit for any family of full-line TASEP processes $(\eta^\varepsilon)$
whose initial empirical pairings converge in probability to
$\rho_0 \in L^\infty(\mathbb{R}; [0, 1])$.

## Main declarations

* `ProbabilityTheory.tendstoInMeasure_tasepEmpiricalPairing_burgersHopfLaxDensity`: for every
  measurable $\rho_0 : \mathbb{R} \to [0, 1]$, every family of TASEP processes with initial
  macroscopic profile $\rho_0$, every $t > 0$, and every $\varphi \in C_c(\mathbb{R})$, the
  Euler-rescaled empirical pairing at time $t / \varepsilon$ converges in probability to
  $\int_{\mathbb{R}} \varphi(u)\,\rho(t, u)\,du$, where $\rho$ is the Hopf–Lax Burgers density.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Kernel Scaling, Discrete Height Telescoping, and Boundary Error -/

section HydrodynamicPrelims

private lemma burgersHopfLaxKernel_scale {t w ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    burgersHopfLaxKernel (t / ε) (w / ε) = burgersHopfLaxKernel t w / ε := by
  have htε : 0 < t / ε := div_pos ht hε
  by_cases h1 : w ≤ -t
  · have h1' : w / ε ≤ -(t / ε) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right h1 hε.le
    rw [burgersHopfLaxKernel_of_le_neg ht h1, burgersHopfLaxKernel_of_le_neg htε h1']
  · push Not at h1
    by_cases h2 : w ≤ t
    · have h1' : -(t / ε) ≤ w / ε := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right h1.le hε.le
      have h2' : w / ε ≤ t / ε := div_le_div_of_nonneg_right h2 hε.le
      rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨h1.le, h2⟩,
        burgersHopfLaxKernel_of_mem_Icc htε ⟨h1', h2'⟩]
      field_simp [ht.ne', hε.ne']
    · push Not at h2
      have h2' : t / ε ≤ w / ε := div_le_div_of_nonneg_right h2.le hε.le
      rw [burgersHopfLaxKernel_of_ge ht h2.le, burgersHopfLaxKernel_of_ge htε h2', zero_div]

private lemma abs_burgersHopfLaxKernel_sub_le {t : ℝ} (ht : 0 < t) (w₁ w₂ : ℝ) :
    |burgersHopfLaxKernel t w₂ - burgersHopfLaxKernel t w₁| ≤ |w₂ - w₁| := by
  rcases le_total w₁ w₂ with h | h
  · have hb := burgersHopfLaxKernel_nonneg_sub ht h
    rw [abs_of_nonneg hb.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hb.2
  · have hb := burgersHopfLaxKernel_nonneg_sub ht h
    rw [← abs_neg, neg_sub, abs_of_nonneg hb.1, ← abs_neg (w₂ - w₁), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hb.2

private lemma boxHeight_sub_eq_sum_restrictBox {N : ℕ} {ξ : ℤ → ℕ} (hξ : IsExclusionConfig ξ)
    {p q : ℤ} (hpL : -(N : ℤ) - 1 ≤ p) (hpq : p ≤ q) (hqR : q ≤ (N : ℤ)) :
    boxHeight N (restrictBox N ξ) q - boxHeight N (restrictBox N ξ) p =
      ∑ x ∈ Finset.Ioc p q, (ξ x : ℤ) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hpq)
  have hq : q = p + (d : ℤ) := by omega
  subst hq
  clear hpq hd
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : p + ((d + 1 : ℕ) : ℤ) = p + (d : ℤ) + 1 := by push_cast; ring
      have hprev := ih (by omega)
      have hstep := boxHeight_step_eq N (restrictBox N ξ) (x := p + (d : ℤ) + 1)
        (by omega) (by omega)
      have h2 : p + (d : ℤ) + 1 - 1 = p + (d : ℤ) := by ring
      rw [h2] at hstep
      have hIoc : Finset.Ioc p (p + (d : ℤ) + 1) =
          insert (p + (d : ℤ) + 1) (Finset.Ioc p (p + (d : ℤ))) := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : p + (d : ℤ) + 1 ∉ Finset.Ioc p (p + (d : ℤ)) := by
        simp only [Finset.mem_Ioc]; omega
      rw [h1, hIoc, Finset.sum_insert hnot]
      have hval : (if restrictBox N ξ ⟨(p + (d : ℤ) + 1 + (N : ℤ)).toNat, by omega⟩ = true
          then (1 : ℤ) else 0) = (ξ (p + (d : ℤ) + 1) : ℤ) := by
        rw [restrictBox_def]
        have hidx : (((p + (d : ℤ) + 1 + (N : ℤ)).toNat : ℕ) : ℤ) - (N : ℤ) =
            p + (d : ℤ) + 1 := by omega
        rw [hidx]
        rcases (isExclusionConfig_iff _).mp hξ (p + (d : ℤ) + 1) with h | h <;> simp [h]
      linarith

private lemma boxHeight_sub_congr {N R : ℕ} {σ τ : BoxConfig N}
    (h : ∀ j : Fin (2 * N + 1), Int.natAbs ((j.val : ℤ) - (N : ℤ)) ≤ R → σ j = τ j)
    {p q : ℤ} (hpL : -(R : ℤ) ≤ p) (hpq : p ≤ q) (hqR : q ≤ (R : ℤ)) (hRN : R ≤ N) :
    boxHeight N σ q - boxHeight N σ p = boxHeight N τ q - boxHeight N τ p := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hpq)
  have hq : q = p + (d : ℤ) := by omega
  subst hq
  clear hpq hd
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : p + ((d + 1 : ℕ) : ℤ) = p + (d : ℤ) + 1 := by push_cast; ring
      have hprev := ih (by omega)
      have hstepσ := boxHeight_step_eq N σ (x := p + (d : ℤ) + 1) (by omega) (by omega)
      have hstepτ := boxHeight_step_eq N τ (x := p + (d : ℤ) + 1) (by omega) (by omega)
      have h2 : p + (d : ℤ) + 1 - 1 = p + (d : ℤ) := by ring
      rw [h2] at hstepσ hstepτ
      have hcoord : σ ⟨(p + (d : ℤ) + 1 + (N : ℤ)).toNat, by omega⟩ =
          τ ⟨(p + (d : ℤ) + 1 + (N : ℤ)).toNat, by omega⟩ :=
        h ⟨(p + (d : ℤ) + 1 + (N : ℤ)).toNat, by omega⟩ (by dsimp only; omega)
      rw [hcoord] at hstepσ
      rw [h1]
      linarith

private lemma aemeasurable_restrictBox' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℝ → Ω → ℤ → ℕ} (hη : IsTASEPProcess μ η) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (fun ω ↦ restrictBox N (η t ω)) μ := by
  refine AEMeasurable.of_eval fun j ↦ ?_
  exact (measurable_of_countable (fun n : ℕ ↦ decide (n = 1))).comp_aemeasurable
    (hη.2.2.1 t ht ((j.val : ℤ) - (N : ℤ)))

private lemma integrable_comp_restrictBox' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℝ → Ω → ℤ → ℕ} (hη : IsTASEPProcess μ η) (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (G : BoxConfig N → ℝ) :
    Integrable (fun ω ↦ G (restrictBox N (η t ω))) μ := by
  have _ : IsProbabilityMeasure μ := hη.1
  let B : ℝ := ∑ σ : BoxConfig N, |G σ|
  refine Integrable.of_bound
    ((measurable_of_finite G).comp_aemeasurable
      (aemeasurable_restrictBox' hη N ht)).aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun σ ↦ |G σ|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

private lemma integral_restrictBox_ite_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {η : ℝ → Ω → ℤ → ℕ} (hη : IsTASEPProcess μ η) (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (p : BoxConfig N → Prop) [DecidablePred p] :
    (∫ ω, (if p (restrictBox N (η t ω)) then (1 : ℝ) else 0) ∂μ) =
      μ.real {ω | p (restrictBox N (η t ω))} := by
  have hS : MeasurableSet {σ : BoxConfig N | p σ} := (Set.toFinite _).measurableSet
  have hA : NullMeasurableSet {ω | p (restrictBox N (η t ω))} μ :=
    (aemeasurable_restrictBox' hη N ht).nullMeasurableSet_preimage hS
  obtain ⟨B, hBm, hAB⟩ := hA
  have hfun : (fun ω ↦ if p (restrictBox N (η t ω)) then (1 : ℝ) else 0) =
      ({ω | p (restrictBox N (η t ω))}).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h : p (restrictBox N (η t ω))
    · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ {ω | p (restrictBox N (η t ω))} from h),
        Pi.one_apply]
    · rw [ite_eq_right h,
        Set.indicator_of_notMem (show ω ∉ {ω | p (restrictBox N (η t ω))} from h)]
  have hae : ({ω | p (restrictBox N (η t ω))}).indicator (1 : Ω → ℝ) =ᵐ[μ]
      B.indicator (1 : Ω → ℝ) := by
    filter_upwards [hAB] with ω hω
    by_cases h : ω ∈ B
    · have h' : ω ∈ {ω | p (restrictBox N (η t ω))} := by simpa [hω] using h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : ω ∉ {ω | p (restrictBox N (η t ω))} := by simpa [hω] using h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [hfun, integral_congr_ae hae, integral_indicator_one hBm, measureReal_congr hAB.symm]

private lemma integral_le_add_measureReal_compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_le1 : ∀ ω, g ω ≤ 1) {c : ℝ} (hc : 0 ≤ c) (A : Set Ω) (hgA : ∀ ω ∈ A, g ω ≤ c) :
    ∫ ω, g ω ∂μ ≤ c + μ.real Aᶜ := by
  let B : Set Ω := toMeasurable μ Aᶜ
  have hBm : MeasurableSet B := measurableSet_toMeasurable μ Aᶜ
  have hB_int : Integrable (fun ω ↦ c + B.indicator (1 : Ω → ℝ) ω) μ :=
    (integrable_const c).add ((integrable_const (1 : ℝ)).indicator hBm)
  have hpt : ∀ ω, g ω ≤ c + B.indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · have hnn : 0 ≤ B.indicator (1 : Ω → ℝ) ω :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
      linarith [hgA ω hω]
    · have hmem : ω ∈ B := subset_toMeasurable μ Aᶜ hω
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      linarith [hg_le1 ω]
  calc
    ∫ ω, g ω ∂μ ≤ ∫ ω, (c + B.indicator (1 : Ω → ℝ) ω) ∂μ :=
      integral_mono hg_int hB_int hpt
    _ = (∫ _ : Ω, c ∂μ) + ∫ ω, B.indicator (1 : Ω → ℝ) ω ∂μ :=
      integral_add (integrable_const c) ((integrable_const (1 : ℝ)).indicator hBm)
    _ = c + μ.real B := by
      rw [integral_const, probReal_univ, one_smul, integral_indicator_one hBm]
    _ = c + μ.real Aᶜ := by
      rw [Measure.real, Measure.real, measure_toMeasurable]

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma nat_sq_le_two_pow (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hpow : (2 : ℝ) ^ (k + 3 + 2) = 2 * 2 ^ (k + 2 + 2) := by
          rw [show k + 3 + 2 = (k + 2 + 2) + 1 by omega, pow_succ]; ring
        push_cast at ih ⊢
        nlinarith

private lemma boundary_error_le {T : ℝ} (hT : 0 < T) {N R : ℕ}
    (hNR : 4 * T ≤ ((N - R : ℕ) : ℝ)) :
    2 * 1 * T * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R) ≤ 8 * Real.exp 2 / T := by
  set k : ℕ := ⌊T⌋₊
  have hk_le : (k : ℝ) ≤ T := Nat.floor_le hT.le
  have hk_gt : T < (k : ℝ) + 1 := Nat.lt_floor_add_one T
  have h4k : 4 * k ≤ N - R := by
    have : (4 * k : ℝ) ≤ ((N - R : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hexp2_lt8 : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hexp_le : Real.exp (2 * T) ≤ Real.exp 2 * (Real.exp 2) ^ k := by
    have h1 : Real.exp (2 * T) ≤ Real.exp (2 + (k : ℝ) * 2) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_nat_mul] at h1
    exact h1
  have hpow_le : (1 / 2 : ℝ) ^ (N - R) ≤ (1 / 16 : ℝ) ^ k := by
    have h1 : (1 / 2 : ℝ) ^ (N - R) ≤ (1 / 2 : ℝ) ^ (4 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h4k
    have h2 : (1 / 2 : ℝ) ^ (4 * k) = (1 / 16 : ℝ) ^ k := by
      rw [pow_mul]; norm_num
    linarith
  have hratio_le : (Real.exp 2) ^ k * (1 / 16 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hsq : ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ 4 / ((k : ℝ) + 1) := by
    have h1 := nat_sq_le_two_pow k
    have h2 : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by
      rw [pow_add]; norm_num; ring
    rw [h2] at h1
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) * (2 : ℝ) ^ k := by positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hinv : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [hinv]
    have hmul : ((k : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ * ((k : ℝ) + 1) =
        ((k : ℝ) + 1) ^ 2 / (2 : ℝ) ^ k := by ring
    rw [hmul, div_le_iff₀ (by positivity)]
    linarith
  have hdiv : 4 / ((k : ℝ) + 1) ≤ 4 / T :=
    div_le_div_of_nonneg_left (by norm_num) hT hk_gt.le
  calc
    2 * 1 * T * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R)
        ≤ 2 * ((k : ℝ) + 1) * (Real.exp 2 * (Real.exp 2) ^ k) * (1 / 16 : ℝ) ^ k := by
          have h1 : 2 * 1 * T ≤ 2 * ((k : ℝ) + 1) := by linarith
          have h2 : 2 * 1 * T * Real.exp (2 * T) ≤
              2 * ((k : ℝ) + 1) * (Real.exp 2 * (Real.exp 2) ^ k) :=
            mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
          exact mul_le_mul h2 hpow_le (by positivity) (by positivity)
    _ = 2 * Real.exp 2 * (((k : ℝ) + 1) * ((Real.exp 2) ^ k * (1 / 16 : ℝ) ^ k)) := by ring
    _ ≤ 2 * Real.exp 2 * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
          gcongr
    _ ≤ 2 * Real.exp 2 * (4 / T) := by
          gcongr; exact hsq.trans hdiv
    _ = 8 * Real.exp 2 / T := by ring

end HydrodynamicPrelims

/-! ### 2. Trapezoid Sandwich & Initial Height Convergence -/

section InitialProfileTrapezoid

/-- Rescaled particle count in the half-open macroscopic interval `(a, b]`. -/
private noncomputable def intervalCount (ε a b : ℝ) (ξ : ℤ → ℕ) : ℝ :=
  ε * ∑ x ∈ Finset.Ioc ⌊a / ε⌋ ⌊b / ε⌋, (ξ x : ℝ)

/-- Signed rescaled particle count between `0` and `y`. -/
private noncomputable def signedCount (ε y : ℝ) (ξ : ℤ → ℕ) : ℝ :=
  if 0 ≤ y then intervalCount ε 0 y ξ else -intervalCount ε y 0 ξ

/-- Continuous compactly supported trapezoid equal to `1` on `[c, d]` and `0` outside
`(c - γ, d + γ)`. -/
private noncomputable def trapezoid (c d γ u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - (c - γ)) / γ) (((d + γ) - u) / γ)))

private lemma continuous_trapezoid (c d γ : ℝ) : Continuous (trapezoid c d γ) := by
  unfold trapezoid
  fun_prop

private lemma trapezoid_mem_Icc (c d γ u : ℝ) : trapezoid c d γ u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma trapezoid_eq_one_of_mem_Icc {c d γ u : ℝ} (hγ : 0 < γ) (hu : u ∈ Icc c d) :
    trapezoid c d γ u = 1 := by
  unfold trapezoid
  have h1 : 1 ≤ (u - (c - γ)) / γ := (one_le_div hγ).mpr (by linarith [hu.1])
  have h2 : 1 ≤ ((d + γ) - u) / γ := (one_le_div hγ).mpr (by linarith [hu.2])
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private lemma trapezoid_eq_zero_of_notMem_Ioo {c d γ u : ℝ} (hγ : 0 < γ)
    (hu : u ∉ Ioo (c - γ) (d + γ)) : trapezoid c d γ u = 0 := by
  unfold trapezoid
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu
  have hle : min ((u - (c - γ)) / γ) (((d + γ) - u) / γ) ≤ 0 := by
    rcases hu with h1 | h2
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le)
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le)
  exact max_eq_left ((min_le_right _ _).trans hle)

private lemma hasCompactSupport_trapezoid {c d γ : ℝ} (hγ : 0 < γ) :
    HasCompactSupport (trapezoid c d γ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c - γ) (b := d + γ)) ?_
  intro u hu
  by_contra hnot
  have hnot' : u ∉ Ioo (c - γ) (d + γ) := fun h ↦ hnot ⟨h.1.le, h.2.le⟩
  exact hu (trapezoid_eq_zero_of_notMem_Ioo hγ hnot')

private lemma integral_trapezoid_mul_bounds {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {c d γ : ℝ} (hcd : c ≤ d) (hγ : 0 < γ) :
    burgersInitialPotential ρ₀ d - burgersInitialPotential ρ₀ c ≤
        ∫ u : ℝ, trapezoid c d γ u * ρ₀ u ∧
      ∫ u : ℝ, trapezoid c d γ u * ρ₀ u ≤
        burgersInitialPotential ρ₀ d - burgersInitialPotential ρ₀ c + 2 * γ := by
  have heq_set : (∫ u : ℝ, trapezoid c d γ u * ρ₀ u) =
      ∫ u in Ioc (c - γ) (d + γ), trapezoid c d γ u * ρ₀ u := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
    have hnot : u ∉ Ioo (c - γ) (d + γ) := fun h ↦ hu ⟨h.1, h.2.le⟩
    rw [trapezoid_eq_zero_of_notMem_Ioo hγ hnot, zero_mul]
  have hfin : volume (Ioc (c - γ) (d + γ)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hmeas_prod : Measurable (fun u ↦ trapezoid c d γ u * ρ₀ u) :=
    (continuous_trapezoid c d γ).measurable.mul hmeas
  have hint_big : IntegrableOn (fun u ↦ trapezoid c d γ u * ρ₀ u) (Ioc (c - γ) (d + γ)) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono'
      hmeas_prod.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have ht := trapezoid_mem_Icc c d γ u
    have hr := hmem u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hr.1)]
    exact (mul_le_mul_of_nonneg_right ht.2 hr.1).trans (by linarith [hr.2])
  have hint_ρ : IntegrableOn ρ₀ (Ioc (c - γ) (d + γ)) volume :=
    (intervalIntegrable_of_mem_Icc hmeas hmem (c - γ) (d + γ)).1
  rw [heq_set]
  constructor
  · have hsub : Ioc c d ⊆ Ioc (c - γ) (d + γ) := fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlow1 : (∫ u in Ioc c d, trapezoid c d γ u * ρ₀ u) ≤
        ∫ u in Ioc (c - γ) (d + γ), trapezoid c d γ u * ρ₀ u :=
      setIntegral_mono_set hint_big
        (ae_of_all _ fun u ↦ mul_nonneg (trapezoid_mem_Icc c d γ u).1 (hmem u).1)
        (ae_of_all _ hsub)
    have hlow2 : (∫ u in Ioc c d, trapezoid c d γ u * ρ₀ u) =
        burgersInitialPotential ρ₀ d - burgersInitialPotential ρ₀ c := by
      have hcongr : (∫ u in Ioc c d, trapezoid c d γ u * ρ₀ u) = ∫ u in Ioc c d, ρ₀ u :=
        setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
          rw [trapezoid_eq_one_of_mem_Icc hγ ⟨hu.1.le, hu.2⟩, one_mul]
      rw [hcongr, ← intervalIntegral.integral_of_le hcd,
        burgersInitialPotential_sub_eq hmeas hmem c d]
    linarith
  · have hhi1 : (∫ u in Ioc (c - γ) (d + γ), trapezoid c d γ u * ρ₀ u) ≤
        ∫ u in Ioc (c - γ) (d + γ), ρ₀ u := by
      refine setIntegral_mono_on hint_big hint_ρ measurableSet_Ioc fun u _ ↦ ?_
      nlinarith [(trapezoid_mem_Icc c d γ u).2, (hmem u).1]
    have hhi2 : (∫ u in Ioc (c - γ) (d + γ), ρ₀ u) =
        burgersInitialPotential ρ₀ (d + γ) - burgersInitialPotential ρ₀ (c - γ) := by
      rw [← intervalIntegral.integral_of_le (by linarith),
        burgersInitialPotential_sub_eq hmeas hmem (c - γ) (d + γ)]
    have hl1 := (burgersInitialPotential_mono_lip hmeas hmem (by linarith : d ≤ d + γ)).2
    have hl2 := (burgersInitialPotential_mono_lip hmeas hmem (by linarith : c - γ ≤ c)).2
    linarith

private lemma intervalCount_le_tasepEmpiricalPairing_trapezoid {ε a b γ : ℝ} (hε : 0 < ε)
    (hγ : 0 < γ) (ξ : ℤ → ℕ) :
    intervalCount ε a b ξ ≤ tasepEmpiricalPairing ε (trapezoid a b γ) ξ := by
  rw [intervalCount, tasepEmpiricalPairing_def]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  have hsum : Summable (fun x : ℤ ↦ trapezoid a b γ (ε * (x : ℝ)) * (ξ x : ℝ)) :=
    summable_tasepEmpiricalPairing_of_hasCompactSupport hε.ne'
      (hasCompactSupport_trapezoid hγ) ξ
  have hrew : ∑ x ∈ Finset.Ioc ⌊a / ε⌋ ⌊b / ε⌋, (ξ x : ℝ) =
      ∑ x ∈ Finset.Ioc ⌊a / ε⌋ ⌊b / ε⌋, trapezoid a b γ (ε * (x : ℝ)) * (ξ x : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_Ioc] at hx
    have ha : a < ε * (x : ℝ) := (div_lt_iff₀' hε).mp (Int.floor_lt.mp hx.1)
    have hb : ε * (x : ℝ) ≤ b := (le_div_iff₀' hε).mp (Int.le_floor.mp hx.2)
    rw [trapezoid_eq_one_of_mem_Icc hγ ⟨ha.le, hb⟩, one_mul]
  rw [hrew]
  exact hsum.sum_le_tsum (Finset.Ioc ⌊a / ε⌋ ⌊b / ε⌋) fun x _ ↦
    mul_nonneg (trapezoid_mem_Icc a b γ _).1 (Nat.cast_nonneg _)

private lemma tasepEmpiricalPairing_trapezoid_le_intervalCount {ε a b γ : ℝ} (hε : 0 < ε)
    (hγ : 0 < γ) (ξ : ℤ → ℕ) :
    tasepEmpiricalPairing ε (trapezoid (a + 2 * γ) (b - 2 * γ) γ) ξ ≤ intervalCount ε a b ξ := by
  rw [intervalCount, tasepEmpiricalPairing_def]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  have htsum : ∑' x : ℤ, trapezoid (a + 2 * γ) (b - 2 * γ) γ (ε * (x : ℝ)) * (ξ x : ℝ) =
      ∑ x ∈ Finset.Ioc ⌊a / ε⌋ ⌊b / ε⌋,
        trapezoid (a + 2 * γ) (b - 2 * γ) γ (ε * (x : ℝ)) * (ξ x : ℝ) := by
    refine tsum_eq_sum fun x hx ↦ ?_
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hnot : ε * (x : ℝ) ∉ Ioo ((a + 2 * γ) - γ) ((b - 2 * γ) + γ) := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt]
      rcases hx with h1 | h2
      · left; linarith [(le_div_iff₀' hε).mp (Int.le_floor.mp h1)]
      · right; linarith [(div_lt_iff₀' hε).mp (Int.floor_lt.mp h2)]
    rw [trapezoid_eq_zero_of_notMem_Ioo hγ hnot, zero_mul]
  rw [htsum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  nlinarith [(trapezoid_mem_Icc (a + 2 * γ) (b - 2 * γ) γ (ε * (x : ℝ))).2,
    Nat.cast_nonneg (α := ℝ) (ξ x)]

private lemma tendsto_measureReal_intervalCount_zero {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℝ → ℝ → Ω → ℤ → ℕ} (hη : ∀ ε : ℝ, 0 < ε → IsTASEPProcess μ (η ε))
    (hinit : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε 0 ω))
        (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * ρ₀ u))
    {a b : ℝ} (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε ↦ μ.real {ω | δ ≤ |intervalCount ε a b (η ε 0 ω) -
        (burgersInitialPotential ρ₀ b - burgersInitialPotential ρ₀ a)|})
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have _ : IsProbabilityMeasure μ := (hη 1 zero_lt_one).1
  set γ : ℝ := min (δ / 16) ((b - a) / 8)
  have hγ : 0 < γ := lt_min (by positivity) (by linarith)
  have hγδ : γ ≤ δ / 16 := min_le_left _ _
  have hγab : γ ≤ (b - a) / 8 := min_le_right _ _
  have hcd_in : a + 2 * γ ≤ b - 2 * γ := by linarith
  let φOut := trapezoid a b γ
  let φIn := trapezoid (a + 2 * γ) (b - 2 * γ) γ
  have hOut_lim := (tendstoInMeasure_iff_measureReal_norm.mp
    (hinit φOut (continuous_trapezoid a b γ) (hasCompactSupport_trapezoid hγ)))
    (δ / 2) (half_pos hδ)
  have hIn_lim := (tendstoInMeasure_iff_measureReal_norm.mp
    (hinit φIn (continuous_trapezoid _ _ γ) (hasCompactSupport_trapezoid hγ)))
    (δ / 2) (half_pos hδ)
  have hOut_int := integral_trapezoid_mul_bounds hmeas hmem hab.le hγ
  have hIn_int := integral_trapezoid_mul_bounds hmeas hmem hcd_in hγ
  have hlip1 := (burgersInitialPotential_mono_lip hmeas hmem (by linarith : b - 2 * γ ≤ b)).2
  have hlip2 := (burgersInitialPotential_mono_lip hmeas hmem (by linarith : a ≤ a + 2 * γ)).2
  have hsum_lim : Tendsto (fun ε ↦
      μ.real {ω | δ / 2 ≤ ‖tasepEmpiricalPairing ε φOut (η ε 0 ω) - ∫ u, φOut u * ρ₀ u‖} +
      μ.real {ω | δ / 2 ≤ ‖tasepEmpiricalPairing ε φIn (η ε 0 ω) - ∫ u, φIn u * ρ₀ u‖})
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hOut_lim.add hIn_lim
  refine squeeze_zero_norm' ?_ hsum_lim
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | δ ≤ |intervalCount ε a b (η ε 0 ω) -
        (burgersInitialPotential ρ₀ b - burgersInitialPotential ρ₀ a)|} ⊆
      {ω | δ / 2 ≤ ‖tasepEmpiricalPairing ε φOut (η ε 0 ω) - ∫ u, φOut u * ρ₀ u‖} ∪
      {ω | δ / 2 ≤ ‖tasepEmpiricalPairing ε φIn (η ε 0 ω) - ∫ u, φIn u * ρ₀ u‖} := by
    intro ω hω
    have hle1 := intervalCount_le_tasepEmpiricalPairing_trapezoid (a := a) (b := b) hε hγ (η ε 0 ω)
    have hle2 := tasepEmpiricalPairing_trapezoid_le_intervalCount (a := a) (b := b) hε hγ (η ε 0 ω)
    rw [mem_ofPred_eq] at hω
    rcases le_abs.mp hω with hpos | hneg
    · left
      rw [mem_ofPred_eq, Real.norm_eq_abs]
      exact (le_abs_self _).trans' (by linarith [hOut_int.2])
    · right
      rw [mem_ofPred_eq, Real.norm_eq_abs]
      exact (neg_le_abs _).trans' (by linarith [hIn_int.1])
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

private lemma tendsto_measureReal_signedCount_zero {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℝ → ℝ → Ω → ℤ → ℕ} (hη : ∀ ε : ℝ, 0 < ε → IsTASEPProcess μ (η ε))
    (hinit : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε 0 ω))
        (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * ρ₀ u))
    (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε ↦ μ.real {ω | δ ≤ |signedCount ε y (η ε 0 ω) - burgersInitialPotential ρ₀ y|})
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hU0 : burgersInitialPotential ρ₀ 0 = 0 := by
    rw [burgersInitialPotential_def, intervalIntegral.integral_same]
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have hlim := tendsto_measureReal_intervalCount_zero hmeas hmem hη hinit hneg hδ
    refine hlim.congr fun ε ↦ ?_
    congr 1; ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, signedCount, ite_eq_right (not_le.mpr hneg), hU0, zero_sub]
    have heq : |-intervalCount ε y 0 (η ε 0 ω) - burgersInitialPotential ρ₀ y| =
        |intervalCount ε y 0 (η ε 0 ω) - -burgersInitialPotential ρ₀ y| := by
      rw [← abs_neg]; congr 1; ring
    rw [heq]
  · have hzero : ∀ ε : ℝ, μ.real {ω | δ ≤ |signedCount ε 0 (η ε 0 ω) -
        burgersInitialPotential ρ₀ 0|} = 0 := fun ε ↦ by
      have hemp : {ω | δ ≤ |signedCount ε 0 (η ε 0 ω) - burgersInitialPotential ρ₀ 0|} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, signedCount, ite_eq_left le_rfl,
          intervalCount, zero_div, Int.floor_zero, Finset.Ioc_eq_empty_of_le le_rfl,
          Finset.sum_empty, mul_zero, hU0, sub_self, abs_zero]
        linarith
      rw [hemp, measureReal_empty]
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hlim := tendsto_measureReal_intervalCount_zero hmeas hmem hη hinit hpos hδ
    refine hlim.congr fun ε ↦ ?_
    congr 1; ext ω
    simp only [mem_ofPred_eq, signedCount, ite_eq_left hpos.le, hU0, sub_zero]

private lemma boxHeight_restrictBox_sub_zero_eq_signedCount {N : ℕ} {ε y : ℝ} (hε : 0 < ε)
    {ξ : ℤ → ℕ} (hξ : IsExclusionConfig ξ)
    (hyL : -(N : ℤ) - 1 ≤ ⌊y / ε⌋) (hyR : ⌊y / ε⌋ ≤ (N : ℤ)) :
    ε * ((boxHeight N (restrictBox N ξ) ⌊y / ε⌋ - boxHeight N (restrictBox N ξ) 0 : ℤ) : ℝ) =
      signedCount ε y ξ := by
  by_cases hy : 0 ≤ y
  · rw [signedCount, ite_eq_left hy, intervalCount, zero_div, Int.floor_zero]
    have h0 : (0 : ℤ) ≤ ⌊y / ε⌋ := Int.floor_nonneg.mpr (div_nonneg hy hε.le)
    rw [boxHeight_sub_eq_sum_restrictBox hξ (by omega) h0 hyR]
    push_cast; rfl
  · rw [signedCount, ite_eq_right hy, intervalCount, zero_div, Int.floor_zero]
    have h0 : ⌊y / ε⌋ ≤ (0 : ℤ) :=
      Int.floor_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hε.le)
    have hsub := boxHeight_sub_eq_sum_restrictBox hξ hyL h0 (by omega)
    have hneg : boxHeight N (restrictBox N ξ) ⌊y / ε⌋ - boxHeight N (restrictBox N ξ) 0 =
        -(∑ x ∈ Finset.Ioc ⌊y / ε⌋ 0, (ξ x : ℤ)) := by linarith
    rw [hneg]
    push_cast; ring

end InitialProfileTrapezoid

/-! ### 3. Single-Interval Hydrodynamic Limit at Time `t / ε` -/

section SingleIntervalHydrodynamicLimit

private lemma exists_mesh_interval {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1) → ℤ)
    (hmono : ∀ j : Fin m, k j.castSucc ≤ k j.succ) {z : ℤ}
    (hzL : k 0 ≤ z) (hzR : z ≤ k (Fin.last m)) :
    ∃ j : Fin m, k j.castSucc ≤ z ∧ z ≤ k j.succ := by
  rcases m with _ | m
  · omega
  · clear hm
    induction m with
    | zero => exact ⟨0, hzL, hzR⟩
    | succ m ih =>
        by_cases h1 : z ≤ k 1
        · exact ⟨0, hzL, h1⟩
        · push Not at h1
          let k' : Fin (m + 1 + 1) → ℤ := fun i ↦ k i.succ
          have hmono' : ∀ j : Fin (m + 1), k' j.castSucc ≤ k' j.succ := fun j ↦ by
            simpa [k'] using hmono j.succ
          obtain ⟨j, hj1, hj2⟩ := ih k' hmono' h1.le (by simpa [k'] using hzR)
          exact ⟨j.succ, hj1, hj2⟩

private lemma jumpSemigroup_height_lower_tail_of_good {ρ₀ : ℝ → ℝ}
    {t δ δ₁ C₁ ε x_r y_star : ℝ}
    (ht : 0 < t) (hδ₁t : δ₁ * t ≤ δ / 16) (hε : 0 < ε) (hε_small : ε < δ / 16)
    {N R : ℕ} (hN : (R : ℝ) + 4 * (t / ε) + 2 ≤ (N : ℝ))
    (hstep_lt : ∀ {k x : ℤ}, -(N : ℤ) - 1 ≤ k → k ≤ (N : ℤ) → -(R : ℤ) ≤ x → x ≤ (R : ℤ) →
      jumpSemigroup (boxRate N) (t / ε)
        (fun σ ↦ if ((boxHeight N σ x : ℤ) : ℝ) <
            burgersHopfLaxKernel (t / ε) ((x : ℝ) - (k : ℝ)) - δ₁ * (t / ε) then (1 : ℝ) else 0)
        (stepBox N k) ≤ C₁ / (t / ε))
    (hy_max : burgersInitialPotential ρ₀ y_star + burgersHopfLaxKernel t (x_r - y_star) =
      burgersHopfLaxPotential ρ₀ t x_r)
    (hxL : -(R : ℤ) ≤ ⌊x_r / ε⌋) (hxR : ⌊x_r / ε⌋ ≤ (R : ℤ))
    (hkL : -(N : ℤ) - 1 ≤ ⌊y_star / ε⌋) (hkR : ⌊y_star / ε⌋ ≤ (N : ℤ))
    (σ₀ : BoxConfig N)
    (hgood : |ε * ((boxHeight N σ₀ ⌊y_star / ε⌋ - boxHeight N σ₀ 0 : ℤ) : ℝ) -
        burgersInitialPotential ρ₀ y_star| < δ / 16) :
    jumpSemigroup (boxRate N) (t / ε)
      (fun σ ↦ if ((boxHeight N σ ⌊x_r / ε⌋ : ℤ) : ℝ) <
          ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r - δ / 4) / ε
        then (1 : ℝ) else 0) σ₀ ≤ C₁ * ε / t := by
  set T : ℝ := t / ε
  have hT : 0 < T := div_pos ht hε
  set x : ℤ := ⌊x_r / ε⌋
  set k : ℤ := ⌊y_star / ε⌋
  have hRN : (R : ℤ) ≤ (N : ℤ) := by exact_mod_cast (by linarith : (R : ℝ) ≤ (N : ℝ))
  have hxL' : -(N : ℤ) - 1 ≤ x := by omega
  have hxR' : x ≤ (N : ℤ) := by omega
  have hcomp := jumpSemigroup_boxRate_height_lt_le σ₀ hkL hkR hxL' hxR'
    (((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r - δ / 4) / ε) hT.le
  have hdisc : |((x : ℝ) - (k : ℝ)) - (x_r - y_star) / ε| ≤ 1 := by
    have hx1 : x_r / ε - 1 < (x : ℝ) := Int.sub_one_lt_floor _
    have hx2 : (x : ℝ) ≤ x_r / ε := Int.floor_le _
    have hk1 : y_star / ε - 1 < (k : ℝ) := Int.sub_one_lt_floor _
    have hk2 : (k : ℝ) ≤ y_star / ε := Int.floor_le _
    rw [sub_div, abs_le]; constructor <;> linarith
  have hker : burgersHopfLaxKernel t (x_r - y_star) / ε - 1 ≤
      burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) := by
    have hlip := abs_burgersHopfLaxKernel_sub_le hT ((x_r - y_star) / ε) ((x : ℝ) - (k : ℝ))
    rw [burgersHopfLaxKernel_scale ht hε] at hlip
    linarith [(abs_le.mp (hlip.trans hdisc)).1]
  have hgood_lo : (burgersInitialPotential ρ₀ y_star - δ / 16) / ε <
      ((boxHeight N σ₀ k : ℤ) : ℝ) - ((boxHeight N σ₀ 0 : ℤ) : ℝ) := by
    have h1 := (abs_lt.mp hgood).1
    exact (div_lt_iff₀' hε).mpr (by push_cast at h1; linarith)
  have hmono : jumpSemigroup (boxRate N) T
      (fun τ ↦ if ((boxHeight N σ₀ k : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ) <
          ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r - δ / 4) / ε
        then (1 : ℝ) else 0) (stepBox N k) ≤
      jumpSemigroup (boxRate N) T
      (fun τ ↦ if ((boxHeight N τ x : ℤ) : ℝ) <
          burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) - δ₁ * T
        then (1 : ℝ) else 0) (stepBox N k) := by
    refine jumpSemigroup_mono (hasNonnegOffDiag_boxRate N) hT.le (fun τ ↦ ?_) (stepBox N k)
    by_cases h1 : ((boxHeight N σ₀ k : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ) <
        ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r - δ / 4) / ε
    · have h2 : ((boxHeight N τ x : ℤ) : ℝ) <
          burgersHopfLaxKernel T ((x : ℝ) - (k : ℝ)) - δ₁ * T := by
        have hδ1T : δ₁ * T ≤ (δ / 16) / ε := by
          dsimp only [T]; rw [mul_div_assoc', div_le_div_iff_of_pos_right hε]; exact hδ₁t
        have h1_lt : 1 < (δ / 16) / ε := (lt_div_iff₀ hε).mpr (by linarith)
        have hsplit : (burgersHopfLaxPotential ρ₀ t x_r - δ / 4) / ε =
            burgersInitialPotential ρ₀ y_star / ε +
            burgersHopfLaxKernel t (x_r - y_star) / ε - (δ / 4) / ε := by
          rw [← hy_max]; ring
        have hgood' : burgersInitialPotential ρ₀ y_star / ε - (δ / 16) / ε <
            ((boxHeight N σ₀ k : ℤ) : ℝ) - ((boxHeight N σ₀ 0 : ℤ) : ℝ) := by
          rw [← sub_div]; exact hgood_lo
        have hsub : (δ / 4) / ε = 4 * ((δ / 16) / ε) := by ring
        linarith
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  have hCeq : C₁ / T = C₁ * ε / t := by dsimp only [T]; field_simp [ht.ne', hε.ne']
  exact (hcomp.trans hmono).trans ((hstep_lt hkL hkR hxL hxR).trans_eq hCeq)

private lemma jumpSemigroup_height_upper_tail_of_good {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t δ δ₁ C₂ ε x_r L : ℝ}
    (ht : 0 < t) (hδ₁t : δ₁ * t ≤ δ / 16) (hε : 0 < ε) (hε_small : ε < δ / 16)
    (hL_lo : -L ≤ x_r - t) (hL_hi : x_r + t ≤ L) (hL0 : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) (hmesh_step : 2 * L / (m : ℝ) ≤ δ / 32)
    {N R : ℕ} (hN : (R : ℝ) + 4 * (t / ε) + 2 ≤ (N : ℝ))
    (hstep_gt : ∀ {k x : ℤ}, -(N : ℤ) - 1 ≤ k → k ≤ (N : ℤ) → -(R : ℤ) ≤ x → x ≤ (R : ℤ) →
      jumpSemigroup (boxRate N) (t / ε)
        (fun σ ↦ if burgersHopfLaxKernel (t / ε) ((x : ℝ) - (k : ℝ)) + δ₁ * (t / ε) <
            ((boxHeight N σ x : ℤ) : ℝ) then (1 : ℝ) else 0)
        (stepBox N k) ≤ C₂ / (t / ε))
    (hxL : -(R : ℤ) ≤ ⌊x_r / ε⌋) (hxR : ⌊x_r / ε⌋ ≤ (R : ℤ))
    (hLN : ∀ j : Fin (m + 1),
      -(N : ℤ) - 1 ≤ ⌊(-L + (j.val : ℝ) * (2 * L / (m : ℝ))) / ε⌋ ∧
      ⌊(-L + (j.val : ℝ) * (2 * L / (m : ℝ))) / ε⌋ ≤ (N : ℤ))
    (σ₀ : BoxConfig N)
    (hgood : ∀ j : Fin (m + 1),
      |ε * ((boxHeight N σ₀ ⌊(-L + (j.val : ℝ) * (2 * L / (m : ℝ))) / ε⌋ -
          boxHeight N σ₀ 0 : ℤ) : ℝ) -
        burgersInitialPotential ρ₀ (-L + (j.val : ℝ) * (2 * L / (m : ℝ)))| < δ / 32) :
    jumpSemigroup (boxRate N) (t / ε)
      (fun σ ↦ if ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε <
          ((boxHeight N σ ⌊x_r / ε⌋ : ℤ) : ℝ)
        then (1 : ℝ) else 0) σ₀ ≤ ((m + 2 : ℕ) : ℝ) * (C₂ * ε / t) := by
  set T : ℝ := t / ε
  have hT : 0 < T := div_pos ht hε
  set x : ℤ := ⌊x_r / ε⌋
  have hRN : (R : ℤ) ≤ (N : ℤ) := by exact_mod_cast (by linarith : (R : ℝ) ≤ (N : ℝ))
  have hxL' : -(N : ℤ) - 1 ≤ x := by omega
  have hxR' : x ≤ (N : ℤ) := by omega
  let y : Fin (m + 1) → ℝ := fun j ↦ -L + (j.val : ℝ) * (2 * L / (m : ℝ))
  let km : Fin (m + 1) → ℤ := fun j ↦ ⌊y j / ε⌋
  have hLN' : ∀ j : Fin (m + 1), -(N : ℤ) - 1 ≤ km j ∧ km j ≤ (N : ℤ) := hLN
  have hy0 : y 0 = -L := by simp [y]
  have hym : y (Fin.last m) = L := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [y, Fin.val_last]; field_simp [hm0]; ring
  have hkm_mono : ∀ j : Fin m, km j.castSucc ≤ km j.succ := fun j ↦ by
    refine Int.floor_mono (div_le_div_of_nonneg_right ?_ hε.le)
    simp only [y, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith [show 0 ≤ 2 * L / (m : ℝ) by positivity]
  let kCone : Fin (m + 2) → ℤ := fun idx ↦
    if h : idx.val < m then km ⟨idx.val, by omega⟩
    else if idx.val = m then -(N : ℤ) - 1 else (N : ℤ)
  let aCone : Fin (m + 2) → ℤ := fun idx ↦
    if h : idx.val < m then boxHeight N σ₀ (km ⟨idx.val + 1, by omega⟩)
    else if idx.val = m then boxHeight N σ₀ (km 0)
    else boxHeight N σ₀ (km (Fin.last m)) + (N : ℤ) - km (Fin.last m)
  have hkCone_bounds : ∀ idx : Fin (m + 2), -(N : ℤ) - 1 ≤ kCone idx ∧ kCone idx ≤ (N : ℤ) := by
    intro idx; dsimp only [kCone]; split_ifs with h1 h2
    · exact hLN' ⟨idx.val, by omega⟩
    · omega
    · omega
  have hdom : ∀ z : ℤ, -(N : ℤ) - 1 ≤ z → z ≤ (N : ℤ) →
      ∃ idx : Fin (m + 2),
        boxHeight N σ₀ z ≤ aCone idx + boxHeight N (stepBox N (kCone idx)) z := by
    intro z hzL hzR
    by_cases hz1 : z ≤ km 0
    · refine ⟨⟨m, by omega⟩, ?_⟩
      simp only [kCone, aCone, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rw [boxHeight_stepBox N le_rfl (by omega) hzL hzR, min_eq_right (by omega), add_zero]
      have hmono := (boxHeight_mono_lip N σ₀ hzL hz1 (hLN' 0).2).1
      omega
    · push Not at hz1
      by_cases hz2 : z ≤ km (Fin.last m)
      · obtain ⟨j, hj1, hj2⟩ := exists_mesh_interval hm km hkm_mono hz1.le hz2
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp only [kCone, aCone, j.isLt, ↓reduceDIte]
        have hkjb := hLN' j.castSucc
        have hcast : (⟨j.val, by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
        have hsucc : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
        rw [hcast, hsucc, boxHeight_stepBox N hkjb.1 hkjb.2 hzL hzR, min_eq_right (by omega),
          add_zero]
        have hmono := (boxHeight_mono_lip N σ₀ hzL hj2 (hLN' j.succ).2).1
        omega
      · push Not at hz2
        refine ⟨⟨m + 1, by omega⟩, ?_⟩
        have hlt_f : ¬ (m + 1 < m) := by omega
        have heq_f : ¬ (m + 1 = m) := by omega
        simp only [kCone, aCone, hlt_f, heq_f, ↓reduceDIte, ↓reduceIte]
        rw [boxHeight_stepBox N (by omega) le_rfl hzL hzR, min_eq_left (by omega)]
        have hlip := (boxHeight_mono_lip N σ₀ (hLN' (Fin.last m)).1 hz2.le hzR).2
        omega
  have hcomp := jumpSemigroup_boxRate_height_gt_le σ₀ kCone aCone hdom hxL' hxR'
    (((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε) hT.le
  have hδ1T : δ₁ * T ≤ (δ / 16) / ε := by
    dsimp only [T]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hε]
    exact hδ₁t
  have h1_lt : 1 < (δ / 16) / ε := (lt_div_iff₀ hε).mpr (by linarith)
  have hgood_hi : ∀ j : Fin (m + 1),
      ((boxHeight N σ₀ (km j) : ℤ) : ℝ) - ((boxHeight N σ₀ 0 : ℤ) : ℝ) <
        (burgersInitialPotential ρ₀ (y j) + δ / 32) / ε := fun j ↦ by
    have h1 := (abs_lt.mp (hgood j)).2
    have h2 : ε * (((boxHeight N σ₀ (km j) : ℤ) : ℝ) - ((boxHeight N σ₀ 0 : ℤ) : ℝ)) <
        burgersInitialPotential ρ₀ (y j) + δ / 32 := by
      push_cast at h1; linarith
    exact (lt_div_iff₀' hε).mpr h2
  have hterm_le : ∀ idx : Fin (m + 2),
      jumpSemigroup (boxRate N) T
        (fun τ ↦ if ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε <
            ((aCone idx : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ) then (1 : ℝ) else 0)
        (stepBox N (kCone idx)) ≤ C₂ * ε / t := by
    intro idx
    have hCeq : C₂ / T = C₂ * ε / t := by
      dsimp only [T]; field_simp [ht.ne', hε.ne']
    have hthresh : ((aCone idx : ℤ) : ℝ) +
        burgersHopfLaxKernel T ((x : ℝ) - (kCone idx : ℝ)) + δ₁ * T <
        ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε := by
      dsimp only [kCone, aCone]
      split_ifs with h1 h2
      · let j0 : Fin (m + 1) := ⟨idx.val, by omega⟩
        let j1 : Fin (m + 1) := ⟨idx.val + 1, by omega⟩
        have hy_diff : y j1 - y j0 = 2 * L / (m : ℝ) := by
          simp only [y, j0, j1, Nat.cast_add, Nat.cast_one]; ring
        have hU_lip : burgersInitialPotential ρ₀ (y j1) ≤
            burgersInitialPotential ρ₀ (y j0) + δ / 32 := by
          have hl := (burgersInitialPotential_mono_lip hmeas hmem
            (by linarith [show 0 ≤ 2 * L / (m : ℝ) by positivity] : y j0 ≤ y j1)).2
          linarith
        have hdisc : |((x : ℝ) - (km j0 : ℝ)) - (x_r - y j0) / ε| ≤ 1 := by
          have hx1 : x_r / ε - 1 < (x : ℝ) := Int.sub_one_lt_floor _
          have hx2 : (x : ℝ) ≤ x_r / ε := Int.floor_le _
          have hk1 : y j0 / ε - 1 < (km j0 : ℝ) := Int.sub_one_lt_floor _
          have hk2 : (km j0 : ℝ) ≤ y j0 / ε := Int.floor_le _
          rw [sub_div, abs_le]; constructor <;> linarith
        have hker : burgersHopfLaxKernel T ((x : ℝ) - (km j0 : ℝ)) ≤
            burgersHopfLaxKernel t (x_r - y j0) / ε + 1 := by
          have hlip := abs_burgersHopfLaxKernel_sub_le hT ((x_r - y j0) / ε) ((x : ℝ) - (km j0 : ℝ))
          rw [burgersHopfLaxKernel_scale ht hε] at hlip
          linarith [(abs_le.mp (hlip.trans hdisc)).2]
        have hHL := hopfLaxKernel_add_le_burgersHopfLaxPotential hmeas hmem ht x_r (y j0)
        have hHL_div : burgersInitialPotential ρ₀ (y j0) / ε +
            burgersHopfLaxKernel t (x_r - y j0) / ε ≤
            burgersHopfLaxPotential ρ₀ t x_r / ε := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hHL hε.le
        have hgj := hgood_hi j1
        have hU_div : (burgersInitialPotential ρ₀ (y j1) + δ / 32) / ε ≤
            burgersInitialPotential ρ₀ (y j0) / ε + (δ / 16) / ε := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hε.le
        have hq : (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε =
            burgersHopfLaxPotential ρ₀ t x_r / ε + 4 * ((δ / 16) / ε) := by ring
        linarith
      · have hxk : T ≤ (x : ℝ) - ((-(N : ℤ) - 1 : ℤ) : ℝ) := by
          have hx_r : -(R : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxL
          push_cast; linarith
        rw [burgersHopfLaxKernel_of_ge hT hxk, add_zero]
        have hHL := hopfLaxKernel_add_le_burgersHopfLaxPotential hmeas hmem ht x_r (-L)
        rw [burgersHopfLaxKernel_of_ge ht (by linarith), add_zero] at hHL
        have hHL_div : burgersInitialPotential ρ₀ (-L) / ε ≤
            burgersHopfLaxPotential ρ₀ t x_r / ε :=
          div_le_div_of_nonneg_right hHL hε.le
        have hg0 := hgood_hi 0
        rw [hy0] at hg0
        have hq1 : (burgersInitialPotential ρ₀ (-L) + δ / 32) / ε ≤
            burgersInitialPotential ρ₀ (-L) / ε + (δ / 16) / ε := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hε.le
        have hq2 : (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε =
            burgersHopfLaxPotential ρ₀ t x_r / ε + 4 * ((δ / 16) / ε) := by ring
        linarith
      · have hxk : (x : ℝ) - ((N : ℤ) : ℝ) ≤ -T := by
          have hx_r : (x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hxR
          push_cast; linarith
        rw [burgersHopfLaxKernel_of_le_neg hT hxk]
        have hHL := hopfLaxKernel_add_le_burgersHopfLaxPotential hmeas hmem ht x_r L
        rw [burgersHopfLaxKernel_of_le_neg ht (by linarith)] at hHL
        have hHL_div : burgersInitialPotential ρ₀ L / ε + (x_r - L) / ε ≤
            burgersHopfLaxPotential ρ₀ t x_r / ε := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hHL hε.le
        have hgm := hgood_hi (Fin.last m)
        rw [hym] at hgm
        have hdisc : (x : ℝ) - (km (Fin.last m) : ℝ) ≤ (x_r - L) / ε + 1 := by
          have hx2 : (x : ℝ) ≤ x_r / ε := Int.floor_le _
          have hk1 : L / ε - 1 < (km (Fin.last m) : ℝ) := by
            simp [km, hym, Int.sub_one_lt_floor]
          rw [sub_div]; linarith
        have hq1 : (burgersInitialPotential ρ₀ L + δ / 32) / ε ≤
            burgersInitialPotential ρ₀ L / ε + (δ / 16) / ε := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hε.le
        have hq2 : (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε =
            burgersHopfLaxPotential ρ₀ t x_r / ε + 4 * ((δ / 16) / ε) := by ring
        push_cast
        linarith
    have hmono : jumpSemigroup (boxRate N) T
        (fun τ ↦ if ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε <
            ((aCone idx : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ) then (1 : ℝ) else 0)
        (stepBox N (kCone idx)) ≤
        jumpSemigroup (boxRate N) T
        (fun τ ↦ if burgersHopfLaxKernel T ((x : ℝ) - (kCone idx : ℝ)) + δ₁ * T <
            ((boxHeight N τ x : ℤ) : ℝ) then (1 : ℝ) else 0)
        (stepBox N (kCone idx)) := by
      refine jumpSemigroup_mono (hasNonnegOffDiag_boxRate N) hT.le (fun τ ↦ ?_) (stepBox N _)
      by_cases h1 : ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε <
          ((aCone idx : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ)
      · rw [ite_eq_left h1, ite_eq_left (by linarith)]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    exact hmono.trans ((hstep_gt (hkCone_bounds idx).1 (hkCone_bounds idx).2 hxL hxR).trans_eq hCeq)
  calc
    jumpSemigroup (boxRate N) T
        (fun σ ↦ if ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε <
            ((boxHeight N σ x : ℤ) : ℝ) then (1 : ℝ) else 0) σ₀
        ≤ ∑ idx : Fin (m + 2), jumpSemigroup (boxRate N) T
            (fun τ ↦ if ((boxHeight N σ₀ 0 : ℤ) : ℝ) +
                (burgersHopfLaxPotential ρ₀ t x_r + δ / 4) / ε <
                ((aCone idx : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ) then (1 : ℝ) else 0)
            (stepBox N (kCone idx)) := hcomp
    _ ≤ ∑ _idx : Fin (m + 2), (C₂ * ε / t) := Finset.sum_le_sum fun idx _ ↦ hterm_le idx
    _ = ((m + 2 : ℕ) : ℝ) * (C₂ * ε / t) := by simp

private lemma tendsto_measureReal_intervalCount_pos {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℝ → ℝ → Ω → ℤ → ℕ} (hη : ∀ ε : ℝ, 0 < ε → IsTASEPProcess μ (η ε))
    (hinit : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε 0 ω))
        (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * ρ₀ u))
    {t a b δ : ℝ} (ht : 0 < t) (hab : a < b) (hδ : 0 < δ) :
    Tendsto (fun ε ↦ μ.real {ω | δ ≤ |intervalCount ε a b (η ε (t / ε) ω) -
        (burgersHopfLaxPotential ρ₀ t b - burgersHopfLaxPotential ρ₀ t a)|})
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have _ : IsProbabilityMeasure μ := (hη 1 zero_lt_one).1
  set δ₁ : ℝ := min (1 / 2) (δ / (16 * t))
  have hδ₁0 : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁1 : δ₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ₁t : δ₁ * t ≤ δ / 16 := by
    have h := min_le_right (1 / 2 : ℝ) (δ / (16 * t))
    calc δ₁ * t ≤ (δ / (16 * t)) * t := mul_le_mul_of_nonneg_right h ht.le
      _ = δ / 16 := by field_simp [ht.ne']
  obtain ⟨C₁, hC₁, hstep_lt⟩ := jumpSemigroup_boxRate_stepBox_height_lt_le hδ₁0 hδ₁1
  obtain ⟨C₂, hC₂, hstep_gt⟩ := jumpSemigroup_boxRate_stepBox_height_gt_le hδ₁0 hδ₁1
  obtain ⟨ya, hya_mem, hya_max⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht a
  obtain ⟨yb, hyb_mem, hyb_max⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht b
  have hya_ker : burgersInitialPotential ρ₀ ya + burgersHopfLaxKernel t (a - ya) =
      burgersHopfLaxPotential ρ₀ t a := by
    rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨by linarith [hya_mem.2], by linarith [hya_mem.1]⟩,
      neg_div, ← sub_eq_add_neg, hya_max]
  have hyb_ker : burgersInitialPotential ρ₀ yb + burgersHopfLaxKernel t (b - yb) =
      burgersHopfLaxPotential ρ₀ t b := by
    rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨by linarith [hyb_mem.2], by linarith [hyb_mem.1]⟩,
      neg_div, ← sub_eq_add_neg, hyb_max]
  set R₀ : ℕ := ⌈max |a| |b|⌉₊ + 2
  have ha_bd : |a| ≤ (R₀ : ℝ) := by
    have h1 : max |a| |b| ≤ (⌈max |a| |b|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : |a| ≤ max |a| |b| := le_max_left _ _
    dsimp only [R₀]; push_cast; linarith
  have hb_bd : |b| ≤ (R₀ : ℝ) := by
    have h1 : max |a| |b| ≤ (⌈max |a| |b|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : |b| ≤ max |a| |b| := le_max_right _ _
    dsimp only [R₀]; push_cast; linarith
  set L : ℝ := (R₀ : ℝ) + 2 * t
  have hL0 : 0 < L := by positivity
  set m : ℕ := ⌈2 * L / (δ / 32)⌉₊ + 1
  have hm : 1 ≤ m := by omega
  have hmesh_step : 2 * L / (m : ℝ) ≤ δ / 32 := by
    have hm_gt : 2 * L / (δ / 32) < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Nat.le_ceil (2 * L / (δ / 32))]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ / 32)).mp hm_gt
    linarith
  let yMesh : Fin (m + 1) → ℝ := fun j ↦ -L + (j.val : ℝ) * (2 * L / (m : ℝ))
  let bad : ℝ → Set Ω := fun ε ↦
    {ω | δ / 32 ≤ |signedCount ε ya (η ε 0 ω) - burgersInitialPotential ρ₀ ya|} ∪
    {ω | δ / 32 ≤ |signedCount ε yb (η ε 0 ω) - burgersInitialPotential ρ₀ yb|} ∪
    ⋃ j : Fin (m + 1),
      {ω | δ / 32 ≤ |signedCount ε (yMesh j) (η ε 0 ω) - burgersInitialPotential ρ₀ (yMesh j)|}
  have hbad_lim : Tendsto (fun ε ↦ μ.real (bad ε)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 := tendsto_measureReal_signedCount_zero hmeas hmem hη hinit ya
      (by positivity : 0 < δ / 32)
    have h2 := tendsto_measureReal_signedCount_zero hmeas hmem hη hinit yb
      (by positivity : 0 < δ / 32)
    have h3 : Tendsto (fun ε ↦ ∑ j : Fin (m + 1),
        μ.real {ω | δ / 32 ≤ |signedCount ε (yMesh j) (η ε 0 ω) -
          burgersInitialPotential ρ₀ (yMesh j)|})
        (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_finset_sum_zero Finset.univ fun j _ ↦
        tendsto_measureReal_signedCount_zero hmeas hmem hη hinit (yMesh j)
          (by positivity : 0 < δ / 32)
    have htot : Tendsto (fun ε ↦
        μ.real {ω | δ / 32 ≤ |signedCount ε ya (η ε 0 ω) - burgersInitialPotential ρ₀ ya|} +
        μ.real {ω | δ / 32 ≤ |signedCount ε yb (η ε 0 ω) - burgersInitialPotential ρ₀ yb|} +
        ∑ j : Fin (m + 1), μ.real {ω | δ / 32 ≤ |signedCount ε (yMesh j) (η ε 0 ω) -
          burgersInitialPotential ρ₀ (yMesh j)|})
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (h1.add h2).add h3
    refine squeeze_zero_norm' (Eventually.of_forall fun ε ↦ ?_) htot
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    have hu1 := measureReal_union_le (μ := μ)
      ({ω | δ / 32 ≤ |signedCount ε ya (η ε 0 ω) - burgersInitialPotential ρ₀ ya|} ∪
        {ω | δ / 32 ≤ |signedCount ε yb (η ε 0 ω) - burgersInitialPotential ρ₀ yb|})
      (⋃ j : Fin (m + 1),
        {ω | δ / 32 ≤ |signedCount ε (yMesh j) (η ε 0 ω) - burgersInitialPotential ρ₀ (yMesh j)|})
    have hu2 := measureReal_union_le (μ := μ)
      {ω | δ / 32 ≤ |signedCount ε ya (η ε 0 ω) - burgersInitialPotential ρ₀ ya|}
      {ω | δ / 32 ≤ |signedCount ε yb (η ε 0 ω) - burgersInitialPotential ρ₀ yb|}
    have hu3 : μ.real (⋃ j : Fin (m + 1),
        {ω | δ / 32 ≤ |signedCount ε (yMesh j) (η ε 0 ω) -
          burgersInitialPotential ρ₀ (yMesh j)|}) ≤
        ∑ j : Fin (m + 1), μ.real {ω | δ / 32 ≤ |signedCount ε (yMesh j) (η ε 0 ω) -
          burgersInitialPotential ρ₀ (yMesh j)|} := by
      have heq : (⋃ j : Fin (m + 1),
          {ω | δ / 32 ≤ |signedCount ε (yMesh j) (η ε 0 ω) -
            burgersInitialPotential ρ₀ (yMesh j)|}) =
          ⋃ j ∈ (Finset.univ : Finset (Fin (m + 1))),
          {ω | δ / 32 ≤ |signedCount ε (yMesh j) (η ε 0 ω) -
            burgersInitialPotential ρ₀ (yMesh j)|} := by simp
      rw [heq]; exact measureReal_biUnion_finset_le _ _
    linarith
  set K : ℝ := (8 * Real.exp 2 + 2 * C₁ + 2 * ((m + 2 : ℕ) : ℝ) * C₂) / t
  have hK_lim : Tendsto (fun ε : ℝ ↦ K * ε + μ.real (bad ε)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ K * ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h : Tendsto (fun ε : ℝ ↦ K * ε) (nhds 0) (nhds (K * 0)) := tendsto_id.const_mul K
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa using h1.add hbad_lim
  refine squeeze_zero_norm' ?_ hK_lim
  have hsmall_mem : Ioo (0 : ℝ) (δ / 16) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hsmall_mem] with ε ⟨hε, hε_small⟩
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  set T : ℝ := t / ε
  have hT : 0 < T := div_pos ht hε
  set R : ℕ := ⌈(R₀ : ℝ) / ε⌉₊ + 2
  set N : ℕ := R + ⌈4 * T⌉₊ + 2
  have hRN : R ≤ N := by omega
  have hNR_ge : 4 * T ≤ ((N - R : ℕ) : ℝ) := by
    have hsub : N - R = ⌈4 * T⌉₊ + 2 := by omega
    rw [hsub]; push_cast; linarith [Nat.le_ceil (4 * T)]
  have hN_ge : (R : ℝ) + 4 * T + 2 ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (4 * T)]
  have hR_ge : (R₀ : ℝ) / ε + 2 ≤ (R : ℝ) := by
    dsimp only [R]; push_cast; linarith [Nat.le_ceil ((R₀ : ℝ) / ε)]
  have hfloor_R : ∀ z : ℝ, |z| ≤ (R₀ : ℝ) → -(R : ℤ) ≤ ⌊z / ε⌋ ∧ ⌊z / ε⌋ ≤ (R : ℤ) := by
    intro z hz
    have h1 := abs_le.mp hz
    have hlo : -(R : ℝ) < (⌊z / ε⌋ : ℝ) := by
      have hdz : -(R₀ : ℝ) / ε ≤ z / ε := div_le_div_of_nonneg_right h1.1 hε.le
      have hfl : z / ε - 1 < (⌊z / ε⌋ : ℝ) := Int.sub_one_lt_floor _
      rw [neg_div] at hdz; linarith
    have hhi : (⌊z / ε⌋ : ℝ) ≤ (R : ℝ) := by
      have hdz : z / ε ≤ (R₀ : ℝ) / ε := div_le_div_of_nonneg_right h1.2 hε.le
      linarith [Int.floor_le (z / ε)]
    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩
  have hfloor_N : ∀ z : ℝ, |z| ≤ L → -(N : ℤ) - 1 ≤ ⌊z / ε⌋ ∧ ⌊z / ε⌋ ≤ (N : ℤ) := by
    intro z hz
    have h1 := abs_le.mp hz
    have hLε : L / ε ≤ (N : ℝ) - 2 := by
      dsimp only [L, T]; rw [add_div, mul_div_assoc]; linarith
    have hlo : -(N : ℝ) < (⌊z / ε⌋ : ℝ) := by
      have hdz : -L / ε ≤ z / ε := div_le_div_of_nonneg_right h1.1 hε.le
      have hfl : z / ε - 1 < (⌊z / ε⌋ : ℝ) := Int.sub_one_lt_floor _
      rw [neg_div] at hdz; linarith
    have hhi : (⌊z / ε⌋ : ℝ) ≤ (N : ℝ) := by
      have hdz : z / ε ≤ L / ε := div_le_div_of_nonneg_right h1.2 hε.le
      linarith [Int.floor_le (z / ε)]
    have hloZ : -(N : ℤ) ≤ ⌊z / ε⌋ := by exact_mod_cast hlo.le
    exact ⟨by omega, by exact_mod_cast hhi⟩
  have hxa := hfloor_R a ha_bd
  have hxb := hfloor_R b hb_bd
  have hya_bd : |ya| ≤ L := by
    rw [abs_le]; have ha1 := abs_le.mp ha_bd
    dsimp only [L]; constructor <;> linarith [hya_mem.1, hya_mem.2]
  have hyb_bd : |yb| ≤ L := by
    rw [abs_le]; have hb1 := abs_le.mp hb_bd
    dsimp only [L]; constructor <;> linarith [hyb_mem.1, hyb_mem.2]
  have hya_N := hfloor_N ya hya_bd
  have hyb_N := hfloor_N yb hyb_bd
  have hmesh_N : ∀ j : Fin (m + 1), -(N : ℤ) - 1 ≤ ⌊yMesh j / ε⌋ ∧ ⌊yMesh j / ε⌋ ≤ (N : ℤ) := by
    intro j
    refine hfloor_N (yMesh j) ?_
    rw [abs_le]
    have hj_le : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hprod_nn : 0 ≤ (j.val : ℝ) * (2 * L / (m : ℝ)) := by positivity
    have hprod_le : (j.val : ℝ) * (2 * L / (m : ℝ)) ≤ 2 * L :=
      (mul_le_mul_of_nonneg_right hj_le (by positivity)).trans_eq (by field_simp [hm_pos.ne'])
    dsimp only [yMesh]; constructor <;> linarith
  have hab_fl : ⌊a / ε⌋ ≤ ⌊b / ε⌋ := Int.floor_mono (div_le_div_of_nonneg_right hab.le hε.le)
  let pF : BoxConfig N → Prop := fun σ ↦
    δ ≤ |ε * ((boxHeight N σ ⌊b / ε⌋ - boxHeight N σ ⌊a / ε⌋ : ℤ) : ℝ) -
      (burgersHopfLaxPotential ρ₀ t b - burgersHopfLaxPotential ρ₀ t a)|
  let F : BoxConfig N → ℝ := fun σ ↦ if pF σ then 1 else 0
  have hset_eq : {ω | δ ≤ |intervalCount ε a b (η ε T ω) -
        (burgersHopfLaxPotential ρ₀ t b - burgersHopfLaxPotential ρ₀ t a)|} =
      {ω | pF (restrictBox N (η ε T ω))} := by
    ext ω
    simp only [mem_ofPred_eq, pF]
    have hξ := (hη ε hε).2.1 T hT.le ω
    have hsub := boxHeight_sub_eq_sum_restrictBox (N := N) hξ (by omega) hab_fl (by omega)
    have hcnt : intervalCount ε a b (η ε T ω) =
        ε * ((boxHeight N (restrictBox N (η ε T ω)) ⌊b / ε⌋ -
          boxHeight N (restrictBox N (η ε T ω)) ⌊a / ε⌋ : ℤ) : ℝ) := by
      rw [hsub, intervalCount]; push_cast; rfl
    rw [hcnt]
  rw [hset_eq, ← integral_restrictBox_ite_eq_measureReal (hη ε hε) N hT.le pF]
  have hsupp : ∀ σ τ : BoxConfig N,
      (∀ j : Fin (2 * N + 1), Int.natAbs ((j.val : ℤ) - (N : ℤ)) ≤ R → σ j = τ j) →
      F σ = F τ := fun σ τ h ↦ by
    have heq := boxHeight_sub_congr h hxa.1 hab_fl hxb.2 hRN
    dsimp only [F, pF]; rw [heq]
  have hosc : ∀ σ τ : BoxConfig N, |F σ - F τ| ≤ 1 := fun σ τ ↦ by
    dsimp only [F]; split_ifs <;> norm_num
  have hinterp := abs_integral_restrictBox_sub_jumpSemigroup_le (hη ε hε) N R zero_le_one
    hsupp hosc hT.le
  have hbd_err := boundary_error_le hT hNR_ge
  have hbd_eq : 8 * Real.exp 2 / T = 8 * Real.exp 2 * ε / t := by
    dsimp only [T]; field_simp [ht.ne', hε.ne']
  have h1_le : ∫ ω, F (restrictBox N (η ε T ω)) ∂μ ≤
      (∫ ω, jumpSemigroup (boxRate N) T F (restrictBox N (η ε 0 ω)) ∂μ) +
        8 * Real.exp 2 * ε / t := by
    have := (abs_le.mp hinterp).2
    linarith
  have hjs_le1 : ∀ ω, jumpSemigroup (boxRate N) T F (restrictBox N (η ε 0 ω)) ≤ 1 := fun ω ↦ by
    have hm' := jumpSemigroup_mono (hasNonnegOffDiag_boxRate N) hT.le
      (f := F) (g := fun _ ↦ (1 : ℝ)) (fun σ ↦ by dsimp only [F]; split_ifs <;> norm_num)
      (restrictBox N (η ε 0 ω))
    simpa [jumpSemigroup_const] using hm'
  set cGood : ℝ := (2 * C₁ + 2 * ((m + 2 : ℕ) : ℝ) * C₂) * ε / t
  have hcGood_nn : 0 ≤ cGood := by positivity
  have hjs_good : ∀ ω ∈ (bad ε)ᶜ,
      jumpSemigroup (boxRate N) T F (restrictBox N (η ε 0 ω)) ≤ cGood := by
    intro ω hω
    set σ₀ := restrictBox N (η ε 0 ω)
    have hξ0 := (hη ε hε).2.1 0 le_rfl ω
    have hnot_ya : |signedCount ε ya (η ε 0 ω) - burgersInitialPotential ρ₀ ya| < δ / 32 := by
      by_contra hge; exact hω (Or.inl (Or.inl (not_lt.mp hge)))
    have hnot_yb : |signedCount ε yb (η ε 0 ω) - burgersInitialPotential ρ₀ yb| < δ / 32 := by
      by_contra hge; exact hω (Or.inl (Or.inr (not_lt.mp hge)))
    have hnot_mesh : ∀ j : Fin (m + 1),
        |signedCount ε (yMesh j) (η ε 0 ω) - burgersInitialPotential ρ₀ (yMesh j)| < δ / 32 := by
      intro j; by_contra hge
      exact hω (Or.inr (mem_iUnion.mpr ⟨j, not_lt.mp hge⟩))
    have hgood_ya : |ε * ((boxHeight N σ₀ ⌊ya / ε⌋ - boxHeight N σ₀ 0 : ℤ) : ℝ) -
        burgersInitialPotential ρ₀ ya| < δ / 16 := by
      rw [boxHeight_restrictBox_sub_zero_eq_signedCount hε hξ0 hya_N.1 hya_N.2]
      linarith
    have hgood_yb : |ε * ((boxHeight N σ₀ ⌊yb / ε⌋ - boxHeight N σ₀ 0 : ℤ) : ℝ) -
        burgersInitialPotential ρ₀ yb| < δ / 16 := by
      rw [boxHeight_restrictBox_sub_zero_eq_signedCount hε hξ0 hyb_N.1 hyb_N.2]
      linarith
    have hgood_mesh : ∀ j : Fin (m + 1),
        |ε * ((boxHeight N σ₀ ⌊yMesh j / ε⌋ - boxHeight N σ₀ 0 : ℤ) : ℝ) -
          burgersInitialPotential ρ₀ (yMesh j)| < δ / 32 := fun j ↦ by
      rw [boxHeight_restrictBox_sub_zero_eq_signedCount hε hξ0 (hmesh_N j).1 (hmesh_N j).2]
      exact hnot_mesh j
    let f1 : BoxConfig N → ℝ := fun σ ↦
      if ((boxHeight N σ ⌊b / ε⌋ : ℤ) : ℝ) <
        ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t b - δ / 4) / ε then 1 else 0
    let f2 : BoxConfig N → ℝ := fun σ ↦
      if ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t b + δ / 4) / ε <
        ((boxHeight N σ ⌊b / ε⌋ : ℤ) : ℝ) then 1 else 0
    let f3 : BoxConfig N → ℝ := fun σ ↦
      if ((boxHeight N σ ⌊a / ε⌋ : ℤ) : ℝ) <
        ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t a - δ / 4) / ε then 1 else 0
    let f4 : BoxConfig N → ℝ := fun σ ↦
      if ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t a + δ / 4) / ε <
        ((boxHeight N σ ⌊a / ε⌋ : ℤ) : ℝ) then 1 else 0
    have hF_le : ∀ σ : BoxConfig N, F σ ≤ f1 σ + f2 σ + f3 σ + f4 σ := fun σ ↦ by
      have hf1 : 0 ≤ f1 σ := by dsimp only [f1]; split_ifs <;> norm_num
      have hf2 : 0 ≤ f2 σ := by dsimp only [f2]; split_ifs <;> norm_num
      have hf3 : 0 ≤ f3 σ := by dsimp only [f3]; split_ifs <;> norm_num
      have hf4 : 0 ≤ f4 σ := by dsimp only [f4]; split_ifs <;> norm_num
      dsimp only [F, pF]
      split_ifs with hp
      · by_contra hlt
        push Not at hlt
        have h1 : ¬ ((boxHeight N σ ⌊b / ε⌋ : ℤ) : ℝ) <
            ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t b - δ / 4) / ε :=
          fun h ↦ by have : f1 σ = 1 := ite_eq_left h; linarith
        have h2 : ¬ ((boxHeight N σ₀ 0 : ℤ) : ℝ) +
            (burgersHopfLaxPotential ρ₀ t b + δ / 4) / ε <
            ((boxHeight N σ ⌊b / ε⌋ : ℤ) : ℝ) :=
          fun h ↦ by have : f2 σ = 1 := ite_eq_left h; linarith
        have h3 : ¬ ((boxHeight N σ ⌊a / ε⌋ : ℤ) : ℝ) <
            ((boxHeight N σ₀ 0 : ℤ) : ℝ) + (burgersHopfLaxPotential ρ₀ t a - δ / 4) / ε :=
          fun h ↦ by have : f3 σ = 1 := ite_eq_left h; linarith
        have h4 : ¬ ((boxHeight N σ₀ 0 : ℤ) : ℝ) +
            (burgersHopfLaxPotential ρ₀ t a + δ / 4) / ε <
            ((boxHeight N σ ⌊a / ε⌋ : ℤ) : ℝ) :=
          fun h ↦ by have : f4 σ = 1 := ite_eq_left h; linarith
        push Not at h1 h2 h3 h4
        have hb1 := (div_le_iff₀' hε).mp (by linarith :
          (burgersHopfLaxPotential ρ₀ t b - δ / 4) / ε ≤
            ((boxHeight N σ ⌊b / ε⌋ : ℤ) : ℝ) - ((boxHeight N σ₀ 0 : ℤ) : ℝ))
        have hb2 := (le_div_iff₀' hε).mp (by linarith :
          ((boxHeight N σ ⌊b / ε⌋ : ℤ) : ℝ) - ((boxHeight N σ₀ 0 : ℤ) : ℝ) ≤
            (burgersHopfLaxPotential ρ₀ t b + δ / 4) / ε)
        have ha1 := (div_le_iff₀' hε).mp (by linarith :
          (burgersHopfLaxPotential ρ₀ t a - δ / 4) / ε ≤
            ((boxHeight N σ ⌊a / ε⌋ : ℤ) : ℝ) - ((boxHeight N σ₀ 0 : ℤ) : ℝ))
        have ha2 := (le_div_iff₀' hε).mp (by linarith :
          ((boxHeight N σ ⌊a / ε⌋ : ℤ) : ℝ) - ((boxHeight N σ₀ 0 : ℤ) : ℝ) ≤
            (burgersHopfLaxPotential ρ₀ t a + δ / 4) / ε)
        have hdiff_le : |ε * ((boxHeight N σ ⌊b / ε⌋ - boxHeight N σ ⌊a / ε⌋ : ℤ) : ℝ) -
            (burgersHopfLaxPotential ρ₀ t b - burgersHopfLaxPotential ρ₀ t a)| ≤ δ / 2 := by
          push_cast; rw [abs_le]; constructor <;> linarith
        linarith
      · linarith
    have hmono := jumpSemigroup_mono (hasNonnegOffDiag_boxRate N) hT.le
      (f := F) (g := f1 + f2 + f3 + f4) hF_le σ₀
    simp only [map_add, Pi.add_apply] at hmono
    have ht1 := jumpSemigroup_height_lower_tail_of_good ht hδ₁t hε hε_small
      hN_ge (fun hkL hkR hxL hxR ↦ hstep_lt hT hN_ge hkL hkR hxL hxR) hyb_ker hxb.1 hxb.2
      hyb_N.1 hyb_N.2 σ₀ hgood_yb
    have ht3 := jumpSemigroup_height_lower_tail_of_good ht hδ₁t hε hε_small
      hN_ge (fun hkL hkR hxL hxR ↦ hstep_lt hT hN_ge hkL hkR hxL hxR) hya_ker hxa.1 hxa.2
      hya_N.1 hya_N.2 σ₀ hgood_ya
    have ht2 := jumpSemigroup_height_upper_tail_of_good hmeas hmem ht hδ₁t hε hε_small
      (by have := abs_le.mp hb_bd; dsimp only [L]; linarith)
      (by have := abs_le.mp hb_bd; dsimp only [L]; linarith)
      hL0 hm hmesh_step hN_ge (fun hkL hkR hxL hxR ↦ hstep_gt hT hN_ge hkL hkR hxL hxR)
      hxb.1 hxb.2 hmesh_N σ₀ hgood_mesh
    have ht4 := jumpSemigroup_height_upper_tail_of_good hmeas hmem ht hδ₁t hε hε_small
      (by have := abs_le.mp ha_bd; dsimp only [L]; linarith)
      (by have := abs_le.mp ha_bd; dsimp only [L]; linarith)
      hL0 hm hmesh_step hN_ge (fun hkL hkR hxL hxR ↦ hstep_gt hT hN_ge hkL hkR hxL hxR)
      hxa.1 hxa.2 hmesh_N σ₀ hgood_mesh
    have hsum_eq : C₁ * ε / t + ((m + 2 : ℕ) : ℝ) * (C₂ * ε / t) +
        C₁ * ε / t + ((m + 2 : ℕ) : ℝ) * (C₂ * ε / t) = cGood := by
      dsimp only [cGood]; ring
    linarith
  have hint_js := integral_le_add_measureReal_compl
    (integrable_comp_restrictBox' (hη ε hε) N le_rfl (jumpSemigroup (boxRate N) T F))
    hjs_le1 hcGood_nn (bad ε)ᶜ hjs_good
  rw [compl_compl] at hint_js
  have hKeq : cGood + 8 * Real.exp 2 * ε / t = K * ε := by
    dsimp only [cGood, K]; ring
  linarith

end SingleIntervalHydrodynamicLimit

/-! ### 4. From Single Intervals to Compactly Supported Continuous Test Functions -/

section EmpiricalPairingHydrodynamicLimit

private lemma sum_Ioc_partition {f : ℤ → ℝ} {k : ℕ → ℤ} (hmono : ∀ j : ℕ, k j ≤ k (j + 1)) :
    ∀ m : ℕ, ∑ x ∈ Finset.Ioc (k 0) (k m), f x =
      ∑ j ∈ Finset.range m, ∑ x ∈ Finset.Ioc (k j) (k (j + 1)), f x := by
  have h0m : ∀ n : ℕ, k 0 ≤ k n := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ihn => exact ihn.trans (hmono n)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      have hunion : Finset.Ioc (k 0) (k (m + 1)) =
          Finset.Ioc (k 0) (k m) ∪ Finset.Ioc (k m) (k (m + 1)) :=
        (Finset.Ioc_union_Ioc_eq_Ioc (h0m m) (hmono m)).symm
      have hdisj : Disjoint (Finset.Ioc (k 0) (k m)) (Finset.Ioc (k m) (k (m + 1))) :=
        Finset.Ioc_disjoint_Ioc_of_le le_rfl
      rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ, ih]

private lemma abs_empiricalPairing_sub_step_le {φ : ℝ → ℝ} {A η₀ h ε : ℝ}
    (hA : 1 ≤ A) (hε : 0 < ε) (hεA : ε < A)
    (hφ_zero : ∀ u, u ∉ Ioc (-A) A → φ u = 0)
    (huc : ∀ u ∈ Icc (-A) A, ∀ v ∈ Icc (-A) A, |u - v| < h → |φ u - φ v| < η₀)
    {m : ℕ} (hm : 1 ≤ m) (hstep : 2 * A / (m : ℝ) < h)
    {ξ : ℤ → ℕ} (hξ : IsExclusionConfig ξ) :
    |tasepEmpiricalPairing ε φ ξ -
        ∑ j ∈ Finset.range m,
          φ (-A + (j : ℝ) * (2 * A / (m : ℝ))) *
            intervalCount ε (-A + (j : ℝ) * (2 * A / (m : ℝ)))
              (-A + ((j + 1 : ℕ) : ℝ) * (2 * A / (m : ℝ))) ξ| ≤
      3 * A * η₀ := by
  let c : ℕ → ℝ := fun j ↦ -A + (j : ℝ) * (2 * A / (m : ℝ))
  let k : ℕ → ℤ := fun j ↦ ⌊c j / ε⌋
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : c 0 = -A := by simp [c]
  have hcm : c m = A := by dsimp only [c]; field_simp [hm0]; ring
  have hk_mono : ∀ j : ℕ, k j ≤ k (j + 1) := fun j ↦ by
    refine Int.floor_mono (div_le_div_of_nonneg_right ?_ hε.le)
    dsimp only [c]; push_cast
    have : 0 ≤ 2 * A / (m : ℝ) := by positivity
    linarith
  have hpair_eq : tasepEmpiricalPairing ε φ ξ =
      ε * ∑ x ∈ Finset.Ioc (k 0) (k m), φ (ε * (x : ℝ)) * (ξ x : ℝ) := by
    rw [tasepEmpiricalPairing_def]
    congr 1
    refine tsum_eq_sum fun x hx ↦ ?_
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hnot : ε * (x : ℝ) ∉ Ioc (-A) A := by
      rw [mem_Ioc, not_and_or, not_lt, not_le]
      rcases hx with h1 | h2
      · left
        have : (x : ℝ) ≤ -A / ε := by simpa [k, hc0] using Int.le_floor.mp h1
        exact (le_div_iff₀' hε).mp this
      · right
        have : A / ε < (x : ℝ) := by simpa [k, hcm] using Int.floor_lt.mp h2
        exact (div_lt_iff₀' hε).mp this
    rw [hφ_zero _ hnot, zero_mul]
  have hstep_eq : (∑ j ∈ Finset.range m, φ (c j) * intervalCount ε (c j) (c (j + 1)) ξ) =
      ε * ∑ j ∈ Finset.range m, ∑ x ∈ Finset.Ioc (k j) (k (j + 1)), φ (c j) * (ξ x : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [intervalCount, k]
    rw [← mul_assoc, mul_comm (φ (c j)) ε, mul_assoc, Finset.mul_sum]
  rw [hpair_eq, sum_Ioc_partition hk_mono m, hstep_eq, ← mul_sub, abs_mul, abs_of_pos hε]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range m,
      |∑ x ∈ Finset.Ioc (k j) (k (j + 1)), φ (ε * (x : ℝ)) * (ξ x : ℝ) -
        ∑ x ∈ Finset.Ioc (k j) (k (j + 1)), φ (c j) * (ξ x : ℝ)| ≤
      ((Finset.Ioc (k j) (k (j + 1))).card : ℝ) * η₀ := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ x ∈ Finset.Ioc (k j) (k (j + 1)), (φ (ε * (x : ℝ)) * (ξ x : ℝ) - φ (c j) * (ξ x : ℝ))|
          ≤ ∑ x ∈ Finset.Ioc (k j) (k (j + 1)),
              |φ (ε * (x : ℝ)) * (ξ x : ℝ) - φ (c j) * (ξ x : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.Ioc (k j) (k (j + 1)), η₀ := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [Finset.mem_Ioc] at hx
          have hlo : c j < ε * (x : ℝ) := (div_lt_iff₀' hε).mp (Int.floor_lt.mp hx.1)
          have hhi : ε * (x : ℝ) ≤ c (j + 1) := (le_div_iff₀' hε).mp (Int.le_floor.mp hx.2)
          have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
          have hc_lo : -A ≤ c j := by
            dsimp only [c]; nlinarith [show 0 ≤ 2 * A / (m : ℝ) by positivity]
          have hc_hi : c (j + 1) ≤ A := by
            dsimp only [c]
            have : ((j + 1 : ℕ) : ℝ) * (2 * A / (m : ℝ)) ≤ (m : ℝ) * (2 * A / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hj_le (by positivity)
            have : (m : ℝ) * (2 * A / (m : ℝ)) = 2 * A := by field_simp [hm0]
            linarith
          have hdiff_c : c (j + 1) - c j = 2 * A / (m : ℝ) := by
            dsimp only [c]; push_cast; ring
          have hdist : |ε * (x : ℝ) - c j| < h := by
            rw [abs_of_pos (by linarith)]; linarith
          have hφ_bd := huc (ε * (x : ℝ)) ⟨by linarith, by linarith⟩ (c j)
            ⟨hc_lo, by linarith⟩ hdist
          rw [← sub_mul, abs_mul]
          have hξ_le : |(ξ x : ℝ)| ≤ 1 := by
            rcases (isExclusionConfig_iff _).mp hξ x with h | h <;> simp [h]
          exact (mul_le_mul hφ_bd.le hξ_le (abs_nonneg _)
            ((abs_nonneg _).trans hφ_bd.le)).trans (by rw [mul_one])
      _ = ((Finset.Ioc (k j) (k (j + 1))).card : ℝ) * η₀ := by simp
  have hcard_sum : (∑ j ∈ Finset.range m, ((Finset.Ioc (k j) (k (j + 1))).card : ℝ)) =
      ((Finset.Ioc (k 0) (k m)).card : ℝ) := by
    simpa using (sum_Ioc_partition (f := fun _ : ℤ ↦ (1 : ℝ)) hk_mono m).symm
  have hcard_le : ε * ((Finset.Ioc (k 0) (k m)).card : ℝ) ≤ 3 * A := by
    have hk0 : k 0 ≤ k m :=
      Int.floor_mono (div_le_div_of_nonneg_right (by rw [hc0, hcm]; linarith) hε.le)
    have hcard_z : ((Finset.Ioc (k 0) (k m)).card : ℝ) = ((k m - k 0 : ℤ) : ℝ) := by
      rw [Int.card_Ioc]; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hk0)
    rw [hcard_z]
    have h1 : (k m : ℝ) ≤ A / ε := by simpa [k, hcm] using Int.floor_le (A / ε)
    have h2 : (-A) / ε - 1 < (k 0 : ℝ) := by simp [k, hc0, Int.sub_one_lt_floor]
    have h3 : ((k m - k 0 : ℤ) : ℝ) ≤ 2 * A / ε + 1 := by
      push_cast; rw [neg_div] at h2
      have : 2 * A / ε = A / ε + A / ε := by ring
      linarith
    calc ε * ((k m - k 0 : ℤ) : ℝ) ≤ ε * (2 * A / ε + 1) := mul_le_mul_of_nonneg_left h3 hε.le
      _ = 2 * A + ε := by field_simp [hε.ne']
      _ ≤ 3 * A := by linarith
  have hη_nn : 0 ≤ η₀ := (abs_nonneg _).trans (huc 0 ⟨by linarith, by linarith⟩ 0
    ⟨by linarith, by linarith⟩ (by
      rw [sub_self, abs_zero]; linarith [show 0 < 2 * A / (m : ℝ) by positivity])).le
  calc
    ε * |∑ j ∈ Finset.range m,
          (∑ x ∈ Finset.Ioc (k j) (k (j + 1)), φ (ε * (x : ℝ)) * (ξ x : ℝ) -
            ∑ x ∈ Finset.Ioc (k j) (k (j + 1)), φ (c j) * (ξ x : ℝ))|
        ≤ ε * ∑ j ∈ Finset.range m,
            |∑ x ∈ Finset.Ioc (k j) (k (j + 1)), φ (ε * (x : ℝ)) * (ξ x : ℝ) -
              ∑ x ∈ Finset.Ioc (k j) (k (j + 1)), φ (c j) * (ξ x : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hε.le
    _ ≤ ε * ∑ j ∈ Finset.range m, ((Finset.Ioc (k j) (k (j + 1))).card : ℝ) * η₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hε.le
    _ = (ε * ((Finset.Ioc (k 0) (k m)).card : ℝ)) * η₀ := by
          rw [← Finset.sum_mul, hcard_sum, mul_assoc]
    _ ≤ 3 * A * η₀ := mul_le_mul_of_nonneg_right hcard_le hη_nn

private lemma abs_integral_sub_step_le {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t A η₀ h : ℝ} (ht : 0 < t) (hA : 1 ≤ A)
    {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ_zero : ∀ u, u ∉ Ioc (-A) A → φ u = 0)
    (huc : ∀ u ∈ Icc (-A) A, ∀ v ∈ Icc (-A) A, |u - v| < h → |φ u - φ v| < η₀)
    {m : ℕ} (hm : 1 ≤ m) (hstep : 2 * A / (m : ℝ) < h) :
    |(∫ u : ℝ, φ u * burgersHopfLaxDensity ρ₀ t u) -
        ∑ j ∈ Finset.range m,
          φ (-A + (j : ℝ) * (2 * A / (m : ℝ))) *
            (burgersHopfLaxPotential ρ₀ t (-A + ((j + 1 : ℕ) : ℝ) * (2 * A / (m : ℝ))) -
              burgersHopfLaxPotential ρ₀ t (-A + (j : ℝ) * (2 * A / (m : ℝ))))| ≤
      2 * A * η₀ := by
  let c : ℕ → ℝ := fun j ↦ -A + (j : ℝ) * (2 * A / (m : ℝ))
  let ρt : ℝ → ℝ := burgersHopfLaxDensity ρ₀ t
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : c 0 = -A := by simp [c]
  have hcm : c m = A := by dsimp only [c]; field_simp [hm0]; ring
  have hρt_meas : Measurable ρt :=
    (measurable_burgersHopfLaxDensity hmeas hmem).comp (measurable_const.prodMk measurable_id)
  have hρt_mem : ∀ u : ℝ, ρt u ∈ Icc (0 : ℝ) 1 :=
    fun u ↦ burgersHopfLaxDensity_mem_Icc hmeas hmem t u
  have hρt_ii : ∀ a b : ℝ, IntervalIntegrable ρt volume a b :=
    fun a b ↦ intervalIntegrable_of_mem_Icc hρt_meas hρt_mem a b
  have hφρ_ii : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ φ u * ρt u) volume a b := fun a b ↦ by
    obtain ⟨M, hM⟩ :=
      (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hφc.continuousOn
    have hfin : volume (uIcc a b) ≠ ⊤ := (isCompact_uIcc.measure_lt_top (μ := volume)).ne
    refine MeasureTheory.IntegrableOn.intervalIntegrable
      ((integrableOn_const (C := max M 0) (hs := hfin)).mono'
        (hφc.measurable.mul hρt_meas).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_uIcc fun u hu ↦ ?_))
    have h1 := hM u hu
    rw [Real.norm_eq_abs] at h1 ⊢
    rw [abs_mul, abs_of_nonneg (hρt_mem u).1]
    have hM0 : |φ u| ≤ max M 0 := h1.trans (le_max_left _ _)
    nlinarith [(hρt_mem u).1, (hρt_mem u).2, abs_nonneg (φ u)]
  have hint_eq : (∫ u : ℝ, φ u * ρt u) =
      ∑ j ∈ Finset.range m, ∫ u in c j..c (j + 1), φ u * ρt u := by
    have h1 : (∫ u : ℝ, φ u * ρt u) = ∫ u in Ioc (-A) A, φ u * ρt u :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
        rw [hφ_zero u hu, zero_mul]).symm
    rw [h1, ← intervalIntegral.integral_of_le (by linarith : -A ≤ A), ← hc0, ← hcm]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ hφρ_ii _ _).symm
  have hstep_eq : (∑ j ∈ Finset.range m,
        φ (c j) * (burgersHopfLaxPotential ρ₀ t (c (j + 1)) - burgersHopfLaxPotential ρ₀ t (c j))) =
      ∑ j ∈ Finset.range m, ∫ u in c j..c (j + 1), φ (c j) * ρt u :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [burgersHopfLaxPotential_sub_eq_intervalIntegral hmeas hmem ht (c j) (c (j + 1)),
        intervalIntegral.integral_const_mul]
  rw [hint_eq, hstep_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range m,
        ((∫ u in c j..c (j + 1), φ u * ρt u) - ∫ u in c j..c (j + 1), φ (c j) * ρt u)|
        ≤ ∑ j ∈ Finset.range m,
            |(∫ u in c j..c (j + 1), φ u * ρt u) - ∫ u in c j..c (j + 1), φ (c j) * ρt u| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, (2 * A / (m : ℝ)) * η₀ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hcle : c j ≤ c (j + 1) := by
          dsimp only [c]; push_cast; linarith [show 0 ≤ 2 * A / (m : ℝ) by positivity]
        have hdiff_c : c (j + 1) - c j = 2 * A / (m : ℝ) := by
          dsimp only [c]; push_cast; ring
        have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
        have hc_lo : -A ≤ c j := by
          dsimp only [c]; nlinarith [show 0 ≤ 2 * A / (m : ℝ) by positivity]
        have hc_hi : c (j + 1) ≤ A := by
          dsimp only [c]
          have : ((j + 1 : ℕ) : ℝ) * (2 * A / (m : ℝ)) ≤ (m : ℝ) * (2 * A / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hj_le (by positivity)
          have : (m : ℝ) * (2 * A / (m : ℝ)) = 2 * A := by field_simp [hm0]
          linarith
        rw [← intervalIntegral.integral_sub (hφρ_ii _ _) ((hρt_ii _ _).const_mul _)]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := η₀)
          (f := fun u ↦ φ u * ρt u - φ (c j) * ρt u) (a := c j) (b := c (j + 1)) (fun u hu ↦ by
            rw [uIoc_of_le hcle] at hu
            rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hρt_mem u).1]
            have hdist : |u - c j| < h := by
              rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
            have hφ_bd := huc u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (c j)
              ⟨hc_lo, by linarith⟩ hdist
            nlinarith [hφ_bd.le, (hρt_mem u).1, (hρt_mem u).2, abs_nonneg (φ u - φ (c j))])
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcle), hdiff_c, mul_comm] at hbd
        exact hbd
    _ = 2 * A * η₀ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hm0]

/-- **Hydrodynamic limit of TASEP empirical pairings**: for every measurable initial profile
$\rho_0 : \mathbb{R} \to [0, 1]$, every family of full-line TASEP processes $(\eta^\varepsilon)$
whose initial empirical pairings converge in probability to $\rho_0$, every $t > 0$, and every
$\varphi \in C_c(\mathbb{R})$, the Euler-scaled empirical pairing at time $t / \varepsilon$
converges in probability to $\int \varphi(u)\,\rho(t, u)\,du$, where $\rho$ is the Hopf–Lax
Burgers entropy density `burgersHopfLaxDensity ρ₀`. -/
public theorem tendstoInMeasure_tasepEmpiricalPairing_burgersHopfLaxDensity.{u} {ρ₀ : ℝ → ℝ}
    (hmeas : Measurable ρ₀) (hmem : ∀ u : ℝ, ρ₀ u ∈ Icc (0 : ℝ) 1)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {η : ℝ → ℝ → Ω → ℤ → ℕ}
    (hη : ∀ ε : ℝ, 0 < ε → IsTASEPProcess μ (η ε))
    (hinit : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε 0 ω))
        (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * ρ₀ u))
    {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε (t / ε) ω))
      (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * burgersHopfLaxDensity ρ₀ t u) := by
  have _ : IsProbabilityMeasure μ := (hη 1 zero_lt_one).1
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hφs.isCompact.isBounded
  set A : ℝ := max R 0 + 1
  have hA : 1 ≤ A := by dsimp only [A]; linarith [le_max_right R 0]
  have hA0 : 0 < A := by linarith
  have hφ_zero : ∀ u : ℝ, u ∉ Ioc (-A) A → φ u = 0 := fun u hu ↦ by
    by_contra hne
    have hmem_cb := hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem_cb
    have hRA : R < A := by dsimp only [A]; linarith [le_max_left R 0]
    exact hu ⟨by linarith, by linarith⟩
  set η₀ : ℝ := δ / (12 * A)
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨h, hh, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -A) (b := A)).uniformContinuousOn_of_continuous hφc.continuousOn) η₀ hη₀
  have huc' : ∀ u ∈ Icc (-A) A, ∀ v ∈ Icc (-A) A, |u - v| < h → |φ u - φ v| < η₀ :=
    fun u hu v hv huv ↦ by
      simpa [Real.dist_eq] using huc u hu v hv (by simpa [Real.dist_eq] using huv)
  set m : ℕ := ⌈2 * A / h⌉₊ + 1
  have hm : 1 ≤ m := by omega
  have hstep : 2 * A / (m : ℝ) < h := by
    have hm_gt : 2 * A / h < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Nat.le_ceil (2 * A / h)]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
    linarith [(div_lt_iff₀ hh).mp hm_gt]
  let c : ℕ → ℝ := fun j ↦ -A + (j : ℝ) * (2 * A / (m : ℝ))
  set Mφ : ℝ := 1 + ∑ j ∈ Finset.range m, |φ (c j)|
  have hMφ : 0 < Mφ := by
    have : 0 ≤ ∑ j ∈ Finset.range m, |φ (c j)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [Mφ]; linarith
  have hsum_lim : Tendsto (fun ε ↦ ∑ j ∈ Finset.range m,
      μ.real {ω | δ / (2 * Mφ) ≤ |intervalCount ε (c j) (c (j + 1)) (η ε (t / ε) ω) -
        (burgersHopfLaxPotential ρ₀ t (c (j + 1)) - burgersHopfLaxPotential ρ₀ t (c j))|})
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_finset_sum_zero (Finset.range m) fun j _ ↦
      tendsto_measureReal_intervalCount_pos hmeas hmem hη hinit ht
        (by dsimp only [c]; push_cast; linarith [show 0 < 2 * A / (m : ℝ) by positivity])
        (by positivity : 0 < δ / (2 * Mφ))
  refine squeeze_zero_norm' ?_ hsum_lim
  filter_upwards [Ioo_mem_nhdsGT hA0] with ε ⟨hε, hεA⟩
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have hmac := abs_integral_sub_step_le hmeas hmem ht hA hφc hφ_zero huc' hm hstep
  have hsub : {ω | δ ≤ ‖tasepEmpiricalPairing ε φ (η ε (t / ε) ω) -
        ∫ u : ℝ, φ u * burgersHopfLaxDensity ρ₀ t u‖} ⊆
      ⋃ j ∈ Finset.range m,
        {ω | δ / (2 * Mφ) ≤ |intervalCount ε (c j) (c (j + 1)) (η ε (t / ε) ω) -
          (burgersHopfLaxPotential ρ₀ t (c (j + 1)) - burgersHopfLaxPotential ρ₀ t (c j))|} := by
    intro ω hω
    rw [mem_ofPred_eq, Real.norm_eq_abs] at hω
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    have hξ := (hη ε hε).2.1 (t / ε) (div_nonneg ht.le hε.le) ω
    have hmic := abs_empiricalPairing_sub_step_le hA hε hεA hφ_zero huc' hm hstep hξ
    let S₁ : ℝ := ∑ j ∈ Finset.range m, φ (c j) * intervalCount ε (c j) (c (j + 1)) (η ε (t / ε) ω)
    let S₂ : ℝ := ∑ j ∈ Finset.range m,
      φ (c j) * (burgersHopfLaxPotential ρ₀ t (c (j + 1)) - burgersHopfLaxPotential ρ₀ t (c j))
    have hmid : |S₁ - S₂| < δ / 2 := by
      dsimp only [S₁, S₂]; rw [← Finset.sum_sub_distrib]
      calc
        |∑ j ∈ Finset.range m,
            (φ (c j) * intervalCount ε (c j) (c (j + 1)) (η ε (t / ε) ω) -
              φ (c j) * (burgersHopfLaxPotential ρ₀ t (c (j + 1)) -
                burgersHopfLaxPotential ρ₀ t (c j)))|
            ≤ ∑ j ∈ Finset.range m,
                |φ (c j)| * |intervalCount ε (c j) (c (j + 1)) (η ε (t / ε) ω) -
                  (burgersHopfLaxPotential ρ₀ t (c (j + 1)) -
                    burgersHopfLaxPotential ρ₀ t (c j))| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, abs_mul])
        _ ≤ ∑ j ∈ Finset.range m, |φ (c j)| * (δ / (2 * Mφ)) :=
              Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_left (hnot j hj).le (abs_nonneg _)
        _ = (∑ j ∈ Finset.range m, |φ (c j)|) * (δ / (2 * Mφ)) := (Finset.sum_mul _ _ _).symm
        _ < Mφ * (δ / (2 * Mφ)) := mul_lt_mul_of_pos_right (by dsimp only [Mφ]; linarith)
              (by positivity)
        _ = δ / 2 := by field_simp [hMφ.ne']
    have h1 := abs_sub_le (tasepEmpiricalPairing ε φ (η ε (t / ε) ω)) S₁
      (∫ u : ℝ, φ u * burgersHopfLaxDensity ρ₀ t u)
    have h2 := abs_sub_le S₁ S₂ (∫ u : ℝ, φ u * burgersHopfLaxDensity ρ₀ t u)
    rw [abs_sub_comm S₂] at h2
    have h3A : 3 * A * η₀ = δ / 4 := by dsimp only [η₀]; field_simp [hA0.ne']; ring
    have h2A : 2 * A * η₀ = δ / 6 := by dsimp only [η₀]; field_simp [hA0.ne']; ring
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)

end EmpiricalPairingHydrodynamicLimit

end ProbabilityTheory
