module

public import PaperLib.Probability.DiscreteRandomMatrix.Basic

import PaperLib.Meta.Megatheorem

/-!
# Jain--Sah--Sawhney Smallest Singular Value Tail for Discrete Random Matrices

Canonical Layer 3 megatheorem formalization and standard Lean axioms optimality theory for the
Jain--Sah--Sawhney smallest singular value theorem (Jain--Sah--Sawhney 2021, *Geom. Funct. Anal.*
31, 1160--1218, Theorem 1.4). For an $n \times n$ random matrix $M$ with independent and
identically distributed entries drawn from a finitely supported Borel probability measure $\mu$ on
$\mathbb{R}$ satisfying $|\mu|_\infty < 1$, the lower tail $\mathbb{P}(\sigma_{\min}(M) \le t /
\sqrt{n})$ is bounded by $C t + (1 + \varepsilon)^n |\mu|_\infty^n$, achieving the sharp
exponential base $|\mu|_\infty$.

## Main declarations

- `ProbabilityTheory.jain_sah_sawhney_smallest_singular_value`: canonical `megatheorem` bounding
  $\mathbb{P}(\sigma_{\min}(M) \le t / \sqrt{n}) \le C t + (1 + \varepsilon)^n |\mu|_\infty^n$ for
  finitely supported laws $\mu$ with `maxPointMass μ < 1`.
- `ProbabilityTheory.jain_sah_sawhney_exp_tail`,
  `ProbabilityTheory.jain_sah_sawhney_singularity_rate`,
  `ProbabilityTheory.jain_sah_sawhney_realBernoulliMeasure_half`: `@[megatheorem_corollary]`
  consequences giving a fixed exponential decay rate $C t + e^{-c n}$, the sharp singularity bound
  $\mathbb{P}(\det M = 0) \le (1 + \varepsilon)^n |\mu|_\infty^n$ at $t = 0$, and the fair
  $\{0, 1\}$-Bernoulli specialization $C t + ((1 + \varepsilon) / 2)^n$.
- `ProbabilityTheory.maxPointMass_pow_le_measureReal_det_eq_zero_realBernoulliMeasure`,
  `ProbabilityTheory.maxPointMass_pow_le_measureReal_smin_le_zero_realBernoulliMeasure`,
  `ProbabilityTheory.not_exists_suboptimal_base_jain_sah_sawhney`: standard Lean axioms zero-row
  lower bounds
  $|\mu|_\infty^n = (1 - p)^n \le \mathbb{P}(\det M = 0) = \mathbb{P}(\sigma_{\min}(M) \le 0)$ for
  $\mu = \mathrm{Ber}(p)$ ($p \in (0, 1/2]$) and refutation of any base $\theta |\mu|_\infty$ with
  $\theta < 1$.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-! ### Canonical Jain--Sah--Sawhney Megatheorem and Corollaries -/

/-- **Jain--Sah--Sawhney smallest singular value tail bound for discrete random matrices**
(Jain--Sah--Sawhney 2021, *Geom. Funct. Anal.* 31(5), 1160--1218, Theorem 1.4). Let $\mu$ be a
Borel probability measure on $\mathbb{R}$ supported on a finite subset $S \subseteq \mathbb{R}$
($\mu(S^\complement) = 0$) with `maxPointMass μ < 1`. There exists $C > 0$ such that for every
$\varepsilon > 0$ there exists $N \ge 1$ with the property that for all $n \ge N$, every
probability space $(\Omega, P)$, every random matrix $M : \Omega \to \mathbb{R}^{n \times n}$
satisfying `IsIIDMatrix P M μ`, and every $t \ge 0$,
$\mathbb{P}(\sigma_{\min}(M) \le t / \sqrt{n}) \le C t + (1 + \varepsilon)^n |\mu|_\infty^n$. -/
megatheorem jain_sah_sawhney_smallest_singular_value.{u} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            {n : ℕ}, N ≤ n →
            ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
              ∀ {t : ℝ}, 0 ≤ t →
                P.real {ω | (M ω).smallestSingularValue ≤ t / Real.sqrt n} ≤
                  C * t + (1 + ε) ^ n * (maxPointMass μ) ^ n

/-- Fixed-rate exponential small-ball tail from `jain_sah_sawhney_smallest_singular_value`: for any
finitely supported probability measure $\mu$ on $\mathbb{R}$ with `maxPointMass μ < 1`, there exist
$c > 0$, $C > 0$, and $N \ge 1$ such that $\mathbb{P}(\sigma_{\min}(M) \le t / \sqrt{n}) \le C t +
e^{-c n}$ for all $n \ge N$ and $t \ge 0$. -/
@[megatheorem_corollary]
theorem jain_sah_sawhney_exp_tail.{u} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, N ≤ n →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
          ∀ {t : ℝ}, 0 ≤ t →
            P.real {ω | (M ω).smallestSingularValue ≤ t / Real.sqrt n} ≤
              C * t + Real.exp (-c * n) := by
  have hp_pos : 0 < maxPointMass μ := maxPointMass_pos_of_finset μ S hsupp
  set p : ℝ := maxPointMass μ
  let ε : ℝ := (1 - p) / (2 * p)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hμ_lt) (by positivity)
  let γ : ℝ := (1 + p) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith
  have hγ_eq : (1 + ε) * p = γ := by
    dsimp [ε, γ]
    field_simp [hp_pos.ne']
    ring
  let c : ℝ := -Real.log γ
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hγ_pos hγ_lt)
  obtain ⟨C, hC_pos, hjss⟩ := jain_sah_sawhney_smallest_singular_value.{u} μ hμ_lt hsupp
  obtain ⟨N, hN, hbound⟩ := hjss hε_pos
  refine ⟨c, C, N, hc_pos, hC_pos, hN, ?_⟩
  intro Ω _ P _ n hn M hM t ht
  have hle := hbound P hn hM ht
  have hexp : (1 + ε) ^ n * p ^ n = Real.exp (-c * n) := by
    rw [← mul_pow, hγ_eq]
    have hlog : γ = Real.exp (-c) := by
      dsimp [c]
      rw [neg_neg, Real.exp_log hγ_pos]
    rw [hlog, ← Real.exp_nat_mul]
    ring_nf
  rwa [hexp] at hle

/-- Asymptotically sharp singularity bound at $t = 0$ from
`jain_sah_sawhney_smallest_singular_value`: for every finitely supported probability law $\mu$ on
$\mathbb{R}$ with `maxPointMass μ < 1` and every $\varepsilon > 0$, eventually
$\mathbb{P}(\det M = 0) \le (1 + \varepsilon)^n |\mu|_\infty^n$. -/
@[megatheorem_corollary]
theorem jain_sah_sawhney_singularity_rate.{u} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, N ≤ n →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
          P.real {ω | (M ω).det = 0} ≤ (1 + ε) ^ n * (maxPointMass μ) ^ n := by
  obtain ⟨C, _, hjss⟩ := jain_sah_sawhney_smallest_singular_value.{u} μ hμ_lt hsupp
  obtain ⟨N, hN, hbound⟩ := hjss hε
  refine ⟨N, hN, ?_⟩
  intro Ω _ P _ n hn M hM
  have hn1 : 1 ≤ n := hN.trans hn
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hevent : {ω | (M ω).det = 0} =
      {ω | (M ω).smallestSingularValue ≤ (0 : ℝ) / Real.sqrt n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, zero_div,
      ← Matrix.smallestSingularValue_eq_zero_iff_det_eq_zero (M ω)]
    exact ⟨fun h0 ↦ h0.le, fun hle ↦ le_antisymm hle (M ω).smallestSingularValue_nonneg⟩
  rw [hevent]
  simpa using hbound P hn hM le_rfl

/-- Fair $\{0, 1\}$-Bernoulli specialization of `jain_sah_sawhney_smallest_singular_value`: there
exists $C > 0$ such that for every $\varepsilon > 0$ and all sufficiently large $n$,
$\mathbb{P}(\sigma_{\min}(M) \le t / \sqrt{n}) \le C t + ((1 + \varepsilon) / 2)^n$. -/
@[megatheorem_corollary]
theorem jain_sah_sawhney_realBernoulliMeasure_half.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            {n : ℕ}, N ≤ n →
            ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ},
              IsIIDMatrix P M (realBernoulliMeasure (1 / 2)) →
              ∀ {t : ℝ}, 0 ≤ t →
                P.real {ω | (M ω).smallestSingularValue ≤ t / Real.sqrt n} ≤
                  C * t + ((1 + ε) / 2) ^ n := by
  have : IsProbabilityMeasure (realBernoulliMeasure (1 / 2)) :=
    isProbabilityMeasure_realBernoulliMeasure (by norm_num) (by norm_num)
  have hmax : maxPointMass (realBernoulliMeasure (1 / 2)) < 1 := by
    rw [maxPointMass_realBernoulliMeasure_half]; norm_num
  have hsupp : (realBernoulliMeasure (1 / 2)) (({0, 1} : Finset ℝ) : Set ℝ)ᶜ = 0 := by
    simpa using realBernoulliMeasure_compl_zero_one (1 / 2)
  obtain ⟨C, hC_pos, hjss⟩ :=
    jain_sah_sawhney_smallest_singular_value.{u} (realBernoulliMeasure (1 / 2)) hmax hsupp
  refine ⟨C, hC_pos, fun {ε} hε ↦ ?_⟩
  obtain ⟨N, hN, hbound⟩ := hjss hε
  refine ⟨N, hN, ?_⟩
  intro Ω _ P _ n hn M hM t ht
  have hle := hbound P hn hM ht
  rw [maxPointMass_realBernoulliMeasure_half, ← mul_pow,
    show (1 + ε) * (1 / 2) = (1 + ε) / 2 by ring] at hle
  exact hle

/-! ### Zero-Row Lower Bound and Optimality of the Base $|\mu|_\infty$ (under standard Lean axioms)
-/

/-- Standard Lean axioms zero-row lower bound for $\mathrm{Ber}(p)$ with $p \in (0, 1/2]$: for every
  $n \ge 1$
and every random matrix $M$ satisfying `IsIIDMatrix P M (realBernoulliMeasure p)`,
$|\mathrm{Ber}(p)|_\infty^n = (1 - p)^n \le \mathbb{P}(\det M = 0)$. -/
theorem maxPointMass_pow_le_measureReal_det_eq_zero_realBernoulliMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M (realBernoulliMeasure p)) :
    (maxPointMass (realBernoulliMeasure p)) ^ n ≤ P.real {ω | (M ω).det = 0} := by
  have hp1 : p ≤ 1 := hp_half.trans (by norm_num)
  have hmax_eq : maxPointMass (realBernoulliMeasure p) = 1 - p := by
    rw [maxPointMass_realBernoulliMeasure hp0.le hp1]
    exact max_eq_right (by linarith)
  let i₀ : Fin n := ⟨0, hn⟩
  have hrow : IsIIDVec P (fun ω j ↦ M ω i₀ j) (realBernoulliMeasure p) := hM.row i₀
  let E₀ : Set Ω := ⋂ j ∈ (Finset.univ : Finset (Fin n)), (fun ω ↦ M ω i₀ j) ⁻¹' ({0} : Set ℝ)
  have hsub : E₀ ⊆ {ω | (M ω).det = 0} := fun ω hω ↦ by
    have hrow_zero : ∀ j : Fin n, M ω i₀ j = 0 := fun j ↦ by
      have hj := Set.mem_iInter₂.mp hω j (Finset.mem_univ j)
      simpa using hj
    exact Matrix.det_eq_zero_of_row_eq_zero i₀ hrow_zero
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hrow.indep_coords) Finset.univ
    (sets := fun _ ↦ ({0} : Set ℝ)) (fun _ _ ↦ measurableSet_singleton 0)
  have hcoord : ∀ j : Fin n,
      P ((fun ω ↦ M ω i₀ j) ⁻¹' ({0} : Set ℝ)) = ENNReal.ofReal (1 - p) := fun j ↦ by
    rw [← Measure.map_apply (hrow.measurable_coord j) (measurableSet_singleton 0),
      hrow.map_coord j, realBernoulliMeasure_singleton_zero]
  have hPE₀ : P E₀ = ENNReal.ofReal ((1 - p) ^ n) := by
    dsimp [E₀]
    rw [hind]
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
  have hrealE₀ : P.real E₀ = (maxPointMass (realBernoulliMeasure p)) ^ n := by
    rw [Measure.real, hPE₀, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) n), hmax_eq]
  rw [← hrealE₀]
  exact measureReal_mono hsub

/-- Zero-row small-ball lower bound at $t = 0$: for $\mu = \mathrm{Ber}(p)$ with $p \in (0, 1/2]$
and $n \ge 1$, $|\mu|_\infty^n \le \mathbb{P}(\sigma_{\min}(M) \le 0)$. -/
theorem maxPointMass_pow_le_measureReal_smin_le_zero_realBernoulliMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M (realBernoulliMeasure p)) :
    (maxPointMass (realBernoulliMeasure p)) ^ n ≤
      P.real {ω | (M ω).smallestSingularValue ≤ 0} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hevent : {ω | (M ω).smallestSingularValue ≤ 0} = {ω | (M ω).det = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Matrix.smallestSingularValue_eq_zero_iff_det_eq_zero (M ω)]
    exact ⟨fun hle ↦ le_antisymm hle (M ω).smallestSingularValue_nonneg, fun h0 ↦ h0.le⟩
  rw [hevent]
  exact maxPointMass_pow_le_measureReal_det_eq_zero_realBernoulliMeasure P hp0 hp_half hn hM

/-- Optimality of the exponential base $|\mu|_\infty$ in
`jain_sah_sawhney_smallest_singular_value`: for every $p \in (0, 1/2]$ and every $\theta < 1$, the
base $|\mu|_\infty$ for $\mu = \mathrm{Ber}(p)$ cannot be improved to $\theta |\mu|_\infty$. -/
theorem not_exists_suboptimal_base_jain_sah_sawhney {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    {θ : ℝ} (hθ : θ < 1) :
    let μ := realBernoulliMeasure p
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧
          ∀ (n : ℕ), N ≤ n →
            ∀ (t : ℝ), 0 ≤ t →
              (iidMatrixMeasure n μ).real
                {ω | (iidMatrixVar n ω).smallestSingularValue ≤ t / Real.sqrt n} ≤
                C * t + (1 + ε) ^ n * (θ * maxPointMass μ) ^ n := by
  intro μ
  have hp1 : p ≤ 1 := hp_half.trans (by norm_num)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_realBernoulliMeasure hp0.le hp1
  have hmax_eq : maxPointMass μ = 1 - p := by
    rw [maxPointMass_realBernoulliMeasure hp0.le hp1]
    exact max_eq_right (by linarith)
  have hmax_pos : 0 < maxPointMass μ := by linarith
  rintro ⟨C, _, hbound⟩
  by_cases hθ0 : θ ≤ 0
  · obtain ⟨N, hN, hNbound⟩ := hbound (ε := 1) (by norm_num)
    let n : ℕ := 2 * N + 1
    have hn_ge : N ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hupper := hNbound n hn_ge 0 le_rfl
    rw [zero_div, mul_zero, zero_add] at hupper
    have hlower := maxPointMass_pow_le_measureReal_smin_le_zero_realBernoulliMeasure
      (iidMatrixMeasure n μ) hp0 hp_half hn1 (isIIDMatrix_iidMatrixMeasure n μ)
    have hle : (maxPointMass μ) ^ n ≤ (1 + 1 : ℝ) ^ n * (θ * maxPointMass μ) ^ n :=
      hlower.trans hupper
    have hnonpos : (1 + 1 : ℝ) ^ n * (θ * maxPointMass μ) ^ n ≤ 0 := by
      have hmul_nonpos : θ * maxPointMass μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ0 hmax_pos.le
      have hodd : Odd n := ⟨N, rfl⟩
      have hpow_nonpos : (θ * maxPointMass μ) ^ n ≤ 0 := by
        rcases hmul_nonpos.lt_or_eq with hneg | hzero
        · exact (hodd.pow_neg hneg).le
        · rw [hzero, zero_pow (by omega)]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpow_nonpos
    have hpos : 0 < (maxPointMass μ) ^ n := pow_pos hmax_pos n
    linarith
  · push Not at hθ0
    let ε : ℝ := (1 - θ) / (2 * θ)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hθ) (by positivity)
    obtain ⟨N, hN, hNbound⟩ := hbound hε_pos
    have hupper := hNbound N le_rfl 0 le_rfl
    rw [zero_div, mul_zero, zero_add] at hupper
    have hlower := maxPointMass_pow_le_measureReal_smin_le_zero_realBernoulliMeasure
      (iidMatrixMeasure N μ) hp0 hp_half hN (isIIDMatrix_iidMatrixMeasure N μ)
    have hle : (maxPointMass μ) ^ N ≤ ((1 + ε) * θ) ^ N * (maxPointMass μ) ^ N := by
      have hrew : (1 + ε) ^ N * (θ * maxPointMass μ) ^ N =
          ((1 + ε) * θ) ^ N * (maxPointMass μ) ^ N := by
        rw [mul_pow, mul_pow, mul_assoc]
      exact (hlower.trans hupper).trans_eq hrew
    have hprod_eq : (1 + ε) * θ = (1 + θ) / 2 := by
      dsimp [ε]
      field_simp [hθ0.ne']
      ring
    have hprod_pos : 0 ≤ (1 + ε) * θ := by rw [hprod_eq]; linarith
    have hprod_lt : (1 + ε) * θ < 1 := by rw [hprod_eq]; linarith
    have hpow_lt : ((1 + ε) * θ) ^ N < 1 := pow_lt_one₀ hprod_pos hprod_lt (by omega)
    have hpos : 0 < (maxPointMass μ) ^ N := pow_pos hmax_pos N
    have hstrict : ((1 + ε) * θ) ^ N * (maxPointMass μ) ^ N < 1 * (maxPointMass μ) ^ N :=
      mul_lt_mul_of_pos_right hpow_lt hpos
    linarith

end ProbabilityTheory
