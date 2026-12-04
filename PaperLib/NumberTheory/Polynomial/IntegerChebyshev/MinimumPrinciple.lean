/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Polynomial.IntegerChebyshev.LogPotential

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.EReal.BigOperators

/-!
# Riemann-Sphere Minimum Principle for Weighted Logarithmic Potential Differences

Formalization of the minimum principle on $\mathbb{C}$ for weighted logarithmic potential
differences
$$A(z) = U_\mu(z) - \sum_{j \in J} c_j \log|Q_j(z)| \in [-\infty, +\infty]$$
associated to a Borel probability measure $\mu$ supported on $[a, b] \subseteq \mathbb{R}$ and a
finite family of nonzero complex polynomials $Q_j \in \mathbb{C}[X]$ of degrees $d_j \ge 1$ with
nonnegative weights $c_j \ge 0$ satisfying the degree-budget condition
$\sum_{j \in J} c_j d_j \le 1$, assuming $U_\mu(\rho) > -\infty$ at every active root $\rho$ of
$Q_j$ ($c_j > 0$).

## Main declarations

* `PaperLib.IntegerChebyshev.weightedPotentialDiff`: extended-real weighted potential difference
  $A(z) = U_\mu(z) - \sum_j c_j \log|Q_j(z)|$, with `weightedPotentialDiff_def`,
  `weightedPotentialDiff_zero_weights`, `weightedPotentialDiff_eq_top_of_eval_eq_zero`, and
  `weightedPotentialDiff_eq_coe_of_ne_bot_of_forall_ne_zero`.
* `PaperLib.IntegerChebyshev.min_sInf_Icc_neg_sum_le_weightedPotentialDiff`: the Riemann-sphere
  minimum principle $\min\{\inf_{x \in [a, b]} A(x),\, -\sum_j c_j \log|a_j|\} \le A(z)$ for all
  $z \in \mathbb{C}$.
* `PaperLib.IntegerChebyshev.le_weightedPotentialDiff_of_forall_mem_Icc`: ergonomic real-threshold
  formulation deducing $(m : \mathrm{EReal}) \le A(z)$ on $\mathbb{C}$ from $(m : \mathrm{EReal})
  \le A(x)$ on $[a, b]$ and $m \le -\sum_j c_j \log|a_j|$.
* `PaperLib.IntegerChebyshev.exists_weightedPotentialDiff_lt_min_of_gt_one`: concrete sharpness
  witness showing that the minimum principle fails at $z = 100$ when the degree-budget bound
  $\sum_j c_j d_j \le 1$ is violated ($\sum_j c_j d_j = 2$).
* `PaperLib.IntegerChebyshev.neg_one_le_weightedPotentialDiff_uniformCellMeasure_zero_one` and
  `PaperLib.IntegerChebyshev.weightedPotentialDiff_uniformCellMeasure_zero_one_half`:
  intended-domain non-vacuity and sharpness check on `uniformCellMeasure 0 1` with $Q_0(X) = X$,
  $Q_1(X) = X - 1$, and weights $c_0 = c_1 = 1/2$, attaining the global minimum $-1$ at $z = 1/2$
  despite on-interval logarithmic singularities at $0$ and $1$.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Polynomial Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.IntegerChebyshev

/-! ### 1. Weighted Potential Difference -/

section WeightedPotentialDiff

/-- Extended-real weighted logarithmic potential difference
$A(z) = U_\mu(z) - \sum_{j \in J} c_j \log|Q_j(z)| \in [-\infty, +\infty]$ of a Borel measure
$\mu$ on $\mathbb{R}$ against a finite family of complex polynomials $Q_j$ with real weights
$c_j$. -/
noncomputable def weightedPotentialDiff (μ : Measure ℝ) {J : Type*} [Fintype J] (c : J → ℝ)
    (Q : J → ℂ[X]) (z : ℂ) : EReal :=
  extLogPotential μ z - ∑ j, ((c j : ℝ) : EReal) * erealLogNorm ((Q j).eval z)

theorem weightedPotentialDiff_def (μ : Measure ℝ) {J : Type*} [Fintype J] (c : J → ℝ)
    (Q : J → ℂ[X]) (z : ℂ) :
    weightedPotentialDiff μ c Q z =
      extLogPotential μ z - ∑ j, ((c j : ℝ) : EReal) * erealLogNorm ((Q j).eval z) := by rfl

/-- With identically zero weights, `weightedPotentialDiff` reduces to `extLogPotential`. -/
@[simp, grind =]
theorem weightedPotentialDiff_zero_weights (μ : Measure ℝ) {J : Type*} [Fintype J]
    (Q : J → ℂ[X]) (z : ℂ) :
    weightedPotentialDiff μ 0 Q z = extLogPotential μ z := by
  simp [weightedPotentialDiff]

private lemma ereal_coe_mul_ne_top' {c : ℝ} {x : EReal} (hc : 0 ≤ c) (hx : x ≠ ⊤) :
    (c : EReal) * x ≠ ⊤ := by
  cases x with
  | bot =>
    rcases hc.eq_or_lt with rfl | hpos
    · simp
    · simp [EReal.coe_mul_bot_of_pos hpos]
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact (hx rfl).elim

private lemma finset_sum_ne_top_of_forall {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- At a root $z$ of $Q_{j_0}$ with positive weight $c_{j_0} > 0$, if $c_j \ge 0$ for all $j$ and
$U_\mu(z) \ne \bot$, then `weightedPotentialDiff μ c Q z = ⊤`. -/
theorem weightedPotentialDiff_eq_top_of_eval_eq_zero {μ : Measure ℝ} {J : Type*} [Fintype J]
    {c : J → ℝ} {Q : J → ℂ[X]} {z : ℂ} (hc : ∀ j, 0 ≤ c j) (hμ : extLogPotential μ z ≠ ⊥)
    {j₀ : J} (hc₀ : 0 < c j₀) (hz₀ : (Q j₀).eval z = 0) :
    weightedPotentialDiff μ c Q z = ⊤ := by
  classical
  have hterm_bot : ((c j₀ : ℝ) : EReal) * erealLogNorm ((Q j₀).eval z) = ⊥ := by
    rw [hz₀, erealLogNorm_zero, EReal.coe_mul_bot_of_pos hc₀]
  have hrest_ne_top :
      ∑ j ∈ Finset.univ.erase j₀, ((c j : ℝ) : EReal) * erealLogNorm ((Q j).eval z) ≠ ⊤ :=
    finset_sum_ne_top_of_forall _ fun j _ ↦ ereal_coe_mul_ne_top' (hc j) (erealLogNorm_ne_top _)
  have hbot_add : ∀ {y : EReal}, y ≠ ⊤ → (⊥ : EReal) + y = ⊥ := fun {y} hy ↦ by
    cases y with
    | bot => rfl
    | coe _ => rfl
    | top => exact (hy rfl).elim
  have hsum_bot : (∑ j, ((c j : ℝ) : EReal) * erealLogNorm ((Q j).eval z)) = ⊥ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hterm_bot, hbot_add hrest_ne_top]
  rw [weightedPotentialDiff, hsum_bot, EReal.sub_bot hμ]

/-- When $\mu$ is a finite Borel measure vanishing outside $[a, b]$, $c_j \ge 0$ for all $j$,
$U_\mu(z) \ne \bot$, and $Q_j(z) \ne 0$ whenever $c_j > 0$, `weightedPotentialDiff μ c Q z`
coincides with the finite real difference $U_\mu(z) - \sum_j c_j \log|Q_j(z)|$ coerced to
$\mathrm{EReal}$. -/
theorem weightedPotentialDiff_eq_coe_of_ne_bot_of_forall_ne_zero {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ}
    {Q : J → ℂ[X]} (hc : ∀ j, 0 ≤ c j) {z : ℂ} (hμ : extLogPotential μ z ≠ ⊥)
    (hQ : ∀ j, 0 < c j → (Q j).eval z ≠ 0) :
    weightedPotentialDiff μ c Q z =
      ((realLogPotential μ z - ∑ j, c j * Real.log ‖(Q j).eval z‖ : ℝ) : EReal) := by
  have hpot := (integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot hsupp hμ).2.2
  have hsum : (∑ j, ((c j : ℝ) : EReal) * erealLogNorm ((Q j).eval z)) =
      ((∑ j, c j * Real.log ‖(Q j).eval z‖ : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (hc j).eq_or_lt with hcj | hcj
    · simp [← hcj]
    · rw [erealLogNorm_eq_coe_log (hQ j hcj), EReal.coe_mul]
  rw [weightedPotentialDiff, hpot, hsum, EReal.coe_sub]

end WeightedPotentialDiff

/-! ### 2. Riemann-Sphere Minimum Principle -/

section MinimumPrinciple

private noncomputable def realPhi {J : Type*} [Fintype J] (c : J → ℝ) (Q : J → ℂ[X]) (z : ℂ) : ℝ :=
  ∑ j, c j * Real.log ‖(Q j).eval z‖

private noncomputable def realPotDiff (μ : Measure ℝ) {J : Type*} [Fintype J] (c : J → ℝ)
    (Q : J → ℂ[X]) (z : ℂ) : ℝ :=
  realLogPotential μ z - realPhi c Q z

private noncomputable def distIcc (a b : ℝ) (z : ℂ) : ℝ :=
  ‖z - (projIccReal a b z : ℂ)‖

private lemma continuous_projIccReal (a b : ℝ) : Continuous (projIccReal a b) := by
  rw [show projIccReal a b = fun z : ℂ ↦ min b (max a z.re) from funext (projIccReal_def a b)]
  exact continuous_const.min (continuous_const.max Complex.continuous_re)

private lemma continuous_distIcc (a b : ℝ) : Continuous (distIcc a b) :=
  (continuous_id.sub (Complex.continuous_ofReal.comp (continuous_projIccReal a b))).norm

private lemma distIcc_pos_iff {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    0 < distIcc a b z ↔ ∀ t ∈ Icc a b, z ≠ (t : ℂ) := by
  constructor
  · intro hpos t ht rfl
    rw [distIcc, projIccReal_ofReal_of_mem ht, sub_self, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hz
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hz _ (projIccReal_mem_Icc hab z)))

private lemma continuousAt_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z₀) : ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {K : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) : ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma on_Icc_realPotDiff_ge {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ} {Q : J → ℂ[X]}
    (hc : ∀ j, 0 ≤ c j) {m : ℝ}
    (hm_Icc : ∀ x ∈ Icc a b, (m : EReal) ≤ weightedPotentialDiff μ c Q (x : ℂ))
    {p : ℝ} (hp : p ∈ Icc a b) (hQp : ∀ j, 0 < c j → (Q j).eval (p : ℂ) ≠ 0) :
    extLogPotential μ (p : ℂ) ≠ ⊥ ∧ m ≤ realPotDiff μ c Q (p : ℂ) := by
  have hsum : (∑ j, ((c j : ℝ) : EReal) * erealLogNorm ((Q j).eval (p : ℂ))) =
      (realPhi c Q (p : ℂ) : EReal) := by
    rw [realPhi, EReal.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (hc j).eq_or_lt with hcj | hcj
    · simp [← hcj]
    · rw [erealLogNorm_eq_coe_log (hQp j hcj), EReal.coe_mul]
  have hne_bot : extLogPotential μ (p : ℂ) ≠ ⊥ := by
    intro hbot
    have hle := hm_Icc p hp
    rw [weightedPotentialDiff, hbot, hsum, EReal.bot_sub] at hle
    exact EReal.coe_ne_bot m (le_bot_iff.mp hle)
  have heq := weightedPotentialDiff_eq_coe_of_ne_bot_of_forall_ne_zero hsupp hc hne_bot hQp
  have hle := hm_Icc p hp
  rw [heq, EReal.coe_le_coe_iff] at hle
  exact ⟨hne_bot, hle⟩

private lemma realLogPotential_proj_le {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : 0 < distIcc a b z)
    (hp_ne_bot : extLogPotential μ (projIccReal a b z : ℂ) ≠ ⊥) :
    realLogPotential μ (projIccReal a b z : ℂ) ≤ realLogPotential μ z := by
  have hle := extLogPotential_projIccReal_le hab hsupp z
  rw [(integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot hsupp hp_ne_bot).2.2,
    extLogPotential_eq_coe_realLogPotential_of_notMem hsupp ((distIcc_pos_iff hab z).mp hz),
    EReal.coe_le_coe_iff] at hle
  exact hle

private lemma exists_local_radius_Icc {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ}
    {Q : J → ℂ[X]} (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 1 ≤ (Q j).natDegree)
    (hfin : ∀ j, 0 < c j → ∀ ρ ∈ (Q j).roots, extLogPotential μ ρ ≠ ⊥) {m ε : ℝ} (hε : 0 < ε)
    (hm_Icc : ∀ x ∈ Icc a b, (m : EReal) ≤ weightedPotentialDiff μ c Q (x : ℂ))
    (x₀ : ℝ) (hx₀ : x₀ ∈ Icc a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z - (x₀ : ℂ)‖ < r → 0 < distIcc a b z →
      (∀ j, 0 < c j → (Q j).eval z ≠ 0) ∧ m - ε ≤ realPotDiff μ c Q z := by
  have hQ_nz : ∀ j, Q j ≠ 0 := fun j h0 ↦ by have := hd j; simp [h0] at this
  let k : J → ℕ := fun j ↦ (Q j).rootMultiplicity (x₀ : ℂ)
  have hexG : ∀ j, ∃ G : ℂ[X],
      Q j = (X - C (x₀ : ℂ)) ^ k j * G ∧ ¬ (X - C (x₀ : ℂ)) ∣ G := fun j ↦
    (Q j).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (hQ_nz j) (x₀ : ℂ)
  choose G hQG hG_ndvd using hexG
  have hG_nz0 : ∀ j, (G j).eval (x₀ : ℂ) ≠ 0 := fun j hev ↦
    hG_ndvd j (dvd_iff_isRoot.mpr hev)
  have hev_G : ∀ᶠ w in 𝓝 (x₀ : ℂ), ∀ j, (G j).eval w ≠ 0 :=
    eventually_all.mpr fun j ↦ (G j).continuous.continuousAt.eventually_ne (hG_nz0 j)
  obtain ⟨r₀, hr₀_pos, hr₀_G⟩ := Metric.eventually_nhds_iff_ball.mp hev_G
  let C₀ : ℝ := ∑ j, c j * (k j : ℝ)
  let Ψ : ℂ → ℝ := fun w ↦ ∑ j, c j * Real.log ‖(G j).eval w‖
  have hΨ_cont : ContinuousAt Ψ (x₀ : ℂ) :=
    continuousAt_finset_sum_aux Finset.univ fun j _ ↦ continuousAt_const.mul
      (ContinuousAt.log (G j).continuous.norm.continuousAt (norm_ne_zero_iff.mpr (hG_nz0 j)))
  have hPhi_decomp : ∀ w ∈ ball (x₀ : ℂ) r₀, w ≠ (x₀ : ℂ) →
      (∀ j, (Q j).eval w ≠ 0) ∧
        realPhi c Q w = C₀ * Real.log ‖w - (x₀ : ℂ)‖ + Ψ w := by
    intro w hw hwx
    have hsub_nz : w - (x₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hwx
    have hQ_ev : ∀ j, (Q j).eval w = (w - (x₀ : ℂ)) ^ k j * (G j).eval w := fun j ↦ by
      conv_lhs => rw [hQG j]
      simp
    refine ⟨fun j ↦ by rw [hQ_ev j]; exact mul_ne_zero (pow_ne_zero _ hsub_nz) (hr₀_G w hw j), ?_⟩
    dsimp only [realPhi, C₀, Ψ]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hQ_ev j, norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hsub_nz))
        (norm_ne_zero_iff.mpr (hr₀_G w hw j)),
      Real.log_pow]
    ring
  have hC0_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (Nat.cast_nonneg _)
  rcases hC0_nonneg.eq_or_lt with hC0 | hC0_pos
  · obtain ⟨r_ψ, hr_ψ_pos, hr_ψ⟩ :=
      Metric.continuousAt_iff.mp hΨ_cont (ε / 2) (half_pos hε)
    let r₁ : ℝ := min r₀ r_ψ
    refine ⟨r₁, lt_min hr₀_pos hr_ψ_pos, fun z hz_lt hz_dist ↦ ?_⟩
    have hz_r0 : z ∈ ball (x₀ : ℂ) r₀ := mem_ball_iff_norm.mpr (hz_lt.trans_le (min_le_left _ _))
    have hC0_zero : ∀ j, 0 < c j → k j = 0 := by
      intro j hcj
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ ↦ mul_nonneg (hc i) (Nat.cast_nonneg (k i))).mp hC0.symm j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hall with hc0 | hk0
      · linarith
      · exact Nat.cast_eq_zero.mp hk0
    have hPhi_eq_Ψ : ∀ w ∈ ball (x₀ : ℂ) r₀,
        (∀ j, 0 < c j → (Q j).eval w ≠ 0) ∧ realPhi c Q w = Ψ w := by
      intro w hw
      refine ⟨fun j hcj ↦ ?_, Finset.sum_congr rfl fun j _ ↦ ?_⟩
      · have hQG0 : Q j = G j := by rw [hQG j, hC0_zero j hcj, pow_zero, one_mul]
        rw [hQG0]; exact hr₀_G w hw j
      · rcases (hc j).eq_or_lt with hcj | hcj
        · simp [← hcj]
        · have hQG0 : Q j = G j := by rw [hQG j, hC0_zero j hcj, pow_zero, one_mul]
          rw [hQG0]
    let p := projIccReal a b z
    have hp_mem : p ∈ Icc a b := projIccReal_mem_Icc hab z
    have hp_lt : ‖(p : ℂ) - (x₀ : ℂ)‖ < r₁ :=
      (norm_projIccReal_sub_le hab z hx₀).trans_lt hz_lt
    have hp_r0 : (p : ℂ) ∈ ball (x₀ : ℂ) r₀ :=
      mem_ball_iff_norm.mpr (hp_lt.trans_le (min_le_left _ _))
    obtain ⟨hp_ne_bot, hm_p⟩ := on_Icc_realPotDiff_ge hsupp hc hm_Icc hp_mem (hPhi_eq_Ψ _ hp_r0).1
    have hpot_le := realLogPotential_proj_le hab hsupp hz_dist hp_ne_bot
    have hΨ_z : |Ψ z - Ψ (x₀ : ℂ)| < ε / 2 := by
      have hd_z : dist z (x₀ : ℂ) < r_ψ := by
        rw [dist_eq_norm]; exact hz_lt.trans_le (min_le_right _ _)
      simpa [Real.dist_eq] using hr_ψ hd_z
    have hΨ_p : |Ψ (p : ℂ) - Ψ (x₀ : ℂ)| < ε / 2 := by
      have hd_p : dist (p : ℂ) (x₀ : ℂ) < r_ψ := by
        rw [dist_eq_norm]; exact hp_lt.trans_le (min_le_right _ _)
      simpa [Real.dist_eq] using hr_ψ hd_p
    refine ⟨(hPhi_eq_Ψ z hz_r0).1, ?_⟩
    rw [realPotDiff, (hPhi_eq_Ψ z hz_r0).2]
    rw [realPotDiff, (hPhi_eq_Ψ (p : ℂ) hp_r0).2] at hm_p
    linarith [abs_lt.mp hΨ_z, abs_lt.mp hΨ_p]
  · have hex_root : ∃ j₀, 0 < c j₀ ∧ (x₀ : ℂ) ∈ (Q j₀).roots := by
      by_contra hall
      push Not at hall
      have hsum0 : C₀ = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rcases (hc j).eq_or_lt with hcj | hcj
        · simp [← hcj]
        · have hnot : (x₀ : ℂ) ∉ (Q j).roots := hall j hcj
          have hk0 : k j = 0 :=
            Polynomial.rootMultiplicity_eq_zero fun hroot ↦
              hnot ((mem_roots (hQ_nz j)).mpr hroot)
          simp [hk0]
      linarith
    obtain ⟨j₀, hcj₀, hx0_root⟩ := hex_root
    obtain ⟨hint_x0, hzero_x0, _⟩ :=
      integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot hsupp (hfin j₀ hcj₀ _ hx0_root)
    let δ : ℝ := min (1 / 4) (ε / (8 * C₀))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / (8 * C₀) := min_le_right _ _
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have hC0_log_δ : C₀ * Real.log ((1 - δ)⁻¹) < ε / 2 := by
      have hlog1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mδ_pos)
      have hinv_eq : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp [h1mδ_pos.ne']; ring
      have hinv_le : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
        rw [hinv_eq, div_le_iff₀ h1mδ_pos]; nlinarith
      have h2 : C₀ * (2 * δ) ≤ ε / 4 := by
        have hC0_ne : C₀ ≠ 0 := hC0_pos.ne'
        calc C₀ * (2 * δ) = 2 * (C₀ * δ) := by ring
          _ ≤ 2 * (C₀ * (ε / (8 * C₀))) := by gcongr
          _ = ε / 4 := by field_simp [hC0_ne]; ring
      nlinarith [mul_le_mul_of_nonneg_left (hlog1.trans hinv_le) hC0_pos.le]
    obtain ⟨r_ψ, hr_ψ_pos, hr_ψ⟩ :=
      Metric.continuousAt_iff.mp hΨ_cont (ε / 4) (by positivity)
    let B₀ : ℝ := max 0 (m - ε - realLogPotential μ (x₀ : ℂ) -
      Real.log (δ / (1 + δ)) + Ψ (x₀ : ℂ) + ε / 4)
    let r₁ : ℝ := min (min (r₀ / 2) (r_ψ / 2)) (Real.exp (-B₀ / C₀))
    have hr₁_pos : 0 < r₁ := lt_min (lt_min (half_pos hr₀_pos) (half_pos hr_ψ_pos))
      (Real.exp_pos _)
    refine ⟨r₁, hr₁_pos, fun z hz_lt hz_dist ↦ ?_⟩
    have hz_ne_x0 : z ≠ (x₀ : ℂ) := ((distIcc_pos_iff hab z).mp hz_dist) x₀ hx₀
    have hz_pos : 0 < ‖z - (x₀ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_x0)
    have hz_r0 : z ∈ ball (x₀ : ℂ) r₀ :=
      mem_ball_iff_norm.mpr (hz_lt.trans_le ((min_le_left _ _).trans
        ((min_le_left _ _).trans (by linarith))))
    obtain ⟨hz_Qnz, hz_Phi⟩ := hPhi_decomp z hz_r0 hz_ne_x0
    have hΨ_z : |Ψ z - Ψ (x₀ : ℂ)| < ε / 4 := by
      have hlt_rψ : dist z (x₀ : ℂ) < r_ψ := by
        rw [dist_eq_norm]
        exact hz_lt.trans ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
      simpa [Real.dist_eq] using hr_ψ hlt_rψ
    refine ⟨fun j _ ↦ hz_Qnz j, ?_⟩
    let p := projIccReal a b z
    have hp_mem : p ∈ Icc a b := projIccReal_mem_Icc hab z
    rcases le_or_gt (δ * ‖z - (x₀ : ℂ)‖) ‖z - (p : ℂ)‖ with hcone | hcone
    · have hae_mem : ∀ᵐ (t : ℝ) ∂μ, t ∈ Icc a b := ae_iff.mpr hsupp
      have hae_nx0 : ∀ᵐ (t : ℝ) ∂μ, (t : ℂ) ≠ (x₀ : ℂ) := by
        rw [ae_iff]; convert hzero_x0 using 2; ext t; simp
      have hz_int : Integrable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) μ :=
        (integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot hsupp
          (extLogPotential_ne_bot_of_notMem hsupp ((distIcc_pos_iff hab z).mp hz_dist))).1
      have hδ1_pos : 0 < δ / (1 + δ) := div_pos hδ_pos (by linarith)
      have hae_log : ∀ᵐ (t : ℝ) ∂μ,
          Real.log (δ / (1 + δ)) + Real.log ‖(x₀ : ℂ) - (t : ℂ)‖ ≤
            Real.log ‖z - (t : ℂ)‖ := by
        filter_upwards [hae_mem, hae_nx0] with t ht htx0
        have hzt : δ * ‖z - (x₀ : ℂ)‖ ≤ ‖z - (t : ℂ)‖ :=
          hcone.trans (norm_sub_projIccReal_le_norm_sub hab z ht)
        have htri : ‖(x₀ : ℂ) - (t : ℂ)‖ ≤ ‖z - (x₀ : ℂ)‖ + ‖z - (t : ℂ)‖ := by
          have h := norm_add_le ((x₀ : ℂ) - z) (z - (t : ℂ))
          rwa [sub_add_sub_cancel, norm_sub_rev (x₀ : ℂ) z] at h
        have hx0t_pos : 0 < ‖(x₀ : ℂ) - (t : ℂ)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr htx0.symm)
        have hmul_le : δ / (1 + δ) * ‖(x₀ : ℂ) - (t : ℂ)‖ ≤ ‖z - (t : ℂ)‖ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + δ)]
          nlinarith [mul_le_mul_of_nonneg_left htri hδ_pos.le]
        rw [← Real.log_mul hδ1_pos.ne' hx0t_pos.ne']
        exact Real.log_le_log (mul_pos hδ1_pos hx0t_pos) hmul_le
      have hpot_z : Real.log (δ / (1 + δ)) + realLogPotential μ (x₀ : ℂ) ≤
          realLogPotential μ z := by
        have hint_lhs : Integrable (fun t : ℝ ↦
            Real.log (δ / (1 + δ)) + Real.log ‖(x₀ : ℂ) - (t : ℂ)‖) μ :=
          (integrable_const _).fun_add hint_x0
        have hmono := integral_mono_ae hint_lhs hz_int hae_log
        rw [integral_add (integrable_const _) hint_x0, integral_const, probReal_univ,
          one_smul, ← realLogPotential_def, ← realLogPotential_def] at hmono
        exact hmono
      have hlog_r1 : C₀ * Real.log ‖z - (x₀ : ℂ)‖ ≤ -B₀ := by
        have hle_exp : ‖z - (x₀ : ℂ)‖ ≤ Real.exp (-B₀ / C₀) :=
          hz_lt.le.trans (min_le_right _ _)
        have hlog_le : Real.log ‖z - (x₀ : ℂ)‖ ≤ -B₀ / C₀ :=
          (Real.log_le_log hz_pos hle_exp).trans_eq (Real.log_exp _)
        have := mul_le_mul_of_nonneg_left hlog_le hC0_pos.le
        rwa [mul_div_cancel₀ _ hC0_pos.ne'] at this
      have hB0_ge : m - ε - realLogPotential μ (x₀ : ℂ) -
          Real.log (δ / (1 + δ)) + Ψ (x₀ : ℂ) + ε / 4 ≤ B₀ := le_max_right _ _
      rw [realPotDiff, hz_Phi]
      linarith [abs_lt.mp hΨ_z]
    · have htri : ‖z - (x₀ : ℂ)‖ ≤ ‖z - (p : ℂ)‖ + ‖(p : ℂ) - (x₀ : ℂ)‖ := by
        have h := norm_add_le (z - (p : ℂ)) ((p : ℂ) - (x₀ : ℂ))
        rwa [sub_add_sub_cancel] at h
      have hp_lower : (1 - δ) * ‖z - (x₀ : ℂ)‖ < ‖(p : ℂ) - (x₀ : ℂ)‖ := by nlinarith
      have hp_pos : 0 < ‖(p : ℂ) - (x₀ : ℂ)‖ := (mul_pos h1mδ_pos hz_pos).trans hp_lower
      have hp_ne_x0 : (p : ℂ) ≠ (x₀ : ℂ) := sub_ne_zero.mp (norm_pos_iff.mp hp_pos)
      have hp_lt_r1 : ‖(p : ℂ) - (x₀ : ℂ)‖ < r₁ :=
        (norm_projIccReal_sub_le hab z hx₀).trans_lt hz_lt
      have hp_r0 : (p : ℂ) ∈ ball (x₀ : ℂ) r₀ :=
        mem_ball_iff_norm.mpr (hp_lt_r1.trans_le ((min_le_left _ _).trans
          ((min_le_left _ _).trans (by linarith))))
      obtain ⟨hp_Qnz, hp_Phi⟩ := hPhi_decomp (p : ℂ) hp_r0 hp_ne_x0
      obtain ⟨hp_ne_bot, hm_p⟩ :=
        on_Icc_realPotDiff_ge hsupp hc hm_Icc hp_mem (fun j _ ↦ hp_Qnz j)
      have hpot_le := realLogPotential_proj_le hab hsupp hz_dist hp_ne_bot
      have hΨ_p : |Ψ (p : ℂ) - Ψ (x₀ : ℂ)| < ε / 4 := by
        have hlt_rψ : dist (p : ℂ) (x₀ : ℂ) < r_ψ := by
          rw [dist_eq_norm]
          exact hp_lt_r1.trans
            ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
        simpa [Real.dist_eq] using hr_ψ hlt_rψ
      have hlog_zp : C₀ * Real.log ‖z - (x₀ : ℂ)‖ ≤
          C₀ * Real.log ‖(p : ℂ) - (x₀ : ℂ)‖ + C₀ * Real.log ((1 - δ)⁻¹) := by
        have hdiv : ‖z - (x₀ : ℂ)‖ ≤ (1 - δ)⁻¹ * ‖(p : ℂ) - (x₀ : ℂ)‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ h1mδ_pos, mul_comm]; exact hp_lower.le
        have hlog := Real.log_le_log hz_pos hdiv
        rw [Real.log_mul (inv_ne_zero h1mδ_pos.ne') hp_pos.ne'] at hlog
        nlinarith [mul_le_mul_of_nonneg_left hlog hC0_pos.le]
      rw [realPotDiff, hz_Phi]
      rw [realPotDiff, hp_Phi] at hm_p
      linarith [abs_lt.mp hΨ_z, abs_lt.mp hΨ_p]

private lemma exists_strip_Icc {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ} {Q : J → ℂ[X]}
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 1 ≤ (Q j).natDegree)
    (hfin : ∀ j, 0 < c j → ∀ ρ ∈ (Q j).roots, extLogPotential μ ρ ≠ ⊥) {m ε : ℝ} (hε : 0 < ε)
    (hm_Icc : ∀ x ∈ Icc a b, (m : EReal) ≤ weightedPotentialDiff μ c Q (x : ℂ)) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ z : ℂ, 0 < distIcc a b z → distIcc a b z ≤ η₁ →
      (∀ j, 0 < c j → (Q j).eval z ≠ 0) ∧ m - ε ≤ realPotDiff μ c Q z := by
  classical
  choose r hr_pos hr_prop using fun x : Icc a b ↦
    exists_local_radius_Icc hab hsupp hc hd hfin hε hm_Icc x.1 x.2
  have hcov : Icc a b ⊆ ⋃ x : Icc a b, Metric.ball (x.1 : ℝ) (r x / 3) := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (div_pos (hr_pos ⟨y, hy⟩) (by norm_num))⟩
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc a b ↦ Metric.ball (x.1 : ℝ) (r x / 3)) (fun _ ↦ isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    have ha_mem := ht_cov (left_mem_Icc.mpr hab)
    rw [mem_iUnion₂] at ha_mem
    obtain ⟨x, hx, _⟩ := ha_mem
    exact ⟨x, hx⟩
  let η₁ : ℝ := t.inf' ht_ne fun x ↦ r x / 3
  have hη₁_pos : 0 < η₁ :=
    (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ div_pos (hr_pos x) (by norm_num)
  refine ⟨η₁, hη₁_pos, fun z hz_pos hz_le ↦ ?_⟩
  let p := projIccReal a b z
  have hp_cov := ht_cov (projIccReal_mem_Icc hab z)
  rw [mem_iUnion₂] at hp_cov
  obtain ⟨x, hx_t, hp_ball⟩ := hp_cov
  rw [Metric.mem_ball, Real.dist_eq] at hp_ball
  have hη_le : η₁ ≤ r x / 3 := Finset.inf'_le _ hx_t
  have hz_ball : ‖z - (x.1 : ℂ)‖ < r x := by
    have htri := norm_add_le (z - (p : ℂ)) ((p : ℂ) - (x.1 : ℂ))
    rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
    change ‖z - (x.1 : ℂ)‖ ≤ distIcc a b z + |p - x.1| at htri
    linarith [hr_pos x]
  exact hr_prop x z hz_ball hz_pos

private lemma exists_radius_off_root {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ} {Q : J → ℂ[X]}
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 1 ≤ (Q j).natDegree) (m : ℝ) {ρ : ℂ}
    (hρ_dist : 0 < distIcc a b ρ) (hρ_act : ∃ j, 0 < c j ∧ (Q j).eval ρ = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, 0 < ‖z - ρ‖ → ‖z - ρ‖ ≤ r →
      (∀ j, 0 < c j → (Q j).eval z ≠ 0) ∧ m ≤ realPotDiff μ c Q z := by
  have hQ_nz : ∀ j, Q j ≠ 0 := fun j h0 ↦ by have := hd j; simp [h0] at this
  obtain ⟨j₀, hcj₀, hρ_ev0⟩ := hρ_act
  let k : J → ℕ := fun j ↦ (Q j).rootMultiplicity ρ
  choose G hQG hG_ndvd using fun j ↦
    (Q j).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (hQ_nz j) ρ
  have hG_nz0 : ∀ j, (G j).eval ρ ≠ 0 := fun j hev ↦ hG_ndvd j (dvd_iff_isRoot.mpr hev)
  have hev_G : ∀ᶠ w in 𝓝 ρ, ∀ j, (G j).eval w ≠ 0 :=
    eventually_all.mpr fun j ↦ (G j).continuous.continuousAt.eventually_ne (hG_nz0 j)
  obtain ⟨r₀, hr₀_pos, hr₀_G⟩ := Metric.eventually_nhds_iff_ball.mp hev_G
  have hs_open : IsOpen {z : ℂ | ∀ t ∈ Icc a b, z ≠ (t : ℂ)} := by
    have hset : {z : ℂ | ∀ t ∈ Icc a b, z ≠ (t : ℂ)} = {z : ℂ | 0 < distIcc a b z} := by
      ext z; exact (distIcc_pos_iff hab z).symm
    rw [hset]
    exact isOpen_lt continuous_const (continuous_distIcc a b)
  have hpot_cont : ContinuousAt (realLogPotential μ) ρ :=
    (continuousOn_realLogPotential hsupp).continuousAt
      (hs_open.mem_nhds ((distIcc_pos_iff hab ρ).mp hρ_dist))
  obtain ⟨r_u, hr_u_pos, hr_u⟩ := Metric.continuousAt_iff.mp hpot_cont 1 zero_lt_one
  let Ψ : ℂ → ℝ := fun w ↦ ∑ j, c j * Real.log ‖(G j).eval w‖
  have hΨ_cont : ContinuousAt Ψ ρ :=
    continuousAt_finset_sum_aux Finset.univ fun j _ ↦ continuousAt_const.mul
      (ContinuousAt.log (G j).continuous.norm.continuousAt (norm_ne_zero_iff.mpr (hG_nz0 j)))
  obtain ⟨r_ψ, hr_ψ_pos, hr_ψ⟩ := Metric.continuousAt_iff.mp hΨ_cont 1 zero_lt_one
  let C₀ : ℝ := ∑ j, c j * (k j : ℝ)
  have hkj₀ : 1 ≤ k j₀ := by
    have hne0 : k j₀ ≠ 0 := fun hk0 ↦ by
      have h1 := hQG j₀
      change Q j₀ = (X - C ρ) ^ k j₀ * G j₀ at h1
      rw [hk0, pow_zero, one_mul] at h1
      exact hG_nz0 j₀ (h1 ▸ hρ_ev0)
    omega
  have hC0_pos : 0 < C₀ := by
    refine lt_of_lt_of_le (by positivity : 0 < c j₀ * (k j₀ : ℝ)) ?_
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc j) (Nat.cast_nonneg _))
      (Finset.mem_univ j₀)
  let B₀ : ℝ := max 0 (m - (realLogPotential μ ρ - 1) + Ψ ρ + 1)
  let r₁ : ℝ := min (min (r₀ / 2) (min (r_u / 2) (r_ψ / 2))) (Real.exp (-B₀ / C₀))
  have hr₁_pos : 0 < r₁ := lt_min
    (lt_min (half_pos hr₀_pos) (lt_min (half_pos hr_u_pos) (half_pos hr_ψ_pos))) (Real.exp_pos _)
  refine ⟨r₁, hr₁_pos, fun z hz_pos hz_le ↦ ?_⟩
  have hsub_nz : z - ρ ≠ 0 := norm_pos_iff.mp hz_pos
  have hz_r0 : z ∈ ball ρ r₀ := mem_ball_iff_norm.mpr
    (hz_le.trans_lt ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))))
  have hQ_ev : ∀ j, (Q j).eval z = (z - ρ) ^ k j * (G j).eval z := fun j ↦ by
    conv_lhs => rw [hQG j]; simp
  have hz_Qnz : ∀ j, (Q j).eval z ≠ 0 := fun j ↦ by
    rw [hQ_ev j]; exact mul_ne_zero (pow_ne_zero _ hsub_nz) (hr₀_G z hz_r0 j)
  have hz_Phi : realPhi c Q z = C₀ * Real.log ‖z - ρ‖ + Ψ z := by
    dsimp only [realPhi, C₀, Ψ]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hQ_ev j, norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero _ hz_pos.ne') (norm_ne_zero_iff.mpr (hr₀_G z hz_r0 j)),
      Real.log_pow]
    ring
  have hu_lt : |realLogPotential μ z - realLogPotential μ ρ| < 1 := by
    have hlt_ru : dist z ρ < r_u := by
      rw [dist_eq_norm]
      exact hz_le.trans_lt ((min_le_left _ _).trans_lt
        ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))))
    simpa [Real.dist_eq] using hr_u hlt_ru
  have hψ_lt : |Ψ z - Ψ ρ| < 1 := by
    have hlt_rψ : dist z ρ < r_ψ := by
      rw [dist_eq_norm]
      exact hz_le.trans_lt ((min_le_left _ _).trans_lt
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))))
    simpa [Real.dist_eq] using hr_ψ hlt_rψ
  have hlog_le : C₀ * Real.log ‖z - ρ‖ ≤ -B₀ := by
    have h1 : Real.log ‖z - ρ‖ ≤ -B₀ / C₀ :=
      (Real.log_le_log hz_pos (hz_le.trans (min_le_right _ _))).trans_eq (Real.log_exp _)
    have := mul_le_mul_of_nonneg_left h1 hC0_pos.le
    rwa [mul_div_cancel₀ _ hC0_pos.ne'] at this
  have hB0_ge : m - (realLogPotential μ ρ - 1) + Ψ ρ + 1 ≤ B₀ := le_max_right _ _
  refine ⟨fun j _ ↦ hz_Qnz j, ?_⟩
  rw [realPotDiff, hz_Phi]
  linarith [abs_lt.mp hu_lt, abs_lt.mp hψ_lt]

private lemma multiset_norm_prod' (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun w ↦ ‖w‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma multiset_le_sum_of_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) {a : ℝ}
    (ha : a ∈ s) : a ≤ s.sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons]
  exact le_add_of_nonneg_right (Multiset.sum_nonneg fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy))

private lemma multiset_prod_le_pow_card {s : Multiset ℝ} {B : ℝ} (h0 : ∀ x ∈ s, 0 ≤ x)
    (hB : ∀ x ∈ s, x ≤ B) : s.prod ≤ B ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha0 := h0 a (Multiset.mem_cons_self a s)
    have haB := hB a (Multiset.mem_cons_self a s)
    have hs0 : 0 ≤ s.prod := Multiset.prod_nonneg fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul haB
      (ih (fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hB x (Multiset.mem_cons_of_mem hx))) hs0 (ha0.trans haB)

private lemma exists_radius_infty {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ}
    {Q : J → ℂ[X]} (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 1 ≤ (Q j).natDegree)
    (hB : ∑ j, c j * ((Q j).natDegree : ℝ) ≤ 1) {m ε : ℝ} (hε : 0 < ε)
    (hm_lead : m ≤ -∑ j, c j * Real.log ‖(Q j).leadingCoeff‖) (R₀ : ℝ) :
    ∃ R_inf : ℝ, R₀ < R_inf ∧ 0 < R_inf ∧ ∀ z : ℂ, R_inf ≤ ‖z‖ →
      0 < distIcc a b z ∧ (∀ j, 0 < c j → (Q j).eval z ≠ 0) ∧ m - ε ≤ realPotDiff μ c Q z := by
  have hQ_nz : ∀ j, Q j ≠ 0 := fun j h0 ↦ by have := hd j; simp [h0] at this
  let Lab : ℝ := max |a| |b| + 1
  have hLab_pos : 1 ≤ Lab := by linarith [abs_nonneg a, le_max_left |a| |b|]
  have hmap_nn : ∀ j : J, ∀ x ∈ (Q j).roots.map (fun w : ℂ ↦ ‖w‖), 0 ≤ x := fun j x hx ↦ by
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg w
  let Rroots : ℝ := 1 + ∑ j : J, ((Q j).roots.map (fun w : ℂ ↦ ‖w‖)).sum
  have hRroots_pos : 1 ≤ Rroots := by
    have hnn : 0 ≤ ∑ j : J, ((Q j).roots.map (fun w : ℂ ↦ ‖w‖)).sum :=
      Finset.sum_nonneg fun j _ ↦ Multiset.sum_nonneg (hmap_nn j)
    dsimp [Rroots]; linarith
  let R_inf : ℝ := max (R₀ + 1) (max (2 * Lab) (max (2 * Rroots)
    (max (4 * Lab / ε) (4 * Rroots / ε))))
  have hR_gt : R₀ < R_inf := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_2Lab : 2 * Lab ≤ R_inf := (le_max_left _ _).trans (le_max_right _ _)
  have hR_2Rroots : 2 * Rroots ≤ R_inf :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR_eps1 : 4 * Lab / ε ≤ R_inf := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hR_eps2 : 4 * Rroots / ε ≤ R_inf := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hR_pos : 1 < R_inf := by linarith
  refine ⟨R_inf, hR_gt, zero_lt_one.trans hR_pos, fun z hz ↦ ?_⟩
  have hz_gt1 : 1 < ‖z‖ := hR_pos.trans_le hz
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz_gt1
  have ht_abs : ∀ t ∈ Icc a b, ‖(t : ℂ)‖ ≤ Lab := fun t ht ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |t| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
    dsimp [Lab]; linarith
  have hz_notMem : ∀ t ∈ Icc a b, z ≠ (t : ℂ) := fun t ht hzt ↦ by
    have := ht_abs t ht; rw [← hzt] at this; linarith
  have hz_dist : 0 < distIcc a b z := (distIcc_pos_iff hab z).mpr hz_notMem
  have hroot_le : ∀ j, ∀ ρ ∈ (Q j).roots, ‖ρ‖ < Rroots := fun j ρ hρ ↦ by
    have h1 : ‖ρ‖ ≤ ((Q j).roots.map (fun w : ℂ ↦ ‖w‖)).sum :=
      multiset_le_sum_of_nonneg (hmap_nn j) (Multiset.mem_map.mpr ⟨ρ, hρ, rfl⟩)
    have h2 : ((Q j).roots.map (fun w : ℂ ↦ ‖w‖)).sum ≤
        ∑ i : J, ((Q i).roots.map (fun w : ℂ ↦ ‖w‖)).sum :=
      Finset.single_le_sum (fun i _ ↦ Multiset.sum_nonneg (hmap_nn i)) (Finset.mem_univ j)
    dsimp [Rroots]; linarith
  have hz_Qnz : ∀ j, (Q j).eval z ≠ 0 := fun j hev ↦
    by linarith [hroot_le j z ((mem_roots (hQ_nz j)).mpr hev)]
  have h1m_pos : 0 < 1 - Lab / ‖z‖ := by rw [sub_pos, div_lt_one hz_pos]; linarith
  have hz_int : Integrable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) μ :=
    (integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot hsupp
      (extLogPotential_ne_bot_of_notMem hsupp hz_notMem)).1
  have hae_pot : ∀ᵐ (t : ℝ) ∂μ,
      Real.log ‖z‖ + Real.log (1 - Lab / ‖z‖) ≤ Real.log ‖z - (t : ℂ)‖ := by
    filter_upwards [ae_iff.mpr hsupp] with t ht
    have hlo : ‖z‖ * (1 - Lab / ‖z‖) ≤ ‖z - (t : ℂ)‖ := by
      have htri := norm_add_le (z - (t : ℂ)) (t : ℂ)
      rw [sub_add_cancel] at htri
      have heq : ‖z‖ * (1 - Lab / ‖z‖) = ‖z‖ - Lab := by field_simp [hz_pos.ne']
      linarith [ht_abs t ht]
    rw [← Real.log_mul hz_pos.ne' h1m_pos.ne']
    exact Real.log_le_log (mul_pos hz_pos h1m_pos) hlo
  have hpot_lo : Real.log ‖z‖ + Real.log (1 - Lab / ‖z‖) ≤ realLogPotential μ z := by
    have hmono := integral_mono_ae (integrable_const _) hz_int hae_pot
    rwa [integral_const, probReal_univ, one_smul, ← realLogPotential_def] at hmono
  let B : ℝ := ∑ j, c j * ((Q j).natDegree : ℝ)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (Nat.cast_nonneg _)
  have h1p_pos : 0 < 1 + Rroots / ‖z‖ := by positivity
  have hPhi_hi : realPhi c Q z ≤
      (∑ j, c j * Real.log ‖(Q j).leadingCoeff‖) + B * Real.log ‖z‖ +
        B * Real.log (1 + Rroots / ‖z‖) := by
    dsimp only [realPhi, B]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlc_pos : 0 < ‖(Q j).leadingCoeff‖ :=
      norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (hQ_nz j))
    have hcard : Multiset.card (Q j).roots = (Q j).natDegree :=
      (IsAlgClosed.splits (Q j)).natDegree_eq_card_roots.symm
    have hev_norm : ‖(Q j).eval z‖ ≤ ‖(Q j).leadingCoeff‖ *
        (‖z‖ * (1 + Rroots / ‖z‖)) ^ (Q j).natDegree := by
      rw [(IsAlgClosed.splits (Q j)).eval_eq_prod_roots z, norm_mul, multiset_norm_prod',
        Multiset.map_map, ← hcard, ← Multiset.card_map ((fun w : ℂ ↦ ‖w‖) ∘ fun ρ ↦ z - ρ)]
      refine mul_le_mul_of_nonneg_left (multiset_prod_le_pow_card ?_ ?_) hlc_pos.le
      · intro x hx
        obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
        have htri := norm_sub_le z ρ
        have heq : ‖z‖ * (1 + Rroots / ‖z‖) = ‖z‖ + Rroots := by field_simp [hz_pos.ne']
        dsimp only [Function.comp_apply]; linarith [hroot_le j ρ hρ]
    have hlog_j := Real.log_le_log (norm_pos_iff.mpr (hz_Qnz j)) hev_norm
    rw [Real.log_mul hlc_pos.ne' (pow_pos (mul_pos hz_pos h1p_pos) _).ne',
      Real.log_pow, Real.log_mul hz_pos.ne' h1p_pos.ne'] at hlog_j
    have hmul := mul_le_mul_of_nonneg_left hlog_j (hc j)
    linarith [show c j * (Real.log ‖(Q j).leadingCoeff‖ + ↑(Q j).natDegree *
        (Real.log ‖z‖ + Real.log (1 + Rroots / ‖z‖))) =
      c j * Real.log ‖(Q j).leadingCoeff‖ + c j * ↑(Q j).natDegree * Real.log ‖z‖ +
        c j * ↑(Q j).natDegree * Real.log (1 + Rroots / ‖z‖) by ring]
  have herr1 : -ε / 2 ≤ Real.log (1 - Lab / ‖z‖) := by
    let v : ℝ := Lab / ‖z‖
    have hv_nn : 0 ≤ v := div_nonneg (by linarith) hz_pos.le
    have hv_le : v ≤ 1 / 2 := by dsimp [v]; rw [div_le_iff₀ hz_pos]; linarith
    have h1mv_pos : 0 < 1 - v := h1m_pos
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mv_pos)
    rw [Real.log_inv] at hlog_inv
    have hinv_le : (1 - v)⁻¹ - 1 ≤ 2 * v := by
      have hmul : 1 ≤ (1 - v) * (2 * v + 1) := by nlinarith
      have hdiv : (1 - v)⁻¹ ≤ 2 * v + 1 := (inv_le_iff_one_le_mul₀' h1mv_pos).mpr hmul
      linarith
    have h2le : 2 * v ≤ ε / 2 := by
      dsimp [v]; rw [mul_div_assoc', div_le_iff₀ hz_pos]
      have := (div_le_iff₀ hε).mp (hR_eps1.trans hz)
      linarith
    change -ε / 2 ≤ Real.log (1 - v)
    linarith
  have herr2 : B * Real.log (1 + Rroots / ‖z‖) ≤ ε / 2 := by
    have hlog_p := Real.log_le_sub_one_of_pos h1p_pos
    have hdiv_le : Rroots / ‖z‖ ≤ ε / 4 := by
      rw [div_le_iff₀ hz_pos]
      have := (div_le_iff₀ hε).mp (hR_eps2.trans hz)
      linarith
    have hdiv_nn : 0 ≤ Rroots / ‖z‖ := div_nonneg (by linarith) hz_pos.le
    have hlog_nn : 0 ≤ Real.log (1 + Rroots / ‖z‖) := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hB hlog_nn,
      mul_le_mul_of_nonneg_left hlog_p hB_nonneg]
  have h1mB_nn : 0 ≤ (1 - B) * Real.log ‖z‖ :=
    mul_nonneg (by linarith) (Real.log_nonneg hz_gt1.le)
  refine ⟨hz_dist, fun j _ ↦ hz_Qnz j, ?_⟩
  rw [realPotDiff]
  linarith

private lemma circleIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {w : ℂ}
    {R : ℝ} (hf : ∀ i ∈ s, CircleIntegrable (f i) w R) :
    CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) w R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CircleIntegrable]
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := by ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact IntervalIntegrable.add (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma circleAverage_realPotDiff_eq {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ} {Q : J → ℂ[X]}
    {w : ℂ} {R : ℝ} (hR : 0 < R) (hdisj : ∀ t ∈ Icc a b, R < ‖w - (t : ℂ)‖)
    (hQ_nz : ∀ u ∈ closedBall w R, ∀ j, 0 < c j → (Q j).eval u ≠ 0) (hc : ∀ j, 0 ≤ c j) :
    Real.circleAverage (realPotDiff μ c Q) w R = realPotDiff μ c Q w := by
  have h_abs : |R| = R := abs_of_pos hR
  have hint_pot : CircleIntegrable (realLogPotential μ) w R := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_realLogPotential hsupp).comp (continuous_circleMap w R).continuousOn ?_
    intro θ _ t ht hcm
    have hmem : (t : ℂ) ∈ sphere w |R| := hcm ▸ circleMap_mem_sphere' w R θ
    rw [mem_sphere_iff_norm, h_abs, norm_sub_rev] at hmem
    exact (hdisj t ht).ne hmem.symm
  have hint_term : ∀ j : J,
      CircleIntegrable (fun z ↦ c j * Real.log ‖(Q j).eval z‖) w R ∧
        Real.circleAverage (fun z ↦ c j * Real.log ‖(Q j).eval z‖) w R =
          c j * Real.log ‖(Q j).eval w‖ := fun j ↦ by
    rcases (hc j).eq_or_lt with hcj | hcj
    · simp [← hcj, CircleIntegrable, Real.circleAverage_const]
    · have hcont : ContinuousOn (fun z ↦ c j * Real.log ‖(Q j).eval z‖) (closedBall w |R|) := by
        refine continuousOn_const.mul (ContinuousOn.log (Q j).continuous.norm.continuousOn ?_)
        intro u hu; rw [h_abs] at hu
        exact norm_ne_zero_iff.mpr (hQ_nz u hu j hcj)
      have hint_j : CircleIntegrable (fun z ↦ c j * Real.log ‖(Q j).eval z‖) w R :=
        (hcont.comp (continuous_circleMap w R).continuousOn fun θ _ ↦
          sphere_subset_closedBall (circleMap_mem_sphere' w R θ)).intervalIntegrable
      have hana : AnalyticOnNhd ℂ (fun z ↦ (Q j).eval z) (closedBall w |R|) :=
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (Q j).differentiable).mono
          (subset_univ _)
      have havg_j : Real.circleAverage (fun z ↦ Real.log ‖(Q j).eval z‖) w R =
          Real.log ‖(Q j).eval w‖ :=
        hana.circleAverage_log_norm_of_ne_zero fun u hu ↦ hQ_nz u (h_abs ▸ hu) j hcj
      refine ⟨hint_j, ?_⟩
      change Real.circleAverage (fun z ↦ c j • Real.log ‖(Q j).eval z‖) w R = _
      rw [Real.circleAverage_fun_smul, smul_eq_mul, havg_j]
  have hint_phi : CircleIntegrable (realPhi c Q) w R :=
    circleIntegrable_finset_sum Finset.univ fun j _ ↦ (hint_term j).1
  unfold realPotDiff
  rw [Real.circleAverage_fun_sub hint_pot hint_phi,
    circleAverage_realLogPotential_eq hsupp hR hdisj]
  unfold realPhi
  rw [Real.circleAverage_fun_sum fun j _ ↦ (hint_term j).1]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hint_term j).2

private lemma fold_min_pos {α : Type*} (s : Finset α) {d : ℝ} (hd : 0 < d) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < s.fold min d f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact lt_min (hf a (mem_insert_self a s)) (ih fun x hx ↦ hf x (mem_insert_of_mem hx))

private lemma fold_min_le_init {α : Type*} (s : Finset α) (d : ℝ) (f : α → ℝ) :
    s.fold min d f ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih

private lemma fold_min_le_mem {α : Type*} {s : Finset α} (d : ℝ) (f : α → ℝ) {x : α}
    (hx : x ∈ s) : s.fold min d f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hxs)

/-- Real-threshold minimum principle for weighted logarithmic potential differences: if
$a \le b$, $\mu$ is a Borel probability measure vanishing outside $[a, b]$, $c_j \ge 0$,
$\deg Q_j \ge 1$, $\sum_j c_j \deg Q_j \le 1$, and $U_\mu(\rho) \ne \bot$ at every root $\rho$ of
every $Q_j$ with $c_j > 0$, then $(m : \mathrm{EReal}) \le A(x)$ on $[a, b]$ and
$m \le -\sum_j c_j \log|a_j|$ imply $(m : \mathrm{EReal}) \le A(z)$ for all $z \in \mathbb{C}$. -/
theorem le_weightedPotentialDiff_of_forall_mem_Icc {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ}
    {Q : J → ℂ[X]} (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 1 ≤ (Q j).natDegree)
    (hB : ∑ j, c j * ((Q j).natDegree : ℝ) ≤ 1)
    (hfin : ∀ j, 0 < c j → ∀ ρ ∈ (Q j).roots, extLogPotential μ ρ ≠ ⊥) {m : ℝ}
    (hm_Icc : ∀ x ∈ Icc a b, (m : EReal) ≤ weightedPotentialDiff μ c Q (x : ℂ))
    (hm_lead : m ≤ -∑ j, c j * Real.log ‖(Q j).leadingCoeff‖) (z : ℂ) :
    (m : EReal) ≤ weightedPotentialDiff μ c Q z := by
  classical
  have hforall_eps : ∀ ε : ℝ, 0 < ε → ((m - ε : ℝ) : EReal) ≤ weightedPotentialDiff μ c Q z := by
    intro ε hε
    by_cases hz_Icc : ∃ t ∈ Icc a b, z = (t : ℂ)
    · obtain ⟨t, ht, rfl⟩ := hz_Icc
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (hm_Icc t ht)
    by_cases hz_act : ∃ j, 0 < c j ∧ (Q j).eval z = 0
    · obtain ⟨j₀, hcj₀, hzj₀⟩ := hz_act
      have hQ_nz : Q j₀ ≠ 0 := fun h0 ↦ by have := hd j₀; simp [h0] at this
      have hne_bot := hfin j₀ hcj₀ z ((mem_roots hQ_nz).mpr hzj₀)
      rw [weightedPotentialDiff_eq_top_of_eval_eq_zero hc hne_bot hcj₀ hzj₀]
      exact le_top
    push Not at hz_Icc hz_act
    have hz_dist : 0 < distIcc a b z := (distIcc_pos_iff hab z).mpr hz_Icc
    have hQ_nz : ∀ j, Q j ≠ 0 := fun j h0 ↦ by have := hd j; simp [h0] at this
    let Zall : Finset ℂ := Finset.univ.biUnion fun j ↦
      if 0 < c j then (Q j).roots.toFinset else ∅
    let Zoff : Finset ℂ := Zall.filter fun ρ ↦ 0 < distIcc a b ρ
    have hmem_Zall : ∀ ρ : ℂ, ρ ∈ Zall ↔ ∃ j, 0 < c j ∧ (Q j).eval ρ = 0 := fun ρ ↦ by
      simp only [Zall, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with hcj
        · exact ⟨j, hcj, (mem_roots (hQ_nz j)).mp (Multiset.mem_toFinset.mp hj)⟩
        · simp at hj
      · rintro ⟨j, hcj, hev⟩
        refine ⟨j, ?_⟩
        rw [ite_eq_left hcj]
        exact Multiset.mem_toFinset.mpr ((mem_roots (hQ_nz j)).mpr hev)
    obtain ⟨η₁, hη₁_pos, hη₁_prop⟩ :=
      exists_strip_Icc hab hsupp hc hd hfin hε hm_Icc
    let η : ℝ := Zoff.fold min (min η₁ (distIcc a b z / 2)) fun ρ ↦ distIcc a b ρ / 3
    have hη_pos : 0 < η := fold_min_pos Zoff (lt_min hη₁_pos (half_pos hz_dist)) _
      fun ρ hρ ↦ div_pos (Finset.mem_filter.mp hρ).2 (by norm_num)
    have hη_le_η1 : η ≤ η₁ := (fold_min_le_init _ _ _).trans (min_le_left _ _)
    have hη_lt_z : η < distIcc a b z :=
      (fold_min_le_init _ _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    choose r_ρ hr_ρ_pos hr_ρ_prop using fun ρ : Zoff ↦
      exists_radius_off_root hab hsupp hc hd m
        (Finset.mem_filter.mp ρ.2).2 ((hmem_Zall ρ.1).mp (Finset.mem_filter.mp ρ.2).1)
    let r_off : ℝ := Zoff.attach.fold min (η / 2) fun ρ ↦
      min (r_ρ ρ) (‖z - ρ.1‖ / 2)
    have hr_off_pos : 0 < r_off := by
      refine fold_min_pos Zoff.attach (half_pos hη_pos) _ fun ρ _ ↦ lt_min (hr_ρ_pos ρ) ?_
      have hz_ne_ρ : z ≠ ρ.1 := fun heq ↦ by
        obtain ⟨j, hcj, hev⟩ := (hmem_Zall ρ.1).mp (Finset.mem_filter.mp ρ.2).1
        exact hz_act j hcj (heq.symm ▸ hev)
      exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_ρ))
    have hr_off_lt_z : ∀ ρ ∈ Zoff, r_off < ‖z - ρ‖ := fun ρ hρ ↦ by
      have hle := fold_min_le_mem (η / 2)
        (fun x : {x // x ∈ Zoff} ↦ min (r_ρ x) (‖z - x.1‖ / 2)) (Finset.mem_attach Zoff ⟨ρ, hρ⟩)
      have hz_ne_ρ : z ≠ ρ := fun heq ↦ by
        obtain ⟨j, hcj, hev⟩ := (hmem_Zall ρ).mp (Finset.mem_filter.mp hρ).1
        exact hz_act j hcj (heq.symm ▸ hev)
      have hpos : 0 < ‖z - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_ρ)
      exact (hle.trans (min_le_right _ _)).trans_lt (by linarith)
    have hr_off_le_rρ : ∀ ρ : Zoff, r_off ≤ r_ρ ρ := fun ρ ↦
      (fold_min_le_mem _ _ (Finset.mem_attach Zoff ρ)).trans (min_le_left _ _)
    obtain ⟨R_inf, hR_gt_z, _, hR_prop⟩ :=
      exists_radius_infty hab hsupp hc hd hB hε hm_lead (‖z‖ + 1)
    let U : Set ℂ := ball 0 R_inf ∩ {w : ℂ | η < distIcc a b w} ∩
      ⋂ ρ ∈ Zoff, {w : ℂ | r_off < ‖w - ρ‖}
    let K : Set ℂ := closedBall 0 R_inf ∩ {w : ℂ | η ≤ distIcc a b w} ∩
      ⋂ ρ ∈ Zoff, {w : ℂ | r_off ≤ ‖w - ρ‖}
    have hU_open : IsOpen U :=
      (isOpen_ball.inter (isOpen_lt continuous_const (continuous_distIcc a b))).inter
        (Zoff.finite_toSet.isOpen_biInter fun ρ _ ↦
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    have hK_compact : IsCompact K := by
      refine (isCompact_closedBall (0 : ℂ) R_inf).inter_right ?_ |>.inter_right ?_
      · exact isClosed_le continuous_const (continuous_distIcc a b)
      · exact isClosed_biInter fun ρ _ ↦
          isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hU_sub_K : U ⊆ K := fun w ⟨⟨hw1, hw2⟩, hw3⟩ ↦
      ⟨⟨ball_subset_closedBall hw1, mem_ofPred.mpr (le_of_lt (mem_ofPred.mp hw2))⟩,
       mem_iInter₂.mpr fun ρ hρ ↦
         mem_ofPred.mpr (le_of_lt (mem_ofPred.mp (mem_iInter₂.mp hw3 ρ hρ)))⟩
    have hz_mem_U : z ∈ U := ⟨⟨mem_ball_zero_iff.mpr (by linarith), hη_lt_z⟩,
      mem_iInter₂.mpr fun ρ hρ ↦ hr_off_lt_z ρ hρ⟩
    have hK_off : ∀ w ∈ K, 0 < distIcc a b w ∧ (∀ j, 0 < c j → (Q j).eval w ≠ 0) := by
      intro w ⟨⟨_, hw_η⟩, hw_off⟩
      have hw_pos : 0 < distIcc a b w := hη_pos.trans_le hw_η
      refine ⟨hw_pos, fun j hcj hev ↦ ?_⟩
      have hw_Zoff : w ∈ Zoff :=
        Finset.mem_filter.mpr ⟨(hmem_Zall w).mpr ⟨j, hcj, hev⟩, hw_pos⟩
      have := mem_iInter₂.mp hw_off w hw_Zoff
      simp only [mem_ofPred_eq, sub_self, norm_zero] at this
      linarith
    have hA_cont_K : ContinuousOn (realPotDiff μ c Q) K := by
      refine ((continuousOn_realLogPotential hsupp).mono fun w hw ↦
        (distIcc_pos_iff hab w).mp (hK_off w hw).1).sub ?_
      unfold realPhi
      refine continuousOn_finset_sum_aux Finset.univ fun j _ ↦ ?_
      rcases (hc j).eq_or_lt with hcj | hcj
      · simp only [← hcj, zero_mul]; exact continuousOn_const
      · exact continuousOn_const.mul (ContinuousOn.log (Q j).continuous.norm.continuousOn
          fun w hw ↦ norm_ne_zero_iff.mpr ((hK_off w hw).2 j hcj))
    have hbdry_ge : ∀ w ∈ K, w ∉ U → m - ε ≤ realPotDiff μ c Q w := by
      intro w hw hnotU
      have ⟨⟨hw_R, hw_η⟩, hw_off⟩ := hw
      rw [mem_closedBall_zero_iff] at hw_R
      by_cases hR_eq : ‖w‖ = R_inf
      · exact (hR_prop w hR_eq.symm.le).2.2
      have hw_R_lt : ‖w‖ < R_inf := lt_of_le_of_ne hw_R hR_eq
      by_cases hη_eq : distIcc a b w = η
      · exact (hη₁_prop w (hK_off w hw).1 (hη_eq ▸ hη_le_η1)).2
      have hw_η_lt : η < distIcc a b w := lt_of_le_of_ne hw_η (Ne.symm hη_eq)
      have hex_ρ : ∃ ρ ∈ Zoff, ‖w - ρ‖ = r_off := by
        by_contra hall
        push Not at hall
        apply hnotU
        refine ⟨⟨mem_ball_zero_iff.mpr hw_R_lt, hw_η_lt⟩, mem_iInter₂.mpr fun ρ hρ ↦ ?_⟩
        exact lt_of_le_of_ne (mem_iInter₂.mp hw_off ρ hρ) (Ne.symm (hall ρ hρ))
      obtain ⟨ρ, hρ_mem, hρ_eq⟩ := hex_ρ
      have hpos_wρ : 0 < ‖w - ρ‖ := hρ_eq.symm ▸ hr_off_pos
      have hle_rρ : ‖w - ρ‖ ≤ r_ρ ⟨ρ, hρ_mem⟩ := hρ_eq ▸ hr_off_le_rρ ⟨ρ, hρ_mem⟩
      linarith [(hr_ρ_prop ⟨ρ, hρ_mem⟩ w hpos_wρ hle_rρ).2]
    obtain ⟨w₀, hw₀_K, hw₀_min⟩ :=
      hK_compact.exists_isMinOn ⟨z, hU_sub_K hz_mem_U⟩ hA_cont_K
    let Mmin : ℝ := realPotDiff μ c Q w₀
    have hMmin_le_z : Mmin ≤ realPotDiff μ c Q z := hw₀_min (hU_sub_K hz_mem_U)
    have hge_m_eps : m - ε ≤ Mmin := by
      by_contra hlt
      push Not at hlt
      let F : Set ℂ := K ∩ realPotDiff μ c Q ⁻¹' {Mmin}
      have hF_closed : IsClosed F :=
        hA_cont_K.preimage_isClosed_of_isClosed hK_compact.isClosed isClosed_singleton
      have hF_compact : IsCompact F := hK_compact.of_isClosed_subset hF_closed inter_subset_left
      have hw₀_F : w₀ ∈ F := ⟨hw₀_K, rfl⟩
      obtain ⟨wstar, hwstar_F, hwstar_max⟩ :=
        hF_compact.exists_isMaxOn ⟨w₀, hw₀_F⟩ Complex.continuous_re.continuousOn
      have hwstar_U : wstar ∈ U := by
        by_contra hnotU
        linarith [hbdry_ge wstar hwstar_F.1 hnotU, show realPotDiff μ c Q wstar = Mmin
          from hwstar_F.2]
      obtain ⟨δ_b, hδ_b_pos, hδ_b_sub⟩ := Metric.isOpen_iff.mp hU_open wstar hwstar_U
      let R : ℝ := δ_b / 2
      have hR_pos : 0 < R := half_pos hδ_b_pos
      have hcb_sub_U : closedBall wstar R ⊆ U :=
        (closedBall_subset_ball (by dsimp [R]; linarith)).trans hδ_b_sub
      have hcb_sub_K : closedBall wstar R ⊆ K := hcb_sub_U.trans hU_sub_K
      have hdisj_wstar : ∀ t ∈ Icc a b, R < ‖wstar - (t : ℂ)‖ := by
        intro t ht
        by_contra hle
        push Not at hle
        have ht_U : (t : ℂ) ∈ U := hcb_sub_U (mem_closedBall.mpr
          (by rw [dist_eq_norm, norm_sub_rev]; exact hle))
        have ht_pos : 0 < distIcc a b (t : ℂ) := hη_pos.trans ht_U.1.2
        exact ((distIcc_pos_iff hab (t : ℂ)).mp ht_pos) t ht rfl
      have hQ_nz_cb : ∀ u ∈ closedBall wstar R, ∀ j, 0 < c j → (Q j).eval u ≠ 0 :=
        fun u hu ↦ (hK_off u (hcb_sub_K hu)).2
      have havg_eq : Real.circleAverage (realPotDiff μ c Q) wstar R = Mmin := by
        rw [circleAverage_realPotDiff_eq hsupp hR_pos hdisj_wstar hQ_nz_cb hc]
        exact hwstar_F.2
      let g : ℝ → ℝ := fun θ ↦ realPotDiff μ c Q (circleMap wstar R θ)
      have hcm_K : ∀ θ : ℝ, circleMap wstar R θ ∈ K := fun θ ↦ by
        have hmem := sphere_subset_closedBall (circleMap_mem_sphere' wstar R θ)
        rw [abs_of_pos hR_pos] at hmem
        exact hcb_sub_K hmem
      have hg_cont : ContinuousOn g (Icc 0 (2 * Real.pi)) :=
        hA_cont_K.comp (continuous_circleMap wstar R).continuousOn fun θ _ ↦ hcm_K θ
      have hg_ge : ∀ θ ∈ Ioc 0 (2 * Real.pi), Mmin ≤ g θ := fun θ _ ↦ hw₀_min (hcm_K θ)
      have hg_gt0 : Mmin < g 0 := by
        have hle0 : Mmin ≤ g 0 := hw₀_min (hcm_K 0)
        refine lt_of_le_of_ne hle0 fun heq ↦ ?_
        have hmem_F : circleMap wstar R 0 ∈ F := ⟨hcm_K 0, heq.symm⟩
        have hre_le : (circleMap wstar R 0).re ≤ wstar.re := hwstar_max hmem_F
        simp [circleMap] at hre_le
        linarith
      have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        Real.two_pi_pos continuousOn_const hg_cont hg_ge
        ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, hg_gt0⟩
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_lt
      have havg_lt : Mmin < Real.circleAverage (realPotDiff μ c Q) wstar R := by
        rw [Real.circleAverage_def, smul_eq_mul]
        have := mul_lt_mul_of_pos_left hint_lt (inv_pos.mpr Real.two_pi_pos)
        rwa [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at this
      linarith [havg_eq]
    have hz_eq := weightedPotentialDiff_eq_coe_of_ne_bot_of_forall_ne_zero hsupp hc
      (extLogPotential_ne_bot_of_notMem hsupp hz_Icc) hz_act
    rw [hz_eq, EReal.coe_le_coe_iff]
    exact hge_m_eps.trans hMmin_le_z
  cases hval : weightedPotentialDiff μ c Q z with
  | top => exact le_top
  | bot =>
    have := hforall_eps 1 zero_lt_one
    rw [hval] at this
    exact (EReal.coe_ne_bot _ (le_bot_iff.mp this)).elim
  | coe v =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have := hforall_eps ((m - v) / 2) (by linarith)
    rw [hval, EReal.coe_le_coe_iff] at this
    linarith

/-- Riemann-sphere minimum principle for weighted logarithmic potential differences: if $a \le b$,
$\mu$ is a Borel probability measure on $\mathbb{R}$ vanishing outside $[a, b]$, $c_j \ge 0$,
$\deg Q_j \ge 1$, $\sum_j c_j \deg Q_j \le 1$, and $U_\mu(\rho) \ne \bot$ at every complex root
$\rho$ of every $Q_j$ with $c_j > 0$, then for every $z \in \mathbb{C}$,
$\min\{\inf_{x \in [a, b]} A(x),\, -\sum_j c_j \log|a_j|\} \le A(z)$. -/
theorem min_sInf_Icc_neg_sum_le_weightedPotentialDiff {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {J : Type*} [Fintype J] {c : J → ℝ}
    {Q : J → ℂ[X]} (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 1 ≤ (Q j).natDegree)
    (hB : ∑ j, c j * ((Q j).natDegree : ℝ) ≤ 1)
    (hfin : ∀ j, 0 < c j → ∀ ρ ∈ (Q j).roots, extLogPotential μ ρ ≠ ⊥) (z : ℂ) :
    min (sInf (weightedPotentialDiff μ c Q '' ((algebraMap ℝ ℂ) '' Icc a b)))
        ((-∑ j, c j * Real.log ‖(Q j).leadingCoeff‖ : ℝ) : EReal) ≤
      weightedPotentialDiff μ c Q z := by
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro m hm
  rw [lt_min_iff] at hm
  refine le_weightedPotentialDiff_of_forall_mem_Icc hab hsupp hc hd hB hfin ?_ ?_ z
  · intro x hx
    refine hm.1.le.trans (sInf_le ?_)
    exact ⟨(x : ℂ), ⟨x, hx, rfl⟩, rfl⟩
  · exact (EReal.coe_lt_coe_iff.mp hm.2).le

end MinimumPrinciple

/-! ### 3. Sharpness and Intended-Domain Non-Vacuity Witnesses -/

section SharpnessAndNonVacuity

/-- Concrete hypothesis-sharpness witness on $[0, 1]$ showing that the minimum principle
`min_sInf_Icc_neg_sum_le_weightedPotentialDiff` fails when the degree-budget condition
$\sum_j c_j \deg Q_j \le 1$ is omitted: for $\mu = \mathrm{uniformCellMeasure}\; 0\; 1$,
$J = \mathrm{Fin}\; 1$, $c_0 = 2$, and $Q_0(X) = X - 2$ ($\sum_j c_j \deg Q_j = 2 > 1$), all other
hypotheses hold while $A(100) < \min\{\inf_{x \in [0, 1]} A(x),\, -\sum_j c_j \log|a_j|\}$. -/
theorem exists_weightedPotentialDiff_lt_min_of_gt_one :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (c : Fin 1 → ℝ) (Q : Fin 1 → ℂ[X]),
      μ (Icc 0 1)ᶜ = 0 ∧
      (∀ j, 0 ≤ c j) ∧
      (∀ j, 1 ≤ (Q j).natDegree) ∧
      1 < ∑ j, c j * ((Q j).natDegree : ℝ) ∧
      (∀ j, 0 < c j → ∀ ρ ∈ (Q j).roots, extLogPotential μ ρ ≠ ⊥) ∧
      weightedPotentialDiff μ c Q (100 : ℂ) <
        min (sInf (weightedPotentialDiff μ c Q '' ((algebraMap ℝ ℂ) '' Icc 0 1)))
          ((-∑ j, c j * Real.log ‖(Q j).leadingCoeff‖ : ℝ) : EReal) := by
  let μ : Measure ℝ := uniformCellMeasure 0 1
  let hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformCellMeasure zero_lt_one
  let c : Fin 1 → ℝ := fun _ ↦ 2
  let Q : Fin 1 → ℂ[X] := fun _ ↦ X - C 2
  refine ⟨μ, hprob, c, Q, uniformCellMeasure_compl_Icc 0 1, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
  · intro _; simp [Q]
  · simp [c, Q]
  · intro _ _ ρ _
    exact extLogPotential_uniformCellMeasure_ne_bot zero_lt_one ρ
  · have hlead : ((-∑ j, c j * Real.log ‖(Q j).leadingCoeff‖ : ℝ) : EReal) = 0 := by
      have hmonic : (X - C (2 : ℂ)).Monic := Polynomial.monic_X_sub_C 2
      simp [c, Q, hmonic.leadingCoeff]
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hIcc_ge : ((-4 : ℝ) : EReal) ≤
        sInf (weightedPotentialDiff μ c Q '' ((algebraMap ℝ ℂ) '' Icc 0 1)) := by
      refine le_sInf ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx_coe : algebraMap ℝ ℂ x = (x : ℂ) := rfl
      rw [hx_coe]
      have hx_ne : (Q 0).eval (x : ℂ) ≠ 0 := by
        simp only [Q, eval_sub, eval_X, eval_C]
        intro h
        have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat, Complex.zero_re] at this
        linarith [hx.2]
      have hval := weightedPotentialDiff_eq_coe_of_ne_bot_of_forall_ne_zero
        (uniformCellMeasure_compl_Icc 0 1) (c := c) (Q := Q) (fun _ ↦ by norm_num)
        (extLogPotential_uniformCellMeasure_ne_bot zero_lt_one (x : ℂ)) (fun _ _ ↦ hx_ne)
      change ((-4 : ℝ) : EReal) ≤ weightedPotentialDiff (uniformCellMeasure 0 1) c Q (x : ℂ)
      rw [hval, realLogPotential_uniformCellMeasure_ofReal zero_lt_one x, EReal.coe_le_coe_iff]
      have hmid := cellPotential_midpoint_le (a := 0) (b := 1) zero_lt_one x
      rw [cellPotential_midpoint zero_lt_one] at hmid
      have hmid_val : Real.log (((1 : ℝ) - 0) / 2) - 1 = -Real.log 2 - 1 := by
        rw [sub_zero, one_div, Real.log_inv]
      rw [hmid_val] at hmid
      have hnorm_x : ‖(Q 0).eval (x : ℂ)‖ = 2 - x := by
        simp only [Q, eval_sub, eval_X, eval_C]
        have : (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hx.2])]
        ring
      have hlog_2x : Real.log (2 - x) ≤ Real.log 2 :=
        Real.log_le_log (by linarith [hx.2]) (by linarith [hx.1])
      simp only [Fin.sum_univ_one, c, hnorm_x]
      linarith
    have hmin_ge : ((-4 : ℝ) : EReal) ≤
        min (sInf (weightedPotentialDiff μ c Q '' ((algebraMap ℝ ℂ) '' Icc 0 1)))
          ((-∑ j, c j * Real.log ‖(Q j).leadingCoeff‖ : ℝ) : EReal) := by
      rw [hlead]; exact le_min hIcc_ge (EReal.coe_le_coe_iff.mpr (by norm_num))
    have h100_ne : (Q 0).eval (100 : ℂ) ≠ 0 := by simp [Q]; norm_num
    have h100_eq := weightedPotentialDiff_eq_coe_of_ne_bot_of_forall_ne_zero
      (uniformCellMeasure_compl_Icc 0 1) (c := c) (Q := Q) (fun _ ↦ by norm_num)
      (extLogPotential_uniformCellMeasure_ne_bot zero_lt_one 100) (fun _ _ ↦ h100_ne)
    have hpot_100 : realLogPotential μ (100 : ℂ) ≤ Real.log 100 := by
      rw [realLogPotential_def]
      have hint := integrable_log_norm_sub_uniformCellMeasure 0 1 100
      have h100_coe : ((100 : ℝ) : ℂ) = (100 : ℂ) := by norm_num
      rw [h100_coe] at hint
      have hae : ∀ᵐ (t : ℝ) ∂μ, Real.log ‖(100 : ℂ) - (t : ℂ)‖ ≤ Real.log 100 := by
        filter_upwards [ae_iff.mpr (uniformCellMeasure_compl_Icc 0 1)] with t ht
        have hnorm : ‖(100 : ℂ) - (t : ℂ)‖ = 100 - t := by
          have : (100 : ℂ) - (t : ℂ) = ((100 - t : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ht.2])]
        rw [hnorm]
        exact Real.log_le_log (by linarith [ht.2]) (by linarith [ht.1])
      have hmono := integral_mono_ae hint (integrable_const _) hae
      rwa [integral_const, probReal_univ, one_smul] at hmono
    have hnorm_100 : ‖(Q 0).eval (100 : ℂ)‖ = 98 := by
      simp only [Q, eval_sub, eval_X, eval_C]
      norm_num
    have hlog_98 : Real.log 100 - 2 * Real.log 98 < -4 := by
      have hlog_89 : Real.log (9 / 8 : ℝ) ≥ 1 / 9 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 9)
        have heq : (8 / 9 : ℝ)⁻¹ = 9 / 8 := by norm_num
        have hinv := Real.log_inv (8 / 9 : ℝ)
        rw [heq] at hinv; linarith
      have hpow_lt : ((9 / 8 : ℝ) ^ 38) < 9604 / 100 := by norm_num
      have hlog_pow : (38 / 9 : ℝ) < Real.log (9604 / 100 : ℝ) := by
        have h1 : (38 / 9 : ℝ) ≤ Real.log ((9 / 8 : ℝ) ^ 38) := by
          rw [Real.log_pow]; nlinarith
        exact h1.trans_lt (Real.log_lt_log (by positivity) hpow_lt)
      have hlog_quot : Real.log (9604 / 100 : ℝ) = 2 * Real.log 98 - Real.log 100 := by
        have h9604 : (9604 : ℝ) = 98 ^ 2 := by norm_num
        rw [Real.log_div (by norm_num) (by norm_num), h9604, Real.log_pow]
        ring
      linarith
    refine lt_of_lt_of_le ?_ hmin_ge
    change weightedPotentialDiff (uniformCellMeasure 0 1) c Q (100 : ℂ) < _
    rw [h100_eq, EReal.coe_lt_coe_iff]
    simp only [Fin.sum_univ_one, c, hnorm_100]
    linarith

/-- Intended-domain non-vacuity and sharpness witness on $[0, 1]$: for
$\mu = \mathrm{uniformCellMeasure}\; 0\; 1$, $Q_0(X) = X$, $Q_1(X) = X - 1$ (with on-interval roots
$0, 1 \in [0, 1]$), and weights $c_0 = c_1 = 1/2$ ($\sum_j c_j \deg Q_j = 1$), the minimum
principle yields the sharp global lower bound $-1 \le A(z)$ for all $z \in \mathbb{C}$. -/
theorem neg_one_le_weightedPotentialDiff_uniformCellMeasure_zero_one (z : ℂ) :
    ((-1 : ℝ) : EReal) ≤
      weightedPotentialDiff (uniformCellMeasure 0 1) ![1 / 2, 1 / 2] ![X, X - 1] z := by
  let hprob : IsProbabilityMeasure (uniformCellMeasure 0 1) :=
    isProbabilityMeasure_uniformCellMeasure zero_lt_one
  have hdeg1 : (X - 1 : ℂ[X]).natDegree = 1 := by
    change (X - C 1 : ℂ[X]).natDegree = 1
    exact Polynomial.natDegree_X_sub_C 1
  have hm1 : (X - 1 : ℂ[X]).Monic := by
    change (X - C 1 : ℂ[X]).Monic
    exact Polynomial.monic_X_sub_C 1
  refine le_weightedPotentialDiff_of_forall_mem_Icc (zero_le_one' ℝ)
    (uniformCellMeasure_compl_Icc 0 1) ?_ ?_ ?_ ?_ ?_ ?_ z
  · intro j; fin_cases j <;> norm_num
  · intro j
    fin_cases j
    · simp
    · simp [hdeg1]
  · simp [Fin.sum_univ_two, hdeg1]; norm_num
  · intro _ _ ρ _
    exact extLogPotential_uniformCellMeasure_ne_bot zero_lt_one ρ
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [Complex.ofReal_zero, weightedPotentialDiff_eq_top_of_eval_eq_zero (J := Fin 2) (j₀ := 0)
        (fun j ↦ by fin_cases j <;> norm_num)
        (extLogPotential_uniformCellMeasure_ne_bot zero_lt_one 0) (by norm_num) (by simp)]
      exact le_top
    by_cases hx1 : x = 1
    · subst hx1
      rw [Complex.ofReal_one, weightedPotentialDiff_eq_top_of_eval_eq_zero (J := Fin 2) (j₀ := 1)
        (fun j ↦ by fin_cases j <;> norm_num)
        (extLogPotential_uniformCellMeasure_ne_bot zero_lt_one 1) (by norm_num) (by simp)]
      exact le_top
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hQ_nz : ∀ j : Fin 2, (0 : ℝ) < (![1 / 2, 1 / 2] j) →
        (![(X : ℂ[X]), X - 1] j).eval (x : ℂ) ≠ 0 := by
      intro j _
      fin_cases j
      · simp [Complex.ofReal_eq_zero, hx0]
      · change (X - 1 : ℂ[X]).eval (x : ℂ) ≠ 0
        rw [eval_sub, eval_X, eval_one, sub_ne_zero]
        exact fun h ↦ hx1 (Complex.ofReal_injective h)
    rw [weightedPotentialDiff_eq_coe_of_ne_bot_of_forall_ne_zero
      (uniformCellMeasure_compl_Icc 0 1) (fun j ↦ by fin_cases j <;> norm_num)
      (extLogPotential_uniformCellMeasure_ne_bot zero_lt_one _) hQ_nz,
      realLogPotential_uniformCellMeasure_ofReal zero_lt_one x, EReal.coe_le_coe_iff]
    have hmid := cellPotential_midpoint_le (a := 0) (b := 1) zero_lt_one x
    rw [cellPotential_midpoint zero_lt_one] at hmid
    have hmid_val : Real.log (((1 : ℝ) - 0) / 2) - 1 = -Real.log 2 - 1 := by
      rw [sub_zero, one_div, Real.log_inv]
    rw [hmid_val] at hmid
    have hnorm0 : ‖(X : ℂ[X]).eval (x : ℂ)‖ = x := by
      simp [Complex.norm_real, abs_of_pos hx_pos]
    have hnorm1 : ‖(X - 1 : ℂ[X]).eval (x : ℂ)‖ = 1 - x := by
      simp only [eval_sub, eval_X, eval_one]
      have : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx_lt1)]
      ring
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm0, hnorm1]
    have hprod_le : x * (1 - x) ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hlog_prod : Real.log x + Real.log (1 - x) ≤ -2 * Real.log 2 := by
      rw [← Real.log_mul hx_pos.ne' (sub_pos.mpr hx_lt1).ne']
      have h1 := Real.log_le_log (mul_pos hx_pos (sub_pos.mpr hx_lt1)) hprod_le
      rw [Real.log_pow, one_div, Real.log_inv] at h1
      norm_num at h1
      linarith
    linarith
  · rw [Fin.sum_univ_two]
    simp [hm1.leadingCoeff]

/-- Exact attainment of the global minimum $-1$ in
`neg_one_le_weightedPotentialDiff_uniformCellMeasure_zero_one` at the midpoint $z = 1/2$. -/
theorem weightedPotentialDiff_uniformCellMeasure_zero_one_half :
    weightedPotentialDiff (uniformCellMeasure 0 1) ![1 / 2, 1 / 2] ![X, X - 1] (1 / 2 : ℂ) =
      ((-1 : ℝ) : EReal) := by
  have hQ_nz : ∀ j : Fin 2, (0 : ℝ) < (![1 / 2, 1 / 2] j) →
      (![(X : ℂ[X]), X - 1] j).eval (1 / 2 : ℂ) ≠ 0 := by
    intro j _; fin_cases j <;> norm_num
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  rw [← hhalf, weightedPotentialDiff_eq_coe_of_ne_bot_of_forall_ne_zero
    (uniformCellMeasure_compl_Icc 0 1) (fun j ↦ by fin_cases j <;> norm_num)
    (extLogPotential_uniformCellMeasure_ne_bot zero_lt_one _) (hhalf.symm ▸ hQ_nz),
    realLogPotential_uniformCellMeasure_ofReal zero_lt_one (1 / 2), EReal.coe_eq_coe_iff]
  have hmid : cellPotential 0 1 (1 / 2) = -Real.log 2 - 1 := by
    have h := cellPotential_midpoint (a := 0) (b := 1) zero_lt_one
    have h1 : ((0 : ℝ) + 1) / 2 = 1 / 2 := by ring
    have h2 : ((1 : ℝ) - 0) / 2 = 2⁻¹ := by ring
    rw [h1, h2, Real.log_inv] at h
    exact h
  have hnorm0 : ‖(X : ℂ[X]).eval ((1 / 2 : ℝ) : ℂ)‖ = 2⁻¹ := by simp
  have hnorm1 : ‖(X - 1 : ℂ[X]).eval ((1 / 2 : ℝ) : ℂ)‖ = 2⁻¹ := by
    simp only [eval_sub, eval_X, eval_one]
    have : ((1 / 2 : ℝ) : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hmid, hnorm0, hnorm1, Real.log_inv]
  ring

end SharpnessAndNonVacuity

end PaperLib.IntegerChebyshev
