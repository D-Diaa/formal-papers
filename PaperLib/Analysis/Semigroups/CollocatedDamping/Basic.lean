module

public import PaperLib.Analysis.Semigroups.BorichevTomilov

import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-!
# Shifted-Resolvent Stability and Shifted Fractional Powers `(I - A)^{-β}`

General reusable semigroup stability and shifted fractional-power infrastructure on complex
Banach and Hilbert spaces:

* `StronglyContinuousSemigroup.IsPolynomiallyStableOfOrder.tendsto_rpow_mul_norm_domain`,
  `StronglyContinuousSemigroup.IsPolynomiallyStableOfOrder.isLittleO_domain`:
  little-$o$ individual-orbit domain decay $\|S(t) x\| = o(t^{-\alpha})$.
* `StronglyContinuousSemigroup.imag_resolvent_and_isStronglyStable_of_tendsto_resolvent_one`,
  `StronglyContinuousSemigroup.imag_resolvent_and_isStronglyStable_of_isBigO_resolvent_one`:
  $\|S(t) R(1, A)\| \to 0$ (or $O(t^{-\gamma})$, $\gamma > 0$) implies
  $i\mathbb{R} \subseteq \rho(A)$ and strong stability.
* `ContractionSemigroup.resolventOnePow`:
  shifted negative fractional powers $(I - A)^{-\beta}$ via `negPow` of $e^{-t} S(t)$, with
  `_def`, `_zero`, `_one`, `_natCast`, `_add`, and `realOperator_resolventOnePow_comm`.
* `ContractionSemigroup.exists_norm_le_sub_generator_rpow_mul_resolventOnePow_rpow`:
  moment interpolation
  $\|x\| \le C \|(I - A) x\|^{\beta/(1+\beta)} \|(I - A)^{-\beta} x\|^{1/(1+\beta)}$.
* `ContractionSemigroup.inner_resolventOnePow_of_skew_eigenpair`,
  `ContractionSemigroup.norm_inner_resolventOnePow_of_skew_eigenpair`:
  imaginary co-eigenpair evaluation $\langle e, (I - A)^{-\beta} x_0 \rangle =
  (1 + i\omega)^{-\beta} \langle e, x_0 \rangle$.
* `Semigroups.resolventOnePow_id_complex`:
  nontrivial witness on $\mathbb{C}$ evaluating $(I - 0)^{-\beta} = \mathrm{id}$.
-/

public section
noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace TauCeti.Semigroups

/-! ### Section 1: Little-$o$ domain decay and shifted-resolvent strong stability -/

namespace StronglyContinuousSemigroup

section LittleOAndResolventOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Little-$o$ individual-orbit domain decay**: if a complex-linear $C_0$-semigroup `S` on a
complex Banach space `X` is polynomially stable of order `α`, then every orbit starting in
`S.generator.domain` satisfies `t ^ α * ‖S(t) x‖ → 0` as `t → ∞`. -/
theorem IsPolynomiallyStableOfOrder.tendsto_rpow_mul_norm_domain
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {α : ℝ}
    (h : S.IsPolynomiallyStableOfOrder α) (x : S.generator.domain) :
    Tendsto (fun t : ℝ ↦ t ^ α * ‖S.realOperator t (x : X)‖) atTop (𝓝 0) := by
  let A := S.complexGenerator hS
  have h0 : (0 : ℂ) ∈ A.resolventSet := by simpa [A] using (h.resolvent_poly_imag hS).1 0
  obtain ⟨_, hα, C, hC⟩ := (S.isPolynomiallyStableOfOrder_iff_resolvent_zero hS h0 α).mp h
  set C₁ : ℝ := max C 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C 0
  let R0 := LinearPMap.resolvent A 0
  have hxA : (x : X) ∈ A.domain := by
    simpa [A, S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, S.generator_domain]
      using x.property
  set y : X := -S.generator x
  have hR0y : R0 y = (x : X) := by
    simpa [A, R0, y, S.complexGenerator_apply hS] using
      LinearPMap.resolvent_smul_sub_apply h0 ⟨(x : X), hxA⟩
  have hy_zero : Tendsto (fun t : ℝ ↦ C₁ * (2 : ℝ) ^ α * ‖S.realOperator (t / 2) y‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp (h.isStronglyStable y)).comp
      (tendsto_id.atTop_div_const two_pos)).const_mul (C₁ * (2 : ℝ) ^ α)
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht α) (norm_nonneg _))
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) hy_zero
  have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
  have hsplit : S.realOperator t (x : X) =
      (S.realOperator (t / 2) ∘L R0.restrictScalars ℝ) (S.realOperator (t / 2) y) := by
    conv_lhs => rw [← hR0y, show t = t / 2 + t / 2 by ring]
    rw [S.realOperator_add (t / 2) (t / 2) ht2 ht2, ContinuousLinearMap.comp_apply,
      S.realOperator_resolvent_comm hS h0 (t / 2) y, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars']
  have hop : ‖S.realOperator (t / 2) ∘L R0.restrictScalars ℝ‖ ≤ C₁ * (1 + t / 2) ^ (-α) :=
    (hC (t / 2) ht2).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by linarith) _))
  have hpow : t ^ α * (1 + t / 2) ^ (-α) ≤ (2 : ℝ) ^ α := by
    have h1 : t ^ α ≤ (2 : ℝ) ^ α * (1 + t / 2) ^ α := by
      rw [show t = 2 * (t / 2) by ring, Real.mul_rpow zero_le_two ht2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht2 (by linarith) hα.le) (by positivity)
    calc t ^ α * (1 + t / 2) ^ (-α)
        ≤ ((2 : ℝ) ^ α * (1 + t / 2) ^ α) * (1 + t / 2) ^ (-α) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)
      _ = (2 : ℝ) ^ α * ((1 + t / 2) ^ α * (1 + t / 2) ^ (-α)) := by ring
      _ = (2 : ℝ) ^ α := by
          rw [← Real.rpow_add (by linarith : 0 < 1 + t / 2), add_neg_cancel, Real.rpow_zero,
            mul_one]
  rw [hsplit]
  calc t ^ α * ‖(S.realOperator (t / 2) ∘L R0.restrictScalars ℝ) (S.realOperator (t / 2) y)‖
      ≤ t ^ α * ((C₁ * (1 + t / 2) ^ (-α)) * ‖S.realOperator (t / 2) y‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) (Real.rpow_nonneg ht α)
    _ = C₁ * (t ^ α * (1 + t / 2) ^ (-α)) * ‖S.realOperator (t / 2) y‖ := by ring
    _ ≤ C₁ * (2 : ℝ) ^ α * ‖S.realOperator (t / 2) y‖ := by gcongr

/-- **Little-$o$ asymptotic domain decay**: if `S` is a complex-linear $C_0$-semigroup on a complex
Banach space `X` that is polynomially stable of order `α`, then `S(t) x = o(t ^ (-α))` as
`t → ∞` for every `x : S.generator.domain`. -/
theorem IsPolynomiallyStableOfOrder.isLittleO_domain
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {α : ℝ}
    (h : S.IsPolynomiallyStableOfOrder α) (x : S.generator.domain) :
    (fun t : ℝ ↦ S.realOperator t (x : X)) =o[atTop] (fun t : ℝ ↦ t ^ (-α)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Metric.tendsto_nhds.mp (h.tendsto_rpow_mul_norm_domain hS x) c hc] with t ht hlt
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le α) (norm_nonneg _))] at hlt
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le (-α))]
  calc ‖S.realOperator t (x : X)‖
      = (t ^ α * ‖S.realOperator t (x : X)‖) * t ^ (-α) := by
          rw [mul_right_comm, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ c * t ^ (-α) := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg ht.le _)

/-- **Imaginary-axis resolvent and strong stability from `R(1, A)` decay**:
if `S` is a complex-linear $C_0$-semigroup on a complex Banach space `X` with `S.HasGrowthBound 0 M`
and `‖S(t) ∘ R(1, A)‖ → 0` as `t → ∞`, then `iℝ ⊆ ρ(A)` and `S` is strongly stable. -/
theorem imag_resolvent_and_isStronglyStable_of_tendsto_resolvent_one
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (htend : Tendsto (fun t : ℝ ↦
      ‖S.realOperator t ∘L
        (LinearPMap.resolvent (S.complexGenerator hS) 1).restrictScalars ℝ‖) atTop (𝓝 0)) :
    (∀ ω : ℝ, (ω : ℂ) * Complex.I ∈ (S.complexGenerator hS).resolventSet) ∧
      S.IsStronglyStable := by
  let A := S.complexGenerator hS
  let R1 := LinearPMap.resolvent A 1
  have h1_mem : (1 : ℂ) ∈ A.resolventSet :=
    S.mem_resolventSet_complexGenerator hS hb (by simp)
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  refine ⟨fun ω ↦ ?_, S.isStronglyStable_of_tendsto_domain hb fun x ↦ ?_⟩
  · set ε : ℝ := 1 / (2 * (1 + |ω|))
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htend) ε (by positivity)
    set T : ℝ := max T₀ 0
    have hT_nn : 0 ≤ T := le_max_right T₀ 0
    set η : ℝ := ‖S.realOperator T ∘L R1.restrictScalars ℝ‖
    have hη_lt : η < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hT₀ T (le_max_left T₀ 0)
    have hηω : η * (1 + |ω|) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hη_lt.le (by positivity)).trans_eq
        (by dsimp [ε]; field_simp [show (1 + |ω| : ℝ) ≠ 0 by positivity])
    have hη_half : η ≤ 1 / 2 := by nlinarith [abs_nonneg ω]
    refine (S.mem_resolventSet_and_norm_resolvent_le_of_imag_lower_bound hS hb ω
      (K := 1 + 2 * M * T) (by positivity) fun x ↦ ?_).1
    set y : X := ((ω : ℂ) * Complex.I) • (x : X) - A x
    have hftc := S.exp_neg_smul_realOperator_sub_eq_integral hS ((ω : ℂ) * Complex.I) hT_nn x
    have hexp_norm : ∀ t : ℝ, ‖Complex.exp (-(((ω : ℂ) * Complex.I) * (t : ℂ)))‖ = 1 :=
      fun t ↦ by rw [Complex.norm_exp]; simp
    have hint_le : ‖∫ t in (0 : ℝ)..T,
        Complex.exp (-(((ω : ℂ) * Complex.I) * (t : ℂ))) •
          S.realOperator t (A x - ((ω : ℂ) * Complex.I) • (x : X))‖ ≤ M * T * ‖y‖ := by
      have hle : ∀ t ∈ Set.uIoc 0 T,
          ‖Complex.exp (-(((ω : ℂ) * Complex.I) * (t : ℂ))) •
            S.realOperator t (A x - ((ω : ℂ) * Complex.I) • (x : X))‖ ≤ M * ‖y‖ := by
        intro t ht
        rw [Set.uIoc_of_le hT_nn] at ht
        rw [norm_smul, hexp_norm t, one_mul,
          show A x - ((ω : ℂ) * Complex.I) • (x : X) = -y by simp [y], map_neg, norm_neg]
        exact ((S.realOperator t).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (by simpa using hb.bound t ht.1.le) (norm_nonneg y))
      simpa [abs_of_nonneg hT_nn, mul_assoc, mul_left_comm, mul_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const hle
    have hx_le : ‖(x : X)‖ ≤ ‖S.realOperator T (x : X)‖ + M * T * ‖y‖ := by
      have h1 : (x : X) =
          Complex.exp (-(((ω : ℂ) * Complex.I) * (T : ℂ))) • S.realOperator T (x : X) -
            ∫ t in (0 : ℝ)..T, Complex.exp (-(((ω : ℂ) * Complex.I) * (t : ℂ))) •
              S.realOperator t (A x - ((ω : ℂ) * Complex.I) • (x : X)) := by
        rw [← hftc]; abel
      have h2 : ‖(x : X)‖ ≤
          ‖Complex.exp (-(((ω : ℂ) * Complex.I) * (T : ℂ))) • S.realOperator T (x : X)‖ +
            ‖∫ t in (0 : ℝ)..T, Complex.exp (-(((ω : ℂ) * Complex.I) * (t : ℂ))) •
              S.realOperator t (A x - ((ω : ℂ) * Complex.I) • (x : X))‖ :=
        (congrArg norm h1).le.trans (norm_sub_le _ _)
      rw [norm_smul, hexp_norm T, one_mul] at h2; linarith
    have h1x_le : ‖(1 : ℂ) • (x : X) - A x‖ ≤ (1 + |ω|) * ‖(x : X)‖ + ‖y‖ := by
      rw [show (1 : ℂ) • (x : X) - A x = ((1 : ℂ) - (ω : ℂ) * Complex.I) • (x : X) + y by
        dsimp [y]; rw [sub_smul]; abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by simp)) (norm_nonneg _)
    have hST_le : ‖S.realOperator T (x : X)‖ ≤ (1 / 2) * ‖(x : X)‖ + (1 / 2) * ‖y‖ := by
      have hx_R1 : (x : X) = R1 ((1 : ℂ) • (x : X) - A x) :=
        (LinearPMap.resolvent_smul_sub_apply h1_mem x).symm
      have hcomp : S.realOperator T (x : X) =
          (S.realOperator T ∘L R1.restrictScalars ℝ) ((1 : ℂ) • (x : X) - A x) := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ← hx_R1]
      calc ‖S.realOperator T (x : X)‖
          ≤ η * ‖(1 : ℂ) • (x : X) - A x‖ := hcomp ▸ ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * ((1 + |ω|) * ‖(x : X)‖ + ‖y‖) := mul_le_mul_of_nonneg_left h1x_le (norm_nonneg _)
        _ = (η * (1 + |ω|)) * ‖(x : X)‖ + η * ‖y‖ := by ring
        _ ≤ (1 / 2) * ‖(x : X)‖ + (1 / 2) * ‖y‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hηω (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hη_half (norm_nonneg _))
    linarith
  · have hxA : (x : X) ∈ A.domain := by
      simpa [A, S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, S.generator_domain]
        using x.property
    set w : X := (1 : ℂ) • (x : X) - A ⟨(x : X), hxA⟩
    have hx_eq : R1 w = (x : X) := LinearPMap.resolvent_smul_sub_apply h1_mem ⟨(x : X), hxA⟩
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by simpa using htend.mul_const ‖w‖)
    rw [← hx_eq]; exact (S.realOperator t ∘L R1.restrictScalars ℝ).le_opNorm w

/-- **Power-law `R(1, A)` decay implies `iℝ ⊆ ρ(A)` and strong stability**:
if `S` is a complex-linear $C_0$-semigroup on a complex Banach space `X` with `S.HasGrowthBound 0 M`
and `‖S(t) ∘ R(1, A)‖ = O(t ^ (-γ))` as `t → ∞` for some `γ > 0`, then `iℝ ⊆ ρ(A)` and `S` is
strongly stable. -/
theorem imag_resolvent_and_isStronglyStable_of_isBigO_resolvent_one
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {M γ : ℝ}
    (hb : S.HasGrowthBound 0 M) (hγ : 0 < γ)
    (hO : (fun t : ℝ ↦
      ‖S.realOperator t ∘L
        (LinearPMap.resolvent (S.complexGenerator hS) 1).restrictScalars ℝ‖) =O[atTop]
      (fun t : ℝ ↦ t ^ (-γ))) :
    (∀ ω : ℝ, (ω : ℂ) * Complex.I ∈ (S.complexGenerator hS).resolventSet) ∧
      S.IsStronglyStable :=
  S.imag_resolvent_and_isStronglyStable_of_tendsto_resolvent_one hS hb
    (hO.trans_tendsto (tendsto_rpow_neg_atTop hγ))

end LittleOAndResolventOne

end StronglyContinuousSemigroup

/-! ### Section 2: Shifted fractional powers `(I - A)^{-β}` and moment inequality -/

section ScalarBalakrishnanRightHalfPlane

private lemma integrableOn_rpow_neg_div_add_Ioi {θ a : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 < a) : IntegrableOn (fun s : ℝ ↦ s ^ (-θ) / (a + s)) (Ioi 0) := by
  rw [show Ioi (0 : ℝ) = Ioo 0 a ∪ Ici a from Set.ext fun x ↦
    ⟨fun hx ↦ (lt_or_ge x a).imp (⟨hx, ·⟩) id, fun h ↦ h.elim And.left (lt_of_lt_of_le ha)⟩]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun s : ℝ ↦ a⁻¹ * s ^ (-θ)) (Ioo 0 a) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul a⁻¹
    refine h1.mono' (ContinuousOn.aestronglyMeasurable (fun s hs ↦
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs.1.ne')).div
        (continuousAt_const.add continuousAt_id)
        (show a + s ≠ 0 by linarith [hs.1])).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _) (by linarith [hs.1])),
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (by linarith [hs.1]))
      (Real.rpow_nonneg hs.1.le _)
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -θ - 1 < -1) ha).mono'
      (ContinuousOn.aestronglyMeasurable (fun s hs ↦
        ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (lt_trans ha hs).ne')).div
          (continuousAt_const.add continuousAt_id)
          (show a + s ≠ 0 by linarith [mem_Ioi.mp hs])).continuousWithinAt) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans ha hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith)),
      Real.rpow_sub hs0, Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) hs0 (by linarith)

private lemma sin_div_pi_mul_integral_one_add {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (Real.sin (Real.pi * θ) / Real.pi) * ∫ s in Ioi (0 : ℝ), s ^ (-θ) / (1 + s) = 1 := by
  have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) (balakrishnanInv_expNegOne_eq_id hθ0 hθ1)
  simp only [ContinuousLinearMap.id_apply] at h1
  set S := (StronglyContinuousSemigroup.id ℂ).expShift 1
  have hb : S.HasGrowthBound 0 1 :=
    ((StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := 1)).mono_omega
      (by norm_num)
  rw [S.balakrishnanInv_apply expNegOne_isComplexLinear hb
    (expNegOne_resolvent_nonneg_eq 0 le_rfl).1 hθ0 hθ1 1] at h1
  have hint_eq : ∫ s in Ioi (0 : ℝ), (s ^ (-θ) : ℝ) •
        LinearPMap.resolvent (S.complexGenerator expNegOne_isComplexLinear) (s : ℂ) 1 =
      ((∫ s in Ioi (0 : ℝ), s ^ (-θ) / (1 + s) : ℝ) : ℂ) := by
    rw [show ((∫ s in Ioi (0 : ℝ), s ^ (-θ) / (1 + s) : ℝ) : ℂ) =
        ∫ s in Ioi (0 : ℝ), ((s ^ (-θ) / (1 + s) : ℝ) : ℂ) from
      (integral_ofReal (f := fun s : ℝ ↦ s ^ (-θ) / (1 + s))).symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [(expNegOne_resolvent_nonneg_eq s (mem_Ioi.mp hs).le).2, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, Complex.real_smul,
      ← Complex.ofReal_mul, div_eq_mul_inv]
  rw [hint_eq, ← Complex.coe_smul, smul_eq_mul, ← Complex.ofReal_mul] at h1
  exact Complex.ofReal_injective (by simpa using h1)

/-- Holomorphic evaluation of the scalar Balakrishnan integral on `{w : ℂ | 0 < w.re}`. -/
private lemma scalar_balakrishnan_integral_eq_cpow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {w : ℂ} (hw : 0 < w.re) :
    ((Real.sin (Real.pi * θ) / Real.pi : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), (((s ^ (-θ) : ℝ) : ℂ) * ((s : ℂ) + w)⁻¹)) =
      w ^ ((-θ : ℝ) : ℂ) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let f : ℂ → ℂ := fun z ↦
    ((Real.sin (Real.pi * θ) / Real.pi : ℝ) : ℂ) *
      ∫ s in Ioi (0 : ℝ), (((s ^ (-θ) : ℝ) : ℂ) * ((s : ℂ) + z)⁻¹)
  let g : ℂ → ℂ := fun z ↦ z ^ ((-θ : ℝ) : ℂ)
  have hg_diff : DifferentiableOn ℂ g U :=
    differentiableOn_id.cpow_const fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have hf_diff : DifferentiableOn ℂ f U := by
    refine DifferentiableOn.const_mul (fun z₀ hz₀ ↦ ?_) _
    change 0 < z₀.re at hz₀
    set δ : ℝ := z₀.re / 2
    have hδ_pos : 0 < δ := half_pos hz₀
    have hball_re : ∀ z ∈ Metric.ball z₀ δ, δ < z.re := fun z hz ↦ by
      have h1 := (abs_lt.mp ((Complex.abs_re_le_norm (z - z₀)).trans_lt
        (by simpa [dist_eq_norm] using hz))).1
      dsimp [δ] at h1 ⊢; linarith
    have hsz_ne : ∀ z ∈ Metric.ball z₀ δ, ∀ s : ℝ, 0 < s → (s : ℂ) + z ≠ 0 :=
      fun z hz s hs h0 ↦ by
        have hre : 0 < ((s : ℂ) + z).re := by simp; linarith [hball_re z hz]
        rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have hnorm_inv : ∀ z ∈ Metric.ball z₀ δ, ∀ s : ℝ, 0 < s →
        ‖((s : ℂ) + z)⁻¹‖ ≤ (δ + s)⁻¹ := fun z hz s hs ↦ by
      rw [norm_inv]; refine inv_anti₀ (by linarith) ?_
      exact (show δ + s ≤ ((s : ℂ) + z).re by simp; linarith [hball_re z hz]).trans
        (Complex.re_le_norm _)
    let F : ℂ → ℝ → ℂ := fun z s ↦ ((s ^ (-θ) : ℝ) : ℂ) * ((s : ℂ) + z)⁻¹
    let F' : ℂ → ℝ → ℂ := fun z s ↦ -(((s ^ (-θ) : ℝ) : ℂ) * (((s : ℂ) + z) ^ 2)⁻¹)
    have hF_meas_ball : ∀ z ∈ Metric.ball z₀ δ,
        AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) := fun z hz ↦
      ContinuousOn.aestronglyMeasurable (fun s hs ↦
        ((Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (mem_Ioi.mp hs).ne'))).mul
          ((Complex.continuous_ofReal.add continuous_const).continuousAt.inv₀
            (hsz_ne z hz s (mem_Ioi.mp hs)))).continuousWithinAt) measurableSet_Ioi
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi (0 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (fun s hs ↦
        (((Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (mem_Ioi.mp hs).ne'))).mul
          (((Complex.continuous_ofReal.add continuous_const).pow 2).continuousAt.inv₀
            (pow_ne_zero 2 (hsz_ne z₀ (Metric.mem_ball_self hδ_pos) s (mem_Ioi.mp hs))))
          ).neg).continuousWithinAt) measurableSet_Ioi
    have hF_int : Integrable (F z₀) (volume.restrict (Ioi (0 : ℝ))) := by
      refine (integrableOn_rpow_neg_div_add_Ioi hθ0 hθ1 hδ_pos).mono'
        (hF_meas_ball z₀ (Metric.mem_ball_self hδ_pos)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hs0.le _), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hnorm_inv z₀ (Metric.mem_ball_self hδ_pos) s hs0)
        (Real.rpow_nonneg hs0.le _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ_pos)
      (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hδ_pos) hF_meas_ball) hF_int hF'_meas
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
        have hs0 : 0 < s := mem_Ioi.mp hs
        dsimp only [F']
        rw [norm_neg, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hs0.le _),
          ← inv_pow, norm_pow]
        calc s ^ (-θ) * ‖((s : ℂ) + z)⁻¹‖ ^ 2
            ≤ s ^ (-θ) * (δ + s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hnorm_inv z hz s hs0) 2)
              (Real.rpow_nonneg hs0.le _)
          _ = ((δ + s)⁻¹) * (s ^ (-θ) / (δ + s)) := by rw [sq, div_eq_mul_inv]; ring
          _ ≤ δ⁻¹ * (s ^ (-θ) / (δ + s)) := mul_le_mul_of_nonneg_right
              (inv_anti₀ hδ_pos (by linarith))
              (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith)))
      ((integrableOn_rpow_neg_div_add_Ioi hθ0 hθ1 hδ_pos).const_mul δ⁻¹)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
        have hd : HasDerivAt (fun u : ℂ ↦ ((s : ℂ) + u)⁻¹) (-(((s : ℂ) + z) ^ 2)⁻¹) z :=
          (((hasDerivAt_id' z).const_add (s : ℂ)).inv
            (hsz_ne z hz s (mem_Ioi.mp hs))).congr_deriv (by ring)
        simpa [F, F', mul_neg] using hd.const_mul (((s ^ (-θ) : ℝ) : ℂ)))
      ).2.differentiableAt.differentiableWithinAt
  have hreal_eq : ∀ {r : ℝ}, 0 < r → f (r : ℂ) = g (r : ℂ) := fun {r} hr ↦ by
    dsimp only [f, g]
    have hint_real : ∫ s in Ioi (0 : ℝ), (((s ^ (-θ) : ℝ) : ℂ) * ((s : ℂ) + (r : ℂ))⁻¹) =
        ((∫ s in Ioi (0 : ℝ), s ^ (-θ) / (s + r) : ℝ) : ℂ) := by
      rw [show ((∫ s in Ioi (0 : ℝ), s ^ (-θ) / (s + r) : ℝ) : ℂ) =
          ∫ s in Ioi (0 : ℝ), ((s ^ (-θ) / (s + r) : ℝ) : ℂ) from
        (integral_ofReal (f := fun s : ℝ ↦ s ^ (-θ) / (s + r))).symm]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      push_cast; rw [div_eq_mul_inv]
    have hscale : ∫ s in Ioi (0 : ℝ), s ^ (-θ) / (s + r) =
        r ^ (-θ) * ∫ u in Ioi (0 : ℝ), u ^ (-θ) / (1 + u) := by
      have hchg := integral_comp_mul_left_Ioi' (fun s : ℝ ↦ s ^ (-θ) / (s + r)) 0 hr
      rw [mul_zero, smul_eq_mul] at hchg
      rw [← hchg, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [Real.mul_rpow hr.le hu0.le, show r * u + r = r * (1 + u) by ring]
      field_simp [hr.ne', show 1 + u ≠ 0 by linarith]
    rw [hint_real, hscale, ← Complex.ofReal_mul, ← mul_assoc,
      show (Real.sin (Real.pi * θ) / Real.pi) * r ^ (-θ) *
          (∫ u in Ioi (0 : ℝ), u ^ (-θ) / (1 + u)) =
        r ^ (-θ) * ((Real.sin (Real.pi * θ) / Real.pi) *
          ∫ u in Ioi (0 : ℝ), u ^ (-θ) / (1 + u)) by ring,
      sin_div_pi_mul_integral_one_add hθ0 hθ1, mul_one, Complex.ofReal_cpow hr.le]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    have hseq : Tendsto (fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
        rw [add_zero] at h1
        exact (Complex.continuous_ofReal.tendsto 1).comp h1
      · simp only [mem_compl_iff, mem_singleton_iff, Complex.ext_iff, Complex.ofReal_re,
          Complex.one_re]
        intro h; linarith [h.1, show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    exact hseq.frequently <| (Eventually.of_forall fun n : ℕ ↦
      hreal_eq (by positivity : 0 < 1 + ((n : ℝ) + 1)⁻¹)).frequently
  exact (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp [U] : (1 : ℂ) ∈ U) hfreq hw

end ScalarBalakrishnanRightHalfPlane

namespace ContractionSemigroup

section ResolventOnePow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Any identity contraction semigroup on a complex normed space is complex linear. -/
theorem id_isComplexLinear :
    (ContractionSemigroup.id X).toStronglyContinuousSemigroup.IsComplexLinear :=
  (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun _ _ _ ↦ by simp

/-- Exponential shifting by `1` preserves complex linearity of a contraction semigroup. -/
theorem expShift_one_isComplexLinear (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    (S.toStronglyContinuousSemigroup.expShift 1).IsComplexLinear :=
  (S.toStronglyContinuousSemigroup.expShift 1).isComplexLinear_iff.mpr fun t z x ↦ by
    rw [StronglyContinuousSemigroup.expShift_apply_apply,
      StronglyContinuousSemigroup.expShift_apply_apply, hS.map_smul, smul_comm]

/-- Exponential shifting a contraction semigroup by `1` yields growth bound `(0, 1)`. -/
theorem expShift_one_hasGrowthBound_zero (S : ContractionSemigroup X) :
    (S.toStronglyContinuousSemigroup.expShift 1).HasGrowthBound 0 1 :=
  (S.hasGrowthBound.expShift (lambda := 1)).mono_omega (by norm_num)

private lemma complexGenerator_expShift_one (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    (S.toStronglyContinuousSemigroup.expShift 1).complexGenerator
        (S.expShift_one_isComplexLinear hS) =
      LinearPMap.subScalar (S.toStronglyContinuousSemigroup.complexGenerator hS) 1 := by
  refine
    (S.toStronglyContinuousSemigroup.expShift 1).complexGenerator_eq_of_generator_eq_restrictScalars
      (S.expShift_one_isComplexLinear hS) ?_
  rw [StronglyContinuousSemigroup.generator_expShift]
  refine LinearPMap.ext (by ext y; simp) fun x hx₁ hx₂ ↦ ?_
  rw [LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply,
    LinearPMap.subScalar_apply, one_smul, one_smul,
    S.toStronglyContinuousSemigroup.complexGenerator_apply hS]

/-- `0` lies in the complex resolvent set of the shifted semigroup `S.expShift 1`. -/
theorem zero_mem_resolventSet_expShift_one [CompleteSpace X] (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    (0 : ℂ) ∈ ((S.toStronglyContinuousSemigroup.expShift 1).complexGenerator
      (S.expShift_one_isComplexLinear hS)).resolventSet :=
  (S.toStronglyContinuousSemigroup.expShift 1).mem_resolventSet_complexGenerator
    (S.expShift_one_isComplexLinear hS) (S.hasGrowthBound.expShift (lambda := 1)) (by simp)

private lemma resolvent_expShift_one_eq (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {z : ℂ}
    (hz : z + 1 ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    LinearPMap.resolvent
        ((S.toStronglyContinuousSemigroup.expShift 1).complexGenerator
          (S.expShift_one_isComplexLinear hS)) z =
      LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS) (z + 1) := by
  rw [S.complexGenerator_expShift_one hS, TauCeti.LinearPMap.resolvent_subScalar hz]

/-- **Shifted negative fractional powers `(I - A)^{-β}`** (`resolventOnePow S hS β : X →L[ℂ] X`)
of a complex-linear contraction semigroup `S` on a complex normed space `X`, defined as
`negPow` of the exponentially shifted semigroup `e^{-t} S(t)`. -/
def resolventOnePow (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (β : ℝ) : X →L[ℂ] X :=
  (S.toStronglyContinuousSemigroup.expShift 1).negPow (S.expShift_one_isComplexLinear hS) β

/-- Definitional unfolding of `ContractionSemigroup.resolventOnePow`. -/
theorem resolventOnePow_def (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (β : ℝ) :
    S.resolventOnePow hS β =
      (S.toStronglyContinuousSemigroup.expShift 1).negPow
        (S.expShift_one_isComplexLinear hS) β := by
  rw [resolventOnePow]

/-- At `β = 0`, `resolventOnePow S hS 0` is the identity operator `ContinuousLinearMap.id ℂ X`. -/
@[simp, grind =]
theorem resolventOnePow_zero (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    S.resolventOnePow hS 0 = ContinuousLinearMap.id ℂ X := by
  rw [resolventOnePow_def, StronglyContinuousSemigroup.negPow_zero]

/-- At natural integer exponents `n : ℕ`, `resolventOnePow S hS n = R(1, A) ^ n`. -/
theorem resolventOnePow_natCast [CompleteSpace X] (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (n : ℕ) :
    S.resolventOnePow hS (n : ℝ) =
      LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS) 1 ^ n := by
  have h1 : (0 : ℂ) + 1 ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet :=
    S.toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator hS S.hasGrowthBound (by simp)
  rw [resolventOnePow_def, StronglyContinuousSemigroup.negPow_natCast,
    S.resolvent_expShift_one_eq hS h1, zero_add]

/-- At `β = 1`, `resolventOnePow S hS 1` equals the resolvent `R(1, A)`. -/
theorem resolventOnePow_one [CompleteSpace X] (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    S.resolventOnePow hS 1 =
      LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS) 1 := by
  simpa using S.resolventOnePow_natCast hS 1

/-- Additive semigroup law for `resolventOnePow`: for `β₁ ≥ 0` and `β₂ ≥ 0`,
`resolventOnePow S hS β₁ ∘L resolventOnePow S hS β₂ = resolventOnePow S hS (β₁ + β₂)`. -/
theorem resolventOnePow_add [CompleteSpace X] (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    S.resolventOnePow hS β₁ ∘L S.resolventOnePow hS β₂ =
      S.resolventOnePow hS (β₁ + β₂) :=
  (S.toStronglyContinuousSemigroup.expShift 1).negPow_add (S.expShift_one_isComplexLinear hS)
    S.expShift_one_hasGrowthBound_zero (S.zero_mem_resolventSet_expShift_one hS) hβ₁ hβ₂

/-- `S(t)` commutes with `resolventOnePow S hS β` for every `β : ℝ`, `t : ℝ`, and `x : X`. -/
theorem realOperator_resolventOnePow_comm [CompleteSpace X] (S : ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (β t : ℝ) (x : X) :
    S.toStronglyContinuousSemigroup.realOperator t (S.resolventOnePow hS β x) =
      S.resolventOnePow hS β (S.toStronglyContinuousSemigroup.realOperator t x) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [S.toStronglyContinuousSemigroup.realOperator_of_nonpos_apply ht.le,
      S.toStronglyContinuousSemigroup.realOperator_of_nonpos_apply ht.le]
  · have hcomm := (S.toStronglyContinuousSemigroup.expShift 1).realOperator_negPow_comm
      (S.expShift_one_isComplexLinear hS) S.expShift_one_hasGrowthBound_zero
      (S.zero_mem_resolventSet_expShift_one hS) β t x
    rw [StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ 1 t ht,
      StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ 1 t ht,
      ← S.resolventOnePow_def hS β,
      show Real.exp (-(1 * t)) • S.toStronglyContinuousSemigroup.realOperator t x =
        ((Real.exp (-(1 * t)) : ℝ) : ℂ) • S.toStronglyContinuousSemigroup.realOperator t x from
        (Complex.coe_smul _ _).symm,
      ContinuousLinearMap.map_smul, Complex.coe_smul] at hcomm
    exact smul_right_injective X (Real.exp_ne_zero _) hcomm

/-- **Moment interpolation inequality for `resolventOnePow`**: for every `β > 0`, there exists
`C > 0` such that for all `x ∈ D(A)`,
`‖x‖ ≤ C * ‖x - A x‖ ^ (β / (1 + β)) * ‖(I - A)^{-β} x‖ ^ (1 / (1 + β))`. -/
theorem exists_norm_le_sub_generator_rpow_mul_resolventOnePow_rpow [CompleteSpace X]
    (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
      ‖(x : X)‖ ≤
        C * ‖(x : X) - S.toStronglyContinuousSemigroup.complexGenerator hS x‖ ^ (β / (1 + β)) *
          ‖S.resolventOnePow hS β (x : X)‖ ^ (1 / (1 + β)) := by
  let S₁ := S.toStronglyContinuousSemigroup.expShift 1
  let hS₁ := S.expShift_one_isComplexLinear hS
  let A := S.toStronglyContinuousSemigroup.complexGenerator hS
  obtain ⟨C, hC_pos, hC⟩ := S₁.norm_resolvent_zero_apply_le_interp hS₁
    S.expShift_one_hasGrowthBound_zero (S.zero_mem_resolventSet_expShift_one hS)
    (by linarith : 1 ≤ 1 + β)
  have h1_mem : (1 : ℂ) ∈ A.resolventSet :=
    S.toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator hS S.hasGrowthBound (by simp)
  have hR0_eq : LinearPMap.resolvent (S₁.complexGenerator hS₁) 0 = LinearPMap.resolvent A 1 := by
    simpa [A] using S.resolvent_expShift_one_eq hS (z := 0) (by simpa using h1_mem)
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  let y : X := (x : X) - A x
  have hR1y : LinearPMap.resolvent A 1 y = (x : X) := by
    simpa [A, y, one_smul] using LinearPMap.resolvent_smul_sub_apply h1_mem x
  have hneg_y : S₁.negPow hS₁ (1 + β) y = S.resolventOnePow hS β (x : X) := by
    have hadd := S.resolventOnePow_add hS hβ.le zero_le_one
    rw [add_comm β 1] at hadd
    calc S₁.negPow hS₁ (1 + β) y
        = S.resolventOnePow hS (1 + β) y :=
          congrArg (· y) (S.resolventOnePow_def hS (1 + β)).symm
      _ = S.resolventOnePow hS β (S.resolventOnePow hS 1 y) := by
          rw [← hadd, ContinuousLinearMap.comp_apply]
      _ = S.resolventOnePow hS β (x : X) := by rw [S.resolventOnePow_one hS, hR1y]
  have hexp_eq : 1 - 1 / (1 + β) = β / (1 + β) := by
    field_simp [show (1 + β : ℝ) ≠ 0 by linarith]; ring
  have hstep := hC y
  rw [hR0_eq, hR1y, hneg_y, hexp_eq] at hstep
  exact hstep.trans_eq (by dsimp [y, A]; ring)

end ResolventOnePow

section SkewEigenpair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma inner_resolvent_add_one_of_skew_eigenpair (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {ω : ℝ} {e : H}
    (he : ∀ y : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
      ⟪e, S.toStronglyContinuousSemigroup.complexGenerator hS y⟫_ℂ =
        -(((ω : ℂ) * Complex.I) * ⟪e, (y : H)⟫_ℂ))
    {s : ℝ} (hs : 0 ≤ s) (v : H) :
    ⟪e, LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
        ((s : ℂ) + 1) v⟫_ℂ =
      ((s : ℂ) + (1 + (ω : ℂ) * Complex.I))⁻¹ * ⟪e, v⟫_ℂ := by
  let A := S.toStronglyContinuousSemigroup.complexGenerator hS
  have hz_mem : (s : ℂ) + 1 ∈ A.resolventSet :=
    S.toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator hS S.hasGrowthBound
      (by simp; linarith)
  let y : A.domain := ⟨LinearPMap.resolvent A ((s : ℂ) + 1) v,
    LinearPMap.resolvent_mem_domain hz_mem v⟩
  have hinner : ⟪e, v⟫_ℂ = ((s : ℂ) + (1 + (ω : ℂ) * Complex.I)) * ⟪e, (y : H)⟫_ℂ := by
    calc ⟪e, v⟫_ℂ = ⟪e, ((s : ℂ) + 1) • (y : H) - A y⟫_ℂ := by
          rw [LinearPMap.smul_sub_apply_resolvent hz_mem v]
      _ = ((s : ℂ) + 1) * ⟪e, (y : H)⟫_ℂ - (-(((ω : ℂ) * Complex.I) * ⟪e, (y : H)⟫_ℂ)) := by
          rw [inner_sub_right, inner_smul_right, he y]
      _ = ((s : ℂ) + (1 + (ω : ℂ) * Complex.I)) * ⟪e, (y : H)⟫_ℂ := by ring
  have hw_ne : (s : ℂ) + (1 + (ω : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
    have hre : 0 < ((s : ℂ) + (1 + (ω : ℂ) * Complex.I)).re := by simp; linarith
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  rw [hinner, inv_mul_cancel_left₀ hw_ne]

/-- **Imaginary co-eigenpair inner-product evaluation for `resolventOnePow`**:
if `0 ≤ β`, `ω : ℝ`, and `e : H` satisfies `⟪e, A y⟫_ℂ = -(iω) * ⟪e, y⟫_ℂ` for all `y ∈ D(A)`,
then `⟪e, (I - A)^{-β} x₀⟫_ℂ = (1 + iω)^{-β} * ⟪e, x₀⟫_ℂ` for every `x₀ : H`. -/
theorem inner_resolventOnePow_of_skew_eigenpair (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {β : ℝ} (hβ : 0 ≤ β)
    {ω : ℝ} {e : H}
    (he : ∀ y : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
      ⟪e, S.toStronglyContinuousSemigroup.complexGenerator hS y⟫_ℂ =
        -(((ω : ℂ) * Complex.I) * ⟪e, (y : H)⟫_ℂ))
    (x₀ : H) :
    ⟪e, S.resolventOnePow hS β x₀⟫_ℂ =
      ((1 : ℂ) + (ω : ℂ) * Complex.I) ^ ((-β : ℝ) : ℂ) * ⟪e, x₀⟫_ℂ := by
  set w : ℂ := 1 + (ω : ℂ) * Complex.I
  have hw_re : 0 < w.re := by simp [w]
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  let A := S.toStronglyContinuousSemigroup.complexGenerator hS
  have hpow_nat : ∀ (n : ℕ) (v : H),
      ⟪e, (LinearPMap.resolvent A 1 ^ n) v⟫_ℂ = w ^ ((-(n : ℝ)) : ℂ) * ⟪e, v⟫_ℂ := by
    intro n; induction n with
    | zero => intro v; simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      intro v
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have h1 := S.inner_resolvent_add_one_of_skew_eigenpair hS he (le_rfl : (0 : ℝ) ≤ 0)
        ((LinearPMap.resolvent A 1 ^ n) v)
      simp only [Complex.ofReal_zero, zero_add] at h1
      rw [h1, ih v, ← mul_assoc]; congr 1
      rw [show (1 + (ω : ℂ) * Complex.I)⁻¹ = w ^ ((-1 : ℝ) : ℂ) by simp [w, Complex.cpow_neg_one],
        ← Complex.cpow_add _ _ hw_ne]
      congr 1; push_cast; ring
  set n : ℕ := ⌊β⌋₊
  set θ : ℝ := β - (n : ℝ)
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hβ)
  have hθ_lt1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one β)
  have hdecomp : S.resolventOnePow hS β =
      S.resolventOnePow hS (n : ℝ) ∘L S.resolventOnePow hS θ := by
    rw [S.resolventOnePow_add hS (Nat.cast_nonneg n) hθ_nn]; congr 1; dsimp [θ]; ring
  rw [hdecomp, ContinuousLinearMap.comp_apply, S.resolventOnePow_natCast hS n, hpow_nat n]
  rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
  · rw [← hθ0, S.resolventOnePow_zero hS, ContinuousLinearMap.id_apply]
    congr 2; rw [show β = (n : ℝ) by linarith]; push_cast; ring
  · let S₁ := S.toStronglyContinuousSemigroup.expShift 1
    let hS₁ := S.expShift_one_isComplexLinear hS
    have hb₁ := S.expShift_one_hasGrowthBound_zero
    have h0₁ := S.zero_mem_resolventSet_expShift_one hS
    rw [show S.resolventOnePow hS θ x₀ = S₁.balakrishnanInv hS₁ θ x₀ by
        rw [resolventOnePow_def, S₁.negPow_eq_balakrishnanInv hS₁ hθ_pos hθ_lt1],
      S₁.balakrishnanInv_apply hS₁ hb₁ h0₁ hθ_pos hθ_lt1 x₀, ← Complex.coe_smul,
      inner_smul_right]
    let φ : H →L[ℝ] ℂ := (innerSL ℂ e).restrictScalars ℝ
    have hint_vec : IntegrableOn
        (fun s : ℝ ↦ (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S₁.complexGenerator hS₁) (s : ℂ) x₀)
        (Ioi 0) :=
      ((ContinuousLinearMap.apply ℂ H x₀).restrictScalars ℝ).integrable_comp
        (S₁.integrableOn_rpow_neg_smul_resolvent hS₁ hb₁ h0₁ hθ_pos hθ_lt1)
    have hφ_int : ⟪e, ∫ s in Ioi (0 : ℝ),
          (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S₁.complexGenerator hS₁) (s : ℂ) x₀⟫_ℂ =
        (∫ s in Ioi (0 : ℝ), (((s ^ (-θ) : ℝ) : ℂ) * ((s : ℂ) + w)⁻¹)) * ⟪e, x₀⟫_ℂ := by
      change φ (∫ s in Ioi (0 : ℝ),
        (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S₁.complexGenerator hS₁) (s : ℂ) x₀) = _
      rw [← φ.integral_comp_comm hint_vec, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs1_mem : (s : ℂ) + 1 ∈ A.resolventSet :=
        S.toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator hS S.hasGrowthBound
          (by simp; linarith [mem_Ioi.mp hs])
      change ⟪e, (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S₁.complexGenerator hS₁) (s : ℂ) x₀⟫_ℂ = _
      rw [← Complex.coe_smul, inner_smul_right, S.resolvent_expShift_one_eq hS hs1_mem,
        S.inner_resolvent_add_one_of_skew_eigenpair hS he (mem_Ioi.mp hs).le x₀, mul_assoc]
    rw [hφ_int, ← mul_assoc ((Real.sin (Real.pi * θ) / Real.pi : ℝ) : ℂ),
      scalar_balakrishnan_integral_eq_cpow hθ_pos hθ_lt1 hw_re, ← mul_assoc,
      ← Complex.cpow_add _ _ hw_ne]
    congr 2; dsimp [θ]; push_cast; ring

/-- **Imaginary co-eigenpair norm evaluation for `resolventOnePow`**:
if `0 ≤ β`, `ω : ℝ`, and `e : H` satisfies `⟪e, A y⟫_ℂ = -(iω) * ⟪e, y⟫_ℂ` for all `y ∈ D(A)`,
then `‖⟪e, (I - A)^{-β} x₀⟫_ℂ‖ = (1 + ω ^ 2) ^ (-β / 2) * ‖⟪e, x₀⟫_ℂ‖` for every `x₀ : H`. -/
theorem norm_inner_resolventOnePow_of_skew_eigenpair (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {β : ℝ} (hβ : 0 ≤ β)
    {ω : ℝ} {e : H}
    (he : ∀ y : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
      ⟪e, S.toStronglyContinuousSemigroup.complexGenerator hS y⟫_ℂ =
        -(((ω : ℂ) * Complex.I) * ⟪e, (y : H)⟫_ℂ))
    (x₀ : H) :
    ‖⟪e, S.resolventOnePow hS β x₀⟫_ℂ‖ = (1 + ω ^ 2) ^ (-β / 2) * ‖⟪e, x₀⟫_ℂ‖ := by
  rw [S.inner_resolventOnePow_of_skew_eigenpair hS hβ he x₀, norm_mul, Complex.norm_cpow_real]
  congr 1
  have hnorm_sq : Complex.normSq ((1 : ℂ) + (ω : ℂ) * Complex.I) = 1 + ω ^ 2 := by
    rw [show (1 : ℂ) + (ω : ℂ) * Complex.I = ⟨1, ω⟩ from Complex.ext (by simp) (by simp),
      Complex.normSq_mk]; ring
  rw [Complex.norm_def, hnorm_sq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

end SkewEigenpair

end ContractionSemigroup

end TauCeti.Semigroups

namespace Semigroups

section Witnesses

/-- Nontrivial witness for `TauCeti.Semigroups.ContractionSemigroup.resolventOnePow` on `ℂ`:
for the identity contraction semigroup (`A = 0`), `(I - A)^{-β} = id` for all `β ≥ 0`. -/
theorem resolventOnePow_id_complex {β : ℝ} (hβ : 0 ≤ β) :
    (TauCeti.Semigroups.ContractionSemigroup.id ℂ).resolventOnePow
      TauCeti.Semigroups.ContractionSemigroup.id_isComplexLinear β =
      ContinuousLinearMap.id ℂ ℂ := by
  have heq : ∀ h : ((TauCeti.Semigroups.ContractionSemigroup.id ℂ
      ).toStronglyContinuousSemigroup.expShift 1).IsComplexLinear,
      ((TauCeti.Semigroups.ContractionSemigroup.id ℂ).toStronglyContinuousSemigroup.expShift
        1).negPow h β = ContinuousLinearMap.id ℂ ℂ := by
    rw [TauCeti.Semigroups.ContractionSemigroup.id_toStronglyContinuousSemigroup]
    intro _
    exact TauCeti.Semigroups.negPow_expNegOne_eq_id hβ
  rw [TauCeti.Semigroups.ContractionSemigroup.resolventOnePow_def]
  exact heq _

end Witnesses

end Semigroups

end
