module

public import PaperLib.Probability.Control.ObstacleStoppingVerification

/-!
# Even Half-Space Inward-Clamping Singular Control Verification

Unconditional dyadic-grid verification lower bounds for two-sided finite-fuel singular stochastic
control driven by a continuous filtered pre-Brownian motion $W$
(`TauCeti.Probability.IsFilteredPreBrownianReal`) when the candidate value function
$\tilde{Q}(x, c)$ is spatially even on $\mathbb{R} \times [0, c_0)$ and satisfies the inward
gradient bound $\tilde{Q}_x + \tilde{Q}_c \le 1$ on $[0, \infty) \times (0, c_0)$ **without**
requiring spatial monotonicity $0 \le \tilde{Q}_x$ on $[0, \infty)$.

Building on `PaperLib.Probability.Control.ObstacleStoppingVerification`, a pathwise dyadic
inward-clamping trajectory $(\hat{Y}_k, \hat{C}_k)$ tracks $|\hat{Y}_k| \le |Y_{t_k}|$ with
nonnegative saved fuel $S_k = \hat{C}_k - C_{t_k} \ge 0$ dominating $|\hat{Y}_k - Y_{t_k}|$.
Abel summation bounds the discounted clamped fuel expenditure by the true discounted fuel cost,
yielding a finite-horizon dyadic telescoping inequality that feeds directly into
`ProbabilityTheory.dyadic_finiteFuel_verification_of_telescoping`.

## Main declarations

* `ProbabilityTheory.evenHalfspace_verification_le_expectedFiniteFuelCostENNReal`,
  `ProbabilityTheory.evenHalfspace_verification_le_finiteFuelValueENNReal`,
  `ProbabilityTheory.evenHalfspace_verification_le_finiteFuelValue`,
  `ProbabilityTheory.evenHalfspace_verification_le_monotoneFiniteFuelValueENNReal`,
  `ProbabilityTheory.evenHalfspace_verification_le_monotoneFiniteFuelValue`: even half-space
  singular verification lower bounds without spatial monotonicity on `[0, ∞)`.
* `ProbabilityTheory.exists_evenHalfspace_candidate_neg_deriv`: explicit smooth even rational
  candidate `(1 / 16) * x ^ 2 / (1 + x ^ 4)` satisfying all verification hypotheses for
  `(α, lam, delta, c₀) = (1, 1, 10, 1)` with strictly negative spatial derivative at `(2, 1/2)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Deterministic Inward Clamping and Dyadic Comparison Sequence -/

section InwardClamping

private def inwardClampPos (a b : ℝ) : ℝ :=
  if |a| ≤ |b| then a else if 0 ≤ a then |b| else -|b|

private def inwardClampFuel (a b : ℝ) : ℝ :=
  max (|a| - |b|) 0

private lemma inwardClamp_props (a b : ℝ) :
    |inwardClampPos a b| ≤ |b| ∧ 0 ≤ inwardClampFuel a b ∧
      |inwardClampPos a b - b| + inwardClampFuel a b ≤ |a - b| ∧
      ((0 ≤ a ∧ inwardClampPos a b = a - inwardClampFuel a b ∧ 0 ≤ inwardClampPos a b) ∨
        (a < 0 ∧ inwardClampPos a b = a + inwardClampFuel a b ∧ inwardClampPos a b ≤ 0)) := by
  dsimp only [inwardClampPos, inwardClampFuel]
  by_cases hle : |a| ≤ |b|
  · rw [ite_eq_left hle, max_eq_right (sub_nonpos.mpr hle)]
    refine ⟨hle, le_rfl, by linarith, ?_⟩
    rcases le_or_gt 0 a with ha | ha
    · exact Or.inl ⟨ha, (sub_zero a).symm, ha⟩
    · exact Or.inr ⟨ha, (add_zero a).symm, ha.le⟩
  · have hgt : |b| < |a| := not_le.mp hle
    rw [ite_eq_right hle, max_eq_left (sub_pos.mpr hgt).le]
    rcases le_or_gt 0 a with ha | ha
    · have ha_abs : |a| = a := abs_of_nonneg ha
      rw [ha_abs] at hgt; rw [ite_eq_left ha, abs_of_nonneg (abs_nonneg b), ha_abs]
      refine ⟨le_rfl, by linarith, ?_, Or.inl ⟨ha, by ring, abs_nonneg b⟩⟩
      rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_nonneg hb] at hgt ⊢
        rw [sub_self, abs_zero, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg hb] at hgt ⊢
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have ha_abs : |a| = -a := abs_of_neg ha
      rw [ha_abs] at hgt
      rw [ite_eq_right ha.not_ge, abs_neg, abs_of_nonneg (abs_nonneg b), ha_abs]
      refine ⟨le_rfl, by linarith, ?_, Or.inr ⟨ha, by ring, neg_nonpos.mpr (abs_nonneg b)⟩⟩
      rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_nonneg hb] at hgt ⊢
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_neg hb] at hgt ⊢
        rw [show - -b - b = 0 by ring, abs_zero, abs_of_nonpos (by linarith)]; linarith

private lemma measurable_inwardClampPos {X : Type*} {mX : MeasurableSpace X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ inwardClampPos (f x) (g x)) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf)
    (continuous_abs.measurable.comp hg)) hf
    (Measurable.ite (measurableSet_le measurable_const hf)
      (continuous_abs.measurable.comp hg) (continuous_abs.measurable.comp hg).neg)

private lemma measurable_inwardClampFuel {X : Type*} {mX : MeasurableSpace X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ inwardClampFuel (f x) (g x)) :=
  ((continuous_abs.measurable.comp hf).sub (continuous_abs.measurable.comp hg)).max
    measurable_const

private lemma evenHalfspace_inward_step_nonneg {c₀ : ℝ} {Qtilde : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ c ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, c))
    (hgrad : ∀ c ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w c) z + deriv (fun v ↦ Qtilde z v) c ≤ 1)
    {y u d : ℝ} (hu : u ∈ Set.Ico 0 c₀) (hd0 : 0 ≤ d) (hdu : d ≤ u) (hyd : d ≤ y) :
    Qtilde y u ≤ Qtilde (y - d) (u - d) + d := by
  let p : ℝ → ℝ × ℝ := fun s ↦ (y - s, u - s)
  let g : ℝ → ℝ := fun s ↦ Qtilde (y - s) (u - s) + s
  have hp_cont : Continuous p :=
    (continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id)
  have hg_cont : ContinuousOn g (Icc 0 d) :=
    (hcont.comp hp_cont.continuousOn fun s hs ↦
      ⟨trivial, by linarith [hs.2, hdu], by linarith [hs.1, hu.2]⟩).add continuousOn_id
  have hg_deriv : ∀ s ∈ Ioo 0 d,
      HasDerivAt g (-deriv (fun z ↦ Qtilde z (u - s)) (y - s) -
        deriv (fun v ↦ Qtilde (y - s) v) (u - s) + 1) s := fun s hs ↦ by
    have hf := (hfderiv (u - s) ⟨by linarith [hs.2, hdu], by linarith [hs.1, hu.2]⟩
      (y - s)).hasFDerivAt
    have hp_d : HasDerivAt p ((-1 : ℝ), (-1 : ℝ)) s :=
      ((hasDerivAt_id s).const_sub y).prodMk ((hasDerivAt_id s).const_sub u)
    have hι1 : HasDerivAt (fun z : ℝ ↦ (z, u - s)) ((1 : ℝ), (0 : ℝ)) (y - s) :=
      (hasDerivAt_id (y - s)).prodMk (hasDerivAt_const (y - s) (u - s))
    have hι2 : HasDerivAt (fun v : ℝ ↦ (y - s, v)) ((0 : ℝ), (1 : ℝ)) (u - s) :=
      (hasDerivAt_const (u - s) (y - s)).prodMk (hasDerivAt_id (u - s))
    have hval : fderiv ℝ (Function.uncurry Qtilde) (p s) ((-1 : ℝ), (-1 : ℝ)) =
        -deriv (fun z ↦ Qtilde z (u - s)) (y - s) -
          deriv (fun v ↦ Qtilde (y - s) v) (u - s) := by
      have hvec : ((-1 : ℝ), (-1 : ℝ)) =
          (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (-1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        (hf.comp_hasDerivAt (y - s) hι1).deriv.symm,
        (hf.comp_hasDerivAt (u - s) hι2).deriv.symm]
      change (-1 : ℝ) * deriv (fun z ↦ Qtilde z (u - s)) (y - s) +
        (-1 : ℝ) * deriv (fun v ↦ Qtilde (y - s) v) (u - s) = _
      ring
    exact ((hf.comp_hasDerivAt s hp_d).add (hasDerivAt_id s)).congr_deriv (by rw [hval])
  have hmono : MonotoneOn g (Icc 0 d) := monotoneOn_of_deriv_nonneg (convex_Icc 0 d) hg_cont
    (by
      rw [interior_Icc]
      exact fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]; intro s hs; rw [(hg_deriv s hs).deriv]
      linarith [hgrad (u - s) ⟨by linarith [hs.2, hdu], by linarith [hs.1, hu.2]⟩
        (y - s) (by linarith [hs.2, hyd])])
  simpa [g] using hmono (left_mem_Icc.mpr hd0) (right_mem_Icc.mpr hd0) hd0

private lemma evenHalfspace_clamp_step_le {c₀ : ℝ} {Qtilde : ℝ → ℝ → ℝ}
    (heven : ∀ c ∈ Set.Ico 0 c₀, ∀ z, Qtilde (-z) c = Qtilde z c)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ c ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, c))
    (hgrad : ∀ c ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w c) z + deriv (fun v ↦ Qtilde z v) c ≤ 1)
    {a b u : ℝ} (hu : u ∈ Set.Ico 0 c₀) (hdu : inwardClampFuel a b ≤ u) :
    Qtilde a u ≤ Qtilde (inwardClampPos a b) (u - inwardClampFuel a b) + inwardClampFuel a b := by
  obtain ⟨_, hd0, _, hcases⟩ := inwardClamp_props a b
  have hu' : u - inwardClampFuel a b ∈ Set.Ico 0 c₀ := ⟨by linarith, by linarith [hu.2]⟩
  rcases hcases with ⟨_, heq, hnn⟩ | ⟨_, heq, hnp⟩
  · rw [heq]; exact evenHalfspace_inward_step_nonneg hcont hfderiv hgrad hu hd0 hdu (by linarith)
  · have hstep := evenHalfspace_inward_step_nonneg hcont hfderiv hgrad hu hd0 hdu
      (y := -a) (by linarith)
    rw [← heven u hu a, ← heven (u - inwardClampFuel a b) hu' (inwardClampPos a b),
      show -inwardClampPos a b = -a - inwardClampFuel a b by rw [heq]; ring]
    exact hstep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {α lam delta c₀ x c : ℝ} {Qtilde : ℝ → ℝ → ℝ}
  {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}

private def clampSeq (x c : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) (T n : ℕ) : ℕ → Ω → ℝ × ℝ
  | 0, ω =>
      let Y₀ := controlledPosition x W ξPos ξNeg 0 ω
      (inwardClampPos (x + W 0 ω) Y₀, c - inwardClampFuel (x + W 0 ω) Y₀)
  | k + 1, ω =>
      let prev := clampSeq x c W ξPos ξNeg T n k ω
      let a := prev.1 + (W (dyadicGridTime T n (k + 1)) ω - W (dyadicGridTime T n k) ω)
      let b := controlledPosition x W ξPos ξNeg (dyadicGridTime T n (k + 1)) ω
      (inwardClampPos a b, prev.2 - inwardClampFuel a b)

private lemma clampSeq_adapted (hW : Adapted ℱ W)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (T n : ℕ) :
    ∀ k, Measurable[ℱ (dyadicGridTime T n k)] (clampSeq x c W ξPos ξNeg T n k)
  | 0 => by
      rw [dyadicGridTime_zero]
      have ha : Measurable[ℱ 0] (fun ω ↦ x + W 0 ω) := measurable_const.add (hW 0)
      have hb : Measurable[ℱ 0] (controlledPosition x W ξPos ξNeg 0) :=
        adapted_controlledPosition hW hξ 0
      exact (measurable_inwardClampPos ha hb).prodMk
        (measurable_const.sub (measurable_inwardClampFuel ha hb))
  | k + 1 => by
      have hle : dyadicGridTime T n k ≤ dyadicGridTime T n (k + 1) :=
        dyadicGridTime_mono T n (Nat.le_succ k)
      have hprev := (clampSeq_adapted hW hξ T n k).mono (ℱ.mono hle) le_rfl
      have hΔW : Measurable[ℱ (dyadicGridTime T n (k + 1))]
          (fun ω ↦ W (dyadicGridTime T n (k + 1)) ω - W (dyadicGridTime T n k) ω) :=
        (hW (dyadicGridTime T n (k + 1))).sub
          ((hW (dyadicGridTime T n k)).mono (ℱ.mono hle) le_rfl)
      have ha := (measurable_fst.comp hprev).add hΔW
      have hb : Measurable[ℱ (dyadicGridTime T n (k + 1))]
          (controlledPosition x W ξPos ξNeg (dyadicGridTime T n (k + 1))) :=
        adapted_controlledPosition hW hξ (dyadicGridTime T n (k + 1))
      exact (measurable_inwardClampPos ha hb).prodMk
        ((measurable_snd.comp hprev).sub (measurable_inwardClampFuel ha hb))

private lemma clampSeq_invariants (T n : ℕ) {ω : Ω}
    (hpos0 : 0 ≤ ξPos ω 0) (hneg0 : 0 ≤ ξNeg ω 0)
    (hfuel : ∀ t : ℝ≥0, ξPos ω t + ξNeg ω t ≤ c) :
    ∀ k, let p := clampSeq x c W ξPos ξNeg T n k ω
      let Yk := controlledPosition x W ξPos ξNeg (dyadicGridTime T n k) ω
      let Ck := remainingFuel c ξPos ξNeg (dyadicGridTime T n k) ω
      |p.1| ≤ |Yk| ∧ Ck ≤ p.2 ∧ p.2 ≤ c ∧ |p.1 - Yk| ≤ p.2 - Ck ∧ 0 ≤ Ck
  | 0 => by
      simp only [clampSeq, dyadicGridTime_zero]
      set Y₀ := controlledPosition x W ξPos ξNeg 0 ω
      set C₀ := remainingFuel c ξPos ξNeg 0 ω
      obtain ⟨habs, hd0, htri, _⟩ := inwardClamp_props (x + W 0 ω) Y₀
      have hdiff : |(x + W 0 ω) - Y₀| ≤ ξPos ω 0 + ξNeg ω 0 := by
        have hY : (x + W 0 ω) - Y₀ = ξNeg ω 0 - ξPos ω 0 := by
          dsimp only [Y₀]; rw [controlledPosition_def]; ring
        rw [hY]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsave : c - inwardClampFuel (x + W 0 ω) Y₀ - C₀ =
          (ξPos ω 0 + ξNeg ω 0) - inwardClampFuel (x + W 0 ω) Y₀ := by
        dsimp only [C₀]; rw [remainingFuel_def]; ring
      refine ⟨habs, by linarith [abs_nonneg (inwardClampPos (x + W 0 ω) Y₀ - Y₀)],
        by linarith, by linarith, sub_nonneg.mpr (hfuel 0)⟩
  | k + 1 => by
      obtain ⟨_, _, hp2_le, hgap, _⟩ := clampSeq_invariants T n hpos0 hneg0 hfuel k
      set prev := clampSeq x c W ξPos ξNeg T n k ω
      set t₁ := dyadicGridTime T n k; set t₂ := dyadicGridTime T n (k + 1)
      have ht : t₁ ≤ t₂ := dyadicGridTime_mono T n (Nat.le_succ k)
      set Y₁ := controlledPosition x W ξPos ξNeg t₁ ω
      set Y₂ := controlledPosition x W ξPos ξNeg t₂ ω
      set C₁ := remainingFuel c ξPos ξNeg t₁ ω
      set C₂ := remainingFuel c ξPos ξNeg t₂ ω
      set a := prev.1 + (W t₂ ω - W t₁ ω)
      obtain ⟨habs, hd0, htri, _⟩ := inwardClamp_props a Y₂
      have hdP : 0 ≤ ξPos ω t₂ - ξPos ω t₁ := sub_nonneg.mpr ((ξPos ω).mono ht)
      have hdN : 0 ≤ ξNeg ω t₂ - ξNeg ω t₁ := sub_nonneg.mpr ((ξNeg ω).mono ht)
      have hY_step : |(Y₁ + (W t₂ ω - W t₁ ω)) - Y₂| ≤
          (ξPos ω t₂ - ξPos ω t₁) + (ξNeg ω t₂ - ξNeg ω t₁) := by
        have heq : (Y₁ + (W t₂ ω - W t₁ ω)) - Y₂ =
            (ξNeg ω t₂ - ξNeg ω t₁) - (ξPos ω t₂ - ξPos ω t₁) := by
          dsimp only [Y₁, Y₂]; rw [controlledPosition_def, controlledPosition_def]; ring
        rw [heq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have ha_sub : |a - Y₂| ≤ prev.2 - C₂ := by
        have h1 := abs_sub_le a (Y₁ + (W t₂ ω - W t₁ ω)) Y₂
        have h2 : a - (Y₁ + (W t₂ ω - W t₁ ω)) = prev.1 - Y₁ := by dsimp only [a]; ring
        have h3 : C₁ - C₂ =
            (ξPos ω t₂ - ξPos ω t₁) + (ξNeg ω t₂ - ξNeg ω t₁) := by
          dsimp only [C₁, C₂]; rw [remainingFuel_def, remainingFuel_def]; ring
        rw [h2] at h1; linarith
      simp only [clampSeq]
      refine ⟨habs, by linarith [abs_nonneg (inwardClampPos a Y₂ - Y₂)],
        by linarith, by linarith, sub_nonneg.mpr (hfuel t₂)⟩

private lemma clamp_discounted_fuel_sum_le (hα : 0 ≤ α) (T n : ℕ)
    {dInit : ℝ} {dClamp dTrue S : ℕ → ℝ} (hS : ∀ k, 0 ≤ S k)
    (h0 : dInit = dTrue 0 - S 0) (hstep : ∀ k, dClamp k = dTrue (k + 1) + S k - S (k + 1)) :
    ∀ m, dInit +
        ∑ k ∈ Finset.range m, Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) * dClamp k ≤
      (dTrue 0 + ∑ k ∈ Finset.range m, Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) *
        dTrue (k + 1)) - Real.exp (-α * (dyadicGridTime T n m : ℝ)) * S m
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, dyadicGridTime_zero,
        NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, h0, le_rfl]
  | m + 1 => by
      have ih := clamp_discounted_fuel_sum_le hα T n hS h0 hstep m
      simp only [Finset.sum_range_succ, hstep m]
      have hexp_le : Real.exp (-α * (dyadicGridTime T n (m + 1) : ℝ)) ≤
          Real.exp (-α * (dyadicGridTime T n m : ℝ)) := by
        rw [Real.exp_le_exp]
        nlinarith [NNReal.coe_le_coe.mpr (dyadicGridTime_mono T n (Nat.le_succ m))]
      have hdiff_nn : 0 ≤ (Real.exp (-α * (dyadicGridTime T n m : ℝ)) -
          Real.exp (-α * (dyadicGridTime T n (m + 1) : ℝ))) * S m :=
        mul_nonneg (sub_nonneg.mpr hexp_le) (hS m)
      linarith

end InwardClamping

/-! ### Even Half-Space Dyadic Telescoping and Verification Theorems -/

section EvenHalfspace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {α lam delta c₀ x c : ℝ} {Qtilde : ℝ → ℝ → ℝ}
  {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}

private lemma clamp_oneStep_le (hW : IsFilteredPreBrownianReal ℱ W P) (hα : 0 ≤ α)
    (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (heven : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde (-z) u = Qtilde z u)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ u ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, u))
    (hslice : ∀ u ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z u))
    (hgrad : ∀ u ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w u) z + deriv (fun v ↦ Qtilde z v) u ≤ 1)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) (T n k : ℕ) :
    let Y := controlledPosition x W ξPos ξNeg
    let Yhat : ℕ → Ω → ℝ := fun j ω ↦ (clampSeq x c W ξPos ξNeg T n j ω).1
    let Chat : ℕ → Ω → ℝ := fun j ω ↦ (clampSeq x c W ξPos ξNeg T n j ω).2
    let Z : ℕ → Ω → ℝ := fun j ω ↦ Real.exp (-α * (dyadicGridTime T n j : ℝ)) *
      sliceExtendZero (Set.Ico 0 c₀) Qtilde (Yhat j ω, Chat j ω)
    let dStep : Ω → ℝ := fun ω ↦ inwardClampFuel
      (Yhat k ω + (W (dyadicGridTime T n (k + 1)) ω - W (dyadicGridTime T n k) ω))
      (Y (dyadicGridTime T n (k + 1)) ω)
    Integrable (Z k) P ∧ Integrable (Z (k + 1)) P ∧ Integrable dStep P ∧
      (∀ᵐ ω ∂P, Yhat k ω ^ 2 ≤ Y (dyadicGridTime T n k) ω ^ 2 ∧
        Chat k ω ∈ Set.Ico 0 c₀) ∧
      ∫ ω in dyadicGridAlive τ T n k, (Z k ω - Z (k + 1) ω) ∂P ≤
        (∫ ω in dyadicGridAlive τ T n k,
          Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) * dStep ω ∂P) +
        (∫ ω in dyadicGridAlive τ T n k,
          (∫ u in (dyadicGridTime T n k : ℝ)..(dyadicGridTime T n (k + 1) : ℝ),
            Real.exp (-α * u)) * lam * Y (dyadicGridTime T n k) ω ^ 2 ∂P) +
        lam * ((T : ℝ) / (2 ^ n : ℝ)) ^ 2 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Y Yhat Chat Z dStep
  have hdelta : 0 ≤ delta := (hslice c hc).delta_nonneg
  have hQ_nn : ∀ u ∈ Set.Ico 0 c₀, ∀ z, 0 ≤ Qtilde z u :=
    fun u hu ↦ (hslice u hu).nonneg
  have hQ_obs : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde z u ≤ delta * z ^ 2 :=
    fun u hu ↦ (hslice u hu).obstacle
  have hY_sq := fun t ↦ integrable_controlledPosition_sq (x := x) hW hξ t
  have hYhat_ad : ∀ j, Measurable[ℱ (dyadicGridTime T n j)] (Yhat j) :=
    fun j ↦ measurable_fst.comp (clampSeq_adapted hW.adapted hξ T n j)
  have hChat_ad : ∀ j, Measurable[ℱ (dyadicGridTime T n j)] (Chat j) :=
    fun j ↦ measurable_snd.comp (clampSeq_adapted hW.adapted hξ T n j)
  have hinv_ae : ∀ j, ∀ᵐ ω ∂P, Yhat j ω ^ 2 ≤ Y (dyadicGridTime T n j) ω ^ 2 ∧
      Chat j ω ∈ Set.Ico 0 c₀ := fun j ↦
    hξ.fuel_bound.mono fun ω hω ↦ by
      obtain ⟨habs, hC_le, hp2_le, _, hC_nn⟩ :=
        clampSeq_invariants T n (hξ.nonneg_zeroPos ω) (hξ.nonneg_zeroNeg ω) hω j
      exact ⟨by rw [← sq_abs, ← sq_abs (Y _ ω)]; exact sq_le_sq.mpr (by simpa using habs),
        hC_nn.trans hC_le, lt_of_le_of_lt hp2_le hc.2⟩
  have hYhat_sq : ∀ j, Integrable (fun ω ↦ Yhat j ω ^ 2) P := fun j ↦
    (hY_sq (dyadicGridTime T n j)).mono'
      (((hYhat_ad j).mono (ℱ.le _) le_rfl).pow_const 2).aestronglyMeasurable
      ((hinv_ae j).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω.1)
  have hZ_int : ∀ j, Integrable (Z j) P := fun j ↦
    ((hYhat_sq j).const_mul delta).mono'
      (measurable_const.mul ((measurable_sliceExtendZero measurableSet_Ico hcont).comp
        (((hYhat_ad j).mono (ℱ.le _) le_rfl).prodMk
          ((hChat_ad j).mono (ℱ.le _) le_rfl)))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        obtain ⟨h1, h2⟩ := sliceExtendZero_bounds hdelta hQ_nn hQ_obs (Yhat j ω, Chat j ω)
        have he : Real.exp (-α * (dyadicGridTime T n j : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (dyadicGridTime T n j)])
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1)]
        exact (mul_le_mul he h2 h1 zero_le_one).trans_eq (one_mul _))
  have hdStep_int : Integrable dStep P := by
    have hm : Measurable dStep := measurable_inwardClampFuel
      (((hYhat_ad k).mono (ℱ.le _) le_rfl).add
        (((hW.adapted (dyadicGridTime T n (k + 1))).mono (ℱ.le _) le_rfl).sub
          ((hW.adapted (dyadicGridTime T n k)).mono (ℱ.le _) le_rfl)))
      ((adapted_controlledPosition hW.adapted hξ (dyadicGridTime T n (k + 1))).mono
        (ℱ.le _) le_rfl)
    refine (integrable_const c).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hξ.fuel_bound] with ω hω
    have hinv_k := clampSeq_invariants (x := x) (W := W) T n
      (hξ.nonneg_zeroPos ω) (hξ.nonneg_zeroNeg ω) hω k
    have hinv_s := clampSeq_invariants (x := x) (W := W) T n
      (hξ.nonneg_zeroPos ω) (hξ.nonneg_zeroNeg ω) hω (k + 1)
    simp only [clampSeq] at hinv_s
    obtain ⟨_, hd0, _, _⟩ := inwardClamp_props
      (Yhat k ω + (W (dyadicGridTime T n (k + 1)) ω - W (dyadicGridTime T n k) ω))
      (Y (dyadicGridTime T n (k + 1)) ω)
    rw [Real.norm_eq_abs, abs_of_nonneg hd0]; linarith [hinv_k.2.2.1, hinv_s.2.1, hinv_s.2.2.2.2]
  refine ⟨hZ_int k, hZ_int (k + 1), hdStep_int, hinv_ae k, ?_⟩
  set t₁ := dyadicGridTime T n k; set t₂ := dyadicGridTime T n (k + 1)
  set A := dyadicGridAlive τ T n k
  have ht : t₁ ≤ t₂ := dyadicGridTime_mono T n (Nat.le_succ k)
  have hA : MeasurableSet[ℱ t₁] A := measurableSet_dyadicGridAlive hτ T n k
  have hAm : MeasurableSet A := ℱ.le t₁ _ hA
  have hbr := brownian_step_le_of_heat hW ht hA (hYhat_ad k) (hChat_ad k)
    measurableSet_Ico ((hinv_ae k).mono fun _ h ↦ h.2) (hYhat_sq k) hdelta hcont hQ_nn hQ_obs
    (fun u hu y ↦ (hslice u hu).heatSemigroup_bound
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)) y)
  have hZ1 : ∫ ω in A, Z k ω ∂P =
      Real.exp (-α * (t₁ : ℝ)) * ∫ ω in A, Qtilde (Yhat k ω) (Chat k ω) ∂P := by
    rw [← integral_const_mul]
    exact setIntegral_congr_ae hAm
      ((hinv_ae k).mono fun ω hω _ ↦ by simp only [Z, sliceExtendZero_of_mem hω.2]; rfl)
  have hq_int : IntegrableOn
      (fun ω ↦ Qtilde (Yhat k ω + (W t₂ ω - W t₁ ω)) (Chat k ω)) A P :=
    ((((hYhat_sq k).add (integrable_sq_of_hasLaw_gaussian (hW.hasLaw_sub_of_le ht)).1).const_mul
      (2 * delta)).mono' ((measurable_sliceExtendZero measurableSet_Ico hcont).comp <|
        (((hYhat_ad k).mono (ℱ.le t₁) le_rfl).add
          (((hW.adapted t₂).mono (ℱ.le t₂) le_rfl).sub
            ((hW.adapted t₁).mono (ℱ.le t₁) le_rfl))).prodMk
          ((hChat_ad k).mono (ℱ.le t₁) le_rfl)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
        obtain ⟨h1, h2⟩ := sliceExtendZero_bounds hdelta hQ_nn hQ_obs
          (Yhat k ω + (W t₂ ω - W t₁ ω), Chat k ω)
        rw [Real.norm_eq_abs, abs_of_nonneg h1]
        exact h2.trans (by nlinarith [sq_nonneg (Yhat k ω - (W t₂ ω - W t₁ ω))])))
      |>.integrableOn.congr_fun_ae
        (ae_restrict_of_ae ((hinv_ae k).mono fun ω hω ↦ sliceExtendZero_of_mem hω.2))
  have hd_int : IntegrableOn (fun ω ↦ Real.exp (-α * (t₂ : ℝ)) * dStep ω) A P :=
    (hdStep_int.const_mul _).integrableOn
  have hctrl : Real.exp (-α * (t₂ : ℝ)) *
        ∫ ω in A, Qtilde (Yhat k ω + (W t₂ ω - W t₁ ω)) (Chat k ω) ∂P ≤
      (∫ ω in A, Z (k + 1) ω ∂P) +
      ∫ ω in A, Real.exp (-α * (t₂ : ℝ)) * dStep ω ∂P := by
    have hpt : ∀ᵐ ω ∂P.restrict A, Real.exp (-α * (t₂ : ℝ)) *
        Qtilde (Yhat k ω + (W t₂ ω - W t₁ ω)) (Chat k ω) ≤
          Z (k + 1) ω + Real.exp (-α * (t₂ : ℝ)) * dStep ω := by
      filter_upwards [ae_restrict_of_ae hξ.fuel_bound, ae_restrict_of_ae (hinv_ae k),
        ae_restrict_of_ae (hinv_ae (k + 1))] with ω _ hinv_k hinv_s
      have hdu : dStep ω ≤ Chat k ω := by
        have : Chat (k + 1) ω = Chat k ω - dStep ω := rfl; linarith [hinv_s.2.1]
      have hcs := evenHalfspace_clamp_step_le heven hcont hfderiv hgrad hinv_k.2 hdu
      simp only [Z, sliceExtendZero_of_mem hinv_s.2]
      change Real.exp (-α * (t₂ : ℝ)) * _ ≤ Real.exp (-α * (t₂ : ℝ)) *
        Qtilde (inwardClampPos _ _) (Chat k ω - dStep ω) + _
      linarith [mul_le_mul_of_nonneg_left hcs (Real.exp_pos (-α * (t₂ : ℝ))).le]
    rw [← integral_const_mul]
    have hres := integral_mono_ae (hq_int.const_mul _)
      ((hZ_int (k + 1)).integrableOn.add hd_int) hpt
    simp only [Pi.add_apply] at hres
    rwa [integral_add (hZ_int (k + 1)).integrableOn hd_int] at hres
  have hrun_hat := dyadic_running_step_integral_le hα hlam T n k hAm (hYhat_sq k)
  let crun : ℝ := (∫ u in (t₁ : ℝ)..(t₂ : ℝ), Real.exp (-α * u)) * lam
  have hrun_mono :
      ∫ ω in A, crun * Yhat k ω ^ 2 ∂P ≤ ∫ ω in A, crun * Y t₁ ω ^ 2 ∂P := by
    have hc_nn : 0 ≤ crun :=
      mul_nonneg (intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr ht)
        fun _ _ ↦ (Real.exp_pos _).le) hlam
    refine integral_mono_ae ((hYhat_sq k).const_mul crun).integrableOn
      ((hY_sq t₁).const_mul crun).integrableOn ?_
    filter_upwards [ae_restrict_of_ae (hinv_ae k)] with ω hω
    exact mul_le_mul_of_nonneg_left hω.1 hc_nn
  rw [integral_sub (hZ_int k).integrableOn (hZ_int (k + 1)).integrableOn]; linarith

private lemma evenHalfspace_oneStep_telescoping_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (heven : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde (-z) u = Qtilde z u)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ u ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, u))
    (hslice : ∀ u ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z u))
    (hgrad : ∀ u ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w u) z + deriv (fun v ↦ Qtilde z v) u ≤ 1)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) (T n : ℕ) :
    let Y := controlledPosition x W ξPos ξNeg
    let gq : ℝ → ℝ := fun z ↦ delta * z ^ 2
    Integrable (dyadicObsGridTerm α gq Y τ T n) P ∧ Integrable (dyadicFuelSum α ξPos τ T n) P ∧
      Integrable (dyadicFuelSum α ξNeg τ T n) P ∧ Integrable (dyadicRunSum α lam Y τ T n) P ∧
    Qtilde x c ≤ (∫ ω, dyadicObsGridTerm α gq Y τ T n ω ∂P) +
      (∫ ω, dyadicFuelSum α ξPos τ T n ω ∂P) + (∫ ω, dyadicFuelSum α ξNeg τ T n ω ∂P) +
      (∫ ω, dyadicRunSum α lam Y τ T n ω ∂P) + lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure; intro Y gq
  have hdelta : 0 ≤ delta := (hslice c hc).delta_nonneg
  have hQ_nn : ∀ u ∈ Set.Ico 0 c₀, ∀ z, 0 ≤ Qtilde z u :=
    fun u hu ↦ (hslice u hu).nonneg
  have hQ_obs : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde z u ≤ delta * z ^ 2 :=
    fun u hu ↦ (hslice u hu).obstacle
  have hY_sq := fun t ↦ integrable_controlledPosition_sq (x := x) hW hξ t
  have hξP := integrable_control_coord hξ.adaptedPos hξ.nonneg_pos hξ.ae_le_fuel_pos
  have hξN := integrable_control_coord hξ.adaptedNeg hξ.nonneg_neg hξ.ae_le_fuel_neg
  let Yhat : ℕ → Ω → ℝ := fun k ω ↦ (clampSeq x c W ξPos ξNeg T n k ω).1
  let Chat : ℕ → Ω → ℝ := fun k ω ↦ (clampSeq x c W ξPos ξNeg T n k ω).2
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-α * (dyadicGridTime T n k : ℝ)) *
    sliceExtendZero (Set.Ico 0 c₀) Qtilde (Yhat k ω, Chat k ω)
  let dInit : Ω → ℝ := fun ω ↦ inwardClampFuel (x + W 0 ω) (Y 0 ω)
  let dStep : ℕ → Ω → ℝ := fun k ω ↦
    inwardClampFuel (Yhat k ω + (W (dyadicGridTime T n (k + 1)) ω - W (dyadicGridTime T n k) ω))
      (Y (dyadicGridTime T n (k + 1)) ω)
  have hcl := fun k ↦ clamp_oneStep_le (x := x) hW hα hlam hc heven hcont hfderiv hslice hgrad
    hξ hτ T n k
  have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦ (hcl k).1
  have hdStep_int : ∀ k, Integrable (dStep k) P := fun k ↦ (hcl k).2.2.1
  have hinv_ae : ∀ k, ∀ᵐ ω ∂P, Yhat k ω ^ 2 ≤ Y (dyadicGridTime T n k) ω ^ 2 ∧
      Chat k ω ∈ Set.Ico 0 c₀ := fun k ↦ (hcl k).2.2.2.1
  have hdInit_int : Integrable dInit P := by
    have hm : Measurable dInit := measurable_inwardClampFuel
      (measurable_const.add ((hW.adapted 0).mono (ℱ.le 0) le_rfl))
      ((adapted_controlledPosition hW.adapted hξ 0).mono (ℱ.le 0) le_rfl)
    refine (integrable_const c).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hξ.fuel_bound] with ω hω
    have hinv := clampSeq_invariants (x := x) (W := W) T n
      (hξ.nonneg_zeroPos ω) (hξ.nonneg_zeroNeg ω) hω 0
    simp only [clampSeq, dyadicGridTime_zero] at hinv
    obtain ⟨_, hd0, _, _⟩ := inwardClamp_props (x + W 0 ω) (Y 0 ω)
    rw [Real.norm_eq_abs, abs_of_nonneg hd0]; linarith [hinv.2.1, hinv.2.2.2.2]
  have hinit : Qtilde x c ≤ (∫ ω, Z 0 ω ∂P) + ∫ ω, dInit ω ∂P := by
    have hpt : ∀ᵐ ω ∂P, Qtilde x c ≤ Z 0 ω + dInit ω := by
      filter_upwards [hW.eval_zero_ae_eq_zero, hξ.fuel_bound, hinv_ae 0] with ω hW0 hω hinv0
      have hinv := clampSeq_invariants (x := x) (W := W) T n
        (hξ.nonneg_zeroPos ω) (hξ.nonneg_zeroNeg ω) hω 0
      simp only [clampSeq, dyadicGridTime_zero] at hinv
      have hcs := evenHalfspace_clamp_step_le heven hcont hfderiv hgrad hc
        (show dInit ω ≤ c by linarith [hinv.2.1, hinv.2.2.2.2])
      have hZ0 : Z 0 ω = Qtilde (Yhat 0 ω) (Chat 0 ω) := by
        simp only [Z, dyadicGridTime_zero, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul,
          sliceExtendZero_of_mem hinv0.2]
      rw [hZ0]; dsimp only [Yhat, Chat, clampSeq, dInit]; simpa [hW0] using hcs
    have hint := integral_mono_ae (integrable_const (Qtilde x c)) ((hZ_int 0).add hdInit_int) hpt
    simp only [Pi.add_apply] at hint
    rwa [integral_const, probReal_univ, one_smul, integral_add (hZ_int 0) hdInit_int] at hint
  have hstep_sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (2 ^ n)) ↦ (hcl k).2.2.2.2
  obtain ⟨hZd_int, hZd_eq⟩ := sum_setIntegral_dyadicGridAlive hτ T n
    (f := fun k ω ↦ Z k ω - Z (k + 1) ω) (fun k ↦ (hZ_int k).sub (hZ_int (k + 1)))
  obtain ⟨hd_int, hd_eq⟩ := sum_setIntegral_dyadicGridAlive hτ T n
    (f := fun k ω ↦ Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) * dStep k ω)
    (fun k ↦ (hdStep_int k).const_mul _)
  obtain ⟨hp_int, _⟩ := sum_setIntegral_dyadicGridAlive hτ T n
    (f := fun k ω ↦ Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) *
      (ξPos ω (dyadicGridTime T n (k + 1)) - ξPos ω (dyadicGridTime T n k)))
    (fun k ↦ ((hξP _).sub (hξP _)).const_mul _)
  obtain ⟨hn_int, _⟩ := sum_setIntegral_dyadicGridAlive hτ T n
    (f := fun k ω ↦ Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) *
      (ξNeg ω (dyadicGridTime T n (k + 1)) - ξNeg ω (dyadicGridTime T n k)))
    (fun k ↦ ((hξN _).sub (hξN _)).const_mul _)
  obtain ⟨hr_int, hr_eq⟩ := sum_setIntegral_dyadicGridAlive hτ T n
    (f := fun k ω ↦ (∫ u in (dyadicGridTime T n k : ℝ)..(dyadicGridTime T n (k + 1) : ℝ),
      Real.exp (-α * u)) * lam * Y (dyadicGridTime T n k) ω ^ 2)
    (fun k ↦ ((hY_sq (dyadicGridTime T n k)).const_mul
      ((∫ u in (dyadicGridTime T n k : ℝ)..(dyadicGridTime T n (k + 1) : ℝ),
        Real.exp (-α * u)) * lam)).congr (ae_of_all _ fun _ ↦ by ring))
  have hZ_eq_fun : (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then Z k ω - Z (k + 1) ω else 0) =
      fun ω ↦ Z 0 ω - Z (dyadicGridIdx τ T n ω) ω := by
    ext ω; rw [sum_dyadicGridAlive_eq]
    simpa using Finset.sum_range_sub' (Z · ω) (dyadicGridIdx τ T n ω)
  have hZ_tau_int : Integrable (fun ω ↦ Z (dyadicGridIdx τ T n ω) ω) P := by
    rw [hZ_eq_fun] at hZd_int
    exact ((hZ_int 0).sub hZd_int).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hterm_int : Integrable (dyadicObsGridTerm α gq Y τ T n) P :=
    integrable_dyadicObsGridTerm hW hα hdelta (continuous_const.mul (continuous_pow 2))
      (fun z ↦ mul_nonneg hdelta (sq_nonneg z)) (fun _ ↦ le_rfl) hξ hτ T n
  have hfp_int : Integrable (dyadicFuelSum α ξPos τ T n) P :=
    ((hξP 0).add hp_int).congr (ae_of_all _ fun ω ↦ (dyadicFuelSum_def α ξPos τ T n ω).symm)
  have hfn_int : Integrable (dyadicFuelSum α ξNeg τ T n) P :=
    ((hξN 0).add hn_int).congr (ae_of_all _ fun ω ↦ (dyadicFuelSum_def α ξNeg τ T n ω).symm)
  have hrun_int : Integrable (dyadicRunSum α lam Y τ T n) P :=
    hr_int.congr (ae_of_all _ fun ω ↦ (dyadicRunSum_def α lam Y τ T n ω).symm)
  refine ⟨hterm_int, hfp_int, hfn_int, hrun_int, ?_⟩
  have hZ_le_term : ∫ ω, Z (dyadicGridIdx τ T n ω) ω ∂P ≤
      ∫ ω, dyadicObsGridTerm α gq Y τ T n ω ∂P := by
    refine integral_mono_ae hZ_tau_int hterm_int ?_
    filter_upwards [ae_all_iff.mpr fun k : Fin (2 ^ n + 1) ↦ hinv_ae k] with ω hω
    let idx : Fin (2 ^ n + 1) :=
      ⟨dyadicGridIdx τ T n ω, Nat.lt_succ_of_le (dyadicGridIdx_spec τ T n ω).1⟩
    rw [dyadicObsGridTerm_def]; dsimp only [Z, gq]
    exact mul_le_mul_of_nonneg_left
      ((sliceExtendZero_bounds hdelta hQ_nn hQ_obs _).2.trans
        (mul_le_mul_of_nonneg_left (hω idx).1 hdelta)) (Real.exp_pos _).le
  have hfuel_cmp : (∫ ω, dInit ω ∂P) +
      (∫ ω, ∑ k ∈ Finset.range (2 ^ n),
        if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
          Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) * dStep k ω else 0 ∂P) ≤
      (∫ ω, dyadicFuelSum α ξPos τ T n ω ∂P) +
        ∫ ω, dyadicFuelSum α ξNeg τ T n ω ∂P := by
    rw [← integral_add hdInit_int hd_int, ← integral_add hfp_int hfn_int]
    refine integral_mono_ae (hdInit_int.add hd_int) (hfp_int.add hfn_int)
      (hξ.fuel_bound.mono fun ω hω ↦ ?_)
    change dInit ω + ∑ k ∈ Finset.range (2 ^ n),
        (if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
          Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) * dStep k ω else 0) ≤
      dyadicFuelSum α ξPos τ T n ω + dyadicFuelSum α ξNeg τ T n ω
    rw [sum_dyadicGridAlive_eq]
    let S : ℕ → ℝ :=
      fun k ↦ Chat k ω - remainingFuel c ξPos ξNeg (dyadicGridTime T n k) ω
    let dTrue : ℕ → ℝ := fun j ↦ match j with
      | 0 => ξPos ω 0 + ξNeg ω 0
      | k + 1 => (ξPos ω (dyadicGridTime T n (k + 1)) - ξPos ω (dyadicGridTime T n k)) +
          (ξNeg ω (dyadicGridTime T n (k + 1)) - ξNeg ω (dyadicGridTime T n k))
    have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ by
      have hinv := clampSeq_invariants (x := x) (W := W) T n
        (hξ.nonneg_zeroPos ω) (hξ.nonneg_zeroNeg ω) hω k
      dsimp only [S, Chat]; linarith [hinv.2.1]
    have h0_eq : dInit ω = dTrue 0 - S 0 := by
      dsimp only [dInit, dTrue, S, Chat]
      simp only [clampSeq, dyadicGridTime_zero, remainingFuel_def]; ring
    have hstep_eq : ∀ k, dStep k ω = dTrue (k + 1) + S k - S (k + 1) := fun k ↦ by
      have hc_eq : Chat (k + 1) ω = Chat k ω - dStep k ω := rfl
      dsimp only [dTrue, S]; rw [hc_eq, remainingFuel_def, remainingFuel_def]; ring
    have habel := clamp_discounted_fuel_sum_le hα T n hS_nn h0_eq hstep_eq
      (dyadicGridIdx τ T n ω)
    have htail_nn : 0 ≤ Real.exp (-α * (dyadicGridTime T n (dyadicGridIdx τ T n ω) : ℝ)) *
        S (dyadicGridIdx τ T n ω) := mul_nonneg (Real.exp_pos _).le (hS_nn _)
    have hsplit : dTrue 0 + ∑ k ∈ Finset.range (dyadicGridIdx τ T n ω),
          Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) * dTrue (k + 1) =
        dyadicFuelSum α ξPos τ T n ω + dyadicFuelSum α ξNeg τ T n ω := by
      rw [dyadicFuelSum_def, dyadicFuelSum_def, sum_dyadicGridAlive_eq, sum_dyadicGridAlive_eq]
      dsimp only [dTrue]; simp_rw [mul_add, Finset.sum_add_distrib]; ring
    linarith
  have herr_sum : ∑ _k ∈ Finset.range (2 ^ n), lam * ((T : ℝ) / (2 ^ n : ℝ)) ^ 2 =
      lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h2]
  have hr_eq' : ∫ ω, ∑ k ∈ Finset.range (2 ^ n),
        (if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
          (∫ u in (dyadicGridTime T n k : ℝ)..(dyadicGridTime T n (k + 1) : ℝ),
            Real.exp (-α * u)) * lam * Y (dyadicGridTime T n k) ω ^ 2 else 0) ∂P =
      ∫ ω, dyadicRunSum α lam Y τ T n ω ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ (dyadicRunSum_def α lam Y τ T n ω).symm)
  simp only [Finset.sum_add_distrib] at hstep_sum
  rw [hZd_eq, hZ_eq_fun, integral_sub (hZ_int 0) hZ_tau_int, hd_eq, hr_eq, hr_eq',
    herr_sum] at hstep_sum
  linarith

/-- Unconditional two-sided singular verification lower bound on `expectedFiniteFuelCostENNReal`
for an evenly symmetric candidate `Qtilde : ℝ → ℝ → ℝ` on `ℝ × [0, c₀)` whose slices satisfy
`IsZeroFuelVerificationCandidate` and whose gradient satisfies `Qtilde_x + Qtilde_c ≤ 1` on
`[0, ∞) × (0, c₀)`, without requiring `0 ≤ Qtilde_x` on `[0, ∞)`. -/
theorem evenHalfspace_verification_le_expectedFiniteFuelCostENNReal
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (heven : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde (-z) u = Qtilde z u)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ u ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, u))
    (hslice : ∀ u ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z u))
    (hgrad : ∀ u ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w u) z + deriv (fun v ↦ Qtilde z v) u ≤ 1)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) :
    ENNReal.ofReal (Qtilde x c) ≤
      expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ :=
  dyadic_finiteFuel_verification_of_telescoping hW hcontW hα hlam (hslice c hc).delta_nonneg hξ hτ
    fun T n _ ↦ evenHalfspace_oneStep_telescoping_bound (x := x) hW hα.le hlam hc heven hcont
      hfderiv hslice hgrad hξ hτ T n

/-- Even half-space verification lower bound on `finiteFuelValueENNReal` without spatial
monotonicity on `[0, ∞)`. -/
theorem evenHalfspace_verification_le_finiteFuelValueENNReal
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (heven : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde (-z) u = Qtilde z u)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ u ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, u))
    (hslice : ∀ u ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z u))
    (hgrad : ∀ u ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w u) z + deriv (fun v ↦ Qtilde z v) u ≤ 1) :
    ENNReal.ofReal (Qtilde x c) ≤ finiteFuelValueENNReal ℱ P W α lam delta x c :=
  le_finiteFuelValueENNReal fun _ _ hξ _ hτ ↦
    evenHalfspace_verification_le_expectedFiniteFuelCostENNReal hW hcontW hα hlam hc heven hcont
      hfderiv hslice hgrad hξ hτ

/-- Even half-space verification lower bound on the real-valued `finiteFuelValue` without spatial
monotonicity on `[0, ∞)`. -/
theorem evenHalfspace_verification_le_finiteFuelValue
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (heven : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde (-z) u = Qtilde z u)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ u ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, u))
    (hslice : ∀ u ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z u))
    (hgrad : ∀ u ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w u) z + deriv (fun v ↦ Qtilde z v) u ≤ 1) :
    Qtilde x c ≤ finiteFuelValue ℱ P W α lam delta x c := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [finiteFuelValue_def, ← ENNReal.toReal_ofReal ((hslice c hc).nonneg x)]
  exact ENNReal.toReal_mono
    ((finiteFuelValueENNReal_le_terminal hW.eval_zero_ae_eq_zero hc.1).trans_lt
      ENNReal.ofReal_lt_top).ne
    (evenHalfspace_verification_le_finiteFuelValueENNReal hW hcontW hα hlam hc heven hcont
      hfderiv hslice hgrad)

/-- Even half-space verification lower bound on `monotoneFiniteFuelValueENNReal` without spatial
monotonicity on `[0, ∞)`. -/
theorem evenHalfspace_verification_le_monotoneFiniteFuelValueENNReal
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (heven : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde (-z) u = Qtilde z u)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ u ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, u))
    (hslice : ∀ u ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z u))
    (hgrad : ∀ u ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w u) z + deriv (fun v ↦ Qtilde z v) u ≤ 1) :
    ENNReal.ofReal (Qtilde x c) ≤ monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c :=
  (evenHalfspace_verification_le_finiteFuelValueENNReal hW hcontW hα hlam hc heven hcont
    hfderiv hslice hgrad).trans finiteFuelValueENNReal_le_monotoneFiniteFuelValueENNReal

/-- Even half-space verification lower bound on the real-valued `monotoneFiniteFuelValue` without
spatial monotonicity on `[0, ∞)`. -/
theorem evenHalfspace_verification_le_monotoneFiniteFuelValue
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (heven : ∀ u ∈ Set.Ico 0 c₀, ∀ z, Qtilde (-z) u = Qtilde z u)
    (hcont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico 0 c₀))
    (hfderiv : ∀ u ∈ Set.Ioo 0 c₀, ∀ z,
      DifferentiableAt ℝ (Function.uncurry Qtilde) (z, u))
    (hslice : ∀ u ∈ Set.Ico 0 c₀,
      IsZeroFuelVerificationCandidate α lam delta (fun z ↦ Qtilde z u))
    (hgrad : ∀ u ∈ Set.Ioo 0 c₀, ∀ z, 0 ≤ z →
      deriv (fun w ↦ Qtilde w u) z + deriv (fun v ↦ Qtilde z v) u ≤ 1) :
    Qtilde x c ≤ monotoneFiniteFuelValue ℱ P W α lam delta x c := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (evenHalfspace_verification_le_finiteFuelValue hW hcontW hα hlam hc heven hcont hfderiv
    hslice hgrad).trans (finiteFuelValue_le_monotoneFiniteFuelValue hW.eval_zero_ae_eq_zero hc.1)

end EvenHalfspace

/-! ### Explicit Witness Demonstrating Strict Generality over Spatial Monotonicity -/

section Witnesses

private def negDerivSlice (x : ℝ) : ℝ := (1 / 16 : ℝ) * x ^ 2 / (1 + x ^ 4)

private lemma hasDerivAt_negDerivSlice (z : ℝ) :
    HasDerivAt negDerivSlice ((1 / 8 : ℝ) * (z * (1 - z ^ 4)) / (1 + z ^ 4) ^ 2) z := by
  have hden : (1 + z ^ 4 : ℝ) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ ↦ (1 / 16 : ℝ) * x ^ 2) ((1 / 8 : ℝ) * z) z := by
    refine ((hasDerivAt_pow 2 z).const_mul (1 / 16 : ℝ)).congr_deriv ?_; ring
  have hbot : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 4) (4 * z ^ 3) z := by
    simpa [mul_one] using (hasDerivAt_pow 4 z).const_add (1 : ℝ)
  refine (hnum.div hbot hden).congr_deriv ?_; field_simp [hden]; ring

private lemma hasDerivAt_deriv_negDerivSlice (z : ℝ) :
    HasDerivAt (deriv negDerivSlice)
      ((1 / 8 : ℝ) * (1 - 12 * z ^ 4 + 3 * z ^ 8) / (1 + z ^ 4) ^ 3) z := by
  rw [show deriv negDerivSlice =
      fun t : ℝ ↦ (1 / 8 : ℝ) * (t * (1 - t ^ 4)) / (1 + t ^ 4) ^ 2 by
    ext t; exact (hasDerivAt_negDerivSlice t).deriv]
  have hden : (1 + z ^ 4 : ℝ) ≠ 0 := by positivity
  have hden2 : ((1 + z ^ 4) ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hden
  have hnum : HasDerivAt (fun x : ℝ ↦ (1 / 8 : ℝ) * (x * (1 - x ^ 4)))
      ((1 / 8 : ℝ) * (1 - 5 * z ^ 4)) z := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 5) (1 - 5 * z ^ 4) z :=
      (hasDerivAt_id z).fun_sub (hasDerivAt_pow 5 z)
    have heq : (fun x : ℝ ↦ (1 / 8 : ℝ) * (x * (1 - x ^ 4))) =
        fun x ↦ (1 / 8 : ℝ) * (x - x ^ 5) := by ext x; ring
    rw [heq]; exact h1.const_mul (1 / 8 : ℝ)
  have hbot : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 4) ^ 2) (8 * z ^ 3 * (1 + z ^ 4)) z := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 4) (4 * z ^ 3) z := by
      simpa [mul_one] using (hasDerivAt_pow 4 z).const_add (1 : ℝ)
    refine (h1.pow 2).congr_deriv ?_; ring
  refine (hnum.div hbot hden2).congr_deriv ?_; field_simp [hden]; ring

/-- Explicit smooth even candidate `Qtilde x _ = (1 / 16) * x ^ 2 / (1 + x ^ 4)` satisfying all
hypotheses of `evenHalfspace_verification_le_finiteFuelValue` for `(α, lam, delta, c₀) =
(1, 1, 10, 1)` while having strictly negative spatial derivative at `(2, 1 / 2)`, demonstrating
strict generality over spatial-monotonicity hypotheses. -/
theorem exists_evenHalfspace_candidate_neg_deriv :
    ∃ Qtilde : ℝ → ℝ → ℝ,
      (∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ z, Qtilde (-z) u = Qtilde z u) ∧
      ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z,
        DifferentiableAt ℝ (Function.uncurry Qtilde) (z, u)) ∧
      (∀ u ∈ Set.Ico (0 : ℝ) 1,
        IsZeroFuelVerificationCandidate 1 1 10 (fun z ↦ Qtilde z u)) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z, 0 ≤ z →
        deriv (fun w ↦ Qtilde w u) z + deriv (fun v ↦ Qtilde z v) u ≤ 1) ∧
      deriv (fun z ↦ Qtilde z (1 / 2)) 2 < 0 := by
  have hd1 : deriv negDerivSlice =
      fun z : ℝ ↦ (1 / 8 : ℝ) * (z * (1 - z ^ 4)) / (1 + z ^ 4) ^ 2 := by
    ext z; exact (hasDerivAt_negDerivSlice z).deriv
  have hd2 : deriv (deriv negDerivSlice) =
      fun z : ℝ ↦ (1 / 8 : ℝ) * (1 - 12 * z ^ 4 + 3 * z ^ 8) / (1 + z ^ 4) ^ 3 := by
    ext z; exact (hasDerivAt_deriv_negDerivSlice z).deriv
  have hderiv_bd : ∀ z : ℝ, |deriv negDerivSlice z| ≤ 1 / 8 := fun z ↦ by
    rw [(hasDerivAt_negDerivSlice z).deriv, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
      abs_of_pos (by positivity : (0 : ℝ) < (1 + z ^ 4) ^ 2),
      div_le_iff₀ (by positivity : (0 : ℝ) < (1 + z ^ 4) ^ 2)]
    have h1 : |1 - z ^ 4| ≤ 1 + z ^ 4 := abs_le.mpr ⟨by linarith [sq_nonneg (z ^ 2)], by
      linarith [sq_nonneg (z ^ 2)]⟩
    have h2 : |z| ≤ 1 + z ^ 4 := by
      rcases le_or_gt |z| 1 with h | h
      · linarith [sq_nonneg (z ^ 2)]
      · have hsq1 : (1 : ℝ) ≤ |z| ^ 2 := by nlinarith
        have hsq : |z| ^ 2 ≤ |z| ^ 4 := by
          have : |z| ^ 4 = |z| ^ 2 * |z| ^ 2 := by ring
          nlinarith [sq_nonneg |z|]
        have hlin : |z| ≤ |z| ^ 2 := by nlinarith
        have habs4 : |z| ^ 4 = z ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
        linarith
    have hmul := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    nlinarith
  have hzero : IsZeroFuelVerificationCandidate 1 1 10 negDerivSlice := by
    refine ⟨fun z ↦ by dsimp only [negDerivSlice]; positivity,
      fun z ↦ (hasDerivAt_negDerivSlice z).differentiableAt, ?_,
      ⟨1 / 8, by norm_num, fun z ↦ by nlinarith [hderiv_bd z, abs_nonneg z]⟩, fun z ↦ ?_,
      ⟨∅, fun z _ ↦ (hasDerivAt_deriv_negDerivSlice z).differentiableAt, ?_, ?_, ?_⟩⟩
    · rw [hd1]; exact (continuous_const.mul (continuous_id.mul
        (continuous_const.sub (continuous_pow 4)))).div ((continuous_const.add
          (continuous_pow 4)).pow 2) fun z ↦ by positivity
    · dsimp only [negDerivSlice]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + z ^ 4)]
      nlinarith [sq_nonneg z, sq_nonneg (z ^ 2)]
    · rw [hd2]; exact ((continuous_const.mul ((continuous_const.sub
        (continuous_const.mul (continuous_pow 4))).add (continuous_const.mul
          (continuous_pow 8)))).div ((continuous_const.add (continuous_pow 4)).pow 3)
        fun z ↦ pow_ne_zero 3 (by positivity : (0 : ℝ) < 1 + z ^ 4).ne').continuousOn
    · refine fun _ _ ↦ ⟨3 / 2, fun z _ _ ↦ ?_⟩
      rw [(hasDerivAt_deriv_negDerivSlice z).deriv, abs_div, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
        abs_of_pos (by positivity : (0 : ℝ) < (1 + z ^ 4) ^ 3),
        div_le_iff₀ (by positivity : (0 : ℝ) < (1 + z ^ 4) ^ 3)]
      have hab : |1 - 12 * z ^ 4 + 3 * z ^ 8| ≤ 12 * (1 + z ^ 4) ^ 3 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (z ^ 2), sq_nonneg (z ^ 4), sq_nonneg (z ^ 6)],
          by nlinarith [sq_nonneg (z ^ 2), sq_nonneg (z ^ 4), sq_nonneg (z ^ 6)]⟩
      linarith
    · intro z _
      rw [(hasDerivAt_deriv_negDerivSlice z).deriv]; dsimp only [negDerivSlice]
      have hpos : (0 : ℝ) < (1 + z ^ 4) ^ 3 := by positivity
      have hmul : 16 * (1 + z ^ 4) ^ 3 * (1 * ((1 / 16 : ℝ) * z ^ 2 / (1 + z ^ 4))) ≤
          16 * (1 + z ^ 4) ^ 3 * ((1 / 2 : ℝ) * ((1 / 8 : ℝ) * (1 - 12 * z ^ 4 + 3 * z ^ 8) /
            (1 + z ^ 4) ^ 3) + 1 * z ^ 2) := by
        have h1 : 16 * (1 + z ^ 4) ^ 3 * (1 * ((1 / 16 : ℝ) * z ^ 2 / (1 + z ^ 4))) =
            z ^ 2 * (1 + z ^ 4) ^ 2 := by
          have hne : (1 + z ^ 4 : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        have h2 : 16 * (1 + z ^ 4) ^ 3 * ((1 / 2 : ℝ) * ((1 / 8 : ℝ) *
            (1 - 12 * z ^ 4 + 3 * z ^ 8) / (1 + z ^ 4) ^ 3) + 1 * z ^ 2) =
            (1 - 12 * z ^ 4 + 3 * z ^ 8) + 16 * z ^ 2 * (1 + z ^ 4) ^ 3 := by
          field_simp [hpos.ne']; ring
        rw [h1, h2]
        have hdiff : (1 - 12 * z ^ 4 + 3 * z ^ 8) + 16 * z ^ 2 * (1 + z ^ 4) ^ 3 -
            z ^ 2 * (1 + z ^ 4) ^ 2 =
            1 + 6 * z ^ 2 + (2 * z ^ 3 - 3 * z) ^ 2 + 42 * z ^ 6 + 3 * z ^ 8 +
              47 * z ^ 10 + 16 * z ^ 14 := by ring
        have hnn : 0 ≤ 1 + 6 * z ^ 2 + (2 * z ^ 3 - 3 * z) ^ 2 + 42 * z ^ 6 + 3 * z ^ 8 +
            47 * z ^ 10 + 16 * z ^ 14 := by positivity
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
  refine ⟨fun x _ ↦ negDerivSlice x, fun _ _ z ↦ by dsimp only [negDerivSlice]; ring,
    (hzero.diff.continuous.comp continuous_fst).continuousOn,
    fun u _ z ↦ show DifferentiableAt ℝ (negDerivSlice ∘ Prod.fst) (z, u) from
      (hzero.diff z).comp (z, u) differentiableAt_fst,
    fun _ _ ↦ hzero, fun u _ z _ ↦ by
      rw [deriv_const u _, add_zero]; linarith [le_abs_self (deriv negDerivSlice z), hderiv_bd z],
    ?_⟩
  rw [(hasDerivAt_negDerivSlice 2).deriv]; norm_num

end Witnesses

end ProbabilityTheory
