module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTailBound
import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic Ball-Restricted Trotter Survival Proxy

This file constructs the dyadic ball-restricted Trotter survival proxy `ballSurvLim` for a jump
Hunt heat kernel and establishes its core structural properties and lower bounds:

1. **Ball-restricted step operator (`ballStep`)**: for $h > 0$,
   $(Q_h^B f)(x) = \mathbf{1}_B(x) \int_B p(h, x, y) f(y)\,dy$, together with monotonicity,
   sub-semigroup comparison $Q_{h_1}^B Q_{h_2}^B \le Q_{h_1 + h_2}^B$, domination of the killed
   semigroup $P_{m h}^B \le (Q_h^B)^m$, and a discrete-time Lévy reflection lower bound on
   $(Q_h^B)^m \mathbf{1}_B$ from uniform exterior transition tail bounds at radius $r / 4$.
2. **Dyadic Trotter limit (`dyadBallOp`, `ballSurvLim`)**: the monotone dyadic limit
   $v_B(t, x) = \inf_{n \in \mathbb{N}} (S^B_{\lfloor 2^n t_+ \rfloor / 2^n} \mathbf{1}_B)(x)$,
   satisfying measurability, $0 \le v_B \le 1$, antitonicity in $t \ge 0$ (`ballSurvLim_props`),
   the dyadic shift inequality $v_B(t + 2^{-m}, x) \le Q_{2^{-m}}^B v_B(t)(x)$
   (`ballSurvLim_shift_le_ballStep`), and domination of the killed survival probability
   (`survivalProb_le_ballSurvLim`).
3. **Uniform proxy lower bound (`ballSurvLim_ge_of_exterior_le`)**: if the exterior transition
   probability out of radius $r / 4$ is at most $\eta$ on $(0, t]$, then
   $1 - 2\eta \le v_{B(y_0, r)}(t, z)$ for all $z \in B(y_0, r / 2)$.
-/

open MeasureTheory Filter Topology Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

section BallSurvival

lemma IsSymmetricSubMarkovDensity.integrableOn_slice {E : Type*} [MeasurableSpace E]
    {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E) :
    IntegrableOn (fun y ↦ p t x y) D μ :=
  hp.integrableOn ht x

lemma IsSymmetricSubMarkovDensity.measurable_slice {E : Type*} [MeasurableSpace E]
    {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (_ : 0 < t) (x : E) :
    Measurable (fun y ↦ p t x y) :=
  hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma IsSymmetricSubMarkovDensity.measurable_kernel {E : Type*} [MeasurableSpace E]
    {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (_ : 0 < t) :
    Measurable (fun q : E × E ↦ p t q.1 q.2) :=
  hp.measurable.comp (measurable_const.prodMk measurable_id)

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Single-step ball-restricted whole-space Markov operator: for $h > 0$,
$(Q_h^B f)(x) = \mathbf{1}_B(x) \int_B p(h, x, y) f(y)\,dy$, and for $h \le 0$, $\mathbf{1}_B f$. -/
noncomputable def ballStep (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h ≤ 0 then B.indicator f x else B.indicator (fun z ↦ ∫ y in B, p h z y * f y) x

@[simp] lemma ballStep_of_nonpos
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) {h : ℝ} (hh : h ≤ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballStep p B h f x = B.indicator f x :=
  by simp [ballStep, hh]

lemma ballStep_of_pos (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) {h : ℝ} (hh : 0 < h) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballStep p B h f x = B.indicator (fun z ↦ ∫ y in B, p h z y * f y) x :=
  by simp [ballStep, not_le.mpr hh]

private lemma ballStep_nonneg (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y ∈ B, 0 ≤ f y)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ballStep p B h f x := by
  dsimp only [ballStep]
  split_ifs with hh
  · exact Set.indicator_nonneg hf x
  · refine Set.indicator_nonneg (fun z _ ↦ ?_) x
    exact setIntegral_nonneg hB fun y hy ↦ mul_nonneg (hp.nonneg (not_le.mp hh) z y) (hf y hy)

private lemma ballStep_le_one (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) : ballStep p B h f x ≤ 1 := by
  dsimp only [ballStep]
  split_ifs with hh
  · by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; exact hf_le x
    · rw [Set.indicator_of_notMem hx]; exact zero_le_one
  · have hh' : 0 < h := not_le.mp hh
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hint_p : IntegrableOn (fun y ↦ p h x y) B volume :=
        (hp.integrableOn_slice hh' x).mono_set (subset_univ B)
      have hint_pf : IntegrableOn (fun y ↦ p h x y * f y) B volume :=
        hint_p.mono' ((hp.measurable_slice hh' x).mul hf_meas).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh' x y) (hf_nn y))]
            exact mul_le_of_le_one_right (hp.nonneg hh' x y) (hf_le y))
      calc ∫ y in B, p h x y * f y
          ≤ ∫ y in B, p h x y := setIntegral_mono_on hint_pf hint_p hB fun y _ ↦
            mul_le_of_le_one_right (hp.nonneg hh' x y) (hf_le y)
        _ ≤ ∫ y in Set.univ, p h x y :=
            setIntegral_mono_set (hp.integrableOn_slice hh' x)
              (ae_of_all _ fun y ↦ hp.nonneg hh' x y) (Eventually.of_forall (subset_univ B))
        _ ≤ 1 := by
            have h1 := hp.survivalProb_le_one hh' x
            simpa only [survivalProb_apply] using h1
    · rw [Set.indicator_of_notMem hx]; exact zero_le_one

private lemma ballStep_mono (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (h : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ y, 0 ≤ f y) (hg_le : ∀ y, g y ≤ 1) (hfg : ∀ y ∈ B, f y ≤ g y)
    (x : EuclideanSpace ℝ (Fin d)) : ballStep p B h f x ≤ ballStep p B h g x := by
  dsimp only [ballStep]
  split_ifs with hh
  · by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact hfg x hx
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  · have hh' : 0 < h := not_le.mp hh
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hint_p : IntegrableOn (fun y ↦ p h x y) B volume :=
        (hp.integrableOn_slice hh' x).mono_set (subset_univ B)
      have hint_f : IntegrableOn (fun y ↦ p h x y * f y) B volume :=
        hint_p.mono' ((hp.measurable_slice hh' x).mul hf_meas).aestronglyMeasurable
          (ae_restrict_of_forall_mem hB fun y hy ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh' x y) (hf_nn y))]
            exact mul_le_of_le_one_right (hp.nonneg hh' x y) ((hfg y hy).trans (hg_le y)))
      have hint_g : IntegrableOn (fun y ↦ p h x y * g y) B volume :=
        hint_p.mono' ((hp.measurable_slice hh' x).mul hg_meas).aestronglyMeasurable
          (ae_restrict_of_forall_mem hB fun y hy ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh' x y) ((hf_nn y).trans (hfg y hy)))]
            exact mul_le_of_le_one_right (hp.nonneg hh' x y) (hg_le y))
      exact setIntegral_mono_on hint_f hint_g hB fun y hy ↦
        mul_le_mul_of_nonneg_left (hfg y hy) (hp.nonneg hh' x y)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private lemma measurable_ballStep (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) :
    Measurable (ballStep p B h f) := by
  by_cases hh : h ≤ 0
  · have heq : ballStep p B h f = B.indicator f := funext fun x ↦ ballStep_of_nonpos p B hh f x
    rw [heq]; exact hf_meas.indicator hB
  · have hh' : 0 < h := not_le.mp hh
    have heq : ballStep p B h f = B.indicator (fun z ↦ ∫ y in B, p h z y * f y) :=
      funext fun x ↦ ballStep_of_pos p B hh' f x
    rw [heq]
    have hprod : Measurable (Function.uncurry fun z y ↦ p h z y * f y) :=
      (hp.measurable_kernel hh').mul (hf_meas.comp measurable_snd)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable.indicator hB

private lemma ballStep_iter_props (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) (m : ℕ) :
    Measurable ((ballStep p B h)^[m] f) ∧
      (∀ x, 0 ≤ (ballStep p B h)^[m] f x) ∧
      (∀ x, (ballStep p B h)^[m] f x ≤ 1) := by
  induction m with
  | zero => exact ⟨hf_meas, hf_nn, hf_le⟩
  | succ m ih =>
    obtain ⟨hm, hnn, hle⟩ := ih
    refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [Function.iterate_succ_apply']; exact measurable_ballStep hp hB h hm
    · rw [Function.iterate_succ_apply']; exact ballStep_nonneg hp hB h (fun y _ ↦ hnn y) x
    · rw [Function.iterate_succ_apply']; exact ballStep_le_one hp hB h hm hnn hle x

private lemma ballStep_iter_mono (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (h : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y) (hf_le : ∀ y, f y ≤ 1) (hg_le : ∀ y, g y ≤ 1)
    (hfg : ∀ y ∈ B, f y ≤ g y) (m : ℕ) :
    ∀ x ∈ B, (ballStep p B h)^[m] f x ≤ (ballStep p B h)^[m] g x := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
    intro x _
    obtain ⟨hfm, hfnn, _⟩ := ballStep_iter_props hp hB h hf_meas hf_nn hf_le m
    obtain ⟨hgm, _, hgle⟩ := ballStep_iter_props hp hB h hg_meas hg_nn hg_le m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ballStep_mono hp hB h hfm hgm hfnn hgle ih x

private lemma ballStep_comp_le (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballStep p B h₁ (ballStep p B h₂ f) x ≤ ballStep p B (h₁ + h₂) f x := by
  rw [ballStep_of_pos p B hh₁, ballStep_of_pos p B (add_pos hh₁ hh₂)]
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have hinner : ∫ y in B, p h₁ x y * ballStep p B h₂ f y =
        ∫ y in B, ∫ z in B, p h₁ x y * (p h₂ y z * f z) := by
      refine setIntegral_congr_fun hB fun y hy ↦ ?_
      rw [ballStep_of_pos p B hh₂, Set.indicator_of_mem hy, ← integral_const_mul]
    rw [hinner]
    have hprod_int : Integrable (Function.uncurry fun y z ↦ p h₁ x y * (p h₂ y z * f z))
        ((volume.restrict B).prod (volume.restrict B)) := by
      have hmeas : Measurable (Function.uncurry fun y z ↦ p h₁ x y * (p h₂ y z * f z)) :=
        ((hp.measurable_slice hh₁ x).comp measurable_fst).mul
          ((hp.measurable_kernel hh₂).mul (hf_meas.comp measurable_snd))
      have hdom_int : Integrable (Function.uncurry fun y z ↦ p h₁ x y * p h₂ y z)
          ((volume.restrict B).prod (volume.restrict B)) := by
        have hm_dom : Measurable (Function.uncurry fun y z ↦ p h₁ x y * p h₂ y z) :=
          ((hp.measurable_slice hh₁ x).comp measurable_fst).mul (hp.measurable_kernel hh₂)
        refine (integrable_prod_iff hm_dom.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
        · exact ((hp.integrableOn_slice hh₂ y).mono_set (subset_univ B)).const_mul (p h₁ x y)
        · have hm_norm : Measurable (fun y ↦ ∫ z in B, ‖p h₁ x y * p h₂ y z‖) :=
            (((hp.measurable_slice hh₁ x).comp measurable_fst).mul
              (hp.measurable_kernel hh₂)).norm.stronglyMeasurable.integral_prod_right'.measurable
          refine ((hp.integrableOn_slice hh₁ x).mono_set (subset_univ B)).mono'
            hm_norm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
          have hnorm_eq : ‖∫ z in B, ‖p h₁ x y * p h₂ y z‖‖ =
              p h₁ x y * ∫ z in B, p h₂ y z := by
            have h1 : (fun z ↦ ‖p h₁ x y * p h₂ y z‖) = fun z ↦ p h₁ x y * p h₂ y z :=
              funext fun z ↦
                Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh₁ x y) (hp.nonneg hh₂ y z))
            rw [h1, integral_const_mul, Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh₁ x y)
              (integral_nonneg fun z ↦ hp.nonneg hh₂ y z))]
          dsimp only [Function.uncurry]
          rw [hnorm_eq]
          have hsurv : ∫ z in B, p h₂ y z ≤ 1 := by
            calc ∫ z in B, p h₂ y z
                ≤ ∫ z in Set.univ, p h₂ y z :=
                  setIntegral_mono_set (hp.integrableOn_slice hh₂ y)
                    (ae_of_all _ fun z ↦ hp.nonneg hh₂ y z) (Eventually.of_forall (subset_univ B))
              _ ≤ 1 := by
                  have h1 := hp.survivalProb_le_one hh₂ y
                  simpa only [survivalProb_apply] using h1
          exact mul_le_of_le_one_right (hp.nonneg hh₁ x y) hsurv
      refine hdom_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ⟨y, z⟩ ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh₁ x y)
        (mul_nonneg (hp.nonneg hh₂ y z) (hf_nn z))), ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (hp.nonneg hh₁ x y) (hp.nonneg hh₂ y z)) (hf_le z)
    rw [integral_integral_swap hprod_int]
    have hfactor : ∀ z, (∫ y in B, p h₁ x y * (p h₂ y z * f z)) =
        (∫ y in B, p h₁ x y * p h₂ y z) * f z := fun z ↦ by
      have h1 : (fun y ↦ p h₁ x y * (p h₂ y z * f z)) = fun y ↦ (p h₁ x y * p h₂ y z) * f z :=
        funext fun y ↦ by ring
      rw [h1, integral_mul_const]
    simp_rw [hfactor]
    have hint_rhs : IntegrableOn (fun z ↦ p (h₁ + h₂) x z * f z) B volume :=
      ((hp.integrableOn_slice (add_pos hh₁ hh₂) x).mono_set (subset_univ B)).mono'
        ((hp.measurable_slice (add_pos hh₁ hh₂) x).mul hf_meas).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg (add_pos hh₁ hh₂) x z) (hf_nn z))]
          exact mul_le_of_le_one_right (hp.nonneg (add_pos hh₁ hh₂) x z) (hf_le z))
    have hint_lhs : IntegrableOn (fun z ↦ (∫ y in B, p h₁ x y * p h₂ y z) * f z) B volume := by
      have h1 := hprod_int.swap.integral_prod_left
      refine h1.congr (ae_of_all _ fun z ↦ ?_)
      exact hfactor z
    refine setIntegral_mono_on hint_lhs hint_rhs hB fun z _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hf_nn z)
    have hck := hp.chapmanKolmogorov hh₁ hh₂ x z
    rw [hck]
    exact setIntegral_mono_set (hp.integrableOn_mul hh₁ hh₂ x z)
      (ae_of_all _ fun y ↦ mul_nonneg (hp.nonneg hh₁ x y) (hp.nonneg hh₂ y z))
      (Eventually.of_forall (subset_univ B))
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private lemma ballStep_iter_two_mul_le (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) (m : ℕ) :
    ∀ x, (ballStep p B h)^[2 * m] f x ≤ (ballStep p B (2 * h))^[m] f x := by
  induction m with
  | zero => intro x; exact le_rfl
  | succ m ih =>
    intro x
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2m, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    obtain ⟨hm1, hnn1, hle1⟩ := ballStep_iter_props hp hB h hf_meas hf_nn hf_le (2 * m)
    obtain ⟨hm2, hnn2, hle2⟩ := ballStep_iter_props hp hB (2 * h) hf_meas hf_nn hf_le m
    calc ballStep p B h (ballStep p B h ((ballStep p B h)^[2 * m] f)) x
        ≤ ballStep p B (h + h) ((ballStep p B h)^[2 * m] f) x :=
          ballStep_comp_le hp hB hh hh hm1 hnn1 hle1 x
      _ = ballStep p B (2 * h) ((ballStep p B h)^[2 * m] f) x := by
          rw [show h + h = 2 * h by ring]
      _ ≤ ballStep p B (2 * h) ((ballStep p B (2 * h))^[m] f) x :=
          ballStep_mono hp hB (2 * h) hm1 hm2 hnn1 hle2 (fun y _ ↦ ih y) x

private lemma subMarkovOp_ball_le_ballStep_iter (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsOpen B) {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) (m : ℕ) :
    ∀ x ∈ B, subMarkovOp B (pD B) ((m : ℝ) * h) f volume x ≤ (ballStep p B h)^[m] f x := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  induction m with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, zero_mul, Function.iterate_zero_apply]
    rw [subMarkovOp_of_nonpos B (pD B) le_rfl, Set.indicator_of_mem hx]
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply', ballStep_of_pos p B hh, Set.indicator_of_mem hx]
    have hsucc_pos : 0 < ((m + 1 : ℕ) : ℝ) * h := mul_pos (by positivity) hh
    have hsplit : ((m + 1 : ℕ) : ℝ) * h = h + (m : ℝ) * h := by push_cast; ring
    rw [hsplit]
    obtain ⟨hm_it, hnn_it, hle_it⟩ :=
      ballStep_iter_props hp hB.measurableSet h hf_meas hf_nn hf_le m
    have hint_rhs : IntegrableOn (fun y ↦ p h x y * (ballStep p B h)^[m] f y) B volume :=
      ((hp.integrableOn_slice hh x).mono_set (subset_univ B)).mono'
        ((hp.measurable_slice hh x).mul hm_it).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh x y) (hnn_it y))]
          exact mul_le_of_le_one_right (hp.nonneg hh x y) (hle_it y))
    rcases m with _ | m
    · simp only [Nat.cast_zero, zero_mul, add_zero, Function.iterate_zero_apply]
      rw [subMarkovOp_of_pos B (pD B) hh]
      have hint_lhs : IntegrableOn (fun y ↦ pD B h x y * f y) B volume :=
        (hpB.integrableOn_slice hh x).mono'
          ((hpB.measurable_slice hh x).mul hf_meas).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hpB.nonneg hh x y) (hf_nn y))]
            exact mul_le_of_le_one_right (hpB.nonneg hh x y) (hf_le y))
      exact setIntegral_mono_on hint_lhs hint_rhs hB.measurableSet fun y _ ↦
        mul_le_mul_of_nonneg_right (hsys.killedFamily.le_ambient hB hh x y) (hf_nn y)
    · have hm_pos : 0 < ((m + 1 : ℕ) : ℝ) * h := mul_pos (by positivity) hh
      have hf_bdd : ∀ y ∈ B, |f y| ≤ 1 := fun y _ ↦ by
        rw [abs_of_nonneg (hf_nn y)]; exact hf_le y
      rw [subMarkovOp_add_time_of_bdd hpB hh hm_pos hf_meas hf_bdd x,
        subMarkovOp_of_pos B (pD B) hh]
      have hP_bdd : ∀ y, 0 ≤ subMarkovOp B (pD B) (((m + 1 : ℕ) : ℝ) * h) f volume y ∧
          subMarkovOp B (pD B) (((m + 1 : ℕ) : ℝ) * h) f volume y ≤ 1 := fun y ↦ by
        refine ⟨subMarkovOp_nonneg hpB _ (fun z _ ↦ hf_nn z) y, ?_⟩
        rw [subMarkovOp_of_pos B (pD B) hm_pos]
        calc ∫ z in B, pD B (((m + 1 : ℕ) : ℝ) * h) y z * f z
            ≤ ∫ z in B, pD B (((m + 1 : ℕ) : ℝ) * h) y z :=
              setIntegral_mono_on
                ((hpB.integrableOn_slice hm_pos y).mono'
                  ((hpB.measurable_slice hm_pos y).mul hf_meas).aestronglyMeasurable
                  (ae_of_all _ fun z ↦ by
                    rw [Real.norm_of_nonneg (mul_nonneg (hpB.nonneg hm_pos y z) (hf_nn z))]
                    exact mul_le_of_le_one_right (hpB.nonneg hm_pos y z) (hf_le z)))
                (hpB.integrableOn_slice hm_pos y) hB.measurableSet fun z _ ↦
                  mul_le_of_le_one_right (hpB.nonneg hm_pos y z) (hf_le z)
          _ ≤ 1 := by
              have h1 := hpB.survivalProb_le_one hm_pos y
              simpa only [survivalProb_apply] using h1
      have hP_meas : Measurable (subMarkovOp B (pD B) (((m + 1 : ℕ) : ℝ) * h) f volume) := by
        have heq : subMarkovOp B (pD B) (((m + 1 : ℕ) : ℝ) * h) f volume =
            fun y ↦ ∫ z in B, pD B (((m + 1 : ℕ) : ℝ) * h) y z * f z :=
          funext fun y ↦ subMarkovOp_of_pos B (pD B) hm_pos f volume y
        rw [heq]
        exact ((hpB.measurable_kernel hm_pos).mul
          (hf_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
      have hint_lhs : IntegrableOn
          (fun y ↦ pD B h x y * subMarkovOp B (pD B) (((m + 1 : ℕ) : ℝ) * h) f volume y)
          B volume :=
        (hpB.integrableOn_slice hh x).mono'
          ((hpB.measurable_slice hh x).mul hP_meas).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hpB.nonneg hh x y) (hP_bdd y).1)]
            exact mul_le_of_le_one_right (hpB.nonneg hh x y) (hP_bdd y).2)
      exact setIntegral_mono_on hint_lhs hint_rhs hB.measurableSet fun y hy ↦
        mul_le_mul (hsys.killedFamily.le_ambient hB hh x y) (ih y hy) (hP_bdd y).1
          (hp.nonneg hh x y)

/-- Discrete Lévy reflection inequality for the ball-restricted whole-space step operator:
if the exterior transition probability out of radius $r/4$ is at most $\eta$ at all step multiples
$k h$ ($1 \le k \le m$), then $(Q_h^B)^m \mathbf{1}_B(x) \ge 1 - 2\eta$ on $B(y_0, r/2)$. -/
private lemma ballStep_iter_ge_of_exterior_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {y₀ : EuclideanSpace ℝ (Fin d)} {r h η : ℝ} (hr : 0 < r) (hh : 0 < h) (hη : 0 ≤ η)
    {m : ℕ} (hm : 1 ≤ m)
    (htail : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ z : EuclideanSpace ℝ (Fin d),
      transitionProb p ((k : ℝ) * h) z (Metric.ball z (r / 4))ᶜ volume ≤ η) :
    ∀ x ∈ Metric.ball y₀ (r / 2),
      1 - 2 * η ≤ (ballStep p (Metric.ball y₀ r) h)^[m]
        ((Metric.ball y₀ r).indicator fun _ ↦ (1 : ℝ)) x := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ r
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ (3 * r / 4)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hAB : A ⊆ B := Metric.ball_subset_ball (by linarith)
  let indB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  let indA : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hindB_meas : Measurable indB := measurable_const.indicator hB
  have hindA_meas : Measurable indA := measurable_const.indicator hA
  have hindB_nn : ∀ y, 0 ≤ indB y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hindB_le : ∀ y, indB y ≤ 1 := fun y ↦ by
    dsimp only [indB]
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]; exact zero_le_one
  have hindA_nn : ∀ y, 0 ≤ indA y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hindA_le : ∀ y, indA y ≤ 1 := fun y ↦ by
    dsimp only [indA]
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]; exact zero_le_one
  have hindA_bdd : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), |indA y| ≤ 1 := fun y _ ↦ by
    rw [abs_of_nonneg (hindA_nn y)]; exact hindA_le y
  -- Step 1: Inductive reflection inequality for k ≤ m
  have hrefl : ∀ k : ℕ, k ≤ m → ∀ x ∈ B,
      subMarkovOp Set.univ p ((k : ℝ) * h) indA volume x ≤
        (ballStep p B h)^[k] indA x + η * (1 - (ballStep p B h)^[k] indB x) := by
    intro k hk
    induction k with
    | zero =>
      intro x hx
      simp only [Nat.cast_zero, zero_mul, Function.iterate_zero_apply]
      rw [subMarkovOp_of_nonpos Set.univ p le_rfl, Set.indicator_univ]
      dsimp only [indB]; rw [Set.indicator_of_mem hx, sub_self, mul_zero, add_zero]
    | succ k ih =>
      intro x hx
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have ih' := ih hk_le
      have hsucc : ((k + 1 : ℕ) : ℝ) * h = h + (k : ℝ) * h := by push_cast; ring
      rw [hsucc, Function.iterate_succ_apply', Function.iterate_succ_apply',
        ballStep_of_pos p B hh, ballStep_of_pos p B hh,
        Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hcons : ∫ y, p h x y = 1 := by
        have h1 := hsys.killedFamily.conservative hh x
        simpa only [survivalProb_apply, Measure.restrict_univ] using h1
      have hp_int : Integrable (fun y ↦ p h x y) volume :=
        integrableOn_univ.mp (hp.integrableOn_slice hh x)
      -- Express P_{(k+1)h} indA x = ∫ y, p h x y * P_{k h} indA y
      have hP_step : subMarkovOp Set.univ p (h + (k : ℝ) * h) indA volume x =
          ∫ y, p h x y * subMarkovOp Set.univ p ((k : ℝ) * h) indA volume y := by
        rcases k with _ | k
        · simp only [Nat.cast_zero, zero_mul, add_zero]
          rw [subMarkovOp_of_pos Set.univ p hh, Measure.restrict_univ]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [subMarkovOp_of_nonpos Set.univ p le_rfl, Set.indicator_univ]
        · have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) * h := mul_pos (by positivity) hh
          rw [subMarkovOp_add_time_of_bdd hp hh hk_pos hindA_meas
            hindA_bdd x, subMarkovOp_of_pos Set.univ p hh, Measure.restrict_univ]
      rw [hP_step]
      have hPk_props : Measurable (subMarkovOp Set.univ p ((k : ℝ) * h) indA volume) ∧
          (∀ y, 0 ≤ subMarkovOp Set.univ p ((k : ℝ) * h) indA volume y) ∧
          (∀ y, subMarkovOp Set.univ p ((k : ℝ) * h) indA volume y ≤ 1) := by
        rcases k with _ | k
        · simp only [Nat.cast_zero, zero_mul]
          have heq : subMarkovOp Set.univ p 0 indA volume = indA := funext fun y ↦ by
            rw [subMarkovOp_of_nonpos Set.univ p le_rfl, Set.indicator_univ]
          rw [heq]; exact ⟨hindA_meas, hindA_nn, hindA_le⟩
        · have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) * h := mul_pos (by positivity) hh
          have heq : subMarkovOp Set.univ p (((k + 1 : ℕ) : ℝ) * h) indA volume =
              fun y ↦ ∫ z, p (((k + 1 : ℕ) : ℝ) * h) y z * indA z := funext fun y ↦ by
            rw [subMarkovOp_of_pos Set.univ p hk_pos, Measure.restrict_univ]
          refine ⟨?_, fun y ↦ subMarkovOp_nonneg hp _ (fun z _ ↦ hindA_nn z) y, fun y ↦ ?_⟩
          · rw [heq]
            exact ((hp.measurable_kernel hk_pos).mul
              (hindA_meas.comp measurable_snd)).stronglyMeasurable
              |>.integral_prod_right'.measurable
          · rw [heq]
            have hcons_y : ∫ z, p (((k + 1 : ℕ) : ℝ) * h) y z = 1 := by
              have h1 := hsys.killedFamily.conservative hk_pos y
              simpa only [survivalProb_apply, Measure.restrict_univ] using h1
            have hp_int_y : Integrable (fun z ↦ p (((k + 1 : ℕ) : ℝ) * h) y z) volume :=
              integrableOn_univ.mp (hp.integrableOn_slice hk_pos y)
            calc ∫ z, p (((k + 1 : ℕ) : ℝ) * h) y z * indA z
                ≤ ∫ z, p (((k + 1 : ℕ) : ℝ) * h) y z := integral_mono
                  (hp_int_y.mono'
                    ((hp.measurable_slice hk_pos y).mul hindA_meas).aestronglyMeasurable
                    (ae_of_all _ fun z ↦ by
                      rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hk_pos y z) (hindA_nn z))]
                      exact mul_le_of_le_one_right (hp.nonneg hk_pos y z) (hindA_le z)))
                  hp_int_y fun z ↦ mul_le_of_le_one_right (hp.nonneg hk_pos y z) (hindA_le z)
              _ = 1 := hcons_y
      have hint_all : Integrable
          (fun y ↦ p h x y * subMarkovOp Set.univ p ((k : ℝ) * h) indA volume y) volume :=
        hp_int.mono' ((hp.measurable_slice hh x).mul hPk_props.1).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh x y) (hPk_props.2.1 y))]
            exact mul_le_of_le_one_right (hp.nonneg hh x y) (hPk_props.2.2 y))
      rw [← integral_add_compl hB hint_all]
      obtain ⟨hQmA_m, hQmA_nn, hQmA_le⟩ :=
        ballStep_iter_props hp hB h hindA_meas hindA_nn hindA_le k
      obtain ⟨hQmB_m, hQmB_nn, hQmB_le⟩ :=
        ballStep_iter_props hp hB h hindB_meas hindB_nn hindB_le k
      have hint_QA : IntegrableOn (fun y ↦ p h x y * (ballStep p B h)^[k] indA y) B volume :=
        hp_int.integrableOn.mono' ((hp.measurable_slice hh x).mul hQmA_m).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh x y) (hQmA_nn y))]
            exact mul_le_of_le_one_right (hp.nonneg hh x y) (hQmA_le y))
      have hint_QB : IntegrableOn (fun y ↦ p h x y * (ballStep p B h)^[k] indB y) B volume :=
        hp_int.integrableOn.mono' ((hp.measurable_slice hh x).mul hQmB_m).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh x y) (hQmB_nn y))]
            exact mul_le_of_le_one_right (hp.nonneg hh x y) (hQmB_le y))
      -- Inside B: use IH
      have hin_B : ∫ y in B, p h x y * subMarkovOp Set.univ p ((k : ℝ) * h) indA volume y ≤
          (∫ y in B, p h x y * (ballStep p B h)^[k] indA y) +
            η * ((∫ y in B, p h x y) - ∫ y in B, p h x y * (ballStep p B h)^[k] indB y) := by
        have hint_rhs : IntegrableOn (fun y ↦ p h x y * ((ballStep p B h)^[k] indA y +
            η * (1 - (ballStep p B h)^[k] indB y))) B volume := by
          have h1 : (fun y ↦ p h x y * ((ballStep p B h)^[k] indA y +
              η * (1 - (ballStep p B h)^[k] indB y))) =
              fun y ↦ p h x y * (ballStep p B h)^[k] indA y +
                η * (p h x y - p h x y * (ballStep p B h)^[k] indB y) := funext fun y ↦ by ring
          rw [h1]
          exact hint_QA.add ((hp_int.integrableOn.sub hint_QB).const_mul η)
        have hmono := setIntegral_mono_on hint_all.integrableOn hint_rhs hB fun y hy ↦
          mul_le_mul_of_nonneg_left (ih' y hy) (hp.nonneg hh x y)
        refine hmono.trans_eq ?_
        have h1 : (fun y ↦ p h x y * ((ballStep p B h)^[k] indA y +
            η * (1 - (ballStep p B h)^[k] indB y))) =
            fun y ↦ p h x y * (ballStep p B h)^[k] indA y +
              η * (p h x y - p h x y * (ballStep p B h)^[k] indB y) := funext fun y ↦ by ring
        have hsub_int : IntegrableOn
            (fun y ↦ η * (p h x y - p h x y * (ballStep p B h)^[k] indB y)) B volume :=
          (hp_int.integrableOn.sub hint_QB).const_mul η
        rw [h1, integral_add hint_QA hsub_int, integral_const_mul,
          integral_sub hp_int.integrableOn hint_QB]
      -- Outside B: P_{k h} indA y ≤ η
      have hout_B : ∫ y in Bᶜ, p h x y * subMarkovOp Set.univ p ((k : ℝ) * h) indA volume y ≤
          η * (1 - ∫ y in B, p h x y) := by
        have hcompl_mass : ∫ y in Bᶜ, p h x y = 1 - ∫ y in B, p h x y := by
          have h1 := integral_add_compl hB hp_int
          linarith
        rw [← hcompl_mass, ← integral_const_mul]
        refine setIntegral_mono_on hint_all.integrableOn (hp_int.integrableOn.const_mul η)
          hB.compl fun y hy ↦ ?_
        rw [mul_comm η (p h x y)]
        refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg hh x y)
        rcases k with _ | k
        · simp only [Nat.cast_zero, zero_mul]
          rw [subMarkovOp_of_nonpos Set.univ p le_rfl, Set.indicator_univ]
          dsimp only [indA]
          rw [Set.indicator_of_notMem (fun hyA ↦ hy (hAB hyA))]
          exact hη
        · have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) * h := mul_pos (by positivity) hh
          rw [subMarkovOp_of_pos Set.univ p hk_pos, Measure.restrict_univ]
          have hsub_compl : A ⊆ (Metric.ball y (r / 4))ᶜ := fun z hzA hzB ↦ by
            simp only [A, Metric.mem_ball, dist_eq_norm] at hzA
            simp only [Metric.mem_ball, dist_eq_norm] at hzB
            simp only [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
            have htri : ‖y - y₀‖ ≤ ‖y - z‖ + ‖z - y₀‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (y - z) (z - y₀)
            rw [norm_sub_rev] at hzB
            linarith
          have h1 : (fun z ↦ p (((k + 1 : ℕ) : ℝ) * h) y z * indA z) =
              A.indicator (fun z ↦ p (((k + 1 : ℕ) : ℝ) * h) y z) := by
            ext z; dsimp only [indA]
            by_cases hz : z ∈ A
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one]
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
          rw [h1, integral_indicator hA]
          calc ∫ z in A, p (((k + 1 : ℕ) : ℝ) * h) y z
              ≤ ∫ z in (Metric.ball y (r / 4))ᶜ, p (((k + 1 : ℕ) : ℝ) * h) y z :=
                setIntegral_mono_set
                  ((hp.integrableOn_slice hk_pos y).mono_set (subset_univ _))
                  (ae_of_all _ fun z ↦ hp.nonneg hk_pos y z) (Eventually.of_forall hsub_compl)
            _ = transitionProb p (((k + 1 : ℕ) : ℝ) * h) y (Metric.ball y (r / 4))ᶜ volume :=
                (transitionProb_apply _ _ _ _ _).symm
            _ ≤ η := htail (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk_le y
      linarith
  -- Step 2: Evaluate at k = m and x ∈ B(y₀, r/2)
  intro x hx
  have hxB : x ∈ B := Metric.ball_subset_ball (by linarith) hx
  have h1 := hrefl m le_rfl x hxB
  have hm_pos : 0 < (m : ℝ) * h := mul_pos (by exact_mod_cast (by omega : 0 < m)) hh
  have hball_sub : Metric.ball x (r / 4) ⊆ A := fun z hz ↦ by
    simp only [Metric.mem_ball, dist_eq_norm] at hz hx
    simp only [A, Metric.mem_ball, dist_eq_norm]
    have htri : ‖z - y₀‖ ≤ ‖z - x‖ + ‖x - y₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - x) (x - y₀)
    linarith
  have hP_ge : 1 - η ≤ subMarkovOp Set.univ p ((m : ℝ) * h) indA volume x := by
    rw [subMarkovOp_of_pos Set.univ p hm_pos, Measure.restrict_univ]
    have heq : (fun y ↦ p ((m : ℝ) * h) x y * indA y) =
        A.indicator (fun y ↦ p ((m : ℝ) * h) x y) := by
      ext y; dsimp only [indA]
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    rw [heq, integral_indicator hA]
    have hp_int : Integrable (fun y ↦ p ((m : ℝ) * h) x y) volume :=
      integrableOn_univ.mp (hp.integrableOn_slice hm_pos x)
    have hcons : ∫ y, p ((m : ℝ) * h) x y = 1 := by
      have h2 := hsys.killedFamily.conservative hm_pos x
      simpa only [survivalProb_apply, Measure.restrict_univ] using h2
    have hsplit := integral_add_compl
      (Metric.isOpen_ball (x := x) (ε := r / 4)).measurableSet hp_int
    have htail_x := htail m hm le_rfl x
    rw [transitionProb_apply] at htail_x
    have hmono : ∫ y in Metric.ball x (r / 4), p ((m : ℝ) * h) x y ≤
        ∫ y in A, p ((m : ℝ) * h) x y :=
      setIntegral_mono_set hp_int.integrableOn
        (ae_of_all _ fun y ↦ hp.nonneg hm_pos x y) (Eventually.of_forall hball_sub)
    linarith
  have hQA_le_QB : (ballStep p B h)^[m] indA x ≤ (ballStep p B h)^[m] indB x :=
    ballStep_iter_mono hp hB h hindA_meas hindB_meas hindA_nn hindB_nn hindA_le hindB_le
      (fun y hy ↦ by
        dsimp only [indB]; rw [Set.indicator_of_mem hy]; exact hindA_le y) m x hxB
  have hQB_nn : 0 ≤ (ballStep p B h)^[m] indB x :=
    (ballStep_iter_props hp hB h hindB_meas hindB_nn hindB_le m).2.1 x
  have hη_le : η * (1 - (ballStep p B h)^[m] indB x) ≤ η := by
    nlinarith
  linarith

/-! ### Dyadic Trotter Limit and Continuous-Time Ball Survival Proxy -/

/-- Dyadic monotone Trotter operator at dyadic time $k / 2^m$ on a set $B$. -/
noncomputable def dyadBallOp (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (k m : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ n : ℕ, (ballStep p B ((2 : ℝ)⁻¹ ^ (m + n)))^[k * 2 ^ n] f x

@[simp] lemma dyadBallOp_zero
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dyadBallOp p B 0 m f x = f x := by
  simp [dyadBallOp]

private lemma dyadBallOp_antitone (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (k m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    Antitone (fun n : ℕ ↦ (ballStep p B ((2 : ℝ)⁻¹ ^ (m + n)))^[k * 2 ^ n] f x) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + (n + 1)) := by positivity
  have h2step : 2 * (2 : ℝ)⁻¹ ^ (m + (n + 1)) = (2 : ℝ)⁻¹ ^ (m + n) := by
    rw [show m + (n + 1) = (m + n) + 1 by omega, pow_succ', ← mul_assoc]
    norm_num
  have hmul : k * 2 ^ (n + 1) = 2 * (k * 2 ^ n) := by rw [pow_succ]; ring
  rw [hmul, ← h2step]
  exact ballStep_iter_two_mul_le hp hB hpos hf_meas hf_nn hf_le (k * 2 ^ n) x

private lemma dyadBallOp_props (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (k m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) :
    Measurable (dyadBallOp p B k m f) ∧
      (∀ x, 0 ≤ dyadBallOp p B k m f x) ∧
      (∀ x, dyadBallOp p B k m f x ≤ 1) ∧
      (∀ x, Tendsto (fun n : ℕ ↦ (ballStep p B ((2 : ℝ)⁻¹ ^ (m + n)))^[k * 2 ^ n] f x)
        atTop (nhds (dyadBallOp p B k m f x))) := by
  have hbdd : ∀ x, BddBelow (Set.range fun n : ℕ ↦
      (ballStep p B ((2 : ℝ)⁻¹ ^ (m + n)))^[k * 2 ^ n] f x) := fun x ↦
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (ballStep_iter_props hp hB _ hf_meas hf_nn hf_le _).2.1 x⟩
  refine ⟨Measurable.iInf fun n ↦ (ballStep_iter_props hp hB _ hf_meas hf_nn hf_le _).1,
    fun x ↦ Real.iInf_nonneg fun n ↦ (ballStep_iter_props hp hB _ hf_meas hf_nn hf_le _).2.1 x,
    fun x ↦ (ciInf_le (hbdd x) 0).trans ((ballStep_iter_props hp hB _ hf_meas hf_nn hf_le _).2.2 x),
    fun x ↦ tendsto_atTop_ciInf (dyadBallOp_antitone hp hB k m hf_meas hf_nn hf_le x) (hbdd x)⟩

private lemma dyadBallOp_double (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (k m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    dyadBallOp p B (2 * k) (m + 1) f x = dyadBallOp p B k m f x := by
  have hanti := dyadBallOp_antitone hp hB k m hf_meas hf_nn hf_le x
  have hbdd : BddBelow (Set.range fun n : ℕ ↦
      (ballStep p B ((2 : ℝ)⁻¹ ^ (m + n)))^[k * 2 ^ n] f x) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (ballStep_iter_props hp hB _ hf_meas hf_nn hf_le _).2.1 x⟩
  have hshift : (fun n : ℕ ↦ (ballStep p B ((2 : ℝ)⁻¹ ^ ((m + 1) + n)))^[(2 * k) * 2 ^ n] f x) =
      fun n : ℕ ↦ (ballStep p B ((2 : ℝ)⁻¹ ^ (m + (n + 1))))^[k * 2 ^ (n + 1)] f x := by
    ext n
    rw [show (m + 1) + n = m + (n + 1) by omega, show (2 * k) * 2 ^ n = k * 2 ^ (n + 1) by
      rw [pow_succ]; ring]
  have hlim1 := (dyadBallOp_props hp hB (2 * k) (m + 1) hf_meas hf_nn hf_le).2.2.2 x
  have hlim2 := ((dyadBallOp_props hp hB k m hf_meas hf_nn hf_le).2.2.2 x).comp
    (tendsto_add_atTop_nat 1)
  rw [hshift] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

private lemma dyadBallOp_scale (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (k m j : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    dyadBallOp p B (k * 2 ^ j) (m + j) f x = dyadBallOp p B k m f x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k * 2 ^ (j + 1) = 2 * (k * 2 ^ j) by rw [pow_succ]; ring,
      show m + (j + 1) = (m + j) + 1 by omega,
      dyadBallOp_double hp hB (k * 2 ^ j) (m + j) hf_meas hf_nn hf_le x, ih]

private lemma tendsto_ballStep_iter_of_tendsto (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) {h : ℝ} (hh : 0 < h)
    {fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfn_meas : ∀ n, Measurable (fn n)) (hfn_nn : ∀ n y, 0 ≤ fn n y)
    (hfn_le : ∀ n y, fn n y ≤ 1) (hlim : ∀ y, Tendsto (fun n ↦ fn n y) atTop (nhds (f y)))
    (q : ℕ) :
    ∀ x, Tendsto (fun n ↦ (ballStep p B h)^[q] (fn n) x) atTop
      (nhds ((ballStep p B h)^[q] f x)) := by
  induction q with
  | zero => simpa only [Function.iterate_zero_apply] using hlim
  | succ q ih =>
    intro x
    simp_rw [Function.iterate_succ_apply', ballStep_of_pos p B hh]
    by_cases hx : x ∈ B
    · simp_rw [Set.indicator_of_mem hx]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ p h x y)
        (fun n ↦ ((hp.measurable_slice hh x).mul
          (ballStep_iter_props hp hB h (hfn_meas n) (hfn_nn n)
            (hfn_le n) q).1).aestronglyMeasurable)
        ((hp.integrableOn_slice hh x).mono_set (subset_univ B))
        (fun n ↦ ae_of_all _ fun y ↦ by
          have hp_it := ballStep_iter_props hp hB h (hfn_meas n) (hfn_nn n) (hfn_le n) q
          rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hh x y) (hp_it.2.1 y))]
          exact mul_le_of_le_one_right (hp.nonneg hh x y) (hp_it.2.2 y))
        (ae_of_all _ fun y ↦ (ih y).const_mul (p h x y))
    · simp_rw [Set.indicator_of_notMem hx]
      exact tendsto_const_nhds

private lemma dyadBallOp_add (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (k₁ k₂ m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    dyadBallOp p B k₁ m (dyadBallOp p B k₂ m f) x = dyadBallOp p B (k₁ + k₂) m f x := by
  obtain ⟨h2m, h2nn, h2le, h2lim⟩ := dyadBallOp_props hp hB k₂ m hf_meas hf_nn hf_le
  let a : ℕ → ℕ → ℝ := fun i j ↦
    (ballStep p B ((2 : ℝ)⁻¹ ^ (m + i)))^[k₁ * 2 ^ i]
      ((ballStep p B ((2 : ℝ)⁻¹ ^ (m + j)))^[k₂ * 2 ^ j] f) x
  have ha_nn : ∀ i j, 0 ≤ a i j := fun i j ↦ by
    obtain ⟨hmj, hnnj, hlej⟩ := ballStep_iter_props hp hB _ hf_meas hf_nn hf_le (k₂ * 2 ^ j)
    exact (ballStep_iter_props hp hB _ hmj hnnj hlej (k₁ * 2 ^ i)).2.1 x
  have ha_anti_i : ∀ j, Antitone (fun i ↦ a i j) := fun j ↦ by
    obtain ⟨hmj, hnnj, hlej⟩ := ballStep_iter_props hp hB _ hf_meas hf_nn hf_le (k₂ * 2 ^ j)
    exact dyadBallOp_antitone hp hB k₁ m hmj hnnj hlej x
  have ha_anti_j : ∀ i, Antitone (fun j ↦ a i j) := fun i ↦ by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    obtain ⟨hm1, hnn1, hle1⟩ := ballStep_iter_props hp hB _ hf_meas hf_nn hf_le (k₂ * 2 ^ (j + 1))
    obtain ⟨hm2, hnn2, hle2⟩ := ballStep_iter_props hp hB _ hf_meas hf_nn hf_le (k₂ * 2 ^ j)
    have hle_j : ∀ y, (ballStep p B ((2 : ℝ)⁻¹ ^ (m + (j + 1))))^[k₂ * 2 ^ (j + 1)] f y ≤
        (ballStep p B ((2 : ℝ)⁻¹ ^ (m + j)))^[k₂ * 2 ^ j] f y := fun y ↦
      dyadBallOp_antitone hp hB k₂ m hf_meas hf_nn hf_le y (Nat.le_succ j)
    rcases eq_or_ne (k₁ * 2 ^ i) 0 with h0 | hne
    · dsimp only [a]; rw [h0, Function.iterate_zero_apply, Function.iterate_zero_apply]
      exact hle_j x
    · have hpos : 0 < k₁ * 2 ^ i := Nat.pos_of_ne_zero hne
      by_cases hx : x ∈ B
      · exact ballStep_iter_mono hp hB _ hm1 hm2 hnn1 hnn2 hle1 hle2 (fun y _ ↦ hle_j y) _ x hx
      · have hzero : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
            (ballStep p B ((2 : ℝ)⁻¹ ^ (m + i)))^[k₁ * 2 ^ i] g x = 0 := fun {g} ↦ by
          rw [show k₁ * 2 ^ i = (k₁ * 2 ^ i - 1) + 1 by omega, Function.iterate_succ_apply',
            ballStep_of_pos p B (by positivity), Set.indicator_of_notMem hx]
        dsimp only [a]; rw [hzero, hzero]
  have ha_diag : ∀ n, a n n = (ballStep p B ((2 : ℝ)⁻¹ ^ (m + n)))^[(k₁ + k₂) * 2 ^ n] f x :=
    fun n ↦ by
      dsimp only [a]
      rw [← Function.iterate_add_apply, ← add_mul]
  have ha_lim_j : ∀ i, Tendsto (fun j ↦ a i j) atTop
      (nhds ((ballStep p B ((2 : ℝ)⁻¹ ^ (m + i)))^[k₁ * 2 ^ i] (dyadBallOp p B k₂ m f) x)) :=
    fun i ↦ tendsto_ballStep_iter_of_tendsto hp hB (by positivity)
      (fun j ↦ (ballStep_iter_props hp hB _ hf_meas hf_nn hf_le _).1)
      (fun j ↦ (ballStep_iter_props hp hB _ hf_meas hf_nn hf_le _).2.1)
      (fun j ↦ (ballStep_iter_props hp hB _ hf_meas hf_nn hf_le _).2.2)
      h2lim (k₁ * 2 ^ i) x
  have h1_bdd : BddBelow (Set.range fun i : ℕ ↦
      (ballStep p B ((2 : ℝ)⁻¹ ^ (m + i)))^[k₁ * 2 ^ i] (dyadBallOp p B k₂ m f) x) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact (ballStep_iter_props hp hB _ h2m h2nn h2le _).2.1 x⟩
  have hdiag_bdd : BddBelow (Set.range fun n : ℕ ↦ a n n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact ha_nn n n⟩
  have hdiag_eq : dyadBallOp p B (k₁ + k₂) m f x = ⨅ n : ℕ, a n n := by
    dsimp only [dyadBallOp]; simp_rw [ha_diag]
  rw [hdiag_eq]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun n ↦ ?_
    have hle_in : (ballStep p B ((2 : ℝ)⁻¹ ^ (m + n)))^[k₁ * 2 ^ n] (dyadBallOp p B k₂ m f) x ≤
        a n n := le_of_tendsto_of_tendsto (ha_lim_j n) tendsto_const_nhds
      (eventually_atTop.mpr ⟨n, fun j hj ↦ ha_anti_j n hj⟩)
    exact (ciInf_le h1_bdd n).trans hle_in
  · refine le_ciInf fun i ↦ ?_
    refine ge_of_tendsto (ha_lim_j i) (Filter.Eventually.of_forall fun j ↦ ?_)
    have hle_max : a (max i j) (max i j) ≤ a i j :=
      (ha_anti_i (max i j) (le_max_left i j)).trans (ha_anti_j i (le_max_right i j))
    exact (ciInf_le hdiag_bdd (max i j)).trans hle_max

private lemma indicator_one_props {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    let indB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
    Measurable indB ∧ (∀ y, 0 ≤ indB y) ∧ (∀ y, indB y ≤ 1) := by
  refine ⟨measurable_const.indicator hB,
    fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y, fun y ↦ ?_⟩
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]; exact zero_le_one

private lemma dyadBallOp_one_antitone (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) {k₁ k₂ m : ℕ} (hk : k₁ ≤ k₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    dyadBallOp p B k₂ m (B.indicator fun _ ↦ (1 : ℝ)) x ≤
      dyadBallOp p B k₁ m (B.indicator fun _ ↦ (1 : ℝ)) x := by
  let indB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  obtain ⟨hindB_m, hindB_nn, hindB_le⟩ := indicator_one_props hB
  rw [show k₂ = k₁ + (k₂ - k₁) by omega, ← dyadBallOp_add hp hB k₁ (k₂ - k₁) m
    hindB_m hindB_nn hindB_le x]
  obtain ⟨hdm, hdnn, hdle, _⟩ := dyadBallOp_props hp hB (k₂ - k₁) m hindB_m hindB_nn hindB_le
  refine le_ciInf fun n ↦ ?_
  refine (ciInf_le (⟨(0 : ℝ), by
    rintro _ ⟨q, rfl⟩
    exact (ballStep_iter_props hp hB _ hdm hdnn hdle _).2.1 x⟩ : BddBelow _) n).trans ?_
  by_cases hx : x ∈ B
  · exact ballStep_iter_mono hp hB _ hdm hindB_m hdnn hindB_nn hdle hindB_le
      (fun y hy ↦ by rw [Set.indicator_of_mem hy]; exact hdle y) _ x hx
  · rcases eq_or_ne (k₁ * 2 ^ n) 0 with h0 | hne
    · rw [h0, Function.iterate_zero_apply, Function.iterate_zero_apply]
      dsimp only [dyadBallOp, indB]; rw [Set.indicator_of_notMem hx]
      rcases eq_or_ne (k₂ - k₁) 0 with hd0 | hdne
      · simp [hd0, Set.indicator_of_notMem hx]
      · refine (ciInf_le (⟨(0 : ℝ), by
          rintro _ ⟨q, rfl⟩
          exact (ballStep_iter_props hp hB _ hindB_m hindB_nn hindB_le _).2.1 x⟩ :
            BddBelow _) 0).trans ?_
        have hpos : 0 < (k₂ - k₁) * 2 ^ 0 := by omega
        rw [show (k₂ - k₁) * 2 ^ 0 = ((k₂ - k₁) * 2 ^ 0 - 1) + 1 by omega,
          Function.iterate_succ_apply', ballStep_of_pos p B (by positivity),
          Set.indicator_of_notMem hx]
    · have hzero : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
          (ballStep p B ((2 : ℝ)⁻¹ ^ (m + n)))^[k₁ * 2 ^ n] g x = 0 := fun {g} ↦ by
        rw [show k₁ * 2 ^ n = (k₁ * 2 ^ n - 1) + 1 by omega, Function.iterate_succ_apply',
          ballStep_of_pos p B (by positivity), Set.indicator_of_notMem hx]
      rw [hzero, hzero]

/-- Continuous-time dyadic Trotter survival proxy on a set $B$:
$v_B(t, x) = \inf_{n \in \mathbb{N}} (S^B_{\lfloor 2^n t_+ \rfloor / 2^n} \mathbf{1}_B)(x)$. -/
noncomputable def ballSurvLim (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ n : ℕ, dyadBallOp p B (Nat.floor ((2 : ℝ) ^ n * max t 0)) n
    (B.indicator fun _ ↦ (1 : ℝ)) x

@[simp] lemma ballSurvLim_of_nonpos
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ballSurvLim p B t x = B.indicator (fun _ ↦ (1 : ℝ)) x := by
  simp [ballSurvLim, max_eq_right ht]

private lemma ballSurvLim_antitone_seq (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Antitone (fun n : ℕ ↦ dyadBallOp p B (Nat.floor ((2 : ℝ) ^ n * max t 0)) n
      (B.indicator fun _ ↦ (1 : ℝ)) x) := by
  let indB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  obtain ⟨hindB_m, hindB_nn, hindB_le⟩ := indicator_one_props hB
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [← dyadBallOp_double hp hB (Nat.floor ((2 : ℝ) ^ n * max t 0)) n hindB_m hindB_nn hindB_le x]
  refine dyadBallOp_one_antitone hp hB ?_ x
  refine Nat.le_floor ?_
  have h1 : (Nat.floor ((2 : ℝ) ^ n * max t 0) : ℝ) ≤ (2 : ℝ) ^ n * max t 0 :=
    Nat.floor_le (mul_nonneg (by positivity) (le_max_right t 0))
  push_cast
  rw [pow_succ']
  linarith

lemma ballSurvLim_props (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    Measurable (Function.uncurry (ballSurvLim p B)) ∧
      (∀ t x, 0 ≤ ballSurvLim p B t x) ∧
      (∀ t x, ballSurvLim p B t x ≤ 1) ∧
      (∀ t, ∀ x ∉ B, ballSurvLim p B t x = 0) ∧
      (∀ x, AntitoneOn (fun t ↦ ballSurvLim p B t x) (Ici 0)) ∧
      (∀ t x, Tendsto (fun n : ℕ ↦ dyadBallOp p B (Nat.floor ((2 : ℝ) ^ n * max t 0)) n
          (B.indicator fun _ ↦ (1 : ℝ)) x) atTop (nhds (ballSurvLim p B t x))) := by
  let indB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  obtain ⟨hindB_m, hindB_nn, hindB_le⟩ := indicator_one_props hB
  have hbdd : ∀ t x, BddBelow (Set.range fun n : ℕ ↦
      dyadBallOp p B (Nat.floor ((2 : ℝ) ^ n * max t 0)) n indB x) := fun t x ↦
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (dyadBallOp_props hp hB _ n hindB_m hindB_nn hindB_le).2.1 x⟩
  refine ⟨?_, fun t x ↦ Real.iInf_nonneg fun n ↦
      (dyadBallOp_props hp hB _ n hindB_m hindB_nn hindB_le).2.1 x,
    fun t x ↦ (ciInf_le (hbdd t x) 0).trans
      ((dyadBallOp_props hp hB _ 0 hindB_m hindB_nn hindB_le).2.2.1 x),
    fun t x hx ↦ le_antisymm ?_ (Real.iInf_nonneg fun n ↦
      (dyadBallOp_props hp hB _ n hindB_m hindB_nn hindB_le).2.1 x),
    fun x s hs t ht hst ↦ ?_,
    fun t x ↦ tendsto_atTop_ciInf (ballSurvLim_antitone_seq hp hB t x) (hbdd t x)⟩
  · have hfn_meas : ∀ n : ℕ, Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        dyadBallOp p B (Nat.floor ((2 : ℝ) ^ n * max z.1 0)) n indB z.2) := fun n ↦ by
      have hpair : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (Nat.floor ((2 : ℝ) ^ n * max z.1 0), z.2)) :=
        (Nat.measurable_floor.comp
          (measurable_const.mul (measurable_fst.max measurable_const))).prodMk measurable_snd
      have heval : Measurable (fun q : ℕ × EuclideanSpace ℝ (Fin d) ↦
          dyadBallOp p B q.1 n indB q.2) :=
        measurable_from_prod_countable_right fun k ↦
          (dyadBallOp_props hp hB k n hindB_m hindB_nn hindB_le).1
      exact heval.comp hpair
    exact Measurable.iInf hfn_meas
  · refine (ciInf_le (hbdd t x) 0).trans ?_
    refine (ciInf_le (⟨(0 : ℝ), by
      rintro _ ⟨q, rfl⟩
      exact (ballStep_iter_props hp hB _ hindB_m hindB_nn hindB_le _).2.1 x⟩ :
        BddBelow _) 0).trans ?_
    rcases eq_or_ne (Nat.floor ((2 : ℝ) ^ 0 * max t 0) * 2 ^ 0) 0 with hq0 | hqne
    · rw [hq0, Function.iterate_zero_apply]; dsimp only [indB]; rw [Set.indicator_of_notMem hx]
    · rw [show Nat.floor ((2 : ℝ) ^ 0 * max t 0) * 2 ^ 0 =
          (Nat.floor ((2 : ℝ) ^ 0 * max t 0) * 2 ^ 0 - 1) + 1 by omega,
        Function.iterate_succ_apply', ballStep_of_pos p B (by positivity),
        Set.indicator_of_notMem hx]
  · refine le_ciInf fun n ↦ (ciInf_le (hbdd t x) n).trans ?_
    refine dyadBallOp_one_antitone hp hB ?_ x
    rw [max_eq_left hs, max_eq_left ht]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (by positivity))

lemma ballSurvLim_shift_le_ballStep (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ballSurvLim p B (t + (2 : ℝ)⁻¹ ^ m) x ≤
      ballStep p B ((2 : ℝ)⁻¹ ^ m) (ballSurvLim p B t) x := by
  let indB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  obtain ⟨hindB_m, hindB_nn, hindB_le⟩ := indicator_one_props hB
  have hprops := ballSurvLim_props hp hB
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ballStep p B ((2 : ℝ)⁻¹ ^ m)
        (dyadBallOp p B (Nat.floor ((2 : ℝ) ^ n * max t 0)) n indB) x)
      atTop (nhds (ballStep p B ((2 : ℝ)⁻¹ ^ m) (ballSurvLim p B t) x)) := by
    have h1 := tendsto_ballStep_iter_of_tendsto hp hB (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)
      (fun n ↦ (dyadBallOp_props hp hB _ n hindB_m hindB_nn hindB_le).1)
      (fun n ↦ (dyadBallOp_props hp hB _ n hindB_m hindB_nn hindB_le).2.1)
      (fun n ↦ (dyadBallOp_props hp hB _ n hindB_m hindB_nn hindB_le).2.2.1)
      (fun y ↦ hprops.2.2.2.2.2 t y) 1 x
    simpa only [Function.iterate_one] using h1
  refine ge_of_tendsto hlim_rhs (eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
  have hbdd : BddBelow (Set.range fun j : ℕ ↦
      dyadBallOp p B (Nat.floor ((2 : ℝ) ^ j * max (t + (2 : ℝ)⁻¹ ^ m) 0)) j indB x) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (dyadBallOp_props hp hB _ j hindB_m hindB_nn hindB_le).2.1 x⟩
  have hfl : Nat.floor ((2 : ℝ) ^ n * max (t + (2 : ℝ)⁻¹ ^ m) 0) =
      2 ^ (n - m) + Nat.floor ((2 : ℝ) ^ n * max t 0) := by
    rw [max_eq_left (by positivity : 0 ≤ t + (2 : ℝ)⁻¹ ^ m), max_eq_left ht, mul_add]
    have hpow : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ m = ((2 ^ (n - m) : ℕ) : ℝ) := by
      push_cast
      rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m by
        rw [← pow_add, Nat.sub_add_cancel hn], mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero m two_ne_zero), mul_one]
    rw [hpow]
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * t)]
    · push_cast; linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)]
  have h1 : ballSurvLim p B (t + (2 : ℝ)⁻¹ ^ m) x ≤
      dyadBallOp p B (2 ^ (n - m) + Nat.floor ((2 : ℝ) ^ n * max t 0)) n indB x := by
    have hci := ciInf_le hbdd n
    rwa [hfl] at hci
  refine h1.trans ?_
  rw [← dyadBallOp_add hp hB (2 ^ (n - m)) (Nat.floor ((2 : ℝ) ^ n * max t 0)) n
    hindB_m hindB_nn hindB_le x]
  have hsc : dyadBallOp p B (2 ^ (n - m)) n
      (dyadBallOp p B (Nat.floor ((2 : ℝ) ^ n * max t 0)) n indB) x =
      dyadBallOp p B 1 m (dyadBallOp p B (Nat.floor ((2 : ℝ) ^ n * max t 0)) n indB) x := by
    obtain ⟨hdm, hdnn, hdle, _⟩ := dyadBallOp_props hp hB _ n hindB_m hindB_nn hindB_le
    have h2 := dyadBallOp_scale hp hB 1 m (n - m) hdm hdnn hdle x
    rwa [one_mul, Nat.add_sub_cancel' hn] at h2
  rw [hsc]
  obtain ⟨hdm, hdnn, hdle, _⟩ := dyadBallOp_props hp hB _ n hindB_m hindB_nn hindB_le
  refine (ciInf_le (⟨(0 : ℝ), by
    rintro _ ⟨q, rfl⟩
    exact (ballStep_iter_props hp hB _ hdm hdnn hdle _).2.1 x⟩ : BddBelow _) 0).trans_eq ?_
  simp only [add_zero, pow_zero, mul_one, Function.iterate_one]

lemma survivalProb_le_ballSurvLim (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsOpen B) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B) :
    survivalProb (pD B) B t x volume ≤ ballSurvLim p B t x := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  let indB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  have hindB_m : Measurable indB := measurable_const.indicator hB.measurableSet
  have hindB_nn : ∀ y, 0 ≤ indB y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hindB_le : ∀ y, indB y ≤ 1 := fun y ↦ by
    dsimp only [indB]
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]; exact zero_le_one
  refine le_ciInf fun n ↦ le_ciInf fun q ↦ ?_
  let k : ℕ := Nat.floor ((2 : ℝ) ^ n * max t 0)
  let hstep : ℝ := (2 : ℝ)⁻¹ ^ (n + q)
  have hh_pos : 0 < hstep := by dsimp only [hstep]; positivity
  rcases eq_or_ne k 0 with hk0 | hkne
  · have hmul0 : k * 2 ^ q = 0 := by rw [hk0, zero_mul]
    rw [hmul0, Function.iterate_zero_apply, Set.indicator_of_mem hx]
    exact hpB.survivalProb_le_one ht x
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hkne
    let s : ℝ := ((k * 2 ^ q : ℕ) : ℝ) * hstep
    have hs_pos : 0 < s := mul_pos (by exact_mod_cast Nat.mul_pos hk_pos (pow_pos (by norm_num) q))
      hh_pos
    have hs_le_t : s ≤ t := by
      dsimp only [s, hstep]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, inv_pow, inv_pow]
      have hfl : (k : ℝ) ≤ (2 : ℝ) ^ n * t := by
        dsimp only [k]
        rw [max_eq_left ht.le]
        exact Nat.floor_le (by positivity)
      have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      have h2q : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q two_ne_zero
      have heq : (k : ℝ) * (2 : ℝ) ^ q * (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ q)⁻¹) =
          (k : ℝ) / (2 : ℝ) ^ n := by field_simp [h2n, h2q]
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    have hsurv_anti : survivalProb (pD B) B t x volume ≤ survivalProb (pD B) B s x volume := by
      rcases eq_or_lt_of_le hs_le_t with hst | hst
      · rw [hst]
      · have hdiff : 0 < t - s := sub_pos.mpr hst
        have h1 : survivalProb (pD B) B t x volume =
            subMarkovOp B (pD B) (s + (t - s)) (fun _ ↦ (1 : ℝ)) volume x := by
          rw [add_sub_cancel, subMarkovOp_one ht]
        rw [h1, subMarkovOp_add_time_of_bdd hpB hs_pos hdiff
          measurable_const (fun _ _ ↦ by norm_num : ∀ y ∈ B, |(1 : ℝ)| ≤ 1) x,
          subMarkovOp_of_pos B (pD B) hs_pos, survivalProb_apply]
        have hsub_one : ∀ y, subMarkovOp B (pD B) (t - s) (fun _ ↦ (1 : ℝ)) volume y =
            survivalProb (pD B) B (t - s) y volume := fun y ↦ subMarkovOp_one hdiff volume y
        have hsub_meas : Measurable
            (fun y ↦ subMarkovOp B (pD B) (t - s) (fun _ ↦ (1 : ℝ)) volume y) := by
          have heq_f : (fun y ↦ subMarkovOp B (pD B) (t - s) (fun _ ↦ (1 : ℝ)) volume y) =
              fun y ↦ ∫ z in B, pD B (t - s) y z * (1 : ℝ) :=
            funext fun y ↦ subMarkovOp_of_pos B (pD B) hdiff (fun _ ↦ (1 : ℝ)) volume y
          rw [heq_f]
          exact ((hpB.measurable_kernel hdiff).mul
            measurable_const).stronglyMeasurable.integral_prod_right'.measurable
        have hint_lhs : IntegrableOn
            (fun y ↦ pD B s x y * subMarkovOp B (pD B) (t - s) (fun _ ↦ (1 : ℝ)) volume y)
            B volume :=
          (hpB.integrableOn_slice hs_pos x).mono'
            ((hpB.measurable_slice hs_pos x).mul hsub_meas).aestronglyMeasurable
            (ae_of_all _ fun y ↦ by
              rw [hsub_one y, Real.norm_of_nonneg (mul_nonneg (hpB.nonneg hs_pos x y)
                (hpB.survivalProb_nonneg hdiff y))]
              exact mul_le_of_le_one_right (hpB.nonneg hs_pos x y)
                (hpB.survivalProb_le_one hdiff y))
        refine setIntegral_mono_on hint_lhs (hpB.integrableOn_slice hs_pos x) hB.measurableSet
          fun y _ ↦ ?_
        rw [hsub_one y]
        exact mul_le_of_le_one_right (hpB.nonneg hs_pos x y) (hpB.survivalProb_le_one hdiff y)
    have hsurv_eq : survivalProb (pD B) B s x volume = subMarkovOp B (pD B) s indB volume x := by
      rw [survivalProb_apply, subMarkovOp_of_pos B (pD B) hs_pos]
      refine setIntegral_congr_fun hB.measurableSet fun y hy ↦ ?_
      dsimp only [indB]; rw [Set.indicator_of_mem hy, mul_one]
    exact hsurv_anti.trans (hsurv_eq.le.trans
      (subMarkovOp_ball_le_ballStep_iter hsys hB hh_pos hindB_m hindB_nn hindB_le (k * 2 ^ q) x hx))


/-- Uniform lower bound on the continuous-time dyadic survival proxy `ballSurvLim` from a
uniform small-time exterior transition tail bound at radius `r / 4`. -/
lemma ballSurvLim_ge_of_exterior_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {y₀ : EuclideanSpace ℝ (Fin d)} {r t η : ℝ} (hr : 0 < r) (ht : 0 < t) (hη : 0 ≤ η)
    (htail : ∀ s ∈ Ioc 0 t, ∀ w : EuclideanSpace ℝ (Fin d),
      transitionProb p s w (Metric.ball w (r / 4))ᶜ volume ≤ η)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball y₀ (r / 2)) :
    1 - 2 * η ≤ ballSurvLim p (Metric.ball y₀ r) t z := by
  refine le_ciInf fun n ↦ le_ciInf fun q ↦ ?_
  let k : ℕ := Nat.floor ((2 : ℝ) ^ n * max t 0)
  let hstep : ℝ := (2 : ℝ)⁻¹ ^ (n + q)
  have hh_pos : 0 < hstep := by dsimp only [hstep]; positivity
  rcases eq_or_ne k 0 with hk0 | hkne
  · have hmul0 : k * 2 ^ q = 0 := by rw [hk0, zero_mul]
    rw [hmul0, Function.iterate_zero_apply,
      Set.indicator_of_mem (Metric.ball_subset_ball (by linarith) hz)]
    linarith
  · have hm_ge1 : 1 ≤ k * 2 ^ q := Nat.mul_pos (Nat.pos_of_ne_zero hkne) (pow_pos (by norm_num) q)
    have htail_steps : ∀ j : ℕ, 1 ≤ j → j ≤ k * 2 ^ q → ∀ w : EuclideanSpace ℝ (Fin d),
        transitionProb p ((j : ℝ) * hstep) w (Metric.ball w (r / 4))ᶜ volume ≤ η :=
      fun j hj1 hjm w ↦ by
        have hj_pos : 0 < (j : ℝ) * hstep :=
          mul_pos (by exact_mod_cast (by omega : 0 < j)) hh_pos
        have hj_le : (j : ℝ) * hstep ≤ t := by
          have h1 : (j : ℝ) * hstep ≤ ((k * 2 ^ q : ℕ) : ℝ) * hstep :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) hh_pos.le
          refine h1.trans ?_
          dsimp only [hstep]
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, inv_pow, inv_pow]
          have hfl : (k : ℝ) ≤ (2 : ℝ) ^ n * t := by
            dsimp only [k]
            rw [max_eq_left ht.le]
            exact Nat.floor_le (by positivity)
          have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
          have h2q : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q two_ne_zero
          have heq : (k : ℝ) * (2 : ℝ) ^ q * (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ q)⁻¹) =
              (k : ℝ) / (2 : ℝ) ^ n := by field_simp [h2n, h2q]
          rw [heq, div_le_iff₀ (by positivity)]
          linarith
        exact htail ((j : ℝ) * hstep) ⟨hj_pos, hj_le⟩ w
    exact ballStep_iter_ge_of_exterior_le hsys hr hh_pos hη hm_ge1 htail_steps z hz

end BallSurvival

end ProbabilityTheory
