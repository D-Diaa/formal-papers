module

public import PaperLib.Probability.JumpDirichletHeatKernel.CubeKernelLower

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Step Markov Cylinders and Strict Positivity of Killed Heat Kernels

Lower-bound and positivity infrastructure for killed isotropic $\alpha$-stable and Brownian heat
kernels on open domains:

* `markov_cylinder_lintegral` and `markov_multistep_lintegral`: multi-step Markov cylinder
  lintegral recursion for `IsIsotropicStableExitProcess`.
* `cubeDirichletKernel_le_pD_of_brownian`: pointwise cube Brownian Dirichlet heat-kernel lower
  bound $K_Q(t, x, y) \le p_D(t, x, y)$ when $\alpha = 2$ and $\overline{Q} \subset D$.
* `pD_pos_of_isConnected`: strict positivity $0 < p_D(t, x, y)$ for all $0 < \alpha \le 2$,
  $t > 0$, and $x, y \in D$ on every connected open set $D \subset \mathbb{R}^d$.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory


variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

/-- Nonnegative measurable test-function form of the one-step Markov cylinder law for
`ProbabilityTheory.IsIsotropicStableExitProcess`. -/
theorem markov_cylinder_lintegral
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {m : ℕ} (r : Fin m → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ s)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, MeasurableSet (A i))
    (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ∀ i, X (r i) ω ∈ A i}, f (X (s + t) ω) ∂(prob x) =
      ∫⁻ ω in {ω | ∀ i, X (r i) ω ∈ A i},
        (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * f y) ∂(prob x) := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let E : Set Ω := {ω | ∀ i, X (r i) ω ∈ A i}
  have hXst : Measurable (X (s + t)) := hsys.measurable_X (by linarith)
  have hXs : Measurable (X s) := hsys.measurable_X hs
  have hker_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (p t z.1 z.2)) :=
    (hp_amb.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hind : ∀ (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B →
      ∫⁻ ω in E, B.indicator 1 (X (s + t) ω) ∂(prob x) =
        ∫⁻ ω in E, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * B.indicator 1 y) ∂(prob x) := by
    intro B hB
    have hlhs : ∫⁻ ω in E, B.indicator 1 (X (s + t) ω) ∂(prob x) =
        prob x {ω | (∀ i, X (r i) ω ∈ A i) ∧ X (s + t) ω ∈ B} := by
      have hfn : (fun ω ↦ B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X (s + t) ω)) =
          (X (s + t) ⁻¹' B).indicator 1 := by
        ext ω; by_cases h : X (s + t) ω ∈ B <;> simp [h]
      rw [hfn, lintegral_indicator (hXst hB)]
      simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply (hXst hB)]
      congr 1; ext ω; simp [E, and_comm]
    have hrhs_inner : ∀ ω, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * B.indicator 1 y) =
        ENNReal.ofReal (∫ y in B, p t (X s ω) y) := fun ω ↦ by
      have hfn : (fun y ↦ ENNReal.ofReal (p t (X s ω) y) * B.indicator 1 y) =
          B.indicator (fun y ↦ ENNReal.ofReal (p t (X s ω) y)) := by
        ext y; by_cases h : y ∈ B <;> simp [h]
      rw [hfn, lintegral_indicator hB,
        ← ofReal_integral_eq_lintegral_ofReal (hp_amb.integrable ht (X s ω)).integrableOn
          (ae_of_all _ fun y ↦ hp_amb.nonneg ht _ _)]
    simp_rw [hrhs_inner]
    have hinner_meas : Measurable (fun ω ↦ ∫ y in B, p t (X s ω) y) := by
      have hprod : Measurable (fun wy : Ω × EuclideanSpace ℝ (Fin d) ↦ p t (X s wy.1) wy.2) :=
        hp_amb.measurable.comp
          (measurable_const.prodMk ((hXs.comp measurable_fst).prodMk measurable_snd))
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable
    have hinner_int : IntegrableOn (fun ω ↦ ∫ y in B, p t (X s ω) y) E (prob x) := by
      refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top (prob x) E)).mono'
        hinner_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hnn : 0 ≤ ∫ y in B, p t (X s ω) y :=
        integral_nonneg fun y ↦ hp_amb.nonneg ht _ _
      rw [Real.norm_of_nonneg hnn]
      calc ∫ y in B, p t (X s ω) y
          ≤ ∫ y, p t (X s ω) y :=
            setIntegral_le_integral (hp_amb.integrable ht _)
              (ae_of_all _ fun y ↦ hp_amb.nonneg ht _ _)
        _ ≤ 1 := by simpa [survivalProb_apply] using hp_amb.survivalProb_le_one ht (X s ω)
    rw [hlhs, ← ofReal_integral_eq_lintegral_ofReal hinner_int
      (ae_of_all _ fun ω ↦ integral_nonneg fun y ↦ hp_amb.nonneg ht _ _)]
    have hcyl := hsys.markov_cylinder r hs ht hr A hA hB x
    rw [measureReal_def] at hcyl
    rw [← hcyl, ENNReal.ofReal_toReal (measure_ne_top (prob x) _)]
  have hbase : ∀ (c : ℝ≥0∞) (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B →
      ∫⁻ ω in E, B.indicator (Function.const _ c) (X (s + t) ω) ∂(prob x) =
        ∫⁻ ω in E, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * B.indicator (Function.const _ c) y)
          ∂(prob x) := by
    intro c B hB
    have h1 : ∀ z, B.indicator (Function.const _ c) z = c * B.indicator 1 z := fun z ↦ by
      by_cases hz : z ∈ B <;> simp [hz]
    simp_rw [h1]
    have hm1 : Measurable
        (fun ω ↦ B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X (s + t) ω)) :=
      (measurable_const.indicator hB).comp hXst
    rw [lintegral_const_mul c hm1, hind B hB]
    have h2 : ∀ ω, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * (c * B.indicator 1 y)) =
        c * ∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * B.indicator 1 y := fun ω ↦ by
      simp_rw [mul_left_comm (ENNReal.ofReal _)]
      exact lintegral_const_mul c
        ((hker_meas.comp (measurable_const.prodMk measurable_id)).mul
          (measurable_const.indicator hB))
    simp_rw [h2]
    rw [lintegral_const_mul c]
    exact ((hker_meas.comp ((hXs.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_const.indicator hB).comp measurable_snd)).lintegral_prod_right'
  have hsf : ∀ g : SimpleFunc (EuclideanSpace ℝ (Fin d)) ℝ≥0∞,
      ∫⁻ ω in E, g (X (s + t) ω) ∂(prob x) =
        ∫⁻ ω in E, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * g y) ∂(prob x) := by
    intro g
    refine SimpleFunc.induction (fun c B hB ↦ ?_) (fun g₁ g₂ _ ih₁ ih₂ ↦ ?_) g
    · simpa only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
        FunLike.coe_zero, Set.piecewise_eq_indicator] using hbase c B hB
    · simp only [FunLike.coe_add, Pi.add_apply, mul_add]
      have hm_g1 : Measurable (fun ω ↦ g₁ (X (s + t) ω)) := g₁.measurable.comp hXst
      rw [lintegral_add_left hm_g1, ih₁, ih₂, ← lintegral_add_left]
      · refine lintegral_congr fun ω ↦ (lintegral_add_left ?_ _).symm
        exact (hker_meas.comp (measurable_const.prodMk measurable_id)).mul g₁.measurable
      · exact ((hker_meas.comp ((hXs.comp measurable_fst).prodMk measurable_snd)).mul
          (g₁.measurable.comp measurable_snd)).lintegral_prod_right'
  have hmono := SimpleFunc.monotone_eapprox f
  have hl : (∫⁻ ω in E, f (X (s + t) ω) ∂(prob x)) =
      ⨆ n, ∫⁻ ω in E, SimpleFunc.eapprox f n (X (s + t) ω) ∂(prob x) := by
    have hml : ∀ n, Measurable (fun ω ↦ SimpleFunc.eapprox f n (X (s + t) ω)) :=
      fun n ↦ (SimpleFunc.eapprox f n).measurable.comp hXst
    rw [← lintegral_iSup hml (fun m n hmn ω ↦ hmono hmn (X (s + t) ω))]
    congr 1; ext ω; exact (SimpleFunc.iSup_eapprox_apply hf (X (s + t) ω)).symm
  have hr_eq : (∫⁻ ω in E, (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * f y) ∂(prob x)) =
      ⨆ n, ∫⁻ ω in E,
        (∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * SimpleFunc.eapprox f n y) ∂(prob x) := by
    have hmr : ∀ n, Measurable
        (fun ω ↦ ∫⁻ y, ENNReal.ofReal (p t (X s ω) y) * SimpleFunc.eapprox f n y) :=
      fun n ↦ ((hker_meas.comp ((hXs.comp measurable_fst).prodMk measurable_snd)).mul
        ((SimpleFunc.eapprox f n).measurable.comp measurable_snd)).lintegral_prod_right'
    rw [← lintegral_iSup hmr
      (fun m n hmn ω ↦ lintegral_mono fun y ↦ mul_le_mul' le_rfl (hmono hmn y))]
    refine lintegral_congr fun ω ↦ ?_
    have hmy : ∀ n, Measurable (fun y ↦ ENNReal.ofReal (p t (X s ω) y) *
        SimpleFunc.eapprox f n y) :=
      fun n ↦ (hker_meas.comp (measurable_const.prodMk measurable_id)).mul
        (SimpleFunc.eapprox f n).measurable
    rw [← lintegral_iSup hmy (fun m n hmn y ↦ mul_le_mul' le_rfl (hmono hmn y))]
    congr 1; ext y
    rw [← ENNReal.mul_iSup]
    exact congrArg (_ * ·) (SimpleFunc.iSup_eapprox_apply hf y).symm
  rw [hl, hr_eq]
  exact iSup_congr fun n ↦ hsf (SimpleFunc.eapprox f n)

/-- Recursive $k$-step chain lintegral on $Q$ with terminal test function $f$. -/
noncomputable def chainLIntegral
    (q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin d) → ℝ≥0∞) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞
  | 0, f, x => f x
  | k + 1, f, x =>
      ∫⁻ y in Q, ENNReal.ofReal (q dt x y) * chainLIntegral q Q dt k f y

private lemma chainLIntegral_mono_on
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) (dt : ℝ) (k : ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hfg : ∀ u ∈ Q, f u ≤ g u) :
    ∀ x ∈ Q, chainLIntegral q Q dt k f x ≤ chainLIntegral q Q dt k g x := by
  induction k with
  | zero => exact fun x hx ↦ hfg x hx
  | succ k ih =>
      intro x _
      exact setLIntegral_mono_ae' hQ (ae_of_all _ fun y hy ↦ mul_le_mul' le_rfl (ih y hy))

private lemma chainLIntegral_succ_inner
    (q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    chainLIntegral q Q dt k (fun u ↦ ∫⁻ y in Q, ENNReal.ofReal (q dt u y) * f y) x =
      chainLIntegral q Q dt (k + 1) f x := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih =>
      simp only [chainLIntegral]
      exact lintegral_congr fun y ↦ congrArg _ (ih y)

private lemma measurable_chainLIntegral_param
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q w.1 w.2.1 w.2.2))
    (Q : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ) (k : ℕ)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable (fun sx : ℝ × EuclideanSpace ℝ (Fin d) ↦ g sx.1 sx.2)) :
    Measurable (fun sx : ℝ × EuclideanSpace ℝ (Fin d) ↦ chainLIntegral q Q dt k (g sx.1) sx.2) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
      have hprod : Measurable (fun sxy : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (q dt sxy.1.2 sxy.2) * chainLIntegral q Q dt k (g sxy.1.1) sxy.2) :=
        ((hq.comp (measurable_const.prodMk ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd))).ennreal_ofReal).mul
          (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact hprod.lintegral_prod_right'

private lemma chainLIntegral_lintegral_comm
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q w.1 w.2.1 w.2.2))
    (Q : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (k : ℕ)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦ g sy.1 sy.2))
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ s in Ioi (0 : ℝ), w s * chainLIntegral q Q dt k (g s) z =
      chainLIntegral q Q dt k (fun u ↦ ∫⁻ s in Ioi (0 : ℝ), w s * g s u) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      simp only [chainLIntegral]
      have hcm := measurable_chainLIntegral_param hq Q dt k hg
      have h1 : ∀ s : ℝ,
          w s * (∫⁻ y in Q, ENNReal.ofReal (q dt z y) * chainLIntegral q Q dt k (g s) y) =
          ∫⁻ y in Q, ENNReal.ofReal (q dt z y) * (w s * chainLIntegral q Q dt k (g s) y) :=
        fun s ↦ by
        have hm_inner : Measurable (fun y ↦
            ENNReal.ofReal (q dt z y) * chainLIntegral q Q dt k (g s) y) :=
          ((hq.comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id))).ennreal_ofReal).mul
            (hcm.comp (measurable_const.prodMk measurable_id))
        rw [← lintegral_const_mul (w s) hm_inner]
        exact lintegral_congr fun y ↦ mul_left_comm _ _ _
      simp_rw [h1]
      have hprod_m : Measurable (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (q dt z sy.2) * (w sy.1 * chainLIntegral q Q dt k (g sy.1) sy.2)) :=
        ((hq.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_snd))).ennreal_ofReal).mul
          ((hw.comp measurable_fst).mul hcm)
      rw [lintegral_lintegral_swap hprod_m.aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      have hm_sy : Measurable (fun s ↦ w s * chainLIntegral q Q dt k (g s) y) :=
        hw.mul (hcm.comp (measurable_id.prodMk measurable_const))
      rw [lintegral_const_mul _ hm_sy, ih y]

/-- Multi-step Markov cylinder lintegral identity: for $k \ge 0$ and $\Delta t > 0$, the expectation
of $f(X_{k \Delta t})$ restricted to $\{X_{j \Delta t} \in Q \text{ for } 1 \le j \le k\}$ equals
`chainLIntegral p Q dt k f x`. -/
theorem markov_multistep_lintegral
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q)
    {dt : ℝ} (hdt : 0 < dt) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω in {ω | ∀ j : Fin k, X ((j.1 + 1 : ℕ) * dt) ω ∈ Q},
        f (X ((k : ℕ) * dt) ω) ∂(prob x) =
      chainLIntegral p Q dt k f x := by
  have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  induction k generalizing f with
  | zero =>
      have hae : (fun ω ↦ f (X ((0 : ℕ) * dt) ω)) =ᵐ[prob x] fun _ ↦ f x := by
        filter_upwards [hsys.ae_start_rightCont x] with ω ⟨hX0, _⟩
        simp [hX0]
      have huniv : ({ω | ∀ j : Fin 0, X ((j.1 + 1 : ℕ) * dt) ω ∈ Q} : Set Ω) = univ := by
        ext ω; simp
      have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
      rw [huniv, Measure.restrict_univ, lintegral_congr_ae hae, lintegral_const, measure_univ,
        mul_one]
      rfl
  | succ k ih =>
      let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun y ↦ ∫⁻ z in Q, ENNReal.ofReal (p dt y z) * f z
      have hg_meas : Measurable g := by
        have hprod : Measurable (fun yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (p dt yz.1 yz.2) * f yz.2) :=
          ((hp_amb.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
            (hf.comp measurable_snd)
        exact hprod.lintegral_prod_right'
      have hset : {ω | ∀ j : Fin (k + 1), X ((j.1 + 1 : ℕ) * dt) ω ∈ Q} =
          {ω | ∀ j : Fin k, X ((j.1 + 1 : ℕ) * dt) ω ∈ Q} ∩
            (X (((k + 1 : ℕ) : ℝ) * dt) ⁻¹' Q) := by
        ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
        constructor
        · intro h
          exact ⟨fun j ↦ h j.castSucc, h (Fin.last k)⟩
        · rintro ⟨h1, h2⟩ j
          exact Fin.lastCases h2 h1 j
      rw [hset, inter_comm, ← Measure.restrict_restrict (hsys.measurable_X (by positivity) hQ),
        ← lintegral_indicator (hsys.measurable_X (by positivity) hQ)]
      have hfn_ind : (fun ω ↦ (X (((k + 1 : ℕ) : ℝ) * dt) ⁻¹' Q).indicator
          (fun ω' ↦ f (X (((k + 1 : ℕ) : ℝ) * dt) ω')) ω) =
          fun ω ↦ (Q.indicator f) (X (((k : ℕ) : ℝ) * dt + dt) ω) := by
        ext ω
        rw [show ((k + 1 : ℕ) : ℝ) * dt = ((k : ℕ) : ℝ) * dt + dt by push_cast; ring]
        by_cases hmem : X (((k : ℕ) : ℝ) * dt + dt) ω ∈ Q <;> simp [hmem]
      rw [hfn_ind]
      have hstep := markov_cylinder_lintegral hsys
        (r := fun j : Fin k ↦ ((j.1 + 1 : ℕ) : ℝ) * dt)
        (s := ((k : ℕ) : ℝ) * dt) (t := dt) (by positivity) hdt
        (fun j ↦ ⟨by positivity, mul_le_mul_of_nonneg_right
          (by exact_mod_cast j.isLt) hdt.le⟩)
        (fun _ ↦ Q) (fun _ ↦ hQ) x (hf.indicator hQ)
      rw [hstep]
      have hinner : ∀ ω, (∫⁻ z, ENNReal.ofReal (p dt (X (((k : ℕ) : ℝ) * dt) ω) z) *
            Q.indicator f z) = g (X (((k : ℕ) : ℝ) * dt) ω) := fun ω ↦ by
        dsimp only [g]
        rw [← lintegral_indicator hQ]
        congr 1; ext z; by_cases hz : z ∈ Q <;> simp [hz]
      simp_rw [hinner]
      rw [ih hg_meas, chainLIntegral_succ_inner]

private lemma dyadic_cube_inter_subset_exitTime
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D Q B : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hQ_cl : closure Q ⊆ D)
    (hBQ : B ⊆ Q) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(prob x),
      (∀ n : ℕ, (∀ j : Fin (2 ^ n), X ((j.1 + 1 : ℕ) * (t / (2 : ℝ) ^ n)) ω ∈ Q) ∧
        X t ω ∈ B) →
      ENNReal.ofReal t < exitTime D ω ∧ X t ω ∈ B := by
  filter_upwards [hsys.ae_start_rightCont x, hsys.ae_exitTime_eq_sInf hD x] with ω ⟨_, hrc⟩ hτ hgrid
  have hXtB : X t ω ∈ B := (hgrid 0).2
  have hXtD : X t ω ∈ D := hQ_cl (subset_closure (hBQ hXtB))
  have hstay : ∀ s ∈ Icc (0 : ℝ) t, X s ω ∈ D := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hXtD
    · refine hQ_cl (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hrc s hs.1) ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt (t / min δ (t - s))
      have h2n_gt : t / min δ (t - s) < (2 : ℝ) ^ n := by
        have hlt2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        linarith
      let dt : ℝ := t / (2 : ℝ) ^ n
      have hdt_pos : 0 < dt := div_pos ht (by positivity)
      have hdt_lt : dt < min δ (t - s) := by
        dsimp only [dt]
        rw [div_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ (lt_min hδ_pos (sub_pos.mpr hlt))).mp h2n_gt]
      let k : ℕ := Nat.floor (s / dt)
      have hk_le : (k : ℝ) * dt ≤ s :=
        (le_div_iff₀ hdt_pos).mp (Nat.floor_le (div_nonneg hs.1 hdt_pos.le))
      have hs_lt : s < ((k + 1 : ℕ) : ℝ) * dt := by
        have := (div_lt_iff₀ hdt_pos).mp (Nat.lt_floor_add_one (s / dt))
        push_cast; linarith
      have hk_lt : k < 2 ^ n := by
        have h1 : (k : ℝ) * dt < ((2 ^ n : ℕ) : ℝ) * dt := by
          calc (k : ℝ) * dt ≤ s := hk_le
            _ < t := hlt
            _ = ((2 ^ n : ℕ) : ℝ) * dt := by dsimp [dt]; push_cast; field_simp
        exact_mod_cast lt_of_mul_lt_mul_right h1 hdt_pos.le
      let s' : ℝ := ((k + 1 : ℕ) : ℝ) * dt
      have hs'_dist : dist s' s < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_lt)]
        have : s' - s ≤ dt := by dsimp only [s']; push_cast; linarith
        exact this.trans_lt (hdt_lt.trans_le (min_le_left _ _))
      exact ⟨X s' ω, (hgrid n).1 ⟨k, hk_lt⟩, by rw [dist_comm]; exact hδ hs_lt.le hs'_dist⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hD (X t ω) hXtD
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hrc t ht.le) ρ hρ_pos
  have hstay_ext : ∀ s ∈ Ico (0 : ℝ) (t + δ), X s ω ∈ D := fun s hs ↦ by
    rcases le_or_gt s t with hle | hgt
    · exact hstay s ⟨hs.1, hle⟩
    · refine hρ_sub (hδ hgt.le ?_)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith [hs.2]
  refine ⟨?_, hXtB⟩
  rw [hτ]
  have hge : ENNReal.ofReal (t + δ) ≤
      sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ X s ω ∉ D} := by
    refine le_sInf ?_
    rintro r ⟨s, hs0, rfl, hnotD⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt; push Not at hlt
    exact hnotD (hstay_ext s ⟨hs0, hlt⟩)
  exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)) hge

private lemma dyadic_chain_to_pD_integral
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D Q B : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hQ : MeasurableSet Q)
    (hQ_cl : closure Q ⊆ D) (hB : MeasurableSet B) (hBQ : B ⊆ Q)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c)
    (hchain : ∀ n : ℕ, ENNReal.ofReal c ≤
      chainLIntegral p Q (t / (2 : ℝ) ^ n) (2 ^ n) (B.indicator 1) x) :
    c ≤ ∫ w in B, pD D t x w := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  let E : ℕ → Set Ω := fun n ↦
    {ω | (∀ j : Fin (2 ^ n), X ((j.1 + 1 : ℕ) * (t / (2 : ℝ) ^ n)) ω ∈ Q) ∧ X t ω ∈ B}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    have hEq : E n = (⋂ j : Fin (2 ^ n),
        X ((j.1 + 1 : ℕ) * (t / (2 : ℝ) ^ n)) ⁻¹' Q) ∩ (X t ⁻¹' B) := by
      ext ω; simp [E]
    rw [hEq]
    exact (MeasurableSet.iInter fun _ ↦ (hsys.measurable_X (by positivity)) hQ).inter
      ((hsys.measurable_X ht.le) hB)
  have hE_anti : Antitone E := by
    intro m n hmn ω hω
    refine ⟨fun j ↦ ?_, hω.2⟩
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hmn
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · simp at hq
      · exact hp
    let j' : Fin (2 ^ n) := ⟨(j.1 + 1) * q - 1, by
      have h1 : (j.1 + 1) * q ≤ 2 ^ m * q := Nat.mul_le_mul_right q j.isLt
      have h2 : 1 ≤ (j.1 + 1) * q := Nat.mul_pos (Nat.succ_pos _) hq_pos
      omega⟩
    have hj'_eq : ((j'.1 + 1 : ℕ) : ℝ) * (t / (2 : ℝ) ^ n) =
        ((j.1 + 1 : ℕ) : ℝ) * (t / (2 : ℝ) ^ m) := by
      have h1 : j'.1 + 1 = (j.1 + 1) * q := by
        dsimp [j']
        have : 1 ≤ (j.1 + 1) * q := Nat.mul_pos (Nat.succ_pos _) hq_pos
        omega
      rw [h1, Nat.cast_mul, show (2 : ℝ) ^ n = (2 : ℝ) ^ m * (q : ℝ) by exact_mod_cast hq]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      field_simp [hq0]
    simpa only [hj'_eq] using hω.1 j'
  have hEn_ge : ∀ n : ℕ, ENNReal.ofReal c ≤ prob x (E n) := fun n ↦ by
    have htime : ((2 ^ n : ℕ) : ℝ) * (t / (2 : ℝ) ^ n) = t := by push_cast; field_simp
    refine (hchain n).trans_eq ?_
    rw [← markov_multistep_lintegral hsys hQ (div_pos ht (by positivity)) (2 ^ n)
      (f := B.indicator 1) (measurable_const.indicator hB) x, htime]
    have hfn : (fun ω ↦ B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X t ω)) =
        (X t ⁻¹' B).indicator 1 := by ext ω; by_cases h : X t ω ∈ B <;> simp [h]
    rw [hfn, lintegral_indicator (hsys.measurable_X ht.le hB)]
    simp only [Pi.one_apply, setLIntegral_one,
      Measure.restrict_apply (hsys.measurable_X ht.le hB)]
    congr 1; ext ω; simp [E, and_comm]
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet)
    hE_anti ⟨0, measure_ne_top (prob x) (E 0)⟩
  have hinter_ge : ENNReal.ofReal c ≤ prob x (⋂ n, E n) := ge_of_tendsto' hlim hEn_ge
  have hinter_le : prob x (⋂ n, E n) ≤
      prob x {ω | ENNReal.ofReal t < exitTime D ω ∧ X t ω ∈ B} := by
    refine measure_mono_ae ?_
    filter_upwards [dyadic_cube_inter_subset_exitTime hsys hD hQ_cl hBQ ht x] with ω hω hmem
    exact hω fun n ↦ mem_iInter.mp hmem n
  have hlaw := hsys.killed_transition_law hD hB (hBQ.trans (subset_closure.trans hQ_cl)) ht x
  rw [measureReal_def] at hlaw
  have htoReal := ENNReal.toReal_mono (measure_ne_top (prob x) _) (hinter_ge.trans hinter_le)
  rwa [ENNReal.toReal_ofReal hc, hlaw] at htoReal

/-- Pointwise Brownian cube lower bound $p_Q^{\mathrm{BM}}(t, x, y) \le p_D(t, x, y)$ whenever
$\alpha = 2$ and $\overline{Q(x_0, a)} \subseteq D$. -/
theorem cubeDirichletKernel_le_pD_of_brownian
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hp_gauss : p = gaussianWholeSpaceKernel (d := d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {a : ℝ} (ha : 0 < a)
    (hQ_cl : closure (openCube x₀ a) ⊆ D)
    {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openCube x₀ a) (hy : y ∈ openCube x₀ a) :
    cubeDirichletKernel x₀ a t x y ≤ pD D t x y := by
  let Q := openCube x₀ a
  have hQ_open : IsOpen Q := isOpen_openCube x₀ a
  have hQ_meas : MeasurableSet Q := hQ_open.measurableSet
  have hchain_le : ∀ (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B → B ⊆ Q →
      ∀ (k : ℕ) (dt : ℝ), 1 ≤ k → 0 < dt → ∀ z ∈ Q,
      ENNReal.ofReal (∫ w in B, cubeDirichletKernel x₀ a ((k : ℝ) * dt) z w) ≤
        chainLIntegral p Q dt k (B.indicator 1) z := by
    intro B hB hBQ k dt hk hdt
    revert hk
    induction k with
    | zero => intro hk; omega
    | succ m ih =>
        intro _ z hz
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [zero_add, Nat.cast_one, one_mul, chainLIntegral]
          rw [ofReal_integral_eq_lintegral_ofReal
            (cubeDirichletKernel_integrableOn hsys.one_le_dim x₀ ha hdt hB hBQ hz)
            (ae_restrict_of_forall_mem hB fun w hw ↦
              cubeDirichletKernel_nonneg x₀ ha hdt hz (hBQ hw))]
          rw [← lintegral_indicator hB, ← lintegral_indicator hQ_meas]
          refine lintegral_mono fun w ↦ ?_
          by_cases hw : w ∈ B
          · simp only [indicator_of_mem hw, indicator_of_mem (hBQ hw), Pi.one_apply,
              mul_one, hp_gauss]
            exact ENNReal.ofReal_le_ofReal (cubeDirichletKernel_le_gaussian x₀ ha hdt hz (hBQ hw))
          · simp [hw]
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hm_pos : 0 < (m : ℝ) * dt := mul_pos (by exact_mod_cast hm1) hdt
          rw [show ((m + 1 : ℕ) : ℝ) * dt = dt + (m : ℝ) * dt by push_cast; ring,
            cubeDirichletKernel_chapman_setIntegral x₀ ha hdt hm_pos hB hBQ hz]
          have hint_outer : IntegrableOn (fun u ↦ cubeDirichletKernel x₀ a dt z u *
              (∫ w in B, cubeDirichletKernel x₀ a ((m : ℝ) * dt) u w)) Q volume := by
            have hM1 : ∀ u ∈ Q, cubeDirichletKernel x₀ a dt z u ≤
                (2 * Real.pi * dt) ^ (-(d : ℝ) / 2) := fun u hu ↦ by
              refine (cubeDirichletKernel_le_gaussian x₀ ha hdt hz hu).trans ?_
              rw [gaussianWholeSpaceKernel_of_pos hdt]
              have := TauCeti.heatKernel_le (half_pos hdt) (z - u)
              rwa [finrank_euclideanSpace_fin,
                show 4 * Real.pi * (dt / 2) = 2 * Real.pi * dt by ring] at this
            have hcont1 : Continuous (fun u ↦ cubeDirichletKernel x₀ a dt z u) :=
              continuousOn_univ.mp ((continuousOn_cubeDirichletKernel x₀ ha).comp
                (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
                (fun _ _ ↦ ⟨hdt, trivial, trivial⟩))
            have hmeas2 :
                Measurable (fun u ↦ ∫ w in B, cubeDirichletKernel x₀ a ((m : ℝ) * dt) u w) := by
              have hc := continuousOn_univ.mp ((continuousOn_cubeDirichletKernel x₀ ha).comp
                (continuousOn_const.prodMk continuousOn_id)
                (fun _ _ ↦ ⟨hm_pos, trivial, trivial⟩))
              exact hc.stronglyMeasurable.integral_prod_right'.measurable
            refine (integrableOn_const (C := (2 * Real.pi * dt) ^ (-(d : ℝ) / 2))
              (isBounded_openCube x₀ a).measure_lt_top.ne).mono'
              (hcont1.aestronglyMeasurable.mul hmeas2.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem hQ_meas] with u hu
            have hnn2 : 0 ≤ ∫ w in B, cubeDirichletKernel x₀ a ((m : ℝ) * dt) u w :=
              setIntegral_nonneg hB fun w hw ↦ cubeDirichletKernel_nonneg x₀ ha hm_pos hu (hBQ hw)
            rw [Real.norm_of_nonneg (mul_nonneg (cubeDirichletKernel_nonneg x₀ ha hdt hz hu) hnn2)]
            exact (mul_le_of_le_one_right (cubeDirichletKernel_nonneg x₀ ha hdt hz hu)
              (cubeDirichletKernel_setIntegral_le_one hsys.one_le_dim x₀ ha hm_pos hB hBQ hu)).trans
              (hM1 u hu)
          rw [ofReal_integral_eq_lintegral_ofReal hint_outer
            (ae_restrict_of_forall_mem hQ_meas fun u hu ↦
              mul_nonneg (cubeDirichletKernel_nonneg x₀ ha hdt hz hu)
                (setIntegral_nonneg hB fun w hw ↦
                  cubeDirichletKernel_nonneg x₀ ha hm_pos hu (hBQ hw)))]
          simp only [chainLIntegral]
          refine setLIntegral_mono_ae' hQ_meas (ae_of_all _ fun u hu ↦ ?_)
          rw [ENNReal.ofReal_mul (cubeDirichletKernel_nonneg x₀ ha hdt hz hu)]
          exact mul_le_mul'
            (ENNReal.ofReal_le_ofReal (by
              rw [hp_gauss]; exact cubeDirichletKernel_le_gaussian x₀ ha hdt hz hu))
            (ih hm1 u hu)
  have hint_le : ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → B ⊆ Q →
      ∫ w in B, cubeDirichletKernel x₀ a t x w ≤ ∫ w in B, pD D t x w := fun B hB hBQ ↦
    dyadic_chain_to_pD_integral hsys hD hQ_meas hQ_cl hB hBQ ht x
      (setIntegral_nonneg hB fun w hw ↦ cubeDirichletKernel_nonneg x₀ ha ht hx (hBQ hw))
      fun n ↦ by
        have htime : ((2 ^ n : ℕ) : ℝ) * (t / (2 : ℝ) ^ n) = t := by push_cast; field_simp
        simpa only [htime] using hchain_le B hB hBQ (2 ^ n) (t / (2 : ℝ) ^ n)
          Nat.one_le_two_pow (div_pos ht (by positivity)) x hx
  by_contra hlt; push Not at hlt
  have hcont_K : ContinuousAt (fun w ↦ cubeDirichletKernel x₀ a t x w) y :=
    ((continuousOn_cubeDirichletKernel x₀ ha).comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      (fun _ _ ↦ ⟨ht, trivial, trivial⟩)).continuousAt (isOpen_univ.mem_nhds trivial)
  have hcont_pD : ContinuousAt (fun w ↦ pD D t x w) y :=
    ((hsys.killedFamily.continuousOn_space hD ht).comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun w hw ↦ ⟨hQ_cl (subset_closure hx), hw⟩)).continuousAt
      (hD.mem_nhds (hQ_cl (subset_closure hy)))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hQ_open y hy
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp (hcont_K.sub hcont_pD)
    ((cubeDirichletKernel x₀ a t x y - pD D t x y) / 2) (by linarith)
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hB_sub : Metric.ball y r ⊆ Q := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  have hle := hint_le (Metric.ball y r) measurableSet_ball hB_sub
  have hgt : ∫ w in Metric.ball y r, pD D t x w <
      ∫ w in Metric.ball y r, cubeDirichletKernel x₀ a t x w := by
    let δ := (cubeDirichletKernel x₀ a t x y - pD D t x y) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hpD_int : IntegrableOn (fun w ↦ pD D t x w) (Metric.ball y r) volume :=
      (hsys.killedFamily.isSymmetricSubMarkovDensity hD).integrableOn_set ht x (Metric.ball y r)
    have hK_int := cubeDirichletKernel_integrableOn hsys.one_le_dim x₀ ha ht
      measurableSet_ball hB_sub hx
    have hpt : ∀ w ∈ Metric.ball y r, pD D t x w + δ ≤ cubeDirichletKernel x₀ a t x w :=
      fun w hw ↦ by
      have hd := hr₂ (Metric.ball_subset_ball (min_le_right _ _) hw)
      rw [Real.dist_eq, abs_lt] at hd
      dsimp only [Pi.sub_apply, δ] at hd ⊢; linarith [hd.1]
    have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ δ)
        (Metric.ball y r) volume :=
      integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
    have hmono := setIntegral_mono_on (hpD_int.add hc_int) hK_int measurableSet_ball hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hpD_int hc_int, setIntegral_const, smul_eq_mul] at hmono
    have hvol_pos : 0 < volume.real (Metric.ball y r) := by
      rw [volume_real_ball_eq d y hr_pos]
      exact mul_pos (pow_pos hr_pos d) (volume_real_unitBall_pos d)
    nlinarith
  linarith

private noncomputable def subExpect (η : ℝ → ℝ) : ℕ → (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞
  | 0, φ, S => φ S
  | m + 1, φ, S => ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (η s) * subExpect η m φ (S + s)

private lemma measurable_subExpect {η : ℝ → ℝ} (hη : Measurable η) (m : ℕ)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable (subExpect η m φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih =>
      have hprod : Measurable
          (fun Ss : ℝ × ℝ ↦ ENNReal.ofReal (η Ss.2) * subExpect η m φ (Ss.1 + Ss.2)) :=
        ((hη.comp measurable_snd).ennreal_ofReal).mul (ih.comp (measurable_fst.add measurable_snd))
      exact hprod.lintegral_prod_right'

private lemma subExpect_mono (η : ℝ → ℝ) (m : ℕ) {φ ψ : ℝ → ℝ≥0∞}
    (hφψ : ∀ S ≥ 0, φ S ≤ ψ S) : ∀ S ≥ 0, subExpect η m φ S ≤ subExpect η m ψ S := by
  induction m with
  | zero => exact hφψ
  | succ m ih =>
      intro S hS
      exact setLIntegral_mono_ae' measurableSet_Ioi
        (ae_of_all _ fun s hs ↦ mul_le_mul' le_rfl (ih (S + s) (by linarith [hs.out])))

private lemma subExpect_const_mul {η : ℝ → ℝ} (hη : Measurable η) (m : ℕ) (c : ℝ≥0∞)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (S : ℝ) :
    subExpect η m (fun S' ↦ c * φ S') S = c * subExpect η m φ S := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
      simp only [subExpect, ih]
      simp_rw [mul_left_comm (ENNReal.ofReal (η _))]
      exact lintegral_const_mul c
        ((hη.ennreal_ofReal).mul
          ((measurable_subExpect hη m hφ).comp (measurable_const.add measurable_id)))

private lemma subExpect_add {η : ℝ → ℝ} (hη : Measurable η) (m : ℕ)
    {φ ψ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (S : ℝ) :
    subExpect η m (fun S' ↦ φ S' + ψ S') S = subExpect η m φ S + subExpect η m ψ S := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
      simp only [subExpect, ih, mul_add]
      exact lintegral_add_left
        ((hη.ennreal_ofReal).mul
          ((measurable_subExpect hη m hφ).comp (measurable_const.add measurable_id))) _

private lemma subExpect_one {η : ℝ → ℝ} (hη_nn : ∀ s, 0 ≤ η s)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη_one : ∫ s in Ioi 0, η s = 1) (m : ℕ) (S : ℝ) :
    subExpect η m (fun _ ↦ 1) S = 1 := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
      simp only [subExpect, ih, mul_one]
      rw [← ofReal_integral_eq_lintegral_ofReal hη_int (ae_of_all _ hη_nn),
        hη_one, ENNReal.ofReal_one]

private lemma subExpect_exp {η : ℝ → ℝ} {α dt : ℝ}
    (hη_meas : Measurable η) (hη_nn : ∀ s, 0 ≤ η s) (hη_int : IntegrableOn η (Ioi 0) volume)
    (hη_lap : ∀ u ≥ 0, (∫ s in Ioi 0, Real.exp (-(u * s)) * η s) = Real.exp (-(dt * u ^ (α / 2))))
    {u : ℝ} (hu : 0 ≤ u) (m : ℕ) (S : ℝ) :
    subExpect η m (fun S' ↦ ENNReal.ofReal (Real.exp (-(u * S')))) S =
      ENNReal.ofReal (Real.exp (-(u * S)) * Real.exp (-((m : ℝ) * dt * u ^ (α / 2)))) := by
  induction m generalizing S with
  | zero => simp [subExpect]
  | succ m ih =>
      simp only [subExpect, ih]
      have hfac : ∀ s : ℝ, ENNReal.ofReal (η s) *
            ENNReal.ofReal (Real.exp (-(u * (S + s))) * Real.exp (-((m : ℝ) * dt * u ^ (α / 2)))) =
          ENNReal.ofReal (Real.exp (-(u * S)) * Real.exp (-((m : ℝ) * dt * u ^ (α / 2)))) *
            ENNReal.ofReal (Real.exp (-(u * s)) * η s) := fun s ↦ by
        rw [← ENNReal.ofReal_mul (hη_nn s), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(u * (S + s)) = -(u * S) + -(u * s) by ring, Real.exp_add]; ring
      simp_rw [hfac]
      have hint_lap : IntegrableOn (fun s ↦ Real.exp (-(u * s)) * η s) (Ioi 0) volume := by
        refine hη_int.mono'
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).mul
            hη_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hη_nn s))]
        exact mul_le_of_le_one_left (hη_nn s) (Real.exp_le_one_iff.mpr (by nlinarith [hs.out]))
      have hm_lap : Measurable (fun s ↦ ENNReal.ofReal (Real.exp (-(u * s)) * η s)) :=
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id).neg).mul hη_meas).ennreal_ofReal
      rw [lintegral_const_mul _ hm_lap,
        ← ofReal_integral_eq_lintegral_ofReal hint_lap
          (ae_of_all _ fun s ↦ mul_nonneg (Real.exp_pos _).le (hη_nn s)),
        hη_lap u hu, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring

private lemma subExpect_Icc_ge_half {η : ℝ → ℝ} {α t s_lo s_hi : ℝ}
    (hs_lo_pos : 0 < s_lo) (hs_hi_pos : 0 < s_hi) (N : ℕ) (hN_pos : 0 < N)
    (hη_meas : Measurable η) (hη_nn : ∀ s, 0 ≤ η s) (hη_int : IntegrableOn η (Ioi 0) volume)
    (hη_one : ∫ s in Ioi 0, η s = 1)
    (hη_lap : ∀ u ≥ 0, (∫ s in Ioi 0, Real.exp (-(u * s)) * η s) =
      Real.exp (-((t / (N : ℝ)) * u ^ (α / 2))))
    (hlo_bd : Real.exp 1 * Real.exp (-(t * s_lo ^ (-(α / 2)))) ≤ 1 / 4)
    (hhi_bd : (Real.exp 1 / (Real.exp 1 - 1)) * (1 - Real.exp (-(t * s_hi ^ (-(α / 2))))) ≤ 1 / 4) :
    ENNReal.ofReal (1 / 2) ≤ subExpect η N ((Icc s_lo s_hi).indicator 1) 0 := by
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  let c₁ : ℝ := Real.exp 1
  let c₂ : ℝ := Real.exp 1 / (Real.exp 1 - 1)
  have hc₁_pos : 0 < c₁ := Real.exp_pos 1
  have hc₂_pos : 0 < c₂ := div_pos (Real.exp_pos 1) (sub_pos.mpr he_gt1)
  have hpt : ∀ S' ≥ 0,
      (1 : ℝ≥0∞) + ENNReal.ofReal c₂ * ENNReal.ofReal (Real.exp (-(s_hi⁻¹ * S'))) ≤
        (Icc s_lo s_hi).indicator 1 S' +
          ENNReal.ofReal c₁ * ENNReal.ofReal (Real.exp (-(s_lo⁻¹ * S'))) +
          ENNReal.ofReal c₂ := fun S' hS' ↦ by
    have hhi_le1 : Real.exp (-(s_hi⁻¹ * S')) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hs_hi_pos.le) hS'))
    have hterm_c2 :
        ENNReal.ofReal c₂ * ENNReal.ofReal (Real.exp (-(s_hi⁻¹ * S'))) ≤ ENNReal.ofReal c₂ := by
      rw [← ENNReal.ofReal_mul hc₂_pos.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc₂_pos.le hhi_le1)
    by_cases hmem : S' ∈ Icc s_lo s_hi
    · rw [indicator_of_mem hmem, Pi.one_apply]
      calc (1 : ℝ≥0∞) + ENNReal.ofReal c₂ * ENNReal.ofReal (Real.exp (-(s_hi⁻¹ * S')))
          ≤ 1 + ENNReal.ofReal c₂ := add_le_add le_rfl hterm_c2
        _ ≤ 1 + ENNReal.ofReal c₁ * ENNReal.ofReal (Real.exp (-(s_lo⁻¹ * S'))) +
            ENNReal.ofReal c₂ := by
            rw [add_assoc]; exact add_le_add le_rfl le_add_self
    · rw [indicator_of_notMem hmem, zero_add]
      rw [mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hlt | hgt
      · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c₁ * ENNReal.ofReal (Real.exp (-(s_lo⁻¹ * S'))) := by
          rw [← ENNReal.ofReal_mul hc₁_pos.le, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show c₁ * Real.exp (-(s_lo⁻¹ * S')) = Real.exp (1 - s_lo⁻¹ * S') by
            dsimp only [c₁]; rw [← Real.exp_add, sub_eq_add_neg]]
          refine Real.one_le_exp ?_
          have : s_lo⁻¹ * S' < 1 := by rw [inv_mul_lt_iff₀ hs_lo_pos]; linarith
          linarith
        exact add_le_add h1 hterm_c2
      · have h2 : (1 : ℝ≥0∞) + ENNReal.ofReal c₂ * ENNReal.ofReal (Real.exp (-(s_hi⁻¹ * S'))) ≤
            ENNReal.ofReal c₂ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hc₂_pos.le,
            ← ENNReal.ofReal_add zero_le_one (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : Real.exp (-(s_hi⁻¹ * S')) ≤ Real.exp (-1) := by
            refine Real.exp_le_exp.mpr ?_
            have : 1 < s_hi⁻¹ * S' := by rw [lt_inv_mul_iff₀ hs_hi_pos]; linarith
            linarith
          have hmul : c₂ * Real.exp (-1) = 1 / (Real.exp 1 - 1) := by
            dsimp only [c₂]; rw [Real.exp_neg]
            field_simp [(sub_pos.mpr he_gt1).ne', (Real.exp_pos 1).ne']
          have hsub : c₂ - c₂ * Real.exp (-1) = 1 := by
            rw [hmul]; dsimp only [c₂]; field_simp [(sub_pos.mpr he_gt1).ne']
          nlinarith
        exact h2.trans le_add_self
  have hmono := subExpect_mono η N hpt 0 le_rfl
  have hm_ind : Measurable ((Icc s_lo s_hi).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Icc
  have hm_exp : ∀ u : ℝ, Measurable (fun S' : ℝ ↦ ENNReal.ofReal (Real.exp (-(u * S')))) := fun u ↦
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).ennreal_ofReal
  rw [subExpect_add hη_meas N (φ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const,
    subExpect_one hη_nn hη_int hη_one,
    subExpect_const_mul hη_meas N (ENNReal.ofReal c₂)
      (φ := fun S' ↦ ENNReal.ofReal (Real.exp (-(s_hi⁻¹ * S')))) (hm_exp s_hi⁻¹),
    subExpect_exp hη_meas hη_nn hη_int hη_lap (inv_nonneg.mpr hs_hi_pos.le),
    subExpect_add hη_meas N
      (φ := fun S' ↦ (Icc s_lo s_hi).indicator 1 S' +
        ENNReal.ofReal c₁ * ENNReal.ofReal (Real.exp (-(s_lo⁻¹ * S'))))
      (hm_ind.add (measurable_const.mul (hm_exp s_lo⁻¹))),
    subExpect_add hη_meas N (φ := (Icc s_lo s_hi).indicator 1) hm_ind,
    subExpect_const_mul hη_meas N (ENNReal.ofReal c₁)
      (φ := fun S' ↦ ENNReal.ofReal (Real.exp (-(s_lo⁻¹ * S')))) (hm_exp s_lo⁻¹),
    subExpect_exp hη_meas hη_nn hη_int hη_lap (inv_nonneg.mpr hs_lo_pos.le),
    show subExpect η N (fun _ ↦ ENNReal.ofReal c₂) 0 = ENNReal.ofReal c₂ by
      rw [show (fun _ : ℝ ↦ ENNReal.ofReal c₂) = fun _ ↦ ENNReal.ofReal c₂ * 1 by
        ext; rw [mul_one],
        subExpect_const_mul hη_meas N (ENNReal.ofReal c₂) (φ := fun _ ↦ 1) measurable_const,
        subExpect_one hη_nn hη_int hη_one, mul_one]] at hmono
  have hNdt : (N : ℝ) * (t / (N : ℝ)) = t := by
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    field_simp [hN0]
  have hrpow_inv : ∀ r : ℝ, 0 < r → (r⁻¹) ^ (α / 2) = r ^ (-(α / 2)) := fun r hr ↦ by
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, hNdt, hrpow_inv s_lo hs_lo_pos,
    hrpow_inv s_hi hs_hi_pos] at hmono
  have hne_top : ENNReal.ofReal c₂ * ENNReal.ofReal (Real.exp (-(t * s_hi ^ (-(α / 2))))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_mul hc₂_pos.le]; exact ENNReal.ofReal_ne_top
  by_contra hlt; push Not at hlt
  have hfin : subExpect η N ((Icc s_lo s_hi).indicator 1) 0 ≠ ⊤ :=
    ne_top_of_lt (hlt.trans_le le_top)
  have hrhs_lt : subExpect η N ((Icc s_lo s_hi).indicator 1) 0 +
      ENNReal.ofReal c₁ * ENNReal.ofReal (Real.exp (-(t * s_lo ^ (-(α / 2))))) + ENNReal.ofReal c₂ <
      (1 : ℝ≥0∞) + ENNReal.ofReal c₂ * ENNReal.ofReal (Real.exp (-(t * s_hi ^ (-(α / 2))))) := by
    have hne1 : ENNReal.ofReal c₁ * ENNReal.ofReal (Real.exp (-(t * s_lo ^ (-(α / 2))))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h1 := ENNReal.add_lt_add_right hne1 hlt
    have h2 := ENNReal.add_lt_add_right (ENNReal.ofReal_ne_top (r := c₂)) h1
    refine h2.trans_le ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hc₁_pos.le, ← ENNReal.ofReal_mul hc₂_pos.le,
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hc₂_pos.le,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [c₁, c₂] at *; linarith)
  exact not_lt.mpr hmono hrhs_lt

private theorem pD_pos_on_cube
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {a : ℝ} (ha : 0 < a)
    (hQ_cl : closure (openCube x₀ a) ⊆ D)
    {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openCube x₀ a) (hy : y ∈ openCube x₀ a) :
    0 < pD D t x y := by
  rcases hsys.bochner_or_brownian with ⟨_, hp_gauss, _⟩ | ⟨_, _, _, hsub_all⟩
  · exact (cubeDirichletKernel_pos x₀ ha ht hx hy).trans_le
      (cubeDirichletKernel_le_pD_of_brownian hsys hp_gauss hD ha hQ_cl ht hx hy)
  · let Q := openCube x₀ a
    have hQ_open : IsOpen Q := isOpen_openCube x₀ a
    have hQ_meas : MeasurableSet Q := hQ_open.measurableSet
    have hα_pos : 0 < α := hsys.alpha_pos
    have hexists_hi : ∃ s_hi : ℝ, 0 < s_hi ∧
        (Real.exp 1 / (Real.exp 1 - 1)) * (1 - Real.exp (-(t * s_hi ^ (-(α / 2))))) ≤ 1 / 4 := by
      have htend : Tendsto (fun M : ℝ ↦ (Real.exp 1 / (Real.exp 1 - 1)) *
          (1 - Real.exp (-(t * M ^ (-(α / 2)))))) atTop (𝓝 0) := by
        have hrpow_neg : Tendsto (fun M : ℝ ↦ M ^ (-(α / 2))) atTop (𝓝 0) := by
          refine ((tendsto_rpow_atTop (half_pos hα_pos)).inv_tendsto_atTop).congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
          exact (Real.rpow_neg hM (α / 2)).symm
        have hneg : Tendsto (fun M : ℝ ↦ -(t * M ^ (-(α / 2)))) atTop (𝓝 0) := by
          simpa using (hrpow_neg.const_mul t).neg
        have h1 : Tendsto (fun M : ℝ ↦ Real.exp (-(t * M ^ (-(α / 2))))) atTop (𝓝 1) := by
          simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul
          (Real.exp 1 / (Real.exp 1 - 1)))
      obtain ⟨M, hM⟩ := (tendsto_order.mp htend).2 (1 / 4) (by norm_num) |>.exists_forall_of_atTop
      exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), (hM _ (le_max_left _ _)).le⟩
    obtain ⟨s_hi, hs_hi_pos, hs_hi_bd⟩ := hexists_hi
    have hexists_lo : ∃ s_lo : ℝ, 0 < s_lo ∧ s_lo < s_hi ∧
        Real.exp 1 * Real.exp (-(t * s_lo ^ (-(α / 2)))) ≤ 1 / 4 := by
      have htend :
          Tendsto (fun M : ℝ ↦ Real.exp 1 * Real.exp (-(t * M ^ (α / 2)))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun M : ℝ ↦ -(t * M ^ (α / 2))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            (Tendsto.const_mul_atTop ht (tendsto_rpow_atTop (half_pos hα_pos)))
        simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (Real.exp 1)
      obtain ⟨M, hM⟩ := (tendsto_order.mp htend).2 (1 / 4) (by norm_num) |>.exists_forall_of_atTop
      let M₁ := max M (2 / s_hi + 1)
      have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      refine ⟨M₁⁻¹, inv_pos.mpr hM₁_pos, ?_, ?_⟩
      · rw [inv_lt_comm₀ hM₁_pos hs_hi_pos, ← one_div]
        have h12 : 1 / s_hi ≤ 2 / s_hi := div_le_div_of_nonneg_right (by norm_num) hs_hi_pos.le
        linarith [le_max_right M (2 / s_hi + 1)]
      · rw [Real.inv_rpow hM₁_pos.le, ← Real.rpow_neg hM₁_pos.le, neg_neg]
        exact (hM M₁ (le_max_left _ _)).le
    obtain ⟨s_lo, hs_lo_pos, hs_lo_lt, hs_lo_bd⟩ := hexists_lo
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hQ_open y hy
    let r := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    have hcl_sub : Metric.closedBall y r ⊆ Q :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
    have hcont_sub : ContinuousOn (fun sw : ℝ × EuclideanSpace ℝ (Fin d) ↦
        cubeDirichletKernel x₀ a (2 * sw.1) x sw.2) (Icc s_lo s_hi ×ˢ Metric.closedBall y r) :=
      (continuousOn_cubeDirichletKernel x₀ ha).comp
        (((continuous_const.mul continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd)).continuousOn)
        (fun sw hsw ↦ ⟨by change 0 < 2 * sw.1; linarith [hs_lo_pos, hsw.1.1], trivial, trivial⟩)
    obtain ⟨⟨s_min, w_min⟩, hmin_mem, hmin⟩ :=
      ((isCompact_Icc (a := s_lo) (b := s_hi)).prod (isCompact_closedBall y r)).exists_isMinOn
        ⟨(s_lo, y), ⟨le_rfl, hs_lo_lt.le⟩, Metric.mem_closedBall_self hr_pos.le⟩ hcont_sub
    let m₀ : ℝ := cubeDirichletKernel x₀ a (2 * s_min) x w_min
    have hm₀_pos : 0 < m₀ :=
      cubeDirichletKernel_pos x₀ ha (by linarith [hs_lo_pos, hmin_mem.1.1]) hx (hcl_sub hmin_mem.2)
    have hm₀_le : ∀ s ∈ Icc s_lo s_hi, ∀ w ∈ Metric.closedBall y r,
        m₀ ≤ cubeDirichletKernel x₀ a (2 * s) x w := fun s hs w hw ↦
      isMinOn_iff.mp hmin (s, w) ⟨hs, hw⟩
    have hball_ge : ∀ r' ∈ Ioc (0 : ℝ) r,
        (1 / 2) * m₀ * volume.real (Metric.ball y r') ≤ ∫ w in Metric.ball y r', pD D t x w := by
      intro r' hr'
      let B := Metric.ball y r'
      have hB_meas : MeasurableSet B := measurableSet_ball
      have hB_sub_cl : B ⊆ Metric.closedBall y r :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr'.2)
      have hB_sub_Q : B ⊆ Q := hB_sub_cl.trans hcl_sub
      refine dyadic_chain_to_pD_integral hsys hD hQ_meas hQ_cl hB_meas hB_sub_Q ht x (by positivity)
        fun n ↦ ?_
      let N : ℕ := 2 ^ n
      let dt : ℝ := t / (2 : ℝ) ^ n
      have hdt : 0 < dt := div_pos ht (by positivity)
      obtain ⟨hη_meas, hη_nn, hη_int, hη_one, hη_lap, hsub⟩ := hsub_all dt hdt
      let fS : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun S z ↦
        if 0 < S then ∫ w in B, cubeDirichletKernel x₀ a (2 * S) z w else B.indicator 1 z
      have hfS_meas : Measurable (fun Su : ℝ × EuclideanSpace ℝ (Fin d) ↦ fS Su.1 Su.2) := by
        have hK_m : Measurable
            (fun Suw : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            cubeDirichletKernel x₀ a (2 * Suw.1.1) Suw.1.2 Suw.2) :=
          (measurable_cubeDirichletKernel x₀ ha).comp
            ((measurable_const.mul (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        exact Measurable.ite (measurableSet_Ioi.preimage measurable_fst)
          hK_m.stronglyMeasurable.integral_prod_right'.measurable
          ((measurable_const.indicator hB_meas).comp measurable_snd)
      have hfS_bounds : ∀ S ≥ 0, ∀ z ∈ Q, 0 ≤ fS S z ∧ fS S z ≤ 1 := fun S _ z hz ↦ by
        dsimp only [fS]
        split_ifs with hS
        · exact ⟨setIntegral_nonneg hB_meas fun w hw ↦
              cubeDirichletKernel_nonneg x₀ ha (by positivity) hz (hB_sub_Q hw),
            cubeDirichletKernel_setIntegral_le_one hsys.one_le_dim x₀ ha (by positivity)
              hB_meas hB_sub_Q hz⟩
        · by_cases hzB : z ∈ B <;> simp [hzB]
      have hstep_ge : ∀ S ≥ 0, ∀ z ∈ Q,
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (subDensity dt s) * ENNReal.ofReal (fS (S + s) z) ≤
            ∫⁻ u in Q, ENNReal.ofReal (p dt z u) * ENNReal.ofReal (fS S u) := by
        intro S hS z hz
        have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
        have hgauss :=
          (isConservativeKilledHeatKernelFamily_gaussian
            hsys.one_le_dim).isSymmetricSubMarkovDensity_ambient
        have hreal_swap : ∫ u in Q, p dt z u * fS S u =
            ∫ s in Ioi (0 : ℝ), subDensity dt s *
              (∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u * fS S u) := by
          have hprod_meas : Measurable (fun su : ℝ × EuclideanSpace ℝ (Fin d) ↦
              gaussianWholeSpaceKernel (2 * su.1) z su.2 * subDensity dt su.1 * fS S su.2) :=
            ((hgauss.measurable.comp ((measurable_const.mul measurable_fst).prodMk
              (measurable_const.prodMk measurable_snd))).mul
              (hη_meas.comp measurable_fst)).mul
              ((hfS_meas.comp (measurable_const.prodMk measurable_id)).comp measurable_snd)
          have hprod_int : Integrable (fun su : ℝ × EuclideanSpace ℝ (Fin d) ↦
              gaussianWholeSpaceKernel (2 * su.1) z su.2 * subDensity dt su.1 * fS S su.2)
              ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict Q)) := by
            rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
            have hslice : ∀ s ∈ Ioi (0 : ℝ), IntegrableOn (fun u ↦
                gaussianWholeSpaceKernel (2 * s) z u * subDensity dt s * fS S u) Q volume :=
              fun s hs ↦ by
              have hs_pos : 0 < s := hs
              refine ((hgauss.integrable (mul_pos two_pos hs_pos) z).const_mul
                (subDensity dt s)).integrableOn.mono'
                ((hprod_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
              filter_upwards [ae_restrict_mem hQ_meas] with u hu
              have hfb := hfS_bounds S hS u hu
              rw [Real.norm_of_nonneg (mul_nonneg
                (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
                (hη_nn s)) hfb.1),
                mul_comm (gaussianWholeSpaceKernel _ _ _) (subDensity dt s)]
              exact mul_le_of_le_one_right
                (mul_nonneg (hη_nn s) (gaussianWholeSpaceKernel_nonneg _ _ _))
                hfb.2
            refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi hslice, ?_⟩
            refine hη_int.mono'
              (hprod_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            have hs_pos : 0 < s := hs
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            calc ∫ u in Q, ‖gaussianWholeSpaceKernel (2 * s) z u * subDensity dt s * fS S u‖
                ≤ ∫ u in Q, subDensity dt s * gaussianWholeSpaceKernel (2 * s) z u :=
                  setIntegral_mono_on (hslice s hs).norm
                    ((hgauss.integrable (mul_pos two_pos hs_pos) z).const_mul
                      (subDensity dt s)).integrableOn
                    hQ_meas fun u hu ↦ by
                      have hfb := hfS_bounds S hS u hu
                      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
                        (gaussianWholeSpaceKernel_nonneg _ _ _) (hη_nn s)) hfb.1),
                        mul_comm (gaussianWholeSpaceKernel _ _ _) (subDensity dt s)]
                      exact mul_le_of_le_one_right
                        (mul_nonneg (hη_nn s) (gaussianWholeSpaceKernel_nonneg _ _ _)) hfb.2
              _ = subDensity dt s * ∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u :=
                  integral_const_mul _ _
              _ ≤ subDensity dt s * ∫ u, gaussianWholeSpaceKernel (2 * s) z u :=
                  mul_le_mul_of_nonneg_left
                    (setIntegral_le_integral (hgauss.integrable (mul_pos two_pos hs_pos) z)
                    (ae_of_all _ fun _ ↦ gaussianWholeSpaceKernel_nonneg _ _ _)) (hη_nn s)
              _ = subDensity dt s := by
                  rw [integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos hs_pos) z, mul_one]
          calc ∫ u in Q, p dt z u * fS S u
              = ∫ u in Q,
                  (∫ s in Ioi (0 : ℝ), gaussianWholeSpaceKernel (2 * s) z u * subDensity dt s) *
                  fS S u := by simp_rw [hsub z]
            _ = ∫ u in Q, (∫ s in Ioi (0 : ℝ),
                  gaussianWholeSpaceKernel (2 * s) z u * subDensity dt s * fS S u) :=
                  setIntegral_congr_fun hQ_meas fun _ _ ↦ (integral_mul_const _ _).symm
            _ = ∫ s in Ioi (0 : ℝ), (∫ u in Q,
                  gaussianWholeSpaceKernel (2 * s) z u * subDensity dt s * fS S u) :=
                  (integral_integral_swap hprod_int).symm
            _ = ∫ s in Ioi (0 : ℝ), subDensity dt s *
                  (∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u * fS S u) :=
                  setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
                    have hfn : (fun u ↦
                          gaussianWholeSpaceKernel (2 * s) z u * subDensity dt s * fS S u) =
                        fun u ↦ subDensity dt s *
                          (gaussianWholeSpaceKernel (2 * s) z u * fS S u) := by
                      ext u; ring
                    rw [hfn, integral_const_mul]
        have hslice_ge : ∀ s ∈ Ioi (0 : ℝ),
            fS (S + s) z ≤ ∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u * fS S u := fun s hs ↦ by
          have hs_pos : 0 < s := hs
          have hcube_eq :
              fS (S + s) z = ∫ u in Q, cubeDirichletKernel x₀ a (2 * s) z u * fS S u := by
            dsimp only [fS]
            have hSs_pos : 0 < S + s := by linarith
            simp only [hSs_pos, ↓reduceIte]
            split_ifs with hS_pos
            · rw [show 2 * (S + s) = 2 * s + 2 * S by ring]
              exact cubeDirichletKernel_chapman_setIntegral x₀ ha (by positivity) (by positivity)
                hB_meas hB_sub_Q hz
            · have hS0 : S = 0 := le_antisymm (not_lt.mp hS_pos) hS
              rw [hS0, zero_add]
              have hfn : (fun u ↦ cubeDirichletKernel x₀ a (2 * s) z u *
                    B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) u) =
                  B.indicator (fun u ↦ cubeDirichletKernel x₀ a (2 * s) z u) := by
                ext u; by_cases hu : u ∈ B <;> simp [hu]
              rw [hfn, setIntegral_indicator hB_meas, inter_eq_right.mpr hB_sub_Q]
          rw [hcube_eq]
          have hg_int : IntegrableOn
              (fun u ↦ gaussianWholeSpaceKernel (2 * s) z u * fS S u) Q volume := by
            refine (hgauss.integrable (mul_pos two_pos hs_pos) z).integrableOn.mono'
              (((hgauss.measurable.comp (measurable_const.prodMk
                (measurable_const.prodMk measurable_id))).mul
                (hfS_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem hQ_meas] with u hu
            have hfb := hfS_bounds S hS u hu
            rw [Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) hfb.1)]
            exact mul_le_of_le_one_right (gaussianWholeSpaceKernel_nonneg _ _ _) hfb.2
          have hK_int : IntegrableOn
              (fun u ↦ cubeDirichletKernel x₀ a (2 * s) z u * fS S u) Q volume := by
            refine hg_int.mono'
              ((((measurable_cubeDirichletKernel x₀ ha).comp
                (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
                (hfS_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem hQ_meas] with u hu
            have hfb := hfS_bounds S hS u hu
            rw [Real.norm_of_nonneg
              (mul_nonneg (cubeDirichletKernel_nonneg x₀ ha (by positivity) hz hu) hfb.1)]
            exact mul_le_mul_of_nonneg_right
              (cubeDirichletKernel_le_gaussian x₀ ha (by positivity) hz hu) hfb.1
          exact setIntegral_mono_on hK_int hg_int hQ_meas fun u hu ↦
            mul_le_mul_of_nonneg_right
              (cubeDirichletKernel_le_gaussian x₀ ha (by positivity) hz hu) (hfS_bounds S hS u hu).1
        have hint_lhs : IntegrableOn
            (fun s ↦ subDensity dt s * fS (S + s) z) (Ioi (0 : ℝ)) volume := by
          refine hη_int.mono' ((hη_meas.mul (hfS_meas.comp
            ((measurable_const.add measurable_id).prodMk
              measurable_const))).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hfb := hfS_bounds (S + s) (by linarith [hs.out]) z hz
          rw [Real.norm_of_nonneg (mul_nonneg (hη_nn s) hfb.1)]
          exact mul_le_of_le_one_right (hη_nn s) hfb.2
        have hint_mid : IntegrableOn (fun s ↦ subDensity dt s *
            (∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u * fS S u)) (Ioi (0 : ℝ)) volume := by
          have hm_g :
              Measurable (fun s ↦ ∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u * fS S u) :=
            ((hgauss.measurable.comp ((measurable_const.mul measurable_fst).prodMk
              (measurable_const.prodMk measurable_snd))).mul
              ((hfS_meas.comp (measurable_const.prodMk measurable_id)).comp
                measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
          refine hη_int.mono' (hη_meas.mul hm_g).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs_pos : 0 < s := hs
          have hnn : 0 ≤ ∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u * fS S u :=
            setIntegral_nonneg hQ_meas fun u hu ↦
              mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (hfS_bounds S hS u hu).1
          have hle1 : ∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u * fS S u ≤ 1 := by
            calc ∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u * fS S u
                ≤ ∫ u in Q, gaussianWholeSpaceKernel (2 * s) z u := by
                  refine setIntegral_mono_on ?_
                    (hgauss.integrable (mul_pos two_pos hs_pos) z).integrableOn
                    hQ_meas fun u hu ↦
                      mul_le_of_le_one_right (gaussianWholeSpaceKernel_nonneg _ _ _)
                      (hfS_bounds S hS u hu).2
                  refine (hgauss.integrable (mul_pos two_pos hs_pos) z).integrableOn.mono'
                    (((hgauss.measurable.comp (measurable_const.prodMk
                      (measurable_const.prodMk measurable_id))).mul
                      (hfS_meas.comp
                        (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
                  filter_upwards [ae_restrict_mem hQ_meas] with u hu
                  have hfb := hfS_bounds S hS u hu
                  rw [Real.norm_of_nonneg
                    (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) hfb.1)]
                  exact mul_le_of_le_one_right (gaussianWholeSpaceKernel_nonneg _ _ _) hfb.2
              _ ≤ ∫ u, gaussianWholeSpaceKernel (2 * s) z u :=
                  setIntegral_le_integral (hgauss.integrable (mul_pos two_pos hs_pos) z)
                    (ae_of_all _ fun _ ↦ gaussianWholeSpaceKernel_nonneg _ _ _)
              _ = 1 := integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos hs_pos) z
          rw [Real.norm_of_nonneg (mul_nonneg (hη_nn s) hnn)]
          exact mul_le_of_le_one_right (hη_nn s) hle1
        have hint_rhs : IntegrableOn (fun u ↦ p dt z u * fS S u) Q volume := by
          refine (hp_amb.integrable hdt z).integrableOn.mono'
            (((hp_amb.measurable.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).mul
              (hfS_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem hQ_meas] with u hu
          have hfb := hfS_bounds S hS u hu
          rw [Real.norm_of_nonneg (mul_nonneg (hp_amb.nonneg hdt z u) hfb.1)]
          exact mul_le_of_le_one_right (hp_amb.nonneg hdt z u) hfb.2
        have hreal_le : ∫ s in Ioi (0 : ℝ), subDensity dt s * fS (S + s) z ≤
            ∫ u in Q, p dt z u * fS S u := by
          rw [hreal_swap]
          exact setIntegral_mono_on hint_lhs hint_mid measurableSet_Ioi fun s hs ↦
            mul_le_mul_of_nonneg_left (hslice_ge s hs) (hη_nn s)
        have hofReal := ENNReal.ofReal_le_ofReal hreal_le
        rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
              (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
                mul_nonneg (hη_nn s) (hfS_bounds (S + s) (by linarith [hs.out]) z hz).1),
            ofReal_integral_eq_lintegral_ofReal hint_rhs
              (ae_restrict_of_forall_mem hQ_meas fun u hu ↦
                mul_nonneg (hp_amb.nonneg hdt z u) (hfS_bounds S hS u hu).1)] at hofReal
        refine (setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦
          (ENNReal.ofReal_mul (hη_nn s)).symm).trans_le (hofReal.trans_eq ?_)
        exact setLIntegral_congr_fun hQ_meas fun u _ ↦ ENNReal.ofReal_mul (hp_amb.nonneg hdt z u)
      have hind_m : ∀ (m : ℕ) (S : ℝ), 0 ≤ S → ∀ z ∈ Q,
          subExpect (subDensity dt) m (fun S' ↦ if 0 < S' then ENNReal.ofReal (fS S' z) else 0) S ≤
            chainLIntegral p Q dt m (fun u ↦ ENNReal.ofReal (fS S u)) z := by
        intro m
        induction m with
        | zero =>
            intro S _ z _
            simp only [subExpect, chainLIntegral]
            split_ifs
            · exact le_rfl
            · exact bot_le
        | succ m ih =>
            intro S hS z hz
            have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
            calc subExpect (subDensity dt) (m + 1)
                    (fun S' ↦ if 0 < S' then ENNReal.ofReal (fS S' z) else 0) S
                = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (subDensity dt s) *
                    subExpect (subDensity dt) m
                      (fun S' ↦ if 0 < S' then ENNReal.ofReal (fS S' z) else 0) (S + s) := rfl
              _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (subDensity dt s) *
                    chainLIntegral p Q dt m (fun u ↦ ENNReal.ofReal (fS (S + s) u)) z :=
                  setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs ↦
                    mul_le_mul' le_rfl (ih (S + s) (by linarith [hs.out]) z hz))
              _ = chainLIntegral p Q dt m (fun u ↦ ∫⁻ s in Ioi (0 : ℝ),
                    ENNReal.ofReal (subDensity dt s) * ENNReal.ofReal (fS (S + s) u)) z :=
                  chainLIntegral_lintegral_comm hp_amb.measurable Q dt hη_meas.ennreal_ofReal m
                    ((hfS_meas.comp
                      ((measurable_const.add measurable_fst).prodMk
                        measurable_snd)).ennreal_ofReal) z
              _ ≤ chainLIntegral p Q dt m (fun u ↦ ∫⁻ y in Q,
                    ENNReal.ofReal (p dt u y) * ENNReal.ofReal (fS S y)) z :=
                  chainLIntegral_mono_on hQ_meas dt m (fun u hu ↦ hstep_ge S hS u hu) z hz
              _ = chainLIntegral p Q dt (m + 1) (fun u ↦ ENNReal.ofReal (fS S u)) z :=
                  chainLIntegral_succ_inner p Q dt m _ z
      have h0_eq : (fun u ↦ ENNReal.ofReal (fS 0 u)) = B.indicator 1 := by
        ext u; dsimp only [fS]
        simp only [lt_irrefl, ↓reduceIte]
        by_cases hu : u ∈ B <;> simp [hu]
      have hchain_N := hind_m N 0 le_rfl x hx
      rw [h0_eq] at hchain_N
      have hwin_le : ∀ S' ≥ 0,
          ENNReal.ofReal (m₀ * volume.real B) * (Icc s_lo s_hi).indicator 1 S' ≤
            if 0 < S' then ENNReal.ofReal (fS S' x) else 0 := fun S' _ ↦ by
        by_cases hmem : S' ∈ Icc s_lo s_hi
        · have hS'_pos : 0 < S' := lt_of_lt_of_le hs_lo_pos hmem.1
          simp only [indicator_of_mem hmem, Pi.one_apply, mul_one, hS'_pos, ↓reduceIte, fS]
          refine ENNReal.ofReal_le_ofReal ?_
          have hK_int := cubeDirichletKernel_integrableOn hsys.one_le_dim x₀ ha
            (by linarith : 0 < 2 * S') hB_meas hB_sub_Q hx
          have hge := setIntegral_mono_on
            (integrableOn_const (C := m₀) Metric.isBounded_ball.measure_lt_top.ne)
            hK_int hB_meas fun w hw ↦ hm₀_le S' hmem w (hB_sub_cl hw)
          rw [setIntegral_const, smul_eq_mul, mul_comm] at hge
          exact hge
        · rw [indicator_of_notMem hmem, mul_zero]; exact bot_le
      have hsub_ge := subExpect_mono (subDensity dt) N hwin_le 0 le_rfl
      rw [subExpect_const_mul hη_meas N (ENNReal.ofReal (m₀ * volume.real B))
        (φ := (Icc s_lo s_hi).indicator 1)
        (measurable_const.indicator measurableSet_Icc)] at hsub_ge
      have hhalf := subExpect_Icc_ge_half hs_lo_pos hs_hi_pos N (by positivity)
        hη_meas hη_nn hη_int hη_one (by simpa [dt, N] using hη_lap) hs_lo_bd hs_hi_bd
      calc ENNReal.ofReal ((1 / 2) * m₀ * volume.real B)
          = ENNReal.ofReal (m₀ * volume.real B) * ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (m₀ * volume.real B) *
              subExpect (subDensity dt) N ((Icc s_lo s_hi).indicator 1) 0 :=
              mul_le_mul' le_rfl hhalf
        _ ≤ subExpect (subDensity dt) N
              (fun S' ↦ if 0 < S' then ENNReal.ofReal (fS S' x) else 0) 0 := hsub_ge
        _ ≤ chainLIntegral p Q dt N (B.indicator 1) x := hchain_N
    by_contra hle0; push Not at hle0
    have hcont_pD : ContinuousAt (fun w ↦ pD D t x w) y :=
      ((hsys.killedFamily.continuousOn_space hD ht).comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun w hw ↦ ⟨hQ_cl (subset_closure hx), hw⟩)).continuousAt
        (hD.mem_nhds (hQ_cl (subset_closure hy)))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_pD ((1 / 4) * m₀) (by positivity)
    let r' := min r (δ / 2)
    have hr'_pos : 0 < r' := lt_min hr_pos (half_pos hδ_pos)
    have hge := hball_ge r' ⟨hr'_pos, min_le_left _ _⟩
    have hpD_int : IntegrableOn (fun w ↦ pD D t x w) (Metric.ball y r') volume :=
      (hsys.killedFamily.isSymmetricSubMarkovDensity hD).integrableOn_set ht x (Metric.ball y r')
    have hupper : ∫ w in Metric.ball y r', pD D t x w ≤
        ((1 / 4) * m₀) * volume.real (Metric.ball y r') := by
      have hmono := setIntegral_mono_on hpD_int
        (integrableOn_const (C := (1 / 4) * m₀) Metric.isBounded_ball.measure_lt_top.ne)
        measurableSet_ball fun w hw ↦ by
          have hd :=
            hδ (Metric.ball_subset_ball ((min_le_right _ _).trans (half_lt_self hδ_pos).le) hw)
          rw [Real.dist_eq, abs_lt] at hd
          linarith [hd.2]
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono
    have hvol_pos : 0 < volume.real (Metric.ball y r') := by
      rw [volume_real_ball_eq d y hr'_pos]
      exact mul_pos (pow_pos hr'_pos d) (volume_real_unitBall_pos d)
    nlinarith

/-- Strict positivity $0 < p_D(t, x, y)$ for all $t > 0$ and $x, y \in D$ on every connected open
set $D \subseteq \mathbb{R}^d$, valid for all $\alpha \in (0, 2]$. -/
theorem pD_pos_of_isConnected
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hD_conn : IsConnected D)
    {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hy : y ∈ D) :
    0 < pD D t x y := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hck_pos : ∀ {s : ℝ} {u v w : EuclideanSpace ℝ (Fin d)}, 0 < s → u ∈ D → v ∈ D → w ∈ D →
      0 < pD D (s / 2) u v → 0 < pD D (s / 2) v w → 0 < pD D s u w := by
    intro s u v w hs hu hv hw huv hvw
    have hck := hk.chapmanKolmogorov (half_pos hs) (half_pos hs) u w
    rw [show s / 2 + s / 2 = s by ring] at hck
    rw [hck]
    have hcont1 : ContinuousAt (fun z ↦ pD D (s / 2) u z) v :=
      ((hsys.killedFamily.continuousOn_space hD (half_pos hs)).comp
        (continuousOn_const.prodMk continuousOn_id) (fun z hz ↦ ⟨hu, hz⟩)).continuousAt
        (hD.mem_nhds hv)
    have hcont2 : ContinuousAt (fun z ↦ pD D (s / 2) z w) v :=
      ((hsys.killedFamily.continuousOn_space hD (half_pos hs)).comp
        (continuousOn_id.prodMk continuousOn_const) (fun z hz ↦ ⟨hz, hw⟩)).continuousAt
        (hD.mem_nhds hv)
    let c₀ := pD D (s / 2) u v * pD D (s / 2) v w / 2
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hD v hv
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp (hcont1.mul hcont2) c₀ hc₀_pos
    let ρ := min ρ₁ ρ₂
    have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
    have hB_sub : Metric.ball v ρ ⊆ D := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ₁_sub
    have hprod_int : IntegrableOn (fun z ↦ pD D (s / 2) u z * pD D (s / 2) z w) D volume :=
      hk.integrableOn_mul (half_pos hs) (half_pos hs) u w
    have hge : c₀ * volume.real (Metric.ball v ρ) ≤
        ∫ z in D, pD D (s / 2) u z * pD D (s / 2) z w := by
      calc c₀ * volume.real (Metric.ball v ρ)
          = ∫ _ in Metric.ball v ρ, c₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in Metric.ball v ρ, pD D (s / 2) u z * pD D (s / 2) z w :=
            setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
              (hprod_int.mono_set hB_sub) measurableSet_ball fun z hz ↦ by
                have hd := hρ₂ (Metric.ball_subset_ball (min_le_right _ _) hz)
                rw [Real.dist_eq, abs_lt] at hd
                dsimp only [Pi.mul_apply, c₀] at hd ⊢; linarith [hd.1]
        _ ≤ ∫ z in D, pD D (s / 2) u z * pD D (s / 2) z w :=
            setIntegral_mono_set hprod_int
              (ae_of_all _ fun z ↦
                mul_nonneg (hk.nonneg (half_pos hs) u z) (hk.nonneg (half_pos hs) z w))
              hB_sub.eventuallySubset
    have hvol_pos : 0 < volume.real (Metric.ball v ρ) := by
      rw [volume_real_ball_eq d v hρ_pos]
      exact mul_pos (pow_pos hρ_pos d) (volume_real_unitBall_pos d)
    exact (mul_pos hc₀_pos hvol_pos).trans_le hge
  have hcube_around : ∀ z ∈ D, ∃ a > 0, closure (openCube z a) ⊆ D := fun z hz ↦ by
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hD z hz
    let a := R / (2 * Real.sqrt d + 1)
    have ha_pos : 0 < a := div_pos hR_pos (by positivity)
    refine ⟨a, ha_pos, (closure_openCube_subset_ball z ha_pos ?_).trans hR_sub⟩
    dsimp only [a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ D | ∀ s > 0, 0 < pD D s x z}
  have hxS : x ∈ S := by
    obtain ⟨a, ha_pos, ha_cl⟩ := hcube_around x hx
    exact ⟨hx, fun s hs ↦ pD_pos_on_cube hsys hD ha_pos ha_cl hs
      (ball_subset_openCube x a (Metric.mem_ball_self ha_pos))
      (ball_subset_openCube x a (Metric.mem_ball_self ha_pos))⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨a, ha_pos, ha_cl⟩ := hcube_around z hz.1
    refine ⟨openCube z a, fun w hw ↦ ⟨ha_cl (subset_closure hw), fun s hs ↦ ?_⟩,
      isOpen_openCube z a, ball_subset_openCube z a (Metric.mem_ball_self ha_pos)⟩
    exact hck_pos hs hx hz.1 (ha_cl (subset_closure hw)) (hz.2 (s / 2) (half_pos hs))
      (pD_pos_on_cube hsys hD ha_pos ha_cl (half_pos hs)
        (ball_subset_openCube z a (Metric.mem_ball_self ha_pos)) hw)
  have hcompl_open : IsOpen (D \ S) := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨a, ha_pos, ha_cl⟩ := hcube_around z hz.1
    refine ⟨openCube z a,
      fun w hw ↦ ⟨ha_cl (subset_closure hw), fun hwS ↦ hz.2 ⟨hz.1, fun s hs ↦ ?_⟩⟩,
      isOpen_openCube z a, ball_subset_openCube z a (Metric.mem_ball_self ha_pos)⟩
    exact hck_pos hs hx (ha_cl (subset_closure hw)) hz.1 (hwS.2 (s / 2) (half_pos hs))
      (pD_pos_on_cube hsys hD ha_pos ha_cl (half_pos hs) hw
        (ball_subset_openCube z a (Metric.mem_ball_self ha_pos)))
  have hsub : D ⊆ S :=
    hD_conn.isPreconnected.subset_left_of_subset_union hS_open hcompl_open
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1)
      (fun z hz ↦ (em (z ∈ S)).elim Or.inl fun h ↦ Or.inr ⟨hz, h⟩)
      ⟨x, hx, hxS⟩
  exact (hsub hy).2 t ht


end ProbabilityTheory
