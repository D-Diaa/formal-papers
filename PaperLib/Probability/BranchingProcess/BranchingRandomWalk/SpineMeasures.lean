module

public import PaperLib.Probability.BranchingProcess.BranchingRandomWalk.ManyToOne
public import TauCeti.MeasureTheory.MeasurableSpace.List

import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Spinal Measures, Additive Martingales, and Infinite-Horizon Spine Spaces for BRW

Develops prefix-truncated branching-random-walk configurations, Biggins' additive martingale,
size-biased horizon-$n$ branching random walk measures, the spine-biased offspring-and-child step
law, and canonical infinite-horizon spine product spaces on the Ulam–Harris tree `List ℕ`, building
on `PaperLib.Probability.BranchingProcess.BranchingRandomWalk.ManyToOne`.

## Main declarations

- `PaperLib.ProbabilityTheory.brwPrefixConfig`,
  `PaperLib.ProbabilityTheory.brwPos_brwPrefixConfig_of_length_le`,
  `PaperLib.ProbabilityTheory.brwCountMeasure_brwPrefixConfig_of_le`,
  `PaperLib.ProbabilityTheory.brwMax_brwPrefixConfig_of_le`.
- `PaperLib.ProbabilityTheory.brwAdditiveMartingale`,
  `PaperLib.ProbabilityTheory.brwAdditiveMartingale_succ`,
  `PaperLib.ProbabilityTheory.lintegral_brwAdditiveMartingale_eq_one`,
  `PaperLib.ProbabilityTheory.lintegral_mul_brwAdditiveMartingale_succ`,
  `PaperLib.ProbabilityTheory.lintegral_mul_brwAdditiveMartingale_of_le`.
- `PaperLib.ProbabilityTheory.brwSizeBiasedMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_brwSizeBiasedMeasure`,
  `PaperLib.ProbabilityTheory.lintegral_brwSizeBiasedMeasure`,
  `PaperLib.ProbabilityTheory.brwSizeBiasedMeasure_map_brwPrefixConfig_of_le`.
- `PaperLib.ProbabilityTheory.brwSpineStepLaw`,
  `PaperLib.ProbabilityTheory.lintegral_brwSpineStepLaw`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_brwSpineStepLaw`,
  `PaperLib.ProbabilityTheory.ae_brwSpineStepLaw_ne_bot`,
  `PaperLib.ProbabilityTheory.brwSpineStepLaw_map_step`,
  `PaperLib.ProbabilityTheory.ae_brwSpineStepLaw_sum_exp_lt_top`.
- `PaperLib.ProbabilityTheory.brwSpineProductLaw`,
  `PaperLib.ProbabilityTheory.brwSpineBranchLaw`,
  `PaperLib.ProbabilityTheory.brwSpinePrefix`,
  `PaperLib.ProbabilityTheory.brwSpineSplicedConfig`,
  `PaperLib.ProbabilityTheory.brwSpineWalk`,
  `PaperLib.ProbabilityTheory.ae_brwPos_brwSpineSplicedConfig_spinePrefix`,
  `PaperLib.ProbabilityTheory.infinitePi_brwSpineStepLaw_map_steps`,
  `PaperLib.ProbabilityTheory.brwSpineProductLaw_map_brwSpineWalk`.

## References

- R. Lyons, "A simple path to Biggins' martingale convergence for branching random walk", in
  *Classical and Modern Branching Processes* (IMA Volumes in Mathematics and its Applications,
  vol. 84), Springer, 1997, pp. 217–221.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology PaperLib.WithBot

namespace PaperLib.ProbabilityTheory

/-! ### 1. Prefix-truncated configurations, additive martingale, and size-biased measure -/

section MartingaleAndSizeBiased

/-- Truncation of a BRW configuration $\omega$ to vertices of generation strictly less than $n$,
setting all deeper vertex tables to the all-dead sequence $\perp$. -/
def brwPrefixConfig (n : ℕ) (ω : List ℕ → ℕ → WithBot ℝ) : List ℕ → ℕ → WithBot ℝ :=
  fun v ↦ if v.length < n then ω v else fun _ ↦ ⊥

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwPrefixConfig`. -/
theorem brwPrefixConfig_def (n : ℕ) (ω : List ℕ → ℕ → WithBot ℝ) :
    brwPrefixConfig n ω = fun v ↦ if v.length < n then ω v else fun _ ↦ ⊥ := by rfl

@[simp, grind =] theorem brwPrefixConfig_apply (n : ℕ) (ω : List ℕ → ℕ → WithBot ℝ) (v : List ℕ) :
    brwPrefixConfig n ω v = if v.length < n then ω v else fun _ ↦ ⊥ := by rfl

@[simp, grind =] theorem brwPrefixConfig_zero (ω : List ℕ → ℕ → WithBot ℝ) :
    brwPrefixConfig 0 ω = fun _ _ ↦ ⊥ := by
  ext v i; simp

@[simp, grind =] theorem brwPrefixConfig_idemp (n : ℕ) (ω : List ℕ → ℕ → WithBot ℝ) :
    brwPrefixConfig n (brwPrefixConfig n ω) = brwPrefixConfig n ω := by
  ext v i; by_cases hv : v.length < n <;> simp [hv]

@[fun_prop] theorem measurable_brwPrefixConfig (n : ℕ) : Measurable (brwPrefixConfig n) := by
  refine measurable_pi_iff.mpr fun v ↦ ?_
  by_cases hv : v.length < n
  · simpa [brwPrefixConfig_apply, hv] using measurable_pi_apply v
  · simp [brwPrefixConfig_apply, hv]

/-- Subtree shift of `brwPrefixConfig (n + 1) ω` at a child `[i]` equals `brwPrefixConfig n` of the
shifted configuration. -/
theorem brwShift_brwPrefixConfig_succ (n i : ℕ) (ω : List ℕ → ℕ → WithBot ℝ) :
    brwShift [i] (brwPrefixConfig (n + 1) ω) = brwPrefixConfig n (brwShift [i] ω) := by
  ext u k; simp [brwShift_apply, brwPrefixConfig_apply]

/-- Cumulative positions at depth $\le n$ are preserved by
`PaperLib.ProbabilityTheory.brwPrefixConfig n`. -/
theorem brwPos_brwPrefixConfig_of_length_le {n : ℕ} (ω : List ℕ → ℕ → WithBot ℝ) {u : List ℕ}
    (hu : u.length ≤ n) : brwPos (brwPrefixConfig n ω) u = brwPos ω u := by
  induction u generalizing n ω with
  | nil => simp
  | cons i v ih =>
    cases n with
    | zero => simp at hu
    | succ m =>
      have hv : v.length ≤ m := by simpa using hu
      rw [brwPos_cons, brwPos_cons, brwPrefixConfig_apply, brwShift_brwPrefixConfig_succ,
        ih (brwShift [i] ω) hv]
      simp

/-- Generation-$k$ counting measures for $k \le n$ are preserved by `brwPrefixConfig n`. -/
theorem brwCountMeasure_brwPrefixConfig_of_le (ω : List ℕ → ℕ → WithBot ℝ) {k n : ℕ} (hk : k ≤ n) :
    brwCountMeasure (brwPrefixConfig n ω) k = brwCountMeasure ω k := by
  refine Measure.ext fun A hA ↦ ?_
  rw [brwCountMeasure_apply _ k hA, brwCountMeasure_apply _ k hA]
  refine tsum_congr fun u ↦ ?_
  rw [brwPos_brwPrefixConfig_of_length_le ω (by simpa using hk)]

/-- Maximal displacements at generations $k \le n$ are preserved by `brwPrefixConfig n`. -/
theorem brwMax_brwPrefixConfig_of_le (ω : List ℕ → ℕ → WithBot ℝ) {k n : ℕ} (hk : k ≤ n) :
    brwMax (brwPrefixConfig n ω) k = brwMax ω k := by
  rw [brwMax_def, brwMax_def]
  refine iSup_congr fun u ↦ ?_
  rw [brwPos_brwPrefixConfig_of_length_le ω (by simpa using hk)]

/-- Additive martingale $W_n^\theta(\omega) = \widehat{\Lambda}_\mu(\theta)^{-n}
\int_{\mathbb{R}} e^{\theta x}\,\mathrm{d}Z_n(\omega)(x)$ in $[0, \infty]$. -/
def brwAdditiveMartingale (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) (n : ℕ)
    (ω : List ℕ → ℕ → WithBot ℝ) : ℝ≥0∞ :=
  ((brwLaplace μ θ) ^ n)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwAdditiveMartingale`. -/
theorem brwAdditiveMartingale_def (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) (n : ℕ)
    (ω : List ℕ → ℕ → WithBot ℝ) :
    brwAdditiveMartingale μ θ n ω =
      ((brwLaplace μ θ) ^ n)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n) :=
  by rfl

@[fun_prop] theorem measurable_brwAdditiveMartingale (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ)
    (n : ℕ) : Measurable (brwAdditiveMartingale μ θ n) :=
  Measurable.const_mul
    ((Measure.measurable_lintegral ((measurable_const_mul θ).exp.ennreal_ofReal)).comp
      (measurable_brwCountMeasure n)) _

@[simp, grind =] theorem brwAdditiveMartingale_zero (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ)
    (ω : List ℕ → ℕ → WithBot ℝ) : brwAdditiveMartingale μ θ 0 ω = 1 := by
  simp [brwAdditiveMartingale_def, brwCountMeasure_zero]

/-- For $k \le n$, `brwAdditiveMartingale μ θ k` depends only on `brwPrefixConfig n ω`. -/
theorem brwAdditiveMartingale_brwPrefixConfig_of_le (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ)
    {k n : ℕ} (hk : k ≤ n) (ω : List ℕ → ℕ → WithBot ℝ) :
    brwAdditiveMartingale μ θ k (brwPrefixConfig n ω) = brwAdditiveMartingale μ θ k ω := by
  rw [brwAdditiveMartingale_def, brwAdditiveMartingale_def,
    brwCountMeasure_brwPrefixConfig_of_le ω hk]

private lemma inv_pow_succ_ennreal (a : ℝ≥0∞) (n : ℕ) :
    (a ^ (n + 1))⁻¹ = a⁻¹ * (a ^ n)⁻¹ := by
  rw [pow_succ']
  refine ENNReal.mul_inv ?_ ?_
  · by_cases ha : a = 0
    · right; subst ha; cases n <;> simp
    · exact Or.inl ha
  · by_cases ha : a = ⊤
    · right; subst ha; cases n <;> simp
    · exact Or.inl ha

/-- Top-down branching recursion for `PaperLib.ProbabilityTheory.brwAdditiveMartingale`. -/
theorem brwAdditiveMartingale_succ (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) (n : ℕ)
    (ω : List ℕ → ℕ → WithBot ℝ) :
    brwAdditiveMartingale μ θ (n + 1) ω =
      (brwLaplace μ θ)⁻¹ * ∑' i : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) *
          brwAdditiveMartingale μ θ n (brwShift [i] ω)) (ω [] i) := by
  rw [brwAdditiveMartingale_def, inv_pow_succ_ennreal,
    lintegral_brwCountMeasure_succ ω n ((measurable_const_mul θ).exp.ennreal_ofReal),
    mul_assoc, ← ENNReal.tsum_mul_left]
  congr 1; refine tsum_congr fun i ↦ ?_
  cases ω [] i using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    simp only [WithBot.recBotCoe_coe, brwAdditiveMartingale_def]
    have hmul : (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (θ * (x + y)))) =
        fun y ↦ ENNReal.ofReal (Real.exp (θ * x)) * ENNReal.ofReal (Real.exp (θ * y)) := by
      ext y; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    rw [hmul, lintegral_const_mul _ ((measurable_const_mul θ).exp.ennreal_ofReal), mul_left_comm]

/-- Mean-one property of `PaperLib.ProbabilityTheory.brwAdditiveMartingale` when
$0 < \widehat{\Lambda}_\mu(\theta) < \infty$. -/
theorem lintegral_brwAdditiveMartingale_eq_one (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤)
    (n : ℕ) :
    ∫⁻ ω, brwAdditiveMartingale μ θ n ω ∂(brwMeasure μ) = 1 := by
  have hm : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
      ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwCountMeasure ω n)) :=
    (Measure.measurable_lintegral ((measurable_const_mul θ).exp.ennreal_ofReal)).comp
      (measurable_brwCountMeasure n)
  simp_rw [brwAdditiveMartingale_def]
  rw [lintegral_const_mul _ hm, lintegral_exp_brwCountMeasure,
    ENNReal.inv_mul_cancel (pow_ne_zero n h0) (ENNReal.pow_ne_top htop)]

/-- One-step cylinder martingale identity for `PaperLib.ProbabilityTheory.brwAdditiveMartingale`
with respect
to the generation-$n$ prefix truncation `brwPrefixConfig n`. -/
theorem lintegral_mul_brwAdditiveMartingale_succ (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤)
    (n : ℕ) {G : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (brwPrefixConfig n ω) * brwAdditiveMartingale μ θ (n + 1) ω ∂(brwMeasure μ) =
      ∫⁻ ω, G (brwPrefixConfig n ω) * brwAdditiveMartingale μ θ n ω ∂(brwMeasure μ) := by
  let S : Set (List ℕ) := {v : List ℕ | v.length < n}
  let extS : (S → ℕ → WithBot ℝ) → List ℕ → ℕ → WithBot ℝ :=
    fun f v ↦ if hv : v.length < n then f ⟨v, hv⟩ else fun _ ↦ ⊥
  have hextS_meas : Measurable extS := by
    refine measurable_pi_iff.mpr fun v ↦ ?_
    by_cases hv : v.length < n
    · simpa [extS, hv] using measurable_pi_apply (⟨v, hv⟩ : S)
    · simp [extS, hv]
  have hextS_eq : ∀ ω : List ℕ → ℕ → WithBot ℝ, extS (S.domRestrict ω) = brwPrefixConfig n ω :=
    fun ω ↦ by ext v i; by_cases hv : v.length < n <;> simp [extS, hv]
  let phi : (ℕ → WithBot ℝ) → ℝ≥0∞ :=
    fun z ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂(brwOffspringMeasure z)
  have hphi_meas : Measurable phi :=
    (Measure.measurable_lintegral ((measurable_const_mul θ).exp.ennreal_ofReal)).comp
      measurable_brwOffspringMeasure
  have hphi_int : ∫⁻ z, phi z ∂μ = brwLaplace μ θ := by
    rw [brwLaplace_def, lintegral_brwIntensity μ ((measurable_const_mul θ).exp.ennreal_ofReal)]
  have hexpand : ∀ ω : List ℕ → ℕ → WithBot ℝ,
      G (brwPrefixConfig n ω) * brwAdditiveMartingale μ θ (n + 1) ω =
        ∑' u : Fin n → ℕ, (G (brwPrefixConfig n ω) *
          WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
            (fun x ↦ ((brwLaplace μ θ) ^ (n + 1))⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
            (brwPos ω (List.ofFn u))) * phi (ω (List.ofFn u)) := fun ω ↦ by
    rw [brwAdditiveMartingale_def, brwCountMeasure_add ω n 1, lintegral_sum_measure,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
    | bot => simp
    | coe x =>
      simp only [WithBot.recBotCoe_coe, brwCountMeasure_one, brwShift_apply, List.append_nil,
        lintegral_map ((measurable_const_mul θ).exp.ennreal_ofReal) (measurable_const_add x)]
      have hmul : (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (θ * (x + y)))) =
          fun y ↦ ENNReal.ofReal (Real.exp (θ * x)) * ENNReal.ofReal (Real.exp (θ * y)) := by
        ext y; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
      rw [hmul, lintegral_const_mul _ ((measurable_const_mul θ).exp.ennreal_ofReal)]
      change G (brwPrefixConfig n ω) * (((brwLaplace μ θ) ^ (n + 1))⁻¹ *
        (ENNReal.ofReal (Real.exp (θ * x)) * phi (ω (List.ofFn u)))) = _
      ring
  have hterm_meas : ∀ u : Fin n → ℕ, Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
      (G (brwPrefixConfig n ω) * WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ((brwLaplace μ θ) ^ (n + 1))⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
        (brwPos ω (List.ofFn u))) * phi (ω (List.ofFn u))) := fun u ↦
    ((hG.comp (measurable_brwPrefixConfig n)).mul
      ((WithBot.measurable_recBotCoe (Measurable.const_mul
        ((measurable_const_mul θ).exp.ennreal_ofReal) _)).comp
        (measurable_brwPos (List.ofFn u)))).mul
      (hphi_meas.comp (measurable_pi_apply (List.ofFn u)))
  simp_rw [hexpand]
  rw [lintegral_tsum fun u ↦ (hterm_meas u).aemeasurable]
  have hterm_eq : ∀ u : Fin n → ℕ,
      ∫⁻ ω, (G (brwPrefixConfig n ω) * WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ((brwLaplace μ θ) ^ (n + 1))⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u))) * phi (ω (List.ofFn u)) ∂(brwMeasure μ) =
        ∫⁻ ω, G (brwPrefixConfig n ω) * WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u)) ∂(brwMeasure μ) := fun u ↦ by
    let T : Set (List ℕ) := {List.ofFn u}
    let t₀ : T := ⟨List.ofFn u, Set.mem_singleton _⟩
    have hdisj : Disjoint S T := Set.disjoint_singleton_right.mpr (by simp [S])
    let A : (S → ℕ → WithBot ℝ) → ℝ≥0∞ := fun f ↦ G (extS f) *
      WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ((brwLaplace μ θ) ^ (n + 1))⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
        (brwPos (extS f) (List.ofFn u))
    let B : (T → ℕ → WithBot ℝ) → ℝ≥0∞ := fun g ↦ phi (g t₀)
    have hA_meas : Measurable A := (hG.comp hextS_meas).mul
      ((WithBot.measurable_recBotCoe (Measurable.const_mul
        ((measurable_const_mul θ).exp.ennreal_ofReal) _)).comp
        ((measurable_brwPos (List.ofFn u)).comp hextS_meas))
    have hB_meas : Measurable B := hphi_meas.comp (measurable_pi_apply t₀)
    have hAB_eq : ∀ ω : List ℕ → ℕ → WithBot ℝ,
        (G (brwPrefixConfig n ω) * WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ((brwLaplace μ θ) ^ (n + 1))⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u))) * phi (ω (List.ofFn u)) =
          A (S.domRestrict ω) * B (T.domRestrict ω) := fun ω ↦ by
      simp only [A, B, t₀, hextS_eq, Set.domRestrict_apply]
      rw [brwPos_brwPrefixConfig_of_length_le ω (by simp)]
    have hpair_meas : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
        (S.domRestrict ω, T.domRestrict ω)) :=
      (Set.measurable_restrict S).prodMk (Set.measurable_restrict T)
    have hprod_meas : Measurable (fun p : (S → ℕ → WithBot ℝ) × (T → ℕ → WithBot ℝ) ↦
        A p.1 * B p.2) := (hA_meas.comp measurable_fst).mul (hB_meas.comp measurable_snd)
    simp_rw [hAB_eq]
    rw [← lintegral_map hprod_meas hpair_meas]
    have hmap_prod : (brwMeasure μ).map
        (fun ω : List ℕ → ℕ → WithBot ℝ ↦ (S.domRestrict ω, T.domRestrict ω)) =
        (Measure.infinitePi fun _ : S ↦ μ).prod (Measure.infinitePi fun _ : T ↦ μ) := by
      rw [brwMeasure_def]
      exact TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ : List ℕ ↦ μ) hdisj
    rw [hmap_prod, lintegral_prod_mul hA_meas.aemeasurable hB_meas.aemeasurable]
    have hB_int : ∫⁻ g, B g ∂(Measure.infinitePi fun _ : T ↦ μ) = brwLaplace μ θ := by
      have heval := measurePreserving_eval_infinitePi (fun _ : T ↦ μ) t₀
      change ∫⁻ g, phi (Function.eval t₀ g) ∂(Measure.infinitePi fun _ : T ↦ μ) = brwLaplace μ θ
      rw [← lintegral_map hphi_meas heval.measurable, heval.map_eq, hphi_int]
    have hA_int : ∫⁻ f, A f ∂(Measure.infinitePi fun _ : S ↦ μ) =
        ∫⁻ ω, A (S.domRestrict ω) ∂(brwMeasure μ) := by
      rw [brwMeasure_def,
        ← Measure.infinitePi_map_restrict' (μ := fun _ : List ℕ ↦ μ) (I := S),
        lintegral_map hA_meas (Set.measurable_restrict S)]
    have hA_dom_meas : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ A (S.domRestrict ω)) :=
      hA_meas.comp (Set.measurable_restrict S)
    rw [hB_int, hA_int, ← lintegral_mul_const _ hA_dom_meas]
    refine lintegral_congr fun ω ↦ ?_
    simp only [A, hextS_eq]
    rw [brwPos_brwPrefixConfig_of_length_le ω (by simp)]
    cases brwPos ω (List.ofFn u) using WithBot.recBotCoe with
    | bot => simp
    | coe x =>
      simp only [WithBot.recBotCoe_coe, inv_pow_succ_ennreal]
      calc G (brwPrefixConfig n ω) * ((brwLaplace μ θ)⁻¹ * ((brwLaplace μ θ) ^ n)⁻¹ *
            ENNReal.ofReal (Real.exp (θ * x))) * brwLaplace μ θ
        _ = G (brwPrefixConfig n ω) * ((((brwLaplace μ θ)⁻¹ * brwLaplace μ θ) *
              ((brwLaplace μ θ) ^ n)⁻¹) * ENNReal.ofReal (Real.exp (θ * x))) := by ring
        _ = G (brwPrefixConfig n ω) * (((brwLaplace μ θ) ^ n)⁻¹ *
              ENNReal.ofReal (Real.exp (θ * x))) := by
            rw [ENNReal.inv_mul_cancel h0 htop, one_mul]
  simp_rw [hterm_eq]
  have hrhs_meas : ∀ u : Fin n → ℕ, Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
      G (brwPrefixConfig n ω) * WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
        (brwPos ω (List.ofFn u))) := fun u ↦
    (hG.comp (measurable_brwPrefixConfig n)).mul
      ((WithBot.measurable_recBotCoe (Measurable.const_mul
        ((measurable_const_mul θ).exp.ennreal_ofReal) _)).comp (measurable_brwPos (List.ofFn u)))
  rw [← lintegral_tsum fun u ↦ (hrhs_meas u).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [brwAdditiveMartingale_def, lintegral_brwCountMeasure, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u ↦ ?_
  cases brwPos ω (List.ofFn u) using WithBot.recBotCoe <;> simp

/-- Multi-step cylinder martingale identity for
`PaperLib.ProbabilityTheory.brwAdditiveMartingale`. -/
theorem lintegral_mul_brwAdditiveMartingale_of_le (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤)
    {m n : ℕ} (hmn : m ≤ n) {G : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (brwPrefixConfig m ω) * brwAdditiveMartingale μ θ n ω ∂(brwMeasure μ) =
      ∫⁻ ω, G (brwPrefixConfig m ω) * brwAdditiveMartingale μ θ m ω ∂(brwMeasure μ) := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hcomp : ∀ ω : List ℕ → ℕ → WithBot ℝ,
        brwPrefixConfig m (brwPrefixConfig k ω) = brwPrefixConfig m ω := fun ω ↦ by
      ext v i
      by_cases hvm : v.length < m
      · have hvk : v.length < k := lt_of_lt_of_le hvm hmk
        simp [hvm, hvk]
      · simp [hvm]
    have hstep := lintegral_mul_brwAdditiveMartingale_succ μ h0 htop k
      (G := G ∘ brwPrefixConfig m) (hG.comp (measurable_brwPrefixConfig m))
    simp_rw [Function.comp_apply, hcomp] at hstep
    exact hstep.trans ih

/-- Size-biased BRW measure $\mathrm{d}\mathbb{P}_{\mu, \theta, n} = W_n^\theta\,\mathrm{d}
\mathbb{P}_\mu$ at horizon $n$. -/
def brwSizeBiasedMeasure (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) (n : ℕ) :
    Measure (List ℕ → ℕ → WithBot ℝ) :=
  (brwMeasure μ).withDensity (brwAdditiveMartingale μ θ n)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSizeBiasedMeasure`. -/
theorem brwSizeBiasedMeasure_def (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) (n : ℕ) :
    brwSizeBiasedMeasure μ θ n = (brwMeasure μ).withDensity (brwAdditiveMartingale μ θ n) := by rfl

/-- When $0 < \widehat{\Lambda}_\mu(\theta) < \infty$, `brwSizeBiasedMeasure μ θ n` is a
probability measure. -/
theorem isProbabilityMeasure_brwSizeBiasedMeasure {μ : Measure (ℕ → WithBot ℝ)}
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤)
    (n : ℕ) : IsProbabilityMeasure (brwSizeBiasedMeasure μ θ n) where
  measure_univ := by
    rw [brwSizeBiasedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_brwAdditiveMartingale_eq_one μ h0 htop n]

/-- Lebesgue integration against `PaperLib.ProbabilityTheory.brwSizeBiasedMeasure`. -/
theorem lintegral_brwSizeBiasedMeasure (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) (n : ℕ)
    {F : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(brwSizeBiasedMeasure μ θ n) =
      ∫⁻ ω, brwAdditiveMartingale μ θ n ω * F ω ∂(brwMeasure μ) := by
  rw [brwSizeBiasedMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_brwAdditiveMartingale μ θ n) hF]
  rfl

/-- Projective consistency of `PaperLib.ProbabilityTheory.brwSizeBiasedMeasure` along prefix
truncations. -/
theorem brwSizeBiasedMeasure_map_brwPrefixConfig_of_le (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤)
    {m n : ℕ} (hmn : m ≤ n) :
    (brwSizeBiasedMeasure μ θ n).map (brwPrefixConfig m) =
      (brwSizeBiasedMeasure μ θ m).map (brwPrefixConfig m) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_brwPrefixConfig m) hA,
    Measure.map_apply (measurable_brwPrefixConfig m) hA,
    ← lintegral_indicator_one (measurable_brwPrefixConfig m hA),
    ← lintegral_indicator_one (measurable_brwPrefixConfig m hA),
    lintegral_brwSizeBiasedMeasure _ _ _
      (measurable_one.indicator (measurable_brwPrefixConfig m hA)),
    lintegral_brwSizeBiasedMeasure _ _ _
      (measurable_one.indicator (measurable_brwPrefixConfig m hA))]
  have hind : ∀ ω : List ℕ → ℕ → WithBot ℝ,
      (brwPrefixConfig m ⁻¹' A).indicator (1 : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞) ω =
        A.indicator (1 : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞) (brwPrefixConfig m ω) :=
    fun ω ↦ by by_cases h : brwPrefixConfig m ω ∈ A <;> simp [h]
  simp_rw [hind, mul_comm (brwAdditiveMartingale μ θ _ _)]
  exact lintegral_mul_brwAdditiveMartingale_of_le μ h0 htop hmn (measurable_one.indicator hA)

end MartingaleAndSizeBiased

/-! ### 2. Spine-biased step law -/

section SpineStepLaw

private lemma measurable_eval_prod_nat :
    Measurable (fun p : (ℕ → WithBot ℝ) × ℕ ↦ p.1 p.2) := by
  intro s hs
  have hpre : (fun p : (ℕ → WithBot ℝ) × ℕ ↦ p.1 p.2) ⁻¹' s =
      ⋃ k : ℕ, ((fun z : ℕ → WithBot ℝ ↦ z k) ⁻¹' s) ×ˢ {k} := by
    ext ⟨z, k⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    ((measurable_pi_apply k) hs).prod (measurableSet_singleton k)

private lemma measurable_unbotD_zero : Measurable (WithBot.unbotD (0 : ℝ)) :=
  WithBot.measurable_iff.mpr measurable_id

/-- Spine-biased step law $(\widehat{\mathcal{L}}, \xi)$ on $(\mathbb{N} \to \widehat{\mathbb{R}})
\times \mathbb{N}$ at parameter $\theta$. -/
def brwSpineStepLaw (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) : Measure ((ℕ → WithBot ℝ) × ℕ) :=
  Measure.sum fun k : ℕ ↦ (brwLaplace μ θ)⁻¹ •
    ((μ.withDensity fun z ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
      (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (z k)).map (fun z ↦ (z, k)))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpineStepLaw`. -/
theorem brwSpineStepLaw_def (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    brwSpineStepLaw μ θ = Measure.sum fun k : ℕ ↦ (brwLaplace μ θ)⁻¹ •
      ((μ.withDensity fun z ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (z k)).map (fun z ↦ (z, k))) := by rfl

/-- Lebesgue integration against `PaperLib.ProbabilityTheory.brwSpineStepLaw`. -/
theorem lintegral_brwSpineStepLaw (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ)
    {F : (ℕ → WithBot ℝ) × ℕ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(brwSpineStepLaw μ θ) =
      (brwLaplace μ θ)⁻¹ * ∫⁻ z, ∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * F (z, k)) (z k) ∂μ := by
  have hm_pair : ∀ k : ℕ, Measurable (fun z : ℕ → WithBot ℝ ↦ (z, k)) := fun _ ↦
    measurable_id.prodMk measurable_const
  have hm_wt : ∀ k : ℕ, Measurable (fun z : ℕ → WithBot ℝ ↦
      WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (z k)) := fun k ↦
    (WithBot.measurable_recBotCoe ((measurable_const_mul θ).exp.ennreal_ofReal)).comp
      (measurable_pi_apply k)
  have hm_term : ∀ k : ℕ, Measurable (fun z : ℕ → WithBot ℝ ↦
      WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * F (z, k)) (z k)) := fun k ↦ by
    have heq : (fun z : ℕ → WithBot ℝ ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * F (z, k)) (z k)) =
        fun z ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (z k) * F (z, k) := by
      ext z; cases z k using WithBot.recBotCoe <;> simp
    rw [heq]; exact (hm_wt k).mul (hF.comp (hm_pair k))
  rw [brwSpineStepLaw_def, lintegral_sum_measure]
  have hterm : ∀ k : ℕ, ∫⁻ p, F p ∂((brwLaplace μ θ)⁻¹ •
      ((μ.withDensity fun z ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (z k)).map (fun z ↦ (z, k)))) =
      (brwLaplace μ θ)⁻¹ * ∫⁻ z, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * F (z, k)) (z k) ∂μ := fun k ↦ by
    have hm_Fk : Measurable (fun z : ℕ → WithBot ℝ ↦ F (z, k)) := hF.comp (hm_pair k)
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF (hm_pair k),
      lintegral_withDensity_eq_lintegral_mul _ (hm_wt k) hm_Fk]
    congr 1; refine lintegral_congr fun z ↦ ?_
    dsimp only [Pi.mul_apply]
    cases z k using WithBot.recBotCoe <;> simp
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun k ↦ (hm_term k).aemeasurable]

/-- When $0 < \widehat{\Lambda}_\mu(\theta) < \infty$, `brwSpineStepLaw μ θ` is a probability
measure on $(\mathbb{N} \to \widehat{\mathbb{R}}) \times \mathbb{N}$. -/
theorem isProbabilityMeasure_brwSpineStepLaw {μ : Measure (ℕ → WithBot ℝ)} {θ : ℝ}
    (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) :
    IsProbabilityMeasure (brwSpineStepLaw μ θ) where
  measure_univ := by
    rw [← lintegral_one, lintegral_brwSpineStepLaw μ θ measurable_const]
    simp only [mul_one]
    rw [← brwLaplace_eq_lintegral, ENNReal.inv_mul_cancel h0 htop]

/-- The selected spine child is almost surely alive under
`PaperLib.ProbabilityTheory.brwSpineStepLaw`. -/
theorem ae_brwSpineStepLaw_ne_bot (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    ∀ᵐ p ∂(brwSpineStepLaw μ θ), p.1 p.2 ≠ ⊥ := by
  let S : Set ((ℕ → WithBot ℝ) × ℕ) := {p | p.1 p.2 = ⊥}
  have hS : MeasurableSet S := measurable_eval_prod_nat WithBot.measurableSet_bot
  have hS_eq : {p : (ℕ → WithBot ℝ) × ℕ | ¬ p.1 p.2 ≠ ⊥} = S := by ext p; simp [S]
  rw [ae_iff, hS_eq, ← lintegral_indicator_one hS,
    lintegral_brwSpineStepLaw μ θ (measurable_one.indicator hS)]
  have hzero : ∀ z : ℕ → WithBot ℝ, (∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
      (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) *
        S.indicator (1 : ((ℕ → WithBot ℝ) × ℕ) → ℝ≥0∞) (z, k)) (z k)) = 0 := fun z ↦
    tsum_eq_zero_iff.mpr fun k ↦ by
      cases hzk : z k using WithBot.recBotCoe with
      | bot => simp
      | coe x => simp [S, hzk]
  simp [hzero]

/-- The displacement of the selected spine child under
`PaperLib.ProbabilityTheory.brwSpineStepLaw` has law
`PaperLib.ProbabilityTheory.brwTiltedStepLaw`. -/
theorem brwSpineStepLaw_map_step (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    (brwSpineStepLaw μ θ).map (fun p ↦ WithBot.unbotD 0 (p.1 p.2)) = brwTiltedStepLaw μ θ := by
  have hm : Measurable (fun p : (ℕ → WithBot ℝ) × ℕ ↦ WithBot.unbotD 0 (p.1 p.2)) :=
    measurable_unbotD_zero.comp measurable_eval_prod_nat
  refine Measure.ext fun A hA ↦ ?_
  have hm_int : Measurable
      (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (θ * x)) * A.indicator (1 : ℝ → ℝ≥0∞) x) :=
    ((measurable_const_mul θ).exp.ennreal_ofReal).mul (measurable_one.indicator hA)
  rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA),
    lintegral_brwSpineStepLaw μ θ (measurable_one.indicator (hm hA)),
    ← lintegral_indicator_one hA, lintegral_brwTiltedStepLaw μ θ (measurable_one.indicator hA),
    lintegral_brwIntensity μ hm_int]
  congr 1; refine lintegral_congr fun z ↦ ?_
  rw [lintegral_brwOffspringMeasure]
  refine tsum_congr fun k ↦ ?_
  cases hzk : z k using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    simp only [WithBot.recBotCoe_coe]
    by_cases hx : x ∈ A <;> simp [hzk, hx]

/-- When $\widehat{\Lambda}_\mu(\theta) < \infty$, the spine offspring exponential sum is almost
surely finite under `PaperLib.ProbabilityTheory.brwSpineStepLaw`. -/
theorem ae_brwSpineStepLaw_sum_exp_lt_top {μ : Measure (ℕ → WithBot ℝ)} {θ : ℝ}
    (htop : brwLaplace μ θ ≠ ⊤) :
    ∀ᵐ p ∂(brwSpineStepLaw μ θ),
      (∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (p.1 k)) < ⊤ := by
  let W : (ℕ → WithBot ℝ) → ℝ≥0∞ := fun z ↦
    ∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
      (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (z k)
  have hW_meas : Measurable W := Measurable.tsum fun k ↦
    (WithBot.measurable_recBotCoe ((measurable_const_mul θ).exp.ennreal_ofReal)).comp
      (measurable_pi_apply k)
  have hW_ae : ∀ᵐ z ∂μ, W z < ⊤ := ae_lt_top hW_meas (by rwa [← brwLaplace_eq_lintegral])
  let E : Set ((ℕ → WithBot ℝ) × ℕ) := {p | ¬ W p.1 < ⊤}
  have hE : MeasurableSet E := (hW_meas.comp measurable_fst) (measurableSet_lt measurable_id
    measurable_const).compl
  have hE_eq : {p : (ℕ → WithBot ℝ) × ℕ | ¬ W p.1 < ⊤} = E := rfl
  rw [ae_iff, hE_eq, ← lintegral_indicator_one hE,
    lintegral_brwSpineStepLaw μ θ (measurable_one.indicator hE)]
  have hae_zero : (fun z : ℕ → WithBot ℝ ↦ ∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
      (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) *
        E.indicator (1 : ((ℕ → WithBot ℝ) × ℕ) → ℝ≥0∞) (z, k)) (z k)) =ᵐ[μ]
      fun _ ↦ (0 : ℝ≥0∞) :=
    hW_ae.mono fun z hz ↦ tsum_eq_zero_iff.mpr fun k ↦ by
      have hnot : (z, k) ∉ E := fun h ↦ h hz
      rw [Set.indicator_of_notMem hnot]
      cases z k using WithBot.recBotCoe <;> simp
  rw [lintegral_congr_ae hae_zero, lintegral_zero, mul_zero]

end SpineStepLaw

/-! ### 3. Canonical infinite-horizon spine spaces, spliced BRW, and spine walk -/

section SpineSpaces

/-- Canonical spine-plus-background product law
$(\nu_{\mu,\theta}^{\mathrm{spine}})^{\otimes \mathbb{N}} \otimes \mathbb{P}_\mu$. -/
def brwSpineProductLaw (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    Measure ((ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ brwSpineStepLaw μ θ).prod (brwMeasure μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpineProductLaw`. -/
theorem brwSpineProductLaw_def (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    brwSpineProductLaw μ θ =
      (Measure.infinitePi fun _ : ℕ ↦ brwSpineStepLaw μ θ).prod (brwMeasure μ) := by rfl

/-- When $0 < \widehat{\Lambda}_\mu(\theta) < \infty$, `brwSpineProductLaw μ θ` is a probability
measure. -/
theorem isProbabilityMeasure_brwSpineProductLaw {μ : Measure (ℕ → WithBot ℝ)}
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) :
    IsProbabilityMeasure (brwSpineProductLaw μ θ) := by
  have : IsProbabilityMeasure (brwSpineStepLaw μ θ) := isProbabilityMeasure_brwSpineStepLaw h0 htop
  rw [brwSpineProductLaw_def]; infer_instance

/-- Auxiliary spine-plus-side-trees product law
$(\nu_{\mu,\theta}^{\mathrm{spine}})^{\otimes \mathbb{N}} \otimes
(\mathbb{P}_\mu^{\otimes \mathbb{N}})^{\otimes \mathbb{N}}$ supporting independent off-spine
subtrees at every spine generation and sibling index. -/
def brwSpineBranchLaw (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    Measure ((ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ brwSpineStepLaw μ θ).prod
    (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ brwMeasure μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpineBranchLaw`. -/
theorem brwSpineBranchLaw_def (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    brwSpineBranchLaw μ θ = (Measure.infinitePi fun _ : ℕ ↦ brwSpineStepLaw μ θ).prod
      (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ brwMeasure μ) := by rfl

/-- When $0 < \widehat{\Lambda}_\mu(\theta) < \infty$, `brwSpineBranchLaw μ θ` is a probability
measure. -/
theorem isProbabilityMeasure_brwSpineBranchLaw {μ : Measure (ℕ → WithBot ℝ)}
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) :
    IsProbabilityMeasure (brwSpineBranchLaw μ θ) := by
  have : IsProbabilityMeasure (brwSpineStepLaw μ θ) := isProbabilityMeasure_brwSpineStepLaw h0 htop
  rw [brwSpineBranchLaw_def]; infer_instance

/-- Spine vertex word `[w 0, ..., w (k - 1)]` of length $k$ along an infinite child sequence `w`. -/
def brwSpinePrefix (w : ℕ → ℕ) (k : ℕ) : List ℕ := List.ofFn (fun i : Fin k ↦ w i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpinePrefix`. -/
theorem brwSpinePrefix_def (w : ℕ → ℕ) (k : ℕ) :
    brwSpinePrefix w k = List.ofFn (fun i : Fin k ↦ w i) := by rfl

@[simp, grind =] theorem brwSpinePrefix_zero (w : ℕ → ℕ) : brwSpinePrefix w 0 = [] := by rfl

@[simp, grind =] theorem length_brwSpinePrefix (w : ℕ → ℕ) (k : ℕ) :
    (brwSpinePrefix w k).length = k := by
  simp [brwSpinePrefix_def]

/-- Right-append step for `PaperLib.ProbabilityTheory.brwSpinePrefix`. -/
theorem brwSpinePrefix_succ (w : ℕ → ℕ) (k : ℕ) :
    brwSpinePrefix w (k + 1) = brwSpinePrefix w k ++ [w k] := by
  rw [brwSpinePrefix_def, brwSpinePrefix_def, List.ofFn_succ']
  simp

/-- Head-cons step for `PaperLib.ProbabilityTheory.brwSpinePrefix`. -/
theorem brwSpinePrefix_succ_cons (w : ℕ → ℕ) (k : ℕ) :
    brwSpinePrefix w (k + 1) = w 0 :: brwSpinePrefix (fun j ↦ w (j + 1)) k := by
  rw [brwSpinePrefix_def, brwSpinePrefix_def, List.ofFn_succ]
  rfl

@[fun_prop] theorem measurable_brwSpinePrefix (k : ℕ) :
    Measurable (fun w : ℕ → ℕ ↦ brwSpinePrefix w k) :=
  TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)

/-- BRW configuration obtained by splicing the spine displacement tables `q.1` along the spine
prefixes `brwSpinePrefix (fun k ↦ (q.1 k).2)` into the background configuration `q.2`. -/
def brwSpineSplicedConfig
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) :
    List ℕ → ℕ → WithBot ℝ :=
  fun u ↦ if u = brwSpinePrefix (fun k ↦ (q.1 k).2) u.length then (q.1 u.length).1 else q.2 u

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpineSplicedConfig`. -/
theorem brwSpineSplicedConfig_def
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) :
    brwSpineSplicedConfig q = fun u ↦
      if u = brwSpinePrefix (fun k ↦ (q.1 k).2) u.length then (q.1 u.length).1 else q.2 u := by rfl

/-- Vertex evaluation of `PaperLib.ProbabilityTheory.brwSpineSplicedConfig`. -/
@[grind =] theorem brwSpineSplicedConfig_apply
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) (u : List ℕ) :
    brwSpineSplicedConfig q u =
      if u = brwSpinePrefix (fun k ↦ (q.1 k).2) u.length then (q.1 u.length).1 else q.2 u := by rfl

@[simp, grind =] theorem brwSpineSplicedConfig_spinePrefix
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) (k : ℕ) :
    brwSpineSplicedConfig q (brwSpinePrefix (fun j ↦ (q.1 j).2) k) = (q.1 k).1 := by
  simp [brwSpineSplicedConfig_apply]

@[fun_prop] theorem measurable_brwSpineSplicedConfig : Measurable brwSpineSplicedConfig := by
  refine measurable_pi_iff.mpr fun u ↦ ?_
  have hpref : Measurable (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) ↦
      brwSpinePrefix (fun k ↦ (q.1 k).2) u.length) :=
    (measurable_brwSpinePrefix u.length).comp (measurable_pi_iff.mpr fun k ↦
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst))
  have hset : MeasurableSet {q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) |
      u = brwSpinePrefix (fun k ↦ (q.1 k).2) u.length} := by
    have heq : {q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) |
        u = brwSpinePrefix (fun k ↦ (q.1 k).2) u.length} =
        (fun q ↦ brwSpinePrefix (fun k ↦ (q.1 k).2) u.length) ⁻¹' {u} := by
      ext q; simp [eq_comm]
    rw [heq]; exact hpref (measurableSet_singleton u)
  exact Measurable.ite hset
    (measurable_fst.comp ((measurable_pi_apply u.length).comp measurable_fst))
    ((measurable_pi_apply u).comp measurable_snd)

/-- Real-valued spine random walk $S_n = \sum_{k=0}^{n-1} b_k(w_k)$ along a spine sequence `q`. -/
def brwSpineWalk (q : ℕ → ((ℕ → WithBot ℝ) × ℕ)) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, WithBot.unbotD 0 ((q k).1 (q k).2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpineWalk`. -/
theorem brwSpineWalk_def (q : ℕ → ((ℕ → WithBot ℝ) × ℕ)) (n : ℕ) :
    brwSpineWalk q n = ∑ k ∈ Finset.range n, WithBot.unbotD 0 ((q k).1 (q k).2) := by rfl

@[simp, grind =] theorem brwSpineWalk_zero (q : ℕ → ((ℕ → WithBot ℝ) × ℕ)) :
    brwSpineWalk q 0 = 0 := by
  simp [brwSpineWalk_def]

/-- Step recursion for `PaperLib.ProbabilityTheory.brwSpineWalk`. -/
theorem brwSpineWalk_succ (q : ℕ → ((ℕ → WithBot ℝ) × ℕ)) (n : ℕ) :
    brwSpineWalk q (n + 1) = brwSpineWalk q n + WithBot.unbotD 0 ((q n).1 (q n).2) := by
  rw [brwSpineWalk_def, brwSpineWalk_def, Finset.sum_range_succ]

@[fun_prop] theorem measurable_brwSpineWalk (n : ℕ) :
    Measurable (fun q : ℕ → ((ℕ → WithBot ℝ) × ℕ) ↦ brwSpineWalk q n) := by
  simp_rw [brwSpineWalk_def]
  exact Finset.measurable_sum (Finset.range n) fun k _ ↦
    (measurable_unbotD_zero.comp measurable_eval_prod_nat).comp (measurable_pi_apply k)

/-- Deterministic identification of the generation-$n$ spine position in `brwSpineSplicedConfig`
with `brwSpineWalk` whenever the first $n$ spine steps are alive. -/
theorem brwPos_brwSpineSplicedConfig_spinePrefix_of_forall
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) {n : ℕ}
    (halive : ∀ k < n, (q.1 k).1 (q.1 k).2 ≠ ⊥) :
    brwPos (brwSpineSplicedConfig q) (brwSpinePrefix (fun k ↦ (q.1 k).2) n) =
      (brwSpineWalk q.1 n : WithBot ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [brwSpinePrefix_succ, brwPos_concat, ih (fun k hk ↦ halive k (Nat.lt_succ_of_lt hk)),
      brwSpineSplicedConfig_spinePrefix, brwSpineWalk_succ, WithBot.coe_add]
    congr 1
    cases h : (q.1 n).1 (q.1 n).2 using WithBot.recBotCoe with
    | bot => exact (halive n (Nat.lt_succ_self n) h).elim
    | coe x => simp

/-- Under `brwSpineProductLaw μ θ`, the spine vertex at every generation $n$ almost surely sits
at cumulative position `brwSpineWalk q.1 n`. -/
theorem ae_brwPos_brwSpineSplicedConfig_spinePrefix {μ : Measure (ℕ → WithBot ℝ)}
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) :
    ∀ᵐ q ∂(brwSpineProductLaw μ θ), ∀ n : ℕ,
      brwPos (brwSpineSplicedConfig q) (brwSpinePrefix (fun k ↦ (q.1 k).2) n) =
        (brwSpineWalk q.1 n : WithBot ℝ) := by
  have : IsProbabilityMeasure (brwSpineStepLaw μ θ) := isProbabilityMeasure_brwSpineStepLaw h0 htop
  have hae : ∀ᵐ q ∂(brwSpineProductLaw μ θ), ∀ k : ℕ, (q.1 k).1 (q.1 k).2 ≠ ⊥ := by
    rw [ae_all_iff]; intro k
    have hmp : MeasurePreserving
        (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) ↦ q.1 k)
        (brwSpineProductLaw μ θ) (brwSpineStepLaw μ θ) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ brwSpineStepLaw μ θ) k).comp
        (by rw [brwSpineProductLaw_def]; exact measurePreserving_fst)
    exact hmp.quasiMeasurePreserving.ae (ae_brwSpineStepLaw_ne_bot μ θ)
  exact hae.mono fun q hq n ↦ brwPos_brwSpineSplicedConfig_spinePrefix_of_forall q fun k _ ↦ hq k

/-- The infinite sequence of spine increments has law `(brwTiltedStepLaw μ θ)^{⊗ ℕ}` under
`(brwSpineStepLaw μ θ)^{⊗ ℕ}`. -/
theorem infinitePi_brwSpineStepLaw_map_steps {μ : Measure (ℕ → WithBot ℝ)} {θ : ℝ}
    (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) :
    (Measure.infinitePi fun _ : ℕ ↦ brwSpineStepLaw μ θ).map
        (fun q k ↦ WithBot.unbotD 0 ((q k).1 (q k).2)) =
      Measure.infinitePi fun _ : ℕ ↦ brwTiltedStepLaw μ θ := by
  have : IsProbabilityMeasure (brwSpineStepLaw μ θ) := isProbabilityMeasure_brwSpineStepLaw h0 htop
  have hstep : Measurable (fun p : (ℕ → WithBot ℝ) × ℕ ↦ WithBot.unbotD 0 (p.1 p.2)) :=
    measurable_unbotD_zero.comp measurable_eval_prod_nat
  rw [Measure.infinitePi_map_pi _ fun _ : ℕ ↦ hstep]
  simp_rw [brwSpineStepLaw_map_step]

/-- Under `brwSpineProductLaw μ θ`, the spine walk `brwSpineWalk q.1 n` has law
`(brwTiltedStepLaw μ θ).convolutionPower n`. -/
theorem brwSpineProductLaw_map_brwSpineWalk {μ : Measure (ℕ → WithBot ℝ)} [IsProbabilityMeasure μ]
    {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) (n : ℕ) :
    (brwSpineProductLaw μ θ).map (fun q ↦ brwSpineWalk q.1 n) =
      (brwTiltedStepLaw μ θ).convolutionPower n := by
  have : IsProbabilityMeasure (brwSpineStepLaw μ θ) := isProbabilityMeasure_brwSpineStepLaw h0 htop
  have : IsProbabilityMeasure (brwTiltedStepLaw μ θ) :=
    isProbabilityMeasure_brwTiltedStepLaw h0 htop
  have hfst : (brwSpineProductLaw μ θ).map Prod.fst =
      Measure.infinitePi fun _ : ℕ ↦ brwSpineStepLaw μ θ := by
    rw [brwSpineProductLaw_def]; exact measurePreserving_fst.map_eq
  have h1 : (brwSpineProductLaw μ θ).map (fun q ↦ brwSpineWalk q.1 n) =
      (Measure.infinitePi fun _ : ℕ ↦ brwSpineStepLaw μ θ).map (fun s ↦ brwSpineWalk s n) := by
    rw [← hfst, Measure.map_map (measurable_brwSpineWalk n) measurable_fst]; rfl
  have hm_steps : Measurable (fun s : ℕ → ((ℕ → WithBot ℝ) × ℕ) ↦
      fun k : ℕ ↦ WithBot.unbotD 0 ((s k).1 (s k).2)) :=
    measurable_pi_iff.mpr fun k ↦
      (measurable_unbotD_zero.comp measurable_eval_prod_nat).comp (measurable_pi_apply k)
  have hm_sum : Measurable (fun ξ : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, ξ k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have h2 : (Measure.infinitePi fun _ : ℕ ↦ brwSpineStepLaw μ θ).map
        (fun s ↦ brwSpineWalk s n) =
      (Measure.infinitePi fun _ : ℕ ↦ brwTiltedStepLaw μ θ).map
        (fun ξ : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, ξ k) := by
    rw [← infinitePi_brwSpineStepLaw_map_steps h0 htop, Measure.map_map hm_sum hm_steps]; rfl
  rw [h1, h2]
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ brwTiltedStepLaw μ θ)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw := hind.hasLaw_finset_sum_convolutionPower
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ brwTiltedStepLaw μ θ) k).hasLaw)
    (Finset.range n)
  simpa only [Finset.sum_fn, id_eq, Finset.card_range] using hlaw.map_eq

end SpineSpaces

end PaperLib.ProbabilityTheory
