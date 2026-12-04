module

public import PaperLib.Probability.JumpDirichletHeatKernel.GroundStateLower

/-!
# Ground-State Doob-Transformed Semigroup and Energy Comparison

This module defines the ground-state tilted Markov semigroup
$Q_t f(x) = e^{\lambda t}\,\varphi(x)^{-1}\int_D p_D(t, x, y)\,\varphi(y)\,f(y)\,dy$ and its
dyadic Dirichlet energy $\mathcal{E}_Q(f)$, establishes its Markov contractivity,
$L^1(\varphi^2)$-preservation, symmetry, semigroup identity, midpoint convexity and discrete
dissipation identity for $t \mapsto \int_D (Q_t f)^2\,\varphi^2$, and proves the ambient
Gaussian energy comparison bound.
-/

open MeasureTheory Metric Set Filter Topology PaperLib.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

public section TiltedSemigroup

variable {d : ℕ}

/-- Ground-state Doob $h$-transformed semigroup operator
$Q_t f(x) = e^{\lambda t}\varphi(x)^{-1}\int_D p_D(t,x,y)\varphi(y)f(y)\,dy$. -/
noncomputable def tiltedOp
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (eig t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  D.indicator
    (fun y ↦ Real.exp (eig * t) * (φ y)⁻¹ * ∫ z in D, pD D t y z * φ z * f z) x

/-- Single-scale discrete Dirichlet energy of the ground-state tilted semigroup $Q_t$. -/
noncomputable def tiltedEnergyStep
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (eig t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / t) * ((∫ x in D, f x ^ 2 * φ x ^ 2) -
    Real.exp (eig * t) * ∫ x in D, ∫ y in D, pD D t x y * (f x * φ x) * (f y * φ y))

/-- Dyadic Dirichlet energy $\mathcal{E}_Q(f) = \sup_{n\in\mathbb{N}} \mathcal{E}_{Q,2^{-n}}(f)$
in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def tiltedEnergy
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (eig : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (tiltedEnergyStep pD D φ eig (1 / (2 : ℝ) ^ n) f)

/-- Upper bound criterion for `tiltedEnergy`: if every dyadic step is bounded by $c$, then
`tiltedEnergy` is bounded by `ENNReal.ofReal c`. -/
theorem tiltedEnergy_le_of_forall
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {eig c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ n : ℕ, tiltedEnergyStep pD D φ eig (1 / (2 : ℝ) ^ n) f ≤ c) :
    tiltedEnergy pD D φ eig f ≤ ENNReal.ofReal c :=
  iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (h n)

private lemma tiltedOp_out
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {eig t : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ D) : tiltedOp pD D φ eig t f x = 0 := by
  dsimp only [tiltedOp]; exact Set.indicator_of_notMem hx _

/-- Evaluating `tiltedOp` on the zero function yields zero. -/
@[simp]
theorem tiltedOp_zero
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (eig t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tiltedOp pD D φ eig t 0 x = 0 := by
  by_cases hx : x ∈ D
  · simp [tiltedOp, Set.indicator_of_mem hx]
  · exact tiltedOp_out hx

/-- The single-scale tilted Dirichlet energy of the zero function is zero. -/
@[simp]
theorem tiltedEnergyStep_zero
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (eig t : ℝ) :
    tiltedEnergyStep pD D φ eig t 0 = 0 := by
  simp [tiltedEnergyStep]

/-- The dyadic tilted Dirichlet energy of the zero function is zero. -/
@[simp]
theorem tiltedEnergy_zero
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (eig : ℝ) :
    tiltedEnergy pD D φ eig 0 = 0 := by
  simp [tiltedEnergy]

/-- Evaluation of `tiltedOp` at an interior point $x \in D$. -/
theorem tiltedOp_mem
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {eig t : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) :
    tiltedOp pD D φ eig t f x =
      Real.exp (eig * t) * (φ x)⁻¹ * ∫ y in D, pD D t x y * φ y * f y := by
  dsimp only [tiltedOp]; exact Set.indicator_of_mem hx _

/-- Positive homogeneity of `tiltedOp` under scalar multiplication. -/
theorem tiltedOp_const_mul
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {eig t c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    tiltedOp pD D φ eig t (fun y ↦ c * f y) x = c * tiltedOp pD D φ eig t f x := by
  by_cases hx : x ∈ D
  · rw [tiltedOp_mem hx, tiltedOp_mem hx]
    have heq : (fun y ↦ pD D t x y * φ y * (c * f y)) =
        fun y ↦ c * (pD D t x y * φ y * f y) := by ext y; ring
    rw [heq, integral_const_mul]; ring
  · rw [tiltedOp_out hx, tiltedOp_out hx, mul_zero]

/-- Measurability of `tiltedOp pD D φ eig t f` for measurable $f$. -/
theorem tiltedOp_measurable {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig t : ℝ}
    (hφ_meas : Measurable φ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) :
    Measurable (tiltedOp pD D φ eig t f) := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hprod : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * φ xy.2 * f xy.2) :=
    ((hk.measurable.comp (measurable_const.prodMk measurable_id)).mul
      (hφ_meas.comp measurable_snd)).mul (hf_meas.comp measurable_snd)
  exact ((measurable_const.mul hφ_meas.inv).mul
    (hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).measurable).indicator
    hD_open.measurableSet

/-- Any measurable bounded function on a bounded measurable set $D$ is integrable on $D$. -/
theorem integrableOn_bounded_of_isBounded
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_bdd : Bornology.IsBounded D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hbd : ∀ x ∈ D, |f x| ≤ C) (hD_meas : MeasurableSet D) :
    IntegrableOn f D volume := by
  have hfin : volume D < ⊤ := hD_bdd.measure_lt_top
  refine (integrableOn_const (hs := hfin.ne) (C := C)).mono' hf_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hD_meas] with x hx
  exact hbd x hx

/-- Markov contractivity $0 \le Q_t f \le M$ for $0 \le f \le M$ on $D$. -/
theorem tiltedOp_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ}
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_nn : ∀ x ∈ D, 0 ≤ f x) (hf_le : ∀ x ∈ D, f x ≤ M) :
    ∀ x, 0 ≤ tiltedOp pD D φ eig t f x ∧ tiltedOp pD D φ eig t f x ≤ M := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  obtain ⟨M_t, hMt_pos, hMt_bd⟩ := hsys.exists_upperBound ht
  intro x
  by_cases hx : x ∈ D
  · rw [tiltedOp_mem hx]
    have hcoeff_nn : 0 ≤ Real.exp (eig * t) * (φ x)⁻¹ :=
      mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (hφ_pos x hx).le)
    have h1 : 0 ≤ ∫ y in D, pD D t x y * φ y * f y := by
      refine setIntegral_nonneg hD_open.measurableSet fun y hy ↦ ?_
      exact mul_nonneg (mul_nonneg (hk.nonneg ht x y) (hφ_pos y hy).le) (hf_nn y hy)
    have hint_lhs : IntegrableOn (fun y ↦ pD D t x y * φ y * f y) D volume := by
      have hm : Measurable (fun y ↦ pD D t x y * φ y * f y) :=
        ((hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          hφ_meas).mul hf_meas
      refine integrableOn_bounded_of_isBounded hD_bdd hm (C := M_t * M_φ * M) (fun y hy ↦ ?_)
        hD_open.measurableSet
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hk.nonneg ht x y) (hφ_pos y hy).le)
        (hf_nn y hy))]
      exact mul_le_mul
        (mul_le_mul ((hsys.killedFamily.le_ambient hD_open ht x y).trans (hMt_bd x y))
          (hMφ_bd y hy) (hφ_pos y hy).le hMt_pos.le)
        (hf_le y hy) (hf_nn y hy) (by positivity)
    have hint_rhs : IntegrableOn (fun y ↦ pD D t x y * φ y * M) D volume := by
      have hm : Measurable (fun y ↦ pD D t x y * φ y * M) :=
        ((hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          hφ_meas).mul measurable_const
      refine integrableOn_bounded_of_isBounded hD_bdd hm (C := M_t * M_φ * M) (fun y hy ↦ ?_)
        hD_open.measurableSet
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hk.nonneg ht x y) (hφ_pos y hy).le) hM)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ((hsys.killedFamily.le_ambient hD_open ht x y).trans (hMt_bd x y))
          (hMφ_bd y hy) (hφ_pos y hy).le hMt_pos.le) hM
    have h2 : (∫ y in D, pD D t x y * φ y * f y) ≤ Real.exp (-eig * t) * φ x * M := by
      calc ∫ y in D, pD D t x y * φ y * f y
          ≤ ∫ y in D, pD D t x y * φ y * M :=
            setIntegral_mono_on hint_lhs hint_rhs hD_open.measurableSet fun y hy ↦
              mul_le_mul_of_nonneg_left (hf_le y hy)
                (mul_nonneg (hk.nonneg ht x y) (hφ_pos y hy).le)
        _ = (∫ y in D, pD D t x y * φ y) * M := integral_mul_const _ _
        _ = Real.exp (-eig * t) * φ x * M := by rw [hφ_eigt t ht x hx]
    refine ⟨mul_nonneg hcoeff_nn h1, ?_⟩
    calc Real.exp (eig * t) * (φ x)⁻¹ * ∫ y in D, pD D t x y * φ y * f y
        ≤ Real.exp (eig * t) * (φ x)⁻¹ * (Real.exp (-eig * t) * φ x * M) :=
          mul_le_mul_of_nonneg_left h2 hcoeff_nn
      _ = (Real.exp (eig * t) * Real.exp (-(eig * t))) * ((φ x)⁻¹ * φ x) * M := by
          rw [neg_mul]; ring
      _ = M := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, inv_mul_cancel₀ (hφ_pos x hx).ne',
            one_mul, one_mul]
  · rw [tiltedOp_out hx]; exact ⟨le_rfl, hM⟩

private lemma ae_prod_restrict_mem {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_meas : MeasurableSet D) :
    ∀ᵐ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      ∂((volume.restrict D).prod (volume.restrict D)), xy.1 ∈ D ∧ xy.2 ∈ D := by
  have h1 := ae_restrict_mem hD_meas (μ := volume)
  rw [Measure.ae_prod_iff_ae_ae (hD_meas.prod hD_meas)]
  filter_upwards [h1] with x hx
  filter_upwards [h1] with y hy
  exact ⟨hx, hy⟩

private lemma prod_kernel_integrable {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t)
    {a b : EuclideanSpace ℝ (Fin d) → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b)
    {Ma Mb : ℝ} (hMa : 0 ≤ Ma) (_ : 0 ≤ Mb)
    (ha_bd : ∀ x ∈ D, |a x| ≤ Ma) (hb_bd : ∀ y ∈ D, |b y| ≤ Mb) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * a xy.1 * b xy.2) ((volume.restrict D).prod (volume.restrict D)) := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M_t, hMt_pos, hMt_bd⟩ := hsys.exists_upperBound ht
  have hfinD : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hmeas : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * a xy.1 * b xy.2) :=
    ((hk.measurable.comp (measurable_const.prodMk measurable_id)).mul
      (ha_meas.comp measurable_fst)).mul (hb_meas.comp measurable_snd)
  refine (integrable_const (M_t * Ma * Mb)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_prod_restrict_mem hD_open.measurableSet] with xy ⟨hx, hy⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk.nonneg ht xy.1 xy.2)]
  exact mul_le_mul
    (mul_le_mul ((hsys.killedFamily.le_ambient hD_open ht xy.1 xy.2).trans (hMt_bd xy.1 xy.2))
      (ha_bd xy.1 hx) (abs_nonneg _) hMt_pos.le)
    (hb_bd xy.2 hy) (abs_nonneg _) (by positivity)

/-- Preservation of the weighted integral $\int_D Q_t f\,\varphi^2 = \int_D f\,\varphi^2$. -/
theorem tiltedOp_l1_eq {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ}
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ D, |f x| ≤ M) :
    ∫ x in D, tiltedOp pD D φ eig t f x * φ x ^ 2 = ∫ x in D, f x * φ x ^ 2 := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  have hrewrite :
      (∫ x in D, tiltedOp pD D φ eig t f x * φ x ^ 2) =
        Real.exp (eig * t) * ∫ x in D, ∫ y in D, pD D t x y * φ x * (φ y * f y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_open.measurableSet fun x hx ↦ ?_
    have hne := (hφ_pos x hx).ne'
    calc tiltedOp pD D φ eig t f x * φ x ^ 2
        = Real.exp (eig * t) * (φ x)⁻¹ * (∫ y in D, pD D t x y * φ y * f y) * φ x ^ 2 := by
            rw [tiltedOp_mem hx]
      _ = Real.exp (eig * t) * (φ x * ∫ y in D, pD D t x y * φ y * f y) := by
            field_simp [hne]
      _ = Real.exp (eig * t) * ∫ y in D, pD D t x y * φ x * (φ y * f y) := by
            congr 1
            rw [← integral_const_mul]
            refine setIntegral_congr_fun hD_open.measurableSet fun y _ ↦ by ring
  rw [hrewrite]
  have hint_prod : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * φ xy.1 * (φ xy.2 * f xy.2))
      ((volume.restrict D).prod (volume.restrict D)) :=
    prod_kernel_integrable hsys hD_open hD_bdd ht hφ_meas
      (show Measurable (fun y ↦ φ y * f y) from hφ_meas.mul hf_meas)
      hMφ_pos.le (mul_nonneg hMφ_pos.le hM)
      (fun x hx ↦ by rw [abs_of_pos (hφ_pos x hx)]; exact hMφ_bd x hx)
      (fun y hy ↦ by
        rw [abs_mul, abs_of_pos (hφ_pos y hy)]
        exact mul_le_mul (hMφ_bd y hy) (hf_bd y hy) (abs_nonneg _) hMφ_pos.le)
  rw [integral_integral_swap hint_prod, ← integral_const_mul]
  refine setIntegral_congr_fun hD_open.measurableSet fun y hy ↦ ?_
  have hinner :
      (∫ x in D, pD D t x y * φ x * (φ y * f y)) =
        (∫ x in D, pD D t y x * φ x) * (φ y * f y) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ ?_
    rw [hk.symm ht x y]
  rw [hinner, hφ_eigt t ht y hy]
  calc Real.exp (eig * t) * (Real.exp (-eig * t) * φ y * (φ y * f y))
      = (Real.exp (eig * t) * Real.exp (-(eig * t))) * (f y * φ y ^ 2) := by
        rw [neg_mul]; ring
    _ = f y * φ y ^ 2 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma tiltedOp_inner_eq {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig t : ℝ}
    (hφ_pos : ∀ x ∈ D, 0 < φ x) (f h : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in D, tiltedOp pD D φ eig t f x * h x * φ x ^ 2) =
      Real.exp (eig * t) *
        ∫ x in D, ∫ y in D, pD D t x y * (h x * φ x) * (f y * φ y) := by
  have _ := hsys
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hD_open.measurableSet fun x hx ↦ ?_
  have hne := (hφ_pos x hx).ne'
  calc tiltedOp pD D φ eig t f x * h x * φ x ^ 2
      = Real.exp (eig * t) * (φ x)⁻¹ *
          (∫ y in D, pD D t x y * φ y * f y) * h x * φ x ^ 2 := by
          rw [tiltedOp_mem hx]
    _ = Real.exp (eig * t) * ((h x * φ x) * ∫ y in D, pD D t x y * φ y * f y) := by
          field_simp [hne]
    _ = Real.exp (eig * t) * ∫ y in D, pD D t x y * (h x * φ x) * (f y * φ y) := by
          congr 1
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hD_open.measurableSet fun y _ ↦ by ring

private lemma tiltedOp_symm {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ}
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    {t : ℝ} (ht : 0 < t)
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    {Mf Mh : ℝ} (hMf : 0 ≤ Mf) (hMh : 0 ≤ Mh)
    (hf_bd : ∀ x ∈ D, |f x| ≤ Mf) (hh_bd : ∀ x ∈ D, |h x| ≤ Mh) :
    (∫ x in D, tiltedOp pD D φ eig t f x * h x * φ x ^ 2) =
      ∫ x in D, f x * tiltedOp pD D φ eig t h x * φ x ^ 2 := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  have h1 := tiltedOp_inner_eq hsys hD_open (eig := eig) (t := t) hφ_pos f h
  have h2 := tiltedOp_inner_eq hsys hD_open (eig := eig) (t := t) hφ_pos h f
  have hcomm :
      (∫ x in D, f x * tiltedOp pD D φ eig t h x * φ x ^ 2) =
        ∫ x in D, tiltedOp pD D φ eig t h x * f x * φ x ^ 2 :=
    setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ by ring
  rw [h1, hcomm, h2]
  congr 1
  have hint_prod : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * (h xy.1 * φ xy.1) * (f xy.2 * φ xy.2))
      ((volume.restrict D).prod (volume.restrict D)) :=
    prod_kernel_integrable hsys hD_open hD_bdd ht
      (show Measurable (fun x ↦ h x * φ x) from hh_meas.mul hφ_meas)
      (show Measurable (fun y ↦ f y * φ y) from hf_meas.mul hφ_meas)
      (mul_nonneg hMh hMφ_pos.le) (mul_nonneg hMf hMφ_pos.le)
      (fun x hx ↦ by
        rw [abs_mul, abs_of_pos (hφ_pos x hx)]
        exact mul_le_mul (hh_bd x hx) (hMφ_bd x hx) (hφ_pos x hx).le hMh)
      (fun y hy ↦ by
        rw [abs_mul, abs_of_pos (hφ_pos y hy)]
        exact mul_le_mul (hf_bd y hy) (hMφ_bd y hy) (hφ_pos y hy).le hMf)
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun hD_open.measurableSet fun y _ ↦ ?_
  refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ ?_
  rw [hk.symm ht x y]; ring

private lemma tiltedOp_semigroup {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ}
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ D, |f x| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    tiltedOp pD D φ eig s (tiltedOp pD D φ eig t f) x = tiltedOp pD D φ eig (s + t) f x := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  obtain ⟨M_s, hMs_pos, hMs_bd⟩ := hsys.exists_upperBound hs
  by_cases hx : x ∈ D
  · rw [tiltedOp_mem hx, tiltedOp_mem hx]
    have hstep1 :
        (∫ y in D, pD D s x y * φ y * tiltedOp pD D φ eig t f y) =
          Real.exp (eig * t) *
            ∫ y in D, ∫ z in D, pD D t y z * pD D s x y * (φ z * f z) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hD_open.measurableSet fun y hy ↦ ?_
      have hne := (hφ_pos y hy).ne'
      calc pD D s x y * φ y * tiltedOp pD D φ eig t f y
          = pD D s x y * φ y *
              (Real.exp (eig * t) * (φ y)⁻¹ * ∫ z in D, pD D t y z * φ z * f z) := by
              rw [tiltedOp_mem hy]
        _ = Real.exp (eig * t) * (pD D s x y * ∫ z in D, pD D t y z * φ z * f z) := by
              field_simp [hne]
        _ = Real.exp (eig * t) * ∫ z in D, pD D t y z * pD D s x y * (φ z * f z) := by
              congr 1
              rw [← integral_const_mul]
              refine setIntegral_congr_fun hD_open.measurableSet fun z _ ↦ by ring
    have ha_meas : Measurable (fun y ↦ pD D s x y) :=
      hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hint_prod :
        Integrable (fun yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD D t yz.1 yz.2 * pD D s x yz.1 * (φ yz.2 * f yz.2))
        ((volume.restrict D).prod (volume.restrict D)) :=
      prod_kernel_integrable hsys hD_open hD_bdd ht ha_meas
        (show Measurable (fun z ↦ φ z * f z) from hφ_meas.mul hf_meas)
        hMs_pos.le (mul_nonneg hMφ_pos.le hM)
        (fun y _ ↦ by
          rw [abs_of_nonneg (hk.nonneg hs x y)]
          exact (hsys.killedFamily.le_ambient hD_open hs x y).trans (hMs_bd x y))
        (fun z hz ↦ by
          rw [abs_mul, abs_of_pos (hφ_pos z hz)]
          exact mul_le_mul (hMφ_bd z hz) (hf_bd z hz) (abs_nonneg _) hMφ_pos.le)
    rw [hstep1, integral_integral_swap hint_prod]
    have hswap :
        (∫ z in D, ∫ y in D, pD D t y z * pD D s x y * (φ z * f z)) =
          ∫ z in D, pD D (s + t) x z * φ z * f z := by
      refine setIntegral_congr_fun hD_open.measurableSet fun z _ ↦ ?_
      have hck : (∫ y in D, pD D t y z * pD D s x y * (φ z * f z)) =
          (∫ y in D, pD D s x y * pD D t y z) * (φ z * f z) := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun hD_open.measurableSet fun y _ ↦ by ring
      rw [hck, ← hk.chapmanKolmogorov hs ht x z]; ring
    rw [hswap, mul_add, Real.exp_add]; ring
  · rw [tiltedOp_out hx, tiltedOp_out hx]

private lemma tiltedEnergyStep_nonneg {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ}
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {t : ℝ} (ht : 0 < t) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    {M : ℝ} (hM : 0 ≤ M) (hu_bd : ∀ x ∈ D, |u x| ≤ M) :
    0 ≤ tiltedEnergyStep pD D φ eig t u := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  dsimp only [tiltedEnergyStep]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  have h1_int : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * (u xy.1 * φ xy.1) * (u xy.2 * φ xy.2))
      ((volume.restrict D).prod (volume.restrict D)) :=
    prod_kernel_integrable hsys hD_open hD_bdd ht
      (show Measurable (fun x ↦ u x * φ x) from hu_meas.mul hφ_meas)
      (show Measurable (fun y ↦ u y * φ y) from hu_meas.mul hφ_meas)
      (mul_nonneg hM hMφ_pos.le) (mul_nonneg hM hMφ_pos.le)
      (fun x hx ↦ by
        rw [abs_mul, abs_of_pos (hφ_pos x hx)]
        exact mul_le_mul (hu_bd x hx) (hMφ_bd x hx) (hφ_pos x hx).le hM)
      (fun y hy ↦ by
        rw [abs_mul, abs_of_pos (hφ_pos y hy)]
        exact mul_le_mul (hu_bd y hy) (hMφ_bd y hy) (hφ_pos y hy).le hM)
  have h2_int : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * (u xy.1 ^ 2 * φ xy.1) * φ xy.2)
      ((volume.restrict D).prod (volume.restrict D)) :=
    prod_kernel_integrable hsys hD_open hD_bdd ht
      (show Measurable (fun x ↦ u x ^ 2 * φ x) from (hu_meas.pow_const 2).mul hφ_meas) hφ_meas
      (mul_nonneg (sq_nonneg M) hMφ_pos.le) hMφ_pos.le
      (fun x hx ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (hφ_pos x hx)]
        exact mul_le_mul
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bd x hx) 2)
          (hMφ_bd x hx) (hφ_pos x hx).le (sq_nonneg M))
      (fun y hy ↦ by rw [abs_of_pos (hφ_pos y hy)]; exact hMφ_bd y hy)
  have h3_int : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * φ xy.1 * (u xy.2 ^ 2 * φ xy.2))
      ((volume.restrict D).prod (volume.restrict D)) :=
    prod_kernel_integrable hsys hD_open hD_bdd ht
      hφ_meas (show Measurable (fun y ↦ u y ^ 2 * φ y) from (hu_meas.pow_const 2).mul hφ_meas)
      hMφ_pos.le (mul_nonneg (sq_nonneg M) hMφ_pos.le)
      (fun x hx ↦ by rw [abs_of_pos (hφ_pos x hx)]; exact hMφ_bd x hx)
      (fun y hy ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (hφ_pos y hy)]
        exact mul_le_mul
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bd y hy) 2)
          (hMφ_bd y hy) (hφ_pos y hy).le (sq_nonneg M))
  have hterm2 :
      (∫ x in D, ∫ y in D, pD D t x y * (u x ^ 2 * φ x) * φ y) =
        Real.exp (-eig * t) * ∫ x in D, u x ^ 2 * φ x ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hD_open.measurableSet fun x hx ↦ ?_
    have hinner :
        (∫ y in D, pD D t x y * (u x ^ 2 * φ x) * φ y) =
          (u x ^ 2 * φ x) * ∫ y in D, pD D t x y * φ y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hD_open.measurableSet fun y _ ↦ by ring
    rw [hinner, hφ_eigt t ht x hx]; ring
  have hterm3 :
      (∫ x in D, ∫ y in D, pD D t x y * φ x * (u y ^ 2 * φ y)) =
        Real.exp (-eig * t) * ∫ y in D, u y ^ 2 * φ y ^ 2 := by
    rw [integral_integral_swap h3_int, ← integral_const_mul]
    refine setIntegral_congr_fun hD_open.measurableSet fun y hy ↦ ?_
    have hinner :
        (∫ x in D, pD D t x y * φ x * (u y ^ 2 * φ y)) =
          (u y ^ 2 * φ y) * ∫ x in D, pD D t y x * φ x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ by
        rw [hk.symm ht x y]; ring
    rw [hinner, hφ_eigt t ht y hy]; ring
  have hle :
      (∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y)) ≤
        Real.exp (-eig * t) * ∫ x in D, u x ^ 2 * φ x ^ 2 := by
    have hprod_le :
        (∫ xy, pD D t xy.1 xy.2 * (u xy.1 * φ xy.1) * (u xy.2 * φ xy.2)
          ∂((volume.restrict D).prod (volume.restrict D))) ≤
        ∫ xy, ((1 / 2 : ℝ) * (pD D t xy.1 xy.2 * (u xy.1 ^ 2 * φ xy.1) * φ xy.2) +
          (1 / 2 : ℝ) * (pD D t xy.1 xy.2 * φ xy.1 * (u xy.2 ^ 2 * φ xy.2)))
          ∂((volume.restrict D).prod (volume.restrict D)) := by
      refine integral_mono_ae h1_int ((h2_int.const_mul _).add (h3_int.const_mul _)) ?_
      filter_upwards [ae_prod_restrict_mem hD_open.measurableSet] with xy ⟨hx, hy⟩
      have hnn : 0 ≤ pD D t xy.1 xy.2 * φ xy.1 * φ xy.2 :=
        mul_nonneg (mul_nonneg (hk.nonneg ht xy.1 xy.2) (hφ_pos xy.1 hx).le) (hφ_pos xy.2 hy).le
      have ham : u xy.1 * u xy.2 ≤ (1 / 2 : ℝ) * (u xy.1 ^ 2 + u xy.2 ^ 2) := by
        nlinarith [sq_nonneg (u xy.1 - u xy.2)]
      calc pD D t xy.1 xy.2 * (u xy.1 * φ xy.1) * (u xy.2 * φ xy.2)
          = (pD D t xy.1 xy.2 * φ xy.1 * φ xy.2) * (u xy.1 * u xy.2) := by ring
        _ ≤ (pD D t xy.1 xy.2 * φ xy.1 * φ xy.2) *
              ((1 / 2 : ℝ) * (u xy.1 ^ 2 + u xy.2 ^ 2)) :=
            mul_le_mul_of_nonneg_left ham hnn
        _ = (1 / 2 : ℝ) * (pD D t xy.1 xy.2 * (u xy.1 ^ 2 * φ xy.1) * φ xy.2) +
              (1 / 2 : ℝ) * (pD D t xy.1 xy.2 * φ xy.1 * (u xy.2 ^ 2 * φ xy.2)) := by ring
    rw [integral_prod _ h1_int,
      integral_add (h2_int.const_mul _) (h3_int.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_prod _ h2_int, integral_prod _ h3_int,
      hterm2, hterm3] at hprod_le
    linarith
  calc Real.exp (eig * t) * ∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y)
      ≤ Real.exp (eig * t) * (Real.exp (-eig * t) * ∫ x in D, u x ^ 2 * φ x ^ 2) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = (Real.exp (eig * t) * Real.exp (-(eig * t))) * ∫ x in D, u x ^ 2 * φ x ^ 2 := by
        rw [neg_mul]; ring
    _ = ∫ x in D, u x ^ 2 * φ x ^ 2 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Nonnegativity, midpoint convexity, monotonicity, and discrete energy-dissipation identity
for $t \mapsto \int_D (Q_t f)^2\,\varphi^2$. -/
theorem tiltedOp_l2_midconvex_and_step {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ}
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_nn : ∀ x ∈ D, 0 ≤ f x) (hf_le : ∀ x ∈ D, f x ≤ M) :
    let v : ℝ → ℝ := fun r ↦ ∫ x in D, tiltedOp pD D φ eig r f x ^ 2 * φ x ^ 2
    (∀ t > 0, 0 ≤ v t) ∧
    (∀ a > 0, ∀ b > 0, v ((a + b) / 2) ≤ (v a + v b) / 2) ∧
    (∀ t > 0, ∀ h > 0,
      v t - v (t + h) = (2 * h) * tiltedEnergyStep pD D φ eig (2 * h)
        (tiltedOp pD D φ eig t f)) ∧
    (∀ a > 0, ∀ b, a ≤ b → v b ≤ v a) := by
  intro v
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  have hf_abs : ∀ x ∈ D, |f x| ≤ M := fun x hx ↦ by
    rw [abs_of_nonneg (hf_nn x hx)]; exact hf_le x hx
  have hQ_bd : ∀ r > 0, ∀ x ∈ D, |tiltedOp pD D φ eig r f x| ≤ M := fun r hr x _ ↦ by
    have h := tiltedOp_nonneg_le hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩
      hφ_eigt hr hf_meas hM hf_nn hf_le x
    rw [abs_of_nonneg h.1]; exact h.2
  have hv_nn : ∀ t > 0, 0 ≤ v t := fun t _ ↦
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv_mid : ∀ a > 0, ∀ b > 0, v ((a + b) / 2) ≤ (v a + v b) / 2 := by
    intro a ha b hb
    have hm : 0 < (a + b) / 2 := by positivity
    have hQa_m := tiltedOp_measurable hsys hD_open hφ_meas hf_meas (eig := eig) (t := a)
    have hQb_m := tiltedOp_measurable hsys hD_open hφ_meas hf_meas (eig := eig) (t := b)
    have hQm_m := tiltedOp_measurable hsys hD_open hφ_meas hf_meas (eig := eig) (t := (a + b) / 2)
    have heq : v ((a + b) / 2) =
        ∫ x in D, tiltedOp pD D φ eig a f x * tiltedOp pD D φ eig b f x * φ x ^ 2 := by
      have h1 :
          (∫ x in D, tiltedOp pD D φ eig a f x * tiltedOp pD D φ eig b f x * φ x ^ 2) =
            ∫ x in D, f x * tiltedOp pD D φ eig (a + b) f x * φ x ^ 2 := by
        rw [tiltedOp_symm hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩ ha
          hf_meas hQb_m hM hM hf_abs (hQ_bd b hb)]
        refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ ?_
        rw [tiltedOp_semigroup hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩
          ha hb hf_meas hM hf_abs x]
      have h2 :
          v ((a + b) / 2) =
            ∫ x in D, f x * tiltedOp pD D φ eig (a + b) f x * φ x ^ 2 := by
        have hsq : v ((a + b) / 2) =
            ∫ x in D, tiltedOp pD D φ eig ((a + b) / 2) f x *
              tiltedOp pD D φ eig ((a + b) / 2) f x * φ x ^ 2 :=
          setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ by ring
        rw [hsq, tiltedOp_symm hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩ hm
          hf_meas hQm_m hM hM hf_abs (hQ_bd _ hm)]
        refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ ?_
        rw [tiltedOp_semigroup hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩
          hm hm hf_meas hM hf_abs x, add_halves]
      rw [h1, h2]
    rw [heq]
    have hint_ab : IntegrableOn
        (fun x ↦ tiltedOp pD D φ eig a f x * tiltedOp pD D φ eig b f x * φ x ^ 2) D volume :=
      integrableOn_bounded_of_isBounded hD_bdd ((hQa_m.mul hQb_m).mul (hφ_meas.pow_const 2))
        (C := M * M * M_φ ^ 2) (fun x hx ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
          exact mul_le_mul (mul_le_mul (hQ_bd a ha x hx) (hQ_bd b hb x hx) (abs_nonneg _) hM)
            (pow_le_pow_left₀ (hφ_pos x hx).le (hMφ_bd x hx) 2) (sq_nonneg _) (by positivity))
        hD_open.measurableSet
    have hint_a : IntegrableOn (fun x ↦ tiltedOp pD D φ eig a f x ^ 2 * φ x ^ 2) D volume :=
      integrableOn_bounded_of_isBounded hD_bdd ((hQa_m.pow_const 2).mul (hφ_meas.pow_const 2))
        (C := M ^ 2 * M_φ ^ 2) (fun x hx ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ_bd a ha x hx) 2)
            (pow_le_pow_left₀ (hφ_pos x hx).le (hMφ_bd x hx) 2) (sq_nonneg _) (sq_nonneg M))
        hD_open.measurableSet
    have hint_b : IntegrableOn (fun x ↦ tiltedOp pD D φ eig b f x ^ 2 * φ x ^ 2) D volume :=
      integrableOn_bounded_of_isBounded hD_bdd ((hQb_m.pow_const 2).mul (hφ_meas.pow_const 2))
        (C := M ^ 2 * M_φ ^ 2) (fun x hx ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ_bd b hb x hx) 2)
            (pow_le_pow_left₀ (hφ_pos x hx).le (hMφ_bd x hx) 2) (sq_nonneg _) (sq_nonneg M))
        hD_open.measurableSet
    have hint_rhs : IntegrableOn
        (fun x ↦ (1 / 2 : ℝ) * (tiltedOp pD D φ eig a f x ^ 2 * φ x ^ 2) +
          (1 / 2 : ℝ) * (tiltedOp pD D φ eig b f x ^ 2 * φ x ^ 2)) D volume :=
      (hint_a.const_mul (1 / 2 : ℝ)).add (hint_b.const_mul (1 / 2 : ℝ))
    calc ∫ x in D, tiltedOp pD D φ eig a f x * tiltedOp pD D φ eig b f x * φ x ^ 2
        ≤ ∫ x in D, ((1 / 2 : ℝ) * (tiltedOp pD D φ eig a f x ^ 2 * φ x ^ 2) +
            (1 / 2 : ℝ) * (tiltedOp pD D φ eig b f x ^ 2 * φ x ^ 2)) :=
          setIntegral_mono_on hint_ab hint_rhs
            hD_open.measurableSet fun x _ ↦ by
              nlinarith [sq_nonneg (tiltedOp pD D φ eig a f x - tiltedOp pD D φ eig b f x),
                sq_nonneg (φ x)]
      _ = (v a + v b) / 2 := by
          rw [integral_add (hint_a.const_mul _) (hint_b.const_mul _),
            integral_const_mul, integral_const_mul]
          dsimp only [v]; ring
  have hv_step : ∀ t > 0, ∀ h > 0,
      v t - v (t + h) = (2 * h) * tiltedEnergyStep pD D φ eig (2 * h)
        (tiltedOp pD D φ eig t f) := by
    intro t ht h hh
    let u := tiltedOp pD D φ eig t f
    have hu_m : Measurable u := tiltedOp_measurable hsys hD_open hφ_meas hf_meas
    have hQu_m : Measurable (tiltedOp pD D φ eig h u) :=
      tiltedOp_measurable hsys hD_open hφ_meas hu_m
    have h2h : 0 < 2 * h := by positivity
    have hQu_bd : ∀ x ∈ D, |tiltedOp pD D φ eig h u x| ≤ M := fun x hx ↦ by
      have hsg :=
        tiltedOp_semigroup hsys hD_open hD_bdd (eig := eig) hφ_meas hφ_pos
          ⟨M_φ, hMφ_pos, hMφ_bd⟩ hh ht hf_meas hM hf_abs x
      dsimp only [u]; rw [hsg]; exact hQ_bd (h + t) (by positivity) x hx
    have hvt_h : v (t + h) =
        Real.exp (eig * (2 * h)) *
          ∫ x in D, ∫ y in D, pD D (2 * h) x y * (u x * φ x) * (u y * φ y) := by
      have h1 : v (t + h) =
          ∫ x in D, tiltedOp pD D φ eig h u x * tiltedOp pD D φ eig h u x * φ x ^ 2 := by
        refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ ?_
        have hsg :=
          tiltedOp_semigroup hsys hD_open hD_bdd (eig := eig) hφ_meas hφ_pos
            ⟨M_φ, hMφ_pos, hMφ_bd⟩ hh ht hf_meas hM hf_abs x
        rw [add_comm] at hsg
        dsimp only [u]; rw [hsg]; ring
      rw [h1, tiltedOp_symm hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩ hh
        hu_m hQu_m hM hM (hQ_bd t ht) hQu_bd]
      have h2 :
          (∫ x in D, u x * tiltedOp pD D φ eig h (tiltedOp pD D φ eig h u) x * φ x ^ 2) =
            ∫ x in D, tiltedOp pD D φ eig (2 * h) u x * u x * φ x ^ 2 := by
        refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ ?_
        rw [tiltedOp_semigroup hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩
          hh hh hu_m hM (hQ_bd t ht) x, ← two_mul]; ring
      rw [h2, tiltedOp_inner_eq hsys hD_open (eig := eig) (t := 2 * h) hφ_pos u u]
    dsimp only [tiltedEnergyStep]
    rw [hvt_h]
    have h2hne : 2 * h ≠ 0 := h2h.ne'
    dsimp only [v, u]
    field_simp [h2hne]
  have hv_anti : ∀ a > 0, ∀ b, a ≤ b → v b ≤ v a := by
    intro a ha b hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hh : 0 < b - a := sub_pos.mpr hlt
      have hsub := hv_step a ha (b - a) hh
      rw [add_sub_cancel] at hsub
      have hnn :=
        tiltedEnergyStep_nonneg hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩
        hφ_eigt (by positivity : 0 < 2 * (b - a))
        (tiltedOp_measurable hsys hD_open hφ_meas hf_meas) hM (hQ_bd a ha)
      have hge : 0 ≤ v a - v b := by rw [hsub]; exact mul_nonneg (by positivity) hnn
      linarith
  exact ⟨hv_nn, hv_mid, hv_step, hv_anti⟩

/-! ### 2. Comparison Between Gaussian Energy and Tilted Energy -/

/-- Comparison between ambient Gaussian energy and ground-state tilted energy:
$\mathcal{E}_{\mathrm{Gauss}}(\mathbf{1}_D u\varphi) \le
\mathcal{E}_Q(u) + \lambda\int_D u^2\varphi^2$. -/
theorem gaussEnergy_le_tiltedEnergy {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hp_gauss : p = gaussianWholeSpaceKernel (d := d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ} (heig_pos : 0 < eig)
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    {M : ℝ} (hM : 0 ≤ M) (hu_nn : ∀ x ∈ D, 0 ≤ u x) (hu_le : ∀ x ∈ D, u x ≤ M) :
    gaussEnergy (D.indicator (fun x ↦ u x * φ x)) ≤
      tiltedEnergy pD D φ eig u + ENNReal.ofReal (eig * ∫ x in D, u x ^ 2 * φ x ^ 2) := by
  have hd : 1 ≤ d := hsys.1
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  let g : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator (fun x ↦ u x * φ x)
  have hg_meas : Measurable g := (hu_meas.mul hφ_meas).indicator hD_open.measurableSet
  have hg_zero : ∀ x ∉ D, g x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]; exact mul_nonneg (hu_nn x hx) (hφ_pos x hx).le
    · rw [Set.indicator_of_notMem hx]
  have hg_bd : ∀ x, |g x| ≤ M * M_φ := fun x ↦ by
    rw [abs_of_nonneg (hg_nn x)]
    dsimp only [g]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact mul_le_mul (hu_le x hx) (hMφ_bd x hx) (hφ_pos x hx).le hM
    · rw [Set.indicator_of_notMem hx]; positivity
  have hI2_eq : (∫ x, g x ^ 2) = ∫ x in D, u x ^ 2 * φ x ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      (fun x hx ↦ by simp [hg_zero x hx])]
    refine setIntegral_congr_fun hD_open.measurableSet fun x hx ↦ ?_
    dsimp only [g]; rw [Set.indicator_of_mem hx, mul_pow]
  have hI2_nn : 0 ≤ ∫ x in D, u x ^ 2 * φ x ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu_abs : ∀ x ∈ D, |u x| ≤ M := fun x hx ↦ by
    rw [abs_of_nonneg (hu_nn x hx)]; exact hu_le x hx
  have hg_memLp : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr ?_
    have hsupp : IntegrableOn (fun x ↦ g x ^ 2) D volume :=
      integrableOn_bounded_of_isBounded hD_bdd (hg_meas.pow_const 2) (C := (M * M_φ) ^ 2)
        (fun x _ ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x) 2)
        hD_open.measurableSet
    rw [← integrable_indicator_iff hD_open.measurableSet] at hsupp
    refine hsupp.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ D
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hg_zero x hx]
  have hgf := (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  rw [gaussEnergy_eq_iSup_dyadic hd hg_memLp]
  refine iSup_le fun n ↦ ?_
  let t : ℝ := 1 / (2 : ℝ) ^ n
  have ht : 0 < t := by dsimp only [t]; positivity
  have hquad := gaussEnergyStep_eq_quad hd ht hg_memLp
  have hpair_ge :
      (∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y)) ≤
        ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y := by
    have houter :
        (∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y) =
          ∫ x in D, ∫ y in D, gaussianWholeSpaceKernel t x y * (u x * φ x) * (u y * φ y) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        (fun x hx ↦ by simp [hg_zero x hx])]
      refine setIntegral_congr_fun hD_open.measurableSet fun x hx ↦ ?_
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        (fun y hy ↦ by simp [hg_zero y hy])]
      refine setIntegral_congr_fun hD_open.measurableSet fun y hy ↦ ?_
      dsimp only [g]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    rw [houter]
    obtain ⟨M_t, hMt_pos, hMt_bd⟩ := hsys.exists_upperBound ht
    have hMt_gauss :
        ∀ x y : EuclideanSpace ℝ (Fin d), gaussianWholeSpaceKernel t x y ≤ M_t := by
      rw [← hp_gauss]; exact hMt_bd
    have hfinD : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
    have hint_lhs :
        Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD D t xy.1 xy.2 * (u xy.1 * φ xy.1) * (u xy.2 * φ xy.2))
        ((volume.restrict D).prod (volume.restrict D)) :=
      prod_kernel_integrable hsys hD_open hD_bdd ht
        (show Measurable (fun x ↦ u x * φ x) from hu_meas.mul hφ_meas)
        (show Measurable (fun y ↦ u y * φ y) from hu_meas.mul hφ_meas)
        (mul_nonneg hM hMφ_pos.le) (mul_nonneg hM hMφ_pos.le)
        (fun x hx ↦ by
          rw [abs_mul, abs_of_pos (hφ_pos x hx)]
          exact mul_le_mul (hu_abs x hx) (hMφ_bd x hx) (hφ_pos x hx).le hM)
        (fun y hy ↦ by
          rw [abs_mul, abs_of_pos (hφ_pos y hy)]
          exact mul_le_mul (hu_abs y hy) (hMφ_bd y hy) (hφ_pos y hy).le hM)
    have hint_rhs :
        Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel t xy.1 xy.2 * (u xy.1 * φ xy.1) * (u xy.2 * φ xy.2))
        ((volume.restrict D).prod (volume.restrict D)) := by
      have hm : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          gaussianWholeSpaceKernel t xy.1 xy.2 * (u xy.1 * φ xy.1) * (u xy.2 * φ xy.2)) :=
        ((hgf.measurable.comp (measurable_const.prodMk measurable_id)).mul
          ((hu_meas.mul hφ_meas).comp measurable_fst)).mul
          ((hu_meas.mul hφ_meas).comp measurable_snd)
      refine (integrable_const (M_t * (M * M_φ) * (M * M_φ))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_prod_restrict_mem hD_open.measurableSet] with xy ⟨hx, hy⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (gaussianWholeSpaceKernel_nonneg t xy.1 xy.2),
        abs_of_nonneg (mul_nonneg (hu_nn xy.1 hx) (hφ_pos xy.1 hx).le),
        abs_of_nonneg (mul_nonneg (hu_nn xy.2 hy) (hφ_pos xy.2 hy).le)]
      exact mul_le_mul
        (mul_le_mul (hMt_gauss xy.1 xy.2)
          (mul_le_mul (hu_le xy.1 hx) (hMφ_bd xy.1 hx) (hφ_pos xy.1 hx).le hM)
          (mul_nonneg (hu_nn xy.1 hx) (hφ_pos xy.1 hx).le) hMt_pos.le)
        (mul_le_mul (hu_le xy.2 hy) (hMφ_bd xy.2 hy) (hφ_pos xy.2 hy).le hM)
        (mul_nonneg (hu_nn xy.2 hy) (hφ_pos xy.2 hy).le) (by positivity)
    rw [← integral_prod _ hint_lhs, ← integral_prod _ hint_rhs]
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_prod_restrict_mem hD_open.measurableSet] with xy ⟨hx, hy⟩
    have hle_ker : pD D t xy.1 xy.2 ≤ gaussianWholeSpaceKernel t xy.1 xy.2 := by
      rw [← hp_gauss]; exact hsys.killedFamily.le_ambient hD_open ht xy.1 xy.2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle_ker (mul_nonneg (hu_nn xy.1 hx) (hφ_pos xy.1 hx).le))
      (mul_nonneg (hu_nn xy.2 hy) (hφ_pos xy.2 hy).le)
  have hstep_nn :=
    tiltedEnergyStep_nonneg hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩
    hφ_eigt ht hu_meas hM hu_abs
  have hexp_le1 : Real.exp (-(eig * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1mexp : 1 - Real.exp (-(eig * t)) ≤ eig * t := by
    have := Real.add_one_le_exp (-(eig * t)); linarith
  have hstep_le :
      (1 / t) * ((∫ x, g x ^ 2) - ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y) ≤
        tiltedEnergyStep pD D φ eig t u + eig * ∫ x in D, u x ^ 2 * φ x ^ 2 := by
    rw [hI2_eq]
    have hdecomp :
        (∫ x in D, u x ^ 2 * φ x ^ 2) -
          (∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y)) =
        (1 - Real.exp (-(eig * t))) * (∫ x in D, u x ^ 2 * φ x ^ 2) +
          Real.exp (-(eig * t)) * (t * tiltedEnergyStep pD D φ eig t u) := by
      dsimp only [tiltedEnergyStep]
      have hmul_e : Real.exp (-(eig * t)) * Real.exp (eig * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have htne := ht.ne'
      have h1 : t * ((1 / t) * ((∫ x in D, u x ^ 2 * φ x ^ 2) -
          Real.exp (eig * t) *
            ∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y))) =
          (∫ x in D, u x ^ 2 * φ x ^ 2) -
            Real.exp (eig * t) *
              ∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y) := by
        field_simp [htne]
      rw [h1]
      calc (∫ x in D, u x ^ 2 * φ x ^ 2) -
            ∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y)
          = (∫ x in D, u x ^ 2 * φ x ^ 2) -
              (Real.exp (-(eig * t)) * Real.exp (eig * t)) *
                ∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y) := by
              rw [hmul_e, one_mul]
        _ = (1 - Real.exp (-(eig * t))) * (∫ x in D, u x ^ 2 * φ x ^ 2) +
              Real.exp (-(eig * t)) * ((∫ x in D, u x ^ 2 * φ x ^ 2) -
                Real.exp (eig * t) *
                  ∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y)) := by ring
    calc (1 / t) * ((∫ x in D, u x ^ 2 * φ x ^ 2) -
            ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y)
        ≤ (1 / t) * ((∫ x in D, u x ^ 2 * φ x ^ 2) -
            ∫ x in D, ∫ y in D, pD D t x y * (u x * φ x) * (u y * φ y)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hpair_ge _) (by positivity)
      _ = (1 / t) * ((1 - Real.exp (-(eig * t))) * (∫ x in D, u x ^ 2 * φ x ^ 2) +
            Real.exp (-(eig * t)) * (t * tiltedEnergyStep pD D φ eig t u)) := by rw [hdecomp]
      _ ≤ (1 / t) * ((eig * t) * (∫ x in D, u x ^ 2 * φ x ^ 2) +
            1 * (t * tiltedEnergyStep pD D φ eig t u)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right h1mexp hI2_nn)
              (mul_le_mul_of_nonneg_right hexp_le1 (mul_nonneg ht.le hstep_nn)))
            (by positivity)
      _ = tiltedEnergyStep pD D φ eig t u + eig * ∫ x in D, u x ^ 2 * φ x ^ 2 := by
          have htne := ht.ne'; field_simp [htne]; ring
  calc gaussEnergyStep t g
      = ENNReal.ofReal ((1 / t) * ((∫ x, g x ^ 2) -
          ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y)) := hquad
    _ ≤ ENNReal.ofReal
          (tiltedEnergyStep pD D φ eig t u + eig * ∫ x in D, u x ^ 2 * φ x ^ 2) :=
        ENNReal.ofReal_le_ofReal hstep_le
    _ = ENNReal.ofReal (tiltedEnergyStep pD D φ eig t u) +
          ENNReal.ofReal (eig * ∫ x in D, u x ^ 2 * φ x ^ 2) :=
        ENNReal.ofReal_add hstep_nn (mul_nonneg heig_pos.le hI2_nn)
    _ ≤ tiltedEnergy pD D φ eig u + ENNReal.ofReal (eig * ∫ x in D, u x ^ 2 * φ x ^ 2) :=
        add_le_add (le_iSup (fun k : ℕ ↦
          ENNReal.ofReal (tiltedEnergyStep pD D φ eig (1 / (2 : ℝ) ^ k) u)) n) le_rfl

end TiltedSemigroup

end ProbabilityTheory
