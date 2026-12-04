module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoLinear

/-!
# Algebraic Closure and $L^2(\mathbb{R}^d)$ Symmetry of Linearized Boltzmann Operators

1. Closure of `guoNuMem d γ b` under addition, subtraction, negation, scalar multiplication, and
   a.e. equality, together with weighted Cauchy–Schwarz bounds.
2. Linearity of `guoLinearK2GainProf`, `guoLinearK2StarProf`, `guoLinearK1`, `guoLinearK`, and
   `guoLinearL` on `guoNuMem`, plus profile-difference linearity.
3. Exact $L^2(\mathbb{R}^d)$ self-adjointness of `guoLinearK2GainProf` (for even profiles),
   `guoLinearK2StarProf`, `guoLinearK1`, `guoLinearK`, and `guoLinearL`.
4. Polynomial decay bound against $\sqrt{\mathcal{M}(v)}$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

section NuMemAlgebraAndLinearity

lemma guoNuMem.congr {d : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h₁)
    (hae : h₁ =ᵐ[volume] h₂) : guoNuMem d γ b h₂ := by
  refine ⟨hh.1.congr hae, hh.2.congr ?_⟩
  filter_upwards [hae] with v hv
  rw [hv]

lemma guoNuMem.smul {d : ℕ} {γ : ℝ} {b : ℝ → ℝ} (c : ℝ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    guoNuMem d γ b (c • h) := by
  refine ⟨hh.1.const_smul c, (hh.2.const_mul (c ^ 2)).congr (.of_forall fun v ↦ ?_)⟩
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma guoNuMem.neg {d : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    guoNuMem d γ b (-h) :=
  (hh.smul (-1)).congr (.of_forall fun v ↦ by simp)

lemma guoNuMem.add {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    guoNuMem d γ b (g + h) := by
  refine ⟨hg.1.add hh.1, ((hg.2.add hh.2).const_mul 2).mono' ?_ (.of_forall fun v ↦ ?_)⟩
  · exact ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.aestronglyMeasurable).mul
      ((hg.1.add hh.1).pow 2)
  · obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 ≤ guoCollisionFreq d γ b v :=
      (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg hν_pos (sq_nonneg _))]
    have hsq : (g v + h v) ^ 2 ≤ 2 * (g v) ^ 2 + 2 * (h v) ^ 2 := by
      nlinarith [sq_nonneg (g v - h v)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hν_pos]

lemma guoNuMem.sub {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    guoNuMem d γ b (g - h) :=
  (hg.add hd hγ₀ hγ₁ hb hh.neg).congr (.of_forall fun v ↦ by simp [sub_eq_add_neg])

lemma guoNuMem.integrable_mul_nu {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ guoCollisionFreq d γ b v * g v * h v)
      volume := by
  refine (hg.2.add hh.2).mono' ?_ (.of_forall fun v ↦ ?_)
  · exact (((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.aestronglyMeasurable).mul
      hg.1).mul hh.1
  · obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 ≤ guoCollisionFreq d γ b v :=
      (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hν_pos]
    have hle : |g v| * |h v| ≤ (g v) ^ 2 + (h v) ^ 2 := by
      nlinarith [sq_nonneg (|g v| - |h v|), sq_abs (g v), sq_abs (h v)]
    nlinarith [mul_le_mul_of_nonneg_left hle hν_pos]

lemma guoNuMem.integrable_mul {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ g v * h v) volume := by
  have hg_l2 := hg.mem_l2 hd hγ₀ hγ₁ hb
  have hh_l2 := hh.mem_l2 hd hγ₀ hγ₁ hb
  refine (hg_l2.add hh_l2).mono' (hg.1.mul hh.1) (.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|g v| - |h v|), sq_abs (g v), sq_abs (h v)]

lemma integral_nu_mul_sq_le {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    (∫ v, guoCollisionFreq d γ b v * g v * h v) ^ 2 ≤
      guoNuNormSq d γ b g * guoNuNormSq d γ b h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  let g1 := fun v ↦ Real.sqrt (guoCollisionFreq d γ b v) * g v
  let h1 := fun v ↦ Real.sqrt (guoCollisionFreq d γ b v) * h v
  have hg1 : Integrable (fun v ↦ (g1 v) ^ 2) volume :=
    hg.2.congr (.of_forall fun v ↦ by dsimp only [g1]; rw [mul_pow, Real.sq_sqrt (hν_nn v)])
  have hh1 : Integrable (fun v ↦ (h1 v) ^ 2) volume :=
    hh.2.congr (.of_forall fun v ↦ by dsimp only [h1]; rw [mul_pow, Real.sq_sqrt (hν_nn v)])
  have hgh1 : Integrable (fun v ↦ g1 v * h1 v) volume := by
    refine (hg.integrable_mul_nu hd hγ₀ hγ₁ hb hh).congr (.of_forall fun v ↦ ?_)
    dsimp only [g1, h1]
    calc guoCollisionFreq d γ b v * g v * h v
        = (Real.sqrt (guoCollisionFreq d γ b v) * Real.sqrt (guoCollisionFreq d γ b v)) *
            g v * h v := by rw [Real.mul_self_sqrt (hν_nn v)]
      _ = (Real.sqrt (guoCollisionFreq d γ b v) * g v) *
            (Real.sqrt (guoCollisionFreq d γ b v) * h v) := by ring
  have hcs := integral_sq_mul_le hg1 hh1 hgh1
  have heq0 : (∫ v, g1 v * h1 v) = ∫ v, guoCollisionFreq d γ b v * g v * h v :=
    integral_congr_ae (.of_forall fun v ↦ by
      dsimp only [g1, h1]
      calc (Real.sqrt (guoCollisionFreq d γ b v) * g v) *
              (Real.sqrt (guoCollisionFreq d γ b v) * h v)
          = (Real.sqrt (guoCollisionFreq d γ b v) * Real.sqrt (guoCollisionFreq d γ b v)) *
              g v * h v := by ring
        _ = guoCollisionFreq d γ b v * g v * h v := by rw [Real.mul_self_sqrt (hν_nn v)])
  have heq1 : (∫ v, (g1 v) ^ 2) = guoNuNormSq d γ b g := by
    rw [guoNuNormSq_def]
    exact integral_congr_ae (.of_forall fun v ↦ by
      dsimp only [g1]; rw [mul_pow, Real.sq_sqrt (hν_nn v)])
  have heq2 : (∫ v, (h1 v) ^ 2) = guoNuNormSq d γ b h := by
    rw [guoNuNormSq_def]
    exact integral_congr_ae (.of_forall fun v ↦ by
      dsimp only [h1]; rw [mul_pow, Real.sq_sqrt (hν_nn v)])
  rw [heq0, heq1, heq2] at hcs
  exact hcs

private lemma integrable_wt_sq_maxwellian (d : ℕ) {γ : ℝ} (hγ₁ : γ ≤ 1) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖u‖) ^ γ * Real.sqrt (standardMaxwellian d u)) ^ 2) volume := by
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖u‖) ^ γ * Real.sqrt (standardMaxwellian d u)) ^ 2) =
      fun u ↦ (1 + ‖u‖) ^ (2 * γ) * standardMaxwellian d u := by
    ext u
    have hpow : ((1 + ‖u‖) ^ γ) ^ (2 : ℕ) = (1 + ‖u‖) ^ (2 * γ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm]
    have hMnn : 0 ≤ standardMaxwellian d u :=
      (globalMaxwellian_pos (u := 0) one_pos one_pos u).le
    rw [mul_pow, Real.sq_sqrt hMnn, hpow]
  rw [heq]
  have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (2 ^ (2 : ℝ) * (1 + ‖u‖ ^ 2) ^ (2 : ℝ)) * standardMaxwellian d u) volume :=
    ((integrable_rpow_norm_standardMaxwellian d 2).const_mul (2 ^ (2 : ℝ))).congr
      (.of_forall fun u ↦ by dsimp; ring)
  have hc : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖u‖) ^ (2 * γ) * standardMaxwellian d u) :=
    ((continuous_const.add continuous_norm).rpow_const fun u ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg u)))).mul
      (contDiff_standardMaxwellian d).continuous
  refine hdom.mono' hc.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have hMnn : 0 ≤ standardMaxwellian d u :=
    (globalMaxwellian_pos (u := 0) one_pos one_pos u).le
  have hu1 : 0 ≤ 1 + ‖u‖ := add_nonneg zero_le_one (norm_nonneg u)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu1 _) hMnn)]
  have h1 : (1 + ‖u‖) ^ (2 * γ) ≤ (1 + ‖u‖) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (by linarith)
  have h2 : (1 + ‖u‖) ^ (2 : ℝ) ≤ 2 ^ (2 : ℝ) * (1 + ‖u‖ ^ 2) ^ (2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    nlinarith [sq_nonneg (‖u‖ - 1)]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) hMnn

lemma guoLinearK2GainProf_add_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_even : ∀ s, φ (-s) = φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    guoLinearK2GainProf d γ φ (g + h) =ᵐ[volume]
      fun v ↦ guoLinearK2GainProf d γ φ g v + guoLinearK2GainProf d γ φ h v := by
  have hg_int := (integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb hφ_meas hφ_even
    hφ_int hg).1
  have hh_int := (integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb hφ_meas hφ_even
    hφ_int hh).1
  filter_upwards [hg_int, hh_int] with v hgv hhv
  simp only [guoLinearK2GainProf_def]
  let F (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
      f (elasticPostVel v p.1 p.2)
  have hsum_int : Integrable (F (g + h)) (volume.prod (sphereSurfaceMeasure d)) :=
    (hgv.add hhv).congr (.of_forall fun p ↦ by dsimp only [F, Pi.add_apply]; ring)
  change (∫ vStar, ∫ uω, F (g + h) (vStar, uω) ∂sphereSurfaceMeasure d) =
    (∫ vStar, ∫ uω, F g (vStar, uω) ∂sphereSurfaceMeasure d) +
    (∫ vStar, ∫ uω, F h (vStar, uω) ∂sphereSurfaceMeasure d)
  rw [← integral_prod (F (g + h)) hsum_int, ← integral_prod (F g) hgv,
    ← integral_prod (F h) hhv, ← integral_add hgv hhv]
  exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [F, Pi.add_apply]; ring)

lemma guoLinearK2StarProf_add_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    guoLinearK2StarProf d γ φ (g + h) =ᵐ[volume]
      fun v ↦ guoLinearK2StarProf d γ φ g v + guoLinearK2StarProf d γ φ h v := by
  have hg_int := (integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb hφ_meas hφ_int hg).1
  have hh_int := (integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb hφ_meas hφ_int hh).1
  filter_upwards [hg_int, hh_int] with v hgv hhv
  simp only [guoLinearK2StarProf_def]
  let F (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
      f (elasticPostVelStar v p.1 p.2)
  have hsum_int : Integrable (F (g + h)) (volume.prod (sphereSurfaceMeasure d)) :=
    (hgv.add hhv).congr (.of_forall fun p ↦ by dsimp only [F, Pi.add_apply]; ring)
  change (∫ vStar, ∫ uω, F (g + h) (vStar, uω) ∂sphereSurfaceMeasure d) =
    (∫ vStar, ∫ uω, F g (vStar, uω) ∂sphereSurfaceMeasure d) +
    (∫ vStar, ∫ uω, F h (vStar, uω) ∂sphereSurfaceMeasure d)
  rw [← integral_prod (F (g + h)) hsum_int, ← integral_prod (F g) hgv,
    ← integral_prod (F h) hhv, ← integral_add hgv hhv]
  exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [F, Pi.add_apply]; ring)

lemma guoLinearK1_add {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK1 d γ b (g + h) v = guoLinearK1 d γ b g v + guoLinearK1 d γ b h v := by
  have hwt_sq := integrable_wt_sq_maxwellian d hγ₁
  have hint : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b f →
      Integrable (fun vStar ↦ ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * f vStar)
        volume := by
    intro f hf
    have hfl2 := hf.mem_l2 hd hγ₀ hγ₁ hb
    have hm : AEStronglyMeasurable
        (fun vStar ↦ ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * f vStar)
        volume :=
      (((continuous_norm.comp (continuous_const.sub continuous_id)).rpow_const
        (fun _ ↦ Or.inr hγ₀)).mul
        (contDiff_sqrt_standardMaxwellian d).continuous).aestronglyMeasurable.mul hf.1
    refine ((hwt_sq.add hfl2).const_mul ((1 + ‖v‖) ^ γ)).mono' hm (.of_forall fun vStar ↦ ?_)
    have hrel : ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := by
      calc ‖v - vStar‖ ^ γ ≤ (‖v‖ + ‖vStar‖) ^ γ :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le v vStar) hγ₀
        _ ≤ ((1 + ‖v‖) * (1 + ‖vStar‖)) ^ γ :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg v, norm_nonneg vStar]) hγ₀
        _ = (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := Real.mul_rpow (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (sqrt_standardMaxwellian_pos vStar).le]
    have hcs : ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) * |f vStar| ≤
        (((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) ^ 2 + (f vStar) ^ 2) := by
      nlinarith [sq_nonneg ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar) - |f vStar|),
        sq_abs (f vStar)]
    calc ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * |f vStar|
        ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * Real.sqrt (standardMaxwellian d vStar) *
            |f vStar| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrel
            (sqrt_standardMaxwellian_pos vStar).le) (abs_nonneg _)
      _ = (1 + ‖v‖) ^ γ *
            (((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) * |f vStar|) := by ring
      _ ≤ (1 + ‖v‖) ^ γ *
            (((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) ^ 2 + (f vStar) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
  have hg_i := hint hg
  have hh_i := hint hh
  simp only [guoLinearK1_def]
  have hadd : (fun vStar ↦ ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) *
        (g + h) vStar) =
      fun vStar ↦ ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * g vStar +
        ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar := by
    ext vStar; dsimp only [Pi.add_apply]; ring
  rw [hadd, integral_add hg_i hh_i, mul_add]

lemma guoLinearK2GainProf_sub_profile_ae {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hφ₁_even : ∀ s, φ₁ (-s) = φ₁ s) (hφ₂_even : ∀ s, φ₂ (-s) = φ₂ s)
    (hφ₁_int : IntegrableOn (fun s ↦ |φ₁ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (hφ₂_int : IntegrableOn (fun s ↦ |φ₂ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    guoLinearK2GainProf d γ (φ₁ - φ₂) h =ᵐ[volume]
      fun v ↦ guoLinearK2GainProf d γ φ₁ h v - guoLinearK2GainProf d γ φ₂ h v := by
  have h1 := (integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb hφ₁_meas hφ₁_even
    hφ₁_int hh).1
  have h2 := (integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb hφ₂_meas hφ₂_even
    hφ₂_int hh).1
  filter_upwards [h1, h2] with v hv1 hv2
  simp only [guoLinearK2GainProf_def]
  let F (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
      h (elasticPostVel v p.1 p.2)
  have hsub_int : Integrable (F (φ₁ - φ₂)) (volume.prod (sphereSurfaceMeasure d)) :=
    (hv1.sub hv2).congr (.of_forall fun p ↦ by dsimp only [F, Pi.sub_apply]; ring)
  change (∫ vStar, ∫ uω, F (φ₁ - φ₂) (vStar, uω) ∂sphereSurfaceMeasure d) =
    (∫ vStar, ∫ uω, F φ₁ (vStar, uω) ∂sphereSurfaceMeasure d) -
    (∫ vStar, ∫ uω, F φ₂ (vStar, uω) ∂sphereSurfaceMeasure d)
  rw [← integral_prod (F (φ₁ - φ₂)) hsub_int, ← integral_prod (F φ₁) hv1,
    ← integral_prod (F φ₂) hv2, ← integral_sub hv1 hv2]
  exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [F, Pi.sub_apply]; ring)

lemma guoLinearK2StarProf_sub_profile_ae {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hφ₁_int : IntegrableOn (fun s ↦ |φ₁ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (hφ₂_int : IntegrableOn (fun s ↦ |φ₂ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    guoLinearK2StarProf d γ (φ₁ - φ₂) h =ᵐ[volume]
      fun v ↦ guoLinearK2StarProf d γ φ₁ h v - guoLinearK2StarProf d γ φ₂ h v := by
  have h1 := (integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb hφ₁_meas hφ₁_int hh).1
  have h2 := (integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb hφ₂_meas hφ₂_int hh).1
  filter_upwards [h1, h2] with v hv1 hv2
  simp only [guoLinearK2StarProf_def]
  let F (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
      h (elasticPostVelStar v p.1 p.2)
  have hsub_int : Integrable (F (φ₁ - φ₂)) (volume.prod (sphereSurfaceMeasure d)) :=
    (hv1.sub hv2).congr (.of_forall fun p ↦ by dsimp only [F, Pi.sub_apply]; ring)
  change (∫ vStar, ∫ uω, F (φ₁ - φ₂) (vStar, uω) ∂sphereSurfaceMeasure d) =
    (∫ vStar, ∫ uω, F φ₁ (vStar, uω) ∂sphereSurfaceMeasure d) -
    (∫ vStar, ∫ uω, F φ₂ (vStar, uω) ∂sphereSurfaceMeasure d)
  rw [← integral_prod (F (φ₁ - φ₂)) hsub_int, ← integral_prod (F φ₁) hv1,
    ← integral_prod (F φ₂) hv2, ← integral_sub hv1 hv2]
  exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [F, Pi.sub_apply]; ring)

lemma guoLinearK_add_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    guoLinearK d γ b (g + h) =ᵐ[volume] fun v ↦ guoLinearK d γ b g v + guoLinearK d γ b h v := by
  have hbs := isGradCutoffProfile_symCutoffProfile hb
  have hφ_int : IntegrableOn (fun s ↦ |symCutoffProfile b s| * gradProfileWeight d s)
      (Set.Icc (-1) 1) volume := by
    refine hbs.1.congr ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s _ ↦ ?_))
    dsimp only; rw [gradProfileWeight_def, abs_of_nonneg (symCutoffProfile_nonneg b s)]
  have h21 := guoLinearK2GainProf_add_ae hd hγ₀ hγ₁ hb (measurable_symCutoffProfile b)
    (fun s ↦ symCutoffProfile_neg b s) hφ_int hg hh
  have h22 := guoLinearK2StarProf_add_ae hd hγ₀ hγ₁ hb (measurable_symCutoffProfile b)
    hφ_int hg hh
  filter_upwards [h21, h22] with v hv21 hv22
  simp only [guoLinearK_def, guoLinearK2Gain_def, guoLinearK2Star_def]
  rw [hv21, hv22, guoLinearK1_add hd hγ₀ hγ₁ hb hg hh v]
  ring

lemma guoLinearL_add_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    guoLinearL d γ b (g + h) =ᵐ[volume] fun v ↦ guoLinearL d γ b g v + guoLinearL d γ b h v := by
  filter_upwards [guoLinearK_add_ae hd hγ₀ hγ₁ hb hg hh] with v hv
  simp only [guoLinearL_def, Pi.add_apply, hv]; ring

end NuMemAlgebraAndLinearity

section L2Symmetry

private lemma ae_norm_eq_one_triple {d : ℕ} :
    ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))

private lemma integrable_k2GainProf_triple {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_even : ∀ s, φ (-s) = φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ * φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          Real.sqrt (standardMaxwellian d q.1.2) *
          Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2)) *
          g (elasticPostVel q.1.1 q.1.2 q.2) * h q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let g0 := hg.1.mk g
  let h0 := hh.1.mk h
  have hg_ae : g =ᵐ[volume] g0 := hg.1.ae_eq_mk
  have hh_ae : h =ᵐ[volume] h0 := hh.1.ae_eq_mk
  have hg0_meas : Measurable g0 := hg.1.stronglyMeasurable_mk.measurable
  have hh0_meas : Measurable h0 := hh.1.stronglyMeasurable_mk.measurable
  let F_pre := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d q.1.2 * (h0 q.1.1) ^ 2
  let F_post := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2) *
      (g0 (elasticPostVel q.1.1 q.1.2 q.2)) ^ 2
  let F_base_g := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d q.1.2 * (g0 q.1.1) ^ 2
  have hF_pre : Integrable F_pre ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    integrable_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int (hh.congr hh_ae)
  have hF_base_g : Integrable F_base_g ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    integrable_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int (hg.congr hg_ae)
  have hF_post_ae : F_post =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ F_base_g (elasticTripleMap d q) := by
    filter_upwards [ae_norm_eq_one_triple (d := d)] with q hq
    simp only [F_post, F_base_g, elasticTripleMap_def, norm_elasticPostVel_sub_eq _ _ hq,
      inner_elasticPostVel_sub_eq_neg _ _ hq, neg_div]
    rw [hφ_even]
  have hF_post : Integrable F_post ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((measurePreserving_elasticTripleMap d).integrable_comp_of_integrable hF_base_g).congr
      hF_post_ae.symm
  let G := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      Real.sqrt (standardMaxwellian d q.1.2) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2)) *
      g (elasticPostVel q.1.1 q.1.2 q.2) * h q.1.1
  let G0 := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      Real.sqrt (standardMaxwellian d q.1.2) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2)) *
      g0 (elasticPostVel q.1.1 q.1.2 q.2) * h0 q.1.1
  have hmG0 : Measurable G0 := by
    have hm1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ ‖q.1.1 - q.1.2‖ ^ γ) :=
      (continuous_norm.comp
        (continuous_fst.fst.sub (continuous_snd.comp continuous_fst))).measurable.pow_const γ
    have hm2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) :=
      hφ_meas.comp (continuous_inner.measurable.comp
        ((continuous_fst.fst.sub (continuous_snd.comp continuous_fst)).measurable.prodMk
          measurable_snd) |>.div
        (continuous_norm.comp
          (continuous_fst.fst.sub (continuous_snd.comp continuous_fst))).measurable)
    have hm3 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d q.1.2)) :=
      ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        (continuous_snd.comp continuous_fst)).measurable
    have hm4 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2))) := by
      have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact ((contDiff_sqrt_standardMaxwellian d).continuous.comp hc).measurable
    have hm5 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ g0 (elasticPostVel q.1.1 q.1.2 q.2)) := by
      have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      exact hg0_meas.comp hc.measurable
    have hm6 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ h0 q.1.1) :=
      hh0_meas.comp (measurable_fst.comp measurable_fst)
    exact ((((hm1.mul hm2).mul hm3).mul hm4).mul hm5).mul hm6
  have hae_G : G0 =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)] G := by
    have hh1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ h0 q.1.1) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)]
        fun q ↦ h q.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hh_ae.symm)
    have hg1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ g0 q.1.1) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)]
        fun q ↦ g q.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hg_ae.symm)
    have hg_post := (measurePreserving_elasticTripleMap d).quasiMeasurePreserving.ae_eq_comp hg1
    filter_upwards [hh1, hg_post] with q hqh hqg
    dsimp only [G, G0]
    rw [hqh, show g0 (elasticPostVel q.1.1 q.1.2 q.2) = g (elasticPostVel q.1.1 q.1.2 q.2)
      from hqg]
  have hint_G0 : Integrable G0 ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    refine (hF_post.add hF_pre).mono' hmG0.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    dsimp only [G0, F_post, F_pre, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (sqrt_standardMaxwellian_pos _).le,
      abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
    let A : ℝ := Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2)) *
      |g0 (elasticPostVel q.1.1 q.1.2 q.2)|
    let B : ℝ := Real.sqrt (standardMaxwellian d q.1.2) * |h0 q.1.1|
    have hM0 : ∀ w, 0 ≤ standardMaxwellian d w := fun w ↦ by
      rw [standardMaxwellian_apply]; exact (globalMaxwellian_pos (u := 0) one_pos one_pos w).le
    have hAB : A * B ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hA2 : A ^ 2 = standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2) *
        (g0 (elasticPostVel q.1.1 q.1.2 q.2)) ^ 2 := by
      dsimp only [A]
      rw [mul_pow, Real.sq_sqrt (hM0 _), sq_abs]
    have hB2 : B ^ 2 = standardMaxwellian d q.1.2 * (h0 q.1.1) ^ 2 := by
      dsimp only [B]
      rw [mul_pow, Real.sq_sqrt (hM0 _), sq_abs]
    have hKnn : 0 ≤ ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
    calc ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
          Real.sqrt (standardMaxwellian d q.1.2) *
          Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2)) *
          |g0 (elasticPostVel q.1.1 q.1.2 q.2)| * |h0 q.1.1|
        = (‖q.1.1 - q.1.2‖ ^ γ *
            |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)|) * (A * B) := by
          dsimp only [A, B]; ring
      _ ≤ (‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)|) *
            (A ^ 2 + B ^ 2) := mul_le_mul_of_nonneg_left hAB hKnn
      _ = _ := by rw [hA2, hB2]; ring
  exact hint_G0.congr hae_G

private lemma integrable_k2StarProf_triple {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ * φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          Real.sqrt (standardMaxwellian d q.1.2) *
          Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) *
          g (elasticPostVelStar q.1.1 q.1.2 q.2) * h q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let g0 := hg.1.mk g
  let h0 := hh.1.mk h
  have hg_ae : g =ᵐ[volume] g0 := hg.1.ae_eq_mk
  have hh_ae : h =ᵐ[volume] h0 := hh.1.ae_eq_mk
  have hg0_meas : Measurable g0 := hg.1.stronglyMeasurable_mk.measurable
  have hh0_meas : Measurable h0 := hh.1.stronglyMeasurable_mk.measurable
  let F_pre := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d q.1.2 * (h0 q.1.1) ^ 2
  let F_post := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2) *
      (g0 (elasticPostVelStar q.1.1 q.1.2 q.2)) ^ 2
  let F_base_g := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d q.1.2 * (g0 q.1.1) ^ 2
  have hF_pre : Integrable F_pre ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    integrable_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int (hh.congr hh_ae)
  have hF_base_g : Integrable F_base_g ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    integrable_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int (hg.congr hg_ae)
  have hF_post_ae : F_post =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ F_base_g (elasticSwapTripleMap d q) := by
    filter_upwards [ae_norm_eq_one_triple (d := d)] with q hq
    simp only [F_post, F_base_g, elasticSwapTripleMap_def, norm_elasticPostVelStar_sub_eq _ _ hq,
      inner_elasticPostVelStar_sub_eq _ _ hq]
  have hF_post : Integrable F_post ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((measurePreserving_elasticSwapTripleMap d).integrable_comp_of_integrable hF_base_g).congr
      hF_post_ae.symm
  let G := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      Real.sqrt (standardMaxwellian d q.1.2) *
      Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) *
      g (elasticPostVelStar q.1.1 q.1.2 q.2) * h q.1.1
  let G0 := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      Real.sqrt (standardMaxwellian d q.1.2) *
      Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) *
      g0 (elasticPostVelStar q.1.1 q.1.2 q.2) * h0 q.1.1
  have hmG0 : Measurable G0 := by
    have hm1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ ‖q.1.1 - q.1.2‖ ^ γ) :=
      (continuous_norm.comp
        (continuous_fst.fst.sub (continuous_snd.comp continuous_fst))).measurable.pow_const γ
    have hm2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) :=
      hφ_meas.comp (continuous_inner.measurable.comp
        ((continuous_fst.fst.sub (continuous_snd.comp continuous_fst)).measurable.prodMk
          measurable_snd) |>.div
        (continuous_norm.comp
          (continuous_fst.fst.sub (continuous_snd.comp continuous_fst))).measurable)
    have hm3 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d q.1.2)) :=
      ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        (continuous_snd.comp continuous_fst)).measurable
    have hm4 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2))) := by
      have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      exact ((contDiff_sqrt_standardMaxwellian d).continuous.comp hc).measurable
    have hm5 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ g0 (elasticPostVelStar q.1.1 q.1.2 q.2)) := by
      have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact hg0_meas.comp hc.measurable
    have hm6 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ h0 q.1.1) :=
      hh0_meas.comp (measurable_fst.comp measurable_fst)
    exact ((((hm1.mul hm2).mul hm3).mul hm4).mul hm5).mul hm6
  have hae_G : G0 =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)] G := by
    have hh1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ h0 q.1.1) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)]
        fun q ↦ h q.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hh_ae.symm)
    have hg1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ g0 q.1.1) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)]
        fun q ↦ g q.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hg_ae.symm)
    have hg_post := (measurePreserving_elasticSwapTripleMap d).quasiMeasurePreserving.ae_eq_comp hg1
    filter_upwards [hh1, hg_post] with q hqh hqg
    dsimp only [G, G0]
    rw [hqh, show g0 (elasticPostVelStar q.1.1 q.1.2 q.2) =
      g (elasticPostVelStar q.1.1 q.1.2 q.2) from hqg]
  have hint_G0 : Integrable G0 ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    refine (hF_post.add hF_pre).mono' hmG0.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    dsimp only [G0, F_post, F_pre, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (sqrt_standardMaxwellian_pos _).le,
      abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
    let A : ℝ := Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) *
      |g0 (elasticPostVelStar q.1.1 q.1.2 q.2)|
    let B : ℝ := Real.sqrt (standardMaxwellian d q.1.2) * |h0 q.1.1|
    have hM0 : ∀ w, 0 ≤ standardMaxwellian d w := fun w ↦ by
      rw [standardMaxwellian_apply]; exact (globalMaxwellian_pos (u := 0) one_pos one_pos w).le
    have hAB : A * B ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hA2 : A ^ 2 = standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2) *
        (g0 (elasticPostVelStar q.1.1 q.1.2 q.2)) ^ 2 := by
      dsimp only [A]
      rw [mul_pow, Real.sq_sqrt (hM0 _), sq_abs]
    have hB2 : B ^ 2 = standardMaxwellian d q.1.2 * (h0 q.1.1) ^ 2 := by
      dsimp only [B]
      rw [mul_pow, Real.sq_sqrt (hM0 _), sq_abs]
    have hKnn : 0 ≤ ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
    calc ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
          Real.sqrt (standardMaxwellian d q.1.2) *
          Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) *
          |g0 (elasticPostVelStar q.1.1 q.1.2 q.2)| * |h0 q.1.1|
        = (‖q.1.1 - q.1.2‖ ^ γ *
            |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)|) * (A * B) := by
          dsimp only [A, B]; ring
      _ ≤ (‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)|) *
            (A ^ 2 + B ^ 2) := mul_le_mul_of_nonneg_left hAB hKnn
      _ = _ := by rw [hA2, hB2]; ring
  exact hint_G0.congr hae_G

lemma integral_guoLinearK2GainProf_mul_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_even : ∀ s, φ (-s) = φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    (∫ v, guoLinearK2GainProf d γ φ g v * h v) =
      ∫ v, g v * guoLinearK2GainProf d γ φ h v := by
  let G (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
      (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    ‖q.1.1 - q.1.2‖ ^ γ * φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      Real.sqrt (standardMaxwellian d q.1.2) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2)) *
      f₁ (elasticPostVel q.1.1 q.1.2 q.2) * f₂ q.1.1
  have hGgh := integrable_k2GainProf_triple hd hγ₀ hb hφ_meas hφ_even hφ_int hg hh
  have hGhg := integrable_k2GainProf_triple hd hγ₀ hb hφ_meas hφ_even hφ_int hh hg
  have h_eq : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b f₁ → guoNuMem d γ b f₂ →
      Integrable (G f₁ f₂) ((volume.prod volume).prod (sphereSurfaceMeasure d)) →
      (∫ v, guoLinearK2GainProf d γ φ f₁ v * f₂ v) =
        ∫ q, G f₁ f₂ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    intro f₁ f₂ hf₁ hf₂ hGf
    have hinner := (integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb hφ_meas hφ_even
      hφ_int hf₁).1
    have hGf_assoc : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G f₁ f₂ ((r.1, r.2.1), r.2.2))
        (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
      ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
        MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := G f₁ f₂)).mpr hGf
    have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (G f₁ f₂)
    have hcomp : (G f₁ f₂) ∘ MeasurableEquiv.prodAssoc.symm =
        fun r : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          G f₁ f₂ ((r.1, r.2.1), r.2.2) := rfl
    have h_v : (fun v ↦ guoLinearK2GainProf d γ φ f₁ v * f₂ v) =ᵐ[volume]
        fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          G f₁ f₂ ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
      filter_upwards [hinner] with v hv
      simp only [guoLinearK2GainProf_def]
      rw [← integral_prod _ hv, ← integral_mul_const]
    rw [integral_congr_ae h_v, ← integral_prod _ hGf_assoc]
    change (∫ r, G f₁ f₂ (MeasurableEquiv.prodAssoc.symm r)
        ∂(volume.prod (volume.prod (sphereSurfaceMeasure d)))) = _
    exact hassoc
  have h1 := h_eq hg hh hGgh
  have h2 := h_eq hh hg hGhg
  rw [h1, show (∫ v, g v * guoLinearK2GainProf d γ φ h v) =
      ∫ v, guoLinearK2GainProf d γ φ h v * g v from
    integral_congr_ae (.of_forall fun v ↦ mul_comm _ _), h2]
  have hswap : (fun q ↦ G h g (elasticTripleMap d q)) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)] G g h := by
    filter_upwards [ae_norm_eq_one_triple (d := d)] with q hq
    dsimp only [G]
    rw [elasticTripleMap_def]
    have hinv1 := elasticPostVel_involutive q.1.1 q.1.2 hq
    have hinv2 := elasticPostVelStar_involutive q.1.1 q.1.2 hq
    rw [norm_elasticPostVel_sub_eq q.1.1 q.1.2 hq, inner_elasticPostVel_sub_eq_neg q.1.1 q.1.2 hq,
      neg_div, hφ_even, hinv1, hinv2]
    ring
  have hmap : (∫ q, G h g (elasticTripleMap d q)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, G h g q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    have hmp := (measurePreserving_elasticTripleMap d).map_eq
    calc (∫ q, G h g (elasticTripleMap d q)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d)))
        = ∫ y, G h g y ∂Measure.map (elasticTripleMap d)
            ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
          (integral_map (measurePreserving_elasticTripleMap d).measurable.aemeasurable
            (by rw [hmp]; exact hGhg.aestronglyMeasurable)).symm
      _ = ∫ q, G h g q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rw [hmp]
  rw [← integral_congr_ae hswap, hmap]

lemma integral_guoLinearK2StarProf_mul_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    (∫ v, guoLinearK2StarProf d γ φ g v * h v) =
      ∫ v, g v * guoLinearK2StarProf d γ φ h v := by
  let G (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
      (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    ‖q.1.1 - q.1.2‖ ^ γ * φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      Real.sqrt (standardMaxwellian d q.1.2) *
      Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) *
      f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) * f₂ q.1.1
  have hGgh := integrable_k2StarProf_triple hd hγ₀ hb hφ_meas hφ_int hg hh
  have hGhg := integrable_k2StarProf_triple hd hγ₀ hb hφ_meas hφ_int hh hg
  have h_eq : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b f₁ → guoNuMem d γ b f₂ →
      Integrable (G f₁ f₂) ((volume.prod volume).prod (sphereSurfaceMeasure d)) →
      (∫ v, guoLinearK2StarProf d γ φ f₁ v * f₂ v) =
        ∫ q, G f₁ f₂ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    intro f₁ f₂ hf₁ hf₂ hGf
    have hinner := (integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb hφ_meas
      hφ_int hf₁).1
    have hGf_assoc : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G f₁ f₂ ((r.1, r.2.1), r.2.2))
        (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
      ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
        MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := G f₁ f₂)).mpr hGf
    have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (G f₁ f₂)
    have h_v : (fun v ↦ guoLinearK2StarProf d γ φ f₁ v * f₂ v) =ᵐ[volume]
        fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          G f₁ f₂ ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
      filter_upwards [hinner] with v hv
      simp only [guoLinearK2StarProf_def]
      rw [← integral_prod _ hv, ← integral_mul_const]
    rw [integral_congr_ae h_v, ← integral_prod _ hGf_assoc]
    change (∫ r, G f₁ f₂ (MeasurableEquiv.prodAssoc.symm r)
        ∂(volume.prod (volume.prod (sphereSurfaceMeasure d)))) = _
    exact hassoc
  have h1 := h_eq hg hh hGgh
  have h2 := h_eq hh hg hGhg
  rw [h1, show (∫ v, g v * guoLinearK2StarProf d γ φ h v) =
      ∫ v, guoLinearK2StarProf d γ φ h v * g v from
    integral_congr_ae (.of_forall fun v ↦ mul_comm _ _), h2]
  have hswap : (fun q ↦ G h g (elasticSwapTripleMap d q)) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)] G g h := by
    filter_upwards [ae_norm_eq_one_triple (d := d)] with q hq
    dsimp only [G]
    rw [elasticSwapTripleMap_def]
    have hinv := elasticCollisionSwapEquiv_involutive q.2 hq (q.1.1, q.1.2)
    have hinv1 : elasticPostVel (elasticPostVelStar q.1.1 q.1.2 q.2)
        (elasticPostVel q.1.1 q.1.2 q.2) q.2 = q.1.2 := congrArg Prod.snd hinv
    have hinv2 : elasticPostVelStar (elasticPostVelStar q.1.1 q.1.2 q.2)
        (elasticPostVel q.1.1 q.1.2 q.2) q.2 = q.1.1 := congrArg Prod.fst hinv
    rw [norm_elasticPostVelStar_sub_eq q.1.1 q.1.2 hq,
      inner_elasticPostVelStar_sub_eq q.1.1 q.1.2 hq, hinv1, hinv2]
    ring
  have hmap : (∫ q, G h g (elasticSwapTripleMap d q)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, G h g q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    have hmp := (measurePreserving_elasticSwapTripleMap d).map_eq
    calc (∫ q, G h g (elasticSwapTripleMap d q)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d)))
        = ∫ y, G h g y ∂Measure.map (elasticSwapTripleMap d)
            ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
          (integral_map (measurePreserving_elasticSwapTripleMap d).measurable.aemeasurable
            (by rw [hmp]; exact hGhg.aestronglyMeasurable)).symm
      _ = ∫ q, G h g q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rw [hmp]
  rw [← integral_congr_ae hswap, hmap]

private lemma integrable_k1_prod {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : guoNuMem d γ b f₁) (hf₂ : guoNuMem d γ b f₂) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gradCutoffConst d b * ‖p.1 - p.2‖ ^ γ *
        Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.2) *
        f₁ p.2 * f₂ p.1) (volume.prod volume) := by
  have hwt_sq := integrable_wt_sq_maxwellian d hγ₁
  have h1 := hf₁.mem_l2 hd hγ₀ hγ₁ hb
  have h2 := hf₂.mem_l2 hd hγ₀ hγ₁ hb
  have hF1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖p.1‖) ^ γ * Real.sqrt (standardMaxwellian d p.1)) ^ 2 * (f₁ p.2) ^ 2)
      (volume.prod volume) := hwt_sq.mul_prod h1
  have hF2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖p.2‖) ^ γ * Real.sqrt (standardMaxwellian d p.2)) ^ 2 * (f₂ p.1) ^ 2)
      (volume.prod volume) := (h2.mul_prod hwt_sq).congr (.of_forall fun p ↦ by ring)
  have hm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffConst d b * ‖p.1 - p.2‖ ^ γ *
          Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.2) *
          f₁ p.2 * f₂ p.1) (volume.prod volume) := by
    have hm0 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffConst d b * ‖p.1 - p.2‖ ^ γ *
          Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.2)) :=
      (((continuous_const.mul ((continuous_norm.comp
        (continuous_fst.sub continuous_snd)).rpow_const fun _ ↦ Or.inr hγ₀)).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_fst)).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_snd)).measurable
    exact (hm0.aestronglyMeasurable.mul hf₁.1.comp_snd).mul hf₂.1.comp_fst
  refine ((hF1.add hF2).const_mul (gradCutoffConst d b)).mono' hm (.of_forall fun p ↦ ?_)
  have hcb : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have hrel : ‖p.1 - p.2‖ ^ γ ≤ (1 + ‖p.1‖) ^ γ * (1 + ‖p.2‖) ^ γ := by
    calc ‖p.1 - p.2‖ ^ γ ≤ (‖p.1‖ + ‖p.2‖) ^ γ :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le p.1 p.2) hγ₀
      _ ≤ ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ^ γ :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg p.1, norm_nonneg p.2]) hγ₀
      _ = (1 + ‖p.1‖) ^ γ * (1 + ‖p.2‖) ^ γ := Real.mul_rpow (by positivity) (by positivity)
  let A : ℝ := (1 + ‖p.1‖) ^ γ * Real.sqrt (standardMaxwellian d p.1) * |f₁ p.2|
  let B : ℝ := (1 + ‖p.2‖) ^ γ * Real.sqrt (standardMaxwellian d p.2) * |f₂ p.1|
  have hAB : A * B ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hcb, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (sqrt_standardMaxwellian_pos _).le,
    abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
  dsimp only [Pi.add_apply]
  calc gradCutoffConst d b * ‖p.1 - p.2‖ ^ γ *
        Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.2) *
        |f₁ p.2| * |f₂ p.1|
      ≤ gradCutoffConst d b * ((1 + ‖p.1‖) ^ γ * (1 + ‖p.2‖) ^ γ) *
          Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.2) *
          |f₁ p.2| * |f₂ p.1| := by
        gcongr
    _ = gradCutoffConst d b * (A * B) := by dsimp only [A, B]; ring
    _ ≤ gradCutoffConst d b * (A ^ 2 + B ^ 2) := mul_le_mul_of_nonneg_left hAB hcb
    _ = gradCutoffConst d b *
          (((1 + ‖p.1‖) ^ γ * Real.sqrt (standardMaxwellian d p.1)) ^ 2 * (f₁ p.2) ^ 2 +
            ((1 + ‖p.2‖) ^ γ * Real.sqrt (standardMaxwellian d p.2)) ^ 2 * (f₂ p.1) ^ 2) := by
        simp only [A, B, mul_pow, sq_abs]

lemma integral_guoLinearK1_mul_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    (∫ v, guoLinearK1 d γ b g v * h v) = ∫ v, g v * guoLinearK1 d γ b h v := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    gradCutoffConst d b * ‖p.1 - p.2‖ ^ γ * Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d p.2) * g p.2 * h p.1
  have hPgh : Integrable F (volume.prod volume) := integrable_k1_prod hd hγ₀ hγ₁ hb hg hh
  have hL : (∫ v, guoLinearK1 d γ b g v * h v) = ∫ p, F p ∂(volume.prod volume) := by
    rw [integral_prod F hPgh]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [guoLinearK1_def, F]
    calc (gradCutoffConst d b * Real.sqrt (standardMaxwellian d v) *
            ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * g vStar) * h v
        = (gradCutoffConst d b * Real.sqrt (standardMaxwellian d v) * h v) *
            ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * g vStar := by ring
      _ = ∫ vStar, (gradCutoffConst d b * Real.sqrt (standardMaxwellian d v) * h v) *
            (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * g vStar) :=
          (integral_const_mul _ _).symm
      _ = ∫ vStar, gradCutoffConst d b * ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d v) *
            Real.sqrt (standardMaxwellian d vStar) * g vStar * h v :=
          integral_congr_ae (.of_forall fun vStar ↦ by ring)
  have hR : (∫ vStar, ∫ v, F (v, vStar)) = ∫ vStar, g vStar * guoLinearK1 d γ b h vStar := by
    refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
    simp only [guoLinearK1_def, F]
    calc (∫ v, gradCutoffConst d b * ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d v) *
            Real.sqrt (standardMaxwellian d vStar) * g vStar * h v)
        = ∫ v, (g vStar * (gradCutoffConst d b * Real.sqrt (standardMaxwellian d vStar))) *
            (‖vStar - v‖ ^ γ * Real.sqrt (standardMaxwellian d v) * h v) :=
          integral_congr_ae (.of_forall fun v ↦ by dsimp only; rw [norm_sub_rev v vStar]; ring)
      _ = g vStar * (gradCutoffConst d b * Real.sqrt (standardMaxwellian d vStar) *
            ∫ v, ‖vStar - v‖ ^ γ * Real.sqrt (standardMaxwellian d v) * h v) := by
          rw [integral_const_mul]; ring
  rw [hL, integral_prod_symm F hPgh, hR]

theorem integral_guoLinearK_mul_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    (∫ v, guoLinearK d γ b g v * h v) = ∫ v, g v * guoLinearK d γ b h v := by
  have hbs := isGradCutoffProfile_symCutoffProfile hb
  have hφ_int : IntegrableOn (fun s ↦ |symCutoffProfile b s| * gradProfileWeight d s)
      (Set.Icc (-1) 1) volume := by
    refine hbs.1.congr ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s _ ↦ ?_))
    dsimp only; rw [gradProfileWeight_def, abs_of_nonneg (symCutoffProfile_nonneg b s)]
  obtain ⟨C1, _, hK1⟩ := integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb
  obtain ⟨_, hm21, hint21, _⟩ := integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (fun s ↦ symCutoffProfile_neg b s) hφ_int hg
  obtain ⟨_, hm22, hint22, _⟩ := integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) hφ_int hg
  obtain ⟨hm1g, hint1g, _⟩ := hK1 hg
  obtain ⟨_, hm21h, hint21h, _⟩ := integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (fun s ↦ symCutoffProfile_neg b s) hφ_int hh
  obtain ⟨_, hm22h, hint22h, _⟩ := integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) hφ_int hh
  obtain ⟨hm1h, hint1h, _⟩ := hK1 hh
  have i21g := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm21 hint21 hh).1
  have i22g := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm22 hint22 hh).1
  have i1g := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm1g hint1g hh).1
  have i21h := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm21h hint21h hg).1
  have i22h := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm22h hint22h hg).1
  have i1h := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm1h hint1h hg).1
  have i21h' : Integrable (fun v ↦ g v * guoLinearK2GainProf d γ (symCutoffProfile b) h v)
      volume := i21h.congr (.of_forall fun v ↦ mul_comm _ _)
  have i22h' : Integrable (fun v ↦ g v * guoLinearK2StarProf d γ (symCutoffProfile b) h v)
      volume := i22h.congr (.of_forall fun v ↦ mul_comm _ _)
  have i1h' : Integrable (fun v ↦ g v * guoLinearK1 d γ b h v) volume :=
    i1h.congr (.of_forall fun v ↦ mul_comm _ _)
  have i12g : Integrable (fun v ↦ guoLinearK2GainProf d γ (symCutoffProfile b) g v * h v +
      guoLinearK2StarProf d γ (symCutoffProfile b) g v * h v) volume := i21g.add i22g
  have i12h' : Integrable (fun v ↦ g v * guoLinearK2GainProf d γ (symCutoffProfile b) h v +
      g v * guoLinearK2StarProf d γ (symCutoffProfile b) h v) volume := i21h'.add i22h'
  have s21 := integral_guoLinearK2GainProf_mul_eq hd hγ₀ hγ₁ hb (measurable_symCutoffProfile b)
    (fun s ↦ symCutoffProfile_neg b s) hφ_int hg hh
  have s22 := integral_guoLinearK2StarProf_mul_eq hd hγ₀ hγ₁ hb (measurable_symCutoffProfile b)
    hφ_int hg hh
  have s1 := integral_guoLinearK1_mul_eq hd hγ₀ hγ₁ hb hg hh
  have heqL : (fun v ↦ guoLinearK d γ b g v * h v) =
      fun v ↦ (guoLinearK2GainProf d γ (symCutoffProfile b) g v * h v +
        guoLinearK2StarProf d γ (symCutoffProfile b) g v * h v) -
        guoLinearK1 d γ b g v * h v := by
    ext v; simp only [guoLinearK_def, guoLinearK2Gain_def, guoLinearK2Star_def]; ring
  have heqR : (fun v ↦ g v * guoLinearK d γ b h v) =
      fun v ↦ (g v * guoLinearK2GainProf d γ (symCutoffProfile b) h v +
        g v * guoLinearK2StarProf d γ (symCutoffProfile b) h v) -
        g v * guoLinearK1 d γ b h v := by
    ext v; simp only [guoLinearK_def, guoLinearK2Gain_def, guoLinearK2Star_def]; ring
  rw [heqL, heqR, integral_sub i12g i1g, integral_add i21g i22g,
    integral_sub i12h' i1h', integral_add i21h' i22h', s21, s22, s1]

theorem integral_guoLinearL_mul_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    (∫ v, guoLinearL d γ b g v * h v) = ∫ v, g v * guoLinearL d γ b h v := by
  obtain ⟨_, _, hK_le⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
  obtain ⟨hmg, hintKg, _⟩ := hK_le hg
  obtain ⟨hmh, hintKh, _⟩ := hK_le hh
  have iKg := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hmg hintKg hh).1
  have iKh := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hmh hintKh hg).1
  have iKh' : Integrable (fun v ↦ g v * guoLinearK d γ b h v) volume :=
    iKh.congr (.of_forall fun v ↦ mul_comm _ _)
  have inu := hg.integrable_mul_nu hd hγ₀ hγ₁ hb hh
  have inu' : Integrable (fun v ↦ g v * (guoCollisionFreq d γ b v * h v)) volume :=
    inu.congr (.of_forall fun v ↦ by ring)
  have heqL : (fun v ↦ guoLinearL d γ b g v * h v) =
      fun v ↦ guoCollisionFreq d γ b v * g v * h v - guoLinearK d γ b g v * h v := by
    ext v; simp only [guoLinearL_def]; ring
  have heqR : (fun v ↦ g v * guoLinearL d γ b h v) =
      fun v ↦ g v * (guoCollisionFreq d γ b v * h v) - g v * guoLinearK d γ b h v := by
    ext v; simp only [guoLinearL_def]; ring
  rw [heqL, heqR, integral_sub inu iKg, integral_sub inu' iKh',
    integral_guoLinearK_mul_eq hd hγ₀ hγ₁ hb hg hh]
  congr 1
  exact integral_congr_ae (.of_forall fun v ↦ by ring)

end L2Symmetry

section PolyDecay

lemma exists_poly_decay_sqrt_standardMaxwellian (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      (1 + ‖v‖) ^ k * Real.sqrt (standardMaxwellian d v) ≤ C := by
  let a : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 4)
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨a * (2 : ℝ) ^ k * (1 + (4 : ℝ) ^ k * (Nat.factorial k : ℝ)), by positivity, fun v ↦ ?_⟩
  have hsqrt : Real.sqrt (standardMaxwellian d v) = a * Real.exp (-‖v‖ ^ 2 / 4) := by
    rw [standardMaxwellian_apply, globalMaxwellian_apply, Real.sqrt_mul (by positivity)]
    simp only [one_mul, mul_one, sub_zero]
    have hpow : Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ) / 2)) = a := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hexp : Real.sqrt (Real.exp (-‖v‖ ^ 2 / 2)) = Real.exp (-‖v‖ ^ 2 / 4) := by
      rw [← Real.exp_half]
      congr 1; ring
    rw [hpow, hexp]
  have h1norm : (1 + ‖v‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖v‖ ^ (2 * k)) := by
    rcases le_total ‖v‖ 1 with hv | hv
    · have h1v : 1 + ‖v‖ ≤ 2 := by linarith
      calc (1 + ‖v‖) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1v k
        _ ≤ (2 : ℝ) ^ k * (1 + ‖v‖ ^ (2 * k)) :=
            le_mul_of_one_le_right (by positivity)
              (by linarith [pow_nonneg (norm_nonneg v) (2 * k)])
    · have hv2 : ‖v‖ ≤ ‖v‖ ^ 2 := by nlinarith
      have h1v : 1 + ‖v‖ ≤ 2 * ‖v‖ ^ 2 := by linarith
      calc (1 + ‖v‖) ^ k ≤ (2 * ‖v‖ ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h1v k
        _ = (2 : ℝ) ^ k * ‖v‖ ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm 2 k]
        _ ≤ (2 : ℝ) ^ k * (1 + ‖v‖ ^ (2 * k)) := by gcongr; linarith
  have hexp_term : (‖v‖ ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (‖v‖ ^ 2 / 4) :=
    (Real.sum_le_exp_of_nonneg (by positivity) (k + 1)).trans' <|
      Finset.single_le_sum
        (fun i _ ↦ div_nonneg (pow_nonneg (div_nonneg (sq_nonneg ‖v‖) (by norm_num)) i)
          (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hpoly_exp : ‖v‖ ^ (2 * k) * Real.exp (-‖v‖ ^ 2 / 4) ≤
      (4 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
    have h4 : (‖v‖ ^ 2 / 4) ^ k * (4 : ℝ) ^ k = ‖v‖ ^ (2 * k) := by
      rw [← mul_pow, div_mul_cancel₀ _ (by norm_num), ← pow_mul, mul_comm 2 k]
    have hmul : (‖v‖ ^ 2 / 4) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (‖v‖ ^ 2 / 4) := by
      have hf : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact (div_le_iff₀ hf).mp hexp_term |>.trans_eq (mul_comm _ _)
    have hexp_neg : Real.exp (-‖v‖ ^ 2 / 4) = (Real.exp (‖v‖ ^ 2 / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [← h4, hexp_neg]
    calc (‖v‖ ^ 2 / 4) ^ k * (4 : ℝ) ^ k * (Real.exp (‖v‖ ^ 2 / 4))⁻¹
        ≤ ((Nat.factorial k : ℝ) * Real.exp (‖v‖ ^ 2 / 4)) * (4 : ℝ) ^ k *
            (Real.exp (‖v‖ ^ 2 / 4))⁻¹ := by gcongr
      _ = (4 : ℝ) ^ k * (Nat.factorial k : ℝ) *
            (Real.exp (‖v‖ ^ 2 / 4) * (Real.exp (‖v‖ ^ 2 / 4))⁻¹) := by ring
      _ = (4 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
          rw [mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  rw [hsqrt]
  calc (1 + ‖v‖) ^ k * (a * Real.exp (-‖v‖ ^ 2 / 4))
      ≤ ((2 : ℝ) ^ k * (1 + ‖v‖ ^ (2 * k))) * (a * Real.exp (-‖v‖ ^ 2 / 4)) := by gcongr
    _ = a * (2 : ℝ) ^ k * (Real.exp (-‖v‖ ^ 2 / 4) +
          ‖v‖ ^ (2 * k) * Real.exp (-‖v‖ ^ 2 / 4)) := by ring
    _ ≤ a * (2 : ℝ) ^ k * (1 + (4 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
        gcongr
        exact Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖v‖; linarith)

end PolyDecay

end MeasureTheory
