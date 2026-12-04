module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDeriv

/-!
# Quarter-Maxwellian Decay and Split Linearized Collision Operators

1. Quarter-Maxwellian weight $q_{\mathcal{M}}(v) = \mathcal{M}(v)^{1/4}$ (`qM`), its Gaussian
   identity, translation shift bound, polynomial absorption, and elastic collision conservation.
2. Smooth quarter-Maxwellian decay predicate `HasQMDecay`, closed under velocity derivatives and
   satisfied by $\sqrt{\mathcal{M}}$.
3. Split collision operators `guoK1Split`, `guoK2GainSplit`, `guoK2StarSplit`, and `guoKSplit`
   with weighted $L^2_\nu \to L^2_{\nu^{-1}}$ operator bounds.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

section QuarterMaxwellian

/-- Quarter-Maxwellian weight $q_{\mathcal{M}}(v) = \mathcal{M}(v)^{1/4}$. -/
noncomputable def qM (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (Real.sqrt (standardMaxwellian d v))

@[simp]
lemma qM_def (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    qM d v = Real.sqrt (Real.sqrt (standardMaxwellian d v)) := rfl

lemma qM_pos {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 < qM d v :=
  Real.sqrt_pos.mpr (sqrt_standardMaxwellian_pos v)

lemma qM_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (qM d v) ^ 2 = Real.sqrt (standardMaxwellian d v) :=
  Real.sq_sqrt (sqrt_standardMaxwellian_pos v).le

lemma qM_le_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : qM d v ≤ 1 := by
  rw [qM_def, Real.sqrt_le_one]
  exact sqrt_standardMaxwellian_le_one v

lemma contDiff_qM (d : ℕ) : ContDiff ℝ ∞ (qM d) :=
  (contDiff_sqrt_standardMaxwellian d).sqrt fun v ↦ (sqrt_standardMaxwellian_pos v).ne'

lemma qM_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    qM d v = (2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (-‖v‖ ^ 2 / 8) := by
  rw [qM_def, sqrt_standardMaxwellian_eq,
    Real.sqrt_mul (Real.rpow_nonneg (by positivity) _)]
  have h1 : Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ) / 4)) =
      (2 * Real.pi) ^ (-(d : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have h2 : Real.sqrt (Real.exp (-‖v‖ ^ 2 / 4)) = Real.exp (-‖v‖ ^ 2 / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1; ring
  rw [h1, h2]

lemma qM_eq_smul_standardMaxwellian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    qM d v = (2 * Real.pi) ^ (3 * (d : ℝ) / 8) *
      standardMaxwellian d ((1 / 2 : ℝ) • v) := by
  rw [qM_eq, standardMaxwellian_apply,
    globalMaxwellian_apply (d := d) (u := 0) (v := (1 / 2 : ℝ) • v)]
  simp only [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    one_mul, mul_one]
  have hexp : -(1 / 2 * ‖v‖) ^ 2 / 2 = -‖v‖ ^ 2 / 8 := by ring
  rw [hexp, ← mul_assoc, ← Real.rpow_add (by positivity)]
  congr 2; ring

lemma qM_elastic_mul {d : ℕ} (v vStar uω : EuclideanSpace ℝ (Fin d)) (hu : ‖uω‖ = 1) :
    qM d (elasticPostVel v vStar uω) * qM d (elasticPostVelStar v vStar uω) =
      qM d v * qM d vStar := by
  simp only [qM_def]
  rw [← Real.sqrt_mul (sqrt_standardMaxwellian_pos _).le,
    sqrt_standardMaxwellian_mul_elasticPostVel v vStar hu,
    Real.sqrt_mul (sqrt_standardMaxwellian_pos _).le]

lemma qM_shift_le {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) {s : ℝ}
    (hs : |s| ≤ 1) :
    qM d (w + s • EuclideanSpace.single j 1) ≤
      Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (-‖w‖ ^ 2 / 16) := by
  rw [qM_eq]
  have hnorm1 : ‖w‖ ≤ ‖w + s • EuclideanSpace.single j 1‖ + 1 := by
    have htri := norm_sub_le (w + s • EuclideanSpace.single j 1) (s • EuclideanSpace.single j 1)
    rw [add_sub_cancel_right] at htri
    have hsn : ‖s • EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      exact hs
    linarith
  have hsq : ‖w‖ ^ 2 ≤ 2 * ‖w + s • EuclideanSpace.single j 1‖ ^ 2 + 2 := by
    nlinarith [sq_nonneg (‖w + s • EuclideanSpace.single j 1‖ - 1), norm_nonneg w]
  have hexp : -‖w + s • EuclideanSpace.single j 1‖ ^ 2 / 8 ≤ 1 / 8 - ‖w‖ ^ 2 / 16 := by
    linarith
  have hneg : -(‖w‖ ^ 2 / 16) = -‖w‖ ^ 2 / 16 := by ring
  have hexp_eq : Real.exp (1 / 8 - ‖w‖ ^ 2 / 16) =
      Real.exp (1 / 8) * Real.exp (-‖w‖ ^ 2 / 16) := by
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, hneg]
  calc (2 * Real.pi) ^ (-(d : ℝ) / 8) *
        Real.exp (-‖w + s • EuclideanSpace.single j 1‖ ^ 2 / 8)
      ≤ (2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (1 / 8 - ‖w‖ ^ 2 / 16) := by
        gcongr
    _ = Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (-‖w‖ ^ 2 / 16) := by
        rw [hexp_eq]; ring

lemma integrable_rpow_norm_qM (d : ℕ) (p : ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) ^ p * qM d v) volume := by
  have hbase : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖(1 / 2 : ℝ) • v‖ ^ 2) ^ (max p 0) *
        ((2 * Real.pi) ^ (3 * (d : ℝ) / 8) *
          standardMaxwellian d ((1 / 2 : ℝ) • v))) volume := by
    have h1 := integrable_rpow_norm_standardMaxwellian d (max p 0)
    have h2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖(1 / 2 : ℝ) • v‖ ^ 2) ^ (max p 0) *
          standardMaxwellian d ((1 / 2 : ℝ) • v)) volume :=
      h1.comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)
    exact (h2.const_mul ((2 * Real.pi) ^ (3 * (d : ℝ) / 8))).congr
      (.of_forall fun v ↦ by ring)
  have hm : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) ^ p * qM d v) volume :=
    (((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun v ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖v‖))))).mul
      (contDiff_qM d).continuous).aestronglyMeasurable
  refine (hbase.const_mul ((4 : ℝ) ^ (max p 0))).mono' hm (.of_forall fun v ↦ ?_)
  have hnn : 0 ≤ (1 + ‖v‖ ^ 2) ^ p * qM d v :=
    mul_nonneg (Real.rpow_nonneg (by positivity) p) (qM_pos v).le
  rw [Real.norm_of_nonneg hnn, ← qM_eq_smul_standardMaxwellian v]
  have h4 : 1 + ‖v‖ ^ 2 ≤ 4 * (1 + ‖(1 / 2 : ℝ) • v‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [sq_nonneg ‖v‖]
  have hp1 : (1 + ‖v‖ ^ 2) ^ p ≤ (1 + ‖v‖ ^ 2) ^ (max p 0) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖]) (le_max_left p 0)
  have hp2 : (1 + ‖v‖ ^ 2) ^ (max p 0) ≤
      (4 * (1 + ‖(1 / 2 : ℝ) • v‖ ^ 2)) ^ (max p 0) :=
    Real.rpow_le_rpow (by positivity) h4 (le_max_right p 0)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hp2
  calc (1 + ‖v‖ ^ 2) ^ p * qM d v
      ≤ (4 ^ (max p 0) * (1 + ‖(1 / 2 : ℝ) • v‖ ^ 2) ^ (max p 0)) * qM d v :=
        mul_le_mul_of_nonneg_right (hp1.trans hp2) (qM_pos v).le
    _ = 4 ^ (max p 0) * ((1 + ‖(1 / 2 : ℝ) • v‖ ^ 2) ^ (max p 0) * qM d v) := by ring

lemma integrable_poly_mul_qM (d k : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖) ^ k * qM d v) volume := by
  have hbase := (integrable_rpow_norm_qM d k).const_mul ((2 : ℝ) ^ k)
  have hm : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖) ^ k * qM d v) volume :=
    (((continuous_const.add continuous_norm).pow k).mul
      (contDiff_qM d).continuous).aestronglyMeasurable
  refine hbase.mono' hm (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) k) (qM_pos v).le)]
  have h1 : 1 + ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
  have hk : (1 + ‖v‖) ^ k ≤ 2 ^ k * (1 + ‖v‖ ^ 2) ^ (k : ℝ) := by
    calc (1 + ‖v‖) ^ k ≤ (2 * (1 + ‖v‖ ^ 2)) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
      _ = 2 ^ k * (1 + ‖v‖ ^ 2) ^ k := by rw [mul_pow]
      _ = 2 ^ k * (1 + ‖v‖ ^ 2) ^ (k : ℝ) := by rw [Real.rpow_natCast]
  calc (1 + ‖v‖) ^ k * qM d v
      ≤ (2 ^ k * (1 + ‖v‖ ^ 2) ^ (k : ℝ)) * qM d v :=
        mul_le_mul_of_nonneg_right hk (qM_pos v).le
    _ = 2 ^ k * ((1 + ‖v‖ ^ 2) ^ (k : ℝ) * qM d v) := by ring

lemma exists_poly_mul_qM_le (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : EuclideanSpace ℝ (Fin d), (1 + ‖v‖) ^ k * qM d v ≤ C := by
  let C : ℝ := 2 ^ k * (1 + (k.factorial : ℝ) * (8 : ℝ) ^ k)
  refine ⟨C, by positivity, fun v ↦ ?_⟩
  by_cases hv : ‖v‖ ≤ 1
  · have h1 : (1 + ‖v‖) ^ k ≤ 2 ^ k := by
      calc (1 + ‖v‖) ^ k ≤ (1 + 1 : ℝ) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k := by norm_num
    have hC1 : (2 : ℝ) ^ k ≤ C := by
      dsimp only [C]
      have hkf : 0 ≤ (k.factorial : ℝ) * (8 : ℝ) ^ k := by positivity
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    calc (1 + ‖v‖) ^ k * qM d v
        ≤ 2 ^ k * 1 := mul_le_mul h1 (qM_le_one v) (qM_pos v).le (by positivity)
      _ = 2 ^ k := mul_one _
      _ ≤ C := hC1
  · have hv1 : 1 < ‖v‖ := lt_of_not_ge hv
    have h1 : (1 + ‖v‖) ^ k ≤ 2 ^ k * (‖v‖ ^ 2) ^ k := by
      have h12 : 1 + ‖v‖ ≤ 2 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
      calc (1 + ‖v‖) ^ k ≤ (2 * ‖v‖ ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h12 k
        _ = 2 ^ k * (‖v‖ ^ 2) ^ k := mul_pow _ _ _
    have hexp_pow : (‖v‖ ^ 2 / 8) ^ k / k.factorial ≤ Real.exp (‖v‖ ^ 2 / 8) :=
      Real.pow_div_factorial_le_exp (‖v‖ ^ 2 / 8) (by positivity) k
    have hpow_le : (‖v‖ ^ 2) ^ k ≤
        (k.factorial : ℝ) * 8 ^ k * Real.exp (‖v‖ ^ 2 / 8) := by
      have hkpos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hmul := (div_le_iff₀ hkpos).mp hexp_pow
      have heq : (‖v‖ ^ 2) ^ k = (‖v‖ ^ 2 / 8) ^ k * 8 ^ k := by
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      rw [heq]
      calc (‖v‖ ^ 2 / 8) ^ k * 8 ^ k ≤ (Real.exp (‖v‖ ^ 2 / 8) * k.factorial) * 8 ^ k :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (k.factorial : ℝ) * 8 ^ k * Real.exp (‖v‖ ^ 2 / 8) := by ring
    have hq_le : qM d v ≤ Real.exp (-‖v‖ ^ 2 / 8) := by
      rw [qM_eq]
      have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 8) ≤ 1 := by
        have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        exact Real.rpow_le_one_of_one_le_of_nonpos h2pi
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      simpa using mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le
    have hexp_prod : Real.exp (‖v‖ ^ 2 / 8) * Real.exp (-‖v‖ ^ 2 / 8) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (1 + ‖v‖) ^ k * qM d v
        ≤ (2 ^ k * (‖v‖ ^ 2) ^ k) * Real.exp (-‖v‖ ^ 2 / 8) :=
          mul_le_mul h1 hq_le (qM_pos v).le (by positivity)
      _ ≤ (2 ^ k * ((k.factorial : ℝ) * 8 ^ k * Real.exp (‖v‖ ^ 2 / 8))) *
            Real.exp (-‖v‖ ^ 2 / 8) := by gcongr
      _ = 2 ^ k * ((k.factorial : ℝ) * 8 ^ k) *
            (Real.exp (‖v‖ ^ 2 / 8) * Real.exp (-‖v‖ ^ 2 / 8)) := by ring
      _ = 2 ^ k * ((k.factorial : ℝ) * 8 ^ k) := by rw [hexp_prod, mul_one]
      _ ≤ C := by dsimp only [C]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]

lemma integral_norm_sub_rpow_mul_sqrt_maxwellian_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun vStar ↦
        ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) volume ∧
      (∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) ≤
        C * guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hint_star : Integrable
      (fun vStar : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) volume :=
    integrable_one_add_norm_rpow_mul_sqrt_maxwellian γ
  let I : ℝ := ∫ vStar : EuclideanSpace ℝ (Fin d),
    (1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)
  have hI_nn : 0 ≤ I :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (sqrt_standardMaxwellian_pos _).le
  refine ⟨I / ν₀, div_nonneg hI_nn hν₀.le, fun v ↦ ?_⟩
  have hdom : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖) ^ γ *
        ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar))) volume :=
    hint_star.const_mul ((1 + ‖v‖) ^ γ)
  have hm : AEStronglyMeasurable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) volume :=
    (((continuous_const.sub continuous_id).norm.measurable.pow_const γ).aestronglyMeasurable.mul
      (contDiff_sqrt_standardMaxwellian d).continuous.aestronglyMeasurable)
  have hint_v : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) volume := by
    refine hdom.mono' hm (.of_forall fun vStar ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (sqrt_standardMaxwellian_pos _).le)]
    calc ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)
        ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ *
            Real.sqrt (standardMaxwellian d vStar) :=
          mul_le_mul_of_nonneg_right (norm_sub_rpow_le_one_add hγ₀ v vStar)
            (sqrt_standardMaxwellian_pos _).le
      _ = (1 + ‖v‖) ^ γ *
            ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) := by ring
  refine ⟨hint_v, ?_⟩
  have hmono : (∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) ≤
      (1 + ‖v‖) ^ γ * I := by
    rw [← integral_const_mul]
    refine integral_mono hint_v hdom fun vStar ↦ ?_
    calc ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)
        ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ *
            Real.sqrt (standardMaxwellian d vStar) :=
          mul_le_mul_of_nonneg_right (norm_sub_rpow_le_one_add hγ₀ v vStar)
            (sqrt_standardMaxwellian_pos _).le
      _ = (1 + ‖v‖) ^ γ *
            ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) := by ring
  calc (∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar))
      ≤ (1 + ‖v‖) ^ γ * I := hmono
    _ = (I / ν₀) * (ν₀ * (1 + ‖v‖) ^ γ) := by field_simp [hν₀.ne']
    _ ≤ (I / ν₀) * guoCollisionFreq d γ b v :=
        mul_le_mul_of_nonneg_left (hbd v).1 (div_nonneg hI_nn hν₀.le)

lemma integral_norm_sub_rpow_mul_qM_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun vStar ↦ ‖v - vStar‖ ^ γ * qM d vStar) volume ∧
      (∫ vStar, ‖v - vStar‖ ^ γ * qM d vStar) ≤ C * guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hint1 : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖vStar‖) * qM d vStar) volume := by
    simpa using integrable_poly_mul_qM d 1
  have hm_star : AEStronglyMeasurable
      (fun vStar : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖vStar‖) ^ γ * qM d vStar) volume :=
    (((continuous_const.add continuous_norm).rpow_const
      (fun _ ↦ Or.inl (by dsimp; positivity))).mul
      (contDiff_qM d).continuous).aestronglyMeasurable
  have hint_star : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖vStar‖) ^ γ * qM d vStar) volume := by
    refine hint1.mono' hm_star (.of_forall fun vStar ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (qM_pos _).le)]
    have h1 : (1 + ‖vStar‖) ^ γ ≤ (1 + ‖vStar‖) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg vStar]) hγ₁
    rw [Real.rpow_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (qM_pos _).le
  let I : ℝ := ∫ vStar : EuclideanSpace ℝ (Fin d), (1 + ‖vStar‖) ^ γ * qM d vStar
  have hI_nn : 0 ≤ I :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (qM_pos _).le
  refine ⟨I / ν₀, div_nonneg hI_nn hν₀.le, fun v ↦ ?_⟩
  have hdom := hint_star.const_mul ((1 + ‖v‖) ^ γ)
  have hm : AEStronglyMeasurable
      (fun vStar : EuclideanSpace ℝ (Fin d) ↦ ‖v - vStar‖ ^ γ * qM d vStar) volume :=
    (((continuous_const.sub continuous_id).norm.measurable.pow_const γ).aestronglyMeasurable.mul
      (contDiff_qM d).continuous.aestronglyMeasurable)
  have hint_v : Integrable
      (fun vStar : EuclideanSpace ℝ (Fin d) ↦ ‖v - vStar‖ ^ γ * qM d vStar) volume := by
    refine hdom.mono' hm (.of_forall fun vStar ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (qM_pos _).le)]
    calc ‖v - vStar‖ ^ γ * qM d vStar
        ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ * qM d vStar :=
          mul_le_mul_of_nonneg_right (norm_sub_rpow_le_one_add hγ₀ v vStar) (qM_pos _).le
      _ = (1 + ‖v‖) ^ γ * ((1 + ‖vStar‖) ^ γ * qM d vStar) := by ring
  refine ⟨hint_v, ?_⟩
  have hmono : (∫ vStar, ‖v - vStar‖ ^ γ * qM d vStar) ≤ (1 + ‖v‖) ^ γ * I := by
    rw [← integral_const_mul]
    refine integral_mono hint_v hdom fun vStar ↦ ?_
    calc ‖v - vStar‖ ^ γ * qM d vStar
        ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ * qM d vStar :=
          mul_le_mul_of_nonneg_right (norm_sub_rpow_le_one_add hγ₀ v vStar) (qM_pos _).le
      _ = (1 + ‖v‖) ^ γ * ((1 + ‖vStar‖) ^ γ * qM d vStar) := by ring
  calc (∫ vStar, ‖v - vStar‖ ^ γ * qM d vStar) ≤ (1 + ‖v‖) ^ γ * I := hmono
    _ = (I / ν₀) * (ν₀ * (1 + ‖v‖) ^ γ) := by field_simp [hν₀.ne']
    _ ≤ (I / ν₀) * guoCollisionFreq d γ b v :=
        mul_le_mul_of_nonneg_left (hbd v).1 (div_nonneg hI_nn hν₀.le)

end QuarterMaxwellian

section SmoothQMDecay

/-- Smooth function on $\mathbb{R}^d$ whose velocity multi-derivatives decay like
$q_{\mathcal{M}}$. -/
def HasQMDecay (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      |velOnlyMultiDeriv β f v| ≤ C * qM d v

lemma hasQMDecay_iff (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasQMDecay d f ↔
      ContDiff ℝ ∞ f ∧
        ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
          |velOnlyMultiDeriv β f v| ≤ C * qM d v := Iff.rfl

lemma HasQMDecay.velOnlyDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasQMDecay d f) (j : Fin d) : HasQMDecay d (_root_.MeasureTheory.velOnlyDeriv j f) := by
  refine ⟨?_, fun β ↦ ?_⟩
  · have h1 : _root_.MeasureTheory.velOnlyDeriv j f =
        _root_.MeasureTheory.velOnlyMultiDeriv (Pi.single j 1) f := by
      have hv := velOnlyMultiDeriv_velOnlyDeriv (0 : Fin d → ℕ) j hf.1
      simpa [velOnlyMultiDeriv_zero] using hv
    rw [h1]
    exact contDiff_infty.mpr fun m ↦ contDiff_velOnlyMultiDeriv _ (hf.1.of_le (by simp))
  · rw [velOnlyMultiDeriv_velOnlyDeriv β j hf.1]
    exact hf.2 (β + Pi.single j 1)

lemma HasQMDecay.velOnlyMultiDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasQMDecay d f) (β : Fin d → ℕ) :
    HasQMDecay d (_root_.MeasureTheory.velOnlyMultiDeriv β f) := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      HasQMDecay d (_root_.MeasureTheory.velOnlyMultiDeriv α f) from h (∑ i, β i) β rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
    subst hα0
    simpa [velOnlyMultiDeriv_zero] using hf
  | succ n ih =>
    intro α hα
    have hne : ∑ i, α i ≠ 0 := by omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let α' : Fin d → ℕ := fun r ↦ if r = j then α r - 1 else α r
    have hα_eq : α = α' + Pi.single j 1 := by
      ext r; dsimp only [α', Pi.add_apply]
      by_cases hr : r = j
      · subst hr; simp; omega
      · simp [hr]
    have hsum' : ∑ i, α' i = n := by
      have hs : ∑ i, (α' i + (Pi.single j 1 : Fin d → ℕ) i) = ∑ i, α' i + 1 := by
        rw [Finset.sum_add_distrib]; simp
      have hαs : ∑ i, α i = ∑ i, (α' i + (Pi.single j 1 : Fin d → ℕ) i) :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hα_eq i
      omega
    have hrec := ih α' hsum'
    rw [hα_eq, ← velOnlyMultiDeriv_velOnlyDeriv α' j hf.1]
    have hcomm : _root_.MeasureTheory.velOnlyMultiDeriv α'
        (_root_.MeasureTheory.velOnlyDeriv j f) =
        _root_.MeasureTheory.velOnlyDeriv j (_root_.MeasureTheory.velOnlyMultiDeriv α' f) := by
      rw [velOnlyMultiDeriv_velOnlyDeriv α' j hf.1,
        velOnlyDeriv_velOnlyMultiDeriv α' j (hf.1.of_le (by simp))]
    rw [hcomm]
    exact hrec.velOnlyDeriv j

lemma hasQMDecay_sqrt_standardMaxwellian (d : ℕ) :
    HasQMDecay d (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d v)) := by
  refine ⟨contDiff_sqrt_standardMaxwellian d, fun β ↦ ?_⟩
  obtain ⟨C1, hC1, hbd1⟩ := exists_velOnlyMultiDeriv_sqrt_maxwellian_bound (d := d) β
  obtain ⟨C2, hC2, hbd2⟩ := exists_poly_mul_qM_le d (∑ i, β i)
  refine ⟨C1 * C2, mul_nonneg hC1 hC2, fun v ↦ ?_⟩
  calc |velOnlyMultiDeriv β (fun w ↦ Real.sqrt (standardMaxwellian d w)) v|
      ≤ C1 * (1 + ‖v‖) ^ (∑ i, β i) * Real.sqrt (standardMaxwellian d v) := hbd1 v
    _ = C1 * (((1 + ‖v‖) ^ (∑ i, β i) * qM d v) * qM d v) := by
        rw [← qM_sq v, sq]; ring
    _ ≤ C1 * (C2 * qM d v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbd2 v) (qM_pos v).le) hC1
    _ = C1 * C2 * qM d v := by ring

end SmoothQMDecay

section SplitOperators

/-- Split Hilbert–Schmidt operator $K_1^{(f_1, f_2)} g(v)$. -/
noncomputable def guoK1Split (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gradCutoffConst d b * f₁ v *
    ∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * f₂ vStar * g vStar

lemma guoK1Split_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoK1Split d γ b f₁ f₂ g v =
      gradCutoffConst d b * f₁ v *
        ∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * f₂ vStar * g vStar := rfl

/-- Split first gain operator $K_{2,1}^{(\varphi; f_1, f_2)} g(v)$. -/
noncomputable def guoK2GainSplit (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar : EuclideanSpace ℝ (Fin d),
    ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        f₁ vStar * f₂ (elasticPostVelStar v vStar uω) *
        g (elasticPostVel v vStar uω) ∂sphereSurfaceMeasure d

lemma guoK2GainSplit_def (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoK2GainSplit d γ φ f₁ f₂ g v =
      ∫ vStar : EuclideanSpace ℝ (Fin d),
        ∫ uω : EuclideanSpace ℝ (Fin d),
          ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            f₁ vStar * f₂ (elasticPostVelStar v vStar uω) *
            g (elasticPostVel v vStar uω) ∂sphereSurfaceMeasure d := rfl

/-- Split second gain operator $K_{2,2}^{(\varphi; f_1, f_2)} g(v)$. -/
noncomputable def guoK2StarSplit (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar : EuclideanSpace ℝ (Fin d),
    ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        f₁ vStar * f₂ (elasticPostVel v vStar uω) *
        g (elasticPostVelStar v vStar uω) ∂sphereSurfaceMeasure d

lemma guoK2StarSplit_def (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoK2StarSplit d γ φ f₁ f₂ g v =
      ∫ vStar : EuclideanSpace ℝ (Fin d),
        ∫ uω : EuclideanSpace ℝ (Fin d),
          ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            f₁ vStar * f₂ (elasticPostVel v vStar uω) *
            g (elasticPostVelStar v vStar uω) ∂sphereSurfaceMeasure d := rfl

/-- Combined split linear collision operator $K^{(f_1, f_2)} = K_{2,1} + K_{2,2} - K_1$. -/
noncomputable def guoKSplit (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v +
    guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v -
    guoK1Split d γ b f₁ f₂ g v

lemma guoKSplit_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoKSplit d γ b f₁ f₂ g v =
      guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v +
        guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v -
        guoK1Split d γ b f₁ f₂ g v := rfl

lemma guoKSplit_sqrt_maxwellian (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g v =
      guoLinearK d γ b g v := rfl

private lemma integrable_triple_sqrtM_base {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (_hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (_hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (Cs : ℝ) (_hCs_nn : 0 ≤ Cs)
    (hCs_bd : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun vStar ↦ ‖v - vStar‖ ^ γ *
        Real.sqrt (standardMaxwellian d vStar)) volume ∧
      (∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) ≤
        Cs * guoCollisionFreq d γ b v)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
          Real.sqrt (standardMaxwellian d q.1.2) * (g q.1.1) ^ 2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d),
        ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
          Real.sqrt (standardMaxwellian d q.1.2) * (g q.1.1) ^ 2
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
      (gradProfileL1Norm d φ * Cs) * guoNuNormSq d γ b g := by
  let L1 : ℝ := gradProfileL1Norm d φ
  have hL1_nn : 0 ≤ L1 := gradProfileL1Norm_nonneg hd φ
  let F := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      Real.sqrt (standardMaxwellian d q.1.2) * (g q.1.1) ^ 2
  have hF_aem : AEStronglyMeasurable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    have hm1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ ‖q.1.1 - q.1.2‖ ^ γ) :=
      (continuous_norm.comp
        (continuous_fst.fst.sub (continuous_snd.comp continuous_fst))).measurable.pow_const γ
    have hm2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)|) :=
      (continuous_abs.measurable.comp hφ_meas).comp (continuous_inner.measurable.comp
        ((continuous_fst.fst.sub (continuous_snd.comp continuous_fst)).measurable.prodMk
          measurable_snd) |>.div
        (continuous_norm.comp
          (continuous_fst.fst.sub (continuous_snd.comp continuous_fst))).measurable)
    have hm3 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d q.1.2)) :=
      ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        (continuous_snd.comp continuous_fst)).measurable
    have hm4 : AEStronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) ↦ (g q.1.1) ^ 2)
        ((volume.prod volume).prod (sphereSurfaceMeasure d)) := ((hg.1.pow 2).comp_fst).comp_fst
    exact (((hm1.mul hm2).mul hm3).aestronglyMeasurable).mul hm4
  have hF_assoc : AEStronglyMeasurable
      (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F ((r.1, r.2.1), r.2.2))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    hF_aem.comp_quasiMeasurePreserving
      (measurePreserving_tripleAssoc d).symm.quasiMeasurePreserving
  have h_inner : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F ((v, p.1), p.2))
        (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), F ((v, p.1), p.2)
        ∂(volume.prod (sphereSurfaceMeasure d))) =
        L1 * (g v) ^ 2 *
          ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) := by
    intro v
    have hM := integrable_kernel_inner_mul_const hd hγ₀ hφ_meas hφ_int v
    have hF_v : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F ((v, p.1), p.2)) (volume.prod (sphereSurfaceMeasure d)) :=
      (hM.mul_const ((g v) ^ 2)).congr (.of_forall fun _ ↦ rfl)
    refine ⟨hF_v, ?_⟩
    rw [integral_prod _ hF_v]
    have hae : (fun vStar ↦ ∫ uω, F ((v, vStar), uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ (L1 * (g v) ^ 2) *
          (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      let e : EuclideanSpace ℝ (Fin d) := ‖v - vStar‖⁻¹ • (v - vStar)
      have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      have hinn : ∀ uω, inner ℝ (v - vStar) uω / ‖v - vStar‖ = inner ℝ e uω :=
        fun uω ↦ by simp [e, real_inner_smul_left]; ring
      have hsphere := (integrable_comp_inner_sphereSurfaceMeasure_of_integrableOn hd he
        (continuous_abs.measurable.comp hφ_meas) hφ_int).2
      have heq1 : (fun uω ↦ F ((v, vStar), uω)) = fun uω ↦
          (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * (g v) ^ 2) *
            (abs ∘ φ) (inner ℝ e uω) := by
        ext uω; simp only [F, hinn, Function.comp_apply]; ring
      rw [heq1, integral_const_mul, hsphere]
      simp only [L1, gradProfileL1Norm_def, Function.comp_apply, gradProfileWeight_def]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
  have houter_int : Integrable (fun v ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖F ((v, p.1), p.2)‖ ∂(volume.prod (sphereSurfaceMeasure d))) volume := by
    have hnn_F : ∀ (v : EuclideanSpace ℝ (Fin d))
        (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), 0 ≤ F ((v, p.1), p.2) :=
      fun v p ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
          (sqrt_standardMaxwellian_pos _).le) (sq_nonneg _)
    have heq : (fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖F ((v, p.1), p.2)‖ ∂(volume.prod (sphereSurfaceMeasure d))) =
        fun v ↦ L1 * (g v) ^ 2 *
          ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) := by
      ext v
      simp_rw [Real.norm_of_nonneg (hnn_F v _)]
      exact (h_inner v).2
    rw [heq]
    refine (hg.2.const_mul (L1 * Cs)).mono' ?_ (.of_forall fun v ↦ ?_)
    · have hm_v : AEStronglyMeasurable (fun v ↦ ∫ p, F ((v, p.1), p.2)
          ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
        hF_assoc.integral_prod_right'
      refine hm_v.congr (.of_forall fun v ↦ (h_inner v).2)
    · have hI_nn : 0 ≤
          ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (sqrt_standardMaxwellian_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hL1_nn (sq_nonneg _)) hI_nn)]
      have hIv := (hCs_bd v).2
      calc L1 * (g v) ^ 2 * ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)
          ≤ L1 * (g v) ^ 2 * (Cs * guoCollisionFreq d γ b v) := by gcongr
        _ = (L1 * Cs) * (guoCollisionFreq d γ b v * (g v) ^ 2) := by ring
  have hF_assoc_int : Integrable
      (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F ((r.1, r.2.1), r.2.2)) (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    (integrable_prod_iff hF_assoc).mpr ⟨.of_forall fun v ↦ (h_inner v).1, houter_int⟩
  have hF_int : Integrable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := F)).mp hF_assoc_int
  refine ⟨hF_int, ?_⟩
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding F
  rw [← hassoc]
  change (∫ r, F ((r.1, r.2.1), r.2.2)
      ∂(volume.prod (volume.prod (sphereSurfaceMeasure d)))) ≤ _
  rw [integral_prod _ hF_assoc_int]
  have heq : (fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) =
      fun v ↦ L1 * (g v) ^ 2 *
        ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) :=
    funext fun v ↦ (h_inner v).2
  rw [heq, guoNuNormSq_def, ← integral_const_mul]
  refine integral_mono ?_ (hg.2.const_mul (L1 * Cs)) fun v ↦ ?_
  · refine houter_int.congr (.of_forall fun v ↦ ?_)
    have hnn_F : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        0 ≤ F ((v, p.1), p.2) := fun p ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
        (sqrt_standardMaxwellian_pos _).le) (sq_nonneg _)
    simp_rw [Real.norm_of_nonneg (hnn_F _)]
    rw [(h_inner v).2]
  · have hIv := (hCs_bd v).2
    calc L1 * (g v) ^ 2 * ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)
        ≤ L1 * (g v) ^ 2 * (Cs * guoCollisionFreq d γ b v) := by gcongr
      _ = (L1 * Cs) * (guoCollisionFreq d γ b v * (g v) ^ 2) := by ring

private lemma integrable_inv_nu_sq_post_split_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (postF postG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ postF r.1 r.2.1 r.2.2))
    (hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ postG r.1 r.2.1 r.2.2))
    (T : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d))
    (hT_mp : MeasurePreserving T ((volume.prod volume).prod (sphereSurfaceMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hT_ae : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      (T q).1.1 = postG q.1.1 q.1.2 q.2 ∧ (T q).1.2 = postF q.1.1 q.1.2 q.2 ∧
      ‖(T q).1.1 - (T q).1.2‖ = ‖q.1.1 - q.1.2‖ ∧
      |φ (inner ℝ ((T q).1.1 - (T q).1.2) (T q).2 / ‖(T q).1.1 - (T q).1.2‖)| =
        |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)|) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ : ℝ},
        0 ≤ C₁ → 0 ≤ C₂ →
        Measurable f₁ → Measurable f₂ →
        (∀ v, |f₁ v| ≤ C₁ * qM d v) → (∀ v, |f₂ v| ≤ C₂ * qM d v) →
        guoNuMem d γ b g →
        let Kfn : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
          ∫ vStar : EuclideanSpace ℝ (Fin d), ∫ uω : EuclideanSpace ℝ (Fin d),
            ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
              f₁ vStar * f₂ (postF v vStar uω) * g (postG v vStar uω)
            ∂sphereSurfaceMeasure d
        (∀ᵐ v ∂volume, Integrable
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
                f₁ p.1 * f₂ (postF v p.1 p.2) * g (postG v p.1 p.2))
            (volume.prod (sphereSurfaceMeasure d))) ∧
        AEStronglyMeasurable Kfn volume ∧
        Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Kfn v) ^ 2) volume ∧
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Kfn v) ^ 2) ≤
          C0 * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g := by
  obtain ⟨Cs, hCs_nn, hCs_bd⟩ :=
    integral_norm_sub_rpow_mul_sqrt_maxwellian_le hd hγ₀ hγ₁ hb
  let L1 : ℝ := gradProfileL1Norm d φ
  have hL1_nn : 0 ≤ L1 := gradProfileL1Norm_nonneg hd φ
  refine ⟨L1 * Cs * (L1 * Cs), by positivity,
    fun {f₁ f₂ g C₁ C₂} hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg ↦ ?_⟩
  intro Kfn
  let g0 := hg.1.mk g
  have hg0_m : Measurable g0 := hg.1.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[volume] g0 := hg.1.ae_eq_mk
  have hg0_nu : guoNuMem d γ b g0 := ⟨hg0_m.aestronglyMeasurable, hg.2.congr (by
    filter_upwards [hg_ae] with v hv; rw [hv])⟩
  have hg0_sq : guoNuNormSq d γ b g0 = guoNuNormSq d γ b g := by
    refine integral_congr_ae ?_; filter_upwards [hg_ae] with v hv; rw [hv]
  obtain ⟨hF_base_int, hF_base_le⟩ :=
    integrable_triple_sqrtM_base hd hγ₀ hγ₁ hb hφ_meas hφ_int Cs hCs_nn hCs_bd hg0_nu
  let F_base := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      Real.sqrt (standardMaxwellian d q.1.2) * (g0 q.1.1) ^ 2
  let F_post := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      Real.sqrt (standardMaxwellian d (postF q.1.1 q.1.2 q.2)) *
      (g0 (postG q.1.1 q.1.2 q.2)) ^ 2
  have hF_post_ae : F_post =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ F_base (T q) := by
    filter_upwards [hT_ae] with q ⟨h1, h2, h3, h4⟩
    dsimp only [F_post, F_base]
    rw [← h4, ← h3, ← h1, ← h2]
  have hF_post_int : Integrable F_post ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (hT_mp.integrable_comp_of_integrable hF_base_int).congr hF_post_ae.symm
  have hF_post_int_le :
      (∫ q, F_post q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
        (L1 * Cs) * guoNuNormSq d γ b g := by
    have hcomp : (∫ q, F_base (T q) ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
        ∫ q, F_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
      have hm := hF_base_int.aestronglyMeasurable
      have hmp := hT_mp.map_eq
      calc (∫ q, F_base (T q) ∂((volume.prod volume).prod (sphereSurfaceMeasure d)))
          = ∫ y, F_base y
              ∂Measure.map T ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
            (integral_map hT_mp.measurable.aemeasurable (by rw [hmp]; exact hm)).symm
        _ = ∫ q, F_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rw [hmp]
    rw [integral_congr_ae hF_post_ae, hcomp, ← hg0_sq]
    exact hF_base_le
  have hF_post_assoc : Integrable
      (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F_post ((r.1, r.2.1), r.2.2))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := F_post)).mpr hF_post_int
  have hB2_ae_int : ∀ᵐ v ∂volume, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F_post ((v, p.1), p.2))
      (volume.prod (sphereSurfaceMeasure d)) := hF_post_assoc.prod_right_ae
  have hg_post_ae : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ g (postG q.1.1 q.1.2 q.2)) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ g0 (postG q.1.1 q.1.2 q.2) := by
    have h1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ g q.1.1) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)] fun q ↦ g0 q.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hg_ae)
    have hcomp := hT_mp.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [hcomp, hT_ae] with q hq ⟨hG, _⟩
    change g (T q).1.1 = g0 (T q).1.1 at hq
    rwa [hG] at hq
  have hg_post_assoc_ae : ∀ᵐ v ∂volume, ∀ᵐ p ∂(volume.prod (sphereSurfaceMeasure d)),
      g (postG v p.1 p.2) = g0 (postG v p.1 p.2) :=
    Measure.ae_ae_of_ae_prod
      ((measurePreserving_tripleAssoc d).symm.quasiMeasurePreserving.ae hg_post_ae)
  have hA2_all : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.sqrt (standardMaxwellian d p.1)) (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.sqrt (standardMaxwellian d p.1) ∂(volume.prod (sphereSurfaceMeasure d))) ≤
        (L1 * Cs) * guoCollisionFreq d γ b v := by
    intro v
    have hM := integrable_kernel_inner_mul_const hd hγ₀ hφ_meas hφ_int v
    refine ⟨hM, ?_⟩
    rw [integral_prod _ hM]
    have hae : (fun vStar ↦ ∫ uω, ‖v - vStar‖ ^ γ *
            |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| *
            Real.sqrt (standardMaxwellian d vStar) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ L1 * (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      let e : EuclideanSpace ℝ (Fin d) := ‖v - vStar‖⁻¹ • (v - vStar)
      have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      have hinn : ∀ uω, inner ℝ (v - vStar) uω / ‖v - vStar‖ = inner ℝ e uω :=
        fun uω ↦ by simp [e, real_inner_smul_left]; ring
      have hsphere := (integrable_comp_inner_sphereSurfaceMeasure_of_integrableOn hd he
        (continuous_abs.measurable.comp hφ_meas) hφ_int).2
      have heq1 : (fun uω ↦ ‖v - vStar‖ ^ γ *
            |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| *
            Real.sqrt (standardMaxwellian d vStar)) =
          fun uω ↦ (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) *
            (abs ∘ φ) (inner ℝ e uω) := by
        ext uω; simp only [hinn, Function.comp_apply]; ring
      rw [heq1, integral_const_mul, hsphere]
      simp only [L1, gradProfileL1Norm_def, Function.comp_apply, gradProfileWeight_def]; ring
    rw [integral_congr_ae hae, integral_const_mul]
    calc L1 * ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)
        ≤ L1 * (Cs * guoCollisionFreq d γ b v) :=
          mul_le_mul_of_nonneg_left (hCs_bd v).2 hL1_nn
      _ = (L1 * Cs) * guoCollisionFreq d γ b v := by ring
  let G0 := fun (v : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      f₁ p.1 * f₂ (postF v p.1 p.2) * g0 (postG v p.1 p.2)
  let G := fun (v : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      f₁ p.1 * f₂ (postF v p.1 p.2) * g (postG v p.1 p.2)
  have hG0_meas : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G0 r.1 r.2) := by
    have hm1 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ ‖r.1 - r.2.1‖ ^ γ) :=
      (continuous_norm.comp
        (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable.pow_const γ
    have hm2 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        φ (inner ℝ (r.1 - r.2.1) r.2.2 / ‖r.1 - r.2.1‖)) :=
      hφ_meas.comp (continuous_inner.measurable.comp
        ((continuous_fst.sub (continuous_fst.comp continuous_snd)).measurable.prodMk
          (measurable_snd.comp measurable_snd)) |>.div
        (continuous_norm.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable)
    have hm3 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ f₁ r.2.1) :=
      hf₁_m.comp (continuous_fst.comp continuous_snd).measurable
    have hm4 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f₂ (postF r.1 r.2.1 r.2.2)) :=
      hf₂_m.comp hcontF.measurable
    have hm5 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        g0 (postG r.1 r.2.1 r.2.2)) :=
      hg0_m.comp hcontG.measurable
    exact (((hm1.mul hm2).mul hm3).mul hm4).mul hm5
  have hG_ae_int : ∀ᵐ v ∂volume, Integrable (G0 v) (volume.prod (sphereSurfaceMeasure d)) ∧
      (guoCollisionFreq d γ b v)⁻¹ *
          (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (C₁ * C₂) ^ 2 * (L1 * Cs) *
          ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hB2_ae_int] with v hvB2
    let A := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        Real.sqrt (standardMaxwellian d p.1))
    let B := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        Real.sqrt (standardMaxwellian d (postF v p.1 p.2))) * |g0 (postG v p.1 p.2)|
    have hA2 : Integrable (fun p ↦ (A p) ^ 2) (volume.prod (sphereSurfaceMeasure d)) := by
      refine (hA2_all v).1.congr (.of_forall fun p ↦ ?_)
      exact (Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (abs_nonneg _)) (sqrt_standardMaxwellian_pos _).le)).symm
    have hB2 : Integrable (fun p ↦ (B p) ^ 2) (volume.prod (sphereSurfaceMeasure d)) := by
      refine hvB2.congr (.of_forall fun p ↦ ?_)
      dsimp only [B, F_post]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) γ)
        (abs_nonneg _)) (sqrt_standardMaxwellian_pos _).le), sq_abs]
    have hmG0 : AEStronglyMeasurable (G0 v) (volume.prod (sphereSurfaceMeasure d)) :=
      (hG0_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hAB_bnd : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖G0 v p‖ ≤ (C₁ * C₂) * (A p * B p) := fun p ↦ by
      have h1 : 0 ≤ ‖v - p.1‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
      have h2 : 0 ≤ |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| := abs_nonneg _
      have hsq : Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) *
          Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) =
          ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| :=
        Real.mul_self_sqrt (mul_nonneg h1 h2)
      have hqm1 : qM d p.1 = Real.sqrt (Real.sqrt (standardMaxwellian d p.1)) := rfl
      have hqm2 : qM d (postF v p.1 p.2) =
          Real.sqrt (Real.sqrt (standardMaxwellian d (postF v p.1 p.2))) := rfl
      have hAB_eq : A p * B p =
          ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
            qM d p.1 * qM d (postF v p.1 p.2) * |g0 (postG v p.1 p.2)| := by
        dsimp only [A, B]
        rw [Real.sqrt_mul (mul_nonneg h1 h2), Real.sqrt_mul (mul_nonneg h1 h2), ← hqm1, ← hqm2]
        calc (Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) *
                qM d p.1) *
              (Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) *
                qM d (postF v p.1 p.2) * |g0 (postG v p.1 p.2)|)
            = (Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) *
                Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|)) *
                qM d p.1 * qM d (postF v p.1 p.2) * |g0 (postG v p.1 p.2)| := by ring
          _ = _ := by rw [hsq]
      rw [hAB_eq]
      simp only [G0, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      calc ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
            |f₁ p.1| * |f₂ (postF v p.1 p.2)| * |g0 (postG v p.1 p.2)|
          ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
              (C₁ * qM d p.1) * (C₂ * qM d (postF v p.1 p.2)) * |g0 (postG v p.1 p.2)| := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (hf₁_bd p.1)
                (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))
                (hf₂_bd _) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
                  (mul_nonneg hC₁ (qM_pos _).le)))
              (abs_nonneg _)
        _ = C₁ * C₂ * (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
              qM d p.1 * qM d (postF v p.1 p.2) * |g0 (postG v p.1 p.2)|) := by ring
    have hAB_int : Integrable (fun p ↦ A p * B p) (volume.prod (sphereSurfaceMeasure d)) := by
      have hmAB : AEStronglyMeasurable (fun p ↦ A p * B p)
          (volume.prod (sphereSurfaceMeasure d)) := by
        have hmA : Measurable A :=
          ((continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
            |>.mul ((continuous_abs.measurable.comp hφ_meas).comp
              ((continuous_inner.measurable.comp
                ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd)).div
                (continuous_norm.comp
                  (continuous_const.sub continuous_fst)).measurable)) |>.mul
            ((contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_fst).measurable).sqrt
        have hmB : Measurable B :=
          (((continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
            |>.mul ((continuous_abs.measurable.comp hφ_meas).comp
              ((continuous_inner.measurable.comp
                ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd)).div
                (continuous_norm.comp
                  (continuous_const.sub continuous_fst)).measurable)) |>.mul
            ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp
              (hcontF.comp
                (continuous_const.prodMk continuous_id)).measurable)).sqrt).mul
            (continuous_abs.measurable.comp
              (hg0_m.comp (hcontG.comp (continuous_const.prodMk continuous_id)).measurable))
        exact (hmA.mul hmB).aestronglyMeasurable
      refine (hA2.add hB2).mono' hmAB (.of_forall fun p ↦ ?_)
      have hAnn : 0 ≤ A p := Real.sqrt_nonneg _
      have hBnn : 0 ≤ B p := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hAnn hBnn)]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (A p - B p)]
    have hG0_int : Integrable (G0 v) (volume.prod (sphereSurfaceMeasure d)) :=
      (hAB_int.const_mul (C₁ * C₂)).mono' hmG0 (.of_forall fun p ↦ hAB_bnd p)
    refine ⟨hG0_int, ?_⟩
    have hCS := integral_sq_mul_le hA2 hB2 hAB_int
    have hA2_le : (∫ p, (A p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) ≤
        (L1 * Cs) * guoCollisionFreq d γ b v := by
      have hid : (fun p ↦ (A p) ^ 2) = fun p ↦ ‖v - p.1‖ ^ γ *
          |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.sqrt (standardMaxwellian d p.1) := by
        ext p; exact Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (abs_nonneg _)) (sqrt_standardMaxwellian_pos _).le)
      rw [hid]; exact (hA2_all v).2
    have hB2_eq : (∫ p, (B p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) =
        ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [B, F_post]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) γ)
        (abs_nonneg _)) (sqrt_standardMaxwellian_pos _).le), sq_abs]
    have hle_abs : (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (C₁ * C₂) ^ 2 * (∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 := by
      have hnorm : |∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))| ≤
          (C₁ * C₂) * ∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d)) := by
        calc |∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))|
            = ‖∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ p, ‖G0 v p‖ ∂(volume.prod (sphereSurfaceMeasure d)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ p, (C₁ * C₂) * (A p * B p) ∂(volume.prod (sphereSurfaceMeasure d)) :=
              integral_mono hG0_int.norm (hAB_int.const_mul _) hAB_bnd
          _ = (C₁ * C₂) * ∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d)) :=
              integral_const_mul _ _
      rw [← sq_abs (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    have hB2_nn : 0 ≤ ∫ p, (B p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_le : (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (C₁ * C₂) ^ 2 * (L1 * Cs) * guoCollisionFreq d γ b v *
          ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
      calc (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2
          ≤ (C₁ * C₂) ^ 2 *
              (∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 := hle_abs
        _ ≤ (C₁ * C₂) ^ 2 * ((∫ p, (A p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) *
              (∫ p, (B p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d)))) :=
            mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
        _ ≤ (C₁ * C₂) ^ 2 * (((L1 * Cs) * guoCollisionFreq d γ b v) *
              (∫ p, (B p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d)))) := by
            gcongr
        _ = (C₁ * C₂) ^ 2 * (L1 * Cs) * guoCollisionFreq d γ b v *
              ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
            rw [hB2_eq]; ring
    rw [← div_eq_inv_mul, div_le_iff₀ hν_pos]
    calc (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2
        ≤ (C₁ * C₂) ^ 2 * (L1 * Cs) * guoCollisionFreq d γ b v *
            ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := hsq_le
      _ = ((C₁ * C₂) ^ 2 * (L1 * Cs) *
            ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) *
            guoCollisionFreq d γ b v := by ring
  have hG_int_ae : ∀ᵐ v ∂volume, Integrable (G v) (volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hG_ae_int, hg_post_assoc_ae] with v hv1 hv2
    refine hv1.1.congr ?_; filter_upwards [hv2] with p hp; simp only [G, G0, hp]
  have hK_eq_ae : Kfn =ᵐ[volume]
      fun v ↦ ∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hG_ae_int, hg_post_assoc_ae] with v hv1 hv2
    have hGv : Integrable (G v) (volume.prod (sphereSurfaceMeasure d)) := by
      refine hv1.1.congr ?_; filter_upwards [hv2] with p hp; simp only [G, G0, hp]
    have hG_eq : (fun p ↦ G v p) =ᵐ[volume.prod (sphereSurfaceMeasure d)] G0 v := by
      filter_upwards [hv2] with p hp; simp only [G, G0, hp]
    change (∫ vStar, ∫ uω, G v (vStar, uω) ∂sphereSurfaceMeasure d) = _
    rw [← integral_prod _ hGv]
    exact integral_congr_ae hG_eq
  have hm_K0 : AEStronglyMeasurable
      (fun v ↦ ∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hG0_meas.aestronglyMeasurable.integral_prod_right'
  have hm_K : AEStronglyMeasurable Kfn volume := hm_K0.congr hK_eq_ae.symm
  have hm_nu : AEStronglyMeasurable
      (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Kfn v) ^ 2) volume :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.inv
      |>.aestronglyMeasurable).mul (hm_K.pow 2)
  have h_rhs_int : Integrable (fun v ↦ (C₁ * C₂) ^ 2 * (L1 * Cs) *
      ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hF_post_assoc.integral_prod_left.const_mul _
  have h_inv_int :
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Kfn v) ^ 2) volume := by
    refine h_rhs_int.mono' hm_nu ?_
    filter_upwards [hG_ae_int, hK_eq_ae] with v hv_int hv_eq
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _)), hv_eq]
    exact hv_int.2
  refine ⟨hG_int_ae, hm_K, h_inv_int, ?_⟩
  have h_mono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Kfn v) ^ 2) ≤
      ∫ v, (C₁ * C₂) ^ 2 * (L1 * Cs) *
        ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
    refine integral_mono_ae h_inv_int h_rhs_int ?_
    filter_upwards [hG_ae_int, hK_eq_ae] with v hv_int hv_eq
    rw [hv_eq]; exact hv_int.2
  refine h_mono.trans ?_
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding F_post
  rw [integral_const_mul, ← integral_prod _ hF_post_assoc]
  erw [hassoc]
  calc (C₁ * C₂) ^ 2 * (L1 * Cs) *
        ∫ q, F_post q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))
      ≤ (C₁ * C₂) ^ 2 * (L1 * Cs) * ((L1 * Cs) * guoNuNormSq d γ b g) := by
        gcongr
    _ = L1 * Cs * (L1 * Cs) * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g := by ring

theorem integrable_inv_nu_sq_guoK2GainSplit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_even : ∀ s, φ (-s) = φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ : ℝ},
        0 ≤ C₁ → 0 ≤ C₂ → Measurable f₁ → Measurable f₂ →
        (∀ v, |f₁ v| ≤ C₁ * qM d v) → (∀ v, |f₂ v| ≤ C₂ * qM d v) →
        guoNuMem d γ b g →
        AEStronglyMeasurable (guoK2GainSplit d γ φ f₁ f₂ g) volume ∧
        Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2) volume ∧
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2) ≤
          C0 * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g := by
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hae_w : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      ‖q.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))
  have hT_ae : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      (elasticTripleMap d q).1.1 = elasticPostVel q.1.1 q.1.2 q.2 ∧
      (elasticTripleMap d q).1.2 = elasticPostVelStar q.1.1 q.1.2 q.2 ∧
      ‖(elasticTripleMap d q).1.1 - (elasticTripleMap d q).1.2‖ = ‖q.1.1 - q.1.2‖ ∧
      |φ (inner ℝ ((elasticTripleMap d q).1.1 - (elasticTripleMap d q).1.2)
          (elasticTripleMap d q).2 /
        ‖(elasticTripleMap d q).1.1 - (elasticTripleMap d q).1.2‖)| =
        |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| := by
    filter_upwards [hae_w] with q hq
    refine ⟨rfl, rfl, norm_elasticPostVel_sub_eq q.1.1 q.1.2 hq, ?_⟩
    simp only [elasticTripleMap_def, norm_elasticPostVel_sub_eq _ _ hq,
      inner_elasticPostVel_sub_eq_neg _ _ hq, neg_div, hφ_even]
  obtain ⟨C0, hC0, hmain⟩ :=
    integrable_inv_nu_sq_post_split_le hd hγ₀ hγ₁ hb hφ_meas hφ_int
      elasticPostVelStar elasticPostVel hcontF hcontG (elasticTripleMap d)
      (measurePreserving_elasticTripleMap d) hT_ae
  refine ⟨C0, hC0, fun h1 h2 m1 m2 b1 b2 hg ↦ ?_⟩
  have h := hmain h1 h2 m1 m2 b1 b2 hg
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem integrable_inv_nu_sq_guoK2StarSplit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ : ℝ},
        0 ≤ C₁ → 0 ≤ C₂ → Measurable f₁ → Measurable f₂ →
        (∀ v, |f₁ v| ≤ C₁ * qM d v) → (∀ v, |f₂ v| ≤ C₂ * qM d v) →
        guoNuMem d γ b g →
        AEStronglyMeasurable (guoK2StarSplit d γ φ f₁ f₂ g) volume ∧
        Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2) volume ∧
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2) ≤
          C0 * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g := by
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hae_w : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      ‖q.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))
  have hT_ae : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      (elasticSwapTripleMap d q).1.1 = elasticPostVelStar q.1.1 q.1.2 q.2 ∧
      (elasticSwapTripleMap d q).1.2 = elasticPostVel q.1.1 q.1.2 q.2 ∧
      ‖(elasticSwapTripleMap d q).1.1 - (elasticSwapTripleMap d q).1.2‖ =
        ‖q.1.1 - q.1.2‖ ∧
      |φ (inner ℝ ((elasticSwapTripleMap d q).1.1 - (elasticSwapTripleMap d q).1.2)
          (elasticSwapTripleMap d q).2 /
        ‖(elasticSwapTripleMap d q).1.1 - (elasticSwapTripleMap d q).1.2‖)| =
        |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| := by
    filter_upwards [hae_w] with q hq
    refine ⟨rfl, rfl, norm_elasticPostVelStar_sub_eq q.1.1 q.1.2 hq, ?_⟩
    simp only [elasticSwapTripleMap_def, norm_elasticPostVelStar_sub_eq _ _ hq,
      inner_elasticPostVelStar_sub_eq _ _ hq]
  obtain ⟨C0, hC0, hmain⟩ :=
    integrable_inv_nu_sq_post_split_le hd hγ₀ hγ₁ hb hφ_meas hφ_int
      elasticPostVel elasticPostVelStar hcontF hcontG (elasticSwapTripleMap d)
      (measurePreserving_elasticSwapTripleMap d) hT_ae
  refine ⟨C0, hC0, fun h1 h2 m1 m2 b1 b2 hg ↦ ?_⟩
  have h := hmain h1 h2 m1 m2 b1 b2 hg
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem integrable_inv_nu_sq_guoK1Split_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ : ℝ},
        0 ≤ C₁ → 0 ≤ C₂ → Measurable f₁ → Measurable f₂ →
        (∀ v, |f₁ v| ≤ C₁ * qM d v) → (∀ v, |f₂ v| ≤ C₂ * qM d v) →
        guoNuMem d γ b g →
        AEStronglyMeasurable (guoK1Split d γ b f₁ f₂ g) volume ∧
        Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
          (guoK1Split d γ b f₁ f₂ g v) ^ 2) volume ∧
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoK1Split d γ b f₁ f₂ g v) ^ 2) ≤
          C0 * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hcb : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
  have hI_star : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖vStar‖) ^ γ * qM d vStar) ^ 2 / guoCollisionFreq d γ b vStar) volume := by
    have hq_poly := integrable_poly_mul_qM d 2
    have hm : AEStronglyMeasurable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖vStar‖) ^ γ * qM d vStar) ^ 2 / guoCollisionFreq d γ b vStar) volume :=
      ((((continuous_const.add continuous_norm).rpow_const
        (fun _ ↦ Or.inl (by dsimp; positivity))).mul (contDiff_qM d).continuous).pow 2 |>.div
        (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous (fun v ↦
          (lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ))
            (hbd v).1).ne')).aestronglyMeasurable
    refine (hq_poly.const_mul ν₀⁻¹).mono' hm (.of_forall fun vStar ↦ ?_)
    have hν_pos : 0 < guoCollisionFreq d γ b vStar :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd vStar).1
    have hpow : (1 + ‖vStar‖) ^ (2 * γ) ≤ (1 + ‖vStar‖) ^ 2 := by
      calc (1 + ‖vStar‖) ^ (2 * γ) ≤ (1 + ‖vStar‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg vStar]) (by linarith)
        _ = (1 + ‖vStar‖) ^ 2 := Real.rpow_natCast _ 2
    have hsq_rpow : ((1 + ‖vStar‖) ^ γ) ^ 2 = (1 + ‖vStar‖) ^ (2 * γ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hν_pos.le)]
    calc ((1 + ‖vStar‖) ^ γ * qM d vStar) ^ 2 / guoCollisionFreq d γ b vStar
        = ((1 + ‖vStar‖) ^ (2 * γ) * (qM d vStar) ^ 2) / guoCollisionFreq d γ b vStar := by
          rw [mul_pow, hsq_rpow]
      _ ≤ ((1 + ‖vStar‖) ^ 2 * qM d vStar) / ν₀ := by
          refine div_le_div₀ (mul_nonneg (sq_nonneg _) (qM_pos _).le)
            (mul_le_mul hpow ?_ (sq_nonneg _) (by positivity)) hν₀ ?_
          · calc (qM d vStar) ^ 2 = qM d vStar * qM d vStar := sq _
              _ ≤ 1 * qM d vStar := mul_le_mul_of_nonneg_right (qM_le_one vStar) (qM_pos _).le
              _ = qM d vStar := one_mul _
          · calc ν₀ = ν₀ * 1 := (mul_one _).symm
              _ ≤ ν₀ * (1 + ‖vStar‖) ^ γ := mul_le_mul_of_nonneg_left
                  (Real.one_le_rpow (by linarith [norm_nonneg vStar]) hγ₀) hν₀.le
              _ ≤ guoCollisionFreq d γ b vStar := (hbd vStar).1
      _ = ν₀⁻¹ * ((1 + ‖vStar‖) ^ 2 * qM d vStar) := by rw [div_eq_inv_mul]
  let Jstar : ℝ := ∫ vStar : EuclideanSpace ℝ (Fin d),
    ((1 + ‖vStar‖) ^ γ * qM d vStar) ^ 2 / guoCollisionFreq d γ b vStar
  have hI_v : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ γ * qM d v) ^ 2) volume := by
    refine hI_star.congr (.of_forall fun v ↦ ?_); dsimp only; rw [div_eq_inv_mul, mul_comm]
  let Jv : ℝ := ∫ v : EuclideanSpace ℝ (Fin d),
    (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ γ * qM d v) ^ 2
  have hJstar_nn : 0 ≤ Jstar := integral_nonneg fun vStar ↦ by
    have hν_pos : 0 < guoCollisionFreq d γ b vStar :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd vStar).1
    exact div_nonneg (sq_nonneg _) hν_pos.le
  have hJv_nn : 0 ≤ Jv := integral_nonneg fun v ↦ by
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    exact mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _)
  refine ⟨gradCutoffConst d b ^ 2 * Jv * Jstar, by positivity,
    fun {f₁ f₂ g C₁ C₂} hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg ↦ ?_⟩
  let A := fun vStar : EuclideanSpace ℝ (Fin d) ↦
    ((1 + ‖vStar‖) ^ γ * qM d vStar) / Real.sqrt (guoCollisionFreq d γ b vStar)
  let B := fun vStar : EuclideanSpace ℝ (Fin d) ↦
    Real.sqrt (guoCollisionFreq d γ b vStar) * |g vStar|
  have hA2 : Integrable (fun vStar ↦ (A vStar) ^ 2) volume := by
    refine hI_star.congr (.of_forall fun vStar ↦ ?_)
    have hν_pos : 0 < guoCollisionFreq d γ b vStar :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd vStar).1
    dsimp only [A]; rw [div_pow, Real.sq_sqrt hν_pos.le]
  have hB2 : Integrable (fun vStar ↦ (B vStar) ^ 2) volume := by
    refine hg.2.congr (.of_forall fun vStar ↦ ?_)
    have hν_pos : 0 < guoCollisionFreq d γ b vStar :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd vStar).1
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt hν_pos.le, sq_abs]
  have hAB_int : Integrable (fun vStar ↦ A vStar * B vStar) volume := by
    have hmAB : AEStronglyMeasurable (fun vStar ↦ A vStar * B vStar) volume :=
      ((((((continuous_const.add continuous_norm).rpow_const
        (fun _ ↦ Or.inl (by dsimp; positivity))).mul (contDiff_qM d).continuous).div
        ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.sqrt) (fun vStar ↦
          (Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hν₀
            (Real.rpow_pos_of_pos (by positivity) γ))
            (hbd vStar).1)).ne')).aestronglyMeasurable).mul
        ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.sqrt.aestronglyMeasurable.mul
          hg.1.norm))
    refine (hA2.add hB2).mono' hmAB (.of_forall fun vStar ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (qM_pos _).le) (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (A vStar - B vStar)]
  have hCS := integral_sq_mul_le hA2 hB2 hAB_int
  have hA2_eq : (∫ vStar, (A vStar) ^ 2) = Jstar := by
    refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
    have hν_pos : 0 < guoCollisionFreq d γ b vStar :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd vStar).1
    dsimp only [A]; rw [div_pow, Real.sq_sqrt hν_pos.le]
  have hB2_eq : (∫ vStar, (B vStar) ^ 2) = guoNuNormSq d γ b g := by
    rw [guoNuNormSq_def]
    refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
    have hν_pos : 0 < guoCollisionFreq d γ b vStar :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd vStar).1
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt hν_pos.le, sq_abs]
  rw [hA2_eq, hB2_eq] at hCS
  have hpt : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂ vStar * g vStar) volume ∧
      |guoK1Split d γ b f₁ f₂ g v| ≤ gradCutoffConst d b * (C₁ * C₂) *
        ((1 + ‖v‖) ^ γ * qM d v) * ∫ vStar, A vStar * B vStar := by
    intro v
    have hdom_v : ∀ vStar : EuclideanSpace ℝ (Fin d),
        ‖‖v - vStar‖ ^ γ * f₂ vStar * g vStar‖ ≤
          C₂ * (1 + ‖v‖) ^ γ * (A vStar * B vStar) := by
      intro vStar
      have hν_pos : 0 < guoCollisionFreq d γ b vStar :=
        lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd vStar).1
      have hsqν := Real.sqrt_pos.mpr hν_pos
      have hAB_eq : A vStar * B vStar = (1 + ‖vStar‖) ^ γ * qM d vStar * |g vStar| := by
        dsimp only [A, B]; field_simp [hsqν.ne']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ),
        hAB_eq]
      calc ‖v - vStar‖ ^ γ * |f₂ vStar| * |g vStar|
          ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * (C₂ * qM d vStar) * |g vStar| := by
            gcongr
            · exact norm_sub_rpow_le_one_add hγ₀ v vStar
            · exact hf₂_bd vStar
        _ = C₂ * (1 + ‖v‖) ^ γ * ((1 + ‖vStar‖) ^ γ * qM d vStar * |g vStar|) := by ring
    have hm_v : AEStronglyMeasurable
        (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂ vStar * g vStar) volume :=
      (((continuous_const.sub continuous_id).norm.measurable.pow_const γ).aestronglyMeasurable.mul
        hf₂_m.aestronglyMeasurable).mul hg.1
    have hint_v : Integrable (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂ vStar * g vStar) volume :=
      (hAB_int.const_mul (C₂ * (1 + ‖v‖) ^ γ)).mono' hm_v (.of_forall hdom_v)
    refine ⟨hint_v, ?_⟩
    have hnorm_int : |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar| ≤
        C₂ * (1 + ‖v‖) ^ γ * ∫ vStar, A vStar * B vStar := by
      calc |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar|
          = ‖∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ vStar, ‖‖v - vStar‖ ^ γ * f₂ vStar * g vStar‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ vStar, C₂ * (1 + ‖v‖) ^ γ * (A vStar * B vStar) :=
            integral_mono hint_v.norm (hAB_int.const_mul _) hdom_v
        _ = C₂ * (1 + ‖v‖) ^ γ * ∫ vStar, A vStar * B vStar := integral_const_mul _ _
    have hAB_nn : 0 ≤ ∫ vStar, A vStar * B vStar :=
      integral_nonneg fun vStar ↦ mul_nonneg
        (div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (qM_pos _).le)
          (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    rw [guoK1Split_def, abs_mul, abs_mul, abs_of_nonneg hcb.le]
    calc gradCutoffConst d b * |f₁ v| * |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar|
        ≤ gradCutoffConst d b * (C₁ * qM d v) *
            (C₂ * (1 + ‖v‖) ^ γ * ∫ vStar, A vStar * B vStar) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hf₁_bd v) hcb.le) hnorm_int (abs_nonneg _)
            (mul_nonneg hcb.le (mul_nonneg hC₁ (qM_pos _).le))
      _ = gradCutoffConst d b * (C₁ * C₂) * ((1 + ‖v‖) ^ γ * qM d v) *
            ∫ vStar, A vStar * B vStar := by ring
  have hm_K1 : AEStronglyMeasurable (guoK1Split d γ b f₁ f₂ g) volume := by
    have hm_int : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∫ vStar : EuclideanSpace ℝ (Fin d),
          ‖v - vStar‖ ^ γ * f₂ vStar * g vStar) volume := by
      have hm_prod : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ γ * f₂ p.2 * g p.2)
          (volume.prod volume) := by
        have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ γ) :=
          (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const γ
        exact ((hm1.aestronglyMeasurable).mul hf₂_m.aestronglyMeasurable.comp_snd).mul
          hg.1.comp_snd
      exact hm_prod.integral_prod_right'
    exact ((aestronglyMeasurable_const.mul hf₁_m.aestronglyMeasurable).mul hm_int).congr
      (.of_forall fun v ↦ rfl)
  have hm_nu : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoK1Split d γ b f₁ f₂ g v) ^ 2) volume :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.inv
      |>.aestronglyMeasurable).mul (hm_K1.pow 2)
  let M_const : ℝ := (gradCutoffConst d b * (C₁ * C₂) * ∫ vStar, A vStar * B vStar) ^ 2
  have hdom_sq : ∀ v,
      ‖(guoCollisionFreq d γ b v)⁻¹ * (guoK1Split d γ b f₁ f₂ g v) ^ 2‖ ≤
        M_const * ((guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ γ * qM d v) ^ 2) := by
    intro v
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _))]
    have h1 : (guoK1Split d γ b f₁ f₂ g v) ^ 2 ≤
        M_const * ((1 + ‖v‖) ^ γ * qM d v) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpt v).2 2
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_; dsimp only [M_const]; ring
    calc (guoCollisionFreq d γ b v)⁻¹ * (guoK1Split d γ b f₁ f₂ g v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ * (M_const * ((1 + ‖v‖) ^ γ * qM d v) ^ 2) := by
          gcongr
      _ = M_const * ((guoCollisionFreq d γ b v)⁻¹ *
            ((1 + ‖v‖) ^ γ * qM d v) ^ 2) := by ring
  have hinv_int : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoK1Split d γ b f₁ f₂ g v) ^ 2) volume :=
    (hI_v.const_mul M_const).mono' hm_nu (.of_forall hdom_sq)
  refine ⟨hm_K1, hinv_int, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoK1Split d γ b f₁ f₂ g v) ^ 2) ≤
      M_const * Jv := by
    rw [← integral_const_mul]
    refine integral_mono hinv_int (hI_v.const_mul M_const) fun v ↦ ?_
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    have hv := hdom_sq v
    rwa [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _))] at hv
  refine hmono.trans ?_
  calc M_const * Jv
      = gradCutoffConst d b ^ 2 * (C₁ * C₂) ^ 2 * Jv *
          (∫ vStar, A vStar * B vStar) ^ 2 := by
        dsimp only [M_const]; ring
    _ ≤ gradCutoffConst d b ^ 2 * (C₁ * C₂) ^ 2 * Jv * (Jstar * guoNuNormSq d γ b g) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = gradCutoffConst d b ^ 2 * Jv * Jstar * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g := by ring

theorem integrable_inv_nu_sq_guoKSplit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ : ℝ},
        0 ≤ C₁ → 0 ≤ C₂ → Measurable f₁ → Measurable f₂ →
        (∀ v, |f₁ v| ≤ C₁ * qM d v) → (∀ v, |f₂ v| ≤ C₂ * qM d v) →
        guoNuMem d γ b g →
        AEStronglyMeasurable (guoKSplit d γ b f₁ f₂ g) volume ∧
        Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
          (guoKSplit d γ b f₁ f₂ g v) ^ 2) volume ∧
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b f₁ f₂ g v) ^ 2) ≤
          C0 * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g := by
  obtain ⟨Cg, hCg_nn, hCg⟩ := integrable_inv_nu_sq_guoK2GainSplit_le hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (symCutoffProfile_neg b) (symCutoffProfile_integrableOn hb)
  obtain ⟨Cs, hCs_nn, hCs⟩ := integrable_inv_nu_sq_guoK2StarSplit_le hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
  obtain ⟨C1, hC1_nn, hC1⟩ := integrable_inv_nu_sq_guoK1Split_le hd hγ₀ hγ₁ hb
  refine ⟨3 * (Cg + Cs + C1), by positivity,
    fun {f₁ f₂ g C₁ C₂} h1 h2 m1 m2 b1 b2 hg ↦ ?_⟩
  obtain ⟨hmg, hintg, hbdg⟩ := hCg h1 h2 m1 m2 b1 b2 hg
  obtain ⟨hms, hints, hbds⟩ := hCs h1 h2 m1 m2 b1 b2 hg
  obtain ⟨hm1, hint1, hbd1⟩ := hC1 h1 h2 m1 m2 b1 b2 hg
  have hm : AEStronglyMeasurable (guoKSplit d γ b f₁ f₂ g) volume :=
    (hmg.add hms).sub hm1
  have hint : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoKSplit d γ b f₁ f₂ g v) ^ 2) volume := by
    refine ((hintg.add hints).add hint1 |>.const_mul 3).mono' ?_ (.of_forall fun v ↦ ?_)
    · exact ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.inv
        |>.aestronglyMeasurable).mul (hm.pow 2)
    · obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
      have hν_pos : 0 < guoCollisionFreq d γ b v :=
        lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _))]
      dsimp only [Pi.add_apply, guoKSplit_def]
      have hsq : ∀ x y z : ℝ, (x + y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) :=
        fun x y z ↦ by nlinarith [sq_nonneg (x - y), sq_nonneg (x + z), sq_nonneg (y + z)]
      calc (guoCollisionFreq d γ b v)⁻¹ * _ ^ 2
          ≤ (guoCollisionFreq d γ b v)⁻¹ * (3 * (_ ^ 2 + _ ^ 2 + _ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hsq _ _ _) (inv_nonneg.mpr hν_pos.le)
        _ = 3 * ((guoCollisionFreq d γ b v)⁻¹ * _ ^ 2 +
              (guoCollisionFreq d γ b v)⁻¹ * _ ^ 2 +
              (guoCollisionFreq d γ b v)⁻¹ * _ ^ 2) := by ring
  refine ⟨hm, hint, ?_⟩
  have hle_pt : ∀ v, (guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b f₁ f₂ g v) ^ 2 ≤
      3 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ * (guoK1Split d γ b f₁ f₂ g v) ^ 2) := fun v ↦ by
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    have hsq : ∀ x y z : ℝ, (x + y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) :=
      fun x y z ↦ by nlinarith [sq_nonneg (x - y), sq_nonneg (x + z), sq_nonneg (y + z)]
    calc (guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b f₁ f₂ g v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ * (3 * (_ ^ 2 + _ ^ 2 + _ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq _ _ _) (inv_nonneg.mpr hν_pos.le)
      _ = 3 * ((guoCollisionFreq d γ b v)⁻¹ * _ ^ 2 +
            (guoCollisionFreq d γ b v)⁻¹ * _ ^ 2 +
            (guoCollisionFreq d γ b v)⁻¹ * _ ^ 2) := by ring
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b f₁ f₂ g v) ^ 2)
      ≤ ∫ v, 3 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v) ^ 2 +
          (guoCollisionFreq d γ b v)⁻¹ *
            (guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v) ^ 2 +
          (guoCollisionFreq d γ b v)⁻¹ * (guoK1Split d γ b f₁ f₂ g v) ^ 2) :=
        integral_mono hint ((hintg.add hints).add hint1 |>.const_mul 3) hle_pt
    _ = 3 * ((∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v) ^ 2) +
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v) ^ 2) +
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoK1Split d γ b f₁ f₂ g v) ^ 2)) := by
        have hadd12 : Integrable (fun v ↦
            (guoCollisionFreq d γ b v)⁻¹ *
              (guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v) ^ 2 +
            (guoCollisionFreq d γ b v)⁻¹ *
              (guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v) ^ 2) volume :=
          hintg.add hints
        rw [integral_const_mul, integral_add hadd12 hint1, integral_add hintg hints]
    _ ≤ 3 * (Cg * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g +
          Cs * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g +
          C1 * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g) := by
        gcongr
    _ = 3 * (Cg + Cs + C1) * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g := by ring

theorem abs_integral_guoKSplit_mul_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {f₁ f₂ g w : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ : ℝ},
        0 ≤ C₁ → 0 ≤ C₂ → Measurable f₁ → Measurable f₂ →
        (∀ v, |f₁ v| ≤ C₁ * qM d v) → (∀ v, |f₂ v| ≤ C₂ * qM d v) →
        guoNuMem d γ b g → guoNuMem d γ b w →
        Integrable (fun v ↦ guoKSplit d γ b f₁ f₂ g v * w v) volume ∧
        |∫ v, guoKSplit d γ b f₁ f₂ g v * w v| ≤
          Real.sqrt C0 * (C₁ * C₂) *
            Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b w) := by
  obtain ⟨C0, hC0_nn, hmain⟩ := integrable_inv_nu_sq_guoKSplit_le hd hγ₀ hγ₁ hb
  refine ⟨C0, hC0_nn, fun {f₁ f₂ g w C₁ C₂} h1 h2 m1 m2 b1 b2 hg hw ↦ ?_⟩
  obtain ⟨hm, hint_sq, hbd⟩ := hmain h1 h2 m1 m2 b1 b2 hg
  obtain ⟨hint_w, hcs_sq⟩ :=
    integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm hint_sq hw
  refine ⟨hint_w, ?_⟩
  have hg_nn : 0 ≤ guoNuNormSq d γ b g := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb g
  have hw_nn : 0 ≤ guoNuNormSq d γ b w := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb w
  have hrhs_nn : 0 ≤ Real.sqrt C0 * (C₁ * C₂) *
      Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b w) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg h1 h2))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hsq_le : |∫ v, guoKSplit d γ b f₁ f₂ g v * w v| ^ 2 ≤
      (Real.sqrt C0 * (C₁ * C₂) *
        Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b w)) ^ 2 := by
    rw [sq_abs]
    calc (∫ v, guoKSplit d γ b f₁ f₂ g v * w v) ^ 2
        ≤ (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b f₁ f₂ g v) ^ 2) *
            guoNuNormSq d γ b w := hcs_sq
      _ ≤ (C0 * (C₁ * C₂) ^ 2 * guoNuNormSq d γ b g) * guoNuNormSq d γ b w :=
          mul_le_mul_of_nonneg_right hbd hw_nn
      _ = (Real.sqrt C0 * (C₁ * C₂) *
            Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b w)) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt hC0_nn, Real.sq_sqrt hg_nn, Real.sq_sqrt hw_nn]
  have hfin := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hrhs_nn] at hfin

end SplitOperators

end MeasureTheory
