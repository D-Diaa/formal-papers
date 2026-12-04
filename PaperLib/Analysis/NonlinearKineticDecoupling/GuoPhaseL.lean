module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPhaseNorm

/-!
# Linearized Operator $L$ in Phase Space: $L = -2\Gamma(\sqrt{\mathcal{M}}, \cdot)$ and Coercivity

1. Algebraic identity `guoLinearL_eq_neg_two_guoGamma`:
   $L g = -2 \Gamma(\sqrt{\mathcal{M}}, g)$ for every bounded measurable velocity profile $g$.
2. Phase-space smoothness `isPhaseSmooth_guoLinearL` and exact torus-derivative commutation
   `phasePartialDeriv_torus_guoLinearL` and `phasePartialDeriv_guoLinearL_vel_eq`.
3. Integrated phase-space coercivity of $L$:
   - `integrable_phasePartialDeriv_guoLinearL_mul`
   - `coercive_guoLinearL_phasePartialDeriv_torus` ($\beta = 0$)
   - `coercive_guoLinearL_phasePartialDeriv` ($|\beta| \ge 1$).
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Identity $L g = -2\,\Gamma(\sqrt{\mathcal{M}}, g)$ -/

section LinearAsGamma

lemma guoLinearL_eq_neg_two_guoGamma {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ w, |g w| ≤ M) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearL d γ b g v =
      -2 * guoGamma d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w)) g v := by
  let B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    gradCutoffKernel γ (symCutoffProfile b)
  let sM : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ Real.sqrt (standardMaxwellian d w)
  have hMnn : 0 ≤ M := (abs_nonneg (g v)).trans (hM v)
  have hbase := integrable_gradCutoffKernel_mul_sqrt_maxwellian hd hγ₀ hγ₁ hb v
  have hB_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      B (v - p.1) p.2) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ) :=
      (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) :=
      (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
        ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd) |>.div
        (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)
    exact hm1.mul hm2
  have hpost1_meas :
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVel v p.1 p.2) := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVel v p.1 p.2) := by
      simp only [elasticPostVel_apply]; fun_prop
    exact hc.measurable
  have hpost2_meas :
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar v p.1 p.2) := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar v p.1 p.2) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact hc.measurable
  let B1 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * sM p.1 * sM (elasticPostVelStar v p.1 p.2) * g (elasticPostVel v p.1 p.2)
  let B2 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * sM p.1 * sM (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2)
  let L1 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * sM p.1 * (sM v * g p.1)
  let L2 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * sM p.1 * (g v * sM p.1)
  have hBnn :
      ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), 0 ≤ B (v - p.1) p.2 :=
    fun p ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
  have hsM_meas : Measurable sM := (contDiff_sqrt_standardMaxwellian d).continuous.measurable
  have hB1_int : Integrable B1 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable B1 :=
      ((hB_meas.mul (hsM_meas.comp measurable_fst)).mul (hsM_meas.comp hpost2_meas)).mul
        (hg_meas.comp hpost1_meas)
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hBnn p),
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos _).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * sM p.1 * sM (elasticPostVelStar v p.1 p.2) *
          |g (elasticPostVel v p.1 p.2)|
        ≤ B (v - p.1) p.2 * sM p.1 * 1 * M := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_standardMaxwellian_le_one _)
            (mul_nonneg (hBnn p) (sqrt_standardMaxwellian_pos p.1).le)) (hM _) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (hBnn p) (sqrt_standardMaxwellian_pos p.1).le) zero_le_one)
      _ = M * (B (v - p.1) p.2 * sM p.1) := by ring
  have hB2_int : Integrable B2 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable B2 :=
      ((hB_meas.mul (hsM_meas.comp measurable_fst)).mul (hsM_meas.comp hpost1_meas)).mul
        (hg_meas.comp hpost2_meas)
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hBnn p),
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos _).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * sM p.1 * sM (elasticPostVel v p.1 p.2) *
          |g (elasticPostVelStar v p.1 p.2)|
        ≤ B (v - p.1) p.2 * sM p.1 * 1 * M := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_standardMaxwellian_le_one _)
            (mul_nonneg (hBnn p) (sqrt_standardMaxwellian_pos p.1).le)) (hM _) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (hBnn p) (sqrt_standardMaxwellian_pos p.1).le) zero_le_one)
      _ = M * (B (v - p.1) p.2 * sM p.1) := by ring
  have hL1_int : Integrable L1 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable L1 :=
      (hB_meas.mul (hsM_meas.comp measurable_fst)).mul
        (measurable_const.mul (hg_meas.comp measurable_fst))
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hBnn p),
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos v).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * sM p.1 * (sM v * |g p.1|)
        ≤ B (v - p.1) p.2 * sM p.1 * (1 * M) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (sqrt_standardMaxwellian_le_one v) (hM p.1) (abs_nonneg _) zero_le_one)
            (mul_nonneg (hBnn p) (sqrt_standardMaxwellian_pos p.1).le)
      _ = M * (B (v - p.1) p.2 * sM p.1) := by ring
  have hL2_int : Integrable L2 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable L2 :=
      (hB_meas.mul (hsM_meas.comp measurable_fst)).mul
        (measurable_const.mul (hsM_meas.comp measurable_fst))
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hBnn p),
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * sM p.1 * (|g v| * sM p.1)
        ≤ B (v - p.1) p.2 * sM p.1 * (M * 1) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (hM v) (sqrt_standardMaxwellian_le_one p.1)
              (sqrt_standardMaxwellian_pos p.1).le hMnn)
            (mul_nonneg (hBnn p) (sqrt_standardMaxwellian_pos p.1).le)
      _ = M * (B (v - p.1) p.2 * sM p.1) := by ring
  have hR1 : guoGammaRaw d γ b sM g v =
      guoLinearK2Star d γ b g v - guoLinearK1 d γ b g v := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ B2 p - L1 p) =
        fun p ↦ B (v - p.1) p.2 * sM p.1 *
          (sM (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2) - sM v * g p.1) := by
      ext p; simp only [B2, L1]; ring
    have hsub_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (v - p.1) p.2 * sM p.1 *
          (sM (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2) - sM v * g p.1))
        (volume.prod (sphereSurfaceMeasure d)) :=
      (hB2_int.sub hL1_int).congr (.of_forall fun p ↦ congrFun heq p)
    change (∫ vStar, ∫ uω, _ ∂sphereSurfaceMeasure d) = _
    rw [← integral_prod _ hsub_int, ← integral_congr_ae (.of_forall fun p ↦ congrFun heq p),
      integral_sub hB2_int hL1_int]
    have hB2_eq : (∫ p, B2 p ∂(volume.prod (sphereSurfaceMeasure d))) =
        guoLinearK2Star d γ b g v := by
      rw [integral_prod _ hB2_int]; rfl
    have hL1_eq : (∫ p, L1 p ∂(volume.prod (sphereSurfaceMeasure d))) =
        guoLinearK1 d γ b g v := by
      rw [integral_prod _ hL1_int]
      have h_inner : (fun vStar ↦ ∫ uω, L1 (vStar, uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
          fun vStar ↦ gradCutoffConst d b * sM v *
            (‖v - vStar‖ ^ γ * sM vStar * g vStar) := by
        filter_upwards [ae_ne_volume hd v] with vStar hv
        simp only [L1]
        rw [integral_mul_const, integral_mul_const,
          show (∫ uω, B (v - vStar) uω ∂sphereSurfaceMeasure d) =
            boltzmannAngularIntegral B (v - vStar) from rfl,
          (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
        ring
      rw [integral_congr_ae h_inner, integral_const_mul]
      rfl
    rw [hB2_eq, hL1_eq]
  have hR2 : guoGammaRaw d γ b g sM v =
      guoLinearK2Gain d γ b g v - guoCollisionFreq d γ b v * g v := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ B1 p - L2 p) =
        fun p ↦ B (v - p.1) p.2 * sM p.1 *
          (g (elasticPostVel v p.1 p.2) * sM (elasticPostVelStar v p.1 p.2) - g v * sM p.1) := by
      ext p; simp only [B1, L2]; ring
    have hsub_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (v - p.1) p.2 * sM p.1 *
          (g (elasticPostVel v p.1 p.2) * sM (elasticPostVelStar v p.1 p.2) - g v * sM p.1))
        (volume.prod (sphereSurfaceMeasure d)) :=
      (hB1_int.sub hL2_int).congr (.of_forall fun p ↦ congrFun heq p)
    change (∫ vStar, ∫ uω, _ ∂sphereSurfaceMeasure d) = _
    rw [← integral_prod _ hsub_int, ← integral_congr_ae (.of_forall fun p ↦ congrFun heq p),
      integral_sub hB1_int hL2_int]
    have hB1_eq : (∫ p, B1 p ∂(volume.prod (sphereSurfaceMeasure d))) =
        guoLinearK2Gain d γ b g v := by
      rw [integral_prod _ hB1_int]; rfl
    have hL2_eq : (∫ p, L2 p ∂(volume.prod (sphereSurfaceMeasure d))) =
        guoCollisionFreq d γ b v * g v := by
      rw [integral_prod _ hL2_int]
      have h_inner : (fun vStar ↦ ∫ uω, L2 (vStar, uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
          fun vStar ↦ (gradCutoffConst d b * g v) *
            (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) := by
        filter_upwards [ae_ne_volume hd v] with vStar hv
        simp only [L2]
        rw [integral_mul_const, integral_mul_const,
          show (∫ uω, B (v - vStar) uω ∂sphereSurfaceMeasure d) =
            boltzmannAngularIntegral B (v - vStar) from rfl,
          (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
        have hsM_sq : sM vStar * sM vStar = standardMaxwellian d vStar :=
          Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos vStar).le
        calc ‖v - vStar‖ ^ γ * gradCutoffConst d b * sM vStar * (g v * sM vStar)
            = (gradCutoffConst d b * g v) * (‖v - vStar‖ ^ γ * (sM vStar * sM vStar)) := by
                ring
          _ = (gradCutoffConst d b * g v) *
                (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) := by
              rw [hsM_sq]
      rw [integral_congr_ae h_inner, integral_const_mul, guoCollisionFreq_def]
      ring
    rw [hB1_eq, hL2_eq]
  rw [← guoGammaWith_one, guoGammaWith_def, guoGammaRawWith_one, guoGammaRawWith_one,
    hR1, hR2, guoLinearL_def, guoLinearK_def]
  ring

lemma guoLinearL_eq_neg_two_guoGamma_of_bdd {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasBoundedVelDerivs d g)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearL d γ b g v =
      -2 * guoGamma d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w)) g v := by
  obtain ⟨M, _, hM⟩ := hg.2 0
  have hM' : ∀ w, |g w| ≤ M := fun w ↦ by simpa [velOnlyMultiDeriv_zero] using hM w
  exact guoLinearL_eq_neg_two_guoGamma hd hγ₀ hγ₁ hb hg.1.continuous.measurable hM' v

end LinearAsGamma

/-! ### Section 2: Phase-Space Smoothness and Commutation of `guoLinearL` -/

section PhaseSmoothL

private lemma list_map_sum_eq_zero {ι : Type*} (L : List ι) (f : ι → ℝ)
    (hf : ∀ x ∈ L, f x = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hf a List.mem_cons_self, zero_add]
    exact ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)

private lemma list_map_sum_nonneg_L {ι : Type*} (L : List ι) (f : ι → ℝ)
    (hf : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a List.mem_cons_self) (ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx))

private lemma integrable_list_map_sum_L {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : List ι) (f : ι → α → ℝ) (hf : ∀ x ∈ L, Integrable (f x) μ) :
    Integrable (fun a ↦ (L.map fun x ↦ f x a).sum) μ := by
  induction L with
  | nil => simp
  | cons x₀ L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx₀ : Integrable (f x₀) μ := hf x₀ List.mem_cons_self
    have hL : Integrable (fun a ↦ (L.map fun x ↦ f x a).sum) μ :=
      ih fun x hx ↦ hf x (List.mem_cons_of_mem x₀ hx)
    exact (hx₀.add hL).congr (.of_forall fun _ ↦ rfl)

private lemma foldr_torusDeriv_const_eq_zero {d : ℕ} :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ x y v, g x v = g y v) →
      (∃ k : Fin n, 1 ≤ m k) →
      Fin.foldr n (fun k r ↦ (torusDeriv (idx k))^[m k] r) g = 0
  | 0, _, _, _, _, ⟨k, _⟩ => k.elim0
  | n + 1, m, idx, g, hconst, ⟨k₀, hk₀⟩ => by
    rw [Fin.foldr_succ]
    have hzero : ∀ (a : ℕ) (i : Fin d), (torusDeriv i)^[a] (0 : UnitAddTorus (Fin d) →
        EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
      intro a i
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [Function.iterate_succ_apply', ih]
        ext x v; simp [torusDeriv_def]
    by_cases hex : ∃ k : Fin n, 1 ≤ m k.succ
    · rw [foldr_torusDeriv_const_eq_zero n (fun k ↦ m k.succ)
        (fun k ↦ idx k.succ) g hconst hex]
      exact hzero (m 0) (idx 0)
    · push Not at hex
      have hm0 : 1 ≤ m 0 := by
        cases k₀ using Fin.cases with
        | zero => exact hk₀
        | succ k => exact absurd hk₀ (not_le.mpr (hex k))
      have hfold_id : ∀ (p : ℕ) (mp : Fin p → ℕ) (idxp : Fin p → Fin d)
          (r : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ k, mp k = 0) →
          Fin.foldr p (fun k s ↦ (torusDeriv (idxp k))^[mp k] s) r = r := by
        intro p
        induction p with
        | zero => intro _ _ r _; rfl
        | succ p ihp =>
          intro mp idxp r hmp
          rw [Fin.foldr_succ, hmp 0, Function.iterate_zero, id_eq]
          exact ihp (fun k ↦ mp k.succ) (fun k ↦ idxp k.succ) r (fun k ↦ hmp k.succ)
      rw [hfold_id n (fun k ↦ m k.succ) (fun k ↦ idx k.succ) g
        (fun k ↦ Nat.lt_one_iff.mp (hex k))]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m 0 ≠ 0)
      rw [hr, Function.iterate_succ_apply]
      have htor0 : torusDeriv (idx 0) g = 0 := by
        ext x v
        have hconst_fn :
            (fun s : ℝ ↦ g (x + toUnitAddTorus (s • EuclideanSpace.single (idx 0) 1)) v) =
              fun _ ↦ g x v := funext fun s ↦ hconst _ x v
        rw [torusDeriv_def, hconst_fn, deriv_const']
        rfl
      rw [htor0]
      exact hzero r (idx 0)

lemma phasePartialDeriv_const_torus_eq_zero {d : ℕ} {α β : Fin d → ℕ}
    (hα : α ≠ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv α β (fun _ w ↦ f w) = 0 := by
  have hex : ∃ k : Fin d, 1 ≤ α k := by
    by_contra h
    push Not at h
    exact hα (funext fun k ↦ Nat.lt_one_iff.mp (h k))
  have hvel_const : ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ x y v, g x v = g y v) →
      ∀ x y v,
        Fin.foldr n (fun k r ↦ (velDeriv (idx k))^[m k] r) g x v =
          Fin.foldr n (fun k r ↦ (velDeriv (idx k))^[m k] r) g y v := by
    intro n
    induction n with
    | zero => intro _ _ g hg x y v; exact hg x y v
    | succ n ih =>
      intro m idx g hg x y v
      rw [Fin.foldr_succ]
      have hsub := ih (fun k ↦ m k.succ) (fun k ↦ idx k.succ) g hg
      have hit : ∀ (a : ℕ) (i : Fin d)
          (r : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ x' y' w, r x' w = r y' w) →
          ∀ x' y' w, (velDeriv i)^[a] r x' w = (velDeriv i)^[a] r y' w := by
        intro a
        induction a with
        | zero => intro _ _ hr x' y' w; exact hr x' y' w
        | succ a iha =>
          intro i r hr x' y' w
          rw [Function.iterate_succ_apply', velDeriv_def, velDeriv_def]
          congr 1; ext s
          exact iha i r hr x' y' (w + s • EuclideanSpace.single i 1)
      exact hit (m 0) (idx 0) _ hsub x y v
  rw [phasePartialDeriv_eq_foldr]
  exact foldr_torusDeriv_const_eq_zero d α id _ (hvel_const d β id _ fun _ _ _ ↦ rfl) hex

private lemma isPhaseSmooth_const_torus {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    IsPhaseSmooth d ∞ (fun _ w ↦ f w) := fun _ ↦ by
  have hsnd : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2) :=
    contDiff_snd
  exact hf.comp hsnd

private lemma hasPhaseBoundedDerivs_const_torus {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasQMDecay d f) (k : ℕ) :
    HasPhaseBoundedDerivs d k (fun _ w ↦ f w) := by
  refine ⟨(isPhaseSmooth_const_torus hf.1).of_le (by simp), fun α β _ ↦ ?_⟩
  by_cases hα : α = 0
  · subst hα
    obtain ⟨C, hC, hbd⟩ := hf.2 β
    refine ⟨C, hC, fun x v ↦ ?_⟩
    rw [← velOnlyMultiDeriv_eq_phasePartialDeriv β (fun _ w ↦ f w) x v]
    exact (hbd v).trans (by
      calc C * qM d v ≤ C * 1 := mul_le_mul_of_nonneg_left (qM_le_one v) hC
        _ = C := mul_one C)
  · refine ⟨0, le_rfl, fun x v ↦ ?_⟩
    rw [phasePartialDeriv_const_torus_eq_zero hα f]
    simp

private lemma guoGammaWith_zero_left {d : ℕ} (γ : ℝ) (b : ℝ → ℝ)
    (θ B : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b θ (0 : EuclideanSpace ℝ (Fin d) → ℝ) B v = 0 := by
  simp [guoGammaWith_def, guoGammaRawWith_def]

private lemma guoGammaPhaseShiftOp_zero_left {d : ℕ} (γ : ℝ) (φ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b₀ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaPhaseShiftOp d γ φ θ a b₀ f₁
      (0 : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) B x v = 0 := by
  simp [guoGammaPhaseShiftOp_def]

private lemma guoGammaPhaseShiftOp_zero_right {d : ℕ} (γ : ℝ) (φ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b₀ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A
      (0 : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) x v = 0 := by
  simp [guoGammaPhaseShiftOp_def]

lemma isPhaseSmooth_guoLinearL {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (k : ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : HasPhaseBoundedDerivs d (2 * k) H) :
    IsPhaseSmooth d k (fun x v ↦ guoLinearL d γ b (H x) v) := by
  have hH0 : HasPhaseBoundedDerivs d 0 H := hH.of_le (Nat.zero_le _)
  obtain ⟨M, _, hM⟩ := hH0.2 0 0 (by simp)
  have hM' : ∀ x w, |H x w| ≤ M := fun x w ↦ by
    simpa [phasePartialDeriv_zero_zero] using hM x w
  have heq : (fun x v ↦ guoLinearL d γ b (H x) v) =
      (-2 : ℝ) • fun x v ↦ guoGammaWith d γ b (fun _ ↦ 1)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (H x) v := by
    ext x v
    have hcont : Continuous (H x) := by
      have hc := (hH0.1 x).continuous.comp
        ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))).prodMk continuous_id)
      simpa [Function.comp_def, toUnitAddTorus_zero] using hc
    simp only [Pi.smul_apply, smul_eq_mul, guoGammaWith_one]
    exact guoLinearL_eq_neg_two_guoGamma hd hγ₀ hγ₁ hb hcont.measurable (hM' x) v
  rw [heq]
  exact (isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb measurable_const
    (fun _ ↦ by norm_num : ∀ w, |(1 : ℝ)| ≤ 1) k
    (hasPhaseBoundedDerivs_const_torus (hasQMDecay_sqrt_standardMaxwellian d) (2 * k))
    hH).const_mul (-2)

lemma phasePartialDeriv_torus_guoLinearL {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : HasPhaseBoundedDerivs d (2 * (∑ i, α i + 1)) H)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phasePartialDeriv α 0 (fun y w ↦ guoLinearL d γ b (H y) w) x v =
      guoLinearL d γ b (phasePartialDeriv α 0 H x) v := by
  by_cases hα : ∑ i, α i = 0
  · have hα0 : α = 0 := funext fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j))
        (Finset.mem_univ i)).trans hα.le)
    subst hα0
    simp [phasePartialDeriv_zero_zero]
  have hm : 1 ≤ ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i := by simp; omega
  obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaWith α 0 hm
  have hH0 : HasPhaseBoundedDerivs d 0 H := hH.of_le (Nat.zero_le _)
  obtain ⟨M, _, hM⟩ := hH0.2 0 0 (by simp)
  have hM' : ∀ y w, |H y w| ≤ M := fun y w ↦ by
    simpa [phasePartialDeriv_zero_zero] using hM y w
  have hL_rew : (fun y w ↦ guoLinearL d γ b (H y) w) =
      (-2 : ℝ) • fun y w ↦ guoGammaWith d γ b (fun _ ↦ 1)
        ((fun _ w' ↦ Real.sqrt (standardMaxwellian d w')) y) (H y) w := by
    ext y w
    have hcont : Continuous (H y) := by
      have hc := (hH0.1 y).continuous.comp
        ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))).prodMk continuous_id)
      simpa [Function.comp_def, toUnitAddTorus_zero] using hc
    simp only [Pi.smul_apply, smul_eq_mul, guoGammaWith_one]
    exact guoLinearL_eq_neg_two_guoGamma hd hγ₀ hγ₁ hb hcont.measurable (hM' y) w
  have hH_α : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α 0 H) :=
    (hH.of_le (by simp)).phasePartialDeriv_bdd α 0
  obtain ⟨Mα, _, hMα⟩ := hH_α.2 0 0 (by simp)
  have hMα' : ∀ w, |phasePartialDeriv α 0 H x w| ≤ Mα := fun w ↦ by
    simpa [phasePartialDeriv_zero_zero] using hMα x w
  have hcont_α : Continuous (phasePartialDeriv α 0 H x) := by
    have hc := (hH_α.1 x).continuous.comp
      ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))).prodMk continuous_id)
    simpa [Function.comp_def, toUnitAddTorus_zero] using hc
  have hL_α_eq : guoLinearL d γ b (phasePartialDeriv α 0 H x) v =
      -2 * guoGammaWith d γ b (fun _ ↦ 1)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α 0 H x) v := by
    rw [guoGammaWith_one,
      guoLinearL_eq_neg_two_guoGamma hd hγ₀ hγ₁ hb hcont_α.measurable hMα' v]
  have hS_bd := hasPhaseBoundedDerivs_const_torus (hasQMDecay_sqrt_standardMaxwellian d)
    (2 * (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i + 1))
  have hH_bd :
      HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i + 1)) H := by
    simpa using hH
  have hα_ne : α ≠ 0 := fun h ↦ hα (by simp [h])
  have hS_zero : phasePartialDeriv α 0 (fun _ w ↦ Real.sqrt (standardMaxwellian d w)) = 0 :=
    phasePartialDeriv_const_torus_eq_zero hα_ne _
  have hrem1 : (L.map fun t ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) (gainShiftA d) (gainShiftB d)
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv t.2.1.1 t.2.1.2 (fun _ w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv t.2.2.1 t.2.2.2 H) x v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) (lossShiftA d) (lossShiftB d)
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv t.2.1.1 t.2.1.2 (fun _ w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv t.2.2.1 t.2.2.2 H) x v).sum = 0 := by
    refine list_map_sum_eq_zero L _ fun t ht ↦ ?_
    obtain ⟨ht_sum, _, _, ht_lt⟩ := hL_prop t ht
    have hne0 : t.2.1.1 ≠ 0 := by
      intro h0
      have hsum1 : ∑ i, (t.2.1.1 i + t.2.2.1 i) = ∑ i, α i := by
        simp_rw [← Pi.add_apply, ht_sum]
      rw [Finset.sum_add_distrib] at hsum1
      have hzero_t : ∑ i, t.2.1.1 i = 0 := by simp [h0]
      have hzero_0 : ∑ i, (0 : Fin d → ℕ) i = 0 := by simp
      omega
    rw [phasePartialDeriv_const_torus_eq_zero hne0 _,
      guoGammaPhaseShiftOp_zero_left, guoGammaPhaseShiftOp_zero_left, sub_zero]
  have hrem2 : (L.map fun t ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) (gainShiftA d) (gainShiftB d)
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv t.2.1.1 t.2.1.2 H)
        (phasePartialDeriv t.2.2.1 t.2.2.2 (fun _ w ↦ Real.sqrt (standardMaxwellian d w))) x v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) (lossShiftA d) (lossShiftB d)
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv t.2.1.1 t.2.1.2 H)
        (phasePartialDeriv t.2.2.1 t.2.2.2
          (fun _ w ↦ Real.sqrt (standardMaxwellian d w))) x v).sum = 0 := by
    refine list_map_sum_eq_zero L _ fun t ht ↦ ?_
    obtain ⟨ht_sum, _, ht_lt, _⟩ := hL_prop t ht
    have hne0 : t.2.2.1 ≠ 0 := by
      intro h0
      have hsum1 : ∑ i, (t.2.1.1 i + t.2.2.1 i) = ∑ i, α i := by
        simp_rw [← Pi.add_apply, ht_sum]
      rw [Finset.sum_add_distrib] at hsum1
      have hzero_t : ∑ i, t.2.2.1 i = 0 := by simp [h0]
      have hzero_0 : ∑ i, (0 : Fin d → ℕ) i = 0 := by simp
      omega
    rw [phasePartialDeriv_const_torus_eq_zero hne0 _,
      guoGammaPhaseShiftOp_zero_right, guoGammaPhaseShiftOp_zero_right, sub_zero]
  rw [hL_rew, phasePartialDeriv_const_mul (-2 : ℝ) α 0]
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [hL_eq hd hγ₀ hγ₁ hb measurable_const (Mθ := 1) (fun _ ↦ by norm_num) hS_bd hH_bd x v,
    hS_zero, Pi.zero_apply, guoGammaWith_zero_left, zero_add, hrem1, hrem2,
    add_zero, mul_zero, add_zero, hL_α_eq]

lemma phasePartialDeriv_guoLinearL_vel_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) H)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v =
      velOnlyMultiDeriv β (guoLinearL d γ b (phasePartialDeriv α 0 H x)) v := by
  have hsm_L : IsPhaseSmooth d (∑ i, α i + ∑ i, β i + 1 : ℕ)
      (fun y w ↦ guoLinearL d γ b (H y) w) :=
    isPhaseSmooth_guoLinearL hd hγ₀ hγ₁ hb (∑ i, α i + ∑ i, β i + 1) hH
  have hcomp := phasePartialDeriv_comp_phasePartialDeriv 0 β α 0
    (hsm_L.of_le (by exact_mod_cast (by simp; omega :
      ∑ i, (0 : Fin d → ℕ) i + ∑ i, β i +
        (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤
        ∑ i, α i + ∑ i, β i + 1)))
  simp only [zero_add, add_zero] at hcomp
  rw [← hcomp, ← velOnlyMultiDeriv_eq_phasePartialDeriv β _ x v]
  congr 1
  ext w
  exact phasePartialDeriv_torus_guoLinearL hd hγ₀ hγ₁ hb α (hH.of_le (by omega)) x w

end PhaseSmoothL

/-! ### Section 3: Integrated Phase-Space Coercivity of `guoLinearL` -/

section IntegratedCoerciveL

private lemma integrable_finset_sum_L {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add hfs).congr (.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_L {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_L s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma abs_velOnlyMultiDeriv_guoLinearL_mul_bound {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
        HasBoundedVelDerivs d g →
        (∀ β' ∈ velMultiIndices d (∑ i, β i), guoNuMem d γ b (velOnlyMultiDeriv β' g)) →
        Integrable
          (fun v ↦ |velOnlyMultiDeriv β (guoLinearL d γ b g) v * velOnlyMultiDeriv β g v|)
          volume ∧
        (∫ v, |velOnlyMultiDeriv β (guoLinearL d γ b g) v * velOnlyMultiDeriv β g v|) ≤
          C * ∑ β' ∈ velMultiIndices d (∑ i, β i),
            guoNuNormSq d γ b (velOnlyMultiDeriv β' g) := by
  obtain ⟨CK, hCK_nn, hCK⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
  obtain ⟨S_ν, c_ν, hS_ν_lt, hS_ν_eq⟩ := exists_leibniz_velOnlyMultiDeriv_mul d β
  obtain ⟨L_K, hL_K_lt, hL_K_eq⟩ := exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb β
  obtain ⟨C0, hC0_nn, hKS_inv⟩ := integrable_inv_nu_sq_guoKSplit_le hd hγ₀ hγ₁ hb
  have hQM_M := hasQMDecay_sqrt_standardMaxwellian d
  have hν_coeff : ∀ p : (Fin d → ℕ) × (Fin d → ℕ),
      ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v,
        |c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v| ≤
          Cp * guoCollisionFreq d γ b v := fun p ↦ by
    obtain ⟨Cp', hCp'_nn, hbdp⟩ :=
      abs_velOnlyMultiDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb p.1
    refine ⟨|c_ν p| * Cp', mul_nonneg (abs_nonneg _) hCp'_nn, fun v ↦ ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbdp v) (abs_nonneg _)
  choose C_νp hC_νp_nn hC_νp_bd using hν_coeff
  have hM_coeff : ∀ α : Fin d → ℕ, ∃ CM : ℝ, 0 ≤ CM ∧ ∀ v,
      |velOnlyMultiDeriv α (fun w ↦ Real.sqrt (standardMaxwellian d w)) v| ≤
        CM * qM d v := fun α ↦ (hQM_M.velOnlyMultiDeriv α).2 0 |>.imp fun C ⟨hC, hbd⟩ ↦
    ⟨hC, fun v ↦ by simpa [velOnlyMultiDeriv_zero] using hbd v⟩
  choose C_M hCM_nn hCM_bd using hM_coeff
  let C_top : ℝ := 1 + (1 / 2 : ℝ) * (CK ^ 2 + 1)
  let C_S : ℝ := ∑ p ∈ S_ν, C_νp p
  let C_L : ℝ := (L_K.map fun t ↦ (1 / 2 : ℝ) * (C0 * (C_M t.1 * C_M t.2.1) ^ 2 + 1)).sum
  let C : ℝ := C_top + C_S + C_L
  have hCL_nn : 0 ≤ C_L := list_map_sum_nonneg_L L_K _ fun _ _ ↦ by positivity
  have hC_nn : 0 ≤ C := add_nonneg (add_nonneg (by positivity)
    (Finset.sum_nonneg fun p _ ↦ hC_νp_nn p)) hCL_nn
  refine ⟨C, hC_nn, fun {g} hg_bd hg_nu ↦ ?_⟩
  let gβ := velOnlyMultiDeriv β g
  have hmem_β : β ∈ velMultiIndices d (∑ i, β i) := mem_velMultiIndices.mpr le_rfl
  have hgβ_nu : guoNuMem d γ b gβ := hg_nu β hmem_β
  obtain ⟨ν₀, _, hν₀, _, hν_bd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := fun v ↦
    lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hν_bd v).1
  have hnu_cd : ContDiff ℝ ∞ (guoCollisionFreq d γ b) :=
    contDiff_guoCollisionFreq hγ₀ hγ₁ b
  have hK_eq_split : guoLinearK d γ b g = guoKSplit d γ b
      (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) g := by
    ext v; exact (guoKSplit_sqrt_maxwellian d γ b g v).symm
  have hK_cd : ContDiff ℝ (∑ i, β i : ℕ) (guoLinearK d γ b g) := by
    rw [hK_eq_split]
    exact ((guoKSplit_contDiff_and_deriv hd hγ₀ hγ₁ hb hQM_M hQM_M hg_bd).1).of_le (by simp)
  have hL_pt : ∀ v, velOnlyMultiDeriv β (guoLinearL d γ b g) v =
      (guoCollisionFreq d γ b v * gβ v - guoLinearK d γ b gβ v) +
        (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) -
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v).sum := fun v ↦ by
    have heqL : guoLinearL d γ b g =
        fun w ↦ guoCollisionFreq d γ b w * g w - guoLinearK d γ b g w := by
      ext w; exact guoLinearL_def d γ b g w
    rw [heqL, velOnlyMultiDeriv_sub β ((hnu_cd.mul hg_bd.1).of_le (by simp)) hK_cd]
    dsimp only
    rw [hS_ν_eq hnu_cd hg_bd.1 v, hK_eq_split, hL_K_eq hQM_M hQM_M hg_bd v,
      guoKSplit_sqrt_maxwellian d γ b (velOnlyMultiDeriv β g) v]
    change guoCollisionFreq d γ b v * gβ v + _ - (guoLinearK d γ b gβ v + _) = _
    ring
  have hpt_inv_amgm : ∀ (v : EuclideanSpace ℝ (Fin d)) (a b₀ : ℝ),
      0 < guoCollisionFreq d γ b v →
      |a * b₀| ≤ (1 / 2 : ℝ) * ((guoCollisionFreq d γ b v)⁻¹ * a ^ 2 +
        guoCollisionFreq d γ b v * b₀ ^ 2) := fun v a b₀ hνv ↦ by
    have hs : 0 ≤ (Real.sqrt (guoCollisionFreq d γ b v)⁻¹ * |a| -
        Real.sqrt (guoCollisionFreq d γ b v) * |b₀|) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hνv.le),
      Real.sq_sqrt hνv.le, sq_abs, sq_abs] at hs
    have hsqrt_mul : Real.sqrt (guoCollisionFreq d γ b v)⁻¹ *
        Real.sqrt (guoCollisionFreq d γ b v) = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hνv.le), inv_mul_cancel₀ hνv.ne', Real.sqrt_one]
    have hcross : 2 * (Real.sqrt (guoCollisionFreq d γ b v)⁻¹ * |a|) *
        (Real.sqrt (guoCollisionFreq d γ b v) * |b₀|) = 2 * |a * b₀| := by
      rw [abs_mul]
      calc 2 * (Real.sqrt (guoCollisionFreq d γ b v)⁻¹ * |a|) *
            (Real.sqrt (guoCollisionFreq d γ b v) * |b₀|)
          = 2 * (Real.sqrt (guoCollisionFreq d γ b v)⁻¹ *
              Real.sqrt (guoCollisionFreq d γ b v)) * (|a| * |b₀|) := by ring
        _ = 2 * 1 * (|a| * |b₀|) := by rw [hsqrt_mul]
        _ = 2 * (|a| * |b₀|) := by ring
    linarith
  have hm_Lβ : AEStronglyMeasurable (velOnlyMultiDeriv β (guoLinearL d γ b g)) volume := by
    have hL_cd : ContDiff ℝ (∑ i, β i : ℕ) (guoLinearL d γ b g) := by
      have heqL : guoLinearL d γ b g =
          fun w ↦ guoCollisionFreq d γ b w * g w - guoLinearK d γ b g w := by
        ext w; exact guoLinearL_def d γ b g w
      rw [heqL]
      exact ((hnu_cd.mul hg_bd.1).of_le (by simp)).sub hK_cd
    exact (contDiff_velOnlyMultiDeriv (k := 0) β
      (hL_cd.of_le (by simp))).continuous.measurable.aestronglyMeasurable
  obtain ⟨_, hKβ_inv_int, hKβ_inv_le⟩ := hCK hgβ_nu
  have h1_int : Integrable (fun v ↦ guoCollisionFreq d γ b v * (gβ v) ^ 2) volume := hgβ_nu.2
  have h2_int : Integrable (fun v ↦ (1 / 2 : ℝ) *
      ((guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b gβ v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)) volume :=
    ((hKβ_inv_int.add hgβ_nu.2).congr (.of_forall fun _ ↦ rfl)).const_mul _
  have hS_term_int : ∀ p ∈ S_ν, Integrable (fun v ↦
      (C_νp p / 2 : ℝ) * (guoCollisionFreq d γ b v * (velOnlyMultiDeriv p.2 g v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)) volume := fun p hp ↦ by
    have hp_mem : p.2 ∈ velMultiIndices d (∑ i, β i) :=
      mem_velMultiIndices.mpr (hS_ν_lt p hp).le
    exact (((hg_nu p.2 hp_mem).2.add hgβ_nu.2).congr (.of_forall fun _ ↦ rfl)).const_mul _
  have hL_term_int : ∀ t ∈ L_K, Integrable (fun v ↦ (1 / 2 : ℝ) *
      ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.2 g) v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)) volume := fun t ht ↦ by
    have ht_mem : t.2.2 ∈ velMultiIndices d (∑ i, β i) :=
      mem_velMultiIndices.mpr (hL_K_lt t ht).le
    have hm1 := (hQM_M.velOnlyMultiDeriv t.1).1.continuous.measurable
    have hm2 := (hQM_M.velOnlyMultiDeriv t.2.1).1.continuous.measurable
    obtain ⟨_, hint_t, _⟩ := hKS_inv (hCM_nn t.1) (hCM_nn t.2.1) hm1 hm2
      (hCM_bd t.1) (hCM_bd t.2.1) (hg_nu t.2.2 ht_mem)
    exact ((hint_t.add hgβ_nu.2).congr (.of_forall fun _ ↦ rfl)).const_mul _
  let maj : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    guoCollisionFreq d γ b v * (gβ v) ^ 2 +
    (1 / 2 : ℝ) * ((guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b gβ v) ^ 2 +
      guoCollisionFreq d γ b v * (gβ v) ^ 2) +
    (∑ p ∈ S_ν, (C_νp p / 2 : ℝ) *
      (guoCollisionFreq d γ b v * (velOnlyMultiDeriv p.2 g v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)) +
    (L_K.map fun t ↦ (1 / 2 : ℝ) *
      ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.2 g) v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)).sum
  have hS_maj_int : Integrable (fun v ↦ ∑ p ∈ S_ν, (C_νp p / 2 : ℝ) *
      (guoCollisionFreq d γ b v * (velOnlyMultiDeriv p.2 g v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)) volume :=
    integrable_finset_sum_L S_ν hS_term_int
  have hL_maj_int : Integrable (fun v ↦ (L_K.map fun t ↦ (1 / 2 : ℝ) *
      ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.2 g) v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)).sum) volume :=
    integrable_list_map_sum_L L_K _ hL_term_int
  have hmaj_int : Integrable maj volume :=
    (((h1_int.add h2_int).add hS_maj_int).add hL_maj_int).congr (.of_forall fun _ ↦ rfl)
  have hpt_bd : ∀ v,
      |velOnlyMultiDeriv β (guoLinearL d γ b g) v * gβ v| ≤ maj v := fun v ↦ by
    have hνv := hν_pos v
    have hlist_mul : ∀ (L : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)))
        (F : ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) → ℝ) (c : ℝ),
        (L.map F).sum * c = (L.map fun t ↦ F t * c).sum := by
      intro L F c
      induction L with
      | nil => simp
      | cons a L ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
    have hrew : velOnlyMultiDeriv β (guoLinearL d γ b g) v * gβ v =
        guoCollisionFreq d γ b v * (gβ v) ^ 2 - guoLinearK d γ b gβ v * gβ v +
          (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
            velOnlyMultiDeriv p.2 g v * gβ v) -
          (L_K.map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.2 g) v * gβ v).sum := by
      rw [hL_pt v, sub_mul, add_mul, Finset.sum_mul, hlist_mul]
      congr 1; ring
    have habs_sub : ∀ (A B₀ : ℝ), |A - B₀| ≤ |A| + |B₀| := fun A B₀ ↦ by
      simpa [sub_eq_add_neg] using abs_add_le A (-B₀)
    have h1_le : |guoCollisionFreq d γ b v * (gβ v) ^ 2| =
        guoCollisionFreq d γ b v * (gβ v) ^ 2 :=
      abs_of_nonneg (mul_nonneg hνv.le (sq_nonneg _))
    have h2_le := hpt_inv_amgm v (guoLinearK d γ b gβ v) (gβ v) hνv
    have hS_le : |∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v * gβ v| ≤
        ∑ p ∈ S_ν, (C_νp p / 2 : ℝ) *
          (guoCollisionFreq d γ b v * (velOnlyMultiDeriv p.2 g v) ^ 2 +
            guoCollisionFreq d γ b v * (gβ v) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      have hterm : |c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
            velOnlyMultiDeriv p.2 g v * gβ v| =
          |c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v| *
            (|velOnlyMultiDeriv p.2 g v| * |gβ v|) := by
        rw [abs_mul, abs_mul, mul_assoc]
      have ham : |velOnlyMultiDeriv p.2 g v| * |gβ v| ≤
          (1 / 2 : ℝ) * ((velOnlyMultiDeriv p.2 g v) ^ 2 + (gβ v) ^ 2) := by
        nlinarith [sq_nonneg (|velOnlyMultiDeriv p.2 g v| - |gβ v|),
          sq_abs (velOnlyMultiDeriv p.2 g v), sq_abs (gβ v)]
      rw [hterm]
      calc |c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v| *
            (|velOnlyMultiDeriv p.2 g v| * |gβ v|)
          ≤ (C_νp p * guoCollisionFreq d γ b v) *
              ((1 / 2 : ℝ) * ((velOnlyMultiDeriv p.2 g v) ^ 2 + (gβ v) ^ 2)) :=
            mul_le_mul (hC_νp_bd p v) ham (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (mul_nonneg (hC_νp_nn p) hνv.le)
        _ = (C_νp p / 2 : ℝ) *
              (guoCollisionFreq d γ b v * (velOnlyMultiDeriv p.2 g v) ^ 2 +
                guoCollisionFreq d γ b v * (gβ v) ^ 2) := by ring
    have hL_le : |(L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v * gβ v).sum| ≤
        (L_K.map fun t ↦ (1 / 2 : ℝ) *
          ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.2 g) v) ^ 2 +
            guoCollisionFreq d γ b v * (gβ v) ^ 2)).sum := by
      have hlist_abs : ∀ (L : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)))
          (F G : ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) → ℝ),
          (∀ t ∈ L, |F t| ≤ G t) → |(L.map F).sum| ≤ (L.map G).sum := by
        intro L F G hFG
        induction L with
        | nil => simp
        | cons a L ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (abs_add_le _ _).trans
            (add_le_add (hFG a List.mem_cons_self)
              (ih fun t ht ↦ hFG t (List.mem_cons_of_mem a ht)))
      refine hlist_abs L_K _ _ fun t _ ↦ hpt_inv_amgm v _ (gβ v) hνv
    rw [hrew]
    calc |guoCollisionFreq d γ b v * (gβ v) ^ 2 - guoLinearK d γ b gβ v * gβ v +
            (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
              velOnlyMultiDeriv p.2 g v * gβ v) -
            (L_K.map fun t ↦ guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.2 g) v * gβ v).sum|
        ≤ |guoCollisionFreq d γ b v * (gβ v) ^ 2 - guoLinearK d γ b gβ v * gβ v +
            (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
              velOnlyMultiDeriv p.2 g v * gβ v)| +
          |(L_K.map fun t ↦ guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.2 g) v * gβ v).sum| := habs_sub _ _
      _ ≤ (|guoCollisionFreq d γ b v * (gβ v) ^ 2| + |guoLinearK d γ b gβ v * gβ v|) +
            |∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
              velOnlyMultiDeriv p.2 g v * gβ v| +
            |(L_K.map fun t ↦ guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.2 g) v * gβ v).sum| := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (habs_sub _ _) le_rfl)
      _ ≤ maj v := by
          dsimp only [maj]
          linarith [h1_le, h2_le, hS_le, hL_le]
  have hint_abs : Integrable (fun v ↦ |velOnlyMultiDeriv β (guoLinearL d γ b g) v * gβ v|)
      volume := by
    refine hmaj_int.mono' (hm_Lβ.mul hgβ_nu.1).norm (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hpt_bd v
  refine ⟨hint_abs, ?_⟩
  let Ssum : ℝ := ∑ β' ∈ velMultiIndices d (∑ i, β i),
    guoNuNormSq d γ b (velOnlyMultiDeriv β' g)
  have hsingle : ∀ β' ∈ velMultiIndices d (∑ i, β i),
      guoNuNormSq d γ b (velOnlyMultiDeriv β' g) ≤ Ssum := fun β' hβ' ↦ by
    dsimp only [Ssum]
    exact Finset.single_le_sum (f := fun β'' ↦ guoNuNormSq d γ b (velOnlyMultiDeriv β'' g))
      (fun α _ ↦ guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _) hβ'
  have hSsum_nn : 0 ≤ Ssum :=
    Finset.sum_nonneg fun α _ ↦ guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _
  have hint_mono : (∫ v, |velOnlyMultiDeriv β (guoLinearL d γ b g) v * gβ v|) ≤
      ∫ v, maj v := integral_mono hint_abs hmaj_int hpt_bd
  have h12_int : Integrable (fun v ↦ guoCollisionFreq d γ b v * (gβ v) ^ 2 +
      (1 / 2 : ℝ) * ((guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b gβ v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)) volume :=
    (h1_int.add h2_int).congr (.of_forall fun _ ↦ rfl)
  have h12S_int : Integrable (fun v ↦ (guoCollisionFreq d γ b v * (gβ v) ^ 2 +
      (1 / 2 : ℝ) * ((guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b gβ v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)) +
      (∑ p ∈ S_ν, (C_νp p / 2 : ℝ) *
        (guoCollisionFreq d γ b v * (velOnlyMultiDeriv p.2 g v) ^ 2 +
          guoCollisionFreq d γ b v * (gβ v) ^ 2))) volume :=
    (h12_int.add hS_maj_int).congr (.of_forall fun _ ↦ rfl)
  have hmaj_split : (∫ v, maj v) =
      guoNuNormSq d γ b gβ +
      (1 / 2 : ℝ) * ((∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b gβ v) ^ 2) +
        guoNuNormSq d γ b gβ) +
      (∑ p ∈ S_ν, (C_νp p / 2 : ℝ) *
        (guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g) + guoNuNormSq d γ b gβ)) +
      (∫ v, (L_K.map fun t ↦ (1 / 2 : ℝ) *
        ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v) ^ 2 +
          guoCollisionFreq d γ b v * (gβ v) ^ 2)).sum) := by
    dsimp only [maj]
    rw [integral_add h12S_int hL_maj_int, integral_add h12_int hS_maj_int,
      integral_add h1_int h2_int, integral_const_mul, integral_add hKβ_inv_int hgβ_nu.2,
      integral_finset_sum_L S_ν hS_term_int]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem : p.2 ∈ velMultiIndices d (∑ i, β i) :=
      mem_velMultiIndices.mpr (hS_ν_lt p hp).le
    rw [integral_const_mul, integral_add (hg_nu p.2 hp_mem).2 hgβ_nu.2]
    rfl
  have h12_bd : guoNuNormSq d γ b gβ +
      (1 / 2 : ℝ) *
        ((∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b gβ v) ^ 2) +
          guoNuNormSq d γ b gβ) ≤ C_top * Ssum := by
    have hgβ_le := hsingle β hmem_β
    calc guoNuNormSq d γ b gβ +
          (1 / 2 : ℝ) *
            ((∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b gβ v) ^ 2) +
              guoNuNormSq d γ b gβ)
        ≤ Ssum + (1 / 2 : ℝ) * (CK ^ 2 * Ssum + Ssum) := by
          gcongr
          exact hKβ_inv_le.trans (mul_le_mul_of_nonneg_left hgβ_le (sq_nonneg _))
      _ = C_top * Ssum := by dsimp only [C_top]; ring
  have hS_bd : (∑ p ∈ S_ν, (C_νp p / 2 : ℝ) *
      (guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g) + guoNuNormSq d γ b gβ)) ≤ C_S * Ssum := by
    calc (∑ p ∈ S_ν, (C_νp p / 2 : ℝ) *
          (guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g) + guoNuNormSq d γ b gβ))
        ≤ ∑ p ∈ S_ν, (C_νp p / 2 : ℝ) * (Ssum + Ssum) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_mem : p.2 ∈ velMultiIndices d (∑ i, β i) :=
            mem_velMultiIndices.mpr (hS_ν_lt p hp).le
          exact mul_le_mul_of_nonneg_left (add_le_add (hsingle p.2 hp_mem) (hsingle β hmem_β))
            (by linarith [hC_νp_nn p])
      _ = C_S * Ssum := by
          dsimp only [C_S]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hL_bd : (∫ v, (L_K.map fun t ↦ (1 / 2 : ℝ) *
      ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.2 g) v) ^ 2 +
        guoCollisionFreq d γ b v * (gβ v) ^ 2)).sum) ≤ C_L * Ssum := by
    dsimp only [C_L]
    have hind : ∀ (L : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))),
        (∀ t ∈ L, ∑ i, t.2.2 i < ∑ i, β i) →
        (∫ v, (L.map fun t ↦ (1 / 2 : ℝ) *
          ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.2 g) v) ^ 2 +
            guoCollisionFreq d γ b v * (gβ v) ^ 2)).sum) ≤
          (L.map fun t ↦ (1 / 2 : ℝ) * (C0 * (C_M t.1 * C_M t.2.1) ^ 2 + 1)).sum * Ssum := by
      intro L hL_lt
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        have ha_mem : a.2.2 ∈ velMultiIndices d (∑ i, β i) :=
          mem_velMultiIndices.mpr (hL_lt a List.mem_cons_self).le
        obtain ⟨_, hint_a, hle_a⟩ := hKS_inv (hCM_nn a.1) (hCM_nn a.2.1)
          ((hQM_M.velOnlyMultiDeriv a.1).1.continuous.measurable)
          ((hQM_M.velOnlyMultiDeriv a.2.1).1.continuous.measurable)
          (hCM_bd a.1) (hCM_bd a.2.1) (hg_nu a.2.2 ha_mem)
        have ha_int : Integrable (fun v ↦ (1 / 2 : ℝ) *
            ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
              (velOnlyMultiDeriv a.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv a.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv a.2.2 g) v) ^ 2 +
              guoCollisionFreq d γ b v * (gβ v) ^ 2)) volume :=
          ((hint_a.add hgβ_nu.2).congr (.of_forall fun _ ↦ rfl)).const_mul _
        have hL_int : Integrable (fun v ↦ (L.map fun t ↦ (1 / 2 : ℝ) *
            ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.2 g) v) ^ 2 +
              guoCollisionFreq d γ b v * (gβ v) ^ 2)).sum) volume := by
          refine integrable_list_map_sum_L L _ fun t ht ↦ ?_
          have ht_mem : t.2.2 ∈ velMultiIndices d (∑ i, β i) :=
            mem_velMultiIndices.mpr (hL_lt t (List.mem_cons_of_mem a ht)).le
          obtain ⟨_, hint_t, _⟩ := hKS_inv (hCM_nn t.1) (hCM_nn t.2.1)
            ((hQM_M.velOnlyMultiDeriv t.1).1.continuous.measurable)
            ((hQM_M.velOnlyMultiDeriv t.2.1).1.continuous.measurable)
            (hCM_bd t.1) (hCM_bd t.2.1) (hg_nu t.2.2 ht_mem)
          exact ((hint_t.add hgβ_nu.2).congr (.of_forall fun _ ↦ rfl)).const_mul _
        rw [integral_add ha_int hL_int]
        have ha_bd : (∫ v, (1 / 2 : ℝ) *
            ((guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
              (velOnlyMultiDeriv a.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv a.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv a.2.2 g) v) ^ 2 +
              guoCollisionFreq d γ b v * (gβ v) ^ 2)) ≤
            (1 / 2 : ℝ) * (C0 * (C_M a.1 * C_M a.2.1) ^ 2 + 1) * Ssum := by
          rw [integral_const_mul, integral_add hint_a hgβ_nu.2]
          have h1 : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoKSplit d γ b
              (velOnlyMultiDeriv a.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv a.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv a.2.2 g) v) ^ 2) ≤
              C0 * (C_M a.1 * C_M a.2.1) ^ 2 * Ssum :=
            hle_a.trans (mul_le_mul_of_nonneg_left (hsingle a.2.2 ha_mem) (by positivity))
          have h2 : (∫ v, guoCollisionFreq d γ b v * (gβ v) ^ 2) ≤ Ssum := hsingle β hmem_β
          calc (1 / 2 : ℝ) * (_ + ∫ v, guoCollisionFreq d γ b v * (gβ v) ^ 2)
              ≤ (1 / 2 : ℝ) * (C0 * (C_M a.1 * C_M a.2.1) ^ 2 * Ssum + Ssum) := by gcongr
            _ = (1 / 2 : ℝ) * (C0 * (C_M a.1 * C_M a.2.1) ^ 2 + 1) * Ssum := by ring
        exact add_le_add ha_bd (ih fun t ht ↦ hL_lt t (List.mem_cons_of_mem a ht))
    exact hind L_K hL_K_lt
  refine hint_mono.trans ?_
  rw [hmaj_split]
  calc _ ≤ C_top * Ssum + C_S * Ssum + C_L * Ssum := add_le_add (add_le_add h12_bd hS_bd) hL_bd
    _ = C * Ssum := by dsimp only [C]; ring

lemma integrable_phasePartialDeriv_guoLinearL_mul {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (N : ℕ) (hN : ∑ i, α i + ∑ i, β i ≤ N)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d ∞ H)
    (hh_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hh_nu : HasPhaseNuNorm d γ b N H) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 *
        phasePartialDeriv α β H q.1 q.2) (volume.prod volume) := by
  let L_ab := phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w)
  let H_ab := phasePartialDeriv α β H
  have hsm_L : IsPhaseSmooth d 0 L_ab :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β
      ((isPhaseSmooth_guoLinearL hd hγ₀ hγ₁ hb (∑ i, α i + ∑ i, β i)
        (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _)).of_le
        (by exact_mod_cast (by simp : 0 + ∑ i, α i + ∑ i, β i ≤ ∑ i, α i + ∑ i, β i)))
  have hsm_H : IsPhaseSmooth d 0 H_ab :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β (hh_sm.of_infty)
  have haes : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ L_ab q.1 q.2 * H_ab q.1 q.2)
      (volume.prod volume) :=
    (hsm_L.continuous.mul hsm_H.continuous).aestronglyMeasurable
  rw [integrable_prod_iff haes]
  obtain ⟨C, hC_nn, hbd⟩ := abs_velOnlyMultiDeriv_guoLinearL_mul_bound hd hγ₀ hγ₁ hb β
  have hae_nu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      ∀ β' ∈ velMultiIndices d (∑ i, β i),
        guoNuMem d γ b (phasePartialDeriv α β' H x) := by
    rw [Filter.eventually_all_finset]
    intro β' hβ'
    have hord' : ∑ i, α i + ∑ i, β' i ≤ N :=
      (Nat.add_le_add_left (mem_velMultiIndices.mp hβ') _).trans hN
    exact hh_nu.ae_guoNuMem (hh_sm.of_infty) hord'
  have hL_pt : ∀ x v, L_ab x v =
      velOnlyMultiDeriv β (guoLinearL d γ b (phasePartialDeriv α 0 H x)) v := fun x v ↦
    phasePartialDeriv_guoLinearL_vel_eq hd hγ₀ hγ₁ hb α β
      (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _) x v
  have hH_pt : ∀ β' : Fin d → ℕ, ∀ x v, phasePartialDeriv α β' H x v =
      velOnlyMultiDeriv β' (phasePartialDeriv α 0 H x) v := fun β' x v ↦ by
    have hsm' : IsPhaseSmooth d
        (∑ i, (0 : Fin d → ℕ) i + ∑ i, β' i +
          (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 : ℕ) H :=
      hh_sm.of_infty
    have hcomp := phasePartialDeriv_comp_phasePartialDeriv 0 β' α 0 hsm'
    simp only [zero_add, add_zero] at hcomp
    rw [← hcomp, ← velOnlyMultiDeriv_eq_phasePartialDeriv]
  have hae_bd : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Integrable (fun v ↦ |L_ab x v * H_ab x v|) volume ∧
      (∫ v, |L_ab x v * H_ab x v|) ≤
        C * ∑ β' ∈ velMultiIndices d (∑ i, β i),
          guoNuNormSq d γ b (phasePartialDeriv α β' H x) := by
    filter_upwards [hae_nu] with x hx
    have hx_bd := hasBoundedVelDerivs_phasePartialDeriv hh_sm hh_fin α 0 x
    have hx_nu : ∀ β' ∈ velMultiIndices d (∑ i, β i),
        guoNuMem d γ b (velOnlyMultiDeriv β' (phasePartialDeriv α 0 H x)) := by
      intro β' hβ'
      have heq : velOnlyMultiDeriv β' (phasePartialDeriv α 0 H x) =
          phasePartialDeriv α β' H x := by
        ext v; exact (hH_pt β' x v).symm
      rw [heq]; exact hx β' hβ'
    obtain ⟨hint_x, hle_x⟩ := hbd hx_bd hx_nu
    have hint_eq : (fun v ↦ |L_ab x v * H_ab x v|) = fun v ↦
        |velOnlyMultiDeriv β (guoLinearL d γ b (phasePartialDeriv α 0 H x)) v *
          velOnlyMultiDeriv β (phasePartialDeriv α 0 H x) v| := by
      ext v; dsimp only [H_ab]; rw [hL_pt x v, hH_pt β x v]
    rw [hint_eq]
    refine ⟨hint_x, hle_x.trans (le_of_eq ?_)⟩
    congr 1
    refine Finset.sum_congr rfl fun β' _ ↦ ?_
    congr 1; ext v; exact (hH_pt β' x v).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_bd] with x hx
    have haes_x : AEStronglyMeasurable (fun v ↦ L_ab x v * H_ab x v) volume :=
      ((hsm_L.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hsm_H.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    exact (integrable_norm_iff haes_x).mp (by simpa only [Real.norm_eq_abs] using hx.1)
  · have haes_norm : AEStronglyMeasurable
        (fun x : UnitAddTorus (Fin d) ↦ ∫ v, ‖L_ab x v * H_ab x v‖) volume :=
      haes.norm.integral_prod_right'
    have hsum_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        C * ∑ β' ∈ velMultiIndices d (∑ i, β i),
          guoNuNormSq d γ b (phasePartialDeriv α β' H x)) volume := by
      refine (integrable_finset_sum_L
        (velMultiIndices d (∑ i, β i)) fun β' hβ' ↦ ?_).const_mul C
      have hord' : ∑ i, α i + ∑ i, β' i ≤ N :=
        (Nat.add_le_add_left (mem_velMultiIndices.mp hβ') _).trans hN
      exact (hh_nu (α, β') (mem_phaseMultiIndices.mpr hord')).integral_prod_left.congr
        (.of_forall fun _ ↦ rfl)
    refine hsum_int.mono' haes_norm ?_
    filter_upwards [hae_bd] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using hx.2

theorem coercive_guoLinearL_phasePartialDeriv_torus {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (α : Fin d → ℕ) (N : ℕ), ∑ i, α i ≤ N →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ H →
          (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
          HasPhaseNuNorm d γ b N H →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv α 0 H q.1 q.2 -
                guoMacroProj d (phasePartialDeriv α 0 H q.1) q.2) ^ 2)
            (volume.prod volume) ∧
          c₀ * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 *
                (phasePartialDeriv α 0 H q.1 q.2 -
                  guoMacroProj d (phasePartialDeriv α 0 H q.1) q.2) ^ 2 ≤
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv α 0 (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 *
                phasePartialDeriv α 0 H q.1 q.2 := by
  obtain ⟨c₀, hc₀, hgap⟩ := exists_guoSpectralGap hd hγ₀ hγ₁ hb
  obtain ⟨CP, hCP_nn, hCP⟩ := guoMacroProj_nuNormSq_le hd hγ₀ hγ₁ hb
  refine ⟨c₀, hc₀, fun α N hN {H} hh_sm hh_fin hh_nu ↦ ?_⟩
  let H_α := phasePartialDeriv α 0 H
  let P_α : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x v ↦ guoMacroProj d (H_α x) v
  let G : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ guoCollisionFreq d γ b q.2 * (H_α q.1 q.2 - P_α q.1 q.2) ^ 2
  have hsm_H : IsPhaseSmooth d 0 H_α :=
    IsPhaseSmooth.phasePartialDeriv_smooth α 0 (hh_sm.of_infty)
  have hP_sm : StronglyMeasurable (Function.uncurry P_α) := by
    have hterm : ∀ j : Fin (d + 2), StronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (∫ w, H_α q.1 w * guoBasis d j w) * guoBasis d j q.2) := fun j ↦ by
      have hm0 : StronglyMeasurable
          (Function.uncurry (fun x w ↦ H_α x w * guoBasis d j w)) :=
        (hsm_H.continuous.stronglyMeasurable).mul
          ((measurable_guoBasis d j).stronglyMeasurable.comp_measurable measurable_snd)
      have hfst : StronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ∫ w, H_α q.1 w * guoBasis d j w) :=
        hm0.integral_prod_right'.comp_measurable measurable_fst
      exact hfst.mul ((measurable_guoBasis d j).stronglyMeasurable.comp_measurable measurable_snd)
    have hP_eq : Function.uncurry P_α = ∑ j : Fin (d + 2),
        fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (∫ w, H_α q.1 w * guoBasis d j w) * guoBasis d j q.2 := by
      ext q; rw [Finset.sum_apply]; rfl
    rw [hP_eq]
    exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ hterm j
  have hnu_sm : StronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2) :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁
      b).continuous.measurable.stronglyMeasurable).comp_measurable measurable_snd
  have hG_aem : AEStronglyMeasurable G (volume.prod volume) :=
    (hnu_sm.mul ((hsm_H.continuous.stronglyMeasurable.sub hP_sm).pow 2)).aestronglyMeasurable
  have hae_nu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), guoNuMem d γ b (H_α x) :=
    hh_nu.ae_guoNuMem (hh_sm.of_infty)
      (by simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; exact hN)
  have hae_int_x : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Integrable (fun v ↦ G (x, v)) volume ∧
      (∫ v, ‖G (x, v)‖) ≤
        2 * guoNuNormSq d γ b (H_α x) + 2 * CP * ∫ v, (H_α x v) ^ 2 := by
    filter_upwards [hae_nu] with x hx
    have hP_nu : guoNuMem d γ b (P_α x) := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb (H_α x)
    have hsub_nu : guoNuMem d γ b (H_α x - P_α x) := hx.sub hd hγ₀ hγ₁ hb hP_nu
    have hG_int_x : Integrable (fun v ↦ G (x, v)) volume := hsub_nu.2
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hnu_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
      (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
    have hG_nn : ∀ v, 0 ≤ G (x, v) := fun v ↦ mul_nonneg (hnu_nn v) (sq_nonneg _)
    have hnorm_eq : (∫ v, ‖G (x, v)‖) = ∫ v, G (x, v) :=
      integral_congr_ae (.of_forall fun v ↦ Real.norm_of_nonneg (hG_nn v))
    have hpt_x : ∀ v, G (x, v) ≤
        2 * (guoCollisionFreq d γ b v * (H_α x v) ^ 2) +
          2 * (guoCollisionFreq d γ b v * (P_α x v) ^ 2) := fun v ↦ by
      dsimp only [G]
      have hsq : (H_α x v - P_α x v) ^ 2 ≤ 2 * (H_α x v) ^ 2 + 2 * (P_α x v) ^ 2 := by
        nlinarith [sq_nonneg (H_α x v + P_α x v)]
      calc guoCollisionFreq d γ b v * (H_α x v - P_α x v) ^ 2
          ≤ guoCollisionFreq d γ b v * (2 * (H_α x v) ^ 2 + 2 * (P_α x v) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (hnu_nn v)
        _ = 2 * (guoCollisionFreq d γ b v * (H_α x v) ^ 2) +
              2 * (guoCollisionFreq d γ b v * (P_α x v) ^ 2) := by ring
    have hmaj_x : Integrable (fun v ↦ 2 * (guoCollisionFreq d γ b v * (H_α x v) ^ 2) +
        2 * (guoCollisionFreq d γ b v * (P_α x v) ^ 2)) volume :=
      ((hx.2.const_mul 2).add (hP_nu.2.const_mul 2)).congr (.of_forall fun _ ↦ rfl)
    refine ⟨hG_int_x, ?_⟩
    rw [hnorm_eq]
    calc (∫ v, G (x, v))
        ≤ ∫ v, 2 * (guoCollisionFreq d γ b v * (H_α x v) ^ 2) +
            2 * (guoCollisionFreq d γ b v * (P_α x v) ^ 2) :=
          integral_mono hG_int_x hmaj_x hpt_x
      _ = 2 * guoNuNormSq d γ b (H_α x) + 2 * guoNuNormSq d γ b (P_α x) := by
          rw [integral_add (hx.2.const_mul 2) (hP_nu.2.const_mul 2),
            integral_const_mul, integral_const_mul, guoNuNormSq_def, guoNuNormSq_def]
      _ ≤ 2 * guoNuNormSq d γ b (H_α x) + 2 * (CP * ∫ v, (H_α x v) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (hCP hx.1 (hx.mem_l2 hd hγ₀ hγ₁ hb)) (by norm_num))
      _ = 2 * guoNuNormSq d γ b (H_α x) + 2 * CP * ∫ v, (H_α x v) ^ 2 := by ring
  have hG_int : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff hG_aem]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_int_x] with x hx; exact hx.1
    · have hmaj_tor : Integrable (fun x : UnitAddTorus (Fin d) ↦
          2 * guoNuNormSq d γ b (H_α x) + 2 * CP * ∫ v, (H_α x v) ^ 2) volume :=
        (((hh_nu (α, 0) (mem_phaseMultiIndices.mpr
            (by simpa using hN))).integral_prod_left.const_mul 2).add
          (((hh_nu.integrable_sq hd hγ₀ hγ₁ hb (hh_sm.of_infty)
            (by simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; exact hN)
            ).integral_prod_left).const_mul (2 * CP))).congr
          (.of_forall fun _ ↦ rfl)
      refine hmaj_tor.mono' hG_aem.norm.integral_prod_right' ?_
      filter_upwards [hae_int_x] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hx.2
  have hRHS_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phasePartialDeriv α 0 (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 * H_α q.1 q.2)
      (volume.prod volume) :=
    integrable_phasePartialDeriv_guoLinearL_mul hd hγ₀ hγ₁ hb α 0 N (by simp; omega)
      hh_sm hh_fin hh_nu
  have hL_pt : ∀ x v,
      phasePartialDeriv α 0 (fun y w ↦ guoLinearL d γ b (H y) w) x v =
        guoLinearL d γ b (H_α x) v := fun x v ↦
    phasePartialDeriv_torus_guoLinearL hd hγ₀ hγ₁ hb α
      (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _) x v
  have hRHS_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      phasePartialDeriv α 0 (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 * H_α q.1 q.2) =
      ∫ x : UnitAddTorus (Fin d), ∫ v, guoLinearL d γ b (H_α x) v * H_α x v := by
    rw [Measure.volume_eq_prod, integral_prod _ hRHS_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact integral_congr_ae (.of_forall fun v ↦ by dsimp only; rw [hL_pt x v])
  have hLHS_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), G q) =
      ∫ x : UnitAddTorus (Fin d), guoNuNormSq d γ b (H_α x - P_α x) := by
    rw [Measure.volume_eq_prod, integral_prod _ hG_int]
    rfl
  refine ⟨hG_int, ?_⟩
  have hae_gap : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      c₀ * guoNuNormSq d γ b (H_α x - P_α x) ≤
        ∫ v, guoLinearL d γ b (H_α x) v * H_α x v := by
    filter_upwards [hae_nu] with x hx
    exact hgap hx
  have hLHS_x_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      c₀ * guoNuNormSq d γ b (H_α x - P_α x)) volume :=
    hG_int.integral_prod_left.const_mul c₀
  have hRHS_x_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v, guoLinearL d γ b (H_α x) v * H_α x v) volume := by
    refine hRHS_int.integral_prod_left.congr (.of_forall fun x ↦ ?_)
    exact integral_congr_ae (.of_forall fun v ↦ by dsimp only; rw [hL_pt x v])
  have hmono := integral_mono_ae hLHS_x_int hRHS_x_int hae_gap
  rw [integral_const_mul] at hmono
  calc c₀ * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), G q
      = c₀ * ∫ x : UnitAddTorus (Fin d), guoNuNormSq d γ b (H_α x - P_α x) := by rw [hLHS_eq]
    _ ≤ ∫ x : UnitAddTorus (Fin d), ∫ v, guoLinearL d γ b (H_α x) v * H_α x v := hmono
    _ = ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv α 0 (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 *
            H_α q.1 q.2 := hRHS_eq.symm

theorem coercive_guoLinearL_phasePartialDeriv {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (β : Fin d → ℕ) (hβ : 1 ≤ ∑ i, β i) :
    ∃ Cβ : ℝ, 0 ≤ Cβ ∧
      ∀ (α : Fin d → ℕ) (N : ℕ), ∑ i, α i + ∑ i, β i ≤ N →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ H →
          (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
          HasPhaseNuNorm d γ b N H →
          (1 / 2 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β H q.1 q.2) ^ 2) -
            Cβ * ∑ β' ∈ (velMultiIndices d (∑ i, β i)).filter
                (fun β' ↦ ∑ i, β' i < ∑ i, β i),
              ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β' H q.1 q.2) ^ 2 ≤
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 *
                phasePartialDeriv α β H q.1 q.2 := by
  obtain ⟨Cβ, hCβ_nn, hcoer⟩ :=
    coercive_guoLinearL_velOnlyMultiDeriv hd hγ₀ hγ₁ hb β hβ
  refine ⟨Cβ, hCβ_nn, fun α N hN {H} hh_sm hh_fin hh_nu ↦ ?_⟩
  let S_lt := (velMultiIndices d (∑ i, β i)).filter (fun β' ↦ ∑ i, β' i < ∑ i, β i)
  have hRHS_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 *
        phasePartialDeriv α β H q.1 q.2) (volume.prod volume) :=
    integrable_phasePartialDeriv_guoLinearL_mul hd hγ₀ hγ₁ hb α β N hN hh_sm hh_fin hh_nu
  have hβ_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β H q.1 q.2) ^ 2)
      (volume.prod volume) :=
    hh_nu (α, β) (mem_phaseMultiIndices.mpr hN)
  have hβ'_int : ∀ β' ∈ velMultiIndices d (∑ i, β i),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β' H q.1 q.2) ^ 2)
        (volume.prod volume) := fun β' hβ' ↦
    hh_nu (α, β') (mem_phaseMultiIndices.mpr
      ((Nat.add_le_add_left (mem_velMultiIndices.mp hβ') _).trans hN))
  have hae_nu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      ∀ β' ∈ velMultiIndices d (∑ i, β i),
        guoNuMem d γ b (phasePartialDeriv α β' H x) := by
    rw [Filter.eventually_all_finset]
    intro β' hβ'
    exact hh_nu.ae_guoNuMem (hh_sm.of_infty)
      ((Nat.add_le_add_left (mem_velMultiIndices.mp hβ') _).trans hN)
  have hH_pt : ∀ β' : Fin d → ℕ, ∀ x v, phasePartialDeriv α β' H x v =
      velOnlyMultiDeriv β' (phasePartialDeriv α 0 H x) v := fun β' x v ↦ by
    have hsm' : IsPhaseSmooth d
        (∑ i, (0 : Fin d → ℕ) i + ∑ i, β' i +
          (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 : ℕ) H :=
      hh_sm.of_infty
    have hcomp := phasePartialDeriv_comp_phasePartialDeriv 0 β' α 0 hsm'
    simp only [zero_add, add_zero] at hcomp
    rw [← hcomp, ← velOnlyMultiDeriv_eq_phasePartialDeriv]
  have hL_pt : ∀ x v,
      phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v =
        velOnlyMultiDeriv β (guoLinearL d γ b (phasePartialDeriv α 0 H x)) v := fun x v ↦
    phasePartialDeriv_guoLinearL_vel_eq hd hγ₀ hγ₁ hb α β
      (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _) x v
  have hae_ineq : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      (1 / 2 : ℝ) * guoNuNormSq d γ b (phasePartialDeriv α β H x) -
        Cβ * ∑ β' ∈ S_lt, guoNuNormSq d γ b (phasePartialDeriv α β' H x) ≤
      ∫ v, phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v *
        phasePartialDeriv α β H x v := by
    filter_upwards [hae_nu] with x hx
    have hx_bd := hasBoundedVelDerivs_phasePartialDeriv hh_sm hh_fin α 0 x
    have hx_nu : ∀ β'' : Fin d → ℕ, ∑ i, β'' i ≤ ∑ i, β i →
        guoNuMem d γ b (velOnlyMultiDeriv β'' (phasePartialDeriv α 0 H x)) := by
      intro β'' hβ''
      have heq : velOnlyMultiDeriv β'' (phasePartialDeriv α 0 H x) =
          phasePartialDeriv α β'' H x := by
        ext v; exact (hH_pt β'' x v).symm
      rw [heq]; exact hx β'' (mem_velMultiIndices.mpr hβ'')
    have hvx := (hcoer hx_bd hx_nu).2
    have hrew1 : guoNuNormSq d γ b (velOnlyMultiDeriv β (phasePartialDeriv α 0 H x)) =
        guoNuNormSq d γ b (phasePartialDeriv α β H x) := by
      congr 1; ext v; exact (hH_pt β x v).symm
    have hrew2 : (∑ β' ∈ S_lt,
        guoNuNormSq d γ b (velOnlyMultiDeriv β' (phasePartialDeriv α 0 H x))) =
        ∑ β' ∈ S_lt, guoNuNormSq d γ b (phasePartialDeriv α β' H x) := by
      refine Finset.sum_congr rfl fun β' _ ↦ ?_
      congr 1; ext v; exact (hH_pt β' x v).symm
    have hrew3 : (∫ v, velOnlyMultiDeriv β (guoLinearL d γ b (phasePartialDeriv α 0 H x)) v *
        velOnlyMultiDeriv β (phasePartialDeriv α 0 H x) v) =
        ∫ v, phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v *
          phasePartialDeriv α β H x v :=
      integral_congr_ae (.of_forall fun v ↦ by dsimp only; rw [hL_pt x v, hH_pt β x v])
    rwa [hrew1, hrew2, hrew3] at hvx
  have hLHS1_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (1 / 2 : ℝ) * guoNuNormSq d γ b (phasePartialDeriv α β H x)) volume :=
    (hβ_int.integral_prod_left.congr (.of_forall fun _ ↦ rfl)).const_mul (1 / 2 : ℝ)
  have hLHS2_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      Cβ * ∑ β' ∈ S_lt, guoNuNormSq d γ b (phasePartialDeriv α β' H x)) volume := by
    refine (integrable_finset_sum_L S_lt fun β' hβ' ↦ ?_).const_mul Cβ
    exact (hβ'_int β' (Finset.mem_filter.mp hβ').1).integral_prod_left.congr
      (.of_forall fun _ ↦ rfl)
  have hLHS_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (1 / 2 : ℝ) * guoNuNormSq d γ b (phasePartialDeriv α β H x) -
        Cβ * ∑ β' ∈ S_lt, guoNuNormSq d γ b (phasePartialDeriv α β' H x)) volume :=
    hLHS1_int.sub hLHS2_int
  have hRHS_x_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v, phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v *
        phasePartialDeriv α β H x v) volume :=
    hRHS_int.integral_prod_left.congr (.of_forall fun _ ↦ rfl)
  have hmono := integral_mono_ae hLHS_int hRHS_x_int hae_ineq
  have hsum_int_x : (∫ x : UnitAddTorus (Fin d),
      ∑ β' ∈ S_lt, guoNuNormSq d γ b (phasePartialDeriv α β' H x)) =
      ∑ β' ∈ S_lt, ∫ x : UnitAddTorus (Fin d),
        guoNuNormSq d γ b (phasePartialDeriv α β' H x) :=
    integral_finset_sum_L S_lt fun β' hβ' ↦
      (hβ'_int β' (Finset.mem_filter.mp hβ').1).integral_prod_left.congr
        (.of_forall fun _ ↦ rfl)
  rw [integral_sub hLHS1_int hLHS2_int, integral_const_mul, integral_const_mul,
    hsum_int_x] at hmono
  have hRHS_prod : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 *
        phasePartialDeriv α β H q.1 q.2) =
      ∫ x : UnitAddTorus (Fin d),
        ∫ v, phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v *
          phasePartialDeriv α β H x v := by
    rw [Measure.volume_eq_prod, integral_prod _ hRHS_int]
  have hβ_prod : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β H q.1 q.2) ^ 2) =
      ∫ x : UnitAddTorus (Fin d), guoNuNormSq d γ b (phasePartialDeriv α β H x) := by
    rw [Measure.volume_eq_prod, integral_prod _ hβ_int]
    rfl
  have hβ'_prod : ∀ β' ∈ S_lt,
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β' H q.1 q.2) ^ 2) =
      ∫ x : UnitAddTorus (Fin d), guoNuNormSq d γ b (phasePartialDeriv α β' H x) :=
    fun β' hβ' ↦ by
      rw [Measure.volume_eq_prod, integral_prod _ (hβ'_int β' (Finset.mem_filter.mp hβ').1)]
      rfl
  have hLHS_eq : (1 / 2 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β H q.1 q.2) ^ 2) -
        Cβ * ∑ β' ∈ S_lt,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β' H q.1 q.2) ^ 2 =
      (1 / 2 : ℝ) * (∫ x : UnitAddTorus (Fin d),
          guoNuNormSq d γ b (phasePartialDeriv α β H x)) -
        Cβ * ∑ β' ∈ S_lt, ∫ x : UnitAddTorus (Fin d),
          guoNuNormSq d γ b (phasePartialDeriv α β' H x) := by
    congr 1
    · exact congrArg ((1 / 2 : ℝ) * ·) hβ_prod
    · exact congrArg (Cβ * ·) (Finset.sum_congr rfl hβ'_prod)
  calc (1 / 2 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β H q.1 q.2) ^ 2) -
        Cβ * ∑ β' ∈ S_lt,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β' H q.1 q.2) ^ 2
      = (1 / 2 : ℝ) * (∫ x : UnitAddTorus (Fin d),
            guoNuNormSq d γ b (phasePartialDeriv α β H x)) -
          Cβ * ∑ β' ∈ S_lt, ∫ x : UnitAddTorus (Fin d),
            guoNuNormSq d γ b (phasePartialDeriv α β' H x) := hLHS_eq
    _ ≤ ∫ x : UnitAddTorus (Fin d),
          ∫ v, phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v *
            phasePartialDeriv α β H x v := hmono
    _ = ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 *
            phasePartialDeriv α β H q.1 q.2 := hRHS_prod.symm

end IntegratedCoerciveL

end MeasureTheory
