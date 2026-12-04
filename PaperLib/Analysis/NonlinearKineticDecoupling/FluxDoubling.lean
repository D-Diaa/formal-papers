module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Two-Flux Kružkov Doubling of Variables

Establishes locally Lipschitz flux bounds, the algebraic Kružkov flux-difference identity, and the
two-flux doubling-of-variables inequality in one space dimension with the optimal $\mathrm{BV}$
flux-difference error term.

## Main declarations

- **Locally Lipschitz & clamped Kružkov flux bounds**:
  `locallyLipschitz_exists_lipschitzOnWith_of_isCompact`,
  `locallyLipschitz_exists_lipschitzOnWith_Icc`, `kruzkovFlux_sub_kruzkovFlux_eq`,
  `abs_kruzkovFlux_sub_le_of_lipschitzOnWith`.
- **Two-flux doubling of variables**: `kruzkov1D_twoFlux_doubling_ineq`.
-/

public section

open scoped ContDiff ENNReal NNReal

namespace MeasureTheory

open TauCeti.PDE

/-! ### Section 1: 1D Euclid/BV Helpers and Space-Time Test Integrability -/

section OneDimTVDAndHalfKruzkov

private lemma locallyIntegrable_euclid1_comp {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun x ↦ euclid1Equiv (v x)) volume := fun x ↦ by
  obtain ⟨U, hU, hi⟩ := hv x
  exact ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi⟩

private lemma eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) {v : ℝ → ℝ}
    (hv : LocallyIntegrable v volume) :
    eLpNorm (fun x ↦ spatialShift h (fun y ↦ euclid1Equiv (v y)) x - euclid1Equiv (v x)) 1
        volume =
      eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume := by
  have hf1 : AEStronglyMeasurable
      (fun x ↦ spatialShift h (fun y ↦ euclid1Equiv (v y)) x - euclid1Equiv (v x)) volume :=
    (((locallyIntegrable_spatialShift_iff h (fun y ↦ euclid1Equiv (v y))).mpr
      (locallyIntegrable_euclid1_comp hv)).sub
      (locallyIntegrable_euclid1_comp hv)).aestronglyMeasurable
  have hf2 : AEStronglyMeasurable (fun x ↦ spatialShift h v x - v x) volume :=
    (((locallyIntegrable_spatialShift_iff h v).mpr hv).sub hv).aestronglyMeasurable
  refine eLpNorm_congr_norm_ae hf1 hf2 (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [spatialShift_apply, ← map_sub euclid1Equiv, euclid1Equiv.norm_map]

private lemma ae_abs_le_toReal_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ⊤ μ) :
    ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ⊤ μ).toReal := by
  have hfin : eLpNormEssSup g μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact hg.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  rw [← Real.norm_eq_abs, eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (by rw [ofReal_norm]; exact hx)

private lemma deriv_t_cont_1D {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) :=
    funext (deriv_fst_eq_fderiv hφ)
  rw [heq]; fun_prop

private lemma deriv_x_cont_1D {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) :=
    funext (deriv_snd_eq_fderiv hφ)
  rw [heq]; fun_prop

private lemma integrableOn_mul_deriv_t_1D {D : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ} (hg_m : AEStronglyMeasurable g (volume.restrict D))
    {C : ℝ} (hg_b : ∀ᵐ p ∂volume.restrict D, |g p| ≤ C)
    {φ : ℝ × ℝ → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    IntegrableOn (fun p ↦ g p * deriv (fun t ↦ φ (t, p.2)) p.1) D volume := by
  have hd := (integrable_deriv_t_smoothCompactTest hφ).integrableOn (s := D)
  refine (hd.norm.const_mul (max C 0)).mono (hg_m.mul hd.aestronglyMeasurable) ?_
  filter_upwards [hg_b] with p hp
  rw [norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hp.trans (le_max_left C 0)) (norm_nonneg _)

private lemma integrableOn_mul_deriv_x_1D {D : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ} (hg_m : AEStronglyMeasurable g (volume.restrict D))
    {C : ℝ} (hg_b : ∀ᵐ p ∂volume.restrict D, |g p| ≤ C)
    {φ : ℝ × ℝ → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    IntegrableOn (fun p ↦ g p * deriv (fun x ↦ φ (p.1, x)) p.2) D volume := by
  have hd := (integrable_deriv_x_smoothCompactTest hφ).integrableOn (s := D)
  refine (hd.norm.const_mul (max C 0)).mono (hg_m.mul hd.aestronglyMeasurable) ?_
  filter_upwards [hg_b] with p hp
  rw [norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hp.trans (le_max_left C 0)) (norm_nonneg _)

end OneDimTVDAndHalfKruzkov

/-! ### Section 2: Locally Lipschitz Constants on Compacts and Clamped Kružkov Flux Bounds -/

section LocallyLipschitzFlux

/-- Every locally Lipschitz function $f : \alpha \to \mathbb{R}$ on a pseudometric space is
globally Lipschitz on any compact subset $K \subseteq \alpha$. -/
theorem locallyLipschitz_exists_lipschitzOnWith_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {f : α → ℝ} (hf : LocallyLipschitz f) {K : Set α} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, lipschitzOnWith_empty 0 f⟩
  · have hloc : ∀ x : α, ∃ Kx : ℝ≥0, ∃ r > 0, LipschitzOnWith Kx f (Metric.ball x r) := by
      intro x
      obtain ⟨Kx, t, ht, hL⟩ := hf x
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ht
      exact ⟨Kx, r, hr, hL.mono hsub⟩
    choose Kx rx hrx hLx using hloc
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (rx x.1))
      (fun _ ↦ Metric.isOpen_ball)
      fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrx x)⟩
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
      (fun i : s ↦ Metric.isOpen_ball (x := i.1.1) (ε := rx i.1.1))
      fun x hx ↦ by
        obtain ⟨i, his, him⟩ := Set.mem_iUnion₂.mp (hs hx)
        exact Set.mem_iUnion.mpr ⟨⟨i, his⟩, him⟩
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    let K₀ : ℝ≥0 := s.sup fun i : K ↦ Kx i.1
    let L : ℝ≥0 := max K₀ (Real.toNNReal (2 * max M 0 / δ))
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rcases lt_or_ge (dist a b) δ with hlt | hge
    · obtain ⟨⟨i, hi⟩, hball⟩ := hleb a ha
      have ha_in : a ∈ Metric.ball i.1 (rx i.1) := hball (Metric.mem_ball_self hδ)
      have hb_in : b ∈ Metric.ball i.1 (rx i.1) := hball (by simpa [Metric.mem_ball, dist_comm])
      have hKi : Kx i.1 ≤ L := (Finset.le_sup (f := fun j : K ↦ Kx j.1) hi).trans (le_max_left _ _)
      exact ((hLx i.1).dist_le_mul a ha_in b hb_in).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hKi) dist_nonneg)
    · have ha_bd : |f a| ≤ max M 0 :=
        (show |f a| ≤ M by simpa [Real.norm_eq_abs] using hM a ha).trans (le_max_left _ _)
      have hb_bd : |f b| ≤ max M 0 :=
        (show |f b| ≤ M by simpa [Real.norm_eq_abs] using hM b hb).trans (le_max_left _ _)
      have htri : dist (f a) (f b) ≤ 2 * max M 0 := by
        rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith)
      have hdiv : 2 * max M 0 / δ ≤ (L : ℝ) :=
        (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right K₀ _))
      calc dist (f a) (f b) ≤ (2 * max M 0 / δ) * δ := by
            rwa [div_mul_cancel₀ _ hδ.ne']
        _ ≤ (L : ℝ) * dist a b := mul_le_mul hdiv hge hδ.le (NNReal.coe_nonneg L)

/-- Every locally Lipschitz flux $f : \mathbb{R} \to \mathbb{R}$ is globally Lipschitz on
$[-B, B]$ for every $B \in \mathbb{R}$. -/
theorem locallyLipschitz_exists_lipschitzOnWith_Icc {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    (B : ℝ) : ∃ L : ℝ≥0, LipschitzOnWith L f (Set.Icc (-B) B) :=
  locallyLipschitz_exists_lipschitzOnWith_of_isCompact hf isCompact_Icc

/-- Algebraic difference identity for the scalar Kružkov entropy flux:
$q^g_k(v) - q^f_k(v) = q^{g - f}_k(v)$. -/
theorem kruzkovFlux_sub_kruzkovFlux_eq (f g : ℝ → ℝ) (k v : ℝ) :
    kruzkovFlux g k v - kruzkovFlux f k v = kruzkovFlux (fun s ↦ g s - f s) k v := by
  simp only [kruzkovFlux_apply]
  split_ifs <;> ring

private def clampIcc (B s : ℝ) : ℝ := max (-B) (min s B)

private lemma clampIcc_mem {B : ℝ} (hB : 0 ≤ B) (s : ℝ) : clampIcc B s ∈ Set.Icc (-B) B :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma clampIcc_eq_self {B s : ℝ} (hs : s ∈ Set.Icc (-B) B) : clampIcc B s = s := by
  rw [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

private lemma abs_clampIcc_sub_le (B x y : ℝ) :
    |clampIcc B x - clampIcc B y| ≤ |x - y| := by
  have h : LipschitzWith 1 (clampIcc B) :=
    ((LipschitzWith.id.min_const B).const_max (-B) : LipschitzWith 1 (clampIcc B))
  simpa [Real.dist_eq] using h.dist_le_mul x y

private lemma lipschitzWith_comp_clampIcc {f : ℝ → ℝ} {L : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hf : LipschitzOnWith L f (Set.Icc (-B) B)) :
    ∀ x y : ℝ, |f (clampIcc B x) - f (clampIcc B y)| ≤ (L : ℝ) * |x - y| := fun x y ↦ by
  have h := hf.dist_le_mul _ (clampIcc_mem hB x) _ (clampIcc_mem hB y)
  simp only [Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_clampIcc_sub_le B x y) (NNReal.coe_nonneg L))

/-- Kružkov flux Lipschitz bound on $[-B, B]$: if $f$ is $L$-Lipschitz on $[-B, B]$ ($B \ge 0$),
then $|q^f_a(b_1) - q^f_a(b_2)| \le L |b_1 - b_2|$ for all $a, b_1, b_2 \in [-B, B]$. -/
theorem abs_kruzkovFlux_sub_le_of_lipschitzOnWith {f : ℝ → ℝ} {L : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hf : LipschitzOnWith L f (Set.Icc (-B) B)) {a b₁ b₂ : ℝ} (ha : |a| ≤ B)
    (hb₁ : |b₁| ≤ B) (hb₂ : |b₂| ≤ B) :
    |kruzkovFlux f a b₁ - kruzkovFlux f a b₂| ≤ (L : ℝ) * |b₁ - b₂| := by
  let fc : ℝ → ℝ := fun s ↦ f (clampIcc B s)
  have hfc : ∀ x y : ℝ, |fc x - fc y| ≤ (L : ℝ) * |x - y| := lipschitzWith_comp_clampIcc hB hf
  have h1 : kruzkovFlux fc a b₁ = kruzkovFlux f a b₁ := by
    simp only [kruzkovFlux_apply, fc, clampIcc_eq_self (abs_le.mp ha),
      clampIcc_eq_self (abs_le.mp hb₁)]
  have h2 : kruzkovFlux fc a b₂ = kruzkovFlux f a b₂ := by
    simp only [kruzkovFlux_apply, fc, clampIcc_eq_self (abs_le.mp ha),
      clampIcc_eq_self (abs_le.mp hb₂)]
  rw [← h1, ← h2]
  exact abs_kruzkovFlux_sub_le hfc a b₁ b₂

private lemma abs_kruzkovFlux_le_of_lipschitzOnWith {f : ℝ → ℝ} {L : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hf : LipschitzOnWith L f (Set.Icc (-B) B)) {a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |kruzkovFlux f a b| ≤ (L : ℝ) * |a - b| := by
  simpa [kruzkovFlux_self, abs_sub_comm] using
    abs_kruzkovFlux_sub_le_of_lipschitzOnWith hB hf ha hb ha

private lemma continuous_kruzkovFlux_pair {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (fun p : ℝ × ℝ ↦ kruzkovFlux h p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ kruzkovFlux h p.1 p.2) =
      fun p ↦ 2 * h (max p.1 p.2) - h p.1 - h p.2 := funext fun p ↦ by
    rw [kruzkovFlux_apply]; rcases le_total p.1 p.2 with hle | hlt
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hle).elim, max_eq_right hle]; ring
    · rcases eq_or_lt_of_le hlt with h0 | hgt
      · simp [h0]; ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ (not_le.mpr hgt hc).elim, max_eq_left hlt]; ring
  rw [heq]; fun_prop

end LocallyLipschitzFlux

/-! ### Section 3: Two-Flux Doubling of Variables and Optimal BV Error Estimate -/

section TwoFluxDoubling

private lemma lipschitzOnWith_sub_add {f g : ℝ → ℝ} {L ε : ℝ≥0} {s : Set ℝ}
    (hf : LipschitzOnWith L f s) (hdiff : LipschitzOnWith ε (fun r ↦ f r - g r) s) :
    LipschitzOnWith (L + ε) g s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 := hf.dist_le_mul x hx y hy
  have h2 := hdiff.dist_le_mul x hx y hy
  simp only [Real.dist_eq] at h1 h2 ⊢
  have hid : g x - g y = (f x - f y) - ((f x - g x) - (f y - g y)) := by ring
  rw [hid]
  exact (abs_sub _ _).trans (by push_cast; linarith)

private lemma continuous_comp_clampIcc {f : ℝ → ℝ} {L : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hf : LipschitzOnWith L f (Set.Icc (-B) B)) :
    Continuous (fun s ↦ f (clampIcc B s)) :=
  (LipschitzWith.of_dist_le' (K := (L : ℝ)) fun a b ↦ by
    simpa [Real.dist_eq] using lipschitzWith_comp_clampIcc hB hf a b).continuous

private lemma bound_comp_clampIcc {f : ℝ → ℝ} {L : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hf : LipschitzOnWith L f (Set.Icc (-B) B)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |f (clampIcc B s)| ≤ C := by
  let C := |f 0| + (L : ℝ) * B
  refine ⟨C, add_nonneg (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg L) hB), fun s ↦ ?_⟩
  have hm := clampIcc_mem hB s
  have h1 := hf.dist_le_mul _ hm 0 ⟨by linarith, hB⟩
  simp only [Real.dist_eq, sub_zero] at h1
  have h2 : |clampIcc B s| ≤ B := abs_le.mpr hm
  have h3 := abs_sub_abs_le_abs_sub (f (clampIcc B s)) (f 0)
  nlinarith [NNReal.coe_nonneg L]

private lemma eLpNorm_ofReal_abs_sub_le_of_tv {v : ℝ → ℝ → ℝ} {V s η : ℝ} (hV : 0 ≤ V)
    (hη : 0 < η) (hv_loc : LocallyIntegrable (v s) volume)
    (htv : distributionalTV (fun y ↦ euclid1Equiv (v s y)) ≤ ENNReal.ofReal V) :
    ∫⁻ y : ℝ, ENNReal.ofReal |v s (y - η) - v s y| ≤ ENNReal.ofReal (V * η) := by
  have hsub := eLpNorm_spatialShift_sub_le_of_distributionalTV_le hV η
    (locallyIntegrable_euclid1_comp hv_loc) htv
  rw [eLpNorm_spatialShift_sub_euclid1_eq η hv_loc,
    eLpNorm_one_eq_lintegral_eNorm (show AEStronglyMeasurable
      (fun x ↦ spatialShift η (v s) x - v s x) volume from
      (((locallyIntegrable_spatialShift_iff η (v s)).mpr hv_loc).sub hv_loc).aestronglyMeasurable),
    abs_of_pos hη] at hsub
  simpa only [spatialShift_apply, Real.eNorm_eq_ofReal_abs] using hsub

private lemma lintegral_ofReal_mollifier_eq_one {κ : ℝ → ℝ} (hκ_cd : ContDiff ℝ ∞ κ)
    (hκ_cs : HasCompactSupport κ) (hκ_nn : ∀ x, 0 ≤ κ x) (hκ_one : ∫ x : ℝ, κ x = 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (κ x) = 1 := by
  have hi := hκ_cd.continuous.integrable_of_hasCompactSupport (μ := volume) hκ_cs
  have heq := ofReal_integral_norm_eq_lintegral_eNorm hi
  simpa only [Real.norm_of_nonneg (hκ_nn _), Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hκ_nn _),
    hκ_one, ENNReal.ofReal_one] using heq.symm

private lemma mem_doubling_compact_of {Rφ δ₀ c₀ c : ℝ} (hc : |c| ≤ c₀)
    {φ : ℝ × ℝ → ℝ} {ρ κ : ℝ → ℝ}
    (hRφ : tsupport φ ⊆ Metric.closedBall 0 Rφ)
    (hρ_ts : tsupport ρ ⊆ Metric.closedBall 0 δ₀)
    (hκ_ts : tsupport κ ⊆ Metric.closedBall 0 1)
    {pq : (ℝ × ℝ) × (ℝ × ℝ)}
    (h1 : pq.1 ∈ tsupport φ) (h2 : pq.1.1 - pq.2.1 ∈ tsupport ρ)
    (h3 : pq.1.2 - (pq.2.2 + c) ∈ tsupport κ) :
    pq ∈ Metric.closedBall (0 : ℝ × ℝ) (max Rφ 0) ×ˢ
      Metric.closedBall (0 : ℝ × ℝ) (max Rφ 0 + max δ₀ 1 + c₀) := by
  have hc₀ : 0 ≤ c₀ := (abs_nonneg c).trans hc
  have hp1 : pq.1 ∈ Metric.closedBall 0 (max Rφ 0) :=
    Metric.closedBall_subset_closedBall (le_max_left Rφ 0) (hRφ h1)
  have h1n : |pq.1.1| ≤ max Rφ 0 ∧ |pq.1.2| ≤ max Rφ 0 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs] at hp1
    exact max_le_iff.mp hp1
  have h2ρ : |pq.1.1 - pq.2.1| ≤ δ₀ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hρ_ts h2
  have h2κ : |pq.1.2 - (pq.2.2 + c)| ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hκ_ts h3
  refine ⟨hp1, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · have htri := abs_sub pq.1.1 (pq.1.1 - pq.2.1)
    rw [sub_sub_cancel] at htri
    linarith [h1n.1, h2ρ, le_max_left δ₀ 1]
  · have htri := abs_sub (pq.1.2 - c) (pq.1.2 - (pq.2.2 + c))
    have hd : (pq.1.2 - c) - (pq.1.2 - (pq.2.2 + c)) = pq.2.2 := by ring
    rw [hd] at htri
    have hq2 := htri.trans (add_le_add (abs_sub pq.1.2 c) le_rfl)
    linarith [h1n.2, h2κ, hc, le_max_right δ₀ 1]

private lemma prod_restrict_doubling_measure_ne_top {K₁ K₂ : Set (ℝ × ℝ)}
    (hK : IsCompact (K₁ ×ˢ K₂)) :
    let μD := (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    (μD.prod μD) (K₁ ×ˢ K₂) ≠ ⊤ := by
  intro μD
  have hle : (μD.prod μD) (K₁ ×ˢ K₂) ≤ (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) (K₁ ×ˢ K₂) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self _
  exact (hle.trans_lt hK.measure_lt_top).ne

private lemma kruzkovFlux_abs_le_two_mul {h : ℝ → ℝ} {C : ℝ} (hh : ∀ s, |h s| ≤ C) (a b : ℝ) :
    |kruzkovFlux h a b| ≤ 2 * C := by
  rw [kruzkovFlux_apply]; split_ifs <;> exact (abs_sub _ _).trans (by linarith [hh a, hh b])

private lemma doubling_kernel_zero_of_notMem {Rφ δ₀ c₀ c : ℝ} (hc : |c| ≤ c₀)
    {φ : ℝ × ℝ → ℝ} {ρ κ : ℝ → ℝ} (hRφ : tsupport φ ⊆ Metric.closedBall 0 Rφ)
    (hρ_ts : tsupport ρ ⊆ Metric.closedBall 0 δ₀)
    (hκ_ts : tsupport κ ⊆ Metric.closedBall 0 1) {pq : (ℝ × ℝ) × (ℝ × ℝ)}
    (hpq : pq ∉ Metric.closedBall (0 : ℝ × ℝ) (max Rφ 0) ×ˢ
      Metric.closedBall (0 : ℝ × ℝ) (max Rφ 0 + max δ₀ 1 + c₀)) :
    φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - (pq.2.2 + c)) = 0 := by
  by_cases h1 : pq.1 ∈ tsupport φ
  · by_cases h2 : pq.1.1 - pq.2.1 ∈ tsupport ρ
    · have h3 : pq.1.2 - (pq.2.2 + c) ∉ tsupport κ := fun hm ↦
        hpq (mem_doubling_compact_of hc hRφ hρ_ts hκ_ts h1 h2 hm)
      simp [eq_zero_of_notMem_tsupport h3]
    · simp [eq_zero_of_notMem_tsupport h2]
  · simp [eq_zero_of_notMem_tsupport h1]

private lemma ae_abs_indicator_le_1D {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {B : ℝ}
    (hB : 0 ≤ B) {v : ℝ → ℝ → ℝ}
    (hvb : ∀ᵐ q ∂volume.restrict D, |v q.1 q.2| ≤ B) :
    ∀ᵐ p ∂volume, |Set.indicator D (Function.uncurry v) p| ≤ B := by
  rw [ae_iff]
  have hsub : {p | ¬ |Set.indicator D (Function.uncurry v) p| ≤ B} ⊆
      {p | ¬ |v p.1 p.2| ≤ B} ∩ D := fun p hp ↦ by
    by_cases hpD : p ∈ D
    · exact ⟨by simpa [Function.uncurry, Set.indicator_of_mem hpD] using hp, hpD⟩
    · exfalso; apply hp; simp [Set.indicator_of_notMem hpD, hB]
  exact measure_mono_null hsub (by rw [← Measure.restrict_apply' hD]; exact ae_iff.mp hvb)

private lemma deriv_φ_eq_zero_of_notMem {φ : ℝ × ℝ → ℝ} (hφ1 : ContDiff ℝ 1 φ) {p : ℝ × ℝ}
    (hp : p ∉ tsupport φ) :
    deriv (fun t ↦ φ (t, p.2)) p.1 = 0 ∧ deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
  have h0 := fderiv_eq_zero_of_notMem_tsupport hp
  exact ⟨by rw [deriv_fst_eq_fderiv hφ1 p, h0]; simp,
    by rw [deriv_snd_eq_fderiv hφ1 p, h0]; simp⟩

private lemma integrable_of_bound_on_compact_prod {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {K : Set (X × Y)}
    (hKm : MeasurableSet K) (hK : (μ.prod ν) K ≠ ⊤) {M : ℝ} (_hM : 0 ≤ M) {f : X × Y → ℝ}
    (hfm : AEStronglyMeasurable f (μ.prod ν)) (hbd : ∀ᵐ z ∂(μ.prod ν), z ∈ K → ‖f z‖ ≤ M)
    (hzero : ∀ z, z ∉ K → f z = 0) : Integrable f (μ.prod ν) := by
  refine ((integrableOn_const (C := M) hK eNorm_ne_top).integrable_indicator hKm).mono' hfm ?_
  filter_upwards [hbd] with z hz
  by_cases hmem : z ∈ K
  · rw [Set.indicator_of_mem hmem]; exact hz hmem
  · rw [Set.indicator_of_notMem hmem, hzero z hmem, norm_zero]

private lemma twoFlux_doubling_error_dq {u v : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    {h_c : ℝ → ℝ} {ε : ℝ≥0} (hh_lip : ∀ x y : ℝ, |h_c x - h_c y| ≤ (ε : ℝ) * |x - y|)
    {Ch : ℝ} (hCh_nn : 0 ≤ Ch) (hh_bd : ∀ s : ℝ, |h_c s| ≤ Ch)
    {T : ℝ} (_hT : 0 < T) {V : ℝ} (hV : 0 ≤ V)
    (hvb : ∀ᵐ q ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v q.1 q.2| ≤ B)
    (hv_loc : ∀ s ∈ Set.Ioo (0 : ℝ) T, LocallyIntegrable (v s) volume)
    (htv : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      distributionalTV (fun y ↦ euclid1Equiv (v s y)) ≤ ENNReal.ofReal V)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {Φ₀ : ℝ → ℝ} (hΦ₀_m : Measurable Φ₀) (hΦ₀_nn : ∀ t, 0 ≤ Φ₀ t)
    (hΦ₀_int : IntegrableOn Φ₀ (Set.Ioi (0 : ℝ)) volume) (hφ_le : ∀ t x, φ (t, x) ≤ Φ₀ t)
    {δ₀ : ℝ} (hφ_min : ∀ p ∈ tsupport φ, 2 * δ₀ < p.1)
    (hφ_max : ∀ p ∈ tsupport φ, p.1 + 2 * δ₀ < T)
    {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ)
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_ts : tsupport ρ ⊆ Metric.closedBall 0 δ₀)
    (hρ_one : ∫ t : ℝ, ρ t = 1)
    {κ : ℝ → ℝ} (hκ_cd : ContDiff ℝ ∞ κ) (hκ_cs : HasCompactSupport κ)
    (hκ_nn : ∀ x, 0 ≤ κ x) (hκ_ts : tsupport κ ⊆ Metric.closedBall 0 1)
    (hκ_one : ∫ x : ℝ, κ x = 1)
    (hu_m : AEStronglyMeasurable (Function.uncurry u)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hv_m : AEStronglyMeasurable (Function.uncurry v)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1) :
    let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
    let μD : Measure (ℝ × ℝ) := volume.restrict D
    ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
      kruzkovFlux h_c (Function.uncurry u pq.1) (Function.uncurry v pq.2) *
        (φ pq.1 * ρ (pq.1.1 - pq.2.1) *
          ((κ (pq.1.2 - (pq.2.2 + η)) - κ (pq.1.2 - pq.2.2)) / η)) ∂(μD.prod μD) ≤
      (ε : ℝ) * V * ∫ t in Set.Ioi (0 : ℝ), Φ₀ t := by
  intro D μD
  have hD_prod : μD = (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
    dsimp only [μD, D]; rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hh_cont : Continuous h_c := (LipschitzWith.of_dist_le' (K := (ε : ℝ)) fun a b ↦ by
    simpa [Real.dist_eq] using hh_lip a b).continuous
  have hkf_cont := continuous_kruzkovFlux_pair hh_cont
  have hkf_bd := kruzkovFlux_abs_le_two_mul hh_bd
  let e_sub : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun pq ↦ (pq.1, (pq.2.1, pq.2.2 - η))
      invFun := fun pq ↦ (pq.1, (pq.2.1, pq.2.2 + η))
      left_inv := fun pq ↦ Prod.ext rfl (Prod.ext rfl (by simp))
      right_inv := fun pq ↦ Prod.ext rfl (Prod.ext rfl (by simp))
      measurable_toFun := measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).sub_const η))
      measurable_invFun := measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).add_const η)) }
  have hP_mp : MeasurePreserving e_sub (μD.prod μD) (μD.prod μD) := by
    have h2 : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, q.2 - η)) μD μD := by
      dsimp only [μD] at *; rw [hD_prod]
      exact (MeasurePreserving.id _).prod (measurePreserving_sub_right volume η)
    exact (MeasurePreserving.id μD).prod h2
  obtain ⟨Rφ, hRφ⟩ :=
    hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let K₁ : Set (ℝ × ℝ) := Metric.closedBall 0 (max Rφ 0)
  let K₂ : Set (ℝ × ℝ) := Metric.closedBall 0 (max Rφ 0 + max δ₀ 1 + 1)
  have hK_comp : IsCompact (K₁ ×ˢ K₂) :=
    (ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _)
  have hK_fin := prod_restrict_doubling_measure_ne_top hK_comp
  obtain ⟨Cφ, hCφ⟩ := hφ.isSmoothCompactTestOn.hasCompactSupport.exists_bound_of_continuous
    hφ.isSmoothCompactTestOn.contDiff.continuous
  obtain ⟨Cρ, hCρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
  obtain ⟨Cκ, hCκ⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
  let Ckern := max Cφ 0 * max Cρ 0 * max Cκ 0
  have hkern_bd : ∀ pq : (ℝ × ℝ) × (ℝ × ℝ),
      |φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2)| ≤ Ckern := fun pq ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ((hCφ _).trans (le_max_left _ _))
      ((hCρ _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
      ((hCκ _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hint_c : ∀ {c : ℝ}, |c| ≤ 1 →
      Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
        kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2) *
          (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - (pq.2.2 + c)))) (μD.prod μD) := by
    intro c hc
    have hc_k : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
        φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - (pq.2.2 + c)) :=
      ((hφ.isSmoothCompactTestOn.contDiff.continuous.comp continuous_fst).mul
        (hρ_cd.continuous.comp (by fun_prop))).mul (hκ_cd.continuous.comp (by fun_prop))
    refine integrable_of_bound_on_compact_prod hK_comp.measurableSet hK_fin (M := 2 * Ch * Ckern)
      (by positivity)
      ((hkf_cont.comp_aestronglyMeasurable
        ((hu_m.comp_fst (ν := μD)).prodMk (hv_m.comp_snd (μ := μD)))).mul
        hc_k.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun pq _ ↦ by
        have hk : |φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - (pq.2.2 + c))| ≤ Ckern := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul ((hCφ _).trans (le_max_left _ _))
            ((hCρ _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
            ((hCκ _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hkf_bd _ _) hk (abs_nonneg _) (by positivity))
      (fun pq hpq ↦ by rw [doubling_kernel_zero_of_notMem hc hRφ hρ_ts hκ_ts hpq, mul_zero])
  have hi_eta := hint_c (c := η) (by rw [abs_of_pos hη]; exact hη_le)
  have hi_0 : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2) *
        (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2))) (μD.prod μD) := by
    simpa only [add_zero] using hint_c (c := 0) (by simp)
  have hshift_eq : ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
        kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2) *
          (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - (pq.2.2 + η))) ∂(μD.prod μD) =
      ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
        kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 (pq.2.2 - η)) *
          (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2)) ∂(μD.prod μD) := by
    rw [← hP_mp.integral_comp e_sub.measurableEmbedding]
    exact integral_congr_ae (Filter.Eventually.of_forall fun pq ↦ by simp [e_sub, sub_add_cancel])
  have hi_eta' : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 (pq.2.2 - η)) *
        (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2))) (μD.prod μD) :=
    ((hP_mp.integrable_comp_emb e_sub.measurableEmbedding).mpr hi_eta).congr
      (Filter.Eventually.of_forall fun pq ↦ by simp [e_sub, sub_add_cancel])
  have hlhs_eq : ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
        kruzkovFlux h_c (Function.uncurry u pq.1) (Function.uncurry v pq.2) *
          (φ pq.1 * ρ (pq.1.1 - pq.2.1) *
            ((κ (pq.1.2 - (pq.2.2 + η)) - κ (pq.1.2 - pq.2.2)) / η)) ∂(μD.prod μD) =
      η⁻¹ * ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
        (kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 (pq.2.2 - η)) -
          kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2)) *
          (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2)) ∂(μD.prod μD) := by
    rw [show (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
          kruzkovFlux h_c (Function.uncurry u pq.1) (Function.uncurry v pq.2) *
            (φ pq.1 * ρ (pq.1.1 - pq.2.1) *
              ((κ (pq.1.2 - (pq.2.2 + η)) - κ (pq.1.2 - pq.2.2)) / η))) =
        fun pq ↦ η⁻¹ * (kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2) *
            (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - (pq.2.2 + η))) -
          kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2) *
            (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2))) from
      funext fun pq ↦ by simp only [Function.uncurry]; ring,
      integral_const_mul, integral_sub hi_eta hi_0, hshift_eq, ← integral_sub hi_eta' hi_0]
    simp_rw [← sub_mul]
  let F : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun pq ↦
    |v pq.2.1 (pq.2.2 - η) - v pq.2.1 pq.2.2| *
      (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2))
  have hv_m2 := hv_m.comp_snd (μ := μD)
  have hv_s2 : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ v pq.2.1 (pq.2.2 - η))
      (μD.prod μD) := hv_m2.comp_quasiMeasurePreserving hP_mp.quasiMeasurePreserving
  have hvb2 := (Measure.quasiMeasurePreserving_snd (μ := μD)).ae hvb
  have hF_nn : ∀ pq, 0 ≤ F pq := fun pq ↦
    mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (hφ.nonneg _) (hρ_nn _)) (hκ_nn _))
  have hF_int : Integrable F (μD.prod μD) := by
    have hc_k : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
        φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2) :=
      ((hφ.isSmoothCompactTestOn.contDiff.continuous.comp continuous_fst).mul
        (hρ_cd.continuous.comp (by fun_prop))).mul (hκ_cd.continuous.comp (by fun_prop))
    refine integrable_of_bound_on_compact_prod hK_comp.measurableSet hK_fin (M := 2 * B * Ckern)
      (by positivity)
      ((hv_s2.sub hv_m2).norm.mul hc_k.aestronglyMeasurable)
      ((hP_mp.quasiMeasurePreserving.ae hvb2).and hvb2 |>.mono fun pq ⟨h1, h2⟩ _ ↦ by
        change |v pq.2.1 (pq.2.2 - η)| ≤ B at h1
        rw [Real.norm_of_nonneg (hF_nn pq)]
        have hk1 := (le_abs_self _).trans (hkern_bd pq)
        exact mul_le_mul ((abs_sub (v pq.2.1 (pq.2.2 - η)) (v pq.2.1 pq.2.2)).trans
          (by linarith : _ ≤ 2 * B)) hk1
          (mul_nonneg (mul_nonneg (hφ.nonneg _) (hρ_nn _)) (hκ_nn _)) (by positivity))
      fun pq hpq ↦ by
        have h0 := doubling_kernel_zero_of_notMem (c := 0) (by simp) hRφ hρ_ts hκ_ts hpq
        simp only [add_zero] at h0; simp [F, h0]
  have hle_F : ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
        (kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 (pq.2.2 - η)) -
          kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2)) *
          (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2)) ∂(μD.prod μD) ≤
      (ε : ℝ) * ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), F pq ∂(μD.prod μD) := by
    rw [← integral_const_mul]
    refine integral_mono ((hi_eta'.sub hi_0).congr (Filter.Eventually.of_forall fun pq ↦
      (sub_mul _ _ _).symm)) (hF_int.const_mul (ε : ℝ)) fun pq ↦ ?_
    have hk_nn := mul_nonneg (mul_nonneg (hφ.nonneg pq.1) (hρ_nn (pq.1.1 - pq.2.1)))
      (hκ_nn (pq.1.2 - pq.2.2))
    have hfl := abs_kruzkovFlux_sub_le hh_lip (u pq.1.1 pq.1.2)
      (v pq.2.1 (pq.2.2 - η)) (v pq.2.1 pq.2.2)
    dsimp only [F]; nlinarith [le_abs_self (kruzkovFlux h_c (u pq.1.1 pq.1.2)
      (v pq.2.1 (pq.2.2 - η)) - kruzkovFlux h_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2))]
  have hF_le_bound : ∫ pq, F pq ∂(μD.prod μD) ≤ (V * η) * ∫ t in Set.Ioi (0 : ℝ), Φ₀ t := by
    let V_mk := hv_m.mk (Function.uncurry v)
    have hV_ae : Function.uncurry v =ᵐ[μD] V_mk := hv_m.ae_eq_mk
    have hV_ae_slice : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ∀ᵐ y ∂volume, v s y = V_mk (s, y) := by
      rw [hD_prod] at hV_ae; exact Measure.ae_ae_of_ae_prod hV_ae
    have hF_enorm : ENNReal.ofReal (∫ pq, F pq ∂(μD.prod μD)) =
        ∫⁻ pq, ENNReal.ofReal (F pq) ∂(μD.prod μD) := by
      simpa only [Real.norm_of_nonneg (hF_nn _), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (hF_nn _)] using ofReal_integral_norm_eq_lintegral_eNorm hF_int
    have hIoo_vanish : ∀ t x s : ℝ, s ∉ Set.Ioo (0 : ℝ) T → φ (t, x) * ρ (t - s) = 0 := by
      intro t x s hs
      by_cases hmem : (t, x) ∈ tsupport φ
      · refine mul_eq_zero_of_right _ (eq_zero_of_notMem_tsupport fun hm ↦ ?_)
        have hball := hρ_ts hm
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
        have hmin := hφ_min (t, x) hmem
        have hmax := hφ_max (t, x) hmem
        dsimp only at hmin hmax
        have hδ₀_nn : 0 ≤ δ₀ := (abs_nonneg (t - s)).trans hball
        exact hs ⟨by linarith [hmin, (abs_le.mp hball).2, hδ₀_nn],
          by linarith [hmax, (abs_le.mp hball).1, hδ₀_nn]⟩
      · simp [eq_zero_of_notMem_tsupport hmem]
    let M_fun : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun pq ↦ ENNReal.ofReal
      ((Set.Ioo (0 : ℝ) T).indicator (fun _ ↦ |V_mk (pq.2.1, pq.2.2 - η) - V_mk pq.2| *
        (Φ₀ pq.1.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2))) pq.2.1)
    have hVm := hv_m.stronglyMeasurable_mk.measurable
    have hM_meas : Measurable M_fun := ENNReal.measurable_ofReal.comp (Measurable.indicator
      ((continuous_abs.measurable.comp ((hVm.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).sub_const η))).sub (hVm.comp measurable_snd))).mul
        (((hΦ₀_m.comp (measurable_fst.comp measurable_fst)).mul
          (hρ_cd.continuous.measurable.comp ((measurable_fst.comp measurable_fst).sub
            (measurable_fst.comp measurable_snd)))).mul
          (hκ_cd.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub
            (measurable_snd.comp measurable_snd)))))
      (measurableSet_Ioo.preimage (measurable_fst.comp measurable_snd)))
    have hF_le_M : (fun pq ↦ ENNReal.ofReal (F pq)) ≤ᵐ[μD.prod μD] M_fun := by
      have h1 := (Measure.quasiMeasurePreserving_snd (μ := μD)).ae hV_ae
      have h2 := (hP_mp.quasiMeasurePreserving.ae h1).mono fun pq hpq ↦ by
        simpa [e_sub, Function.uncurry] using hpq
      filter_upwards [h1, h2] with pq hpq1 hpq2
      refine ENNReal.ofReal_le_ofReal ?_; dsimp only [F]
      by_cases hs : pq.2.1 ∈ Set.Ioo (0 : ℝ) T
      · rw [Set.indicator_of_mem hs, show v pq.2.1 pq.2.2 = Function.uncurry v pq.2 from rfl,
          hpq1, hpq2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hφ_le pq.1.1 pq.1.2) (hρ_nn (pq.1.1 - pq.2.1)))
          (hκ_nn (pq.1.2 - pq.2.2))) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hs]; simp [hIoo_vanish pq.1.1 pq.1.2 pq.2.1 hs]
    have hM_ton : ∫⁻ pq, M_fun pq ∂(μD.prod μD) ≤
        ENNReal.ofReal (V * η) * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Φ₀ t) := by
      rw [lintegral_prod _ hM_meas.aemeasurable]
      have houter : (∫⁻ p, ∫⁻ q, M_fun (p, q) ∂μD ∂μD) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, (∫⁻ q, M_fun ((t, x), q) ∂μD) := by
        calc (∫⁻ p, ∫⁻ q, M_fun (p, q) ∂μD ∂μD)
            = ∫⁻ p, (∫⁻ q, M_fun (p, q) ∂μD) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
                by conv_lhs => arg 1; rw [hD_prod]
          _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, (∫⁻ q, M_fun ((t, x), q) ∂μD) :=
                lintegral_prod _ (hM_meas.lintegral_prod_right' (ν := μD)).aemeasurable
      rw [houter]
      have hswap : ∀ t : ℝ, (∫⁻ x : ℝ, (∫⁻ q, M_fun ((t, x), q) ∂μD)) ≤
          ENNReal.ofReal (V * η) * ENNReal.ofReal (Φ₀ t) := fun t ↦ by
        have hm_tx : Measurable fun xq : ℝ × (ℝ × ℝ) ↦ M_fun ((t, xq.1), xq.2) :=
          hM_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        have hswap1 : (∫⁻ x : ℝ, (∫⁻ q, M_fun ((t, x), q) ∂μD)) =
            ∫⁻ q, (∫⁻ x : ℝ, M_fun ((t, x), q)) ∂μD := by
          rw [← lintegral_prod _ hm_tx.aemeasurable, lintegral_prod_symm' _ hm_tx]
        have hsplit : (∫⁻ q, (∫⁻ x : ℝ, M_fun ((t, x), q)) ∂μD) =
            ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ x : ℝ, M_fun ((t, x), (s, y)) := by
          calc (∫⁻ q, (∫⁻ x : ℝ, M_fun ((t, x), q)) ∂μD)
              = ∫⁻ q, (∫⁻ x : ℝ, M_fun ((t, x), q))
                  ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
                  conv_lhs => arg 1; rw [hD_prod]
            _ = ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ x : ℝ, M_fun ((t, x), (s, y)) :=
                  lintegral_prod _ hm_tx.lintegral_prod_left'.aemeasurable
        rw [hswap1, hsplit]
        have hx_int : ∀ s y : ℝ, ∫⁻ x : ℝ, M_fun ((t, x), (s, y)) =
            (Set.Ioo (0 : ℝ) T).indicator (fun _ ↦
              ENNReal.ofReal (Φ₀ t * ρ (t - s) * |V_mk (s, y - η) - V_mk (s, y)|)) s := by
          intro s y
          by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
          · rw [Set.indicator_of_mem hs, show (fun x : ℝ ↦ M_fun ((t, x), (s, y))) = fun x ↦
                ENNReal.ofReal (Φ₀ t * ρ (t - s) * |V_mk (s, y - η) - V_mk (s, y)|) *
                  ENNReal.ofReal (κ (x - y)) from funext fun x ↦ by
                dsimp only [M_fun]; rw [Set.indicator_of_mem hs, ← ENNReal.ofReal_mul (mul_nonneg
                  (mul_nonneg (hΦ₀_nn t) (hρ_nn _)) (abs_nonneg _))]; congr 1; ring,
              lintegral_const_mul' (ENNReal.ofReal _) (fun x ↦ ENNReal.ofReal (κ (x - y)))
                ENNReal.ofReal_ne_top,
              lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (κ z)) y,
              lintegral_ofReal_mollifier_eq_one hκ_cd hκ_cs hκ_nn hκ_one, mul_one]
          · rw [Set.indicator_of_notMem hs]; simp [M_fun, hs]
        simp_rw [hx_int]
        have hs_ae : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
            (∫⁻ y : ℝ, (Set.Ioo (0 : ℝ) T).indicator (fun _ ↦
              ENNReal.ofReal (Φ₀ t * ρ (t - s) * |V_mk (s, y - η) - V_mk (s, y)|)) s) ≤
            ENNReal.ofReal (V * η) * ENNReal.ofReal (Φ₀ t) * ENNReal.ofReal (ρ (t - s)) := by
          filter_upwards [hV_ae_slice] with s hs_slice
          by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
          · have hsh := (measurePreserving_sub_right volume η).quasiMeasurePreserving.ae
              (hs_slice.mono fun _ h ↦ h.symm)
            have heq_y : (fun y ↦ ENNReal.ofReal (Φ₀ t * ρ (t - s) *
                |V_mk (s, y - η) - V_mk (s, y)|)) =ᵐ[volume] fun y ↦
                (ENNReal.ofReal (Φ₀ t) * ENNReal.ofReal (ρ (t - s))) *
                  ENNReal.ofReal |v s (y - η) - v s y| := by
              filter_upwards [hs_slice, hsh] with y hy1 hy2
              rw [← hy1, hy2, ENNReal.ofReal_mul (mul_nonneg (hΦ₀_nn t) (hρ_nn _)),
                ENNReal.ofReal_mul (hΦ₀_nn t)]
            simp_rw [Set.indicator_of_mem hs]
            rw [lintegral_congr_ae heq_y, lintegral_const_mul' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            exact (mul_le_mul_of_nonneg_left
              (eLpNorm_ofReal_abs_sub_le_of_tv hV hη (hv_loc s hs) (htv s hs)) zero_le).trans_eq
              (by ring)
          · simp [hs]
        calc ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ y : ℝ, (Set.Ioo (0 : ℝ) T).indicator (fun _ ↦
                ENNReal.ofReal (Φ₀ t * ρ (t - s) * |V_mk (s, y - η) - V_mk (s, y)|)) s
            ≤ ∫⁻ s in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (V * η) * ENNReal.ofReal (Φ₀ t) * ENNReal.ofReal (ρ (t - s)) :=
              lintegral_mono_ae hs_ae
          _ ≤ ∫⁻ s : ℝ,
                (ENNReal.ofReal (V * η) * ENNReal.ofReal (Φ₀ t)) * ENNReal.ofReal (ρ (t - s)) :=
              lintegral_mono' Measure.restrict_le_self le_rfl
          _ = (ENNReal.ofReal (V * η) * ENNReal.ofReal (Φ₀ t)) *
                ∫⁻ s : ℝ, ENNReal.ofReal (ρ (t - s)) :=
              lintegral_const_mul' _ _
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          _ = ENNReal.ofReal (V * η) * ENNReal.ofReal (Φ₀ t) := by
              rw [lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (ρ z)) t,
                lintegral_ofReal_mollifier_eq_one hρ_cd hρ_cs hρ_nn hρ_one, mul_one]
      calc ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, (∫⁻ q, M_fun ((t, x), q) ∂μD)
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (V * η) * ENNReal.ofReal (Φ₀ t) :=
            lintegral_mono hswap
        _ = ENNReal.ofReal (V * η) * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Φ₀ t) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hΦ₀_enorm : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Φ₀ t) =
        ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), Φ₀ t) := by
      simpa only [Real.norm_of_nonneg (hΦ₀_nn _), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (hΦ₀_nn _)] using (ofReal_integral_norm_eq_lintegral_eNorm hΦ₀_int).symm
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hV hη.le)
      (integral_nonneg_of_ae (ae_restrict_of_ae (Filter.Eventually.of_forall hΦ₀_nn))))).mp
      ((hF_enorm.trans_le ((lintegral_mono_ae hF_le_M).trans hM_ton)).trans_eq
        (by rw [hΦ₀_enorm, ← ENNReal.ofReal_mul (mul_nonneg hV hη.le)]))
  rw [hlhs_eq]
  calc η⁻¹ * ∫ pq, (kruzkovFlux h_c _ _ - kruzkovFlux h_c _ _) * _ ∂(μD.prod μD)
      ≤ η⁻¹ * ((ε : ℝ) * ∫ pq, F pq ∂(μD.prod μD)) :=
        mul_le_mul_of_nonneg_left hle_F (inv_nonneg.mpr hη.le)
    _ ≤ η⁻¹ * ((ε : ℝ) * ((V * η) * ∫ t in Set.Ioi (0 : ℝ), Φ₀ t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hF_le_bound (NNReal.coe_nonneg ε)) (inv_nonneg.mpr hη.le)
    _ = (ε : ℝ) * V * ∫ t in Set.Ioi (0 : ℝ), Φ₀ t := by field_simp [hη.ne']

private lemma twoFlux_doubling_error_le {u v : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    {h_c : ℝ → ℝ} {ε : ℝ≥0} (hh_lip : ∀ x y : ℝ, |h_c x - h_c y| ≤ (ε : ℝ) * |x - y|)
    {Ch : ℝ} (hCh_nn : 0 ≤ Ch) (hh_bd : ∀ s : ℝ, |h_c s| ≤ Ch)
    {T : ℝ} (hT : 0 < T) {V : ℝ} (hV : 0 ≤ V)
    (hvb : ∀ᵐ q ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v q.1 q.2| ≤ B)
    (htv : (ε : ℝ) = 0 ∨ (∀ s ∈ Set.Ioo (0 : ℝ) T, LocallyIntegrable (v s) volume) ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) T,
        distributionalTV (fun y ↦ euclid1Equiv (v s y)) ≤ ENNReal.ofReal V)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {Φ₀ : ℝ → ℝ} (hΦ₀_m : Measurable Φ₀) (hΦ₀_nn : ∀ t, 0 ≤ Φ₀ t)
    (hΦ₀_int : IntegrableOn Φ₀ (Set.Ioi (0 : ℝ)) volume) (hφ_le : ∀ t x, φ (t, x) ≤ Φ₀ t)
    {δ₀ : ℝ} (hφ_min : ∀ p ∈ tsupport φ, 2 * δ₀ < p.1)
    (hφ_max : ∀ p ∈ tsupport φ, p.1 + 2 * δ₀ < T)
    {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ)
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_ts : tsupport ρ ⊆ Metric.closedBall 0 δ₀)
    (hρ_one : ∫ t : ℝ, ρ t = 1)
    {κ : ℝ → ℝ} (hκ_cd : ContDiff ℝ ∞ κ) (hκ_cs : HasCompactSupport κ)
    (hκ_nn : ∀ x, 0 ≤ κ x) (hκ_ts : tsupport κ ⊆ Metric.closedBall 0 1)
    (hκ_one : ∫ x : ℝ, κ x = 1)
    (hu_m : AEStronglyMeasurable (Function.uncurry u)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hv_m : AEStronglyMeasurable (Function.uncurry v)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ))) :
    let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
    let μD : Measure (ℝ × ℝ) := volume.restrict D
    ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
      kruzkovFlux h_c (Function.uncurry u pq.1) (Function.uncurry v pq.2) *
        (-(φ pq.1 * ρ (pq.1.1 - pq.2.1) * deriv κ (pq.1.2 - pq.2.2))) ∂(μD.prod μD) ≤
      (ε : ℝ) * V * ∫ t in Set.Ioi (0 : ℝ), Φ₀ t := by
  intro D μD
  rcases htv with hε0 | ⟨hv_loc, htv_bd⟩
  · have hkf0 : ∀ a b : ℝ, kruzkovFlux h_c a b = 0 := fun a b ↦ by
      have hsub := abs_kruzkovFlux_sub_le hh_lip a b a
      rwa [kruzkovFlux_self, sub_zero, hε0, zero_mul, abs_nonpos_iff] at hsub
    simp only [hkf0, zero_mul, integral_zero]; rw [hε0, zero_mul, zero_mul]
  · have hh_cont : Continuous h_c := (LipschitzWith.of_dist_le' (K := (ε : ℝ)) fun a b ↦ by
      simpa [Real.dist_eq] using hh_lip a b).continuous
    have hkf_bd := kruzkovFlux_abs_le_two_mul hh_bd
    obtain ⟨Rφ, hRφ⟩ :=
      hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let K₁ : Set (ℝ × ℝ) := Metric.closedBall 0 (max Rφ 0)
    let K₂ : Set (ℝ × ℝ) := Metric.closedBall 0 (max Rφ 0 + max δ₀ 1 + 1)
    have hK_comp : IsCompact (K₁ ×ˢ K₂) :=
      (ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _)
    have hK_fin := prod_restrict_doubling_measure_ne_top hK_comp
    have hκ1 : ContDiff ℝ 1 κ := hκ_cd.of_le (by simp)
    obtain ⟨Cφ, hCφ⟩ := hφ.isSmoothCompactTestOn.hasCompactSupport.exists_bound_of_continuous
      hφ.isSmoothCompactTestOn.contDiff.continuous
    obtain ⟨Cρ, hCρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
    obtain ⟨Cκ', hCκ'⟩ := hκ_cs.deriv.exists_bound_of_continuous (hκ1.continuous_deriv le_rfl)
    let ηk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hη_pos : ∀ k, 0 < ηk k := fun k ↦ by dsimp [ηk]; positivity
    have hη_le : ∀ k, ηk k ≤ 1 := fun k ↦
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    let M_dom : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
      (K₁ ×ˢ K₂).indicator (fun _ ↦ 2 * Ch * (max Cφ 0 * max Cρ 0 * max Cκ' 0))
    have hm_kf := (continuous_kruzkovFlux_pair hh_cont).comp_aestronglyMeasurable
      ((hu_m.comp_fst (ν := μD)).prodMk (hv_m.comp_snd (μ := μD)))
    have htend : Filter.Tendsto (fun k : ℕ ↦
        ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
          kruzkovFlux h_c (Function.uncurry u pq.1) (Function.uncurry v pq.2) *
            (φ pq.1 * ρ (pq.1.1 - pq.2.1) *
              ((κ (pq.1.2 - (pq.2.2 + ηk k)) - κ (pq.1.2 - pq.2.2)) / ηk k)) ∂(μD.prod μD))
        Filter.atTop (nhds (∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
          kruzkovFlux h_c (Function.uncurry u pq.1) (Function.uncurry v pq.2) *
            (-(φ pq.1 * ρ (pq.1.1 - pq.2.1) * deriv κ (pq.1.2 - pq.2.2))) ∂(μD.prod μD))) := by
      refine tendsto_integral_of_dominated_convergence M_dom (fun k ↦ hm_kf.mul
        ((((hφ.isSmoothCompactTestOn.contDiff.continuous.comp continuous_fst).mul
          (hρ_cd.continuous.comp (by fun_prop))).mul
          (((hκ_cd.continuous.comp (by fun_prop)).sub
            (hκ_cd.continuous.comp (by fun_prop))).div_const _)).aestronglyMeasurable))
        ((integrableOn_const (C := 2 * Ch * (max Cφ 0 * max Cρ 0 * max Cκ' 0))
          hK_fin eNorm_ne_top).integrable_indicator hK_comp.measurableSet)
        (fun k ↦ Filter.Eventually.of_forall fun pq ↦ ?_) (Filter.Eventually.of_forall fun pq ↦ ?_)
      · by_cases hpq : pq ∈ K₁ ×ˢ K₂
        · dsimp only [M_dom]; rw [Set.indicator_of_mem hpq, norm_mul, norm_mul, norm_mul]
          have hmv : ‖(κ (pq.1.2 - (pq.2.2 + ηk k)) - κ (pq.1.2 - pq.2.2)) / ηk k‖ ≤
              max Cκ' (0 : ℝ) := by
            have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (C := max Cκ' (0 : ℝ))
              (fun z _ ↦ hκ1.differentiable one_ne_zero z)
              (fun z _ ↦ (hCκ' z).trans (le_max_left Cκ' (0 : ℝ))) convex_univ (Set.mem_univ _)
              (Set.mem_univ _) (x := pq.1.2 - pq.2.2) (y := pq.1.2 - (pq.2.2 + ηk k))
            rw [show pq.1.2 - (pq.2.2 + ηk k) - (pq.1.2 - pq.2.2) = -ηk k by ring, norm_neg,
              Real.norm_of_nonneg (hη_pos k).le] at h1
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (hη_pos k), div_le_iff₀ (hη_pos k)]
            simpa [Real.norm_eq_abs] using h1
          exact mul_le_mul (Real.norm_eq_abs _ ▸ hkf_bd _ _)
            (mul_le_mul (mul_le_mul ((hCφ _).trans (le_max_left _ _))
              ((hCρ _).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)) hmv
              (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        · dsimp only [M_dom]; rw [Set.indicator_of_notMem hpq]
          have h01 := doubling_kernel_zero_of_notMem (c := ηk k)
            (by rw [abs_of_pos (hη_pos k)]; exact hη_le k) hRφ hρ_ts hκ_ts hpq
          have h02 := doubling_kernel_zero_of_notMem (c := 0) (by norm_num) hRφ hρ_ts hκ_ts hpq
          simp only [add_zero] at h02
          have hsq : φ pq.1 * ρ (pq.1.1 - pq.2.1) *
              ((κ (pq.1.2 - (pq.2.2 + ηk k)) - κ (pq.1.2 - pq.2.2)) / ηk k) =
              (φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - (pq.2.2 + ηk k)) -
                φ pq.1 * ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2)) / ηk k := by ring
          rw [hsq, h01, h02, sub_zero, zero_div, mul_zero, norm_zero]
      · have hd : HasDerivAt (fun s ↦ κ (pq.1.2 - (pq.2.2 + s)))
            (-deriv κ (pq.1.2 - pq.2.2)) 0 := by
          have hi : HasDerivAt (fun s : ℝ ↦ pq.1.2 - (pq.2.2 + s)) (-1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add pq.2.2).const_sub pq.1.2
          simpa only [Function.comp_def, add_zero, mul_neg, mul_one] using
            (hκ1.differentiable one_ne_zero (pq.1.2 - (pq.2.2 + 0))).hasDerivAt.comp (0 : ℝ) hi
        have hseq : Filter.Tendsto ηk Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ηk
            (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
              tendsto_natCast_atTop_atTop)) (Filter.Eventually.of_forall fun k ↦ (hη_pos k).ne')
        have hsl : Filter.Tendsto (fun k ↦
            (κ (pq.1.2 - (pq.2.2 + ηk k)) - κ (pq.1.2 - pq.2.2)) / ηk k)
            Filter.atTop (nhds (-deriv κ (pq.1.2 - pq.2.2))) :=
          (hd.tendsto_slope_zero.comp hseq).congr fun k ↦ by simp [div_eq_inv_mul]
        simpa only [mul_neg] using
          (((tendsto_const_nhds (x :=
            kruzkovFlux h_c (Function.uncurry u pq.1) (Function.uncurry v pq.2))).mul
            ((tendsto_const_nhds (x := φ pq.1 * ρ (pq.1.1 - pq.2.1))).mul hsl)).congr
            fun k ↦ rfl)
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦
      twoFlux_doubling_error_dq hB hh_lip hCh_nn hh_bd hT hV hvb hv_loc htv_bd hφ hΦ₀_m hΦ₀_nn
        hΦ₀_int hφ_le hφ_min hφ_max hρ_cd hρ_cs hρ_nn hρ_ts hρ_one hκ_cd hκ_cs hκ_nn hκ_ts
        hκ_one hu_m hv_m (hη_pos k) (hη_le k))

private lemma twoFlux_doubling_step {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f (Function.uncurry u))
    (hv : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) g (Function.uncurry v))
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p.1 p.2| ≤ B)
    (hvb : ∀ᵐ q ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v q.1 q.2| ≤ B)
    {L ε : ℝ≥0} (hf_lip : LipschitzOnWith L f (Set.Icc (-B) B))
    (hdiff_lip : LipschitzOnWith ε (fun s ↦ f s - g s) (Set.Icc (-B) B))
    {T : ℝ} (hT : 0 < T) {V : ℝ} (hV : 0 ≤ V)
    (htv : (ε : ℝ) = 0 ∨ (∀ s ∈ Set.Ioo (0 : ℝ) T, LocallyIntegrable (v s) volume) ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) T,
        distributionalTV (fun y ↦ euclid1Equiv (v s y)) ≤ ENNReal.ofReal V)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {Φ₀ : ℝ → ℝ} (hΦ₀_m : Measurable Φ₀) (hΦ₀_nn : ∀ t, 0 ≤ Φ₀ t)
    (hΦ₀_int : IntegrableOn Φ₀ (Set.Ioi (0 : ℝ)) volume) (hφ_le : ∀ t x, φ (t, x) ≤ Φ₀ t)
    {δ₀ : ℝ} (hφ_min : ∀ p ∈ tsupport φ, 2 * δ₀ < p.1)
    (hφ_max : ∀ p ∈ tsupport φ, p.1 + 2 * δ₀ < T)
    {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ)
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_ts : tsupport ρ ⊆ Metric.closedBall 0 δ₀)
    (hρ_one : ∫ t : ℝ, ρ t = 1)
    {κ : ℝ → ℝ} (hκ_cd : ContDiff ℝ ∞ κ) (hκ_cs : HasCompactSupport κ)
    (hκ_nn : ∀ x, 0 ≤ κ x) (hκ_ts : tsupport κ ⊆ Metric.closedBall 0 1)
    (hκ_one : ∫ x : ℝ, κ x = 1) :
    let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
    let I : ℝ × ℝ → ℝ := fun r ↦ ∫ p in D,
      (|u p.1 p.2 - Set.indicator D (Function.uncurry v) (p - r)| *
          deriv (fun t ↦ φ (t, p.2)) p.1 +
        kruzkovFlux (fun s ↦ f (clampIcc B s)) (u p.1 p.2)
          (Set.indicator D (Function.uncurry v) (p - r)) *
          deriv (fun x ↦ φ (p.1, x)) p.2)
    Integrable (fun r : ℝ × ℝ ↦ (ρ r.1 * κ r.2) * I r) volume ∧
      0 ≤ (∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * I r) +
        (ε : ℝ) * V * ∫ t in Set.Ioi (0 : ℝ), Φ₀ t := by
  intro D I
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hφs := hφ.isSmoothCompactTestOn
  have hφ1 : ContDiff ℝ 1 φ := hφs.contDiff.of_le (by simp)
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  have hκ1 : ContDiff ℝ 1 κ := hκ_cd.of_le (by simp)
  let f_c : ℝ → ℝ := fun s ↦ f (clampIcc B s)
  let g_c : ℝ → ℝ := fun s ↦ g (clampIcc B s)
  let h_c : ℝ → ℝ := fun s ↦ g_c s - f_c s
  have hg_lip := lipschitzOnWith_sub_add hf_lip hdiff_lip
  have hfc_cont : Continuous f_c := continuous_comp_clampIcc hB hf_lip
  have hgc_cont : Continuous g_c := continuous_comp_clampIcc hB hg_lip
  obtain ⟨Cf, hCf_nn, hCf_bd⟩ := bound_comp_clampIcc hB hf_lip
  obtain ⟨Cg, hCg_nn, hCg_bd⟩ := bound_comp_clampIcc hB hg_lip
  have hh_lip : ∀ x y : ℝ, |h_c x - h_c y| ≤ (ε : ℝ) * |x - y| := fun x y ↦ by
    rw [show h_c x - h_c y =
      -((fun s ↦ f s - g s) (clampIcc B x) - (fun s ↦ f s - g s) (clampIcc B y)) by
      dsimp only [h_c, g_c, f_c]; ring, abs_neg]
    exact lipschitzWith_comp_clampIcc hB hdiff_lip x y
  have hh_bd : ∀ s : ℝ, |h_c s| ≤ Cg + Cf := fun s ↦
    (abs_sub _ _).trans (add_le_add (hCg_bd s) (hCf_bd s))
  let Φ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q ↦ φ p * ρ (p.1 - q.1) * κ (p.2 - q.2)
  have hΦ_test_p : ∀ q, IsNonnegSmoothCompactTestOn D (fun p ↦ Φ p q) := fun q ↦
    ⟨⟨((hφs.contDiff.mul (hρ_cd.comp (contDiff_fst.sub contDiff_const))).mul
        (hκ_cd.comp (contDiff_snd.sub contDiff_const))),
      HasCompactSupport.of_support_subset_isCompact hφs.hasCompactSupport.isCompact fun p hp ↦
        subset_tsupport φ fun h0 ↦ Function.mem_support.mp hp (by simp [Φ, h0]),
      fun p hp ↦ hφs.tsupport_subset (closure_minimal
        (fun p' hp' ↦ subset_tsupport φ fun h0 ↦ Function.mem_support.mp hp' (by simp [Φ, h0]))
        (isClosed_tsupport φ) hp)⟩,
      fun p ↦ mul_nonneg (mul_nonneg (hφ.nonneg p) (hρ_nn _)) (hκ_nn _)⟩
  have hΦ_test_q : ∀ p, IsNonnegSmoothCompactTestOn D (fun q ↦ Φ p q) := fun p ↦ by
    refine ⟨⟨((contDiff_const.mul (hρ_cd.comp (contDiff_const.sub contDiff_fst))).mul
        (hκ_cd.comp (contDiff_const.sub contDiff_snd))),
      HasCompactSupport.of_support_subset_isCompact
        ((ProperSpace.isCompact_closedBall p.1 δ₀).prod (ProperSpace.isCompact_closedBall p.2 1))
        fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
      fun q ↦ mul_nonneg (mul_nonneg (hφ.nonneg p) (hρ_nn _)) (hκ_nn _)⟩
    · have hρq := hρ_ts (subset_tsupport ρ fun (h0 : ρ (p.1 - q.1) = 0) ↦
        Function.mem_support.mp hq (by simp [Φ, h0]))
      have hκq := hκ_ts (subset_tsupport κ fun (h0 : κ (p.2 - q.2) = 0) ↦
        Function.mem_support.mp hq (by simp [Φ, h0]))
      rw [Metric.mem_closedBall, dist_zero_right] at hρq hκq
      exact ⟨by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hρq,
        by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hκq⟩
    · by_cases hp : p ∈ tsupport φ
      · have hsub : tsupport (fun q ↦ Φ p q) ⊆ Metric.closedBall p.1 δ₀ ×ˢ Set.univ :=
          closure_minimal (fun q' hq' ↦ by
            have hρq := hρ_ts (subset_tsupport ρ fun (h0 : ρ (p.1 - q'.1) = 0) ↦
              Function.mem_support.mp hq' (by simp [Φ, h0]))
            rw [Metric.mem_closedBall, dist_zero_right] at hρq
            exact ⟨by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hρq, trivial⟩)
            (Metric.isClosed_closedBall.prod isClosed_univ)
        have hq1 := (hsub hq).1; rw [Metric.mem_closedBall, Real.dist_eq] at hq1
        exact ⟨Set.mem_Ioi.mpr
          (by linarith [hφ_min p hp, (abs_le.mp hq1).1, abs_nonneg (q.1 - p.1)]), trivial⟩
      · have h0 : (fun q ↦ Φ p q) = 0 := funext fun q ↦ by simp [Φ, eq_zero_of_notMem_tsupport hp]
        rw [h0, tsupport_zero] at hq; exact hq.elim
  have hdt_p : ∀ p q : ℝ × ℝ, deriv (fun t ↦ Φ (t, p.2) q) p.1 =
      deriv (fun t ↦ φ (t, p.2)) p.1 * ρ (p.1 - q.1) * κ (p.2 - q.2) +
        φ p * deriv ρ (p.1 - q.1) * κ (p.2 - q.2) := fun p q ↦ by
    have hd1 : HasDerivAt (fun t ↦ φ (t, p.2)) (deriv (fun t ↦ φ (t, p.2)) p.1) p.1 :=
      ((hφ1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).differentiableAt.hasDerivAt
    have hd2 := (hρ1.differentiable one_ne_zero (p.1 - q.1)).hasDerivAt.comp p.1
      ((hasDerivAt_id p.1).sub_const q.1)
    simp only [Function.comp_def, id_eq, mul_one] at hd2
    convert ((hd1.mul hd2).mul_const (κ (p.2 - q.2))).deriv using 1; ring
  have hdt_q : ∀ p q : ℝ × ℝ, deriv (fun s ↦ Φ p (s, q.2)) q.1 =
      -(φ p * deriv ρ (p.1 - q.1) * κ (p.2 - q.2)) := fun p q ↦ by
    have hd2 := (hρ1.differentiable one_ne_zero (p.1 - q.1)).hasDerivAt.comp q.1
      ((hasDerivAt_const q.1 p.1).sub (hasDerivAt_id q.1))
    simp only [Function.comp_def, zero_sub, mul_neg, mul_one] at hd2
    convert ((hd2.const_mul (φ p)).mul_const (κ (p.2 - q.2))).deriv using 1; ring
  have hdx_p : ∀ p q : ℝ × ℝ, deriv (fun x ↦ Φ (p.1, x) q) p.2 =
      deriv (fun x ↦ φ (p.1, x)) p.2 * ρ (p.1 - q.1) * κ (p.2 - q.2) +
        φ p * ρ (p.1 - q.1) * deriv κ (p.2 - q.2) := fun p q ↦ by
    have hd1 : HasDerivAt (fun x ↦ φ (p.1, x)) (deriv (fun x ↦ φ (p.1, x)) p.2) p.2 :=
      ((hφ1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).differentiableAt.hasDerivAt
    have hd2 := (hκ1.differentiable one_ne_zero (p.2 - q.2)).hasDerivAt.comp p.2
      ((hasDerivAt_id p.2).sub_const q.2)
    simp only [Function.comp_def, id_eq, mul_one] at hd2
    convert ((hd1.mul_const (ρ (p.1 - q.1))).mul hd2).deriv using 1
  have hdx_q : ∀ p q : ℝ × ℝ, deriv (fun y ↦ Φ p (q.1, y)) q.2 =
      -(φ p * ρ (p.1 - q.1) * deriv κ (p.2 - q.2)) := fun p q ↦ by
    have hd2 := (hκ1.differentiable one_ne_zero (p.2 - q.2)).hasDerivAt.comp q.2
      ((hasDerivAt_const q.2 p.2).sub (hasDerivAt_id q.2))
    simp only [Function.comp_def, zero_sub, mul_neg, mul_one] at hd2
    convert (hd2.const_mul (φ p * ρ (p.1 - q.1))).deriv using 1; ring
  let μD := (volume : Measure (ℝ × ℝ)).restrict D
  let H₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    |u pq.1.1 pq.1.2 - v pq.2.1 pq.2.2| * deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1 +
      kruzkovFlux f (v pq.2.1 pq.2.2) (u pq.1.1 pq.1.2) *
        deriv (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2
  let H₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    |v pq.2.1 pq.2.2 - u pq.1.1 pq.1.2| * deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1 +
      kruzkovFlux g (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2) *
        deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2
  let H₁c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    |u pq.1.1 pq.1.2 - v pq.2.1 pq.2.2| * deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1 +
      kruzkovFlux f_c (v pq.2.1 pq.2.2) (u pq.1.1 pq.1.2) *
        deriv (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2
  let H₂c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    |v pq.2.1 pq.2.2 - u pq.1.1 pq.1.2| * deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1 +
      kruzkovFlux g_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2) *
        deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2
  obtain ⟨Rφ, hRφ⟩ := hφs.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    Metric.closedBall 0 (max Rφ 0) ×ˢ Metric.closedBall 0 (max Rφ 0 + max δ₀ 1 + 0)
  have hK_comp : IsCompact K :=
    (ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _)
  have hK_fin := prod_restrict_doubling_measure_ne_top hK_comp
  have hK_zero : ∀ pq ∉ K,
      deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1 = 0 ∧
      deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1 = 0 ∧
      deriv (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2 = 0 ∧
      deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2 = 0 := fun pq hpq ↦ by
    have hnot : pq.1 ∉ tsupport φ ∨ pq.1.1 - pq.2.1 ∉ tsupport ρ ∨
        pq.1.2 - pq.2.2 ∉ tsupport κ := by
      by_contra hall; push Not at hall
      exact hpq (mem_doubling_compact_of (c₀ := 0) (c := 0) (by simp) hRφ hρ_ts hκ_ts
        hall.1 hall.2.1 (by simpa using hall.2.2))
    rcases hnot with h1 | h2 | h3
    · obtain ⟨hdt0, hdx0⟩ := deriv_φ_eq_zero_of_notMem hφ1 h1
      have hf0 := eq_zero_of_notMem_tsupport h1
      exact ⟨by simp [hdt_p, hf0, hdt0], by simp [hdt_q, hf0], by simp [hdx_p, hf0, hdx0],
        by simp [hdx_q, hf0]⟩
    · exact ⟨by simp [hdt_p, eq_zero_of_notMem_tsupport h2, deriv_eq_zero_of_notMem_tsupport h2],
        by simp [hdt_q, deriv_eq_zero_of_notMem_tsupport h2],
        by simp [hdx_p, eq_zero_of_notMem_tsupport h2],
        by simp [hdx_q, eq_zero_of_notMem_tsupport h2]⟩
    · exact ⟨by simp [hdt_p, eq_zero_of_notMem_tsupport h3],
        by simp [hdt_q, eq_zero_of_notMem_tsupport h3],
        by simp [hdx_p, eq_zero_of_notMem_tsupport h3, deriv_eq_zero_of_notMem_tsupport h3],
        by simp [hdx_q, deriv_eq_zero_of_notMem_tsupport h3]⟩
  have hdt_φ_c := deriv_t_cont_1D hφ1
  have hdx_φ_c := deriv_x_cont_1D hφ1
  have hcΦφ : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ φ pq.1 :=
    hφs.contDiff.continuous.comp continuous_fst
  have hcρ : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ ρ (pq.1.1 - pq.2.1) :=
    hρ_cd.continuous.comp (by fun_prop)
  have hcκ : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ κ (pq.1.2 - pq.2.2) :=
    hκ_cd.continuous.comp (by fun_prop)
  have hcρ' : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv ρ (pq.1.1 - pq.2.1) :=
    (hρ1.continuous_deriv le_rfl).comp (by fun_prop)
  have hcκ' : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv κ (pq.1.2 - pq.2.2) :=
    (hκ1.continuous_deriv le_rfl).comp (by fun_prop)
  have hdt_φ_comp : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      deriv (fun t ↦ φ (t, pq.1.2)) pq.1.1 := hdt_φ_c.comp continuous_fst
  have hdx_φ_comp : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      deriv (fun x ↦ φ (pq.1.1, x)) pq.1.2 := hdx_φ_c.comp continuous_fst
  have hcA : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1 := by
    simp_rw [hdt_p]
    exact ((hdt_φ_comp.mul hcρ).mul hcκ).add ((hcΦφ.mul hcρ').mul hcκ)
  have hcB : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1 := by
    simp_rw [hdt_q]
    exact ((hcΦφ.mul hcρ').mul hcκ).neg
  have hcC : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2 := by
    simp_rw [hdx_p]
    exact ((hdx_φ_comp.mul hcρ).mul hcκ).add ((hcΦφ.mul hcρ).mul hcκ')
  have hcD : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2 := by
    simp_rw [hdx_q]
    exact ((hcΦφ.mul hcρ).mul hcκ').neg
  obtain ⟨cA, hcA_b⟩ := hK_comp.exists_bound_of_continuousOn hcA.continuousOn
  obtain ⟨cB, hcB_b⟩ := hK_comp.exists_bound_of_continuousOn hcB.continuousOn
  obtain ⟨cC, hcC_b⟩ := hK_comp.exists_bound_of_continuousOn hcC.continuousOn
  obtain ⟨cD, hcD_b⟩ := hK_comp.exists_bound_of_continuousOn hcD.continuousOn
  let C₁ := max (max (max cA cB) (max cC cD)) 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hcA_le : cA ≤ C₁ :=
    (le_max_left cA cB).trans ((le_max_left (max cA cB) (max cC cD)).trans (le_max_left _ 0))
  have hcB_le : cB ≤ C₁ :=
    (le_max_right cA cB).trans ((le_max_left (max cA cB) (max cC cD)).trans (le_max_left _ 0))
  have hcC_le : cC ≤ C₁ :=
    (le_max_left cC cD).trans ((le_max_right (max cA cB) (max cC cD)).trans (le_max_left _ 0))
  have hcD_le : cD ≤ C₁ :=
    (le_max_right cC cD).trans ((le_max_right (max cA cB) (max cC cD)).trans (le_max_left _ 0))
  have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable
  have hv_m := hv.locallyIntegrableOn.aestronglyMeasurable
  have hu_m1 := hu_m.comp_fst (ν := μD)
  have hv_m2 := hv_m.comp_snd (μ := μD)
  have huv_b := (Measure.quasiMeasurePreserving_fst.ae hub).and
    (Measure.quasiMeasurePreserving_snd.ae hvb)
  let Mbound := (2 * B + 2 * (Cg + Cf)) * C₁
  have hfc_bd : ∀ a b : ℝ, |kruzkovFlux f_c a b| ≤ 2 * (Cg + Cf) := fun a b ↦
    (kruzkovFlux_abs_le_two_mul hCf_bd a b).trans (by linarith)
  have hgc_bd : ∀ a b : ℝ, |kruzkovFlux g_c a b| ≤ 2 * (Cg + Cf) := fun a b ↦
    (kruzkovFlux_abs_le_two_mul hCg_bd a b).trans (by linarith)
  have hH₁c_int : Integrable H₁c (μD.prod μD) :=
    integrable_of_bound_on_compact_prod hK_comp.measurableSet hK_fin (M := Mbound) (by positivity)
      (((hu_m1.sub hv_m2).norm.mul hcA.aestronglyMeasurable).add
        (((continuous_kruzkovFlux_pair hfc_cont).comp_aestronglyMeasurable
          (hv_m2.prodMk hu_m1)).mul hcC.aestronglyMeasurable))
      (huv_b.mono fun pq ⟨hp, hq⟩ hmem ↦ by
        have h1 : ‖|u pq.1.1 pq.1.2 - v pq.2.1 pq.2.2| *
            deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1‖ ≤ 2 * B * C₁ := by
          rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _)]
          exact mul_le_mul ((abs_sub _ _).trans (by linarith)) ((hcA_b pq hmem).trans hcA_le)
            (norm_nonneg _) (by positivity)
        have h2 : ‖kruzkovFlux f_c (v pq.2.1 pq.2.2) (u pq.1.1 pq.1.2) *
            deriv (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2‖ ≤ 2 * (Cg + Cf) * C₁ := by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hfc_bd _ _) ((hcC_b pq hmem).trans hcC_le)
            (norm_nonneg _) (by positivity)
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [Mbound]; ring)))
      fun pq hmem ↦ by simp [H₁c, (hK_zero pq hmem).1, (hK_zero pq hmem).2.2.1]
  have hH₂c_int : Integrable H₂c (μD.prod μD) :=
    integrable_of_bound_on_compact_prod hK_comp.measurableSet hK_fin (M := Mbound) (by positivity)
      (((hv_m2.sub hu_m1).norm.mul hcB.aestronglyMeasurable).add
        (((continuous_kruzkovFlux_pair hgc_cont).comp_aestronglyMeasurable
          (hu_m1.prodMk hv_m2)).mul hcD.aestronglyMeasurable))
      (huv_b.mono fun pq ⟨hp, hq⟩ hmem ↦ by
        have h1 : ‖|v pq.2.1 pq.2.2 - u pq.1.1 pq.1.2| *
            deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1‖ ≤ 2 * B * C₁ := by
          rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _)]
          exact mul_le_mul ((abs_sub _ _).trans (by linarith)) ((hcB_b pq hmem).trans hcB_le)
            (norm_nonneg _) (by positivity)
        have h2 : ‖kruzkovFlux g_c (u pq.1.1 pq.1.2) (v pq.2.1 pq.2.2) *
            deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2‖ ≤ 2 * (Cg + Cf) * C₁ := by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hgc_bd _ _) ((hcD_b pq hmem).trans hcD_le)
            (norm_nonneg _) (by positivity)
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [Mbound]; ring)))
      fun pq hmem ↦ by simp [H₂c, (hK_zero pq hmem).2.1, (hK_zero pq hmem).2.2.2]
  have hH₁_ae : H₁c =ᵐ[μD.prod μD] H₁ := huv_b.mono fun pq ⟨hp, hq⟩ ↦ by
    simp only [H₁c, H₁, kruzkovFlux_apply, f_c, clampIcc_eq_self (abs_le.mp hp),
      clampIcc_eq_self (abs_le.mp hq)]
  have hH₂_ae : H₂c =ᵐ[μD.prod μD] H₂ := huv_b.mono fun pq ⟨hp, hq⟩ ↦ by
    simp only [H₂c, H₂, kruzkovFlux_apply, g_c, clampIcc_eq_self (abs_le.mp hp),
      clampIcc_eq_self (abs_le.mp hq)]
  have hint1_nn : 0 ≤ ∫ pq, H₁c pq ∂μD.prod μD := by
    rw [integral_congr_ae hH₁_ae, integral_prod_symm _ (hH₁c_int.congr hH₁_ae)]
    exact integral_nonneg fun q ↦ hu.entropy_ineq (v q.1 q.2) (hΦ_test_p q)
  have hint2_nn : 0 ≤ ∫ pq, H₂c pq ∂μD.prod μD := by
    rw [integral_congr_ae hH₂_ae, integral_prod _ (hH₂c_int.congr hH₂_ae)]
    exact integral_nonneg fun p ↦ hv.entropy_ineq (u p.1 p.2) (hΦ_test_q p)
  have hsum_nn : 0 ≤ ∫ pq, (H₁c pq + H₂c pq) ∂μD.prod μD := by
    rw [integral_add hH₁c_int hH₂c_int]; linarith
  let v_ext : ℝ × ℝ → ℝ := Set.indicator D (Function.uncurry v)
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q ↦ (ρ (p.1 - q.1) * κ (p.2 - q.2)) *
    (|u p.1 p.2 - v_ext q| * deriv (fun t ↦ φ (t, p.2)) p.1 +
      kruzkovFlux f_c (u p.1 p.2) (v_ext q) * deriv (fun x ↦ φ (p.1, x)) p.2)
  let E_err : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    kruzkovFlux h_c (Function.uncurry u pq.1) (Function.uncurry v pq.2) *
      (-(φ pq.1 * ρ (pq.1.1 - pq.2.1) * deriv κ (pq.1.2 - pq.2.2)))
  have hErr_int : Integrable E_err (μD.prod μD) := by
    rw [show E_err = fun pq ↦ kruzkovFlux h_c (Function.uncurry u pq.1)
        (Function.uncurry v pq.2) * deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2 from
      funext fun pq ↦ by dsimp only [E_err]; rw [hdx_q]]
    refine integrable_of_bound_on_compact_prod hK_comp.measurableSet hK_fin
      (M := 2 * (Cg + Cf) * max cD 0) (by positivity)
      (((continuous_kruzkovFlux_pair (hgc_cont.sub hfc_cont)).comp_aestronglyMeasurable
        (hu_m1.prodMk hv_m2)).mul hcD.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun pq hmem ↦ by
        rw [norm_mul]
        exact mul_le_mul (kruzkovFlux_abs_le_two_mul hh_bd _ _)
          ((hcD_b pq hmem).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
      fun pq hmem ↦ by rw [(hK_zero pq hmem).2.2.2, mul_zero]
  have hMain_int : Integrable (fun pq ↦ (H₁c pq + H₂c pq) - E_err pq) (μD.prod μD) :=
    (hH₁c_int.add hH₂c_int).sub hErr_int
  have hErr_le := twoFlux_doubling_error_le hB hh_lip (add_nonneg hCg_nn hCf_nn) hh_bd hT hV hvb
    htv hφ hΦ₀_m hΦ₀_nn hΦ₀_int hφ_le hφ_min hφ_max hρ_cd hρ_cs hρ_nn hρ_ts hρ_one hκ_cd hκ_cs
    hκ_nn hκ_ts hκ_one hu_m hv_m
  have hMain_nn : 0 ≤ (∫ pq, ((H₁c pq + H₂c pq) - E_err pq) ∂(μD.prod μD)) +
      (ε : ℝ) * V * ∫ t in Set.Ioi (0 : ℝ), Φ₀ t := by
    rw [integral_sub (f := fun pq ↦ H₁c pq + H₂c pq) (g := E_err)
      (hH₁c_int.add hH₂c_int) hErr_int]; linarith
  have hMain_eq : ∀ p : ℝ × ℝ, ∫ q, ((H₁c (p, q) + H₂c (p, q)) - E_err (p, q)) ∂μD =
      ∫ q, G p q := fun p ↦ by
    dsimp only [μD]
    rw [setIntegral_congr_fun (g := fun q ↦ G p q) hD_meas fun q hq ↦ by
      simp only [H₁c, H₂c, E_err, G, v_ext, Function.uncurry, Set.indicator_of_mem hq,
        hdt_p, hdt_q, hdx_p, hdx_q, abs_sub_comm (v q.1 q.2),
        kruzkovFlux_comm f_c (v q.1 q.2) (u p.1 p.2), h_c, f_c, g_c,
        ← kruzkovFlux_sub_kruzkovFlux_eq]; ring]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
    by_cases hp : p ∈ tsupport φ
    · by_cases hρ : p.1 - q.1 ∈ tsupport ρ
      · exfalso; have hρb := hρ_ts hρ
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hρb
        exact hq ⟨Set.mem_Ioi.mpr
          (by linarith [hφ_min p hp, (abs_le.mp hρb).2, abs_nonneg (p.1 - q.1)]), trivial⟩
      · simp [G, eq_zero_of_notMem_tsupport hρ]
    · obtain ⟨hdt0, hdx0⟩ := deriv_φ_eq_zero_of_notMem hφ1 hp
      simp only [G, hdt0, hdx0, mul_zero, add_zero]
  rw [integral_prod (fun pq ↦ (H₁c pq + H₂c pq) - E_err pq) hMain_int] at hMain_nn
  simp_rw [hMain_eq] at hMain_nn
  have hmp_sub : MeasurePreserving (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ (pr.1, pr.1 - pr.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product continuous_sub.measurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Measure.volume_eq_prod]
        exact ((volume.measurePreserving_sub_left p.1).prod
          (volume.measurePreserving_sub_left p.2)).map_eq)
  have hqmp_sub : QuasiMeasurePreserving (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ pr.1 - pr.2)
      (μD.prod volume) volume :=
    (Measure.quasiMeasurePreserving_snd.comp hmp_sub.quasiMeasurePreserving).mono_left
      (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous
  let Kpr := tsupport φ ×ˢ (Metric.closedBall (0 : ℝ) δ₀ ×ˢ Metric.closedBall (0 : ℝ) 1)
  have hKpr_comp : IsCompact Kpr :=
    hφs.hasCompactSupport.isCompact.prod
      ((ProperSpace.isCompact_closedBall 0 δ₀).prod (ProperSpace.isCompact_closedBall 0 1))
  have hKpr_fin : (μD.prod volume) Kpr ≠ ⊤ := by
    have hle : (μD.prod volume) Kpr ≤ (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) Kpr := by
      rw [Measure.volume_eq_prod]; exact Measure.prod_mono Measure.restrict_le_self le_rfl _
    exact (hle.trans_lt hKpr_comp.measure_lt_top).ne
  have hG_int : Integrable (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ G pr.1 (pr.1 - pr.2))
      (μD.prod volume) := by
    have hsub_m := ((aestronglyMeasurable_indicator_iff hD_meas).mpr
      hv_m).comp_quasiMeasurePreserving hqmp_sub
    have hu_m1' := hu_m.comp_fst (ν := (volume : Measure (ℝ × ℝ)))
    have hm : AEStronglyMeasurable (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ G pr.1 (pr.1 - pr.2))
        (μD.prod volume) := by
      rw [show (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ G pr.1 (pr.1 - pr.2)) = fun pr ↦
          (ρ pr.2.1 * κ pr.2.2) * (|u pr.1.1 pr.1.2 - v_ext (pr.1 - pr.2)| *
            deriv (fun t ↦ φ (t, pr.1.2)) pr.1.1 + kruzkovFlux f_c (u pr.1.1 pr.1.2)
              (v_ext (pr.1 - pr.2)) * deriv (fun x ↦ φ (pr.1.1, x)) pr.1.2) from
        funext fun pr ↦ by simp [G]]
      exact (((hρ_cd.continuous.comp (continuous_fst.comp continuous_snd)).mul
        (hκ_cd.continuous.comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable).mul
        ((((hu_m1'.sub hsub_m).norm.mul (hdt_φ_c.comp continuous_fst).aestronglyMeasurable)).add
          (((continuous_kruzkovFlux_pair hfc_cont).comp_aestronglyMeasurable
            (hu_m1'.prodMk hsub_m)).mul (hdx_φ_c.comp continuous_fst).aestronglyMeasurable))
    obtain ⟨Cρ, hCρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
    obtain ⟨Cκ, hCκ⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
    obtain ⟨Cdt, hCdt⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdt_φ_c.continuousOn
    obtain ⟨Cdx, hCdx⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdx_φ_c.continuousOn
    refine integrable_of_bound_on_compact_prod hKpr_comp.measurableSet hKpr_fin
      (M := max Cρ 0 * max Cκ 0 * (2 * B * max Cdt 0 + 2 * (Cg + Cf) * max Cdx 0))
      (by positivity) hm
      (((Measure.quasiMeasurePreserving_fst.ae hub).and
        (hqmp_sub.ae (ae_abs_indicator_le_1D hD_meas hB hvb))).mono fun pr ⟨hp, hq⟩ hmem ↦ by
        dsimp only [G]; rw [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel, sub_sub_cancel, norm_mul]
        have h1 : ‖ρ pr.2.1 * κ pr.2.2‖ ≤ max Cρ 0 * max Cκ 0 := by
          rw [norm_mul]; exact mul_le_mul ((hCρ _).trans (le_max_left _ _))
            ((hCκ _).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
        have h2 : ‖|u pr.1.1 pr.1.2 - v_ext (pr.1 - pr.2)| *
            deriv (fun t ↦ φ (t, pr.1.2)) pr.1.1‖ ≤ 2 * B * max Cdt 0 := by
          rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _)]
          exact mul_le_mul ((abs_sub _ _).trans (by linarith))
            ((hCdt pr.1 hmem.1).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        have h3 : ‖kruzkovFlux f_c (u pr.1.1 pr.1.2) (v_ext (pr.1 - pr.2)) *
            deriv (fun x ↦ φ (pr.1.1, x)) pr.1.2‖ ≤ 2 * (Cg + Cf) * max Cdx 0 := by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hfc_bd _ _) ((hCdx pr.1 hmem.1).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 ((norm_add_le _ _).trans (add_le_add h2 h3))
          (norm_nonneg _) (by positivity))
      fun pr hmem ↦ by
        have hnot : pr.1 ∉ tsupport φ ∨ pr.2.1 ∉ tsupport ρ ∨ pr.2.2 ∉ tsupport κ := by
          by_contra hall; push Not at hall; exact hmem ⟨hall.1, hρ_ts hall.2.1, hκ_ts hall.2.2⟩
        rcases hnot with h1 | h2 | h3
        · obtain ⟨hdt0, hdx0⟩ := deriv_φ_eq_zero_of_notMem hφ1 h1
          simp only [G, hdt0, hdx0, mul_zero, add_zero]
        · simp only [G, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel,
            eq_zero_of_notMem_tsupport h2, zero_mul]
        · simp only [G, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel,
            eq_zero_of_notMem_tsupport h3, mul_zero, zero_mul]
  have hG_slice : ∀ r : ℝ × ℝ, ∫ p in D, G p (p - r) = (ρ r.1 * κ r.2) * I r := fun r ↦ by
    simp only [G, I, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel, integral_const_mul]; rfl
  have hsub_eq : ∫ p in D, ∫ q, G p q = ∫ r, (ρ r.1 * κ r.2) * I r := by
    have h1 : ∀ p : ℝ × ℝ, ∫ q, G p q = ∫ r, G p (p - r) := fun p ↦ by
      let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
        { toFun := fun q ↦ p - q, invFun := fun q ↦ p - q
          left_inv := sub_sub_cancel p, right_inv := sub_sub_cancel p
          measurable_toFun := measurable_const.sub measurable_id
          measurable_invFun := measurable_const.sub measurable_id }
      have hmp : MeasurePreserving (fun q : ℝ × ℝ ↦ p - q) volume volume := by
        rw [Measure.volume_eq_prod]
        exact (volume.measurePreserving_sub_left p.1).prod (volume.measurePreserving_sub_left p.2)
      exact (hmp.integral_comp e.measurableEmbedding (fun q ↦ G p q)).symm
    simp_rw [h1]; rw [← integral_prod _ hG_int, integral_prod_symm _ hG_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hG_slice)
  refine ⟨(hG_int.integral_prod_right).congr (Filter.Eventually.of_forall hG_slice), ?_⟩
  rwa [hsub_eq] at hMain_nn

/-- **Two-flux Kružkov doubling-of-variables inequality in 1D**: given bounded entropy solutions $u$
(for flux $f$) and $v$ (for flux $g$) on $(0, \infty) \times \mathbb{R}$, with $f$ $L$-Lipschitz and
$f - g$ $\varepsilon$-Lipschitz on $[-B, B]$, and assuming either $\varepsilon = 0$ or $v(s, \cdot)$
has spatial total variation bounded by $V$ for all $s \in (0, T)$, any nonnegative test function
$\varphi \in C_c^\infty((0, T) \times \mathbb{R})$ dominated by $\Phi_0(t)$ satisfies the two-flux
doubling inequality with flux-difference error $(\varepsilon V) \int_0^\infty \Phi_0(t)\,dt$. -/
theorem kruzkov1D_twoFlux_doubling_ineq {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f (Function.uncurry u))
    (hv : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) g (Function.uncurry v))
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p.1 p.2| ≤ B)
    (hvb : ∀ᵐ q ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v q.1 q.2| ≤ B)
    {L ε : ℝ≥0} (hf_lip : LipschitzOnWith L f (Set.Icc (-B) B))
    (hdiff_lip : LipschitzOnWith ε (fun s ↦ f s - g s) (Set.Icc (-B) B))
    {T : ℝ} (hT : 0 < T) {V : ℝ} (hV : 0 ≤ V)
    (htv : (ε : ℝ) = 0 ∨ (∀ s ∈ Set.Ioo (0 : ℝ) T, LocallyIntegrable (v s) volume) ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) T,
        distributionalTV (fun y ↦ euclid1Equiv (v s y)) ≤ ENNReal.ofReal V)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    (hφ_T : tsupport φ ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.univ)
    {Φ₀ : ℝ → ℝ} (hΦ₀_m : Measurable Φ₀) (hΦ₀_nn : ∀ t, 0 ≤ Φ₀ t)
    (hΦ₀_int : IntegrableOn Φ₀ (Set.Ioi (0 : ℝ)) volume) (hφ_le : ∀ t x, φ (t, x) ≤ Φ₀ t) :
    0 ≤ (∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        (|u p.1 p.2 - v p.1 p.2| * deriv (fun t ↦ φ (t, p.2)) p.1 +
          kruzkovFlux f (u p.1 p.2) (v p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
      (ε : ℝ) * V * ∫ t in Set.Ioi (0 : ℝ), Φ₀ t := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hφs := hφ.isSmoothCompactTestOn
  have hφ1 : ContDiff ℝ 1 φ := hφs.contDiff.of_le (by simp)
  by_cases hemp : (tsupport φ).Nonempty
  · obtain ⟨p_min, hp_min, hp_min_le⟩ :=
      hφs.hasCompactSupport.isCompact.exists_isMinOn hemp continuous_fst.continuousOn
    obtain ⟨p_max, hp_max, hp_max_ge⟩ :=
      hφs.hasCompactSupport.isCompact.exists_isMaxOn hemp continuous_fst.continuousOn
    have hp_min_pos : 0 < p_min.1 := (hφ_T hp_min).1.1
    have hp_max_lt : p_max.1 < T := (hφ_T hp_max).1.2
    let δ₀ : ℝ := min (p_min.1 / 3) ((T - p_max.1) / 3)
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by linarith)
    have hφ_min : ∀ p ∈ tsupport φ, 2 * δ₀ < p.1 := fun p hp ↦ by
      have h1 : p_min.1 ≤ p.1 := hp_min_le hp
      have h2 : δ₀ ≤ p_min.1 / 3 := min_le_left _ _
      linarith
    have hφ_max : ∀ p ∈ tsupport φ, p.1 + 2 * δ₀ < T := fun p hp ↦ by
      have h1 : p.1 ≤ p_max.1 := hp_max_ge hp
      have h2 : δ₀ ≤ (T - p_max.1) / 3 := min_le_right _ _
      linarith
    let f_c : ℝ → ℝ := fun s ↦ f (clampIcc B s)
    let v_ext : ℝ × ℝ → ℝ := Set.indicator D (Function.uncurry v)
    have hfc_cont : Continuous f_c := continuous_comp_clampIcc hB hf_lip
    obtain ⟨Cf, _, hCf_bd⟩ := bound_comp_clampIcc hB hf_lip
    have hfc_bd : ∀ a b : ℝ, |kruzkovFlux f_c a b| ≤ 2 * Cf := kruzkovFlux_abs_le_two_mul hCf_bd
    have hv_ext_b := ae_abs_indicator_le_1D hD_meas hB hvb
    obtain ⟨Rφ, hRφ⟩ := hφs.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let K' : Set (ℝ × ℝ) := D ∩ Metric.closedBall 0 (max Rφ 0 + 2)
    let vK : ℝ × ℝ → ℝ := Set.indicator K' (Function.uncurry v)
    have hvK_int : Integrable vK volume := by
      have hK'_fin : volume K' ≠ ⊤ :=
        ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
      exact IntegrableOn.integrable_indicator
        (Integrable.mono (integrableOn_const (C := B) hK'_fin eNorm_ne_top)
          (hv.locallyIntegrableOn.aestronglyMeasurable.mono_set Set.inter_subset_left)
          ((ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hvb).mono fun _ hp ↦ by
            rwa [Real.norm_of_nonneg hB]))
        (hD_meas.inter measurableSet_closedBall)
    let I : ℝ × ℝ → ℝ := fun r ↦ ∫ p in D,
      (|u p.1 p.2 - v_ext (p - r)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        kruzkovFlux f_c (u p.1 p.2) (v_ext (p - r)) * deriv (fun x ↦ φ (p.1, x)) p.2)
    have hI0 : I 0 = ∫ p in D, (|u p.1 p.2 - v p.1 p.2| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        kruzkovFlux f (u p.1 p.2) (v p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) := by
      refine setIntegral_congr_ae hD_meas ?_
      filter_upwards [(ae_restrict_iff' hD_meas).mp hub, (ae_restrict_iff' hD_meas).mp hvb] with
        p hp hq hmem
      simp only [v_ext, Function.uncurry, sub_zero, Set.indicator_of_mem hmem, kruzkovFlux_apply,
        f_c, clampIcc_eq_self (abs_le.mp (hp hmem)), clampIcc_eq_self (abs_le.mp (hq hmem))]
    rw [← hI0]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hdt_φ_c := deriv_t_cont_1D hφ1; have hdx_φ_c := deriv_x_cont_1D hφ1
    obtain ⟨Cdt, hCdt⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdt_φ_c.continuousOn
    obtain ⟨Cdx, hCdx⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdx_φ_c.continuousOn
    let Ctot := max Cdt 0 + max Cdx 0 * (L : ℝ) + 1
    have hCtot_pos : 0 < Ctot := by positivity
    have htend : Filter.Tendsto (fun h : ℝ × ℝ ↦ ∫ p, ‖vK (p - h) - vK p‖) (nhds 0) (nhds 0) := by
      simp_rw [Measure.volume_eq_prod]
      exact tendsto_integral_norm_comp_sub (Measure.volume_eq_prod ℝ ℝ ▸ hvK_int)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp htend (η / Ctot) (div_pos hη hCtot_pos)
    let δ : ℝ := min δ₀ (min (δ₁ / 2) 1)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (by positivity) zero_lt_one)
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_lt_δ₁ : δ < δ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_ts, hρ_one⟩ := exists_unit_mollifier (E := ℝ) hδ_pos
    obtain ⟨κ, hκ_cd, hκ_cs, hκ_nn, hκ_ts, hκ_one⟩ := exists_unit_mollifier (E := ℝ) hδ_pos
    obtain ⟨hLHS_int, hstep⟩ := twoFlux_doubling_step hB hu hv hub hvb hf_lip hdiff_lip hT hV htv
      hφ hΦ₀_m hΦ₀_nn hΦ₀_int hφ_le hφ_min hφ_max hρ_cd hρ_cs hρ_nn
      (hρ_ts.trans (Metric.closedBall_subset_closedBall hδ_le_δ₀)) hρ_one hκ_cd hκ_cs hκ_nn
      (hκ_ts.trans (Metric.closedBall_subset_closedBall hδ_le_1)) hκ_one
    have hmp_sub : ∀ s : ℝ × ℝ, MeasurePreserving (fun p : ℝ × ℝ ↦ p - s) volume volume :=
      fun s ↦ by rw [Measure.volume_eq_prod]; exact measurePreserving_sub_right _ s
    have hIntI : ∀ s : ℝ × ℝ, IntegrableOn (fun p ↦
        |u p.1 p.2 - v_ext (p - s)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
          kruzkovFlux f_c (u p.1 p.2) (v_ext (p - s)) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
      fun s ↦ by
        have hvs_m : AEStronglyMeasurable (fun p ↦ v_ext (p - s)) (volume.restrict D) :=
          (((aestronglyMeasurable_indicator_iff hD_meas).mpr
            hv.locallyIntegrableOn.aestronglyMeasurable).comp_quasiMeasurePreserving
            (hmp_sub s).quasiMeasurePreserving).mono_measure Measure.restrict_le_self
        have hvs_b : ∀ᵐ p ∂volume.restrict D, |v_ext (p - s)| ≤ B :=
          ae_restrict_of_ae ((hmp_sub s).quasiMeasurePreserving.ae hv_ext_b)
        have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable
        refine (integrableOn_mul_deriv_t_1D (hu_m.sub hvs_m).norm
          ((hub.and hvs_b).mono fun p ⟨hp, hq⟩ ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (abs_sub _ _).trans (add_le_add hp hq)) hφs).add
          (integrableOn_mul_deriv_x_1D ((continuous_kruzkovFlux_pair
            hfc_cont).comp_aestronglyMeasurable (hu_m.prodMk hvs_m))
            (Filter.Eventually.of_forall fun p ↦ hfc_bd _ _) hφs)
    have hI_le : ∀ r : ℝ × ℝ, |r.1| ≤ δ → |r.2| ≤ δ → I r ≤ I 0 + η := fun r hr1 hr2 ↦ by
      have htr := hδ₁ (x := r) (by
        simpa [dist_zero_right, Prod.norm_def] using
          max_lt (hr1.trans_lt hδ_lt_δ₁) (hr2.trans_lt hδ_lt_δ₁))
      rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
      have hvK_sub : Integrable (fun p ↦ vK (p - r)) volume :=
        (hmp_sub r).integrable_comp_emb (Homeomorph.subRight r).measurableEmbedding |>.mpr hvK_int
      have hdiff_pt : (fun p ↦ (|u p.1 p.2 - v_ext (p - r)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              kruzkovFlux f_c (u p.1 p.2) (v_ext (p - r)) * deriv (fun x ↦ φ (p.1, x)) p.2) -
            (|u p.1 p.2 - v_ext (p - 0)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              kruzkovFlux f_c (u p.1 p.2) (v_ext (p - 0)) * deriv (fun x ↦ φ (p.1, x)) p.2)) ≤ᵐ[
            volume.restrict D] fun p ↦ Ctot * ‖vK (p - r) - vK p‖ := by
        filter_upwards [ae_restrict_mem hD_meas] with p hpD
        by_cases hpφ : p ∈ tsupport φ
        · have hpK : p ∈ K' := ⟨hpD, Metric.closedBall_subset_closedBall
            (by linarith [le_max_left Rφ 0]) (hRφ hpφ)⟩
          have hprD : p - r ∈ D := ⟨Set.mem_Ioi.mpr (by
            rw [Prod.fst_sub]; linarith [hφ_min p hpφ, (abs_le.mp (hr1.trans hδ_le_δ₀)).2]),
            trivial⟩
          have hprK : p - r ∈ K' := ⟨hprD, by
            have h1 := hRφ hpφ; rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
            have hr_le : ‖r‖ ≤ 1 := by
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
              exact max_le (hr1.trans hδ_le_1) (hr2.trans hδ_le_1)
            exact (norm_sub_le p r).trans (by linarith [le_max_left Rφ 0])⟩
          have h1 : |(|u p.1 p.2 - v_ext (p - r)| - |u p.1 p.2 - v_ext (p - 0)|) *
              deriv (fun t ↦ φ (t, p.2)) p.1| ≤ max Cdt 0 * |v_ext (p - r) - v_ext (p - 0)| := by
            rw [abs_mul, mul_comm]
            refine mul_le_mul ((hCdt p hpφ).trans (le_max_left _ _)) ?_ (abs_nonneg _)
              (le_max_right _ _)
            have hid : (u p.1 p.2 - v_ext (p - r)) - (u p.1 p.2 - v_ext (p - 0)) =
                -(v_ext (p - r) - v_ext (p - 0)) := by ring
            exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [hid, abs_neg])
          have h2 : |(kruzkovFlux f_c (u p.1 p.2) (v_ext (p - r)) -
                kruzkovFlux f_c (u p.1 p.2) (v_ext (p - 0))) *
                deriv (fun x ↦ φ (p.1, x)) p.2| ≤
              (max Cdx 0 * (L : ℝ)) * |v_ext (p - r) - v_ext (p - 0)| := by
            rw [abs_mul]
            have hfl := abs_kruzkovFlux_sub_le (lipschitzWith_comp_clampIcc hB hf_lip)
              (u p.1 p.2) (v_ext (p - r)) (v_ext (p - 0))
            exact (mul_le_mul hfl ((hCdx p hpφ).trans (le_max_left _ _))
              (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hrew : (|u p.1 p.2 - v_ext (p - r)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
                kruzkovFlux f_c (u p.1 p.2) (v_ext (p - r)) * deriv (fun x ↦ φ (p.1, x)) p.2) -
              (|u p.1 p.2 - v_ext (p - 0)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
                kruzkovFlux f_c (u p.1 p.2) (v_ext (p - 0)) * deriv (fun x ↦ φ (p.1, x)) p.2) =
              (|u p.1 p.2 - v_ext (p - r)| - |u p.1 p.2 - v_ext (p - 0)|) *
                deriv (fun t ↦ φ (t, p.2)) p.1 +
              (kruzkovFlux f_c (u p.1 p.2) (v_ext (p - r)) -
                kruzkovFlux f_c (u p.1 p.2) (v_ext (p - 0))) *
                deriv (fun x ↦ φ (p.1, x)) p.2 := by ring
          rw [hrew]
          have htri := ((add_le_add (le_abs_self _) (le_abs_self _)).trans
            (add_le_add h1 h2)).trans_eq (add_mul _ _ _).symm
          have hveq : v_ext (p - r) - v_ext (p - 0) = vK (p - r) - vK p := by
            simp [v_ext, vK, Set.indicator_of_mem hpD, Set.indicator_of_mem hpK,
              Set.indicator_of_mem hprD, Set.indicator_of_mem hprK]
          rw [hveq] at htri
          exact htri.trans (by
            rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right
              (by dsimp only [Ctot]; linarith) (abs_nonneg _))
        · obtain ⟨hdt0, hdx0⟩ := deriv_φ_eq_zero_of_notMem hφ1 hpφ
          simp only [hdt0, hdx0, mul_zero, add_zero, sub_self]
          exact mul_nonneg hCtot_pos.le (norm_nonneg _)
      have hdiff_le : I r - I 0 ≤ Ctot * ∫ p, ‖vK (p - r) - vK p‖ := by
        dsimp only [I]; rw [← integral_sub (hIntI r) (hIntI 0)]
        calc ∫ p in D, _ ≤ ∫ p in D, Ctot * ‖vK (p - r) - vK p‖ :=
              integral_mono_ae ((hIntI r).sub (hIntI 0))
                ((hvK_sub.sub hvK_int).norm.const_mul Ctot).integrableOn hdiff_pt
          _ ≤ ∫ p, Ctot * ‖vK (p - r) - vK p‖ := setIntegral_le_integral
              ((hvK_sub.sub hvK_int).norm.const_mul Ctot)
              (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hCtot_pos.le (norm_nonneg _))
          _ = Ctot * ∫ p, ‖vK (p - r) - vK p‖ := integral_const_mul _ _
      have hlt : Ctot * ∫ p, ‖vK (p - r) - vK p‖ < η :=
        (mul_lt_mul_of_pos_left htr hCtot_pos).trans_eq (mul_div_cancel₀ η hCtot_pos.ne')
      linarith
    have hprod_int : Integrable (fun r : ℝ × ℝ ↦ ρ r.1 * κ r.2) volume := by
      rw [Measure.volume_eq_prod]
      exact (hρ_cd.continuous.integrable_of_hasCompactSupport (μ := volume) hρ_cs).mul_prod
        (hκ_cd.continuous.integrable_of_hasCompactSupport (μ := volume) hκ_cs)
    have hprod_one : ∫ r : ℝ × ℝ, ρ r.1 * κ r.2 = 1 := by
      rw [Measure.volume_eq_prod, integral_prod_mul, hρ_one, hκ_one, mul_one]
    have havg : ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * I r ≤ I 0 + η := by
      refine (integral_mono hLHS_int (hprod_int.mul_const _) fun r ↦ ?_).trans_eq
        (by rw [integral_mul_const, hprod_one, one_mul])
      by_cases hr1 : r.1 ∈ tsupport ρ
      · by_cases hr2 : r.2 ∈ tsupport κ
        · have hb1 := hρ_ts hr1; have hb2 := hκ_ts hr2
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb1 hb2
          exact mul_le_mul_of_nonneg_left (hI_le r hb1 hb2) (mul_nonneg (hρ_nn _) (hκ_nn _))
        · simp [eq_zero_of_notMem_tsupport hr2]
      · simp [eq_zero_of_notMem_tsupport hr1]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hφ0 : ∀ p, φ p = 0 := fun p ↦ eq_zero_of_notMem_tsupport (by simp [hemp])
    have hdt0 : ∀ p : ℝ × ℝ, deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := fun p ↦ by
      rw [show (fun t ↦ φ (t, p.2)) = fun _ ↦ 0 from funext fun _ ↦ hφ0 _]; simp
    have hdx0 : ∀ p : ℝ × ℝ, deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := fun p ↦ by
      rw [show (fun x ↦ φ (p.1, x)) = fun _ ↦ 0 from funext fun _ ↦ hφ0 _]; simp
    simp_rw [hdt0, hdx0, mul_zero, add_zero, integral_zero, zero_add]
    exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg ε) hV)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hΦ₀_nn _)

end TwoFluxDoubling

end MeasureTheory
