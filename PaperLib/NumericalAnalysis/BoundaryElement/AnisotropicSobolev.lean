module

public import PaperLib.NumericalAnalysis.BoundaryElement.UnitCubeSurface

/-!
# Anisotropic Space-Time Sobolev Spaces and Dual Norms on Surfaces

Analytic infrastructure for space-time boundary element and discontinuous Galerkin
discretizations on shape-regular two-dimensional surface triangulations in
`EuclideanSpace ℝ (Fin 3)`:

1. **One-dimensional reference tent-bubble polynomial bounds**: `L^2` bubble inverse inequality and
   Lipschitz stability on `Polynomial.degreeLE ℝ p_t` with respect to `refTent1D` on `[0, 1]`.
2. **Anisotropic space-time Slobodeckij norms and dual norm**: `ℝ≥0∞`-guarded space-time `L^2`,
   spatial `H^{1/2}`, and temporal `H^{1/4}` squared seminorms, the space `MemAnisotropicH1214` with
   norm `anisotropicH1214Norm`, and the dual norm `anisotropicHNeg12Neg14Norm` with `L^2` pairing,
   contractive `L^2` embedding, seminorm algebra, exact constant-function evaluation, and unit-cube
   boundary calibration.

## Main declarations

* **1D tent-bubble bounds**: `BoundaryElement.exists_refTent1D_poly_bounds`.
* **Anisotropic `H^{1/2, 1/4}` and `H^{-1/2, -1/4}` norms**:
  `BoundaryElement.eSpaceTimeL2NormSq`, `BoundaryElement.spaceTimeL2Norm`,
  `BoundaryElement.eSurfaceSlobodeckijH12Sq`, `BoundaryElement.eTimeSlobodeckijH14Sq`,
  `BoundaryElement.eAnisotropicH1214NormSq`, `BoundaryElement.MemAnisotropicH1214`,
  `BoundaryElement.anisotropicH1214Norm`, `BoundaryElement.anisotropicHNeg12Neg14Norm`,
  `BoundaryElement.abs_integral_mul_le_anisotropicHNeg12Neg14Norm`,
  `BoundaryElement.anisotropicHNeg12Neg14Norm_le_spaceTimeL2Norm`,
  `BoundaryElement.spaceTimeL2Norm_const`, `BoundaryElement.anisotropicHNeg12Neg14Norm_const`,
  `BoundaryElement.anisotropicHNeg12Neg14Norm_unitCubeSurfaceTriangulation_one`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Polynomial

namespace BoundaryElement

/-! ### 1. One-Dimensional Reference Tent-Bubble Polynomial Bounds -/

section RefTent1DBounds

private lemma abs_pow_sub_pow_le_on_unit {u w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) : ∀ k : ℕ, |u ^ k - w ^ k| ≤ (k : ℝ) * |u - w|
  | 0 => by simp
  | k + 1 => by
    have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have hwk1 : |w ^ k| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg w) (abs_le.mpr ⟨by linarith [hw.1], hw.2⟩)
    rw [show u ^ (k + 1) - w ^ (k + 1) = u * (u ^ k - w ^ k) + (u - w) * w ^ k by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |u| * |u ^ k - w ^ k| ≤ 1 * ((k : ℝ) * |u - w|) :=
      mul_le_mul hu1 (abs_pow_sub_pow_le_on_unit hu hw k) (abs_nonneg _) zero_le_one
    have h2 : |u - w| * |w ^ k| ≤ |u - w| * 1 :=
      mul_le_mul_of_nonneg_left hwk1 (abs_nonneg _)
    push_cast; linarith

private lemma continuous_unit_weighted_sq_sum (p_t : ℕ) {ω : ℝ → ℝ} (hω : Continuous ω) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (p_t + 1)) ↦
      ∫ u in Icc (0 : ℝ) 1, ω u * (∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ)) ^ 2) := by
  have hint : ∀ d₁ d₂ : Fin (p_t + 1),
      IntegrableOn (fun u : ℝ ↦ ω u * (u ^ (d₁ : ℕ) * u ^ (d₂ : ℕ))) (Icc 0 1) volume :=
    fun d₁ d₂ ↦ (hω.mul ((continuous_pow _).mul (continuous_pow _))).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have heq : (fun v : EuclideanSpace ℝ (Fin (p_t + 1)) ↦
      ∫ u in Icc (0 : ℝ) 1, ω u * (∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ)) ^ 2) =
      fun v ↦ ∑ d₁ : Fin (p_t + 1), ∑ d₂ : Fin (p_t + 1),
        (v d₁ * v d₂) * ∫ u in Icc (0 : ℝ) 1, ω u * (u ^ (d₁ : ℕ) * u ^ (d₂ : ℕ)) := by
    ext v
    have hpt : (fun u : ℝ ↦ ω u * (∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ)) ^ 2) =
        fun u ↦ ∑ d₁ : Fin (p_t + 1), ∑ d₂ : Fin (p_t + 1),
          (v d₁ * v d₂) * (ω u * (u ^ (d₁ : ℕ) * u ^ (d₂ : ℕ))) := by
      ext u; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d₂ _ ↦ by ring
    rw [hpt, integral_finsetSum _ fun d₁ _ ↦
      integrable_finsetSum _ fun d₂ _ ↦ (hint d₁ d₂).const_mul _]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [integral_finsetSum _ fun d₂ _ ↦ (hint d₁ d₂).const_mul _]
    exact Finset.sum_congr rfl fun d₂ _ ↦ integral_const_mul _ _
  rw [heq]
  have hv : ∀ d : Fin (p_t + 1), Continuous (fun v : EuclideanSpace ℝ (Fin (p_t + 1)) ↦ v d) :=
    fun d ↦ PiLp.continuous_apply 2 _ d
  fun_prop

/-- **One-dimensional reference tent-bubble polynomial inverse and Lipschitz bounds** on
`Polynomial.degreeLE ℝ p_t` over `[0, 1]`. -/
theorem exists_refTent1D_poly_bounds (p_t : ℕ) :
    ∃ C_bub > 0, ∃ C_lip ≥ 0, ∀ P ∈ Polynomial.degreeLE ℝ p_t,
      (∫ u in Set.Icc (0 : ℝ) 1, (P.eval u) ^ 2 ≤
        C_bub * ∫ u in Set.Icc (0 : ℝ) 1, refTent1D u * (P.eval u) ^ 2) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
        |refTent1D u * P.eval u - refTent1D w * P.eval w| ≤
          C_lip * Real.sqrt (∫ s in Set.Icc (0 : ℝ) 1, (P.eval s) ^ 2) * |u - w|) := by
  have htent_cont : Continuous refTent1D :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_refTent1D_sub_le s t).continuous
  let Φ_bub : EuclideanSpace ℝ (Fin (p_t + 1)) → ℝ := fun v ↦
    ∫ u in Icc (0 : ℝ) 1, refTent1D u * (∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ)) ^ 2
  let Φ_L2 : EuclideanSpace ℝ (Fin (p_t + 1)) → ℝ := fun v ↦
    ∫ u in Icc (0 : ℝ) 1, (1 : ℝ) * (∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ)) ^ 2
  have hΦb_cont : Continuous Φ_bub := continuous_unit_weighted_sq_sum p_t htent_cont
  have hΦ2_cont : Continuous Φ_L2 := continuous_unit_weighted_sq_sum p_t continuous_const
  let v₀ : EuclideanSpace ℝ (Fin (p_t + 1)) := EuclideanSpace.single 0 1
  have hv₀_mem : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (p_t + 1))) 1 := by simp [v₀]
  obtain ⟨v_min, hv_sphere, hv_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (p_t + 1))) 1)
    |>.exists_isMinOn ⟨v₀, hv₀_mem⟩ hΦb_cont.continuousOn
  obtain ⟨v_max, _, hv_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (p_t + 1))) 1)
    |>.exists_isMaxOn ⟨v₀, hv₀_mem⟩ hΦ2_cont.continuousOn
  have hv_norm : ‖v_min‖ = 1 := by simpa [Metric.mem_sphere] using hv_sphere
  let e := Polynomial.degreeLTEquiv ℝ (p_t + 1)
  let P_min_sub := e.symm (WithLp.ofLp v_min)
  have hP_min_deg : P_min_sub.1 ∈ Polynomial.degreeLE ℝ p_t :=
    Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) (n := p_t) ▸ P_min_sub.2
  have hP_min_eval : ∀ u : ℝ, P_min_sub.1.eval u = ∑ d : Fin (p_t + 1), v_min d * u ^ (d : ℕ) := by
    intro u; rw [Polynomial.eval_eq_sum_degreeLTEquiv P_min_sub.2 u]
    change ∑ d : Fin (p_t + 1), e (e.symm v_min.ofLp) d * u ^ (d : ℕ) = _
    rw [e.apply_symm_apply]
  have hP_min_cont : Continuous (fun u : ℝ ↦ P_min_sub.1.eval u) := by
    simp_rw [hP_min_eval]; fun_prop
  have hP_min_ne : P_min_sub.1 ≠ 0 := by
    intro h0
    have hv0' : WithLp.ofLp v_min = 0 := by
      have hsub : P_min_sub = 0 := Subtype.ext h0
      simpa [P_min_sub] using congrArg e hsub
    have hvn : v_min = 0 := WithLp.ofLp_injective 2 hv0'
    simp [hvn] at hv_norm
  obtain ⟨u₀, hu₀_Q, hu₀_nz⟩ : ∃ u₀ ∈ Ioo (5 / 24 : ℝ) (7 / 24), P_min_sub.1.eval u₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hf_mem : (fun x : ℝ ↦ P_min_sub.1.eval x) ∈ Module.polyFunSubmodule ℝ p_t :=
      Polynomial.mem_polyFunSubmodule_real_iff.mpr ⟨P_min_sub.1, hP_min_deg, fun _ ↦ rfl⟩
    have hInt : (interior (Ioo (5 / 24 : ℝ) (7 / 24))).Nonempty := by
      rw [isOpen_Ioo.interior_eq]; exact ⟨1 / 4, by simp; norm_num⟩
    have hf0 := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hInt hf_mem hall
    exact hP_min_ne (Polynomial.funext fun x ↦ by simpa using congrFun hf0 x)
  let c₀ : ℝ := (P_min_sub.1.eval u₀) ^ 2 / 2
  have hc₀_pos : 0 < c₀ := half_pos (sq_pos_of_ne_zero hu₀_nz)
  let U : Set ℝ := Ioo (5 / 24 : ℝ) (7 / 24) ∩ {u | c₀ < (P_min_sub.1.eval u) ^ 2}
  have hU_open : IsOpen U :=
    isOpen_Ioo.inter (isOpen_lt continuous_const (hP_min_cont.pow 2))
  have hU_sub : U ⊆ Icc (0 : ℝ) 1 := fun u ⟨hu, _⟩ ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hfin_Icc : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top hfin_Icc (measure_mono hU_sub)
  have hU_pos : 0 < volume.real U := ENNReal.toReal_pos
    (hU_open.measure_pos volume ⟨u₀, hu₀_Q, half_lt_self (sq_pos_of_ne_zero hu₀_nz)⟩).ne' hU_fin
  have hint_b : IntegrableOn
      (fun u : ℝ ↦ refTent1D u * (∑ d : Fin (p_t + 1), v_min d * u ^ (d : ℕ)) ^ 2)
      (Icc 0 1) volume :=
    (htent_cont.mul (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc
  have hα_pos : 0 < Φ_bub v_min := by
    have h1 : ((1 / 24 : ℝ) * c₀) * volume.real U ≤
        ∫ u in U, refTent1D u * (∑ d : Fin (p_t + 1), v_min d * u ^ (d : ℕ)) ^ 2 := by
      rw [show ((1 / 24 : ℝ) * c₀) * volume.real U = ∫ _ in U, (1 / 24 : ℝ) * c₀ by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      refine setIntegral_mono_on (integrableOn_const hU_fin) (hint_b.mono_set hU_sub)
        hU_open.measurableSet fun u ⟨huQ, huc⟩ ↦ ?_
      have ht : (1 / 24 : ℝ) ≤ refTent1D u :=
        le_max_of_le_right (le_min (by linarith [huQ.1]) (by linarith [huQ.2]))
      change c₀ < (P_min_sub.1.eval u) ^ 2 at huc; rw [hP_min_eval u] at huc
      exact mul_le_mul ht huc.le hc₀_pos.le (refTent1D_nonneg u)
    have h2 : ∫ u in U, refTent1D u * (∑ d : Fin (p_t + 1), v_min d * u ^ (d : ℕ)) ^ 2 ≤
        Φ_bub v_min :=
      setIntegral_mono_set hint_b (ae_restrict_of_forall_mem measurableSet_Icc
        fun u _ ↦ mul_nonneg (refTent1D_nonneg u) (sq_nonneg _)) hU_sub.eventuallySubset
    exact lt_of_lt_of_le (by positivity) (h1.trans h2)
  let β_L2 : ℝ := max (Φ_L2 v_max) 1
  have hβ_pos : 0 < β_L2 := by positivity
  refine ⟨β_L2 * (Φ_bub v_min)⁻¹, by positivity,
    ((p_t : ℝ) + 1) ^ 2 * (Real.sqrt (Φ_bub v_min))⁻¹, by positivity, fun P hP ↦ ?_⟩
  have hP_lt : P ∈ Polynomial.degreeLT ℝ (p_t + 1) :=
    Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) (n := p_t) ▸ hP
  let v : EuclideanSpace ℝ (Fin (p_t + 1)) := WithLp.toLp 2 (e ⟨P, hP_lt⟩)
  have hP_sum : ∀ u : ℝ, P.eval u = ∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ) :=
    fun u ↦ Polynomial.eval_eq_sum_degreeLTEquiv hP_lt u
  have hP_cont : Continuous (fun u : ℝ ↦ P.eval u) := by simp_rw [hP_sum]; fun_prop
  have hv_ray : Φ_bub v_min * ‖v‖ ^ 2 ≤ Φ_bub v ∧ Φ_L2 v ≤ β_L2 * ‖v‖ ^ 2 := by
    by_cases hv0_eq : v = 0
    · rw [hv0_eq]; simp [Φ_bub, Φ_L2]
    · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0_eq
      have hs_mem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (p_t + 1))) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hvn_pos.ne']
      have hscale_b : Φ_bub (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * Φ_bub v := by
        dsimp only [Φ_bub]
        have hpt : (fun u : ℝ ↦ refTent1D u *
              (∑ d : Fin (p_t + 1), (‖v‖⁻¹ • v) d * u ^ (d : ℕ)) ^ 2) =
            fun u ↦ (‖v‖ ^ 2)⁻¹ *
              (refTent1D u * (∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ)) ^ 2) := by
          ext u; rw [show (∑ d : Fin (p_t + 1), (‖v‖⁻¹ • v) d * u ^ (d : ℕ)) =
            ‖v‖⁻¹ * ∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
                simp [PiLp.smul_apply, mul_assoc], mul_pow, inv_pow]; ring
        rw [hpt, integral_const_mul]
      have hscale_2 : Φ_L2 (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * Φ_L2 v := by
        dsimp only [Φ_L2]
        have hpt : (fun u : ℝ ↦ (1 : ℝ) * (∑ d : Fin (p_t + 1), (‖v‖⁻¹ • v) d * u ^ (d : ℕ)) ^ 2)
            = fun u ↦ (‖v‖ ^ 2)⁻¹ *
              ((1 : ℝ) * (∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ)) ^ 2) := by
          ext u; rw [show (∑ d : Fin (p_t + 1), (‖v‖⁻¹ • v) d * u ^ (d : ℕ)) =
            ‖v‖⁻¹ * ∑ d : Fin (p_t + 1), v d * u ^ (d : ℕ) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
                simp [PiLp.smul_apply, mul_assoc], mul_pow, inv_pow]; ring
        rw [hpt, integral_const_mul]
      have hm1 := mul_le_mul_of_nonneg_left (isMinOn_iff.mp hv_min _ hs_mem) (sq_nonneg ‖v‖)
      have hm2 := mul_le_mul_of_nonneg_left
        ((isMaxOn_iff.mp hv_max _ hs_mem).trans (le_max_left (Φ_L2 v_max) 1)) (sq_nonneg ‖v‖)
      rw [hscale_b, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hvn_pos.ne'), one_mul, mul_comm]
        at hm1
      rw [hscale_2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hvn_pos.ne'), one_mul, mul_comm]
        at hm2
      exact ⟨hm1, hm2⟩
  have hL2_eq : ∫ u in Icc (0 : ℝ) 1, (P.eval u) ^ 2 = Φ_L2 v := by
    dsimp [Φ_L2]; simp_rw [one_mul, ← hP_sum]
  have hbub_eq : ∫ u in Icc (0 : ℝ) 1, refTent1D u * (P.eval u) ^ 2 = Φ_bub v := by
    dsimp [Φ_bub]; simp_rw [← hP_sum]
  have hbub_le_L2 : Φ_bub v ≤ Φ_L2 v := by
    rw [← hbub_eq, ← hL2_eq]
    exact setIntegral_mono_on
      ((htent_cont.mul (hP_cont.pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
      ((hP_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc fun u _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (by linarith [refTent1D_le u])
  refine ⟨?_, fun u hu w hw ↦ ?_⟩
  · rw [hL2_eq, hbub_eq]
    have hm := mul_le_mul_of_nonneg_left hv_ray.1 (inv_nonneg.mpr hα_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hm
    exact (hv_ray.2.trans (mul_le_mul_of_nonneg_left hm hβ_pos.le)).trans_eq (by ring)
  · have hv_le_sqrt : ‖v‖ ≤
        (Real.sqrt (Φ_bub v_min))⁻¹ * Real.sqrt (∫ s in Icc (0 : ℝ) 1, (P.eval s) ^ 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, inv_pow, Real.sq_sqrt hα_pos.le,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), hL2_eq]
      have hm := mul_le_mul_of_nonneg_left (hv_ray.1.trans hbub_le_L2) (inv_nonneg.mpr hα_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hm
    have hval_w : |P.eval w| ≤ ((p_t : ℝ) + 1) * ‖v‖ := by
      rw [hP_sum w]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ d : Fin (p_t + 1), |v d * w ^ (d : ℕ)| ≤ ‖v‖ := fun d ↦ by
        rw [abs_mul, abs_pow]
        have hw1 : |w| ^ (d : ℕ) ≤ 1 :=
          pow_le_one₀ (abs_nonneg w) (abs_le.mpr ⟨by linarith [hw.1], hw.2⟩)
        exact (mul_le_of_le_one_right (abs_nonneg _) hw1).trans (PiLp.norm_apply_le v d)
      refine (Finset.sum_le_sum fun d _ ↦ hterm d).trans ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hlip_P : |P.eval u - P.eval w| ≤ ((p_t : ℝ) + 1) * (p_t : ℝ) * ‖v‖ * |u - w| := by
      rw [hP_sum u, hP_sum w, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ d : Fin (p_t + 1),
          |v d * u ^ (d : ℕ) - v d * w ^ (d : ℕ)| ≤ (p_t : ℝ) * ‖v‖ * |u - w| := fun d ↦ by
        rw [← mul_sub, abs_mul]
        have hd_le : ((d : ℕ) : ℝ) ≤ p_t := by exact_mod_cast Nat.le_of_lt_succ d.isLt
        have hp_lip : |u ^ (d : ℕ) - w ^ (d : ℕ)| ≤ (p_t : ℝ) * |u - w| :=
          (abs_pow_sub_pow_le_on_unit hu hw d).trans
            (mul_le_mul_of_nonneg_right hd_le (abs_nonneg _))
        exact (mul_le_mul (PiLp.norm_apply_le v d) hp_lip (abs_nonneg _) (norm_nonneg v)).trans_eq
          (by ring)
      refine (Finset.sum_le_sum fun d _ ↦ hterm d).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring_nf; rfl
    have htent1 : |refTent1D u| ≤ 1 := by
      rw [abs_of_nonneg (refTent1D_nonneg u)]; linarith [refTent1D_le u]
    have hsplit : |refTent1D u * P.eval u - refTent1D w * P.eval w| ≤
        |refTent1D u| * |P.eval u - P.eval w| + |refTent1D u - refTent1D w| * |P.eval w| := by
      rw [show refTent1D u * P.eval u - refTent1D w * P.eval w =
        refTent1D u * (P.eval u - P.eval w) + (refTent1D u - refTent1D w) * P.eval w by ring]
      simpa only [abs_mul] using abs_add_le (refTent1D u * (P.eval u - P.eval w))
        ((refTent1D u - refTent1D w) * P.eval w)
    have hstep1 : |refTent1D u * P.eval u - refTent1D w * P.eval w| ≤
        ((p_t : ℝ) + 1) ^ 2 * ‖v‖ * |u - w| := by
      have ha := mul_le_mul htent1 hlip_P (abs_nonneg _) zero_le_one
      have hb := mul_le_mul (abs_refTent1D_sub_le u w) hval_w (abs_nonneg _) (abs_nonneg _)
      exact (hsplit.trans (add_le_add ha hb)).trans_eq (by ring)
    exact (hstep1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv_le_sqrt (sq_nonneg _)) (abs_nonneg _))).trans_eq (by ring)

end RefTent1DBounds

/-! ### 2. Extended Slobodeckij Seminorms, `H^{1/2, 1/4}(Γ × I)`, and Dual Norm `H^{-1/2, -1/4}` -/

section AnisotropicSobolev

/-- Extended `ℝ≥0∞`-valued squared space-time `L^2` norm on `σ × (volume.restrict I)`. -/
noncomputable def eSpaceTimeL2NormSq (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (w z ^ 2) ∂(σ.prod (volume.restrict I))

theorem eSpaceTimeL2NormSq_def (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    eSpaceTimeL2NormSq σ I w = ∫⁻ z, ENNReal.ofReal (w z ^ 2) ∂(σ.prod (volume.restrict I)) := rfl

/-- Real-valued space-time `L^2` norm `√((eSpaceTimeL2NormSq σ I w).toReal)`. -/
noncomputable def spaceTimeL2Norm (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : ℝ :=
  Real.sqrt (eSpaceTimeL2NormSq σ I w).toReal

theorem spaceTimeL2Norm_def (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    spaceTimeL2Norm σ I w = Real.sqrt (eSpaceTimeL2NormSq σ I w).toReal := rfl

/-- Extended `ℝ≥0∞`-valued squared spatial `H^{1/2}` Slobodeckij seminorm integrated over `t ∈ I`.
-/
noncomputable def eSurfaceSlobodeckijH12Sq (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in I, ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((w (x, t) - w (y, t)) ^ 2 / ‖x - y‖ ^ 3) ∂σ ∂σ

theorem eSurfaceSlobodeckijH12Sq_def (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    eSurfaceSlobodeckijH12Sq σ I w =
      ∫⁻ t in I, ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((w (x, t) - w (y, t)) ^ 2 / ‖x - y‖ ^ 3) ∂σ ∂σ := rfl

/-- Extended `ℝ≥0∞`-valued squared temporal `H^{1/4}` Slobodeckij seminorm integrated over `σ`. -/
noncomputable def eTimeSlobodeckijH14Sq (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ t in I, ∫⁻ τ in I,
    ENNReal.ofReal ((w (x, t) - w (x, τ)) ^ 2 / |t - τ| ^ (3 / 2 : ℝ)) ∂volume ∂volume ∂σ

theorem eTimeSlobodeckijH14Sq_def (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    eTimeSlobodeckijH14Sq σ I w = ∫⁻ x, ∫⁻ t in I, ∫⁻ τ in I,
      ENNReal.ofReal ((w (x, t) - w (x, τ)) ^ 2 / |t - τ| ^ (3 / 2 : ℝ)) ∂volume ∂volume ∂σ := rfl

/-- Extended `ℝ≥0∞`-valued squared anisotropic `H^{1/2, 1/4}(Γ × I)` norm. -/
noncomputable def eAnisotropicH1214NormSq (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : ℝ≥0∞ :=
  eSpaceTimeL2NormSq σ I w + eSurfaceSlobodeckijH12Sq σ I w + eTimeSlobodeckijH14Sq σ I w

theorem eAnisotropicH1214NormSq_def (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    eAnisotropicH1214NormSq σ I w =
      eSpaceTimeL2NormSq σ I w + eSurfaceSlobodeckijH12Sq σ I w + eTimeSlobodeckijH14Sq σ I w := rfl

/-- Membership predicate for the anisotropic space-time Sobolev space `H^{1/2, 1/4}(Γ × I)`:
Borel measurability together with finiteness of `eAnisotropicH1214NormSq σ I w`. -/
def MemAnisotropicH1214 (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : Prop :=
  Measurable w ∧ eAnisotropicH1214NormSq σ I w < ⊤

theorem memAnisotropicH1214_def (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    MemAnisotropicH1214 σ I w = (Measurable w ∧ eAnisotropicH1214NormSq σ I w < ⊤) := rfl

@[grind =]
theorem memAnisotropicH1214_iff {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} :
    MemAnisotropicH1214 σ I w ↔ Measurable w ∧ eAnisotropicH1214NormSq σ I w < ⊤ := Iff.rfl

/-- Real-valued anisotropic `H^{1/2, 1/4}(Γ × I)` norm. -/
noncomputable def anisotropicH1214Norm (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : ℝ :=
  Real.sqrt (eAnisotropicH1214NormSq σ I w).toReal

theorem anisotropicH1214Norm_def (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    anisotropicH1214Norm σ I w = Real.sqrt (eAnisotropicH1214NormSq σ I w).toReal := rfl

/-- Dual anisotropic `H^{-1/2, -1/4}(Γ × I)` norm defined by `L^2(σ × (volume.restrict I))` duality
against `MemAnisotropicH1214 σ I` test functions, guarded at `0` for `sSup` nonemptiness. -/
noncomputable def anisotropicHNeg12Neg14Norm (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ w, MemAnisotropicH1214 σ I w ∧ 0 < anisotropicH1214Norm σ I w ∧
    r = |∫ z, q z * w z ∂(σ.prod (volume.restrict I))| / anisotropicH1214Norm σ I w})

theorem anisotropicHNeg12Neg14Norm_def (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    anisotropicHNeg12Neg14Norm σ I q =
      sSup ({0} ∪ {r : ℝ | ∃ w, MemAnisotropicH1214 σ I w ∧ 0 < anisotropicH1214Norm σ I w ∧
        r = |∫ z, q z * w z ∂(σ.prod (volume.restrict I))| / anisotropicH1214Norm σ I w}) := rfl

/-- Nonnegativity of `spaceTimeL2Norm`. -/
theorem spaceTimeL2Norm_nonneg (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : 0 ≤ spaceTimeL2Norm σ I w :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `anisotropicH1214Norm`. -/
theorem anisotropicH1214Norm_nonneg (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : 0 ≤ anisotropicH1214Norm σ I w :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `anisotropicHNeg12Neg14Norm`. -/
theorem anisotropicHNeg12Neg14Norm_nonneg (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : 0 ≤ anisotropicHNeg12Neg14Norm σ I q := by
  rw [anisotropicHNeg12Neg14Norm_def]
  by_cases hbdd : BddAbove ({0} ∪ {r : ℝ | ∃ w, MemAnisotropicH1214 σ I w ∧
      0 < anisotropicH1214Norm σ I w ∧
      r = |∫ z, q z * w z ∂(σ.prod (volume.restrict I))| / anisotropicH1214Norm σ I w})
  · exact le_csSup hbdd (Or.inl rfl)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- For `q ∈ L^2(σ × (volume.restrict I))`, `spaceTimeL2Norm σ I q ^ 2` equals the Bochner integral
of `q ^ 2`. -/
theorem spaceTimeL2Norm_sq_eq_integral {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hq : MemLp q 2 (σ.prod (volume.restrict I))) :
    spaceTimeL2Norm σ I q ^ 2 = ∫ z, q z ^ 2 ∂(σ.prod (volume.restrict I)) := by
  have hsq : Integrable (fun z ↦ q z ^ 2) (σ.prod (volume.restrict I)) := hq.integrable_sq
  have hlint : eSpaceTimeL2NormSq σ I q =
      ENNReal.ofReal (∫ z, q z ^ 2 ∂(σ.prod (volume.restrict I))) :=
    (ofReal_integral_eq_lintegral_ofReal hsq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [spaceTimeL2Norm_def, hlint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Every `w` satisfying `MemAnisotropicH1214 σ I w` belongs to `L^2(σ × (volume.restrict I))`. -/
theorem memLp_two_of_memAnisotropicH1214 {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hw : MemAnisotropicH1214 σ I w) :
    MemLp w 2 (σ.prod (volume.restrict I)) := by
  rw [memLp_two_iff_integrable_sq hw.1.aestronglyMeasurable]
  refine ⟨(hw.1.pow_const 2).aestronglyMeasurable, ?_⟩
  have hlt : eSpaceTimeL2NormSq σ I w < ⊤ :=
    lt_of_le_of_lt (le_self_add.trans le_self_add) hw.2
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) hlt
  rw [Real.eNorm_eq_ofReal (sq_nonneg _)]

/-- For `w` satisfying `MemAnisotropicH1214 σ I w`, the `L^2` norm is bounded by
`anisotropicH1214Norm σ I w`. -/
theorem spaceTimeL2Norm_le_anisotropicH1214Norm {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hw : MemAnisotropicH1214 σ I w) :
    spaceTimeL2Norm σ I w ≤ anisotropicH1214Norm σ I w := by
  rw [spaceTimeL2Norm_def, anisotropicH1214Norm_def]
  exact Real.sqrt_le_sqrt
    (ENNReal.toReal_mono hw.2.ne (le_self_add.trans le_self_add))

/-- The zero function belongs to `MemAnisotropicH1214 σ I`. -/
@[simp]
theorem MemAnisotropicH1214.zero (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ) :
    MemAnisotropicH1214 σ I 0 := by
  refine ⟨measurable_const, ?_⟩
  simp [eAnisotropicH1214NormSq_def, eSpaceTimeL2NormSq_def, eSurfaceSlobodeckijH12Sq_def,
    eTimeSlobodeckijH14Sq_def]

/-- Scalar multiplication preserves `MemAnisotropicH1214 σ I`. -/
theorem MemAnisotropicH1214.smul {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ} (c : ℝ)
    {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hw : MemAnisotropicH1214 σ I w) :
    MemAnisotropicH1214 σ I (c • w) := by
  refine ⟨hw.1.const_mul c, ?_⟩
  have h1 : eSpaceTimeL2NormSq σ I (c • w) =
      ENNReal.ofReal (c ^ 2) * eSpaceTimeL2NormSq σ I w := by
    rw [eSpaceTimeL2NormSq_def, eSpaceTimeL2NormSq_def,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  have h2 : eSurfaceSlobodeckijH12Sq σ I (c • w) =
      ENNReal.ofReal (c ^ 2) * eSurfaceSlobodeckijH12Sq σ I w := by
    rw [eSurfaceSlobodeckijH12Sq_def, eSurfaceSlobodeckijH12Sq_def,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (c * w (x, t) - c * w (y, t)) ^ 2 / ‖x - y‖ ^ 3 =
      c ^ 2 * ((w (x, t) - w (y, t)) ^ 2 / ‖x - y‖ ^ 3) by ring,
      ENNReal.ofReal_mul (sq_nonneg c)]
  have h3 : eTimeSlobodeckijH14Sq σ I (c • w) =
      ENNReal.ofReal (c ^ 2) * eTimeSlobodeckijH14Sq σ I w := by
    rw [eTimeSlobodeckijH14Sq_def, eTimeSlobodeckijH14Sq_def,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun τ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (c * w (x, t) - c * w (x, τ)) ^ 2 / |t - τ| ^ (3 / 2 : ℝ) =
      c ^ 2 * ((w (x, t) - w (x, τ)) ^ 2 / |t - τ| ^ (3 / 2 : ℝ)) by ring,
      ENNReal.ofReal_mul (sq_nonneg c)]
  rw [eAnisotropicH1214NormSq_def, h1, h2, h3, ← mul_add, ← mul_add, ← eAnisotropicH1214NormSq_def]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2

/-- Negation preserves `MemAnisotropicH1214 σ I`. -/
theorem MemAnisotropicH1214.neg {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hw : MemAnisotropicH1214 σ I w) :
    MemAnisotropicH1214 σ I (-w) := by
  simpa using hw.smul (-1 : ℝ)

private lemma triple_lintegral_add_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν] (ρ : Measure γ) [SFinite ρ]
    {f g h : α → β → γ → ℝ≥0∞}
    (hf : Measurable fun p : (α × β) × γ ↦ f p.1.1 p.1.2 p.2)
    (hpt : ∀ a b c, h a b c ≤ ENNReal.ofReal 2 * f a b c + ENNReal.ofReal 2 * g a b c) :
    (∫⁻ a, ∫⁻ b, ∫⁻ c, h a b c ∂ρ ∂ν ∂μ) ≤
      ENNReal.ofReal 2 * (∫⁻ a, ∫⁻ b, ∫⁻ c, f a b c ∂ρ ∂ν ∂μ) +
        ENNReal.ofReal 2 * (∫⁻ a, ∫⁻ b, ∫⁻ c, g a b c ∂ρ ∂ν ∂μ) := by
  have hf_ab : Measurable fun ab : α × β ↦ ∫⁻ c, f ab.1 ab.2 c ∂ρ := hf.lintegral_prod_right'
  have hf_a : Measurable fun a : α ↦ ∫⁻ b, ∫⁻ c, f a b c ∂ρ ∂ν := hf_ab.lintegral_prod_right'
  have ha : ∀ a, (∫⁻ b, ∫⁻ c, h a b c ∂ρ ∂ν) ≤
      ENNReal.ofReal 2 * (∫⁻ b, ∫⁻ c, f a b c ∂ρ ∂ν) +
        ENNReal.ofReal 2 * (∫⁻ b, ∫⁻ c, g a b c ∂ρ ∂ν) := fun a ↦ by
    have hb : ∀ b, (∫⁻ c, h a b c ∂ρ) ≤
        ENNReal.ofReal 2 * (∫⁻ c, f a b c ∂ρ) + ENNReal.ofReal 2 * (∫⁻ c, g a b c ∂ρ) := fun b ↦ by
      have hmc : Measurable (fun c ↦ ENNReal.ofReal 2 * f a b c) :=
        measurable_const.mul (hf.comp ((measurable_const (a := (a, b))).prodMk measurable_id))
      refine (lintegral_mono (hpt a b)).trans ?_
      rw [lintegral_add_left hmc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmb : Measurable (fun b ↦ ENNReal.ofReal 2 * ∫⁻ c, f a b c ∂ρ) :=
      measurable_const.mul (hf_ab.comp ((measurable_const (a := a)).prodMk measurable_id))
    refine (lintegral_mono hb).trans ?_
    rw [lintegral_add_left hmb, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hma : Measurable (fun a ↦ ENNReal.ofReal 2 * ∫⁻ b, ∫⁻ c, f a b c ∂ρ ∂ν) :=
    measurable_const.mul hf_a
  refine (lintegral_mono ha).trans ?_
  rw [lintegral_add_left hma, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Addition preserves `MemAnisotropicH1214 σ I` for any `SFinite` surface measure `σ`. -/
theorem MemAnisotropicH1214.add {σ : Measure (EuclideanSpace ℝ (Fin 3))} [SFinite σ] {I : Set ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hw₁ : MemAnisotropicH1214 σ I w₁)
    (hw₂ : MemAnisotropicH1214 σ I w₂) : MemAnisotropicH1214 σ I (w₁ + w₂) := by
  refine ⟨hw₁.1.add hw₂.1, ?_⟩
  have h1 : eSpaceTimeL2NormSq σ I (w₁ + w₂) ≤
      ENNReal.ofReal 2 * eSpaceTimeL2NormSq σ I w₁ +
        ENNReal.ofReal 2 * eSpaceTimeL2NormSq σ I w₂ := by
    rw [eSpaceTimeL2NormSq_def, eSpaceTimeL2NormSq_def, eSpaceTimeL2NormSq_def]
    have hpt : ∀ z, ENNReal.ofReal ((w₁ z + w₂ z) ^ 2) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (w₁ z ^ 2) +
          ENNReal.ofReal 2 * ENNReal.ofReal (w₂ z ^ 2) := fun z ↦ by
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w₁ z - w₂ z)])
    have hm1 : Measurable fun z ↦ ENNReal.ofReal 2 * ENNReal.ofReal (w₁ z ^ 2) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (hw₁.1.pow_const 2))
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : eSurfaceSlobodeckijH12Sq σ I (w₁ + w₂) ≤
      ENNReal.ofReal 2 * eSurfaceSlobodeckijH12Sq σ I w₁ +
        ENNReal.ofReal 2 * eSurfaceSlobodeckijH12Sq σ I w₂ := by
    rw [eSurfaceSlobodeckijH12Sq_def, eSurfaceSlobodeckijH12Sq_def, eSurfaceSlobodeckijH12Sq_def]
    refine triple_lintegral_add_le (volume.restrict I) σ σ ?_ fun t x y ↦ ?_
    · have hw_a : Measurable fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) ↦
          w₁ (p.1.2, p.1.1) :=
        hw₁.1.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_fst))
      have hw_b : Measurable fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) ↦
          w₁ (p.2, p.1.1) :=
        hw₁.1.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      have hn : Measurable fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) ↦
          ‖p.1.2 - p.2‖ ^ 3 :=
        (((measurable_snd.comp measurable_fst).sub measurable_snd).norm).pow_const 3
      exact ENNReal.measurable_ofReal.comp (((hw_a.sub hw_b).pow_const 2).div hn)
    · simp only [Pi.add_apply]
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg ((w₁ (x, t) - w₁ (y, t)) - (w₂ (x, t) - w₂ (y, t)))])
        (pow_nonneg (norm_nonneg _) 3)
  have h3 : eTimeSlobodeckijH14Sq σ I (w₁ + w₂) ≤
      ENNReal.ofReal 2 * eTimeSlobodeckijH14Sq σ I w₁ +
        ENNReal.ofReal 2 * eTimeSlobodeckijH14Sq σ I w₂ := by
    rw [eTimeSlobodeckijH14Sq_def, eTimeSlobodeckijH14Sq_def, eTimeSlobodeckijH14Sq_def]
    refine triple_lintegral_add_le σ (volume.restrict I) (volume.restrict I) ?_ fun x t τ ↦ ?_
    · have hw_a : Measurable fun p : (EuclideanSpace ℝ (Fin 3) × ℝ) × ℝ ↦ w₁ (p.1.1, p.1.2) :=
        hw₁.1.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))
      have hw_b : Measurable fun p : (EuclideanSpace ℝ (Fin 3) × ℝ) × ℝ ↦ w₁ (p.1.1, p.2) :=
        hw₁.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have hn : Measurable fun p : (EuclideanSpace ℝ (Fin 3) × ℝ) × ℝ ↦
          |p.1.2 - p.2| ^ (3 / 2 : ℝ) :=
        (continuous_abs.measurable.comp
          ((measurable_snd.comp measurable_fst).sub measurable_snd)).pow_const (3 / 2 : ℝ)
      exact ENNReal.measurable_ofReal.comp (((hw_a.sub hw_b).pow_const 2).div hn)
    · simp only [Pi.add_apply]
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg ((w₁ (x, t) - w₁ (x, τ)) - (w₂ (x, t) - w₂ (x, τ)))])
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hlt1 := hw₁.2; have hlt2 := hw₂.2
  rw [eAnisotropicH1214NormSq_def] at hlt1 hlt2 ⊢
  refine lt_of_le_of_lt (add_le_add (add_le_add h1 h2) h3) ?_
  have hrw : ENNReal.ofReal 2 * eSpaceTimeL2NormSq σ I w₁ +
        ENNReal.ofReal 2 * eSpaceTimeL2NormSq σ I w₂ +
      (ENNReal.ofReal 2 * eSurfaceSlobodeckijH12Sq σ I w₁ +
        ENNReal.ofReal 2 * eSurfaceSlobodeckijH12Sq σ I w₂) +
      (ENNReal.ofReal 2 * eTimeSlobodeckijH14Sq σ I w₁ +
        ENNReal.ofReal 2 * eTimeSlobodeckijH14Sq σ I w₂) =
      ENNReal.ofReal 2 * ((eSpaceTimeL2NormSq σ I w₁ + eSurfaceSlobodeckijH12Sq σ I w₁ +
        eTimeSlobodeckijH14Sq σ I w₁) +
        (eSpaceTimeL2NormSq σ I w₂ + eSurfaceSlobodeckijH12Sq σ I w₂ +
          eTimeSlobodeckijH14Sq σ I w₂)) := by ring
  rw [hrw]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩)

private lemma abs_integral_mul_le_spaceTimeL2Norm {σ : Measure (EuclideanSpace ℝ (Fin 3))}
    {I : Set ℝ} {q w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hq : MemLp q 2 (σ.prod (volume.restrict I)))
    (hw : MemLp w 2 (σ.prod (volume.restrict I))) :
    |∫ z, q z * w z ∂(σ.prod (volume.restrict I))| ≤
      spaceTimeL2Norm σ I q * spaceTimeL2Norm σ I w := by
  let μ := σ.prod (volume.restrict I)
  let Q : Lp ℝ 2 μ := hq.toLp q
  let W : Lp ℝ 2 μ := hw.toLp w
  have hint_eq : ∫ z, q z * w z ∂μ = inner ℝ Q W := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hq.coeFn_toLp, hw.coeFn_toLp] with z hqz hwz
    simp [Q, W, hqz, hwz, mul_comm]
  have hnorm_Q : ‖Q‖ = spaceTimeL2Norm σ I q := by
    refine (sq_eq_sq₀ (norm_nonneg _) (spaceTimeL2Norm_nonneg σ I q)).mp ?_
    rw [spaceTimeL2Norm_sq_eq_integral hq, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hq.coeFn_toLp] with z hqz
    simp [Q, hqz, sq]
  have hnorm_W : ‖W‖ = spaceTimeL2Norm σ I w := by
    refine (sq_eq_sq₀ (norm_nonneg _) (spaceTimeL2Norm_nonneg σ I w)).mp ?_
    rw [spaceTimeL2Norm_sq_eq_integral hw, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with z hwz
    simp [W, hwz, sq]
  rw [hint_eq, ← hnorm_Q, ← hnorm_W]
  exact abs_real_inner_le_norm Q W

private lemma bddAbove_dualSet {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hq : MemLp q 2 (σ.prod (volume.restrict I))) :
    BddAbove ({0} ∪ {r : ℝ | ∃ w, MemAnisotropicH1214 σ I w ∧ 0 < anisotropicH1214Norm σ I w ∧
      r = |∫ z, q z * w z ∂(σ.prod (volume.restrict I))| / anisotropicH1214Norm σ I w}) := by
  refine ⟨spaceTimeL2Norm σ I q, ?_⟩
  rintro r (rfl | ⟨w, hw, hpos, rfl⟩)
  · exact spaceTimeL2Norm_nonneg σ I q
  · rw [div_le_iff₀ hpos]
    exact (abs_integral_mul_le_spaceTimeL2Norm hq (memLp_two_of_memAnisotropicH1214 hw)).trans
      (mul_le_mul_of_nonneg_left (spaceTimeL2Norm_le_anisotropicH1214Norm hw)
        (spaceTimeL2Norm_nonneg σ I q))

/-- **Duality pairing inequality** between `L^2` and `H^{1/2, 1/4}(Γ × I)`. -/
theorem abs_integral_mul_le_anisotropicHNeg12Neg14Norm {σ : Measure (EuclideanSpace ℝ (Fin 3))}
    {I : Set ℝ} {q w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hq : MemLp q 2 (σ.prod (volume.restrict I))) (hw : MemAnisotropicH1214 σ I w) :
    |∫ z, q z * w z ∂(σ.prod (volume.restrict I))| ≤
      anisotropicHNeg12Neg14Norm σ I q * anisotropicH1214Norm σ I w := by
  rcases eq_or_lt_of_le (anisotropicH1214Norm_nonneg σ I w) with hw0 | hw_pos
  · have hL2_0 : spaceTimeL2Norm σ I w = 0 :=
      le_antisymm ((spaceTimeL2Norm_le_anisotropicH1214Norm hw).trans_eq hw0.symm)
        (spaceTimeL2Norm_nonneg σ I w)
    have hcs := abs_integral_mul_le_spaceTimeL2Norm hq (memLp_two_of_memAnisotropicH1214 hw)
    rw [hL2_0, mul_zero] at hcs
    rw [← hw0, mul_zero]
    exact hcs
  · rw [← div_le_iff₀ hw_pos, anisotropicHNeg12Neg14Norm_def]
    exact le_csSup (bddAbove_dualSet hq) (Or.inr ⟨w, hw, hw_pos, rfl⟩)

/-- **Continuous embedding `L^2(Γ × I) ↪ H^{-1/2, -1/4}(Γ × I)`** with norm constant `1`. -/
theorem anisotropicHNeg12Neg14Norm_le_spaceTimeL2Norm {σ : Measure (EuclideanSpace ℝ (Fin 3))}
    {I : Set ℝ} {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hq : MemLp q 2 (σ.prod (volume.restrict I))) :
    anisotropicHNeg12Neg14Norm σ I q ≤ spaceTimeL2Norm σ I q := by
  rw [anisotropicHNeg12Neg14Norm_def]
  refine csSup_le (Set.union_nonempty.mpr (Or.inl (Set.singleton_nonempty 0))) ?_
  rintro r (rfl | ⟨w, hw, hpos, rfl⟩)
  · exact spaceTimeL2Norm_nonneg σ I q
  · rw [div_le_iff₀ hpos]
    exact (abs_integral_mul_le_spaceTimeL2Norm hq (memLp_two_of_memAnisotropicH1214 hw)).trans
      (mul_le_mul_of_nonneg_left (spaceTimeL2Norm_le_anisotropicH1214Norm hw)
        (spaceTimeL2Norm_nonneg σ I q))

/-- The dual norm of `0` vanishes. -/
@[simp]
theorem anisotropicHNeg12Neg14Norm_zero (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ) :
    anisotropicHNeg12Neg14Norm σ I 0 = 0 := by
  rw [anisotropicHNeg12Neg14Norm_def]
  have hset : ({0} ∪ {r : ℝ | ∃ w, MemAnisotropicH1214 σ I w ∧ 0 < anisotropicH1214Norm σ I w ∧
      r = |∫ z, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) z * w z ∂(σ.prod (volume.restrict I))| /
        anisotropicH1214Norm σ I w}) = {0} := by
    ext r; simp only [mem_union, mem_singleton_iff, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul,
      integral_zero, abs_zero, zero_div]
    exact ⟨fun h ↦ h.elim id fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ Or.inl hr⟩
  rw [hset, csSup_singleton]

/-- Absolute homogeneity of `anisotropicHNeg12Neg14Norm` on `L^2(σ × (volume.restrict I))`. -/
theorem anisotropicHNeg12Neg14Norm_smul {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    (c : ℝ) {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hq : MemLp q 2 (σ.prod (volume.restrict I))) :
    anisotropicHNeg12Neg14Norm σ I (c • q) = |c| * anisotropicHNeg12Neg14Norm σ I q := by
  by_cases hc : c = 0
  · subst hc; simp
  · have habs_pos : 0 < |c| := abs_pos.mpr hc
    have hle : ∀ (a : ℝ) {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        MemLp f 2 (σ.prod (volume.restrict I)) →
        anisotropicHNeg12Neg14Norm σ I (a • f) ≤ |a| * anisotropicHNeg12Neg14Norm σ I f := by
      intro a f hf
      rw [anisotropicHNeg12Neg14Norm_def]
      refine csSup_le (Set.union_nonempty.mpr (Or.inl (Set.singleton_nonempty 0))) ?_
      rintro r (rfl | ⟨w, hw, hpos, rfl⟩)
      · exact mul_nonneg (abs_nonneg a) (anisotropicHNeg12Neg14Norm_nonneg σ I f)
      · rw [div_le_iff₀ hpos]
        have hmul : (fun z ↦ (a • f) z * w z) = fun z ↦ a * (f z * w z) := by
          ext z; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hmul, integral_const_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_integral_mul_le_anisotropicHNeg12Neg14Norm hf hw)
          (abs_nonneg a)
    refine le_antisymm (hle c hq) ?_
    have hinv := hle c⁻¹ (hq.const_smul c)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    have hm := mul_le_mul_of_nonneg_left hinv habs_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul] at hm

/-- Negation invariance of `anisotropicHNeg12Neg14Norm`. -/
@[simp]
theorem anisotropicHNeg12Neg14Norm_neg (σ : Measure (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    anisotropicHNeg12Neg14Norm σ I (-q) = anisotropicHNeg12Neg14Norm σ I q := by
  rw [anisotropicHNeg12Neg14Norm_def, anisotropicHNeg12Neg14Norm_def]
  congr 2; ext r; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_mul, integral_neg, abs_neg]

/-- Subadditivity of `anisotropicHNeg12Neg14Norm` on `L^2(σ × (volume.restrict I))`. -/
theorem anisotropicHNeg12Neg14Norm_add_le {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    {q₁ q₂ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (σ.prod (volume.restrict I)))
    (hq₂ : MemLp q₂ 2 (σ.prod (volume.restrict I))) :
    anisotropicHNeg12Neg14Norm σ I (q₁ + q₂) ≤
      anisotropicHNeg12Neg14Norm σ I q₁ + anisotropicHNeg12Neg14Norm σ I q₂ := by
  rw [anisotropicHNeg12Neg14Norm_def]
  refine csSup_le (Set.union_nonempty.mpr (Or.inl (Set.singleton_nonempty 0))) ?_
  rintro r (rfl | ⟨w, hw, hpos, rfl⟩)
  · exact add_nonneg (anisotropicHNeg12Neg14Norm_nonneg σ I q₁)
      (anisotropicHNeg12Neg14Norm_nonneg σ I q₂)
  · rw [div_le_iff₀ hpos, add_mul]
    have hw2 := memLp_two_of_memAnisotropicH1214 hw
    have hi₁ : Integrable (fun z ↦ q₁ z * w z) (σ.prod (volume.restrict I)) :=
      hq₁.integrable_mul hw2
    have hi₂ : Integrable (fun z ↦ q₂ z * w z) (σ.prod (volume.restrict I)) :=
      hq₂.integrable_mul hw2
    have hadd_fn : (fun z ↦ (q₁ + q₂) z * w z) = fun z ↦ q₁ z * w z + q₂ z * w z := by
      ext z; simp [add_mul]
    rw [hadd_fn, integral_add hi₁ hi₂]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_integral_mul_le_anisotropicHNeg12Neg14Norm hq₁ hw)
        (abs_integral_mul_le_anisotropicHNeg12Neg14Norm hq₂ hw))

/-- Invariance of `anisotropicHNeg12Neg14Norm` under `(σ.prod (volume.restrict I))`-a.e. equality.
-/
theorem anisotropicHNeg12Neg14Norm_congr_ae {σ : Measure (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    {q₁ q₂ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (h : q₁ =ᵐ[σ.prod (volume.restrict I)] q₂) :
    anisotropicHNeg12Neg14Norm σ I q₁ = anisotropicHNeg12Neg14Norm σ I q₂ := by
  rw [anisotropicHNeg12Neg14Norm_def, anisotropicHNeg12Neg14Norm_def]
  congr 2; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hint : ∫ z, q₁ z * w z ∂(σ.prod (volume.restrict I)) =
      ∫ z, q₂ z * w z ∂(σ.prod (volume.restrict I)) :=
    integral_congr_ae (h.mono fun z hz ↦ by dsimp; rw [hz])
  rw [hint]

/-- Exact space-time `L^2` norm of a constant function on `σ × [0, T)` (`0 ≤ T`). -/
theorem spaceTimeL2Norm_const (σ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure σ]
    {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    spaceTimeL2Norm σ (Ico 0 T) (fun _ ↦ c) = |c| * Real.sqrt (σ.real univ * T) := by
  have hvol : (volume.restrict (Ico 0 T)) univ = ENNReal.ofReal T := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico, sub_zero]
  have hfin_I : IsFiniteMeasure (volume.restrict (Ico 0 T)) :=
    ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hreal : (σ.prod (volume.restrict (Ico 0 T))).real univ = σ.real univ * T := by
    rw [Measure.real, ← univ_prod_univ, Measure.prod_prod, hvol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hT, ← Measure.real]
  have hsq := spaceTimeL2Norm_sq_eq_integral
    (memLp_const c : MemLp (fun _ : EuclideanSpace ℝ (Fin 3) × ℝ ↦ c) 2
      (σ.prod (volume.restrict (Ico 0 T))))
  rw [integral_const, smul_eq_mul, hreal] at hsq
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (spaceTimeL2Norm_nonneg _ _ _), mul_comm,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs] at hsqrt

/-- Exact dual `H^{-1/2, -1/4}` norm of a constant function on `σ × [0, T)` (`0 ≤ T`), coinciding
with `spaceTimeL2Norm σ (Ico 0 T) (fun _ ↦ c)`. -/
theorem anisotropicHNeg12Neg14Norm_const (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure σ] {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    anisotropicHNeg12Neg14Norm σ (Ico 0 T) (fun _ ↦ c) =
      |c| * Real.sqrt (σ.real univ * T) := by
  have hvol : (volume.restrict (Ico 0 T)) univ = ENNReal.ofReal T := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico, sub_zero]
  have hfin_I : IsFiniteMeasure (volume.restrict (Ico 0 T)) :=
    ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hq : MemLp (fun _ : EuclideanSpace ℝ (Fin 3) × ℝ ↦ c) 2
      (σ.prod (volume.restrict (Ico 0 T))) := memLp_const c
  refine le_antisymm
    ((anisotropicHNeg12Neg14Norm_le_spaceTimeL2Norm hq).trans_eq (spaceTimeL2Norm_const σ hT c)) ?_
  rcases eq_or_lt_of_le (mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg (σ.real univ * T)))
    with hzero | hpos
  · rw [← hzero]; exact anisotropicHNeg12Neg14Norm_nonneg _ _ _
  · have hsqrt_pos : 0 < Real.sqrt (σ.real univ * T) :=
      pos_of_mul_pos_right hpos (abs_nonneg c)
    let w₀ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun _ ↦ 1
    have hw₀_surf : eSurfaceSlobodeckijH12Sq σ (Ico 0 T) w₀ = 0 := by
      simp [w₀, eSurfaceSlobodeckijH12Sq_def]
    have hw₀_time : eTimeSlobodeckijH14Sq σ (Ico 0 T) w₀ = 0 := by
      simp [w₀, eTimeSlobodeckijH14Sq_def]
    have hw₀_L2 : eSpaceTimeL2NormSq σ (Ico 0 T) w₀ = σ univ * ENNReal.ofReal T := by
      rw [eSpaceTimeL2NormSq_def]
      simp only [w₀, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul]
      rw [← univ_prod_univ, Measure.prod_prod, hvol]
    have hw₀_sq : eAnisotropicH1214NormSq σ (Ico 0 T) w₀ = σ univ * ENNReal.ofReal T := by
      rw [eAnisotropicH1214NormSq_def, hw₀_L2, hw₀_surf, hw₀_time, add_zero, add_zero]
    have hw₀_mem : MemAnisotropicH1214 σ (Ico 0 T) w₀ :=
      ⟨measurable_const, hw₀_sq ▸ ENNReal.mul_lt_top (measure_lt_top σ univ) ENNReal.ofReal_lt_top⟩
    have hw₀_norm : anisotropicH1214Norm σ (Ico 0 T) w₀ = Real.sqrt (σ.real univ * T) := by
      rw [anisotropicH1214Norm_def, hw₀_sq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT,
        ← Measure.real]
    have hpair : |∫ z, c * w₀ z ∂(σ.prod (volume.restrict (Ico 0 T)))| /
        anisotropicH1214Norm σ (Ico 0 T) w₀ = |c| * Real.sqrt (σ.real univ * T) := by
      have hreal : (σ.prod (volume.restrict (Ico 0 T))).real univ = σ.real univ * T := by
        rw [Measure.real, ← univ_prod_univ, Measure.prod_prod, hvol, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hT, ← Measure.real]
      simp only [w₀, mul_one, integral_const, smul_eq_mul, hreal, abs_mul,
        abs_of_nonneg (mul_nonneg measureReal_nonneg hT), hw₀_norm]
      rw [show σ.real univ * T * |c| / Real.sqrt (σ.real univ * T) =
        |c| * ((σ.real univ * T) / Real.sqrt (σ.real univ * T)) by ring, Real.div_sqrt]
    rw [← hpair, anisotropicHNeg12Neg14Norm_def]
    exact le_csSup (bddAbove_dualSet hq) (Or.inr ⟨w₀, hw₀_mem, hw₀_norm ▸ hsqrt_pos, rfl⟩)

/-- Exact dual `H^{-1/2, -1/4}` norm of the constant function `1` on
`unitCubeSurfaceTriangulation m hm × [0, 1)`, equal to `√6`. -/
@[simp, grind =]
theorem anisotropicHNeg12Neg14Norm_unitCubeSurfaceTriangulation_one (m : ℕ) (hm : 1 ≤ m) :
    anisotropicHNeg12Neg14Norm (unitCubeSurfaceTriangulation m hm).surfaceMeasure (Ico 0 1)
      (fun _ ↦ (1 : ℝ)) = Real.sqrt 6 := by
  rw [anisotropicHNeg12Neg14Norm_const _ zero_le_one 1,
    surfaceMeasure_real_univ_unitCubeSurfaceTriangulation m hm]
  simp

end AnisotropicSobolev

end BoundaryElement
end
