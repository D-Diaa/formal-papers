module

public import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Almgren--Garofalo--Lin Frequency Monotonicity

Proves `zero_on_ball_of_sphere_sq_eq_zero`, `frequency_mono_on_pos_sphere`,
`sphere_sq_growth_bound`, and `ball_sq_doubling_and_reverse_poincare` for $|\Delta u| \le M|u|$.
-/

open MeasureTheory Set Filter Topology Real InnerProductSpace Metric Gradient
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : TopologicalSpace.Opens (ℝ^[N]))

public section

private lemma memLp_two_ball_of_continuous {N : ℕ} {f : ℝ^[N] → ℝ} (hf : Continuous f) (r : ℝ) :
    MemLp f 2 ((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) r)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ^[N]) (max r 0)).exists_bound_of_continuousOn
    hf.continuousOn
  have : IsFiniteMeasure ((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound hf.aestronglyMeasurable (max C 0) ?_
  rw [ae_restrict_iff' measurableSet_ball]
  refine Eventually.of_forall fun x hx ↦ ?_
  have hmem : x ∈ closedBall (0 : ℝ^[N]) (max r 0) :=
    ball_subset_closedBall (Metric.ball_subset_ball (le_max_left r 0) hx)
  exact (hC x hmem).trans (le_max_left C 0)

private lemma integrableOn_u_mul_lap {N : ℕ} {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u) (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume) (r : ℝ) :
    IntegrableOn (fun x : ℝ^[N] ↦ u x * ∑ i : Fin N, g i i x) (ball (0 : ℝ^[N]) r) volume := by
  have h1 := memLp_two_ball_of_continuous hu.continuous r
  have h2 : MemLp (fun x ↦ ∑ i : Fin N, g i i x) 2
      ((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) r)) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hg_mem i i).mono_measure Measure.restrict_le_self
  exact h1.integrable_mul h2

private lemma integrableOn_sq_ball_of_continuous {N : ℕ} {f : ℝ^[N] → ℝ} (hf : Continuous f)
    (r : ℝ) : IntegrableOn (fun x : ℝ^[N] ↦ f x ^ 2) (ball (0 : ℝ^[N]) r) volume :=
  ((hf.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℝ^[N]) (max r 0))).mono_set
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left r 0)))

private lemma integrableOn_grad_sq_ball {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    IntegrableOn (fun x : ℝ^[N] ↦ ‖∇ u x‖ ^ 2) (ball (0 : ℝ^[N]) r) volume :=
  integrableOn_sq_ball_of_continuous (continuous_gradient_of_contDiff hu).norm r

private lemma integrable_sphere_of_continuous {N : ℕ} {f : sphere (0 : ℝ^[N]) 1 → ℝ}
    (hf : Continuous f) : Integrable f (volume : Measure ℝ^[N]).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma abs_integral_u_mul_lap_le {N : ℕ} {u : ℝ^[N] → ℝ}
    {g : Fin N → Fin N → ℝ^[N] → ℝ} (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    {R_max M r : ℝ}
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (hr_le : r ≤ R_max) :
    |∫ x in ball (0 : ℝ^[N]) r, u x * ∑ i : Fin N, g i i x| ≤
      M * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
  have hsub : ball (0 : ℝ^[N]) r ⊆ ball (0 : ℝ^[N]) R_max := Metric.ball_subset_ball hr_le
  have hlap_r : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) r)),
      |∑ i : Fin N, g i i x| ≤ M * |u x| :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hlap
  have hint1 := integrableOn_u_mul_lap hu hg_mem r
  have hint2 : IntegrableOn (fun x : ℝ^[N] ↦ M * u x ^ 2) (ball (0 : ℝ^[N]) r) volume :=
    (integrableOn_sq_ball_of_continuous hu.continuous r).const_mul M
  calc |∫ x in ball (0 : ℝ^[N]) r, u x * ∑ i : Fin N, g i i x|
      ≤ ∫ x in ball (0 : ℝ^[N]) r, |u x * ∑ i : Fin N, g i i x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in ball (0 : ℝ^[N]) r, M * u x ^ 2 := by
        refine integral_mono_ae hint1.abs hint2 (hlap_r.mono fun x hx ↦ ?_)
        dsimp only
        rw [abs_mul]
        calc |u x| * |∑ i : Fin N, g i i x|
            ≤ |u x| * (M * |u x|) := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
          _ = M * u x ^ 2 := by rw [← sq_abs (u x)]; ring
    _ = M * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := integral_const_mul M _

private lemma two_mul_rellich_err_le {N : ℕ} {u : ℝ^[N] → ℝ}
    {g : Fin N → Fin N → ℝ^[N] → ℝ} (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    {R_max M r : ℝ} (hM : 0 ≤ M)
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (hr_pos : 0 < r) (hr_le : r ≤ R_max) :
    2 * (∫ x in ball (0 : ℝ^[N]) r, ⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x) ≤
      M * (r ^ 2 * (∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2) +
        ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2) := by
  have hsub : ball (0 : ℝ^[N]) r ⊆ ball (0 : ℝ^[N]) R_max := Metric.ball_subset_ball hr_le
  have hlap_r : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) r)),
      |∑ i : Fin N, g i i x| ≤ M * |u x| :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hlap
  have hmem_r : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) r)),
      x ∈ ball (0 : ℝ^[N]) r := ae_restrict_mem measurableSet_ball
  have hgc := continuous_gradient_of_contDiff hu
  have hint_lhs : IntegrableOn (fun x : ℝ^[N] ↦ 2 * (⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x))
      (ball (0 : ℝ^[N]) r) volume := by
    have h1 := memLp_two_ball_of_continuous (by fun_prop : Continuous fun x : ℝ^[N] ↦
      2 * ⟪x, ∇ u x⟫_ℝ) r
    have h2 : MemLp (fun x ↦ ∑ i : Fin N, g i i x) 2
        ((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) r)) :=
      (memLp_finsetSum Finset.univ fun i _ ↦ hg_mem i i).mono_measure Measure.restrict_le_self
    exact (h1.integrable_mul h2).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint_i := integrableOn_grad_sq_ball hu r
  have hint_u := integrableOn_sq_ball_of_continuous hu.continuous r
  have hint_rhs : IntegrableOn (fun x : ℝ^[N] ↦ M * (r ^ 2 * ‖∇ u x‖ ^ 2 + u x ^ 2))
      (ball (0 : ℝ^[N]) r) volume :=
    ((hint_i.const_mul (r ^ 2)).add hint_u).const_mul M
  rw [← integral_const_mul]
  calc ∫ x in ball (0 : ℝ^[N]) r, 2 * (⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x)
      ≤ ∫ x in ball (0 : ℝ^[N]) r, M * (r ^ 2 * ‖∇ u x‖ ^ 2 + u x ^ 2) := by
        refine integral_mono_ae hint_lhs hint_rhs ((hlap_r.and hmem_r).mono fun x ⟨hx, hxm⟩ ↦ ?_)
        have hnormx : ‖x‖ ≤ r := (mem_ball_zero_iff.mp hxm).le
        have hcs : |⟪x, ∇ u x⟫_ℝ| ≤ r * ‖∇ u x‖ := by
          calc |⟪x, ∇ u x⟫_ℝ| = ‖⟪x, ∇ u x⟫_ℝ‖ := rfl
            _ ≤ ‖x‖ * ‖∇ u x‖ := norm_inner_le_norm x (∇ u x)
            _ ≤ r * ‖∇ u x‖ := mul_le_mul_of_nonneg_right hnormx (norm_nonneg _)
        have habs : 2 * (⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x) ≤
            2 * |⟪x, ∇ u x⟫_ℝ| * |∑ i : Fin N, g i i x| := by
          have h0 := le_abs_self (⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x)
          rw [abs_mul] at h0
          linarith
        have hstep : 2 * |⟪x, ∇ u x⟫_ℝ| * |∑ i : Fin N, g i i x| ≤
            M * (2 * (r * ‖∇ u x‖) * |u x|) := by
          have h1 : |⟪x, ∇ u x⟫_ℝ| * |∑ i : Fin N, g i i x| ≤
              (r * ‖∇ u x‖) * (M * |u x|) :=
            mul_le_mul hcs hx (abs_nonneg _) (mul_nonneg hr_pos.le (norm_nonneg _))
          linarith
        have hamgm : 2 * (r * ‖∇ u x‖) * |u x| ≤ r ^ 2 * ‖∇ u x‖ ^ 2 + u x ^ 2 := by
          have hsq : 0 ≤ (r * ‖∇ u x‖ - |u x|) ^ 2 := sq_nonneg _
          have habsq : |u x| ^ 2 = u x ^ 2 := sq_abs (u x)
          nlinarith
        exact habs.trans (hstep.trans (mul_le_mul_of_nonneg_left hamgm hM))
    _ = M * (r ^ 2 * (∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2) +
          ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2) := by
        rw [integral_const_mul, integral_add (hint_i.const_mul _) hint_u, integral_const_mul]

private lemma cauchy_schwarz_sphere {N : ℕ} {f g : sphere (0 : ℝ^[N]) 1 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ ω : sphere (0 : ℝ^[N]) 1, f ω * g ω ∂(volume : Measure ℝ^[N]).toSphere) ^ 2 ≤
      (∫ ω : sphere (0 : ℝ^[N]) 1, f ω ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) *
      (∫ ω : sphere (0 : ℝ^[N]) 1, g ω ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) := by
  set A := ∫ ω : sphere (0 : ℝ^[N]) 1, f ω ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
  set B := ∫ ω : sphere (0 : ℝ^[N]) 1, f ω * g ω ∂(volume : Measure ℝ^[N]).toSphere
  set C := ∫ ω : sphere (0 : ℝ^[N]) 1, g ω ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t ↦ by
    have h1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) (volume : Measure ℝ^[N]).toSphere :=
      (integrable_sphere_of_continuous (hf.pow 2)).const_mul (t ^ 2)
    have h2 : Integrable (fun ω ↦ (2 * t) * (f ω * g ω)) (volume : Measure ℝ^[N]).toSphere :=
      (integrable_sphere_of_continuous (hf.mul hg)).const_mul (2 * t)
    have h12 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 + (2 * t) * (f ω * g ω))
        (volume : Measure ℝ^[N]).toSphere := h1.add h2
    have h3 : Integrable (fun ω ↦ g ω ^ 2) (volume : Measure ℝ^[N]).toSphere :=
      integrable_sphere_of_continuous (hg.pow 2)
    have heq : A * t ^ 2 + 2 * B * t + C =
        ∫ ω : sphere (0 : ℝ^[N]) 1, (t * f ω + g ω) ^ 2
          ∂(volume : Measure ℝ^[N]).toSphere := by
      have hexp : (fun ω : sphere (0 : ℝ^[N]) 1 ↦ (t * f ω + g ω) ^ 2) =
          fun ω ↦ (t ^ 2 * f ω ^ 2 + (2 * t) * (f ω * g ω)) + g ω ^ 2 := funext fun ω ↦ by ring
      rw [hexp, integral_add h12 h3, integral_add h1 h2,
        integral_const_mul, integral_const_mul]
      dsimp only [A, B, C]; ring
    rw [heq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hgt; push Not at hgt
    rw [hA0, zero_mul] at hgt
    have hBne : B ≠ 0 := by intro hB0; rw [hB0] at hgt; linarith
    have hq := hquad (-(C + 1) / (2 * B))
    rw [hA0, zero_mul, zero_add] at hq
    have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hBne]
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma eq_zero_on_closedBall_of_integral_sq_eq_zero {N : ℕ} {u : ℝ^[N] → ℝ}
    (hu : Continuous u) {r : ℝ} (hr : 0 < r)
    (hz : ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 = 0) :
    ∀ x ∈ closedBall (0 : ℝ^[N]) r, u x = 0 := by
  have hball : ∀ x ∈ ball (0 : ℝ^[N]) r, u x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos : 0 < u x ^ 2 := sq_pos_of_ne_zero hne
    have hopen : IsOpen ({y : ℝ^[N] | u x ^ 2 / 2 < u y ^ 2} ∩ ball (0 : ℝ^[N]) r) :=
      (isOpen_lt continuous_const (hu.pow 2)).inter isOpen_ball
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen x
      ⟨show u x ^ 2 / 2 < u x ^ 2 by linarith, hx⟩
    have hvol_pos : 0 < (volume : Measure ℝ^[N]).real (ball x δ) :=
      ENNReal.toReal_pos (measure_ball_pos volume x hδ_pos).ne' measure_ball_lt_top.ne
    have hsub_r : ball x δ ⊆ ball (0 : ℝ^[N]) r := fun y hy ↦ (hδ_sub hy).2
    have hint_r := integrableOn_sq_ball_of_continuous hu r
    have hge : u x ^ 2 / 2 * (volume : Measure ℝ^[N]).real (ball x δ) ≤
        ∫ y in ball (0 : ℝ^[N]) r, u y ^ 2 := by
      calc u x ^ 2 / 2 * (volume : Measure ℝ^[N]).real (ball x δ)
          = ∫ _ in ball x δ, (u x ^ 2 / 2 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in ball x δ, u y ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const (by exact measure_ball_lt_top.ne))
              (hint_r.mono_set hsub_r) measurableSet_ball fun y hy ↦ (hδ_sub hy).1.le
        _ ≤ ∫ y in ball (0 : ℝ^[N]) r, u y ^ 2 :=
            setIntegral_mono_set hint_r (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall hsub_r)
    have hprod_pos : 0 < u x ^ 2 / 2 * (volume : Measure ℝ^[N]).real (ball x δ) :=
      mul_pos (by linarith) hvol_pos
    linarith
  have hclosed : IsClosed {x : ℝ^[N] | u x = 0} := isClosed_eq hu continuous_const
  have hcl : closedBall (0 : ℝ^[N]) r ⊆ {x : ℝ^[N] | u x = 0} := by
    rw [← closure_ball (0 : ℝ^[N]) hr.ne']
    exact closure_minimal hball hclosed
  exact fun x hx ↦ hcl hx

/-- If the spherical $L^2$-norm vanishes on a small sphere ($M r^2 \le 1/2$), then $u$ vanishes
identically on the closed ball $\overline{B}_r(0)$. -/
theorem zero_on_ball_of_sphere_sq_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    {R_max M r : ℝ}
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (hr_pos : 0 < r) (hr_le : r ≤ R_max) (hMr : M * r ^ 2 ≤ 1 / 2)
    (hH0 : ∫ ω : sphere (0 : ℝ^[N]) 1, u (r • ω.1) ^ 2
      ∂(volume : Measure ℝ^[N]).toSphere = 0) :
    ∀ x ∈ closedBall (0 : ℝ^[N]) r, u x = 0 := by
  have hN1 : 1 ≤ N := by omega
  have hgreen := green_ball_identity hN1 hu hg_mem hg_wd hr_pos
  have hf_cont : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦ u (r • ω.1)) := by fun_prop
  have hgc := continuous_gradient_of_contDiff hu
  have hg_cont : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦ ⟪∇ u (r • ω.1), ω.1⟫_ℝ) := by
    fun_prop
  have hcs := cauchy_schwarz_sphere hf_cont hg_cont
  rw [hH0, zero_mul] at hcs
  have hflux0 : ∫ ω : sphere (0 : ℝ^[N]) 1,
      u (r • ω.1) * ⟪∇ u (r • ω.1), ω.1⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere = 0 := by
    nlinarith [sq_nonneg (∫ ω : sphere (0 : ℝ^[N]) 1,
      u (r • ω.1) * ⟪∇ u (r • ω.1), ω.1⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere)]
  rw [hflux0, mul_zero] at hgreen
  have hJ := abs_integral_u_mul_lap_le hu hg_mem hlap hr_le
  have hI_le : ∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2 ≤
      M * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
    have hneg := neg_le_abs (∫ x in ball (0 : ℝ^[N]) r, u x * ∑ i : Fin N, g i i x)
    linarith
  have hpoinc := poincare_ball_ineq hN hu hr_pos
  rw [hH0, mul_zero, mul_zero, zero_add] at hpoinc
  have hU_nonneg : 0 ≤ ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hU_le : ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 ≤
      (1 / 2) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
    calc ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2
        ≤ r ^ 2 * ∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2 := hpoinc
      _ ≤ r ^ 2 * (M * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2) :=
          mul_le_mul_of_nonneg_left hI_le (sq_nonneg r)
      _ = (M * r ^ 2) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by ring
      _ ≤ (1 / 2) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 :=
          mul_le_mul_of_nonneg_right hMr hU_nonneg
  exact eq_zero_on_closedBall_of_integral_sq_eq_zero hu.continuous hr_pos (by linarith)

/-- Core algebraic bounds relating $U_2(t)$, $I(t)$, $H(t)$, and $S(t) = t D(t) + H(t)$
on a small ball where $M t^2 \le 1/2$. -/
private lemma energy_fundamental_bounds {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    {R_max M t : ℝ} (hM : 0 ≤ M)
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (ht_pos : 0 < t) (ht_le : t ≤ R_max) (hMt : M * t ^ 2 ≤ 1 / 2) :
    let U₂ := ∫ x in ball (0 : ℝ^[N]) t, u x ^ 2
    let I := ∫ x in ball (0 : ℝ^[N]) t, ‖∇ u x‖ ^ 2
    let J := ∫ x in ball (0 : ℝ^[N]) t, u x * ∑ i : Fin N, g i i x
    let H := t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
    let S := t * (I + J) + H
    U₂ ≤ 2 * t * S ∧ H + t * I ≤ 2 * S ∧ 0 ≤ S := by
  intro U₂ I J H S
  have hU_nn : 0 ≤ U₂ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hH_nn : 0 ≤ H := mul_nonneg (pow_nonneg ht_pos.le _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hpoinc : U₂ ≤ t * H + t ^ 2 * I := poincare_ball_ineq hN hu ht_pos
  have hJ : |J| ≤ M * U₂ := abs_integral_u_mul_lap_le hu hg_mem hlap ht_le
  have hnegJ : -J ≤ M * U₂ := (neg_le_abs J).trans hJ
  have hMt_nn : 0 ≤ M * t ^ 2 := mul_nonneg hM (sq_nonneg t)
  have hU_bound : U₂ ≤ 2 * t * S := by
    have h1 : t * (H + t * I) = t * S + t ^ 2 * (-J) := by dsimp only [S]; ring
    have h2 : t ^ 2 * (-J) ≤ (M * t ^ 2) * U₂ := by
      have hmul := mul_le_mul_of_nonneg_left hnegJ (sq_nonneg t)
      linarith
    have h3 : (M * t ^ 2) * U₂ ≤ (1 / 2) * U₂ := mul_le_mul_of_nonneg_right hMt hU_nn
    nlinarith
  have hHI_bound : H + t * I ≤ 2 * S := by
    have h1 : t * (-J) ≤ M * t * U₂ := by
      have hmul := mul_le_mul_of_nonneg_left hnegJ ht_pos.le
      linarith
    have h2 : M * t * U₂ ≤ (M * t ^ 2) * (H + t * I) := by
      have hmul := mul_le_mul_of_nonneg_left hpoinc (mul_nonneg hM ht_pos.le)
      linarith
    have h3 : (M * t ^ 2) * (H + t * I) ≤ (1 / 2) * (H + t * I) :=
      mul_le_mul_of_nonneg_right hMt (by nlinarith)
    have hS_eq : S = H + t * I - t * (-J) := by dsimp only [S]; ring
    linarith
  have hS_nn : 0 ≤ S := by nlinarith
  exact ⟨hU_bound, hHI_bound, hS_nn⟩

private lemma continuousOn_ball_energy {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦
      (∫ x in ball (0 : ℝ^[N]) t, ‖∇ u x‖ ^ 2) +
        (∫ x in ball (0 : ℝ^[N]) t, u x * ∑ i : Fin N, g i i x)) (Icc a b) := by
  have hF_cont : Continuous (fun x : ℝ^[N] ↦ u x • ∇ u x) :=
    hu.continuous.smul (continuous_gradient_of_contDiff hu)
  have hflux_cont := continuous_radial_flux hF_cont
  refine hflux_cont.continuousOn.congr fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  rw [green_ball_identity hN hu hg_mem hg_wd ht_pos]
  refine congrArg (t ^ (N - 1) * ·) (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
  dsimp only
  rw [real_inner_smul_left]

private lemma frequency_integrand_nonneg {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    {R_max M t : ℝ} (hM : 0 ≤ M)
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (ht_pos : 0 < t) (ht_one : t ≤ 1) (ht_R : t ≤ R_max) (hMt : M * t ^ 2 ≤ 1 / 2)
    (hω_lap : ∀ᵐ ω ∂(volume : Measure ℝ^[N]).toSphere,
      |∑ i : Fin N, g i i (t • ω.1)| ≤ M * |u (t • ω.1)|)
    (hHt_pos : 0 < t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) :
    let C_M : ℝ := (2 * (N : ℝ) + 2) * M
    let D : ℝ := (∫ x in ball (0 : ℝ^[N]) t, ‖∇ u x‖ ^ 2) +
      (∫ x in ball (0 : ℝ^[N]) t, u x * ∑ i : Fin N, g i i x)
    let H : ℝ := t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
    let I' : ℝ := t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, ‖∇ u (t • ω.1)‖ ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
    let j : ℝ := t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) * ∑ i : Fin N, g i i (t • ω.1)
        ∂(volume : Measure ℝ^[N]).toSphere
    0 ≤ Real.exp (C_M * t) / H ^ 2 * ((C_M * t + 2 - (N : ℝ)) * H - 2 * t * D) * D +
      Real.exp (C_M * t) * t / H * (I' + j) + C_M * Real.exp (C_M * t) := by
  intro C_M D H I' j
  have hN1 : 1 ≤ N := by omega
  set U₂ := ∫ x in ball (0 : ℝ^[N]) t, u x ^ 2
  set I_t := ∫ x in ball (0 : ℝ^[N]) t, ‖∇ u x‖ ^ 2
  set J_t := ∫ x in ball (0 : ℝ^[N]) t, u x * ∑ i : Fin N, g i i x
  set K_t := t ^ (N - 1) *
    ∫ ω : sphere (0 : ℝ^[N]) 1, ⟪∇ u (t • ω.1), ω.1⟫_ℝ ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
  set R_t := ∫ x in ball (0 : ℝ^[N]) t, ⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x
  set S_t := t * D + H
  have ⟨hU_le, hHI_le, hS_nn⟩ :=
    energy_fundamental_bounds hN hu hg_mem hM hlap ht_pos ht_R hMt
  have hI_nn : 0 ≤ I_t := setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hH_le_2S : H ≤ 2 * S_t := by
    have htI_nn : 0 ≤ t * I_t := mul_nonneg ht_pos.le hI_nn
    linarith [hHI_le, htI_nn]
  have htI_le_2S : t * I_t ≤ 2 * S_t := by linarith [hHI_le, hHt_pos]
  have hCS : D ^ 2 ≤ H * K_t := by
    have hgc := continuous_gradient_of_contDiff hu
    have hf1 : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦ u (t • ω.1)) := by fun_prop
    have hf2 : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦ ⟪∇ u (t • ω.1), ω.1⟫_ℝ) := by
      fun_prop
    have hcs0 := cauchy_schwarz_sphere hf1 hf2
    have hgr := green_ball_identity hN1 hu hg_mem hg_wd ht_pos
    have hmul := mul_le_mul_of_nonneg_left hcs0 (sq_nonneg (t ^ (N - 1)))
    have heqL : (t ^ (N - 1)) ^ 2 *
        (∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) * ⟪∇ u (t • ω.1), ω.1⟫_ℝ
          ∂(volume : Measure ℝ^[N]).toSphere) ^ 2 = D ^ 2 := by
      dsimp only [D]; rw [hgr]; ring
    have heqR : (t ^ (N - 1)) ^ 2 *
        ((∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) *
        (∫ ω : sphere (0 : ℝ^[N]) 1, ⟪∇ u (t • ω.1), ω.1⟫_ℝ ^ 2
          ∂(volume : Measure ℝ^[N]).toSphere)) = H * K_t := by
      dsimp only [H, K_t]; ring
    linarith [hmul, heqL, heqR]
  have hrell := rellich_ball_identity hN1 hu hg_mem hg_wd hg_symm ht_pos
  have hJ_le : J_t ≤ M * U₂ := (le_abs_self J_t).trans
    (abs_integral_u_mul_lap_le hu hg_mem hlap ht_R)
  have hU_le_2S : U₂ ≤ 2 * S_t := by
    have h1 : 2 * t * S_t ≤ 2 * S_t := by
      have h2 := mul_le_mul_of_nonneg_right ht_one hS_nn
      linarith
    exact hU_le.trans h1
  have herr1 : ((N : ℝ) - 2) * J_t ≤ 2 * ((N : ℝ) - 2) * M * S_t := by
    have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hMU : M * U₂ ≤ 2 * M * S_t := by
      have h := mul_le_mul_of_nonneg_left hU_le_2S hM
      linarith
    have h1 := mul_le_mul_of_nonneg_left (hJ_le.trans hMU) hN2
    linarith
  have herr2 : 2 * R_t ≤ 4 * M * S_t := by
    have hR := two_mul_rellich_err_le hu hg_mem hM hlap ht_pos ht_R
    have ht2I : t ^ 2 * I_t ≤ 2 * S_t := by
      have h1 : t ^ 2 * I_t = t * (t * I_t) := by ring
      have h2 : t * (t * I_t) ≤ 1 * (2 * S_t) :=
        mul_le_mul ht_one htI_le_2S (mul_nonneg ht_pos.le hI_nn) zero_le_one
      linarith
    have hsum : t ^ 2 * I_t + U₂ ≤ 4 * S_t := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hM
    linarith
  have herr3 : -t * j ≤ 2 * M * S_t := by
    set sf : sphere (0 : ℝ^[N]) 1 → ℝ := fun ω ↦ u (t • ω.1) * ∑ i : Fin N, g i i (t • ω.1)
    have hneg_int : -(∫ ω : sphere (0 : ℝ^[N]) 1, sf ω ∂(volume : Measure ℝ^[N]).toSphere) ≤
        M * ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere := by
      by_cases hsf : Integrable sf (volume : Measure ℝ^[N]).toSphere
      · have hdom : Integrable (fun ω : sphere (0 : ℝ^[N]) 1 ↦ M * u (t • ω.1) ^ 2)
            (volume : Measure ℝ^[N]).toSphere :=
          integrable_sphere_of_continuous (by fun_prop)
        have hmono : ∫ ω : sphere (0 : ℝ^[N]) 1, (-sf ω) ∂(volume : Measure ℝ^[N]).toSphere ≤
            ∫ ω : sphere (0 : ℝ^[N]) 1, M * u (t • ω.1) ^ 2
              ∂(volume : Measure ℝ^[N]).toSphere := by
          refine integral_mono_ae hsf.neg hdom (hω_lap.mono fun ω hω ↦ ?_)
          dsimp only [sf]
          have h1 : -(u (t • ω.1) * ∑ i : Fin N, g i i (t • ω.1)) ≤
              |u (t • ω.1)| * |∑ i : Fin N, g i i (t • ω.1)| := by
            have h0 := neg_le_abs (u (t • ω.1) * ∑ i : Fin N, g i i (t • ω.1))
            rwa [abs_mul] at h0
          have h2 : |u (t • ω.1)| * |∑ i : Fin N, g i i (t • ω.1)| ≤
              |u (t • ω.1)| * (M * |u (t • ω.1)|) :=
            mul_le_mul_of_nonneg_left hω (abs_nonneg _)
          have h3 : |u (t • ω.1)| * (M * |u (t • ω.1)|) = M * u (t • ω.1) ^ 2 := by
            rw [← sq_abs (u (t • ω.1))]; ring
          linarith
        rwa [integral_neg, integral_const_mul] at hmono
      · rw [integral_undef hsf, neg_zero]
        exact mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
    have hneg_j : -j ≤ M * H := by
      have hmul := mul_le_mul_of_nonneg_left hneg_int (pow_nonneg ht_pos.le (N - 1))
      dsimp only [j, H]; linarith
    have h1 : -t * j ≤ t * (M * H) := by
      have hmul := mul_le_mul_of_nonneg_left hneg_j ht_pos.le
      linarith
    have h2 : t * (M * H) ≤ 1 * (M * (2 * S_t)) :=
      mul_le_mul ht_one (mul_le_mul_of_nonneg_left hH_le_2S hM)
        (mul_nonneg hM hHt_pos.le) zero_le_one
    linarith
  have hmain : 0 ≤ C_M * S_t - ((N : ℝ) - 2) * J_t - 2 * R_t + t * j := by
    dsimp only [C_M]; linarith
  have hnum_nn : 0 ≤ 2 * t * (H * K_t - D ^ 2) +
      H * (C_M * S_t - ((N : ℝ) - 2) * J_t - 2 * R_t + t * j) := by
    have h1 : 0 ≤ 2 * t * (H * K_t - D ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ H * (C_M * S_t - ((N : ℝ) - 2) * J_t - 2 * R_t + t * j) :=
      mul_nonneg hHt_pos.le hmain
    linarith
  have hG_eq : Real.exp (C_M * t) / H ^ 2 * ((C_M * t + 2 - (N : ℝ)) * H - 2 * t * D) * D +
      Real.exp (C_M * t) * t / H * (I' + j) + C_M * Real.exp (C_M * t) =
      Real.exp (C_M * t) / H ^ 2 *
        (2 * t * (H * K_t - D ^ 2) +
          H * (C_M * S_t - ((N : ℝ) - 2) * J_t - 2 * R_t + t * j)) := by
    have htI' : t * I' = ((N : ℝ) - 2) * I_t + 2 * t * K_t - 2 * R_t := hrell
    have hDIJ : D = I_t + J_t := rfl
    have hSdef : S_t = t * D + H := rfl
    have hnum_eq : ((C_M * t + 2 - (N : ℝ)) * H - 2 * t * D) * D +
        H * (t * I' + t * j) + C_M * H ^ 2 =
        2 * t * (H * K_t - D ^ 2) +
          H * (C_M * S_t - ((N : ℝ) - 2) * J_t - 2 * R_t + t * j) := by
      rw [htI', hSdef, hDIJ]; ring
    have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hHt_pos.ne'
    have hfac : Real.exp (C_M * t) / H ^ 2 * ((C_M * t + 2 - (N : ℝ)) * H - 2 * t * D) * D +
        Real.exp (C_M * t) * t / H * (I' + j) + C_M * Real.exp (C_M * t) =
        Real.exp (C_M * t) / H ^ 2 *
          (((C_M * t + 2 - (N : ℝ)) * H - 2 * t * D) * D +
            H * (t * I' + t * j) + C_M * H ^ 2) := by
      have h1 : H ^ 2 * H⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hHt_pos.ne', one_pow]
      field_simp [hHt_pos.ne', hH2]
      linear_combination -C_M * h1
    rw [hfac, hnum_eq]
  rw [hG_eq]
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) hnum_nn

/-- Monotonicity of the modified frequency $F(t) = e^{(2N+2)Mt}(tD(t)/H(t) + 1)$ where $H > 0$. -/
theorem frequency_mono_on_pos_sphere {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    {R_max M r₀ a b : ℝ} (hM : 0 ≤ M)
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (hr₀_one : r₀ ≤ 1) (hr₀_R : r₀ ≤ R_max) (hMr₀ : M * r₀ ^ 2 ≤ 1 / 2)
    (ha_pos : 0 < a) (hab : a ≤ b) (hb_le : b ≤ r₀)
    (hH_pos : ∀ t ∈ Icc a b, 0 < t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) :
    let C_M : ℝ := (2 * (N : ℝ) + 2) * M
    let D : ℝ → ℝ := fun t ↦ (∫ x in ball (0 : ℝ^[N]) t, ‖∇ u x‖ ^ 2) +
      (∫ x in ball (0 : ℝ^[N]) t, u x * ∑ i : Fin N, g i i x)
    let H : ℝ → ℝ := fun t ↦ t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
    Real.exp (C_M * a) * (a * D a / H a + 1) ≤
      Real.exp (C_M * b) * (b * D b / H b + 1) := by
  intro C_M D H
  have hN1 : 1 ≤ N := by omega
  have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  set I' : ℝ → ℝ := fun t ↦ t ^ (N - 1) *
    ∫ ω : sphere (0 : ℝ^[N]) 1, ‖∇ u (t • ω.1)‖ ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
  set j : ℝ → ℝ := fun t ↦ t ^ (N - 1) *
    ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) * ∑ i : Fin N, g i i (t • ω.1)
      ∂(volume : Measure ℝ^[N]).toSphere
  set Φ : ℝ → ℝ := fun t ↦ Real.exp (C_M * t) * t / H t
  set Φ' : ℝ → ℝ := fun t ↦
    Real.exp (C_M * t) / H t ^ 2 * ((C_M * t + 2 - (N : ℝ)) * H t - 2 * t * D t)
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (C_M * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hH_cont : Continuous H :=
    (continuous_pow (N - 1)).mul (continuous_sphere_integral_of_continuous (hu.continuous.pow 2))
  have hD_cont : ContinuousOn D (Icc a b) :=
    continuousOn_ball_energy hN1 hu hg_mem hg_wd ha_pos
  have hΦ_cont : ContinuousOn Φ (Icc a b) :=
    (hexp_cont.mul continuous_id).continuousOn.div hH_cont.continuousOn
      (fun t ht ↦ (hH_pos t ht).ne')
  have hΦ'_cont : ContinuousOn Φ' (Icc a b) := by
    have hden : ContinuousOn (fun t ↦ H t ^ 2) (Icc a b) := (hH_cont.pow 2).continuousOn
    have hfac : ContinuousOn (fun t ↦ (C_M * t + 2 - (N : ℝ)) * H t - 2 * t * D t) (Icc a b) := by
      have h1 : ContinuousOn (fun t ↦ (C_M * t + 2 - (N : ℝ)) * H t) (Icc a b) :=
        (((continuous_const.mul continuous_id).add continuous_const).sub continuous_const).mul
          hH_cont |>.continuousOn
      have h2 : ContinuousOn (fun t ↦ 2 * t * D t) (Icc a b) :=
        (continuous_const.mul continuous_id).continuousOn.mul hD_cont
      exact h1.sub h2
    exact (hexp_cont.continuousOn.div hden (fun t ht ↦ pow_ne_zero 2 (hH_pos t ht).ne')).mul hfac
  have hΦ_deriv : ∀ t ∈ Icc a b, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hHt_pos : 0 < H t := hH_pos t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (C_M * s)) (Real.exp (C_M * t) * C_M) t := by
      have hlin : HasDerivAt (fun s ↦ C_M * s) C_M t := by
        simpa using (hasDerivAt_id t).const_mul C_M
      exact hlin.exp
    have hnum : HasDerivAt (fun s ↦ Real.exp (C_M * s) * s)
        (Real.exp (C_M * t) * (C_M * t + 1)) t := by
      refine (hexp.mul (hasDerivAt_id t)).congr_deriv ?_
      simp only [id_eq]; ring
    have hH_d := hasDerivAt_weighted_sphere_sq_integral hN1 hu hg_mem hg_wd ht_pos
    refine (HasDerivAt.div hnum hH_d hHt_pos.ne').congr_deriv ?_
    dsimp only [Φ', H, D]
    rw [hN_cast]
    field_simp [ht_pos.ne', hHt_pos.ne']
    ring
  have hI'_int : IntervalIntegrable I' volume a b := by
    have hioo := integrableOn_polar_Ioo hN1 (integrableOn_grad_sq_ball hu b)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hioo.mono_set (fun t ht ↦ ⟨lt_of_lt_of_le ha_pos ht.1.le, ht.2⟩)
  have hj_int : IntervalIntegrable j volume a b := by
    have hioo := integrableOn_polar_Ioo hN1 (integrableOn_u_mul_lap hu hg_mem b)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hioo.mono_set (fun t ht ↦ ⟨lt_of_lt_of_le ha_pos ht.1.le, ht.2⟩)
  have hf_int : IntervalIntegrable (fun t ↦ I' t + j t) volume a b := hI'_int.add hj_int
  have hD_prim : ∀ t ∈ Icc a b, D t - D a = ∫ s in a..t, (I' s + j s) := fun t ht ↦ by
    have hI_sub := setIntegral_ball_sub_eq_intervalIntegral hN1 ha_pos.le ht.1
      (integrableOn_grad_sq_ball hu t)
    have hJ_sub := setIntegral_ball_sub_eq_intervalIntegral hN1 ha_pos.le ht.1
      (integrableOn_u_mul_lap hu hg_mem t)
    have hI'_t : IntervalIntegrable I' volume a t :=
      hI'_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht))
    have hj_t : IntervalIntegrable j volume a t :=
      hj_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht))
    rw [intervalIntegral.integral_add hI'_t hj_t]
    dsimp only [D, I', j]
    linarith
  have hibp := integral_deriv_mul_primitive_eq_sub_of_le hab hΦ_deriv hΦ'_cont hf_int
  have hibp' : ∫ t in a..b, Φ' t * (D t - D a) =
      Φ b * (D b - D a) - ∫ t in a..b, Φ t * (I' t + j t) := by
    rw [hD_prim b (right_mem_Icc.mpr hab), ← hibp]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    rw [hD_prim t ht]
  have hftc_Φ : ∫ t in a..b, Φ' t * D a = (Φ b - Φ a) * D a := by
    rw [intervalIntegral.integral_mul_const]
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hΦ_deriv t (by rwa [uIcc_of_le hab] at ht))
      (hΦ'_cont.intervalIntegrable_of_Icc hab)
    rw [h1]
  have hcexp_cont : Continuous (fun t : ℝ ↦ C_M * Real.exp (C_M * t)) :=
    continuous_const.mul hexp_cont
  have hftc_exp : ∫ t in a..b, C_M * Real.exp (C_M * t) =
      Real.exp (C_M * b) - Real.exp (C_M * a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (C_M * s))
      (fun t _ ↦ ?_) (hcexp_cont.intervalIntegrable a b)
    have hlin : HasDerivAt (fun s ↦ C_M * s) C_M t := by
      simpa using (hasDerivAt_id t).const_mul C_M
    exact hlin.exp.congr_deriv (by ring)
  set G : ℝ → ℝ := fun t ↦ Φ' t * D t + Φ t * (I' t + j t) + C_M * Real.exp (C_M * t)
  have hdiff_eq : Real.exp (C_M * b) * (b * D b / H b + 1) -
      Real.exp (C_M * a) * (a * D a / H a + 1) = ∫ t in a..b, G t := by
    have hF_rw : ∀ t : ℝ, Real.exp (C_M * t) * (t * D t / H t + 1) =
        Φ t * D t + Real.exp (C_M * t) := fun t ↦ by dsimp only [Φ]; ring
    rw [hF_rw b, hF_rw a]
    have hi1 : IntervalIntegrable (fun t ↦ Φ' t * (D t - D a)) volume a b :=
      (hΦ'_cont.mul (hD_cont.sub continuousOn_const)).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun t ↦ Φ' t * D a) volume a b :=
      (hΦ'_cont.mul continuousOn_const).intervalIntegrable_of_Icc hab
    have hi3 : IntervalIntegrable (fun t ↦ Φ t * (I' t + j t)) volume a b :=
      hf_int.continuousOn_mul (by rwa [uIcc_of_le hab])
    have hi4 : IntervalIntegrable (fun t ↦ C_M * Real.exp (C_M * t)) volume a b :=
      hcexp_cont.intervalIntegrable a b
    have hcomb : (∫ t in a..b, Φ' t * (D t - D a)) + (∫ t in a..b, Φ' t * D a) +
        (∫ t in a..b, Φ t * (I' t + j t)) + (∫ t in a..b, C_M * Real.exp (C_M * t)) =
        ∫ t in a..b, G t := by
      rw [← intervalIntegral.integral_add hi1 hi2,
        ← intervalIntegral.integral_add (hi1.add hi2) hi3,
        ← intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [G]; ring
    linarith
  have hae_sphere : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ∀ᵐ ω ∂(volume : Measure ℝ^[N]).toSphere,
        |∑ i : Fin N, g i i (t • ω.1)| ≤ M * |u (t • ω.1)| := by
    have hsub : Ioo a b ⊆ Ioo (0 : ℝ) R_max := fun t ht ↦
      ⟨lt_of_lt_of_le ha_pos ht.1.le, lt_of_lt_of_le ht.2 (hb_le.trans hr₀_R)⟩
    exact ae_mono (Measure.restrict_mono hsub le_rfl) (ae_polar_of_ae_ball hN1 hlap)
  have hmem_ioo : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), t ∈ Ioo a b :=
    ae_restrict_mem measurableSet_Ioo
  have hG_nonneg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), 0 ≤ G t := by
    refine (hae_sphere.and hmem_ioo).mono fun t ⟨hω_lap, ht_ioo⟩ ↦ ?_
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht_ioo
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht_icc.1
    have ht_r0 : t ≤ r₀ := ht_icc.2.trans hb_le
    have hMt : M * t ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) ht_r0) hM).trans hMr₀
    exact frequency_integrand_nonneg hN hu hg_mem hg_wd hg_symm hM hlap
      ht_pos (ht_r0.trans hr₀_one) (ht_r0.trans hr₀_R) hMt hω_lap (hH_pos t ht_icc)
  have hint_nn : 0 ≤ ∫ t in a..b, G t := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_nonneg_of_ae hG_nonneg
  linarith

/-- Polynomial growth bound for the spherical $L^2$-norms $h(r)$ and $H(r) = r^{N-1} h(r)$
on any interval $(a_0, r_0]$ where $H > 0$. -/
theorem sphere_sq_growth_bound {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    {R_max M r₀ a₀ : ℝ} (hM : 0 ≤ M)
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (hr₀_one : r₀ ≤ 1) (hr₀_R : r₀ ≤ R_max) (hMr₀ : M * r₀ ^ 2 ≤ 1 / 2)
    (ha₀_nn : 0 ≤ a₀) (ha₀_lt : a₀ < r₀)
    (hH_pos : ∀ t ∈ Ioc a₀ r₀, 0 < t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) :
    let C_M : ℝ := (2 * (N : ℝ) + 2) * M
    let D : ℝ → ℝ := fun t ↦ (∫ x in ball (0 : ℝ^[N]) t, ‖∇ u x‖ ^ 2) +
      (∫ x in ball (0 : ℝ^[N]) t, u x * ∑ i : Fin N, g i i x)
    let h : ℝ → ℝ := fun t ↦
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
    let H : ℝ → ℝ := fun t ↦ t ^ (N - 1) * h t
    let K : ℝ := Real.exp (C_M * r₀) * (r₀ * D r₀ / H r₀ + 1)
    0 < K ∧
    (∀ r s : ℝ, a₀ < r → r ≤ s → s ≤ r₀ →
      h s ≤ (s / r) ^ (2 * K) * h r ∧
      H s ≤ (s / r) ^ (N - 1) * (s / r) ^ (2 * K) * H r) := by
  intro C_M D h H K
  have hN1 : 1 ≤ N := by omega
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt ha₀_nn ha₀_lt
  have hH_r0 : 0 < H r₀ := hH_pos r₀ ⟨ha₀_lt, le_rfl⟩
  have hK_pos : 0 < K := by
    have ⟨_, hHI, _⟩ := energy_fundamental_bounds hN hu hg_mem hM hlap hr₀_pos hr₀_R hMr₀
    have hI_nn : 0 ≤ ∫ x in ball (0 : ℝ^[N]) r₀, ‖∇ u x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hS_pos : 0 < r₀ * D r₀ + H r₀ := by nlinarith
    have hfrac_pos : 0 < r₀ * D r₀ / H r₀ + 1 := by
      have heq : r₀ * D r₀ / H r₀ + 1 = (r₀ * D r₀ + H r₀) / H r₀ := by
        field_simp [hH_r0.ne']
      rw [heq]
      exact div_pos hS_pos hH_r0
    exact mul_pos (Real.exp_pos _) hfrac_pos
  refine ⟨hK_pos, fun r s hr_gt hrs hs_le ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_le_of_lt ha₀_nn hr_gt
  have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hrs
  set φ : ℝ → ℝ := fun t ↦ t ^ (-2 * K) * h t
  have hφ_deriv : ∀ t ∈ Icc r s, HasDerivAt φ
      ((-2 * K) * t ^ (-2 * K - 1) * h t +
        t ^ (-2 * K) * (2 * ∫ ω : sphere (0 : ℝ^[N]) 1,
          u (t • ω.1) * ⟪∇ u (t • ω.1), ω.1⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hr_pos ht.1
    have h1 := Real.hasDerivAt_rpow_const (p := -2 * K) (Or.inl ht_pos.ne')
    have h2 := hasDerivAt_sphere_sq_integral hu t
    exact h1.mul h2
  have hφ_cont : ContinuousOn φ (Icc r s) := fun t ht ↦
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Icc r s)) := fun t ht ↦
    (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hφ_nonpos : ∀ t ∈ interior (Icc r s), deriv φ t ≤ 0 := fun t ht ↦ by
    have ht_icc : t ∈ Icc r s := interior_subset ht
    have ht_pos : 0 < t := lt_of_lt_of_le hr_pos ht_icc.1
    have ht_ioc : t ∈ Ioc a₀ r₀ := ⟨lt_of_lt_of_le hr_gt ht_icc.1, ht_icc.2.trans hs_le⟩
    have hHt_pos : 0 < H t := hH_pos t ht_ioc
    rw [(hφ_deriv t ht_icc).deriv]
    have hmono := frequency_mono_on_pos_sphere hN hu hg_mem hg_wd hg_symm hM hlap
      hr₀_one hr₀_R hMr₀ ht_pos (ht_icc.2.trans hs_le) le_rfl
      (fun τ hτ ↦ hH_pos τ ⟨lt_of_lt_of_le ht_ioc.1 hτ.1, hτ.2⟩)
    have ⟨_, hHI_t, _⟩ := energy_fundamental_bounds hN hu hg_mem hM hlap ht_pos
      ((ht_icc.2.trans hs_le).trans hr₀_R)
      ((mul_le_mul_of_nonneg_left (by nlinarith [ht_icc.2.trans hs_le]) hM).trans hMr₀)
    have hI_t_nn : 0 ≤ ∫ x in ball (0 : ℝ^[N]) t, ‖∇ u x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hN_nn : 0 ≤ t * D t / H t + 1 := by
      have heq : t * D t / H t + 1 = (t * D t + H t) / H t := by field_simp [hHt_pos.ne']
      rw [heq]; exact div_nonneg (by nlinarith) hHt_pos.le
    have hexp_ge : 1 ≤ Real.exp (C_M * t) := Real.one_le_exp (by
      have hCM : 0 ≤ C_M := by dsimp only [C_M]; positivity
      exact mul_nonneg hCM ht_pos.le)
    have hN_le_K : t * D t / H t ≤ K := by nlinarith
    have htD_le : t * D t ≤ K * H t := (div_le_iff₀ hHt_pos).mp hN_le_K
    have hgreen := green_ball_identity hN1 hu hg_mem hg_wd ht_pos
    have hpow_pos : 0 < t ^ (N - 1) := pow_pos ht_pos (N - 1)
    have hth'_le : t * (2 * ∫ ω : sphere (0 : ℝ^[N]) 1,
        u (t • ω.1) * ⟪∇ u (t • ω.1), ω.1⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere) ≤
        2 * K * h t := by
      have hmul : t ^ (N - 1) * (t * (2 * ∫ ω : sphere (0 : ℝ^[N]) 1,
          u (t • ω.1) * ⟪∇ u (t • ω.1), ω.1⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere)) ≤
          t ^ (N - 1) * (2 * K * h t) := by
        have hL : t ^ (N - 1) * (t * (2 * ∫ ω : sphere (0 : ℝ^[N]) 1,
            u (t • ω.1) * ⟪∇ u (t • ω.1), ω.1⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere)) =
            2 * (t * D t) := by dsimp only [D]; rw [hgreen]; ring
        have hR : t ^ (N - 1) * (2 * K * h t) = 2 * (K * H t) := by dsimp only [H]; ring
        linarith
      exact le_of_mul_le_mul_left hmul hpow_pos
    have hrpow : t ^ (-2 * K) = t ^ (-2 * K - 1) * t := by
      rw [← Real.rpow_add_one ht_pos.ne']
      congr 1; ring
    rw [hrpow]
    have hfac : (-2 * K) * t ^ (-2 * K - 1) * h t +
        t ^ (-2 * K - 1) * t * (2 * ∫ ω : sphere (0 : ℝ^[N]) 1,
          u (t • ω.1) * ⟪∇ u (t • ω.1), ω.1⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere) =
        t ^ (-2 * K - 1) * (t * (2 * ∫ ω : sphere (0 : ℝ^[N]) 1,
          u (t • ω.1) * ⟪∇ u (t • ω.1), ω.1⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere) -
          2 * K * h t) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht_pos _).le (by linarith)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc r s) hφ_cont hφ_diff hφ_nonpos
  have hφ_le : φ s ≤ φ r := hanti (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs) hrs
  have hs_rpow : s ^ (2 * K) * s ^ (-2 * K) = 1 := by
    rw [← Real.rpow_add hs_pos]; norm_num
  have hr_rpow : s ^ (2 * K) * r ^ (-2 * K) = (s / r) ^ (2 * K) := by
    rw [show (-2 : ℝ) * K = -(2 * K) by ring, Real.rpow_neg hr_pos.le,
      ← div_eq_mul_inv, Real.div_rpow hs_pos.le hr_pos.le]
  have hh_bound : h s ≤ (s / r) ^ (2 * K) * h r := by
    have hmul := mul_le_mul_of_nonneg_left hφ_le (Real.rpow_pos_of_pos hs_pos (2 * K)).le
    dsimp only [φ] at hmul
    calc h s = (s ^ (2 * K) * s ^ (-2 * K)) * h s := by rw [hs_rpow, one_mul]
      _ = s ^ (2 * K) * (s ^ (-2 * K) * h s) := by ring
      _ ≤ s ^ (2 * K) * (r ^ (-2 * K) * h r) := hmul
      _ = (s ^ (2 * K) * r ^ (-2 * K)) * h r := by ring
      _ = (s / r) ^ (2 * K) * h r := by rw [hr_rpow]
  have hH_bound : H s ≤ (s / r) ^ (N - 1) * (s / r) ^ (2 * K) * H r := by
    have hmul := mul_le_mul_of_nonneg_left hh_bound (pow_nonneg hs_pos.le (N - 1))
    have hpow_eq : s ^ (N - 1) = (s / r) ^ (N - 1) * r ^ (N - 1) := by
      rw [div_pow]; field_simp [hr_pos.ne']
    dsimp only [H]
    calc s ^ (N - 1) * h s
        ≤ s ^ (N - 1) * ((s / r) ^ (2 * K) * h r) := hmul
      _ = (s / r) ^ (N - 1) * (s / r) ^ (2 * K) * (r ^ (N - 1) * h r) := by
          rw [hpow_eq]; ring
  exact ⟨hh_bound, hH_bound⟩

/-- Ball $L^2$-doubling and reverse Poincaré inequalities on all balls $B_r(0)$ with
$0 < 2r \le r_0$ when $H > 0$ on $(0, r_0]$. -/
theorem ball_sq_doubling_and_reverse_poincare {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    {R_max M r₀ : ℝ} (hM : 0 ≤ M)
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (hr₀_pos : 0 < r₀) (hr₀_one : r₀ ≤ 1) (hr₀_R : r₀ ≤ R_max) (hMr₀ : M * r₀ ^ 2 ≤ 1 / 2)
    (hH_pos : ∀ t ∈ Ioc (0 : ℝ) r₀, 0 < t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) :
    ∃ C_d C_p : ℝ, 0 < C_d ∧ 0 < C_p ∧
      ∀ r : ℝ, 0 < r → 2 * r ≤ r₀ →
        (∫ x in ball (0 : ℝ^[N]) (2 * r), u x ^ 2) ≤
          C_d * (∫ x in ball (0 : ℝ^[N]) r, u x ^ 2) ∧
        r ^ 2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2) ≤
          C_p * (∫ x in ball (0 : ℝ^[N]) r, u x ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  set C_M : ℝ := (2 * (N : ℝ) + 2) * M
  set D : ℝ → ℝ := fun t ↦ (∫ x in ball (0 : ℝ^[N]) t, ‖∇ u x‖ ^ 2) +
    (∫ x in ball (0 : ℝ^[N]) t, u x * ∑ i : Fin N, g i i x)
  set H : ℝ → ℝ := fun t ↦ t ^ (N - 1) *
    ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
  set K : ℝ := Real.exp (C_M * r₀) * (r₀ * D r₀ / H r₀ + 1)
  have ⟨hK_pos, hgrowth⟩ := sphere_sq_growth_bound hN hu hg_mem hg_wd hg_symm hM hlap
    hr₀_one hr₀_R hMr₀ le_rfl hr₀_pos hH_pos
  have hH_cont : Continuous H :=
    (continuous_pow (N - 1)).mul (continuous_sphere_integral_of_continuous (hu.continuous.pow 2))
  refine ⟨2 ^ N * (2 : ℝ) ^ (2 * K), 2 * K * 4 ^ (N - 1) * (4 : ℝ) ^ (2 * K),
    by positivity, by positivity, fun r hr_pos h2r_le ↦ ?_⟩
  have hU_eq : ∀ s : ℝ, 0 ≤ s →
      ∫ x in ball (0 : ℝ^[N]) s, u x ^ 2 = ∫ t in (0 : ℝ)..s, H t := fun s hs ↦ by
    rw [setIntegral_ball_eq_polar hN1 (integrableOn_sq_ball_of_continuous hu.continuous s),
      intervalIntegral.integral_of_le hs, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hdoub : ∫ x in ball (0 : ℝ^[N]) (2 * r), u x ^ 2 ≤
      2 ^ N * (2 : ℝ) ^ (2 * K) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
    rw [hU_eq (2 * r) (by linarith), hU_eq r hr_pos.le]
    have hcomp : ∫ t in (0 : ℝ)..r, H (2 * t) = (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(2 * r), H s := by
      have h0 := intervalIntegral.integral_comp_mul_left (f := H) (a := (0 : ℝ)) (b := r)
        (show (2 : ℝ) ≠ 0 by norm_num)
      rwa [mul_zero] at h0
    have hscale : ∫ s in (0 : ℝ)..(2 * r), H s = 2 * ∫ t in (0 : ℝ)..r, H (2 * t) := by
      linarith
    rw [hscale]
    have hmono_int : ∫ t in (0 : ℝ)..r, H (2 * t) ≤
        ∫ t in (0 : ℝ)..r, (2 ^ (N - 1) * (2 : ℝ) ^ (2 * K)) * H t := by
      refine intervalIntegral.integral_mono_on hr_pos.le
        ((hH_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 r)
        ((continuous_const.mul hH_cont).intervalIntegrable 0 r) fun t ht ↦ ?_
      by_cases ht0 : t = 0
      · subst ht0
        have hzero : H 0 = 0 := by
          dsimp only [H]
          rw [zero_pow (by omega : N - 1 ≠ 0), zero_mul]
        simp [hzero]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h2t_le : 2 * t ≤ r₀ := by linarith [ht.2]
        have hbd := (hgrowth t (2 * t) ht_pos (by linarith) h2t_le).2
        have hdiv : 2 * t / t = 2 := by field_simp [ht_pos.ne']
        rwa [hdiv] at hbd
    rw [intervalIntegral.integral_const_mul] at hmono_int
    have hpow2 : (2 : ℝ) * 2 ^ (N - 1) = 2 ^ N := by
      rw [← pow_succ', Nat.sub_add_cancel hN1]
    calc 2 * ∫ t in (0 : ℝ)..r, H (2 * t)
        ≤ 2 * (2 ^ (N - 1) * (2 : ℝ) ^ (2 * K) * ∫ t in (0 : ℝ)..r, H t) :=
          mul_le_mul_of_nonneg_left hmono_int (by norm_num)
      _ = (2 * 2 ^ (N - 1)) * (2 : ℝ) ^ (2 * K) * ∫ t in (0 : ℝ)..r, H t := by ring
      _ = 2 ^ N * (2 : ℝ) ^ (2 * K) * ∫ t in (0 : ℝ)..r, H t := by rw [hpow2]
  have hrev : r ^ 2 * ∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2 ≤
      2 * K * 4 ^ (N - 1) * (4 : ℝ) ^ (2 * K) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
    have h2r_pos : 0 < 2 * r := by linarith
    have hH2r_pos : 0 < H (2 * r) := hH_pos (2 * r) ⟨h2r_pos, h2r_le⟩
    have hM2r : M * (2 * r) ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by nlinarith) hM).trans hMr₀
    have ⟨_, hHI_2r, _⟩ := energy_fundamental_bounds hN hu hg_mem hM hlap h2r_pos
      (h2r_le.trans hr₀_R) hM2r
    have hmono := frequency_mono_on_pos_sphere hN hu hg_mem hg_wd hg_symm hM hlap
      hr₀_one hr₀_R hMr₀ h2r_pos h2r_le le_rfl
      (fun τ hτ ↦ hH_pos τ ⟨lt_of_lt_of_le h2r_pos hτ.1, hτ.2⟩)
    have hI_2r_nn : 0 ≤ ∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hS_2r_nn : 0 ≤ 2 * r * D (2 * r) + H (2 * r) := by nlinarith
    have hN_2r_nn : 0 ≤ 2 * r * D (2 * r) / H (2 * r) + 1 := by
      have heq : 2 * r * D (2 * r) / H (2 * r) + 1 =
          (2 * r * D (2 * r) + H (2 * r)) / H (2 * r) := by field_simp [hH2r_pos.ne']
      rw [heq]; exact div_nonneg hS_2r_nn hH2r_pos.le
    have hexp_ge : 1 ≤ Real.exp (C_M * (2 * r)) := Real.one_le_exp (by
      have hCM : 0 ≤ C_M := by dsimp only [C_M]; positivity
      exact mul_nonneg hCM h2r_pos.le)
    have hN_le_K : 2 * r * D (2 * r) / H (2 * r) + 1 ≤ K := by nlinarith
    have hS_le_KH : 2 * r * D (2 * r) + H (2 * r) ≤ K * H (2 * r) := by
      have hmul := (div_le_iff₀ hH2r_pos).mp (show (2 * r * D (2 * r) + H (2 * r)) / H (2 * r) ≤ K
        by have heq : (2 * r * D (2 * r) + H (2 * r)) / H (2 * r) =
            2 * r * D (2 * r) / H (2 * r) + 1 := by field_simp [hH2r_pos.ne']
           linarith)
      linarith
    have hrI_le : r * ∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2 ≤ K * H (2 * r) := by
      nlinarith
    have hH2r_int : (r / 2) * H (2 * r) ≤
        4 ^ (N - 1) * (4 : ℝ) ^ (2 * K) * ∫ t in (r / 2)..r, H t := by
      have hconst : ∫ _ in (r / 2)..r, H (2 * r) = (r / 2) * H (2 * r) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((continuous_const.mul hH_cont).intervalIntegrable _ _) fun t ht ↦ ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have hbd := (hgrowth t (2 * r) ht_pos (by linarith [ht.2]) h2r_le).2
      have hratio_le : 2 * r / t ≤ 4 := by
        rw [div_le_iff₀ ht_pos]; linarith [ht.1]
      have hratio_nn : 0 ≤ 2 * r / t := div_nonneg h2r_pos.le ht_pos.le
      have hpow_le : (2 * r / t) ^ (N - 1) ≤ 4 ^ (N - 1) :=
        pow_le_pow_left₀ hratio_nn hratio_le (N - 1)
      have hrpow_le : (2 * r / t) ^ (2 * K) ≤ (4 : ℝ) ^ (2 * K) :=
        Real.rpow_le_rpow hratio_nn hratio_le (by linarith)
      have hHt_nn : 0 ≤ H t := (hH_pos t ⟨ht_pos, by linarith [ht.2]⟩).le
      have hprod_le : (2 * r / t) ^ (N - 1) * (2 * r / t) ^ (2 * K) ≤
          4 ^ (N - 1) * (4 : ℝ) ^ (2 * K) :=
        mul_le_mul hpow_le hrpow_le (Real.rpow_nonneg hratio_nn _) (by positivity)
      exact hbd.trans (mul_le_mul_of_nonneg_right hprod_le hHt_nn)
    have hsub_int : ∫ t in (r / 2)..r, H t ≤ ∫ t in (0 : ℝ)..r, H t := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hH_cont.intervalIntegrable (μ := volume) (0 : ℝ) (r / 2))
        (hH_cont.intervalIntegrable (μ := volume) (r / 2) r)
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(r / 2), H t :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
          mul_nonneg (pow_nonneg ht.1 _) (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith
    rw [hU_eq r hr_pos.le]
    have hrH_le : r * H (2 * r) ≤
        2 * 4 ^ (N - 1) * (4 : ℝ) ^ (2 * K) * ∫ t in (0 : ℝ)..r, H t := by
      have h1 : (r / 2) * H (2 * r) ≤
          4 ^ (N - 1) * (4 : ℝ) ^ (2 * K) * ∫ t in (0 : ℝ)..r, H t :=
        hH2r_int.trans (mul_le_mul_of_nonneg_left hsub_int (by positivity))
      linarith
    calc r ^ 2 * ∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2
        = r * (r * ∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2) := by ring
      _ ≤ r * (K * H (2 * r)) := mul_le_mul_of_nonneg_left hrI_le hr_pos.le
      _ = K * (r * H (2 * r)) := by ring
      _ ≤ K * (2 * 4 ^ (N - 1) * (4 : ℝ) ^ (2 * K) * ∫ t in (0 : ℝ)..r, H t) :=
          mul_le_mul_of_nonneg_left hrH_le hK_pos.le
      _ = 2 * K * 4 ^ (N - 1) * (4 : ℝ) ^ (2 * K) * ∫ t in (0 : ℝ)..r, H t := by ring
  exact ⟨hdoub, hrev⟩

end

end TauCeti
