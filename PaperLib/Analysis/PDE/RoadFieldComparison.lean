module

public import PaperLib.Analysis.PDE.RoadFieldSystem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian

/-!
# Box Eigenvalue Bounds for Road-Field Systems

This module establishes a priori eigenvalue upper bounds on bounded intervals and rectangles and
upper half-plane comparison bounds for weak road-field subsolutions under standard Lean axioms.
-/

public section

noncomputable section

namespace PDE

open MeasureTheory Set Filter TopologicalSpace Bornology InnerProductSpace Laplacian
open scoped ENNReal NNReal InnerProductSpace Real Distributions Topology

/-! ### Cutoff, Trace, and Product-Integration Helpers -/

/-- Open two-dimensional rectangle `(a₁, b₁) × (a₂, b₂)` in `ℝ²`. -/
@[expose] def box2D (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Ioo a₁ b₁ ∧ p 1 ∈ Ioo a₂ b₂}

private theorem isOpen_box2D (a₁ b₁ a₂ b₂ : ℝ) : IsOpen (box2D a₁ b₁ a₂ b₂) :=
  ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const)).inter
  ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const))

private theorem continuous_mul_of_tsupport_subset {E : Type*} [TopologicalSpace E]
    {g ψ : E → ℝ} {S : Set E} (hS : IsOpen S) (hg : Continuous g) (hsupp : tsupport g ⊆ S)
    (hψ : ContinuousOn ψ S) : Continuous (fun x => g x * ψ x) := by
  rw [continuous_iff_continuousAt]; intro x; by_cases hx : x ∈ tsupport g
  · exact ((hg.continuousOn x (hsupp hx)).mul (hψ x (hsupp hx))).continuousAt
      (hS.mem_nhds (hsupp hx))
  · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.Eventually.mono
      ((isClosed_tsupport g).isOpen_compl.mem_nhds hx) fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy])

private theorem tsupport_subset_of_vanish {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} {K : Set E} (hK : IsClosed K) (hg : ∀ x ∉ K, g x = 0) : tsupport g ⊆ K :=
  closure_minimal (fun x hx => by_contra fun hxK => hx (hg x hxK)) hK

/-- Compactness of the closed rectangle `[a₁, b₁] × [a₂, b₂]` in `ℝ²`. -/
theorem isCompact_box2D (a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨|a₁| + |b₁| + |a₂| + |b₂|, fun p hp => by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : |p 0| ≤ |a₁| + |b₁| := abs_le.mpr
        ⟨by linarith [hp.1.1, neg_abs_le a₁, abs_nonneg b₁],
         by linarith [hp.1.2, le_abs_self b₁, abs_nonneg a₁]⟩
      have h1 : |p 1| ≤ |a₂| + |b₂| := abs_le.mpr
        ⟨by linarith [hp.2.1, neg_abs_le a₂, abs_nonneg b₂],
         by linarith [hp.2.2, le_abs_self b₂, abs_nonneg a₂]⟩
      rw [← Real.sqrt_sq (by positivity : 0 ≤ |a₁| + |b₁| + |a₂| + |b₂|)]
      refine Real.sqrt_le_sqrt ?_; simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg (p 0),
        abs_nonneg (p 1)]⟩)

private theorem tsupport_prod_subset_box {a₁ b₁ a₂ b₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hs₁ : tsupport f₁ ⊆ Ioo a₁ b₁) (hs₂ : tsupport f₂ ⊆ Ioo a₂ b₂) :
    tsupport (fun p : EuclideanSpace ℝ (Fin 2) => f₁ (p 0) * f₂ (p 1)) ⊆ box2D a₁ b₁ a₂ b₂ := by
  intro p hp; by_contra hpB
  suffices h : p ∉ tsupport (fun p : EuclideanSpace ℝ (Fin 2) => f₁ (p 0) * f₂ (p 1)) from h hp
  rw [notMem_tsupport_iff_eventuallyEq]
  rcases not_and_or.mp hpB with h | h
  · have h1 : (fun q : EuclideanSpace ℝ (Fin 2) => f₁ (q 0)) =ᶠ[𝓝 p] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp fun ht => h (hs₁ ht)).comp_tendsto
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt
    filter_upwards [h1] with q hq; simp [hq]
  · have h2 : (fun q : EuclideanSpace ℝ (Fin 2) => f₂ (q 1)) =ᶠ[𝓝 p] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp fun ht => h (hs₂ ht)).comp_tendsto
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt
    filter_upwards [h2] with q hq; simp [hq]

private theorem setIntegral_pos_of_continuous {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)]
    {s : Set E} (hs : IsOpen s) {f : E → ℝ} (hf_int : IntegrableOn f s)
    (hf_nn : 0 ≤ᵐ[volume.restrict s] f) {x₀ : E} (hx₀ : x₀ ∈ s)
    (hf_cont : ContinuousAt f x₀) (hf_pos : 0 < f x₀) : 0 < ∫ x in s, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont (f x₀ / 2) (half_pos hf_pos)
  refine lt_of_lt_of_le ((Metric.isOpen_ball.inter hs).measure_pos volume
    ⟨x₀, Metric.mem_ball_self hδ, hx₀⟩) (measure_mono ?_)
  rintro x ⟨hxb, hxs⟩; refine ⟨?_, hxs⟩
  have h1 := hball hxb; rw [Real.dist_eq] at h1; have := (abs_lt.mp h1).1
  exact ne_of_gt (by linarith)

private theorem integral_testFunction_trace_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [BorelSpace E] {V : Opens E}
    (hVb : IsBounded (V : Set E)) (w : TauCeti.Wkp (volume : Measure E) V 3 2) {ψ : E → ℝ}
    (hw : (TauCeti.Wkp.value 2 w : E → ℝ) =ᵐ[volume.restrict (V : Set E)] ψ)
    (φ : TestFunction V ℝ ⊤) :
    Integrable (fun x => φ x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 w x))
        (volume.restrict (V : Set E)) ∧
      ∫ x in (V : Set E), φ x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 w x) =
        ∫ x in (V : Set E), Δ (⇑φ) x * ψ x := by
  classical
  have : IsFiniteMeasure (volume.restrict (V : Set E)) := ⟨by
    simpa [Measure.restrict_apply_univ] using hVb.measure_lt_top⟩
  let trL : TauCeti.IteratedGradient E 1 →ₗ[ℝ] ℝ :=
    { toFun := fun T => LinearMap.trace ℝ E T, map_add' := fun _ _ => map_add _ _ _,
      map_smul' := fun _ _ => map_smul _ _ _ }
  have hint_tr : Integrable (fun x => LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 w x))
      (volume.restrict (V : Set E)) :=
    trL.toContinuousLinearMap.integrable_comp ((Lp.memLp _).integrable (by norm_num))
  obtain ⟨C, hC⟩ :=
    φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn φ.continuous.continuousOn
  refine ⟨hint_tr.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ fun x =>
    show ‖φ x‖ ≤ max C 0 from if hx : x ∈ tsupport (φ : E → ℝ) then
      (hC x hx).trans (le_max_left C 0) else by simp [image_eq_zero_of_notMem_tsupport hx]), ?_⟩
  have hL : ∫ x in (V : Set E), φ x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 w x) =
      ∫ x, φ x • LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 w x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)]
  have hR : ∫ x in (V : Set E), Δ (⇑φ) x * ψ x =
      ∫ x, Δ (⇑φ) x • (TauCeti.Wkp.value 2 w : E → ℝ) x := by
    calc ∫ x in (V : Set E), Δ (⇑φ) x * ψ x
        = ∫ x in (V : Set E), Δ (⇑φ) x • (TauCeti.Wkp.value 2 w : E → ℝ) x :=
          setIntegral_congr_ae V.isOpen.measurableSet ((ae_restrict_iff' V.isOpen.measurableSet).mp
            (hw.symm.mono fun x hx => by simp [smul_eq_mul, hx]))
      _ = ∫ x, Δ (⇑φ) x • (TauCeti.Wkp.value 2 w : E → ℝ) x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            have hev := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (φ.tsupport_subset h)
            have h0 : Δ (⇑φ) x = 0 := by
              rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
                show (0 : E → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const]; rfl
            simp [h0]
  rw [hL, hR, TauCeti.Wkp.integral_laplacian_smul_value_eq w φ]

private theorem deriv_smoothTransition_linear (α β x : ℝ) :
    deriv (fun t => Real.smoothTransition (α * t + β)) x =
      α * deriv Real.smoothTransition (α * x + β) := by
  have h1 := ((Real.smoothTransition.contDiff (n :=
    1)).differentiable one_ne_zero (α * x + β)).hasDerivAt
  have h2 : HasDerivAt (fun t => α * t + β) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).add_const β
  rw [show (fun t => Real.smoothTransition (α * t + β)) =
    Real.smoothTransition ∘ fun t => α * t + β from rfl, (h1.comp x h2).deriv, mul_comm]

/-- Smooth compactly supported 1D cutoff approximation to `e^{cx/(2d)} sin(π(x-a)/(b-a))`
bounding the adjoint second-order operator from below. -/
theorem integral_cutoff_secondDeriv_sub_drift_le {d a b : ℝ} (hd : 0 < d) (hab : a < b)
    (c M₀ M₁ : ℝ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) {δ ε₀ : ℝ} (hδ : 0 < δ) (hε₀ : 0 < ε₀)
    (hε₀b : a + 2 * ε₀ < b - 2 * ε₀) :
    ∃ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η ∧ tsupport η ⊆ Ioo a b ∧ (∀ x, 0 ≤ η x) ∧
      (∀ x ∈ Icc (a + ε₀) (b - ε₀),
        η x = Real.exp (c * x / (2 * d)) * Real.sin (π * (x - a) / (b - a))) ∧
      (∀ x ∈ Ioo a b, η x ≤ Real.exp (c * x / (2 * d))) ∧
      ∀ u : ℝ → ℝ, (∀ x ∈ Ioo a b, 0 ≤ u x ∧ ContDiffAt ℝ 1 u x ∧ |u x| ≤ M₀ ∧ |deriv u x| ≤ M₁) →
        -(c ^ 2 / (4 * d) + d * (π / (b - a)) ^ 2) * (∫ x in Ioo a b, η x * u x) - δ ≤
          ∫ x in Ioo a b, (d * deriv (deriv η) x - c * deriv η x) * u x := by
  let L := b - a; have hL : 0 < L := sub_pos.mpr hab
  let k := π / L; have hk : 0 < k := div_pos Real.pi_pos hL
  let μ := c ^ 2 / (4 * d) + d * k ^ 2
  let K := max (Real.exp (c * a / (2 * d))) (Real.exp (c * b / (2 * d)))
  have hK : 0 < K := lt_max_of_lt_left (Real.exp_pos _)
  have hexp_le : ∀ x ∈ Icc a b, Real.exp (c * x / (2 * d)) ≤ K := fun x hx => by
    rcases le_total 0 c with hc | hc
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by gcongr; exact hx.2))
    · exact le_max_of_le_left (Real.exp_le_exp.mpr
        ((div_le_div_iff_of_pos_right (by positivity)).2 (by nlinarith [hx.1])))
  let B := 4 * (d * M₁ + |c| * M₀ + 1) * K * k; have hB : 0 < B := by positivity
  let ε := min (ε₀ / 2) (min (π / (6 * k)) (min (1 / (4 * (|c / (2 * d)| + 1))) (δ / B)))
  have hε : 0 < ε := by positivity
  have h2ε : 2 * ε ≤ ε₀ := (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans_eq
    (mul_div_cancel₀ ε₀ two_ne_zero)
  have h2kε : 2 * k * ε ≤ π / 3 := by
    calc 2 * k * ε ≤ 2 * k * (π / (6 * k)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
      _ = π / 3 := by field_simp [hk.ne']; ring
  have hcε : 2 * |c / (2 * d)| * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (4 * (|c / (2 * d)| + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc 2 * |c / (2 * d)| * ε ≤ 2 * (|c / (2 * d)| + 1) * (1 / (4 * (|c / (2 * d)| + 1))) := by
          gcongr; linarith
      _ = 1 / 2 := by field_simp; ring
  have hBε : B * ε ≤ δ := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))) hB.le).trans_eq (mul_div_cancel₀ δ hB.ne')
  have h_ab2 : a + 2 * ε < b - 2 * ε := by linarith
  let χ₁ : ℝ → ℝ := fun x => Real.smoothTransition ((1 / ε) * x + -(a + ε) / ε)
  let χ₂ : ℝ → ℝ := fun x => Real.smoothTransition ((-1 / ε) * x + (b - ε) / ε)
  let χ : ℝ → ℝ := fun x => χ₁ x * χ₂ x
  let h : ℝ → ℝ := fun x => Real.exp (c * x / (2 * d)) * Real.sin (k * (x - a))
  let η : ℝ → ℝ := fun x => χ x * h x
  have hχ₁_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ₁ := (Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).of_le le_top)
  have hχ₂_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ₂ := (Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).of_le le_top)
  have hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := hχ₁_cd.mul hχ₂_cd
  have hh_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) h := ((Real.contDiff_exp.comp
    ((contDiff_const.mul contDiff_id).div_const (2 * d))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).of_le le_top
  have hη_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) η := hχ_cd.mul hh_cd
  have hχ₁_0 : ∀ x ≤ a + ε, χ₁ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (by rw [show (1 / ε) * x + -(a + ε) / ε = (x - (a + ε)) / ε by ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hχ₁_1 : ∀ x ≥ a + 2 * ε, χ₁ x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    (by rw [show (1 / ε) * x + -(a + ε) / ε = (x - (a + ε)) / ε by ring]
        exact (one_le_div hε).mpr (by linarith))
  have hχ₂_0 : ∀ x ≥ b - ε, χ₂ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (by rw [show (-1 / ε) * x + (b - ε) / ε = ((b - ε) - x) / ε by ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hχ₂_1 : ∀ x ≤ b - 2 * ε, χ₂ x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    (by rw [show (-1 / ε) * x + (b - ε) / ε = ((b - ε) - x) / ε by ring]
        exact (one_le_div hε).mpr (by linarith))
  have htsupp' : tsupport η ⊆ Icc (a + ε) (b - ε) :=
    tsupport_subset_of_vanish isClosed_Icc fun x hx => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h1 | h2
      · simp [η, χ, hχ₁_0 x h1.le]
      · simp [η, χ, hχ₂_0 x h2.le]
  have htsupp : tsupport η ⊆ Ioo a b :=
    htsupp'.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh_nn : ∀ x ∈ Ioo a b, 0 ≤ h x := fun x hx => mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk.le (sub_nonneg.mpr hx.1.le))
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.le a) hk.le).trans_eq
        (div_mul_cancel₀ π hL.ne')))
  have hη_nn : ∀ x, 0 ≤ η x := fun x => by
    by_cases hx : x ∈ Ioo a b
    · exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _)) (hh_nn x hx)
    · exact (notMem_tsupport_iff_eventuallyEq.mp fun ht => hx (htsupp ht)).eq_of_nhds.ge
  refine ⟨η, hη_cd, htsupp, hη_nn, fun x hx => by
    rw [show η x = χ₁ x * χ₂ x * (Real.exp (c * x / (2 * d)) * Real.sin (k * (x - a))) from rfl,
      hχ₁_1 x (by linarith [hx.1]), hχ₂_1 x (by linarith [hx.2]), one_mul, one_mul]
    congr 2; dsimp [k, L]; ring,
    fun x hx => (mul_le_of_le_one_left (hh_nn x hx) ((mul_le_mul (Real.smoothTransition.le_one _)
      (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one).trans_eq
      (one_mul 1))).trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.sin_le_one _)),
    fun u hu => ?_⟩
  let h₁ : ℝ → ℝ := fun x => Real.exp (c * x / (2 * d)) *
    ((c / (2 * d)) * Real.sin (k * (x - a)) + k * Real.cos (k * (x - a)))
  let h₂ : ℝ → ℝ := fun x => Real.exp (c * x / (2 * d)) *
    (((c / (2 * d)) ^ 2 - k ^ 2) * Real.sin (k * (x - a)) +
      2 * (c / (2 * d)) * k * Real.cos (k * (x - a)))
  have hexp_d : ∀ x, HasDerivAt (fun t => Real.exp (c * t / (2 * d)))
      (Real.exp (c * x / (2 * d)) * (c / (2 * d))) x := fun x =>
    ((((hasDerivAt_id x).const_mul c).div_const (2 * d)).congr_deriv (by ring)).exp
  have hlin_d : ∀ x, HasDerivAt (fun t => k * (t - a)) k x := fun x =>
    (((hasDerivAt_id x).sub_const a).const_mul k).congr_deriv (by ring)
  have hh₁ : ∀ x, HasDerivAt h (h₁ x) x := fun x =>
    ((hexp_d x).mul (hlin_d x).sin).congr_deriv (by dsimp [h₁]; ring)
  have hh₂ : ∀ x, HasDerivAt h₁ (h₂ x) x := fun x => ((hexp_d x).mul
    (((hlin_d x).sin.const_mul (c / (2 * d))).add ((hlin_d x).cos.const_mul k))).congr_deriv
    (by dsimp [h₁, h₂]; ring)
  have hh_ode : ∀ x, d * deriv (deriv h) x - c * deriv h x = -μ * h x := fun x => by
    rw [show deriv h = h₁ from funext fun t => (hh₁ t).deriv, (hh₂ x).deriv]
    dsimp [h₁, h₂, h, μ]; field_simp [hd.ne']; ring
  have hχ₁_der : ∀ x, 0 ≤ deriv χ₁ x := fun x => by
    rw [deriv_smoothTransition_linear]
    exact mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
  have hχ₂_der : ∀ x, deriv χ₂ x ≤ 0 := fun x => by
    rw [deriv_smoothTransition_linear]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le)
      Real.smoothTransition.monotone.deriv_nonneg
  have hconst_d : ∀ (f : ℝ → ℝ) (s : Set ℝ) (v x : ℝ), IsOpen s → x ∈ s →
      (∀ y ∈ s, f y = v) → deriv f x = 0 := fun f s v x hs hx hf =>
    (show f =ᶠ[𝓝 x] fun _ => v from
      Filter.eventually_of_mem (hs.mem_nhds hx) hf).deriv_eq.trans (deriv_const x v)
  have hχ_lt : ∀ x < b - 2 * ε, deriv χ x = deriv χ₁ x := fun x hx =>
    (show χ =ᶠ[𝓝 x] χ₁ from Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => by
      simp [χ, hχ₂_1 y (le_of_lt hy)]).deriv_eq
  have hχ_gt : ∀ x > a + 2 * ε, deriv χ x = deriv χ₂ x := fun x hx =>
    (show χ =ᶠ[𝓝 x] χ₂ from Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by
      simp [χ, hχ₁_1 y (le_of_lt hy)]).deriv_eq
  have hχ_zL : ∀ x < a + ε, deriv χ x = 0 := fun x hx =>
    hconst_d χ (Iio (a + ε)) 0 x isOpen_Iio hx fun y hy => by simp [χ, hχ₁_0 y (le_of_lt hy)]
  have hχ_zM : ∀ x ∈ Ioo (a + 2 * ε) (b - 2 * ε), deriv χ x = 0 := fun x hx =>
    hconst_d χ (Ioo (a + 2 * ε) (b - 2 * ε)) 1 x isOpen_Ioo hx fun y hy => by
      simp [χ, hχ₁_1 y hy.1.le, hχ₂_1 y hy.2.le]
  have hχ_zR : ∀ x > b - ε, deriv χ x = 0 := fun x hx =>
    hconst_d χ (Ioi (b - ε)) 0 x isOpen_Ioi hx fun y hy => by simp [χ, hχ₂_0 y (le_of_lt hy)]
  have hχ_abs : ∀ x, |deriv χ x| = deriv χ₁ x - deriv χ₂ x := fun x => by
    rcases lt_or_ge x (b - 2 * ε) with hlt | hge
    · rw [hχ_lt x hlt, hconst_d χ₂ (Iio (b -
      2 * ε)) 1 x isOpen_Iio hlt fun y hy => hχ₂_1 y (le_of_lt hy),
        sub_zero, abs_of_nonneg (hχ₁_der x)]
    · have hgt : a + 2 * ε < x := by linarith
      rw [hχ_gt x hgt, hconst_d χ₁ (Ioi (a +
        2 * ε)) 1 x isOpen_Ioi hgt fun y hy => hχ₁_1 y (le_of_lt hy),
        zero_sub, abs_of_nonpos (hχ₂_der x)]
  have h_sin_bnd : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * k * ε → 1 / 2 ≤ Real.cos t ∧ |Real.sin t| ≤ 2 * k * ε :=
    fun t ht0 ht1 => ⟨Real.cos_pi_div_three ▸ Real.cos_le_cos_of_nonneg_of_le_pi ht0
      (by linarith [Real.pi_pos]) (ht1.trans h2kε),
        (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg ht0)).trans ht1⟩
  have hh₁_pos : ∀ x ∈ Icc (a + ε) (a + 2 * ε), 0 ≤ deriv h x := fun x hx => by
    rw [(hh₁ x).deriv]; dsimp [h₁]; refine mul_nonneg (Real.exp_pos _).le ?_
    obtain ⟨hcos, hsin⟩ := h_sin_bnd (k * (x - a)) (mul_nonneg hk.le (by linarith [hx.1]))
      ((mul_le_mul_of_nonneg_left (by linarith [hx.2] : x - a ≤ 2 * ε) hk.le).trans_eq (by ring))
    have := neg_abs_le ((c / (2 * d)) * Real.sin (k * (x - a))); rw [abs_mul] at this
    have := mul_le_mul_of_nonneg_left hsin (abs_nonneg (c / (2 * d)))
    nlinarith [mul_le_mul_of_nonneg_left hcε hk.le]
  have hh₁_neg : ∀ x ∈ Icc (b - 2 * ε) (b - ε), deriv h x ≤ 0 := fun x hx => by
    rw [(hh₁ x).deriv]; dsimp [h₁]; refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hpi : k * (x - a) = π - k * (b - x) := by have := div_mul_cancel₀ π hL.ne'; linarith
    rw [hpi, Real.sin_pi_sub, Real.cos_pi_sub]
    obtain ⟨hcos, hsin⟩ := h_sin_bnd (k * (b - x)) (mul_nonneg hk.le (by linarith [hx.2]))
      ((mul_le_mul_of_nonneg_left (by linarith [hx.1] : b - x ≤ 2 * ε) hk.le).trans_eq (by ring))
    have hmul : (c / (2 * d)) * Real.sin (k * (b - x)) ≤ |c / (2 * d)| * (2 * k * ε) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left hcε hk.le]
  have hh_small : ∀ x, deriv χ x ≠ 0 → |h x| ≤ K * (2 * k * ε) := fun x hne => by
    have hx_mem : x ∈ Icc (a + ε) (a + 2 * ε) ∨ x ∈ Icc (b - 2 * ε) (b - ε) := by
      by_contra hnot; push Not at hnot
      rcases lt_or_ge x (a + ε) with h1 | h1; · exact hne (hχ_zL x h1)
      rcases le_or_gt x (a + 2 * ε) with h2 | h2; · exact hnot.1 ⟨h1, h2⟩
      rcases lt_or_ge x (b - 2 * ε) with h3 | h3; · exact hne (hχ_zM x ⟨h2, h3⟩)
      rcases le_or_gt x (b - ε) with h4 | h4; · exact hnot.2 ⟨h3, h4⟩
      exact hne (hχ_zR x h4)
    have hsin : |Real.sin (k * (x - a))| ≤ 2 * k * ε := by
      rcases hx_mem with hm | hm
      · exact (h_sin_bnd _ (mul_nonneg hk.le (by linarith [hm.1]))
          ((mul_le_mul_of_nonneg_left (by linarith [hm.2] : x - a ≤
            2 * ε) hk.le).trans_eq (by ring))).2
      · have hpi : k * (x - a) = π - k * (b - x) := by have := div_mul_cancel₀ π hL.ne'; linarith
        rw [hpi, Real.sin_pi_sub]
        exact (h_sin_bnd _ (mul_nonneg hk.le (by linarith [hm.2]))
          ((mul_le_mul_of_nonneg_left (by linarith [hm.1] : b - x ≤
            2 * ε) hk.le).trans_eq (by ring))).2
    rw [show |h x| = Real.exp (c * x / (2 * d)) * |Real.sin (k * (x - a))| by
      simp [h, abs_mul, abs_of_pos (Real.exp_pos _)]]
    exact mul_le_mul (hexp_le x (hx_mem.elim (fun m => ⟨by linarith [m.1], by linarith [m.2]⟩)
      (fun m => ⟨by linarith [m.1], by linarith [m.2]⟩))) hsin (abs_nonneg _) hK.le
  have hχd : ContDiff ℝ 2 χ := hχ_cd.of_le (by norm_num)
  have hhd : ContDiff ℝ 2 h := hh_cd.of_le (by norm_num)
  have hχ'_cd : ContDiff ℝ 2 (deriv χ) := (hχ_cd.of_le (by norm_num) : ContDiff ℝ (2 + 1) χ).deriv'
  have hh'_cd : ContDiff ℝ 1 (deriv h) := (hhd.of_le (by norm_num) : ContDiff ℝ (1 + 1) h).deriv'
  have hv₁_cd : ContDiff ℝ 2 (fun t => deriv χ t * h t) := hχ'_cd.mul hhd
  have hv₁'_cont : Continuous (deriv (fun t => deriv χ t * h t)) :=
    (hv₁_cd.of_le (by norm_num) : ContDiff ℝ (1 + 1) _).deriv'.continuous
  have h_id : ∀ x, d * deriv (deriv η) x - c * deriv η x = -μ * η x +
      d * deriv (fun t => deriv χ t * h t) x + d * deriv h x * deriv χ x - c * h x * deriv χ x :=
        fun x => by
    have hη1 : deriv η = fun t => deriv χ t * h t + χ t * deriv h t := funext fun t =>
      deriv_mul (hχd.differentiable two_ne_zero t) (hhd.differentiable two_ne_zero t)
    have hd1 := ((hχ'_cd.differentiable two_ne_zero x).hasDerivAt.mul
      (hhd.differentiable two_ne_zero x).hasDerivAt).congr_deriv
      (deriv_mul (hχ'_cd.differentiable two_ne_zero x) (hhd.differentiable two_ne_zero x)).symm
    have hd2 := (hχd.differentiable two_ne_zero x).hasDerivAt.mul
      (hh'_cd.differentiable one_ne_zero x).hasDerivAt
    have hη2 : deriv (deriv η) x = deriv (fun t => deriv χ t * h t) x +
        (deriv χ x * deriv h x + χ x * deriv (deriv h) x) := by rw [hη1]; exact (hd1.add hd2).deriv
    rw [hη2, congrFun hη1 x]
    have hmul : d * (deriv (fun t => deriv χ t * h t) x + (deriv χ x * deriv h x +
      χ x * deriv (deriv h) x)) -
        c * (deriv χ x * h x + χ x * deriv h x) = χ x * (d * deriv (deriv h) x - c * deriv h x) +
          d * deriv (fun t => deriv χ t * h t) x +
            d * deriv h x * deriv χ x - c * h x * deriv χ x := by ring
    rw [hmul, hh_ode x]; dsimp [η]; ring
  let a' := a + ε / 2; let b' := b - ε / 2
  have ha'b' : a' ≤ b' := by dsimp [a', b']; linarith
  have hsub_oo : Icc a' b' ⊆ Ioo a b := fun x hx =>
    ⟨by dsimp [a'] at hx; linarith [hx.1], by dsimp [b'] at hx; linarith [hx.2]⟩
  have htsupp_Ioc : tsupport η ⊆ Ioc a' b' :=
    htsupp'.trans fun x hx => ⟨by dsimp [a']; linarith [hx.1], by dsimp [b']; linarith [hx.2]⟩
  have hη_zero : ∀ x ∉ tsupport η, η x = 0 ∧ deriv η x = 0 ∧ deriv (deriv η) x = 0 := fun x hx =>
    let hev := notMem_tsupport_iff_eventuallyEq.mp hx
    ⟨hev.eq_of_nhds, hev.deriv_eq.trans (deriv_const x 0),
      (hev.deriv.trans (Eventually.of_forall fun _ => deriv_const _ 0)).deriv_eq.trans
        (deriv_const x 0)⟩
  have h_set_eq : ∀ f : ℝ → ℝ, (∀ x ∉ tsupport η, f x = 0) →
    ∫ x in Ioo a b, f x = ∫ x in a'..b', f x :=
    fun f hf => by
      rw [intervalIntegral.integral_of_le ha'b',
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x fun ht => hx (htsupp ht),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          fun x hx => hf x fun ht => hx (htsupp_Ioc ht)]
  rw [h_set_eq (fun x => η x * u x) fun x hx => by simp [(hη_zero x hx).1],
    h_set_eq (fun x => (d * deriv (deriv η) x - c * deriv η x) * u x) fun x hx => by
      simp [(hη_zero x hx).2.1, (hη_zero x hx).2.2]]
  have hu_cd : ContDiffOn ℝ 1 u (Ioo a b) := fun x hx => (hu x hx).2.1.contDiffWithinAt
  have hu_cont : ContinuousOn u (Icc a' b') :=
    fun x hx => (hu x (hsub_oo hx)).2.1.continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn (deriv u) (Icc a' b') := ((hu_cd.continuousOn_derivWithin
    isOpen_Ioo.uniqueDiffOn le_rfl).congr
      fun x hx => (derivWithin_of_isOpen isOpen_Ioo hx).symm).mono hsub_oo
  have hi1 : IntervalIntegrable (fun x => -μ * (η x * u x)) volume a' b' :=
    (continuousOn_const.mul
      (hη_cd.continuous.continuousOn.mul hu_cont)).intervalIntegrable_of_Icc ha'b'
  have hi2 : IntervalIntegrable
      (fun x => d * deriv (fun t => deriv χ t * h t) x * u x) volume a' b' :=
    ((continuousOn_const.mul hv₁'_cont.continuousOn).mul hu_cont).intervalIntegrable_of_Icc ha'b'
  have hi3 : IntervalIntegrable (fun x => d * deriv h x * deriv χ x * u x) volume a' b' :=
    (((continuousOn_const.mul hh'_cd.continuous.continuousOn).mul
      hχ'_cd.continuous.continuousOn).mul hu_cont).intervalIntegrable_of_Icc ha'b'
  have hi4 : IntervalIntegrable (fun x => c * h x * deriv χ x * u x) volume a' b' :=
    (((continuousOn_const.mul hh_cd.continuous.continuousOn).mul
      hχ'_cd.continuous.continuousOn).mul hu_cont).intervalIntegrable_of_Icc ha'b'
  have heq_int : (∫ x in a'..b', (d * deriv (deriv η) x - c * deriv η x) * u x) =
      (∫ x in a'..b', -μ * (η x * u x)) +
        (∫ x in a'..b', d * deriv (fun t => deriv χ t * h t) x * u x) +
        (∫ x in a'..b', d * deriv h x * deriv χ x * u x) -
          (∫ x in a'..b', c * h x * deriv χ x * u x) := by
    rw [show (fun x => (d * deriv (deriv η) x - c * deriv η x) * u x) = fun x =>
        (-μ * (η x * u x) + d * deriv (fun t => deriv χ t * h t) x * u x +
          d * deriv h x * deriv χ x * u x) - c * h x * deriv χ x * u x from
        funext fun x => by rw [h_id x]; ring,
      intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hibp : ∫ x in a'..b', d * deriv (fun t => deriv χ t * h t) x * u x =
      ∫ x in a'..b', -(d * deriv χ x * h x * deriv u x) := by
    have hev : (∫ x in a'..b', u x * deriv (fun t => deriv χ t * h t) x) =
        -∫ x in a'..b', deriv u x * (deriv χ x * h x) := by
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x hx => ((hu x (hsub_oo (Set.uIcc_of_le ha'b' ▸ hx))).2.1.differentiableAt
          one_ne_zero).hasDerivAt)
        (fun x _ => (hv₁_cd.differentiable two_ne_zero x).hasDerivAt)
        (hu'_cont.intervalIntegrable_of_Icc ha'b') (hv₁'_cont.intervalIntegrable a' b'),
        hχ_zR b' (by dsimp [b']; linarith), hχ_zL a' (by dsimp [a']; linarith)]; simp
    calc ∫ x in a'..b', d * deriv (fun t => deriv χ t * h t) x * u x
        = d * ∫ x in a'..b', u x * deriv (fun t => deriv χ t * h t) x := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x _ => by ring
      _ = ∫ x in a'..b', -(d * deriv χ x * h x * deriv u x) := by
          rw [hev, intervalIntegral.integral_neg, mul_neg, ← intervalIntegral.integral_const_mul]
          congr 1; exact intervalIntegral.integral_congr fun x _ => by ring
  have hi_ibp : IntervalIntegrable (fun x => -(d * deriv χ x * h x * deriv u x)) volume a' b' :=
    ((((continuousOn_const.mul hχ'_cd.continuous.continuousOn).mul
      hh_cd.continuous.continuousOn).mul hu'_cont).neg).intervalIntegrable_of_Icc ha'b'
  have h1top : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by simp
  have herr_int : -δ ≤ ∫ x in a'..b', -(d * deriv χ x * h x * deriv u x) +
      d * deriv h x * deriv χ x * u x - c * h x * deriv χ x * u x := by
    let C_err := (d * M₁ + |c| * M₀) * K * (2 * k * ε)
    have hC_int : IntervalIntegrable (fun x => -(C_err * (deriv χ₁ x - deriv χ₂ x))) volume a' b' :=
      ((continuousOn_const.mul ((hχ₁_cd.continuous_deriv h1top).continuousOn.sub
        (hχ₂_cd.continuous_deriv h1top).continuousOn)).neg).intervalIntegrable_of_Icc ha'b'
    have h1 := intervalIntegral.integral_mono_on ha'b' hC_int
      ((hi_ibp.add hi3).sub hi4) fun x hx => by
      have hux := hu x (hsub_oo hx)
      have hpos2 : 0 ≤ d * deriv h x * deriv χ x * u x := by
        rcases lt_or_ge x (a + ε) with h1 | h1; · simp [hχ_zL x h1]
        rcases le_or_gt x (a + 2 * ε) with h2 | h2
        · rw [hχ_lt x (by linarith)]
          exact mul_nonneg (mul_nonneg (mul_nonneg hd.le (hh₁_pos x ⟨h1, h2⟩)) (hχ₁_der x)) hux.1
        rcases lt_or_ge x (b - 2 * ε) with h3 | h3; · simp [hχ_zM x ⟨h2, h3⟩]
        rcases le_or_gt x (b - ε) with h4 | h4
        · rw [hχ_gt x (by linarith)]
          calc 0 ≤ d * (deriv h x * deriv χ₂ x) * u x := mul_nonneg (mul_nonneg hd.le
              (mul_nonneg_of_nonpos_of_nonpos (hh₁_neg x ⟨h3, h4⟩) (hχ₂_der x))) hux.1
            _ = _ := by ring
        · simp [hχ_zR x h4]
      have hbd : |-(d * deriv χ x * h x * deriv u x) - c * h x * deriv χ x * u x| ≤
          C_err * (deriv χ₁ x - deriv χ₂ x) := by
        by_cases hne : deriv χ x = 0
        · simp only [hne, mul_zero, zero_mul, neg_zero, sub_zero, abs_zero]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr ((hχ₂_der x).trans (hχ₁_der x)))
        · have hhx := hh_small x hne; have hm0 := hux.2.2.1; have hm1 := hux.2.2.2
          calc |-(d * deriv χ x * h x * deriv u x) - c * h x * deriv χ x * u x|
              ≤ |d * deriv χ x * h x * deriv u x| + |c * h x * deriv χ x * u x| :=
                (abs_sub _ _).trans_eq (by simp [abs_neg])
            _ = d * |deriv χ x| * |h x| * |deriv u x| + |c| * |h x| * |deriv χ x| * |u x| := by
                simp only [abs_mul, abs_of_pos hd]
            _ ≤ d * |deriv χ x| * (K * (2 * k * ε)) * M₁ +
              |c| * (K * (2 * k * ε)) * |deriv χ x| * M₀ := by gcongr
            _ = C_err * (deriv χ₁ x - deriv χ₂ x) := by dsimp [C_err]; rw [hχ_abs x]; ring
      linarith [(neg_le_abs _).trans hbd]
    have hχ₁_int : ∫ x in a'..b', deriv χ₁ x = 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => ((hχ₁_cd.differentiable (by simp)) x).hasDerivAt)
        ((hχ₁_cd.continuous_deriv h1top).intervalIntegrable a' b'),
        hχ₁_1 b' (by dsimp [b']; linarith), hχ₁_0 a' (by dsimp [a']; linarith), sub_zero]
    have hχ₂_int : ∫ x in a'..b', deriv χ₂ x = -1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => ((hχ₂_cd.differentiable (by simp)) x).hasDerivAt)
        ((hχ₂_cd.continuous_deriv h1top).intervalIntegrable a' b'),
        hχ₂_0 b' (by dsimp [b']; linarith), hχ₂_1 a' (by dsimp [a']; linarith)]; ring
    have h2 : (∫ x in a'..b', -(C_err * (deriv χ₁ x - deriv χ₂ x))) =
        -(4 * (d * M₁ + |c| * M₀) * K * k * ε) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((hχ₁_cd.continuous_deriv h1top).intervalIntegrable a' b')
          ((hχ₂_cd.continuous_deriv h1top).intervalIntegrable a' b'), hχ₁_int, hχ₂_int]
      dsimp [C_err]; ring
    have hKke : 0 ≤ K * k * ε := by positivity
    have h3 : 4 * (d * M₁ + |c| * M₀) * K * k * ε ≤ δ :=
      (show 4 * (d * M₁ + |c| * M₀) * K * k * ε ≤ B * ε by dsimp [B]; nlinarith).trans hBε
    linarith
  have hadd_err : (∫ x in a'..b', -(d * deriv χ x * h x * deriv u x) +
        d * deriv h x * deriv χ x * u x - c * h x * deriv χ x * u x) =
      (∫ x in a'..b', -(d * deriv χ x * h x * deriv u x)) +
        (∫ x in a'..b', d * deriv h x * deriv χ x * u x) -
          (∫ x in a'..b', c * h x * deriv χ x * u x) := by
    rw [intervalIntegral.integral_sub (hi_ibp.add hi3) hi4,
      intervalIntegral.integral_add hi_ibp hi3]
  have hmu_eq : ∫ x in a'..b', -μ * (η x * u x) = -μ * ∫ x in a'..b', η x * u x :=
    intervalIntegral.integral_const_mul _ _
  dsimp [μ, k, L] at hmu_eq heq_int ⊢
  linarith [heq_int, hibp, hadd_err, hmu_eq, herr_int]

private def planeMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem planeMeasEquiv_symm_measurePreserving :
    MeasurePreserving planeMeasEquiv.symm (volume.prod volume) volume :=
  ((MeasureTheory.measurePreserving_finTwoArrow volume).symm).trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

private theorem integral_box_eq_iterated {a₁ b₁ a₂ b₂ : ℝ} {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : Integrable F volume)
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), ¬(p 0 ∈ Ioo a₁ b₁ ∧ p 1 ∈ Ioo a₂ b₂) → F p = 0) :
    (∫ p in box2D a₁ b₁ a₂ b₂, F p) = ∫ y in Ioo a₂ b₂, ∫ x in Ioo a₁ b₁, F !₂[x, y] := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have h_eq : (fun xy : ℝ × ℝ => F !₂[xy.1, xy.2]) = F ∘ planeMeasEquiv.symm :=
    funext fun xy => congrArg F (by ext i; fin_cases i <;> rfl)
  have hint : Integrable (fun xy : ℝ × ℝ => F !₂[xy.1, xy.2]) (volume.prod volume) :=
    h_eq ▸ (planeMeasEquiv_symm_measurePreserving.integrable_comp_emb
      planeMeasEquiv.symm.measurableEmbedding).mpr hF
  have hcomp : ∫ xy : ℝ × ℝ, F !₂[xy.1, xy.2] ∂(volume.prod volume) =
      ∫ p : EuclideanSpace ℝ (Fin 2), F p := by
    rw [h_eq]; exact planeMeasEquiv_symm_measurePreserving.integral_comp
      planeMeasEquiv.symm.measurableEmbedding F
  have hprod : ∫ xy : ℝ × ℝ, F !₂[xy.1, xy.2] ∂(volume.prod volume) =
      ∫ y : ℝ, ∫ x : ℝ, F !₂[x, y] := MeasureTheory.integral_prod_symm _ hint
  rw [← hcomp, hprod, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    integral_eq_zero_of_ae (ae_of_all _ fun x => hsupp !₂[x, y] fun h => hy h.2)]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hsupp !₂[x, y] fun h => hx h.1).symm

private def swap2D : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun p => !₂[p 1, p 0], invFun := fun p => !₂[p 1, p 0],
      left_inv := fun p => by ext i; fin_cases i <;> rfl,
      right_inv := fun p => by ext i; fin_cases i <;> rfl,
      map_add' := fun p q => by ext i; fin_cases i <;> rfl,
      map_smul' := fun r p => by ext i; fin_cases i <;> rfl }
  norm_map' := fun p => by
    change ‖(!₂[p 1, p 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖p‖
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    congr 1
    exact add_comm _ _

private theorem hasFDerivAt_prod {η₁ η₂ : ℝ → ℝ} (h₁ : ContDiff ℝ 1 η₁) (h₂ : ContDiff ℝ 1 η₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => η₁ (z 0) * η₂ (z 1))
      ((deriv η₁ (p 0) * η₂ (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (η₁ (p 0) * deriv η₂ (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have d₁ := (h₁.differentiable one_ne_zero (p 0)).hasDerivAt.comp_hasFDerivAt p π₀.hasFDerivAt
  have d₂ := (h₂.differentiable one_ne_zero (p 1)).hasDerivAt.comp_hasFDerivAt p π₁.hasFDerivAt
  exact (d₁.mul d₂).congr_fderiv (by ext v; simp [π₀, π₁]; ring)

private theorem fderiv_prod_apply_e1 {η₁ η₂ : ℝ → ℝ} (h₁ : ContDiff ℝ 1 η₁) (h₂ : ContDiff ℝ 1 η₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) => η₁ (z 0) * η₂ (z 1)) p !₂[1, 0] =
      deriv η₁ (p 0) * η₂ (p 1) := by
  rw [(hasFDerivAt_prod h₁ h₂ p).fderiv]; simp

private theorem laplacian_prod_apply {η₁ η₂ : ℝ → ℝ} (h₁ : ContDiff ℝ 2 η₁) (h₂ : ContDiff ℝ 2 η₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun z : EuclideanSpace ℝ (Fin 2) => η₁ (z 0) * η₂ (z 1)) p =
      deriv (deriv η₁) (p 0) * η₂ (p 1) + η₁ (p 0) * deriv (deriv η₂) (p 1) := by
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => η₁ (z 0) * η₂ (z 1)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hΦ2 : ContDiff ℝ (1 + 1) Φ :=
    (h₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      (h₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hdf : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
    (hΦ2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p
  have h1' : ContDiff ℝ 1 (deriv η₁) := (h₁ : ContDiff ℝ (1 + 1) η₁).deriv'
  have h2' : ContDiff ℝ 1 (deriv η₂) := (h₂ : ContDiff ℝ (1 + 1) η₂).deriv'
  have h0eq : (fun y => fderiv ℝ Φ y (b 0)) = fun y => deriv η₁ (y 0) * η₂ (y 1) := by
    ext y; rw [(hasFDerivAt_prod (h₁.of_le (by norm_num))
      (h₂.of_le (by norm_num)) y).fderiv]; simp [b]
  have h1eq : (fun y => fderiv ℝ Φ y (b 1)) = fun y => η₁ (y 0) * deriv η₂ (y 1) := by
    ext y; rw [(hasFDerivAt_prod (h₁.of_le (by norm_num))
      (h₂.of_le (by norm_num)) y).fderiv]; simp [b]
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf, Fin.sum_univ_two, h0eq, h1eq,
    (hasFDerivAt_prod h1' (h₂.of_le (by norm_num)) p).fderiv,
    (hasFDerivAt_prod (h₁.of_le (by norm_num)) h2' p).fderiv]
  simp [b]

private theorem integral_testFunction_fderiv_e1_eq {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (_h₂ : a₂ < b₂)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S)
    (hVS : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} ⊆ S)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 1 ψ S)
    (Φ : TestFunction ⟨box2D a₁ b₁ a₂ b₂, isOpen_box2D a₁ b₁ a₂ b₂⟩ ℝ ⊤) :
    ∫ p in box2D a₁ b₁ a₂ b₂, Φ p * fderiv ℝ ψ p !₂[1, 0] =
      -∫ p in box2D a₁ b₁ a₂ b₂, fderiv ℝ Φ p !₂[1, 0] * ψ p := by
  let B := box2D a₁ b₁ a₂ b₂
  have hB_open := isOpen_box2D a₁ b₁ a₂ b₂
  have hBS : B ⊆ S := fun p hp => hVS ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hfd_cont : ContinuousOn (fun p => fderiv ℝ ψ p !₂[1, 0]) B :=
    ((hψ.continuousOn_fderivWithin hS.uniqueDiffOn le_rfl).congr
      fun p hp => (fderivWithin_of_isOpen hS hp).symm).mono hBS |>.clm_apply continuousOn_const
  let F₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => Φ p * fderiv ℝ ψ p !₂[1, 0]
  let F₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => fderiv ℝ Φ p !₂[1, 0] * ψ p
  have hF₁_supp : ∀ p ∉ B, F₁ p = 0 := fun p hp => by
    simp [F₁, image_eq_zero_of_notMem_tsupport fun h => hp (Φ.tsupport_subset h)]
  have hF₂_supp : ∀ p ∉ B, F₂ p = 0 := fun p hp => by
    have hev := notMem_tsupport_iff_eventuallyEq.mp fun h => hp (Φ.tsupport_subset h)
    simp [F₂, hev.fderiv_eq]
  have hF₁_int : Integrable F₁ volume :=
    (continuous_mul_of_tsupport_subset hB_open Φ.continuous Φ.tsupport_subset
      hfd_cont).integrable_of_hasCompactSupport Φ.hasCompactSupport.mul_right
  have hF₂_int : Integrable F₂ volume := by
    have hts : tsupport (fun p => fderiv ℝ Φ p !₂[1, 0]) ⊆ B :=
      (tsupport_subset_of_vanish (isClosed_tsupport _) fun p hp => by
        simp [(notMem_tsupport_iff_eventuallyEq.mp hp).fderiv_eq]).trans Φ.tsupport_subset
    have hc2 : Continuous (fun p => fderiv ℝ Φ p !₂[1, 0]) :=
      ((Φ.contDiff.of_le (by simp)
        : ContDiff ℝ 1 _).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (fun p => fderiv ℝ Φ p !₂[1, 0]) :=
      HasCompactSupport.of_support_subset_isCompact Φ.hasCompactSupport.isCompact
        fun p hp => by
          by_contra hpΦ
          exact hp (by
            simp [((notMem_tsupport_iff_eventuallyEq
              (f := (Φ : EuclideanSpace ℝ (Fin 2) → ℝ))).mp hpΦ).fderiv_eq])
    exact (continuous_mul_of_tsupport_subset hB_open hc2 hts
      (hψ.continuousOn.mono hBS)).integrable_of_hasCompactSupport hcs.mul_right
  rw [integral_box_eq_iterated hF₁_int hF₁_supp, integral_box_eq_iterated hF₂_int hF₂_supp,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h₁.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h₁.le]
  let u : ℝ → ℝ := fun x => ψ !₂[x, y]
  let v : ℝ → ℝ := fun x => Φ !₂[x, y]
  have hline : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (!₂[t, y] : EuclideanSpace ℝ (Fin 2))) !₂[1,
    0] x :=
    fun x => by
      rw [show (fun t : ℝ => (!₂[t, y] : EuclideanSpace ℝ (Fin 2))) =
        fun t => !₂[0, y] + t • !₂[1, 0] from funext fun t => by ext i; fin_cases i <;> simp]
      simpa using ((hasDerivAt_id x).smul_const (!₂[1,
        0] : EuclideanSpace ℝ (Fin 2))).const_add !₂[0, y]
  have hu_d : ∀ x ∈ Set.uIcc a₁ b₁, HasDerivAt u (fderiv ℝ ψ !₂[x, y] !₂[1, 0]) x :=
    fun x hx => ((hψ.differentiableOn one_ne_zero).differentiableAt
      (hS.mem_nhds (hVS ⟨Set.uIcc_of_le h₁.le ▸ hx,
        Ioo_subset_Icc_self hy⟩))).hasFDerivAt.comp_hasDerivAt
      x (hline x)
  have hv_d : ∀ x ∈ Set.uIcc a₁ b₁, HasDerivAt v (fderiv ℝ Φ !₂[x, y] !₂[1, 0]) x :=
    fun x _ => ((Φ.contDiff.differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt
      x (hline x)
  have hu_int : IntervalIntegrable (fun x => fderiv ℝ ψ !₂[x, y] !₂[1, 0]) volume a₁ b₁ :=
    (((hψ.continuousOn_fderivWithin hS.uniqueDiffOn le_rfl).congr
      fun p hp => (fderivWithin_of_isOpen hS hp).symm).clm_apply continuousOn_const |>.comp
      (Continuous.continuousOn (by fun_prop))
      fun x hx => hVS ⟨hx, Ioo_subset_Icc_self hy⟩).intervalIntegrable_of_Icc h₁.le
  have hv_int : IntervalIntegrable (fun x => fderiv ℝ Φ !₂[x, y] !₂[1, 0]) volume a₁ b₁ :=
    (((Φ.contDiff.of_le (by simp) : ContDiff ℝ 1 _).continuous_fderiv one_ne_zero).clm_apply
      continuous_const |>.comp
      (by fun_prop : Continuous fun x : ℝ => (!₂[x,
        y] : EuclideanSpace ℝ (Fin 2)))).intervalIntegrable a₁ b₁
  have hvb : v b₁ = 0 := image_eq_zero_of_notMem_tsupport (f := (Φ : EuclideanSpace ℝ (Fin 2) → ℝ))
    fun h => (Φ.tsupport_subset h).1.2.ne (by simp)
  have hva : v a₁ = 0 := image_eq_zero_of_notMem_tsupport (f := (Φ : EuclideanSpace ℝ (Fin 2) → ℝ))
    fun h => (Φ.tsupport_subset h).1.1.ne (by simp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hu_int hv_int
  simp only [u, v, hvb, hva, mul_zero, sub_zero, zero_sub] at hibp
  have h1 : (∫ x in a₁..b₁, Φ !₂[x, y] * fderiv ℝ ψ !₂[x, y] !₂[1, 0]) =
      ∫ x in a₁..b₁, fderiv ℝ ψ !₂[x, y] !₂[1, 0] * Φ !₂[x, y] :=
    intervalIntegral.integral_congr fun x _ => mul_comm _ _
  have h2 : (∫ x in a₁..b₁, fderiv ℝ Φ !₂[x, y] !₂[1, 0] * ψ !₂[x, y]) =
      ∫ x in a₁..b₁, ψ !₂[x, y] * fderiv ℝ Φ !₂[x, y] !₂[1, 0] :=
    intervalIntegral.integral_congr fun x _ => mul_comm _ _
  linarith

private theorem box_integrable_prod {a₁ b₁ a₂ b₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hVS : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} ⊆ S)
    (hψ : ContDiffOn ℝ 1 ψ S) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hs₁ : tsupport f₁ ⊆ Ioo a₁ b₁) (hs₂ : tsupport f₂ ⊆ Ioo a₂ b₂) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) => (f₁ (p 0) * f₂ (p 1)) * ψ p) volume :=
  (continuous_mul_of_tsupport_subset (isOpen_box2D a₁ b₁ a₂ b₂)
    ((hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
      (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
    (tsupport_prod_subset_box hs₁ hs₂)
    (hψ.continuousOn.mono fun _ hp => hVS ⟨Ioo_subset_Icc_self hp.1,
      Ioo_subset_Icc_self hp.2⟩)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_box2D a₁ b₁ a₂ b₂) fun _ hp =>
      ⟨Ioo_subset_Icc_self (hs₁ (subset_closure (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))),
       Ioo_subset_Icc_self (hs₂ (subset_closure (right_ne_zero_of_mul (left_ne_zero_of_mul hp))))⟩)

private theorem box_integral_x_bound {a₁ b₁ a₂ b₂ : ℝ}
    {g₁ η₁ η₂ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hVS : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} ⊆ S)
    (hψ : ContDiffOn ℝ 1 ψ S) (hg₁ : Continuous g₁) (hη₁ : Continuous η₁) (hη₂ : Continuous η₂)
    (hs₁ : tsupport η₁ ⊆ Ioo a₁ b₁) (hsg : tsupport g₁ ⊆ Ioo a₁ b₁) (hs₂ : tsupport η₂ ⊆ Ioo a₂ b₂)
    (hη₂_nn : ∀ y, 0 ≤ η₂ y) {μ A : ℝ}
    (h1d : ∀ y ∈ Ioo a₂ b₂, -μ * (∫ x in Ioo a₁ b₁, η₁ x * ψ !₂[x, y]) - A ≤
      ∫ x in Ioo a₁ b₁, g₁ x * ψ !₂[x, y]) :
    -μ * (∫ p in box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * η₂ (p 1)) * ψ p) - A * (∫ y in Ioo a₂ b₂, η₂ y) ≤
      ∫ p in box2D a₁ b₁ a₂ b₂, (g₁ (p 0) * η₂ (p 1)) * ψ p := by
  have hΦ_int := box_integrable_prod hVS hψ hη₁ hη₂ hs₁ hs₂
  have hg_int := box_integrable_prod hVS hψ hg₁ hη₂ hsg hs₂
  have hΦ_supp : ∀ p ∉ box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * η₂ (p 1)) * ψ p = 0 := fun p hp => by
    by_contra hne; exact hp ⟨hs₁ (subset_closure (left_ne_zero_of_mul (left_ne_zero_of_mul hne))),
      hs₂ (subset_closure (right_ne_zero_of_mul (left_ne_zero_of_mul hne)))⟩
  have hg_supp : ∀ p ∉ box2D a₁ b₁ a₂ b₂, (g₁ (p 0) * η₂ (p 1)) * ψ p = 0 := fun p hp => by
    by_contra hne; exact hp ⟨hsg (subset_closure (left_ne_zero_of_mul (left_ne_zero_of_mul hne))),
      hs₂ (subset_closure (right_ne_zero_of_mul (left_ne_zero_of_mul hne)))⟩
  rw [integral_box_eq_iterated hΦ_int hΦ_supp, integral_box_eq_iterated hg_int hg_supp]
  have hxy_symm : ∀ xy : ℝ × ℝ, (!₂[xy.1, xy.2] : EuclideanSpace ℝ (Fin 2)) =
      planeMeasEquiv.symm xy := fun xy => by ext i; fin_cases i <;> rfl
  have h_eqΦ : (fun xy : ℝ × ℝ => (η₁ xy.1 * η₂ xy.2) * ψ !₂[xy.1, xy.2]) =
      (fun p => (η₁ (p 0) * η₂ (p 1)) * ψ p) ∘ planeMeasEquiv.symm :=
    funext fun xy => by rw [hxy_symm xy]; rfl
  have h_eqg : (fun xy : ℝ × ℝ => (g₁ xy.1 * η₂ xy.2) * ψ !₂[xy.1, xy.2]) =
      (fun p => (g₁ (p 0) * η₂ (p 1)) * ψ p) ∘ planeMeasEquiv.symm :=
    funext fun xy => by rw [hxy_symm xy]; rfl
  have h1 : IntegrableOn (fun y => η₂ y * ∫ x in Ioo a₁ b₁, η₁ x * ψ !₂[x, y]) (Ioo a₂ b₂) :=
    ((h_eqΦ ▸ (planeMeasEquiv_symm_measurePreserving.integrable_comp_emb
      planeMeasEquiv.symm.measurableEmbedding).mpr hΦ_int).integral_prod_right).integrableOn
      |>.congr_fun
      (fun y _ => by
        have hstep : (∫ x in Ioo a₁ b₁, η₁ x * ψ !₂[x, y]) = ∫ x, η₁ x * ψ !₂[x, y] :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport (f := η₁) fun h => hx (hs₁ h), zero_mul]
        rw [hstep, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by ring))
      measurableSet_Ioo
  have h2 : IntegrableOn (fun y => ∫ x in Ioo a₁ b₁, (g₁ x * η₂ y) * ψ !₂[x, y]) (Ioo a₂ b₂) :=
    ((h_eqg ▸ (planeMeasEquiv_symm_measurePreserving.integrable_comp_emb
      planeMeasEquiv.symm.measurableEmbedding).mpr hg_int).integral_prod_right).integrableOn
      |>.congr_fun
      (fun y _ => by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport (f := g₁) fun h => hx (hsg h), zero_mul, zero_mul])
      measurableSet_Ioo
  have hη₂_int : IntegrableOn η₂ (Ioo a₂ b₂) :=
    hη₂.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmono := setIntegral_mono_on ((h1.const_mul (-μ)).sub (hη₂_int.const_mul A)) h2
    measurableSet_Ioo fun y hy => by
      have hmul := mul_le_mul_of_nonneg_left (h1d y hy) (hη₂_nn y)
      rw [show ∫ x in Ioo a₁ b₁, (g₁ x * η₂ y) * ψ !₂[x, y] =
          η₂ y * ∫ x in Ioo a₁ b₁, g₁ x * ψ !₂[x, y] from by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring]
      change -μ * (η₂ y * ∫ x in Ioo a₁ b₁, η₁ x * ψ !₂[x, y]) - A * η₂ y ≤
        η₂ y * ∫ x in Ioo a₁ b₁, g₁ x * ψ !₂[x, y]
      linarith
  have hlhs : -μ * (∫ y in Ioo a₂ b₂, ∫ x in Ioo a₁ b₁, (η₁ (!₂[x, y] 0) * η₂ (!₂[x, y] 1)) *
      ψ !₂[x, y]) - A * (∫ y in Ioo a₂ b₂, η₂ y) =
      ∫ y in Ioo a₂ b₂, -μ * (η₂ y * ∫ x in Ioo a₁ b₁, η₁ x * ψ !₂[x, y]) - A * η₂ y := by
    rw [integral_sub (h1.const_mul (-μ)) (hη₂_int.const_mul A), integral_const_mul,
      integral_const_mul]
    congr 2; refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by simp; ring
  rw [hlhs]; exact hmono

private theorem box_integral_y_bound {a₁ b₁ a₂ b₂ : ℝ}
    {g₂ η₁ η₂ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hVS : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} ⊆ S)
    (hψ : ContDiffOn ℝ 1 ψ S) (hg₂ : Continuous g₂) (hη₁ : Continuous η₁) (hη₂ : Continuous η₂)
    (hs₁ : tsupport η₁ ⊆ Ioo a₁ b₁) (hs₂ : tsupport η₂ ⊆ Ioo a₂ b₂) (hsg : tsupport g₂ ⊆ Ioo a₂ b₂)
    (hη₁_nn : ∀ x, 0 ≤ η₁ x) {μ A : ℝ}
    (h1d : ∀ x ∈ Ioo a₁ b₁, -μ * (∫ y in Ioo a₂ b₂, η₂ y * ψ !₂[x, y]) - A ≤
      ∫ y in Ioo a₂ b₂, g₂ y * ψ !₂[x, y]) :
    -μ * (∫ p in box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * η₂ (p 1)) * ψ p) - A * (∫ x in Ioo a₁ b₁, η₁ x) ≤
      ∫ p in box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * g₂ (p 1)) * ψ p := by
  have hpre : swap2D ⁻¹' box2D a₁ b₁ a₂ b₂ = box2D a₂ b₂ a₁ b₁ := by
    ext p; simp [box2D, swap2D, and_comm]
  have h1 := swap2D.measurePreserving.setIntegral_preimage_emb
    swap2D.toHomeomorph.measurableEmbedding
    (fun p => (η₁ (p 0) * η₂ (p 1)) * ψ p) (box2D a₁ b₁ a₂ b₂)
  have h2 := swap2D.measurePreserving.setIntegral_preimage_emb
    swap2D.toHomeomorph.measurableEmbedding
    (fun p => (η₁ (p 0) * g₂ (p 1)) * ψ p) (box2D a₁ b₁ a₂ b₂)
  rw [hpre] at h1 h2
  have hbx := box_integral_x_bound (S := swap2D ⁻¹' S) (ψ := ψ ∘ swap2D)
    (fun p hp => hVS ⟨hp.2, hp.1⟩) (hψ.comp swap2D.contDiff.contDiffOn fun _ hp => hp)
    hg₂ hη₂ hη₁ hs₂ hsg hs₁ hη₁_nn fun x hx => by
      simpa [swap2D, mul_comm] using h1d x hx
  have he1 : (∫ p in box2D a₂ b₂ a₁ b₁, (η₂ (p 0) * η₁ (p 1)) * (ψ ∘ swap2D) p) =
      ∫ p in box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * η₂ (p 1)) * ψ p := by
    rw [← h1]; refine setIntegral_congr_fun (isOpen_box2D a₂ b₂ a₁ b₁).measurableSet fun p _ => ?_
    dsimp [swap2D]; ring
  have he2 : (∫ p in box2D a₂ b₂ a₁ b₁, (g₂ (p 0) * η₁ (p 1)) * (ψ ∘ swap2D) p) =
      ∫ p in box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * g₂ (p 1)) * ψ p := by
    rw [← h2]; refine setIntegral_congr_fun (isOpen_box2D a₂ b₂ a₁ b₁).measurableSet fun p _ => ?_
    dsimp [swap2D]; ring
  rw [he1, he2] at hbx; exact hbx

/-- Product-test-function integration inequality for `WeakFieldLe` on a 2D rectangle. -/
theorem integral_weakFieldLe_prod_le {d c m lam a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) {q : ℝ → ℝ} (hm : ∀ x ∈ Ioo a₁ b₁, m ≤ q x)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_open : IsOpen S)
    (hS : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} ⊆ S)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_cd : ContDiffOn ℝ 1 ψ S)
    (hψ_wkp : MemWkpLocOn 3 2 S ψ) (hψ_nn : ∀ p ∈ S, 0 ≤ ψ p)
    (hL : WeakFieldLe d c q lam S ψ) {η₁ η₂ : ℝ → ℝ}
    (hη₁_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) η₁) (hη₂_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) η₂)
    (hs₁ : tsupport η₁ ⊆ Ioo a₁ b₁) (hs₂ : tsupport η₂ ⊆ Ioo a₂ b₂)
    (hη₁_nn : ∀ x, 0 ≤ η₁ x) (hη₂_nn : ∀ y, 0 ≤ η₂ y) {μ₁ μ₂ A₁ A₂ : ℝ}
    (hx_bd : ∀ y ∈ Ioo a₂ b₂, -μ₁ * (∫ x in Ioo a₁ b₁, η₁ x * ψ !₂[x, y]) - A₁ ≤
      ∫ x in Ioo a₁ b₁, (d * deriv (deriv η₁) x - c * deriv η₁ x) * ψ !₂[x, y])
    (hy_bd : ∀ x ∈ Ioo a₁ b₁, -μ₂ * (∫ y in Ioo a₂ b₂, η₂ y * ψ !₂[x, y]) - A₂ ≤
      ∫ y in Ioo a₂ b₂, (d * deriv (deriv η₂) y) * ψ !₂[x, y]) :
    (lam + m - μ₁ - μ₂) * (∫ p in box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * η₂ (p 1)) * ψ p) ≤
      A₁ * (∫ y in Ioo a₂ b₂, η₂ y) + A₂ * (∫ x in Ioo a₁ b₁, η₁ x) := by
  let B := box2D a₁ b₁ a₂ b₂
  let K_box : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂}
  have hB_open := isOpen_box2D a₁ b₁ a₂ b₂
  have hK_comp := isCompact_box2D a₁ b₁ a₂ b₂
  have hB_bdd : IsBounded B :=
    hK_comp.isBounded.subset fun p hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hB_cl : closure B ⊆ K_box := closure_minimal
    (fun p hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  let Φ_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => η₁ (p 0) * η₂ (p 1)
  have hΦ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ_fn :=
    (hη₁_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      (hη₂_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hΦ_csupp : HasCompactSupport Φ_fn :=
    HasCompactSupport.of_support_subset_isCompact hK_comp
      fun p hp => ⟨Ioo_subset_Icc_self (hs₁ (subset_closure (left_ne_zero_of_mul hp))),
        Ioo_subset_Icc_self (hs₂ (subset_closure (right_ne_zero_of_mul hp)))⟩
  let V : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨B, hB_open⟩
  let Φ : TestFunction V ℝ ⊤ := ⟨Φ_fn, hΦ_cd, hΦ_csupp, tsupport_prod_subset_box hs₁ hs₂⟩
  obtain ⟨w, hw⟩ := (memWkpLocOn_iff.mp hψ_wkp) V hB_bdd (hB_cl.trans hS)
  obtain ⟨htr_int, htr_eq⟩ := integral_testFunction_trace_eq hB_bdd w hw Φ
  have hfd_eq := integral_testFunction_fderiv_e1_eq h₁ h₂ hS_open hS hψ_cd Φ
  have hBS : B ⊆ S := fun p hp => hS ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hfd_int : IntegrableOn (fun p => Φ p * fderiv ℝ ψ p !₂[1, 0]) B :=
    ((continuous_mul_of_tsupport_subset hB_open Φ.continuous Φ.tsupport_subset
      (((hψ_cd.continuousOn_fderivWithin hS_open.uniqueDiffOn le_rfl).congr
        fun p hp => (fderivWithin_of_isOpen hS_open hp).symm).mono hBS |>.clm_apply
        continuousOn_const)).integrable_of_hasCompactSupport
      Φ.hasCompactSupport.mul_right).integrableOn
  have hΦψ_int : IntegrableOn (fun p => Φ p * ψ p) B :=
    (box_integrable_prod hS hψ_cd hη₁_cd.continuous hη₂_cd.continuous hs₁ hs₂).integrableOn
  have hsub_ae : ∀ᵐ p ∂volume.restrict B,
      Φ p * (d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.Wkp.iteratedGradient 1 w p) +
        c * fderiv ℝ ψ p !₂[1, 0] + (m + lam) * ψ p) ≤ 0 := by
    filter_upwards [weakFieldLe_iff.mp hL V w hBS hw,
      ae_restrict_mem hB_open.measurableSet] with p hp hpB
    have hΦp : 0 ≤ Φ p := mul_nonneg (hη₁_nn _) (hη₂_nn _)
    have hψp : 0 ≤ ψ p := hψ_nn p (hBS hpB)
    have hmp : m ≤ q (p 0) := hm (p 0) hpB.1
    have h1 : (m + lam) * ψ p ≤ (q (p 0) + lam) * ψ p :=
      mul_le_mul_of_nonneg_right (by linarith) hψp
    exact mul_nonpos_of_nonneg_of_nonpos hΦp (by linarith)
  have hi1 : IntegrableOn (fun p => d * (Φ p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (TauCeti.Wkp.iteratedGradient 1 w p))) B := htr_int.const_mul d
  have hi2 : IntegrableOn (fun p => c * (Φ p * fderiv ℝ ψ p !₂[1, 0])) B := hfd_int.const_mul c
  have hi12 : IntegrableOn (fun p => d * (Φ p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (TauCeti.Wkp.iteratedGradient 1 w p)) + c * (Φ p * fderiv ℝ ψ p !₂[1, 0])) B :=
    hi1.add hi2
  have hi3 : IntegrableOn (fun p => (m + lam) * (Φ p * ψ p)) B :=
    hΦψ_int.const_mul (m + lam)
  have hnonpos := integral_nonpos_of_ae hsub_ae
  have hsplit : (∫ p in B, Φ p * (d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (TauCeti.Wkp.iteratedGradient 1 w p) + c * fderiv ℝ ψ p !₂[1, 0] + (m + lam) * ψ p)) =
      d * (∫ p in B, Δ (⇑Φ) p * ψ p) - c * (∫ p in B, fderiv ℝ Φ p !₂[1, 0] * ψ p) +
        (m + lam) * (∫ p in B, Φ p * ψ p) := by
    dsimp [V] at htr_eq
    rw [show (fun p => Φ p * (d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (TauCeti.Wkp.iteratedGradient 1 w p) + c * fderiv ℝ ψ p !₂[1, 0] + (m + lam) * ψ p)) =
        fun p => (d * (Φ p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (TauCeti.Wkp.iteratedGradient 1 w p)) + c * (Φ p * fderiv ℝ ψ p !₂[1, 0])) +
          (m + lam) * (Φ p * ψ p) from funext fun p => by ring,
      integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, htr_eq, hfd_eq]
    ring
  have hη₁d2 : ContDiff ℝ 2 η₁ := hη₁_cd.of_le (by norm_num)
  have hη₂d2 : ContDiff ℝ 2 η₂ := hη₂_cd.of_le (by norm_num)
  have hη₁''_c : Continuous (deriv (deriv η₁)) :=
    (hη₁d2 : ContDiff ℝ (1 + 1) η₁).deriv'.continuous_deriv le_rfl
  have hη₂''_c : Continuous (deriv (deriv η₂)) :=
    (hη₂d2 : ContDiff ℝ (1 + 1) η₂).deriv'.continuous_deriv le_rfl
  let g₁ : ℝ → ℝ := fun x => d * deriv (deriv η₁) x - c * deriv η₁ x
  let g₂ : ℝ → ℝ := fun y => d * deriv (deriv η₂) y
  have hg₁_c : Continuous g₁ :=
    (continuous_const.mul hη₁''_c).sub (continuous_const.mul (hη₁_cd.continuous_deriv (by simp)))
  have hg₂_c : Continuous g₂ := continuous_const.mul hη₂''_c
  have hsg₁ : tsupport g₁ ⊆ Ioo a₁ b₁ :=
    (tsupport_subset_of_vanish (isClosed_tsupport _) fun x hx => by
    have hev := notMem_tsupport_iff_eventuallyEq.mp hx
    simp [g₁, hev.deriv_eq,
      (hev.deriv.trans (Eventually.of_forall fun _ => deriv_const _ 0)).deriv_eq]).trans hs₁
  have hsg₂ : tsupport g₂ ⊆ Ioo a₂ b₂ :=
    (tsupport_subset_of_vanish (isClosed_tsupport _) fun y hy => by
    have hev := notMem_tsupport_iff_eventuallyEq.mp hy
    simp [g₂, (hev.deriv.trans (Eventually.of_forall fun _ => deriv_const _ 0)).deriv_eq]).trans hs₂
  have hbx := box_integral_x_bound hS hψ_cd hg₁_c hη₁_cd.continuous hη₂_cd.continuous hs₁ hsg₁ hs₂
    hη₂_nn hx_bd
  have hby := box_integral_y_bound hS hψ_cd hg₂_c hη₁_cd.continuous hη₂_cd.continuous hs₁ hs₂ hsg₂
    hη₁_nn hy_bd
  have hΔ_ts : tsupport (Δ (⇑Φ)) ⊆ B :=
    (tsupport_subset_of_vanish (isClosed_tsupport _) fun p hp => by
    have hev := notMem_tsupport_iff_eventuallyEq.mp hp
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ => 0 from rfl,
      InnerProductSpace.laplacian_const]; rfl).trans Φ.tsupport_subset
  have hfd_ts : tsupport (fun p => fderiv ℝ Φ p !₂[1, 0]) ⊆ B :=
    (tsupport_subset_of_vanish (isClosed_tsupport _) fun p hp => by
      simp [(notMem_tsupport_iff_eventuallyEq.mp hp).fderiv_eq]).trans Φ.tsupport_subset
  have hΔ_c : Continuous (Δ (⇑Φ)) := by
    rw [show (Δ (⇑Φ)) = fun p => deriv (deriv η₁) (p 0) * η₂ (p 1) +
      η₁ (p 0) * deriv (deriv η₂) (p 1) from funext fun p => laplacian_prod_apply hη₁d2 hη₂d2 p]
    exact ((hη₁''_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
      (hη₂_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).add
      ((hη₁_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
      (hη₂''_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  have hΔ_int : IntegrableOn (fun p => d * (Δ (⇑Φ) p * ψ p)) B :=
    ((continuous_mul_of_tsupport_subset hB_open hΔ_c hΔ_ts
      (hψ_cd.continuousOn.mono hBS)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_comp fun p hp =>
        ⟨Ioo_subset_Icc_self (hΔ_ts (subset_closure hp)).1,
         Ioo_subset_Icc_self (hΔ_ts (subset_closure hp)).2⟩).mul_right).integrableOn.const_mul d
  have hfc_int : IntegrableOn (fun p => c * (fderiv ℝ Φ p !₂[1, 0] * ψ p)) B :=
    ((continuous_mul_of_tsupport_subset hB_open
      (((Φ.contDiff.of_le (by simp) : ContDiff ℝ 1 _).continuous_fderiv one_ne_zero).clm_apply
        continuous_const) hfd_ts (hψ_cd.continuousOn.mono hBS)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_comp fun p hp =>
        ⟨Ioo_subset_Icc_self (hfd_ts (subset_closure hp)).1,
         Ioo_subset_Icc_self (hfd_ts (subset_closure hp)).2⟩).mul_right).integrableOn.const_mul c
  have hgx_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) => (g₁ (p 0) * η₂ (p 1)) * ψ p) B :=
    (box_integrable_prod hS hψ_cd hg₁_c hη₂_cd.continuous hsg₁ hs₂).integrableOn
  have hgy_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) => (η₁ (p 0) * g₂ (p 1)) * ψ p) B :=
    (box_integrable_prod hS hψ_cd hη₁_cd.continuous hg₂_c hs₁ hsg₂).integrableOn
  have hcomb : d * (∫ p in B, Δ (⇑Φ) p * ψ p) - c * (∫ p in B, fderiv ℝ Φ p !₂[1, 0] * ψ p) =
      (∫ p in B, (g₁ (p 0) * η₂ (p 1)) * ψ p) + (∫ p in B, (η₁ (p 0) * g₂ (p 1)) * ψ p) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hΔ_int hfc_int,
      ← integral_add hgx_int hgy_int]
    refine setIntegral_congr_fun hB_open.measurableSet fun p _ => ?_
    dsimp [g₁, g₂, Φ, Φ_fn]
    rw [laplacian_prod_apply hη₁d2 hη₂d2 p,
      fderiv_prod_apply_e1 (hη₁_cd.of_le (by norm_num)) (hη₂_cd.of_le (by norm_num)) p]; ring
  have hΦ_eq : (∫ p in B, Φ p * ψ p) =
      ∫ p in box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * η₂ (p 1)) * ψ p := rfl
  have hgx_eq : (∫ p in B, (g₁ (p 0) * η₂ (p 1)) * ψ p) =
      ∫ p in box2D a₁ b₁ a₂ b₂, (g₁ (p 0) * η₂ (p 1)) * ψ p := rfl
  have hgy_eq : (∫ p in B, (η₁ (p 0) * g₂ (p 1)) * ψ p) =
      ∫ p in box2D a₁ b₁ a₂ b₂, (η₁ (p 0) * g₂ (p 1)) * ψ p := rfl
  rw [hΦ_eq] at hsplit
  rw [hgx_eq, hgy_eq] at hcomb
  linarith [hnonpos, hsplit, hcomb, hbx, hby]

/-! ### Box Bounds and Subsolution Boundedness -/

private theorem weakRoadLe_box_bound {D c mu nu lam a b : ℝ} (hD : 0 < D) (hab : a < b)
    {U : Set ℝ} (hU : Icc a b ⊆ U) {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cd : ContDiffOn ℝ 1 φ (Icc a b)) (hφ_wkp : MemWkpLocOn 3 2 U φ)
    (hφ_nn : ∀ x ∈ Ioo a b, 0 ≤ φ x) (hφ_pos : ∃ x₀ ∈ Ioo a b, φ x₀ ≠ 0)
    (hnu : ∀ x ∈ Ioo a b, 0 ≤ nu * ψ !₂[x, 0]) (hR : WeakRoadLe D c mu nu lam φ ψ) :
    lam ≤ mu + c ^ 2 / (4 * D) + D * (π / (b - a)) ^ 2 := by
  by_contra! hgt
  set gap := lam - (mu + c ^ 2 / (4 * D) + D * (π / (b - a)) ^ 2)
  have hgap : 0 < gap := sub_pos.mpr hgt
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hφ_pos
  have hx₀_pos : 0 < φ x₀ := lt_of_le_of_ne (hφ_nn x₀ hx₀) (Ne.symm hx₀_ne)
  set ε₀ := min (x₀ - a) (b - x₀) / 4
  have hε₀ : 0 < ε₀ := div_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)) (by norm_num)
  have hε₀b : a + 2 * ε₀ < b - 2 * ε₀ := by
    have : 4 * ε₀ ≤ x₀ - a := by dsimp [ε₀]; linarith [min_le_left (x₀ - a) (b - x₀)]
    linarith [hx₀.2]
  let w₀ : ℝ → ℝ := fun x => Real.exp (c * x / (2 * D)) * Real.sin (π * (x - a) / (b - a))
  let I₀ := ∫ x in Ioo (a + ε₀) (b - ε₀), w₀ x * φ x
  have hsub₀ : Ioo (a + ε₀) (b - ε₀) ⊆ Ioo a b :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub₀_cc : Icc (a + ε₀) (b - ε₀) ⊆ Icc a b :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hw₀_cont : Continuous w₀ := by fun_prop
  have hg₀_int : IntegrableOn (fun x => w₀ x * φ x) (Ioo (a + ε₀) (b - ε₀)) :=
    ((hw₀_cont.continuousOn.mul (hφ_cd.continuousOn.mono hsub₀_cc)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hg₀_nn : 0 ≤ᵐ[volume.restrict (Ioo (a + ε₀) (b - ε₀))] fun x => w₀ x * φ x := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => ?_)
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_))
      (hφ_nn x (hsub₀ hx))
    · exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hx.1])) (sub_pos.mpr hab).le
    · rw [div_le_iff₀ (sub_pos.mpr hab)]; nlinarith [Real.pi_pos, hx.2]
  have hx₀_mem₀ : x₀ ∈ Ioo (a + ε₀) (b - ε₀) := by
    have h1 : 4 * ε₀ ≤ x₀ - a := by dsimp [ε₀]; linarith [min_le_left (x₀ - a) (b - x₀)]
    have h2 : 4 * ε₀ ≤ b - x₀ := by dsimp [ε₀]; linarith [min_le_right (x₀ - a) (b - x₀)]
    exact ⟨by linarith, by linarith⟩
  have hx₀_pos₀ : 0 < w₀ x₀ * φ x₀ := by
    refine mul_pos (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)) hx₀_pos
    · exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hx₀.1)) (sub_pos.mpr hab)
    · rw [div_lt_iff₀ (sub_pos.mpr hab)]; nlinarith [Real.pi_pos, hx₀.2]
  have hI₀ : 0 < I₀ := setIntegral_pos_of_continuous isOpen_Ioo hg₀_int hg₀_nn hx₀_mem₀
    ((hw₀_cont.continuousAt).mul ((hφ_cd.continuousOn.continuousWithinAt
      (Ioo_subset_Icc_self hx₀)).continuousAt (Icc_mem_nhds hx₀.1 hx₀.2))) hx₀_pos₀
  obtain ⟨M₀, hM₀_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cd.continuousOn
  have hφ'_cont : ContinuousOn (derivWithin φ (Icc a b)) (Icc a b) :=
    hφ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  obtain ⟨M₁, hM₁_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'_cont
  obtain ⟨η, hη_cd, htsupp, hη_nn, hη_mid, _, hη_ibp⟩ :=
    integral_cutoff_secondDeriv_sub_drift_le hD hab c (max M₀ 0) (max M₁ 0)
      (le_max_right M₀ 0) (le_max_right M₁ 0) (half_pos (mul_pos hgap hI₀)) hε₀ hε₀b
  have hφ_prop : ∀ x ∈ Ioo a b, 0 ≤ φ x ∧ ContDiffAt ℝ 1 φ x ∧ |φ x| ≤ max M₀ 0 ∧
    |deriv φ x| ≤ max M₁ 0 :=
    fun x hx => by
      refine ⟨hφ_nn x hx, hφ_cd.contDiffAt (Icc_mem_nhds hx.1 hx.2),
        (hM₀_bd x (Ioo_subset_Icc_self hx)).trans (le_max_left M₀ 0), ?_⟩
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact (hM₁_bd x (Ioo_subset_Icc_self hx)).trans (le_max_left M₁ 0)
  have hibp := hη_ibp φ hφ_prop
  have hηφ_int : IntegrableOn (fun x => η x * φ x) (Ioo a b) :=
    ((continuous_mul_of_tsupport_subset isOpen_Ioo hη_cd.continuous htsupp
      (hφ_cd.continuousOn.mono Ioo_subset_Icc_self)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (subset_closure.trans (htsupp.trans Ioo_subset_Icc_self))).mul_right).integrableOn
  have hI₀_le : I₀ ≤ ∫ x in Ioo a b, η x * φ x := by
    have heq : I₀ = ∫ x in Ioo (a + ε₀) (b - ε₀), η x * φ x :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [hη_mid x (Ioo_subset_Icc_self hx)]
    rw [heq]
    exact setIntegral_mono_set hηφ_int ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun x hx => mul_nonneg (hη_nn x) (hφ_nn x hx))) (Eventually.of_forall hsub₀)
  let V : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  obtain ⟨w, hw⟩ := (memWkpLocOn_iff.mp hφ_wkp) V (Metric.isBounded_Ioo a b)
    (by dsimp [V]; rw [closure_Ioo hab.ne]; exact hU)
  let Φ : TestFunction V ℝ ⊤ := ⟨η, hη_cd, HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (subset_closure.trans (htsupp.trans Ioo_subset_Icc_self)), htsupp⟩
  obtain ⟨htr_int, htr_eq⟩ := integral_testFunction_trace_eq (Metric.isBounded_Ioo a b) w hw Φ
  have hΔη : ∀ x, Δ (⇑Φ) x = deriv (deriv η) x := fun x => by
    rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]; rfl
  have hdrift_int : IntegrableOn (fun x => η x * deriv φ x) (Ioo a b) :=
    ((hη_cd.continuous.continuousOn.mul hφ'_cont).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun
      (fun x hx => by
        simp only [Pi.mul_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)])
      measurableSet_Ioo
  have hdrift_eq : ∫ x in Ioo a b, η x * deriv φ x = -∫ x in Ioo a b, deriv η x * φ x := by
    obtain ⟨a', ha', b', hb', hsub_ts⟩ :
        ∃ a', a < a' ∧ ∃ b', b' < b ∧ tsupport η ⊆ Icc a' b' := by
      have hK : IsCompact (tsupport η) :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (htsupp.trans Ioo_subset_Icc_self)
      rcases eq_empty_or_nonempty (tsupport η) with hemp | hne
      · refine ⟨(a + b) / 2, by linarith, (a + b) / 2, by linarith, ?_⟩
        rw [hemp]; exact empty_subset _
      · obtain ⟨x_min, hx_min, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
        obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hne continuousOn_id
        exact ⟨x_min, (htsupp hx_min).1, x_max, (htsupp hx_max).2,
          fun x hx => ⟨hmin hx, hmax hx⟩⟩
    let a'' := (a + min a' ((a + b) / 2)) / 2
    let b'' := (max b' ((a + b) / 2) + b) / 2
    have hmin_lt : a < min a' ((a + b) / 2) := lt_min ha' (by linarith)
    have hmax_lt : max b' ((a + b) / 2) < b := max_lt hb' (by linarith)
    have hmin_le : min a' ((a + b) / 2) ≤ (a + b) / 2 := min_le_right _ _
    have hle_max : (a + b) / 2 ≤ max b' ((a + b) / 2) := le_max_right _ _
    have ha'' : a < a'' := by dsimp [a'']; linarith
    have ha''_lt : a'' < a' := by
      have : min a' ((a + b) / 2) ≤ a' := min_le_left _ _
      dsimp [a'']; linarith
    have hb'' : b'' < b := by dsimp [b'']; linarith
    have hb'_lt : b' < b'' := by
      have : b' ≤ max b' ((a + b) / 2) := le_max_left _ _
      dsimp [b'']; linarith
    have ha''b'' : a'' ≤ b'' := by dsimp [a'', b'']; linarith
    have hsub_oo : Icc a'' b'' ⊆ Ioo a b :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hts_ioc : tsupport η ⊆ Ioc a'' b'' :=
      hsub_ts.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hη_z : ∀ x ∉ tsupport η, η x = 0 ∧ deriv η x = 0 := fun x hx =>
      let hev := notMem_tsupport_iff_eventuallyEq.mp hx
      ⟨hev.eq_of_nhds, hev.deriv_eq.trans (deriv_const x 0)⟩
    have hηa'' : η a'' = 0 :=
      (hη_z a'' fun h => by linarith [ha''_lt, (hsub_ts h).1]).1
    have hηb'' : η b'' = 0 :=
      (hη_z b'' fun h => by linarith [hb'_lt, (hsub_ts h).2]).1
    have hφ'_oo : ContinuousOn (deriv φ) (Ioo a b) :=
      (hφ'_cont.mono Ioo_subset_Icc_self).congr fun x hx =>
        (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx => ((hφ_cd.contDiffAt (Icc_mem_nhds
        (hsub_oo (Set.uIcc_of_le ha''b'' ▸ hx)).1
        (hsub_oo (Set.uIcc_of_le ha''b'' ▸ hx)).2)).differentiableAt one_ne_zero).hasDerivAt)
      (fun x _ => (hη_cd.differentiable (by simp) x).hasDerivAt)
      ((hφ'_oo.mono hsub_oo).intervalIntegrable_of_Icc ha''b'')
      ((hη_cd.continuous_deriv (by simp)).intervalIntegrable a'' b'')
    simp only [hηa'', hηb'', mul_zero, sub_zero] at hibp1
    have hL_eq : ∫ x in Ioo a b, η x * deriv φ x = ∫ x in a''..b'', deriv φ x * η x := by
      rw [intervalIntegral.integral_of_le ha''b'']
      have h1 : ∫ x in Ioo a b, η x * deriv φ x = ∫ x, η x * deriv φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [(hη_z x fun h => hx (htsupp h)).1]
      have h2 : ∫ x in Ioc a'' b'', deriv φ x * η x = ∫ x, deriv φ x * η x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [(hη_z x fun h => hx (hts_ioc h)).1]
      rw [h1, h2]; exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have hR_eq : ∫ x in Ioo a b, deriv η x * φ x = ∫ x in a''..b'', φ x * deriv η x := by
      rw [intervalIntegral.integral_of_le ha''b'']
      have h1 : ∫ x in Ioo a b, deriv η x * φ x = ∫ x, deriv η x * φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [(hη_z x fun h => hx (htsupp h)).2]
      have h2 : ∫ x in Ioc a'' b'', φ x * deriv η x = ∫ x, φ x * deriv η x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [(hη_z x fun h => hx (hts_ioc h)).2]
      rw [h1, h2]; exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [hL_eq, hR_eq, hibp1]; ring
  have hsub_ae : ∀ᵐ x ∂volume.restrict (Ioo a b),
      η x * (D * LinearMap.trace ℝ ℝ (TauCeti.Wkp.iteratedGradient 1 w x) +
        c * deriv φ x + (lam - mu) * φ x) ≤ 0 := by
    filter_upwards [weakRoadLe_iff.mp hR V w hw, ae_restrict_mem measurableSet_Ioo] with x hx hxV
    exact mul_nonpos_of_nonneg_of_nonpos (hη_nn x) (by linarith [hnu x hxV])
  have hint1 : IntegrableOn (fun x => D * (Φ x * LinearMap.trace ℝ ℝ
      (TauCeti.Wkp.iteratedGradient 1 w x))) (Ioo a b) := htr_int.const_mul D
  have hint2 : IntegrableOn (fun x => c * (η x * deriv φ x)) (Ioo a b) := hdrift_int.const_mul c
  have hint12 : IntegrableOn (fun x => D * (Φ x * LinearMap.trace ℝ ℝ
      (TauCeti.Wkp.iteratedGradient 1 w x)) + c * (η x * deriv φ x)) (Ioo a b) :=
    hint1.add hint2
  have hint3 : IntegrableOn (fun x => (lam - mu) * (η x * φ x)) (Ioo a b) :=
    hηφ_int.const_mul (lam - mu)
  have hint_nonpos := integral_nonpos_of_ae hsub_ae
  have hsplit : (∫ x in Ioo a b, η x * (D * LinearMap.trace ℝ ℝ
      (TauCeti.Wkp.iteratedGradient 1 w x) + c * deriv φ x + (lam - mu) * φ x)) =
      D * (∫ x in Ioo a b, deriv (deriv η) x * φ x) -
        c * (∫ x in Ioo a b, deriv η x * φ x) + (lam - mu) * (∫ x in Ioo a b, η x * φ x) := by
    have hfun : (fun x => η x * (D * LinearMap.trace ℝ ℝ (TauCeti.Wkp.iteratedGradient 1 w x) +
        c * deriv φ x + (lam - mu) * φ x)) =
        fun x => (D * (Φ x * LinearMap.trace ℝ ℝ (TauCeti.Wkp.iteratedGradient 1 w x)) +
          c * (η x * deriv φ x)) + (lam - mu) * (η x * φ x) :=
      funext fun x => by dsimp [Φ]; ring
    dsimp [V] at htr_eq
    rw [hfun, integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul, htr_eq, hdrift_eq]
    simp only [hΔη]; ring
  have hη''_cont : Continuous (deriv (deriv η)) :=
    ((hη_cd.of_le (by norm_num) : ContDiff ℝ (1 + 1) η).deriv'.continuous_deriv le_rfl)
  have hcomb : (∫ x in Ioo a b, (D * deriv (deriv η) x - c * deriv η x) * φ x) =
      D * (∫ x in Ioo a b, deriv (deriv η) x * φ x) - c * (∫ x in Ioo a b, deriv η x * φ x) := by
    have ha1 : IntegrableOn (fun x => D * (deriv (deriv η) x * φ x)) (Ioo a b) :=
      ((continuousOn_const.mul (hη''_cont.continuousOn.mul hφ_cd.continuousOn)).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have ha2 : IntegrableOn (fun x => c * (deriv η x * φ x)) (Ioo a b) :=
      ((continuousOn_const.mul ((hη_cd.continuous_deriv (by simp)).continuousOn.mul
        hφ_cd.continuousOn)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [show (fun x => (D * deriv (deriv η) x - c * deriv η x) * φ x) = fun x =>
        D * (deriv (deriv η) x * φ x) - c * (deriv η x * φ x) from funext fun x => by ring,
      integral_sub ha1 ha2, integral_const_mul, integral_const_mul]
  have hle_zero : gap * (∫ x in Ioo a b, η x * φ x) - gap * I₀ / 2 ≤ 0 := by
    dsimp [gap] at hibp ⊢; linarith [hint_nonpos, hsplit, hcomb, hibp]
  nlinarith

/-- A priori upper bound on `λ` from `WeakRoadLe` on a bounded 1D interval `(a, b)`. -/
theorem exists_le_of_weakRoadLe_box {D c mu nu a b : ℝ} (hD : 0 < D) (hab : a < b) :
    ∃ C : ℝ, ∀ {U : Set ℝ} {lam : ℝ} {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ},
      Icc a b ⊆ U → ContDiffOn ℝ 1 φ (Icc a b) → MemWkpLocOn 3 2 U φ →
      (∀ x ∈ Ioo a b, 0 ≤ φ x) → (∃ x ∈ Ioo a b, φ x ≠ 0) →
      (∀ x ∈ Ioo a b, 0 ≤ nu * ψ !₂[x, 0]) →
      WeakRoadLe D c mu nu lam φ ψ → lam ≤ C :=
  ⟨mu + c ^ 2 / (4 * D) + D * (π / (b - a)) ^ 2,
    fun hU hcd hwkp hnn hpos hnu hR => weakRoadLe_box_bound hD hab hU hcd hwkp hnn hpos hnu hR⟩

/-- Along a unit-speed line in an open set `S`, a `C¹` function `ψ` is `C¹` with derivative
bounded by the operator norm bound on `fderiv ℝ ψ`. -/
theorem contDiffAt_and_abs_deriv_line_le {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsOpen S) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 1 ψ S)
    {M : ℝ} (p₀ v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : p₀ + t • v ∈ S) (hM : ‖fderiv ℝ ψ (p₀ + t • v)‖ ≤ M) :
    ContDiffAt ℝ 1 (fun s : ℝ => ψ (p₀ + s • v)) t ∧
      |deriv (fun s : ℝ => ψ (p₀ + s • v)) t| ≤ M := by
  have hline_cd : ContDiff ℝ 1 (fun s : ℝ => p₀ + s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_d : HasDerivAt (fun s : ℝ => p₀ + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p₀
  have hfd := ((hψ.differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds ht)).hasFDerivAt
  refine ⟨(hψ.contDiffAt (hS.mem_nhds ht)).comp t hline_cd.contDiffAt, ?_⟩
  rw [show (fun s : ℝ => ψ (p₀ + s • v)) = ψ ∘ fun s => p₀ + s • v from rfl,
    (hfd.comp_hasDerivAt t hline_d).deriv, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ ψ (p₀ + t • v) v‖ ≤ ‖fderiv ℝ ψ (p₀ + t • v)‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ _
    _ ≤ M := by rw [hv, mul_one]; exact hM

/-- Explicit upper bound on `λ` for a nonnegative nontrivial `WeakFieldLe` subsolution on a
rectangle `[a₁, b₁] × [a₂, b₂]`. -/
theorem weakFieldLe_box_bound {d c m lam a₁ b₁ a₂ b₂ : ℝ} (hd : 0 < d)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) {q : ℝ → ℝ} (hm : ∀ x ∈ Ioo a₁ b₁, m ≤ q x)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_open : IsOpen S)
    (hS : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} ⊆ S)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_cd : ContDiffOn ℝ 1 ψ S)
    (hψ_wkp : MemWkpLocOn 3 2 S ψ) (hψ_nn : ∀ p ∈ S, 0 ≤ ψ p)
    (hψ_pos : ∃ p₀ : EuclideanSpace ℝ (Fin 2), p₀ 0 ∈ Ioo a₁ b₁ ∧ p₀ 1 ∈ Ioo a₂ b₂ ∧ ψ p₀ ≠ 0)
    (hL : WeakFieldLe d c q lam S ψ) :
    lam ≤ -m + c ^ 2 / (4 * d) + d * (π / (b₁ - a₁)) ^ 2 + d * (π / (b₂ - a₂)) ^ 2 := by
  by_contra! hgt
  set gap := lam - (-m + c ^ 2 / (4 * d) + d * (π / (b₁ - a₁)) ^ 2 + d * (π / (b₂ - a₂)) ^ 2)
  have hgap : 0 < gap := sub_pos.mpr hgt
  set μ₁ := c ^ 2 / (4 * d) + d * (π / (b₁ - a₁)) ^ 2
  set μ₂ := d * (π / (b₂ - a₂)) ^ 2
  obtain ⟨p₀, hp₀₁, hp₀₂, hp₀_ne⟩ := hψ_pos
  set x₀ := p₀ 0; set y₀ := p₀ 1
  have hp₀_pos : 0 < ψ p₀ :=
    lt_of_le_of_ne (hψ_nn p₀ (hS ⟨Ioo_subset_Icc_self hp₀₁,
      Ioo_subset_Icc_self hp₀₂⟩)) (Ne.symm hp₀_ne)
  set ε₁ := min (x₀ - a₁) (b₁ - x₀) / 4; set ε₂ := min (y₀ - a₂) (b₂ - y₀) / 4
  have hε₁ : 0 < ε₁ := div_pos (lt_min (sub_pos.mpr hp₀₁.1) (sub_pos.mpr hp₀₁.2)) (by norm_num)
  have hε₂ : 0 < ε₂ := div_pos (lt_min (sub_pos.mpr hp₀₂.1) (sub_pos.mpr hp₀₂.2)) (by norm_num)
  have hε₁b : a₁ + 2 * ε₁ < b₁ - 2 * ε₁ := by
    have : 4 * ε₁ ≤ x₀ - a₁ := by dsimp [ε₁]; linarith [min_le_left (x₀ - a₁) (b₁ - x₀)]
    linarith [hp₀₁.2]
  have hε₂b : a₂ + 2 * ε₂ < b₂ - 2 * ε₂ := by
    have : 4 * ε₂ ≤ y₀ - a₂ := by dsimp [ε₂]; linarith [min_le_left (y₀ - a₂) (b₂ - y₀)]
    linarith [hp₀₂.2]
  let w₁ : ℝ → ℝ := fun x => Real.exp (c * x / (2 * d)) * Real.sin (π * (x - a₁) / (b₁ - a₁))
  let w₂ : ℝ → ℝ := fun y => Real.sin (π * (y - a₂) / (b₂ - a₂))
  let B := box2D a₁ b₁ a₂ b₂
  let B₀ := box2D (a₁ + ε₁) (b₁ - ε₁) (a₂ + ε₂) (b₂ - ε₂)
  let K_box : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂}
  have hB₀_open := isOpen_box2D (a₁ + ε₁) (b₁ - ε₁) (a₂ + ε₂) (b₂ - ε₂)
  have hK_comp := isCompact_box2D a₁ b₁ a₂ b₂
  have hB₀_sub : B₀ ⊆ B := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hw_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => w₁ (p 0) * w₂ (p 1)) := by fun_prop
  let I₀ := ∫ p in B₀, (w₁ (p 0) * w₂ (p 1)) * ψ p
  have hg₀_int : IntegrableOn (fun p => (w₁ (p 0) * w₂ (p 1)) * ψ p) B₀ :=
    ((hw_cont.continuousOn.mul (hψ_cd.continuousOn.mono hS)).integrableOn_compact
      hK_comp).mono_set fun p hp => ⟨Ioo_subset_Icc_self (hB₀_sub hp).1,
        Ioo_subset_Icc_self (hB₀_sub hp).2⟩
  have hg₀_nn : 0 ≤ᵐ[volume.restrict B₀] fun p => (w₁ (p 0) * w₂ (p 1)) * ψ p := by
    refine (ae_restrict_iff' hB₀_open.measurableSet).mpr (ae_of_all _ fun p hp => ?_)
    refine mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hp.1.1])) (sub_pos.mpr h₁).le)
        (by rw [div_le_iff₀ (sub_pos.mpr h₁)]; nlinarith [Real.pi_pos, hp.1.2])))
      (Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hp.2.1])) (sub_pos.mpr h₂).le)
        (by rw [div_le_iff₀ (sub_pos.mpr h₂)]; nlinarith [Real.pi_pos, hp.2.2])))
      (hψ_nn p (hS ⟨Ioo_subset_Icc_self (hB₀_sub hp).1, Ioo_subset_Icc_self (hB₀_sub hp).2⟩))
  have hp₀_B₀ : p₀ ∈ B₀ := by
    have hx1 : 4 * ε₁ ≤ x₀ - a₁ := by dsimp [ε₁]; linarith [min_le_left (x₀ - a₁) (b₁ - x₀)]
    have hx2 : 4 * ε₁ ≤ b₁ - x₀ := by dsimp [ε₁]; linarith [min_le_right (x₀ - a₁) (b₁ - x₀)]
    have hy1 : 4 * ε₂ ≤ y₀ - a₂ := by dsimp [ε₂]; linarith [min_le_left (y₀ - a₂) (b₂ - y₀)]
    have hy2 : 4 * ε₂ ≤ b₂ - y₀ := by dsimp [ε₂]; linarith [min_le_right (y₀ - a₂) (b₂ - y₀)]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hp₀_wpos : 0 < (w₁ (p₀ 0) * w₂ (p₀ 1)) * ψ p₀ := by
    refine mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos Real.pi_pos (sub_pos.mpr hp₀₁.1)) (sub_pos.mpr h₁))
      (by rw [div_lt_iff₀ (sub_pos.mpr h₁)]; nlinarith [Real.pi_pos, hp₀₁.2])))
      (Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos Real.pi_pos (sub_pos.mpr hp₀₂.1)) (sub_pos.mpr h₂))
        (by rw [div_lt_iff₀ (sub_pos.mpr h₂)]; nlinarith [Real.pi_pos, hp₀₂.2]))) hp₀_pos
  have hI₀ : 0 < I₀ := setIntegral_pos_of_continuous hB₀_open hg₀_int hg₀_nn hp₀_B₀
    ((hw_cont.continuousAt).mul ((hψ_cd.continuousOn.continuousWithinAt
      (hS ⟨Ioo_subset_Icc_self hp₀₁, Ioo_subset_Icc_self hp₀₂⟩)).continuousAt
      (hS_open.mem_nhds (hS ⟨Ioo_subset_Icc_self hp₀₁, Ioo_subset_Icc_self hp₀₂⟩)))) hp₀_wpos
  obtain ⟨M₀, hM₀_bd⟩ := hK_comp.exists_bound_of_continuousOn (hψ_cd.continuousOn.mono hS)
  obtain ⟨M₁, hM₁_bd⟩ := hK_comp.exists_bound_of_continuousOn
    (((hψ_cd.continuousOn_fderivWithin hS_open.uniqueDiffOn le_rfl).congr
      fun p hp => (fderivWithin_of_isOpen hS_open hp).symm).mono hS)
  let K_exp := max (Real.exp (c * a₁ / (2 * d))) (Real.exp (c * b₁ / (2 * d)))
  have hK_exp : 0 < K_exp := lt_max_of_lt_left (Real.exp_pos _)
  set K₁ := (b₁ - a₁) * K_exp + 1; set K₂ := (b₂ - a₂) + 1
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  set A₁ := gap * I₀ / (4 * K₂); set A₂ := gap * I₀ / (4 * K₁)
  obtain ⟨η₁, hη₁_cd, hs₁, hη₁_nn, hη₁_mid, hη₁_ub, hη₁_ibp⟩ :=
    integral_cutoff_secondDeriv_sub_drift_le hd h₁ c (max M₀ 0) (max M₁ 0)
      (le_max_right M₀ 0) (le_max_right M₁ 0) (by positivity : 0 < A₁) hε₁ hε₁b
  obtain ⟨η₂, hη₂_cd, hs₂, hη₂_nn, hη₂_mid, hη₂_ub, hη₂_ibp⟩ :=
    integral_cutoff_secondDeriv_sub_drift_le hd h₂ 0 (max M₀ 0) (max M₁ 0)
      (le_max_right M₀ 0) (le_max_right M₁ 0) (by positivity : 0 < A₂) hε₂ hε₂b
  have hη₁_int_le : ∫ x in Ioo a₁ b₁, η₁ x ≤ K₁ := by
    have hle := setIntegral_mono_on (hη₁_cd.continuous.continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) (integrableOn_const (hs := measure_Ioo_lt_top.ne) :
        IntegrableOn (fun _ : ℝ => K_exp) (Ioo a₁ b₁))
      measurableSet_Ioo fun x hx => (hη₁_ub x hx).trans (by
        rcases le_total 0 c with hc0 | hc0
        · exact le_max_of_le_right (Real.exp_le_exp.mpr (by gcongr; exact hx.2.le))
        · exact le_max_of_le_left (Real.exp_le_exp.mpr
            ((div_le_div_iff_of_pos_right (by positivity)).2 (by nlinarith [hx.1]))))
    rw [setIntegral_const, Real.volume_real_Ioo_of_le h₁.le, smul_eq_mul] at hle; linarith
  have hη₂_int_le : ∫ y in Ioo a₂ b₂, η₂ y ≤ K₂ := by
    have hle := setIntegral_mono_on (hη₂_cd.continuous.continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) (integrableOn_const (hs := measure_Ioo_lt_top.ne) :
        IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo a₂ b₂))
      measurableSet_Ioo fun y hy => (hη₂_ub y hy).trans_eq (by simp)
    rw [setIntegral_const, Real.volume_real_Ioo_of_le h₂.le, smul_eq_mul, mul_one] at hle; linarith
  have he1_norm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have he2_norm : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hmain := integral_weakFieldLe_prod_le h₁ h₂ hm hS_open hS hψ_cd hψ_wkp hψ_nn hL
    hη₁_cd hη₂_cd hs₁ hs₂ hη₁_nn hη₂_nn
    (fun y hy => hη₁_ibp (fun x => ψ !₂[x, y]) fun x hx => by
      have hpK : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ K_box :=
        ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩
      have hpeq : (!₂[0, y] : EuclideanSpace ℝ (Fin 2)) + x • !₂[1, 0] = !₂[x, y] := by
        ext i; fin_cases i <;> simp
      have hl := contDiffAt_and_abs_deriv_line_le hS_open hψ_cd !₂[0, y] !₂[1, 0] he1_norm
        (hpeq ▸ hS hpK) (hpeq ▸ (hM₁_bd _ hpK).trans (le_max_left M₁ 0))
      rw [show (fun s : ℝ => ψ ((!₂[0, y] : EuclideanSpace ℝ (Fin 2)) + s • !₂[1, 0])) =
        fun s => ψ !₂[s, y] from funext fun s => by congr 1; ext i; fin_cases i <;> simp] at hl
      exact ⟨hψ_nn _ (hS hpK), hl.1, (hM₀_bd _ hpK).trans (le_max_left M₀ 0), hl.2⟩)
    (fun x hx => by
      have h2 := hη₂_ibp (fun y => ψ !₂[x, y]) fun y hy => by
        have hpK : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ K_box :=
          ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩
        have hpeq : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) + y • !₂[0, 1] = !₂[x, y] := by
          ext i; fin_cases i <;> simp
        have hl := contDiffAt_and_abs_deriv_line_le hS_open hψ_cd !₂[x, 0] !₂[0, 1] he2_norm
          (hpeq ▸ hS hpK) (hpeq ▸ (hM₁_bd _ hpK).trans (le_max_left M₁ 0))
        rw [show (fun s : ℝ => ψ ((!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) + s • !₂[0, 1])) =
          fun s => ψ !₂[x, s] from funext fun s => by congr 1; ext i; fin_cases i <;> simp] at hl
        exact ⟨hψ_nn _ (hS hpK), hl.1, (hM₀_bd _ hpK).trans (le_max_left M₀ 0), hl.2⟩
      have hμ2 : (0 : ℝ) ^ 2 / (4 * d) + d * (π / (b₂ - a₂)) ^ 2 = μ₂ := by dsimp [μ₂]; ring
      rw [hμ2] at h2; simpa using h2)
  have hΦψ_int : IntegrableOn (fun p => (η₁ (p 0) * η₂ (p 1)) * ψ p) B :=
    (box_integrable_prod hS hψ_cd hη₁_cd.continuous hη₂_cd.continuous hs₁ hs₂).integrableOn
  have hI₀_le : I₀ ≤ ∫ p in B, (η₁ (p 0) * η₂ (p 1)) * ψ p := by
    have heq : I₀ = ∫ p in B₀, (η₁ (p 0) * η₂ (p 1)) * ψ p :=
      setIntegral_congr_fun hB₀_open.measurableSet fun p hp => by
        rw [hη₁_mid (p 0) (Ioo_subset_Icc_self hp.1),
          hη₂_mid (p 1) (Ioo_subset_Icc_self hp.2)]; simp [w₁, w₂]
    rw [heq]
    exact setIntegral_mono_set hΦψ_int
      ((ae_restrict_iff' (isOpen_box2D a₁ b₁ a₂ b₂).measurableSet).mpr
        (ae_of_all _ fun p hp => mul_nonneg (mul_nonneg (hη₁_nn _) (hη₂_nn _))
          (hψ_nn p (hS ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩))))
      (Eventually.of_forall hB₀_sub)
  have herr1 : A₁ * (∫ y in Ioo a₂ b₂, η₂ y) ≤ gap * I₀ / 4 := by
    calc A₁ * (∫ y in Ioo a₂ b₂, η₂ y) ≤ A₁ * K₂ :=
      mul_le_mul_of_nonneg_left hη₂_int_le (by positivity)
      _ = gap * I₀ / 4 := by dsimp [A₁]; field_simp [hK₂.ne']
  have herr2 : A₂ * (∫ x in Ioo a₁ b₁, η₁ x) ≤ gap * I₀ / 4 := by
    calc A₂ * (∫ x in Ioo a₁ b₁, η₁ x) ≤ A₂ * K₁ :=
      mul_le_mul_of_nonneg_left hη₁_int_le (by positivity)
      _ = gap * I₀ / 4 := by dsimp [A₂]; field_simp [hK₁.ne']
  have hgap_eq : lam + m - μ₁ - μ₂ = gap := by dsimp [gap, μ₁, μ₂]; ring
  dsimp [B] at hI₀_le
  rw [hgap_eq] at hmain; nlinarith

/-- A priori upper bound on `λ` from `WeakFieldLe` on a bounded 2D rectangle. -/
theorem exists_le_of_weakFieldLe_box {d c : ℝ} {q : ℝ → ℝ} (hd : 0 < d)
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (hq : BddBelow (q '' Ioo a₁ b₁))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_open : IsOpen S)
    (hS : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} ⊆ S) :
    ∃ C : ℝ, ∀ {lam : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ},
      ContDiffOn ℝ 1 ψ S → MemWkpLocOn 3 2 S ψ → (∀ p ∈ S, 0 ≤ ψ p) →
      (∃ p : EuclideanSpace ℝ (Fin 2), p 0 ∈ Ioo a₁ b₁ ∧ p 1 ∈ Ioo a₂ b₂ ∧ ψ p ≠ 0) →
      WeakFieldLe d c q lam S ψ → lam ≤ C := by
  obtain ⟨m, hm⟩ := hq
  exact ⟨-m + c ^ 2 / (4 * d) + d * (π / (b₁ - a₁)) ^ 2 + d * (π / (b₂ - a₂)) ^ 2,
    fun hcd hwkp hnn hpos hL =>
      weakFieldLe_box_bound hd h₁ h₂ (fun x hx => hm ⟨x, hx, rfl⟩) hS_open hS hcd hwkp hnn hpos hL⟩

/-- Explicit upper bound on `λ` for a nonnegative nontrivial `WeakFieldLe` subsolution on the
upper half-plane using a square of half-width `R > 0`. -/
theorem weakFieldLe_upperHalfPlane_bound {d c m lam : ℝ} (hd : 0 < d)
    {q : ℝ → ℝ} (hm : ∀ x : ℝ, m ≤ q x) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_cd : ContDiffOn ℝ 1 ψ (closure upperHalfPlane))
    (hψ_wkp : MemWkpLocClosed 3 2 (closure upperHalfPlane) ψ)
    (hψ_nn : ∀ p ∈ closure upperHalfPlane, 0 ≤ ψ p)
    (hψ_pos : ∃ p₀ ∈ upperHalfPlane, ψ p₀ ≠ 0)
    (hL : WeakFieldLe d c q lam upperHalfPlane ψ) {R : ℝ} (hR : 0 < R) :
    lam ≤ -m + c ^ 2 / (4 * d) + 2 * d * (π / R) ^ 2 := by
  obtain ⟨p₀, hp₀, hp₀_ne⟩ := hψ_pos
  have hy₀ : 0 < p₀ 1 := mem_upperHalfPlane_iff.mp hp₀
  have h1 : p₀ 0 - R < p₀ 0 + R := by linarith
  have h2 : p₀ 1 / 2 < p₀ 1 + R := by linarith
  have hsub : {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc (p₀ 0 - R) (p₀ 0 + R) ∧ p 1 ∈ Icc (p₀ 1 / 2) (p₀ 1 + R)} ⊆ upperHalfPlane :=
    fun p hp => mem_upperHalfPlane_iff.mpr (by linarith [hp.2.1])
  have hbd := weakFieldLe_box_bound hd h1 h2 (fun x _ => hm x) isOpen_upperHalfPlane hsub
    (hψ_cd.mono subset_closure) (hψ_wkp.memWkpLocOn_of_subset subset_closure)
    (fun p hp => hψ_nn p (subset_closure hp)) ⟨p₀, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, hp₀_ne⟩ hL
  have hpi : 0 ≤ π / R := div_nonneg Real.pi_pos.le hR.le
  have hle1 : π / (p₀ 0 + R - (p₀ 0 - R)) ≤ π / R :=
    div_le_div_of_nonneg_left Real.pi_pos.le hR (by linarith)
  have hle2 : π / (p₀ 1 + R - p₀ 1 / 2) ≤ π / R :=
    div_le_div_of_nonneg_left Real.pi_pos.le hR (by linarith)
  have h01 : 0 ≤ π / (p₀ 0 + R - (p₀ 0 - R)) := div_nonneg Real.pi_pos.le (by linarith)
  have h02 : 0 ≤ π / (p₀ 1 + R - p₀ 1 / 2) := div_nonneg Real.pi_pos.le (by linarith)
  have hsq1 : (π / (p₀ 0 + R - (p₀ 0 - R))) ^ 2 ≤ (π / R) ^ 2 := by nlinarith
  have hsq2 : (π / (p₀ 1 + R - p₀ 1 / 2)) ^ 2 ≤ (π / R) ^ 2 := by nlinarith
  nlinarith

end PDE
