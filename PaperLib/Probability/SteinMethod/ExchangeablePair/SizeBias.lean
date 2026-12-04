module

public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.Distributions.ChenStein.Approximation
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Size-Bias Coupling Bounds for Poisson and Normal Approximation

Quantitative approximation inequalities derived from discrete and continuous size-bias couplings:
discrete Poisson total-variation bounds via the Chen–Stein method (with second-moment identity and
monotone-coupling variance corollary) and the continuous size-bias `1`-Wasserstein normal
approximation bound.

## Main declarations

* `ProbabilityTheory.IsDiscreteSizeBiasCoupling.tvDist_map_poissonMeasure_le`,
  `ProbabilityTheory.IsDiscreteSizeBiasCoupling.integrable_and_mul_integral_eq_sq`,
  `ProbabilityTheory.IsDiscreteSizeBiasCoupling.tvDist_map_poissonMeasure_le_of_ae_le`:
  discrete size-bias coupling total-variation bounds against `ProbabilityTheory.poissonMeasure`,
  automatic `L¹` integrability and second-moment identity, and monotone-coupling variance bound.
* `ProbabilityTheory.IsSizeBiasCoupling.wassersteinEDist_map_sub_div_gaussianReal_le`:
  continuous size-bias coupling $W_1$ normal approximation bound.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Size-Bias Coupling Bounds for Poisson and Normal Approximation -/

section SizeBiasBounds

private lemma abs_sub_sub_mul_deriv_le_mul_sq {f : ℝ → ℝ} {C : ℝ}
    (hf : ContDiff ℝ 1 f) (hC : ∀ u v, |deriv f u - deriv f v| ≤ C * |u - v|) (x y : ℝ) :
    |f y - f x - (y - x) * deriv f x| ≤ (C / 2) * (y - x) ^ 2 := by
  have hbound (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ε * (f y - f x - (y - x) * deriv f x) ≤ (C / 2) * (y - x) ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ (C / 2) * (u - x) ^ 2 - ε * (f u - f x - (u - x) * deriv f x)
    have hψ_hd : ∀ u, HasDerivAt ψ (C * (u - x) - ε * (deriv f u - deriv f x)) u := fun u ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (C / 2) * (s - x) ^ 2) (C * (u - x)) u :=
        ((((hasDerivAt_id' u).sub_const x).pow 2).const_mul (C / 2)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ f s - f x - (s - x) * deriv f x)
          (deriv f u - deriv f x) u :=
        (((hf.differentiable_one u).hasDerivAt.sub_const (f x)).sub
          (((hasDerivAt_id' u).sub_const x).mul_const (deriv f x))).congr_deriv (by ring)
      exact hd1.sub (hd2.const_mul ε)
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rcases le_total x y with hxy | hyx
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x
          rw [abs_of_pos (sub_pos.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ C * (s - x) := by
            rw [abs_mul, hε_abs, one_mul]; exact hstep
          linarith [le_abs_self (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm self_mem_Ici hxy hxy
      dsimp only [ψ] at h0; linarith
    · have hm := antitoneOn_of_deriv_nonpos (convex_Iic x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Iic] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x
          rw [abs_of_neg (sub_neg.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ -(C * (s - x)) := by
            rw [abs_mul, hε_abs, one_mul]; linarith
          linarith [neg_abs_le (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm hyx self_mem_Iic hyx
      dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [hbound (-1) (Or.inr rfl)], by linarith [hbound 1 (Or.inl rfl)]⟩

private lemma integral_mul_eq_integral_mul_condExp {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P]
    {g Z : Ω → ℝ} (hg_meas : Measurable[m] g) (hg_bdd : ∃ B, ∀ x, |g x| ≤ B)
    (hZ_int : Integrable Z P) :
    ∫ x, g x * Z x ∂P = ∫ x, g x * (P[Z | m]) x ∂P := by
  obtain ⟨B, hB⟩ := hg_bdd
  have hg_m0 : Measurable g := hg_meas.mono hm le_rfl
  have hgZ_int : Integrable (g * Z) P :=
    (hZ_int.norm.const_mul (max B 0)).mono' (hg_m0.aestronglyMeasurable.mul hZ_int.1)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (abs_nonneg _))
  have hp := condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable hgZ_int hZ_int
  calc ∫ x, g x * Z x ∂P
      = ∫ x, P[g * Z | m] x ∂P := (integral_condExp hm).symm
    _ = ∫ x, g x * (P[Z | m]) x ∂P := integral_congr_ae hp

private lemma wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : Measurable W) (hW_int : Integrable W P) {C : ℝ}
    (hC : ∀ h : ℝ → ℝ, LipschitzWith 1 h →
      |∫ x, h (W x) ∂P - ∫ z, h z ∂gaussianReal 0 1| ≤ C) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal C := by
  have hprob_W : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
      hγ_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW.aemeasurable hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (hC h hh)

private lemma normalSteinSol_lipschitzWith_one_bounds {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    ContDiff ℝ 1 (normalSteinSol g) ∧
      Measurable (normalSteinSol g) ∧
      Measurable (deriv (normalSteinSol g)) ∧
      (∀ u, |normalSteinSol g u| ≤ 1) ∧
      (∀ u, |deriv (normalSteinSol g) u| ≤ sqrt (2 / π)) ∧
      (∀ u v, |deriv (normalSteinSol g) u - deriv (normalSteinSol g) v| ≤ 2 * |u - v|) := by
  have hc1 := contDiff_one_normalSteinSol_of_lipschitzWith hg
  refine ⟨hc1, hc1.continuous.measurable, (hc1.continuous_deriv le_rfl).measurable,
    fun u ↦ by simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hg u,
    fun u ↦ by
      simpa only [NNReal.coe_one, mul_one] using
        abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hg u,
    fun u v ↦ by
      simpa only [NNReal.coe_one, mul_one] using
        abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hg u v⟩

private lemma integral_sub_gaussianReal_eq_normalSteinSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    (hW_int : Integrable W P) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1 =
      ∫ x, deriv (normalSteinSol g) (W x) ∂P - ∫ x, W x * normalSteinSol g (W x) ∂P := by
  let f : ℝ → ℝ := normalSteinSol g
  obtain ⟨_, hf_meas, hdf_meas, hf_bdd, hdf_bdd, _⟩ := normalSteinSol_lipschitzWith_one_bounds hg
  have hgW_int : Integrable (fun x ↦ g (W x)) P := by
    refine ((integrable_const |g 0|).add (hW_int.norm.const_mul 1)).mono'
      (hg.continuous.measurable.comp hW).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hlip := hg.dist_le_mul (W x) 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at hlip
    simp only [Pi.add_apply, Real.norm_eq_abs, one_mul]
    linarith [abs_sub_abs_le_abs_sub (g (W x)) (g 0)]
  have hdfW_int : Integrable (fun x ↦ deriv f (W x)) P :=
    Integrable.of_bound (hdf_meas.comp hW).aestronglyMeasurable (sqrt (2 / π))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W x))
  have hWf_int : Integrable (fun x ↦ W x * f (W x)) P :=
    (hW_int.norm.const_mul 1).mono' (hW.mul (hf_meas.comp hW)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf_bdd (W x)))
  calc ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1
      = ∫ x, (g (W x) - ∫ z, g z ∂gaussianReal 0 1) ∂P := by
        rw [integral_sub hgW_int (integrable_const _), integral_const]
        simp [probReal_univ]
    _ = ∫ x, normalSteinOp f (W x) ∂P :=
        integral_congr_ae (Eventually.of_forall fun x ↦
          (normalSteinOp_normalSteinSol_of_lipschitzWith hg (W x)).symm)
    _ = ∫ x, (deriv f (W x) - W x * f (W x)) ∂P := by
        simp only [normalSteinOp_apply]
    _ = ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P := integral_sub hdfW_int hWf_int

/-- **Discrete Size-Bias Coupling Total-Variation Bound for Poisson Approximation**: if `Ws` is a
discrete size-bias coupling of `W : Ω → ℕ` on a probability space `(Ω, P)` with `Ws` integrable in
`L¹(P)` and positive mean `r := Real.toNNReal (∫ x, (W x : ℝ) ∂P)`, then
`tvDist (P.map W) (poissonMeasure r) ≤ 2 * (1 - exp (-r)) * ∫ x, |(W x : ℝ) + 1 - (Ws x : ℝ)| ∂P`.
-/
theorem IsDiscreteSizeBiasCoupling.tvDist_map_poissonMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hWs_int : Integrable (fun x ↦ (Ws x : ℝ)) P) :
    let r : ℝ≥0 := Real.toNNReal (∫ x, (W x : ℝ) ∂P)
    tvDist (P.map W) (poissonMeasure r) ≤
      2 * (1 - exp (-(r : ℝ))) * ∫ x, |(W x : ℝ) + 1 - (Ws x : ℝ)| ∂P := by
  intro r
  rcases isDiscreteSizeBiasCoupling_iff.mp h with ⟨hW, hWs, hW_int, hW_pos, hid⟩
  have hr_coe : (r : ℝ) = ∫ x, (W x : ℝ) ∂P := Real.coe_toNNReal _ hW_pos.le
  have hr_pos : 0 < (r : ℝ) := hr_coe ▸ hW_pos
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp hr_pos.ne'
  have hprob_W : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hint_map : Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map W) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hW.aemeasurable).mpr hW_int
  have hdiff_abs_int : Integrable (fun x ↦ |(W x : ℝ) + 1 - (Ws x : ℝ)|) P :=
    ((hW_int.add (integrable_const 1)).sub hWs_int).abs
  refine (tvDist_poissonMeasure_le_of_forall_poissonSteinOp_le hr_ne hint_map
    (c := (1 - exp (-(r : ℝ))) * ∫ x, |(W x : ℝ) + 1 - (Ws x : ℝ)| ∂P) ?_).trans_eq (by ring)
  intro g hg_sup hg_fwd
  have hgW1_int : Integrable (fun x ↦ g (W x + 1)) P :=
    Integrable.of_bound (Measurable.of_discrete.comp (hW.add_const 1)).aestronglyMeasurable
      (min 1 (4 / sqrt (r : ℝ)))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_sup (W x + 1))
  have hgWs_int : Integrable (fun x ↦ g (Ws x)) P :=
    Integrable.of_bound (Measurable.of_discrete.comp hWs).aestronglyMeasurable
      (min 1 (4 / sqrt (r : ℝ)))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_sup (Ws x))
  have hWg_int : Integrable (fun x ↦ (W x : ℝ) * g (W x)) P :=
    (hW_int.const_mul (min 1 (4 / sqrt (r : ℝ)))).mono'
      ((measurable_from_nat.comp hW).mul (Measurable.of_discrete.comp hW)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_sup (W x)) (Nat.cast_nonneg _))
  have hstein_eq : ∫ k, poissonSteinOp r g k ∂P.map W =
      (r : ℝ) * ∫ x, (g (W x + 1) - g (Ws x)) ∂P := by
    rw [integral_map hW.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    simp_rw [poissonSteinOp_apply]
    rw [integral_sub (hgW1_int.const_mul (r : ℝ)) hWg_int, integral_const_mul,
      hid g ⟨min 1 (4 / sqrt (r : ℝ)), hg_sup⟩, ← hr_coe, ← mul_sub,
      ← integral_sub hgW1_int hgWs_int]
  have hlip := abs_sub_le_mul_abs_sub_of_fwdDiff_le hg_fwd
  rw [hstein_eq, abs_mul, abs_of_pos hr_pos]
  calc (r : ℝ) * |∫ x, (g (W x + 1) - g (Ws x)) ∂P|
      ≤ (r : ℝ) * ∫ x, |g (W x + 1) - g (Ws x)| ∂P :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hr_pos.le
    _ ≤ (r : ℝ) * ∫ x, ((1 - exp (-(r : ℝ))) / (r : ℝ)) * |(W x : ℝ) + 1 - (Ws x : ℝ)| ∂P := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono (hgW1_int.sub hgWs_int).abs (hdiff_abs_int.const_mul _) fun x ↦ ?_)
          hr_pos.le
        simpa only [Nat.cast_add, Nat.cast_one] using hlip (W x + 1) (Ws x)
    _ = (1 - exp (-(r : ℝ))) * ∫ x, |(W x : ℝ) + 1 - (Ws x : ℝ)| ∂P := by
        rw [integral_const_mul]; field_simp [hr_pos.ne']

/-- Second-moment identity `(∫ x, (W x : ℝ) ∂P) * ∫ x, (Ws x : ℝ) ∂P = ∫ x, (W x : ℝ) ^ 2 ∂P`
and automatic `L¹(P)` integrability of `Ws` for a discrete size-bias coupling with `W ∈ L²(P)`. -/
theorem IsDiscreteSizeBiasCoupling.integrable_and_mul_integral_eq_sq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hW2 : MemLp (fun x ↦ (W x : ℝ)) 2 P) :
    Integrable (fun x ↦ (Ws x : ℝ)) P ∧
      (∫ x, (W x : ℝ) ∂P) * ∫ x, (Ws x : ℝ) ∂P = ∫ x, (W x : ℝ) ^ 2 ∂P := by
  rcases isDiscreteSizeBiasCoupling_iff.mp h with ⟨hW, hWs, hW_int, hW_pos, hid⟩
  let g : ℕ → ℕ → ℝ := fun N k ↦ ((min k N : ℕ) : ℝ)
  have hg_le (N k : ℕ) : |g N k| ≤ (N : ℝ) := by
    dsimp only [g]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_right k N
  have hstep (N : ℕ) :
      ∫ x, (W x : ℝ) * g N (W x) ∂P = (∫ x, (W x : ℝ) ∂P) * ∫ x, g N (Ws x) ∂P :=
    hid (g N) ⟨(N : ℝ), hg_le N⟩
  have hmono_Ws : Monotone (fun N x ↦ ENNReal.ofReal (g N (Ws x))) := fun _ _ hNM x ↦
    ENNReal.ofReal_le_ofReal (by dsimp only [g]; exact_mod_cast min_le_min_left (Ws x) hNM)
  have hsup_Ws (x : Ω) : (⨆ N : ℕ, ENNReal.ofReal (g N (Ws x))) = ENNReal.ofReal (Ws x : ℝ) := by
    refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
      (by dsimp only [g]; exact_mod_cast min_le_left (Ws x) N)) ?_
    simpa [g] using le_iSup (fun N : ℕ ↦ ENNReal.ofReal (g N (Ws x))) (Ws x)
  have hmono_W : Monotone (fun N x ↦ ENNReal.ofReal ((W x : ℝ) * g N (W x))) := fun _ _ hNM x ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by dsimp only [g]; exact_mod_cast min_le_min_left (W x) hNM) (Nat.cast_nonneg _))
  have hsup_W (x : Ω) :
      (⨆ N : ℕ, ENNReal.ofReal ((W x : ℝ) * g N (W x))) = ENNReal.ofReal ((W x : ℝ) ^ 2) := by
    refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (by dsimp only [g]; exact_mod_cast min_le_left (W x) N) (Nat.cast_nonneg _))) ?_
    simpa [g, sq] using le_iSup (fun N : ℕ ↦ ENNReal.ofReal ((W x : ℝ) * g N (W x))) (W x)
  have hlint_step (N : ℕ) :
      (∫⁻ x, ENNReal.ofReal ((W x : ℝ) * g N (W x)) ∂P) =
        ENNReal.ofReal (∫ x, (W x : ℝ) ∂P) * ∫⁻ x, ENNReal.ofReal (g N (Ws x)) ∂P := by
    have hgN_meas : Measurable (fun x ↦ g N (Ws x)) :=
      (Measurable.of_discrete (f := g N)).comp hWs
    have hgN_int : Integrable (fun x ↦ g N (Ws x)) P :=
      Integrable.of_bound hgN_meas.aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_le N (Ws x))
    have hWgN_int : Integrable (fun x ↦ (W x : ℝ) * g N (W x)) P :=
      (hW_int.const_mul (N : ℝ)).mono'
        ((measurable_from_nat.comp hW).mul
          ((Measurable.of_discrete (f := g N)).comp hW)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg_le N (W x)) (Nat.cast_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hWgN_int
        (Eventually.of_forall fun x ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      ← ofReal_integral_eq_lintegral_ofReal hgN_int
        (Eventually.of_forall fun x ↦ Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hW_pos.le, hstep N]
  have hlint_eq : ∫⁻ x, ENNReal.ofReal ((W x : ℝ) ^ 2) ∂P =
      ENNReal.ofReal (∫ x, (W x : ℝ) ∂P) * ∫⁻ x, ENNReal.ofReal (Ws x : ℝ) ∂P := by
    simp_rw [← hsup_W, ← hsup_Ws]
    have hm1 (N : ℕ) : Measurable (fun x ↦ ENNReal.ofReal ((W x : ℝ) * g N (W x))) :=
      ((measurable_from_nat.comp hW).mul
        ((Measurable.of_discrete (f := g N)).comp hW)).ennreal_ofReal
    have hm2 (N : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (g N (Ws x))) :=
      ((Measurable.of_discrete (f := g N)).comp hWs).ennreal_ofReal
    rw [lintegral_iSup hm1 hmono_W, lintegral_iSup hm2 hmono_Ws, ENNReal.mul_iSup]
    exact iSup_congr hlint_step
  have hWsq_int : Integrable (fun x ↦ (W x : ℝ) ^ 2) P := hW2.integrable_sq
  have hWsq_lint : ∫⁻ x, ENNReal.ofReal ((W x : ℝ) ^ 2) ∂P =
      ENNReal.ofReal (∫ x, (W x : ℝ) ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hWsq_int (Eventually.of_forall fun x ↦ sq_nonneg _)).symm
  have hWs_fin : ∫⁻ x, ENNReal.ofReal (Ws x : ℝ) ∂P < (⊤ : ℝ≥0∞) := by
    have hmul_lt : ENNReal.ofReal (∫ x, (W x : ℝ) ∂P) *
        ∫⁻ x, ENNReal.ofReal (Ws x : ℝ) ∂P < (⊤ : ℝ≥0∞) := by
      rw [← hlint_eq, hWsq_lint]; exact ENNReal.ofReal_lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hW_pos).ne'] at hmul_lt
    exact lt_irrefl _ hmul_lt
  have hWs_int : Integrable (fun x ↦ (Ws x : ℝ)) P :=
    ⟨(measurable_from_nat.comp hWs).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ Nat.cast_nonneg _)).mpr hWs_fin⟩
  refine ⟨hWs_int, ?_⟩
  have hWs_lint : ∫⁻ x, ENNReal.ofReal (Ws x : ℝ) ∂P = ENNReal.ofReal (∫ x, (Ws x : ℝ) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hWs_int
      (Eventually.of_forall fun x ↦ Nat.cast_nonneg _)).symm
  rw [hWsq_lint, hWs_lint, ← ENNReal.ofReal_mul hW_pos.le] at hlint_eq
  have hnn_lhs : 0 ≤ ∫ x, (W x : ℝ) ^ 2 ∂P := integral_nonneg fun x ↦ sq_nonneg _
  have hnn_rhs : 0 ≤ (∫ x, (W x : ℝ) ∂P) * ∫ x, (Ws x : ℝ) ∂P :=
    mul_nonneg hW_pos.le (integral_nonneg fun x ↦ Nat.cast_nonneg _)
  have := congrArg ENNReal.toReal hlint_eq
  rwa [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs, eq_comm] at this

/-- **Monotone Discrete Size-Bias Coupling Corollary**: when `(W · : ℝ) ∈ L²(P)` and
`Ws ≤ W + 1` `P`-almost surely,
`tvDist (P.map W) (poissonMeasure r) ≤ 2 * (1 - exp (-r)) * (1 - variance W P / r)`. -/
theorem IsDiscreteSizeBiasCoupling.tvDist_map_poissonMeasure_le_of_ae_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hW2 : MemLp (fun x ↦ (W x : ℝ)) 2 P)
    (hle : ∀ᵐ x ∂P, Ws x ≤ W x + 1) :
    let r : ℝ≥0 := Real.toNNReal (∫ x, (W x : ℝ) ∂P)
    tvDist (P.map W) (poissonMeasure r) ≤
      2 * (1 - exp (-(r : ℝ))) * (1 - variance (fun x ↦ (W x : ℝ)) P / (r : ℝ)) := by
  intro r
  obtain ⟨hWs_int, hmul_sq⟩ := h.integrable_and_mul_integral_eq_sq hW2
  have h1 := h.tvDist_map_poissonMeasure_le hWs_int
  dsimp only at h1
  obtain ⟨-, -, hW_int, hW_pos, -⟩ := isDiscreteSizeBiasCoupling_iff.mp h
  have hr_coe : (r : ℝ) = ∫ x, (W x : ℝ) ∂P := Real.coe_toNNReal _ hW_pos.le
  have hr_pos : 0 < (r : ℝ) := hr_coe ▸ hW_pos
  have habs_eq : ∫ x, |(W x : ℝ) + 1 - (Ws x : ℝ)| ∂P =
      ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P := by
    refine integral_congr_ae (hle.mono fun x hx ↦ abs_of_nonneg ?_)
    have hcast : (Ws x : ℝ) ≤ (W x : ℝ) + 1 := by exact_mod_cast hx
    linarith
  have hvar := variance_eq_sub hW2
  have hexp_eq : ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P =
      1 - variance (fun x ↦ (W x : ℝ)) P / (r : ℝ) := by
    have hlin : ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P =
        ((∫ x, (W x : ℝ) ∂P) + 1) - ∫ x, (Ws x : ℝ) ∂P := by
      calc ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P
          = (∫ x, ((W x : ℝ) + 1) ∂P) - ∫ x, (Ws x : ℝ) ∂P :=
            integral_sub (hW_int.add (integrable_const 1)) hWs_int
        _ = ((∫ x, (W x : ℝ) ∂P) + 1) - ∫ x, (Ws x : ℝ) ∂P := by
            rw [integral_add hW_int (integrable_const 1), integral_const]
            simp [probReal_univ]
    rw [hlin]
    rw [← hr_coe] at hmul_sq ⊢
    rw [hvar]
    have h2 : ∫ x, ((fun y ↦ (W y : ℝ)) ^ 2) x ∂P = ∫ x, (W x : ℝ) ^ 2 ∂P := rfl
    rw [h2, ← hr_coe]
    field_simp [hr_pos.ne']
    linarith
  exact h1.trans_eq (by rw [habs_eq, hexp_eq])

/-- **Continuous Size-Bias Coupling $W_1$ Normal Approximation Bound**: let `Ys` be a real
size-bias coupling of `Y : Ω → ℝ` on a probability space `(Ω, m₀, P)` with `Y, Ys ∈ L²(P)` and
positive variance `0 < variance Y P`, and let `m ≤ m₀` be a sub-σ-algebra under which `Y` is
`m`-measurable. For `μY := ∫ x, Y x ∂P`, `σ := √(variance Y P)`, and `W := (Y - μY) / σ`, the
`1`-Wasserstein distance between `P.map W` and `gaussianReal 0 1` is bounded by the conditional
regression defect of `Ys - Y` plus the normalized quadratic coupling increment. -/
theorem IsSizeBiasCoupling.wassersteinEDist_map_sub_div_gaussianReal_le {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Ys : Ω → ℝ} (h : IsSizeBiasCoupling P Y Ys) (hY2 : MemLp Y 2 P) (hYs2 : MemLp Ys 2 P)
    (hvar_pos : 0 < variance Y P) (hm : m ≤ m₀) (hYm : Measurable[m] Y) :
    let μY : ℝ := ∫ x, Y x ∂P
    let σ : ℝ := sqrt (variance Y P)
    let W : Ω → ℝ := fun x ↦ (Y x - μY) / σ
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((μY / variance Y P) * sqrt (2 / π) *
        (∫ x, |(P[fun y ↦ Ys y - Y y | m]) x - variance Y P / μY| ∂P) +
        (μY / σ ^ 3) * ∫ x, (Ys x - Y x) ^ 2 ∂P) := by
  intro μY σ W
  rcases isSizeBiasCoupling_iff.mp h with ⟨hY, hYs, _, hY_int, hμY_pos, hid⟩
  have hYs_int : Integrable Ys P := hYs2.integrable one_le_two
  have hσ_pos : 0 < σ := sqrt_pos.mpr hvar_pos
  have hσ_sq : σ ^ 2 = variance Y P := sq_sqrt hvar_pos.le
  set Ws : Ω → ℝ := fun x ↦ (Ys x - μY) / σ
  have hW_meas : Measurable W := (hY.sub_const μY).div_const σ
  have hWs_meas : Measurable Ws := (hYs.sub_const μY).div_const σ
  have hW_int : Integrable W P := (hY_int.sub (integrable_const μY)).div_const σ
  have hdiff_sq_int : Integrable (fun x ↦ (Ys x - Y x) ^ 2) P := (hYs2.sub hY2).integrable_sq
  refine wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith
    hW_meas hW_int fun g hg ↦ ?_
  set f : ℝ → ℝ := normalSteinSol g
  obtain ⟨hf_c1, hf_meas, hdf_meas, hf_bdd, hdf_bdd, hdf_lip⟩ :=
    normalSteinSol_lipschitzWith_one_bounds hg
  have hdfW_int : Integrable (fun x ↦ deriv f (W x)) P :=
    Integrable.of_bound (hdf_meas.comp hW_meas).aestronglyMeasurable
      (sqrt (2 / π)) (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W x))
  have hfW_int : Integrable (fun x ↦ f (W x)) P :=
    Integrable.of_bound (hf_meas.comp hW_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd (W x))
  have hfWs_int : Integrable (fun x ↦ f (Ws x)) P :=
    Integrable.of_bound (hf_meas.comp hWs_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd (Ws x))
  have hYf_int : Integrable (fun x ↦ Y x * f (W x)) P :=
    (hY_int.norm.const_mul 1).mono'
      (hY.mul (hf_meas.comp hW_meas)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf_bdd (W x)))
  have hode_exp : ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1 =
      ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P :=
    integral_sub_gaussianReal_eq_normalSteinSol hW_meas hW_int hg
  have hbias_f : ∫ x, Y x * f (W x) ∂P = μY * ∫ x, f (Ws x) ∂P := by
    let φ : ℝ → ℝ := fun u ↦ f ((u - μY) / σ)
    have hφ_meas : Measurable φ := hf_meas.comp ((measurable_id.sub_const μY).div_const σ)
    exact hid φ hφ_meas ⟨1, fun u ↦ hf_bdd _⟩
  have hWf_eq : ∫ x, W x * f (W x) ∂P = (μY / σ) * ∫ x, (f (Ws x) - f (W x)) ∂P := by
    have hsplit : (fun x ↦ W x * f (W x)) =
        fun x ↦ (1 / σ) * (Y x * f (W x) - μY * f (W x)) :=
      funext fun x ↦ by dsimp only [W]; ring
    rw [hsplit, integral_const_mul, integral_sub hYf_int (hfW_int.const_mul μY),
      integral_const_mul, hbias_f, ← mul_sub, ← integral_sub hfWs_int hfW_int]
    ring
  have hdf_meas_m : Measurable[m] (fun x ↦ deriv f (W x)) :=
    hdf_meas.comp ((hYm.sub_const μY).div_const σ)
  have hpull_Y : ∫ x, deriv f (W x) * (Ys x - Y x) ∂P =
      ∫ x, deriv f (W x) * (P[fun y ↦ Ys y - Y y | m]) x ∂P :=
    integral_mul_eq_integral_mul_condExp hm hdf_meas_m ⟨sqrt (2 / π), fun x ↦ hdf_bdd (W x)⟩
      (hYs_int.sub hY_int)
  set D : Ω → ℝ := (P[fun y ↦ Ys y - Y y | m])
  have hD_int : Integrable D P := integrable_condExp
  have hdf_D_int : Integrable (fun x ↦ deriv f (W x) * (variance Y P / μY - D x)) P := by
    have hsub_D : Integrable (fun x ↦ variance Y P / μY - D x) P :=
      (integrable_const _).sub hD_int
    exact (hsub_D.norm.const_mul (sqrt (2 / π))).mono'
      ((hdf_meas.comp hW_meas).aestronglyMeasurable.mul hsub_D.1)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdf_bdd (W x)) (abs_nonneg _))
  have hrem_pt (x : Ω) :
      |f (Ws x) - f (W x) - (Ws x - W x) * deriv f (W x)| ≤ (Ys x - Y x) ^ 2 / σ ^ 2 := by
    have ht := abs_sub_sub_mul_deriv_le_mul_sq hf_c1 hdf_lip (W x) (Ws x)
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    have hw_sub : (Ws x - W x) ^ 2 = (Ys x - Y x) ^ 2 / σ ^ 2 := by
      rw [show Ws x - W x = (Ys x - Y x) / σ by dsimp only [Ws, W]; ring, div_pow]
    rwa [h2, one_mul, hw_sub] at ht
  have hrem_int : Integrable (fun x ↦ f (Ws x) - f (W x) - (Ws x - W x) * deriv f (W x)) P :=
    (hdiff_sq_int.div_const (σ ^ 2)).mono'
      ((((hf_meas.comp hWs_meas).sub (hf_meas.comp hW_meas)).sub
        ((hWs_meas.sub hW_meas).mul (hdf_meas.comp hW_meas)))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hrem_pt x)
  have hwdf_int : Integrable (fun x ↦ (Ws x - W x) * deriv f (W x)) P :=
    ((hfWs_int.sub hfW_int).sub hrem_int).congr
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have hdecomp : ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P =
      (μY / variance Y P) * (∫ x, deriv f (W x) * (variance Y P / μY - D x) ∂P) -
        (μY / σ) * ∫ x, (f (Ws x) - f (W x) - (Ws x - W x) * deriv f (W x)) ∂P := by
    have hdfD_prod_int : Integrable (fun x ↦ deriv f (W x) * D x) P := by
      have h1 : (fun x ↦ deriv f (W x) * D x) =
          fun x ↦ deriv f (W x) * (variance Y P / μY) -
            deriv f (W x) * (variance Y P / μY - D x) := funext fun x ↦ by ring
      rw [h1]; exact (hdfW_int.mul_const _).sub hdf_D_int
    have h1 : (μY / variance Y P) * (∫ x, deriv f (W x) * (variance Y P / μY - D x) ∂P) =
        ∫ x, deriv f (W x) ∂P - (μY / σ) * ∫ x, (Ws x - W x) * deriv f (W x) ∂P := by
      rw [show (fun x ↦ deriv f (W x) * (variance Y P / μY - D x)) =
          fun x ↦ deriv f (W x) * (variance Y P / μY) - deriv f (W x) * D x
          from funext fun x ↦ by ring,
        integral_sub (hdfW_int.mul_const _) hdfD_prod_int, integral_mul_const]
      have hpull2 : ∫ x, deriv f (W x) * D x ∂P = σ * ∫ x, (Ws x - W x) * deriv f (W x) ∂P := by
        rw [← hpull_Y, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hw_sub : Ws x - W x = (Ys x - Y x) / σ := by dsimp only [Ws, W]; ring
        rw [hw_sub]
        field_simp [hσ_pos.ne']
      rw [hpull2, ← hσ_sq]
      have hμY_ne : μY ≠ 0 := hμY_pos.ne'
      have hσ_ne : σ ≠ 0 := hσ_pos.ne'
      field_simp [hσ_ne, hμY_ne]
    have h2 : ∫ x, (f (Ws x) - f (W x) - (Ws x - W x) * deriv f (W x)) ∂P =
        ∫ x, (f (Ws x) - f (W x)) ∂P - ∫ x, (Ws x - W x) * deriv f (W x) ∂P :=
      integral_sub (hfWs_int.sub hfW_int) hwdf_int
    rw [hWf_eq, h1, h2]
    ring
  rw [hode_exp, hdecomp]
  have hb1 : |(μY / variance Y P) * (∫ x, deriv f (W x) * (variance Y P / μY - D x) ∂P)| ≤
      (μY / variance Y P) * sqrt (2 / π) * ∫ x, |D x - variance Y P / μY| ∂P := by
    have hcoef_pos : 0 < μY / variance Y P := div_pos hμY_pos hvar_pos
    have hD_abs_int : Integrable (fun x ↦ |D x - variance Y P / μY|) P :=
      (hD_int.sub (integrable_const _)).abs
    rw [abs_mul, abs_of_pos hcoef_pos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcoef_pos.le
    calc |∫ x, deriv f (W x) * (variance Y P / μY - D x) ∂P|
        ≤ ∫ x, |deriv f (W x) * (variance Y P / μY - D x)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ x, sqrt (2 / π) * |D x - variance Y P / μY| ∂P :=
          integral_mono hdf_D_int.abs (hD_abs_int.const_mul _) fun x ↦ by
            dsimp only
            rw [abs_mul, abs_sub_comm (variance Y P / μY) (D x)]
            exact mul_le_mul_of_nonneg_right (hdf_bdd (W x)) (abs_nonneg _)
      _ = sqrt (2 / π) * ∫ x, |D x - variance Y P / μY| ∂P := integral_const_mul _ _
  have hb2 : |(μY / σ) * ∫ x, (f (Ws x) - f (W x) - (Ws x - W x) * deriv f (W x)) ∂P| ≤
      (μY / σ ^ 3) * ∫ x, (Ys x - Y x) ^ 2 ∂P := by
    have hcoef_pos : 0 < μY / σ := div_pos hμY_pos hσ_pos
    rw [abs_mul, abs_of_pos hcoef_pos]
    calc (μY / σ) * |∫ x, (f (Ws x) - f (W x) - (Ws x - W x) * deriv f (W x)) ∂P|
        ≤ (μY / σ) * ∫ x, |f (Ws x) - f (W x) - (Ws x - W x) * deriv f (W x)| ∂P :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hcoef_pos.le
      _ ≤ (μY / σ) * ∫ x, (Ys x - Y x) ^ 2 / σ ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left
            (integral_mono hrem_int.abs (hdiff_sq_int.div_const _) hrem_pt) hcoef_pos.le
      _ = (μY / σ ^ 3) * ∫ x, (Ys x - Y x) ^ 2 ∂P := by
          rw [integral_div]; field_simp [hσ_pos.ne']
  exact (abs_sub _ _).trans (add_le_add hb1 hb2)

end SizeBiasBounds

end ProbabilityTheory
