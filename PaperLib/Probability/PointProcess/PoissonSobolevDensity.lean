module

public import PaperLib.Probability.PointProcess.RealWickDensity
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Metrizable.Basic

/-!
# Poisson Sobolev Density of Positive-Base Real Wick Exponentials and Elementary Tensors

Proves first-order Poisson Sobolev `D^{1,2}(Λ.poissonLaw)` density of finite linear
combinations of strictly positive-base real Poisson Wick exponentials `realWickFun` via
zero-division parametric differentiation and Mecke–Kabanov integration by parts, together with
`L^{1,2}(Λ.prod Λ.poissonLaw)` elementary tensor approximation of adapted Sobolev integrands under
standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.eq_zero_of_inPoissonSobolev_orthogonal_realWickFun_pos`: `D^{1,2}`
  orthogonality criterion against strictly positive-base real Poisson Wick exponentials.
* `PaperLib.ProbabilityTheory.poissonSobolevLp`,
  `PaperLib.ProbabilityTheory.poissonSobolevSubmodule`,
  `PaperLib.ProbabilityTheory.dense_span_realWickFun_pos_inPoissonSobolev`,
  `PaperLib.ProbabilityTheory.exists_finsetSum_realWickFun_pos_inPoissonSobolev_lt`: closed
  Hilbert graph embedding of `InPoissonSobolev Λ`, density of positive-base Wick exponentials, and
  explicit finite linear-combination approximation in `D^{1,2}`.
* `PaperLib.ProbabilityTheory.forall_inPoissonSobolev_eq_zero_of_realWickFun_pos`,
  `PaperLib.ProbabilityTheory.hasPoissonSkorokhodDiv_of_realWickFun_pos`: extension of continuous
  linear functionals and Skorokhod divergence duality from positive-base Wick exponentials to all
  of `InPoissonSobolev Λ`.
* `PaperLib.ProbabilityTheory.dense_span_elemTensor_poissonSobolev`: `L^{1,2}(Λ.prod Λ.poissonLaw)`
  approximation of joint integrands by finite linear combinations of products of finite-measure
  indicators and positive-base real Poisson Wick exponentials.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace _root_.ProbabilityTheory RealInnerProductSpace
  Topology

namespace PaperLib.ProbabilityTheory

private lemma l2_inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} {F G : Lp ℝ 2 ν} (hF : (F : α → ℝ) =ᵐ[ν] f) (hG : (G : α → ℝ) =ᵐ[ν] g) :
    inner ℝ F G = ∫ a, g a * f a ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with a ha hb
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ha, hb]

private lemma l2_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} {F : Lp ℝ 2 ν} (hF : (F : α → ℝ) =ᵐ[ν] f) :
    ‖F‖ ^ 2 = ∫ a, f a ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral_mul hF hF]
  simp_rw [sq]

/-! ### 1. Zero-Division Mecke–Kabanov Differentiation and `D^{1,2}` Wick Density -/

section WickSobolevDensity

variable {X : Type*} [MeasurableSpace X]

private lemma exists_pos_radius_scale {Λ : Measure X} (P : RealPoissonPart X Λ)
    (hpos : ∀ i, 0 < 1 + P.coeff i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Ioo (-δ) (1 + δ), ∀ i : Fin P.card, 0 < 1 + u * P.coeff i := by
  by_cases hm : P.card = 0
  · exact ⟨1 / 2, by norm_num, fun _ _ i ↦ Fin.elim0 (hm ▸ i)⟩
  · have hne : (Finset.univ : Finset (Fin P.card)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    let L : ℝ := (∑ j : Fin P.card, |P.coeff j|) + 1
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    let η : ℝ := Finset.univ.inf' hne fun i : Fin P.card ↦ 1 + P.coeff i
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hpos i
    let δ : ℝ := min 1 η / (2 * L)
    have hδ_pos : 0 < δ := div_pos (lt_min zero_lt_one hη_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun u hu i ↦ ?_⟩
    have hc_le : |P.coeff i| ≤ L :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (P.coeff j)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    rcases le_total u 0 with hu0 | hu0
    · have habs : |u| ≤ δ := by rw [abs_of_nonpos hu0]; linarith [hu.1]
      have hmul : |u * P.coeff i| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |u| * |P.coeff i| ≤ δ * L := mul_le_mul habs hc_le (abs_nonneg _) hδ_pos.le
          _ ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) hL_pos.le
          _ = 1 / 2 := by field_simp
      linarith [neg_abs_le (u * P.coeff i)]
    · rcases le_total u 1 with hu1 | hu1
      · rw [show 1 + u * P.coeff i = (1 - u) * 1 + u * (1 + P.coeff i) by ring]
        rcases eq_or_lt_of_le hu0 with rfl | hu_pos
        · simp
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu1) zero_le_one)
            (mul_pos hu_pos (hpos i))
      · have habs : |u - 1| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hu1)]; linarith [hu.2]
        have hmul : |(u - 1) * P.coeff i| ≤ (1 + P.coeff i) / 2 := by
          rw [abs_mul]
          calc |u - 1| * |P.coeff i| ≤ δ * L := mul_le_mul habs hc_le (abs_nonneg _) hδ_pos.le
            _ ≤ (η / (2 * L)) * L :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) hL_pos.le
            _ = η / 2 := by field_simp
            _ ≤ (1 + P.coeff i) / 2 :=
              div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (by norm_num)
        rw [show 1 + u * P.coeff i = (1 + P.coeff i) + (u - 1) * P.coeff i by ring]
        linarith [neg_abs_le ((u - 1) * P.coeff i), hpos i]

private def stepPow (k : ℕ) (w s : ℝ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) * s * w ^ (k - 1)

private lemma hasDerivAt_stepPow (k : ℕ) (s u₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + u * s) ^ k) (stepPow k (1 + u₀ * s) s) u₀ := by
  cases k with
  | zero => simpa [stepPow] using hasDerivAt_const u₀ (1 : ℝ)
  | succ n =>
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u * s) s u₀ := by
      simpa only [one_mul] using ((hasDerivAt_id' u₀).mul_const s).const_add 1
    refine ((hasDerivAt_pow (n + 1) (1 + u₀ * s)).comp u₀ hlin).congr_deriv ?_
    simp [stepPow]; ring

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {g : ι → ℝ → ℝ} {g' : ι → ℝ} {u₀ : ℝ} (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) u₀) :
    HasDerivAt (fun u ↦ ∏ i ∈ s, g i u)
      (∑ i ∈ s, g' i * ∏ j ∈ s.erase i, g j u₀) u₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const u₀ (1 : ℝ)
  | insert i s hi ih =>
    have hfun : (fun u ↦ ∏ j ∈ insert i s, g j u) = fun u ↦ g i u * ∏ j ∈ s, g j u :=
      funext fun u ↦ Finset.prod_insert hi
    rw [hfun]
    refine ((hg i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))).congr_deriv ?_
    rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hnot : i ∉ s.erase j := fun h ↦ hi (Finset.erase_subset _ _ h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnot]
    ring

private def wickScaleDeriv {Λ : Measure X} (P : RealPoissonPart X Λ) (u : ℝ)
    (μ : Measure X) : ℝ :=
  let α : ℝ := ∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal
  let N : Fin P.card → ℕ := fun i ↦ ⌊(μ (P.sets i)).toNNReal⌋₊
  Real.exp (-(u * α)) *
    (-α * (∏ i : Fin P.card, (1 + u * P.coeff i) ^ N i) +
      ∑ i : Fin P.card, stepPow (N i) (1 + u * P.coeff i) (P.coeff i) *
        ∏ j ∈ Finset.univ.erase i, (1 + u * P.coeff j) ^ N j)

private lemma measurable_wickScaleDeriv {Λ : Measure X} (P : RealPoissonPart X Λ) (u : ℝ) :
    Measurable (wickScaleDeriv P u) := by
  let N : Fin P.card → Measure X → ℕ := fun i μ ↦ ⌊(μ (P.sets i)).toNNReal⌋₊
  have hN : ∀ i, Measurable (N i) := fun i ↦
    Nat.floor_mono.measurable.comp
      (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (P.measurable i)))
  exact measurable_const.mul ((measurable_const.mul
    (Finset.measurable_fun_prod Finset.univ fun i _ ↦
      (Measurable.of_discrete (f := fun n : ℕ ↦ (1 + u * P.coeff i) ^ n)).comp (hN i))).add
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((Measurable.of_discrete
        (f := fun n : ℕ ↦ stepPow n (1 + u * P.coeff i) (P.coeff i))).comp (hN i)).mul
        (Finset.measurable_fun_prod (Finset.univ.erase i) fun j _ ↦
          (Measurable.of_discrete (f := fun n : ℕ ↦ (1 + u * P.coeff j) ^ n)).comp (hN j))))

private lemma hasDerivAt_realWickFun_scale {Λ : Measure X} (P : RealPoissonPart X Λ)
    (u₀ : ℝ) (μ : Measure X) :
    HasDerivAt (fun u ↦ realWickFun Λ P.sets (fun i ↦ u * P.coeff i) μ)
      (wickScaleDeriv P u₀ μ) u₀ := by
  let α : ℝ := ∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal
  let N : Fin P.card → ℕ := fun i ↦ ⌊(μ (P.sets i)).toNNReal⌋₊
  have hfun : (fun u : ℝ ↦ realWickFun Λ P.sets (fun i ↦ u * P.coeff i) μ) =
      fun u ↦ Real.exp (-(u * α)) * ∏ i : Fin P.card, (1 + u * P.coeff i) ^ N i := by
    ext u; rw [realWickFun_apply]
    have hsum : (∑ i : Fin P.card, (u * P.coeff i) * (Λ (P.sets i)).toReal) = u * α := by
      dsimp only [α]; simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hsum]
  rw [hfun]
  have hexp_arg : HasDerivAt (fun u : ℝ ↦ -(u * α)) (-α) u₀ := by
    simpa only [one_mul] using ((hasDerivAt_id' u₀).mul_const α).fun_neg
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u * α)))
      (Real.exp (-(u₀ * α)) * (-α)) u₀ := hexp_arg.exp
  have hprod : HasDerivAt (fun u : ℝ ↦ ∏ i : Fin P.card, (1 + u * P.coeff i) ^ N i)
      (∑ i : Fin P.card, stepPow (N i) (1 + u₀ * P.coeff i) (P.coeff i) *
        ∏ j ∈ Finset.univ.erase i, (1 + u₀ * P.coeff j) ^ N j) u₀ :=
    hasDerivAt_finset_prod Finset.univ fun i _ ↦ hasDerivAt_stepPow (N i) (P.coeff i) u₀
  refine (hexp.mul hprod).congr_deriv ?_
  dsimp only [wickScaleDeriv, α, N]; ring

private lemma nat_cast_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]; linarith

private lemma abs_wickScaleDeriv_le {Λ : Measure X} (P : RealPoissonPart X Λ) (u₀ : ℝ) :
    ∃ (C : ℝ) (Q_dom : RealPoissonPart X Λ), 0 ≤ C ∧
      ∀ u ∈ Metric.ball u₀ 1, ∀ μ : Measure X,
        |wickScaleDeriv P u μ| ≤ C * realWickFun Λ Q_dom.sets Q_dom.coeff μ := by
  let α : ℝ := ∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal
  let S_c : ℝ := ∑ j : Fin P.card, |P.coeff j|
  have hS_c : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let R : ℝ := 1 + (|u₀| + 1) * S_c
  have hR_ge : 1 ≤ R := by linarith [mul_nonneg (by positivity : 0 ≤ |u₀| + 1) hS_c]
  have h2R_pos : 0 < 2 * R := by linarith
  let Q_dom : RealPoissonPart X Λ :=
    ⟨P.card, P.sets, P.measurable, P.measure_lt_top, P.disjoint, fun _ ↦ 2 * R - 1⟩
  let C : ℝ := Real.exp ((|u₀| + 1) * |α|) * (|α| + (P.card : ℝ) * S_c) *
    Real.exp (∑ j : Fin P.card, (2 * R - 1) * (Λ (P.sets j)).toReal)
  refine ⟨C, Q_dom, by positivity, fun u hu μ ↦ ?_⟩
  let N : Fin P.card → ℕ := fun i ↦ ⌊(μ (P.sets i)).toNNReal⌋₊
  have hu_le : |u| ≤ |u₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    linarith [abs_sub_abs_le_abs_sub u u₀]
  have hbase_le : ∀ j : Fin P.card, |1 + u * P.coeff j| ≤ R := fun j ↦ by
    have hcj : |P.coeff j| ≤ S_c :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (P.coeff i)) (Finset.mem_univ j)
    calc |1 + u * P.coeff j| ≤ 1 + |u| * |P.coeff j| := by
          simpa only [abs_one, abs_mul] using abs_add_le (1 : ℝ) (u * P.coeff j)
      _ ≤ R := by dsimp only [R]; gcongr
  have hprod_le : ∏ j : Fin P.card, |1 + u * P.coeff j| ^ N j ≤
      ∏ j : Fin P.card, (2 * R) ^ N j := by
    gcongr with j _; exact (hbase_le j).trans (by linarith)
  have hstep_le : ∀ i : Fin P.card,
      |stepPow (N i) (1 + u * P.coeff i) (P.coeff i)| ≤ S_c * (2 * R) ^ N i := fun i ↦ by
    dsimp only [stepPow]
    split_ifs with hNi
    · rw [abs_zero]; exact mul_nonneg hS_c (pow_nonneg h2R_pos.le _)
    · have hci : |P.coeff i| ≤ S_c :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (P.coeff j)) (Finset.mem_univ i)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (N i)), abs_pow]
      calc (N i : ℝ) * |P.coeff i| * |1 + u * P.coeff i| ^ (N i - 1)
          ≤ (2 : ℝ) ^ N i * S_c * R ^ (N i - 1) := by
            gcongr; exacts [nat_cast_le_two_pow_real (N i), hbase_le i]
        _ ≤ (2 : ℝ) ^ N i * S_c * R ^ N i := by
            gcongr; exact Nat.sub_le _ _
        _ = S_c * (2 * R) ^ N i := by rw [mul_pow]; ring
  have hsum_le : |∑ i : Fin P.card, stepPow (N i) (1 + u * P.coeff i) (P.coeff i) *
      ∏ j ∈ Finset.univ.erase i, (1 + u * P.coeff j) ^ N j| ≤
      (P.card : ℝ) * S_c * ∏ j : Fin P.card, (2 * R) ^ N j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin P.card, |stepPow (N i) (1 + u * P.coeff i) (P.coeff i) *
            ∏ j ∈ Finset.univ.erase i, (1 + u * P.coeff j) ^ N j|
        ≤ ∑ _i : Fin P.card, S_c * ∏ j : Fin P.card, (2 * R) ^ N j := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, Finset.abs_prod]; simp_rw [abs_pow]
          calc |stepPow (N i) (1 + u * P.coeff i) (P.coeff i)| *
                ∏ j ∈ Finset.univ.erase i, |1 + u * P.coeff j| ^ N j
              ≤ (S_c * (2 * R) ^ N i) * ∏ j ∈ Finset.univ.erase i, (2 * R) ^ N j := by
                gcongr with j _; exacts [hstep_le i, (hbase_le j).trans (by linarith)]
            _ = S_c * ∏ j : Fin P.card, (2 * R) ^ N j := by
                rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun j ↦ (2 * R) ^ N j)
                  (Finset.mem_univ i)]
      _ = (P.card : ℝ) * S_c * ∏ j : Fin P.card, (2 * R) ^ N j := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hQ_eq : Real.exp (∑ j : Fin P.card, (2 * R - 1) * (Λ (P.sets j)).toReal) *
      realWickFun Λ Q_dom.sets Q_dom.coeff μ = ∏ j : Fin P.card, (2 * R) ^ N j := by
    rw [realWickFun_apply]
    simp_rw [show ∀ j : Fin P.card, 1 + Q_dom.coeff j =
      2 * R from fun j ↦ by dsimp only [Q_dom]; ring]
    rw [← mul_assoc, ← Real.exp_add,
      show (∑ j : Fin P.card, (2 * R - 1) * (Λ (P.sets j)).toReal) +
        (-∑ j : Fin P.card, Q_dom.coeff j * (Λ (P.sets j)).toReal) = 0 from by
          dsimp only [Q_dom]; ring,
      Real.exp_zero, one_mul]
  have hexp_le : Real.exp (-(u * α)) ≤ Real.exp ((|u₀| + 1) * |α|) :=
    Real.exp_le_exp.mpr <| (neg_le_abs _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu_le (abs_nonneg _)
  dsimp only [wickScaleDeriv]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(u * α)) *
        |-α * (∏ i : Fin P.card, (1 + u * P.coeff i) ^ N i) +
          ∑ i : Fin P.card, stepPow (N i) (1 + u * P.coeff i) (P.coeff i) *
            ∏ j ∈ Finset.univ.erase i, (1 + u * P.coeff j) ^ N j|
      ≤ Real.exp ((|u₀| + 1) * |α|) *
          (|-α * (∏ i : Fin P.card, (1 + u * P.coeff i) ^ N i)| +
            |∑ i : Fin P.card, stepPow (N i) (1 + u * P.coeff i) (P.coeff i) *
              ∏ j ∈ Finset.univ.erase i, (1 + u * P.coeff j) ^ N j|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ Real.exp ((|u₀| + 1) * |α|) *
          (|α| * ∏ j : Fin P.card, (2 * R) ^ N j +
            (P.card : ℝ) * S_c * ∏ j : Fin P.card, (2 * R) ^ N j) := by
        gcongr
        rw [abs_mul, abs_neg, Finset.abs_prod]; simp_rw [abs_pow]
        exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
    _ = C * realWickFun Λ Q_dom.sets Q_dom.coeff μ := by
        rw [← add_mul, ← hQ_eq]; dsimp only [C]; ring

private lemma hasDerivAt_integral_mul_realWickFun {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 Λ.poissonLaw)
    (P : RealPoissonPart X Λ) (u₀ : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ μ, F μ * realWickFun Λ P.sets (fun i ↦ u * P.coeff i) μ ∂Λ.poissonLaw)
      (∫ μ, F μ * wickScaleDeriv P u₀ μ ∂Λ.poissonLaw) u₀ := by
  obtain ⟨C, Q_dom, _, hbd⟩ := abs_wickScaleDeriv_le P u₀
  have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable
      (fun μ ↦ F μ * realWickFun Λ P.sets (fun i ↦ u * P.coeff i) μ) Λ.poissonLaw :=
    Eventually.of_forall fun u ↦
      (hFm.mul (measurable_realWickFun Λ P.measurable _)).aestronglyMeasurable
  have hF_int : Integrable (fun μ ↦ F μ * realWickFun Λ P.sets (fun i ↦ u₀ * P.coeff i) μ)
      Λ.poissonLaw :=
    hF2.integrable_mul (memLp_realWickFun (P.scale u₀))
  have hF'_meas : AEStronglyMeasurable (fun μ ↦ F μ * wickScaleDeriv P u₀ μ) Λ.poissonLaw :=
    (hFm.mul (measurable_wickScaleDeriv P u₀)).aestronglyMeasurable
  have hbound_int : Integrable (fun μ ↦ |F μ| * (C * realWickFun Λ Q_dom.sets Q_dom.coeff μ))
      Λ.poissonLaw :=
    hF2.norm.integrable_mul ((memLp_realWickFun Q_dom).const_mul C)
  have hbound_ae : ∀ᵐ μ ∂Λ.poissonLaw, ∀ u ∈ Metric.ball u₀ 1,
      ‖F μ * wickScaleDeriv P u μ‖ ≤ |F μ| * (C * realWickFun Λ Q_dom.sets Q_dom.coeff μ) :=
    Eventually.of_forall fun μ u hu ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hbd u hu μ) (abs_nonneg _)
  have hdiff_ae : ∀ᵐ μ ∂Λ.poissonLaw, ∀ u ∈ Metric.ball u₀ 1,
      HasDerivAt (fun x ↦ F μ * realWickFun Λ P.sets (fun i ↦ x * P.coeff i) μ)
        (F μ * wickScaleDeriv P u μ) u :=
    Eventually.of_forall fun μ u _ ↦ (hasDerivAt_realWickFun_scale P u μ).const_mul (F μ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound_ae hbound_int hdiff_ae).2

private def wickPsi {Λ : Measure X} (P : RealPoissonPart X Λ) (i : Fin P.card)
    (u : ℝ) (μ : Measure X) : ℝ :=
  Real.exp (-(u * ∑ j : Fin P.card, P.coeff j * (Λ (P.sets j)).toReal)) *
    (∏ j ∈ Finset.univ.erase i, (1 + u * P.coeff j) ^ ⌊(μ (P.sets j)).toNNReal⌋₊) *
    (if ⌊(μ (P.sets i)).toNNReal⌋₊ = 0 then 0
      else (1 + u * P.coeff i) ^ (⌊(μ (P.sets i)).toNNReal⌋₊ - 1))

private def wickKabanovField {Λ : Measure X} (P : RealPoissonPart X Λ) (u : ℝ)
    (q : X × Measure X) : ℝ :=
  ∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ u * P.coeff i) q.1 * wickPsi P i u q.2

private lemma measurable_wickKabanovField {Λ : Measure X} (P : RealPoissonPart X Λ) (u : ℝ) :
    Measurable (wickKabanovField P u) := by
  let N : Fin P.card → Measure X → ℕ := fun j μ ↦ ⌊(μ (P.sets j)).toNNReal⌋₊
  have hN : ∀ j, Measurable (N j) := fun j ↦
    Nat.floor_mono.measurable.comp
      (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (P.measurable j)))
  have hpsi : ∀ i : Fin P.card, Measurable (wickPsi P i u) := fun i ↦
    (measurable_const.mul (Finset.measurable_fun_prod (Finset.univ.erase i) fun j _ ↦
      (Measurable.of_discrete (f := fun n : ℕ ↦ (1 + u * P.coeff j) ^ n)).comp (hN j))).mul
      ((Measurable.of_discrete
        (f := fun n : ℕ ↦ if n = 0 then 0 else (1 + u * P.coeff i) ^ (n - 1))).comp (hN i))
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_const.indicator (P.measurable i)).comp measurable_fst).mul
      ((hpsi i).comp measurable_snd)

private lemma wickKabanovField_add_dirac_of_nat {Λ : Measure X} (P : RealPoissonPart X Λ)
    (u : ℝ) {μ : Measure X}
    (hμ : ∀ j : Fin P.card, (⌊(μ (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets j)) (x : X) :
    wickKabanovField P u (x, μ + Measure.dirac x) =
      (∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ u * P.coeff i) x) *
        realWickFun Λ P.sets (fun j ↦ u * P.coeff j) μ := by
  dsimp only [wickKabanovField]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x ∈ P.sets i
  · rw [indicator_of_mem hxi]; congr 1; rw [realWickFun_apply]; dsimp only [wickPsi]
    have hpow_i : ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊ =
        ⌊(μ (P.sets i)).toNNReal⌋₊ + 1 := by
      have hdir : Measure.dirac x (P.sets i) = 1 := by
        rw [Measure.dirac_apply' _ (P.measurable i), indicator_of_mem hxi, Pi.one_apply]
      have hadd : (μ + Measure.dirac x) (P.sets i) =
          ((⌊(μ (P.sets i)).toNNReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
        conv_lhs => rw [add_apply, hdir, ← hμ i]
        norm_cast
      rw [hadd, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hpow_ne : ∀ j : Fin P.card, j ≠ i →
        ⌊((μ + Measure.dirac x) (P.sets j)).toNNReal⌋₊ = ⌊(μ (P.sets j)).toNNReal⌋₊ := by
      intro j hj
      have hnot : x ∉ P.sets j := disjoint_right.mp (P.disjoint hj) hxi
      rw [add_apply, Measure.dirac_apply' _ (P.measurable j), indicator_of_notMem hnot, add_zero]
    have hsum_α : (∑ j : Fin P.card, (u * P.coeff j) * (Λ (P.sets j)).toReal) =
        u * ∑ j : Fin P.card, P.coeff j * (Λ (P.sets j)).toReal := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    have hprod_erase : (∏ j ∈ Finset.univ.erase i,
          (1 + u * P.coeff j) ^ ⌊((μ + Measure.dirac x) (P.sets j)).toNNReal⌋₊) =
        ∏ j ∈ Finset.univ.erase i, (1 + u * P.coeff j) ^ ⌊(μ (P.sets j)).toNNReal⌋₊ :=
      Finset.prod_congr rfl fun j hj ↦ by rw [hpow_ne j (Finset.mem_erase.mp hj).1]
    rw [hsum_α, hprod_erase, hpow_i]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [mul_assoc, mul_comm _ ((1 + u * P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊),
      Finset.mul_prod_erase Finset.univ
        (fun j ↦ (1 + u * P.coeff j) ^ ⌊(μ (P.sets j)).toNNReal⌋₊) (Finset.mem_univ i)]
  · rw [indicator_of_notMem hxi, zero_mul, zero_mul]

private lemma poissonKabanovInt_wickKabanovField_of_nat {Λ : Measure X}
    (P : RealPoissonPart X Λ) (u : ℝ) {μ : Measure X}
    (hμ : ∀ j : Fin P.card, (⌊(μ (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets j)) :
    poissonKabanovInt Λ (wickKabanovField P u) μ = u * wickScaleDeriv P u μ := by
  rw [poissonKabanovInt_apply]
  have h1_int : ∀ i : Fin P.card, Integrable
      (fun x ↦ (P.sets i).indicator (fun _ ↦ u * P.coeff i * wickPsi P i u μ) x) μ := fun i ↦
    (integrableOn_const (by rw [← hμ i]; exact (ENNReal.natCast_lt_top _).ne)).integrable_indicator
      (P.measurable i)
  have h1_eq : (fun x ↦ wickKabanovField P u (x, μ)) = fun x ↦ ∑ i : Fin P.card,
      (P.sets i).indicator (fun _ ↦ u * P.coeff i * wickPsi P i u μ) x := funext fun x ↦
    Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x ∈ P.sets i <;> simp [hx, mul_assoc]
  have h_int1 : ∫ x, wickKabanovField P u (x, μ) ∂μ =
      u * Real.exp (-(u * ∑ j : Fin P.card, P.coeff j * (Λ (P.sets j)).toReal)) *
        ∑ i : Fin P.card, stepPow ⌊(μ (P.sets i)).toNNReal⌋₊ (1 + u * P.coeff i) (P.coeff i) *
          ∏ j ∈ Finset.univ.erase i, (1 + u * P.coeff j) ^ ⌊(μ (P.sets j)).toNNReal⌋₊ := by
    rw [h1_eq, integral_finsetSum Finset.univ fun i _ ↦ h1_int i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (P.measurable i), setIntegral_const, Measure.real_def, smul_eq_mul,
      show (μ (P.sets i)).toReal = (⌊(μ (P.sets i)).toNNReal⌋₊ : ℝ) from by
        conv_lhs => rw [← hμ i]; rw [ENNReal.toReal_natCast]]
    dsimp only [wickPsi, stepPow]; split_ifs with hNi
    · simp [hNi]
    · ring
  have h2_int : ∀ i : Fin P.card, Integrable (fun x ↦ (P.sets i).indicator
      (fun _ ↦ u * P.coeff i * realWickFun Λ P.sets (fun j ↦ u * P.coeff j) μ) x) Λ := fun i ↦
    (integrableOn_const (P.measure_lt_top i).ne).integrable_indicator (P.measurable i)
  have h2_eq : (fun x ↦ wickKabanovField P u (x, μ + Measure.dirac x)) =
      fun x ↦ ∑ i : Fin P.card, (P.sets i).indicator
        (fun _ ↦ u * P.coeff i * realWickFun Λ P.sets (fun j ↦ u * P.coeff j) μ) x := by
    ext x; rw [wickKabanovField_add_dirac_of_nat P u hμ x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x ∈ P.sets i <;> simp [hx, mul_assoc]
  have h_int2 : ∫ x, wickKabanovField P u (x, μ + Measure.dirac x) ∂Λ =
      u * (∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal) *
        Real.exp (-(u * ∑ j : Fin P.card, P.coeff j * (Λ (P.sets j)).toReal)) *
        ∏ i : Fin P.card, (1 + u * P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊ := by
    rw [h2_eq, integral_finsetSum Finset.univ fun i _ ↦ h2_int i]
    simp_rw [integral_indicator (P.measurable _), setIntegral_const, Measure.real_def, smul_eq_mul,
      realWickFun_apply]
    have hsum_α : (∑ j : Fin P.card, (u * P.coeff j) * (Λ (P.sets j)).toReal) =
        u * ∑ j : Fin P.card, P.coeff j * (Λ (P.sets j)).toReal := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hsum_α]
    simp_rw [show ∀ i : Fin P.card, (Λ (P.sets i)).toReal * (u * P.coeff i *
        (Real.exp (-(u * ∑ j : Fin P.card, P.coeff j * (Λ (P.sets j)).toReal)) *
          ∏ j : Fin P.card, (1 + u * P.coeff j) ^ ⌊(μ (P.sets j)).toNNReal⌋₊)) =
        (P.coeff i * (Λ (P.sets i)).toReal) * (u *
          Real.exp (-(u * ∑ j : Fin P.card, P.coeff j * (Λ (P.sets j)).toReal)) *
          ∏ j : Fin P.card, (1 + u * P.coeff j) ^ ⌊(μ (P.sets j)).toNNReal⌋₊) from
      fun _ ↦ by ring, ← Finset.sum_mul]
    ring
  rw [h_int1, h_int2]; dsimp only [wickScaleDeriv]; ring

private lemma mul_integral_wickScaleDeriv_eq {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (P : RealPoissonPart X Λ) (u : ℝ) :
    u * ∫ μ, F μ * wickScaleDeriv P u μ ∂Λ.poissonLaw =
      ∫ p : X × Measure X,
        addOneDiff F p.1 p.2 * addOneDiff (realWickFun Λ P.sets (fun i ↦ u * P.coeff i)) p.1 p.2
          ∂(Λ.prod Λ.poissonLaw) := by
  have hp := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hμ_nat : ∀ᵐ μ ∂Λ.poissonLaw,
      ∀ j : Fin P.card, (⌊(μ (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets j) :=
    ae_all_iff.mpr fun j ↦ hp.ae_natCast_natFloor_eq (P.measurable j) (P.measure_lt_top j)
  let g_u : X → ℝ := fun x ↦ ∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ u * P.coeff i) x
  have hg_u_int : Integrable g_u Λ := integrable_finsetSum Finset.univ fun i _ ↦
    (integrableOn_const (P.measure_lt_top i).ne).integrable_indicator (P.measurable i)
  have hae_v_eq : (fun p : X × Measure X ↦ wickKabanovField P u (p.1, p.2 + Measure.dirac p.1))
      =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ g_u p.1 * realWickFun Λ P.sets (fun i ↦ u * P.coeff i) p.2 := by
    have hm1 : Measurable fun p : X × Measure X ↦
        wickKabanovField P u (p.1, p.2 + Measure.dirac p.1) :=
      (measurable_wickKabanovField P u).comp (measurable_fst.prodMk Measure.measurable_add_dirac)
    have hm2 : Measurable fun p : X × Measure X ↦
        g_u p.1 * realWickFun Λ P.sets (fun i ↦ u * P.coeff i) p.2 :=
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.indicator (P.measurable i)).comp measurable_fst).mul
        ((measurable_realWickFun Λ P.measurable _).comp measurable_snd)
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm1 hm2)]
    exact Eventually.of_forall fun x ↦ hμ_nat.mono fun μ hμ ↦
      wickKabanovField_add_dirac_of_nat P u hμ x
  have hae_v_D : (fun p : X × Measure X ↦ wickKabanovField P u (p.1, p.2 + Measure.dirac p.1))
      =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ addOneDiff (realWickFun Λ P.sets (fun i ↦ u * P.coeff i)) p.1 p.2 := by
    filter_upwards [hae_v_eq, addOneDiff_realWickFun_ae_eq (P.scale u)] with p hp1 hp2
    exact hp1.trans hp2.symm
  have hu_int : Integrable (fun p : X × Measure X ↦
      wickKabanovField P u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod Λ.poissonLaw) :=
    (hg_u_int.mul_prod (integrable_realWickFun (P.scale u))).congr hae_v_eq.symm
  have hFu : Integrable (fun p : X × Measure X ↦
      F p.2 * wickKabanovField P u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod Λ.poissonLaw) :=
    (hg_u_int.mul_prod (hF.memLp.integrable_mul (memLp_realWickFun (P.scale u)))).congr <| by
      filter_upwards [hae_v_eq] with p hp
      simp only [Pi.mul_apply, RealPoissonPart.scale_card, RealPoissonPart.scale_sets,
        RealPoissonPart.scale_coeff]
      rw [hp]; ring
  have hDF_v : Integrable (fun p : X × Measure X ↦ addOneDiff F p.1 p.2 *
      wickKabanovField P u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod Λ.poissonLaw) :=
    hF.memLp_addOneDiff.integrable_mul
      ((memLp_addOneDiff_realWickFun (P.scale u)).ae_eq hae_v_D.symm)
  have hFu_add : Integrable (fun p : X × Measure X ↦ F (p.2 + Measure.dirac p.1) *
      wickKabanovField P u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod Λ.poissonLaw) :=
    (hFu.add hDF_v).congr (Eventually.of_forall fun p ↦ by
      simp only [Pi.add_apply, addOneDiff_apply]; ring)
  have hmecke := (hp.integral_mul_poissonKabanovInt hF.measurable
    (measurable_wickKabanovField P u) hu_int hFu_add hFu).2
  simp only [id_eq] at hmecke
  have hlhs_eq : ∫ μ, F μ * poissonKabanovInt Λ (wickKabanovField P u) μ ∂Λ.poissonLaw =
      u * ∫ μ, F μ * wickScaleDeriv P u μ ∂Λ.poissonLaw := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hμ_nat.mono fun μ hμ ↦ by
      dsimp only; rw [poissonKabanovInt_wickKabanovField_of_nat P u hμ]; ring)
  have hrhs_eq : (∫ x, ∫ μ, addOneDiff F x μ *
        wickKabanovField P u (x, μ + Measure.dirac x) ∂Λ.poissonLaw ∂Λ) =
      ∫ p : X × Measure X,
        addOneDiff F p.1 p.2 * addOneDiff (realWickFun Λ P.sets (fun i ↦ u * P.coeff i)) p.1 p.2
          ∂(Λ.prod Λ.poissonLaw) := by
    rw [← integral_prod _ hDF_v]
    refine integral_congr_ae (hae_v_D.mono fun p hp ↦ ?_)
    dsimp only
    change wickKabanovField P u (p.1, p.2 + Measure.dirac p.1) =
      addOneDiff (realWickFun Λ P.sets (fun i ↦ u * P.coeff i)) p.1 p.2 at hp
    rw [hp]
  rw [← hlhs_eq, hmecke, hrhs_eq]

/-- Parametric derivative identity for pairings of `InPoissonSobolev Λ` functions against
rescaled real Poisson Wick exponentials `realWickFun Λ P.sets (fun i ↦ u * P.coeff i)`. -/
theorem exists_hasDerivAt_integral_mul_realWickFun_scale
    {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F)
    (P : RealPoissonPart X Λ) :
    ∃ f' : ℝ → ℝ,
      (∀ u : ℝ, HasDerivAt
        (fun t : ℝ ↦ ∫ μ, F μ * realWickFun Λ P.sets (fun i ↦ t * P.coeff i) μ ∂Λ.poissonLaw)
        (f' u) u) ∧
      (∀ u : ℝ, u * f' u = ∫ p : X × Measure X,
        addOneDiff F p.1 p.2 *
          addOneDiff (realWickFun Λ P.sets (fun i ↦ u * P.coeff i)) p.1 p.2
            ∂(Λ.prod Λ.poissonLaw)) :=
  ⟨fun u ↦ ∫ μ, F μ * wickScaleDeriv P u μ ∂Λ.poissonLaw,
    fun u ↦ hasDerivAt_integral_mul_realWickFun hF.measurable hF.memLp P u,
    fun u ↦ mul_integral_wickScaleDeriv_eq hF P u⟩

/-- **Sobolev orthogonality criterion against positive-base real Poisson Wick exponentials**:
if `F ∈ InPoissonSobolev Λ` is orthogonal in `D^{1,2}(Λ.poissonLaw)` to
`realWickFun Λ P.sets P.coeff` for every finite disjoint partition `P` with
`∀ i, 0 < 1 + P.coeff i`, then `F = 0` `Λ.poissonLaw`-almost everywhere. -/
theorem eq_zero_of_inPoissonSobolev_orthogonal_realWickFun_pos
    {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F)
    (h_orth : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ∫ μ, F μ * realWickFun Λ P.sets P.coeff μ ∂Λ.poissonLaw +
        ∫ p : X × Measure X,
          addOneDiff F p.1 p.2 * addOneDiff (realWickFun Λ P.sets P.coeff) p.1 p.2
            ∂(Λ.prod Λ.poissonLaw) = 0) :
    F =ᵐ[Λ.poissonLaw] 0 := by
  have hwick_zero : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ∫ μ, F μ * realWickFun Λ P.sets P.coeff μ ∂Λ.poissonLaw = 0 := by
    intro P hpos
    obtain ⟨δ, _, hδ⟩ := exists_pos_radius_scale P hpos
    let f : ℝ → ℝ := fun u ↦ ∫ μ, F μ * realWickFun Λ P.sets (fun i ↦ u * P.coeff i) μ ∂Λ.poissonLaw
    let g : ℝ → ℝ := fun u ↦ u * f u
    have hg_zero : ∀ u ∈ Ioo (-δ) (1 + δ), HasDerivAt g 0 u := fun u hu ↦ by
      refine ((hasDerivAt_id u).mul
        (hasDerivAt_integral_mul_realWickFun hF.measurable hF.memLp P u)).congr_deriv ?_
      change 1 * f u + u * ∫ μ, F μ * wickScaleDeriv P u μ ∂Λ.poissonLaw = 0
      rw [one_mul, mul_integral_wickScaleDeriv_eq hF P u]
      simpa only [f, RealPoissonPart.scale_card, RealPoissonPart.scale_sets,
        RealPoissonPart.scale_coeff] using h_orth (P.scale u) (hδ u hu)
    obtain ⟨c₀, _, hc₀⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) zero_lt_one
      (fun u hu ↦ (hg_zero u ⟨by linarith [hu.1],
        by linarith [hu.2]⟩).continuousAt.continuousWithinAt)
      (fun u hu ↦ hg_zero u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hf1 : f 1 = 0 := by simpa [g] using hc₀.symm
    simpa [f] using hf1
  let F_Lp : Lp ℝ 2 Λ.poissonLaw := hF.memLp.toLp F
  let S : Submodule ℝ (Lp ℝ 2 Λ.poissonLaw) := Submodule.span ℝ (Set.range
    (fun P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 + P.coeff i} ↦
      (memLp_realWickFun P.1).toLp (realWickFun Λ P.1.sets P.1.coeff)))
  have hF_orth : F_Lp ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]; rintro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨P, rfl⟩
      rw [l2_inner_eq_integral_mul (memLp_realWickFun P.1).coeFn_toLp hF.memLp.coeFn_toLp]
      exact hwick_zero P.1 P.2
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, starRingEnd_apply, star_trivial, hx, mul_zero]
  have hS_bot : Sᗮ = ⊥ := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_realWickFun_pos_Lp Λ))
  have hF_zero : F_Lp = 0 := by rw [hS_bot] at hF_orth; simpa only [Submodule.mem_bot] using hF_orth
  filter_upwards [hF.memLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 Λ.poissonLaw] with μ h1 h2
  have h1' : (F_Lp : Measure X → ℝ) μ = F μ := h1
  rw [hF_zero] at h1'; exact h1'.symm.trans h2

/-- Canonical Hilbert-space graph embedding `(F, addOneDiff F)` of `F ∈ InPoissonSobolev Λ` into
`WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))`. -/
def poissonSobolevLp (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) :
    WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw)) :=
  WithLp.toLp 2 (hF.memLp.toLp F, hF.memLp_addOneDiff.toLp (fun p ↦ addOneDiff F p.1 p.2))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.poissonSobolevLp`. -/
lemma poissonSobolevLp_def (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) :
    poissonSobolevLp Λ hF =
      WithLp.toLp 2 (hF.memLp.toLp F, hF.memLp_addOneDiff.toLp (fun p ↦ addOneDiff F p.1 p.2)) :=
  by rfl

/-- First coordinate of `poissonSobolevLp` in `Lp ℝ 2 Λ.poissonLaw`. -/
@[simp] theorem poissonSobolevLp_fst (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) :
    (poissonSobolevLp Λ hF).fst = hF.memLp.toLp F := by rfl

/-- Second coordinate of `poissonSobolevLp` in `Lp ℝ 2 (Λ.prod Λ.poissonLaw)`. -/
@[simp] theorem poissonSobolevLp_snd (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) :
    (poissonSobolevLp Λ hF).snd =
      hF.memLp_addOneDiff.toLp (fun p ↦ addOneDiff F p.1 p.2) := by rfl

private lemma poissonSobolevLp_zero (Λ : Measure X) [SigmaFinite Λ] :
    poissonSobolevLp Λ InPoissonSobolev.zero = 0 := by
  apply WithLp.ofLp_injective; ext1
  · simp only [WithLp.ofLp_fst, poissonSobolevLp_fst, WithLp.ofLp_zero, Prod.fst_zero]
    exact MemLp.toLp_zero _
  · simp only [WithLp.ofLp_snd, poissonSobolevLp_snd, WithLp.ofLp_zero, Prod.snd_zero]
    refine Lp.ext ?_
    filter_upwards [InPoissonSobolev.zero.memLp_addOneDiff.coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (Λ.prod Λ.poissonLaw)] with p h1 h2
    rw [h1, h2]; exact addOneDiff_zero p.1 p.2

private lemma poissonSobolevLp_add (Λ : Measure X) [SigmaFinite Λ] {F G : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) (hG : InPoissonSobolev Λ G) :
    poissonSobolevLp Λ (hF.add hG) = poissonSobolevLp Λ hF + poissonSobolevLp Λ hG := by
  apply WithLp.ofLp_injective; ext1
  · simp only [WithLp.ofLp_fst, poissonSobolevLp_fst, WithLp.ofLp_add, Prod.fst_add]
    exact MemLp.toLp_add hF.memLp hG.memLp
  · simp only [WithLp.ofLp_snd, poissonSobolevLp_snd, WithLp.ofLp_add, Prod.snd_add]
    refine Lp.ext ?_
    filter_upwards [(hF.add hG).memLp_addOneDiff.coeFn_toLp, hF.memLp_addOneDiff.coeFn_toLp,
      hG.memLp_addOneDiff.coeFn_toLp,
      Lp.coeFn_add (hF.memLp_addOneDiff.toLp _) (hG.memLp_addOneDiff.toLp _)] with
      p hfg hf hg hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg, addOneDiff_add]

private lemma poissonSobolevLp_smul (Λ : Measure X) [SigmaFinite Λ] (c : ℝ) {F : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) :
    poissonSobolevLp Λ (hF.smul c) = c • poissonSobolevLp Λ hF := by
  apply WithLp.ofLp_injective; ext1
  · simp only [WithLp.ofLp_fst, poissonSobolevLp_fst, WithLp.ofLp_smul, Prod.smul_fst]
    exact MemLp.toLp_const_smul c hF.memLp
  · simp only [WithLp.ofLp_snd, poissonSobolevLp_snd, WithLp.ofLp_smul, Prod.smul_snd]
    refine Lp.ext ?_
    filter_upwards [(hF.smul c).memLp_addOneDiff.coeFn_toLp, hF.memLp_addOneDiff.coeFn_toLp,
      Lp.coeFn_smul c (hF.memLp_addOneDiff.toLp _)] with p hcf hf hsmul
    rw [hcf, hsmul, Pi.smul_apply, hf, addOneDiff_smul]

private lemma inPoissonSobolev_finsetSum {Λ : Measure X} [SigmaFinite Λ] {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (F : ι → Measure X → ℝ) (hF : ∀ i, InPoissonSobolev Λ (F i)) :
    InPoissonSobolev Λ (fun μ ↦ ∑ i ∈ s, c i * F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun μ : Measure X ↦ ∑ i ∈ (∅ : Finset ι), c i * F i μ) = 0 from
      funext fun _ ↦ by simp]
    exact InPoissonSobolev.zero
  | insert i s hi ih =>
    rw [show (fun μ ↦ ∑ j ∈ insert i s, c j * F j μ) =
      fun μ ↦ c i * F i μ + ∑ j ∈ s, c j * F j μ from funext fun _ ↦ Finset.sum_insert hi]
    exact ((hF i).smul (c i)).add ih

private lemma poissonSobolevLp_congr {Λ : Measure X} [SigmaFinite Λ] {F G : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) (hG : InPoissonSobolev Λ G) (h : F = G) :
    poissonSobolevLp Λ hF = poissonSobolevLp Λ hG := by subst h; rfl

private lemma poissonSobolevLp_finsetSum {Λ : Measure X} [SigmaFinite Λ] {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (F : ι → Measure X → ℝ) (hF : ∀ i, InPoissonSobolev Λ (F i)) :
    poissonSobolevLp Λ (inPoissonSobolev_finsetSum s c F hF) =
      ∑ i ∈ s, c i • poissonSobolevLp Λ (hF i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (poissonSobolevLp_congr _ InPoissonSobolev.zero
      (funext fun _ ↦ Finset.sum_empty)).trans (poissonSobolevLp_zero Λ)
  | insert i s hi ih =>
    rw [poissonSobolevLp_congr (inPoissonSobolev_finsetSum (insert i s) c F hF)
        (((hF i).smul (c i)).add (inPoissonSobolev_finsetSum s c F hF))
        (funext fun _ ↦ Finset.sum_insert hi),
      poissonSobolevLp_add Λ ((hF i).smul (c i)) (inPoissonSobolev_finsetSum s c F hF),
      poissonSobolevLp_smul, ih, Finset.sum_insert hi]

/-- Closed Hilbert submodule of `WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))`
formed by the graph `{(F, addOneDiff F) | F ∈ InPoissonSobolev Λ}`. -/
def poissonSobolevSubmodule (Λ : Measure X) [SigmaFinite Λ] :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))) where
  carrier := {v | ∃ (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F), v = poissonSobolevLp Λ hF}
  zero_mem' := ⟨0, InPoissonSobolev.zero, (poissonSobolevLp_zero Λ).symm⟩
  add_mem' := by
    rintro _ _ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨fun μ ↦ F μ + G μ, hF.add hG, (poissonSobolevLp_add Λ hF hG).symm⟩
  smul_mem' := by
    rintro c _ ⟨F, hF, rfl⟩
    exact ⟨c • F, hF.smul c, (poissonSobolevLp_smul Λ c hF).symm⟩

/-- Membership characterization for `poissonSobolevSubmodule`. -/
theorem mem_poissonSobolevSubmodule_iff {Λ : Measure X} [SigmaFinite Λ]
    {v : WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))} :
    v ∈ poissonSobolevSubmodule Λ ↔
      ∃ (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F), v = poissonSobolevLp Λ hF := by
  rfl

/-- Definitional characterization of membership in `poissonSobolevSubmodule`. -/
lemma poissonSobolevSubmodule_def (Λ : Measure X) [SigmaFinite Λ] :
    (poissonSobolevSubmodule Λ : Set
      (WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw)))) =
      {v | ∃ (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F), v = poissonSobolevLp Λ hF} := by
  ext v; exact mem_poissonSobolevSubmodule_iff

/-- Graph closedness of `poissonSobolevSubmodule Λ` in `WithLp 2 (Lp × Lp)`. -/
theorem isClosed_poissonSobolevSubmodule (Λ : Measure X) [SigmaFinite Λ] :
    IsClosed (poissonSobolevSubmodule Λ :
      Set (WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw)))) := by
  refine IsSeqClosed.isClosed fun v v_lim hv ht ↦ ?_
  choose F hF hv_eq using hv
  let F_lim : Measure X → ℝ :=
    (Lp.aestronglyMeasurable (WithLp.ofLp v_lim).1).aemeasurable.mk (WithLp.ofLp v_lim).1
  have hF_lim_m : Measurable F_lim :=
    (Lp.aestronglyMeasurable (WithLp.ofLp v_lim).1).aemeasurable.measurable_mk
  have hF_lim_ae : ((WithLp.ofLp v_lim).1 : Measure X → ℝ) =ᵐ[Λ.poissonLaw] F_lim :=
    (Lp.aestronglyMeasurable (WithLp.ofLp v_lim).1).aemeasurable.ae_eq_mk
  have hF_lim_L2 : MemLp F_lim 2 Λ.poissonLaw :=
    (Lp.memLp (WithLp.ofLp v_lim).1).ae_eq hF_lim_ae
  let G_lim : X × Measure X → ℝ := ((WithLp.ofLp v_lim).2 : X × Measure X → ℝ)
  have hG_lim_L2 : MemLp G_lim 2 (Λ.prod Λ.poissonLaw) := Lp.memLp (WithLp.ofLp v_lim).2
  have ht1 : Tendsto (fun n ↦ (WithLp.ofLp (v n)).1) atTop (𝓝 (WithLp.ofLp v_lim).1) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 Λ.poissonLaw)
      (Lp ℝ 2 (Λ.prod Λ.poissonLaw))).continuous.fst.tendsto v_lim).comp ht
  have ht2 : Tendsto (fun n ↦ (WithLp.ofLp (v n)).2) atTop (𝓝 (WithLp.ofLp v_lim).2) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 Λ.poissonLaw)
      (Lp ℝ 2 (Λ.prod Λ.poissonLaw))).continuous.snd.tendsto v_lim).comp ht
  have htF : Tendsto (fun n ↦ eLpNorm (F n - F_lim) 2 Λ.poissonLaw) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n ↦ (WithLp.ofLp (v n)).1)
      (WithLp.ofLp v_lim).1).mp ht1).congr fun n ↦ eLpNorm_congr_ae <| by
      have hv1 : (WithLp.ofLp (v n)).1 = (hF n).memLp.toLp (F n) := by
        rw [hv_eq n, WithLp.ofLp_fst, poissonSobolevLp_fst]
      filter_upwards [hv1 ▸ (hF n).memLp.coeFn_toLp, hF_lim_ae] with μ h1 h2
      dsimp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2]
  have htD : Tendsto (fun n ↦ eLpNorm ((fun p : X × Measure X ↦ addOneDiff (F n) p.1 p.2) - G_lim) 2
      (Λ.prod Λ.poissonLaw)) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n ↦ (WithLp.ofLp (v n)).2)
      (WithLp.ofLp v_lim).2).mp ht2).congr fun n ↦ eLpNorm_congr_ae <| by
      have hv2 : (WithLp.ofLp (v n)).2 =
          (hF n).memLp_addOneDiff.toLp (fun p ↦ addOneDiff (F n) p.1 p.2) := by
        rw [hv_eq n, WithLp.ofLp_snd, poissonSobolevLp_snd]
      filter_upwards [hv2 ▸ (hF n).memLp_addOneDiff.coeFn_toLp] with p hp
      dsimp only [Pi.sub_apply, G_lim] at hp ⊢; rw [hp]
  have hF_lim_sob : InPoissonSobolev Λ F_lim :=
    inPoissonSobolev_of_tendsto_Lp (fun n ↦ (hF n).measurable) hF_lim_m hF_lim_L2 hG_lim_L2 htF htD
  have hae_D : (fun p : X × Measure X ↦ addOneDiff F_lim p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] G_lim :=
    addOneDiff_ae_eq_of_tendsto_Lp (fun n ↦ (hF n).measurable) hF_lim_m
      hG_lim_L2.aestronglyMeasurable htF htD
  refine ⟨F_lim, hF_lim_sob, ?_⟩
  apply WithLp.ofLp_injective; ext1
  · simp only [WithLp.ofLp_fst, poissonSobolevLp_fst]
    exact Lp.ext (hF_lim_ae.trans hF_lim_sob.memLp.coeFn_toLp.symm)
  · simp only [WithLp.ofLp_snd, poissonSobolevLp_snd]
    exact Lp.ext (hae_D.symm.trans hF_lim_sob.memLp_addOneDiff.coeFn_toLp.symm)

/-- Completeness of `poissonSobolevSubmodule Λ` as a Hilbert space. -/
theorem completeSpace_poissonSobolevSubmodule (Λ : Measure X) [SigmaFinite Λ] :
    CompleteSpace (poissonSobolevSubmodule Λ) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_poissonSobolevSubmodule Λ).isComplete

/-- Canonical element of `poissonSobolevSubmodule Λ` associated to a real Poisson partition `P`. -/
def realWickSobolevElem {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    poissonSobolevSubmodule Λ :=
  ⟨poissonSobolevLp Λ (inPoissonSobolev_realWickFun P),
    mem_poissonSobolevSubmodule_iff.mpr ⟨_, inPoissonSobolev_realWickFun P, rfl⟩⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.realWickSobolevElem`. -/
lemma realWickSobolevElem_def {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    (realWickSobolevElem P : WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))) =
      poissonSobolevLp Λ (inPoissonSobolev_realWickFun P) := by rfl

/-- **Density of positive-base real Poisson Wick exponentials in `D^{1,2}`**: the real linear
span of `(realWickFun Λ P.sets P.coeff, addOneDiff (realWickFun Λ P.sets P.coeff))` over
finite disjoint partitions `P` with `∀ i, 0 < 1 + P.coeff i` is dense in
`poissonSobolevSubmodule Λ`. -/
theorem dense_span_realWickFun_pos_inPoissonSobolev (Λ : Measure X) [SigmaFinite Λ] :
    Dense (Submodule.span ℝ (Set.range fun P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 + P.coeff i} ↦
      realWickSobolevElem P.1) : Set (poissonSobolevSubmodule Λ)) := by
  let _ : CompleteSpace (poissonSobolevSubmodule Λ) := completeSpace_poissonSobolevSubmodule Λ
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv_orth
  rcases mem_poissonSobolevSubmodule_iff.mp v.2 with ⟨F, hF, hv_eq⟩
  have h_orth : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ∫ μ, F μ * realWickFun Λ P.sets P.coeff μ ∂Λ.poissonLaw +
        ∫ p : X × Measure X,
          addOneDiff F p.1 p.2 * addOneDiff (realWickFun Λ P.sets P.coeff) p.1 p.2
            ∂(Λ.prod Λ.poissonLaw) = 0 := by
    intro P hpos
    have hin : inner ℝ (realWickSobolevElem P) v = 0 :=
      (Submodule.mem_orthogonal _ v).mp hv_orth _ (Submodule.subset_span ⟨⟨P, hpos⟩, rfl⟩)
    rw [Submodule.coe_inner, realWickSobolevElem_def, hv_eq, WithLp.prod_inner_apply] at hin
    simp_rw [WithLp.ofLp_fst, WithLp.ofLp_snd, poissonSobolevLp_fst, poissonSobolevLp_snd] at hin
    rw [l2_inner_eq_integral_mul (inPoissonSobolev_realWickFun P).memLp.coeFn_toLp
        hF.memLp.coeFn_toLp,
      l2_inner_eq_integral_mul (inPoissonSobolev_realWickFun P).memLp_addOneDiff.coeFn_toLp
        hF.memLp_addOneDiff.coeFn_toLp] at hin
    exact hin
  have hF0 := eq_zero_of_inPoissonSobolev_orthogonal_realWickFun_pos hF h_orth
  have hDF0 : (fun p : X × Measure X ↦ addOneDiff F p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] 0 :=
    (addOneDiff_ae_eq_of_ae_eq hF.measurable measurable_const hF0).mono fun p hp ↦
      hp.trans (addOneDiff_const 0 p.1 p.2)
  apply Subtype.ext; rw [Submodule.coe_zero, hv_eq]; apply WithLp.ofLp_injective; ext1
  · simp only [WithLp.ofLp_fst, poissonSobolevLp_fst, WithLp.ofLp_zero, Prod.fst_zero]
    exact Lp.ext (hF.memLp.coeFn_toLp.trans (hF0.trans (Lp.coeFn_zero ℝ 2 Λ.poissonLaw).symm))
  · simp only [WithLp.ofLp_snd, poissonSobolevLp_snd, WithLp.ofLp_zero, Prod.snd_zero]
    exact Lp.ext (hF.memLp_addOneDiff.coeFn_toLp.trans
      (hDF0.trans (Lp.coeFn_zero ℝ 2 (Λ.prod Λ.poissonLaw)).symm))

private lemma norm_fst_le_withLp_two {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (z : WithLp 2 (E × F)) : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ := by
  have hsq : ‖(WithLp.ofLp z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg z)).2

private lemma norm_snd_le_withLp_two {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (z : WithLp 2 (E × F)) : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ := by
  have hsq : ‖(WithLp.ofLp z).2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg z)).2

private lemma exists_finsetSum_realWickFun_pos_dist_lt {Λ : Measure X} [SigmaFinite Λ]
    (v : poissonSobolevSubmodule Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (P : Fin n → RealPoissonPart X Λ),
      (∀ i j, 0 < 1 + (P i).coeff j) ∧
      dist (v : WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw)))
        (∑ i : Fin n, c i • poissonSobolevLp Λ (inPoissonSobolev_realWickFun (P i))) < δ := by
  classical
  let S_sub : Submodule ℝ (poissonSobolevSubmodule Λ) := Submodule.span ℝ (Set.range
    fun P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 + P.coeff i} ↦ realWickSobolevElem P.1)
  have hmem : v ∈ closure (S_sub : Set (poissonSobolevSubmodule Λ)) := by
    rw [(dense_span_realWickFun_pos_inPoissonSobolev Λ).closure_eq]; exact Set.mem_univ _
  obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  obtain ⟨α, hα_supp, hw_sum⟩ := Submodule.mem_span_set.mp hw_mem
  let e : α.support ≃ Fin α.support.card := Finset.equivFin α.support
  have hfin_supp : ∀ x ∈ α.support, ∃ P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 + P.coeff i},
      realWickSobolevElem P.1 = x := fun x hx ↦ hα_supp (Finset.mem_coe.mpr hx)
  choose P hP using fun x : α.support ↦ hfin_supp x.1 x.2
  let n : ℕ := α.support.card
  let c : Fin n → ℝ := fun i ↦ α (e.symm i).1
  let Q : Fin n → RealPoissonPart X Λ := fun i ↦ (P (e.symm i)).1
  have hsum_eq : (w : WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))) =
      ∑ i : Fin n, c i • poissonSobolevLp Λ (inPoissonSobolev_realWickFun (Q i)) := by
    rw [← hw_sum, Finsupp.sum, Submodule.coe_sum]
    have h1 : (∑ x ∈ α.support, ((α x • x : ↥(poissonSobolevSubmodule Λ)) :
          WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw)))) =
        ∑ x : α.support, α x.1 • Subtype.val x.1 := by
      rw [← Finset.sum_coe_sort α.support]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [h1, ← e.symm.sum_comp (fun x : α.support ↦ α x.1 • Subtype.val x.1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hPi := congrArg Subtype.val (hP (e.symm i))
    dsimp only [c, Q]
    rw [← hPi, realWickSobolevElem_def]
  refine ⟨n, c, Q, fun i ↦ (P (e.symm i)).2, ?_⟩
  rwa [← hsum_eq]

private lemma eLpNorm_sub_lt_ofReal_of_dist_lt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {ε : ℝ} (hε : 0 < ε)
    (hdist : dist (hf.toLp f) (hg.toLp g) < ε) :
    eLpNorm (fun a ↦ f a - g a) 2 ν < ENNReal.ofReal ε := by
  have hae : (fun a ↦ f a - g a) =ᵐ[ν] ⇑(hf.toLp f) - ⇑(hg.toLp g) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a h1 h2
    dsimp only [Pi.sub_apply]; rw [h1, h2]
  rw [eLpNorm_congr_ae hae]
  rw [Lp.dist_def] at hdist
  have hlt_top : eLpNorm (⇑(hf.toLp f) - ⇑(hg.toLp g)) 2 ν ≠ ⊤ :=
    ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hlt_top]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hdist

/-- Finite linear-combination approximation in `D^{1,2}(Λ.poissonLaw)` by strictly positive-base
real Poisson Wick exponentials `realWickFun Λ (P i).sets (P i).coeff`
(`0 < 1 + (P i).coeff j`). -/
theorem exists_finsetSum_realWickFun_pos_inPoissonSobolev_lt {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (P : Fin n → RealPoissonPart X Λ),
      (∀ i j, 0 < 1 + (P i).coeff j) ∧
      eLpNorm (fun μ ↦ F μ - ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ) 2
        Λ.poissonLaw < ENNReal.ofReal ε ∧
      eLpNorm (fun p : X × Measure X ↦ addOneDiff F p.1 p.2 -
        addOneDiff (fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ) p.1 p.2)
        2 (Λ.prod Λ.poissonLaw) < ENNReal.ofReal ε := by
  obtain ⟨n, c, Q, hpos, hw_dist⟩ := exists_finsetSum_realWickFun_pos_dist_lt
    (⟨poissonSobolevLp Λ hF, mem_poissonSobolevSubmodule_iff.mpr ⟨F, hF, rfl⟩⟩ :
      poissonSobolevSubmodule Λ) hε
  let G : Measure X → ℝ := fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (Q i).sets (Q i).coeff μ
  have hG : InPoissonSobolev Λ G :=
    inPoissonSobolev_finsetSum Finset.univ c (fun i ↦ realWickFun Λ (Q i).sets (Q i).coeff)
      fun i ↦ inPoissonSobolev_realWickFun (Q i)
  have hdist_sob : dist (poissonSobolevLp Λ hF) (poissonSobolevLp Λ hG) < ε := by
    rwa [poissonSobolevLp_finsetSum Finset.univ c (fun i ↦ realWickFun Λ (Q i).sets (Q i).coeff)
      (fun i ↦ inPoissonSobolev_realWickFun (Q i))]
  rw [dist_eq_norm] at hdist_sob
  refine ⟨n, c, Q, hpos,
    eLpNorm_sub_lt_ofReal_of_dist_lt hF.memLp hG.memLp hε ?_,
    eLpNorm_sub_lt_ofReal_of_dist_lt hF.memLp_addOneDiff hG.memLp_addOneDiff hε ?_⟩
  · rw [dist_eq_norm]
    exact (norm_fst_le_withLp_two (poissonSobolevLp Λ hF - poissonSobolevLp Λ hG)).trans_lt
      hdist_sob
  · rw [dist_eq_norm]
    exact (norm_snd_le_withLp_two (poissonSobolevLp Λ hF - poissonSobolevLp Λ hG)).trans_lt
      hdist_sob

/-- Continuous linear functionals on `D^{1,2}(Λ.poissonLaw)` vanishing on all strictly
positive-base `realWickFun` vanish on every `G ∈ InPoissonSobolev Λ`. -/
theorem forall_inPoissonSobolev_eq_zero_of_realWickFun_pos {Λ : Measure X} [SigmaFinite Λ]
    (ℓ : WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw)) →L[ℝ] ℝ)
    (h_wick : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ℓ (poissonSobolevLp Λ (inPoissonSobolev_realWickFun P)) = 0)
    {G : Measure X → ℝ} (hG : InPoissonSobolev Λ G) :
    ℓ (poissonSobolevLp Λ hG) = 0 := by
  let S_sub : Submodule ℝ (poissonSobolevSubmodule Λ) := Submodule.span ℝ (Set.range
    fun P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 + P.coeff i} ↦ realWickSobolevElem P.1)
  let ℓ' : poissonSobolevSubmodule Λ →L[ℝ] ℝ := ℓ.comp (poissonSobolevSubmodule Λ).subtypeL
  have h_eq : Set.EqOn ℓ' 0 (S_sub : Set (poissonSobolevSubmodule Λ)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨P, rfl⟩; exact h_wick P.1 P.2
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  have hmem : (⟨poissonSobolevLp Λ hG,
      mem_poissonSobolevSubmodule_iff.mpr ⟨G, hG, rfl⟩⟩ : ↥(poissonSobolevSubmodule Λ)) ∈
      closure (S_sub : Set (poissonSobolevSubmodule Λ)) := by
    rw [(dense_span_realWickFun_pos_inPoissonSobolev Λ).closure_eq]; exact Set.mem_univ _
  exact (h_eq.closure ℓ'.continuous continuous_const) hmem

/-- **Positive-base Wick test criterion for Poisson Skorokhod divergence**: to verify
`HasPoissonSkorokhodDiv Λ u K` for `u ∈ L²(Λ.prod Λ.poissonLaw)` and `K ∈ L²(Λ.poissonLaw)`, it
suffices to check the integration-by-parts identity on strictly positive-base real Poisson Wick
exponentials `realWickFun Λ P.sets P.coeff`. -/
theorem hasPoissonSkorokhodDiv_of_realWickFun_pos {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ}
    (hu_m : Measurable u) (hu_L2 : MemLp u 2 (Λ.prod Λ.poissonLaw))
    (hK_m : Measurable K) (hK_L2 : MemLp K 2 Λ.poissonLaw)
    (h_wick : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ∫ p : X × Measure X,
          addOneDiff (realWickFun Λ P.sets P.coeff) p.1 p.2 * u p ∂(Λ.prod Λ.poissonLaw) =
        ∫ μ, realWickFun Λ P.sets P.coeff μ * K μ ∂Λ.poissonLaw) :
    HasPoissonSkorokhodDiv Λ u K := by
  refine hasPoissonSkorokhodDiv_iff.mpr ⟨hu_m, hu_L2, hK_m, hK_L2, fun G hG ↦ ?_⟩
  let ℓ : WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw)) →L[ℝ] ℝ :=
    innerSL ℝ (WithLp.toLp 2 (-hK_L2.toLp K, hu_L2.toLp u))
  have hℓ_eval : ∀ {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F),
      ℓ (poissonSobolevLp Λ hF) =
        (∫ p : X × Measure X, addOneDiff F p.1 p.2 * u p ∂(Λ.prod Λ.poissonLaw)) -
          ∫ μ, F μ * K μ ∂Λ.poissonLaw := fun {F} hF ↦ by
    dsimp only [ℓ]
    rw [innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_neg_left]
    simp_rw [WithLp.ofLp_fst, WithLp.ofLp_snd, poissonSobolevLp_fst, poissonSobolevLp_snd]
    rw [l2_inner_eq_integral_mul hK_L2.coeFn_toLp hF.memLp.coeFn_toLp,
      l2_inner_eq_integral_mul hu_L2.coeFn_toLp hF.memLp_addOneDiff.coeFn_toLp]
    ring
  have hzero := forall_inPoissonSobolev_eq_zero_of_realWickFun_pos ℓ (fun P hpos ↦ by
    rw [hℓ_eval (inPoissonSobolev_realWickFun P), h_wick P hpos, sub_self]) hG
  rw [hℓ_eval hG, sub_eq_zero] at hzero
  exact hzero

end WickSobolevDensity

/-! ### 2. Density of Positive-Base Elementary Tensors in `L^{1,2}(\Lambda \otimes P_\Lambda)` -/

section ElemTensorDensity

variable {X : Type*} [MeasurableSpace X]

private lemma exists_countable_approx_poissonSobolev {Λ : Measure X} [SigmaFinite Λ]
    {g₀ : X → WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))}
    (hg₀_sm : StronglyMeasurable g₀) :
    ∃ (m_n : ℕ → ℕ) (c_seq : ∀ m, Fin (m_n m) → ℝ)
      (P_seq : ∀ m, Fin (m_n m) → RealPoissonPart X Λ),
      (∀ m i j, 0 < 1 + (P_seq m i).coeff j) ∧
      ∀ x : X, g₀ x ∈ poissonSobolevSubmodule Λ → ∀ δ : ℝ, 0 < δ →
        ∃ m : ℕ, ‖g₀ x - ∑ i : Fin (m_n m),
          c_seq m i • poissonSobolevLp Λ (inPoissonSobolev_realWickFun (P_seq m i))‖ < δ := by
  let E_sob := WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))
  let T : Set E_sob := Set.range g₀ ∩ (poissonSobolevSubmodule Λ : Set E_sob)
  obtain ⟨D₀, hD₀_sub, hD₀_cnt, hT_clos⟩ :=
    (hg₀_sm.isSeparable_range.mono Set.inter_subset_left).exists_countable_dense_subset
  by_cases hT_ne : T.Nonempty
  · have hD₀_ne : D₀.Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      rcases hT_ne with ⟨y, hy⟩
      have hy_cl := hT_clos hy
      rw [h_empty, closure_empty] at hy_cl
      exact hy_cl
    have _ : Countable D₀ := hD₀_cnt.to_subtype
    have _ : Nonempty D₀ := hD₀_ne.to_subtype
    obtain ⟨e, he_surj⟩ := exists_surjective_nat (↥D₀ × ℕ)
    have happrox : ∀ (d : ↥D₀) (r : ℕ),
        ∃ (n : ℕ) (c : Fin n → ℝ) (P : Fin n → RealPoissonPart X Λ),
          (∀ i j, 0 < 1 + (P i).coeff j) ∧
          dist (d.1 : E_sob)
            (∑ i : Fin n, c i • poissonSobolevLp Λ (inPoissonSobolev_realWickFun (P i))) <
            ((r : ℝ) + 1)⁻¹ := fun d r ↦
      exists_finsetSum_realWickFun_pos_dist_lt ⟨d.1, (hD₀_sub d.2).2⟩ (inv_pos.mpr (by positivity))
    choose n_dr c_dr P_dr hpos_dr hdist_dr using happrox
    refine ⟨fun m ↦ n_dr (e m).1 (e m).2, fun m ↦ c_dr (e m).1 (e m).2,
      fun m ↦ P_dr (e m).1 (e m).2, fun m i j ↦ hpos_dr (e m).1 (e m).2 i j, ?_⟩
    intro x hx δ hδ
    obtain ⟨d, hd, hxd⟩ := Metric.mem_closure_iff.mp (hT_clos ⟨⟨x, rfl⟩, hx⟩)
      (δ / 2) (half_pos hδ)
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨m, hm⟩ := he_surj (⟨d, hd⟩, r)
    refine ⟨m, ?_⟩
    rw [← dist_eq_norm]
    refine (dist_triangle (g₀ x) d _).trans_lt ?_
    have hm_dist : dist d
        (∑ i : Fin (n_dr (e m).1 (e m).2),
          c_dr (e m).1 (e m).2 i •
            poissonSobolevLp Λ (inPoissonSobolev_realWickFun (P_dr (e m).1 (e m).2 i))) <
        ((r : ℝ) + 1)⁻¹ := by
      rw [hm]; exact hdist_dr ⟨d, hd⟩ r
    calc dist (g₀ x) d + dist d _
        < δ / 2 + ((r : ℝ) + 1)⁻¹ := add_lt_add hxd hm_dist
      _ < δ / 2 + δ / 2 := by gcongr; simpa only [one_div] using hr
      _ = δ := add_halves δ
  · exact ⟨fun _ ↦ 0, fun _ ↦ Fin.elim0, fun _ ↦ Fin.elim0,
      fun _ i ↦ Fin.elim0 i, fun x hx _ _ ↦ False.elim (hT_ne ⟨g₀ x, ⟨x, rfl⟩, hx⟩)⟩

private lemma eLpNorm_two_lt_ofReal_of_integral_sq_lt {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf : MemLp f 2 ν) {ε : ℝ} (hε : 0 < ε)
    (hint : ∫ a, f a ^ 2 ∂ν < ε ^ 2) :
    eLpNorm f 2 ν < ENNReal.ofReal ε := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have hlint : (∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂ν) = ENNReal.ofReal (∫ a, f a ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun a ↦ ?_
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ← Real.sqrt_eq_rpow]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr ((Real.sqrt_lt' hε).mpr hint)

private lemma addOneDiff_finsetSum {ι : Type*} (s : Finset ι) (F : ι → Measure X → ℝ)
    (y : X) (μ : Measure X) :
    addOneDiff (fun ν ↦ ∑ i ∈ s, F i ν) y μ = ∑ i ∈ s, addOneDiff (F i) y μ := by
  simp only [addOneDiff_apply, Finset.sum_sub_distrib]

private lemma tendsto_integral_indicator_sq_zero {E : Type*} [NormedAddCommGroup E]
    {Λ : Measure X} {g₀ : X → E} (hg₀ : Integrable (fun x ↦ ‖g₀ x‖ ^ 2) Λ)
    {A : ℕ → Set X} (hAm : ∀ n, MeasurableSet (A n))
    (hA_ev : ∀ᵐ x ∂Λ, ∀ᶠ n in atTop, x ∉ A n) :
    Tendsto (fun n : ℕ ↦ ∫ x, (A n).indicator (fun y ↦ ‖g₀ y‖ ^ 2) x ∂Λ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂Λ,
      Tendsto (fun n : ℕ ↦ (A n).indicator (fun y ↦ ‖g₀ y‖ ^ 2) x) atTop (𝓝 (0 : ℝ)) :=
    hA_ev.mono fun x hx ↦ by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hx
      exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦
        indicator_of_notMem (hN₀ n hn) _
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun y ↦ ‖g₀ y‖ ^ 2)
      (fun n ↦ hg₀.aestronglyMeasurable.indicator (hAm n)) hg₀
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ A n
        · rw [indicator_of_mem hx, abs_of_nonneg (sq_nonneg _)]
        · rw [indicator_of_notMem hx, abs_zero]; exact sq_nonneg _)
      hlim

private lemma memLp_finsetSum_elemTensor {α : Type*} [MeasurableSpace α] {Λ : Measure X}
    {ν : Measure α} {k : ℕ} (c : Fin k → ℝ) (S : Fin k → Set X)
    (hSm : ∀ i, MeasurableSet (S i)) (hSfin : ∀ i, Λ (S i) < ⊤)
    {F : Fin k → α → ℝ} (hFm : ∀ i, Measurable (F i)) (hFL2 : ∀ i, MemLp (F i) 2 ν) :
    MemLp (fun p : X × α ↦ ∑ i : Fin k, c i * (S i).indicator 1 p.1 * F i p.2) 2 (Λ.prod ν) := by
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  let f_ind : X → ℝ := (S i).indicator (fun _ ↦ c i)
  have hf_L2 : MemLp f_ind 2 Λ :=
    memLp_indicator_const 2 (hSm i).nullMeasurableSet (c i) (Or.inr (hSfin i).ne)
  have hterm : (fun p : X × α ↦ c i * (S i).indicator 1 p.1 * F i p.2) =
      fun p ↦ f_ind p.1 * F i p.2 := funext fun p ↦ by
    dsimp only [f_ind]; by_cases hx : p.1 ∈ S i <;> simp [hx]
  rw [hterm]
  have hm : AEStronglyMeasurable (fun p : X × α ↦ f_ind p.1 * F i p.2) (Λ.prod ν) :=
    (((measurable_const.indicator (hSm i)).comp measurable_fst).mul
      ((hFm i).comp measurable_snd)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  rw [show (fun p : X × α ↦ (f_ind p.1 * F i p.2) ^ 2) = fun p ↦ f_ind p.1 ^ 2 * F i p.2 ^ 2
    from funext fun _ ↦ mul_pow _ _ 2]
  exact hf_L2.integrable_sq.mul_prod (hFL2 i).integrable_sq

private lemma coeFn_finsetSum_smul_toLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {k : ℕ} (a : Fin k → ℝ) {F : Fin k → α → ℝ} (hFL2 : ∀ i, MemLp (F i) 2 ν) :
    ((∑ i : Fin k, a i • (hFL2 i).toLp (F i) : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν]
      fun z ↦ ∑ i : Fin k, a i * F i z := by
  have hterm : ∀ i : Fin k, ((a i • (hFL2 i).toLp (F i) : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν]
      fun z ↦ a i * F i z := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (a i) ((hFL2 i).toLp (F i)), (hFL2 i).coeFn_toLp] with z ha hb
    rw [ha, Pi.smul_apply, smul_eq_mul, hb]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin k ↦ a i • (hFL2 i).toLp (F i)),
    ae_all_iff.mpr hterm] with z hsum hi
  rw [hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hi i

/-- **Density of positive-base elementary tensors in `L^{1,2}(Λ × Λ.poissonLaw)`**: every
joint measurable functional `u ∈ L²(Λ.prod Λ.poissonLaw)` whose add-one difference
`addOneDiff (u (x, ·)) y μ` belongs to `L²(Λ.prod (Λ.prod Λ.poissonLaw))` is arbitrarily
closely approximated simultaneously in both `L²` norms by finite linear combinations of
`S_i.indicator 1 x * realWickFun Λ (P_i).sets (P_i).coeff μ` with `MeasurableSet (S_i)`,
`Λ (S_i) < ⊤`, and `0 < 1 + (P_i).coeff j`. -/
theorem dense_span_elemTensor_poissonSobolev {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ}
    (hu_m : Measurable u) (hu_L2 : MemLp u 2 (Λ.prod Λ.poissonLaw))
    (hDu_L2 : MemLp (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2) 2
      (Λ.prod (Λ.prod Λ.poissonLaw)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (S : Fin k → Set X) (P : Fin k → RealPoissonPart X Λ),
      (∀ i, MeasurableSet (S i) ∧ Λ (S i) < ⊤) ∧ (∀ i j, 0 < 1 + (P i).coeff j) ∧
      eLpNorm (fun p : X × Measure X ↦ u p -
        ∑ i : Fin k, c i * (S i).indicator 1 p.1 * realWickFun Λ (P i).sets (P i).coeff p.2) 2
        (Λ.prod Λ.poissonLaw) < ENNReal.ofReal ε ∧
      eLpNorm (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 -
        addOneDiff (fun ν ↦ ∑ i : Fin k, c i * (S i).indicator 1 q.1 *
          realWickFun Λ (P i).sets (P i).coeff ν) q.2.1 q.2.2) 2
        (Λ.prod (Λ.prod Λ.poissonLaw)) < ENNReal.ofReal ε := by
  classical
  let E_sob := WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw))
  let f₁ : X → Measure X → ℝ := fun x μ ↦ u (x, μ)
  let f₂ : X → X × Measure X → ℝ := fun x p ↦ addOneDiff (fun ν ↦ u (x, ν)) p.1 p.2
  have hf₁_ae := memLp_two_prod_ae_memLp_slice (f := f₁) hu_L2
  have hf₂_ae := memLp_two_prod_ae_memLp_slice (f := f₂) hDu_L2
  let g₁ : X → Lp ℝ 2 Λ.poissonLaw := fun x ↦
    if h : MemLp (f₁ x) 2 Λ.poissonLaw then h.toLp (f₁ x) else 0
  let g₂ : X → Lp ℝ 2 (Λ.prod Λ.poissonLaw) := fun x ↦
    if h : MemLp (f₂ x) 2 (Λ.prod Λ.poissonLaw) then h.toLp (f₂ x) else 0
  have hg₁_eq : ∀ {x}, (hx : MemLp (f₁ x) 2 Λ.poissonLaw) → g₁ x = hx.toLp (f₁ x) :=
    fun {x} _ ↦ by dsimp only [g₁]; split_ifs; rfl
  have hg₂_eq : ∀ {x}, (hx : MemLp (f₂ x) 2 (Λ.prod Λ.poissonLaw)) → g₂ x = hx.toLp (f₂ x) :=
    fun {x} _ ↦ by dsimp only [g₂]; split_ifs; rfl
  have hg₁_ae : ∀ᵐ x ∂Λ, ∀ᵐ μ ∂Λ.poissonLaw, (g₁ x : Measure X → ℝ) μ = f₁ x μ :=
    hf₁_ae.mono fun x hx ↦ by rw [hg₁_eq hx]; exact hx.coeFn_toLp
  have hg₂_ae : ∀ᵐ x ∂Λ, ∀ᵐ p ∂(Λ.prod Λ.poissonLaw), (g₂ x : X × Measure X → ℝ) p = f₂ x p :=
    hf₂_ae.mono fun x hx ↦ by rw [hg₂_eq hx]; exact hx.coeFn_toLp
  have hg₁_sm : AEStronglyMeasurable g₁ Λ :=
    memLp_two_prod_aestronglyMeasurable_slice (f := f₁) hu_L2 hg₁_ae
  have hg₂_sm : AEStronglyMeasurable g₂ Λ :=
    memLp_two_prod_aestronglyMeasurable_slice (f := f₂) hDu_L2 hg₂_ae
  let g : X → E_sob := fun x ↦ WithLp.toLp 2 (g₁ x, g₂ x)
  have hg_sm : AEStronglyMeasurable g Λ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 Λ.poissonLaw)
      (Lp ℝ 2 (Λ.prod Λ.poissonLaw))).symm.continuous.comp_aestronglyMeasurable
      (hg₁_sm.prodMk hg₂_sm)
  have hg_sob : ∀ᵐ x ∂Λ, g x ∈ poissonSobolevSubmodule Λ := by
    filter_upwards [hf₁_ae, hf₂_ae] with x hx₁ hx₂
    have hsob : InPoissonSobolev Λ (f₁ x) := inPoissonSobolev_iff.mpr
      ⟨hu_m.comp (measurable_const.prodMk measurable_id), hx₁, hx₂⟩
    refine mem_poissonSobolevSubmodule_iff.mpr ⟨f₁ x, hsob, ?_⟩
    apply WithLp.ofLp_injective; ext1
    · change g₁ x = hsob.memLp.toLp (f₁ x)
      dsimp only [g₁]; split_ifs; rfl
    · change g₂ x = hsob.memLp_addOneDiff.toLp (f₂ x)
      dsimp only [g₂]; split_ifs; rfl
  have hg₁_norm_ae : (fun x ↦ ‖g₁ x‖ ^ 2) =ᵐ[Λ] fun x ↦ ∫ μ, u (x, μ) ^ 2 ∂Λ.poissonLaw :=
    hf₁_ae.mono fun x hx ↦ l2_norm_sq_eq_integral_sq (by rw [hg₁_eq hx]; exact hx.coeFn_toLp)
  have hg₂_norm_ae : (fun x ↦ ‖g₂ x‖ ^ 2) =ᵐ[Λ]
      fun x ↦ ∫ p : X × Measure X, f₂ x p ^ 2 ∂(Λ.prod Λ.poissonLaw) :=
    hf₂_ae.mono fun x hx ↦ l2_norm_sq_eq_integral_sq (by rw [hg₂_eq hx]; exact hx.coeFn_toLp)
  have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) Λ :=
    (((hu_L2.integrable_sq.integral_prod_left).congr hg₁_norm_ae.symm).add
      ((hDu_L2.integrable_sq.integral_prod_left).congr hg₂_norm_ae.symm)).congr
      (Eventually.of_forall fun x ↦ (WithLp.prod_norm_sq_eq_of_L2 (g x)).symm)
  let g₀ : X → E_sob := hg_sm.mk g
  have hg₀_sm : StronglyMeasurable g₀ := hg_sm.stronglyMeasurable_mk
  have hg_ae_g₀ : g =ᵐ[Λ] g₀ := hg_sm.ae_eq_mk
  have hg₀_sq_int : Integrable (fun x ↦ ‖g₀ x‖ ^ 2) Λ :=
    hg_sq_int.congr (hg_ae_g₀.mono fun x hx ↦ by dsimp only; rw [hx])
  obtain ⟨m_n, c_seq, P_seq, hP_pos, hseq_approx⟩ := exists_countable_approx_poissonSobolev hg₀_sm
  let seq : ℕ → E_sob := fun m ↦
    ∑ i : Fin (m_n m), c_seq m i • poissonSobolevLp Λ (inPoissonSobolev_realWickFun (P_seq m i))
  have hfN_dct := tendsto_integral_indicator_sq_zero hg₀_sq_int
    (fun N ↦ (measurableSet_spanningSets Λ N).compl) (Eventually.of_forall fun x ↦ by
      obtain ⟨N₀, hN₀⟩ := mem_iUnion.mp (iUnion_spanningSets Λ ▸ mem_univ x)
      exact eventually_atTop.mpr ⟨N₀, fun N hN ↦
        Set.notMem_compl_iff.mpr (monotone_spanningSets Λ hN hN₀)⟩)
  obtain ⟨N, hN⟩ := (hfN_dct.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 4))).exists
  let E_N : Set X := spanningSets Λ N
  have hE_meas : MeasurableSet E_N := measurableSet_spanningSets Λ N
  have hE_fin : Λ E_N < ⊤ := measure_spanningSets_lt_top Λ N
  let δ : ℝ := ε / (2 * √((Λ E_N).toReal + 1))
  have hδ_pos : 0 < δ := by positivity
  let B : ℕ → Set X := fun m ↦ E_N ∩ {x : X | ‖g₀ x - seq m‖ < δ}
  let S_disj : ℕ → Set X := disjointed B
  have hS_meas : ∀ m, MeasurableSet (S_disj m) := MeasurableSet.disjointed fun m ↦
    hE_meas.inter ((hg₀_sm.sub stronglyMeasurable_const).norm.measurableSet_lt
      stronglyMeasurable_const)
  have hS_disj_pair : Pairwise (Disjoint on S_disj) := disjoint_disjointed B
  have hS_sub : ∀ m, S_disj m ⊆ E_N := fun m ↦ (disjointed_subset B m).trans Set.inter_subset_left
  have hS_fin : ∀ m, Λ (S_disj m) < ⊤ := fun m ↦ (measure_mono (hS_sub m)).trans_lt hE_fin
  have hae_cov : ∀ᵐ x ∂Λ, x ∈ E_N → x ∈ ⋃ m : ℕ, S_disj m := by
    filter_upwards [hg_ae_g₀, hg_sob] with x hx_eq hx_sob hxE
    rw [iUnion_disjointed]
    obtain ⟨m, hm⟩ := hseq_approx x (hx_eq ▸ hx_sob) δ hδ_pos
    exact mem_iUnion.mpr ⟨m, hxE, hm⟩
  let tail : ℕ → Set X := fun K ↦ E_N \ ⋃ m ∈ Finset.range K, S_disj m
  have htail_meas : ∀ K, MeasurableSet (tail K) := fun K ↦
    hE_meas.diff (Finset.measurableSet_biUnion (Finset.range K) fun m _ ↦ hS_meas m)
  have htail_dct := tendsto_integral_indicator_sq_zero hg₀_sq_int htail_meas
    (hae_cov.mono fun x hx ↦ eventually_atTop.mpr <| by
      by_cases hxE : x ∈ E_N
      · obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hx hxE)
        exact ⟨m₀ + 1, fun K hK ht ↦ ht.2 (mem_biUnion (Finset.mem_range.mpr (by omega)) hm₀)⟩
      · exact ⟨0, fun K _ ht ↦ hxE ht.1⟩)
  obtain ⟨K, hK⟩ := (htail_dct.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 4))).exists
  let idx := Σ m : Fin K, Fin (m_n m)
  let k : ℕ := Fintype.card idx
  let e : idx ≃ Fin k := Fintype.equivFin idx
  let c : Fin k → ℝ := fun i ↦ c_seq (e.symm i).1 (e.symm i).2
  let S : Fin k → Set X := fun i ↦ S_disj (e.symm i).1
  let P : Fin k → RealPoissonPart X Λ := fun i ↦ P_seq (e.symm i).1 (e.symm i).2
  let w : X → Measure X → ℝ := fun x ν ↦
    ∑ i : Fin k, c i * (S i).indicator 1 x * realWickFun Λ (P i).sets (P i).coeff ν
  let h_step : X → E_sob := fun x ↦
    ∑ i : Fin k, (c i * (S i).indicator 1 x) •
      poissonSobolevLp Λ (inPoissonSobolev_realWickFun (P i))
  have hh_eq : ∀ x : X, h_step x = ∑ m : Fin K, (S_disj m).indicator (1 : X → ℝ) x • seq m :=
    fun x ↦ by
    dsimp only [h_step]
    rw [e.symm.sum_comp (fun p : idx ↦
        (c_seq p.1 p.2 * (S_disj p.1).indicator (1 : X → ℝ) x) •
          poissonSobolevLp Λ (inPoissonSobolev_realWickFun (P_seq p.1 p.2))),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [seq]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [smul_smul, mul_comm (c_seq m r) ((S_disj m).indicator (1 : X → ℝ) x)]
  have hstep_pt : ∀ x : X, ‖g₀ x - h_step x‖ ^ 2 ≤
      E_N.indicator (fun _ ↦ δ ^ 2) x + (tail K).indicator (fun y ↦ ‖g₀ y‖ ^ 2) x +
        E_Nᶜ.indicator (fun y ↦ ‖g₀ y‖ ^ 2) x := fun x ↦ by
    have h01 : 0 ≤ E_N.indicator (fun _ ↦ δ ^ 2) x := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have h02 : 0 ≤ (tail K).indicator (fun y ↦ ‖g₀ y‖ ^ 2) x :=
      indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have h03 : 0 ≤ E_Nᶜ.indicator (fun y ↦ ‖g₀ y‖ ^ 2) x :=
      indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    by_cases hxU : ∃ m₀ : Fin K, x ∈ S_disj m₀
    · obtain ⟨m₀, hm₀⟩ := hxU
      have hhx : h_step x = seq m₀ := by
        rw [hh_eq, Finset.sum_eq_single m₀
          (fun m _ hne ↦ by
            rw [indicator_of_notMem (disjoint_left.mp (hS_disj_pair (Fin.val_injective.ne hne)) ·
              hm₀), zero_smul])
          (fun hm ↦ absurd (Finset.mem_univ m₀) hm), indicator_of_mem hm₀, Pi.one_apply, one_smul]
      have hsq_le : ‖g₀ x - h_step x‖ ^ 2 ≤ δ ^ 2 := by
        rw [hhx]; exact pow_le_pow_left₀ (norm_nonneg _) ((disjointed_subset B m₀) hm₀).2.le 2
      have h_rhs1 : E_N.indicator (fun _ ↦ δ ^ 2) x = δ ^ 2 := indicator_of_mem (hS_sub m₀ hm₀) _
      linarith
    · push Not at hxU
      have hhx : h_step x = 0 := by
        rw [hh_eq]; exact Finset.sum_eq_zero fun m _ ↦ by
          rw [indicator_of_notMem (hxU m), zero_smul]
      rw [hhx, sub_zero]
      by_cases hxE : x ∈ E_N
      · have hxt : x ∈ tail K := ⟨hxE, by
          simp only [mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
          exact fun m hm ↦ hxU ⟨m, hm⟩⟩
        have h_rhs2 : (tail K).indicator (fun y ↦ ‖g₀ y‖ ^ 2) x = ‖g₀ x‖ ^ 2 :=
          indicator_of_mem hxt _
        linarith
      · have h_rhs3 : E_Nᶜ.indicator (fun y ↦ ‖g₀ y‖ ^ 2) x = ‖g₀ x‖ ^ 2 :=
          indicator_of_mem (Set.mem_compl hxE) _
        linarith
  have hw_L2 : MemLp (fun p : X × Measure X ↦ w p.1 p.2) 2 (Λ.prod Λ.poissonLaw) :=
    memLp_finsetSum_elemTensor c S (fun i ↦ hS_meas _) (fun i ↦ hS_fin _)
      (fun i ↦ measurable_realWickFun Λ (P i).measurable _) (fun i ↦ memLp_realWickFun (P i))
  have hDw_eq : ∀ q : X × X × Measure X,
      addOneDiff (fun ν ↦ w q.1 ν) q.2.1 q.2.2 =
        ∑ i : Fin k, c i * (S i).indicator 1 q.1 *
          addOneDiff (realWickFun Λ (P i).sets (P i).coeff) q.2.1 q.2.2 := fun q ↦ by
    dsimp only [w]; rw [addOneDiff_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ addOneDiff_const_mul _ _ _ _
  have hDw_L2 : MemLp (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ w q.1 ν) q.2.1 q.2.2) 2
      (Λ.prod (Λ.prod Λ.poissonLaw)) := by
    simp_rw [hDw_eq]
    exact memLp_finsetSum_elemTensor c S (fun i ↦ hS_meas _) (fun i ↦ hS_fin _)
      (fun i ↦ Measurable.addOneDiff (measurable_realWickFun Λ (P i).measurable _))
      (fun i ↦ memLp_addOneDiff_realWickFun (P i))
  have hh_fst_ae : ∀ x : X, ((WithLp.ofLp (h_step x)).1 : Measure X → ℝ) =ᵐ[Λ.poissonLaw] w x :=
    fun x ↦ by
    have h1 : (WithLp.ofLp (h_step x)).1 = ∑ i : Fin k, (c i * (S i).indicator 1 x) •
        (memLp_realWickFun (P i)).toLp (realWickFun Λ (P i).sets (P i).coeff) := by
      dsimp only [h_step, E_sob]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.fst_sum, Prod.smul_fst,
        WithLp.ofLp_fst, poissonSobolevLp_fst]
    rw [h1]
    exact coeFn_finsetSum_smul_toLp (fun i ↦ c i * (S i).indicator 1 x)
      (fun i ↦ memLp_realWickFun (P i))
  have hh_snd_ae : ∀ x : X, ((WithLp.ofLp (h_step x)).2 : X × Measure X → ℝ)
      =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ addOneDiff (w x) p.1 p.2 := fun x ↦ by
    have h2 : (WithLp.ofLp (h_step x)).2 = ∑ i : Fin k, (c i * (S i).indicator 1 x) •
        (memLp_addOneDiff_realWickFun (P i)).toLp
          (fun p : X × Measure X ↦ addOneDiff (realWickFun Λ (P i).sets (P i).coeff) p.1 p.2) := by
      dsimp only [h_step, E_sob]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.snd_sum, Prod.smul_snd,
        WithLp.ofLp_snd, poissonSobolevLp_snd]
    rw [h2]
    exact (coeFn_finsetSum_smul_toLp (fun i ↦ c i * (S i).indicator 1 x)
      (fun i ↦ memLp_addOneDiff_realWickFun (P i))).trans
      (Eventually.of_forall fun p ↦ (hDw_eq (x, p.1, p.2)).symm)
  have hnorm1_ae : (fun x ↦ ‖g₁ x - (WithLp.ofLp (h_step x)).1‖ ^ 2) =ᵐ[Λ]
      fun x ↦ ∫ μ, (u (x, μ) - w x μ) ^ 2 ∂Λ.poissonLaw :=
    hg₁_ae.mono fun x hx ↦ l2_norm_sq_eq_integral_sq <| by
      filter_upwards [Lp.coeFn_sub (g₁ x) (WithLp.ofLp (h_step x)).1, hx, hh_fst_ae x] with
        μ hsub h1 h2
      dsimp only [Pi.sub_apply] at hsub; rw [hsub, h1, h2]
  have hnorm2_ae : (fun x ↦ ‖g₂ x - (WithLp.ofLp (h_step x)).2‖ ^ 2) =ᵐ[Λ]
      fun x ↦ ∫ p : X × Measure X,
        (addOneDiff (fun ν ↦ u (x, ν)) p.1 p.2 - addOneDiff (w x) p.1 p.2) ^ 2
          ∂(Λ.prod Λ.poissonLaw) :=
    hg₂_ae.mono fun x hx ↦ l2_norm_sq_eq_integral_sq <| by
      filter_upwards [Lp.coeFn_sub (g₂ x) (WithLp.ofLp (h_step x)).2, hx, hh_snd_ae x] with
        p hsub h1 h2
      dsimp only [Pi.sub_apply] at hsub; rw [hsub, h1, h2]
  have hdiff1_sq_int : Integrable (fun p : X × Measure X ↦ (u p - w p.1 p.2) ^ 2)
      (Λ.prod Λ.poissonLaw) := (hu_L2.sub hw_L2).integrable_sq
  have hdiff2_sq_int : Integrable (fun q : X × X × Measure X ↦
      (addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 - addOneDiff (w q.1) q.2.1 q.2.2) ^ 2)
      (Λ.prod (Λ.prod Λ.poissonLaw)) := (hDu_L2.sub hDw_L2).integrable_sq
  have hnorm1_int : Integrable (fun x ↦ ‖g₁ x - (WithLp.ofLp (h_step x)).1‖ ^ 2) Λ :=
    (hdiff1_sq_int.integral_prod_left).congr hnorm1_ae.symm
  have hnorm2_int : Integrable (fun x ↦ ‖g₂ x - (WithLp.ofLp (h_step x)).2‖ ^ 2) Λ :=
    (hdiff2_sq_int.integral_prod_left).congr hnorm2_ae.symm
  have hdiff_g_int : Integrable (fun x ↦ ‖g x - h_step x‖ ^ 2) Λ :=
    (hnorm1_int.add hnorm2_int).congr
      (Eventually.of_forall fun x ↦ (WithLp.prod_norm_sq_eq_of_L2 (g x - h_step x)).symm)
  have hsum_bd : ∫ x, ‖g x - h_step x‖ ^ 2 ∂Λ < ε ^ 2 := by
    have hrhs1_int : Integrable (E_N.indicator fun _ ↦ δ ^ 2) Λ :=
      (integrableOn_const hE_fin.ne).integrable_indicator hE_meas
    have hrhs2_int : Integrable ((tail K).indicator fun y ↦ ‖g₀ y‖ ^ 2) Λ :=
      hg₀_sq_int.indicator (htail_meas K)
    have hrhs3_int : Integrable (E_Nᶜ.indicator fun y ↦ ‖g₀ y‖ ^ 2) Λ :=
      hg₀_sq_int.indicator hE_meas.compl
    have h_eq_g₀ : ∫ x, ‖g x - h_step x‖ ^ 2 ∂Λ = ∫ x, ‖g₀ x - h_step x‖ ^ 2 ∂Λ :=
      integral_congr_ae (hg_ae_g₀.mono fun x hx ↦ by dsimp only; rw [hx])
    have h_mono : ∫ x, ‖g₀ x - h_step x‖ ^ 2 ∂Λ ≤
        (∫ x, E_N.indicator (fun _ ↦ δ ^ 2) x ∂Λ) +
          (∫ x, (tail K).indicator (fun y ↦ ‖g₀ y‖ ^ 2) x ∂Λ) +
          (∫ x, E_Nᶜ.indicator (fun y ↦ ‖g₀ y‖ ^ 2) x ∂Λ) := by
      have h_rhs_eq : ∫ x, E_N.indicator (fun _ ↦ δ ^ 2) x +
            (tail K).indicator (fun y ↦ ‖g₀ y‖ ^ 2) x +
            E_Nᶜ.indicator (fun y ↦ ‖g₀ y‖ ^ 2) x ∂Λ =
          (∫ x, E_N.indicator (fun _ ↦ δ ^ 2) x ∂Λ) +
            (∫ x, (tail K).indicator (fun y ↦ ‖g₀ y‖ ^ 2) x ∂Λ) +
            (∫ x, E_Nᶜ.indicator (fun y ↦ ‖g₀ y‖ ^ 2) x ∂Λ) :=
        (integral_add (hrhs1_int.add hrhs2_int) hrhs3_int).trans
          (congrArg (· + _) (integral_add hrhs1_int hrhs2_int))
      exact (integral_mono (hdiff_g_int.congr (hg_ae_g₀.mono fun x hx ↦ by dsimp only; rw [hx]))
        ((hrhs1_int.add hrhs2_int).add hrhs3_int) hstep_pt).trans_eq h_rhs_eq
    have h1_lt : ∫ x, E_N.indicator (fun _ ↦ δ ^ 2) x ∂Λ < ε ^ 2 / 4 := by
      rw [integral_indicator hE_meas, setIntegral_const, Measure.real_def, smul_eq_mul]
      have hpos_den : 0 < (Λ E_N).toReal + 1 := by
        linarith [ENNReal.toReal_nonneg (a := Λ E_N)]
      have hsq_δ : δ ^ 2 = ε ^ 2 / (4 * ((Λ E_N).toReal + 1)) := by
        dsimp only [δ]; rw [div_pow, mul_pow, Real.sq_sqrt hpos_den.le]; ring
      calc (Λ E_N).toReal * δ ^ 2
          = (ε ^ 2 / 4) * ((Λ E_N).toReal / ((Λ E_N).toReal + 1)) := by
            rw [hsq_δ]; field_simp
        _ < (ε ^ 2 / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos_den).mpr (by linarith))
            (by positivity)
        _ = ε ^ 2 / 4 := mul_one _
    linarith [h_eq_g₀, h_mono, h1_lt, hK, hN, sq_pos_of_pos hε]
  have h1_sq_lt : ∫ p : X × Measure X, (u p - w p.1 p.2) ^ 2 ∂(Λ.prod Λ.poissonLaw) < ε ^ 2 := by
    rw [integral_prod _ hdiff1_sq_int, ← integral_congr_ae hnorm1_ae]
    exact (integral_mono hnorm1_int hdiff_g_int fun x ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2 (g x - h_step x)]
      exact le_add_of_nonneg_right (sq_nonneg _)).trans_lt hsum_bd
  have h2_sq_lt : ∫ q : X × X × Measure X,
      (addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 - addOneDiff (w q.1) q.2.1 q.2.2) ^ 2
        ∂(Λ.prod (Λ.prod Λ.poissonLaw)) < ε ^ 2 := by
    rw [integral_prod _ hdiff2_sq_int, ← integral_congr_ae hnorm2_ae]
    exact (integral_mono hnorm2_int hdiff_g_int fun x ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2 (g x - h_step x)]
      exact le_add_of_nonneg_left (sq_nonneg _)).trans_lt hsum_bd
  exact ⟨k, c, S, P, fun i ↦ ⟨hS_meas _, hS_fin _⟩, fun i j ↦ hP_pos _ _ j,
    eLpNorm_two_lt_ofReal_of_integral_sq_lt (hu_L2.sub hw_L2) hε h1_sq_lt,
    eLpNorm_two_lt_ofReal_of_integral_sq_lt (hDu_L2.sub hDw_L2) hε h2_sq_lt⟩

end ElemTensorDensity

end PaperLib.ProbabilityTheory
