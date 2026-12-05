module

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Bolte–Pauwels Conservative Jacobians and Nonsmooth Path Calculus

Foundational theory of Bolte–Pauwels conservative Jacobians, conservative gradients, and
path-differentiable maps on real normed, inner-product, and coordinate spaces, proved under
standard Lean axioms:

- **Absolutely continuous paths (`IsACPath`)**: restriction of `AbsolutelyContinuousOnInterval`
  to `[0, 1]`, continuity, `LipschitzOnWith` / `LocallyLipschitz` composition, and a.e.
  differentiability in finite dimensions.
- **Stampacchia zero-level-set and agreement lemmas**: countability of isolated points of subsets
  of `ℝ`, a.e. derivative vanishing on level sets, and a.e. derivative agreement for scalar and
  `Pi`-valued curves.
- **Conservative Jacobians, gradients, and matrix Jacobians**: `IsConservativeJacobian`,
  `IsPathDifferentiable`, `IsConservativeGradient`, and `IsMatrixConservativeJacobian`, with
  exact Riesz-duality and coordinate-matrix equivalences, calculus rules (`add`, `neg`, `sub`,
  `const_smul`, `prodMk`, `comp`, `comp_matrix`), convex-hull stability, finite closed-cover
  selection, and the coordinatewise $\ell_1$-hinge penalty conservative gradient.

## Main declarations

- `Optimization.IsACPath`, `Optimization.isACPath_def`, `Optimization.isACPath_iff`,
  `Optimization.IsACPath.continuousOn`, `Optimization.IsACPath.comp_lipschitzOnWith`,
  `Optimization.IsACPath.comp_locallyLipschitz`, `Optimization.IsACPath.ae_differentiableAt`.
- `Optimization.countable_isolated_points`, `Optimization.ae_deriv_eq_zero_of_eq_zero_on`,
  `Optimization.ae_deriv_eq_of_eqOn`, `Optimization.ae_deriv_pi_eq_of_eqOn`.
- `Optimization.IsConservativeJacobian`, `Optimization.isConservativeJacobian_def`,
  `Optimization.isConservativeJacobian_iff`, `Optimization.IsPathDifferentiable`,
  `Optimization.isPathDifferentiable_def`, `Optimization.isPathDifferentiable_iff`,
  `Optimization.IsConservativeGradient`, `Optimization.isConservativeGradient_def`,
  `Optimization.isConservativeGradient_iff`,
  `Optimization.isConservativeGradient_iff_isConservativeJacobian`,
  `Optimization.IsMatrixConservativeJacobian`, `Optimization.isMatrixConservativeJacobian_def`,
  `Optimization.isMatrixConservativeJacobian_iff`,
  `Optimization.isMatrixConservativeJacobian_iff_isConservativeJacobian`,
  `Optimization.isMatrixConservativeJacobian_fin1_iff_isConservativeGradient`.
- `Optimization.IsConservativeJacobian.isCompact_values`,
  `Optimization.isConservativeJacobian_const`, `Optimization.isConservativeJacobian_id`,
  `Optimization.isConservativeJacobian_of_contDiff`,
  `Optimization.isConservativeGradient_of_contDiff`,
  `Optimization.isMatrixConservativeJacobian_of_contDiff`,
  `Optimization.IsConservativeJacobian.add`, `Optimization.IsConservativeJacobian.neg`,
  `Optimization.IsConservativeJacobian.sub`, `Optimization.IsConservativeJacobian.const_smul`,
  `Optimization.IsConservativeJacobian.prodMk`, `Optimization.IsConservativeJacobian.comp`,
  `Optimization.IsMatrixConservativeJacobian.comp`,
  `Optimization.IsConservativeGradient.comp_matrix`,
  `Optimization.IsConservativeJacobian.convexHull`,
  `Optimization.isConservativeJacobian_of_finite_closed_cover`,
  `Optimization.isMatrixConservativeJacobian_of_finite_closed_cover`.
- `Optimization.hingePenalty`, `Optimization.hingePenalty_def`,
  `Optimization.hingePenaltyJacobian`, `Optimization.hingePenaltyJacobian_def`,
  `Optimization.mem_hingePenaltyJacobian_iff`,
  `Optimization.isConservativeGradient_hingePenalty`,
  `Optimization.zero_mem_hingePenaltyJacobian_of_nonpos`,
  `Optimization.hingePenaltyJacobian_eq_singleton_zero_iff`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Optimization

/-! ### Private Helpers -/

private lemma uIcc_zero_one : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one

private lemma inv_add_one_pos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity

private lemma tendsto_inv_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma mem_closedBall_zero {V : Type*} [NormedAddCommGroup V] {M : ℝ} {x : V}
    (h : ‖x‖ ≤ M) : x ∈ Metric.closedBall (0 : V) M := by
  simpa [dist_zero_right] using h

private lemma isClosed_graph_of_seq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (J : X → Set Y)
    (h : ∀ (xs : ℕ → X) (x : X) (ys : ℕ → Y) (y : Y),
      Tendsto xs atTop (𝓝 x) → Tendsto ys atTop (𝓝 y) →
      (∀ n, ys n ∈ J (xs n)) → y ∈ J x) :
    IsClosed {p : X × Y | p.2 ∈ J p.1} :=
  isSeqClosed_iff_isClosed.1 fun _ p hpJ hp ↦
    h _ _ _ _ ((continuous_fst.tendsto p).comp hp) ((continuous_snd.tendsto p).comp hp) hpJ

private lemma mem_convexHull_of_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S K : Set V} (hS : IsCompact S) (hK : IsCompact K) {T : ℕ → Set V}
    (hTK : ∀ n, T n ⊆ K) {xs : ℕ → V} (hx : ∀ n, xs n ∈ convexHull ℝ (T n)) {x : V}
    (hlim : Tendsto xs atTop (𝓝 x))
    (hlimT : ∀ {a : ℕ → V} {a₀ : V} {φ : ℕ → ℕ}, StrictMono φ →
      (∀ n, a n ∈ T (φ n)) → Tendsto a atTop (𝓝 a₀) → a₀ ∈ S) :
    x ∈ convexHull ℝ S := by
  by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hS.convexHull.isClosed hnot
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((Λ.continuous.tendsto x).comp hlim).eventually (Ioi_mem_nhds hgt))
  choose y hyT hyα using fun n : ℕ ↦ show ∃ y ∈ T (n + N), α < Λ y by
    by_contra h; push Not at h
    have hsub : convexHull ℝ (T (n + N)) ⊆ {z | Λ z ≤ α} :=
      convexHull_min h ((convex_Iic α).linear_preimage Λ.toLinearMap)
    exact (hN (n + N) (Nat.le_add_left N n)).not_ge (hsub (hx (n + N)))
  obtain ⟨y₀, _, φ, hφ, hy_lim⟩ := hK.tendsto_subseq fun n ↦ hTK (n + N) (hyT n)
  exact (hlt y₀ (subset_convexHull ℝ S (hlimT (fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) N)
    (fun n ↦ hyT (φ n)) hy_lim))).not_ge
    (ge_of_tendsto ((Λ.continuous.tendsto y₀).comp hy_lim) (.of_forall fun n ↦ (hyα (φ n)).le))

private noncomputable def matrixToCLM (n m : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private lemma matrixToCLM_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixToCLM n m A v = A *ᵥ v := rfl

private noncomputable def rowMatrixToEucl (n : ℕ) :
    Matrix (Fin 1) (Fin n) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun A ↦ WithLp.toLp 2 (A 0)
    invFun := fun v ↦ Matrix.of fun _ j ↦ v.ofLp j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun A ↦ by ext i j; fin_cases i; rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_apply 0)
    continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun j ↦
      (EuclideanSpace.proj j).continuous }

/-! ### Absolutely Continuous Paths -/

section ACPaths

/-- An absolutely continuous path on `[0, 1]` into a pseudometric space `E`. -/
def IsACPath {E : Type*} [PseudoMetricSpace E] (ρ : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval ρ 0 1

/-- Definitional unfolding of `Optimization.IsACPath`. -/
theorem isACPath_def {E : Type*} [PseudoMetricSpace E] (ρ : ℝ → E) :
    IsACPath ρ ↔ AbsolutelyContinuousOnInterval ρ 0 1 := Iff.rfl

/-- Logical characterization of `Optimization.IsACPath`. -/
@[simp, grind =] theorem isACPath_iff {E : Type*} [PseudoMetricSpace E] {ρ : ℝ → E} :
    IsACPath ρ ↔ AbsolutelyContinuousOnInterval ρ 0 1 := Iff.rfl

private lemma isACPath_uniformContinuousOn {E : Type*} [PseudoMetricSpace E] {ρ : ℝ → E}
    (hρ : IsACPath ρ) : UniformContinuousOn ρ (uIcc 0 1) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (absolutelyContinuousOnInterval_iff ρ 0 1).1 hρ ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hdisj : (1, fun _ : ℕ ↦ (x, y)) ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · simp only [Finset.mem_range, Nat.lt_one_iff] at hi; subst hi; exact ⟨hx, hy⟩
    · simp only [Finset.coe_range, mem_Iio, Nat.lt_one_iff] at hi hj; omega
  simpa using h (1, fun _ ↦ (x, y)) hdisj (by simpa [dist_comm] using hxy)

/-- Every absolutely continuous path on `[0, 1]` is continuous on `Set.Icc 0 1`. -/
theorem IsACPath.continuousOn {E : Type*} [PseudoMetricSpace E] {ρ : ℝ → E}
    (hρ : IsACPath ρ) : ContinuousOn ρ (Icc 0 1) :=
  (congrArg (ContinuousOn ρ) uIcc_zero_one).mp (isACPath_uniformContinuousOn hρ).continuousOn

/-- Post-composition of an absolutely continuous path with a `LipschitzOnWith` map is an
absolutely continuous path. -/
theorem IsACPath.comp_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {ρ : ℝ → E} {φ : E → F} {K : ℝ≥0} {U : Set E} (hρ : IsACPath ρ)
    (hφ : LipschitzOnWith K φ U) (hmaps : MapsTo ρ (Icc 0 1) U) : IsACPath (φ ∘ ρ) :=
  hφ.comp_absolutelyContinuousOnInterval
    ((congrArg (MapsTo ρ · U) uIcc_zero_one).mpr hmaps) hρ

/-- Post-composition of an absolutely continuous path with a `LocallyLipschitz` map is an
absolutely continuous path. -/
theorem IsACPath.comp_locallyLipschitz {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {ρ : ℝ → E} {φ : E → F} (hρ : IsACPath ρ) (hφ : LocallyLipschitz φ) : IsACPath (φ ∘ ρ) := by
  classical
  have hρ0 : AbsolutelyContinuousOnInterval ρ 0 1 := hρ
  have huIcc : uIcc (0 : ℝ) 1 ⊆ Icc 0 1 := uIcc_zero_one.subset
  have hS : IsCompact (ρ '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hρ.continuousOn
  have hex : ∀ x : E, ∃ K : ℝ≥0, ∃ r > (0 : ℝ), LipschitzOnWith K φ (Metric.ball x (2 * r)) := by
    intro x; obtain ⟨K, U, hU, hlip⟩ := hφ x; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨K, r / 2, half_pos hr, hlip.mono ?_⟩
    rwa [mul_div_cancel₀ r (two_ne_zero : (2 : ℝ) ≠ 0)]
  choose Kf rf hrf hlipf using hex
  obtain ⟨s, hs_cov⟩ := hS.elim_finite_subcover (fun x : E ↦ Metric.ball x (rf x))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self (hrf x)⟩)
  let r₀ : ℝ := if hs : s.Nonempty then s.inf' hs rf else 1
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]; split_ifs with hs
    · exact (Finset.lt_inf'_iff hs).2 fun x _ ↦ hrf x
    · exact zero_lt_one
  let K : ℝ≥0 := s.sup Kf
  have hlocal : ∀ y ∈ ρ '' Icc (0 : ℝ) 1, ∀ z ∈ ρ '' Icc (0 : ℝ) 1,
      dist y z < r₀ → dist (φ y) (φ z) ≤ K * dist y z := by
    intro y hy z hz hyz
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hs_cov hy)
    have hs : s.Nonempty := ⟨x, hxs⟩
    have hr₀_le : r₀ ≤ rf x := by simp only [r₀, hs, ↓reduceDIte]; exact Finset.inf'_le rf hxs
    have hy2 : y ∈ Metric.ball x (2 * rf x) := Metric.ball_subset_ball (by linarith [hrf x]) hyx
    have hz2 : z ∈ Metric.ball x (2 * rf x) := by
      rw [Metric.mem_ball] at hyx ⊢; linarith [dist_triangle z y x, dist_comm z y]
    exact ((hlipf x).dist_le_mul y hy2 z hz2).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (Finset.le_sup hxs)) dist_nonneg)
  rw [isACPath_iff, absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hρ_uc⟩ :=
    Metric.uniformContinuousOn_iff.1 (isACPath_uniformContinuousOn hρ) r₀ hr₀
  obtain ⟨δ₂, hδ₂, hρ_ac⟩ :=
    (absolutelyContinuousOnInterval_iff ρ 0 1).1 hρ0 (ε / ((K : ℝ) + 1)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hsum ↦ ?_⟩
  have hsum_le : ∑ i ∈ Finset.range E.1, dist (ρ (E.2 i).1) (ρ (E.2 i).2) < ε / ((K : ℝ) + 1) :=
    hρ_ac E hE (hsum.trans_le (min_le_right _ _))
  calc
    ∑ i ∈ Finset.range E.1, dist (φ (ρ (E.2 i).1)) (φ (ρ (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, (K : ℝ) * dist (ρ (E.2 i).1) (ρ (E.2 i).2) := by
        refine Finset.sum_le_sum fun i hi ↦ hlocal _ ⟨_, huIcc (hE.1 i hi).1, rfl⟩
          _ ⟨_, huIcc (hE.1 i hi).2, rfl⟩
          (hρ_uc (E.2 i).1 (hE.1 i hi).1 (E.2 i).2 (hE.1 i hi).2 ?_)
        exact (Finset.single_le_sum (f := fun j ↦ dist (E.2 j).1 (E.2 j).2)
          (fun _ _ ↦ dist_nonneg) hi).trans_lt (hsum.trans_le (min_le_left _ _))
    _ = (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (ρ (E.2 i).1) (ρ (E.2 i).2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum_le.le (NNReal.coe_nonneg K)
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one (K : ℝ)) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- An absolutely continuous path in a finite-dimensional real normed space is Fréchet
differentiable almost everywhere on `[0, 1]`. -/
theorem IsACPath.ae_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ρ : ℝ → E} (hρ : IsACPath ρ) :
    ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ ρ t := by
  have huIcc : Icc (0 : ℝ) 1 ⊆ uIcc 0 1 := uIcc_zero_one.symm.subset
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ (fun s ↦ e (ρ s) i) t := by
    intro i
    let proj_i : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    have hac : AbsolutelyContinuousOnInterval (proj_i ∘ ρ) 0 1 :=
      proj_i.lipschitzWith.comp_absolutelyContinuousOnInterval hρ
    filter_upwards [AbsolutelyContinuousOnInterval.ae_differentiableAt hac] with t ht htIcc
    exact ht (huIcc htIcc)
  filter_upwards [ae_all_iff.2 hcoord] with t ht htIcc
  have hpi : DifferentiableAt ℝ (fun s ↦ e (ρ s)) t :=
    differentiableAt_pi.2 fun i ↦ ht i htIcc
  simpa [Function.comp_def, e] using e.symm.differentiableAt.comp t hpi

end ACPaths

/-! ### Stampacchia Zero-Level-Set and Agreement Lemmas -/

section Stampacchia

/-- The set of isolated points of any subset `S ⊆ ℝ` is countable. -/
theorem countable_isolated_points (S : Set ℝ) :
    {t ∈ S | ∃ r > 0, Metric.ball t r ∩ S = {t}}.Countable := by
  let Iso : Set ℝ := {t ∈ S | ∃ r > 0, Metric.ball t r ∩ S = {t}}
  have hex : ∀ x : Iso, ∃ q : ℚ × ℚ,
      ∃ r > 0, Metric.ball x.1 r ∩ S = {x.1} ∧ (q.1 : ℝ) ∈ Ioo (x.1 - r) x.1 ∧
        (q.2 : ℝ) ∈ Ioo x.1 (x.1 + r) := by
    rintro ⟨t, _, r, hr, hball⟩
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self t hr)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right t hr)
    exact ⟨(q₁, q₂), r, hr, hball, ⟨hq₁a, hq₁b⟩, ⟨hq₂a, hq₂b⟩⟩
  choose f hf_r hf_pos hf_ball hf_q1 hf_q2 using hex
  have hinj : Function.Injective f := by
    intro x y hxy
    have hx_sub : Ioo ((f x).1 : ℝ) ((f x).2 : ℝ) ⊆ Metric.ball x.1 (hf_r x) := by
      intro z hz; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(hf_q1 x).1, hz.1], by linarith [(hf_q2 x).2, hz.2]⟩
    have hy_in : y.1 ∈ Metric.ball x.1 (hf_r x) ∩ S := by
      refine ⟨hx_sub ?_, y.2.1⟩; rw [hxy]; exact ⟨(hf_q1 y).2, (hf_q2 y).1⟩
    rw [hf_ball x, mem_singleton_iff] at hy_in
    exact Subtype.ext hy_in.symm
  have hcnt : Countable Iso := hinj.countable
  simpa only [Iso, Subtype.range_coe] using @countable_range _ _ hcnt (fun x : Iso ↦ x.1)

private lemma ae_deriv_eq_zero_of_eq_zero_on_normed {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {S : Set ℝ} (hS : ∀ t ∈ S, g t = 0) :
    ∀ᵐ t ∂volume, t ∈ S → DifferentiableAt ℝ g t → deriv g t = 0 := by
  let Iso : Set ℝ := {t ∈ S | ∃ r > 0, Metric.ball t r ∩ S = {t}}
  have hae : ∀ᵐ t ∂volume, t ∉ Iso := by
    rw [ae_iff]; simpa [Iso] using (countable_isolated_points S).measure_zero volume
  filter_upwards [hae] with t ht_not_iso htS hg
  have hex : ∀ n : ℕ, ∃ s : ℝ, s ∈ Metric.ball t ((n : ℝ) + 1)⁻¹ ∩ S ∧ s ≠ t := by
    intro n; by_contra hnone; push Not at hnone
    apply ht_not_iso
    refine ⟨htS, ((n : ℝ) + 1)⁻¹, inv_add_one_pos n, ?_⟩
    ext s; simp only [mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hs ↦ hnone s hs,
      fun hs ↦ by rcases hs with rfl; exact ⟨Metric.mem_ball_self (inv_add_one_pos n), htS⟩⟩
  choose s hs_mem hs_ne using hex
  have hs_tendsto : Tendsto s atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (Metric.mem_ball.1 (hs_mem n).1).le) tendsto_inv_add_one), .of_forall hs_ne⟩
  have hslope_zero : (fun n ↦ slope g t (s n)) = fun _ ↦ (0 : F) := by
    ext n; simp [slope, vsub_eq_sub, hS (s n) (hs_mem n).2, hS t htS]
  have hslope_tendsto := (hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt).comp hs_tendsto
  rw [Function.comp_def, hslope_zero] at hslope_tendsto
  exact tendsto_nhds_unique hslope_tendsto tendsto_const_nhds

private lemma ae_deriv_eq_of_eqOn_normed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g₁ g₂ : ℝ → F} {S : Set ℝ} (hS : Set.EqOn g₁ g₂ S) :
    ∀ᵐ t ∂volume, t ∈ S → DifferentiableAt ℝ g₁ t → DifferentiableAt ℝ g₂ t →
      deriv g₁ t = deriv g₂ t := by
  filter_upwards [ae_deriv_eq_zero_of_eq_zero_on_normed (g := fun t ↦ g₁ t - g₂ t)
    (fun t ht ↦ sub_eq_zero.2 (hS ht))] with t ht htS hd₁ hd₂
  have hsub : deriv (g₁ - g₂) t = 0 := ht htS (hd₁.sub hd₂)
  rw [deriv_sub hd₁ hd₂, sub_eq_zero] at hsub
  exact hsub

/-- **Stampacchia zero-level-set lemma**: if `g : ℝ → ℝ` vanishes on `S ⊆ ℝ`, then `deriv g t = 0`
at almost every `t ∈ S` where `g` is differentiable. -/
theorem ae_deriv_eq_zero_of_eq_zero_on {g : ℝ → ℝ} {S : Set ℝ} (hS : ∀ t ∈ S, g t = 0) :
    ∀ᵐ t ∂volume, t ∈ S → DifferentiableAt ℝ g t → deriv g t = 0 :=
  ae_deriv_eq_zero_of_eq_zero_on_normed hS

/-- **Stampacchia agreement lemma**: if `g₁, g₂ : ℝ → ℝ` agree on `S ⊆ ℝ`, then their derivatives
agree at almost every `t ∈ S` where both are differentiable. -/
theorem ae_deriv_eq_of_eqOn {g₁ g₂ : ℝ → ℝ} {S : Set ℝ} (hS : Set.EqOn g₁ g₂ S) :
    ∀ᵐ t ∂volume, t ∈ S → DifferentiableAt ℝ g₁ t → DifferentiableAt ℝ g₂ t →
      deriv g₁ t = deriv g₂ t :=
  ae_deriv_eq_of_eqOn_normed hS

/-- Coordinatewise Stampacchia agreement lemma for `Pi`-valued curves `ℝ → (ι → ℝ)`. -/
theorem ae_deriv_pi_eq_of_eqOn {ι : Type*} [Countable ι] {g₁ g₂ : ℝ → (ι → ℝ)} {S : Set ℝ}
    (hS : Set.EqOn g₁ g₂ S) :
    ∀ᵐ t ∂volume, t ∈ S → DifferentiableAt ℝ g₁ t → DifferentiableAt ℝ g₂ t →
      deriv g₁ t = deriv g₂ t := by
  have hcoord : ∀ i : ι, ∀ᵐ t ∂volume, t ∈ S → DifferentiableAt ℝ (fun s ↦ g₁ s i) t →
      DifferentiableAt ℝ (fun s ↦ g₂ s i) t →
      deriv (fun s ↦ g₁ s i) t = deriv (fun s ↦ g₂ s i) t :=
    fun i ↦ ae_deriv_eq_of_eqOn fun t ht ↦ congr_fun (hS ht) i
  filter_upwards [ae_all_iff.2 hcoord] with t ht htS hd₁ hd₂
  ext i
  have hi₁ : deriv (fun s ↦ g₁ s i) t = deriv g₁ t i := DFunLike.congr_fun (fderiv_apply hd₁ i) 1
  have hi₂ : deriv (fun s ↦ g₂ s i) t = deriv g₂ t i := DFunLike.congr_fun (fderiv_apply hd₂ i) 1
  rw [← hi₁, ← hi₂]
  exact ht i htS (differentiableAt_pi.1 hd₁ i) (differentiableAt_pi.1 hd₂ i)

end Stampacchia

/-! ### Bolte–Pauwels Conservative Jacobians, Gradients, and Matrix Jacobians -/

section CoreDefinitions

/-- **Bolte–Pauwels conservative Jacobian**: `J : E → Set (E →L[ℝ] F)` has nonempty values, is
locally bounded, has closed graph in `E × (E →L[ℝ] F)`, and satisfies
`deriv (φ ∘ ρ) t = L (deriv ρ t)` almost everywhere on `[0, 1]` along every AC path `ρ`. -/
def IsConservativeJacobian {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) (J : E → Set (E →L[ℝ] F)) : Prop :=
  (∀ x, (J x).Nonempty) ∧
  (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ L ∈ J x, ‖L‖ ≤ M) ∧
  IsClosed {p : E × (E →L[ℝ] F) | p.2 ∈ J p.1} ∧
  (∀ ρ : ℝ → E, IsACPath ρ →
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
      (DifferentiableAt ℝ ρ t → ∀ L ∈ J (ρ t), deriv (φ ∘ ρ) t = L (deriv ρ t)))

/-- Definitional unfolding of `Optimization.IsConservativeJacobian`. -/
theorem isConservativeJacobian_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) (J : E → Set (E →L[ℝ] F)) :
    IsConservativeJacobian φ J ↔
      (∀ x, (J x).Nonempty) ∧ (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ L ∈ J x, ‖L‖ ≤ M) ∧
      IsClosed {p : E × (E →L[ℝ] F) | p.2 ∈ J p.1} ∧ (∀ ρ : ℝ → E, IsACPath ρ →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
          (DifferentiableAt ℝ ρ t → ∀ L ∈ J (ρ t), deriv (φ ∘ ρ) t = L (deriv ρ t))) := Iff.rfl

/-- Logical characterization of `Optimization.IsConservativeJacobian`. -/
@[simp, grind =] theorem isConservativeJacobian_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}
    {J : E → Set (E →L[ℝ] F)} :
    IsConservativeJacobian φ J ↔
      (∀ x, (J x).Nonempty) ∧ (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ L ∈ J x, ‖L‖ ≤ M) ∧
      IsClosed {p : E × (E →L[ℝ] F) | p.2 ∈ J p.1} ∧ (∀ ρ : ℝ → E, IsACPath ρ →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
          (DifferentiableAt ℝ ρ t → ∀ L ∈ J (ρ t), deriv (φ ∘ ρ) t = L (deriv ρ t))) := Iff.rfl

/-- **Path-differentiability**: `φ : E → F` admits at least one conservative Jacobian. -/
def IsPathDifferentiable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) : Prop :=
  ∃ J, IsConservativeJacobian φ J

/-- Definitional unfolding of `Optimization.IsPathDifferentiable`. -/
theorem isPathDifferentiable_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) :
    IsPathDifferentiable φ ↔ ∃ J, IsConservativeJacobian φ J := Iff.rfl

/-- Logical characterization of `Optimization.IsPathDifferentiable`. -/
@[simp, grind =] theorem isPathDifferentiable_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} :
    IsPathDifferentiable φ ↔ ∃ J, IsConservativeJacobian φ J := Iff.rfl

/-- **Bolte–Pauwels conservative gradient** on a real inner product space `E`. -/
def IsConservativeGradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (J : E → Set E) : Prop :=
  (∀ x, (J x).Nonempty) ∧
  (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ v ∈ J x, ‖v‖ ≤ M) ∧
  IsClosed {p : E × E | p.2 ∈ J p.1} ∧
  (∀ ρ : ℝ → E, IsACPath ρ →
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
      (DifferentiableAt ℝ ρ t → ∀ v ∈ J (ρ t), deriv (φ ∘ ρ) t = inner ℝ v (deriv ρ t)))

/-- Definitional unfolding of `Optimization.IsConservativeGradient`. -/
theorem isConservativeGradient_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (J : E → Set E) :
    IsConservativeGradient φ J ↔
      (∀ x, (J x).Nonempty) ∧ (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ v ∈ J x, ‖v‖ ≤ M) ∧
      IsClosed {p : E × E | p.2 ∈ J p.1} ∧ (∀ ρ : ℝ → E, IsACPath ρ →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
          (DifferentiableAt ℝ ρ t →
            ∀ v ∈ J (ρ t), deriv (φ ∘ ρ) t = inner ℝ v (deriv ρ t))) := Iff.rfl

/-- Logical characterization of `Optimization.IsConservativeGradient`. -/
@[simp, grind =] theorem isConservativeGradient_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} {J : E → Set E} :
    IsConservativeGradient φ J ↔
      (∀ x, (J x).Nonempty) ∧ (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ v ∈ J x, ‖v‖ ≤ M) ∧
      IsClosed {p : E × E | p.2 ∈ J p.1} ∧ (∀ ρ : ℝ → E, IsACPath ρ →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
          (DifferentiableAt ℝ ρ t →
            ∀ v ∈ J (ρ t), deriv (φ ∘ ρ) t = inner ℝ v (deriv ρ t))) := Iff.rfl

private lemma isConservativeJacobian_image_cle {E F M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [AddCommMonoid M] [Module ℝ M] [TopologicalSpace M]
    (e : M ≃L[ℝ] (E →L[ℝ] F)) (φ : E → F) (J : E → Set M) :
    IsConservativeJacobian φ (fun x ↦ e '' J x) ↔
      (∀ x, (J x).Nonempty) ∧
      (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ B : ℝ, ∀ x ∈ U, ∀ m ∈ J x, ‖e m‖ ≤ B) ∧
      IsClosed {p : E × M | p.2 ∈ J p.1} ∧
      (∀ ρ : ℝ → E, IsACPath ρ →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
          (DifferentiableAt ℝ ρ t → ∀ m ∈ J (ρ t), deriv (φ ∘ ρ) t = e m (deriv ρ t))) := by
  refine ⟨fun ⟨hne, hbd, hcl, hpath⟩ ↦ ⟨fun x ↦ ?_, ?_, ?_, ?_⟩,
    fun ⟨hne, hbd, hcl, hpath⟩ ↦ ⟨fun x ↦ (hne x).image e, ?_, ?_, ?_⟩⟩
  · obtain ⟨L, m, hm, _⟩ := hne x; exact ⟨m, hm⟩
  · refine fun x₀ ↦ let ⟨U, hU, B, hB⟩ := hbd x₀
      ⟨U, hU, B, fun x hx m hm ↦ hB x hx (e m) ⟨m, hm, rfl⟩⟩
  · have hpre : {p : E × M | p.2 ∈ J p.1} =
        (fun p : E × M ↦ (p.1, e p.2)) ⁻¹' {q | q.2 ∈ e '' J q.1} := by
      ext ⟨x, m⟩
      simp only [mem_ofPred_eq, mem_preimage, mem_image, e.injective.eq_iff, exists_eq_right]
    rw [hpre]; exact hcl.preimage (continuous_fst.prodMk (e.continuous.comp continuous_snd))
  · intro ρ hρ; filter_upwards [hpath ρ hρ] with t ⟨hd, hc⟩
    exact ⟨hd, fun hρt m hm ↦ hc hρt (e m) ⟨m, hm, rfl⟩⟩
  · refine fun x₀ ↦ let ⟨U, hU, B, hB⟩ := hbd x₀; ⟨U, hU, B, fun x hx L hL ↦ ?_⟩
    obtain ⟨m, hm, rfl⟩ := hL; exact hB x hx m hm
  · have hpre : {p : E × (E →L[ℝ] F) | p.2 ∈ e '' J p.1} =
        (fun p : E × (E →L[ℝ] F) ↦ (p.1, e.symm p.2)) ⁻¹' {q | q.2 ∈ J q.1} := by
      ext ⟨x, L⟩; simp only [mem_ofPred_eq, mem_preimage, mem_image]
      exact ⟨fun ⟨m, hm, hmL⟩ ↦ by simpa [← hmL] using hm,
        fun h ↦ ⟨e.symm L, h, e.apply_symm_apply L⟩⟩
    rw [hpre]; exact hcl.preimage (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  · intro ρ hρ; filter_upwards [hpath ρ hρ] with t ⟨hd, hc⟩
    refine ⟨hd, fun hρt L hL ↦ ?_⟩; obtain ⟨m, hm, rfl⟩ := hL; exact hc hρt m hm

/-- In a complete real inner product space, `IsConservativeGradient φ J` is equivalent to
`IsConservativeJacobian φ (fun x ↦ innerSL ℝ '' J x)`. -/
theorem isConservativeGradient_iff_isConservativeJacobian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {J : E → Set E} :
    IsConservativeGradient φ J ↔ IsConservativeJacobian φ (fun x ↦ innerSL ℝ '' J x) := by
  let e : E ≃L[ℝ] (E →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  have he : (⇑e : E → (E →L[ℝ] ℝ)) = innerSL ℝ := funext fun v ↦ by ext w; rfl
  rw [← he, isConservativeJacobian_image_cle e φ J]
  simp only [IsConservativeGradient, he, innerSL_apply_norm, innerSL_apply_apply]

/-- **Matrix-valued Bolte–Pauwels conservative Jacobian** on `(Fin n → ℝ) → (Fin m → ℝ)`. -/
def IsMatrixConservativeJacobian {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (J : (Fin n → ℝ) → Set (Matrix (Fin m) (Fin n) ℝ)) : Prop :=
  (∀ x, (J x).Nonempty) ∧
  (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ A ∈ J x, ∀ i j, |A i j| ≤ M) ∧
  IsClosed {p : (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ | p.2 ∈ J p.1} ∧
  (∀ ρ : ℝ → (Fin n → ℝ), IsACPath ρ →
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
      (DifferentiableAt ℝ ρ t → ∀ A ∈ J (ρ t), deriv (φ ∘ ρ) t = A *ᵥ deriv ρ t))

/-- Definitional unfolding of `Optimization.IsMatrixConservativeJacobian`. -/
theorem isMatrixConservativeJacobian_def {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (J : (Fin n → ℝ) → Set (Matrix (Fin m) (Fin n) ℝ)) :
    IsMatrixConservativeJacobian φ J ↔
      (∀ x, (J x).Nonempty) ∧
      (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ A ∈ J x, ∀ i j, |A i j| ≤ M) ∧
      IsClosed {p : (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ | p.2 ∈ J p.1} ∧
      (∀ ρ : ℝ → (Fin n → ℝ), IsACPath ρ →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
          (DifferentiableAt ℝ ρ t →
            ∀ A ∈ J (ρ t), deriv (φ ∘ ρ) t = A *ᵥ deriv ρ t)) := Iff.rfl

/-- Logical characterization of `Optimization.IsMatrixConservativeJacobian`. -/
@[simp, grind =] theorem isMatrixConservativeJacobian_iff {n m : ℕ}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {J : (Fin n → ℝ) → Set (Matrix (Fin m) (Fin n) ℝ)} :
    IsMatrixConservativeJacobian φ J ↔
      (∀ x, (J x).Nonempty) ∧
      (∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ A ∈ J x, ∀ i j, |A i j| ≤ M) ∧
      IsClosed {p : (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ | p.2 ∈ J p.1} ∧
      (∀ ρ : ℝ → (Fin n → ℝ), IsACPath ρ →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (φ ∘ ρ) t ∧
          (DifferentiableAt ℝ ρ t →
            ∀ A ∈ J (ρ t), deriv (φ ∘ ρ) t = A *ᵥ deriv ρ t)) := Iff.rfl

/-- Equivalence between `IsMatrixConservativeJacobian` and `IsConservativeJacobian` via
`Matrix.toLin'`. -/
theorem isMatrixConservativeJacobian_iff_isConservativeJacobian {n m : ℕ}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {J : (Fin n → ℝ) → Set (Matrix (Fin m) (Fin n) ℝ)} :
    IsMatrixConservativeJacobian φ J ↔
      IsConservativeJacobian φ
        (fun x ↦ (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) '' J x) := by
  let e := matrixToCLM n m
  have he : (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) = ⇑e := rfl
  rw [he, isConservativeJacobian_image_cle e φ J]
  simp only [IsMatrixConservativeJacobian]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun hbd x₀ ↦ ?_, fun hbd x₀ ↦ ?_⟩
  · obtain ⟨U, hU, M, hM⟩ := hbd x₀
    refine ⟨U, hU, (n : ℝ) * max M 0, fun x hx A hA ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [matrixToCLM_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    calc
      |∑ j : Fin n, A i j * v j| ≤ ∑ j : Fin n, |A i j| * |v j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
      _ ≤ ∑ _j : Fin n, max M 0 * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul ((hM x hx A hA i j).trans (le_max_left M 0)) (norm_le_pi_norm v j)
          (abs_nonneg _) (le_max_right M 0)
      _ = (n : ℝ) * max M 0 * ‖v‖ := by simp [mul_assoc]
  · obtain ⟨U, hU, M, hM⟩ := hbd x₀
    refine ⟨U, hU, M, fun x hx A hA i j ↦ ?_⟩
    have hnorm : ‖Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; by_cases hkj : k = j <;> simp [hkj]
    calc
      |A i j| = |(e A (Pi.single j 1)) i| := by
        simp [e, matrixToCLM_apply, Matrix.mulVec_single]
      _ ≤ ‖e A (Pi.single j 1)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (e A (Pi.single j 1)) i)
      _ ≤ ‖e A‖ * 1 := (e A).le_opNorm_of_le hnorm
      _ ≤ M := by simpa using hM x hx A hA

private lemma isACPath_eucl_iff {n : ℕ} (ρ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsACPath ρ ↔ IsACPath (fun t ↦ (ρ t).ofLp) := by
  have h1 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]; intro i
      exact (Real.dist_eq _ _).le.trans
        ((PiLp.norm_apply_le (x - y) i).trans_eq (dist_eq_norm x y).symm)
  have h2 : LipschitzWith ⟨Real.sqrt n, Real.sqrt_nonneg n⟩
      (fun u : Fin n → ℝ ↦ WithLp.toLp 2 u) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      calc
        Real.sqrt (∑ i : Fin n, ‖u i - v i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, dist u v ^ 2) := Real.sqrt_le_sqrt <|
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist u v i)) 2
        _ = Real.sqrt n * dist u v := by
            simp [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq dist_nonneg]
  exact ⟨fun hρ ↦ hρ.comp_lipschitzOnWith h1.lipschitzOnWith (mapsTo_univ _ _),
    fun hρ ↦ hρ.comp_lipschitzOnWith h2.lipschitzOnWith (mapsTo_univ _ _)⟩

/-- Equivalence between `m = 1` matrix conservative Jacobians on `(Fin n → ℝ) → (Fin 1 → ℝ)`
and conservative gradients on `EuclideanSpace ℝ (Fin n)`. -/
theorem isMatrixConservativeJacobian_fin1_iff_isConservativeGradient {n : ℕ}
    {φ : (Fin n → ℝ) → (Fin 1 → ℝ)} {J : (Fin n → ℝ) → Set (Matrix (Fin 1) (Fin n) ℝ)} :
    IsMatrixConservativeJacobian φ J ↔
      IsConservativeGradient (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x.ofLp 0)
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (fun A : Matrix (Fin 1) (Fin n) ℝ ↦ WithLp.toLp 2 (A 0)) '' J x.ofLp) := by
  let re := rowMatrixToEucl n
  let ee := EuclideanSpace.equiv (Fin n) ℝ
  have hre : (fun A : Matrix (Fin 1) (Fin n) ℝ ↦ WithLp.toLp 2 (A 0)) = ⇑re := rfl
  rw [hre]
  have hdiff_iff : ∀ (ρ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ),
      DifferentiableAt ℝ ρ t ↔ DifferentiableAt ℝ (fun s ↦ (ρ s).ofLp) t := fun ρ t ↦
    ⟨fun h ↦ by simpa [Function.comp_def, ee] using ee.differentiableAt.comp t h,
     fun h ↦ by simpa [Function.comp_def, ee] using ee.symm.differentiableAt.comp t h⟩
  have hderiv_ofLp : ∀ (ρ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ),
      DifferentiableAt ℝ ρ t → (deriv ρ t).ofLp = deriv (fun s ↦ (ρ s).ofLp) t := fun ρ t hd ↦
    (HasFDerivAt.comp_hasDerivAt t ee.toContinuousLinearMap.hasFDerivAt hd.hasDerivAt).deriv.symm
  have hdiff_fin1 : ∀ (g : ℝ → (Fin 1 → ℝ)) (t : ℝ),
      DifferentiableAt ℝ g t ↔ DifferentiableAt ℝ (fun s ↦ g s 0) t := fun g t ↦ by
    rw [differentiableAt_pi]; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  have hderiv_fin1 : ∀ (g : ℝ → (Fin 1 → ℝ)) (t : ℝ),
      DifferentiableAt ℝ g t → deriv g t = fun _ ↦ deriv (fun s ↦ g s 0) t := fun g t hd ↦ by
    rw [deriv_pi (differentiableAt_pi.1 hd)]; ext i; fin_cases i; rfl
  refine ⟨fun ⟨hne, hbd, hcl, hpath⟩ ↦ ⟨fun x ↦ (hne x.ofLp).image re, ?_, ?_, ?_⟩,
    fun ⟨hne, hbd, hcl, hpath⟩ ↦ ⟨fun x ↦ ?_, ?_, ?_, ?_⟩⟩
  · refine fun x₀ ↦ let ⟨U, hU, M, hM⟩ := hbd x₀.ofLp
      ⟨ee ⁻¹' U, ee.continuous.continuousAt.preimage_mem_nhds hU,
        Real.sqrt n * max M 0, fun x hx v hv ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := hv; rw [EuclideanSpace.norm_eq]
    calc
      Real.sqrt (∑ j : Fin n, ‖A 0 j‖ ^ 2)
        ≤ Real.sqrt (∑ _j : Fin n, (max M 0) ^ 2) := Real.sqrt_le_sqrt <|
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((Real.norm_eq_abs _).le.trans ((hM x.ofLp hx A hA 0 j).trans (le_max_left M 0))) 2
      _ = Real.sqrt n * max M 0 := by
          simp [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_max_right M 0)]
  · have hpre : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.2 ∈ re '' J p.1.ofLp} =
        (fun p ↦ (p.1.ofLp, re.symm p.2)) ⁻¹' {p | p.2 ∈ J p.1} := by
      ext ⟨x, v⟩; simp only [mem_ofPred_eq, mem_preimage, mem_image]
      exact ⟨fun ⟨A, hA, hAv⟩ ↦ by simpa [← hAv] using hA,
        fun h ↦ ⟨re.symm v, h, re.apply_symm_apply v⟩⟩
    rw [hpre]; exact hcl.preimage ((ee.continuous.comp continuous_fst).prodMk
      (re.symm.continuous.comp continuous_snd))
  · intro ρ hρ
    filter_upwards [hpath (fun t ↦ (ρ t).ofLp) ((isACPath_eucl_iff ρ).1 hρ)] with t ⟨hd, hchain⟩
    refine ⟨(hdiff_fin1 (φ ∘ fun s ↦ (ρ s).ofLp) t).1 hd, fun hρt v hv ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := hv
    have hmul := congr_fun (hchain ((hdiff_iff ρ t).1 hρt) A hA) 0
    rw [hderiv_fin1 (φ ∘ fun s ↦ (ρ s).ofLp) t hd, ← hderiv_ofLp ρ t hρt] at hmul
    change deriv (fun s ↦ φ (ρ s).ofLp 0) t = (A *ᵥ (deriv ρ t).ofLp) 0 at hmul
    change deriv (fun s ↦ φ (ρ s).ofLp 0) t = _
    rw [hmul, Matrix.mulVec, dotProduct, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _
  · obtain ⟨v, A, hA, _⟩ := hne (WithLp.toLp 2 x); exact ⟨A, hA⟩
  · refine fun x₀ ↦ let ⟨U, hU, M, hM⟩ := hbd (WithLp.toLp 2 x₀)
      ⟨ee.symm ⁻¹' U, ee.symm.continuous.continuousAt.preimage_mem_nhds hU,
        M, fun x hx A hA i j ↦ ?_⟩
    fin_cases i; change |A 0 j| ≤ M
    have h0 : (re A).ofLp j = A 0 j := rfl
    rw [← h0]
    exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (re A) j)).trans
      (hM (WithLp.toLp 2 x) hx (re A) ⟨A, hA, rfl⟩)
  · have hpre : {p : (Fin n → ℝ) × Matrix (Fin 1) (Fin n) ℝ | p.2 ∈ J p.1} =
        (fun p ↦ (WithLp.toLp 2 p.1, re p.2)) ⁻¹' {p | p.2 ∈ re '' J p.1.ofLp} := by
      ext ⟨x, A⟩
      simp only [mem_ofPred_eq, mem_preimage, mem_image, re.injective.eq_iff, exists_eq_right]
    rw [hpre]; exact hcl.preimage ((ee.symm.continuous.comp continuous_fst).prodMk
      (re.continuous.comp continuous_snd))
  · intro ρ hρ
    let ρe : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ WithLp.toLp 2 (ρ t)
    filter_upwards [hpath ρe ((isACPath_eucl_iff ρe).2 hρ)] with t ⟨hd, hchain⟩
    have hd_pi : DifferentiableAt ℝ (φ ∘ ρ) t := (hdiff_fin1 (φ ∘ ρ) t).2 hd
    refine ⟨hd_pi, fun hρt A hA ↦ ?_⟩
    have hρet : DifferentiableAt ℝ ρe t := (hdiff_iff ρe t).2 hρt
    have heq := hchain hρet (re A) ⟨A, hA, rfl⟩
    rw [hderiv_fin1 (φ ∘ ρ) t hd_pi]; ext i; fin_cases i; dsimp only
    change deriv ((fun x : EuclideanSpace ℝ (Fin n) ↦ φ x.ofLp 0) ∘ ρe) t = _
    rw [heq, PiLp.inner_apply, Matrix.mulVec, dotProduct, ← hderiv_ofLp ρe t hρet]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _

end CoreDefinitions

/-! ### Basic Properties, Smoothness, Linearity, and Products -/

section BasicProperties

/-- In finite dimensions, every conservative Jacobian has compact values. -/
theorem IsConservativeJacobian.isCompact_values {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) (x : E) : IsCompact (J x) := by
  obtain ⟨U, hU, M, hM⟩ := hJ.2.1 x
  exact (isCompact_closedBall (0 : E →L[ℝ] F) M).of_isClosed_subset
    (hJ.2.2.1.preimage (continuous_const.prodMk continuous_id))
    fun L hL ↦ mem_closedBall_zero (hM x (mem_of_mem_nhds hU) L hL)

/-- Any constant map admits `{0}` as a conservative Jacobian. -/
theorem isConservativeJacobian_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    IsConservativeJacobian (fun _ : E ↦ c) (fun _ ↦ {0}) := by
  refine ⟨fun _ ↦ singleton_nonempty 0, fun _ ↦ ⟨univ, univ_mem, 0, fun _ _ L hL ↦ ?_⟩, ?_, ?_⟩
  · rw [mem_singleton_iff.1 hL, norm_zero]
  · exact isClosed_singleton.preimage continuous_snd
  · intro ρ _
    refine .of_forall fun t ↦ ⟨differentiableAt_const c, fun _ L hL ↦ ?_⟩
    rw [mem_singleton_iff.1 hL]
    change deriv (fun _ : ℝ ↦ c) t = (0 : E →L[ℝ] F) (deriv ρ t)
    rw [deriv_const t c]; simp

/-- The identity map on a finite-dimensional real normed space admits `{ContinuousLinearMap.id ℝ E}`
as a conservative Jacobian. -/
theorem isConservativeJacobian_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    IsConservativeJacobian (id : E → E) (fun _ ↦ {ContinuousLinearMap.id ℝ E}) := by
  refine ⟨fun _ ↦ singleton_nonempty _, fun _ ↦ ⟨univ, univ_mem, 1, fun _ _ L hL ↦ ?_⟩, ?_, ?_⟩
  · rw [mem_singleton_iff.1 hL]; exact ContinuousLinearMap.norm_id_le
  · exact isClosed_singleton.preimage continuous_snd
  · intro ρ hρ
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hρ.ae_differentiableAt] with t hρt
    refine ⟨hρt, fun _ L hL ↦ ?_⟩
    rw [mem_singleton_iff.1 hL, ContinuousLinearMap.id_apply]; rfl

/-- Every `ContDiff ℝ 1` map on a finite-dimensional real normed space admits `{fderiv ℝ φ x}` as
a conservative Jacobian. -/
theorem isConservativeJacobian_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}
    (hφ : ContDiff ℝ 1 φ) :
    IsConservativeJacobian φ (fun x ↦ {fderiv ℝ φ x}) := by
  have hcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  refine ⟨fun _ ↦ singleton_nonempty _, fun x₀ ↦ ?_, ?_, ?_⟩
  · refine ⟨{x | ‖fderiv ℝ φ x‖ < ‖fderiv ℝ φ x₀‖ + 1},
      (continuous_norm.comp hcont).continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)),
      ‖fderiv ℝ φ x₀‖ + 1, fun x hx L hL ↦ ?_⟩
    rw [mem_singleton_iff.1 hL]; exact le_of_lt hx
  · have hgr : {p : E × (E →L[ℝ] F) | p.2 ∈ ({fderiv ℝ φ p.1} : Set _)} =
        {p : E × (E →L[ℝ] F) | p.2 = fderiv ℝ φ p.1} := by ext ⟨x, L⟩; simp
    rw [hgr]; exact isClosed_eq continuous_snd (hcont.comp continuous_fst)
  · intro ρ hρ
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hρ.ae_differentiableAt] with t hρt
    have hφd : DifferentiableAt ℝ φ (ρ t) := hφ.differentiable one_ne_zero (ρ t)
    refine ⟨hφd.comp t hρt, fun _ L hL ↦ ?_⟩
    rw [mem_singleton_iff.1 hL]
    exact (hφd.hasFDerivAt.comp_hasDerivAt t hρt.hasDerivAt).deriv

/-- Every `ContDiff ℝ 1` scalar function on a finite-dimensional real inner product space admits
`{gradient φ x}` as a conservative gradient. -/
theorem isConservativeGradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsConservativeGradient φ (fun x ↦ {gradient φ x}) := by
  rw [isConservativeGradient_iff_isConservativeJacobian]
  have himg : (fun x ↦ innerSL ℝ '' ({gradient φ x} : Set E)) = fun x ↦ {fderiv ℝ φ x} := by
    ext x L; simp only [mem_image, mem_singleton_iff, exists_eq_left]
    exact ⟨fun hL ↦ by rw [← hL]; ext v; exact InnerProductSpace.toDual_symm_apply,
      fun hL ↦ by rw [hL]; ext v; exact InnerProductSpace.toDual_symm_apply⟩
  rw [himg]; exact isConservativeJacobian_of_contDiff hφ

/-- Every `ContDiff ℝ 1` coordinate map admits `{LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap}`
as a matrix conservative Jacobian. -/
theorem isMatrixConservativeJacobian_of_contDiff {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hφ : ContDiff ℝ 1 φ) :
    IsMatrixConservativeJacobian φ
      (fun x ↦ {LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap}) := by
  rw [isMatrixConservativeJacobian_iff_isConservativeJacobian]
  have himg : (fun x ↦ (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) ''
      ({LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap} : Set (Matrix (Fin m) (Fin n) ℝ))) =
      fun x ↦ {fderiv ℝ φ x} := by
    ext x L; simp only [mem_image, mem_singleton_iff, exists_eq_left]
    exact ⟨fun hL ↦ by rw [← hL]; ext v; simp, fun hL ↦ by rw [hL]; ext v; simp⟩
  rw [himg]; exact isConservativeJacobian_of_contDiff hφ

/-- Sum rule for conservative Jacobians in finite dimensions. -/
theorem IsConservativeJacobian.add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {φ₁ φ₂ : E → F} {J₁ J₂ : E → Set (E →L[ℝ] F)}
    (h₁ : IsConservativeJacobian φ₁ J₁) (h₂ : IsConservativeJacobian φ₂ J₂) :
    IsConservativeJacobian (φ₁ + φ₂) (fun x ↦ J₁ x + J₂ x) := by
  refine ⟨fun x ↦ let ⟨L₁, hL₁⟩ := h₁.1 x; let ⟨L₂, hL₂⟩ := h₂.1 x
      ⟨L₁ + L₂, Set.add_mem_add hL₁ hL₂⟩, ?_, ?_, ?_⟩
  · intro x₀
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := h₁.2.1 x₀
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := h₂.2.1 x₀
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, M₁ + M₂, fun x hx L hL ↦ ?_⟩
    obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := Set.mem_add.1 hL
    exact (norm_add_le L₁ L₂).trans (add_le_add (hM₁ x hx.1 L₁ hL₁) (hM₂ x hx.2 L₂ hL₂))
  · refine isClosed_graph_of_seq (fun x ↦ J₁ x + J₂ x) fun xs x Ls L hxs hLs hmem ↦ ?_
    choose As hAs Bs hBs hAB using fun n ↦ Set.mem_add.1 (hmem n)
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := h₁.2.1 x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hxs.eventually hU₁)
    obtain ⟨A, _, ψ, hψ, hA_lim⟩ := (isCompact_closedBall (0 : E →L[ℝ] F) M₁).tendsto_subseq
      (x := fun k ↦ As (k + N)) fun k ↦ mem_closedBall_zero
        (hM₁ _ (hN (k + N) (Nat.le_add_left N k)) _ (hAs (k + N)))
    have hxs_sub := (hxs.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop
    have hLs_sub := (hLs.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop
    have hB_lim : Tendsto (fun k ↦ Bs (ψ k + N)) atTop (𝓝 (L - A)) :=
      (hLs_sub.sub hA_lim).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [← hAB (ψ k + N), add_sub_cancel_left]
    have hA_in : A ∈ J₁ x :=
      h₁.2.2.1.mem_of_tendsto (hxs_sub.prodMk_nhds hA_lim) (.of_forall fun k ↦ hAs (ψ k + N))
    have hB_in : L - A ∈ J₂ x :=
      h₂.2.2.1.mem_of_tendsto (hxs_sub.prodMk_nhds hB_lim) (.of_forall fun k ↦ hBs (ψ k + N))
    exact add_sub_cancel A L ▸ Set.add_mem_add hA_in hB_in
  · intro ρ hρ
    filter_upwards [h₁.2.2.2 ρ hρ, h₂.2.2.2 ρ hρ] with t ⟨hd₁, hc₁⟩ ⟨hd₂, hc₂⟩
    refine ⟨hd₁.add hd₂, fun hρt L hL ↦ ?_⟩
    obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := Set.mem_add.1 hL
    change deriv ((φ₁ ∘ ρ) + (φ₂ ∘ ρ)) t = _
    rw [deriv_add hd₁ hd₂, hc₁ hρt L₁ hL₁, hc₂ hρt L₂ hL₂]; rfl

/-- Negation rule for conservative Jacobians. -/
theorem IsConservativeJacobian.neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) : IsConservativeJacobian (-φ) (fun x ↦ -J x) := by
  refine ⟨fun x ↦ let ⟨L, hL⟩ := hJ.1 x; ⟨-L, Set.neg_mem_neg.2 hL⟩, ?_, ?_, ?_⟩
  · intro x₀; obtain ⟨U, hU, M, hM⟩ := hJ.2.1 x₀
    exact ⟨U, hU, M, fun x hx L hL ↦ by simpa using hM x hx (-L) (Set.mem_neg.1 hL)⟩
  · have hpre : {p : E × (E →L[ℝ] F) | p.2 ∈ -J p.1} =
        (fun p : E × (E →L[ℝ] F) ↦ (p.1, -p.2)) ⁻¹' {p | p.2 ∈ J p.1} := by
      ext ⟨x, L⟩; simp [Set.mem_neg]
    rw [hpre]; exact hJ.2.2.1.preimage (continuous_fst.prodMk continuous_snd.neg)
  · intro ρ hρ
    filter_upwards [hJ.2.2.2 ρ hρ] with t ⟨hd, hc⟩
    refine ⟨hd.neg, fun hρt L hL ↦ ?_⟩
    change deriv (-(φ ∘ ρ)) t = _
    rw [deriv.neg, hc hρt (-L) (Set.mem_neg.1 hL)]; simp

/-- Subtraction rule for conservative Jacobians in finite dimensions. -/
theorem IsConservativeJacobian.sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {φ₁ φ₂ : E → F} {J₁ J₂ : E → Set (E →L[ℝ] F)}
    (h₁ : IsConservativeJacobian φ₁ J₁) (h₂ : IsConservativeJacobian φ₂ J₂) :
    IsConservativeJacobian (φ₁ - φ₂) (fun x ↦ J₁ x - J₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiplication rule for conservative Jacobians. -/
theorem IsConservativeJacobian.const_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) (c : ℝ) :
    IsConservativeJacobian (c • φ) (fun x ↦ c • J x) := by
  refine ⟨fun x ↦ let ⟨L, hL⟩ := hJ.1 x; ⟨c • L, smul_mem_smul_set hL⟩, ?_, ?_, ?_⟩
  · intro x₀; obtain ⟨U, hU, M, hM⟩ := hJ.2.1 x₀
    refine ⟨U, hU, |c| * max M 0, fun x hx L hL ↦ ?_⟩
    obtain ⟨L₀, hL₀, rfl⟩ := mem_smul_set.1 hL
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM x hx L₀ hL₀).trans (le_max_left M 0)) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      have hzero : {p : E × (E →L[ℝ] F) | p.2 ∈ (0 : ℝ) • J p.1} = {p | p.2 = 0} := by
        ext ⟨x, L⟩; simp only [mem_ofPred_eq, mem_smul_set, zero_smul]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨L₀, hL₀⟩ := hJ.1 x; ⟨L₀, hL₀, h.symm⟩⟩
      rw [hzero]; exact isClosed_singleton.preimage continuous_snd
    · have hpre : {p : E × (E →L[ℝ] F) | p.2 ∈ c • J p.1} =
          (fun p : E × (E →L[ℝ] F) ↦ (p.1, c⁻¹ • p.2)) ⁻¹' {p | p.2 ∈ J p.1} := by
        ext ⟨x, L⟩; simp only [mem_ofPred_eq, mem_preimage, mem_smul_set]
        exact ⟨fun ⟨L₀, hL₀, hEq⟩ ↦ by simpa [← hEq, inv_smul_smul₀ hc] using hL₀,
          fun h ↦ ⟨c⁻¹ • L, h, smul_inv_smul₀ hc L⟩⟩
      rw [hpre]
      exact hJ.2.2.1.preimage
        (continuous_fst.prodMk ((continuous_const : Continuous fun _ : E × (E →L[ℝ] F) ↦ c⁻¹).smul
          continuous_snd))
  · intro ρ hρ
    filter_upwards [hJ.2.2.2 ρ hρ] with t ⟨hd, hc⟩
    refine ⟨hd.const_smul c, fun hρt L hL ↦ ?_⟩
    obtain ⟨L₀, hL₀, rfl⟩ := mem_smul_set.1 hL
    change deriv (c • (φ ∘ ρ)) t = _
    rw [deriv_const_smul c hd, hc hρt L₀ hL₀]; rfl

/-- Cartesian product rule for conservative Jacobians. -/
theorem IsConservativeJacobian.prodMk {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {φ₁ : E → F₁} {φ₂ : E → F₂} {J₁ : E → Set (E →L[ℝ] F₁)} {J₂ : E → Set (E →L[ℝ] F₂)}
    (h₁ : IsConservativeJacobian φ₁ J₁) (h₂ : IsConservativeJacobian φ₂ J₂) :
    IsConservativeJacobian (fun x ↦ (φ₁ x, φ₂ x))
      (fun x ↦ {L₁.prod L₂ | (L₁ ∈ J₁ x) (L₂ ∈ J₂ x)}) := by
  let π₁ : (E →L[ℝ] F₁ × F₂) →L[ℝ] (E →L[ℝ] F₁) :=
    ContinuousLinearMap.compL ℝ E (F₁ × F₂) F₁ (ContinuousLinearMap.fst ℝ F₁ F₂)
  let π₂ : (E →L[ℝ] F₁ × F₂) →L[ℝ] (E →L[ℝ] F₂) :=
    ContinuousLinearMap.compL ℝ E (F₁ × F₂) F₂ (ContinuousLinearMap.snd ℝ F₁ F₂)
  have hmem_iff : ∀ (x : E) (L : E →L[ℝ] F₁ × F₂),
      L ∈ {L₁.prod L₂ | (L₁ ∈ J₁ x) (L₂ ∈ J₂ x)} ↔ π₁ L ∈ J₁ x ∧ π₂ L ∈ J₂ x := by
    intro x L; refine ⟨?_, fun ⟨hL₁, hL₂⟩ ↦ ⟨π₁ L, hL₁, π₂ L, hL₂, by ext v <;> rfl⟩⟩
    rintro ⟨L₁, hL₁, L₂, hL₂, rfl⟩; exact ⟨by convert hL₁; ext v; rfl, by convert hL₂; ext v; rfl⟩
  refine ⟨fun x ↦ let ⟨L₁, hL₁⟩ := h₁.1 x; let ⟨L₂, hL₂⟩ := h₂.1 x
      ⟨L₁.prod L₂, L₁, hL₁, L₂, hL₂, rfl⟩, ?_, ?_, ?_⟩
  · intro x₀
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := h₁.2.1 x₀
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := h₂.2.1 x₀
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, max (max M₁ 0) (max M₂ 0), fun x hx L hL ↦ ?_⟩
    obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := hL
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(L₁.le_opNorm v).trans (mul_le_mul_of_nonneg_right
        ((hM₁ x hx.1 L₁ hL₁).trans ((le_max_left M₁ 0).trans (le_max_left _ _)))
        (norm_nonneg v)),
      (L₂.le_opNorm v).trans (mul_le_mul_of_nonneg_right
        ((hM₂ x hx.2 L₂ hL₂).trans ((le_max_left M₂ 0).trans (le_max_right _ _)))
        (norm_nonneg v))⟩
  · have heq : {p : E × (E →L[ℝ] F₁ × F₂) |
          p.2 ∈ {L₁.prod L₂ | (L₁ ∈ J₁ p.1) (L₂ ∈ J₂ p.1)}} =
        ((fun p ↦ (p.1, π₁ p.2)) ⁻¹' {q | q.2 ∈ J₁ q.1}) ∩
          ((fun p ↦ (p.1, π₂ p.2)) ⁻¹' {q | q.2 ∈ J₂ q.1}) := by ext ⟨x, L⟩; exact hmem_iff x L
    rw [heq]
    exact (h₁.2.2.1.preimage (continuous_fst.prodMk (π₁.continuous.comp continuous_snd))).inter
      (h₂.2.2.1.preimage (continuous_fst.prodMk (π₂.continuous.comp continuous_snd)))
  · intro ρ hρ
    filter_upwards [h₁.2.2.2 ρ hρ, h₂.2.2.2 ρ hρ] with t ⟨hd₁, hc₁⟩ ⟨hd₂, hc₂⟩
    refine ⟨hd₁.prodMk hd₂, fun hρt L hL ↦ ?_⟩
    obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := hL
    change deriv (fun s ↦ ((φ₁ ∘ ρ) s, (φ₂ ∘ ρ) s)) t = _
    rw [(hd₁.hasDerivAt.prodMk hd₂.hasDerivAt).deriv, hc₁ hρt L₁ hL₁, hc₂ hρt L₂ hL₂]; rfl

/-- Sum rule for conservative gradients in finite dimensions. -/
theorem IsConservativeGradient.add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ₁ φ₂ : E → ℝ} {J₁ J₂ : E → Set E}
    (h₁ : IsConservativeGradient φ₁ J₁) (h₂ : IsConservativeGradient φ₂ J₂) :
    IsConservativeGradient (φ₁ + φ₂) (fun x ↦ J₁ x + J₂ x) := by
  rw [isConservativeGradient_iff_isConservativeJacobian] at h₁ h₂ ⊢
  have himg : (fun x ↦ innerSL ℝ '' (J₁ x + J₂ x)) =
      fun x ↦ (innerSL ℝ '' J₁ x) + (innerSL ℝ '' J₂ x) := by
    ext x L; simp only [mem_image, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
      exact ⟨innerSL ℝ v₁, ⟨v₁, hv₁, rfl⟩, innerSL ℝ v₂, ⟨v₂, hv₂, rfl⟩, (map_add _ _ _).symm⟩
    · rintro ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
      exact ⟨v₁ + v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, map_add _ _ _⟩
  rw [himg]; exact h₁.add h₂

/-- Subtraction rule for conservative gradients in finite dimensions. -/
theorem IsConservativeGradient.sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ₁ φ₂ : E → ℝ} {J₁ J₂ : E → Set E}
    (h₁ : IsConservativeGradient φ₁ J₁) (h₂ : IsConservativeGradient φ₂ J₂) :
    IsConservativeGradient (φ₁ - φ₂) (fun x ↦ J₁ x - J₂ x) := by
  rw [isConservativeGradient_iff_isConservativeJacobian] at h₁ h₂ ⊢
  have himg : (fun x ↦ innerSL ℝ '' (J₁ x - J₂ x)) =
      fun x ↦ (innerSL ℝ '' J₁ x) - (innerSL ℝ '' J₂ x) := by
    ext x L; simp only [mem_image, Set.mem_sub]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
      exact ⟨innerSL ℝ v₁, ⟨v₁, hv₁, rfl⟩, innerSL ℝ v₂, ⟨v₂, hv₂, rfl⟩, (map_sub _ _ _).symm⟩
    · rintro ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
      exact ⟨v₁ - v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, map_sub _ _ _⟩
  rw [himg]; exact h₁.sub h₂

/-- Subtraction rule for matrix conservative Jacobians. -/
theorem IsMatrixConservativeJacobian.sub {n m : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → (Fin m → ℝ)}
    {J₁ J₂ : (Fin n → ℝ) → Set (Matrix (Fin m) (Fin n) ℝ)}
    (h₁ : IsMatrixConservativeJacobian φ₁ J₁) (h₂ : IsMatrixConservativeJacobian φ₂ J₂) :
    IsMatrixConservativeJacobian (φ₁ - φ₂) (fun x ↦ J₁ x - J₂ x) := by
  rw [isMatrixConservativeJacobian_iff_isConservativeJacobian] at h₁ h₂ ⊢
  have himg : (fun x ↦ (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) '' (J₁ x - J₂ x)) =
      fun x ↦ ((fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) '' J₁ x) -
        ((fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) '' J₂ x) := by
    ext x L; simp only [mem_image, Set.mem_sub]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨A₁, hA₁, A₂, hA₂, rfl⟩, rfl⟩
      exact ⟨_, ⟨A₁, hA₁, rfl⟩, _, ⟨A₂, hA₂, rfl⟩, by ext v; simp⟩
    · rintro ⟨_, ⟨A₁, hA₁, rfl⟩, _, ⟨A₂, hA₂, rfl⟩, rfl⟩
      exact ⟨A₁ - A₂, ⟨A₁, hA₁, A₂, hA₂, rfl⟩, by ext v; simp⟩
  rw [himg]; exact h₁.sub h₂

end BasicProperties

/-! ### Chain Rules for Conservative Jacobians and Gradients -/

section ChainRules

/-- **Bolte–Pauwels chain rule for conservative Jacobians**. -/
theorem IsConservativeJacobian.comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {φ : E → F} {χ : F → G} {J_φ : E → Set (E →L[ℝ] F)} {J_χ : F → Set (F →L[ℝ] G)}
    (hφ_lip : LocallyLipschitz φ) (hφ : IsConservativeJacobian φ J_φ)
    (hχ : IsConservativeJacobian χ J_χ) :
    IsConservativeJacobian (χ ∘ φ) (fun x ↦ {B.comp A | (B ∈ J_χ (φ x)) (A ∈ J_φ x)}) := by
  refine ⟨fun x ↦ let ⟨A, hA⟩ := hφ.1 x; let ⟨B, hB⟩ := hχ.1 (φ x)
      ⟨B.comp A, B, hB, A, hA, rfl⟩, ?_, ?_, ?_⟩
  · intro x₀; obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hφ.2.1 x₀; obtain ⟨V, hV, M₂, hM₂⟩ := hχ.2.1 (φ x₀)
    refine ⟨U₁ ∩ φ ⁻¹' V,
      Filter.inter_mem hU₁ (hφ_lip.continuous.continuousAt.preimage_mem_nhds hV),
      max M₂ 0 * max M₁ 0, fun x hx L hL ↦ ?_⟩
    obtain ⟨B, hB, A, hA, rfl⟩ := hL
    exact (B.opNorm_comp_le A).trans (mul_le_mul ((hM₂ (φ x) hx.2 B hB).trans (le_max_left M₂ 0))
      ((hM₁ x hx.1 A hA).trans (le_max_left M₁ 0)) (norm_nonneg A) (le_max_right M₂ 0))
  · refine isClosed_graph_of_seq (fun x ↦ {B.comp A | (B ∈ J_χ (φ x)) (A ∈ J_φ x)})
      fun xs x Ls L hxs hLs hmem ↦ ?_
    choose Bs hBs As hAs hBA using fun n ↦ hmem n
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hφ.2.1 x; obtain ⟨V, hV, M₂, hM₂⟩ := hχ.2.1 (φ x)
    have hφxs : Tendsto (fun n ↦ φ (xs n)) atTop (𝓝 (φ x)) :=
      (hφ_lip.continuous.tendsto x).comp hxs
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hxs.eventually hU₁).and (hφxs.eventually hV))
    obtain ⟨⟨A, B⟩, _, ψ, hψ, hAB_lim⟩ := ((isCompact_closedBall (0 : E →L[ℝ] F) M₁).prod
      (isCompact_closedBall (0 : F →L[ℝ] G) M₂)).tendsto_subseq
        (x := fun k ↦ (As (k + N), Bs (k + N))) fun k ↦
          ⟨mem_closedBall_zero (hM₁ _ (hN (k + N) (Nat.le_add_left N k)).1 _ (hAs (k + N))),
           mem_closedBall_zero (hM₂ _ (hN (k + N) (Nat.le_add_left N k)).2 _ (hBs (k + N)))⟩
    have hA_lim := (continuous_fst.tendsto _).comp hAB_lim
    have hB_lim := (continuous_snd.tendsto _).comp hAB_lim
    have hxs_sub := (hxs.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop
    have hφxs_sub := (hφxs.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop
    have hA_in : A ∈ J_φ x :=
      hφ.2.2.1.mem_of_tendsto (hxs_sub.prodMk_nhds hA_lim) (.of_forall fun k ↦ hAs (ψ k + N))
    have hB_in : B ∈ J_χ (φ x) :=
      hχ.2.2.1.mem_of_tendsto (hφxs_sub.prodMk_nhds hB_lim) (.of_forall fun k ↦ hBs (ψ k + N))
    have hcomp_lim : Tendsto (fun k ↦ (Bs (ψ k + N)).comp (As (ψ k + N))) atTop (𝓝 (B.comp A)) :=
      ((ContinuousLinearMap.compL ℝ E F G).continuous₂.tendsto (B, A)).comp
        (hB_lim.prodMk_nhds hA_lim)
    have hL_eq : L = B.comp A := tendsto_nhds_unique
      (((hLs.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop).congr
        fun k ↦ (hBA (ψ k + N)).symm) hcomp_lim
    exact ⟨B, hB_in, A, hA_in, hL_eq.symm⟩
  · intro ρ hρ
    filter_upwards [hφ.2.2.2 ρ hρ, hχ.2.2.2 (φ ∘ ρ) (hρ.comp_locallyLipschitz hφ_lip)] with
      t ⟨hdφ, hcφ⟩ ⟨hdχ, hcχ⟩
    refine ⟨hdχ, fun hρt L hL ↦ ?_⟩; obtain ⟨B, hB, A, hA, rfl⟩ := hL
    change deriv (χ ∘ (φ ∘ ρ)) t = _
    rw [hcχ hdφ B hB, hcφ hρt A hA, ContinuousLinearMap.comp_apply]

/-- Matrix chain rule for conservative Jacobians: `J_comp(x) = {B * A | B ∈ J_χ(φ x), A ∈ J_φ(x)}`.
-/
theorem IsMatrixConservativeJacobian.comp {n m p : ℕ}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {χ : (Fin m → ℝ) → (Fin p → ℝ)}
    {J_φ : (Fin n → ℝ) → Set (Matrix (Fin m) (Fin n) ℝ)}
    {J_χ : (Fin m → ℝ) → Set (Matrix (Fin p) (Fin m) ℝ)}
    (hφ_lip : LocallyLipschitz φ) (hφ : IsMatrixConservativeJacobian φ J_φ)
    (hχ : IsMatrixConservativeJacobian χ J_χ) :
    IsMatrixConservativeJacobian (χ ∘ φ) (fun x ↦ {B * A | (B ∈ J_χ (φ x)) (A ∈ J_φ x)}) := by
  rw [isMatrixConservativeJacobian_iff_isConservativeJacobian] at hφ hχ ⊢
  have himg : (fun x ↦ (fun C ↦ (Matrix.toLin' C).toContinuousLinearMap) ''
        {B * A | (B ∈ J_χ (φ x)) (A ∈ J_φ x)}) =
      fun x ↦ {LB.comp LA |
        (LB ∈ (fun B ↦ (Matrix.toLin' B).toContinuousLinearMap) '' J_χ (φ x))
        (LA ∈ (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) '' J_φ x)} := by
    ext x L; simp only [mem_image, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨B, hB, A, hA, rfl⟩, rfl⟩
      exact ⟨_, ⟨B, hB, rfl⟩, _, ⟨A, hA, rfl⟩, by ext v; simp [Matrix.mulVec_mulVec]⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, _, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨B * A, ⟨B, hB, A, hA, rfl⟩, by ext v; simp [Matrix.mulVec_mulVec]⟩
  rw [himg]; exact hφ.comp hφ_lip hχ

private lemma isConservativeJacobian_comp_cle {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e₁ : E' ≃L[ℝ] E) (e₂ : F ≃L[ℝ] F') {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) :
    IsConservativeJacobian (e₂ ∘ φ ∘ e₁)
      (fun x ↦ {(e₂.toContinuousLinearMap.comp L).comp e₁.toContinuousLinearMap |
        L ∈ J (e₁ x)}) := by
  let ψ : (E →L[ℝ] F) ≃L[ℝ] (E' →L[ℝ] F') :=
    { toFun := fun L ↦ (e₂.toContinuousLinearMap.comp L).comp e₁.toContinuousLinearMap
      invFun := fun M ↦ (e₂.symm.toContinuousLinearMap.comp M).comp e₁.symm.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp
      left_inv := fun _ ↦ by ext v; simp
      right_inv := fun _ ↦ by ext v; simp
      continuous_toFun :=
        ((ContinuousLinearMap.compL ℝ E' E F').flip e₁.toContinuousLinearMap).continuous.comp
          (ContinuousLinearMap.compL ℝ E F F' e₂.toContinuousLinearMap).continuous
      continuous_invFun :=
        ((ContinuousLinearMap.compL ℝ E E' F).flip e₁.symm.toContinuousLinearMap).continuous.comp
          (ContinuousLinearMap.compL ℝ E' F' F e₂.symm.toContinuousLinearMap).continuous }
  have himg : (fun x ↦ {(e₂.toContinuousLinearMap.comp L).comp e₁.toContinuousLinearMap |
      L ∈ J (e₁ x)}) = fun x ↦ ψ '' J (e₁ x) := rfl
  rw [himg, isConservativeJacobian_image_cle ψ]
  refine ⟨fun x ↦ hJ.1 (e₁ x), fun x₀ ↦ ?_, ?_, fun ρ hρ ↦ ?_⟩
  · obtain ⟨U, hU, M, hM⟩ := hJ.2.1 (e₁ x₀)
    refine ⟨e₁ ⁻¹' U, e₁.continuous.continuousAt.preimage_mem_nhds hU,
      ‖e₂.toContinuousLinearMap‖ * max M 0 * ‖e₁.toContinuousLinearMap‖, fun x hx L hL ↦ ?_⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((hM _ hx L hL).trans (le_max_left M 0)) (norm_nonneg _))) (norm_nonneg _))
  · have hpre : {p : E' × (E →L[ℝ] F) | p.2 ∈ J (e₁ p.1)} =
        (fun p ↦ (e₁ p.1, p.2)) ⁻¹' {q | q.2 ∈ J q.1} := rfl
    rw [hpre]; exact hJ.2.2.1.preimage ((e₁.continuous.comp continuous_fst).prodMk continuous_snd)
  · have hρ₁ : IsACPath (e₁ ∘ ρ) :=
      hρ.comp_lipschitzOnWith e₁.toContinuousLinearMap.lipschitzWith.lipschitzOnWith
        (mapsTo_univ _ _)
    filter_upwards [hJ.2.2.2 (e₁ ∘ ρ) hρ₁] with t ⟨hd, hc⟩
    refine ⟨e₂.differentiableAt.comp t hd, fun hρt L hL ↦ ?_⟩
    have hρ₁t : DifferentiableAt ℝ (e₁ ∘ ρ) t := e₁.differentiableAt.comp t hρt
    have hd₁ : deriv (e₁ ∘ ρ) t = e₁ (deriv ρ t) :=
      (HasFDerivAt.comp_hasDerivAt t e₁.toContinuousLinearMap.hasFDerivAt hρt.hasDerivAt).deriv
    have hd₂ : deriv (e₂ ∘ φ ∘ e₁ ∘ ρ) t = e₂ (deriv (φ ∘ e₁ ∘ ρ) t) :=
      (HasFDerivAt.comp_hasDerivAt t e₂.toContinuousLinearMap.hasFDerivAt hd.hasDerivAt).deriv
    change deriv (e₂ ∘ φ ∘ e₁ ∘ ρ) t = _; rw [hd₂, hc hρ₁t L hL, hd₁]; rfl

/-- Scalar-matrix chain rule for conservative gradients on `EuclideanSpace ℝ (Fin n)`. -/
theorem IsConservativeGradient.comp_matrix {n m : ℕ}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    {J_φ : (Fin n → ℝ) → Set (Matrix (Fin m) (Fin n) ℝ)}
    {J_ψ : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (hψ : IsConservativeGradient ψ J_ψ) (hφ_lip : LocallyLipschitz φ)
    (hφ : IsMatrixConservativeJacobian φ J_φ) :
    IsConservativeGradient (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ (WithLp.toLp 2 (φ x.ofLp)))
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        {WithLp.toLp 2 (Aᵀ *ᵥ g.ofLp) |
          (A ∈ J_φ x.ofLp) (g ∈ J_ψ (WithLp.toLp 2 (φ x.ofLp)))}) := by
  let ee_n := EuclideanSpace.equiv (Fin n) ℝ
  let ee_m := EuclideanSpace.equiv (Fin m) ℝ
  let φe : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ WithLp.toLp 2 (φ x.ofLp)
  have hφe_lip : LocallyLipschitz φe :=
    ee_m.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
      (hφ_lip.comp ee_n.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  have hφ_jac := isConservativeJacobian_comp_cle ee_n ee_m.symm
    (isMatrixConservativeJacobian_iff_isConservativeJacobian.1 hφ)
  rw [isConservativeGradient_iff_isConservativeJacobian] at hψ ⊢
  have hcomp := hφ_jac.comp hφe_lip hψ
  have himg : (fun x : EuclideanSpace ℝ (Fin n) ↦
        innerSL ℝ '' {WithLp.toLp 2 (Aᵀ *ᵥ g.ofLp) | (A ∈ J_φ x.ofLp) (g ∈ J_ψ (φe x))}) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        {B.comp A |
          (B ∈ innerSL ℝ '' J_ψ (φe x))
          (A ∈ {(ee_m.symm.toContinuousLinearMap.comp L).comp ee_n.toContinuousLinearMap |
            L ∈ (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) '' J_φ (ee_n x)})} := by
    ext x L; simp only [mem_image, mem_ofPred_eq]
    have hinner : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
        (v : EuclideanSpace ℝ (Fin n)),
        inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ g.ofLp)) v =
          inner ℝ g (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
      intro A g v; rw [PiLp.inner_apply, PiLp.inner_apply]
      have hdot1 : (fun j : Fin n ↦ inner ℝ ((Aᵀ *ᵥ g.ofLp) j) (v.ofLp j)) =
          fun j : Fin n ↦ v.ofLp j * (Aᵀ *ᵥ g.ofLp) j := funext fun j ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
      have hdot2 : (fun i : Fin m ↦ inner ℝ (g.ofLp i) ((WithLp.toLp 2 (A *ᵥ v.ofLp)).ofLp i)) =
          fun i : Fin m ↦ g.ofLp i * (A *ᵥ v.ofLp) i := funext fun i ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _
      rw [hdot1, hdot2]; exact Matrix.dotProduct_transpose_mulVec A v.ofLp g.ofLp
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨A, hA, g, hg, rfl⟩, rfl⟩
      exact ⟨innerSL ℝ g, ⟨g, hg, rfl⟩, _, ⟨_, ⟨A, hA, rfl⟩, rfl⟩,
        by ext v; exact (hinner A g v).symm⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, _, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 (Aᵀ *ᵥ g.ofLp), ⟨A, hA, g, hg, rfl⟩, by ext v; exact hinner A g v⟩
  change IsConservativeJacobian (ψ ∘ φe)
    (fun x ↦ innerSL ℝ '' {WithLp.toLp 2 (Aᵀ *ᵥ g.ofLp) | (A ∈ J_φ x.ofLp) (g ∈ J_ψ (φe x))})
  rw [himg]; exact hcomp

/-- Composition of path-differentiable maps (with locally Lipschitz inner map) in finite
dimensions is path-differentiable. -/
theorem IsPathDifferentiable.comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {φ : E → F} {χ : F → G} (hφ_lip : LocallyLipschitz φ)
    (hφ : IsPathDifferentiable φ) (hχ : IsPathDifferentiable χ) :
    IsPathDifferentiable (χ ∘ φ) :=
  let ⟨_, hJφ⟩ := hφ; let ⟨_, hJχ⟩ := hχ; ⟨_, hJφ.comp hφ_lip hJχ⟩

end ChainRules

/-! ### Convex Hull Stability and Finite Closed-Cover Selection -/

section ConvexHullAndSelection

/-- Pointwise convex hulls preserve conservative Jacobians in finite dimensions. -/
theorem IsConservativeJacobian.convexHull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {φ : E → F} {J : E → Set (E →L[ℝ] F)} (hJ : IsConservativeJacobian φ J) :
    IsConservativeJacobian φ (fun x ↦ _root_.convexHull ℝ (J x)) := by
  refine ⟨fun x ↦ (hJ.1 x).mono (subset_convexHull ℝ (J x)), ?_, ?_, ?_⟩
  · intro x₀; obtain ⟨U, hU, M, hM⟩ := hJ.2.1 x₀
    refine ⟨U, hU, max M 0, fun x hx L hL ↦ ?_⟩
    have hsub : _root_.convexHull ℝ (J x) ⊆ Metric.closedBall (0 : E →L[ℝ] F) (max M 0) :=
      convexHull_min (fun A hA ↦ mem_closedBall_zero ((hM x hx A hA).trans (le_max_left M 0)))
        (convex_closedBall 0 (max M 0))
    simpa [dist_zero_right] using hsub hL
  · refine isClosed_graph_of_seq (fun x ↦ _root_.convexHull ℝ (J x))
      fun xs x Ls L hxs hLs hmem ↦ ?_
    obtain ⟨U, hU, M, hM⟩ := hJ.2.1 x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hxs.eventually hU)
    refine mem_convexHull_of_tendsto (hJ.isCompact_values x)
      (isCompact_closedBall (0 : E →L[ℝ] F) M)
      (fun n A hA ↦ mem_closedBall_zero (hM _ (hN (n + N) (Nat.le_add_left N n)) A hA))
      (fun n ↦ hmem (n + N)) (hLs.comp (tendsto_add_atTop_nat N))
      fun hφ ha ha₀ ↦ hJ.2.2.1.mem_of_tendsto
        (((hxs.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop).prodMk_nhds ha₀)
        (.of_forall ha)
  · intro ρ hρ; filter_upwards [hJ.2.2.2 ρ hρ] with t ⟨hd, hc⟩
    refine ⟨hd, fun hρt L hL ↦ ?_⟩
    have hconv : Convex ℝ {M : E →L[ℝ] F | M (deriv ρ t) = deriv (φ ∘ ρ) t} := by
      intro M₁ hM₁ M₂ hM₂ a b _ _ hab
      simp only [mem_ofPred_eq, add_apply, smul_apply]; rw [hM₁, hM₂, ← add_smul, hab, one_smul]
    exact (convexHull_min (fun M hM ↦ (hc hρt M hM).symm) hconv hL).symm

/-- Pointwise convex hulls preserve conservative gradients in finite dimensions. -/
theorem IsConservativeGradient.convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} {J : E → Set E}
    (hJ : IsConservativeGradient φ J) :
    IsConservativeGradient φ (fun x ↦ _root_.convexHull ℝ (J x)) := by
  rw [isConservativeGradient_iff_isConservativeJacobian] at hJ ⊢
  have himg : (fun x ↦ innerSL ℝ '' _root_.convexHull ℝ (J x)) =
      fun x ↦ _root_.convexHull ℝ (innerSL ℝ '' J x) :=
    funext fun x ↦ (innerSL ℝ).toLinearMap.image_convexHull (J x)
  rw [himg]; exact hJ.convexHull

/-- Pointwise convex hulls preserve matrix conservative Jacobians. -/
theorem IsMatrixConservativeJacobian.convexHull {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    {J : (Fin n → ℝ) → Set (Matrix (Fin m) (Fin n) ℝ)}
    (hJ : IsMatrixConservativeJacobian φ J) :
    IsMatrixConservativeJacobian φ (fun x ↦ _root_.convexHull ℝ (J x)) := by
  rw [isMatrixConservativeJacobian_iff_isConservativeJacobian] at hJ ⊢
  have himg : (fun x ↦ (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) ''
        _root_.convexHull ℝ (J x)) =
      fun x ↦ _root_.convexHull ℝ
        ((fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) '' J x) :=
    funext fun x ↦ (matrixToCLM n m).toLinearMap.image_convexHull (J x)
  rw [himg]; exact hJ.convexHull

/-- **Finite closed-cover selection theorem**: if `φ : E → F` is locally Lipschitz in finite
dimensions and agrees with `ContDiff ℝ 1` maps `f i` on closed sets `S i` (`i : Fin k`) covering
`Set.univ`, then `x ↦ {fderiv ℝ (f i) x | (i : Fin k) (_ : x ∈ S i)}` is a conservative
Jacobian for `φ`. -/
theorem isConservativeJacobian_of_finite_closed_cover {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {φ : E → F} {f : Fin k → E → F} {S : Fin k → Set E}
    (hφ : LocallyLipschitz φ) (hS_closed : ∀ i : Fin k, IsClosed (S i))
    (hS_cover : (⋃ i : Fin k, S i) = Set.univ)
    (hf : ∀ i : Fin k, ContDiff ℝ 1 (f i)) (heq : ∀ i : Fin k, Set.EqOn φ (f i) (S i)) :
    IsConservativeJacobian φ (fun x ↦ {fderiv ℝ (f i) x | (i : Fin k) (_ : x ∈ S i)}) := by
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS_cover.symm ▸ mem_univ x)
    exact ⟨fderiv ℝ (f i) x, i, hi, rfl⟩
  · intro x₀
    have hUi : ∀ i : Fin k, ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ‖fderiv ℝ (f i) x‖ ≤ ‖fderiv ℝ (f i) x₀‖ + 1 :=
      fun i ↦ ⟨{x | ‖fderiv ℝ (f i) x‖ < ‖fderiv ℝ (f i) x₀‖ + 1},
        (continuous_norm.comp ((hf i).continuous_fderiv one_ne_zero)).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (lt_add_one _)), fun _ hx ↦ le_of_lt hx⟩
    choose U hU hM using hUi
    refine ⟨⋂ i : Fin k, U i, Filter.iInter_mem.2 hU,
      ∑ i : Fin k, (‖fderiv ℝ (f i) x₀‖ + 1), fun x hx L hL ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := hL
    exact (hM i x (mem_iInter.1 hx i)).trans
      (Finset.single_le_sum (f := fun j : Fin k ↦ ‖fderiv ℝ (f j) x₀‖ + 1)
        (fun j _ ↦ by positivity) (Finset.mem_univ i))
  · have hunion : {p : E × (E →L[ℝ] F) |
          p.2 ∈ {fderiv ℝ (f i) p.1 | (i : Fin k) (_ : p.1 ∈ S i)}} =
        ⋃ i : Fin k, {p : E × (E →L[ℝ] F) | p.1 ∈ S i ∧ p.2 = fderiv ℝ (f i) p.1} := by
      ext ⟨x, L⟩; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨i, hi, hL⟩ ↦ ⟨i, hi, hL.symm⟩, fun ⟨i, hi, hL⟩ ↦ ⟨i, hi, hL.symm⟩⟩
    rw [hunion]; exact isClosed_iUnion_of_finite fun i ↦
      ((hS_closed i).preimage continuous_fst).inter
        (isClosed_eq continuous_snd (((hf i).continuous_fderiv one_ne_zero).comp continuous_fst))
  · intro ρ hρ
    have hφρ_ac : IsACPath (φ ∘ ρ) := hρ.comp_locallyLipschitz hφ
    have hagree : ∀ i : Fin k, ∀ᵐ t ∂volume,
        t ∈ ρ ⁻¹' S i → DifferentiableAt ℝ (φ ∘ ρ) t → DifferentiableAt ℝ (f i ∘ ρ) t →
          deriv (φ ∘ ρ) t = deriv (f i ∘ ρ) t :=
      fun i ↦ ae_deriv_eq_of_eqOn_normed fun t ht ↦ heq i ht
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hφρ_ac.ae_differentiableAt,
      (ae_restrict_iff' measurableSet_Icc).2 hρ.ae_differentiableAt,
      ae_restrict_of_ae (ae_all_iff.2 hagree)] with t hφρt hρt hagr
    refine ⟨hφρt, fun _ L hL ↦ ?_⟩; obtain ⟨i, hi, rfl⟩ := hL
    have hfid : DifferentiableAt ℝ (f i) (ρ t) := (hf i).differentiable one_ne_zero (ρ t)
    rw [hagr i hi hφρt (hfid.comp t hρt), (hfid.hasFDerivAt.comp_hasDerivAt t hρt.hasDerivAt).deriv]

/-- Matrix version of `isConservativeJacobian_of_finite_closed_cover`. -/
theorem isMatrixConservativeJacobian_of_finite_closed_cover {n m k : ℕ}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {f : Fin k → (Fin n → ℝ) → (Fin m → ℝ)}
    {S : Fin k → Set (Fin n → ℝ)}
    (hφ : LocallyLipschitz φ) (hS_closed : ∀ i : Fin k, IsClosed (S i))
    (hS_cover : (⋃ i : Fin k, S i) = Set.univ)
    (hf : ∀ i : Fin k, ContDiff ℝ 1 (f i)) (heq : ∀ i : Fin k, Set.EqOn φ (f i) (S i)) :
    IsMatrixConservativeJacobian φ
      (fun x ↦
        {LinearMap.toMatrix' (fderiv ℝ (f i) x).toLinearMap | (i : Fin k) (_ : x ∈ S i)}) := by
  rw [isMatrixConservativeJacobian_iff_isConservativeJacobian]
  have himg : (fun x ↦ (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) ''
        {LinearMap.toMatrix' (fderiv ℝ (f i) x).toLinearMap | (i : Fin k) (_ : x ∈ S i)}) =
      fun x ↦ {fderiv ℝ (f i) x | (i : Fin k) (_ : x ∈ S i)} := by
    ext x L; simp only [mem_image, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by ext v; simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨LinearMap.toMatrix' (fderiv ℝ (f i) x).toLinearMap, ⟨i, hi, rfl⟩, by ext v; simp⟩
  rw [himg]; exact isConservativeJacobian_of_finite_closed_cover hφ hS_closed hS_cover hf heq

end ConvexHullAndSelection

/-! ### $\ell_1$-Hinge Penalty Conservative Gradient -/

section HingePenalty

/-- Coordinatewise $\ell_1$-hinge penalty `y ↦ ∑ i, max (y i) 0` on `Fin m → ℝ`. -/
def hingePenalty {m : ℕ} (y : Fin m → ℝ) : ℝ := ∑ i : Fin m, max (y i) 0

/-- Definitional unfolding of `Optimization.hingePenalty`. -/
theorem hingePenalty_def {m : ℕ} (y : Fin m → ℝ) :
    hingePenalty y = ∑ i : Fin m, max (y i) 0 := rfl

/-- Nonnegativity of `Optimization.hingePenalty`. -/
@[simp] theorem hingePenalty_nonneg {m : ℕ} (y : Fin m → ℝ) : 0 ≤ hingePenalty y :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Canonical conservative gradient set of `hingePenalty` on `Fin m → ℝ`. -/
def hingePenaltyJacobian {m : ℕ} (y : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {v | ∀ i : Fin m, (0 < y i → v i = 1) ∧ (y i < 0 → v i = 0) ∧ (y i = 0 → v i ∈ Icc 0 1)}

/-- Definitional unfolding of `Optimization.hingePenaltyJacobian`. -/
theorem hingePenaltyJacobian_def {m : ℕ} (y : Fin m → ℝ) :
    hingePenaltyJacobian y =
      {v | ∀ i : Fin m,
        (0 < y i → v i = 1) ∧ (y i < 0 → v i = 0) ∧ (y i = 0 → v i ∈ Icc 0 1)} := rfl

/-- Membership characterization of `Optimization.hingePenaltyJacobian`. -/
@[simp, grind =] theorem mem_hingePenaltyJacobian_iff {m : ℕ} {y v : Fin m → ℝ} :
    v ∈ hingePenaltyJacobian y ↔
      ∀ i : Fin m,
        (0 < y i → v i = 1) ∧ (y i < 0 → v i = 0) ∧ (y i = 0 → v i ∈ Icc 0 1) := Iff.rfl

private def reluSubdiff (r : ℝ) : Set ℝ :=
  {c : ℝ | (0 < r → c = 1) ∧ (r < 0 → c = 0) ∧ (r = 0 → c ∈ Icc 0 1)}

private lemma isConservativeGradient_relu :
    IsConservativeGradient (fun r : ℝ ↦ max r 0) reluSubdiff := by
  refine ⟨fun r ↦ ⟨if 0 ≤ r then 1 else 0, fun hr ↦ by simp [hr.le],
      fun hr ↦ by simp [not_le.2 hr], fun hr ↦ by simp [hr]⟩,
    fun _ ↦ ⟨univ, univ_mem, 1, fun r _ c hc ↦ ?_⟩, ?_, ?_⟩
  · rcases lt_trichotomy r 0 with hr | hr | hr
    · rw [hc.2.1 hr, norm_zero]; exact zero_le_one
    · obtain ⟨h0, h1⟩ := hc.2.2 hr; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    · rw [hc.1 hr, norm_one]
  · have hunion : {p : ℝ × ℝ | p.2 ∈ reluSubdiff p.1} =
        ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 1} ∪ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 = 0}) ∪
          {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Icc 0 1} := by
      ext ⟨r, c⟩; simp only [mem_ofPred_eq, reluSubdiff, mem_union, mem_Icc]
      rcases lt_trichotomy r 0 with hr | hr | hr
      · refine ⟨fun h ↦ .inl (.inr ⟨hr.le, h.2.1 hr⟩), ?_⟩
        rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | ⟨h1, _⟩)
        · exact absurd h1 (not_le.2 hr)
        · exact ⟨fun h ↦ absurd h (not_lt.2 hr.le), fun _ ↦ h2, fun h ↦ absurd h hr.ne⟩
        · exact absurd h1 hr.ne
      · subst hr; simp only [lt_irrefl, IsEmpty.forall_iff, true_and, le_refl, true_implies]
        refine ⟨fun h ↦ .inr h, ?_⟩
        rintro ((⟨_, rfl⟩ | ⟨_, rfl⟩) | h)
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
        · exact h
      · refine ⟨fun h ↦ .inl (.inl ⟨hr.le, h.1 hr⟩), ?_⟩
        rintro ((⟨_, h2⟩ | ⟨h1, _⟩) | ⟨h1, _⟩)
        · exact ⟨fun _ ↦ h2, fun h ↦ absurd h (not_lt.2 hr.le), fun h ↦ absurd h hr.ne'⟩
        · exact absurd h1 (not_le.2 hr)
        · exact absurd h1 hr.ne'
    rw [hunion]
    exact (((isClosed_le continuous_const continuous_fst).inter
        (isClosed_eq continuous_snd continuous_const)).union
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_eq continuous_snd continuous_const))).union
      ((isClosed_eq continuous_fst continuous_const).inter (isClosed_Icc.preimage continuous_snd))
  · intro ρ hρ
    have hrelu_lip : LipschitzWith 1 (fun r : ℝ ↦ max r 0) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_max_sub_max_le_abs a b 0
    have hcomp_ac : IsACPath ((fun r : ℝ ↦ max r 0) ∘ ρ) :=
      hρ.comp_lipschitzOnWith hrelu_lip.lipschitzOnWith (mapsTo_univ _ _)
    let S₀ : Set ℝ := {t : ℝ | ρ t = 0}
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hcomp_ac.ae_differentiableAt,
      (ae_restrict_iff' measurableSet_Icc).2 hρ.ae_differentiableAt,
      ae_restrict_of_ae (ae_deriv_eq_zero_of_eq_zero_on (g := ρ) (S := S₀) (fun _ ht ↦ ht)),
      ae_restrict_of_ae (ae_deriv_eq_zero_of_eq_zero_on
        (g := (fun r : ℝ ↦ max r 0) ∘ ρ) (S := S₀) (fun t ht ↦ by simp [S₀] at ht; simp [ht]))]
      with t hcd hρd hρ_zero hc_zero
    refine ⟨hcd, fun _ c hc ↦ ?_⟩
    rcases lt_trichotomy (ρ t) 0 with hneg | hzero | hpos
    · have hev : ((fun r : ℝ ↦ max r 0) ∘ ρ) =ᶠ[𝓝 t] 0 := by
        filter_upwards [(hρd.continuousAt.tendsto.eventually (Iio_mem_nhds hneg))] with s hs
        simp [max_eq_right hs.le]
      simp [hev.deriv_eq, hc.2.1 hneg]
    · have htS₀ : t ∈ S₀ := hzero; rw [hc_zero htS₀ hcd, hρ_zero htS₀ hρd, inner_zero_right]
    · have hev : ((fun r : ℝ ↦ max r 0) ∘ ρ) =ᶠ[𝓝 t] ρ := by
        filter_upwards [(hρd.continuousAt.tendsto.eventually (Ioi_mem_nhds hpos))] with s hs
        simp [max_eq_left hs.le]
      rw [hev.deriv_eq, hc.1 hpos]; simp

private lemma isConservativeGradient_coord_hinge {m : ℕ} (i : Fin m) :
    IsConservativeGradient (fun x : EuclideanSpace ℝ (Fin m) ↦ max (x.ofLp i) 0)
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        {w : EuclideanSpace ℝ (Fin m) |
          (w.ofLp i ∈ reluSubdiff (x.ofLp i)) ∧ ∀ j : Fin m, j ≠ i → w.ofLp j = 0}) := by
  let p_i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp_jac : IsConservativeJacobian p_i (fun _ ↦ {p_i}) := by
    simpa [p_i.fderiv] using isConservativeJacobian_of_contDiff p_i.contDiff
  have hcomp := hp_jac.comp p_i.lipschitzWith.locallyLipschitz
    (isConservativeGradient_iff_isConservativeJacobian.1 isConservativeGradient_relu)
  rw [isConservativeGradient_iff_isConservativeJacobian]
  have himg : (fun x : EuclideanSpace ℝ (Fin m) ↦
        innerSL ℝ '' {w : EuclideanSpace ℝ (Fin m) |
          (w.ofLp i ∈ reluSubdiff (x.ofLp i)) ∧ ∀ j : Fin m, j ≠ i → w.ofLp j = 0}) =
      fun x : EuclideanSpace ℝ (Fin m) ↦
        {B.comp A | (B ∈ innerSL ℝ '' reluSubdiff (p_i x)) (A ∈ ({p_i} : Set _))} := by
    ext x L; simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hwi, hw0⟩, rfl⟩
      refine ⟨innerSL ℝ (w.ofLp i), ⟨w.ofLp i, hwi, rfl⟩, p_i, rfl, ?_⟩
      ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, p_i,
        EuclideanSpace.coe_proj]
      rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hw0 j hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    · rintro ⟨_, ⟨c, hc, rfl⟩, _, rfl, rfl⟩
      have hc' : c ∈ reluSubdiff (x.ofLp i) := hc
      refine ⟨WithLp.toLp 2 (Pi.single i c), ⟨by simpa using hc', fun j hji ↦ by simp [hji]⟩, ?_⟩
      ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, p_i,
        EuclideanSpace.coe_proj]
      rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
  change IsConservativeJacobian ((fun r : ℝ ↦ max r 0) ∘ p_i) _; rw [himg]; exact hcomp

private lemma isConservativeGradient_hingePartial {m : ℕ} (s : Finset (Fin m)) :
    IsConservativeGradient (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ s, max (x.ofLp i) 0)
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m,
          (i ∈ s → w.ofLp i ∈ reluSubdiff (x.ofLp i)) ∧ (i ∉ s → w.ofLp i = 0)}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hconst : (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ ∅, max (x.ofLp i) 0) = fun _ ↦ 0 := by
      ext x; simp
    have hset : (fun x : EuclideanSpace ℝ (Fin m) ↦ {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m,
        (i ∈ (∅ : Finset (Fin m)) → w.ofLp i ∈ reluSubdiff (x.ofLp i)) ∧
        (i ∉ (∅ : Finset (Fin m)) → w.ofLp i = 0)}) = fun _ ↦ {0} := by
      ext x w; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hw ↦ by ext i; exact (hw i).2 (Finset.notMem_empty i),
        fun hv i ↦ by subst hv; exact ⟨fun h ↦ absurd h (Finset.notMem_empty i), fun _ ↦ rfl⟩⟩
    rw [hconst, hset]
    simpa [gradient_const] using isConservativeGradient_of_contDiff
      (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin m) ↦ (0 : ℝ)))
  | @insert a s ha ih =>
    have hfun : (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ insert a s, max (x.ofLp i) 0) =
        (fun x : EuclideanSpace ℝ (Fin m) ↦ max (x.ofLp a) 0) +
          (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ s, max (x.ofLp i) 0) := by
      ext x; simp [Finset.sum_insert ha]
    have hset : (fun x : EuclideanSpace ℝ (Fin m) ↦
          {w : EuclideanSpace ℝ (Fin m) |
            (w.ofLp a ∈ reluSubdiff (x.ofLp a)) ∧ ∀ j : Fin m, j ≠ a → w.ofLp j = 0} +
          {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m,
            (i ∈ s → w.ofLp i ∈ reluSubdiff (x.ofLp i)) ∧ (i ∉ s → w.ofLp i = 0)}) =
        fun x : EuclideanSpace ℝ (Fin m) ↦ {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m,
          (i ∈ insert a s → w.ofLp i ∈ reluSubdiff (x.ofLp i)) ∧
          (i ∉ insert a s → w.ofLp i = 0)} := by
      ext x w; simp only [Set.mem_add, mem_ofPred_eq, Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, ⟨hwa, hw₁0⟩, w₂, hw₂, rfl⟩ i
        refine ⟨?_, fun ⟨hia, his⟩ ↦ by simp [hw₁0 i hia, (hw₂ i).2 his]⟩
        rintro (h_eq | his)
        · rw [h_eq]; simp [(hw₂ a).2 ha, hwa]
        · have hia : i ≠ a := fun h ↦ ha (h ▸ his); simp [hw₁0 i hia, (hw₂ i).1 his]
      · intro hw
        refine ⟨WithLp.toLp 2 (Pi.single a (w.ofLp a)),
          ⟨by simp [(hw a).1 (.inl rfl)], fun j hja ↦ by simp [hja]⟩,
          WithLp.toLp 2 (Function.update w.ofLp a 0), fun i ↦ ⟨?_, ?_⟩, ?_⟩
        · intro his; have hia : i ≠ a := fun h ↦ ha (h ▸ his)
          simpa [Function.update_of_ne hia] using (hw i).1 (.inr his)
        · intro his; by_cases hia : i = a
          · subst hia; simp
          · simpa [Function.update_of_ne hia] using (hw i).2 ⟨hia, his⟩
        · ext i; by_cases hia : i = a <;> simp [hia]
    rw [hfun, ← hset]; exact (isConservativeGradient_coord_hinge a).add ih

/-- The coordinatewise $\ell_1$-hinge penalty on `EuclideanSpace ℝ (Fin m)` admits
`hingePenaltyJacobian` as a conservative gradient via `WithLp.equiv`. -/
theorem isConservativeGradient_hingePenalty {m : ℕ} :
    IsConservativeGradient
      (fun x : EuclideanSpace ℝ (Fin m) ↦ hingePenalty (WithLp.equiv 2 (Fin m → ℝ) x))
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        (WithLp.equiv 2 (Fin m → ℝ)).symm ''
          hingePenaltyJacobian (WithLp.equiv 2 (Fin m → ℝ) x)) := by
  have h := isConservativeGradient_hingePartial (Finset.univ : Finset (Fin m))
  have himg : (fun x : EuclideanSpace ℝ (Fin m) ↦ {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m,
        (i ∈ (Finset.univ : Finset (Fin m)) → w.ofLp i ∈ reluSubdiff (x.ofLp i)) ∧
        (i ∉ (Finset.univ : Finset (Fin m)) → w.ofLp i = 0)}) =
      fun x : EuclideanSpace ℝ (Fin m) ↦ (WithLp.equiv 2 (Fin m → ℝ)).symm ''
        hingePenaltyJacobian (WithLp.equiv 2 (Fin m → ℝ) x) := by
    ext x w; simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, mem_image, mem_ofPred_eq,
      Finset.mem_univ, forall_true_left, not_true_eq_false, IsEmpty.forall_iff, and_true,
      hingePenaltyJacobian, reluSubdiff]
    exact ⟨fun hw ↦ ⟨w.ofLp, hw, rfl⟩, by rintro ⟨v, hv, rfl⟩; exact hv⟩
  rw [himg] at h; exact h

/-- When every coordinate of `y : Fin m → ℝ` is nonpositive, `0 ∈ hingePenaltyJacobian y`. -/
theorem zero_mem_hingePenaltyJacobian_of_nonpos {m : ℕ} {y : Fin m → ℝ} (hy : ∀ i, y i ≤ 0) :
    (0 : Fin m → ℝ) ∈ hingePenaltyJacobian y := by
  intro i; refine ⟨fun h ↦ absurd h (not_lt.2 (hy i)), fun _ ↦ rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- `hingePenaltyJacobian y` collapses to `{0}` if and only if every coordinate of `y` is
strictly negative. -/
theorem hingePenaltyJacobian_eq_singleton_zero_iff {m : ℕ} {y : Fin m → ℝ} :
    hingePenaltyJacobian y = {0} ↔ ∀ i : Fin m, y i < 0 := by
  classical
  refine ⟨fun heq i ↦ ?_, fun hy ↦ ?_⟩
  · let v : Fin m → ℝ := fun j ↦ if 0 ≤ y j then 1 else 0
    have hv : v ∈ hingePenaltyJacobian y := fun j ↦
      ⟨fun h ↦ by simp [v, h.le], fun h ↦ by simp [v, not_le.2 h], fun h ↦ by simp [v, h]⟩
    have hvi : v i = 0 := congr_fun (mem_singleton_iff.1 (heq ▸ hv)) i
    rcases lt_trichotomy (y i) 0 with hlt | heq0 | hgt
    · exact hlt
    · exfalso; simp [v, heq0] at hvi
    · exfalso; simp [v, hgt.le] at hvi
  · ext v; simp only [mem_hingePenaltyJacobian_iff, mem_singleton_iff]
    refine ⟨fun hv ↦ funext fun i ↦ (hv i).2.1 (hy i), fun hv i ↦ ?_⟩
    subst hv; exact ⟨fun h ↦ absurd h (not_lt.2 (hy i).le), fun _ ↦ rfl, fun h ↦ absurd h (hy i).ne⟩

end HingePenalty

end Optimization
