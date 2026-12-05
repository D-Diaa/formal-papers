module

public import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.Laplacian
public import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Poisson–Szegő Integral Operator and Bounded Representation Theorem

This module develops the Poisson–Szegő integral operator `PaperLib.Complex.poissonSzegoIntegral`
on the complex Euclidean unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`: algebraic and
invariance properties, parametric differentiation (`ContDiffOn ℝ ∞`, Euclidean gradient, closed-form
gradient integral, and `Δ_B`-harmonicity), continuous boundary convergence and closed-ball Dirichlet
representation, the invariant mean-value property, and Rudin's bounded Poisson–Szegő integral
representation theorem (Rudin 1980, Theorem 4.3.3). Proofs use only standard Lean axioms.

## Main declarations

* `PaperLib.Complex.poissonSzegoIntegral`, `_def`, `abs_poissonSzegoIntegral_le`,
  `poissonSzegoIntegral_comp_unitBallMobius`, `poissonSzegoIntegral_comp_linearIsometryEquiv`,
  `contDiffOn_poissonSzegoIntegral`, `hasGradientAt_poissonSzegoIntegral`,
  `gradient_poissonSzegoIntegral`, `gradient_poissonSzegoIntegral_eq`,
  `inner_gradient_poissonSzegoIntegral`, `isInvariantHarmonic_poissonSzegoIntegral`,
  `tendsto_poissonSzegoIntegral_nhdsWithin`, `continuousOn_poissonSzegoIntegral_closedBall`,
  `tendsto_uniformly_poissonSzegoIntegral_smul`,
  `poissonSzegoIntegral_eq_of_isInvariantHarmonic_continuousOn`,
  `meanValue_origin_of_isInvariantHarmonic`, `invariantMeanValue_of_isInvariantHarmonic`,
  `exists_poissonSzegoIntegral_eq_of_isInvariantHarmonic`,
  `poissonSzegoIntegral_clm_re`, `poissonSzegoIntegral_coord_re`.

## References

* Walter Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, Springer, 1980,
  Theorem 4.3.3, DOI: `10.1007/978-1-4613-8098-6`.
* Manfred Stoll, *Invariant Potential Theory in the Unit Ball of $\mathbb{C}^n$*,
  Cambridge University Press, 1994, DOI: `10.1017/CBO9780511526183`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Topology

namespace PaperLib.Complex

open _root_.Complex

private abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

private noncomputable abbrev Sn (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1

private lemma nontrivial_Cn {n : ℕ} [NeZero n] : Nontrivial (Cn n) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℂ),
    fun h ↦ by simpa using congrArg (fun v : Cn n ↦ v ⟨0, NeZero.pos n⟩) h⟩⟩

private lemma exists_ball_lt_one {n : ℕ} {z : Cn n} (hz : z ∈ Metric.ball (0 : Cn n) 1) :
    ∃ r : ℝ, r < 1 ∧ z ∈ Metric.ball (0 : Cn n) r :=
  ⟨(1 + ‖z‖) / 2, by rw [mem_ball_zero_iff] at hz; linarith,
    by rw [mem_ball_zero_iff] at hz ⊢; linarith⟩

private lemma smul_mem_ball_of_mem_sphere {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : Sn n) : r • (w : Cn n) ∈ Metric.ball (0 : Cn n) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere w, mul_one]
  exact hr1

private lemma integrable_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma exists_radius_seq :
    ∃ rSeq : ℕ → ℝ, (∀ m, 0 < rSeq m) ∧ (∀ m, rSeq m < 1) ∧ Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
  refine ⟨fun m ↦ 1 - ((m : ℝ) + 2)⁻¹, fun m ↦ sub_pos.mpr (inv_lt_one_of_one_lt₀
    (by linarith [Nat.cast_nonneg (α := ℝ) m])), fun m ↦ sub_lt_self _ (by positivity), ?_⟩
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall
    fun m ↦ mem_Iio.mpr (sub_lt_self _ (by positivity)))
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma continuous_poissonSzegoKernel_right {n : ℕ}
    {z : Cn n} (hz : z ∈ Metric.ball (0 : Cn n) 1) :
    Continuous (fun w : Sn n ↦ poissonSzegoKernel z w) := by
  simp_rw [poissonSzegoKernel_symm_inner]
  exact (continuous_const.div
    ((continuous_const.sub ((innerSL ℂ z).continuous.comp continuous_subtype_val)).norm.pow 2)
    fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (one_sub_inner_ne_zero_of_mem_ball_closedBall hz (sphere_subset_closedBall w.2)))).pow n

private lemma integral_uniformSphere_comp_linearIsometryEquiv {n : ℕ}
    (U : Cn n ≃ₗᵢ[ℂ] Cn n) (f : Sn n → ℝ) :
    ∫ w : Sn n, f w ∂TauCeti.Probability.uniformSphereMeasure (Cn n) =
      ∫ w : Sn n, f ⟨U w, by simp [U.norm_map]⟩
        ∂TauCeti.Probability.uniformSphereMeasure (Cn n) := by
  let UR : Cn n ≃ₗᵢ[ℝ] Cn n :=
    { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ, norm_map' := U.norm_map }
  let eU : Sn n ≃ᵐ Sn n :=
    { toFun := Subtype.map UR fun _ hx ↦ by simpa using hx
      invFun := Subtype.map UR.symm fun _ hx ↦ by simpa using hx
      left_inv := fun x ↦ Subtype.ext (UR.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (UR.apply_symm_apply x)
      measurable_toFun := UR.continuous.measurable.subtype_map fun _ hx ↦ by simpa using hx
      measurable_invFun :=
        UR.symm.continuous.measurable.subtype_map fun _ hx ↦ by simpa using hx }
  conv_lhs => rw [← UR.map_uniformSphereMeasure]
  exact eU.measurableEmbedding.integral_map f

/-! ### Section 1: The Poisson–Szegő integral operator -/

/-- The Poisson–Szegő integral of a real boundary function `f` on the unit sphere of `ℂⁿ` at
`z ∈ ℂⁿ`:
`P[f](z) = ∫ w, poissonSzegoKernel z w * f w ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))`. -/
noncomputable def poissonSzegoIntegral {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∫ w, poissonSzegoKernel z w * f w
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))

/-- Definitional unfolding of `PaperLib.Complex.poissonSzegoIntegral`. -/
theorem poissonSzegoIntegral_def {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoIntegral f z =
      ∫ w, poissonSzegoKernel z w * f w
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by rfl

/-- If `f` is integrable on the unit sphere and `z ∈ ball 0 1`, then `w ↦ P(z, w) * f w` is
integrable against `uniformSphereMeasure`. -/
theorem integrable_poissonSzegoKernel_mul {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Integrable (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        poissonSzegoKernel z w * f w)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have hcont := continuous_poissonSzegoKernel_right hz
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact (hf.norm.const_mul C).mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun w ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC w (mem_univ w)) (norm_nonneg _))

@[simp]
theorem poissonSzegoIntegral_zero {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoIntegral (0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) z = 0 := by
  simp [poissonSzegoIntegral_def]

@[simp]
theorem poissonSzegoIntegral_zero_apply {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) :
    poissonSzegoIntegral f 0 =
      ∫ w, f w ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  simp [poissonSzegoIntegral_def]

/-- The Poisson–Szegő integral reproduces constant functions on the open unit ball. -/
@[simp]
theorem poissonSzegoIntegral_const {n : ℕ} [NeZero n] (c : ℝ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    poissonSzegoIntegral (fun _ ↦ c) z = c := by
  rw [poissonSzegoIntegral_def, integral_mul_const, integral_poissonSzegoKernel hz, one_mul]

/-- Additivity of `poissonSzegoIntegral` for integrable boundary data at `z ∈ ball 0 1`. -/
theorem poissonSzegoIntegral_add {n : ℕ}
    {f g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    (hg : Integrable g (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    poissonSzegoIntegral (f + g) z = poissonSzegoIntegral f z + poissonSzegoIntegral g z := by
  simp only [poissonSzegoIntegral_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_poissonSzegoKernel_mul hf hz)
    (integrable_poissonSzegoKernel_mul hg hz)

/-- Subtraction law for `poissonSzegoIntegral` on integrable boundary data at `z ∈ ball 0 1`. -/
theorem poissonSzegoIntegral_sub {n : ℕ}
    {f g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    (hg : Integrable g (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    poissonSzegoIntegral (f - g) z = poissonSzegoIntegral f z - poissonSzegoIntegral g z := by
  simp only [poissonSzegoIntegral_def, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_poissonSzegoKernel_mul hf hz)
    (integrable_poissonSzegoKernel_mul hg hz)

@[simp]
theorem poissonSzegoIntegral_neg {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoIntegral (-f) z = -poissonSzegoIntegral f z := by
  simp [poissonSzegoIntegral_def, integral_neg]

@[simp]
theorem poissonSzegoIntegral_smul {n : ℕ} (c : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoIntegral (c • f) z = c * poissonSzegoIntegral f z := by
  simp only [poissonSzegoIntegral_def, Pi.smul_apply, smul_eq_mul,
    show ∀ w : Sn n, poissonSzegoKernel z w * (c * f w) = c * (poissonSzegoKernel z w * f w)
      from fun _ ↦ by ring, integral_const_mul]

/-- Almost-everywhere congruence for `poissonSzegoIntegral`. -/
theorem poissonSzegoIntegral_congr_ae {n : ℕ}
    {f g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hfg : f =ᵐ[TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))] g)
    (z : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoIntegral f z = poissonSzegoIntegral g z :=
  integral_congr_ae (hfg.mono fun _ hw ↦ by dsimp only; rw [hw])

/-- `L^∞` contraction bound for the Poisson–Szegő integral: if `|f w| ≤ M` a.e. with `0 ≤ M`, then
`|P[f](z)| ≤ M` for every `z ∈ ball 0 1`. -/
theorem abs_poissonSzegoIntegral_le {n : ℕ} [NeZero n]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ w ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)), |f w| ≤ M)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    |poissonSzegoIntegral f z| ≤ M := by
  let σ := TauCeti.Probability.uniformSphereMeasure (Cn n)
  rw [poissonSzegoIntegral_def]
  by_cases hint : Integrable (fun w : Sn n ↦ poissonSzegoKernel z w * f w) σ
  · have hP_nn : ∀ w : Sn n, 0 ≤ poissonSzegoKernel z w :=
      fun _ ↦ poissonSzegoKernel_nonneg (ball_subset_closedBall hz)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint.norm
      ((integrable_compact (continuous_poissonSzegoKernel_right hz)).mul_const M)
      (hf.mono fun w hw ↦ by
        dsimp only; rw [norm_mul, Real.norm_of_nonneg (hP_nn w), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hw (hP_nn w))).trans
      (by rw [integral_mul_const, integral_poissonSzegoKernel hz, one_mul]))
  · rw [integral_undef hint, abs_zero]; exact hM

/-- Möbius invariance of `poissonSzegoIntegral`:
`P[f](φ_a(z)) = P[f ∘ φ_a](z)` for all `a, z ∈ ball 0 1`. -/
theorem poissonSzegoIntegral_comp_unitBallMobius {n : ℕ} [NeZero n]
    {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) :
    poissonSzegoIntegral f (unitBallMobius a z) =
      poissonSzegoIntegral (f ∘ unitBallMobiusSphere ha) z := by
  rw [poissonSzegoIntegral_def, poissonSzegoIntegral_def,
    integral_comp_unitBallMobiusSphere_mul_poissonSzegoKernel ha
      (fun w ↦ poissonSzegoKernel (unitBallMobius a z) w * f w)]
  congr 1; ext η; simp only [Function.comp_apply, coe_unitBallMobiusSphere]
  rw [mul_right_comm, poissonSzegoKernel_unitBallMobius ha (ball_subset_closedBall hz)
    (sphere_subset_closedBall η.2)]

/-- Unitary invariance of `poissonSzegoIntegral`: for any complex linear isometry equivalence `U`,
`P[f](U z) = P[w ↦ f (U w)](z)`. -/
theorem poissonSzegoIntegral_comp_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoIntegral f (U z) =
      poissonSzegoIntegral (fun w ↦ f ⟨U w, by simp [U.norm_map]⟩) z := by
  rw [poissonSzegoIntegral_def, poissonSzegoIntegral_def,
    integral_uniformSphere_comp_linearIsometryEquiv U]
  congr 1; ext w
  change poissonSzegoKernel (U z) (U w) * f ⟨U w, _⟩ = poissonSzegoKernel z w * f ⟨U w, _⟩
  rw [poissonSzegoKernel_unitary]

/-! ### Section 2: Parametric differentiation, gradient, and `Δ_B`-harmonicity -/

private lemma contDiffOn_fderiv_and_invariantLaplacian_integral_mul {n : ℕ} {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {K : Cn n → α → ℝ} {w : α → ℝ} {s : Set (Cn n)}
    {m : ℕ∞} (hm : 2 ≤ m) (hs : IsOpen s) (hw_int : Integrable w μ)
    (hK_cd : ∀ a : α, ContDiffOn ℝ (m : ℕ∞ω) (fun x ↦ K x a) s)
    (hK_meas : ∀ x ∈ s, ∀ i : ℕ, (i : ℕ∞) ≤ m →
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ i (fun y ↦ K y a) x) μ)
    (hK_bdd : ∃ C : ℕ → ℝ, ∀ a : α, ∀ x ∈ s, ∀ i : ℕ, (i : ℕ∞) ≤ m →
      ‖iteratedFDeriv ℝ i (fun y ↦ K y a) x‖ ≤ C i) :
    ContDiffOn ℝ (m : ℕ∞ω) (fun x ↦ ∫ a, K x a * w a ∂μ) s ∧
    (∀ z ∈ s, fderiv ℝ (fun x ↦ ∫ a, K x a * w a ∂μ) z =
      ∫ a, w a • fderiv ℝ (fun y ↦ K y a) z ∂μ) ∧
    (∀ z ∈ s, invariantLaplacian (fun x ↦ ∫ a, K x a * w a ∂μ) z =
      ∫ a, w a * invariantLaplacian (fun y ↦ K y a) z ∂μ) := by
  obtain ⟨C, hC⟩ := hK_bdd
  have hts : HasFTaylorSeriesUpToOn (m : ℕ∞ω) (fun x ↦ ∫ a, K x a * w a ∂μ)
      (fun x i ↦ ∫ a, w a • iteratedFDeriv ℝ i (fun y ↦ K y a) x ∂μ) s := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (μ := μ) (n := (m : ℕ∞ω))
      (F := fun x a ↦ K x a * w a)
      (p := fun x a i ↦ w a • iteratedFDeriv ℝ i (fun y ↦ K y a) x)
      (bound := fun i a ↦ ‖w a‖ * max (C i) 0) hs
      (fun x hx i hi ↦ hw_int.aestronglyMeasurable.smul (hK_meas x hx i (by exact_mod_cast hi)))
      (ae_of_all _ fun a x hx i hi ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          ((hC a x hx i (by exact_mod_cast hi)).trans (le_max_left _ _)) (norm_nonneg _))
      (fun _ _ ↦ hw_int.norm.mul_const _) (ae_of_all _ fun a ↦ ?_)
    have h2 : HasFTaylorSeriesUpToOn (m : ℕ∞ω) (fun x ↦ K x a)
        (fun x i ↦ iteratedFDeriv ℝ i (fun y ↦ K y a) x) s :=
      ((hK_cd a).ftaylorSeriesWithin hs.uniqueDiffOn).congr_series fun i _ x hx ↦
        iteratedFDerivWithin_of_isOpen i hs hx
    let L : ℝ →L[ℝ] ℝ := w a • ContinuousLinearMap.id ℝ ℝ
    have h3 := h2.continuousLinearMap_comp L
    rw [show L ∘ (fun x ↦ K x a) = fun x ↦ K x a * w a by ext x; simp [L, mul_comm]] at h3
    exact h3.congr_series fun i _ x _ ↦ by ext v; simp [L, smul_eq_mul]
  have hint_iter : ∀ z ∈ s, ∀ i : ℕ, (i : ℕ∞) ≤ m →
      Integrable (fun a ↦ w a • iteratedFDeriv ℝ i (fun y ↦ K y a) z) μ := fun z hz i hi ↦ by
    refine (hw_int.norm.mul_const (max (C i) 0)).mono'
      (hw_int.aestronglyMeasurable.smul (hK_meas z hz i hi)) (ae_of_all _ fun a ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hC a z hz i hi).trans (le_max_left _ _)) (norm_nonneg _)
  have hiter_eq : ∀ z ∈ s, ∀ i : ℕ, (i : ℕ∞) ≤ m →
      iteratedFDeriv ℝ i (fun x ↦ ∫ a, K x a * w a ∂μ) z =
        ∫ a, w a • iteratedFDeriv ℝ i (fun y ↦ K y a) z ∂μ := fun z hz i hi ↦ by
    rw [← iteratedFDerivWithin_of_isOpen i hs hz,
      ← hts.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hs.uniqueDiffOn hz]
  refine ⟨hts.contDiffOn, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · let e := (continuousMultilinearCurryFin1 ℝ (Cn n) ℝ).toContinuousLinearEquiv
    have h1 : ∀ f : Cn n → ℝ, fderiv ℝ f z = e (iteratedFDeriv ℝ 1 f z) := fun f ↦ by
      ext v; simp [e, iteratedFDeriv_one_apply]
    rw [h1, hiter_eq z hz 1 (le_trans (by norm_num) hm), ← e.integral_comp_comm]
    congr 1; ext a; simp [map_smul, h1]
  · have h2 : ∀ v : Cn n, fderiv ℝ (fderiv ℝ (fun x ↦ ∫ a, K x a * w a ∂μ)) z v v =
        ∫ a, w a * fderiv ℝ (fderiv ℝ (fun y ↦ K y a)) z v v ∂μ := fun v ↦ by
      have hlhs : fderiv ℝ (fderiv ℝ (fun x ↦ ∫ a, K x a * w a ∂μ)) z v v =
          iteratedFDeriv ℝ 2 (fun x ↦ ∫ a, K x a * w a ∂μ) z ![v, v] := by
        rw [iteratedFDeriv_two_apply]; rfl
      rw [hlhs, hiter_eq z hz 2 hm,
        ContinuousMultilinearMap.integral_apply (hint_iter z hz 2 hm)]
      congr 1; ext a; rw [smul_apply, iteratedFDeriv_two_apply, smul_eq_mul]; rfl
    have hint_d2 : ∀ v : Cn n,
        Integrable (fun a ↦ w a * fderiv ℝ (fderiv ℝ (fun y ↦ K y a)) z v v) μ := fun v ↦ by
      simpa [smul_apply, iteratedFDeriv_two_apply, smul_eq_mul] using
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Cn n) ℝ ![v, v]).integrable_comp
          (hint_iter z hz 2 hm)
    have hlevi : ∀ v : Cn n, (TauCeti.leviForm (fun x ↦ ∫ a, K x a * w a ∂μ) z v v).re =
        ∫ a, w a * (TauCeti.leviForm (fun y ↦ K y a) z v v).re ∂μ := fun v ↦ by
      rw [TauCeti.re_leviForm_apply, h2 v, h2 (I • v), ← integral_add (hint_d2 v) (hint_d2 (I • v)),
        ← integral_div]
      congr 1; ext a; rw [TauCeti.re_leviForm_apply]; ring
    have hint_levi : ∀ v : Cn n,
        Integrable (fun a ↦ w a * (TauCeti.leviForm (fun y ↦ K y a) z v v).re) μ := fun v ↦
      (((hint_d2 v).add (hint_d2 (I • v))).div_const 4).congr (ae_of_all _ fun a ↦ by
        simp only [Pi.add_apply, TauCeti.re_leviForm_apply]; ring)
    rw [invariantLaplacian_def]; simp_rw [hlevi]
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_levi (EuclideanSpace.single j (1 : ℂ))),
      ← integral_sub (integrable_finsetSum Finset.univ fun j _ ↦
        hint_levi (EuclideanSpace.single j (1 : ℂ))) (hint_levi z), ← integral_const_mul]
    congr 1; ext a; rw [invariantLaplacian_def, ← Finset.mul_sum]; ring

private lemma poissonSzegoKernel_iteratedFDeriv_props {n : ℕ} {r : ℝ} (hr1 : r < 1) :
    (∀ w : Sn n, ContDiffOn ℝ ∞ (fun x : Cn n ↦ poissonSzegoKernel x (w : Cn n))
      (Metric.ball 0 r)) ∧
    (∀ x ∈ Metric.ball (0 : Cn n) r, ∀ i : ℕ,
      AEStronglyMeasurable (fun w : Sn n ↦
        iteratedFDeriv ℝ i (fun y : Cn n ↦ poissonSzegoKernel y (w : Cn n)) x)
        (TauCeti.Probability.uniformSphereMeasure (Cn n))) ∧
    (∃ C : ℕ → ℝ, ∀ w : Sn n, ∀ x ∈ Metric.ball (0 : Cn n) r, ∀ i : ℕ,
      ‖iteratedFDeriv ℝ i (fun y : Cn n ↦ poissonSzegoKernel y (w : Cn n)) x‖ ≤ C i) := by
  let Ω : Set (Cn n × Cn n) := {p | ‖p.1‖ * ‖p.2‖ < 1}
  have hΩ_open : IsOpen Ω :=
    isOpen_lt ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd))
      continuous_const
  let G : Cn n × Cn n → ℝ := fun p ↦ poissonSzegoKernel p.1 p.2
  have hG_cd : ContDiffOn ℝ ∞ G Ω := by
    rw [show G = fun q : Cn n × Cn n ↦ ((1 - ‖q.1‖ ^ 2) / ‖1 - inner ℂ q.2 q.1‖ ^ 2) ^ n from
      funext fun q ↦ poissonSzegoKernel_def q.1 q.2]
    intro p hp
    have hnum : ContDiffAt ℝ ∞ (fun q : Cn n × Cn n ↦ 1 - ‖q.1‖ ^ 2) p :=
      contDiffAt_const.sub ((contDiff_norm_sq ℂ).comp contDiff_fst).contDiffAt
    have hinner : ContDiffAt ℝ ∞ (fun q : Cn n × Cn n ↦ inner ℂ q.2 q.1) p :=
      (contDiff_inner (𝕜 := ℂ).comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
    have hne : ‖1 - inner ℂ p.2 p.1‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 ↦ by
        have hlt : ‖inner ℂ p.2 p.1‖ < 1 :=
          (norm_inner_le_norm p.2 p.1).trans_lt (by simpa [Ω, mul_comm] using hp)
        rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt)
    exact ((hnum.div ((contDiffAt_const.sub hinner).norm_sq ℂ) hne).pow n).contDiffWithinAt
  have hmem_Ω : ∀ {x : Cn n} {w : Sn n}, x ∈ Metric.closedBall (0 : Cn n) r → (x, (w : Cn n)) ∈ Ω :=
    fun {x} {w} hx ↦ by
      change ‖x‖ * ‖(w : Cn n)‖ < 1
      rw [norm_eq_of_mem_sphere w, mul_one]; exact (mem_closedBall_zero_iff.mp hx).trans_lt hr1
  have hiter_eq : ∀ (w : Sn n) (x : Cn n), x ∈ Metric.closedBall (0 : Cn n) r → ∀ i : ℕ,
      iteratedFDeriv ℝ i (fun y ↦ poissonSzegoKernel y w) x =
        (iteratedFDeriv ℝ i G (x, (w : Cn n))).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inl ℝ (Cn n) (Cn n)) := fun w x hx i ↦ by
    let g : Cn n →ᴬ[ℝ] Cn n × Cn n :=
      { toFun := fun y ↦ (y, (w : Cn n)), linear := LinearMap.inl ℝ (Cn n) (Cn n)
        map_vadd' := fun _ _ ↦ by simp, cont := continuous_id.prodMk continuous_const }
    have hx1 : x ∈ Metric.ball (0 : Cn n) 1 := by
      rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hx).trans_lt hr1
    have h_eq := (((hG_cd.ftaylorSeriesWithin hΩ_open.uniqueDiffOn).comp_continuousAffineMap g).mono
      (fun y hy ↦ by
        change ‖y‖ * ‖(w : Cn n)‖ < 1
        rw [norm_eq_of_mem_sphere w, mul_one]; exact mem_ball_zero_iff.mp hy :
          Metric.ball (0 : Cn n) 1 ⊆ g ⁻¹' Ω)).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := i)
      (by simp) isOpen_ball.uniqueDiffOn hx1
    have hg_lin : g.contLinear = ContinuousLinearMap.inl ℝ (Cn n) (Cn n) := by ext v <;> simp [g]
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hx1] at h_eq
    simpa only [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen i hΩ_open (hmem_Ω hx),
      hg_lin, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, g, G, Function.comp_def] using h_eq.symm
  have hcont_iter : ∀ i : ℕ,
      ContinuousOn (fun p : Cn n × Sn n ↦
        (iteratedFDeriv ℝ i G (p.1, (p.2 : Cn n))).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inl ℝ (Cn n) (Cn n)))
        (Metric.closedBall (0 : Cn n) r ×ˢ univ) := fun i ↦ by
    have hG_i : ContinuousOn (iteratedFDeriv ℝ i G) Ω :=
      (hG_cd.continuousOn_iteratedFDerivWithin (by simp) hΩ_open.uniqueDiffOn).congr
        fun p hp ↦ (iteratedFDerivWithin_of_isOpen i hΩ_open hp).symm
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ (Cn n) (Cn n))).continuous.comp_continuousOn
      (hG_i.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        (fun p (hp : p ∈ Metric.closedBall (0 : Cn n) r ×ˢ univ) ↦ hmem_Ω hp.1))
  refine ⟨fun w x hx ↦ (contDiffAt_poissonSzegoKernel_left
    (ball_subset_ball hr1.le hx) (sphere_subset_closedBall w.2)).contDiffWithinAt, ?_, ?_⟩
  · intro x hx i
    have hx_cl := ball_subset_closedBall hx
    rw [show (fun w : Sn n ↦ iteratedFDeriv ℝ i (fun y ↦ poissonSzegoKernel y w) x) = _ from
      funext fun w ↦ hiter_eq w x hx_cl i]
    exact ((hcont_iter i).comp_continuous (continuous_const.prodMk continuous_id)
      fun w ↦ ⟨hx_cl, mem_univ w⟩).aestronglyMeasurable
  · have hex : ∀ i : ℕ, ∃ B : ℝ, ∀ w : Sn n, ∀ x ∈ Metric.ball (0 : Cn n) r,
        ‖iteratedFDeriv ℝ i (fun y ↦ poissonSzegoKernel y w) x‖ ≤ B := fun i ↦ by
      obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Cn n) r).prod
        isCompact_univ).exists_bound_of_continuousOn (hcont_iter i)
      exact ⟨B, fun w x hx ↦ by
        rw [hiter_eq w x (ball_subset_closedBall hx) i]
        exact hB (x, w) ⟨ball_subset_closedBall hx, mem_univ w⟩⟩
    choose C hC using hex
    exact ⟨C, fun w x hx i ↦ hC i w x hx⟩

private lemma poissonSzegoIntegral_local_props {n : ℕ}
    {f : Sn n → ℝ} (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (Cn n)))
    {z : Cn n} (hz : z ∈ Metric.ball (0 : Cn n) 1) :
    ContDiffAt ℝ ∞ (poissonSzegoIntegral f) z ∧
    fderiv ℝ (poissonSzegoIntegral f) z =
      ∫ w, f w • fderiv ℝ (fun x ↦ poissonSzegoKernel x w) z
        ∂TauCeti.Probability.uniformSphereMeasure (Cn n) ∧
    invariantLaplacian (poissonSzegoIntegral f) z =
      ∫ w, f w * invariantLaplacian (fun x ↦ poissonSzegoKernel x w) z
        ∂TauCeti.Probability.uniformSphereMeasure (Cn n) := by
  obtain ⟨r, hr1, hz_r⟩ := exists_ball_lt_one hz
  obtain ⟨hcd, hmeas, C, hC⟩ := poissonSzegoKernel_iteratedFDeriv_props (n := n) hr1
  obtain ⟨hP_cd, hP_fd, hP_lap⟩ := contDiffOn_fderiv_and_invariantLaplacian_integral_mul
    (m := ⊤) le_top isOpen_ball hf hcd (fun x hx i _ ↦ hmeas x hx i)
    ⟨C, fun w x hx i _ ↦ hC w x hx i⟩
  exact ⟨hP_cd.contDiffAt (isOpen_ball.mem_nhds hz_r), hP_fd z hz_r, hP_lap z hz_r⟩

/-- `poissonSzegoIntegral f` is `C^∞` (`ContDiffOn ℝ ∞`) on the open complex unit ball for any
integrable boundary function `f`. -/
theorem contDiffOn_poissonSzegoIntegral {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    ContDiffOn ℝ ∞ (poissonSzegoIntegral f) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  fun _ hz ↦ (poissonSzegoIntegral_local_props hf hz).1.contDiffWithinAt

/-- Differentiation under the integral sign for `poissonSzegoIntegral`: the Euclidean gradient is
given by integrating `f w • gradient (x ↦ P(x, w)) z` against `uniformSphereMeasure`. -/
theorem hasGradientAt_poissonSzegoIntegral {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    HasGradientAt (poissonSzegoIntegral f)
      (∫ w, f w • gradient (fun x ↦ poissonSzegoKernel x w) z
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) z := by
  obtain ⟨hP_cd, hP_fd, _⟩ := poissonSzegoIntegral_local_props hf hz
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hP_cd.differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
  rw [hP_fd]
  let φ := (InnerProductSpace.toDual ℝ (Cn n)).symm.toContinuousLinearEquiv
  have hcomm : φ (∫ w, f w • fderiv ℝ (fun x ↦ poissonSzegoKernel x w) z
      ∂TauCeti.Probability.uniformSphereMeasure (Cn n)) =
      ∫ w, f w • gradient (fun x ↦ poissonSzegoKernel x w) z
      ∂TauCeti.Probability.uniformSphereMeasure (Cn n) := by
    rw [← φ.integral_comp_comm]; congr 1; ext w; simp [map_smul, φ, gradient]
  simpa [φ] using congrArg (InnerProductSpace.toDual ℝ (Cn n)) hcomm

/-- Explicit Euclidean gradient of `poissonSzegoIntegral f` at `z ∈ ball 0 1`. -/
theorem gradient_poissonSzegoIntegral {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    gradient (poissonSzegoIntegral f) z =
      ∫ w, f w • gradient (fun x ↦ poissonSzegoKernel x w) z
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
  (hasGradientAt_poissonSzegoIntegral hf hz).gradient

/-- Closed-form Euclidean gradient integral formula for `poissonSzegoIntegral f` at
`z ∈ ball 0 1`:
`∇ P[f](z) = (2 * n) • ∫ w, (P(z, w) * f w) • (-(1 - ‖z‖²)⁻¹ • z + (1 - ⟪z, w⟫_ℂ)⁻¹ • w) ∂σ_u`. -/
theorem gradient_poissonSzegoIntegral_eq {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    gradient (poissonSzegoIntegral f) z =
      (2 * (n : ℝ)) •
        ∫ w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (poissonSzegoKernel z w * f w) •
            (-(1 - ‖z‖ ^ 2)⁻¹ • z +
              (1 - inner ℂ z (w : EuclideanSpace ℂ (Fin n)))⁻¹ •
                (w : EuclideanSpace ℂ (Fin n)))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  rw [gradient_poissonSzegoIntegral hf hz, ← integral_smul]
  congr 1; ext w
  have hker : gradient (fun x : Cn n ↦ poissonSzegoKernel x (w : Cn n)) z =
      (2 * (n : ℝ) * poissonSzegoKernel z w) •
        (-(1 - ‖z‖ ^ 2)⁻¹ • z + (1 - inner ℂ z (w : Cn n))⁻¹ • (w : Cn n)) := by
    simpa only [← poissonSzegoKernel_def] using
      gradient_poissonSzego_expr hz (sphere_subset_closedBall w.2)
  rw [hker, smul_smul, smul_smul, mul_comm (f w), mul_assoc]

/-- Directional derivative formula for `poissonSzegoIntegral f` at `z ∈ ball 0 1`:
`⟪∇ P[f](z), l⟫_ℝ = ∫ w, ⟪∇_z P(z, w), l⟫_ℝ * f w ∂σ_u`. -/
theorem inner_gradient_poissonSzegoIntegral {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (l : EuclideanSpace ℂ (Fin n)) :
    inner ℝ (gradient (poissonSzegoIntegral f) z) l =
      ∫ w, inner ℝ (gradient (fun x ↦ poissonSzegoKernel x w) z) l * f w
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  obtain ⟨r, hr1, hz_r⟩ := exists_ball_lt_one hz
  obtain ⟨_, hmeas, C, hC⟩ := poissonSzegoKernel_iteratedFDeriv_props (n := n) hr1
  have hint_grad : Integrable (fun w : Sn n ↦ f w • gradient (fun x ↦ poissonSzegoKernel x w) z)
      (TauCeti.Probability.uniformSphereMeasure (Cn n)) := by
    let e := (continuousMultilinearCurryFin1 ℝ (Cn n) ℝ).toContinuousLinearEquiv
    let φ := (InnerProductSpace.toDual ℝ (Cn n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : ∀ w : Sn n, gradient (fun x ↦ poissonSzegoKernel x w) z =
        φ (e (iteratedFDeriv ℝ 1 (fun y ↦ poissonSzegoKernel y w) z)) := fun w ↦
      congrArg (InnerProductSpace.toDual ℝ (Cn n)).symm
        (by ext v; simp [e, iteratedFDeriv_one_apply])
    have hiter_int : Integrable (fun w : Sn n ↦
        f w • iteratedFDeriv ℝ 1 (fun y ↦ poissonSzegoKernel y w) z)
        (TauCeti.Probability.uniformSphereMeasure (Cn n)) := by
      refine (hf.norm.mul_const (max (C 1) 0)).mono'
        (hf.aestronglyMeasurable.smul (hmeas z hz_r 1)) (ae_of_all _ fun w ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hC w z hz_r 1).trans (le_max_left _ _)) (norm_nonneg _)
    simpa [h1, map_smul] using (φ.comp e.toContinuousLinearMap).integrable_comp hiter_int
  rw [gradient_poissonSzegoIntegral hf hz, real_inner_comm]
  change (innerSL ℝ l) (∫ w : Sn n, f w • gradient (fun x ↦ poissonSzegoKernel x w) z
      ∂TauCeti.Probability.uniformSphereMeasure (Cn n)) = _
  rw [← (innerSL ℝ l).integral_comp_comm hint_grad]
  congr 1; ext w
  rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left, mul_comm]

/-- Every Poisson–Szegő integral of an integrable boundary function is invariant harmonic on the
open complex unit ball. -/
theorem isInvariantHarmonic_poissonSzegoIntegral {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    IsInvariantHarmonic (poissonSzegoIntegral f) := by
  rw [isInvariantHarmonic_iff]
  refine ⟨(contDiffOn_poissonSzegoIntegral hf).of_le (by simp), fun z hz ↦ ?_⟩
  rw [(poissonSzegoIntegral_local_props hf hz).2.2]
  have h0 : ∀ w : Sn n, invariantLaplacian (fun y ↦ poissonSzegoKernel y w) z = 0 := fun w ↦ by
    simpa only [poissonSzegoKernel_def] using invariantLaplacian_poissonSzego_expr w.2 hz
  simp [h0]

/-! ### Section 3: Continuous boundary convergence and Dirichlet solution -/

/-- Non-radial boundary convergence of the Poisson–Szegő integral for continuous boundary data:
`P[f](z) → f ζ` as `z → ζ` within `ball 0 1`. -/
theorem tendsto_poissonSzegoIntegral_nhdsWithin {n : ℕ} [NeZero n]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Tendsto (poissonSzegoIntegral f)
      (𝓝[Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1] (ζ : EuclideanSpace ℂ (Fin n)))
      (𝓝 (f ζ)) := by
  let σ := TauCeti.Probability.uniformSphereMeasure (Cn n)
  have : Nontrivial (Cn n) := nontrivial_Cn
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (f ⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℂ), by simp⟩)).trans
      (hM _ (mem_univ _))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  have hden_pos : 0 < (δ ^ 2 / 4) ^ 2 := by positivity
  have hlim0 : Tendsto
      (fun z : Cn n ↦ 2 * M * ((2 * dist z (ζ : Cn n)) / (δ ^ 2 / 4) ^ 2) ^ n)
      (𝓝 (ζ : Cn n)) (𝓝 0) := by
    have h1 : Tendsto (fun z : Cn n ↦ 2 * dist z (ζ : Cn n)) (𝓝 (ζ : Cn n)) (𝓝 0) := by
      have hc : Continuous (fun z : Cn n ↦ 2 * dist z (ζ : Cn n)) :=
        continuous_const.mul (continuous_id.dist continuous_const)
      simpa using (hc.continuousAt (x := (ζ : Cn n))).tendsto
    simpa [zero_pow (NeZero.ne n)] using ((h1.div_const ((δ ^ 2 / 4) ^ 2)).pow n).const_mul (2 * M)
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp hlim0 (ε / 2) (half_pos hε)
  refine ⟨min (δ ^ 2 / 4) η, lt_min (by positivity) hη_pos, fun z hz hzd ↦ ?_⟩
  have hzd1 : dist z (ζ : Cn n) < δ ^ 2 / 4 := hzd.trans_le (min_le_left _ _)
  have hsmall : 2 * M * ((2 * dist z (ζ : Cn n)) / (δ ^ 2 / 4) ^ 2) ^ n < ε / 2 := by
    have h0 : 0 ≤ 2 * M * ((2 * dist z (ζ : Cn n)) / (δ ^ 2 / 4) ^ 2) ^ n := by positivity
    have hη1 := hη (hzd.trans_le (min_le_right _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hη1
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz_norm]
  have h1z_le : 1 - ‖z‖ ^ 2 ≤ 2 * dist z (ζ : Cn n) := by
    have : 1 - ‖z‖ ≤ dist z (ζ : Cn n) := by
      rw [dist_comm, dist_eq_norm]
      linarith [norm_sub_norm_le (ζ : Cn n) z, norm_eq_of_mem_sphere ζ]
    nlinarith [norm_nonneg z, hz_norm]
  have hP_nn : ∀ w : Sn n, 0 ≤ poissonSzegoKernel z w :=
    fun _ ↦ poissonSzegoKernel_nonneg (ball_subset_closedBall hz)
  have hP_int : Integrable (fun w : Sn n ↦ poissonSzegoKernel z w) σ :=
    integrable_compact (continuous_poissonSzegoKernel_right hz)
  have hf_int : Integrable f σ := integrable_compact hf
  have hdiff : poissonSzegoIntegral f z - f ζ =
      ∫ w : Sn n, poissonSzegoKernel z w * (f w - f ζ) ∂σ := by
    conv_lhs => rw [← poissonSzegoIntegral_const (f ζ) hz]
    rw [← poissonSzegoIntegral_sub hf_int (integrable_const _) hz]; rfl
  have hpw : ∀ w : Sn n, ‖poissonSzegoKernel z w * (f w - f ζ)‖ ≤
      (ε / 2) * poissonSzegoKernel z w +
        2 * M * ((2 * dist z (ζ : Cn n)) / (δ ^ 2 / 4) ^ 2) ^ n := fun w ↦ by
    rw [norm_mul, Real.norm_of_nonneg (hP_nn w), Real.norm_eq_abs]
    by_cases hdist : dist w ζ < δ
    · have : |f w - f ζ| < ε / 2 := by simpa [Real.dist_eq] using hδ hdist
      have : 0 ≤ 2 * M * ((2 * dist z (ζ : Cn n)) / (δ ^ 2 / 4) ^ 2) ^ n := by positivity
      nlinarith [hP_nn w]
    · push Not at hdist
      have hf_diff : |f w - f ζ| ≤ 2 * M := (abs_sub _ _).trans (by
        linarith [show |f w| ≤ M from by simpa [Real.norm_eq_abs] using hM w (mem_univ w),
          show |f ζ| ≤ M from by simpa [Real.norm_eq_abs] using hM ζ (mem_univ ζ)])
      have hre_ge : δ ^ 2 / 2 ≤ 1 - (inner ℂ (w : Cn n) (ζ : Cn n)).re := by
        have : ‖(w : Cn n) - (ζ : Cn n)‖ ^ 2 = 2 - 2 * (inner ℂ (w : Cn n) (ζ : Cn n)).re := by
          rw [norm_sub_sq_real, norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere ζ,
            show inner ℝ (w : Cn n) (ζ : Cn n) = (inner ℂ (w : Cn n) (ζ : Cn n)).re by
              simp [PiLp.inner_apply, Complex.re_sum]]; ring
        have : δ ≤ ‖(w : Cn n) - (ζ : Cn n)‖ := by simpa [Subtype.dist_eq, dist_eq_norm] using hdist
        nlinarith
      have hdiff_re : |(inner ℂ (w : Cn n) ((ζ : Cn n) - z)).re| ≤ dist z (ζ : Cn n) :=
        (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by
          rw [norm_eq_of_mem_sphere w, one_mul, dist_comm, dist_eq_norm]))
      have hden_ge : δ ^ 2 / 4 ≤ ‖1 - inner ℂ (w : Cn n) z‖ := by
        have hre_eq : (1 - inner ℂ (w : Cn n) z).re =
            (1 - (inner ℂ (w : Cn n) (ζ : Cn n)).re) +
              (inner ℂ (w : Cn n) ((ζ : Cn n) - z)).re := by
          rw [inner_sub_right]; simp only [sub_re, one_re]; ring
        exact (by linarith [(abs_le.mp hdiff_re).1, hre_ge, hzd1] :
          δ ^ 2 / 4 ≤ (1 - inner ℂ (w : Cn n) z).re).trans (Complex.re_le_norm _)
      have hP_le : poissonSzegoKernel z w ≤ ((2 * dist z (ζ : Cn n)) / (δ ^ 2 / 4) ^ 2) ^ n := by
        rw [poissonSzegoKernel_def]
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div₀ (h1z.trans h1z_le) h1z_le hden_pos (by nlinarith)) n
      nlinarith [mul_le_mul hP_le hf_diff (abs_nonneg _) (by positivity), hP_nn w]
  have hbd : |poissonSzegoIntegral f z - f ζ| ≤
      ε / 2 + 2 * M * ((2 * dist z (ζ : Cn n)) / (δ ^ 2 / 4) ^ 2) ^ n := by
    rw [hdiff, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (integrable_poissonSzegoKernel_mul (hf_int.sub (integrable_const _)) hz).norm
      ((hP_int.const_mul _).add (integrable_const _)) hpw).trans ?_)
    simp only [Pi.add_apply]
    rw [integral_add (hP_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_poissonSzegoKernel hz, mul_one, integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq]; exact hbd.trans_lt (by linarith)

/-- Closed-ball continuity of the Poisson–Szegő extension: for continuous `f : sphere 0 1 → ℝ`,
the extension equal to `P[f]` on `ball 0 1` and `f` on `sphere 0 1` is continuous on
`closedBall 0 1`. -/
theorem continuousOn_poissonSzegoIntegral_closedBall {n : ℕ} [NeZero n]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    ContinuousOn
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        @dite ℝ (z ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (Classical.propDecidable _)
          (fun hz ↦ f ⟨z, hz⟩) (fun _ ↦ poissonSzegoIntegral f z))
      (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  classical
  let F : Cn n → ℝ := fun z ↦
    if hz : z ∈ Metric.sphere (0 : Cn n) 1 then f ⟨z, hz⟩ else poissonSzegoIntegral f z
  have hF_ball : Set.EqOn F (poissonSzegoIntegral f) (Metric.ball (0 : Cn n) 1) := fun z hz ↦
    dite_eq_right fun hs ↦ (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs)
  intro z hz
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with hz1 | hz1
  · have hzs : z ∈ Metric.sphere (0 : Cn n) 1 := mem_sphere_zero_iff_norm.mpr hz1
    rw [ContinuousWithinAt, dite_eq_left hzs, ← Metric.ball_union_sphere, nhdsWithin_union,
      tendsto_sup]
    refine ⟨(tendsto_poissonSzegoIntegral_nhdsWithin hf ⟨z, hzs⟩).congr'
      (eventually_mem_nhdsWithin.mono fun x hx ↦ (hF_ball hx).symm), ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := ⟨z, hzs⟩)) ε hε
    refine ⟨δ, hδ_pos, fun x hx hxz ↦ ?_⟩
    rw [dite_eq_left hx]
    exact hδ (show dist (⟨x, hx⟩ : Sn n) ⟨z, hzs⟩ < δ from hxz)
  · have hzb : z ∈ Metric.ball (0 : Cn n) 1 := mem_ball_zero_iff.mpr hz1
    exact (((contDiffOn_poissonSzegoIntegral (integrable_compact hf)).continuousOn).continuousAt
      (isOpen_ball.mem_nhds hzb)).continuousWithinAt.congr_of_eventuallyEq
      ((eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds hzb)).mono
        fun x hx ↦ hF_ball hx)
      (hF_ball hzb)

/-- Uniform radial boundary convergence of the Poisson–Szegő integral for continuous boundary data:
`P[f](r • w) → f w` uniformly on `sphere 0 1` as `r → 1⁻`. -/
theorem tendsto_uniformly_poissonSzegoIntegral_smul {n : ℕ} [NeZero n]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    TendstoUniformly
      (fun (r : ℝ) (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) ↦
        poissonSzegoIntegral f (r • (w : EuclideanSpace ℂ (Fin n))))
      f (𝓝[<] 1) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Cn n) 1).uniformContinuousOn_of_continuous
      (continuousOn_poissonSzegoIntegral_closedBall hf)) ε hε
  filter_upwards [Ioo_mem_nhdsLT (max_lt (by norm_num : (0 : ℝ) < 1) (sub_lt_self 1 hδ_pos))]
    with r hr w
  have hrb : r • (w : Cn n) ∈ Metric.ball (0 : Cn n) 1 :=
    smul_mem_ball_of_mem_sphere ((le_max_left _ _).trans_lt hr.1).le hr.2 w
  have hdist : dist (w : Cn n) (r • (w : Cn n)) < δ := by
    rw [dist_eq_norm, show (w : Cn n) - r • (w : Cn n) = (1 - r) • (w : Cn n) by
      rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le),
      norm_eq_of_mem_sphere w, mul_one]
    linarith [hr.1, le_max_right (0 : ℝ) (1 - δ)]
  have hF := hδ (w : Cn n) (sphere_subset_closedBall w.2) (r • (w : Cn n))
    (ball_subset_closedBall hrb) hdist
  rwa [dite_eq_left w.2, dite_eq_right fun hs ↦
    (mem_ball_zero_iff.mp hrb).ne (mem_sphere_zero_iff_norm.mp hs)] at hF

private lemma eq_poissonSzegoIntegral_of_tendsto_sphere {n : ℕ} [NeZero n]
    {h : Cn n → ℝ} {f : Sn n → ℝ} (hh : IsInvariantHarmonic h) (hf : Continuous f)
    {rSeq : ℕ → ℝ} (hr_pos : ∀ m, 0 < rSeq m) (hr_lt : ∀ m, rSeq m < 1)
    (hr_lim : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)))
    (hunif : ∀ ε > 0, ∀ᶠ m in atTop, ∀ w : Sn n, dist (h (rSeq m • (w : Cn n))) (f w) < ε) :
    ∀ z ∈ Metric.ball (0 : Cn n) 1, h z = poissonSzegoIntegral f z := by
  have hPf : IsInvariantHarmonic (poissonSzegoIntegral f) :=
    isInvariantHarmonic_poissonSzegoIntegral (integrable_compact hf)
  have hP_unif := Metric.tendstoUniformly_iff.mp (tendsto_uniformly_poissonSzegoIntegral_smul hf)
  intro z hz
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hmem : ∀ᶠ m in atTop,
      (∀ w : Sn n, dist (f w) (poissonSzegoIntegral f (rSeq m • (w : Cn n))) < ε / 2) ∧
      (∀ w : Sn n, dist (h (rSeq m • (w : Cn n))) (f w) < ε / 2) ∧ ‖z‖ < rSeq m := by
    filter_upwards [hr_lim.eventually (hP_unif (ε / 2) (half_pos hε)),
      hunif (ε / 2) (half_pos hε),
      hr_lim.eventually (Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz))] with m h1 h2 h3
    exact ⟨h1, h2, h3.1⟩
  obtain ⟨m, hP_m, hh_m, hzr⟩ := hmem.exists
  set R : ℝ := rSeq m
  have hR0 : 0 < R := hr_pos m
  have hR1 : R < 1 := hr_lt m
  have hbd_sph : ∀ w ∈ Metric.sphere (0 : Cn n) R, |h w - poissonSzegoIntegral f w| ≤ ε := by
    intro w hw
    let u : Sn n := ⟨R⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
        mem_sphere_zero_iff_norm.mp hw, inv_mul_cancel₀ hR0.ne']⟩
    have hRu : R • (u : Cn n) = w := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    have h1 := hh_m u; have h2 := hP_m u; rw [hRu] at h1 h2; rw [← Real.dist_eq]
    exact (dist_triangle (h w) (f u) (poissonSzegoIntegral f w)).trans (by linarith)
  have hle_ep : ∀ {g : Cn n → ℝ}, IsInvariantHarmonic g →
      (∀ w ∈ Metric.sphere (0 : Cn n) R, g w ≤ ε) → g z ≤ ε := fun {g} hg hbd ↦ by
    obtain ⟨hcd, hlap⟩ := isInvariantHarmonic_iff.mp hg
    exact max_le_max_sphere_of_invariantLaplacian_nonneg (NeZero.pos n) hR0 hR1
      (hcd.continuousOn.mono (closedBall_subset_ball hR1)) (hcd.mono (ball_subset_ball hR1.le))
      (fun x hx ↦ (hlap x (ball_subset_ball hR1.le hx)).ge) hbd z
      (mem_closedBall_zero_iff.mpr hzr.le)
  have h1 : (h - poissonSzegoIntegral f) z ≤ ε :=
    hle_ep (hh.sub hPf) fun w hw ↦ (le_abs_self _).trans (hbd_sph w hw)
  have h2 : (poissonSzegoIntegral f - h) z ≤ ε := hle_ep (hPf.sub hh) fun w hw ↦
    (le_abs_self _).trans (by rw [Pi.sub_apply, abs_sub_comm]; exact hbd_sph w hw)
  simp only [Pi.sub_apply] at h1 h2
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, h1⟩

/-- **Continuous Dirichlet representation**: if `h` is invariant harmonic on `ball 0 1` and
continuous on `closedBall 0 1`, then `h` equals the Poisson–Szegő integral of its boundary values
on `ball 0 1`. -/
theorem poissonSzegoIntegral_eq_of_isInvariantHarmonic_continuousOn {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℝ} (hh : IsInvariantHarmonic h)
    (hcont : ContinuousOn h (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      h z = poissonSzegoIntegral (fun w ↦ h w) z := by
  obtain ⟨rSeq, hr_pos, hr_lt, hr_lim⟩ := exists_radius_seq
  refine eq_poissonSzegoIntegral_of_tendsto_sphere hh
    (hcont.comp_continuous continuous_subtype_val fun w ↦ sphere_subset_closedBall w.2)
    hr_pos hr_lt hr_lim fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Cn n) 1).uniformContinuousOn_of_continuous hcont) ε hε
  filter_upwards [hr_lim.eventually (Ioo_mem_nhdsLT (sub_lt_self 1 hδ_pos))] with m hm w
  have hdist : dist (rSeq m • (w : Cn n)) (w : Cn n) < δ := by
    rw [dist_comm, dist_eq_norm, show (w : Cn n) - rSeq m • (w : Cn n) = (1 - rSeq m) • (w : Cn n)
      by rw [sub_smul, one_smul], norm_smul, norm_eq_of_mem_sphere w, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr (hr_lt m).le)]
    linarith [hm.1]
  exact hδ _ (ball_subset_closedBall (smul_mem_ball_of_mem_sphere (hr_pos m).le (hr_lt m) w))
    w (sphere_subset_closedBall w.2) hdist

/-! ### Section 4: Unitary Haar averaging and the invariant mean-value property -/

private noncomputable def unitaryHaar (n : ℕ) : Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin n) ℂ))

private lemma isProbabilityMeasure_unitaryHaar (n : ℕ) : IsProbabilityMeasure (unitaryHaar n) :=
  ⟨Measure.haarMeasure_self⟩

private lemma isMulLeftInvariant_unitaryHaar (n : ℕ) :
    Measure.IsMulLeftInvariant (unitaryHaar n) :=
  Measure.isMulLeftInvariant_haarMeasure _

private lemma isHaarMeasure_unitaryHaar (n : ℕ) : Measure.IsHaarMeasure (unitaryHaar n) :=
  Measure.isHaarMeasure_haarMeasure _

private lemma secondCountable_unitaryGroup (n : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private noncomputable def unitaryAct {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Cn n ≃ₗᵢ[ℂ] Cn n :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv U

private lemma unitaryAct_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) (x : Cn n) :
    unitaryAct (U * V) x = unitaryAct U (unitaryAct V x) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply U V x

private lemma unitaryAct_inv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : Cn n) :
    unitaryAct U⁻¹ x = (unitaryAct U).symm x :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply U x

private lemma unitaryAct_mem_ball {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    {z : Cn n} (hz : z ∈ Metric.ball (0 : Cn n) 1) :
    unitaryAct U z ∈ Metric.ball (0 : Cn n) 1 := by
  simpa [mem_ball_zero_iff, (unitaryAct U).norm_map] using hz

private lemma continuous_unitaryAct {n : ℕ} :
    Continuous fun p : Matrix.unitaryGroup (Fin n) ℂ × Cn n ↦ unitaryAct p.1 p.2 :=
  (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Cn n) (F := Cn n)).continuous.comp
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.prodMap continuous_id)

private lemma isInvariantHarmonic_unitaryConv {n : ℕ} {h : Cn n → ℝ}
    (hh : IsInvariantHarmonic h) {ψ : Matrix.unitaryGroup (Fin n) ℂ → ℝ} (hψ : Continuous ψ) :
    IsInvariantHarmonic (fun z ↦ ∫ U, h (unitaryAct U⁻¹ z) * ψ U ∂unitaryHaar n) := by
  have : IsProbabilityMeasure (unitaryHaar n) := isProbabilityMeasure_unitaryHaar n
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) := secondCountable_unitaryGroup n
  obtain ⟨hh_cd, hh_lap⟩ := isInvariantHarmonic_iff.mp hh
  have hψ_int : Integrable ψ (unitaryHaar n) := integrable_compact hψ
  let eR : Matrix.unitaryGroup (Fin n) ℂ → (Cn n ≃ₗᵢ[ℝ] Cn n) := fun U ↦
    { toLinearEquiv := (unitaryAct U⁻¹).toLinearEquiv.restrictScalars ℝ
      norm_map' := (unitaryAct U⁻¹).norm_map }
  have hloc : ∀ r : ℝ, r < 1 →
      ContDiffOn ℝ 2 (fun x ↦ ∫ U, h (unitaryAct U⁻¹ x) * ψ U ∂unitaryHaar n) (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball (0 : Cn n) r,
        invariantLaplacian (fun x ↦ ∫ U, h (unitaryAct U⁻¹ x) * ψ U ∂unitaryHaar n) z =
          ∫ U, ψ U * invariantLaplacian (fun y ↦ h (unitaryAct U⁻¹ y)) z ∂unitaryHaar n := by
    intro r hr1
    have h1 : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        ContDiffOn ℝ 2 (fun x : Cn n ↦ h (unitaryAct U⁻¹ x)) (Metric.ball 0 r) := fun U ↦
      (hh_cd.comp ((unitaryAct U⁻¹).toContinuousLinearEquiv.contDiff.restrict_scalars ℝ).contDiffOn
        fun x hx ↦ unitaryAct_mem_ball U⁻¹ hx).mono (ball_subset_ball hr1.le)
    have h2 : ∀ x ∈ Metric.ball (0 : Cn n) r, ∀ i : ℕ, (i : ℕ∞) ≤ 2 →
        AEStronglyMeasurable (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
          iteratedFDeriv ℝ i (fun y : Cn n ↦ h (unitaryAct U⁻¹ y)) x) (unitaryHaar n) := by
      intro x hx i hi
      have hiter_eq : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
          iteratedFDeriv ℝ i (fun y : Cn n ↦ h (unitaryAct U⁻¹ y)) x =
            (iteratedFDeriv ℝ i h (unitaryAct U⁻¹ x)).compContinuousLinearMap
              (fun _ ↦ (eR U).toContinuousLinearEquiv.toContinuousLinearMap) := fun U ↦ by
        have hEq := (eR U).toContinuousLinearEquiv.iteratedFDerivWithin_comp_right h
          uniqueDiffOn_univ (mem_univ ((eR U) x)) i
        rwa [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hEq
      have hcont_h : ContinuousOn (iteratedFDeriv ℝ i h) (Metric.ball 0 1) :=
        (hh_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi)
          isOpen_ball.uniqueDiffOn).congr fun y hy ↦ (iteratedFDerivWithin_of_isOpen i
            isOpen_ball hy).symm
      have hcont_ev : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
          iteratedFDeriv ℝ i h (unitaryAct U⁻¹ x) := hcont_h.comp_continuous
        (continuous_unitaryAct.comp (continuous_inv.prodMk continuous_const))
        fun U ↦ unitaryAct_mem_ball U⁻¹ (ball_subset_ball hr1.le hx)
      let R : (Cn n →L[ℂ] Cn n) →L[ℝ] (Cn n →L[ℝ] Cn n) := LinearMap.toContinuousLinearMap
        { toFun := ContinuousLinearMap.restrictScalars ℝ
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hcont_lin : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
          (eR U).toContinuousLinearEquiv.toContinuousLinearMap :=
        R.continuous.comp (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp continuous_inv)
      let Ψ := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin i ↦ Cn n) (fun _ : Fin i ↦ Cn n) ℝ
      rw [funext hiter_eq]
      exact (isBoundedBilinearMap_apply.continuous.comp
        ((Ψ.cont.comp (continuous_pi fun _ ↦ hcont_lin)).prodMk hcont_ev)).aestronglyMeasurable
    have h3 : ∃ C : ℕ → ℝ, ∀ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ x ∈ Metric.ball (0 : Cn n) r,
        ∀ i : ℕ, (i : ℕ∞) ≤ 2 →
          ‖iteratedFDeriv ℝ i (fun y : Cn n ↦ h (unitaryAct U⁻¹ y)) x‖ ≤ C i := by
      have hex : ∀ i : ℕ, ∃ B : ℝ, ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
          ∀ x ∈ Metric.ball (0 : Cn n) r, (i : ℕ∞) ≤ 2 →
            ‖iteratedFDeriv ℝ i (fun y : Cn n ↦ h (unitaryAct U⁻¹ y)) x‖ ≤ B := fun i ↦ by
        by_cases hi : (i : ℕ∞) ≤ 2
        · obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cn n) r).exists_bound_of_continuousOn
            (((hh_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi)
              isOpen_ball.uniqueDiffOn).congr fun y hy ↦ (iteratedFDerivWithin_of_isOpen i
                isOpen_ball hy).symm).mono (closedBall_subset_ball hr1))
          exact ⟨B, fun U x hx _ ↦ by
            rw [show (fun y : Cn n ↦ h (unitaryAct U⁻¹ y)) = h ∘ eR U from rfl,
              (eR U).norm_iteratedFDeriv_comp_right h x i]
            exact hB _ (by rw [mem_closedBall_zero_iff, (eR U).norm_map]
                           exact (mem_ball_zero_iff.mp hx).le)⟩
        · exact ⟨0, fun _ _ _ h ↦ False.elim (hi h)⟩
      choose C hC using hex; exact ⟨C, fun U x hx i hi ↦ hC i U x hx hi⟩
    have res := contDiffOn_fderiv_and_invariantLaplacian_integral_mul (m := 2) le_rfl
      isOpen_ball hψ_int h1 h2 h3
    exact ⟨res.1, res.2.2⟩
  rw [isInvariantHarmonic_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨r, hr1, hz_r⟩ := exists_ball_lt_one hz
    exact ((hloc r hr1).1.contDiffAt (isOpen_ball.mem_nhds hz_r)).contDiffWithinAt
  · obtain ⟨r, hr1, hz_r⟩ := exists_ball_lt_one hz
    rw [(hloc r hr1).2 z hz_r]
    have h0 : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        invariantLaplacian (fun y : Cn n ↦ h (unitaryAct U⁻¹ y)) z = 0 := fun U ↦ by
      rw [show (fun y : Cn n ↦ h (unitaryAct U⁻¹ y)) = h ∘ unitaryAct U⁻¹ from rfl,
        invariantLaplacian_comp_linearIsometryEquiv (unitaryAct U⁻¹)
          (hh_cd.contDiffAt (isOpen_ball.mem_nhds (unitaryAct_mem_ball U⁻¹ hz))),
        hh_lap _ (unitaryAct_mem_ball U⁻¹ hz)]
    simp [h0]

private noncomputable def reflCLM {n : ℕ} (p : Cn n) : Cn n →L[ℂ] Cn n :=
  ((2 / ‖p‖ ^ 2 : ℝ) : ℂ) • (innerSL ℂ p).smulRight p - ContinuousLinearMap.id ℂ (Cn n)

private lemma reflCLM_inner {n : ℕ} {p : Cn n} (hp : p ≠ 0) (x y : Cn n) :
    inner ℂ (reflCLM p x) (reflCLM p y) = inner ℂ x y := by
  have hp_ne : (‖p‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  have hpp : inner ℂ p p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
  simp only [reflCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_ofReal, hpp, inner_conj_symm]
  push_cast; field_simp [hp_ne]; ring

private lemma reflCLM_involutive {n : ℕ} {p : Cn n} (hp : p ≠ 0) (x : Cn n) :
    reflCLM p (reflCLM p x) = x := by
  have hp_ne : (‖p‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  have hpp : inner ℂ p p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
  have h2 : ((2 / ‖p‖ ^ 2 : ℝ) : ℂ) * ((‖p‖ ^ 2 : ℝ) : ℂ) = 2 := by
    push_cast; field_simp [hp_ne]
  simp only [reflCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, hpp]
  rw [mul_comm (inner ℂ p x), ← mul_assoc, h2, two_mul, add_sub_cancel_right, sub_sub_cancel]

private lemma reflCLM_two_smul {n : ℕ} (p : Cn n) : reflCLM (p + p) = reflCLM p := by
  by_cases hp : p = 0
  · subst hp; simp [reflCLM]
  · apply ContinuousLinearMap.ext; intro x
    have hp_ne : (‖p‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
    have hnorm : ‖p + p‖ ^ 2 = 4 * ‖p‖ ^ 2 := by
      rw [show p + p = (2 : ℝ) • p by rw [two_smul], norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    simp only [reflCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, hnorm, inner_add_left]
    rw [show p + p = (2 : ℂ) • p by rw [two_smul], smul_smul, smul_smul, smul_smul]
    congr 2; push_cast; field_simp [hp_ne]; ring

private lemma continuousAt_reflCLM {n : ℕ} {p₀ : Cn n} (hp₀ : p₀ ≠ 0) :
    ContinuousAt (reflCLM (n := n)) p₀ := by
  have hsc : ContinuousAt (fun p : Cn n ↦ ((2 / ‖p‖ ^ 2 : ℝ) : ℂ)) p₀ :=
    continuous_ofReal.continuousAt.comp
      (continuousAt_const.div (continuous_norm.continuousAt.pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₀)))
  have hsm : Continuous fun p : Cn n ↦ (innerSL ℂ p).smulRight p :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := Cn n) (F := Cn n)).continuous.comp
      ((innerSL ℂ).continuous.prodMk continuous_id)
  exact (hsc.smul hsm.continuousAt).sub continuousAt_const

private lemma exists_unitary_transfer_continuousAt {n : ℕ} (w₀ : Sn n) :
    ∃ V : Sn n → Matrix.unitaryGroup (Fin n) ℂ,
      (∀ w : Sn n, unitaryAct (V w) w₀ = w) ∧ V w₀ = 1 ∧ ContinuousAt V w₀ := by
  classical
  have hww₀ : inner ℂ (w₀ : Cn n) (w₀ : Cn n) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere w₀]; simp
  let phaseOp : ℂ → (Cn n →L[ℂ] Cn n) := fun α ↦
    ContinuousLinearMap.id ℂ (Cn n) + (α - 1) • (innerSL ℂ (w₀ : Cn n)).smulRight (w₀ : Cn n)
  have hphase_inner : ∀ {α : ℂ}, ‖α‖ = 1 → ∀ x y : Cn n,
      inner ℂ (phaseOp α x) (phaseOp α y) = inner ℂ x y := fun {α} hα x y ↦ by
    have hα_mul : conj α * α = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]; simp
    simp only [phaseOp, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hww₀, mul_one, map_sub, map_one, inner_conj_symm]
    have h0 : (conj α - 1) + (α - 1) + (conj α - 1) * (α - 1) = 0 := by
      calc (conj α - 1) + (α - 1) + (conj α - 1) * (α - 1) = conj α * α - 1 := by ring
        _ = 0 := by rw [hα_mul, sub_self]
    calc inner ℂ x y + (conj α - 1) * (inner ℂ x (w₀ : Cn n) * inner ℂ (w₀ : Cn n) y) +
          (α - 1) * (inner ℂ (w₀ : Cn n) y * (inner ℂ x (w₀ : Cn n) +
            (conj α - 1) * inner ℂ x (w₀ : Cn n)))
        = inner ℂ x y + ((conj α - 1) + (α - 1) + (conj α - 1) * (α - 1)) *
            (inner ℂ x (w₀ : Cn n) * inner ℂ (w₀ : Cn n) y) := by ring
      _ = inner ℂ x y := by rw [h0, zero_mul, add_zero]
  let α : Sn n → ℂ := fun w ↦
    let c := inner ℂ (w₀ : Cn n) (w : Cn n); if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hα_norm : ∀ w : Sn n, ‖α w‖ = 1 := fun w ↦ by
    dsimp only [α]; split_ifs with hc
    · simp
    · rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hc)]
  have hα_inner : ∀ w : Sn n, inner ℂ (α w • (w₀ : Cn n)) (w : Cn n) =
      (‖inner ℂ (w₀ : Cn n) (w : Cn n)‖ : ℂ) := fun w ↦ by
    rw [inner_smul_left]; dsimp only [α]; split_ifs with hc
    · simp [hc]
    · have hne : (‖inner ℂ (w₀ : Cn n) (w : Cn n)‖ : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [map_div₀, conj_ofReal, div_mul_eq_mul_div, mul_comm (conj _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
  let u₁ : Sn n → Cn n := fun w ↦ α w • (w₀ : Cn n)
  have hu₁_norm : ∀ w : Sn n, ‖u₁ w‖ = 1 := fun w ↦ by
    simp [u₁, norm_smul, hα_norm w, norm_eq_of_mem_sphere w₀]
  have hsum_norm_sq : ∀ w : Sn n, ‖u₁ w + (w : Cn n)‖ ^ 2 =
      2 + 2 * ‖inner ℂ (w₀ : Cn n) (w : Cn n)‖ := fun w ↦ by
    rw [norm_add_sq_real, hu₁_norm w, norm_eq_of_mem_sphere w,
      show inner ℝ (u₁ w) (w : Cn n) = (inner ℂ (u₁ w) (w : Cn n)).re by
        simp [PiLp.inner_apply, Complex.re_sum], hα_inner w, ofReal_re]; ring
  have hsum_ne : ∀ w : Sn n, u₁ w + (w : Cn n) ≠ 0 := fun w h0 ↦ by
    have := hsum_norm_sq w; rw [h0, norm_zero, zero_pow two_ne_zero] at this
    linarith [norm_nonneg (inner ℂ (w₀ : Cn n) (w : Cn n))]
  let T : Sn n → (Cn n →L[ℂ] Cn n) := fun w ↦
    (reflCLM (u₁ w + (w : Cn n))).comp ((reflCLM (u₁ w)).comp (phaseOp (α w)))
  let E := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hT_unitary : ∀ w : Sn n, E.symm (T w) ∈ Matrix.unitaryGroup (Fin n) ℂ := fun w ↦ by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM]; intro x y
    change inner ℂ (E (E.symm (T w)) x) (E (E.symm (T w)) y) = inner ℂ x y
    rw [E.apply_symm_apply]; simp only [T, ContinuousLinearMap.comp_apply]
    rw [reflCLM_inner (hsum_ne w),
      reflCLM_inner (norm_ne_zero_iff.mp (by rw [hu₁_norm w]; norm_num)), hphase_inner (hα_norm w)]
  let V : Sn n → Matrix.unitaryGroup (Fin n) ℂ := fun w ↦ ⟨_, hT_unitary w⟩
  have hV_apply : ∀ w : Sn n, ∀ x : Cn n, unitaryAct (V w) x = T w x := fun w x ↦ by
    have h2 := DFunLike.congr_fun (E.apply_symm_apply (T w) : E (V w : Matrix _ _ ℂ) = T w) x
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply] at h2
    simpa only [unitaryAct, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using h2
  have hα0 : α w₀ = 1 := by simp [α]
  have hV0 : V w₀ = 1 := by
    apply Subtype.ext; apply E.injective
    change E (E.symm (T w₀)) = E 1; rw [E.apply_symm_apply, map_one]
    apply ContinuousLinearMap.ext; intro x
    have hw₀_ne : (w₀ : Cn n) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere w₀]; norm_num)
    simp only [T, show u₁ w₀ = (w₀ : Cn n) by simp [u₁, hα0], hα0, phaseOp,
      ContinuousLinearMap.comp_apply, sub_self, zero_smul, add_zero, ContinuousLinearMap.id_apply,
      one_apply_eq_self, reflCLM_two_smul, reflCLM_involutive hw₀_ne]
  have hVw : ∀ w : Sn n, unitaryAct (V w) w₀ = w := fun w ↦ by
    rw [hV_apply w w₀]
    have hph : phaseOp (α w) (w₀ : Cn n) = u₁ w := by
      simp only [phaseOp, u₁, add_apply, ContinuousLinearMap.id_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hww₀, one_smul]; module
    have huu : inner ℂ (u₁ w) (u₁ w) = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₁_norm w]; simp
    have hr1 : reflCLM (u₁ w) (u₁ w) = u₁ w := by
      simp only [reflCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, hu₁_norm w, one_pow, div_one, huu,
        one_smul]; module
    have hin : inner ℂ (u₁ w + (w : Cn n)) (u₁ w) =
        ((1 + ‖inner ℂ (w₀ : Cn n) (w : Cn n)‖ : ℝ) : ℂ) := by
      rw [inner_add_left, huu, ← inner_conj_symm, hα_inner w, conj_ofReal]; push_cast; rfl
    have hcoeff : ((2 / ‖u₁ w + (w : Cn n)‖ ^ 2 : ℝ) : ℂ) *
        ((1 + ‖inner ℂ (w₀ : Cn n) (w : Cn n)‖ : ℝ) : ℂ) = 1 := by
      rw [hsum_norm_sq w, ← ofReal_mul]
      have hpos : 0 < 2 + 2 * ‖inner ℂ (w₀ : Cn n) (w : Cn n)‖ := by
        linarith [norm_nonneg (inner ℂ (w₀ : Cn n) (w : Cn n))]
      exact_mod_cast (by field_simp [hpos.ne'] :
        2 / (2 + 2 * ‖inner ℂ (w₀ : Cn n) (w : Cn n)‖) *
          (1 + ‖inner ℂ (w₀ : Cn n) (w : Cn n)‖) = 1)
    simp only [T, ContinuousLinearMap.comp_apply, hph, hr1]
    simp only [reflCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, hin, smul_smul, hcoeff, one_smul,
      add_sub_cancel_left]
  have hcont_V : ContinuousAt V w₀ := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine Matrix.continuous_toEuclideanCLM_symm.continuousAt.comp ?_
    have hc_cont : Continuous fun w : Sn n ↦ inner ℂ (w₀ : Cn n) (w : Cn n) :=
      (innerSL ℂ (w₀ : Cn n)).continuous.comp continuous_subtype_val
    have hc0 : inner ℂ (w₀ : Cn n) (w₀ : Cn n) ≠ 0 := by rw [hww₀]; exact one_ne_zero
    have hα_cont : ContinuousAt α w₀ := by
      refine (hc_cont.continuousAt.div
        (continuous_ofReal.continuousAt.comp hc_cont.norm.continuousAt)
        (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0))).congr ?_
      filter_upwards [(isOpen_ne.preimage hc_cont).mem_nhds hc0] with w hw
      have hw' : inner ℂ (w₀ : Cn n) (w : Cn n) ≠ 0 := hw
      simp only [α, hw', ↓reduceIte, Pi.div_apply, Function.comp_apply]
    have hu₁_cont : ContinuousAt u₁ w₀ := hα_cont.smul continuousAt_const
    have hcomp_c : Continuous fun p : (Cn n →L[ℂ] Cn n) × (Cn n →L[ℂ] Cn n) ↦ p.1.comp p.2 :=
      (isBoundedBilinearMap_comp (𝕜 := ℂ) (E := Cn n) (F := Cn n) (G := Cn n)).continuous
    exact hcomp_c.continuousAt.comp ((ContinuousAt.comp (g := reflCLM)
      (f := fun w : Sn n ↦ u₁ w + (w : Cn n)) (continuousAt_reflCLM (hsum_ne w₀))
      (hu₁_cont.add continuous_subtype_val.continuousAt)).prodMk (hcomp_c.continuousAt.comp
      (((continuousAt_reflCLM (norm_ne_zero_iff.mp (by rw [hu₁_norm w₀]; norm_num))).comp
        hu₁_cont).prodMk (continuousAt_const.add
        ((hα_cont.sub continuousAt_const).smul continuousAt_const)))))
  exact ⟨V, hVw, hV0, hcont_V⟩

/-- **Spherical mean-value property at the origin** for `𝓜`-harmonic functions:
if `h` is invariant harmonic on `ball 0 1` and `0 < r < 1`, then
`h 0 = ∫ w, h (r • w) ∂uniformSphereMeasure`. -/
theorem meanValue_origin_of_isInvariantHarmonic {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℝ} (hh : IsInvariantHarmonic h)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    h 0 = ∫ w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      h (r • (w : EuclideanSpace ℂ (Fin n)))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  have : IsProbabilityMeasure (unitaryHaar n) := isProbabilityMeasure_unitaryHaar n
  have : Measure.IsMulLeftInvariant (unitaryHaar n) := isMulLeftInvariant_unitaryHaar n
  have : Nontrivial (Cn n) := nontrivial_Cn
  let σ := TauCeti.Probability.uniformSphereMeasure (Cn n)
  let g : Cn n → ℝ := fun z ↦ ∫ U, h (unitaryAct U⁻¹ z) * (1 : ℝ) ∂unitaryHaar n
  have hg_ih : IsInvariantHarmonic g := isInvariantHarmonic_unitaryConv hh continuous_const
  have hg_inv : ∀ (V : Matrix.unitaryGroup (Fin n) ℂ) (z : Cn n), g (unitaryAct V z) = g z :=
    fun V z ↦ by
      dsimp only [g]
      rw [← integral_mul_left_eq_self (fun U ↦ h (unitaryAct U⁻¹ (unitaryAct V z)) * 1) V]
      congr 1; ext U
      rw [mul_inv_rev, unitaryAct_mul, unitaryAct_inv V, LinearIsometryEquiv.symm_apply_apply]
  let w₀ : Sn n := ⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℂ), by simp⟩
  have hg_const : ∀ x ∈ Metric.sphere (0 : Cn n) r, g x = g (r • (w₀ : Cn n)) := fun x hx ↦ by
    let u : Sn n := ⟨r⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        mem_sphere_zero_iff_norm.mp hx, inv_mul_cancel₀ hr0.ne']⟩
    obtain ⟨V, hVw, -, -⟩ := exists_unitary_transfer_continuousAt w₀
    have hVx : unitaryAct (V u) (r • (w₀ : Cn n)) = x := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul, hVw u]
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    rw [← hVx, hg_inv]
  obtain ⟨hg_cd, hg_lap⟩ := isInvariantHarmonic_iff.mp hg_ih
  have heq_cb := eqOn_closedBall_of_isInvariantHarmonicOn (NeZero.pos n) hr0 hr1
    (hg_cd.continuousOn.mono (closedBall_subset_ball hr1)) continuousOn_const
    (isInvariantHarmonicOn_iff.mpr ⟨hg_cd.mono (ball_subset_ball hr1.le),
      fun z hz ↦ hg_lap z (ball_subset_ball hr1.le hz)⟩)
    (isInvariantHarmonicOn_const _ _) hg_const
  have hconst_w : ∀ w : Sn n, g (r • (w : Cn n)) = h 0 := fun w ↦ by
    have hmem : r • (w : Cn n) ∈ Metric.sphere (0 : Cn n) r := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_eq_of_mem_sphere w, mul_one]
    have h0_eq : h 0 = g (r • (w₀ : Cn n)) := by
      rw [show h 0 = g 0 by simp [g]]; exact heq_cb (mem_closedBall_self hr0.le)
    rw [hg_const _ hmem, h0_eq]
  have hint_prod : Integrable (fun p : Sn n × Matrix.unitaryGroup (Fin n) ℂ ↦
      h (unitaryAct p.2⁻¹ (r • (p.1 : Cn n)))) (σ.prod (unitaryHaar n)) :=
    integrable_compact ((isInvariantHarmonic_iff.mp hh).1.continuousOn.comp_continuous
      (continuous_unitaryAct.comp ((continuous_inv.comp continuous_snd).prodMk
        ((continuous_const (y := r)).smul (continuous_subtype_val.comp continuous_fst))))
      fun p ↦ unitaryAct_mem_ball p.2⁻¹ (smul_mem_ball_of_mem_sphere hr0.le hr1 p.1))
  have hU_sph : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      ∫ w : Sn n, h (unitaryAct U⁻¹ (r • (w : Cn n))) ∂σ =
        ∫ w : Sn n, h (r • (w : Cn n)) ∂σ := fun U ↦ by
    dsimp only [σ]
    rw [integral_uniformSphere_comp_linearIsometryEquiv (unitaryAct U⁻¹)
      (fun w : Sn n ↦ h (r • (w : Cn n)))]
    congr 1; ext w
    change h (unitaryAct U⁻¹ (r • (w : Cn n))) = h (r • (unitaryAct U⁻¹ (w : Cn n)))
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  calc h 0 = ∫ _ : Sn n, h 0 ∂σ := by simp [σ]
    _ = ∫ w : Sn n, ∫ U, h (unitaryAct U⁻¹ (r • (w : Cn n))) ∂unitaryHaar n ∂σ := by
      congr 1; ext w; rw [← hconst_w w]; simp [g]
    _ = ∫ U, ∫ w : Sn n, h (unitaryAct U⁻¹ (r • (w : Cn n))) ∂σ ∂unitaryHaar n :=
      integral_integral_swap hint_prod
    _ = ∫ w : Sn n, h (r • (w : Cn n)) ∂σ := by simp_rw [hU_sph]; simp

/-- **Invariant mean-value property** for `𝓜`-harmonic functions:
if `h` is invariant harmonic on `ball 0 1`, `z ∈ ball 0 1`, and `0 < r < 1`, then
`h z = ∫ w, h (unitBallMobius z (r • w)) ∂uniformSphereMeasure`. -/
theorem invariantMeanValue_of_isInvariantHarmonic {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℝ} (hh : IsInvariantHarmonic h)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    h z = ∫ w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      h (unitBallMobius z (r • (w : EuclideanSpace ℂ (Fin n))))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  simpa only [Function.comp_apply, unitBallMobius_zero_right] using
    meanValue_origin_of_isInvariantHarmonic (hh.comp_unitBallMobius hz) hr0 hr1

/-! ### Section 5: Bounded Poisson–Szegő integral representation theorem (Rudin Theorem 4.3.3) -/

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let e := InnerProductSpace.toDual ℝ H
  refine ⟨e.symm (Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap), ?_⟩
  ext ℓ; set y : H := e.symm ℓ; rw [← e.apply_symm_apply ℓ]
  change (e y) (e.symm (Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap)) = Φ (e y)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
    ← InnerProductSpace.toDual_apply_apply, e.apply_symm_apply]; rfl

private lemma exists_unitaryApproxId (n : ℕ) :
    ∃ ψ : ℕ → Matrix.unitaryGroup (Fin n) ℂ → ℝ,
      (∀ k, Continuous (ψ k)) ∧ (∀ k U, 0 ≤ ψ k U) ∧
      (∀ k, ∫ U, ψ k U ∂unitaryHaar n = 1) ∧
      (∀ k U, ψ k U ≠ 0 → ∀ z : Cn n, ‖unitaryAct U⁻¹ z - z‖ ≤ (((k : ℝ) + 1)⁻¹) * ‖z‖) := by
  have : IsProbabilityMeasure (unitaryHaar n) := isProbabilityMeasure_unitaryHaar n
  have : Measure.IsHaarMeasure (unitaryHaar n) := isHaarMeasure_unitaryHaar n
  let dU : Matrix.unitaryGroup (Fin n) ℂ → ℝ := fun U ↦
    ∑ i : Fin n, ∑ j : Fin n,
      ‖(U : Matrix (Fin n) (Fin n) ℂ) i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖
  have hdU_cont : Continuous dU := continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _
    fun j _ ↦ ((continuous_subtype_val.matrix_elem i j).sub continuous_const).norm
  have hdU_one : dU 1 = 0 := by simp [dU]
  let φ : ℕ → Matrix.unitaryGroup (Fin n) ℂ → ℝ := fun k U ↦ max 0 (1 - ((k : ℝ) + 1) * dU U)
  have hφ_cont : ∀ k, Continuous (φ k) := fun k ↦
    continuous_const.max (continuous_const.sub (continuous_const.mul hdU_cont))
  have hφ_nn : ∀ k U, 0 ≤ φ k U := fun _ _ ↦ le_max_left _ _
  have hφ_int_pos : ∀ k, 0 < ∫ U, φ k U ∂unitaryHaar n := fun k ↦ by
    let s : Set (Matrix.unitaryGroup (Fin n) ℂ) := {U | (1 / 2 : ℝ) < φ k U}
    have hopen : IsOpen s := isOpen_lt continuous_const (hφ_cont k)
    have hpos_m : 0 < (unitaryHaar n) s :=
      hopen.measure_pos (unitaryHaar n) ⟨1, by simp [s, φ, hdU_one]; norm_num⟩
    have h1_le : (1 / 2 : ℝ) * ((unitaryHaar n) s).toReal ≤ ∫ U in s, φ k U ∂unitaryHaar n := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def] using setIntegral_mono_on
        (integrableOn_const (measure_ne_top _ _))
        (integrable_compact (μ := unitaryHaar n) (hφ_cont k)).integrableOn hopen.measurableSet
        fun U hU ↦ (mem_ofPred.mp hU).le
    have h2_le := setIntegral_le_integral (s := s)
      (integrable_compact (μ := unitaryHaar n) (hφ_cont k)) (ae_of_all _ (hφ_nn k))
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (ENNReal.toReal_pos hpos_m.ne' (measure_ne_top _ _))]
  let ψ : ℕ → Matrix.unitaryGroup (Fin n) ℂ → ℝ := fun k U ↦
    (∫ V, φ k V ∂unitaryHaar n)⁻¹ * φ k U
  refine ⟨ψ, fun k ↦ continuous_const.mul (hφ_cont k),
    fun k U ↦ mul_nonneg (inv_nonneg.mpr (hφ_int_pos k).le) (hφ_nn k U),
    fun k ↦ by rw [integral_const_mul, inv_mul_cancel₀ (hφ_int_pos k).ne'], ?_⟩
  intro k U hne z
  have hφ_pos : 0 < φ k U := (hφ_nn k U).lt_of_ne' fun h0 ↦ hne (by simp [ψ, h0])
  have hdU_lt : dU U < ((k : ℝ) + 1)⁻¹ := by
    have h1 : 0 < 1 - ((k : ℝ) + 1) * dU U := by
      dsimp only [φ] at hφ_pos
      rcases max_choice 0 (1 - ((k : ℝ) + 1) * dU U) with h0 | h1 <;> linarith
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith
  have hcoord : ∀ i : Fin n, ‖(unitaryAct U⁻¹ z - z) i‖ ≤ (∑ j : Fin n,
      ‖(U : Matrix (Fin n) (Fin n) ℂ) j i - (1 : Matrix (Fin n) (Fin n) ℂ) j i‖) * ‖z‖ :=
    fun i ↦ by
      have hsub : (unitaryAct U⁻¹ z - z) i = ∑ j : Fin n, ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1
          i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j) * z j := by
        simp only [PiLp.sub_apply, unitaryAct, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
          Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hsub]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, show ‖(U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 i j - (1 : Matrix (Fin n)
          (Fin n) ℂ) i j‖ = ‖(U : Matrix (Fin n) (Fin n) ℂ) j i - (1 : Matrix (Fin n) (Fin n)
          ℂ) j i‖ from by
        have hUinv : (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 =
            Matrix.conjTranspose (U : Matrix (Fin n) (Fin n) ℂ) := rfl
        rw [hUinv, Matrix.conjTranspose_apply, show star ((U : Matrix (Fin n) (Fin n) ℂ) j i) -
            (1 : Matrix (Fin n) (Fin n) ℂ) i j = star ((U : Matrix (Fin n) (Fin n) ℂ) j i -
            (1 : Matrix (Fin n) (Fin n) ℂ) j i) by simp [Matrix.one_apply, eq_comm], norm_star]]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z j) (norm_nonneg _)
  have hnorm_sum : ∀ v : Cn n, ‖v‖ ≤ ∑ i : Fin n, ‖v i‖ := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        ≤ ∑ i : Fin n, ‖v i‖ * ∑ j : Fin n, ‖v j‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)
      _ = (∑ i : Fin n, ‖v i‖) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact ((hnorm_sum _).trans ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by
    rw [← Finset.sum_mul, Finset.sum_comm]))).trans
    (mul_le_mul_of_nonneg_right hdU_lt.le (norm_nonneg z))

private lemma exists_continuous_rep_of_unitaryConv {n : ℕ} [NeZero n]
    {h : Cn n → ℝ} {M : ℝ} (hh : IsInvariantHarmonic h)
    (hbdd : ∀ z ∈ Metric.ball (0 : Cn n) 1, |h z| ≤ M)
    {ψ : Matrix.unitaryGroup (Fin n) ℂ → ℝ} (hψ_cont : Continuous ψ)
    (hF_bdd : ∀ z ∈ Metric.ball (0 : Cn n) 1,
      |∫ U, h (unitaryAct U⁻¹ z) * ψ U ∂unitaryHaar n| ≤ M) :
    ∃ g : Sn n → ℝ, Continuous g ∧ (∀ w, |g w| ≤ M) ∧
      ∀ z ∈ Metric.ball (0 : Cn n) 1,
        (∫ U, h (unitaryAct U⁻¹ z) * ψ U ∂unitaryHaar n) = poissonSzegoIntegral g z := by
  have : IsProbabilityMeasure (unitaryHaar n) := isProbabilityMeasure_unitaryHaar n
  have : Measure.IsMulLeftInvariant (unitaryHaar n) := isMulLeftInvariant_unitaryHaar n
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) := secondCountable_unitaryGroup n
  let F : Cn n → ℝ := fun z ↦ ∫ U, h (unitaryAct U⁻¹ z) * ψ U ∂unitaryHaar n
  have hF_ih : IsInvariantHarmonic F := isInvariantHarmonic_unitaryConv hh hψ_cont
  obtain ⟨rSeq, hr_pos, hr_lt, hr_tendsto⟩ := exists_radius_seq
  let fk : ℕ → (Sn n →ᵇ ℝ) := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun w : Sn n ↦ F (rSeq j • (w : Cn n)),
      (isInvariantHarmonic_iff.mp hF_ih).1.continuousOn.comp_continuous
        ((continuous_const (y := rSeq j)).smul continuous_subtype_val)
        fun w ↦ smul_mem_ball_of_mem_sphere (hr_pos j).le (hr_lt j) w⟩
  have hfk_mem : ∀ f ∈ range fk, ∀ w : Sn n, f w ∈ Icc (-M) M := by
    rintro _ ⟨j, rfl⟩ w
    exact abs_le.mp (hF_bdd _ (smul_mem_ball_of_mem_sphere (hr_pos j).le (hr_lt j) w))
  have hfk_equi : Equicontinuous ((↑) : range fk → Sn n → ℝ) := by
    intro w₀; rw [Metric.equicontinuousAt_iff_right]; intro ε hε
    obtain ⟨V, hVw, hV0, hV_cont⟩ := exists_unitary_transfer_continuousAt w₀
    let Φ : Matrix.unitaryGroup (Fin n) ℂ → ℝ := fun U ↦ M * ∫ W, |ψ (U * W) - ψ W| ∂unitaryHaar n
    have hΦ_cont : Continuous Φ := by
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
      refine continuous_const.mul (continuous_of_dominated
        (F := fun U W : Matrix.unitaryGroup (Fin n) ℂ ↦ |ψ (U * W) - ψ W|)
        (bound := fun _ ↦ 2 * B)
        (fun U ↦ ((hψ_cont.comp ((continuous_const (y := U)).mul continuous_id)).sub
          hψ_cont).abs.aestronglyMeasurable)
        (fun U ↦ ae_of_all _ fun W ↦ ?_) (integrable_const _) (ae_of_all _ fun W ↦ ?_))
      · rw [Real.norm_eq_abs, abs_abs]
        have h1 : |ψ (U * W)| ≤ B := by simpa [Real.norm_eq_abs] using hB (U * W) (mem_univ _)
        have h2 : |ψ W| ≤ B := by simpa [Real.norm_eq_abs] using hB W (mem_univ _)
        exact (abs_sub _ _).trans (by linarith)
      · exact ((hψ_cont.comp (continuous_id.mul (continuous_const (y := W)))).sub
          continuous_const).abs
    have hΦ_zero : Φ (V w₀) = 0 := by simp [Φ, hV0]
    filter_upwards [(hΦ_cont.continuousAt.comp hV_cont).eventually
      (Iio_mem_nhds (by change Φ (V w₀) < ε; rwa [hΦ_zero]))] with w hw
    rintro ⟨_, j, rfl⟩
    have hball : rSeq j • (w₀ : Cn n) ∈ Metric.ball (0 : Cn n) 1 :=
      smul_mem_ball_of_mem_sphere (hr_pos j).le (hr_lt j) w₀
    have hFV : F (rSeq j • (w : Cn n)) =
        ∫ W, h (unitaryAct W⁻¹ (rSeq j • (w₀ : Cn n))) * ψ (V w * W) ∂unitaryHaar n := by
      rw [show rSeq j • (w : Cn n) = unitaryAct (V w) (rSeq j • (w₀ : Cn n)) from by
        rw [← hVw w, ← Complex.coe_smul, ← map_smul, Complex.coe_smul]]
      dsimp only [F]
      rw [← integral_mul_left_eq_self (fun U ↦
        h (unitaryAct U⁻¹ (unitaryAct (V w) (rSeq j • (w₀ : Cn n)))) * ψ U) (V w)]
      congr 1; ext W
      rw [mul_inv_rev, unitaryAct_mul, unitaryAct_inv (V w), LinearIsometryEquiv.symm_apply_apply]
    have hact_cont : Continuous fun W : Matrix.unitaryGroup (Fin n) ℂ ↦
        h (unitaryAct W⁻¹ (rSeq j • (w₀ : Cn n))) :=
      (isInvariantHarmonic_iff.mp hh).1.continuousOn.comp_continuous
        (continuous_unitaryAct.comp (continuous_inv.prodMk continuous_const))
        fun W ↦ unitaryAct_mem_ball W⁻¹ hball
    have hψ_shift : Continuous fun W : Matrix.unitaryGroup (Fin n) ℂ ↦ ψ (V w * W) :=
      hψ_cont.comp ((continuous_const (y := V w)).mul continuous_id)
    have hi1 : Integrable (fun W ↦ h (unitaryAct W⁻¹ (rSeq j • (w₀ : Cn n))) * ψ (V w * W))
        (unitaryHaar n) := integrable_compact (hact_cont.mul hψ_shift)
    have hi2 : Integrable (fun W ↦ h (unitaryAct W⁻¹ (rSeq j • (w₀ : Cn n))) * ψ W)
        (unitaryHaar n) := integrable_compact (hact_cont.mul hψ_cont)
    have hle_Φ : |F (rSeq j • (w : Cn n)) - F (rSeq j • (w₀ : Cn n))| ≤ Φ (V w) := by
      rw [hFV, show F (rSeq j • (w₀ : Cn n)) = ∫ W,
          h (unitaryAct W⁻¹ (rSeq j • (w₀ : Cn n))) * ψ W ∂unitaryHaar n from rfl,
        ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi1.sub hi2).norm
        ((integrable_compact (hψ_shift.sub hψ_cont).abs (μ := unitaryHaar n)).const_mul M)
        fun W ↦ ?_).trans (le_of_eq (by rw [integral_const_mul]; simp only [Φ, Pi.sub_apply])))
      rw [Pi.sub_apply, show h (unitaryAct W⁻¹ (rSeq j • (w₀ : Cn n))) * ψ (V w * W) -
          h (unitaryAct W⁻¹ (rSeq j • (w₀ : Cn n))) * ψ W =
          h (unitaryAct W⁻¹ (rSeq j • (w₀ : Cn n))) * (ψ (V w * W) - ψ W) by ring,
        norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbdd _ (unitaryAct_mem_ball W⁻¹ hball)) (abs_nonneg _)
    exact (by simpa [fk, Real.dist_eq, abs_sub_comm] using hle_Φ :
      dist (fk j w₀) (fk j w) ≤ Φ (V w)).trans_lt hw
  obtain ⟨g, -, φ, hφ_mono, hφ_lim⟩ := (BoundedContinuousFunction.arzela_ascoli (Icc (-M) M)
    isCompact_Icc (range fk) (fun f w hf ↦ hfk_mem f hf w) hfk_equi).isSeqCompact
    fun j ↦ subset_closure ⟨j, rfl⟩
  have hg_bd : ∀ w : Sn n, |g w| ≤ M := fun w ↦ by
    have hpw : Tendsto (fun m ↦ fk (φ m) w) atTop (𝓝 (g w)) := Metric.tendsto_atTop.mpr fun ε hε ↦
      (Metric.tendsto_atTop.mp hφ_lim ε hε).imp fun _ hN m hm ↦
        (BoundedContinuousFunction.dist_coe_le_dist w).trans_lt (hN m hm)
    exact abs_le.mpr ⟨ge_of_tendsto' hpw fun m ↦ (hfk_mem _ ⟨φ m, rfl⟩ w).1,
      le_of_tendsto' hpw fun m ↦ (hfk_mem _ ⟨φ m, rfl⟩ w).2⟩
  refine ⟨g, g.continuous, hg_bd, eq_poissonSzegoIntegral_of_tendsto_sphere hF_ih g.continuous
    (fun m ↦ hr_pos (φ m)) (fun m ↦ hr_lt (φ m)) (hr_tendsto.comp hφ_mono.tendsto_atTop) ?_⟩
  intro ε hε
  filter_upwards [hφ_lim.eventually (Metric.ball_mem_nhds g hε)] with m hm w
  exact (BoundedContinuousFunction.dist_coe_le_dist w).trans_lt hm

private lemma exists_weakLimit_L2_bound {n : ℕ} [NeZero n] {M : ℝ} (hM : 0 ≤ M)
    {g : ℕ → Sn n → ℝ} (hg_cont : ∀ k, Continuous (g k)) (hg_bd : ∀ k w, |g k w| ≤ M) :
    ∃ (f : Sn n → ℝ) (φ : ℕ → ℕ), Measurable f ∧ (∀ w, |f w| ≤ M) ∧ StrictMono φ ∧
      ∀ z ∈ Metric.ball (0 : Cn n) 1,
        Tendsto (fun m ↦ poissonSzegoIntegral (g (φ m)) z) atTop
          (𝓝 (poissonSzegoIntegral f z)) := by
  have : Nontrivial (Cn n) := nontrivial_Cn
  let σ := TauCeti.Probability.uniformSphereMeasure (Cn n)
  let K : Set (Lp ℝ 2 σ) := {u | ∀ᵐ w ∂σ, |u w| ≤ M}
  have hK_closed : IsClosed K := isSeqClosed_iff_isClosed.mp fun uSeq u huSeq hu_lim ↦ by
    obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
    filter_upwards [ae_all_iff.mpr fun m ↦ huSeq (φ m), hφ_ae] with w hw_bd hw_lim
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hw_lim)
      (Eventually.of_forall hw_bd)
  have hK_conv : Convex ℝ K := fun u hu v hv a b ha hb hab ↦ by
    filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,
      Lp.coeFn_smul b v] with w hwu hwv hadd hsm1 hsm2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * u w + b * v w| ≤ |a * u w| + |b * v w| := abs_add_le _ _
      _ = a * |u w| + b * |v w| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := by nlinarith
      _ = M := by rw [← add_mul, hab, one_mul]
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ 2 σ)]
    refine ⟨M, fun u hu ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have hcm : MemLp (fun _ : Sn n ↦ M) 2 σ := memLp_const M
    refine (Lp.norm_le_norm_of_ae_le (g := hcm.toLp _) ?_).trans (by
      rw [Lp.norm_toLp, eLpNorm_const M (by norm_num) (IsProbabilityMeasure.ne_zero σ)]
      simp [σ, Real.eNorm_eq_ofReal hM, ENNReal.toReal_ofReal hM])
    filter_upwards [hu, hcm.coeFn_toLp] with w hwu hwc
    rw [hwc, Real.norm_eq_abs, Real.norm_of_nonneg hM]; exact hwu
  have hK_wseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hK_closed hK_conv hK_bdd)
  have hg_mem : ∀ k, MemLp (g k) 2 σ := fun k ↦ MemLp.of_bound (hg_cont k).aestronglyMeasurable M
    (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hg_bd k w)
  let gLp : ℕ → Lp ℝ 2 σ := fun k ↦ (hg_mem k).toLp (g k)
  have hgLp_mem : ∀ k, gLp k ∈ K := fun k ↦ by
    filter_upwards [(hg_mem k).coeFn_toLp] with w hw; rw [hw]; exact hg_bd k w
  obtain ⟨-, ⟨u, huK, rfl⟩, φ, hφ_mono, hφ_weak⟩ :=
    hK_wseq (fun k ↦ mem_image_of_mem (toWeakSpace ℝ (Lp ℝ 2 σ)) (hgLp_mem k))
  let f₀ : Sn n → ℝ := (Lp.aestronglyMeasurable u).mk u
  let f : Sn n → ℝ := fun w ↦ max (-M) (min M (f₀ w))
  have hf_ae : f =ᵐ[σ] u := by
    filter_upwards [(Lp.aestronglyMeasurable u).ae_eq_mk, huK] with w hw1 hw2
    have hle : -M ≤ f₀ w ∧ f₀ w ≤ M := abs_le.mp (by dsimp only [f₀]; rwa [← hw1])
    dsimp only [f]; rw [min_eq_right hle.2, max_eq_right hle.1]; exact hw1.symm
  refine ⟨f, φ,
    measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable u).measurable_mk),
    fun w ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    hφ_mono, fun z hz ↦ ?_⟩
  have hPz_cont := continuous_poissonSzegoKernel_right hz
  obtain ⟨Cp, hCp⟩ := isCompact_univ.exists_bound_of_continuousOn hPz_cont.continuousOn
  have hPz_mem : MemLp (fun w : Sn n ↦ poissonSzegoKernel z w) 2 σ :=
    MemLp.of_bound hPz_cont.aestronglyMeasurable Cp (ae_of_all _ fun w ↦ hCp w (mem_univ w))
  let PzLp : Lp ℝ 2 σ := hPz_mem.toLp (fun w : Sn n ↦ poissonSzegoKernel z w)
  have hweak_ev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_weak) (innerSL ℝ PzLp)
  have hinner_eq : ∀ {v : Lp ℝ 2 σ} {g₀ : Sn n → ℝ}, v =ᵐ[σ] g₀ →
      innerSL ℝ PzLp v = poissonSzegoIntegral g₀ z := fun {v g₀} hv ↦ by
    rw [innerSL_apply_apply, L2.inner_def, poissonSzegoIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [hPz_mem.coeFn_toLp, hv] with w h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [show (fun m ↦ poissonSzegoIntegral (g (φ m)) z) = fun m ↦ innerSL ℝ PzLp (gLp (φ m)) from
    funext fun m ↦ (hinner_eq (hg_mem (φ m)).coeFn_toLp).symm, ← hinner_eq hf_ae.symm]
  exact hweak_ev

/-- **Bounded Poisson–Szegő integral representation theorem** (Rudin 1980, Theorem 4.3.3):
every bounded `𝓜`-harmonic function `h` on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`
(`n ≥ 1`) with `|h z| ≤ M` is the Poisson–Szegő integral of a measurable boundary function
`f : Metric.sphere 0 1 → ℝ` satisfying `∀ w, |f w| ≤ M`. -/
theorem exists_poissonSzegoIntegral_eq_of_isInvariantHarmonic {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℝ} {M : ℝ}
    (hh : IsInvariantHarmonic h) (hM : 0 ≤ M)
    (hbdd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, |h z| ≤ M) :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ,
      Measurable f ∧ (∀ w, |f w| ≤ M) ∧
        ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, h z = poissonSzegoIntegral f z := by
  have : IsProbabilityMeasure (unitaryHaar n) := isProbabilityMeasure_unitaryHaar n
  obtain ⟨ψ, hψ_cont, hψ_nn, hψ_int, hψ_supp⟩ := exists_unitaryApproxId n
  let F : ℕ → Cn n → ℝ := fun k z ↦ ∫ U, h (unitaryAct U⁻¹ z) * ψ k U ∂unitaryHaar n
  have hF_bdd : ∀ k, ∀ z ∈ Metric.ball (0 : Cn n) 1, |F k z| ≤ M := fun k z hz ↦ by
    have hcont_U : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
        h (unitaryAct U⁻¹ z) * ψ k U :=
      ((isInvariantHarmonic_iff.mp hh).1.continuousOn.comp_continuous
        (continuous_unitaryAct.comp (continuous_inv.prodMk continuous_const))
        fun U ↦ unitaryAct_mem_ball U⁻¹ hz).mul (hψ_cont k)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (integrable_compact hcont_U).norm ((integrable_compact (hψ_cont k)).const_mul M) fun U ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_nn k U)]
        exact mul_le_mul_of_nonneg_right (hbdd _ (unitaryAct_mem_ball U⁻¹ hz)) (hψ_nn k U)).trans
      (by rw [integral_const_mul, hψ_int k, mul_one]))
  have hF_tendsto : ∀ z ∈ Metric.ball (0 : Cn n) 1, Tendsto (fun k ↦ F k z) atTop (𝓝 (h z)) := by
    intro z hz; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      ((isInvariantHarmonic_iff.mp hh).1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))
      (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_lt : ((k : ℝ) + 1)⁻¹ < δ := by
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      simpa [one_div] using h1.trans_lt hN
    have hψ_i : Integrable (ψ k) (unitaryHaar n) := integrable_compact (hψ_cont k)
    have hint_diff : Integrable (fun U ↦ (h (unitaryAct U⁻¹ z) - h z) * ψ k U) (unitaryHaar n) :=
      integrable_compact ((((isInvariantHarmonic_iff.mp hh).1.continuousOn.comp_continuous
        (continuous_unitaryAct.comp (continuous_inv.prodMk continuous_const))
        fun U ↦ unitaryAct_mem_ball U⁻¹ hz).sub continuous_const).mul (hψ_cont k))
    have hsub : F k z - h z = ∫ U, (h (unitaryAct U⁻¹ z) - h z) * ψ k U ∂unitaryHaar n := by
      have h1 : Integrable (fun U ↦ h (unitaryAct U⁻¹ z) * ψ k U) (unitaryHaar n) :=
        (hint_diff.add (hψ_i.const_mul (h z))).congr (ae_of_all _ fun U ↦ by simp; ring)
      rw [show F k z - h z = (∫ U, h (unitaryAct U⁻¹ z) * ψ k U ∂unitaryHaar n) -
          ∫ U, h z * ψ k U ∂unitaryHaar n by rw [integral_const_mul, hψ_int k, mul_one],
        ← integral_sub h1 (hψ_i.const_mul (h z))]
      exact integral_congr_ae (ae_of_all _ fun U ↦ by ring)
    rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
    refine ((norm_integral_le_integral_norm _).trans ((integral_mono hint_diff.norm
      (hψ_i.const_mul (ε / 2)) fun U ↦ ?_).trans
      (by rw [integral_const_mul, hψ_int k, mul_one]))).trans_lt (half_lt_self hε)
    by_cases h0 : ψ k U = 0
    · simp [h0]
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_nn k U)]
      have hdist : dist (unitaryAct U⁻¹ z) z < δ := by
        rw [dist_eq_norm]; have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        exact (hψ_supp k U h0 z).trans_lt (by nlinarith [norm_nonneg z])
      exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hδ hdist).le) (hψ_nn k U)
  choose g hg_cont hg_bd hg_rep using
    fun k ↦ exists_continuous_rep_of_unitaryConv hh hbdd (hψ_cont k) (hF_bdd k)
  obtain ⟨f, φ, hf_meas, hf_bd, hφ_mono, hφ_lim⟩ := exists_weakLimit_L2_bound hM hg_cont hg_bd
  refine ⟨f, hf_meas, hf_bd, fun z hz ↦ tendsto_nhds_unique
    ((hF_tendsto z hz).comp hφ_mono.tendsto_atTop) ?_⟩
  rw [show ((fun k ↦ F k z) ∘ φ) = fun m ↦ poissonSzegoIntegral (g (φ m)) z from
    funext fun m ↦ hg_rep (φ m) z hz]
  exact hφ_lim z hz

/-- Reproducing property for real parts of continuous `ℂ`-linear functionals: for any
`L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ` (`n ≥ 1`), `z ↦ (L z).re` is invariant harmonic on
`ball 0 1` and equals the Poisson–Szegő integral of its boundary values. -/
theorem poissonSzegoIntegral_clm_re {n : ℕ} [NeZero n]
    (L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    poissonSzegoIntegral
        (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          (L (w : EuclideanSpace ℂ (Fin n))).re) z = (L z).re := by
  have hh : IsInvariantHarmonic (fun x : Cn n ↦ (L x).re) := isInvariantHarmonic_iff.mpr
    ⟨(reCLM.contDiff.comp (L.contDiff.restrict_scalars ℝ)).contDiffOn, fun x _ ↦ by
      simp [invariantLaplacian_def, TauCeti.leviForm_re_eq_zero L.contDiff.contDiffAt]⟩
  exact (poissonSzegoIntegral_eq_of_isInvariantHarmonic_continuousOn hh
    (reCLM.continuous.comp L.continuous).continuousOn z hz).symm

/-- Coordinate real-part reproducing property in arbitrary dimension `n ≥ 1` and `j : Fin n`:
`P[w ↦ (w j).re](z) = (z j).re` for all `z ∈ ball 0 1`. -/
theorem poissonSzegoIntegral_coord_re {n : ℕ} [NeZero n] (j : Fin n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    poissonSzegoIntegral (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ((w : EuclideanSpace ℂ (Fin n)) j).re) z = (z j).re :=
  poissonSzegoIntegral_clm_re (EuclideanSpace.proj j) hz

end PaperLib.Complex
