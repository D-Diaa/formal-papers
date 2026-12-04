module

public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.Basic

import TauCeti.MeasureTheory.Integral.Average

/-!
# Multilinear Hardy–Littlewood Maximal Operator and Radial-Decay Domination

This module develops the multi-sublinear Hardy–Littlewood maximal operator
$\mathbf{M}(\vec{f})$ and its $r$-variant $\mathbf{M}_r(\vec{f})$ on pseudometric measure spaces,
together with their axis-aligned cube counterparts on $\mathbb{R}^d$, countable dense/rational
supremum reduction, lower semicontinuity and Borel measurability, coordinate subadditivity and
positive homogeneity, $r$-power identities and monotonicity, and radial-decay pointwise domination
of multilinear convolution kernels $(1 + |x - \vec{y}| / \kappa)^{-L}$ ($L > m n$) on
finite-dimensional real normed spaces equipped with additive Haar measure.

## Main declarations

* `TauCeti.multilinearMaximalFunction`, `TauCeti.multilinearMaximalFunction_def`,
  `TauCeti.prod_setLAverage_le_multilinearMaximalFunction`,
  `TauCeti.multilinearMaximalFunction_le`, `TauCeti.lt_multilinearMaximalFunction_iff`: the
  multi-sublinear Hardy–Littlewood maximal operator $\mathbf{M}(\vec{f})$ over open balls.
* `TauCeti.lowerSemicontinuous_multilinearMaximalFunction`,
  `TauCeti.measurable_multilinearMaximalFunction`,
  `TauCeti.aemeasurable_multilinearMaximalFunction`,
  `TauCeti.multilinearMaximalFunction_mono_ae`,
  `TauCeti.multilinearMaximalFunction_update_add_le`,
  `TauCeti.multilinearMaximalFunction_smul`,
  `TauCeti.multilinearMaximalFunction_le_prod_uncenteredMaximalFunction`,
  `TauCeti.multilinearMaximalFunction_one`,
  `TauCeti.multilinearMaximalFunction_eq_iSup_dense_rat`: measurability, monotonicity, coordinate
  subadditivity, homogeneity, product bound, $m = 1$ reduction, and countable dense/rational ball
  reduction.
* `TauCeti.multilinearCubeMaximalFunction`, `TauCeti.multilinearCubeMaximalFunction_def`,
  `TauCeti.multilinearMaximalFunction_le_mul_cubeMaximal`,
  `TauCeti.multilinearCubeMaximalFunction_le_mul_maximal`: axis-aligned cube maximal operator on
  `EuclideanSpace ℝ (Fin d)` and two-sided pointwise comparability with
  `multilinearMaximalFunction`.
* `TauCeti.multilinearMaximalFunctionR`, `TauCeti.multilinearMaximalFunctionR_def`,
  `TauCeti.multilinearMaximalFunctionR_eq_rpow`,
  `TauCeti.measurable_multilinearMaximalFunctionR`,
  `TauCeti.aemeasurable_multilinearMaximalFunctionR`,
  `TauCeti.multilinearMaximalFunctionR_le_prod`,
  `TauCeti.multilinearMaximalFunctionR_mono_exp`,
  `TauCeti.multilinearMaximalFunction_le_multilinearMaximalFunctionR`: the $r$-variant
  $\mathbf{M}_r(\vec{f})$ and its measurability, power identity, and exponent monotonicity.
* `TauCeti.lintegral_radialDecay_prod_le_multilinearMaximalFunction`,
  `TauCeti.iSup_lintegral_euclideanRadialDecay_le_multilinearMaximalFunction`,
  `TauCeti.iSup_lintegral_piLp_radialDecay_le_multilinearMaximalFunction`,
  `TauCeti.radialDecay_const_lt_top`: radial-decay pointwise domination of multilinear convolution
  kernels by $\mathbf{M}(\vec{f})(x)$ on finite-dimensional real normed spaces and on
  `PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

/-! ### 1. Multi-Sublinear Hardy–Littlewood Maximal Operator -/

section MultilinearMaximal

variable {m : ℕ} {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- The **multi-sublinear Hardy–Littlewood maximal function** $\mathbf{M}(\vec{f})(x)$ of a tuple
`f : Fin m → X → F` with respect to `μ`: the supremum over all open balls containing `x` of the
product of the averages of `‖f j‖ₑ`. -/
noncomputable def multilinearMaximalFunction (μ : Measure X) (f : Fin m → X → F) (x : X) :
    ℝ≥0∞ :=
  ⨆ (y : X) (r : ℝ) (_ : x ∈ ball y r), ∏ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ

/-- Definitional unfolding of `TauCeti.multilinearMaximalFunction`. -/
theorem multilinearMaximalFunction_def (μ : Measure X) (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunction μ f x =
      ⨆ (y : X) (r : ℝ) (_ : x ∈ ball y r), ∏ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ := rfl

/-- The product of averages over a ball containing `x` is at most
`multilinearMaximalFunction μ f x`. -/
theorem prod_setLAverage_le_multilinearMaximalFunction (μ : Measure X) (f : Fin m → X → F)
    {x y : X} {r : ℝ} (hx : x ∈ ball y r) :
    ∏ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ ≤ multilinearMaximalFunction μ f x :=
  le_iSup₂_of_le y r (le_iSup (fun _ : x ∈ ball y r ↦ _) hx)

/-- A uniform bound on the product of averages over all balls containing `x` bounds
`multilinearMaximalFunction μ f x`. -/
theorem multilinearMaximalFunction_le {μ : Measure X} {f : Fin m → X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ y r, x ∈ ball y r → ∏ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ ≤ a) :
    multilinearMaximalFunction μ f x ≤ a :=
  iSup₂_le fun y r ↦ iSup_le (h y r)

/-- Characterization of strict lower bounds for `multilinearMaximalFunction`. -/
theorem lt_multilinearMaximalFunction_iff {μ : Measure X} {f : Fin m → X → F} {x : X}
    {t : ℝ≥0∞} :
    t < multilinearMaximalFunction μ f x ↔
      ∃ y r, x ∈ ball y r ∧ t < ∏ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ := by
  simp only [multilinearMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- Lower semicontinuity of `multilinearMaximalFunction μ f`. -/
theorem lowerSemicontinuous_multilinearMaximalFunction (μ : Measure X) (f : Fin m → X → F) :
    LowerSemicontinuous (multilinearMaximalFunction μ f) := by
  intro x t ht
  obtain ⟨y, r, hx, hlt⟩ := lt_multilinearMaximalFunction_iff.mp ht
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact hlt.trans_le (prod_setLAverage_le_multilinearMaximalFunction μ f hz)

/-- Borel measurability of `multilinearMaximalFunction μ f`. -/
@[fun_prop]
theorem measurable_multilinearMaximalFunction [OpensMeasurableSpace X] (μ : Measure X)
    (f : Fin m → X → F) : Measurable (multilinearMaximalFunction μ f) :=
  (lowerSemicontinuous_multilinearMaximalFunction μ f).measurable

/-- Almost-everywhere measurability of `multilinearMaximalFunction μ f`. -/
theorem aemeasurable_multilinearMaximalFunction [OpensMeasurableSpace X] (μ : Measure X)
    (f : Fin m → X → F) : AEMeasurable (multilinearMaximalFunction μ f) μ :=
  (measurable_multilinearMaximalFunction μ f).aemeasurable

/-- Almost-everywhere monotonicity of `multilinearMaximalFunction`. -/
theorem multilinearMaximalFunction_mono_ae {μ : Measure X} {f g : Fin m → X → F}
    (h : ∀ j, ∀ᵐ z ∂μ, ‖f j z‖ₑ ≤ ‖g j z‖ₑ) (x : X) :
    multilinearMaximalFunction μ f x ≤ multilinearMaximalFunction μ g x :=
  multilinearMaximalFunction_le fun _ _ hx ↦
    (Finset.prod_le_prod fun j _ ↦ laverage_mono_ae (ae_restrict_of_ae (h j))).trans
      (prod_setLAverage_le_multilinearMaximalFunction μ g hx)

/-- Positive homogeneity in each coordinate of `multilinearMaximalFunction`. -/
theorem multilinearMaximalFunction_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (μ : Measure X) (c : Fin m → 𝕜) (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunction μ (fun j z ↦ c j • f j z) x =
      (∏ j : Fin m, ‖c j‖ₑ) * multilinearMaximalFunction μ f x := by
  rw [multilinearMaximalFunction_def, multilinearMaximalFunction_def, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_congr fun r ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp_rw [eNorm_smul]; exact TauCeti.laverage_const_mul eNorm_ne_top (fun z ↦ ‖f j z‖ₑ)

/-- Pointwise bound $\mathbf{M}(\vec{f})(x) \le \prod_j \mathcal{M}(f_j)(x)$. -/
theorem multilinearMaximalFunction_le_prod_uncenteredMaximalFunction (μ : Measure X)
    (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunction μ f x ≤ ∏ j : Fin m, uncenteredMaximalFunction μ (f j) x :=
  multilinearMaximalFunction_le fun _ _ hx ↦
    Finset.prod_le_prod fun j _ ↦ setLAverage_le_uncenteredMaximalFunction μ (f j) hx

@[simp, grind =]
theorem multilinearMaximalFunction_one (μ : Measure X) (f : Fin 1 → X → F) (x : X) :
    multilinearMaximalFunction μ f x = uncenteredMaximalFunction μ (f 0) x :=
  le_antisymm
    (by simpa [Fin.prod_univ_one] using
      multilinearMaximalFunction_le_prod_uncenteredMaximalFunction μ f x)
    (uncenteredMaximalFunction_le fun _ _ hx ↦ by
      simpa [Fin.prod_univ_one] using prod_setLAverage_le_multilinearMaximalFunction μ f hx)

/-- Coordinatewise subadditivity of `multilinearMaximalFunction` in the `k`-th slot. -/
theorem multilinearMaximalFunction_update_add_le {G : Type*} [SeminormedAddCommGroup G]
    (μ : Measure X) (f : Fin m → X → G) (k : Fin m) {g₁ g₂ : X → G}
    (hg₁ : AEMeasurable (fun z ↦ ‖g₁ z‖ₑ) μ) (x : X) :
    multilinearMaximalFunction μ (Function.update f k (fun z ↦ g₁ z + g₂ z)) x ≤
      multilinearMaximalFunction μ (Function.update f k g₁) x +
        multilinearMaximalFunction μ (Function.update f k g₂) x := by
  classical
  refine multilinearMaximalFunction_le fun y r hx ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest : ∀ (h : X → G),
      ∏ j ∈ Finset.univ.erase k, ⨍⁻ z in ball y r, ‖Function.update f k h j z‖ₑ ∂μ =
        ∏ j ∈ Finset.univ.erase k, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ := fun h ↦
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hk_add :
      ⨍⁻ z in ball y r, ‖Function.update f k (fun z ↦ g₁ z + g₂ z) k z‖ₑ ∂μ ≤
        ⨍⁻ z in ball y r, ‖g₁ z‖ₑ ∂μ + ⨍⁻ z in ball y r, ‖g₂ z‖ₑ ∂μ := by
    rw [Function.update_self]
    refine (laverage_mono_ae (.of_forall fun z ↦ eNorm_add_le (g₁ z) (g₂ z))).trans_eq ?_
    rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, ← ENNReal.add_div,
      lintegral_add_left' hg₁.restrict]
  rw [hrest]
  calc (⨍⁻ z in ball y r, ‖Function.update f k (fun z ↦ g₁ z + g₂ z) k z‖ₑ ∂μ) *
        ∏ j ∈ Finset.univ.erase k, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ
    _ ≤ (⨍⁻ z in ball y r, ‖g₁ z‖ₑ ∂μ + ⨍⁻ z in ball y r, ‖g₂ z‖ₑ ∂μ) *
          ∏ j ∈ Finset.univ.erase k, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ := mul_le_mul_left hk_add _
    _ = (⨍⁻ z in ball y r, ‖g₁ z‖ₑ ∂μ) *
          (∏ j ∈ Finset.univ.erase k, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ) +
        (⨍⁻ z in ball y r, ‖g₂ z‖ₑ ∂μ) *
          (∏ j ∈ Finset.univ.erase k, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ) := add_mul _ _ _
    _ = (∏ j : Fin m, ⨍⁻ z in ball y r, ‖Function.update f k g₁ j z‖ₑ ∂μ) +
        (∏ j : Fin m, ⨍⁻ z in ball y r, ‖Function.update f k g₂ j z‖ₑ ∂μ) := by
        congr 1
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
            hrest]
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
            hrest]
    _ ≤ multilinearMaximalFunction μ (Function.update f k g₁) x +
        multilinearMaximalFunction μ (Function.update f k g₂) x :=
        add_le_add (prod_setLAverage_le_multilinearMaximalFunction μ _ hx)
          (prod_setLAverage_le_multilinearMaximalFunction μ _ hx)

omit [MeasurableSpace X] in
private lemma exists_monotone_dense_rat_ball_exhaustion {D : Set X} (hD : Dense D)
    {x y : X} {r : ℝ} (hx : x ∈ ball y r) :
    ∃ (c : ℕ → X) (q : ℕ → ℚ),
      (∀ k, c k ∈ D) ∧ (∀ k, (0 : ℚ) < q k) ∧
      (∀ k, x ∈ ball (c k) (q k : ℝ)) ∧ (∀ k, ball (c k) (q k : ℝ) ⊆ ball y r) ∧
      Monotone (fun k ↦ ball (c k) (q k : ℝ)) ∧ (⋃ k, ball (c k) (q k : ℝ)) = ball y r := by
  have hgap : 0 < r - dist x y := sub_pos.mpr (mem_ball.mp hx)
  let δ : ℕ → ℝ := fun k ↦ (r - dist x y) / (4 : ℝ) ^ (k + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos hgap (by positivity)
  have hδ_le : ∀ k, δ k ≤ (r - dist x y) / 16 := fun k ↦
    div_le_div_of_nonneg_left hgap.le (by norm_num) <| by
      simpa only [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_add_left 2 k)
  have hchoice : ∀ k : ℕ, ∃ c ∈ D, ∃ q : ℚ, (0 : ℚ) < q ∧
      dist c y < δ k ∧ r - 4 * δ k < (q : ℝ) ∧ (q : ℝ) < r - 3 * δ k := fun k ↦ by
    obtain ⟨c, hcB, hcD⟩ := Metric.dense_iff.mp hD y (δ k) (hδ_pos k)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - 4 * δ k < r - 3 * δ k by linarith [hδ_pos k])
    have hd : 0 ≤ dist x y := dist_nonneg
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith [hδ_le k, hgap, hq1]
    exact ⟨c, hcD, q, Rat.cast_pos.mp hq0, mem_ball.mp hcB, hq1, hq2⟩
  choose c hcD q hq_pos hcdist hq_lo hq_hi using hchoice
  have hsub : ∀ k, ball (c k) (q k : ℝ) ⊆ ball y r := fun k u hu ↦ mem_ball.mpr <| by
    linarith [dist_triangle u (c k) y, mem_ball.mp hu, hcdist k, hq_hi k, hδ_pos k]
  have hx_mem : ∀ k, x ∈ ball (c k) (q k : ℝ) := fun k ↦ mem_ball.mpr <| by
    have htri := dist_triangle x y (c k); rw [dist_comm y (c k)] at htri
    linarith [hcdist k, hδ_le k, hδ_pos k, hq_lo k]
  have hmono : Monotone fun k ↦ ball (c k) (q k : ℝ) :=
    monotone_nat_of_le_succ fun k u hu ↦ mem_ball.mpr <| by
      have hδ_step : δ k = 4 * δ (k + 1) := by dsimp [δ]; rw [pow_succ]; ring
      have htri1 := dist_triangle u (c k) (c (k + 1))
      have htri2 := dist_triangle (c k) y (c (k + 1)); rw [dist_comm y (c (k + 1))] at htri2
      linarith [mem_ball.mp hu, hcdist k, hcdist (k + 1), hq_hi k, hq_lo (k + 1), hδ_pos (k + 1)]
  refine ⟨c, q, hcD, hq_pos, hx_mem, hsub, hmono,
    Subset.antisymm (iUnion_subset hsub) fun u hu ↦ ?_⟩
  have hdu : 0 < r - dist u y := sub_pos.mpr (mem_ball.mp hu)
  have htend : Tendsto δ atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹)
      (by positivity) (by norm_num)).const_mul ((r - dist x y) / 16)
    rw [mul_zero] at ht
    exact ht.congr fun k ↦ by dsimp [δ]; rw [pow_add, inv_pow]; ring
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 ((r - dist u y) / 5) (by positivity)).exists
  refine mem_iUnion.mpr ⟨k, mem_ball.mpr ?_⟩
  have htri := dist_triangle u y (c k); rw [dist_comm y (c k)] at htri
  linarith [hcdist k, hq_lo k]

/-- Countable dense-center and positive-rational-radius characterization of
`multilinearMaximalFunction`. -/
theorem multilinearMaximalFunction_eq_iSup_dense_rat
    {μ : Measure X} {D : Set X} (hD : Dense D) (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunction μ f x =
      ⨆ (c : D) (q : ℚ) (_ : (0 : ℚ) < q) (_ : x ∈ ball (c : X) (q : ℝ)),
        ∏ j : Fin m, ⨍⁻ z in ball (c : X) (q : ℝ), ‖f j z‖ₑ ∂μ := by
  refine le_antisymm ?_
    (iSup_le fun c ↦ iSup_le fun q ↦ iSup_le fun _ ↦ iSup_le fun hx ↦
      prod_setLAverage_le_multilinearMaximalFunction μ f hx)
  refine multilinearMaximalFunction_le fun y r hx ↦ ?_
  obtain ⟨c, q, hcD, hq_pos, hx_mem, hsub, hmono, hunion⟩ :=
    exists_monotone_dense_rat_ball_exhaustion hD hx
  rcases eq_or_ne (μ (ball y r)) 0 with hB0 | hB0
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact le_iSup_of_le ⟨c 0, hcD 0⟩ (le_iSup_of_le (q 0) (le_iSup_of_le (hq_pos 0)
        (le_iSup_of_le (hx_mem 0) (by simp))))
    · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m))
        (by rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div])]
      exact zero_le
  rcases eq_or_ne (μ (ball y r)) ∞ with hBtop | hBtop
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact le_iSup_of_le ⟨c 0, hcD 0⟩ (le_iSup_of_le (q 0) (le_iSup_of_le (hq_pos 0)
        (le_iSup_of_le (hx_mem 0) (by simp))))
    · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m))
        (by rw [setLAverage_eq, hBtop, ENNReal.div_top])]
      exact zero_le
  have hmeas_tend : Tendsto (fun k ↦ μ (ball (c k) (q k : ℝ))) atTop (𝓝 (μ (ball y r))) := by
    rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
  have hint_tend : ∀ j : Fin m,
      Tendsto (fun k ↦ ∫⁻ z in ball (c k) (q k : ℝ), ‖f j z‖ₑ ∂μ) atTop
        (𝓝 (∫⁻ z in ball y r, ‖f j z‖ₑ ∂μ)) := fun j ↦ by
    rw [← hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact tendsto_atTop_iSup fun a b hab ↦ lintegral_mono_set (hmono hab)
  have havg_tend : ∀ j : Fin m,
      Tendsto (fun k ↦ ⨍⁻ z in ball (c k) (q k : ℝ), ‖f j z‖ₑ ∂μ) atTop
        (𝓝 (⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ)) := fun j ↦ by
    simp_rw [setLAverage_eq]
    exact ENNReal.Tendsto.div (hint_tend j) (.inr hB0) hmeas_tend (.inl hBtop)
  have hprod_le : ∀ k,
      ∏ j : Fin m, ⨍⁻ z in ball (c k) (q k : ℝ), ‖f j z‖ₑ ∂μ ≤
        ⨆ (c : D) (q : ℚ) (_ : (0 : ℚ) < q) (_ : x ∈ ball (c : X) (q : ℝ)),
          ∏ j : Fin m, ⨍⁻ z in ball (c : X) (q : ℝ), ‖f j z‖ₑ ∂μ := fun k ↦
    le_iSup_of_le ⟨c k, hcD k⟩
      (le_iSup_of_le (q k) (le_iSup_of_le (hq_pos k) (le_iSup_of_le (hx_mem k) le_rfl)))
  have hprod_tend :
      Tendsto (fun k ↦ ∏ j : Fin m, ⨍⁻ z in ball (c k) (q k : ℝ), ‖f j z‖ₑ ∂μ) atTop
        (𝓝 (∏ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ)) := by
    by_cases hzero : ∃ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀]
      exact tendsto_const_nhds.congr' (by
        filter_upwards with k
        have hle : ∫⁻ z in ball (c k) (q k : ℝ), ‖f j₀ z‖ₑ ∂μ = 0 := by
          have h0 : ∫⁻ z in ball y r, ‖f j₀ z‖ₑ ∂μ = 0 := by
            rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at hj₀
            exact hj₀.resolve_right hBtop
          exact le_antisymm ((lintegral_mono_set (hsub k)).trans_eq h0) zero_le
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by
          rw [setLAverage_eq, hle, ENNReal.zero_div]))
    · push Not at hzero
      have hne_zero : ∀ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ ≠ 0 := hzero
      clear hzero
      have hprod_aux : ∀ (s : Finset (Fin m)),
          Tendsto (fun k ↦ ∏ j ∈ s, ⨍⁻ z in ball (c k) (q k : ℝ), ‖f j z‖ₑ ∂μ) atTop
            (𝓝 (∏ j ∈ s, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ)) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact ENNReal.Tendsto.mul (havg_tend a) (.inl (hne_zero a)) ih
              (.inl (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne_zero j))
      exact hprod_aux Finset.univ
  exact le_of_tendsto hprod_tend (.of_forall hprod_le)

end MultilinearMaximal

/-! ### 2. Cube Multilinear Maximal Function and Ball–Cube Comparability -/

section CubeMaximal

variable {m d : ℕ} {F : Type*} [ENorm F]

/-- The cube-based multi-sublinear Hardy–Littlewood maximal operator on
`EuclideanSpace ℝ (Fin d)`: supremum over all open axis-aligned cubes `openEuclidCube y r`
containing `x` of the product of averages of `‖f j‖ₑ`. -/
noncomputable def multilinearCubeMaximalFunction (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin m → EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) (_ : x ∈ openEuclidCube y r),
    ∏ j : Fin m, ⨍⁻ z in openEuclidCube y r, ‖f j z‖ₑ ∂μ

/-- Definitional unfolding of `TauCeti.multilinearCubeMaximalFunction`. -/
theorem multilinearCubeMaximalFunction_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin m → EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    multilinearCubeMaximalFunction μ f x =
      ⨆ (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) (_ : x ∈ openEuclidCube y r),
        ∏ j : Fin m, ⨍⁻ z in openEuclidCube y r, ‖f j z‖ₑ ∂μ := rfl

/-- The product of cube averages over an open cube containing `x` is bounded by
`multilinearCubeMaximalFunction μ f x`. -/
theorem prod_setLAverage_cube_le_multilinearCubeMaximalFunction
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (f : Fin m → EuclideanSpace ℝ (Fin d) → F)
    {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hx : x ∈ openEuclidCube y r) :
    ∏ j : Fin m, ⨍⁻ z in openEuclidCube y r, ‖f j z‖ₑ ∂μ ≤
      multilinearCubeMaximalFunction μ f x :=
  le_iSup₂_of_le y r (le_iSup (fun _ : x ∈ openEuclidCube y r ↦ _) hx)

/-- Pointwise ball-to-cube comparison for the multilinear maximal operator on
`EuclideanSpace ℝ (Fin d)` equipped with additive Haar measure `μ`. -/
theorem multilinearMaximalFunction_le_mul_cubeMaximal (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [μ.IsAddHaarMeasure] (f : Fin m → EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    multilinearMaximalFunction μ f x ≤
      ENNReal.ofReal ((Real.sqrt d + 1) ^ d) ^ m * multilinearCubeMaximalFunction μ f x := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d + 1) ^ d)
  refine multilinearMaximalFunction_le fun y r hx ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hx
  have hsub : ball y r ⊆ openEuclidCube y r := ball_subset_openEuclidCube y r
  have hQsub : openEuclidCube y r ⊆ ball y ((Real.sqrt d + 1) * r) :=
    openEuclidCube_subset_ball y hr
  have hQfin : μ (openEuclidCube y r) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hQsub)
  have hc_pos : 0 < Real.sqrt d + 1 := by positivity
  have hvol_big : μ (ball y ((Real.sqrt d + 1) * r)) = C * μ (ball y r) := by
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [μ.addHaar_ball_of_pos y (mul_pos hc_pos hr), μ.addHaar_ball_of_pos y hr, hdim, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg hc_pos.le _), mul_assoc]
  have hrat : μ (openEuclidCube y r) / μ (ball y r) ≤ C := by
    calc μ (openEuclidCube y r) / μ (ball y r)
      _ ≤ μ (ball y ((Real.sqrt d + 1) * r)) / μ (ball y r) :=
          ENNReal.div_le_div_right (measure_mono hQsub) _
      _ = C := by
          rw [hvol_big, ENNReal.mul_div_cancel_right (measure_ball_pos μ y hr).ne'
            measure_ball_lt_top.ne]
  calc ∏ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ
    _ ≤ ∏ j : Fin m, (C * ⨍⁻ z in openEuclidCube y r, ‖f j z‖ₑ ∂μ) :=
        Finset.prod_le_prod fun j _ ↦
          (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub hQfin).trans
            (mul_le_mul_left hrat _)
    _ = C ^ m * ∏ j : Fin m, ⨍⁻ z in openEuclidCube y r, ‖f j z‖ₑ ∂μ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ C ^ m * multilinearCubeMaximalFunction μ f x :=
        mul_le_mul_right (prod_setLAverage_cube_le_multilinearCubeMaximalFunction μ f (hsub hx)) _

/-- Pointwise cube-to-ball comparison for the multilinear maximal operator on
`EuclideanSpace ℝ (Fin d)` equipped with additive Haar measure `μ`. -/
theorem multilinearCubeMaximalFunction_le_mul_maximal (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [μ.IsAddHaarMeasure] (f : Fin m → EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    multilinearCubeMaximalFunction μ f x ≤
      ENNReal.ofReal ((Real.sqrt d + 1) ^ d) ^ m * multilinearMaximalFunction μ f x := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d + 1) ^ d)
  rw [multilinearCubeMaximalFunction_def]
  refine iSup₂_le fun y r ↦ iSup_le fun hx ↦ ?_
  rcases le_or_gt r 0 with hr_le | hr
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hxB : x ∈ ball y 1 := by
        rw [mem_ball, dist_eq_norm, Subsingleton.elim (x - y) 0, norm_zero]; exact one_pos
      have hQeq : openEuclidCube y r = Set.univ := by
        ext z; simp [mem_openEuclidCube_iff]
      have hBeq : ball y 1 = Set.univ := by
        ext z; simp [mem_ball, dist_eq_norm, Subsingleton.elim (z - y) 0]
      have hC1 : C = 1 := by simp [C]
      rw [hC1, one_pow, one_mul, hQeq, ← hBeq]
      exact prod_setLAverage_le_multilinearMaximalFunction μ f hxB
    · exfalso
      have hi := (mem_openEuclidCube_iff.mp hx) ⟨0, hd_pos⟩
      linarith [abs_nonneg (x ⟨0, hd_pos⟩ - y ⟨0, hd_pos⟩)]
  · set R : ℝ := (Real.sqrt d + 1) * r
    have hc_pos : 0 < Real.sqrt d + 1 := by positivity
    have hR : 0 < R := mul_pos hc_pos hr
    have hsub : openEuclidCube y r ⊆ ball y R := openEuclidCube_subset_ball y hr
    have hBfin : μ (ball y R) ≠ ∞ := measure_ball_lt_top.ne
    have hvol_big : μ (ball y R) = C * μ (ball y r) := by
      have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
      rw [μ.addHaar_ball_of_pos y hR, μ.addHaar_ball_of_pos y hr, hdim, mul_pow,
        ENNReal.ofReal_mul (pow_nonneg hc_pos.le _), mul_assoc]
    have hrat : μ (ball y R) / μ (openEuclidCube y r) ≤ C := by
      calc μ (ball y R) / μ (openEuclidCube y r)
        _ ≤ μ (ball y R) / μ (ball y r) :=
            ENNReal.div_le_div_left (measure_mono (ball_subset_openEuclidCube y r)) _
        _ = C := by
            rw [hvol_big, ENNReal.mul_div_cancel_right (measure_ball_pos μ y hr).ne'
              measure_ball_lt_top.ne]
    calc ∏ j : Fin m, ⨍⁻ z in openEuclidCube y r, ‖f j z‖ₑ ∂μ
      _ ≤ ∏ j : Fin m, (C * ⨍⁻ z in ball y R, ‖f j z‖ₑ ∂μ) :=
          Finset.prod_le_prod fun j _ ↦
            (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub hBfin).trans
              (mul_le_mul_left hrat _)
      _ = C ^ m * ∏ j : Fin m, ⨍⁻ z in ball y R, ‖f j z‖ₑ ∂μ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ C ^ m * multilinearMaximalFunction μ f x :=
          mul_le_mul_right (prod_setLAverage_le_multilinearMaximalFunction μ f (hsub hx)) _

end CubeMaximal

/-! ### 3. The $r$-Variant $\mathbf{M}_r$ -/

section MultilinearMaximalR

variable {m : ℕ} {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- The $r$-variant of the multi-sublinear maximal function:
$\mathbf{M}_r(\vec{f})(x) := \mathbf{M}(|f_1|^r, \dots, |f_m|^r)(x)^{1/r}$. -/
noncomputable def multilinearMaximalFunctionR (μ : Measure X) (r : ℝ) (f : Fin m → X → F)
    (x : X) : ℝ≥0∞ :=
  multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ r) x ^ r⁻¹

/-- Definitional unfolding of `TauCeti.multilinearMaximalFunctionR`. -/
theorem multilinearMaximalFunctionR_def (μ : Measure X) (r : ℝ) (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunctionR μ r f x =
      multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ r) x ^ r⁻¹ := rfl

/-- Power-form identity $\mathbf{M}_r(\vec{f})(x) = \mathbf{M}(|f_1|^r, \dots, |f_m|^r)(x)^{1/r}$.
-/
theorem multilinearMaximalFunctionR_eq_rpow (μ : Measure X) (r : ℝ) (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunctionR μ r f x =
      multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ r) x ^ (1 / r) := by
  rw [multilinearMaximalFunctionR_def, one_div]

@[simp, grind =]
theorem multilinearMaximalFunctionR_one (μ : Measure X) (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunctionR μ 1 f x = multilinearMaximalFunction μ f x := by
  simp only [multilinearMaximalFunctionR_def, ENNReal.rpow_one, inv_one,
    multilinearMaximalFunction_def, eNorm_eq_self]

/-- Measurability of `multilinearMaximalFunctionR μ r f`. -/
@[fun_prop]
theorem measurable_multilinearMaximalFunctionR [OpensMeasurableSpace X] (μ : Measure X)
    (r : ℝ) (f : Fin m → X → F) : Measurable (multilinearMaximalFunctionR μ r f) :=
  (measurable_multilinearMaximalFunction μ _).pow_const _

/-- Almost-everywhere measurability of `multilinearMaximalFunctionR μ r f`. -/
theorem aemeasurable_multilinearMaximalFunctionR [OpensMeasurableSpace X] (μ : Measure X)
    (r : ℝ) (f : Fin m → X → F) : AEMeasurable (multilinearMaximalFunctionR μ r f) μ :=
  (measurable_multilinearMaximalFunctionR μ r f).aemeasurable

/-- Pointwise bound $\mathbf{M}_r(\vec{f})(x) \le \prod_j (\mathcal{M}(|f_j|^r)(x))^{1/r}$. -/
theorem multilinearMaximalFunctionR_le_prod (μ : Measure X) {r : ℝ} (hr : 0 < r)
    (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunctionR μ r f x ≤
      ∏ j : Fin m, uncenteredMaximalFunction μ (fun z ↦ ‖f j z‖ₑ ^ r) x ^ r⁻¹ := by
  rw [multilinearMaximalFunctionR_def, ENNReal.prod_rpow_of_nonneg (inv_nonneg.mpr hr.le)]
  exact ENNReal.rpow_le_rpow
    (multilinearMaximalFunction_le_prod_uncenteredMaximalFunction μ _ x) (inv_nonneg.mpr hr.le)

/-- Monotonicity of $\mathbf{M}_r(\vec{f})$ in $r$ (`0 < r ≤ s`). -/
theorem multilinearMaximalFunctionR_mono_exp (μ : Measure X) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunctionR μ r f x ≤ multilinearMaximalFunctionR μ s f x := by
  have hs : 0 < s := hr.trans_le hrs
  have hsr : 1 ≤ s / r := (one_le_div hr).mpr hrs
  rw [multilinearMaximalFunctionR_def, multilinearMaximalFunctionR_def]
  have hM : multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ r) x ^ (s / r) ≤
      multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ s) x := by
    rw [multilinearMaximalFunction_def, ENNReal.iSup_rpow_of_pos (by positivity)]
    refine iSup_le fun y ↦ ?_
    rw [ENNReal.iSup_rpow_of_pos (by positivity)]; refine iSup_le fun ρ ↦ ?_
    rw [ENNReal.iSup_rpow_of_pos (by positivity)]; refine iSup_le fun hx ↦ ?_
    rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine (Finset.prod_le_prod fun j _ ↦ ?_).trans
      (prod_setLAverage_le_multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ s) hx)
    simp only [eNorm_eq_self]
    exact (TauCeti.rpow_laverage_le_laverage_rpow hsr).trans_eq <|
      laverage_congr (.of_forall fun z ↦ by
        dsimp; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne'])
  calc multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ r) x ^ r⁻¹
    _ = (multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ r) x ^ (s / r)) ^ s⁻¹ := by
        rw [← ENNReal.rpow_mul]; congr 1; field_simp [hr.ne', hs.ne']
    _ ≤ multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ s) x ^ s⁻¹ :=
        ENNReal.rpow_le_rpow hM (inv_nonneg.mpr hs.le)

/-- For `1 ≤ r`, $\mathbf{M}(\vec{f})(x) \le \mathbf{M}_r(\vec{f})(x)$. -/
theorem multilinearMaximalFunction_le_multilinearMaximalFunctionR (μ : Measure X) {r : ℝ}
    (hr : 1 ≤ r) (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunction μ f x ≤ multilinearMaximalFunctionR μ r f x := by
  simpa only [multilinearMaximalFunctionR_one] using
    multilinearMaximalFunctionR_mono_exp μ zero_lt_one hr f x

end MultilinearMaximalR

/-! ### 4. Radial-Decay Pointwise Domination on Finite-Dimensional Real Normed Spaces -/

section PiTonelli

private lemma lintegral_pi_fin_prod {α : Type*} [MeasurableSpace α] {m : ℕ}
    (μ : Measure α) [SigmaFinite μ] (g : Fin m → α → ℝ≥0∞) (hg : ∀ j, AEMeasurable (g j) μ) :
    ∫⁻ y : Fin m → α, (∏ j : Fin m, g j (y j)) ∂(Measure.pi fun _ : Fin m ↦ μ) =
      ∏ j : Fin m, ∫⁻ z : α, g j z ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      have hcomp : (fun p : α × (Fin m → α) ↦
          ∏ j : Fin (m + 1),
            g j ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0).symm p j)) =
          fun p : α × (Fin m → α) ↦ g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
        ext ⟨z, y⟩; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
      rw [hcomp]
      have htail_meas : AEMeasurable (fun y : Fin m → α ↦ ∏ j : Fin m, g j.succ (y j))
          (Measure.pi fun _ : Fin m ↦ μ) :=
        Finset.aemeasurable_fun_prod _ fun j _ ↦
          (hg j.succ).comp_quasiMeasurePreserving
            (MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ : Fin m ↦ μ) j)
      rw [MeasureTheory.lintegral_prod_mul (hg 0) htail_meas,
        ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ), Fin.prod_univ_succ]

end PiTonelli

section RadialDecayDomination

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [ENorm F]

private lemma setLIntegral_pi_ball_prod_le {m : ℕ}
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : Fin m → E → F} (hf : ∀ j, AEMeasurable (fun z ↦ ‖f j z‖ₑ) μ)
    (x : E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Set.univ.pi (fun _ : Fin m ↦ ball x r),
        ∏ j : Fin m, ‖f j (y j)‖ₑ ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      ENNReal.ofReal (r ^ (m * finrank ℝ E : ℝ)) * μ (ball (0 : E) 1) ^ m *
        multilinearMaximalFunction μ f x := by
  set n := finrank ℝ E
  have hvol : μ (ball x r) = ENNReal.ofReal (r ^ n) * μ (ball (0 : E) 1) :=
    μ.addHaar_ball_of_pos x hr
  have hvol_fin : μ (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have hind : ∀ y : Fin m → E,
      (Set.univ.pi fun _ : Fin m ↦ ball x r).indicator (fun y ↦ ∏ j : Fin m, ‖f j (y j)‖ₑ) y =
        ∏ j : Fin m, (ball x r).indicator (fun z ↦ ‖f j z‖ₑ) (y j) := fun y ↦ by
    by_cases hy : y ∈ Set.univ.pi fun _ : Fin m ↦ ball x r
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun j _ ↦
        (Set.indicator_of_mem (hy j (Set.mem_univ j)) fun z ↦ ‖f j z‖ₑ).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy
      obtain ⟨j₀, hj₀⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball)]
  simp_rw [hind]
  rw [lintegral_pi_fin_prod μ _ fun j ↦ (hf j).indicator measurableSet_ball]
  have heq : ∀ j : Fin m,
      ∫⁻ z, (ball x r).indicator (fun z ↦ ‖f j z‖ₑ) z ∂μ =
        μ (ball x r) * ⨍⁻ z in ball x r, ‖f j z‖ₑ ∂μ := fun j ↦ by
    rw [lintegral_indicator measurableSet_ball, measure_mul_setLAverage _ hvol_fin]
  simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hvol, mul_pow, ← ENNReal.ofReal_pow (pow_nonneg hr.le _),
    ← pow_mul, mul_comm n m, ← Real.rpow_natCast, Nat.cast_mul]
  exact mul_le_mul_right
    (prod_setLAverage_le_multilinearMaximalFunction μ f (mem_ball_self hr)) _

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma radialDecay_dyadic_le {m n : ℕ} {L : ℝ} (hL_pos : 0 < L)
    (f : Fin m → E → F) (x : E) {κ : ℝ} (hκ : 0 < κ) (y : Fin m → E) :
    ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (⨆ j : Fin m, ‖x - y j‖) / κ) ^ (-L)) *
        ∏ j : Fin m, ‖f j (y j)‖ₑ ≤
      (Set.univ.pi fun _ : Fin m ↦ ball x κ).indicator
        (fun y ↦ ENNReal.ofReal (κ ^ (-(m * n : ℝ))) * ∏ j : Fin m, ‖f j (y j)‖ₑ) y +
      ∑' k : ℕ, ((Set.univ.pi fun _ : Fin m ↦ ball x ((2 : ℝ) ^ (k + 1) * κ)) \
        (Set.univ.pi fun _ : Fin m ↦ ball x ((2 : ℝ) ^ k * κ))).indicator (fun y ↦
          ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
            ∏ j : Fin m, ‖f j (y j)‖ₑ) y := by
  let R : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * κ
  let A0 : Set (Fin m → E) := Set.univ.pi fun _ ↦ ball x κ
  let A : ℕ → Set (Fin m → E) := fun k ↦
    (Set.univ.pi fun _ ↦ ball x (R (k + 1))) \ (Set.univ.pi fun _ ↦ ball x (R k))
  have hsup_nonneg : 0 ≤ ⨆ j : Fin m, ‖x - y j‖ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · exact le_ciSup_of_le (f := fun j : Fin m ↦ ‖x - y j‖)
        (Set.finite_range _).bddAbove ⟨0, hm_pos⟩ (norm_nonneg _)
  by_cases hy0 : y ∈ A0
  · refine le_trans ?_ le_self_add
    rw [Set.indicator_of_mem hy0]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : (1 + (⨆ j : Fin m, ‖x - y j‖) / κ) ^ (-L) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀
        (Real.one_le_rpow (by linarith [div_nonneg hsup_nonneg hκ.le]) hL_pos.le)
    exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hκ.le _)).trans_eq (mul_one _)
  · have hex_k : ∃ k : ℕ, ∀ j : Fin m, dist (y j) x < R (k + 1) := by
      obtain ⟨N, hN⟩ := exists_nat_gt ((⨆ j : Fin m, ‖x - y j‖) / κ)
      refine ⟨N, fun j ↦ (div_lt_iff₀ hκ).mp ?_⟩
      have hj_le : dist (y j) x ≤ ⨆ i : Fin m, ‖x - y i‖ := by
        rw [dist_comm, dist_eq_norm]
        exact le_ciSup (f := fun i : Fin m ↦ ‖x - y i‖) (Set.finite_range _).bddAbove j
      have hlt_pow : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
        have : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := by
          rw [pow_succ]; linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N]
        linarith
      exact (div_le_div_of_nonneg_right hj_le hκ.le).trans_lt (hN.trans hlt_pow)
    classical
    let k₀ := Nat.find hex_k
    have hk₀_mem : y ∈ Set.univ.pi fun _ ↦ ball x (R (k₀ + 1)) := fun j _ ↦ Nat.find_spec hex_k j
    have hk₀_not : y ∉ Set.univ.pi fun _ ↦ ball x (R k₀) := by
      cases h : k₀ with
      | zero => exact fun hmem ↦ hy0 (by simpa [A0, R, h] using hmem)
      | succ k' =>
          exact fun hmem ↦ Nat.find_min hex_k (by omega : k' < k₀) fun j ↦ hmem j (Set.mem_univ j)
    have hge_Rk : (2 : ℝ) ^ k₀ ≤ (⨆ j : Fin m, ‖x - y j‖) / κ := by
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, mem_ball, not_forall, not_lt]
        at hk₀_not
      obtain ⟨j₀, hj₀⟩ := hk₀_not
      rw [le_div_iff₀ hκ]
      have hj₀' : R k₀ ≤ ‖x - y j₀‖ := by rwa [← dist_eq_norm, dist_comm]
      exact hj₀'.trans (le_ciSup (f := fun j : Fin m ↦ ‖x - y j‖) (Set.finite_range _).bddAbove j₀)
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (le_tsum (f := fun k ↦ (A k).indicator (fun y ↦
      ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
        ∏ j : Fin m, ‖f j (y j)‖ₑ) y) k₀)
    rw [Set.indicator_of_mem (⟨hk₀_mem, hk₀_not⟩ : y ∈ A k₀)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hL_pos.le))
      (Real.rpow_nonneg hκ.le _)

/-- **Radial-decay pointwise domination by the multilinear maximal function** ($\ell^\infty$ form):
on a finite-dimensional real normed space `E` of dimension `n` with additive Haar measure `μ`, for
any `m ≥ 0` and `L > m * n`, there is an explicit finite constant depending only on `L, m, n, μ`
bounding the multilinear radial-decay integral pointwise by `multilinearMaximalFunction μ f x`. -/
theorem lintegral_radialDecay_prod_le_multilinearMaximalFunction {m : ℕ}
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {L : ℝ} (hL : (m * finrank ℝ E : ℝ) < L)
    {f : Fin m → E → F} (hf : ∀ j, AEMeasurable (fun z ↦ ‖f j z‖ₑ) μ)
    (x : E) {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ y : Fin m → E,
        ENNReal.ofReal (κ ^ (-(m * finrank ℝ E : ℝ)) *
          (1 + (⨆ j : Fin m, ‖x - y j‖) / κ) ^ (-L)) *
        ∏ j : Fin m, ‖f j (y j)‖ₑ ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      μ (ball (0 : E) 1) ^ m *
        (1 + ∑' k : ℕ, ENNReal.ofReal
          ((2 : ℝ) ^ (((k + 1 : ℕ) * m * finrank ℝ E : ℕ) : ℝ) *
            (1 + (2 : ℝ) ^ k) ^ (-L))) *
        multilinearMaximalFunction μ f x := by
  set n := finrank ℝ E
  set ν := Measure.pi fun _ : Fin m ↦ μ
  have hL_pos : 0 < L := lt_of_le_of_lt (by positivity) hL
  let R : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * κ
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by dsimp [R]; positivity
  let A0 : Set (Fin m → E) := Set.univ.pi fun _ ↦ ball x κ
  let A : ℕ → Set (Fin m → E) := fun k ↦
    (Set.univ.pi fun _ ↦ ball x (R (k + 1))) \ (Set.univ.pi fun _ ↦ ball x (R k))
  have hpt : ∀ y : Fin m → E,
      ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (⨆ j : Fin m, ‖x - y j‖) / κ) ^ (-L)) *
          ∏ j : Fin m, ‖f j (y j)‖ₑ ≤
        A0.indicator (fun y ↦ ENNReal.ofReal (κ ^ (-(m * n : ℝ))) * ∏ j : Fin m, ‖f j (y j)‖ₑ) y +
        ∑' k : ℕ, (A k).indicator (fun y ↦
          ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
            ∏ j : Fin m, ‖f j (y j)‖ₑ) y := radialDecay_dyadic_le hL_pos f x hκ
  have hbox_le : ∀ k : ℕ,
      ∫⁻ y in Set.univ.pi (fun _ : Fin m ↦ ball x (R k)),
          ∏ j : Fin m, ‖f j (y j)‖ₑ ∂ν ≤
        ENNReal.ofReal (R k ^ (m * n : ℝ)) * μ (ball (0 : E) 1) ^ m *
          multilinearMaximalFunction μ f x := fun k ↦
    setLIntegral_pi_ball_prod_le μ hf x (hR_pos k)
  have hmeas_A0 : MeasurableSet A0 := MeasurableSet.univ_pi fun _ ↦ measurableSet_ball
  have hmeas_A : ∀ k, MeasurableSet (A k) := fun k ↦
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball).diff
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball)
  have hprod_meas : AEMeasurable (fun y : Fin m → E ↦ ∏ j : Fin m, ‖f j (y j)‖ₑ) ν :=
    Finset.aemeasurable_fun_prod _ fun j _ ↦
      (hf j).comp_quasiMeasurePreserving
        (MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ : Fin m ↦ μ) j)
  have hA0_int :
      ∫⁻ y, A0.indicator
          (fun y ↦ ENNReal.ofReal (κ ^ (-(m * n : ℝ))) * ∏ j : Fin m, ‖f j (y j)‖ₑ) y ∂ν ≤
        μ (ball (0 : E) 1) ^ m * multilinearMaximalFunction μ f x := by
    rw [lintegral_indicator hmeas_A0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (setLIntegral_pi_ball_prod_le μ hf x hκ) _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hκ.le _),
      ← Real.rpow_add hκ, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hAk_int : ∀ k : ℕ,
      ∫⁻ y, (A k).indicator
          (fun y ↦ ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
            ∏ j : Fin m, ‖f j (y j)‖ₑ) y ∂ν ≤
        μ (ball (0 : E) 1) ^ m *
          ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
          multilinearMaximalFunction μ f x := fun k ↦ by
    rw [lintegral_indicator (hmeas_A k), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right
      ((lintegral_mono_set sdiff_subset).trans (hbox_le (k + 1))) _).trans_eq ?_
    have hRpow : R (k + 1) ^ (m * n : ℝ) =
        (2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * κ ^ (m * n : ℝ) := by
      dsimp [R]; rw [Real.mul_rpow (by positivity) hκ.le, ← Real.rpow_natCast (2 : ℝ) (k + 1),
        ← Real.rpow_mul zero_le_two]; congr 2; push_cast; ring
    have hreal_eq :
        ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
          ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * κ ^ (m * n : ℝ)) =
        ENNReal.ofReal
          ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-L)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      rw [show κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L) *
            ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * κ ^ (m * n : ℝ)) =
          (κ ^ (-(m * n : ℝ)) * κ ^ (m * n : ℝ)) *
            ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-L)) by ring,
        ← Real.rpow_add hκ, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hRpow, show ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * κ ^ (m * n : ℝ)) *
            μ (ball (0 : E) 1) ^ m * multilinearMaximalFunction μ f x) =
        μ (ball (0 : E) 1) ^ m *
          (ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
            ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * κ ^ (m * n : ℝ))) *
          multilinearMaximalFunction μ f x by ring, hreal_eq]
  have hf0_meas :
      AEMeasurable (A0.indicator (fun y ↦
        ENNReal.ofReal (κ ^ (-(m * n : ℝ))) * ∏ j : Fin m, ‖f j (y j)‖ₑ)) ν :=
    (aemeasurable_const.mul hprod_meas).indicator hmeas_A0
  have hfk_meas : ∀ k,
      AEMeasurable ((A k).indicator (fun y ↦
        ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
          ∏ j : Fin m, ‖f j (y j)‖ₑ)) ν := fun k ↦
    (aemeasurable_const.mul hprod_meas).indicator (hmeas_A k)
  calc ∫⁻ y : Fin m → E,
        ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (⨆ j : Fin m, ‖x - y j‖) / κ) ^ (-L)) *
          ∏ j : Fin m, ‖f j (y j)‖ₑ ∂ν
    _ ≤ ∫⁻ y : Fin m → E,
          (A0.indicator (fun y ↦ ENNReal.ofReal (κ ^ (-(m * n : ℝ))) *
              ∏ j : Fin m, ‖f j (y j)‖ₑ) y +
            ∑' k : ℕ, (A k).indicator (fun y ↦
              ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
                ∏ j : Fin m, ‖f j (y j)‖ₑ) y) ∂ν := lintegral_mono hpt
    _ = ∫⁻ y, A0.indicator (fun y ↦ ENNReal.ofReal (κ ^ (-(m * n : ℝ))) *
            ∏ j : Fin m, ‖f j (y j)‖ₑ) y ∂ν +
          ∑' k : ℕ, ∫⁻ y, (A k).indicator (fun y ↦
            ENNReal.ofReal (κ ^ (-(m * n : ℝ)) * (1 + (2 : ℝ) ^ k) ^ (-L)) *
              ∏ j : Fin m, ‖f j (y j)‖ₑ) y ∂ν := by
        rw [lintegral_add_left' hf0_meas, lintegral_tsum hfk_meas]
    _ ≤ μ (ball (0 : E) 1) ^ m * multilinearMaximalFunction μ f x +
          ∑' k : ℕ, (μ (ball (0 : E) 1) ^ m *
            ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) *
              (1 + (2 : ℝ) ^ k) ^ (-L)) *
            multilinearMaximalFunction μ f x) := add_le_add hA0_int (tsum_le_tsum hAk_int)
    _ = μ (ball (0 : E) 1) ^ m *
          (1 + ∑' k : ℕ, ENNReal.ofReal
            ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-L))) *
          multilinearMaximalFunction μ f x := by
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]; ring

/-- **Euclidean radial-decay supremum domination**: for `L > m * finrank ℝ E`, the supremum over
`κ > 0` of the Euclidean radial-decay integral
`∫ κ^{-mn} (1 + √(∑_j ‖x - y_j‖²) / κ)^{-L} ∏_j ‖f_j(y_j)‖ₑ d y` is bounded by the same explicit
constant times `multilinearMaximalFunction μ f x`. -/
theorem iSup_lintegral_euclideanRadialDecay_le_multilinearMaximalFunction {m : ℕ}
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {L : ℝ} (hL : (m * finrank ℝ E : ℝ) < L)
    {f : Fin m → E → F} (hf : ∀ j, AEMeasurable (fun z ↦ ‖f j z‖ₑ) μ) (x : E) :
    (⨆ (κ : ℝ) (_ : 0 < κ),
      ∫⁻ y : Fin m → E,
        ENNReal.ofReal (κ ^ (-(m * finrank ℝ E : ℝ)) *
          (1 + Real.sqrt (∑ j : Fin m, ‖x - y j‖ ^ 2) / κ) ^ (-L)) *
        ∏ j : Fin m, ‖f j (y j)‖ₑ ∂(Measure.pi fun _ : Fin m ↦ μ)) ≤
      μ (ball (0 : E) 1) ^ m *
        (1 + ∑' k : ℕ, ENNReal.ofReal
          ((2 : ℝ) ^ (((k + 1 : ℕ) * m * finrank ℝ E : ℕ) : ℝ) *
            (1 + (2 : ℝ) ^ k) ^ (-L))) *
        multilinearMaximalFunction μ f x := by
  have hL_pos : 0 < L := lt_of_le_of_lt (by positivity) hL
  refine iSup₂_le fun κ hκ ↦ (lintegral_mono fun y ↦ ?_).trans
    (lintegral_radialDecay_prod_le_multilinearMaximalFunction μ hL hf x hκ)
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hsup_le_sqrt : (⨆ j : Fin m, ‖x - y j‖) ≤ Real.sqrt (∑ j : Fin m, ‖x - y j‖ ^ 2) := by
    rcases Nat.eq_zero_or_pos m with rfl | _
    · simp
    · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp ‹_›
      refine ciSup_le fun j ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun i : Fin m ↦ ‖x - y i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hsup_nonneg : 0 ≤ ⨆ j : Fin m, ‖x - y j‖ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · exact le_ciSup_of_le (f := fun j : Fin m ↦ ‖x - y j‖)
        (Set.finite_range _).bddAbove ⟨0, hm_pos⟩ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith [div_nonneg hsup_nonneg hκ.le])
      (by linarith [div_le_div_of_nonneg_right hsup_le_sqrt hκ.le]) (neg_nonpos.mpr hL_pos.le))
    (Real.rpow_nonneg hκ.le _)

omit [BorelSpace E] in
/-- The radial-decay constant in `lintegral_radialDecay_prod_le_multilinearMaximalFunction` is
finite whenever `L > m * finrank ℝ E`. -/
theorem radialDecay_const_lt_top {m : ℕ} (μ : Measure E) [μ.IsAddHaarMeasure]
    {L : ℝ} (hL : (m * finrank ℝ E : ℝ) < L) :
    μ (ball (0 : E) 1) ^ m *
      (1 + ∑' k : ℕ, ENNReal.ofReal
        ((2 : ℝ) ^ (((k + 1 : ℕ) * m * finrank ℝ E : ℕ) : ℝ) *
          (1 + (2 : ℝ) ^ k) ^ (-L))) < ∞ := by
  set n := finrank ℝ E
  have hL_pos : 0 < L := lt_of_le_of_lt (by positivity) hL
  refine ENNReal.mul_lt_top (ENNReal.pow_lt_top measure_ball_lt_top) ?_
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩
  let r : ℝ := (2 : ℝ) ^ ((m * n : ℝ) - L)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hL)
  have hterm_le : ∀ k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-L)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m * n : ℝ) * r ^ k) := fun k ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow1 : (1 + (2 : ℝ) ^ k) ^ (-L) ≤ ((2 : ℝ) ^ k) ^ (-L) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hL_pos.le)
    calc (2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-L)
      _ ≤ (2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * ((2 : ℝ) ^ k) ^ (-L) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = (2 : ℝ) ^ (m * n : ℝ) * r ^ k := by
          dsimp [r]
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ _) k,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
          congr 1; push_cast; ring
  have hsum_le :
      (∑' k : ℕ, ENNReal.ofReal
        ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-L))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (m * n : ℝ)) * (∑' k : ℕ, ENNReal.ofReal r ^ k) := by
    refine (tsum_le_tsum hterm_le).trans_eq ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k ↦ by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr_nonneg]
  refine hsum_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr hr_lt))

end RadialDecayDomination

section PiLpEuclideanSpecialization

private lemma volume_preserving_toLp_piLp_fin (m n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → EuclideanSpace ℝ (Fin n)))
      (Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (volume : Measure (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))) := by
  induction m with
  | zero =>
      let e0 : PiLp 2 (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (Fin 0) :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp
          norm_map' := fun x ↦ by simp [Subsingleton.elim x 0] }
      have hvol0 : (volume : Measure (PiLp 2 (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n)))) =
          Measure.dirac 0 := by
        rw [← e0.symm.measurePreserving.map_eq, volume_euclideanSpace_eq_dirac,
          Measure.map_dirac' e0.symm.continuous.measurable 0]; rfl
      refine ⟨(MeasurableEquiv.toLp 2 _).measurable, ?_⟩
      rw [hvol0, show (Measure.pi fun _ : Fin 0 ↦ (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
          Measure.dirac Fin.elim0 from Measure.pi_of_empty _ Fin.elim0,
        Measure.map_dirac' (MeasurableEquiv.toLp 2 _).measurable Fin.elim0]
      exact congrArg Measure.dirac (Subsingleton.elim _ _)
  | succ m ih =>
      let E := EuclideanSpace ℝ (Fin n)
      let eSplit : PiLp 2 (fun _ : Fin (m + 1) ↦ E) ≃ₗᵢ[ℝ]
          WithLp 2 (E × PiLp 2 (fun _ : Fin m ↦ E)) :=
        { toFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin m ↦ x j.succ)
          invFun := fun p ↦ WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 fun j ↦ (WithLp.ofLp p).2 j)
          left_inv := fun x ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p ↦ by apply WithLp.ofLp_injective; ext <;> simp
          map_add' := fun x y ↦ by apply WithLp.ofLp_injective; ext <;> simp
          map_smul' := fun c x ↦ by apply WithLp.ofLp_injective; ext <;> simp
          norm_map' := fun x ↦ by
            change ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin m ↦ x j.succ)‖ = ‖x‖
            rw [WithLp.prod_norm_eq_of_L2]
            change Real.sqrt (‖x 0‖ ^ 2 + ‖WithLp.toLp 2 fun j : Fin m ↦ x j.succ‖ ^ 2) = ‖x‖
            rw [PiLp.norm_eq_of_L2 (WithLp.toLp 2 fun j : Fin m ↦ x j.succ),
              PiLp.norm_eq_of_L2 x, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Fin.sum_univ_succ] }
      have hcomp : MeasurePreserving
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0).symm ∘
            (Prod.map id (MeasurableEquiv.toLp 2 (Fin m → E)).symm) ∘
            (MeasurableEquiv.toLp 2 (E × PiLp 2 (fun _ : Fin m ↦ E))).symm ∘ eSplit)
          (volume : Measure (PiLp 2 (fun _ : Fin (m + 1) ↦ E)))
          (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure E)) :=
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure E))
          0).symm.comp <| ((MeasurePreserving.id _).prod ih.symm).comp <|
          (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E _).comp
            eSplit.measurePreserving
      have hsymm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 1) → E)).symm
          (volume : Measure (PiLp 2 (fun _ : Fin (m + 1) ↦ E)))
          (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure E)) := by
        convert hcomp using 1
        ext x i
        refine Fin.cases ?_ ?_ i
        · simp [eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · intro j; simp [eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact hsymm.symm

/-- **Euclidean $(\mathbb{R}^n)^m$ radial-decay supremum domination**: on
`PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))` equipped with its canonical Lebesgue `volume`,
for `L > m * n`,
$$\sup_{\kappa > 0} \int_{(\mathbb{R}^n)^m} \kappa^{-mn}
    (1 + \|(x - y_1, \dots, x - y_m)\| / \kappa)^{-L} \prod_{j=1}^m \|f_j(y_j)\|_e \, d\vec{y}
  \le C_{L,m,n} \, \mathbf{M}(\vec{f})(x).$$ -/
theorem iSup_lintegral_piLp_radialDecay_le_multilinearMaximalFunction {m n : ℕ}
    {F : Type*} [ENorm F] {L : ℝ} (hL : (m * n : ℝ) < L)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → F}
    (hf : ∀ j, AEMeasurable (fun z ↦ ‖f j z‖ₑ) (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    (⨆ (κ : ℝ) (_ : 0 < κ),
      ∫⁻ y : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)),
        ENNReal.ofReal (κ ^ (-(m * n : ℝ)) *
          (1 + ‖WithLp.toLp 2 (fun _ : Fin m ↦ x) - y‖ / κ) ^ (-L)) *
        ∏ j : Fin m, ‖f j (y j)‖ₑ ∂volume) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) ^ m *
        (1 + ∑' k : ℕ, ENNReal.ofReal
          ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) *
            (1 + (2 : ℝ) ^ k) ^ (-L))) *
        multilinearMaximalFunction volume f x := by
  have hmp := volume_preserving_toLp_piLp_fin m n
  have hL' : (m * finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < L := by
    simpa [finrank_euclideanSpace_fin] using hL
  have hbound := iSup_lintegral_euclideanRadialDecay_le_multilinearMaximalFunction
    (volume : Measure (EuclideanSpace ℝ (Fin n))) hL' hf x
  simp only [finrank_euclideanSpace_fin] at hbound
  refine iSup₂_le fun κ hκ ↦ ?_
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have heq :
      (∫⁻ y : Fin m → EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (κ ^ (-(m * n : ℝ)) *
          (1 + ‖WithLp.toLp 2 (fun _ : Fin m ↦ x) -
            (MeasurableEquiv.toLp 2 (Fin m → EuclideanSpace ℝ (Fin n)) y)‖ / κ) ^ (-L)) *
        ∏ j : Fin m, ‖f j ((MeasurableEquiv.toLp 2 (Fin m → EuclideanSpace ℝ (Fin n)) y) j)‖ₑ
        ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin n))))) =
      ∫⁻ y : Fin m → EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (κ ^ (-(m * n : ℝ)) *
          (1 + Real.sqrt (∑ j : Fin m, ‖x - y j‖ ^ 2) / κ) ^ (-L)) *
        ∏ j : Fin m, ‖f j (y j)‖ₑ
        ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    refine lintegral_congr fun y ↦ ?_
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin m ↦ x) - WithLp.toLp 2 y‖ =
        Real.sqrt (∑ j : Fin m, ‖x - y j‖ ^ 2) := by
      rw [PiLp.norm_eq_of_L2]; simp
    simp [hnorm]
  exact heq.trans_le ((le_iSup₂_of_le κ hκ le_rfl).trans hbound)

end PiLpEuclideanSpecialization

end TauCeti

end
