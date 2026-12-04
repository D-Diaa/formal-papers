module

public import PaperLib.Probability.VariationalSPDE.CylindricalNoise
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Probability.ParabolicSPDE.BesselKernel
import Mathlib.Analysis.PSeries

/-!
# Cylindrical Wiener Space and Hilbert–Schmidt Noise

This module develops (under standard Lean axioms) the weighted $\ell^2$ Hilbert–Schmidt auxiliary
space, continuous cylindrical Wiener process carrier, and series-expanded cylindrical noise
coefficients with Hilbert–Schmidt growth bounds for stochastic partial differential equations:

1. **Weighted $\ell^2$ Hilbert–Schmidt auxiliary space $\mathfrak{A}_0$**: equips the canonical
   Hilbert sequence space $\ell^2(\mathbb{N}; \mathbb{R}) = \mathrm{lp}\;(\lambda \_ : \mathbb{N},
   \mathbb{R})\;2$ with the polynomial weight $w_k = (k + 1)^{-1}$ (`cylindricalAuxWeight`),
   constructing the injective contractive Hilbert–Schmidt diagonal operator
   `cylindricalWeightedEmbedding : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2` and proving
   square-summability of its action on the canonical orthonormal basis (`lp.single 2 k 1`).
2. **Cylindrical Wiener process carrier**: bundles an $\mathbb{N}$-indexed family of pathwise
   continuous scalar Wiener processes satisfying `IsCylindricalPreBrownian` into
   `ProbabilityTheory.CylindricalWienerProcess`, defines its weighted auxiliary sequence
   `CylindricalWienerProcess.auxSeries`, and proves the exact second-moment identity
   $\mathbb{E}[\sum_{k=0}^\infty (w_k W_k(t))^2] = t \sum_{k=0}^\infty w_k^2 < \infty$ and
   $P$-almost sure summability at every time $t \ge 0$.
3. **Cylindrical noise series and Hilbert–Schmidt growth conditions**: defines
   `ProbabilityTheory.CylindricalNoiseSeries` for mode expansions $\sum_k c_k \phi_k(x, \rho, m)$
   with antitone null amplitudes, its pointwise Hilbert–Schmidt density
   `CylindricalNoiseSeries.hilbertSchmidtDensity`, and the compact-support and global-energy
   growth predicates `CylindricalNoiseSeries.HasCompactSupportGrowth` and
   `CylindricalNoiseSeries.HasGlobalEnergyGrowth` with square-summability guards.
4. **Unconditional positive and negative witnesses**: constructs a concrete nontrivial probability
   space carrying a `CylindricalWienerProcess` (`exists_cylindricalWienerProcess`), a nontrivial
   compactly supported single-mode `CylindricalNoiseSeries` satisfying `HasCompactSupportGrowth`
   (`exists_cylindricalNoiseSeries_singleMode`), a negative witness failing
   `HasGlobalEnergyGrowth` when density does not vanish at `ρ = 0`
   (`not_hasGlobalEnergyGrowth_of_nonvanishing_at_zero`), and a sharpness witness showing that the
   unweighted identity map on $\ell^2(\mathbb{N}; \mathbb{R})$ fails the Hilbert–Schmidt
   summability condition (`not_summable_unweighted_basis_sq`).

## Main declarations

* `ProbabilityTheory.cylindricalAuxWeight`, `ProbabilityTheory.cylindricalAuxWeight_def`,
  `ProbabilityTheory.cylindricalAuxWeight_apply`, `ProbabilityTheory.cylindricalAuxWeight_pos`,
  `ProbabilityTheory.cylindricalAuxWeight_le_one`,
  `ProbabilityTheory.summable_cylindricalAuxWeight_sq`: auxiliary Hilbert–Schmidt sequence weights.
* `ProbabilityTheory.cylindricalWeightedEmbedding`,
  `ProbabilityTheory.cylindricalWeightedEmbedding_coe`,
  `ProbabilityTheory.cylindricalWeightedEmbedding_apply`,
  `ProbabilityTheory.norm_cylindricalWeightedEmbedding_apply_le`,
  `ProbabilityTheory.cylindricalWeightedEmbedding_injective`,
  `ProbabilityTheory.summable_norm_sq_cylindricalWeightedEmbedding_basis`: weighted Hilbert–Schmidt
  embedding on $\ell^2(\mathbb{N}; \mathbb{R})$.
* `ProbabilityTheory.CylindricalWienerProcess`, `ProbabilityTheory.CylindricalWienerProcess.ext`,
  `ProbabilityTheory.CylindricalWienerProcess.ext_iff`,
  `ProbabilityTheory.CylindricalWienerProcess.auxSeries`,
  `ProbabilityTheory.CylindricalWienerProcess.auxSeries_def`,
  `ProbabilityTheory.CylindricalWienerProcess.auxSeries_apply`,
  `ProbabilityTheory.CylindricalWienerProcess.isProbabilityMeasure`,
  `ProbabilityTheory.CylindricalWienerProcess.lintegral_tsum_auxSeries_sq`,
  `ProbabilityTheory.CylindricalWienerProcess.lintegral_tsum_auxSeries_sq_lt_top`,
  `ProbabilityTheory.CylindricalWienerProcess.ae_summable_auxSeries_sq`: cylindrical Wiener
  process structure and $P$-a.s. $\ell^2$ membership of the weighted series.
* `ProbabilityTheory.CylindricalNoiseSeries`, `ProbabilityTheory.CylindricalNoiseSeries.ext`,
  `ProbabilityTheory.CylindricalNoiseSeries.ext_iff`,
  `ProbabilityTheory.CylindricalNoiseSeries.hilbertSchmidtDensity`,
  `ProbabilityTheory.CylindricalNoiseSeries.hilbertSchmidtDensity_def`,
  `ProbabilityTheory.CylindricalNoiseSeries.hilbertSchmidtDensity_apply`,
  `ProbabilityTheory.CylindricalNoiseSeries.hilbertSchmidtDensity_nonneg`,
  `ProbabilityTheory.CylindricalNoiseSeries.HasCompactSupportGrowth`,
  `ProbabilityTheory.CylindricalNoiseSeries.hasCompactSupportGrowth_def`,
  `ProbabilityTheory.CylindricalNoiseSeries.hasCompactSupportGrowth_iff`,
  `ProbabilityTheory.CylindricalNoiseSeries.HasCompactSupportGrowth.summable_sq`,
  `ProbabilityTheory.CylindricalNoiseSeries.HasGlobalEnergyGrowth`,
  `ProbabilityTheory.CylindricalNoiseSeries.hasGlobalEnergyGrowth_def`,
  `ProbabilityTheory.CylindricalNoiseSeries.hasGlobalEnergyGrowth_iff`,
  `ProbabilityTheory.CylindricalNoiseSeries.HasGlobalEnergyGrowth.summable_sq`: cylindrical noise
  series and Hilbert–Schmidt growth bounds.
* `ProbabilityTheory.exists_cylindricalWienerProcess`,
  `ProbabilityTheory.exists_cylindricalNoiseSeries_singleMode`,
  `ProbabilityTheory.not_hasGlobalEnergyGrowth_of_nonvanishing_at_zero`,
  `ProbabilityTheory.not_summable_unweighted_basis_sq`: unconditional positive and negative
  witnesses.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Weighted $\ell^2$ Hilbert–Schmidt auxiliary space $\mathfrak{A}_0$ -/

/-- Auxiliary polynomial weight `w_k = 1 / (k + 1)` making the diagonal embedding on
`lp (fun _ : ℕ ↦ ℝ) 2` a Hilbert–Schmidt operator. -/
@[expose]
def cylindricalAuxWeight (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1)

/-- Definitional formula for `ProbabilityTheory.cylindricalAuxWeight`. -/
theorem cylindricalAuxWeight_def (k : ℕ) :
    cylindricalAuxWeight k = 1 / ((k : ℝ) + 1) := rfl

/-- Evaluation formula for `ProbabilityTheory.cylindricalAuxWeight`. -/
@[simp]
theorem cylindricalAuxWeight_apply (k : ℕ) :
    cylindricalAuxWeight k = 1 / ((k : ℝ) + 1) := rfl

/-- Every auxiliary Hilbert–Schmidt weight `cylindricalAuxWeight k` is strictly positive. -/
theorem cylindricalAuxWeight_pos (k : ℕ) : 0 < cylindricalAuxWeight k := by
  rw [cylindricalAuxWeight_def]
  positivity

/-- Every auxiliary Hilbert–Schmidt weight `cylindricalAuxWeight k` is nonnegative. -/
theorem cylindricalAuxWeight_nonneg (k : ℕ) : 0 ≤ cylindricalAuxWeight k :=
  (cylindricalAuxWeight_pos k).le

/-- Every auxiliary Hilbert–Schmidt weight `cylindricalAuxWeight k` is nonzero. -/
theorem cylindricalAuxWeight_ne_zero (k : ℕ) : cylindricalAuxWeight k ≠ 0 :=
  (cylindricalAuxWeight_pos k).ne'

/-- Every auxiliary Hilbert–Schmidt weight `cylindricalAuxWeight k` is bounded above by `1`. -/
theorem cylindricalAuxWeight_le_one (k : ℕ) : cylindricalAuxWeight k ≤ 1 := by
  rw [cylindricalAuxWeight_def, div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The squares of `cylindricalAuxWeight k` are summable over `k : ℕ`. -/
theorem summable_cylindricalAuxWeight_sq :
    Summable (fun k : ℕ ↦ cylindricalAuxWeight k ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hshift : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr hbase
  refine hshift.congr fun k ↦ ?_
  rw [cylindricalAuxWeight_def, Nat.cast_add, Nat.cast_one, div_pow, one_pow]

/-- The weighted Hilbert–Schmidt embedding
`cylindricalWeightedEmbedding : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2`
given coordinatewise by `(cylindricalWeightedEmbedding v) k = cylindricalAuxWeight k * v k`. -/
@[expose]
def cylindricalWeightedEmbedding :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun k ↦ cylindricalAuxWeight k * v k, by
        have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        refine memℓp_gen (((memℓp_gen_iff hp).mp (lp.memℓp v)).of_nonneg_of_le
          (fun _ ↦ by positivity) fun k ↦ ?_)
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cylindricalAuxWeight_nonneg k)]
        exact mul_le_of_le_one_left (abs_nonneg _) (cylindricalAuxWeight_le_one k)⟩
      map_add' := fun u v ↦ by
        ext k
        simp [mul_add]
        rfl
      map_smul' := fun c v ↦ by
        ext k
        simp [Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    1
    (fun v ↦ by
      rw [one_mul]
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine lp.norm_le_of_forall_sum_le hp (norm_nonneg v) fun s ↦ ?_
      calc ∑ i ∈ s, ‖cylindricalAuxWeight i * v i‖ ^ (2 : ℝ≥0∞).toReal
          ≤ ∑ i ∈ s, ‖v i‖ ^ (2 : ℝ≥0∞).toReal := by
            refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cylindricalAuxWeight_nonneg i)]
            exact mul_le_of_le_one_left (abs_nonneg _) (cylindricalAuxWeight_le_one i)
        _ ≤ ∑' i : ℕ, ‖v i‖ ^ (2 : ℝ≥0∞).toReal :=
            ((memℓp_gen_iff hp).mp (lp.memℓp v)).sum_le_tsum s (fun _ _ ↦ by positivity)
        _ = ‖v‖ ^ (2 : ℝ≥0∞).toReal := (lp.norm_rpow_eq_tsum hp v).symm)

/-- Coercion formula for `ProbabilityTheory.cylindricalWeightedEmbedding`. -/
theorem cylindricalWeightedEmbedding_coe (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    (cylindricalWeightedEmbedding v : ℕ → ℝ) = fun k ↦ cylindricalAuxWeight k * v k := rfl

/-- Coordinate evaluation of `ProbabilityTheory.cylindricalWeightedEmbedding`. -/
@[simp]
theorem cylindricalWeightedEmbedding_apply (v : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    cylindricalWeightedEmbedding v k = cylindricalAuxWeight k * v k := rfl

/-- `cylindricalWeightedEmbedding` is a norm contraction on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem norm_cylindricalWeightedEmbedding_apply_le (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖cylindricalWeightedEmbedding v‖ ≤ ‖v‖ := by
  have hnorm : ‖cylindricalWeightedEmbedding‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖cylindricalWeightedEmbedding v‖
      ≤ ‖cylindricalWeightedEmbedding‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- `cylindricalWeightedEmbedding` is injective on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem cylindricalWeightedEmbedding_injective :
    Function.Injective cylindricalWeightedEmbedding := by
  intro u v huv
  ext k
  have hk : cylindricalAuxWeight k * u k = cylindricalAuxWeight k * v k :=
    congrArg (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ w k) huv
  exact mul_left_cancel₀ (cylindricalAuxWeight_ne_zero k) hk

/-- Action of `cylindricalWeightedEmbedding` on a canonical basis vector `lp.single 2 k c`. -/
@[simp]
theorem cylindricalWeightedEmbedding_single (k : ℕ) (c : ℝ) :
    cylindricalWeightedEmbedding (lp.single 2 k c) =
      lp.single 2 k (cylindricalAuxWeight k * c) := by
  ext j
  by_cases hj : j = k <;> simp [hj]

/-- Norm of `cylindricalWeightedEmbedding` on the `k`-th unit basis vector `lp.single 2 k 1`. -/
theorem norm_cylindricalWeightedEmbedding_single_one (k : ℕ) :
    ‖cylindricalWeightedEmbedding (lp.single 2 k (1 : ℝ))‖ = cylindricalAuxWeight k := by
  rw [cylindricalWeightedEmbedding_single, mul_one, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    Real.norm_of_nonneg (cylindricalAuxWeight_nonneg k)]

/-- **Hilbert–Schmidt property of `cylindricalWeightedEmbedding`**: the squared norms of its
images on the canonical basis `(lp.single 2 k 1)_{k ∈ ℕ}` are summable. -/
theorem summable_norm_sq_cylindricalWeightedEmbedding_basis :
    Summable (fun k : ℕ ↦ ‖cylindricalWeightedEmbedding (lp.single 2 k (1 : ℝ))‖ ^ 2) := by
  simpa only [norm_cylindricalWeightedEmbedding_single_one] using summable_cylindricalAuxWeight_sq

/-! ### Cylindrical Wiener process carrier -/

/-- A continuous cylindrical Wiener process relative to `(ℱ, P)` (tagged with a nominal horizon
parameter `T : ℝ≥0`), realized by a countable family `coord : ℕ → ℝ≥0 → Ω → ℝ` of pathwise
continuous filtered pre-Brownian motions with jointly `ℱ s`-independent and pairwise independent
increments. -/
structure CylindricalWienerProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) : Type _ where
  /-- Coordinate scalar Wiener processes indexed by mode `k : ℕ`. -/
  coord : ℕ → ℝ≥0 → Ω → ℝ
  /-- Joint cylindrical filtered pre-Brownian property of the coordinate family. -/
  isCylindricalPreBrownian : IsCylindricalPreBrownian ℱ coord P
  /-- Pathwise continuity in time for every mode `k : ℕ` and sample point `ω : Ω`. -/
  continuous_coord : ∀ k ω, Continuous (fun t ↦ coord k t ω)

section CylindricalWienerProcessAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {T : ℝ≥0}

/-- Extensionality for `ProbabilityTheory.CylindricalWienerProcess`. -/
@[ext]
theorem CylindricalWienerProcess.ext {W₁ W₂ : CylindricalWienerProcess ℱ P T}
    (h : W₁.coord = W₂.coord) : W₁ = W₂ := by
  cases W₁; cases W₂; subst h; rfl

/-- The weighted auxiliary coordinate sequence `k ↦ cylindricalAuxWeight k * W.coord k t ω`
embedding the cylindrical Wiener process into $\mathfrak{A}_0$. -/
@[expose]
def CylindricalWienerProcess.auxSeries (W : CylindricalWienerProcess ℱ P T)
    (t : ℝ≥0) (ω : Ω) (k : ℕ) : ℝ :=
  cylindricalAuxWeight k * W.coord k t ω

/-- Definitional formula for `CylindricalWienerProcess.auxSeries`. -/
theorem CylindricalWienerProcess.auxSeries_def (W : CylindricalWienerProcess ℱ P T) :
    W.auxSeries = fun t ω k ↦ cylindricalAuxWeight k * W.coord k t ω := rfl

/-- Pointwise evaluation formula for `CylindricalWienerProcess.auxSeries`. -/
@[simp]
theorem CylindricalWienerProcess.auxSeries_apply (W : CylindricalWienerProcess ℱ P T)
    (t : ℝ≥0) (ω : Ω) (k : ℕ) :
    W.auxSeries t ω k = cylindricalAuxWeight k * W.coord k t ω := rfl

/-- Each coordinate of `W.auxSeries` is pathwise continuous in time. -/
theorem CylindricalWienerProcess.continuous_auxSeries (W : CylindricalWienerProcess ℱ P T)
    (ω : Ω) (k : ℕ) : Continuous (fun t ↦ W.auxSeries t ω k) :=
  continuous_const.mul (W.continuous_coord k ω)

/-- Each coordinate process `t ↦ W.auxSeries t · k` is adapted to `ℱ`. -/
theorem CylindricalWienerProcess.adapted_auxSeries (W : CylindricalWienerProcess ℱ P T) (k : ℕ) :
    Adapted ℱ (fun t ω ↦ W.auxSeries t ω k) := fun t ↦
  (W.isCylindricalPreBrownian.adapted k t).const_mul (cylindricalAuxWeight k)

/-- The underlying measure `P` of a `CylindricalWienerProcess` is a probability measure. -/
theorem CylindricalWienerProcess.isProbabilityMeasure (W : CylindricalWienerProcess ℱ P T) :
    IsProbabilityMeasure P :=
  W.isCylindricalPreBrownian.isProbabilityMeasure

private lemma lintegral_ofReal_coord_sq (W : CylindricalWienerProcess ℱ P T)
    (t : ℝ≥0) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((W.coord k t ω) ^ 2) ∂P = ENNReal.ofReal (t : ℝ) := by
  have : IsProbabilityMeasure P := W.isProbabilityMeasure
  have hk := W.isCylindricalPreBrownian.isPreBrownianReal k
  have ht0 : (0 : ℝ≥0) ≤ t := bot_le
  have hmem : MemLp (fun ω ↦ (W.coord k t ω - W.coord k 0 ω) • (1 : ℝ)) 2 P :=
    W.isCylindricalPreBrownian.memLp_smul_sub k ht0
      stronglyMeasurable_const (memLp_const (1 : ℝ))
  have hae0 : W.coord k 0 =ᵐ[P] 0 := hk.eval_zero_ae_eq_zero
  have hae_eq : (fun ω ↦ (W.coord k t ω) ^ 2) =ᵐ[P]
      fun ω ↦ ‖(W.coord k t ω - W.coord k 0 ω) • (1 : ℝ)‖ ^ 2 := by
    filter_upwards [hae0] with ω hω
    simp [hω, Real.norm_eq_abs, sq_abs]
  have hint : Integrable (fun ω ↦ (W.coord k t ω) ^ 2) P :=
    hmem.norm.integrable_sq.congr hae_eq.symm
  have hint_eq : ∫ ω, (W.coord k t ω) ^ 2 ∂P = (t : ℝ) := by
    rw [integral_congr_ae hae_eq,
      W.isCylindricalPreBrownian.integral_norm_sq_smul_sub k ht0
        stronglyMeasurable_const]
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), hint_eq]

private lemma lintegral_ofReal_auxSeries_sq (W : CylindricalWienerProcess ℱ P T)
    (t : ℝ≥0) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((W.auxSeries t ω k) ^ 2) ∂P =
      ENNReal.ofReal (cylindricalAuxWeight k ^ 2 * (t : ℝ)) := by
  have hpt (ω : Ω) : ENNReal.ofReal ((W.auxSeries t ω k) ^ 2) =
      ENNReal.ofReal (cylindricalAuxWeight k ^ 2) * ENNReal.ofReal ((W.coord k t ω) ^ 2) := by
    rw [CylindricalWienerProcess.auxSeries_apply, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_coord_sq W t k,
    ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- **Exact second moment in the auxiliary space $\mathfrak{A}_0$**: for every `t : ℝ≥0`,
`∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((W.auxSeries t ω k) ^ 2) ∂P` equals
`ENNReal.ofReal ((t : ℝ) * ∑' k : ℕ, cylindricalAuxWeight k ^ 2)`. -/
theorem CylindricalWienerProcess.lintegral_tsum_auxSeries_sq
    (W : CylindricalWienerProcess ℱ P T) (t : ℝ≥0) :
    ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((W.auxSeries t ω k) ^ 2) ∂P =
      ENNReal.ofReal ((t : ℝ) * ∑' k : ℕ, cylindricalAuxWeight k ^ 2) := by
  have hmeas : ∀ k : ℕ, Measurable (fun ω ↦ ENNReal.ofReal ((W.auxSeries t ω k) ^ 2)) := fun k ↦
    ENNReal.measurable_ofReal.comp
      (((W.isCylindricalPreBrownian.adapted k t).mono (ℱ.le t) le_rfl).const_mul _ |>.pow_const 2)
  rw [lintegral_tsum fun k ↦ (hmeas k).aemeasurable]
  simp_rw [lintegral_ofReal_auxSeries_sq W t]
  have hsum : Summable (fun k : ℕ ↦ cylindricalAuxWeight k ^ 2 * (t : ℝ)) :=
    summable_cylindricalAuxWeight_sq.mul_right (t : ℝ)
  have htsum_eq : (∑' k : ℕ, ENNReal.ofReal (cylindricalAuxWeight k ^ 2 * (t : ℝ))) =
      ENNReal.ofReal (∑' k : ℕ, cylindricalAuxWeight k ^ 2 * (t : ℝ)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
  rw [htsum_eq, (summable_cylindricalAuxWeight_sq.hasSum.mul_right (t : ℝ)).tsum_eq, mul_comm]

/-- **Finite second moment in the auxiliary space $\mathfrak{A}_0$**: for every `t : ℝ≥0`,
`∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((W.auxSeries t ω k) ^ 2) ∂P < ⊤`. -/
theorem CylindricalWienerProcess.lintegral_tsum_auxSeries_sq_lt_top
    (W : CylindricalWienerProcess ℱ P T) (t : ℝ≥0) :
    ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((W.auxSeries t ω k) ^ 2) ∂P < ⊤ := by
  rw [W.lintegral_tsum_auxSeries_sq t]
  exact ENNReal.ofReal_lt_top

/-- **Almost-sure $\ell^2$ membership of the weighted cylindrical Wiener series**: at every time
`t : ℝ≥0`, `P`-almost surely `Summable (fun k : ℕ ↦ (W.auxSeries t ω k) ^ 2)`. -/
theorem CylindricalWienerProcess.ae_summable_auxSeries_sq
    (W : CylindricalWienerProcess ℱ P T) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ (W.auxSeries t ω k) ^ 2) := by
  have hmeas : Measurable (fun ω ↦ ∑' k : ℕ, ENNReal.ofReal ((W.auxSeries t ω k) ^ 2)) :=
    Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp
      (((W.isCylindricalPreBrownian.adapted k t).mono (ℱ.le t) le_rfl).const_mul _ |>.pow_const 2)
  filter_upwards [ae_lt_top hmeas (W.lintegral_tsum_auxSeries_sq_lt_top t).ne] with ω hω
  let f : ℕ → ℝ≥0 := fun k ↦ ⟨(W.auxSeries t ω k) ^ 2, sq_nonneg _⟩
  have hne : (∑' k : ℕ, (f k : ℝ≥0∞)) ≠ ⊤ := by
    have heq : (fun k : ℕ ↦ (f k : ℝ≥0∞)) =
        fun k : ℕ ↦ ENNReal.ofReal ((W.auxSeries t ω k) ^ 2) :=
      funext fun k ↦ (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)).symm
    rw [heq]
    exact hω.ne
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)

end CylindricalWienerProcessAPI

/-! ### Cylindrical noise series and Hilbert–Schmidt growth conditions -/

/-- A series-expanded cylindrical noise coefficient $\Phi(x, \rho, m) = \sum_{k=0}^\infty c_k
\phi_k(x, \rho, m)$ with monotonically decaying null amplitudes `|c_k| ↓ 0` and jointly continuous
modes `(ρ, m) ↦ φ_k(x, ρ, m)`. -/
structure CylindricalNoiseSeries : Type where
  /-- Sequence of scalar mode amplitudes `c_k`. -/
  coeff : ℕ → ℝ
  /-- Spatial-state basis functions `φ_k(x, ρ, m)`. -/
  mode : ℕ → ℝ → ℝ → ℝ → ℝ
  /-- Monotone decay of absolute mode amplitudes `|c_k|`. -/
  antitone_abs_coeff : Antitone (fun k ↦ |coeff k|)
  /-- Convergence of `|c_k|` to `0` as `k → ∞`. -/
  tendsto_abs_coeff : Tendsto (fun k ↦ |coeff k|) atTop (𝓝 0)
  /-- Joint continuity of each mode `φ_k(x, ·, ·)` in `(ρ, m)` at every `x : ℝ`. -/
  continuous_mode : ∀ k x, Continuous (fun p : ℝ × ℝ ↦ mode k x p.1 p.2)

/-- Extensionality for `ProbabilityTheory.CylindricalNoiseSeries`. -/
@[ext]
theorem CylindricalNoiseSeries.ext {Φ₁ Φ₂ : CylindricalNoiseSeries}
    (hc : Φ₁.coeff = Φ₂.coeff) (hm : Φ₁.mode = Φ₂.mode) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; subst hc; subst hm; rfl

/-- The pointwise Hilbert–Schmidt density
`‖Φ(x, ρ, m)‖_{HS} = (∑' k, (c_k * φ_k(x, ρ, m)) ^ 2) ^ (1 / 2)` of a `CylindricalNoiseSeries`. -/
@[expose]
def CylindricalNoiseSeries.hilbertSchmidtDensity (Φ : CylindricalNoiseSeries)
    (x ρ m : ℝ) : ℝ :=
  Real.sqrt (∑' k : ℕ, (Φ.coeff k * Φ.mode k x ρ m) ^ 2)

/-- Definitional formula for `CylindricalNoiseSeries.hilbertSchmidtDensity`. -/
theorem CylindricalNoiseSeries.hilbertSchmidtDensity_def (Φ : CylindricalNoiseSeries) :
    Φ.hilbertSchmidtDensity =
      fun x ρ m ↦ Real.sqrt (∑' k : ℕ, (Φ.coeff k * Φ.mode k x ρ m) ^ 2) := rfl

/-- Pointwise evaluation formula for `CylindricalNoiseSeries.hilbertSchmidtDensity`. -/
theorem CylindricalNoiseSeries.hilbertSchmidtDensity_apply (Φ : CylindricalNoiseSeries)
    (x ρ m : ℝ) :
    Φ.hilbertSchmidtDensity x ρ m =
      Real.sqrt (∑' k : ℕ, (Φ.coeff k * Φ.mode k x ρ m) ^ 2) := rfl

/-- The pointwise Hilbert–Schmidt density is always nonnegative. -/
@[simp]
theorem CylindricalNoiseSeries.hilbertSchmidtDensity_nonneg (Φ : CylindricalNoiseSeries)
    (x ρ m : ℝ) : 0 ≤ Φ.hilbertSchmidtDensity x ρ m :=
  Real.sqrt_nonneg _

/-- Squared pointwise Hilbert–Schmidt density equals the $\ell^2$ sum of squared mode terms. -/
theorem CylindricalNoiseSeries.sq_hilbertSchmidtDensity (Φ : CylindricalNoiseSeries)
    (x ρ m : ℝ) :
    Φ.hilbertSchmidtDensity x ρ m ^ 2 = ∑' k : ℕ, (Φ.coeff k * Φ.mode k x ρ m) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- **Compact-support Hilbert–Schmidt growth condition**: there exist `0 < B₀` and a compact set
`K ⊆ ℝ` outside which every mode `φ_k(x, ρ, m)` vanishes, the mode sequence is square-summable
pointwise, `‖Φ(x, ρ, m)‖_{HS} ≤ B₀ * ρ * √(1 + (m / ρ)² + e(ρ))` for `ρ > 0`, and the density
vanishes at `ρ = 0`. -/
@[expose]
def CylindricalNoiseSeries.HasCompactSupportGrowth (Φ : CylindricalNoiseSeries)
    (e : ℝ → ℝ) (B₀ : ℝ) : Prop :=
  0 < B₀ ∧
    (∀ x ρ m, Summable (fun k : ℕ ↦ (Φ.mode k x ρ m) ^ 2)) ∧
    (∃ K : Set ℝ, IsCompact K ∧ ∀ k x ρ m, x ∉ K → Φ.mode k x ρ m = 0) ∧
    (∀ x ρ m, 0 < ρ →
      Φ.hilbertSchmidtDensity x ρ m ≤ B₀ * ρ * Real.sqrt (1 + (m / ρ) ^ 2 + e ρ)) ∧
    (∀ x m, Φ.hilbertSchmidtDensity x 0 m = 0)

/-- Definitional expansion of `CylindricalNoiseSeries.HasCompactSupportGrowth`. -/
theorem CylindricalNoiseSeries.hasCompactSupportGrowth_def (Φ : CylindricalNoiseSeries)
    (e : ℝ → ℝ) (B₀ : ℝ) :
    Φ.HasCompactSupportGrowth e B₀ =
      (0 < B₀ ∧
        (∀ x ρ m, Summable (fun k : ℕ ↦ (Φ.mode k x ρ m) ^ 2)) ∧
        (∃ K : Set ℝ, IsCompact K ∧ ∀ k x ρ m, x ∉ K → Φ.mode k x ρ m = 0) ∧
        (∀ x ρ m, 0 < ρ →
          Φ.hilbertSchmidtDensity x ρ m ≤ B₀ * ρ * Real.sqrt (1 + (m / ρ) ^ 2 + e ρ)) ∧
        (∀ x m, Φ.hilbertSchmidtDensity x 0 m = 0)) := rfl

/-- Characterization equivalence for `CylindricalNoiseSeries.HasCompactSupportGrowth`. -/
theorem CylindricalNoiseSeries.hasCompactSupportGrowth_iff (Φ : CylindricalNoiseSeries)
    (e : ℝ → ℝ) (B₀ : ℝ) :
    Φ.HasCompactSupportGrowth e B₀ ↔
      0 < B₀ ∧
        (∀ x ρ m, Summable (fun k : ℕ ↦ (Φ.mode k x ρ m) ^ 2)) ∧
        (∃ K : Set ℝ, IsCompact K ∧ ∀ k x ρ m, x ∉ K → Φ.mode k x ρ m = 0) ∧
        (∀ x ρ m, 0 < ρ →
          Φ.hilbertSchmidtDensity x ρ m ≤ B₀ * ρ * Real.sqrt (1 + (m / ρ) ^ 2 + e ρ)) ∧
        (∀ x m, Φ.hilbertSchmidtDensity x 0 m = 0) :=
  Iff.rfl

/-- Square-summability of modes guaranteed by `HasCompactSupportGrowth`. -/
theorem CylindricalNoiseSeries.HasCompactSupportGrowth.summable_sq
    {Φ : CylindricalNoiseSeries} {e : ℝ → ℝ} {B₀ : ℝ}
    (h : Φ.HasCompactSupportGrowth e B₀) (x ρ m : ℝ) :
    Summable (fun k : ℕ ↦ (Φ.mode k x ρ m) ^ 2) :=
  h.2.1 x ρ m

/-- **Global-energy Hilbert–Schmidt growth condition**: there exists `0 < B₀` such that the mode
sequence is square-summable pointwise, `‖Φ(x, ρ, m)‖_{HS} ≤ B₀ * ρ * √((m / ρ)² + e(ρ))` for
`ρ > 0`, and the density vanishes at `ρ = 0`. -/
@[expose]
def CylindricalNoiseSeries.HasGlobalEnergyGrowth (Φ : CylindricalNoiseSeries)
    (e : ℝ → ℝ) (B₀ : ℝ) : Prop :=
  0 < B₀ ∧
    (∀ x ρ m, Summable (fun k : ℕ ↦ (Φ.mode k x ρ m) ^ 2)) ∧
    (∀ x ρ m, 0 < ρ →
      Φ.hilbertSchmidtDensity x ρ m ≤ B₀ * ρ * Real.sqrt ((m / ρ) ^ 2 + e ρ)) ∧
    (∀ x m, Φ.hilbertSchmidtDensity x 0 m = 0)

/-- Definitional expansion of `CylindricalNoiseSeries.HasGlobalEnergyGrowth`. -/
theorem CylindricalNoiseSeries.hasGlobalEnergyGrowth_def (Φ : CylindricalNoiseSeries)
    (e : ℝ → ℝ) (B₀ : ℝ) :
    Φ.HasGlobalEnergyGrowth e B₀ =
      (0 < B₀ ∧
        (∀ x ρ m, Summable (fun k : ℕ ↦ (Φ.mode k x ρ m) ^ 2)) ∧
        (∀ x ρ m, 0 < ρ →
          Φ.hilbertSchmidtDensity x ρ m ≤ B₀ * ρ * Real.sqrt ((m / ρ) ^ 2 + e ρ)) ∧
        (∀ x m, Φ.hilbertSchmidtDensity x 0 m = 0)) := rfl

/-- Characterization equivalence for `CylindricalNoiseSeries.HasGlobalEnergyGrowth`. -/
theorem CylindricalNoiseSeries.hasGlobalEnergyGrowth_iff (Φ : CylindricalNoiseSeries)
    (e : ℝ → ℝ) (B₀ : ℝ) :
    Φ.HasGlobalEnergyGrowth e B₀ ↔
      0 < B₀ ∧
        (∀ x ρ m, Summable (fun k : ℕ ↦ (Φ.mode k x ρ m) ^ 2)) ∧
        (∀ x ρ m, 0 < ρ →
          Φ.hilbertSchmidtDensity x ρ m ≤ B₀ * ρ * Real.sqrt ((m / ρ) ^ 2 + e ρ)) ∧
        (∀ x m, Φ.hilbertSchmidtDensity x 0 m = 0) :=
  Iff.rfl

/-- Square-summability of modes guaranteed by `HasGlobalEnergyGrowth`. -/
theorem CylindricalNoiseSeries.HasGlobalEnergyGrowth.summable_sq
    {Φ : CylindricalNoiseSeries} {e : ℝ → ℝ} {B₀ : ℝ}
    (h : Φ.HasGlobalEnergyGrowth e B₀) (x ρ m : ℝ) :
    Summable (fun k : ℕ ↦ (Φ.mode k x ρ m) ^ 2) :=
  h.2.1 x ρ m

/-- Any `CylindricalNoiseSeries` satisfying `HasCompactSupportGrowth e B₀` satisfies
`HasGlobalEnergyGrowth (fun ρ ↦ 1 + e ρ) B₀`. -/
theorem CylindricalNoiseSeries.HasCompactSupportGrowth.hasGlobalEnergyGrowth
    {Φ : CylindricalNoiseSeries} {e : ℝ → ℝ} {B₀ : ℝ}
    (h : Φ.HasCompactSupportGrowth e B₀) :
    Φ.HasGlobalEnergyGrowth (fun ρ ↦ 1 + e ρ) B₀ := by
  refine ⟨h.1, h.2.1, fun x ρ m hρ ↦ ?_, h.2.2.2.2⟩
  have hle := h.2.2.2.1 x ρ m hρ
  have harg : 1 + (m / ρ) ^ 2 + e ρ = (m / ρ) ^ 2 + (1 + e ρ) := by ring
  rwa [harg] at hle

/-! ### Unconditional positive and negative witnesses -/

/-- **Unconditional existence of a continuous cylindrical Wiener process**: there exists a
nontrivial probability space `(Ω, P)` with filtration `ℱ` carrying a `CylindricalWienerProcess`
on `[0, 1]` whose weighted auxiliary series is almost surely square-summable at every time. -/
theorem exists_cylindricalWienerProcess :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (W : @CylindricalWienerProcess Ω mΩ ℱ P 1),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧
        ∀ t, ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ (W.auxSeries t ω k) ^ 2) := by
  obtain ⟨Ω, mΩ, P, ℱ, β, hnt, hP, hcyl, hcont⟩ := exists_isCylindricalPreBrownian_nat
  let W : @CylindricalWienerProcess Ω mΩ ℱ P 1 := ⟨β, hcyl, hcont⟩
  exact ⟨Ω, mΩ, P, ℱ, W, hnt, hP, fun t ↦ W.ae_summable_auxSeries_sq t⟩

private def singleModeNoiseSeries : CylindricalNoiseSeries where
  coeff k := if k = 0 then 1 else 0
  mode k x ρ _ := if k = 0 then max 0 (1 - |x|) * ρ else 0
  antitone_abs_coeff i j hij := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    omega
  tendsto_abs_coeff := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  continuous_mode k x := by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact continuous_const.mul continuous_fst
    · simp only [hk, ↓reduceIte]
      exact continuous_const

private lemma singleModeNoiseSeries_density (x ρ m : ℝ) :
    singleModeNoiseSeries.hilbertSchmidtDensity x ρ m = max 0 (1 - |x|) * |ρ| := by
  rw [CylindricalNoiseSeries.hilbertSchmidtDensity_apply]
  have hsum : (∑' k : ℕ, (singleModeNoiseSeries.coeff k * singleModeNoiseSeries.mode k x ρ m) ^ 2) =
      (max 0 (1 - |x|) * ρ) ^ 2 := by
    rw [tsum_eq_single 0]
    · simp [singleModeNoiseSeries]
    · intro k hk
      simp [singleModeNoiseSeries, hk]
  rw [hsum, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (le_max_left 0 _)]

/-- **Positive witness for compact-support Hilbert–Schmidt noise series**: there exists a
`CylindricalNoiseSeries` satisfying `HasCompactSupportGrowth` with nontrivial positive density
`Φ.hilbertSchmidtDensity 0 1 0 = 1`. -/
theorem exists_cylindricalNoiseSeries_singleMode :
    ∃ (Φ : CylindricalNoiseSeries) (e : ℝ → ℝ) (B₀ : ℝ),
      Φ.HasCompactSupportGrowth e B₀ ∧ Φ.hilbertSchmidtDensity 0 1 0 = 1 := by
  refine ⟨singleModeNoiseSeries, fun _ ↦ 0, 1, ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x ρ m
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [singleModeNoiseSeries, hk]
  · refine ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun k x ρ m hx ↦ ?_⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have habs : 1 < |x| := by
      rcases hx with hlt | hgt
      · linarith [neg_abs_le x]
      · exact hgt.trans_le (le_abs_self x)
    have hmax : max (0 : ℝ) (1 - |x|) = 0 := max_eq_left (by linarith)
    dsimp only [singleModeNoiseSeries]
    split_ifs <;> simp [hmax]
  · intro x ρ m hρ
    rw [singleModeNoiseSeries_density, abs_of_pos hρ]
    have hle1 : max (0 : ℝ) (1 - |x|) ≤ 1 := by
      refine max_le zero_le_one ?_
      linarith [abs_nonneg x]
    have hsqrt1 : 1 ≤ Real.sqrt (1 + (m / ρ) ^ 2 + 0) :=
      Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (m / ρ)])
    calc max (0 : ℝ) (1 - |x|) * ρ
        ≤ 1 * ρ := mul_le_mul_of_nonneg_right hle1 hρ.le
      _ = 1 * ρ * 1 := (mul_one _).symm
      _ ≤ 1 * ρ * Real.sqrt (1 + (m / ρ) ^ 2 + 0) :=
          mul_le_mul_of_nonneg_left hsqrt1 (by positivity)
  · intro x m
    simp [singleModeNoiseSeries_density]
  · simp [singleModeNoiseSeries_density]

private def nonvanishingAtZeroNoiseSeries : CylindricalNoiseSeries where
  coeff k := if k = 0 then 1 else 0
  mode k _ _ _ := if k = 0 then 1 else 0
  antitone_abs_coeff i j hij := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    omega
  tendsto_abs_coeff := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  continuous_mode k _ := by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact continuous_const
    · simp only [hk, ↓reduceIte]
      exact continuous_const

/-- **Negative witness for global-energy Hilbert–Schmidt growth**: a noise series whose
Hilbert–Schmidt density does not vanish at `ρ = 0` fails `HasGlobalEnergyGrowth` for every
energy function `e` and constant `B₀`. -/
theorem not_hasGlobalEnergyGrowth_of_nonvanishing_at_zero :
    ∃ Φ : CylindricalNoiseSeries, ∀ (e : ℝ → ℝ) (B₀ : ℝ), ¬ Φ.HasGlobalEnergyGrowth e B₀ := by
  refine ⟨nonvanishingAtZeroNoiseSeries, fun e B₀ h ↦ ?_⟩
  have h0 := h.2.2.2 0 0
  have hsum : (∑' k : ℕ, (nonvanishingAtZeroNoiseSeries.coeff k *
      nonvanishingAtZeroNoiseSeries.mode k 0 0 0) ^ 2) = 1 := by
    rw [tsum_eq_single 0]
    · simp [nonvanishingAtZeroNoiseSeries]
    · intro k hk
      simp [nonvanishingAtZeroNoiseSeries, hk]
  rw [CylindricalNoiseSeries.hilbertSchmidtDensity_apply, hsum, Real.sqrt_one] at h0
  norm_num at h0

/-- **Sharpness witness**: on the unweighted Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, the squared
norms of the canonical basis vectors `(lp.single 2 k 1)_{k ∈ ℕ}` are NOT summable, showing why
the polynomial weight `cylindricalAuxWeight` is essential for the Hilbert–Schmidt embedding
into $\mathfrak{A}_0$. -/
theorem not_summable_unweighted_basis_sq :
    ¬ Summable (fun k : ℕ ↦ ‖(lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2) := by
  have hconst : (fun k : ℕ ↦ ‖(lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  rw [hconst, summable_const_iff]
  exact one_ne_zero

end ProbabilityTheory
