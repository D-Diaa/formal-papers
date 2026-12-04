module

public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Cdf

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Scale-Invariant Supports, Joint CDFs of Maxima, and Multiplicative Scale Rigidity

This module establishes the foundational support, joint cumulative distribution, and multiplicative
functional-equation machinery underlying Kotlarski's identifiability theorem by maxima:

1. **Scale-invariant supports (`PaperLib.ProbabilityTheory.ScaleInvariantSupport`)**: positive-cone
   invariance on `ℝ`, canonical closed examples (`Set.univ`, `Set.Ici 0`, `Set.Iic 0`, `{0}`),
   and closure under positive multiplication and division.
2. **Support–CDF positivity and truncated-CDF uniqueness (`PaperLib.MeasureTheory.Measure`)**:
   strict positivity and `< 1` bounds from topological support points, propagation along
   scale-invariant supports, localization on half-lines, uniqueness of laws agreeing strictly above
   support points, and the standard Gaussian witness `gaussianReal 0 1`.
3. **Bivariate joint CDFs of maxima (`PaperLib.ProbabilityTheory`)**: pushforward joint CDF
   evaluation, independent pair maxima, independent triples `(max X₀ X₁, max X₀ X₂)`, and
   independent four-variable maxima with positive and mixed-sign coefficients.
4. **Multiplicative scale rigidity and min-ratio cancellation (`PaperLib.ProbabilityTheory`)**:
   unique triviality of `f u * f (r * u) = 1` on `(0, ∞)` and `(-∞, 0)` and of the four-factor
   min-ratio cancellation system on `(0, ∞)`, `(-∞, 0]`, and `ℝ`.

## Main definitions

* `PaperLib.ProbabilityTheory.ScaleInvariantSupport`: positive-cone scale invariance of a subset of
  `ℝ`.

## Main results

* `PaperLib.ProbabilityTheory.scaleInvariantSupport_def`,
  `PaperLib.ProbabilityTheory.scaleInvariantSupport_iff`,
  `PaperLib.ProbabilityTheory.scaleInvariantSupport_univ`,
  `PaperLib.ProbabilityTheory.scaleInvariantSupport_Ici_zero`,
  `PaperLib.ProbabilityTheory.scaleInvariantSupport_Iic_zero`,
  `PaperLib.ProbabilityTheory.scaleInvariantSupport_singleton_zero`,
  `PaperLib.ProbabilityTheory.ScaleInvariantSupport.mul_mem`,
  `PaperLib.ProbabilityTheory.ScaleInvariantSupport.div_mem`.
* `PaperLib.MeasureTheory.Measure.exists_mem_support_le_of_cdf_pos`,
  `PaperLib.MeasureTheory.Measure.cdf_pos_of_scaleInvariantSupport`,
  `PaperLib.MeasureTheory.Measure.cdf_pos_div_of_scaleInvariantSupport`,
  `PaperLib.MeasureTheory.Measure.cdf_pos_of_pos_of_scaleInvariantSupport`,
  `PaperLib.MeasureTheory.Measure.cdf_pos_of_scaleInvariantSupport_of_neg_mem`,
  `PaperLib.MeasureTheory.Measure.cdf_lt_one_of_support_eq_univ`,
  `PaperLib.MeasureTheory.Measure.cdf_eq_zero_of_lt_of_subset_Ici`,
  `PaperLib.MeasureTheory.Measure.cdf_eq_one_of_le_of_subset_Iic`,
  `PaperLib.MeasureTheory.Measure.cdf_eq_of_eq_on_gt_support`,
  `PaperLib.MeasureTheory.Measure.eq_of_support_eq_of_cdf_eq_on_gt_support`,
  `PaperLib.MeasureTheory.Measure.scaleInvariantSupport_support_gaussianReal`.
* `PaperLib.ProbabilityTheory.jointCdf_map_pair`, `PaperLib.ProbabilityTheory.jointCdf_max_pair`,
  `PaperLib.ProbabilityTheory.jointCdf_max_triple`,
  `PaperLib.ProbabilityTheory.jointCdf_max_quad_pos`,
  `PaperLib.ProbabilityTheory.jointCdf_max_quad_mixed`,
  `PaperLib.ProbabilityTheory.jointCdf_max_quad_mixed_of_continuous`.
* `PaperLib.ProbabilityTheory.eq_one_of_mul_scale_eq_one_of_pos`,
  `PaperLib.ProbabilityTheory.eq_one_of_mul_scale_eq_one_of_neg`,
  `PaperLib.ProbabilityTheory.eq_one_of_prod_min_ratio_eq_one_of_pos`,
  `PaperLib.ProbabilityTheory.eq_one_of_prod_min_ratio_eq_one_of_neg`,
  `PaperLib.ProbabilityTheory.eq_one_of_prod_min_ratio_eq_one_real`.

## References

* I. Kotlarski, *On characterizing the gamma and the normal distribution*, Pacific J. Math. **20**
  (1967), no. 1, 69–76, doi:10.2140/pjm.1967.20.69.
* T. W. Anderson and S. G. Ghurye, *Identification of parameters by the distribution of a maximum
  random variable*, J. R. Stat. Soc. Ser. B **39** (1977), no. 3, 337–342,
  doi:10.1111/j.2517-6161.1977.tb01632.x.
* A. P. Basu and J. K. Ghosh, *Identifiability of the multinormal and other distributions under
  competing risks model*, J. Multivariate Anal. **8** (1978), no. 3, 413–429,
  doi:10.1016/0047-259x(78)90064-7.
* B. L. S. Prakasa Rao, *Identifiability in Stochastic Models*, Academic Press (1992),
  doi:10.1016/c2009-0-29097-0.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Scale-Invariant Supports -/

/-- A subset `D : Set ℝ` is **scale-invariant** (positively cone-invariant) if `r * x ∈ D ↔ x ∈ D`
for every `r > 0` and every `x : ℝ`. -/
def ScaleInvariantSupport (D : Set ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x : ℝ, r * x ∈ D ↔ x ∈ D

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ScaleInvariantSupport`. -/
theorem scaleInvariantSupport_def (D : Set ℝ) :
    ScaleInvariantSupport D = (∀ r : ℝ, 0 < r → ∀ x : ℝ, r * x ∈ D ↔ x ∈ D) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.ScaleInvariantSupport`. -/
@[grind =]
theorem scaleInvariantSupport_iff {D : Set ℝ} :
    ScaleInvariantSupport D ↔ ∀ r : ℝ, 0 < r → ∀ x : ℝ, r * x ∈ D ↔ x ∈ D := by
  rfl

/-- The full real line `Set.univ` is scale-invariant. -/
theorem scaleInvariantSupport_univ : ScaleInvariantSupport (Set.univ : Set ℝ) := by
  intro r _ x
  simp

/-- The closed nonnegative half-line `Set.Ici (0 : ℝ)` is scale-invariant. -/
theorem scaleInvariantSupport_Ici_zero : ScaleInvariantSupport (Set.Ici (0 : ℝ)) := by
  intro r hr x
  simp [mul_nonneg_iff_of_pos_left hr]

/-- The closed nonpositive half-line `Set.Iic (0 : ℝ)` is scale-invariant. -/
theorem scaleInvariantSupport_Iic_zero : ScaleInvariantSupport (Set.Iic (0 : ℝ)) := by
  intro r hr x
  simp only [Set.mem_Iic]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hr, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hr.le h⟩

/-- The singleton `{0}` is scale-invariant. -/
theorem scaleInvariantSupport_singleton_zero : ScaleInvariantSupport ({0} : Set ℝ) := by
  intro r hr x
  simp [hr.ne']

/-- Membership in a scale-invariant support is closed under multiplication by a positive scalar. -/
theorem ScaleInvariantSupport.mul_mem {D : Set ℝ} (hD : ScaleInvariantSupport D) {r x : ℝ}
    (hr : 0 < r) (hx : x ∈ D) : r * x ∈ D :=
  (hD r hr x).mpr hx

/-- Membership in a scale-invariant support is closed under division by a positive scalar. -/
theorem ScaleInvariantSupport.div_mem {D : Set ℝ} (hD : ScaleInvariantSupport D) {r x : ℝ}
    (hr : 0 < r) (hx : x ∈ D) : x / r ∈ D := by
  rw [div_eq_inv_mul]
  exact hD.mul_mem (inv_pos.mpr hr) hx

end PaperLib.ProbabilityTheory

/-! ### 2. Support–CDF Positivity and Truncated-CDF Uniqueness -/

section

open MeasureTheory.Measure PaperLib.ProbabilityTheory

namespace PaperLib.MeasureTheory.Measure

/-- If `0 < cdf μ x`, then `μ.support` contains at least one point `y ≤ x`. -/
theorem exists_mem_support_le_of_cdf_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ}
    (hx : 0 < cdf μ x) : ∃ y ∈ μ.support, y ≤ x := by
  have hpos : 0 < μ (Set.Iic x) := by
    rw [← ofReal_cdf μ x, ENNReal.ofReal_pos]
    exact hx
  obtain ⟨y, hy_iic, hy_supp⟩ := nonempty_inter_support_of_pos hpos
  exact ⟨y, hy_supp, hy_iic⟩

/-- For a probability measure with scale-invariant support, positivity of `cdf μ x` propagates to
`cdf μ (r * x)` for every `r > 0`. -/
theorem cdf_pos_of_scaleInvariantSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ScaleInvariantSupport μ.support) {x r : ℝ} (hx : 0 < cdf μ x) (hr : 0 < r) :
    0 < cdf μ (r * x) := by
  obtain ⟨y, hy_supp, hyx⟩ := exists_mem_support_le_of_cdf_pos μ hx
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hlt : 2 * r * y < r * x := by nlinarith
    exact μ.cdf_pos_of_mem_support_of_lt (hsupp.mul_mem (by positivity) hy_supp) hlt
  · simpa using hx
  · rcases le_or_gt y 0 with hy_le | _
    · have hlt : r * y < r * x := by nlinarith
      exact μ.cdf_pos_of_mem_support_of_lt (hsupp.mul_mem hr hy_supp) hlt
    · have hlt : (r / 2) * y < r * x := by nlinarith
      exact μ.cdf_pos_of_mem_support_of_lt (hsupp.mul_mem (by positivity) hy_supp) hlt

/-- For a probability measure with scale-invariant support, positivity of `cdf μ x` propagates to
`cdf μ (x / r)` for every `r > 0`. -/
theorem cdf_pos_div_of_scaleInvariantSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ScaleInvariantSupport μ.support) {x r : ℝ} (hx : 0 < cdf μ x) (hr : 0 < r) :
    0 < cdf μ (x / r) := by
  rw [div_eq_inv_mul]
  exact cdf_pos_of_scaleInvariantSupport μ hsupp hx (inv_pos.mpr hr)

/-- If `μ` has scale-invariant support containing a positive point, then `0 < cdf μ x` for every
`x > 0`. -/
theorem cdf_pos_of_pos_of_scaleInvariantSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ScaleInvariantSupport μ.support) (hpos : ∃ y ∈ μ.support, 0 < y) :
    ∀ x > 0, 0 < cdf μ x := by
  intro x hx
  obtain ⟨y, hy_supp, hy_pos⟩ := hpos
  have hr : 0 < x / (2 * y) := div_pos hx (by positivity)
  have hmem : x / (2 * y) * y ∈ μ.support := hsupp.mul_mem hr hy_supp
  have hlt : x / (2 * y) * y < x := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hy_pos.ne']
    linarith
  exact μ.cdf_pos_of_mem_support_of_lt hmem hlt

/-- If `μ` has scale-invariant support containing a negative point, then `0 < cdf μ x` for every
real `x`. -/
theorem cdf_pos_of_scaleInvariantSupport_of_neg_mem (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ScaleInvariantSupport μ.support) (hneg : ∃ y ∈ μ.support, y < 0) :
    ∀ x : ℝ, 0 < cdf μ x := by
  intro x
  obtain ⟨y, hy_supp, hy_neg⟩ := hneg
  have hny : 0 < -y := neg_pos.mpr hy_neg
  let r : ℝ := (max (-x) 0 + 1) / (-y)
  have hr : 0 < r := div_pos (by positivity) hny
  have hmem : r * y ∈ μ.support := hsupp.mul_mem hr hy_supp
  have hry : r * y = -(max (-x) 0 + 1) := by
    dsimp only [r]
    calc
      (max (-x) 0 + 1) / (-y) * y = -((max (-x) 0 + 1) / (-y) * (-y)) := by ring
      _ = -(max (-x) 0 + 1) := by rw [div_mul_cancel₀ _ hny.ne']
  have hlt : r * y < x := by
    rw [hry]
    linarith [le_max_left (-x) 0]
  exact μ.cdf_pos_of_mem_support_of_lt hmem hlt

/-- A real probability measure with full topological support `Set.univ` has `cdf μ x < 1` for
every `x : ℝ`. -/
theorem cdf_lt_one_of_support_eq_univ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ.support = Set.univ) (x : ℝ) : cdf μ x < 1 :=
  μ.cdf_lt_one_of_mem_support_of_lt (hsupp ▸ Set.mem_univ (x + 1)) (lt_add_one x)

/-- If `μ.support ⊆ Set.Ici c`, then `cdf μ x = 0` for every `x < c`. -/
theorem cdf_eq_zero_of_lt_of_subset_Ici (μ : Measure ℝ) [IsProbabilityMeasure μ] {c x : ℝ}
    (hsupp : μ.support ⊆ Set.Ici c) (hx : x < c) : cdf μ x = 0 := by
  have hae : ∀ᵐ y ∂μ, y ∈ μ.support := support_mem_ae
  exact μ.cdf_eq_zero_of_ae_lt (hae.mono fun _ hy ↦ hx.trans_le (hsupp hy))

/-- If `μ.support ⊆ Set.Iic c`, then `cdf μ x = 1` for every `c ≤ x`. -/
theorem cdf_eq_one_of_le_of_subset_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ] {c x : ℝ}
    (hsupp : μ.support ⊆ Set.Iic c) (hx : c ≤ x) : cdf μ x = 1 := by
  have hae : ∀ᵐ y ∂μ, y ∈ μ.support := support_mem_ae
  exact μ.cdf_eq_one_of_ae_le (hae.mono fun _ hy ↦ (hsupp hy).trans hx)

/-- Two probability measures on `ℝ` with equal supports whose cdfs agree at every point strictly
above some support point have identical cdfs everywhere. -/
theorem cdf_eq_of_eq_on_gt_support (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hsupp : μ.support = ν.support)
    (hcdf : ∀ x : ℝ, (∃ y ∈ μ.support, y < x) → cdf μ x = cdf ν x) : cdf μ = cdf ν := by
  ext x
  by_cases hgt : ∃ y ∈ μ.support, y < x
  · exact hcdf x hgt
  · have hle : ∀ y ∈ μ.support, x ≤ y := by
      simpa [not_exists, not_and, not_lt] using hgt
    by_cases hx_mem : x ∈ μ.support
    · have hev : ∀ᶠ z in 𝓝[>] x, cdf μ z = cdf ν z :=
        eventually_nhdsWithin_of_forall fun z hz ↦ hcdf z ⟨x, hx_mem, hz⟩
      have hμ_tend : Tendsto (cdf μ) (𝓝[>] x) (𝓝 (cdf μ x)) :=
        ((cdf μ).right_continuous x).mono_left (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
      have hν_tend : Tendsto (cdf ν) (𝓝[>] x) (𝓝 (cdf ν x)) :=
        ((cdf ν).right_continuous x).mono_left (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
      exact tendsto_nhds_unique hμ_tend (hν_tend.congr' (hev.mono fun _ h ↦ h.symm))
    · have hae_μ : ∀ᵐ y ∂μ, y ∈ μ.support := support_mem_ae
      have hae_ν : ∀ᵐ y ∂ν, y ∈ ν.support := support_mem_ae
      have hlt_μ : ∀ᵐ y ∂μ, x < y :=
        hae_μ.mono fun y hy ↦ lt_of_le_of_ne (hle y hy) (fun heq ↦ hx_mem (heq ▸ hy))
      have hlt_ν : ∀ᵐ y ∂ν, x < y :=
        hae_ν.mono fun y hy ↦
          lt_of_le_of_ne (hle y (hsupp ▸ hy)) (fun heq ↦ hx_mem (heq ▸ (hsupp ▸ hy)))
      rw [μ.cdf_eq_zero_of_ae_lt hlt_μ, ν.cdf_eq_zero_of_ae_lt hlt_ν]

/-- Two probability measures on `ℝ` with equal supports whose cdfs agree at every point strictly
above some support point are equal. -/
theorem eq_of_support_eq_of_cdf_eq_on_gt_support (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hsupp : μ.support = ν.support)
    (hcdf : ∀ x : ℝ, (∃ y ∈ μ.support, y < x) → cdf μ x = cdf ν x) : μ = ν :=
  eq_of_cdf μ ν (cdf_eq_of_eq_on_gt_support μ ν hsupp hcdf)

/-- The standard Gaussian measure `gaussianReal 0 1` has scale-invariant support. -/
theorem scaleInvariantSupport_support_gaussianReal :
    ScaleInvariantSupport (gaussianReal 0 1).support := by
  rw [support_eq_univ_of_strictMono_cdf (gaussianReal 0 1)
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)]
  exact scaleInvariantSupport_univ

end PaperLib.MeasureTheory.Measure

end

/-! ### 3. Bivariate Joint CDFs of Independent Maxima -/

namespace PaperLib.ProbabilityTheory

/-- The bivariate joint cdf of a pushforward pair `(U, V)` equals the probability of the joint
sublevel event `{ω | U ω ≤ t₁ ∧ V ω ≤ t₂}`. -/
theorem jointCdf_map_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (t₁ t₂ : ℝ) :
    jointCdf (P.map (fun ω ↦ (U ω, V ω))) t₁ t₂ = P.real {ω | U ω ≤ t₁ ∧ V ω ≤ t₂} := by
  rw [jointCdf_def, map_measureReal_apply_of_aemeasurable (hU.prodMk hV)
    (measurableSet_Iic.prod measurableSet_Iic)]
  rfl

/-- The cdf of the pairwise maximum `max X Y` of two independent real random variables equals the
product of their marginal cdfs. -/
theorem jointCdf_max_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (t : ℝ) :
    cdf (P.map (fun ω ↦ max (X ω) (Y ω))) t = cdf (P.map X) t * cdf (P.map Y) t := by
  have hmax_ae : AEMeasurable (fun ω ↦ max (X ω) (Y ω)) P := hX.sup hY
  rw [Measure.cdf_map P (fun ω ↦ max (X ω) (Y ω)) hmax_ae t,
    Measure.cdf_map P X hX t, Measure.cdf_map P Y hY t]
  have hpre : (fun ω ↦ max (X ω) (Y ω)) ⁻¹' Set.Iic t = X ⁻¹' Set.Iic t ∩ Y ⁻¹' Set.Iic t := by
    ext ω
    simp [max_le_iff]
  rw [hpre, measureReal_def,
    hXY.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma measureReal_iInter_fin3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin 3 → Ω → ℝ} (hf : iIndepFun f P) {S : Fin 3 → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) :
    P.real (⋂ i : Fin 3, f i ⁻¹' S i) =
      P.real (f 0 ⁻¹' S 0) * P.real (f 1 ⁻¹' S 1) * P.real (f 2 ⁻¹' S 2) := by
  have hmeas := hf.measure_inter_preimage_eq_mul Finset.univ (sets := S) fun i _ ↦ hS i
  simp only [Finset.mem_univ, iInter_true] at hmeas
  rw [measureReal_def, hmeas, ENNReal.toReal_prod, Fin.prod_univ_three]
  simp only [measureReal_def]

private lemma measureReal_iInter_fin4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin 4 → Ω → ℝ} (hf : iIndepFun f P) {S : Fin 4 → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) :
    P.real (⋂ i : Fin 4, f i ⁻¹' S i) =
      P.real (f 0 ⁻¹' S 0) * P.real (f 1 ⁻¹' S 1) *
        P.real (f 2 ⁻¹' S 2) * P.real (f 3 ⁻¹' S 3) := by
  have hmeas := hf.measure_inter_preimage_eq_mul Finset.univ (sets := S) fun i _ ↦ hS i
  simp only [Finset.mem_univ, iInter_true] at hmeas
  rw [measureReal_def, hmeas, ENNReal.toReal_prod, Fin.prod_univ_four]
  simp only [measureReal_def, mul_assoc]

/-- The bivariate joint cdf of `(max X₀ X₁, max X₀ X₂)` for three mutually independent real random
variables equals `cdf (P.map X₀) (min t₁ t₂) * cdf (P.map X₁) t₁ * cdf (P.map X₂) t₂`. -/
theorem jointCdf_max_triple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ X₁ X₂ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hindep : iIndepFun ![X₀, X₁, X₂] P) (t₁ t₂ : ℝ) :
    jointCdf (P.map (fun ω ↦ (max (X₀ ω) (X₁ ω), max (X₀ ω) (X₂ ω)))) t₁ t₂ =
      cdf (P.map X₀) (min t₁ t₂) * cdf (P.map X₁) t₁ * cdf (P.map X₂) t₂ := by
  have hM₁ : AEMeasurable (fun ω ↦ max (X₀ ω) (X₁ ω)) P := hX₀.sup hX₁
  have hM₂ : AEMeasurable (fun ω ↦ max (X₀ ω) (X₂ ω)) P := hX₀.sup hX₂
  rw [jointCdf_map_pair hM₁ hM₂ t₁ t₂]
  let S : Fin 3 → Set ℝ := ![Set.Iic (min t₁ t₂), Set.Iic t₁, Set.Iic t₂]
  have hset : {ω | max (X₀ ω) (X₁ ω) ≤ t₁ ∧ max (X₀ ω) (X₂ ω) ≤ t₂} =
      ⋂ i : Fin 3, ![X₀, X₁, X₂] i ⁻¹' S i := by
    ext ω
    simp only [Set.mem_ofPred_eq, max_le_iff, Set.mem_iInter, Fin.forall_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_preimage,
      Set.mem_Iic, le_min_iff, IsEmpty.forall_iff, and_true, S]
    tauto
  rw [hset, measureReal_iInter_fin3 hindep (fun i ↦ by fin_cases i <;> exact measurableSet_Iic)]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, S]
  rw [Measure.cdf_map P X₀ hX₀ (min t₁ t₂), Measure.cdf_map P X₁ hX₁ t₁,
    Measure.cdf_map P X₂ hX₂ t₂]

/-- The bivariate joint cdf of `(max X (max (a * Z₁) (b * Z₂)), max Y (max (c * Z₁) (d * Z₂)))`
for mutually independent `(X, Y, Z₁, Z₂)` and strictly positive coefficients `a, b, c, d > 0`. -/
theorem jointCdf_max_quad_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z₁ Z₂ : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hZ₁ : AEMeasurable Z₁ P) (hZ₂ : AEMeasurable Z₂ P)
    (hindep : iIndepFun ![X, Y, Z₁, Z₂] P) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (t₁ t₂ : ℝ) :
    jointCdf (P.map (fun ω ↦ (max (X ω) (max (a * Z₁ ω) (b * Z₂ ω)),
        max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω))))) t₁ t₂ =
      cdf (P.map X) t₁ * cdf (P.map Y) t₂ *
        cdf (P.map Z₁) (min (t₁ / a) (t₂ / c)) * cdf (P.map Z₂) (min (t₁ / b) (t₂ / d)) := by
  have hM₁ : AEMeasurable (fun ω ↦ max (X ω) (max (a * Z₁ ω) (b * Z₂ ω))) P :=
    hX.sup ((hZ₁.const_mul a).sup (hZ₂.const_mul b))
  have hM₂ : AEMeasurable (fun ω ↦ max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω))) P :=
    hY.sup ((hZ₁.const_mul c).sup (hZ₂.const_mul d))
  rw [jointCdf_map_pair hM₁ hM₂ t₁ t₂]
  let S : Fin 4 → Set ℝ :=
    ![Set.Iic t₁, Set.Iic t₂, Set.Iic (min (t₁ / a) (t₂ / c)), Set.Iic (min (t₁ / b) (t₂ / d))]
  have hset : {ω | max (X ω) (max (a * Z₁ ω) (b * Z₂ ω)) ≤ t₁ ∧
      max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω)) ≤ t₂} =
      ⋂ i : Fin 4, ![X, Y, Z₁, Z₂] i ⁻¹' S i := by
    ext ω
    simp only [Set.mem_ofPred_eq, max_le_iff, Set.mem_iInter, Fin.forall_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_preimage,
      Set.mem_Iic, le_min_iff, le_div_iff₀' ha, le_div_iff₀' hb, le_div_iff₀' hc,
      le_div_iff₀' hd, IsEmpty.forall_iff, and_true, S]
    tauto
  rw [hset, measureReal_iInter_fin4 hindep (fun i ↦ by fin_cases i <;> exact measurableSet_Iic)]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, S]
  rw [Measure.cdf_map P X hX t₁, Measure.cdf_map P Y hY t₂,
    Measure.cdf_map P Z₁ hZ₁ (min (t₁ / a) (t₂ / c)),
    Measure.cdf_map P Z₂ hZ₂ (min (t₁ / b) (t₂ / d))]

/-- The bivariate joint cdf of `(max X (max (a * Z₁) (b * Z₂)), max Y (max (c * Z₁) (d * Z₂)))`
for mutually independent `(X, Y, Z₁, Z₂)` with mixed-sign coefficients `a, c > 0` and `b, d < 0`. -/
theorem jointCdf_max_quad_mixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z₁ Z₂ : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hZ₁ : AEMeasurable Z₁ P) (hZ₂ : AEMeasurable Z₂ P)
    (hindep : iIndepFun ![X, Y, Z₁, Z₂] P) {a b c d : ℝ}
    (ha : 0 < a) (hb : b < 0) (hc : 0 < c) (hd : d < 0) (t₁ t₂ : ℝ) :
    jointCdf (P.map (fun ω ↦ (max (X ω) (max (a * Z₁ ω) (b * Z₂ ω)),
        max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω))))) t₁ t₂ =
      cdf (P.map X) t₁ * cdf (P.map Y) t₂ *
        cdf (P.map Z₁) (min (t₁ / a) (t₂ / c)) *
          (1 - Function.leftLim (cdf (P.map Z₂)) (max (t₁ / b) (t₂ / d))) := by
  have hM₁ : AEMeasurable (fun ω ↦ max (X ω) (max (a * Z₁ ω) (b * Z₂ ω))) P :=
    hX.sup ((hZ₁.const_mul a).sup (hZ₂.const_mul b))
  have hM₂ : AEMeasurable (fun ω ↦ max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω))) P :=
    hY.sup ((hZ₁.const_mul c).sup (hZ₂.const_mul d))
  rw [jointCdf_map_pair hM₁ hM₂ t₁ t₂]
  let m := max (t₁ / b) (t₂ / d)
  let S : Fin 4 → Set ℝ :=
    ![Set.Iic t₁, Set.Iic t₂, Set.Iic (min (t₁ / a) (t₂ / c)), Set.Ici m]
  have hset : {ω | max (X ω) (max (a * Z₁ ω) (b * Z₂ ω)) ≤ t₁ ∧
      max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω)) ≤ t₂} =
      ⋂ i : Fin 4, ![X, Y, Z₁, Z₂] i ⁻¹' S i := by
    ext ω
    simp only [Set.mem_ofPred_eq, max_le_iff, Set.mem_iInter, Fin.forall_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_preimage,
      Set.mem_Iic, Set.mem_Ici, le_min_iff, le_div_iff₀' ha, le_div_iff₀' hc, m,
      div_le_iff_of_neg' hb, div_le_iff_of_neg' hd, IsEmpty.forall_iff, and_true, S]
    tauto
  rw [hset, measureReal_iInter_fin4 hindep (fun i ↦ by fin_cases i <;>
    first | exact measurableSet_Iic | exact measurableSet_Ici)]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, S]
  have hIci : P.real (Z₂ ⁻¹' Set.Ici m) = 1 - Function.leftLim (cdf (P.map Z₂)) m := by
    rw [← map_measureReal_apply_of_aemeasurable hZ₂ measurableSet_Ici,
      ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, Measure.leftLim_cdf]
  rw [Measure.cdf_map P X hX t₁, Measure.cdf_map P Y hY t₂,
    Measure.cdf_map P Z₁ hZ₁ (min (t₁ / a) (t₂ / c)), hIci]

/-- Specialization of `ProbabilityTheory.jointCdf_max_quad_mixed` when `cdf (P.map Z₂)` is
continuous. -/
theorem jointCdf_max_quad_mixed_of_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z₁ Z₂ : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hZ₁ : AEMeasurable Z₁ P) (hZ₂ : AEMeasurable Z₂ P)
    (hindep : iIndepFun ![X, Y, Z₁, Z₂] P) (hcont : Continuous (cdf (P.map Z₂)))
    {a b c d : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c) (hd : d < 0) (t₁ t₂ : ℝ) :
    jointCdf (P.map (fun ω ↦ (max (X ω) (max (a * Z₁ ω) (b * Z₂ ω)),
        max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω))))) t₁ t₂ =
      cdf (P.map X) t₁ * cdf (P.map Y) t₂ *
        cdf (P.map Z₁) (min (t₁ / a) (t₂ / c)) *
          (1 - cdf (P.map Z₂) (max (t₁ / b) (t₂ / d))) := by
  rw [jointCdf_max_quad_mixed hX hY hZ₁ hZ₂ hindep ha hb hc hd t₁ t₂]
  have hleft : Function.leftLim (cdf (P.map Z₂)) (max (t₁ / b) (t₂ / d)) =
      cdf (P.map Z₂) (max (t₁ / b) (t₂ / d)) := by
    rw [(monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim.mp hcont.continuousAt,
      ((cdf _).right_continuous _).rightLim_eq]
  rw [hleft]

/-! ### 4. Multiplicative Scale Rigidity and Min-Ratio Cancellation -/

private lemma mul_scale_period_pos {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ x > 0, 0 < f x) (hfe : ∀ u > 0, f u * f (r * u) = 1) :
    ∀ n : ℕ, ∀ u > 0, f ((r ^ 2) ^ n * u) = f u := by
  have hstep (u : ℝ) (hu : 0 < u) : f (r ^ 2 * u) = f u := by
    have h1 := hfe u hu
    have h2 := hfe (r * u) (mul_pos hr hu)
    rw [← mul_assoc, ← sq] at h2
    exact mul_left_cancel₀ (hf_pos (r * u) (mul_pos hr hu)).ne' (by linarith)
  intro n
  induction n with
  | zero => intro u _; simp
  | succ n ih =>
    intro u hu
    rw [pow_succ', mul_assoc, hstep _ (mul_pos (pow_pos (sq_pos_of_pos hr) n) hu), ih u hu]

/-- A positive function on `(0, ∞)` tending to `1` at `+∞` and satisfying `f u * f (r * u) = 1`
for some `r > 0` is identically `1` on `(0, ∞)`. -/
theorem eq_one_of_mul_scale_eq_one_of_pos {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_top : Tendsto f atTop (𝓝 1))
    (hfe : ∀ u > 0, f u * f (r * u) = 1) : ∀ u > 0, f u = 1 := by
  have hpow := mul_scale_period_pos hr hf_pos hfe
  intro u hu
  rcases lt_trichotomy r 1 with hr_lt | rfl | hr_gt
  · let s : ℝ := (r ^ 2)⁻¹
    have hs : 1 < s := one_lt_inv₀ (sq_pos_of_pos hr) |>.mpr (by nlinarith)
    have htend : Tendsto (fun n : ℕ ↦ s ^ n * u) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hs).atTop_mul_const hu
    have hconst : ∀ n : ℕ, f (s ^ n * u) = f u := fun n ↦ by
      have hpos : 0 < s ^ n * u := mul_pos (pow_pos (inv_pos.mpr (sq_pos_of_pos hr)) n) hu
      have hmul : (r ^ 2) ^ n * (s ^ n * u) = u := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (sq_pos_of_pos hr).ne', one_pow, one_mul]
      simpa [hmul] using (hpow n (s ^ n * u) hpos).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)
      (hf_top.comp htend)
  · have hsq : f u * f u = 1 := by simpa using hfe u hu
    nlinarith [hf_pos u hu]
  · have hr2 : 1 < r ^ 2 := by nlinarith
    have htend : Tendsto (fun n : ℕ ↦ (r ^ 2) ^ n * u) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr2).atTop_mul_const hu
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hpow n u hu).symm)
      (hf_top.comp htend)

private lemma mul_scale_period_neg {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_neg : ∀ x < 0, 0 < f x) (hfe : ∀ u < 0, f u * f (r * u) = 1) :
    ∀ n : ℕ, ∀ u < 0, f ((r ^ 2) ^ n * u) = f u := by
  have hstep (u : ℝ) (hu : u < 0) : f (r ^ 2 * u) = f u := by
    have hru : r * u < 0 := mul_neg_of_pos_of_neg hr hu
    have h1 := hfe u hu
    have h2 := hfe (r * u) hru
    rw [← mul_assoc, ← sq] at h2
    exact mul_left_cancel₀ (hf_neg (r * u) hru).ne' (by linarith)
  intro n
  induction n with
  | zero => intro u _; simp
  | succ n ih =>
    intro u hu
    rw [pow_succ', mul_assoc,
      hstep _ (mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_pos hr) n) hu), ih u hu]

private lemma tendsto_pow_mul_nhdsLT_zero {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : u < 0) :
    Tendsto (fun n : ℕ ↦ q ^ n * u) atTop (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
    mul_neg_of_pos_of_neg (pow_pos hq0 n) hu⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const u

/-- A positive function on `(-∞, 0)` having a positive left limit at `0` and satisfying
`f u * f (r * u) = 1` for some `r > 0` is identically `1` on `(-∞, 0)`. -/
theorem eq_one_of_mul_scale_eq_one_of_neg {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_neg : ∀ x < 0, 0 < f x) (hf_lim : ∃ L > 0, Tendsto f (𝓝[<] 0) (𝓝 L))
    (hfe : ∀ u < 0, f u * f (r * u) = 1) : ∀ u < 0, f u = 1 := by
  by_cases hr1 : r = 1
  · subst hr1
    intro u hu
    have hsq : f u * f u = 1 := by simpa using hfe u hu
    nlinarith [hf_neg u hu]
  obtain ⟨L, hL_pos, hL_tend⟩ := hf_lim
  have hpow := mul_scale_period_neg hr hf_neg hfe
  have heq_L : ∀ u < 0, f u = L := fun u hu ↦ by
    rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
    · have hq0 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hq1 : r ^ 2 < 1 := by nlinarith
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hpow n u hu).symm)
        (hL_tend.comp (tendsto_pow_mul_nhdsLT_zero hq0 hq1 hu))
    · let s : ℝ := (r ^ 2)⁻¹
      have hs0 : 0 < s := inv_pos.mpr (sq_pos_of_pos hr)
      have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
      have hconst : ∀ n : ℕ, f (s ^ n * u) = f u := fun n ↦ by
        have hneg : s ^ n * u < 0 := mul_neg_of_pos_of_neg (pow_pos hs0 n) hu
        have hmul : (r ^ 2) ^ n * (s ^ n * u) = u := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (sq_pos_of_pos hr).ne', one_pow, one_mul]
        simpa [hmul] using (hpow n (s ^ n * u) hneg).symm
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)
        (hL_tend.comp (tendsto_pow_mul_nhdsLT_zero hs0 hs1 hu))
  have hL_sq : L * L = 1 := by
    have h1 := hfe (-1) (by norm_num)
    rw [heq_L (-1) (by norm_num), heq_L (r * (-1)) (mul_neg_of_pos_of_neg hr (by norm_num))] at h1
    exact h1
  have hL_one : L = 1 := by nlinarith
  intro u hu
  rw [heq_L u hu, hL_one]

private lemma ring_cancel_four_prod {x u y w z v : ℝ}
    (h1 : x * y * z = 1) (h2 : u * v * w = 1) (h3 : x * u * y * w = 1) :
    z * v = 1 := by
  calc
    z * v = 1 * (z * v) := (one_mul _).symm
    _ = (x * u * y * w) * (z * v) := by rw [h3]
    _ = (x * y * z) * (u * v * w) := by ring
    _ = 1 * 1 := by rw [h1, h2]
    _ = 1 := mul_one 1

/-- Solves the four-factor min-ratio cancellation system on `(0, ∞)`. -/
theorem eq_one_of_prod_min_ratio_eq_one_of_pos {η₁ η₂ η₃ : ℝ → ℝ} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hη₃_pos : ∀ x > 0, 0 < η₃ x)
    (hη₁_top : Tendsto η₁ atTop (𝓝 1)) (hη₂_top : Tendsto η₂ atTop (𝓝 1))
    (hη₃_top : Tendsto η₃ atTop (𝓝 1))
    (heq : ∀ t₁ > 0, ∀ t₂ > 0,
      η₁ t₁ * η₂ t₂ * η₃ (min (t₁ / a) (t₂ / c)) * η₃ (min (t₁ / b) (t₂ / d)) = 1) :
    (∀ t > 0, η₁ t = 1) ∧ (∀ t > 0, η₂ t = 1) ∧ (∀ t > 0, η₃ t = 1) := by
  have hA₁ (t₁ : ℝ) (ht₁ : 0 < t₁) : η₁ t₁ * η₃ (t₁ / a) * η₃ (t₁ / b) = 1 := by
    let M : ℝ := max (c / a * t₁) (d / b * t₁) + 1
    have hev : ∀ᶠ t₂ in atTop,
        η₁ t₁ * η₃ (t₁ / a) * η₃ (t₁ / b) * η₂ t₂ = 1 := by
      refine eventually_atTop.mpr ⟨M, fun t₂ ht₂ ↦ ?_⟩
      have ht₂_pos : 0 < t₂ := (by dsimp [M]; positivity : 0 < M).trans_le ht₂
      have hmin₁ : min (t₁ / a) (t₂ / c) = t₁ / a := min_eq_left <| by
        have hle : c / a * t₁ ≤ t₂ :=
          (le_max_left _ _).trans ((le_add_of_nonneg_right zero_le_one).trans ht₂)
        calc
          t₁ / a = (c / a * t₁) / c := by field_simp [ha.ne', hc.ne']
          _ ≤ t₂ / c := div_le_div_of_nonneg_right hle hc.le
      have hmin₂ : min (t₁ / b) (t₂ / d) = t₁ / b := min_eq_left <| by
        have hle : d / b * t₁ ≤ t₂ :=
          (le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans ht₂)
        calc
          t₁ / b = (d / b * t₁) / d := by field_simp [hb.ne', hd.ne']
          _ ≤ t₂ / d := div_le_div_of_nonneg_right hle hd.le
      have h := heq t₁ ht₁ t₂ ht₂_pos
      rw [hmin₁, hmin₂] at h
      linear_combination h
    have htend : Tendsto (fun t₂ ↦ η₁ t₁ * η₃ (t₁ / a) * η₃ (t₁ / b) * η₂ t₂) atTop
        (𝓝 (η₁ t₁ * η₃ (t₁ / a) * η₃ (t₁ / b) * 1)) :=
      tendsto_const_nhds.mul hη₂_top
    have hlim := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) htend
    simpa using hlim.symm
  have hA₂ (t₂ : ℝ) (ht₂ : 0 < t₂) : η₂ t₂ * η₃ (t₂ / c) * η₃ (t₂ / d) = 1 := by
    let M : ℝ := max (a / c * t₂) (b / d * t₂) + 1
    have hev : ∀ᶠ t₁ in atTop,
        η₂ t₂ * η₃ (t₂ / c) * η₃ (t₂ / d) * η₁ t₁ = 1 := by
      refine eventually_atTop.mpr ⟨M, fun t₁ ht₁ ↦ ?_⟩
      have ht₁_pos : 0 < t₁ := (by dsimp [M]; positivity : 0 < M).trans_le ht₁
      have hmin₁ : min (t₁ / a) (t₂ / c) = t₂ / c := min_eq_right <| by
        have hle : a / c * t₂ ≤ t₁ :=
          (le_max_left _ _).trans ((le_add_of_nonneg_right zero_le_one).trans ht₁)
        calc
          t₂ / c = (a / c * t₂) / a := by field_simp [ha.ne', hc.ne']
          _ ≤ t₁ / a := div_le_div_of_nonneg_right hle ha.le
      have hmin₂ : min (t₁ / b) (t₂ / d) = t₂ / d := min_eq_right <| by
        have hle : b / d * t₂ ≤ t₁ :=
          (le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans ht₁)
        calc
          t₂ / d = (b / d * t₂) / b := by field_simp [hb.ne', hd.ne']
          _ ≤ t₁ / b := div_le_div_of_nonneg_right hle hb.le
      have h := heq t₁ ht₁_pos t₂ ht₂
      rw [hmin₁, hmin₂] at h
      linear_combination h
    have htend : Tendsto (fun t₁ ↦ η₂ t₂ * η₃ (t₂ / c) * η₃ (t₂ / d) * η₁ t₁) atTop
        (𝓝 (η₂ t₂ * η₃ (t₂ / c) * η₃ (t₂ / d) * 1)) :=
      tendsto_const_nhds.mul hη₁_top
    have hlim := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) htend
    simpa using hlim.symm
  have hprod : ∀ t₁ > 0, η₃ (t₁ / a) * η₃ (t₁ / b) = 1 := by
    intro t₁ ht₁
    rcases lt_trichotomy (c / a) (d / b) with hlt | heq_ratio | hgt
    · let t₂ := (c / a) * t₁
      have ht₂ : 0 < t₂ := by dsimp [t₂]; positivity
      have h1 : t₁ / a = t₂ / c := by dsimp [t₂]; field_simp [ha.ne', hc.ne']
      have h2 : t₂ / d ≤ t₁ / b := by
        dsimp [t₂]
        rw [div_le_div_iff₀ hd hb]
        have hcb : c * b ≤ d * a := ((div_lt_div_iff₀ ha hb).mp hlt).le
        have h_mul := mul_le_mul_of_nonneg_right hcb (div_pos ht₁ ha).le
        calc
          c / a * t₁ * b = (c * b) * (t₁ / a) := by field_simp [ha.ne']
          _ ≤ (d * a) * (t₁ / a) := h_mul
          _ = t₁ * d := by field_simp [ha.ne']
      have h3 := heq t₁ ht₁ t₂ ht₂
      rw [min_eq_left h1.le, min_eq_right h2] at h3
      have hcanc := ring_cancel_four_prod (hA₁ t₁ ht₁) (hA₂ t₂ ht₂) h3
      rw [← h1] at hcanc
      linear_combination hcanc
    · let r₀ := c / a
      have h1_eq_one : ∀ t > 0, η₁ t = 1 := fun t ht ↦ by
        let t₂ := r₀ * t / 2
        have ht₂ : 0 < t₂ := by dsimp [t₂, r₀]; positivity
        have hm₁ : t₂ / c ≤ t / a := by
          dsimp [t₂, r₀]
          calc
            c / a * t / 2 / c = t / (2 * a) := by field_simp [ha.ne', hc.ne']
            _ ≤ t / a := div_le_div_of_nonneg_left ht.le ha
              (by rw [two_mul]; exact le_add_of_nonneg_left ha.le)
        have hm₂ : t₂ / d ≤ t / b := by
          dsimp [t₂, r₀]
          rw [heq_ratio]
          calc
            d / b * t / 2 / d = t / (2 * b) := by field_simp [hb.ne', hd.ne']
            _ ≤ t / b := div_le_div_of_nonneg_left ht.le hb
              (by rw [two_mul]; exact le_add_of_nonneg_left hb.le)
        have h3 := heq t ht t₂ ht₂
        rw [min_eq_right hm₁, min_eq_right hm₂] at h3
        have h2 := hA₂ t₂ ht₂
        linear_combination h3 - η₁ t * h2
      have h1 := hA₁ t₁ ht₁
      rwa [h1_eq_one t₁ ht₁, one_mul] at h1
    · let t₂ := (d / b) * t₁
      have ht₂ : 0 < t₂ := by dsimp [t₂]; positivity
      have h1 : t₂ / c ≤ t₁ / a := by
        dsimp [t₂]
        rw [div_le_div_iff₀ hc ha]
        have hda : d * a ≤ c * b := ((div_lt_div_iff₀ hb ha).mp hgt).le
        have h_mul := mul_le_mul_of_nonneg_right hda (div_pos ht₁ hb).le
        calc
          d / b * t₁ * a = (d * a) * (t₁ / b) := by field_simp [hb.ne']
          _ ≤ (c * b) * (t₁ / b) := h_mul
          _ = t₁ * c := by field_simp [hb.ne']
      have h2 : t₁ / b = t₂ / d := by dsimp [t₂]; field_simp [hb.ne', hd.ne']
      have h3 := heq t₁ ht₁ t₂ ht₂
      rw [min_eq_right h1, min_eq_left h2.le] at h3
      have hswap : η₁ t₁ * η₂ t₂ * η₃ (t₁ / b) * η₃ (t₂ / c) = 1 := by linear_combination h3
      have hA₁' : η₁ t₁ * η₃ (t₁ / b) * η₃ (t₁ / a) = 1 := by linear_combination hA₁ t₁ ht₁
      have hA₂' : η₂ t₂ * η₃ (t₂ / d) * η₃ (t₂ / c) = 1 := by linear_combination hA₂ t₂ ht₂
      have hcanc := ring_cancel_four_prod hA₁' hA₂' hswap
      rwa [← h2] at hcanc
  have hη₃_one : ∀ u > 0, η₃ u = 1 := by
    refine eq_one_of_mul_scale_eq_one_of_pos (div_pos ha hb) hη₃_pos hη₃_top fun u hu ↦ ?_
    have hmul := hprod (a * u) (mul_pos ha hu)
    have ha1 : a * u / a = u := by field_simp [ha.ne']
    have ha2 : a * u / b = (a / b) * u := by ring
    rwa [ha1, ha2] at hmul
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, hη₃_one⟩
  · have h := hA₁ t ht
    rw [hη₃_one (t / a) (div_pos ht ha), hη₃_one (t / b) (div_pos ht hb)] at h
    simpa using h
  · have h := hA₂ t ht
    rw [hη₃_one (t / c) (div_pos ht hc), hη₃_one (t / d) (div_pos ht hd)] at h
    simpa using h

/-- Solves the four-factor min-ratio cancellation system on `(-∞, 0]`. -/
theorem eq_one_of_prod_min_ratio_eq_one_of_neg {η₁ η₂ η₃ : ℝ → ℝ} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hη₃_neg : ∀ x < 0, 0 < η₃ x)
    (hη₃_lim : ∃ L > 0, Tendsto η₃ (𝓝[<] 0) (𝓝 L))
    (hη₁_zero : η₁ 0 = 1) (hη₂_zero : η₂ 0 = 1)
    (heq : ∀ t₁ ≤ 0, ∀ t₂ ≤ 0,
      η₁ t₁ * η₂ t₂ * η₃ (min (t₁ / a) (t₂ / c)) * η₃ (min (t₁ / b) (t₂ / d)) = 1) :
    (∀ t < 0, η₁ t = 1) ∧ (∀ t < 0, η₂ t = 1) ∧ (∀ t < 0, η₃ t = 1) := by
  have hB₁ (t₁ : ℝ) (ht₁ : t₁ < 0) : η₁ t₁ * η₃ (t₁ / a) * η₃ (t₁ / b) = 1 := by
    have h := heq t₁ ht₁.le 0 le_rfl
    rw [hη₂_zero, mul_one, zero_div, zero_div,
      min_eq_left (div_neg_of_neg_of_pos ht₁ ha).le,
      min_eq_left (div_neg_of_neg_of_pos ht₁ hb).le] at h
    exact h
  have hB₂ (t₂ : ℝ) (ht₂ : t₂ < 0) : η₂ t₂ * η₃ (t₂ / c) * η₃ (t₂ / d) = 1 := by
    have h := heq 0 le_rfl t₂ ht₂.le
    rw [hη₁_zero, one_mul, zero_div, zero_div,
      min_eq_right (div_neg_of_neg_of_pos ht₂ hc).le,
      min_eq_right (div_neg_of_neg_of_pos ht₂ hd).le] at h
    exact h
  have hprod : ∀ t₁ < 0, η₃ (t₁ / a) * η₃ (t₁ / b) = 1 := by
    intro t₁ ht₁
    rcases lt_trichotomy (c / a) (d / b) with hlt | heq_ratio | hgt
    · let t₂ := (d / b) * t₁
      have ht₂ : t₂ < 0 := mul_neg_of_pos_of_neg (div_pos hd hb) ht₁
      have h1 : t₂ / c ≤ t₁ / a := by
        dsimp [t₂]
        rw [div_le_div_iff₀ hc ha]
        have hcb : c * b ≤ d * a := ((div_lt_div_iff₀ ha hb).mp hlt).le
        have h_mul := mul_le_mul_of_nonpos_right hcb (div_neg_of_neg_of_pos ht₁ hb).le
        calc
          d / b * t₁ * a = (d * a) * (t₁ / b) := by field_simp [hb.ne']
          _ ≤ (c * b) * (t₁ / b) := h_mul
          _ = t₁ * c := by field_simp [hb.ne']
      have h2 : t₁ / b = t₂ / d := by dsimp [t₂]; field_simp [hb.ne', hd.ne']
      have h3 := heq t₁ ht₁.le t₂ ht₂.le
      rw [min_eq_right h1, min_eq_left h2.le] at h3
      have hswap : η₁ t₁ * η₂ t₂ * η₃ (t₁ / b) * η₃ (t₂ / c) = 1 := by linear_combination h3
      have hB₁' : η₁ t₁ * η₃ (t₁ / b) * η₃ (t₁ / a) = 1 := by linear_combination hB₁ t₁ ht₁
      have hB₂' : η₂ t₂ * η₃ (t₂ / d) * η₃ (t₂ / c) = 1 := by linear_combination hB₂ t₂ ht₂
      have hcanc := ring_cancel_four_prod hB₁' hB₂' hswap
      rwa [← h2] at hcanc
    · let r₀ := c / a
      have h1_eq_one : ∀ t < 0, η₁ t = 1 := fun t ht ↦ by
        let t₂ := 2 * r₀ * t
        have ht₂ : t₂ < 0 := mul_neg_of_pos_of_neg (by dsimp [r₀]; positivity) ht
        have hm₁ : t₂ / c ≤ t / a := by
          dsimp [t₂, r₀]
          calc
            2 * (c / a) * t / c = 2 * (t / a) := by field_simp [ha.ne', hc.ne']
            _ ≤ t / a := by
              rw [two_mul]
              exact add_le_of_nonpos_left (div_neg_of_neg_of_pos ht ha).le
        have hm₂ : t₂ / d ≤ t / b := by
          dsimp [t₂, r₀]
          rw [heq_ratio]
          calc
            2 * (d / b) * t / d = 2 * (t / b) := by field_simp [hb.ne', hd.ne']
            _ ≤ t / b := by
              rw [two_mul]
              exact add_le_of_nonpos_left (div_neg_of_neg_of_pos ht hb).le
        have h3 := heq t ht.le t₂ ht₂.le
        rw [min_eq_right hm₁, min_eq_right hm₂] at h3
        have h2 := hB₂ t₂ ht₂
        linear_combination h3 - η₁ t * h2
      have h1 := hB₁ t₁ ht₁
      rwa [h1_eq_one t₁ ht₁, one_mul] at h1
    · let t₂ := (c / a) * t₁
      have ht₂ : t₂ < 0 := mul_neg_of_pos_of_neg (div_pos hc ha) ht₁
      have h1 : t₁ / a = t₂ / c := by dsimp [t₂]; field_simp [ha.ne', hc.ne']
      have h2 : t₂ / d ≤ t₁ / b := by
        dsimp [t₂]
        rw [div_le_div_iff₀ hd hb]
        have hda : d * a ≤ c * b := ((div_lt_div_iff₀ hb ha).mp hgt).le
        have h_mul := mul_le_mul_of_nonpos_right hda (div_neg_of_neg_of_pos ht₁ ha).le
        calc
          c / a * t₁ * b = (c * b) * (t₁ / a) := by field_simp [ha.ne']
          _ ≤ (d * a) * (t₁ / a) := h_mul
          _ = t₁ * d := by field_simp [ha.ne']
      have h3 := heq t₁ ht₁.le t₂ ht₂.le
      rw [min_eq_left h1.le, min_eq_right h2] at h3
      have hcanc := ring_cancel_four_prod (hB₁ t₁ ht₁) (hB₂ t₂ ht₂) h3
      rw [← h1] at hcanc
      linear_combination hcanc
  have hη₃_one : ∀ u < 0, η₃ u = 1 := by
    refine eq_one_of_mul_scale_eq_one_of_neg (div_pos ha hb) hη₃_neg hη₃_lim fun u hu ↦ ?_
    have hmul := hprod (a * u) (mul_neg_of_pos_of_neg ha hu)
    have ha1 : a * u / a = u := by field_simp [ha.ne']
    have ha2 : a * u / b = (a / b) * u := by ring
    rwa [ha1, ha2] at hmul
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, hη₃_one⟩
  · have h := hB₁ t ht
    rw [hη₃_one (t / a) (div_neg_of_neg_of_pos ht ha),
      hη₃_one (t / b) (div_neg_of_neg_of_pos ht hb)] at h
    simpa using h
  · have h := hB₂ t ht
    rw [hη₃_one (t / c) (div_neg_of_neg_of_pos ht hc),
      hη₃_one (t / d) (div_neg_of_neg_of_pos ht hd)] at h
    simpa using h

/-- Solves the four-factor min-ratio cancellation system globally on `ℝ`. -/
theorem eq_one_of_prod_min_ratio_eq_one_real {η₁ η₂ η₃ : ℝ → ℝ} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hη₃_pos : ∀ x : ℝ, 0 < η₃ x)
    (hη₁_top : Tendsto η₁ atTop (𝓝 1)) (hη₂_top : Tendsto η₂ atTop (𝓝 1))
    (hη₃_top : Tendsto η₃ atTop (𝓝 1))
    (hη₁_zero : Tendsto η₁ (𝓝[>] 0) (𝓝 (η₁ 0)))
    (hη₂_zero : Tendsto η₂ (𝓝[>] 0) (𝓝 (η₂ 0)))
    (hη₃_zero : Tendsto η₃ (𝓝[>] 0) (𝓝 (η₃ 0)))
    (hη₃_lim : ∃ L > 0, Tendsto η₃ (𝓝[<] 0) (𝓝 L))
    (heq : ∀ t₁ t₂ : ℝ,
      η₁ t₁ * η₂ t₂ * η₃ (min (t₁ / a) (t₂ / c)) * η₃ (min (t₁ / b) (t₂ / d)) = 1) :
    (∀ t : ℝ, η₁ t = 1) ∧ (∀ t : ℝ, η₂ t = 1) ∧ (∀ t : ℝ, η₃ t = 1) := by
  have hpos := eq_one_of_prod_min_ratio_eq_one_of_pos ha hb hc hd (fun x _ ↦ hη₃_pos x)
    hη₁_top hη₂_top hη₃_top (fun t₁ _ t₂ _ ↦ heq t₁ t₂)
  have h1_0 : η₁ 0 = 1 := tendsto_nhds_unique hη₁_zero
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hpos.1 t ht).symm))
  have h2_0 : η₂ 0 = 1 := tendsto_nhds_unique hη₂_zero
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hpos.2.1 t ht).symm))
  have h3_0 : η₃ 0 = 1 := tendsto_nhds_unique hη₃_zero
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hpos.2.2 t ht).symm))
  have hneg := eq_one_of_prod_min_ratio_eq_one_of_neg ha hb hc hd (fun x _ ↦ hη₃_pos x)
    hη₃_lim h1_0 h2_0 (fun t₁ _ t₂ _ ↦ heq t₁ t₂)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hneg.1 t ht
    · exact h1_0
    · exact hpos.1 t ht
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hneg.2.1 t ht
    · exact h2_0
    · exact hpos.2.1 t ht
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hneg.2.2 t ht
    · exact h3_0
    · exact hpos.2.2 t ht

end PaperLib.ProbabilityTheory
