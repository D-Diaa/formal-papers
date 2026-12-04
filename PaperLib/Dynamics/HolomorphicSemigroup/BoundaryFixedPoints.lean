module

public import PaperLib.Dynamics.HolomorphicSemigroup.SpectralValue

import PaperLib.Analysis.Complex.ConformalDistortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Herglotz

/-!
# Boundary Fixed Points, Regular Backward Orbits, and Inscribed Horizontal Strips

This module develops the theory of boundary fixed points and repelling fixed points for continuous
one-parameter holomorphic semigroups on `Metric.ball (0 : ℂ) 1` (Bracci–Contreras–Díaz-Madrigal
2020, Chapter 13):

1. **Boundary Fixed Points and Repelling Fixed Points**:
   - `Complex.IsBoundaryFixedPt φ σ`: `φ` is a holomorphic semigroup, `‖σ‖ = 1`, and `φ t` has
     nontangential limit `σ` at `σ` for all `t ≥ 0`.
   - `Complex.IsRepellingFixedPt φ σ`: `IsBoundaryFixedPt φ σ` and `φ 1` has finite angular
     derivative `c > 1` at `σ`.
   - `Complex.IsNonEllipticSemigroup.denjoyWolffPt_isBoundaryFixedPt`,
     `Complex.IsNonEllipticSemigroup.not_isRepellingFixedPt_denjoyWolffPt`, and
     `Complex.IsRepellingFixedPt.ne_denjoyWolffPt`.
   - Concrete positive and negative witnesses via the conjugated hyperbolic scaling group
     `t ↦ cayleyUHPToDisk (exp t * cayleyDiskToUHP ·)` and `expNegSemigroup`.
2. **Poggi-Corradini Regular Backward Orbit**:
   - `Complex.exists_backwardOrbit_of_hasAngularDerivAt_gt_one`: every holomorphic self-map `f` of
     `Metric.ball (0 : ℂ) 1` with angular derivative `c > 1` at a boundary fixed point `σ` admits a
     backward orbit `(z n)` in `ball 0 1` with bounded hyperbolic step
     `TauCeti.hyperbolicDist (z n) (z (n + 1)) ≤ M` and `z n → σ`.
3. **Repelling Fixed Points Force an Inscribed Horizontal Strip**:
   - `Complex.IsRepellingFixedPt.exists_strip_subset_koenigsDomain`: if a non-elliptic semigroup `φ`
     has a repelling fixed point `σ`, then its Koenigs domain `koenigsDomain φ` contains a full
     horizontal strip `{w : ℂ | y₁ < w.im ∧ w.im < y₂}` with `y₁ < y₂`.

## Main declarations

- `Complex.IsBoundaryFixedPt`, `Complex.isBoundaryFixedPt_def`, `Complex.isBoundaryFixedPt_iff`
- `Complex.IsRepellingFixedPt`, `Complex.isRepellingFixedPt_def`, `Complex.isRepellingFixedPt_iff`
- `Complex.IsNonEllipticSemigroup.denjoyWolffPt_isBoundaryFixedPt`,
  `Complex.IsNonEllipticSemigroup.not_isRepellingFixedPt_denjoyWolffPt`,
  `Complex.IsRepellingFixedPt.ne_denjoyWolffPt`
- `Complex.exists_isRepellingFixedPt_and_not_isBoundaryFixedPt`
- `Complex.exists_backwardOrbit_of_hasAngularDerivAt_gt_one`
- `Complex.IsRepellingFixedPt.exists_strip_subset_koenigsDomain`
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Boundary Fixed Points and Repelling Fixed Points -/

section BoundaryFixedPoints

/-- A boundary point `σ` on the unit circle is a **boundary fixed point** of a holomorphic
semigroup `φ` on `Metric.ball (0 : ℂ) 1` if `φ` is a holomorphic semigroup, `‖σ‖ = 1`, and `φ t`
has nontangential limit `σ` at `σ` for every `t ≥ 0`. -/
@[expose] def IsBoundaryFixedPt (φ : ℝ → ℂ → ℂ) (σ : ℂ) : Prop :=
  IsHolomorphicSemigroup φ ∧ ‖σ‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → HasNontangentialLimit (φ t) σ σ

/-- Definitional formula for `Complex.IsBoundaryFixedPt`. -/
theorem isBoundaryFixedPt_def (φ : ℝ → ℂ → ℂ) (σ : ℂ) :
    IsBoundaryFixedPt φ σ ↔
      IsHolomorphicSemigroup φ ∧ ‖σ‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → HasNontangentialLimit (φ t) σ σ :=
  Iff.rfl

/-- Characterization of `Complex.IsBoundaryFixedPt`. -/
@[simp, grind =]
theorem isBoundaryFixedPt_iff {φ : ℝ → ℂ → ℂ} {σ : ℂ} :
    IsBoundaryFixedPt φ σ ↔
      IsHolomorphicSemigroup φ ∧ ‖σ‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → HasNontangentialLimit (φ t) σ σ :=
  Iff.rfl

/-- A boundary fixed point `σ` of a holomorphic semigroup `φ` is a **repelling fixed point** if
`φ 1` has finite angular derivative `c > 1` at `σ`. -/
@[expose] def IsRepellingFixedPt (φ : ℝ → ℂ → ℂ) (σ : ℂ) : Prop :=
  IsBoundaryFixedPt φ σ ∧ ∃ c : ℝ, 1 < c ∧ HasAngularDerivAt (φ 1) σ σ (c : ℂ)

/-- Definitional formula for `Complex.IsRepellingFixedPt`. -/
theorem isRepellingFixedPt_def (φ : ℝ → ℂ → ℂ) (σ : ℂ) :
    IsRepellingFixedPt φ σ ↔
      IsBoundaryFixedPt φ σ ∧ ∃ c : ℝ, 1 < c ∧ HasAngularDerivAt (φ 1) σ σ (c : ℂ) :=
  Iff.rfl

/-- Characterization of `Complex.IsRepellingFixedPt`. -/
@[simp, grind =]
theorem isRepellingFixedPt_iff {φ : ℝ → ℂ → ℂ} {σ : ℂ} :
    IsRepellingFixedPt φ σ ↔
      IsBoundaryFixedPt φ σ ∧ ∃ c : ℝ, 1 < c ∧ HasAngularDerivAt (φ 1) σ σ (c : ℂ) :=
  Iff.rfl

/-- The Denjoy–Wolff point `denjoyWolffPt φ` of any non-elliptic holomorphic semigroup `φ` is a
boundary fixed point of `φ`. -/
theorem IsNonEllipticSemigroup.denjoyWolffPt_isBoundaryFixedPt {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    IsBoundaryFixedPt φ (denjoyWolffPt φ) :=
  ⟨hφ.isHolomorphicSemigroup, hφ.denjoyWolffPt_spec.1,
    fun _ ht ↦ (hφ.hasAngularDerivAt_denjoyWolffPt ht).1.hasNontangentialLimit⟩

/-- The Denjoy–Wolff point of a non-elliptic holomorphic semigroup is never a repelling fixed
point. -/
theorem IsNonEllipticSemigroup.not_isRepellingFixedPt_denjoyWolffPt {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    ¬ IsRepellingFixedPt φ (denjoyWolffPt φ) := by
  rintro ⟨_, c, hc1, hang⟩
  have hceq := ofReal_injective
    (hang.unique_deriv (hφ.hasAngularDerivAt_denjoyWolffPt zero_le_one).1)
  have hle := Real.exp_le_one_iff.mpr
    (by linarith [spectralValue_nonneg φ] : -spectralValue φ * 1 ≤ 0)
  linarith

/-- Every repelling fixed point of a non-elliptic semigroup is distinct from its Denjoy–Wolff
point. -/
theorem IsRepellingFixedPt.ne_denjoyWolffPt {φ : ℝ → ℂ → ℂ} {σ : ℂ}
    (hφ : IsNonEllipticSemigroup φ) (hrep : IsRepellingFixedPt φ σ) :
    σ ≠ denjoyWolffPt φ := by
  rintro rfl; exact hφ.not_isRepellingFixedPt_denjoyWolffPt hrep

/-- Positive and negative witnesses for `Complex.IsBoundaryFixedPt` and
`Complex.IsRepellingFixedPt`: the conjugated hyperbolic scaling group on the upper half-plane
fixes `-1` repellingly and `1 = denjoyWolffPt φ` non-repellingly, while `expNegSemigroup` does not
have `1` as a boundary fixed point. -/
theorem exists_isRepellingFixedPt_and_not_isBoundaryFixedPt :
    (∃ φ : ℝ → ℂ → ℂ, IsNonEllipticSemigroup φ ∧ IsRepellingFixedPt φ (-1) ∧
      IsBoundaryFixedPt φ 1 ∧ ¬ IsRepellingFixedPt φ 1) ∧
    (¬ IsBoundaryFixedPt expNegSemigroup 1 ∧ ¬ IsRepellingFixedPt expNegSemigroup 1) := by
  constructor
  · let φ : ℝ → ℂ → ℂ := fun t z ↦ cayleyUHPToDisk ((Real.exp t : ℂ) * cayleyDiskToUHP z)
    have hmul_im : ∀ (t : ℝ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        0 < ((Real.exp t : ℂ) * cayleyDiskToUHP z).im := fun t z hz ↦ by
      rw [im_ofReal_mul]; exact mul_pos (Real.exp_pos t) (bijOn_cayleyDiskToUHP.mapsTo hz)
    have hadd_ne : ∀ (t : ℝ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        (Real.exp t : ℂ) * cayleyDiskToUHP z + I ≠ 0 := fun t z hz h0 ↦ by
      have := congrArg Complex.im h0; simp only [add_im, I_im, zero_im] at this
      linarith [hmul_im t hz]
    have hφ_semi : IsHolomorphicSemigroup φ := by
      refine isHolomorphicSemigroup_iff.mpr ⟨fun t _ ↦
        ⟨differentiableOn_cayleyUHPToDisk.comp
          (differentiableOn_cayleyDiskToUHP.const_mul (Real.exp t : ℂ)) (fun z hz ↦ hmul_im t hz),
        fun z hz ↦ bijOn_cayleyUHPToDisk.mapsTo (hmul_im t hz)⟩,
        fun z hz ↦ by
          dsimp [φ]; rw [Real.exp_zero, ofReal_one, one_mul]
          exact cayleyUHPToDisk_cayleyDiskToUHP (by rintro rfl; simp at hz),
        fun t _ s _ z hz ↦ by
          dsimp [φ]
          rw [cayleyDiskToUHP_cayleyUHPToDisk (hadd_ne s hz), ← mul_assoc, ← ofReal_mul,
            ← Real.exp_add], ?_⟩
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K hK_sub hK_cpt; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have hcont : ContinuousOn (fun p : ℝ × ℂ ↦ φ p.1 p.2) (Icc 0 1 ×ˢ K) :=
        differentiableOn_cayleyUHPToDisk.continuousOn.comp
          ((Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp continuous_fst)).continuousOn.mul
            (differentiableOn_cayleyDiskToUHP.continuousOn.comp continuous_snd.continuousOn
              fun p hp ↦ hK_sub hp.2))
          fun p hp ↦ hmul_im p.1 (hK_sub hp.2)
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod hK_cpt).uniformContinuousOn_of_continuous hcont) ε hε
      filter_upwards [Ico_mem_nhdsGE (lt_min one_pos hδ)] with t ht z hz
      have hdist : dist ((0 : ℝ), z) (t, z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonpos (by linarith [ht.1])]
        exact lt_of_lt_of_le (by linarith [ht.2]) (min_le_right _ _)
      have h0z : φ 0 z = z := by
        dsimp [φ]; rw [Real.exp_zero, ofReal_one, one_mul]
        exact cayleyUHPToDisk_cayleyDiskToUHP fun h ↦ by
          have hlt := mem_ball_zero_iff.mp (hK_sub hz)
          rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      simpa only [id, h0z] using hδ_spec (0, z) ⟨⟨le_rfl, zero_le_one⟩, hz⟩ (t, z)
        ⟨⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩, hz⟩ hdist
    have hφ_ne : IsNonEllipticSemigroup φ :=
      isNonEllipticSemigroup_iff.mpr ⟨hφ_semi, fun z hz ↦ ⟨1, one_pos, fun heq ↦ by
        have h1 := congrArg cayleyDiskToUHP heq
        dsimp [φ] at h1; rw [cayleyDiskToUHP_cayleyUHPToDisk (hadd_ne 1 hz)] at h1
        have hexp_ne : (Real.exp 1 : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          linarith [ofReal_injective (h.trans ofReal_one.symm),
            Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        have hcz0 := (mul_eq_zero.mp (show ((Real.exp 1 : ℂ) - 1) * cayleyDiskToUHP z = 0 by
          linear_combination h1)).resolve_left hexp_ne
        have him : 0 < (cayleyDiskToUHP z).im := bijOn_cayleyDiskToUHP.mapsTo hz
        rw [hcz0] at him; simp at him⟩⟩
    have hden_ne : ∀ (t : ℝ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        (Real.exp t : ℂ) * (1 + z) + (1 - z) ≠ 0 := fun t z hz h0 ↦ by
      have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := mem_ball_zero_iff.mp hz; rw [← h, norm_one] at this; exact lt_irrefl 1 this
      refine hadd_ne t hz ?_
      rw [cayleyDiskToUHP_def,
        show (Real.exp t : ℂ) * (I * ((1 + z) / (1 - z))) + I =
          I * ((Real.exp t : ℂ) * (1 + z) + (1 - z)) / (1 - z) by field_simp [hz1],
        h0, mul_zero, zero_div]
    have hφ_alg : ∀ (t : ℝ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        φ t z = ((Real.exp t : ℂ) * (1 + z) - (1 - z)) /
          ((Real.exp t : ℂ) * (1 + z) + (1 - z)) := fun t z hz ↦ by
      have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := mem_ball_zero_iff.mp hz; rw [← h, norm_one] at this; exact lt_irrefl 1 this
      dsimp [φ]; rw [cayleyUHPToDisk_def, cayleyDiskToUHP_def]
      field_simp [hz1, hden_ne t hz, I_ne_zero]
    have hang_neg1 : ∀ t : ℝ, HasAngularDerivAt (φ t) (-1) (-1) (Real.exp t : ℂ) := fun t ↦ by
      refine hasAngularDerivAt_iff.mpr
        ⟨by simp, by simp, hasNontangentialLimit_iff.mpr fun M _ ↦ ?_⟩
      have hcont : ContinuousAt
          (fun z : ℂ ↦ 2 * (Real.exp t : ℂ) / ((Real.exp t : ℂ) * (1 + z) + (1 - z))) (-1) :=
        continuousAt_const.div
          ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).add
            (continuousAt_const.sub continuousAt_id)) (by norm_num)
      have hval : 2 * (Real.exp t : ℂ) / ((Real.exp t : ℂ) * (1 + (-1)) + (1 - (-1))) =
          (Real.exp t : ℂ) := by ring
      have hlim : Tendsto
          (fun z : ℂ ↦ 2 * (Real.exp t : ℂ) / ((Real.exp t : ℂ) * (1 + z) + (1 - z)))
          (𝓝[stolzRegion (-1) M] (-1)) (𝓝 (Real.exp t : ℂ)) := by
        convert hcont.tendsto.mono_left nhdsWithin_le_nhds; exact hval.symm
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_b : z ∈ ball (0 : ℂ) 1 := (mem_stolzRegion_iff.mp hz).1
      have hz1 : -1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have hlt := mem_ball_zero_iff.mp hz_b
        rw [← h, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hd := hden_ne t hz_b
      rw [hφ_alg t hz_b, div_eq_div_iff hd hz1]
      have hnum : -1 - ((Real.exp t : ℂ) * (1 + z) - (1 - z)) /
          ((Real.exp t : ℂ) * (1 + z) + (1 - z)) =
          -2 * (Real.exp t : ℂ) * (1 + z) / ((Real.exp t : ℂ) * (1 + z) + (1 - z)) := by
        field_simp [hd]; ring
      rw [hnum]; field_simp [hd]; ring
    have hrep_neg1 : IsRepellingFixedPt φ (-1) :=
      ⟨⟨hφ_semi, by simp, fun t _ ↦ (hang_neg1 t).hasNontangentialLimit⟩,
        Real.exp 1, by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)], hang_neg1 1⟩
    have hdw_eq : denjoyWolffPt φ = 1 := by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hinv0 := tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
      have hreal : Tendsto (fun t : ℝ ↦ (1 - (Real.exp t)⁻¹) / (1 + (Real.exp t)⁻¹))
          atTop (𝓝 1) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hinv0) (by norm_num)
        rwa [sub_zero, add_zero, div_one] at h
      have h2 : Tendsto (fun t : ℝ ↦ φ t 0) atTop (𝓝 (1 : ℂ)) := by
        refine ((continuous_ofReal.tendsto 1).comp hreal).congr fun t ↦ ?_
        dsimp only [Function.comp_apply]
        rw [hφ_alg t h0, add_zero, sub_zero, mul_one, ofReal_div, ofReal_sub, ofReal_add,
          ofReal_one, ofReal_inv]
        have hp : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos t).ne'
        have hd1 : (Real.exp t : ℂ) + 1 ≠ 0 := by
          exact_mod_cast (by positivity : Real.exp t + 1 ≠ 0)
        have hd2 : (1 : ℂ) + (Real.exp t : ℂ)⁻¹ ≠ 0 := by
          exact_mod_cast (by positivity : 1 + (Real.exp t)⁻¹ ≠ 0)
        field_simp [hp, hd1, hd2]
      exact tendsto_nhds_unique (hφ_ne.tendsto_denjoyWolffPt h0) h2
    exact ⟨φ, hφ_ne, hrep_neg1, hdw_eq ▸ hφ_ne.denjoyWolffPt_isBoundaryFixedPt,
      hdw_eq ▸ hφ_ne.not_isRepellingFixedPt_denjoyWolffPt⟩
  · have hnot : ¬ IsBoundaryFixedPt expNegSemigroup 1 := fun ⟨_, _, hlim⟩ ↦ by
      have hlim_exp : Tendsto (fun r : ℝ ↦ expNegSemigroup 1 ((r : ℂ) * 1))
          (𝓝[<] 1) (𝓝 ((Real.exp (-1) : ℝ) : ℂ)) := by
        simpa [expNegSemigroup_apply, mul_one] using
          (tendsto_const_nhds (x := (Real.exp (-1) : ℂ))).mul
            ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
      have heq := ofReal_injective (tendsto_nhds_unique hlim_exp
        ((hlim 1 zero_le_one).tendsto_radial norm_one))
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    exact ⟨hnot, fun h ↦ hnot h.1⟩

end BoundaryFixedPoints

/-! ### Section 2: Poggi-Corradini Regular Backward Orbit -/

section BackwardOrbit

private lemma re_cayley_eq_of_norm_eq_one {σ z : ℂ} (hσ : ‖σ‖ = 1) :
    ((σ + z) / (σ - z)).re = (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2 := by
  rw [div_re, normSq_eq_norm_sq, ← add_div]; congr 1
  have hσ2 := Complex.normSq_apply σ; rw [Complex.normSq_eq_norm_sq, hσ] at hσ2
  have hz2 := Complex.normSq_apply z; rw [Complex.normSq_eq_norm_sq] at hz2
  simp only [add_re, add_im, sub_re, sub_im]; nlinarith

private lemma cayleyInv_mem_ball {σ w : ℂ} (hσ : ‖σ‖ = 1) (hw : 0 < w.re) :
    σ * ((w - 1) / (w + 1)) ∈ ball (0 : ℂ) 1 := by
  have hadd : w + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hsq : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im]; nlinarith
  rw [mem_ball_zero_iff, norm_mul, hσ, one_mul, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hadd)).mpr
    (by nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)])

private lemma sinh_hyperbolicDist_cayleyInv {σ w₁ w₂ : ℂ} (hσ : ‖σ‖ = 1)
    (hw₁ : 0 < w₁.re) (hw₂ : 0 < w₂.re) :
    Real.sinh (TauCeti.hyperbolicDist (σ * ((w₁ - 1) / (w₁ + 1))) (σ * ((w₂ - 1) / (w₂ + 1)))) =
      ‖w₁ - w₂‖ / (2 * Real.sqrt (w₁.re * w₂.re)) := by
  have hadd₁ : w₁ + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hadd₂ : w₂ + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hdef : ∀ {w : ℂ}, 0 < w.re →
      1 - ‖σ * ((w - 1) / (w + 1))‖ ^ 2 = 4 * w.re / ‖w + 1‖ ^ 2 := fun {w} hw ↦ by
    have ha : w + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
    rw [norm_mul, hσ, one_mul, norm_div, div_pow,
      one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]
    congr 1; rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]; ring
  have hdiff : ‖σ * ((w₁ - 1) / (w₁ + 1)) - σ * ((w₂ - 1) / (w₂ + 1))‖ =
      2 * ‖w₁ - w₂‖ / (‖w₁ + 1‖ * ‖w₂ + 1‖) := by
    rw [show σ * ((w₁ - 1) / (w₁ + 1)) - σ * ((w₂ - 1) / (w₂ + 1)) =
      2 * σ * (w₁ - w₂) / ((w₁ + 1) * (w₂ + 1)) by field_simp [hadd₁, hadd₂]; ring,
      norm_div, norm_mul, norm_mul, Complex.norm_ofNat, hσ, mul_one, norm_mul]
  have hsqrt : Real.sqrt ((1 - ‖σ * ((w₁ - 1) / (w₁ + 1))‖ ^ 2) *
      (1 - ‖σ * ((w₂ - 1) / (w₂ + 1))‖ ^ 2)) =
      4 * Real.sqrt (w₁.re * w₂.re) / (‖w₁ + 1‖ * ‖w₂ + 1‖) := by
    rw [hdef hw₁, hdef hw₂, show (4 * w₁.re / ‖w₁ + 1‖ ^ 2) * (4 * w₂.re / ‖w₂ + 1‖ ^ 2) =
        ((4 : ℝ) ^ 2 * (w₁.re * w₂.re)) / (‖w₁ + 1‖ * ‖w₂ + 1‖) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)]
  rw [TauCeti.sinh_hyperbolicDist (mem_ball_zero_iff.mp (cayleyInv_mem_ball hσ hw₁))
    (mem_ball_zero_iff.mp (cayleyInv_mem_ball hσ hw₂)), hdiff, hsqrt]
  have hsq : Real.sqrt (w₁.re * w₂.re) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hw₁ hw₂)).ne'
  field_simp [norm_ne_zero_iff.mpr hadd₁, norm_ne_zero_iff.mpr hadd₂, hsq]; ring

private lemma cayley_herglotz_kernel_eq {σ ζ w : ℂ} (hσ : ‖σ‖ = 1) (hζ : ‖ζ‖ = 1)
    (hζ_ne : ζ ≠ σ) (hw : 0 < w.re) :
    let s : ℝ := ((σ + ζ) / (σ - ζ)).im
    (ζ + σ * ((w - 1) / (w + 1))) / (ζ - σ * ((w - 1) / (w + 1))) =
      (1 - I * (s : ℂ) * w) / (w - I * (s : ℂ)) := by
  intro s
  have hσ_sub : σ - ζ ≠ 0 := sub_ne_zero.mpr hζ_ne.symm
  have hw1 : w + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hre0 : ((σ + ζ) / (σ - ζ)).re = 0 := by
    rw [re_cayley_eq_of_norm_eq_one hσ, hζ]; norm_num
  have hsum_eq : σ + ζ = I * (s : ℂ) * (σ - ζ) := by
    rw [← (show (σ + ζ) / (σ - ζ) = I * (s : ℂ) by apply Complex.ext <;> simp [s, hre0]),
      div_mul_cancel₀ _ hσ_sub]
  have hden_r : w - I * (s : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hden_l : ζ - σ * ((w - 1) / (w + 1)) ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
    have hlt := mem_ball_zero_iff.mp (cayleyInv_mem_ball hσ hw)
    rw [← h0, hζ] at hlt; exact lt_irrefl 1 hlt
  rw [div_eq_div_iff hden_l hden_r]
  have h1 : (ζ + σ * ((w - 1) / (w + 1))) * (w + 1) = (σ + ζ) * w + (ζ - σ) := by
    field_simp [hw1]; ring
  have h2 : (ζ - σ * ((w - 1) / (w + 1))) * (w + 1) = (ζ - σ) * w + (σ + ζ) := by
    field_simp [hw1]; ring
  have h3 : ((ζ + σ * ((w - 1) / (w + 1))) * (w - I * (s : ℂ)) -
      (1 - I * (s : ℂ) * w) * (ζ - σ * ((w - 1) / (w + 1)))) * (w + 1) = 0 := by
    calc _ = ((ζ + σ * ((w - 1) / (w + 1))) * (w + 1)) * (w - I * (s : ℂ)) -
          (1 - I * (s : ℂ) * w) * ((ζ - σ * ((w - 1) / (w + 1))) * (w + 1)) := by ring
      _ = ((σ + ζ) * w + (ζ - σ)) * (w - I * (s : ℂ)) -
          (1 - I * (s : ℂ) * w) * ((ζ - σ) * w + (σ + ζ)) := by rw [h1, h2]
      _ = (I * (s : ℂ) * (σ - ζ) * w + (ζ - σ)) * (w - I * (s : ℂ)) -
          (1 - I * (s : ℂ) * w) * ((ζ - σ) * w + I * (s : ℂ) * (σ - ζ)) := by rw [hsum_eq]
      _ = 0 := by ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hw1)

private lemma cone_norm_le_two_re {w : ℂ} (hre : 0 < w.re) (him : |w.im| ≤ w.re) :
    ‖w‖ ≤ 2 * w.re := by
  have hsq : ‖w‖ ^ 2 ≤ (2 * w.re) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    nlinarith [sq_abs w.im, (sq_le_sq₀ (abs_nonneg w.im) hre.le).mpr him]
  nlinarith [norm_nonneg w]

private lemma cone_kernel_bounds {w : ℂ} (hre : 0 < w.re) (him : |w.im| ≤ w.re) (s : ℝ) :
    ‖(1 - I * (s : ℂ) * w) / (w * (w - I * (s : ℂ)))‖ ≤ 2 / ‖w‖ ^ 2 + 2 * (|s| / ‖w‖) ∧
    ‖(1 - I * (s : ℂ) * w) / (w * (w - I * (s : ℂ)))‖ ≤ 2 / ‖w‖ ^ 2 + 3 ∧
    |((1 - I * (s : ℂ) * w) / (w * (w - I * (s : ℂ)))).im| ≤
      2 / ‖w‖ ^ 2 + 4 * min (|s| / ‖w‖) (‖w‖ / |s|) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0] at hre; simp at hre
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hre_ge : ‖w‖ / 2 ≤ w.re := by linarith [cone_norm_le_two_re hre him]
  have hden_ne : w - I * (s : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hden_ge_half : ‖w‖ / 2 ≤ ‖w - I * (s : ℂ)‖ :=
    hre_ge.trans ((show w.re = (w - I * (s : ℂ)).re by simp) ▸ Complex.re_le_norm _)
  have hformA : (1 - I * (s : ℂ) * w) / (w * (w - I * (s : ℂ))) =
      1 / (w * (w - I * (s : ℂ))) - I * (s : ℂ) / (w - I * (s : ℂ)) := by
    field_simp [hw_ne, hden_ne]
  have hformB : (1 - I * (s : ℂ) * w) / (w * (w - I * (s : ℂ))) =
      1 / (w * (w - I * (s : ℂ))) + 1 - w / (w - I * (s : ℂ)) := by
    field_simp [hw_ne, hden_ne]; ring
  have hterm1 : ‖1 / (w * (w - I * (s : ℂ)))‖ ≤ 2 / ‖w‖ ^ 2 := by
    rw [norm_div, norm_one, norm_mul]
    calc 1 / (‖w‖ * ‖w - I * (s : ℂ)‖) ≤ 1 / (‖w‖ ^ 2 / 2) :=
          one_div_le_one_div_of_le (by positivity)
            (by rw [sq]; linarith [mul_le_mul_of_nonneg_left hden_ge_half hr_pos.le])
      _ = 2 / ‖w‖ ^ 2 := by field_simp [hr_pos.ne']
  have hbdA : ‖(1 - I * (s : ℂ) * w) / (w * (w - I * (s : ℂ)))‖ ≤
      2 / ‖w‖ ^ 2 + 2 * (|s| / ‖w‖) := by
    rw [hformA]
    have h2 : ‖I * (s : ℂ) / (w - I * (s : ℂ))‖ ≤ 2 * (|s| / ‖w‖) := by
      rw [norm_div, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |s| / ‖w - I * (s : ℂ)‖ ≤ |s| / (‖w‖ / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg s) (half_pos hr_pos) hden_ge_half
        _ = 2 * (|s| / ‖w‖) := by field_simp [hr_pos.ne']
    exact (norm_sub_le _ _).trans (add_le_add hterm1 h2)
  have hq_two : ‖w / (w - I * (s : ℂ))‖ ≤ 2 := by
    rw [norm_div]
    calc ‖w‖ / ‖w - I * (s : ℂ)‖ ≤ ‖w‖ / (‖w‖ / 2) :=
          div_le_div_of_nonneg_left hr_pos.le (half_pos hr_pos) hden_ge_half
      _ = 2 := by field_simp [hr_pos.ne']
  have hbdB : ‖(1 - I * (s : ℂ) * w) / (w * (w - I * (s : ℂ)))‖ ≤ 2 / ‖w‖ ^ 2 + 3 := by
    rw [hformB]
    have h1 := norm_sub_le (1 / (w * (w - I * (s : ℂ))) + 1) (w / (w - I * (s : ℂ)))
    have h2 := norm_add_le (1 / (w * (w - I * (s : ℂ)))) (1 : ℂ)
    rw [norm_one] at h2
    linarith
  refine ⟨hbdA, hbdB, ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; simp only [abs_zero, zero_div, div_zero, min_self, mul_zero, add_zero]
    exact (Complex.abs_im_le_norm _).trans (by simpa using hbdA)
  have hs_pos : 0 < |s| := abs_pos.mpr hs0
  by_cases hle : |s| ≤ ‖w‖
  · rw [min_eq_left ((div_le_div_iff₀ hr_pos hs_pos).mpr (by nlinarith))]
    exact (Complex.abs_im_le_norm _).trans (by linarith [hbdA, show 0 ≤ |s| / ‖w‖ by positivity])
  · push Not at hle
    rw [min_eq_right ((div_le_div_iff₀ hs_pos hr_pos).mpr (by nlinarith))]
    have him_eq : ((1 - I * (s : ℂ) * w) / (w * (w - I * (s : ℂ)))).im =
        (1 / (w * (w - I * (s : ℂ))) - w / (w - I * (s : ℂ))).im := by rw [hformB]; simp
    rw [him_eq]
    have hsub_le : |(1 / (w * (w - I * (s : ℂ))) - w / (w - I * (s : ℂ))).im| ≤
        2 / ‖w‖ ^ 2 + ‖w / (w - I * (s : ℂ))‖ :=
      ((Complex.abs_im_le_norm _).trans (norm_sub_le _ _)).trans (by linarith)
    by_cases h2 : |s| ≤ 2 * ‖w‖
    · have : 2 ≤ 4 * (‖w‖ / |s|) := by rw [mul_div_assoc', le_div_iff₀ hs_pos]; linarith
      linarith
    · push Not at h2
      have hden_ge_s : |s| / 2 ≤ ‖w - I * (s : ℂ)‖ := by
        have hrev : ‖I * (s : ℂ)‖ - ‖w‖ ≤ ‖w - I * (s : ℂ)‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hrev; linarith
      have hq : ‖w / (w - I * (s : ℂ))‖ ≤ 2 * (‖w‖ / |s|) := by
        rw [norm_div]
        calc ‖w‖ / ‖w - I * (s : ℂ)‖ ≤ ‖w‖ / (|s| / 2) :=
              div_le_div_of_nonneg_left hr_pos.le (half_pos hs_pos) hden_ge_s
          _ = 2 * (‖w‖ / |s|) := by field_simp [hs_pos.ne']
      linarith [show 0 ≤ ‖w‖ / |s| by positivity]

private lemma sum_geom_inv_le {c₀ : ℝ} (hc₀ : 1 < c₀) (n : ℕ) :
    ∑ j ∈ Finset.range n, (c₀⁻¹) ^ j ≤ c₀ / (c₀ - 1) := by
  have hc₀_pos : 0 < c₀ := by linarith
  have h1 : c₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc₀
  rw [geom_sum_eq h1.ne, show ((c₀⁻¹) ^ n - 1) / (c₀⁻¹ - 1) = (1 - (c₀⁻¹) ^ n) / (1 - c₀⁻¹) by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  calc (1 - (c₀⁻¹) ^ n) / (1 - c₀⁻¹) ≤ 1 / (1 - c₀⁻¹) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hc₀_pos.le) n])
          (by linarith)
    _ = c₀ / (c₀ - 1) := by field_simp [hc₀_pos.ne', (sub_pos.mpr hc₀).ne']

private lemma sum_min_ratio_le {c₀ : ℝ} (hc₀ : 1 < c₀) {r : ℕ → ℝ} {n : ℕ}
    (hr_pos : ∀ k < n, 0 < r k) (hr_step : ∀ k, k + 1 < n → c₀ * r k ≤ r (k + 1)) (s : ℝ) :
    ∑ k ∈ Finset.range n, min (|s| / r k) (r k / |s|) ≤ 2 * (c₀ / (c₀ - 1)) := by
  classical
  have hc₀_pos : 0 < c₀ := by linarith
  have hC_nn : 0 ≤ c₀ / (c₀ - 1) := div_nonneg hc₀_pos.le (sub_pos.mpr hc₀).le
  have hmono_pow : ∀ {i d : ℕ}, i + d < n → c₀ ^ d * r i ≤ r (i + d) := fun {i d} ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hj; rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hc₀_pos.le).trans
        (hr_step (i + d) (by omega))
  by_cases hs0 : s = 0
  · subst hs0; simp only [abs_zero, zero_div, div_zero, min_self, Finset.sum_const_zero]; linarith
  have hs_pos : 0 < |s| := abs_pos.mpr hs0
  let A := (Finset.range n).filter fun k ↦ r k ≤ |s|
  let B := (Finset.range n).filter fun k ↦ ¬ r k ≤ |s|
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ r k ≤ |s|)
    (fun k ↦ min (|s| / r k) (r k / |s|))).symm
  have hA_le : ∑ k ∈ A, min (|s| / r k) (r k / |s|) ≤ c₀ / (c₀ - 1) := by
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · rw [hAe, Finset.sum_empty]; exact hC_nn
    let kmax := A.max' hAne
    have hkmax_mem := Finset.max'_mem A hAne
    have hkmax_lt : kmax < n := Finset.mem_range.mp (Finset.mem_filter.mp hkmax_mem).1
    have hkmax_le : r kmax ≤ |s| := (Finset.mem_filter.mp hkmax_mem).2
    have hterm : ∀ k ∈ A, min (|s| / r k) (r k / |s|) ≤ (c₀⁻¹) ^ (kmax - k) := fun k hk ↦ by
      have hk_le : k ≤ kmax := Finset.le_max' A k hk
      have hp : c₀ ^ (kmax - k) * r k ≤ r kmax := by
        simpa [Nat.add_sub_of_le hk_le] using hmono_pow (i := k) (d := kmax - k) (by omega)
      refine (min_le_right _ _).trans ?_
      rw [inv_pow, div_le_iff₀ hs_pos, inv_mul_eq_div, le_div_iff₀ (pow_pos hc₀_pos _)]
      nlinarith [hp.trans hkmax_le]
    have hsub : A.image (fun k ↦ kmax - k) ⊆ Finset.range (kmax + 1) := fun j hj ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj; exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun k ↦ kmax - k) A := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      dsimp only at heq
      have := Finset.le_max' A k₁ hk₁; have := Finset.le_max' A k₂ hk₂; omega
    calc ∑ k ∈ A, min (|s| / r k) (r k / |s|)
        ≤ ∑ k ∈ A, (c₀⁻¹) ^ (kmax - k) := Finset.sum_le_sum hterm
      _ = ∑ j ∈ A.image (fun k ↦ kmax - k), (c₀⁻¹) ^ j := (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ Finset.range (kmax + 1), (c₀⁻¹) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ c₀ / (c₀ - 1) := sum_geom_inv_le hc₀ (kmax + 1)
  have hB_le : ∑ k ∈ B, min (|s| / r k) (r k / |s|) ≤ c₀ / (c₀ - 1) := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · rw [hBe, Finset.sum_empty]; exact hC_nn
    let kmin := B.min' hBne
    have hkmin_gt : |s| < r kmin := not_le.mp (Finset.mem_filter.mp (Finset.min'_mem B hBne)).2
    have hterm : ∀ k ∈ B, min (|s| / r k) (r k / |s|) ≤ (c₀⁻¹) ^ (k - kmin) := fun k hk ↦ by
      have hk_ge : kmin ≤ k := Finset.min'_le B k hk
      have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hp : c₀ ^ (k - kmin) * r kmin ≤ r k := by
        simpa [Nat.add_sub_of_le hk_ge] using hmono_pow (i := kmin) (d := k - kmin) (by omega)
      have hge_s := (mul_le_mul_of_nonneg_left hkmin_gt.le (pow_nonneg hc₀_pos.le _)).trans hp
      refine (min_le_left _ _).trans ?_
      rw [inv_pow, div_le_iff₀ (hr_pos k hk_lt), inv_mul_eq_div, le_div_iff₀ (pow_pos hc₀_pos _)]
      nlinarith
    have hsub : B.image (fun k ↦ k - kmin) ⊆ Finset.range n := fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun k ↦ k - kmin) B := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      dsimp only at heq
      have := Finset.min'_le B k₁ hk₁; have := Finset.min'_le B k₂ hk₂; omega
    calc ∑ k ∈ B, min (|s| / r k) (r k / |s|)
        ≤ ∑ k ∈ B, (c₀⁻¹) ^ (k - kmin) := Finset.sum_le_sum hterm
      _ = ∑ j ∈ B.image (fun k ↦ k - kmin), (c₀⁻¹) ^ j := (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ Finset.range n, (c₀⁻¹) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ c₀ / (c₀ - 1) := sum_geom_inv_le hc₀ n
  linarith

private lemma abs_arg_le_two_abs_im_of_sub_one_le_half {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    0 < z.re ∧ |z.arg| ≤ 2 * |z.im| := by
  have hre : 1 / 2 ≤ z.re := by
    have h1 := Complex.abs_re_le_norm (z - 1); rw [sub_re, one_re] at h1
    linarith [(abs_le.mp (h1.trans hz)).1]
  have hre_pos : 0 < z.re := by linarith
  refine ⟨hre_pos, ?_⟩
  have harg_lt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))
  have harctan_le : ∀ x : ℝ, |Real.arctan x| ≤ |x| := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hx), abs_of_nonneg hx]; exact Real.arctan_le_self hx
    · rw [abs_of_nonpos (Real.arctan_le_zero.mpr hx), abs_of_nonpos hx, ← Real.arctan_neg]
      exact Real.arctan_le_self (neg_nonneg.mpr hx)
  rw [show z.arg = Real.arctan (z.im / z.re) by
    rw [← Complex.tan_arg z, Real.arctan_tan harg_lt.1 harg_lt.2]]
  calc |Real.arctan (z.im / z.re)| ≤ |z.im / z.re| := harctan_le _
    _ = |z.im| / z.re := by rw [abs_div, abs_of_pos hre_pos]
    _ ≤ |z.im| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hre
    _ = 2 * |z.im| := by ring

private lemma arg_mul_eq_add_of_abs_lt_pi {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (hsum : |w.arg + z.arg| < Real.pi) :
    (w * z).arg = w.arg + z.arg := by
  have hprod : w * z = ((‖w‖ * ‖z‖ : ℝ) : ℂ) *
      (Complex.cos ↑(w.arg + z.arg) + Complex.sin ↑(w.arg + z.arg) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I w, ← Complex.norm_mul_cos_add_sin_mul_I z]
    rw [Real.cos_add, Real.sin_add]; push_cast; ring_nf; simp [I_sq]; ring
  rw [hprod]
  exact Complex.arg_mul_cos_add_sin_mul_I
    (mul_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hz))
    ⟨(abs_lt.mp hsum).1, (abs_lt.mp hsum).2.le⟩

private lemma integral_range_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (n : ℕ) (hf : ∀ k < n, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k ∈ Finset.range n, f k x) μ ∧
      ∫ x, (∑ k ∈ Finset.range n, f k x) ∂μ = ∑ k ∈ Finset.range n, ∫ x, f k x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hint, heq⟩ := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hfn := hf n (Nat.lt_succ_self n)
    refine ⟨?_, ?_⟩
    · have heq_fn : (fun x ↦ ∑ k ∈ Finset.range (n + 1), f k x) =
          (fun x ↦ ∑ k ∈ Finset.range n, f k x) + f n := by
        ext x; simp [Finset.sum_range_succ]
      rw [heq_fn]; exact hint.add hfn
    · simp_rw [Finset.sum_range_succ]; rw [integral_add hint hfn, heq]

private lemma integral_piecewise_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S : Set α} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (a b : ℝ) :
    Integrable (S.piecewise (fun _ ↦ a) (fun _ ↦ b)) μ ∧
      ∫ x, S.piecewise (fun _ ↦ a) (fun _ ↦ b) x ∂μ = a * μ.real S + b * μ.real Sᶜ := by
  have hint : Integrable (S.piecewise (fun _ ↦ a) (fun _ ↦ b)) μ :=
    Integrable.piecewise hS.nullMeasurableSet (integrable_const a) (integrable_const b)
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl hS hint,
    setIntegral_congr_fun hS (g := fun _ ↦ a) (fun x hx ↦ by simp [Set.piecewise, hx]),
    setIntegral_congr_fun hS.compl (g := fun _ ↦ b)
      (fun x hx ↦ by simp [Set.piecewise, show x ∉ S from hx]),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm (μ.real S),
    mul_comm (μ.real Sᶜ)]

private lemma measure_singleton_eq_zero_of_hasAngularDerivAt {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {σ : ℂ} (hσ : ‖σ‖ = 1) {c : ℝ}
    (hc : 0 < c) (hang : HasAngularDerivAt f σ σ (c : ℂ))
    {μ : Measure Circle} [IsFiniteMeasure μ] {b : ℝ}
    (hrep : ∀ z ∈ ball (0 : ℂ) 1,
      (σ + f z) / (σ - f z) - ((c⁻¹ : ℝ) : ℂ) * ((σ + z) / (σ - z)) =
        μ.herglotzTransform z + (b : ℂ) * I) :
    μ ({⟨σ, mem_sphere_zero_iff_norm.mpr hσ⟩} : Set Circle) = 0 := by
  let σ₀ : Circle := ⟨σ, mem_sphere_zero_iff_norm.mpr hσ⟩
  set a : ℝ := μ.real {σ₀}
  have hlim_zero : Tendsto (fun r : ℝ ↦
      (σ - (r : ℂ) * σ) *
        ((σ + f ((r : ℂ) * σ)) / (σ - f ((r : ℂ) * σ)) -
          ((c⁻¹ : ℝ) : ℂ) * ((σ + (r : ℂ) * σ) / (σ - (r : ℂ) * σ))))
      (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (σ + f ((r : ℂ) * σ)) /
        ((σ - f ((r : ℂ) * σ)) / (σ - (r : ℂ) * σ)) - ((c⁻¹ : ℝ) : ℂ) * (σ + (r : ℂ) * σ))
        (𝓝[<] 1) (𝓝 ((σ + σ) / (c : ℂ) - ((c⁻¹ : ℝ) : ℂ) * (σ + 1 * σ))) :=
      ((tendsto_const_nhds.add (hang.hasNontangentialLimit.tendsto_radial hσ)).div
        hang.tendsto_radial_div (ofReal_ne_zero.mpr hc.ne')).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.add
          (((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const σ)))
    rw [show (σ + σ) / (c : ℂ) - ((c⁻¹ : ℝ) : ℂ) * (σ + 1 * σ) = 0 by
      rw [ofReal_inv, div_eq_mul_inv]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hz_b : (r : ℂ) * σ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hσ, mul_one]
      exact hr1
    have hd1 : σ - (r : ℂ) * σ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := mem_ball_zero_iff.mp hz_b; rw [← h, hσ] at this; exact lt_irrefl 1 this
    have hd2 : σ - f ((r : ℂ) * σ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := mem_ball_zero_iff.mp (hmaps hz_b); rw [← h, hσ] at this; exact lt_irrefl 1 this
    rw [mul_sub, div_div_eq_mul_div, mul_comm (σ + f ((r : ℂ) * σ)),
      ← mul_assoc ((σ - (r : ℂ) * σ)), mul_comm (σ - (r : ℂ) * σ) ((c⁻¹ : ℝ) : ℂ),
      mul_assoc ((c⁻¹ : ℝ) : ℂ), mul_div_cancel₀ _ hd1, mul_div_assoc']
  have hle_rad : ∀ᶠ r : ℝ in 𝓝[<] 1, a * (1 + r) ≤
      ‖(σ - (r : ℂ) * σ) *
        ((σ + f ((r : ℂ) * σ)) / (σ - f ((r : ℂ) * σ)) -
          ((c⁻¹ : ℝ) : ℂ) * ((σ + (r : ℂ) * σ) / (σ - (r : ℂ) * σ)))‖ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hz_b : (r : ℂ) * σ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hσ, mul_one]
      exact hr1
    have hcont : Continuous fun ζ : Circle ↦ ((ζ : ℂ) + (r : ℂ) * σ) / ((ζ : ℂ) - (r : ℂ) * σ) :=
      (continuous_subtype_val.add continuous_const).div
        (continuous_subtype_val.sub continuous_const) fun ζ h0 ↦ by
          have hlt := mem_ball_zero_iff.mp hz_b
          rw [← sub_eq_zero.mp h0, Circle.norm_coe ζ] at hlt; exact lt_irrefl 1 hlt
    have hint : Integrable (fun ζ : Circle ↦
        ((ζ : ℂ) + (r : ℂ) * σ) / ((ζ : ℂ) - (r : ℂ) * σ)) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre_int : (μ.herglotzTransform ((r : ℂ) * σ)).re =
        ∫ ζ : Circle, (((ζ : ℂ) + (r : ℂ) * σ) / ((ζ : ℂ) - (r : ℂ) * σ)).re ∂μ := by
      rw [Measure.herglotzTransform_def, ← reCLM_apply, ← reCLM.integral_comp_comm hint]; rfl
    have hsplit := integral_add_compl (measurableSet_singleton σ₀) (reCLM.integrable_comp hint)
    simp only [reCLM_apply] at hsplit
    have hcompl_nn : 0 ≤ ∫ ζ in ({σ₀} : Set Circle)ᶜ,
        (((ζ : ℂ) + (r : ℂ) * σ) / ((ζ : ℂ) - (r : ℂ) * σ)).re ∂μ :=
      integral_nonneg fun ζ ↦ by
        rw [re_cayley_eq_of_norm_eq_one (Circle.norm_coe ζ)]
        exact div_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz_b)).le
          (sq_nonneg _)
    have hsing : ∫ ζ in ({σ₀} : Set Circle),
        (((ζ : ℂ) + (r : ℂ) * σ) / ((ζ : ℂ) - (r : ℂ) * σ)).re ∂μ = a * ((1 + r) / (1 - r)) := by
      rw [integral_singleton, smul_eq_mul]
      have hσ_ne : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ]; exact one_ne_zero)
      have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr1).ne'
      have hrew : (σ + (r : ℂ) * σ) / (σ - (r : ℂ) * σ) = (((1 + r) / (1 - r) : ℝ) : ℂ) := by
        push_cast; field_simp [hσ_ne, h1r]
      exact congrArg (a * ·) (by rw [show (σ₀ : ℂ) = σ from rfl, hrew, ofReal_re])
    have hre_eq := congrArg Complex.re (hrep ((r : ℂ) * σ) hz_b)
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at hre_eq
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have hnorm_sub : ‖σ - (r : ℂ) * σ‖ = 1 - r := by
      rw [show σ - (r : ℂ) * σ = ((1 - r : ℝ) : ℂ) * σ by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le, hσ, mul_one]
    calc a * (1 + r) = (1 - r) * (a * ((1 + r) / (1 - r))) := by field_simp [h1r_pos.ne']
      _ ≤ (1 - r) * ((σ + f ((r : ℂ) * σ)) / (σ - f ((r : ℂ) * σ)) -
            ((c⁻¹ : ℝ) : ℂ) * ((σ + (r : ℂ) * σ) / (σ - (r : ℂ) * σ))).re :=
          mul_le_mul_of_nonneg_left (by linarith) h1r_pos.le
      _ ≤ (1 - r) * ‖(σ + f ((r : ℂ) * σ)) / (σ - f ((r : ℂ) * σ)) -
            ((c⁻¹ : ℝ) : ℂ) * ((σ + (r : ℂ) * σ) / (σ - (r : ℂ) * σ))‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1r_pos.le
      _ = _ := by rw [norm_mul, hnorm_sub]
  have ha_le : a * (1 + 1) ≤ 0 :=
    le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)))
      (by simpa using hlim_zero.norm) hle_rad
  have ha0 : a = 0 := le_antisymm (by linarith) measureReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp ha0 |>.resolve_right (measure_ne_top μ {σ₀})

private lemma herglotz_cone_norm_div_le {σ : ℂ} (hσ : ‖σ‖ = 1) {μ : Measure Circle}
    [IsFiniteMeasure μ] (hμ0 : μ ({⟨σ, mem_sphere_zero_iff_norm.mpr hσ⟩} : Set Circle) = 0)
    (b : ℝ) {M₀ : ℕ} {R₀ ε_G : ℝ} (hR₀_ge1 : 1 ≤ R₀) (hεG_pos : 0 < ε_G)
    (hM₀ : μ.real {ζ : Circle | (M₀ : ℝ) < |((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im|} < ε_G / 10)
    (hR₀_bd : 2 * (|b| + (2 + 2 * (M₀ : ℝ)) * μ.real univ) / (ε_G / 2) + 1 ≤ R₀)
    {w : ℂ} (hre : 0 < w.re) (him : |w.im| ≤ w.re) (hR : R₀ ≤ ‖w‖) :
    ‖(μ.herglotzTransform (σ * ((w - 1) / (w + 1))) + (b : ℂ) * I) / w‖ ≤ ε_G := by
  let sFun : Circle → ℝ := fun ζ ↦ ((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im
  have hs_m : Measurable sFun := Complex.measurable_im.comp
    ((measurable_const.add measurable_subtype_coe).div
      (measurable_const.sub measurable_subtype_coe))
  let σ₀ : Circle := ⟨σ, mem_sphere_zero_iff_norm.mpr hσ⟩
  have hae_ne : ∀ᵐ ζ : Circle ∂μ, ζ ≠ σ₀ := by
    rw [ae_iff, show {ζ : Circle | ¬ ζ ≠ σ₀} = ({σ₀} : Set Circle) by ext x; exact not_not]
    exact hμ0
  have hr_pos : 0 < ‖w‖ := by linarith
  have hcont_k : Continuous fun ζ : Circle ↦
      ((ζ : ℂ) + σ * ((w - 1) / (w + 1))) / ((ζ : ℂ) - σ * ((w - 1) / (w + 1))) :=
    (continuous_subtype_val.add continuous_const).div
      (continuous_subtype_val.sub continuous_const) fun ζ h0 ↦ by
        have hlt := mem_ball_zero_iff.mp (cayleyInv_mem_ball hσ hre)
        rw [← sub_eq_zero.mp h0, Circle.norm_coe ζ] at hlt; exact lt_irrefl 1 hlt
  have hint_k : Integrable (fun ζ : Circle ↦
      ((ζ : ℂ) + σ * ((w - 1) / (w + 1))) / ((ζ : ℂ) - σ * ((w - 1) / (w + 1)))) μ :=
    hcont_k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [add_div, Measure.herglotzTransform_def, ← integral_div]
  let S_in : Set Circle := {ζ : Circle | |sFun ζ| ≤ (M₀ : ℝ)}
  have hS_m : MeasurableSet S_in :=
    measurableSet_le (continuous_abs.measurable.comp hs_m) measurable_const
  obtain ⟨hpw_int, hpw_eq⟩ := integral_piecewise_const (μ := μ) hS_m ((2 + 2 * (M₀ : ℝ)) / ‖w‖) 5
  have hnorm_ae : ∀ᵐ ζ : Circle ∂μ,
      ‖((ζ : ℂ) + σ * ((w - 1) / (w + 1))) / ((ζ : ℂ) - σ * ((w - 1) / (w + 1))) / w‖ ≤
        S_in.piecewise (fun _ ↦ (2 + 2 * (M₀ : ℝ)) / ‖w‖) (fun _ ↦ 5) ζ := by
    filter_upwards [hae_ne] with ζ hζ
    rw [cayley_herglotz_kernel_eq hσ (Circle.norm_coe ζ) (fun h0 ↦ hζ (Subtype.ext h0)) hre,
      div_div, mul_comm (w - _) w]
    obtain ⟨hA, hB, _⟩ := cone_kernel_bounds hre him (sFun ζ)
    by_cases hmem : ζ ∈ S_in
    · rw [Set.piecewise_eq_of_mem _ _ _ hmem]
      have hle1 : 2 / ‖w‖ ^ 2 ≤ 2 / ‖w‖ :=
        div_le_div_of_nonneg_left (by norm_num) hr_pos (by nlinarith)
      have hle2 : 2 * (|sFun ζ| / ‖w‖) ≤ 2 * ((M₀ : ℝ) / ‖w‖) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmem hr_pos.le) (by norm_num)
      linarith [show (2 + 2 * (M₀ : ℝ)) / ‖w‖ = 2 / ‖w‖ + 2 * ((M₀ : ℝ) / ‖w‖) by ring]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hmem]
      have : 2 / ‖w‖ ^ 2 ≤ 2 := by rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]; nlinarith
      linarith
  have hint_le : ‖∫ ζ : Circle,
      ((ζ : ℂ) + σ * ((w - 1) / (w + 1))) / ((ζ : ℂ) - σ * ((w - 1) / (w + 1))) / w ∂μ‖ ≤
      ((2 + 2 * (M₀ : ℝ)) / ‖w‖) * μ.real S_in + 5 * μ.real S_inᶜ :=
    ((norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hint_k.div_const w).norm hpw_int hnorm_ae)).trans_eq hpw_eq
  have hnorm_b : ‖(b : ℂ) * I / w‖ = |b| / ‖w‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
  have hpart1 : (|b| + (2 + 2 * (M₀ : ℝ)) * μ.real univ) / ‖w‖ ≤ ε_G / 2 := by
    rw [div_le_iff₀ hr_pos]
    have hnn : 0 ≤ (|b| + (2 + 2 * (M₀ : ℝ)) * μ.real univ) / (ε_G / 2) := by positivity
    have hle : (|b| + (2 + 2 * (M₀ : ℝ)) * μ.real univ) / (ε_G / 2) ≤ ‖w‖ := by
      have : 2 * ((|b| + (2 + 2 * (M₀ : ℝ)) * μ.real univ) / (ε_G / 2)) + 1 ≤ R₀ := by
        simpa [mul_div_assoc] using hR₀_bd
      linarith
    have := (div_le_iff₀ (half_pos hεG_pos)).mp hle
    linarith
  have hmono1 : ((2 + 2 * (M₀ : ℝ)) / ‖w‖) * μ.real S_in ≤
      ((2 + 2 * (M₀ : ℝ)) * μ.real univ) / ‖w‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) (subset_univ _)) (by positivity))
      hr_pos.le
  have htri := (norm_add_le _ _).trans (add_le_add hint_le (le_of_eq hnorm_b))
  rw [show S_inᶜ = {ζ : Circle | (M₀ : ℝ) < |sFun ζ|} by ext ζ; simp [S_in]] at htri
  linarith [show (|b| + (2 + 2 * (M₀ : ℝ)) * μ.real univ) / ‖w‖ =
    |b| / ‖w‖ + ((2 + 2 * (M₀ : ℝ)) * μ.real univ) / ‖w‖ by ring]

private lemma herglotz_cone_term_im_le {σ : ℂ} (hσ : ‖σ‖ = 1) {μ : Measure Circle}
    [IsFiniteMeasure μ] (hae_ne : ∀ᵐ ζ : Circle ∂μ, ζ ≠ ⟨σ, mem_sphere_zero_iff_norm.mpr hσ⟩)
    (b : ℝ) {v : ℂ} (hre : 0 < v.re) (him : |v.im| ≤ v.re)
    (hB_int : Integrable (fun ζ : Circle ↦ 2 / ‖v‖ ^ 2 + 4 * min
      (|((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im| / ‖v‖)
      (‖v‖ / |((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im|)) μ) :
    |((μ.herglotzTransform (σ * ((v - 1) / (v + 1))) + (b : ℂ) * I) / v).im| ≤
      |b| / ‖v‖ + ∫ ζ : Circle, (2 / ‖v‖ ^ 2 + 4 * min
        (|((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im| / ‖v‖)
        (‖v‖ / |((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im|)) ∂μ := by
  let sFun : Circle → ℝ := fun ζ ↦ ((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im
  let B : Circle → ℝ := fun ζ ↦ 2 / ‖v‖ ^ 2 + 4 * min (|sFun ζ| / ‖v‖) (‖v‖ / |sFun ζ|)
  have hcont : Continuous fun ζ : Circle ↦
      ((ζ : ℂ) + σ * ((v - 1) / (v + 1))) / ((ζ : ℂ) - σ * ((v - 1) / (v + 1))) :=
    (continuous_subtype_val.add continuous_const).div
      (continuous_subtype_val.sub continuous_const) fun ζ h0 ↦ by
        have hlt := mem_ball_zero_iff.mp (cayleyInv_mem_ball hσ hre)
        rw [← sub_eq_zero.mp h0, Circle.norm_coe ζ] at hlt; exact lt_irrefl 1 hlt
  have hint : Integrable (fun ζ : Circle ↦
      ((ζ : ℂ) + σ * ((v - 1) / (v + 1))) /
        ((ζ : ℂ) - σ * ((v - 1) / (v + 1))) / v) μ :=
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).div_const _
  rw [add_div, Measure.herglotzTransform_def, ← integral_div, add_im]
  have h1 : |((b : ℂ) * I / v).im| ≤ |b| / ‖v‖ :=
    (Complex.abs_im_le_norm _).trans_eq
      (by rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one])
  have him_int : (∫ ζ : Circle, ((ζ : ℂ) + σ * ((v - 1) / (v + 1))) /
        ((ζ : ℂ) - σ * ((v - 1) / (v + 1))) / v ∂μ).im =
      ∫ ζ : Circle, (((ζ : ℂ) + σ * ((v - 1) / (v + 1))) /
        ((ζ : ℂ) - σ * ((v - 1) / (v + 1))) / v).im ∂μ := by
    rw [← imCLM_apply, ← imCLM.integral_comp_comm hint]; rfl
  have hnorm_ae : ∀ᵐ ζ : Circle ∂μ,
      |(((ζ : ℂ) + σ * ((v - 1) / (v + 1))) /
        ((ζ : ℂ) - σ * ((v - 1) / (v + 1))) / v).im| ≤ B ζ := by
    filter_upwards [hae_ne] with ζ hζ
    rw [cayley_herglotz_kernel_eq hσ (Circle.norm_coe ζ) (fun h0 ↦ hζ (Subtype.ext h0)) hre,
      div_div, mul_comm (v - _) v]
    exact (cone_kernel_bounds hre him (sFun ζ)).2.2
  have h2 : |(∫ ζ : Circle, ((ζ : ℂ) + σ * ((v - 1) / (v + 1))) /
        ((ζ : ℂ) - σ * ((v - 1) / (v + 1))) / v ∂μ).im| ≤ ∫ ζ : Circle, B ζ ∂μ := by
    rw [him_int, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (imCLM.integrable_comp hint).norm hB_int
        (by filter_upwards [hnorm_ae] with ζ hζ; simpa [Real.norm_eq_abs] using hζ))
  linarith [abs_add_le (∫ ζ : Circle, ((ζ : ℂ) + σ * ((v - 1) / (v + 1))) /
    ((ζ : ℂ) - σ * ((v - 1) / (v + 1))) / v ∂μ).im ((b : ℂ) * I / v).im]

private lemma herglotz_cone_sum_im_lt {σ : ℂ} (hσ : ‖σ‖ = 1) {μ : Measure Circle}
    [IsFiniteMeasure μ] (hμ0 : μ ({⟨σ, mem_sphere_zero_iff_norm.mpr hσ⟩} : Set Circle) = 0)
    (b : ℝ) {c₀ : ℝ} (hc₀_gt1 : 1 < c₀) {M₀ : ℕ} {R₀ δ_ang : ℝ}
    (hR₀_pos : 0 < R₀) (hδang_pos : 0 < δ_ang)
    (hM₀ : μ.real {ζ : Circle | (M₀ : ℝ) < |((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im|} <
      δ_ang / (32 * (c₀ / (c₀ - 1))))
    (hR1 : 4 * |b| * (c₀ / (c₀ - 1)) / δ_ang < R₀)
    (hR2 : Real.sqrt (8 * μ.real univ * (c₀ / (c₀ - 1)) / δ_ang) < R₀)
    (hR3 : 16 * (M₀ : ℝ) * μ.real univ * (c₀ / (c₀ - 1)) / δ_ang < R₀)
    (n : ℕ) (v : ℕ → ℂ)
    (hv_cone : ∀ k < n, 0 < (v k).re ∧ |(v k).im| ≤ (v k).re ∧ R₀ ≤ ‖v k‖)
    (hv_step : ∀ k, k + 1 < n → c₀ * ‖v k‖ ≤ ‖v (k + 1)‖) :
    ∑ k ∈ Finset.range n,
      |((μ.herglotzTransform (σ * ((v k - 1) / (v k + 1))) + (b : ℂ) * I) / v k).im| < δ_ang := by
  have hc₀_pos : 0 < c₀ := by linarith
  set C_geo : ℝ := c₀ / (c₀ - 1)
  have hC_geo_pos : 0 < C_geo := div_pos hc₀_pos (sub_pos.mpr hc₀_gt1)
  let sFun : Circle → ℝ := fun ζ ↦ ((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im
  have hs_m : Measurable sFun := Complex.measurable_im.comp
    ((measurable_const.add measurable_subtype_coe).div
      (measurable_const.sub measurable_subtype_coe))
  let σ₀ : Circle := ⟨σ, mem_sphere_zero_iff_norm.mpr hσ⟩
  have hae_ne : ∀ᵐ ζ : Circle ∂μ, ζ ≠ σ₀ := by
    rw [ae_iff, show {ζ : Circle | ¬ ζ ≠ σ₀} = ({σ₀} : Set Circle) by ext x; exact not_not]
    exact hμ0
  have hpow : ∀ k < n, c₀ ^ k * R₀ ≤ ‖v k‖ := fun k ↦ by
    induction k with
    | zero => intro hk; simpa using (hv_cone 0 hk).2.2
    | succ k ih =>
      intro hk; rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hc₀_pos.le).trans (hv_step k hk)
  have hpow_sq : ∀ k < n, c₀ ^ k * R₀ ^ 2 ≤ ‖v k‖ ^ 2 := fun k hk ↦ by
    have h1 := pow_le_pow_left₀ (by positivity) (hpow k hk) 2
    have h2 : c₀ ^ k ≤ (c₀ ^ k) ^ 2 := by nlinarith [one_le_pow₀ hc₀_gt1.le (n := k)]
    nlinarith [sq_nonneg R₀]
  let Bterm : ℕ → Circle → ℝ := fun k ζ ↦
    2 / ‖v k‖ ^ 2 + 4 * min (|sFun ζ| / ‖v k‖) (‖v k‖ / |sFun ζ|)
  have hB_int : ∀ k < n, Integrable (Bterm k) μ := fun k hk ↦ by
    have hr_pos : 0 < ‖v k‖ := lt_of_lt_of_le hR₀_pos (hv_cone k hk).2.2
    have hmeas : Measurable (Bterm k) := measurable_const.add (measurable_const.mul
      (((continuous_abs.measurable.comp hs_m).div_const _).min
        (measurable_const.div (continuous_abs.measurable.comp hs_m))))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (2 / ‖v k‖ ^ 2 + 4)
      (ae_of_all _ fun ζ ↦ ?_)
    have hmin_le1 : min (|sFun ζ| / ‖v k‖) (‖v k‖ / |sFun ζ|) ≤ 1 := by
      by_cases h1 : |sFun ζ| ≤ ‖v k‖
      · exact (min_le_left _ _).trans ((div_le_one hr_pos).mpr h1)
      · push Not at h1; exact (min_le_right _ _).trans ((div_le_one (hr_pos.trans h1)).mpr h1.le)
    rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Bterm]; linarith
  obtain ⟨hB_sum_int, hB_sum_eq⟩ := integral_range_sum Bterm n hB_int
  have hsum_le : ∑ k ∈ Finset.range n,
        |((μ.herglotzTransform (σ * ((v k - 1) / (v k + 1))) + (b : ℂ) * I) / v k).im| ≤
      (∑ k ∈ Finset.range n, |b| / ‖v k‖) + ∫ ζ : Circle, (∑ k ∈ Finset.range n, Bterm k ζ) ∂μ := by
    rw [hB_sum_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk ↦
      herglotz_cone_term_im_le hσ hae_ne b (hv_cone k (Finset.mem_range.mp hk)).1
        (hv_cone k (Finset.mem_range.mp hk)).2.1 (hB_int k (Finset.mem_range.mp hk))
  have hsum_b : ∑ k ∈ Finset.range n, |b| / ‖v k‖ ≤ (|b| / R₀) * C_geo := by
    calc _ ≤ ∑ k ∈ Finset.range n, (|b| / R₀) * (c₀⁻¹) ^ k :=
          Finset.sum_le_sum fun k hk ↦ (div_le_div_of_nonneg_left (abs_nonneg b) (by positivity)
            (hpow k (Finset.mem_range.mp hk))).trans_eq
            (by rw [inv_pow]; field_simp [(pow_pos hc₀_pos k).ne', hR₀_pos.ne'])
      _ = (|b| / R₀) * ∑ k ∈ Finset.range n, (c₀⁻¹) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (|b| / R₀) * C_geo :=
          mul_le_mul_of_nonneg_left (sum_geom_inv_le hc₀_gt1 n) (by positivity)
  let S_in : Set Circle := {ζ : Circle | |sFun ζ| ≤ (M₀ : ℝ)}
  have hS_m : MeasurableSet S_in :=
    measurableSet_le (continuous_abs.measurable.comp hs_m) measurable_const
  obtain ⟨hpw_int, hpw_eq⟩ :=
    integral_piecewise_const (μ := μ) hS_m (4 * ((M₀ : ℝ) / R₀) * C_geo) (8 * C_geo)
  let Ubound : Circle → ℝ := fun ζ ↦ (2 / R₀ ^ 2) * C_geo +
    S_in.piecewise (fun _ ↦ 4 * ((M₀ : ℝ) / R₀) * C_geo) (fun _ ↦ 8 * C_geo) ζ
  have hsum_B_le : ∀ ζ : Circle, ∑ k ∈ Finset.range n, Bterm k ζ ≤ Ubound ζ := fun ζ ↦ by
    have hsq_sum : ∑ k ∈ Finset.range n, 2 / ‖v k‖ ^ 2 ≤ (2 / R₀ ^ 2) * C_geo := by
      calc _ ≤ ∑ k ∈ Finset.range n, (2 / R₀ ^ 2) * (c₀⁻¹) ^ k :=
            Finset.sum_le_sum fun k hk ↦ (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (hpow_sq k (Finset.mem_range.mp hk))).trans_eq
              (by rw [inv_pow]; field_simp [(pow_pos hc₀_pos k).ne', hR₀_pos.ne'])
        _ = (2 / R₀ ^ 2) * ∑ k ∈ Finset.range n, (c₀⁻¹) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / R₀ ^ 2) * C_geo :=
            mul_le_mul_of_nonneg_left (sum_geom_inv_le hc₀_gt1 n) (by positivity)
    have hmin_sum : ∑ k ∈ Finset.range n, 4 * min (|sFun ζ| / ‖v k‖) (‖v k‖ / |sFun ζ|) ≤
        S_in.piecewise (fun _ ↦ 4 * ((M₀ : ℝ) / R₀) * C_geo) (fun _ ↦ 8 * C_geo) ζ := by
      rw [← Finset.mul_sum]
      by_cases hmem : ζ ∈ S_in
      · rw [Set.piecewise_eq_of_mem _ _ _ hmem]
        have hle_in : ∑ k ∈ Finset.range n, min (|sFun ζ| / ‖v k‖) (‖v k‖ / |sFun ζ|) ≤
            ((M₀ : ℝ) / R₀) * C_geo := by
          calc _ ≤ ∑ k ∈ Finset.range n, ((M₀ : ℝ) / R₀) * (c₀⁻¹) ^ k :=
                Finset.sum_le_sum fun k hk ↦ ((min_le_left _ _).trans
                  (div_le_div₀ (Nat.cast_nonneg M₀) hmem (by positivity)
                    (hpow k (Finset.mem_range.mp hk)))).trans_eq
                  (by rw [inv_pow]; field_simp [(pow_pos hc₀_pos k).ne', hR₀_pos.ne'])
            _ = ((M₀ : ℝ) / R₀) * ∑ k ∈ Finset.range n, (c₀⁻¹) ^ k := (Finset.mul_sum _ _ _).symm
            _ ≤ ((M₀ : ℝ) / R₀) * C_geo :=
                mul_le_mul_of_nonneg_left (sum_geom_inv_le hc₀_gt1 n) (by positivity)
        linarith
      · rw [Set.piecewise_eq_of_notMem _ _ _ hmem]
        linarith [sum_min_ratio_le hc₀_gt1 (fun k hk ↦ lt_of_lt_of_le hR₀_pos (hv_cone k hk).2.2)
          hv_step (sFun ζ)]
    dsimp only [Bterm, Ubound]; rw [Finset.sum_add_distrib]; linarith
  have hint_B_le : ∫ ζ : Circle, (∑ k ∈ Finset.range n, Bterm k ζ) ∂μ ≤
      ((2 / R₀ ^ 2) * C_geo) * μ.real univ +
        (4 * ((M₀ : ℝ) / R₀) * C_geo) * μ.real S_in + (8 * C_geo) * μ.real S_inᶜ := by
    refine (integral_mono hB_sum_int ((integrable_const _).add hpw_int) hsum_B_le).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hpw_int, integral_const, smul_eq_mul,
      mul_comm (μ.real univ), hpw_eq]; ring
  have ht1 : (|b| / R₀) * C_geo < δ_ang / 4 := by
    rw [div_lt_iff₀ hδang_pos] at hR1; rw [div_mul_eq_mul_div, div_lt_iff₀ hR₀_pos]; linarith
  have ht2 : ((2 / R₀ ^ 2) * C_geo) * μ.real univ < δ_ang / 4 := by
    have hsq := pow_lt_pow_left₀ hR2 (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity), div_lt_iff₀ hδang_pos] at hsq
    rw [show ((2 / R₀ ^ 2) * C_geo) * μ.real univ = (2 * μ.real univ * C_geo) / R₀ ^ 2 by ring,
      div_lt_iff₀ (sq_pos_of_pos hR₀_pos)]; linarith
  have ht3 : (4 * ((M₀ : ℝ) / R₀) * C_geo) * μ.real S_in < δ_ang / 4 := by
    rw [div_lt_iff₀ hδang_pos] at hR3
    have hμ_le : μ.real S_in ≤ μ.real univ := measureReal_mono (subset_univ _)
    have h1 : (4 * ((M₀ : ℝ) / R₀) * C_geo) * μ.real S_in ≤
        (4 * (M₀ : ℝ) * μ.real univ * C_geo) / R₀ := by
      calc _ = (4 * (M₀ : ℝ) * μ.real S_in * C_geo) / R₀ := by ring
        _ ≤ (4 * (M₀ : ℝ) * μ.real univ * C_geo) / R₀ := by gcongr
    have h2 : (4 * (M₀ : ℝ) * μ.real univ * C_geo) / R₀ < δ_ang / 4 := by
      rw [div_lt_iff₀ hR₀_pos]; linarith
    linarith
  have ht4 : (8 * C_geo) * μ.real S_inᶜ < δ_ang / 4 := by
    rw [show S_inᶜ = {ζ : Circle | (M₀ : ℝ) < |sFun ζ|} by ext ζ; simp [S_in]]
    rw [lt_div_iff₀ (by positivity)] at hM₀; linarith
  linarith

private lemma backward_step_exists {F G : ℂ → ℂ} {c c₀ ρ_frac R₀ : ℝ}
    (hc : 1 < c) (hc₀_gt1 : 1 < c₀) (hρ_pos : 0 < ρ_frac) (hρ_le8 : ρ_frac ≤ 1 / 8)
    (hρ_c0 : c₀ ≤ (1 - ρ_frac) * c) (hR₀_pos : 0 < R₀)
    (hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re})
    (hF_eq : ∀ {w : ℂ}, 0 < w.re → F w = ((c⁻¹ : ℝ) : ℂ) * w + G w)
    (hG_small : ∀ {w : ℂ}, 0 < w.re → |w.im| ≤ w.re → R₀ ≤ ‖w‖ → ‖G w / w‖ ≤ ρ_frac / (4 * c))
    {u : ℂ} (huR : R₀ ≤ ‖u‖) (hu_arg : |u.arg| ≤ Real.pi / 8) :
    ∃ w : ℂ, 0 < w.re ∧ |w.im| ≤ w.re ∧ R₀ ≤ ‖w‖ ∧ F w = u ∧
      c₀ * ‖u‖ ≤ ‖w‖ ∧ w ∈ closedBall ((c : ℂ) * u) (ρ_frac * c * ‖u‖) ∧
      |w.arg - u.arg| ≤ 2 * c * |(G w / w).im| := by
  have hc_pos : 0 < c := by linarith
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hR₀_pos huR
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
  have hcos_ge : (4 / 5 : ℝ) ≤ Real.cos u.arg := by
    have h1 : Real.cos (Real.pi / 6) ≤ Real.cos u.arg := by
      rw [← Real.cos_abs u.arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_six] at h1
    have hsq : (4 / 5 : ℝ) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [show (4 / 5 : ℝ) ≤ Real.sqrt 3 / 2 by nlinarith [Real.sqrt_nonneg 3]]
  have hsin_le : |Real.sin u.arg| ≤ 1 / 2 := by
    linarith [Real.abs_sin_le_abs (x := u.arg), Real.pi_lt_four]
  have hu_re : (4 / 5 : ℝ) * ‖u‖ ≤ u.re := by
    have : u.re = ‖u‖ * Real.cos u.arg := by rw [Complex.cos_arg hu_ne]; field_simp [hu_pos.ne']
    rw [this]; nlinarith
  have hu_im : |u.im| ≤ (1 / 2 : ℝ) * ‖u‖ := by
    have : |u.im| = ‖u‖ * |Real.sin u.arg| := by
      rw [Complex.sin_arg, abs_div, abs_of_pos hu_pos]; field_simp [hu_pos.ne']
    rw [this]; nlinarith
  set rD : ℝ := ρ_frac * c * ‖u‖
  have hrD_pos : 0 < rD := by positivity
  have hD_prop : ∀ w ∈ closedBall ((c : ℂ) * u) rD,
      0 < w.re ∧ |w.im| ≤ w.re ∧ c₀ * ‖u‖ ≤ ‖w‖ ∧ R₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * c * ‖u‖ := fun w hw ↦ by
    have hdist : ‖w - (c : ℂ) * u‖ ≤ rD := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hre_diff : |(w - (c : ℂ) * u).re| ≤ rD := (Complex.abs_re_le_norm _).trans hdist
    have him_diff : |(w - (c : ℂ) * u).im| ≤ rD := (Complex.abs_im_le_norm _).trans hdist
    rw [sub_re, re_ofReal_mul] at hre_diff; rw [sub_im, im_ofReal_mul] at him_diff
    have hrD_le8 : rD ≤ (1 / 8) * c * ‖u‖ := by
      dsimp [rD]; nlinarith [mul_nonneg hc_pos.le hu_pos.le]
    have hw_re : (27 / 40 : ℝ) * c * ‖u‖ ≤ w.re := by nlinarith [(abs_le.mp hre_diff).1]
    have hw_im : |w.im| ≤ (5 / 8 : ℝ) * c * ‖u‖ := by
      have h1 := abs_add_le (w.im - c * u.im) (c * u.im)
      rw [sub_add_cancel, abs_mul, abs_of_pos hc_pos] at h1; nlinarith [(abs_le.mp him_diff).2]
    have hcu_norm : ‖(c : ℂ) * u‖ = c * ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hw_norm_lo : c₀ * ‖u‖ ≤ ‖w‖ := by
      have h1 := norm_sub_norm_le ((c : ℂ) * u) w; rw [norm_sub_rev, hcu_norm] at h1
      nlinarith [mul_le_mul_of_nonneg_right hρ_c0 hu_pos.le]
    have hw_norm_hi : ‖w‖ ≤ 2 * c * ‖u‖ := by
      have h1 := norm_add_le ((c : ℂ) * u) (w - (c : ℂ) * u)
      rw [add_sub_cancel, hcu_norm] at h1; nlinarith
    exact ⟨by nlinarith [mul_pos hc_pos hu_pos], by nlinarith, hw_norm_lo, by nlinarith, hw_norm_hi⟩
  have hex_root : ∃ w ∈ closedBall ((c : ℂ) * u) rD, F w = u := by
    by_contra hno; push Not at hno
    have hne_on : ∀ w ∈ closedBall ((c : ℂ) * u) rD, F w - u ≠ 0 :=
      fun w hw ↦ sub_ne_zero.mpr (hno w hw)
    let H : ℂ → ℂ := fun w ↦ (F w - u)⁻¹
    have hH_cl : DifferentiableOn ℂ H (closedBall ((c : ℂ) * u) rD) :=
      ((hF_diff.mono fun w hw ↦ (hD_prop w hw).1).sub_const u).inv hne_on
    have hH_dc : DiffContOnCl ℂ H (ball ((c : ℂ) * u) rD) :=
      ⟨hH_cl.mono ball_subset_closedBall, hH_cl.continuousOn.mono closure_ball_subset_closedBall⟩
    have hbd_front : ∀ w ∈ frontier (ball ((c : ℂ) * u) rD),
        ‖H w‖ ≤ ((1 / 2) * ρ_frac * ‖u‖)⁻¹ := fun w hw ↦ by
      have hw_sph := frontier_ball_subset_sphere hw
      obtain ⟨hre, him, _, hwR, hw_hi⟩ := hD_prop w (sphere_subset_closedBall hw_sph)
      have hGw : ‖G w‖ ≤ (1 / 2) * ρ_frac * ‖u‖ := by
        have h1 := (div_le_iff₀ (lt_of_lt_of_le hR₀_pos hwR)).mp
          (by simpa [norm_div] using hG_small hre him hwR)
        calc ‖G w‖ ≤ (ρ_frac / (4 * c)) * ‖w‖ := h1
          _ ≤ (ρ_frac / (4 * c)) * (2 * c * ‖u‖) :=
              mul_le_mul_of_nonneg_left hw_hi (by positivity)
          _ = (1 / 2) * ρ_frac * ‖u‖ := by field_simp [hc_pos.ne']; ring
      have hlin : ‖((c⁻¹ : ℝ) : ℂ) * (w - (c : ℂ) * u)‖ = ρ_frac * ‖u‖ := by
        have hd : ‖w - (c : ℂ) * u‖ = rD := by simpa [mem_sphere, dist_eq_norm] using hw_sph
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), hd]
        dsimp [rD]; field_simp [hc_pos.ne']
      have hFsub : F w - u = ((c⁻¹ : ℝ) : ℂ) * (w - (c : ℂ) * u) + G w := by
        rw [hF_eq hre]; push_cast; field_simp [hc_pos.ne']; ring
      have hlo : (1 / 2) * ρ_frac * ‖u‖ ≤ ‖F w - u‖ := by
        rw [hFsub]
        have := norm_sub_norm_le (((c⁻¹ : ℝ) : ℂ) * (w - (c : ℂ) * u)) (-G w)
        simp only [sub_neg_eq_add, norm_neg] at this; linarith
      dsimp [H]; rw [norm_inv]; exact inv_anti₀ (by positivity) hlo
    have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH_dc
      hbd_front (subset_closure (mem_ball_self hrD_pos))
    have hcu_cl : (c : ℂ) * u ∈ closedBall ((c : ℂ) * u) rD := mem_closedBall_self hrD_pos.le
    obtain ⟨hcu_re, hcu_im, _, hcu_R, _⟩ := hD_prop _ hcu_cl
    have hcenter_hi : ‖F ((c : ℂ) * u) - u‖ ≤ (1 / 4) * ρ_frac * ‖u‖ := by
      rw [show F ((c : ℂ) * u) - u = G ((c : ℂ) * u) by
        rw [hF_eq hcu_re]; push_cast; field_simp [hc_pos.ne']; ring]
      have h1 := (div_le_iff₀ (lt_of_lt_of_le hR₀_pos hcu_R)).mp
        (by simpa [norm_div] using hG_small hcu_re hcu_im hcu_R)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at h1
      calc ‖G ((c : ℂ) * u)‖ ≤ (ρ_frac / (4 * c)) * (c * ‖u‖) := h1
        _ = (1 / 4) * ρ_frac * ‖u‖ := by field_simp [hc_pos.ne']
    dsimp [H] at hmmp
    rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (hne_on _ hcu_cl)) (by positivity)] at hmmp
    nlinarith [mul_pos hρ_pos hu_pos]
  obtain ⟨w, hw_cl, hFw⟩ := hex_root
  obtain ⟨hw_re, hw_im, hw_c0, hw_R, _⟩ := hD_prop w hw_cl
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let ζ : ℂ := 1 + (c : ℂ) * (G w / w)
  have hζ_sub : ‖ζ - 1‖ ≤ 1 / 2 := by
    have h2 : ‖(c : ℂ) * (G w / w)‖ ≤ 1 / 32 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      calc c * ‖G w / w‖ ≤ c * (ρ_frac / (4 * c)) :=
            mul_le_mul_of_nonneg_left (hG_small hw_re hw_im hw_R) hc_pos.le
        _ = ρ_frac / 4 := by field_simp [hc_pos.ne']
        _ ≤ 1 / 32 := by linarith
    simpa [ζ] using h2.trans (by norm_num)
  obtain ⟨hζ_re, hζ_arg⟩ := abs_arg_le_two_abs_im_of_sub_one_le_half hζ_sub
  have hw_arg_lt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
  have hζ_arg_lt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hζ_re)
  have hu_eq : u = ((c⁻¹ : ℝ) : ℂ) * (w * ζ) := by
    rw [← hFw, hF_eq hw_re]; dsimp [ζ]; push_cast; field_simp [hc_pos.ne', hw_ne]
  have hu_arg_eq : u.arg = w.arg + ζ.arg := by
    rw [hu_eq, Complex.arg_real_mul _ (inv_pos.mpr hc_pos)]
    exact arg_mul_eq_add_of_abs_lt_pi hw_ne (fun h0 ↦ by rw [h0] at hζ_re; simp at hζ_re)
      ((abs_add_le w.arg ζ.arg).trans_lt (by linarith))
  have harg_diff : |w.arg - u.arg| ≤ 2 * c * |(G w / w).im| := by
    rw [hu_arg_eq, show w.arg - (w.arg + ζ.arg) = -ζ.arg by ring, abs_neg]
    rw [show ζ.im = c * (G w / w).im by simp [ζ], abs_mul, abs_of_pos hc_pos] at hζ_arg; linarith
  exact ⟨w, hw_re, hw_im, hw_R, hFw, hw_c0, hw_cl, harg_diff⟩

private lemma julia_g_disk_re_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : ‖σ‖ = 1) {c : ℝ} (hc_pos : 0 < c)
    (hang : HasAngularDerivAt f σ σ (c : ℂ)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ ((σ + f z) / (σ - f z) - ((c⁻¹ : ℝ) : ℂ) * ((σ + z) / (σ - z))).re := by
  have hj := julia_lemma_of_hasAngularDerivAt hf hmaps hang z hz
  rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hj
  have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have h1fz := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hz))
  have hdz : 0 < ‖σ - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hz; rw [← h, hσ] at this; exact lt_irrefl 1 this))
  have hdfz : 0 < ‖σ - f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp (hmaps hz); rw [← h, hσ] at this; exact lt_irrefl 1 this))
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [re_cayley_eq_of_norm_eq_one hσ, re_cayley_eq_of_norm_eq_one hσ, sub_nonneg,
    mul_div_assoc', div_le_div_iff₀ hdz hdfz]
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ h1fz).mp hj) h1z.le) (inv_nonneg.mpr hc_pos.le)
  have hrew : c⁻¹ * (c * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * (1 - ‖f z‖ ^ 2) * (1 - ‖z‖ ^ 2)) =
      (1 - ‖f z‖ ^ 2) * ‖σ - z‖ ^ 2 := by field_simp [hc_pos.ne', h1z.ne']
  linarith

private lemma tendsto_herglotz_tail_measure_zero (σ : ℂ) (μ : Measure Circle)
    [IsFiniteMeasure μ] :
    Tendsto
      (fun m : ℕ ↦ μ.real {ζ : Circle | (m : ℝ) < |((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im|})
      atTop (𝓝 0) := by
  let E : ℕ → Set Circle := fun m ↦ {ζ : Circle | (m : ℝ) < |((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im|}
  have hs_m : Measurable (fun ζ : Circle ↦ ((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im) :=
    Complex.measurable_im.comp ((measurable_const.add measurable_subtype_coe).div
      (measurable_const.sub measurable_subtype_coe))
  have hE_m : ∀ m, NullMeasurableSet (E m) μ := fun m ↦
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hs_m)).nullMeasurableSet
  have hE_anti : Antitone E := fun m n hmn ζ hζ ↦
    show (m : ℝ) < |((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im| from
      lt_of_le_of_lt (Nat.cast_le.mpr hmn) hζ
  have hE_inter : (⋂ m : ℕ, E m) = ∅ := by
    ext ζ; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, E]
    obtain ⟨m, hm⟩ := exists_nat_ge |((σ + (ζ : ℂ)) / (σ - (ζ : ℂ))).im|
    exact ⟨m, not_lt.mpr hm⟩
  have hlim_enn := tendsto_measure_iInter_atTop hE_m hE_anti ⟨0, measure_ne_top μ _⟩
  rw [hE_inter, measure_empty] at hlim_enn
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enn

private lemma hyperbolicDist_cayleyInv_step_le {σ : ℂ} (hσ : ‖σ‖ = 1) {c c₀ ρ_frac : ℝ}
    (hc : 1 < c) (hρ_le8 : ρ_frac ≤ 1 / 8) {u v : ℂ}
    (hu_re : 0 < u.re) (hu_im : |u.im| ≤ u.re) (hu_pos : 0 < ‖u‖)
    (hv_re : 0 < v.re) (hv_im : |v.im| ≤ v.re)
    (hstep : c₀ * ‖u‖ ≤ ‖v‖) (hc₀_ge1 : 1 ≤ c₀)
    (hcl : v ∈ closedBall ((c : ℂ) * u) (ρ_frac * c * ‖u‖)) :
    TauCeti.hyperbolicDist (σ * ((u - 1) / (u + 1))) (σ * ((v - 1) / (v + 1))) ≤
      Real.log (4 * c + 1) := by
  rw [← Real.sinh_le_sinh, sinh_hyperbolicDist_cayleyInv hσ hu_re hv_re]
  have hre1 : ‖u‖ / 2 ≤ u.re := by linarith [cone_norm_le_two_re hu_re hu_im]
  have hre2 : ‖u‖ / 2 ≤ v.re := by nlinarith [cone_norm_le_two_re hv_re hv_im]
  have hsqrt_ge : ‖u‖ / 2 ≤ Real.sqrt (u.re * v.re) := by
    calc ‖u‖ / 2 = Real.sqrt ((‖u‖ / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (u.re * v.re) := Real.sqrt_le_sqrt (by nlinarith)
  have hdiff_le : ‖u - v‖ ≤ 2 * c * ‖u‖ := by
    have hcl' : ‖v - (c : ℂ) * u‖ ≤ ρ_frac * c * ‖u‖ := by
      simpa [mem_closedBall, dist_eq_norm] using hcl
    have htri := norm_add_le (u - (c : ℂ) * u) ((c : ℂ) * u - v)
    rw [sub_add_sub_cancel, norm_sub_rev ((c : ℂ) * u) v,
      show u - (c : ℂ) * u = -(((c - 1 : ℝ) : ℂ) * u) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
    have h1 : ρ_frac * c * ‖u‖ ≤ (1 / 8) * c * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_le8 (by linarith)) hu_pos.le
    have h2 : (c - 1) * ‖u‖ + (1 / 8) * c * ‖u‖ ≤ 2 * c * ‖u‖ := by nlinarith
    linarith
  have hsinh_le_2c : ‖u - v‖ / (2 * Real.sqrt (u.re * v.re)) ≤ 2 * c :=
    (div_le_div₀ (by positivity) hdiff_le hu_pos (by linarith)).trans_eq
      (mul_div_cancel_right₀ _ hu_pos.ne')
  have h2c_le : 2 * c ≤ Real.sinh (Real.log (4 * c + 1)) := by
    rw [Real.sinh_log (by positivity)]
    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 4 * c + 1)]
  exact hsinh_le_2c.trans h2c_le

private lemma tendsto_cayleyInv_of_geom_norm {σ : ℂ} (hσ : ‖σ‖ = 1) {c₀ : ℝ} (hc₀_gt1 : 1 < c₀)
    {w : ℕ → ℂ} (hw_re : ∀ n, 0 < (w n).re) (hw0_ge1 : 1 ≤ ‖w 0‖)
    (hw_step : ∀ n, c₀ * ‖w n‖ ≤ ‖w (n + 1)‖) :
    Tendsto (fun n ↦ σ * ((w n - 1) / (w n + 1))) atTop (𝓝 σ) := by
  have hc₀_pos : 0 < c₀ := by linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgeom : ∀ n, c₀ ^ n ≤ ‖w n‖ := fun n ↦ by
    induction n with
    | zero => simpa using hw0_ge1
    | succ n ih => rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih hc₀_pos.le).trans (hw_step n)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hc₀_gt1))
  have hw1 : w n + 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith [hw_re n]
  have hnorm_add : ‖w n‖ ≤ ‖w n + 1‖ := by
    have hsq : ‖w n‖ ^ 2 ≤ ‖w n + 1‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp only [normSq_apply, add_re, add_im, one_re, one_im]; nlinarith [hw_re n]
    nlinarith [norm_nonneg (w n), norm_nonneg (w n + 1)]
  rw [show σ * ((w n - 1) / (w n + 1)) - σ = -2 * σ / (w n + 1) by field_simp [hw1]; ring,
    norm_div, norm_mul, norm_neg, Complex.norm_ofNat, hσ, mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hc₀_pos n) ((hgeom n).trans hnorm_add)

private lemma cayley_halfplane_props {σ : ℂ} (hσ : ‖σ‖ = 1) :
    (∀ {w : ℂ}, 0 < w.re → (σ + σ * ((w - 1) / (w + 1))) / (σ - σ * ((w - 1) / (w + 1))) = w) ∧
    (∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      σ * (((σ + z) / (σ - z) - 1) / ((σ + z) / (σ - z) + 1)) = z) ∧
    DifferentiableOn ℂ (fun z ↦ (σ + z) / (σ - z)) (ball (0 : ℂ) 1) ∧
    DifferentiableOn ℂ (fun w ↦ σ * ((w - 1) / (w + 1))) {w : ℂ | 0 < w.re} := by
  have hσ_ne : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ]; exact one_ne_zero)
  refine ⟨fun {w} hw ↦ ?_, fun {z} hz ↦ ?_, ?_, ?_⟩
  · have hw1 : w + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
    have hd : σ - σ * ((w - 1) / (w + 1)) ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      have hlt := mem_ball_zero_iff.mp (cayleyInv_mem_ball hσ hw)
      rw [← h0, hσ] at hlt; exact lt_irrefl 1 hlt
    field_simp [hw1, hd, hσ_ne]; ring
  · have hd : σ - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      have hlt := mem_ball_zero_iff.mp hz; rw [← h0, hσ] at hlt; exact lt_irrefl 1 hlt
    have ha : (σ + z) / (σ - z) + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at this
      have hpos : 0 < ((σ + z) / (σ - z)).re := by
        rw [re_cayley_eq_of_norm_eq_one hσ]
        exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
          (sq_pos_of_pos (norm_pos_iff.mpr hd))
      linarith
    field_simp [hd, ha, hσ_ne]; ring
  · exact (differentiableOn_id.const_add σ).div (differentiableOn_id.const_sub σ) fun z hz h0 ↦ by
      have hlt := mem_ball_zero_iff.mp hz
      rw [← sub_eq_zero.mp h0, hσ] at hlt; exact lt_irrefl 1 hlt
  · exact ((differentiableOn_id.sub (differentiableOn_const 1)).div
      (differentiableOn_id.add (differentiableOn_const 1)) fun w hw h0 ↦ by
        have hw_pos : 0 < w.re := hw
        have := congrArg Complex.re h0; simp at this; linarith).const_mul σ

/-- **Poggi-Corradini regular backward orbit theorem**: if `f` is a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` with finite angular derivative `c > 1` at a boundary fixed point
`σ ∈ sphere 0 1`, then there exists a backward orbit `(z n)` in `Metric.ball (0 : ℂ) 1`
(`f (z (n + 1)) = z n`) with uniformly bounded hyperbolic step
`TauCeti.hyperbolicDist (z n) (z (n + 1)) ≤ M` converging to `σ`. -/
theorem exists_backwardOrbit_of_hasAngularDerivAt_gt_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : ‖σ‖ = 1) {c : ℝ} (hc : 1 < c)
    (hang : HasAngularDerivAt f σ σ (c : ℂ)) :
    ∃ (z : ℕ → ℂ) (M : ℝ),
      (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
      (∀ n, f (z (n + 1)) = z n) ∧
      (∀ n, TauCeti.hyperbolicDist (z n) (z (n + 1)) ≤ M) ∧
      Tendsto z atTop (𝓝 σ) := by
  have hc_pos : 0 < c := by linarith
  let Ψ : ℂ → ℂ := fun z ↦ (σ + z) / (σ - z)
  let Ψinv : ℂ → ℂ := fun w ↦ σ * ((w - 1) / (w + 1))
  obtain ⟨hΨ_Ψinv, hΨinv_Ψ, hΨ_diff, hΨinv_diff⟩ := cayley_halfplane_props hσ
  let g_disk : ℂ → ℂ := fun z ↦ Ψ (f z) - ((c⁻¹ : ℝ) : ℂ) * Ψ z
  have hg_diff : DifferentiableOn ℂ g_disk (ball (0 : ℂ) 1) :=
    (hΨ_diff.comp hf hmaps).sub ((differentiableOn_const _).mul hΨ_diff)
  have hg_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (g_disk z).re := fun z hz ↦
    julia_g_disk_re_nonneg hf hmaps hσ hc_pos hang hz
  obtain ⟨μ, _, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hg_diff hg_re
  set b : ℝ := (g_disk 0).im
  have hμ0 := measure_singleton_eq_zero_of_hasAngularDerivAt hmaps hσ hc_pos hang hrep
  let F : ℂ → ℂ := fun w ↦ Ψ (f (Ψinv w))
  let G : ℂ → ℂ := fun w ↦ g_disk (Ψinv w)
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} :=
    hΨ_diff.comp (hf.comp hΨinv_diff fun _ hw ↦ cayleyInv_mem_ball hσ hw)
      fun _ hw ↦ hmaps (cayleyInv_mem_ball hσ hw)
  have hF_eq : ∀ {w : ℂ}, 0 < w.re → F w = ((c⁻¹ : ℝ) : ℂ) * w + G w := fun {w} hw ↦ by
    dsimp [F, G, g_disk, Ψ, Ψinv]; rw [hΨ_Ψinv hw]; ring
  have hG_rep : ∀ {w : ℂ}, 0 < w.re → G w = μ.herglotzTransform (Ψinv w) + (b : ℂ) * I :=
    fun {w} hw ↦ hrep (Ψinv w) (cayleyInv_mem_ball hσ hw)
  have htail_lim := tendsto_herglotz_tail_measure_zero σ μ
  set c₀ : ℝ := (c + 1) / 2
  have hc₀_gt1 : 1 < c₀ := by dsimp [c₀]; linarith
  have hc₀_pos : 0 < c₀ := by linarith
  set C_geo : ℝ := c₀ / (c₀ - 1)
  have hC_geo_pos : 0 < C_geo := div_pos hc₀_pos (sub_pos.mpr hc₀_gt1)
  set ρ_frac : ℝ := min (1 / 8) ((c - 1) / (4 * c))
  have hρ_pos : 0 < ρ_frac := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hρ_le8 : ρ_frac ≤ 1 / 8 := min_le_left _ _
  have hρ_c0 : c₀ ≤ (1 - ρ_frac) * c := by
    have h1 : ρ_frac * c ≤ (c - 1) / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_right (1 / 8) ((c - 1) / (4 * c))) hc_pos.le).trans_eq
        (show (c - 1) / (4 * c) * c = (c - 1) / 4 by field_simp [hc_pos.ne'])
    dsimp [c₀]; linarith
  set ε_G : ℝ := ρ_frac / (4 * c)
  have hεG_pos : 0 < ε_G := div_pos hρ_pos (by positivity)
  set δ_ang : ℝ := Real.pi / (16 * c)
  have hδang_pos : 0 < δ_ang := div_pos Real.pi_pos (by positivity)
  obtain ⟨M₀, hM₀_1, hM₀_2⟩ :=
    ((htail_lim.eventually (Iio_mem_nhds (show 0 < ε_G / 10 by positivity))).and
      (htail_lim.eventually (Iio_mem_nhds (show 0 < δ_ang / (32 * C_geo) by positivity)))).exists
  set R₀ : ℝ := max (max 1 (2 * (|b| + (2 + 2 * (M₀ : ℝ)) * μ.real univ) / (ε_G / 2) + 1))
    (max (4 * |b| * C_geo / δ_ang + 1)
      (max (Real.sqrt (8 * μ.real univ * C_geo / δ_ang) + 1)
        (16 * (M₀ : ℝ) * μ.real univ * C_geo / δ_ang + 1)))
  have hR₀_ge1 : 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR₀_pos : 0 < R₀ := by linarith
  have hG_small : ∀ {w : ℂ}, 0 < w.re → |w.im| ≤ w.re → R₀ ≤ ‖w‖ → ‖G w / w‖ ≤ ε_G :=
    fun {w} hre him hR ↦ by
      rw [hG_rep hre]
      exact herglotz_cone_norm_div_le hσ hμ0 b hR₀_ge1 hεG_pos hM₀_1
        (le_trans (le_max_right _ _) (le_max_left _ _)) hre him hR
  let Good : ℕ → (ℕ → ℂ) → Prop := fun n v ↦
    v 0 = (R₀ : ℂ) ∧
    (∀ k ≤ n, 0 < (v k).re ∧ |(v k).im| ≤ (v k).re ∧ R₀ ≤ ‖v k‖) ∧
    (∀ k < n, F (v (k + 1)) = v k ∧ c₀ * ‖v k‖ ≤ ‖v (k + 1)‖ ∧
      v (k + 1) ∈ closedBall ((c : ℂ) * v k) (ρ_frac * c * ‖v k‖) ∧
      |(v (k + 1)).arg - (v k).arg| ≤ 2 * c * |(G (v (k + 1)) / v (k + 1)).im|)
  have hGood_arg : ∀ n v, Good n v → |(v n).arg| ≤ Real.pi / 8 := fun n v ⟨hv0, hv_c, hv_s⟩ ↦ by
    have htele : ∀ m ≤ n, |(v m).arg| ≤
        ∑ k ∈ Finset.range m, 2 * c * |(G (v (k + 1)) / v (k + 1)).im| := fun m ↦ by
      induction m with
      | zero => intro _; rw [hv0, Complex.arg_ofReal_of_nonneg hR₀_pos.le, abs_zero]; simp
      | succ m ih =>
        intro hm; rw [Finset.sum_range_succ]
        have htri := abs_add_le (v m).arg ((v (m + 1)).arg - (v m).arg)
        rw [add_sub_cancel] at htri
        linarith [ih (Nat.le_of_succ_le hm), (hv_s m (Nat.lt_of_succ_le hm)).2.2.2]
    have hsum := herglotz_cone_sum_im_lt hσ hμ0 b hc₀_gt1 hR₀_pos hδang_pos hM₀_2
      (lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (lt_of_lt_of_le (by linarith)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      (lt_of_lt_of_le (by linarith)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      n (fun k ↦ v (k + 1)) (fun k hk ↦ hv_c (k + 1) hk) (fun k hk ↦ (hv_s (k + 1) hk).2.1)
    have hcongr : ∑ k ∈ Finset.range n, |(G (v (k + 1)) / v (k + 1)).im| < δ_ang := by
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_lt hsum
      rw [hG_rep (hv_c (k + 1) (Finset.mem_range.mp hk)).1]
    have h1 := htele n le_rfl; rw [← Finset.mul_sum] at h1
    have h2 : 2 * c * δ_ang = Real.pi / 8 := by dsimp [δ_ang]; field_simp [hc_pos.ne']; ring
    nlinarith
  have hnext : ∀ n (v : ℕ → ℂ), Good n v →
      ∃ w_next : ℂ, Good (n + 1) (Function.update v (n + 1) w_next) := fun n v hv ↦ by
    obtain ⟨w_next, hre, him, hR, hFw, hc0, hcl, harg⟩ :=
      backward_step_exists hc hc₀_gt1 hρ_pos hρ_le8 hρ_c0 hR₀_pos hF_diff hF_eq hG_small
        (hv.2.1 n le_rfl).2.2 (hGood_arg n v hv)
    refine ⟨w_next, by rw [Function.update_of_ne (Nat.succ_ne_zero n).symm]; exact hv.1,
      fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · simpa using ⟨hre, him, hR⟩
      · rw [Function.update_of_ne (by omega)]; exact hv.2.1 k (Nat.lt_succ_iff.mp hlt)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · rw [Function.update_self, Function.update_of_ne (by omega)]; exact ⟨hFw, hc0, hcl, harg⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hv.2.2 k hlt
  have hGood0 : Good 0 (fun _ ↦ (R₀ : ℂ)) :=
    ⟨rfl, fun k hk ↦ by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
      simp [hR₀_pos, hR₀_pos.le, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le],
      fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  let S : (n : ℕ) → {v : ℕ → ℂ // Good n v} := fun n ↦
    Nat.rec ⟨fun _ ↦ (R₀ : ℂ), hGood0⟩
      (fun m p ↦ ⟨Function.update p.1 (m + 1) (Classical.choose (hnext m p.1 p.2)),
        Classical.choose_spec (hnext m p.1 p.2)⟩) n
  have hS_agree : ∀ n d k, k ≤ n → (S (n + d)).1 k = (S n).1 k := fun n d ↦ by
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro k hk
      change Function.update (S (n + d)).1 (n + d + 1) _ k = (S n).1 k
      rw [Function.update_of_ne (by omega)]; exact ih k hk
  let w : ℕ → ℂ := fun n ↦ (S n).1 n
  have hw_eq_S : ∀ n k, k ≤ n → (S n).1 k = w k := fun n k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; exact hS_agree k d k le_rfl
  have hw_cone : ∀ n, 0 < (w n).re ∧ |(w n).im| ≤ (w n).re ∧ R₀ ≤ ‖w n‖ := fun n ↦
    (S n).2.2.1 n le_rfl
  have hw_step : ∀ n, F (w (n + 1)) = w n ∧ c₀ * ‖w n‖ ≤ ‖w (n + 1)‖ ∧
      w (n + 1) ∈ closedBall ((c : ℂ) * w n) (ρ_frac * c * ‖w n‖) := fun n ↦ by
    have h := (S (n + 1)).2.2.2 n (Nat.lt_succ_self n)
    rw [hw_eq_S (n + 1) (n + 1) le_rfl, hw_eq_S (n + 1) n (Nat.le_succ n)] at h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨fun n ↦ Ψinv (w n), Real.log (4 * c + 1),
    fun n ↦ cayleyInv_mem_ball hσ (hw_cone n).1, fun n ↦ ?_,
    fun n ↦ hyperbolicDist_cayleyInv_step_le hσ hc hρ_le8 (hw_cone n).1 (hw_cone n).2.1
      (lt_of_lt_of_le hR₀_pos (hw_cone n).2.2) (hw_cone (n + 1)).1 (hw_cone (n + 1)).2.1
      (hw_step n).2.1 hc₀_gt1.le (hw_step n).2.2,
    tendsto_cayleyInv_of_geom_norm hσ hc₀_gt1 (fun n ↦ (hw_cone n).1)
      (hR₀_ge1.trans (hw_cone 0).2.2) (fun n ↦ (hw_step n).2.1)⟩
  have hinv := congrArg Ψinv (hw_step n).1
  dsimp [F, Ψ, Ψinv] at hinv ⊢
  rwa [hΨinv_Ψ (hmaps (cayleyInv_mem_ball hσ (hw_cone (n + 1)).1))] at hinv

end BackwardOrbit

/-! ### Section 3: Repelling Fixed Points Force an Inscribed Strip -/

section InscribedStrip

private lemma tanh_le_tanh {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  have heq : ∀ t : ℝ, Real.tanh t = 1 - 2 / (Real.exp (2 * t) + 1) := fun t ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
    rw [Real.exp_neg, h2]; field_simp [hp]; ring
  rw [heq x, heq y]
  have hle : Real.exp (2 * x) + 1 ≤ Real.exp (2 * y) + 1 := by
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * x ≤ 2 * y)]
  linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hle]

/-- **Repelling fixed points force an inscribed horizontal strip**: if `φ`
is a non-elliptic holomorphic semigroup on `Metric.ball (0 : ℂ) 1` admitting a repelling fixed
point `σ`, then its Koenigs domain `koenigsDomain φ` contains a full horizontal strip
`{w : ℂ | y₁ < w.im ∧ w.im < y₂}` with `y₁ < y₂`. -/
theorem IsRepellingFixedPt.exists_strip_subset_koenigsDomain {φ : ℝ → ℂ → ℂ} {σ : ℂ}
    (hφ : IsNonEllipticSemigroup φ) (hrep : IsRepellingFixedPt φ σ) :
    ∃ y₁ y₂ : ℝ, y₁ < y₂ ∧ {w : ℂ | y₁ < w.im ∧ w.im < y₂} ⊆ koenigsDomain φ := by
  obtain ⟨⟨hsemi, hσ, _⟩, c, hc, hang⟩ := isRepellingFixedPt_iff.mp hrep
  obtain ⟨z, M, hz_mem, hz_step, hz_dist, _⟩ :=
    exists_backwardOrbit_of_hasAngularDerivAt_gt_one
      (hsemi.differentiableOn zero_le_one) (hsemi.mapsTo zero_le_one) hσ hc hang
  obtain ⟨hh_diff, hh_inj, hh_conj⟩ := isKoenigsMap_iff.mp hφ.isKoenigsMap_koenigsMap.1
  have hh_orbit : ∀ n : ℕ, koenigsMap φ (z n) = koenigsMap φ (z 0) - (n : ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hh_conj 1 zero_le_one (z (n + 1)) (hz_mem (n + 1))
      rw [hz_step n, ih] at h1; push_cast at h1 ⊢; linear_combination -h1
  have hz_ne_succ : ∀ n : ℕ, z n ≠ z (n + 1) := fun n heq ↦ by
    have h1 := congrArg (koenigsMap φ) heq
    rw [hh_orbit n, hh_orbit (n + 1)] at h1; push_cast at h1
    exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination h1)
  have hM_pos : 0 < Real.tanh M := by
    have h0 := mem_ball_zero_iff.mp (hz_mem 0)
    have h1 := mem_ball_zero_iff.mp (hz_mem 1)
    have hph_pos : 0 < TauCeti.pseudoHyperbolicExpr (z 0) (z 1) := by
      rw [TauCeti.pseudoHyperbolicExpr_def]
      exact norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr (hz_ne_succ 0))
        (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one h0.le h1))
    rw [← TauCeti.tanh_hyperbolicDist h0 h1] at hph_pos
    exact hph_pos.trans_le (tanh_le_tanh (hz_dist 0))
  set tM : ℝ := Real.tanh M
  have htM_lt1 : tM < 1 := Real.tanh_lt_one M
  set r : ℝ := (1 - tM) ^ 2 / (4 * tM)
  have hr_pos : 0 < r := div_pos (sq_pos_of_pos (sub_pos.mpr htM_lt1)) (by positivity)
  have hball_sub : ∀ n : ℕ, Metric.ball (koenigsMap φ (z n)) r ⊆ koenigsDomain φ := fun n ↦ by
    set a : ℂ := z n
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp (hz_mem n)
    have hna_lt : ‖-a‖ < 1 := by simpa using ha_lt
    let τ : ℂ → ℂ := fun u ↦ (u - (-a)) / (1 - starRingEnd ℂ (-a) * u)
    have hτ_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hna_lt
    have hτ_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna_lt
    have hτ_inj := (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna_lt).injOn
    let u : ℂ := (z (n + 1) - a) / (1 - starRingEnd ℂ a * z (n + 1))
    have hu_mem := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt (hz_mem (n + 1))
    have hτu : τ u = z (n + 1) := by
      simpa [τ, u] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt (hz_mem (n + 1))
    have hu_norm : ‖u‖ ≤ tM := by
      rw [show ‖u‖ = TauCeti.pseudoHyperbolicExpr (z (n + 1)) a from
          (TauCeti.pseudoHyperbolicExpr_def (z (n + 1)) a).symm,
        ← TauCeti.tanh_hyperbolicDist (mem_ball_zero_iff.mp (hz_mem (n + 1))) ha_lt,
        TauCeti.hyperbolicDist_comm]
      exact tanh_le_tanh (hz_dist n)
    let g : ℂ → ℂ := koenigsMap φ ∘ τ
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hh_diff.comp hτ_diff hτ_maps
    have hg_inj : InjOn g (ball (0 : ℂ) 1) := hh_inj.comp hτ_inj hτ_maps
    have hg0 : g 0 = koenigsMap φ a := by simp [g, τ]
    have hgu : g u = koenigsMap φ a - 1 := by
      dsimp [g, a]; rw [hτu, hh_orbit n, hh_orbit (n + 1)]; push_cast; ring
    have hd0 : deriv g 0 ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hg_diff isOpen_ball hg_inj (mem_ball_self one_pos)
    have hS : IsSchlicht (fun w ↦ (g w - g 0) / deriv g 0) := by
      refine isSchlicht_iff.mpr ⟨(hg_diff.sub_const _).div_const _, fun w₁ hw₁ w₂ hw₂ heq ↦
        hg_inj hw₁ hw₂ (sub_left_inj.mp ((div_left_inj₀ hd0).mp heq)), by simp, ?_⟩
      have hdg :=
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      rw [((hdg.sub_const (g 0)).div_const (deriv g 0)).deriv, div_self hd0]
    have hgrowth := (norm_bounds_of_isSchlicht hS hu_mem).2
    rw [norm_div, hgu, hg0, show koenigsMap φ a - 1 - koenigsMap φ a = -1 by ring,
      norm_neg, norm_one] at hgrowth
    have hu_lt1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_mem
    have hmono_t : ‖u‖ / (1 - ‖u‖) ^ 2 ≤ tM / (1 - tM) ^ 2 :=
      div_le_div₀ hM_pos.le hu_norm (sq_pos_of_pos (sub_pos.mpr htM_lt1))
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hdg_ge : (1 - tM) ^ 2 / tM ≤ ‖deriv g 0‖ := by
      have hcomb := hgrowth.trans hmono_t
      rw [div_le_div_iff₀ (norm_pos_iff.mpr hd0) (sq_pos_of_pos (sub_pos.mpr htM_lt1))] at hcomb
      rw [div_le_iff₀ hM_pos]; linarith
    have hkoebe := one_fourth_norm_deriv_le_conformalBoundaryDist_disk hg_diff hg_inj
    rw [conformalBoundaryDist_def, hg0] at hkoebe
    have hr_le : r ≤ Metric.infDist (koenigsMap φ a) (g '' ball (0 : ℂ) 1)ᶜ := by
      calc r = (1 / 4 : ℝ) * ((1 - tM) ^ 2 / tM) := by dsimp [r]; ring
        _ ≤ (1 / 4 : ℝ) * ‖deriv g 0‖ := mul_le_mul_of_nonneg_left hdg_ge (by norm_num)
        _ ≤ Metric.infDist (koenigsMap φ a) (g '' ball (0 : ℂ) 1)ᶜ := hkoebe
    intro w hw
    have hw_in_g : w ∈ g '' ball (0 : ℂ) 1 := by
      by_contra hnot
      have hle := Metric.infDist_le_dist_of_mem (x := koenigsMap φ a) (mem_compl hnot)
      rw [Metric.mem_ball, dist_comm] at hw; linarith
    obtain ⟨v, hv, rfl⟩ := hw_in_g
    exact ⟨τ v, hτ_maps hv, rfl⟩
  set y₀ : ℝ := (koenigsMap φ (z 0)).im
  refine ⟨y₀ - r / 2, y₀ + r / 2, by linarith, fun w hw ↦ ?_⟩
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨n, hn⟩ := exists_nat_ge ((koenigsMap φ (z 0)).re - w.re)
  let w₀ : ℂ := ⟨(koenigsMap φ (z 0)).re - (n : ℝ), w.im⟩
  have hw₀_mem : w₀ ∈ Metric.ball (koenigsMap φ (z n)) r := by
    rw [Metric.mem_ball, dist_eq_norm, hh_orbit n,
      show w₀ - (koenigsMap φ (z 0) - (n : ℂ)) = ((w.im - y₀ : ℝ) : ℂ) * I by
        apply Complex.ext <;> simp [w₀, y₀],
      norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
    have habs : |w.im - y₀| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hw_eq : w = w₀ + ((w.re - ((koenigsMap φ (z 0)).re - (n : ℝ)) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [w₀]
  rw [hw_eq]
  exact (isKoenigsDomain_iff.mp hφ.isKoenigsDomain_koenigsDomain.1).2.2.2.2
    w₀ (hball_sub n hw₀_mem) _ (by linarith)

end InscribedStrip

end Complex
