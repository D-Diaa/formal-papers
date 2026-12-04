module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.BoundedVariation.Space

import PaperLib.Analysis.BoundedVariation.BanachAlgebra.NonSeparability
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.L1Convergence
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# One-Dimensional Bounded-Variation Compactness, $L^p$ Embeddings, and Lower Semicontinuity

This module establishes the one-dimensional `BV(a, b) ↪ L^p(a, b)` (`1 ≤ p ≤ ∞`) embeddings,
uniform essential-supremum estimates, lower semicontinuity under `L^p(Ω)` convergence, the compact
embedding `BV(a, b) ↪ L^p(a, b)` for `1 ≤ p < ∞`, and sharp counterexamples separating finite `p`
from `p = ∞` as well as illustrating unbounded-variation limits of convergent `L^p` sequences.

## Main declarations

* `BoundedVariationOn.abs_le_inv_length_add_eVariationOn_Ioo`,
  `TauCeti.MemBV.exists_ae_eq_abs_le_of_Ioo`, `TauCeti.MemBV.memLp_of_Ioo`,
  `TauCeti.MemBV.eLpNorm_le_of_Ioo`, `TauCeti.BV.toLpIoo`, `TauCeti.BV.toLpIoo_def`,
  `TauCeti.BV.coeFn_toLpIoo`, `TauCeti.BV.toLpIoo_injective`, `TauCeti.BV.norm_toLpIoo_le`:
  uniform `L^∞` bounds and continuous linear embeddings
  `TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ →L[ℝ] L^p(a, b)`.
* `MeasureTheory.totalVariationOn_le_liminf_of_tendsto_Lp`,
  `MeasureTheory.totalVariationOn_le_liminf_of_tendsto_eLpNorm`,
  `MeasureTheory.totalVariationOn_le_of_tendsto_Lp`, `MeasureTheory.memBV_of_tendsto_Lp`: lower
  semicontinuity of distributional total variation under `L^p(Ω)` convergence (`1 ≤ p ≤ ∞`).
* `MeasureTheory.exists_subseq_tendsto_Lp_of_memBV_bdd`,
  `TauCeti.BV.exists_subseq_tendsto_Lp_of_isBounded`, `TauCeti.BV.isCompactOperator_toLpIoo`:
  one-dimensional BV compactness in `L^p(a, b)` simultaneously across all `1 ≤ p < ∞` with the
  sharp `liminf` total-variation bound.
* `TauCeti.BV.not_memBV_of_tendsto_Lp_unboundedVariation`,
  `TauCeti.BV.not_exists_subseq_tendsto_Linf_of_bv_bdd`: sharpness witnesses for unbounded
  `L^p`-limit variation and non-compactness at `p = ∞`.
-/

public section

noncomputable section

open BoundedVariationOn Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Uniform $L^\infty$ Bound and $L^p$ Inclusion on Bounded Open Intervals -/

namespace BoundedVariationOn

/-- Pointwise bound on an open interval `(a, b)` (`a < b`): an integrable function of bounded
Jordan variation satisfies
`|u x| ≤ (b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) + (eVariationOn u (Set.Ioo a b)).toReal`
at every `x ∈ Set.Ioo a b`. -/
theorem abs_le_inv_length_add_eVariationOn_Ioo {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Set.Ioo a b) volume) (hbv : BoundedVariationOn u (Set.Ioo a b))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    |u x| ≤ (b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) +
      (eVariationOn u (Set.Ioo a b)).toReal := by
  have hvol_ne : volume (Set.Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hfin : (volume.restrict (Set.Ioo a b)) Set.univ < ⊤ := by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨hfin⟩
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ y ∈ Set.Ioo a b, |u x| ≤ |u y| + (eVariationOn u (Set.Ioo a b)).toReal := by
    intro y hy
    have hdist := hbv.dist_le hx hy
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_abs_le_abs_sub (u x) (u y)]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ |u x|) (Set.Ioo a b) volume :=
    integrableOn_const hvol_ne
  have hint_rhs :
      IntegrableOn (fun y ↦ |u y| + (eVariationOn u (Set.Ioo a b)).toReal) (Set.Ioo a b) volume :=
    hu.abs.add (integrableOn_const hvol_ne)
  have hint_le :
      (∫ _ in Set.Ioo a b, |u x|) ≤
        ∫ y in Set.Ioo a b, (|u y| + (eVariationOn u (Set.Ioo a b)).toReal) :=
    setIntegral_mono_on hint_const hint_rhs measurableSet_Ioo hpt
  rw [setIntegral_const, smul_eq_mul, integral_add hu.abs (integrableOn_const hvol_ne),
    setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal hlen.le] at hint_le
  have hdiv := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hlen.le)
  rw [← mul_assoc, inv_mul_cancel₀ hlen.ne', one_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hlen.ne', one_mul] at hdiv
  exact hdiv

end BoundedVariationOn

namespace TauCeti.MemBV

/-- Any `u` in `TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` (`a < b`) admits a right-continuous
representative `g` on `(a, b)` matching its distributional variation and bounded everywhere on
`(a, b)` by `(b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) + |Du|(a, b).toReal`. -/
theorem exists_ae_eq_abs_le_of_Ioo {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u) :
    ∃ g : ℝ → ℝ, g =ᵐ[volume.restrict (Set.Ioo a b)] u ∧
      (∀ x ∈ Set.Ioo a b, ContinuousWithinAt g (Set.Ici x) x) ∧
      eVariationOn g (Set.Ioo a b) = totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u ∧
      ∀ x ∈ Set.Ioo a b,
        |g x| ≤ (b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) +
          (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u).toReal := by
  obtain ⟨g, hg_ae, hg_rc, hg_var⟩ := exists_ae_eq_rightContinuous_eVariationOn_Ioo hab
    hu.integrableOn.locallyIntegrableOn hu.totalVariationOn_lt_top
  refine ⟨g, hg_ae, hg_rc, hg_var, fun x hx ↦ ?_⟩
  have hg_int : IntegrableOn g (Set.Ioo a b) volume := hu.integrableOn.congr_fun_ae hg_ae.symm
  have hg_bv : BoundedVariationOn g (Set.Ioo a b) := by
    rw [BoundedVariationOn, hg_var]
    exact hu.totalVariationOn_lt_top.ne
  have hle := abs_le_inv_length_add_eVariationOn_Ioo hab hg_int hg_bv hx
  rw [hg_var] at hle
  have hint_eq : ∫ y in Set.Ioo a b, |g y| = ∫ y in Set.Ioo a b, |u y| :=
    integral_congr_ae (hg_ae.mono fun y hy ↦ by simp only [hy])
  rwa [hint_eq] at hle

/-- Every function in `TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` (`a < b`) lies in
`L^p(Ioo a b)` for all exponents `p : ℝ≥0∞` (`0 ≤ p ≤ ∞`). -/
theorem memLp_of_Ioo {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u) (p : ℝ≥0∞) :
    MemLp u p (volume.restrict (Set.Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨g, hg_ae, -, -, hg_bdd⟩ := exists_ae_eq_abs_le_of_Ioo hab hu
  set C := (b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) +
    (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u).toReal
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioo a b), ‖u x‖ ≤ C := by
    filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioo] with x hgx hx
    rw [← hgx, Real.norm_eq_abs]
    exact hg_bdd x hx
  exact (memLp_top_of_bound hu.integrableOn.aestronglyMeasurable C hbound).mono_exponent le_top

/-- Quantitative `L^p(Ioo a b)` norm bound for functions of bounded variation on `(a, b)`:
`eLpNorm u p (volume.restrict (Set.Ioo a b))` is at most
`ENNReal.ofReal (b - a) ^ p.toReal⁻¹` times
`ENNReal.ofReal ((b - a)⁻¹ * ∫ |u| + |Du|(Ioo a b).toReal)`. -/
theorem eLpNorm_le_of_Ioo {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u) (p : ℝ≥0∞) :
    eLpNorm u p (volume.restrict (Set.Ioo a b)) ≤
      ENNReal.ofReal (b - a) ^ p.toReal⁻¹ *
        ENNReal.ofReal ((b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) +
          (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u).toReal) := by
  obtain ⟨g, hg_ae, -, -, hg_bdd⟩ := exists_ae_eq_abs_le_of_Ioo hab hu
  set C := (b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) +
    (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u).toReal
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioo a b), ‖u x‖ ≤ C := by
    filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioo] with x hgx hx
    rw [← hgx, Real.norm_eq_abs]
    exact hg_bdd x hx
  have hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioo a b)) :=
    hu.integrableOn.aestronglyMeasurable
  simpa only [Measure.restrict_apply_univ, Real.volume_Ioo] using
    eLpNorm_le_of_ae_bound (p := p) hmeas hbound

end TauCeti.MemBV

namespace TauCeti.BV

private def toLpIooLinear {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) :
    BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ →ₗ[ℝ] Lp ℝ p (volume.restrict (Set.Ioo a b)) where
  toFun u := (u.memBV.memLp_of_Ioo hab p).toLp u
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((u + v).memBV.memLp_of_Ioo hab p),
      Lp.coeFn_add ((u.memBV.memLp_of_Ioo hab p).toLp u) ((v.memBV.memLp_of_Ioo hab p).toLp v),
      MemLp.coeFn_toLp (u.memBV.memLp_of_Ioo hab p),
      MemLp.coeFn_toLp (v.memBV.memLp_of_Ioo hab p),
      coeFn_add u v] with x h1 h2 h3 h4 h5
    change _ = _ at h5
    rw [h1, h5, Pi.add_apply, h2, Pi.add_apply, h3, h4]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((c • u).memBV.memLp_of_Ioo hab p),
      Lp.coeFn_smul c ((u.memBV.memLp_of_Ioo hab p).toLp u),
      MemLp.coeFn_toLp (u.memBV.memLp_of_Ioo hab p),
      coeFn_smul c u] with x h1 h2 h3 h4
    change _ = _ at h4
    simp only [RingHom.id_apply]
    rw [h1, h4, Pi.smul_apply, h2, Pi.smul_apply, h3, smul_eq_mul]

private theorem norm_toLpIooLinear_le {a b : ℝ} (hab : a < b) (p : ℝ≥0∞)
    (u : BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩) :
    ‖toLpIooLinear hab p u‖ ≤
      ((ENNReal.ofReal (b - a) ^ p.toReal⁻¹).toReal * ((b - a)⁻¹ + 1)) * ‖u‖ := by
  have hlen : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hC :
      (b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) +
        (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u).toReal ≤
      ((b - a)⁻¹ + 1) * ‖u‖ := by
    have hL1_eq : (∫ y in Set.Ioo a b, |u y|) = ‖u.toL1‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae (.of_forall fun _ ↦ (Real.norm_eq_abs _).symm)
    have hL1_le : (∫ y in Set.Ioo a b, |u y|) ≤ ‖u‖ := hL1_eq.symm ▸ u.norm_toL1_le
    have hvar_le : (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u).toReal ≤ ‖u‖ := by
      rw [BV.norm_def]
      exact le_add_of_nonneg_left (norm_nonneg _)
    calc
      (b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) +
          (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u).toReal
          ≤ (b - a)⁻¹ * ‖u‖ + ‖u‖ := by gcongr
      _ = ((b - a)⁻¹ + 1) * ‖u‖ := by ring
  have hmul :
      ENNReal.ofReal (b - a) ^ p.toReal⁻¹ *
          ENNReal.ofReal ((b - a)⁻¹ * (∫ y in Set.Ioo a b, |u y|) +
            (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u).toReal) ≤
        ENNReal.ofReal (b - a) ^ p.toReal⁻¹ * ENNReal.ofReal (((b - a)⁻¹ + 1) * ‖u‖) :=
    mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hC) (by positivity)
  have heLp := (MemBV.eLpNorm_le_of_Ioo hab u.memBV p).trans hmul
  rw [Lp.norm_def, show eLpNorm (toLpIooLinear hab p u) p (volume.restrict (Set.Ioo a b)) =
      eLpNorm u p (volume.restrict (Set.Ioo a b)) from
    eLpNorm_congr_ae (MemLp.coeFn_toLp (u.memBV.memLp_of_Ioo hab p))]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top) heLp).trans ?_
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_assoc]

/-- The continuous linear inclusion
`TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ →L[ℝ] Lp ℝ p (volume.restrict (Set.Ioo a b))`
for `a < b` and `1 ≤ p ≤ ∞`. -/
def toLpIoo {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ →L[ℝ] Lp ℝ p (volume.restrict (Set.Ioo a b)) :=
  (toLpIooLinear hab p).mkContinuous
    ((ENNReal.ofReal (b - a) ^ p.toReal⁻¹).toReal * ((b - a)⁻¹ + 1))
    (norm_toLpIooLinear_le hab p)

/-- Unfolding formula for `BV.toLpIoo hab p u`. -/
theorem toLpIoo_def {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩) :
    toLpIoo hab p u = (u.memBV.memLp_of_Ioo hab p).toLp u := (rfl)

/-- Every `L^p(Ioo a b)` class produced by `BV.toLpIoo` agrees almost everywhere on `(a, b)`
with the underlying BV representative. -/
theorem coeFn_toLpIoo {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩) :
    (toLpIoo hab p u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] u :=
  MemLp.coeFn_toLp (u.memBV.memLp_of_Ioo hab p)

/-- The continuous linear embedding `BV.toLpIoo hab p` is injective. -/
theorem toLpIoo_injective {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (toLpIoo hab p) := by
  intro u v h
  apply BV.ext
  exact (coeFn_toLpIoo hab p u).symm.trans (h ▸ coeFn_toLpIoo hab p v)

/-- Explicit operator-norm bound on `BV.toLpIoo hab p`. -/
theorem norm_toLpIoo_le {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩) :
    ‖toLpIoo hab p u‖ ≤
      ((ENNReal.ofReal (b - a) ^ p.toReal⁻¹).toReal * ((b - a)⁻¹ + 1)) * ‖u‖ :=
  norm_toLpIooLinear_le hab p u

end TauCeti.BV

/-! ### Lower Semicontinuity of Total Variation Under $L^p(\Omega)$ Convergence -/

namespace MeasureTheory

section LpLowerSemicontinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}

omit [OpensMeasurableSpace E] in
private lemma memLp_locallyIntegrableOn [IsLocallyFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : Lp ℝ p (μ.restrict Ω)) :
    LocallyIntegrableOn (w : E → ℝ) Ω μ := by
  intro x hx
  obtain ⟨r, hr_pos, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  have hr2 : 0 < r / 2 := half_pos hr_pos
  have hsub : closedBall x (r / 2) ⊆ (Ω : Set E) :=
    (closedBall_subset_ball (by linarith)).trans hrΩ
  have hfin : IsFiniteMeasure (μ.restrict (closedBall x (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall x (r / 2)).measure_lt_top⟩
  have hres : μ.restrict (closedBall x (r / 2)) =
      (μ.restrict (Ω : Set E)).restrict (closedBall x (r / 2)) :=
    (Measure.restrict_restrict_of_subset hsub).symm
  have hint : IntegrableOn (w : E → ℝ) (closedBall x (r / 2)) μ := by
    rw [IntegrableOn, hres]
    have : IsFiniteMeasure ((μ.restrict (Ω : Set E)).restrict (closedBall x (r / 2))) :=
      hres ▸ hfin
    exact ((MeasureTheory.Lp.memLp w).mono_measure Measure.restrict_le_self).integrable Fact.out
  exact ⟨closedBall x (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x hr2), hint⟩

/-- **Lower semicontinuity of total variation under `L^p(Ω)` convergence** (`1 ≤ p ≤ ∞`): if a
filter of classes `u i` in `Lp ℝ p (μ.restrict Ω)` converges to `v` in `L^p(Ω)` with `μ` locally
finite, then `|Dv|(Ω) ≤ liminf |D(u i)|(Ω)`. -/
theorem totalVariationOn_le_liminf_of_tendsto_Lp [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ι → Lp ℝ p (μ.restrict Ω)} {v : Lp ℝ p (μ.restrict Ω)}
    (h : Tendsto u l (𝓝 v)) :
    totalVariationOn μ Ω v ≤ Filter.liminf (fun i ↦ totalVariationOn μ Ω (u i)) l := by
  refine totalVariationOn_le_liminf (.of_forall fun i ↦ memLp_locallyIntegrableOn (u i))
    (memLp_locallyIntegrableOn v) fun K hK hKΩ ↦ ?_
  have hK_fin : (μ.restrict (Ω : Set E)) K < ⊤ :=
    (μ.restrict_apply_le (Ω : Set E) K).trans_lt hK.measure_lt_top
  refine (TauCeti.tendsto_setLIntegral_enorm_sub_of_tendsto_Lp (W := K) hK_fin h
    (fun _ ↦ .rfl) .rfl).congr fun i ↦ ?_
  rw [Measure.restrict_restrict_of_subset hKΩ]

/-- **Lower semicontinuity of total variation under `eLpNorm` convergence on `Ω`** (`1 ≤ p ≤ ∞`):
if locally integrable functions `u i` satisfy `eLpNorm (u i - v) p (μ.restrict Ω) → 0` with `v`
locally integrable on `Ω` and `μ` locally finite, then `|Dv|(Ω) ≤ liminf |D(u i)|(Ω)`. -/
theorem totalVariationOn_le_liminf_of_tendsto_eLpNorm [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ι → E → ℝ} {v : E → ℝ}
    (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ) (hv : LocallyIntegrableOn v Ω μ)
    (h : Tendsto (fun i ↦ eLpNorm (u i - v) p (μ.restrict Ω)) l (𝓝 0)) :
    totalVariationOn μ Ω v ≤ Filter.liminf (fun i ↦ totalVariationOn μ Ω (u i)) l := by
  refine totalVariationOn_le_liminf hu hv fun K hK hKΩ ↦ ?_
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hres : μ.restrict K ≤ μ.restrict (Ω : Set E) := by
    rw [← Measure.restrict_restrict_of_subset hKΩ]
    exact Measure.restrict_le_self
  have hKp : Tendsto (fun i ↦ eLpNorm (u i - v) p (μ.restrict K)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun i ↦ eLpNorm_mono_measure _ hres
  have hK1 := TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm hp hKp
  refine hK1.congr' ?_
  filter_upwards [hu] with i hi
  have hint_diff : IntegrableOn (u i - v) K μ :=
    (hi.integrableOn_compact_subset hKΩ hK).sub (hv.integrableOn_compact_subset hKΩ hK)
  exact eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable

/-- A total-variation bound holding frequently along an `L^p(Ω)`-convergent filter (`1 ≤ p ≤ ∞`)
is preserved in the limit. -/
theorem totalVariationOn_le_of_tendsto_Lp [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ι → Lp ℝ p (μ.restrict Ω)} {v : Lp ℝ p (μ.restrict Ω)} {C : ℝ≥0∞}
    (h : Tendsto u l (𝓝 v)) (hC : ∃ᶠ i in l, totalVariationOn μ Ω (u i) ≤ C) :
    totalVariationOn μ Ω v ≤ C :=
  (totalVariationOn_le_liminf_of_tendsto_Lp h).trans (liminf_le_of_frequently_le' hC)

/-- **BV stability under `L^p(Ω)` convergence** (`1 ≤ p ≤ ∞`): on a finite-measure open set
(`μ Ω < ⊤`), if `u i → v` in `Lp ℝ p (μ.restrict Ω)` and
`Filter.liminf (fun i ↦ totalVariationOn μ Ω (u i)) l < ⊤`, then `v` belongs to `TauCeti.MemBV μ Ω`
and satisfies `totalVariationOn μ Ω v ≤ Filter.liminf (fun i ↦ totalVariationOn μ Ω (u i)) l`. -/
theorem memBV_of_tendsto_Lp [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : μ Ω < ⊤) {u : ι → Lp ℝ p (μ.restrict Ω)} {v : Lp ℝ p (μ.restrict Ω)}
    (h : Tendsto u l (𝓝 v))
    (hlim : Filter.liminf (fun i ↦ totalVariationOn μ Ω (u i)) l < ⊤) :
    MemBV μ Ω v := by
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ⟩
  exact memBV_iff.mpr ⟨(MeasureTheory.Lp.memLp v).integrable Fact.out,
    (totalVariationOn_le_liminf_of_tendsto_Lp h).trans_lt hlim⟩

end LpLowerSemicontinuity

/-! ### One-Dimensional Compact Embedding `BV(a, b) ↪ L^p(a, b)` for `1 ≤ p < ∞` -/

section IntervalCompactness

private lemma eVariationOn_zero_ext_Icc_le {a b M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hgM : ∀ x ∈ Set.Ioo a b, |g x| ≤ M) :
    eVariationOn (fun x ↦ if x ∈ Set.Ioo a b then g x else 0) (Set.Icc a b) ≤
      eVariationOn g (Set.Ioo a b) + ENNReal.ofReal (4 * M) := by
  classical
  set G : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo a b then g x else 0
  have hGM : ∀ x, |G x| ≤ M := fun x ↦ by
    dsimp [G]; split_ifs with hx
    · exact hgM x hx
    · simpa [abs_zero] using hM
  have hed_le : ∀ x y, edist (G x) (G y) ≤ ENNReal.ofReal (2 * M) := fun x y ↦ by
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      |G x - G y| ≤ |G x| + |G y| := abs_sub _ _
      _ ≤ M + M := add_le_add (hGM x) (hGM y)
      _ = 2 * M := by ring
  refine iSup_le fun ⟨m, p, hp_mono, hp_mem⟩ ↦ ?_
  let S₁ := (Finset.range m).filter fun i ↦ p i ∈ Set.Ioo a b ∧ p (i + 1) ∈ Set.Ioo a b
  let S_left := (Finset.range m).filter fun i ↦ p i = a ∧ a < p (i + 1)
  let S_right := (Finset.range m).filter fun i ↦ p i < b ∧ p (i + 1) = b
  have hcover : ∀ i ∈ Finset.range m,
      i ∈ S₁ ∨ i ∈ S_left ∨ i ∈ S_right ∨ G (p (i + 1)) = G (p i) := by
    intro i hi
    by_cases hi1 : p i ∈ Set.Ioo a b ∧ p (i + 1) ∈ Set.Ioo a b
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hi1⟩)
    · have hpa := hp_mem i
      have hpb := hp_mem (i + 1)
      have hle : p i ≤ p (i + 1) := hp_mono (Nat.le_succ i)
      rcases lt_or_eq_of_le hpa.1 with hai | rfl
      · rcases lt_or_eq_of_le hpb.2 with hjb | hjb
        · exact absurd ⟨⟨hai, hle.trans_lt hjb⟩, ⟨hai.trans_le hle, hjb⟩⟩ hi1
        · rcases lt_or_eq_of_le hpa.2 with hib | rfl
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, hib, hjb⟩)))
          · right; right; right
            simp [G, hjb]
      · rcases lt_or_eq_of_le hpb.1 with hja | hja
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, rfl, hja⟩))
        · right; right; right
          simp [G, ← hja]
  have hS₁_le : ∑ i ∈ S₁, edist (G (p (i + 1))) (G (p i)) ≤ eVariationOn g (Set.Ioo a b) := by
    by_cases hne : S₁.Nonempty
    · set i₀ := S₁.min' hne
      set i₁ := S₁.max' hne
      have hi₀ : i₀ ∈ S₁ := Finset.min'_mem S₁ hne
      have hi₁ : i₁ ∈ S₁ := Finset.max'_mem S₁ hne
      have hp_i₀ : p i₀ ∈ Set.Ioo a b := (Finset.mem_filter.mp hi₀).2.1
      have hp_i₁ : p (i₁ + 1) ∈ Set.Ioo a b := (Finset.mem_filter.mp hi₁).2.2
      let q : ℕ → ℝ := fun k ↦ p (min (max k i₀) (i₁ + 1))
      have hq_mono : Monotone q := fun j k hjk ↦
        hp_mono (min_le_min_right _ (max_le_max_right _ hjk))
      have hq_mem : ∀ k, q k ∈ Set.Ioo a b := fun k ↦ by
        have hlo : p i₀ ≤ q k := hp_mono (le_min (le_max_right _ _) (by
          exact (Finset.min'_le _ _ hi₁).trans (Nat.le_succ _)))
        have hhi : q k ≤ p (i₁ + 1) := hp_mono (min_le_right _ _)
        exact ⟨hp_i₀.1.trans_le hlo, hhi.trans_lt hp_i₁.2⟩
      have hq_eq : ∀ i ∈ S₁, G (p i) = g (q i) ∧ G (p (i + 1)) = g (q (i + 1)) := by
        intro i hi
        have hmi := Finset.min'_le S₁ i hi
        have hma := Finset.le_max' S₁ i hi
        have hmem := (Finset.mem_filter.mp hi).2
        have hq1 : q i = p i := by
          dsimp [q]
          rw [max_eq_left hmi, min_eq_left (hma.trans (Nat.le_succ _))]
        have hq2 : q (i + 1) = p (i + 1) := by
          dsimp [q]
          rw [max_eq_left (hmi.trans (Nat.le_succ _)), min_eq_left (Nat.succ_le_succ hma)]
        rw [hq1, hq2]
        exact ⟨by dsimp only [G]; simp only [hmem.1, ↓reduceIte],
          by dsimp only [G]; simp only [hmem.2, ↓reduceIte]⟩
      have hS₁_sub : S₁ ⊆ Finset.range (i₁ + 1) := fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S₁ i hi))
      calc
        ∑ i ∈ S₁, edist (G (p (i + 1))) (G (p i))
            = ∑ i ∈ S₁, edist (g (q (i + 1))) (g (q i)) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [(hq_eq i hi).1, (hq_eq i hi).2]
        _ ≤ ∑ i ∈ Finset.range (i₁ + 1), edist (g (q (i + 1))) (g (q i)) :=
            Finset.sum_le_sum_of_subset hS₁_sub
        _ ≤ eVariationOn g (Set.Ioo a b) := eVariationOn.sum_le hq_mono hq_mem
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact bot_le
  have hleft_card : S_left.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 := (Finset.mem_filter.mp hi).2.2
      have h2 := (Finset.mem_filter.mp hj).2.1
      have hle : p (i + 1) ≤ p j := hp_mono hij
      linarith
    · rfl
    · have h1 := (Finset.mem_filter.mp hj).2.2
      have h2 := (Finset.mem_filter.mp hi).2.1
      have hle : p (j + 1) ≤ p i := hp_mono hji
      linarith
  have hright_card : S_right.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 := (Finset.mem_filter.mp hi).2.2
      have h2 := (Finset.mem_filter.mp hj).2.1
      have hle : p (i + 1) ≤ p j := hp_mono hij
      linarith
    · rfl
    · have h1 := (Finset.mem_filter.mp hj).2.2
      have h2 := (Finset.mem_filter.mp hi).2.1
      have hle : p (j + 1) ≤ p i := hp_mono hji
      linarith
  have hleft_sum : ∑ i ∈ S_left, edist (G (p (i + 1))) (G (p i)) ≤ ENNReal.ofReal (2 * M) :=
    (Finset.sum_le_sum fun _ _ ↦ hed_le _ _).trans <| by
      calc
        ∑ _ ∈ S_left, ENNReal.ofReal (2 * M)
            = S_left.card • ENNReal.ofReal (2 * M) := Finset.sum_const _
        _ ≤ 1 • ENNReal.ofReal (2 * M) := by gcongr
        _ = ENNReal.ofReal (2 * M) := one_nsmul _
  have hright_sum : ∑ i ∈ S_right, edist (G (p (i + 1))) (G (p i)) ≤ ENNReal.ofReal (2 * M) :=
    (Finset.sum_le_sum fun _ _ ↦ hed_le _ _).trans <| by
      calc
        ∑ _ ∈ S_right, ENNReal.ofReal (2 * M)
            = S_right.card • ENNReal.ofReal (2 * M) := Finset.sum_const _
        _ ≤ 1 • ENNReal.ofReal (2 * M) := by gcongr
        _ = ENNReal.ofReal (2 * M) := one_nsmul _
  let T := (Finset.range m).filter fun i ↦ G (p (i + 1)) ≠ G (p i)
  have hT_eq : ∑ i ∈ Finset.range m, edist (G (p (i + 1))) (G (p i)) =
      ∑ i ∈ T, edist (G (p (i + 1))) (G (p i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) fun i ↦ G (p (i + 1)) ≠ G (p i)]
    have hzero : ∑ i ∈ (Finset.range m).filter (fun i ↦ ¬ G (p (i + 1)) ≠ G (p i)),
        edist (G (p (i + 1))) (G (p i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have heq := not_not.mp (Finset.mem_filter.mp hi).2
        simp [heq]
    rw [hzero, add_zero]
  have hT_sub : T ⊆ S₁ ∪ (S_left ∪ S_right) := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hir, hne⟩
    rcases hcover i hir with h | h | h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
    · exact absurd h hne
  have h_union : ∀ A B : Finset ℕ,
      ∑ i ∈ A ∪ B, edist (G (p (i + 1))) (G (p i)) ≤
        ∑ i ∈ A, edist (G (p (i + 1))) (G (p i)) + ∑ i ∈ B, edist (G (p (i + 1))) (G (p i)) :=
    fun A B ↦ by
      rw [← Finset.sum_union_inter]
      exact le_self_add
  have hT_sum :
      ∑ i ∈ T, edist (G (p (i + 1))) (G (p i)) ≤
        ∑ i ∈ S₁, edist (G (p (i + 1))) (G (p i)) +
          ∑ i ∈ S_left, edist (G (p (i + 1))) (G (p i)) +
          ∑ i ∈ S_right, edist (G (p (i + 1))) (G (p i)) := by
    refine (Finset.sum_le_sum_of_subset hT_sub).trans ?_
    refine (h_union S₁ (S_left ∪ S_right)).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (h_union S_left S_right)
  calc
    ∑ i ∈ Finset.range m, edist (G (p (i + 1))) (G (p i))
        = ∑ i ∈ T, edist (G (p (i + 1))) (G (p i)) := hT_eq
    _ ≤ ∑ i ∈ S₁, edist (G (p (i + 1))) (G (p i)) +
          ∑ i ∈ S_left, edist (G (p (i + 1))) (G (p i)) +
          ∑ i ∈ S_right, edist (G (p (i + 1))) (G (p i)) := hT_sum
    _ ≤ eVariationOn g (Set.Ioo a b) + ENNReal.ofReal (2 * M) + ENNReal.ofReal (2 * M) :=
        add_le_add (add_le_add hS₁_le hleft_sum) hright_sum
    _ = eVariationOn g (Set.Ioo a b) + ENNReal.ofReal (4 * M) := by
        rw [add_assoc, ← ENNReal.ofReal_add (by linarith) (by linarith),
          show 2 * M + 2 * M = 4 * M by ring]

/-- **One-dimensional BV compactness in `L^p(a, b)` for functions (`1 ≤ p < ∞`)**: if
`u : ℕ → ℝ → ℝ` is a sequence in `TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` (`a < b`) with
uniformly bounded `L¹(a, b)` integrals and total variations, then there exist a strictly increasing
subsequence `φ : ℕ → ℕ` and a single limit `v ∈ TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩`
such that `|Dv|(a, b) ≤ liminf |D(u (φ k))|(a, b)` and `eLpNorm (u (φ k) - v) p → 0`
simultaneously for all finite exponents `p : ℝ≥0∞` (`p ≠ ∞`). -/
theorem exists_subseq_tendsto_Lp_of_memBV_bdd {a b C₁ C₂ : ℝ} (hab : a < b)
    {u : ℕ → ℝ → ℝ} (hu : ∀ n, MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n))
    (hL1 : ∀ n, ∫ y in Set.Ioo a b, |u n y| ≤ C₁)
    (hTV : ∀ n, totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n) ≤ ENNReal.ofReal C₂) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ ∧ MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v ∧
      totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v ≤
        Filter.liminf (fun k ↦ totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u (φ k))) atTop ∧
      ∀ p : ℝ≥0∞, p ≠ ∞ →
        Tendsto (fun k ↦ eLpNorm (u (φ k) - v) p (volume.restrict (Set.Ioo a b))) atTop (𝓝 0) := by
  have hC₁ : 0 ≤ C₁ := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hL1 0)
  set C₂' := max C₂ 0
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  have hlen_pos : 0 < b - a := sub_pos.mpr hab
  set M : ℝ := (b - a)⁻¹ * C₁ + C₂'
  have hM : 0 ≤ M := by positivity
  have hex : ∀ n, ∃ g : ℝ → ℝ, g =ᵐ[volume.restrict (Set.Ioo a b)] u n ∧
      eVariationOn g (Set.Ioo a b) = totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n) ∧
      ∀ x ∈ Set.Ioo a b, |g x| ≤ M := fun n ↦ by
    obtain ⟨g, hgae, -, hgvar, hgb⟩ := MemBV.exists_ae_eq_abs_le_of_Ioo hab (hu n)
    refine ⟨g, hgae, hgvar, fun x hx ↦ (hgb x hx).trans ?_⟩
    have hvar_toReal :
        (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n)).toReal ≤ C₂' :=
      ENNReal.toReal_le_of_le_ofReal hC₂'
        ((hTV n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    exact add_le_add (mul_le_mul_of_nonneg_left (hL1 n) (inv_nonneg.mpr hlen_pos.le)) hvar_toReal
  choose g hg_ae hg_var hg_bdd using hex
  let G : ℕ → ℝ → ℝ := fun n x ↦ if x ∈ Set.Ioo a b then g n x else 0
  let V : ℝ≥0 := ⟨C₂' + 4 * M, by positivity⟩
  have hG_a : ∀ n, ‖G n a‖ ≤ 0 := fun n ↦ by simp [G]
  have hG_V : ∀ n, eVariationOn (G n) (Set.Icc a b) ≤ V := fun n ↦ by
    refine (eVariationOn_zero_ext_Icc_le hM (hg_bdd n)).trans ?_
    rw [hg_var n]
    have hle : totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n) ≤ ENNReal.ofReal C₂' :=
      (hTV n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    calc
      totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n) + ENNReal.ofReal (4 * M)
          ≤ ENNReal.ofReal C₂' + ENNReal.ofReal (4 * M) := add_le_add hle le_rfl
      _ = ENNReal.ofReal (C₂' + 4 * M) := (ENNReal.ofReal_add hC₂' (by positivity)).symm
      _ = (V : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (by positivity)
  obtain ⟨φ, v, hφ, -, hv_conv, -, -⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc (f := G) hG_a hG_V
  let μ₀ := volume.restrict (Set.Ioo a b)
  have : IsFiniteMeasure μ₀ :=
    ⟨by
      dsimp only [μ₀]
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
  have hv_bdd : ∀ x ∈ Set.Ioo a b, |v x| ≤ M := fun x hx ↦
    _root_.le_of_tendsto (hv_conv x (Ioo_subset_Icc_self hx)).abs
      (.of_forall fun k ↦ by dsimp only [G]; split_ifs; exact hg_bdd (φ k) x hx)
  have hlim_ae : ∀ᵐ x ∂μ₀, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x)) := by
    have hae_all : ∀ᵐ x ∂μ₀, ∀ k, g (φ k) x = u (φ k) x := ae_all_iff.mpr fun k ↦ hg_ae (φ k)
    filter_upwards [hae_all, ae_restrict_mem measurableSet_Ioo] with x hgx hx
    exact (hv_conv x (Ioo_subset_Icc_self hx)).congr fun k ↦ by
      dsimp only [G]; split_ifs; exact hgx k
  have hconv_lp : ∀ p : ℝ≥0∞, p ≠ ∞ →
      Tendsto (fun k ↦ eLpNorm (u (φ k) - v) p μ₀) atTop (𝓝 0) := fun p hp ↦ by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp
      (.of_forall fun k ↦ (hu (φ k)).integrableOn.aestronglyMeasurable)
      (memLp_const (2 * M)) (C := 1) (.of_forall fun k ↦ ?_) hlim_ae
    filter_upwards [hg_ae (φ k), ae_restrict_mem measurableSet_Ioo] with x hgx hx
    rw [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      |u (φ k) x - v x| ≤ |g (φ k) x| + |v x| := by rw [← hgx]; exact abs_sub _ _
      _ ≤ M + M := add_le_add (hg_bdd (φ k) x hx) (hv_bdd x hx)
      _ = |2 * M| := by rw [abs_of_nonneg (by positivity)]; ring
  have hv_meas : AEStronglyMeasurable v μ₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hu (φ k)).integrableOn.aestronglyMeasurable) hlim_ae
  have hv_int : IntegrableOn v (Set.Ioo a b) volume := by
    refine Integrable.of_bound hv_meas M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (Real.norm_eq_abs _).trans_le (hv_bdd x hx)
  have hlim_tv :
      totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v ≤
        Filter.liminf (fun k ↦ totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u (φ k))) atTop :=
    totalVariationOn_le_liminf_of_tendsto_eLpNorm le_rfl
      (.of_forall fun k ↦ (hu (φ k)).integrableOn.locallyIntegrableOn)
      hv_int.locallyIntegrableOn (hconv_lp 1 ENNReal.one_ne_top)
  have hv_tv_lt : totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v < ⊤ := by
    refine hlim_tv.trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C₂')))
    exact Filter.liminf_le_of_le (by isBoundedDefault) fun b_val hb ↦ by
      obtain ⟨k, hk⟩ := hb.exists
      exact hk.trans ((hTV (φ k)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  exact ⟨φ, v, hφ, memBV_iff.mpr ⟨hv_int, hv_tv_lt⟩, hlim_tv, hconv_lp⟩

end IntervalCompactness

end MeasureTheory

namespace TauCeti.BV

/-- **One-dimensional compactness for bounded sequences in
`TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩`**:
every norm-bounded sequence `u : ℕ → BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` (`a < b`) admits a
strictly increasing subsequence `φ : ℕ → ℕ` and a limit `v : BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩`
such that `|Dv|(a, b) ≤ liminf |D(u (φ k))|(a, b)` and `BV.toLpIoo hab p (u (φ k))` converges to
`BV.toLpIoo hab p v` in `Lp ℝ p (volume.restrict (Set.Ioo a b))` simultaneously for every
`1 ≤ p < ∞`. -/
theorem exists_subseq_tendsto_Lp_of_isBounded {a b C : ℝ} (hab : a < b)
    {u : ℕ → BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩), StrictMono φ ∧
      totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v ≤
        Filter.liminf (fun k ↦ totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u (φ k))) atTop ∧
      ∀ p : ℝ≥0∞, [Fact (1 ≤ p)] → p ≠ ∞ →
        Tendsto (fun k ↦ toLpIoo hab p (u (φ k))) atTop (𝓝 (toLpIoo hab p v)) := by
  have hL1 : ∀ n, ∫ y in Set.Ioo a b, |(u n : ℝ → ℝ) y| ≤ C := fun n ↦ by
    have hL1_eq : (∫ y in Set.Ioo a b, |(u n : ℝ → ℝ) y|) = ‖(u n).toL1‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae (.of_forall fun _ ↦ (Real.norm_eq_abs _).symm)
    exact hL1_eq ▸ (u n).norm_toL1_le.trans (hC n)
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hC 0)
  have hTV :
      ∀ n, totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n : ℝ → ℝ) ≤ ENNReal.ofReal C :=
    fun n ↦ (ENNReal.le_ofReal_iff_toReal_le (u n).totalVariationOn_lt_top.ne hC0).mpr
      ((le_add_of_nonneg_left (norm_nonneg (u n).toL1)).trans (BV.norm_def (u n) ▸ hC n))
  obtain ⟨φ, v₀, hφ, hv₀_BV, hv₀_tv, hv₀_conv⟩ :=
    exists_subseq_tendsto_Lp_of_memBV_bdd hab (fun n ↦ (u n).memBV) hL1 hTV
  let v : BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ := ofFunction v₀ hv₀_BV
  refine ⟨φ, v, hφ, ?_, fun p _ hp ↦ ?_⟩
  · rwa [totalVariationOn_ofFunction]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ k,
        ‖toLpIoo hab p (u (φ k)) - toLpIoo hab p v‖ =
          (eLpNorm ((u (φ k) : ℝ → ℝ) - v₀) p (volume.restrict (Set.Ioo a b))).toReal := fun k ↦ by
      rw [Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [Lp.coeFn_sub (toLpIoo hab p (u (φ k))) (toLpIoo hab p v),
        coeFn_toLpIoo hab p (u (φ k)), coeFn_toLpIoo hab p v,
        coeFn_ofFunction v₀ hv₀_BV] with x h0 hx1 hx2 hx3
      change ((toLpIoo hab p (u (φ k)) - toLpIoo hab p v :
          Lp ℝ p (volume.restrict (Set.Ioo a b))) : ℝ → ℝ) x = _ at h0
      rw [h0, Pi.sub_apply, hx1, hx2, hx3, Pi.sub_apply]
    simp_rw [hnorm_eq]
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hv₀_conv p hp)
    simpa [Function.comp_def, ENNReal.toReal_zero] using ht

/-- **Compactness of `BV.toLpIoo hab p` for `1 ≤ p < ∞`**: on any bounded open interval `(a, b)`
(`a < b`), the continuous linear embedding
`TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ →L[ℝ] Lp ℝ p (volume.restrict (Set.Ioo a b))`
is a compact operator for every finite `p ≥ 1`. -/
theorem isCompactOperator_toLpIoo {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    IsCompactOperator (toLpIoo hab p) := by
  change IsCompactOperator (toLpIoo hab p).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one,
    isCompact_iff_isSeqCompact]
  intro y hy
  have hex : ∀ n, ∃ x : BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩,
      x ∈ closedBall 0 1 ∧ dist (toLpIoo hab p x) (y n) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    obtain ⟨w, ⟨x, hx, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hy n) ((n : ℝ) + 1)⁻¹ (by positivity)
    change dist (y n) (toLpIoo hab p x) < ((n : ℝ) + 1)⁻¹ at hdist
    exact ⟨x, hx, by simpa only [dist_comm] using hdist⟩
  choose x hx_ball hx_dist using hex
  obtain ⟨φ, v, hφ, -, hv_conv⟩ := exists_subseq_tendsto_Lp_of_isBounded hab (u := x)
    fun n ↦ mem_closedBall_zero_iff.mp (hx_ball n)
  have hy_conv : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (toLpIoo hab p v)) := by
    have hinv : Tendsto (fun k ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
    have hdx : Tendsto (fun k ↦ dist (toLpIoo hab p (x (φ k))) (y (φ k))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun _ ↦ dist_nonneg) fun k ↦ (hx_dist (φ k)).le
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp (hv_conv p hp)).add hdx)
      (fun _ ↦ dist_nonneg) fun k ↦ ?_
    rw [dist_comm (y (φ k))]
    exact dist_triangle_left _ _ _
  exact ⟨toLpIoo hab p v,
    isClosed_closure.mem_of_tendsto hy_conv (.of_forall fun k ↦ hy (φ k)), φ, hφ, hy_conv⟩

end TauCeti.BV

/-! ### Sharpness Counterexamples: Unbounded Limit Variation and Failure at $p = \infty$ -/

namespace TauCeti.BV

private def harmonicBumpSet (a b : ℝ) (m : ℕ) : Set ℝ :=
  Set.Ioo (a + (b - a) * (4 : ℝ)⁻¹ ^ (m + 1)) (a + (b - a) * (2 * (4 : ℝ)⁻¹ ^ (m + 1)))

private lemma harmonicBumpSet_pairwiseDisjoint (a b : ℝ) (hab : a < b) :
    Pairwise fun m₁ m₂ ↦ Disjoint (harmonicBumpSet a b m₁) (harmonicBumpSet a b m₂) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpow : (4 : ℝ)⁻¹ ^ (m₂ + 1) ≤ (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ (m₁ + 1) := by
    have hm : m₁ + 1 + 1 ≤ m₂ + 1 := Nat.succ_le_succ hlt
    calc
      (4 : ℝ)⁻¹ ^ (m₂ + 1) ≤ (4 : ℝ)⁻¹ ^ (m₁ + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hm
      _ = (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ (m₁ + 1) := by rw [pow_succ']; norm_num
  have h2_le : 2 * (4 : ℝ)⁻¹ ^ (m₂ + 1) ≤ (4 : ℝ)⁻¹ ^ (m₁ + 1) := by
    linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (m₁ + 1) by positivity]
  dsimp only [harmonicBumpSet] at hx₁ hx₂
  have hcontra := calc
    a + (b - a) * (4 : ℝ)⁻¹ ^ (m₁ + 1) < x := hx₁.1
    _ < a + (b - a) * (2 * (4 : ℝ)⁻¹ ^ (m₂ + 1)) := hx₂.2
    _ ≤ a + (b - a) * (4 : ℝ)⁻¹ ^ (m₁ + 1) := by gcongr
  exact lt_irrefl _ hcontra

private lemma memBV_harmonicBumpSet {a b : ℝ} (hab : a < b) (m : ℕ) :
    MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ ((harmonicBumpSet a b m).indicator 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set c := a + (b - a) * (4 : ℝ)⁻¹ ^ (m + 1)
  set d := a + (b - a) * (2 * (4 : ℝ)⁻¹ ^ (m + 1))
  have hpow_pos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (m + 1) := by positivity
  have hac : a < c := by dsimp [c]; linarith [mul_pos hba hpow_pos]
  have hcd : c ≤ d := by dsimp [c, d]; linarith [mul_pos hba hpow_pos]
  have hico_eq : Set.Ico c d = Set.Ioo a d \ Set.Ioo a c := by
    ext x
    simp only [Set.mem_Ico, Set.mem_sdiff, Set.mem_Ioo]
    constructor
    · rintro ⟨hcx, hxd⟩
      exact ⟨⟨hac.trans_le hcx, hxd⟩, fun hxc ↦ not_le_of_gt hxc.2 hcx⟩
    · rintro ⟨⟨hax, hxd⟩, hnot⟩
      refine ⟨?_, hxd⟩
      by_contra hlt
      exact hnot ⟨hax, not_le.mp hlt⟩
  have hae : (harmonicBumpSet a b m).indicator (1 : ℝ → ℝ) =ᵐ[volume]
      ((Set.Ioo a d).indicator 1 - (Set.Ioo a c).indicator 1) := by
    change (Set.Ioo c d).indicator (1 : ℝ → ℝ) =ᵐ[volume] _
    refine (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Ico).trans (.of_forall fun x ↦ ?_)
    rw [hico_eq]
    by_cases h1 : x ∈ Set.Ioo a d <;> by_cases h2 : x ∈ Set.Ioo a c
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd ⟨h2.1, h2.2.trans_le hcd⟩ h1
    · simp [h1, h2]
  exact (memBV_congr_ae (ae_restrict_of_ae hae)).mpr
    ((memBV_indicator_Ioo a b d).sub (memBV_indicator_Ioo a b c))

private lemma harmonicBumpSet_gap_disjoint {a b : ℝ} (hab : a < b) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (a + (b - a) * (2 * (4 : ℝ)⁻¹ ^ (m + 1)))
      (a + (b - a) * (4 * (4 : ℝ)⁻¹ ^ (m + 1)))) (j : ℕ) :
    x ∉ harmonicBumpSet a b j := by
  intro hj
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases lt_trichotomy j m with hjm | rfl | hmj
  · have hstep : 4 * (4 : ℝ)⁻¹ ^ (m + 1) ≤ (4 : ℝ)⁻¹ ^ (j + 1) := by
      have hsub : 4 * (4 : ℝ)⁻¹ ^ (m + 1) = (4 : ℝ)⁻¹ ^ m := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
      rw [hsub]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hjm)
    have h4 : a + (b - a) * (4 * (4 : ℝ)⁻¹ ^ (m + 1)) ≤ a + (b - a) * (4 : ℝ)⁻¹ ^ (j + 1) := by
      gcongr
    linarith [hx.2, hj.1]
  · linarith [hx.1, hj.2]
  · have hstep : 2 * (4 : ℝ)⁻¹ ^ (j + 1) ≤ 2 * (4 : ℝ)⁻¹ ^ (m + 1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hmj.le))
        (by positivity)
    have h2 : a + (b - a) * (2 * (4 : ℝ)⁻¹ ^ (j + 1)) ≤
        a + (b - a) * (2 * (4 : ℝ)⁻¹ ^ (m + 1)) := by gcongr
    linarith [hj.2, hx.1]

/-- **Sharpness of BV compactness / closedness under `L^p` convergence**: for every `a < b`,
there exist a sequence `u : ℕ → TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` and a bounded
measurable function `v : ℝ → ℝ` such that `u k` converges in `L^p(a, b)` to `v` for every exponent
`p : ℝ≥0∞` (even `p = ∞`), yet `v` does not belong to
`TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` (its distributional total variation on `(a, b)`
equals `⊤`). -/
theorem not_memBV_of_tendsto_Lp_unboundedVariation {a b : ℝ} (hab : a < b) :
    ∃ (u : ℕ → BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩) (v : ℝ → ℝ),
      AEStronglyMeasurable v (volume.restrict (Set.Ioo a b)) ∧
      (∀ p : ℝ≥0∞, [Fact (1 ≤ p)] →
        ∃ hv : MemLp v p (volume.restrict (Set.Ioo a b)),
          Tendsto (fun k ↦ toLpIoo hab p (u k)) atTop (𝓝 (hv.toLp v))) ∧
      ¬ MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v := by
  let S : ℕ → ℝ → ℝ := fun m x ↦ ((m : ℝ) + 1)⁻¹ * (harmonicBumpSet a b m).indicator 1 x
  let uFin : ℕ → BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ := fun k ↦
    ∑ m ∈ Finset.range k, ((m : ℝ) + 1)⁻¹ •
      ofFunction ((harmonicBumpSet a b m).indicator 1) (memBV_harmonicBumpSet hab m)
  let v : ℝ → ℝ := fun x ↦ ∑' m : ℕ, S m x
  have hdisj := harmonicBumpSet_pairwiseDisjoint a b hab
  have hu_ae : ∀ k, (uFin k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun x ↦ ∑ m ∈ Finset.range k, S m x := fun k ↦ by
    induction k with
    | zero =>
        refine (coeFn_zero (μ := volume) (Ω := ⟨Set.Ioo a b, isOpen_Ioo⟩)).trans
          (.of_forall fun _ ↦ by simp)
    | succ k ih =>
        dsimp [uFin]
        rw [Finset.sum_range_succ]
        have hstep := (coeFn_add (uFin k) _).trans
          (ih.add ((coeFn_smul ((k : ℝ) + 1)⁻¹ _).trans
            ((coeFn_ofFunction _ (memBV_harmonicBumpSet hab k)).const_smul _)))
        refine hstep.trans (.of_forall fun x ↦ ?_)
        simp [S, Finset.sum_range_succ, smul_eq_mul]
  have hS_summable : ∀ x, Summable fun m ↦ S m x := fun x ↦ by
    by_cases hex : ∃ m, x ∈ harmonicBumpSet a b m
    · obtain ⟨m₀, hm₀⟩ := hex
      refine summable_of_ne_finset_zero (s := {m₀}) fun m hm ↦ ?_
      have hne : m ≠ m₀ := by simpa using hm
      have hx_not : x ∉ harmonicBumpSet a b m :=
        Set.disjoint_left.mp (hdisj hne.symm) hm₀
      simp [S, hx_not]
    · push Not at hex
      refine summable_of_ne_finset_zero (s := ∅) fun m _ ↦ ?_
      simp [S, hex m]
  have hv_le_one : ∀ x, |v x| ≤ 1 := fun x ↦ by
    by_cases hex : ∃ m, x ∈ harmonicBumpSet a b m
    · obtain ⟨m₀, hm₀⟩ := hex
      have hv_eq : v x = S m₀ x := by
        dsimp [v]
        exact tsum_eq_single m₀ fun m hm ↦ by
          simp [S, Set.disjoint_left.mp (hdisj hm.symm) hm₀]
      rw [hv_eq]
      dsimp [S]
      rw [indicator_of_mem hm₀, Pi.one_apply, mul_one, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by norm_cast; omega)
    · push Not at hex
      have hv_eq : v x = 0 := by
        dsimp [v]
        refine (tsum_eq_single 0 fun m _ ↦ by simp [S, hex m]).trans ?_
        simp [S, hex 0]
      simp [hv_eq]
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Ioo a b)) := by
    have hlim : ∀ x, Tendsto (fun k ↦ ∑ m ∈ Finset.range k, S m x) atTop (𝓝 (v x)) := fun x ↦
      (hS_summable x).hasSum.tendsto_sum_nat
    have hmeas_S : ∀ m : ℕ, Measurable (S m) := fun m ↦
      (measurable_const.indicator (measurableSet_Ioo (α := ℝ))).const_mul _
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ ?_) (.of_forall hlim)
    exact (Finset.measurable_fun_sum _ fun m _ ↦ hmeas_S m).aestronglyMeasurable
  have hdiff_le : ∀ k (x : ℝ), |∑ m ∈ Finset.range k, S m x - v x| ≤ ((k : ℝ) + 1)⁻¹ := fun k x ↦ by
    by_cases hex : ∃ m, x ∈ harmonicBumpSet a b m
    · obtain ⟨m₀, hm₀⟩ := hex
      have hv_eq : v x = S m₀ x := by
        dsimp [v]
        exact tsum_eq_single m₀ fun m hm ↦ by
          simp [S, Set.disjoint_left.mp (hdisj hm.symm) hm₀]
      rw [hv_eq]
      by_cases hm_lt : m₀ < k
      · have hsum_eq : ∑ m ∈ Finset.range k, S m x = S m₀ x :=
          Finset.sum_eq_single m₀
            (fun m _ hm ↦ by simp [S, Set.disjoint_left.mp (hdisj hm.symm) hm₀])
            (fun h ↦ absurd (Finset.mem_range.mpr hm_lt) h)
        rw [hsum_eq, sub_self, abs_zero]
        positivity
      · have hkm : k ≤ m₀ := Nat.le_of_not_lt hm_lt
        have hsum_eq : ∑ m ∈ Finset.range k, S m x = 0 := Finset.sum_eq_zero fun m hm ↦ by
          have hne : m ≠ m₀ := ((Finset.mem_range.mp hm).trans_le hkm).ne
          simp [S, Set.disjoint_left.mp (hdisj hne.symm) hm₀]
        rw [hsum_eq, zero_sub, abs_neg]
        dsimp [S]
        rw [indicator_of_mem hm₀, Pi.one_apply, mul_one, abs_of_pos (by positivity)]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact inv_anti₀ hk1 (by exact_mod_cast Nat.succ_le_succ hkm)
    · push Not at hex
      have hv_eq : v x = 0 := by
        dsimp [v]
        refine (tsum_eq_single 0 fun m _ ↦ by simp [S, hex m]).trans ?_
        simp [S, hex 0]
      have hsum_eq : ∑ m ∈ Finset.range k, S m x = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [S, hex m]
      rw [hsum_eq, hv_eq, sub_zero, abs_zero]
      positivity
  have hlp_conv : ∀ p : ℝ≥0∞, [Fact (1 ≤ p)] →
      ∃ hv : MemLp v p (volume.restrict (Set.Ioo a b)),
        Tendsto (fun k ↦ toLpIoo hab p (uFin k)) atTop (𝓝 (hv.toLp v)) := by
    intro p _
    let μ₀ := volume.restrict (Set.Ioo a b)
    have : IsFiniteMeasure μ₀ :=
      ⟨by
        dsimp only [μ₀]
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top⟩
    have hv_mem : MemLp v p μ₀ :=
      (memLp_top_of_bound hv_meas 1 (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hv_le_one x)).mono_exponent le_top
    refine ⟨hv_mem, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le (k : ℕ) :
        ‖toLpIoo hab p (uFin k) - hv_mem.toLp v‖ ≤
          (ENNReal.ofReal (b - a) ^ p.toReal⁻¹).toReal * ((k : ℝ) + 1)⁻¹ := by
      let f := toLpIoo hab p (uFin k) - hv_mem.toLp v
      have hbd : ∀ᵐ x ∂μ₀, ‖(f : ℝ → ℝ) x‖ ≤ ((k : ℝ) + 1)⁻¹ := by
        filter_upwards [Lp.coeFn_sub (toLpIoo hab p (uFin k)) (hv_mem.toLp v),
          coeFn_toLpIoo hab p (uFin k), hu_ae k, hv_mem.coeFn_toLp] with x h0 h1 h2 h3
        change (f : ℝ → ℝ) x = _ at h0
        rw [h0, Pi.sub_apply, h1, h2, h3, Real.norm_eq_abs]
        exact hdiff_le k x
      have heLp : eLpNorm (f : ℝ → ℝ) p (volume.restrict (Set.Ioo a b)) ≤
          ENNReal.ofReal (b - a) ^ p.toReal⁻¹ * ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := by
        have h1 := eLpNorm_le_of_ae_bound (p := p) (Lp.aestronglyMeasurable f) hbd
        rwa [Measure.restrict_apply_univ, Real.volume_Ioo] at h1
      have htop : ENNReal.ofReal (b - a) ^ p.toReal⁻¹ * ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top
      change ‖f‖ ≤ _
      rw [Lp.norm_def]
      exact (ENNReal.toReal_mono htop heLp).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])
    have hrhs :
        Tendsto (fun k : ℕ ↦ (ENNReal.ofReal (b - a) ^ p.toReal⁻¹).toReal * ((k : ℝ) + 1)⁻¹)
          atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := (ENNReal.ofReal (b - a) ^ p.toReal⁻¹).toReal)).mul
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
            tendsto_natCast_atTop_atTop))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) hnorm_le
  refine ⟨uFin, v, hv_meas, hlp_conv, ?_⟩
  intro hvBV
  have hba : 0 < b - a := sub_pos.mpr hab
  have hv_int : IntegrableOn v (Set.Ioo a b) volume := hvBV.integrableOn
  have hv_tv_lt : totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v < ⊤ :=
    hvBV.totalVariationOn_lt_top
  have hconst_leb : ∀ (f : ℝ → ℝ) (x : ℝ) (U : Set ℝ), IsOpen U → x ∈ U →
      (∀ y ∈ U, f y = f x) →
      Tendsto (fun r ↦ ⨍ y in closedBall x r, ‖f y - f x‖) (𝓝[>] 0) (𝓝 0) := by
    intro f x U hUo hxU hcon
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr_pos, hrr₀⟩
    have hsub : closedBall x r ⊆ U := (closedBall_subset_ball hrr₀).trans hball
    rw [setAverage_eq, smul_eq_mul]
    have hzero : ∫ y in closedBall x r, ‖f y - f x‖ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hcon y (hsub hy)]
    rw [hzero, mul_zero]
  have hlower : ∀ N : ℕ, ENNReal.ofReal (∑ m ∈ Finset.range N, ((m : ℝ) + 1)⁻¹) ≤
      totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    let pt : ℕ → ℝ := fun k ↦
      let m := N - 1 - k / 2
      if Even k then a + (b - a) * ((3 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (m + 1))
      else a + (b - a) * (3 * (4 : ℝ)⁻¹ ^ (m + 1))
    have hpt_val : ∀ k < 2 * N,
        pt k ∈ Set.Ioo a b ∧
        (Even k → pt k ∈ harmonicBumpSet a b (N - 1 - k / 2) ∧
          v (pt k) = (((N - 1 - k / 2 : ℕ) : ℝ) + 1)⁻¹) ∧
        (Odd k → v (pt k) = 0 ∧
          Tendsto (fun r ↦ ⨍ y in closedBall (pt k) r, ‖v y - v (pt k)‖) (𝓝[>] 0) (𝓝 0)) := by
      intro k hk
      set m := N - 1 - k / 2
      have hpow_pos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (m + 1) := by positivity
      have h4le : 3 * (4 : ℝ)⁻¹ ^ (m + 1) < 1 := by
        calc
          3 * (4 : ℝ)⁻¹ ^ (m + 1) ≤ 3 * (4 : ℝ)⁻¹ ^ 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos m))
              (by positivity)
          _ < 1 := by norm_num
      have hmem : pt k ∈ Set.Ioo a b := by
        dsimp [pt]
        split_ifs
        · have hlt1 : (3 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (m + 1) < 1 := by linarith
          exact ⟨by linarith [mul_pos hba hpow_pos],
            by have := mul_lt_mul_of_pos_left hlt1 hba; linarith⟩
        · exact ⟨by linarith [mul_pos hba hpow_pos],
            by have := mul_lt_mul_of_pos_left h4le hba; linarith⟩
      refine ⟨hmem, fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hin : pt k ∈ harmonicBumpSet a b m := by
          dsimp [pt, harmonicBumpSet]
          simp only [hev, ↓reduceIte]
          exact ⟨by gcongr; linarith, by gcongr; linarith⟩
        have hveq : v (pt k) = ((m : ℝ) + 1)⁻¹ := by
          dsimp [v]
          rw [tsum_eq_single m fun j hj ↦ by
            simp [S, Set.disjoint_left.mp (hdisj hj.symm) hin]]
          dsimp [S]
          rw [indicator_of_mem hin, Pi.one_apply, mul_one]
        exact ⟨hin, hveq⟩
      · have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
        set U := Set.Ioo (a + (b - a) * (2 * (4 : ℝ)⁻¹ ^ (m + 1)))
          (a + (b - a) * (4 * (4 : ℝ)⁻¹ ^ (m + 1)))
        have hinU : pt k ∈ U := by
          dsimp [pt, U]
          simp only [hnot, ↓reduceIte]
          exact ⟨by gcongr; linarith, by gcongr; linarith⟩
        have hv_zero : ∀ y ∈ U, v y = 0 := fun y hy ↦ by
          dsimp [v]
          refine (tsum_eq_single 0 fun j _ ↦ by
            simp [S, harmonicBumpSet_gap_disjoint hab m hy j]).trans ?_
          simp [S, harmonicBumpSet_gap_disjoint hab m hy 0]
        refine ⟨hv_zero _ hinU, hconst_leb v (pt k) U isOpen_Ioo hinU fun y hy ↦ ?_⟩
        rw [hv_zero y hy, hv_zero _ hinU]
    let nfin : ℕ := 2 * N - 1
    let x : Fin (nfin + 1) → ℝ := fun i ↦ pt i
    let val : Fin (nfin + 1) → ℝ := fun i ↦ v (pt i)
    have hn_eq : nfin + 1 = 2 * N := Nat.sub_add_cancel (by omega)
    have hx_step : ∀ k, k + 1 < 2 * N → pt k ≤ pt (k + 1) := fun k hk ↦ by
      dsimp [pt]
      by_cases hev : Even k
      · have hnot : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
        have hdiv : (k + 1) / 2 = k / 2 := by obtain ⟨q, rfl⟩ := hev; omega
        simp only [hev, hnot, ↓reduceIte, hdiv]
        gcongr; linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ (N - 1 - k / 2 + 1) by positivity]
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        have hev1 : Even (k + 1) := Nat.even_add_one.mpr hev
        rcases hodd with ⟨q, rfl⟩
        have hq_le : q + 1 ≤ N - 1 := by omega
        have hdiv1 : (2 * q + 1) / 2 = q := by omega
        have hdiv2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
        simp only [hev, hev1, ↓reduceIte, hdiv1, hdiv2]
        set m := N - 1 - (q + 1)
        have hm1 : N - 1 - q = m + 1 := by omega
        rw [hm1]
        have hcmp : 3 * (4 : ℝ)⁻¹ ^ (m + 1 + 1) ≤ (3 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (m + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ (m + 1) by positivity]
        gcongr
    have hpt_mono : ∀ a₁ a₂ : ℕ, a₁ ≤ a₂ → a₂ < 2 * N → pt a₁ ≤ pt a₂ := by
      intro a₁ a₂ ha haN
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
      clear ha
      induction d with
      | zero => simp
      | succ d ih =>
          exact (ih (by omega)).trans (hx_step _ (by omega))
    have hx_mono : Monotone x := fun i j hij ↦ hpt_mono i.1 j.1 hij (by omega)
    have hIcc_sub : Set.Icc (x 0) (x (Fin.last nfin)) ⊆ Set.Ioo a b :=
      ordConnected_Ioo.out (hpt_val 0 (by omega)).1 (hpt_val nfin (by omega)).1
    have hleb_val : ∀ i : Fin (nfin + 1),
        Tendsto (fun r ↦ ⨍ y in closedBall (x i) r, ‖v y - val i‖) (𝓝[>] 0) (𝓝 0) := by
      intro i
      have hi : (i : ℕ) < 2 * N := by omega
      rcases Nat.even_or_odd i with hev | hodd
      · obtain ⟨hin, _⟩ := (hpt_val i hi).2.1 hev
        refine hconst_leb v (pt i) (harmonicBumpSet a b (N - 1 - (i : ℕ) / 2)) isOpen_Ioo hin ?_
        intro y hy
        have hv_eq : ∀ z ∈ harmonicBumpSet a b (N - 1 - (i : ℕ) / 2),
            v z = S (N - 1 - (i : ℕ) / 2) z := fun z hz ↦ by
          dsimp [v]
          exact tsum_eq_single (N - 1 - (i : ℕ) / 2) fun j hj ↦ by
            simp [S, Set.disjoint_left.mp (hdisj hj.symm) hz]
        rw [hv_eq y hy, hv_eq (pt i) hin]
        dsimp [S]
        rw [indicator_of_mem hy, indicator_of_mem hin, Pi.one_apply, Pi.one_apply]
      · exact (hpt_val i hi).2.2 hodd |>.2
    have htv_est := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn
      (Ω := ⟨Set.Ioo a b, isOpen_Ioo⟩) hv_int.locallyIntegrableOn hx_mono hIcc_sub hleb_val
    have hsum_ge : ∑ m ∈ Finset.range N, ((m : ℝ) + 1)⁻¹ ≤
        ∑ i : Fin nfin, |val i.succ - val i.castSucc| := by
      let fMap : Fin N → Fin nfin := fun k ↦ ⟨2 * k.1, by dsimp [nfin]; omega⟩
      have hfMap_inj : Function.Injective fMap := fun k₁ k₂ h ↦ by
        simp only [fMap, Fin.mk.injEq] at h
        exact Fin.ext (by omega)
      have hterm : ∀ k : Fin N,
          (((N - 1 - k.1 : ℕ) : ℝ) + 1)⁻¹ = |val (fMap k).succ - val (fMap k).castSucc| := by
        intro k
        have hev : Even (2 * k.1) := even_two_mul k.1
        have hodd : Odd (2 * k.1 + 1) := ⟨k.1, rfl⟩
        have h2k_val := (hpt_val (2 * k.1) (by omega)).2.1 hev |>.2
        have h2k1_val := (hpt_val (2 * k.1 + 1) (by omega)).2.2 hodd |>.1
        have hkdiv : (2 * k.1) / 2 = k.1 := Nat.mul_div_right k.1 zero_lt_two
        change _ = |v (pt (2 * k.1 + 1)) - v (pt (2 * k.1))|
        rw [h2k_val, h2k1_val, hkdiv, zero_sub, abs_neg, abs_of_pos (by positivity)]
      calc
        ∑ m ∈ Finset.range N, ((m : ℝ) + 1)⁻¹
            = ∑ k ∈ Finset.range N, (((N - 1 - k : ℕ) : ℝ) + 1)⁻¹ :=
              (Finset.sum_range_reflect (fun m ↦ ((m : ℝ) + 1)⁻¹) N).symm
        _ = ∑ k : Fin N, (((N - 1 - k.1 : ℕ) : ℝ) + 1)⁻¹ :=
              (Fin.sum_univ_eq_sum_range (fun k ↦ (((N - 1 - k : ℕ) : ℝ) + 1)⁻¹) N).symm
        _ = ∑ k : Fin N, |val (fMap k).succ - val (fMap k).castSucc| :=
              Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = ∑ i ∈ Finset.univ.image fMap, |val i.succ - val i.castSucc| :=
              (Finset.sum_image (f := fun i : Fin nfin ↦ |val i.succ - val i.castSucc|)
                fun k₁ _ k₂ _ h ↦ hfMap_inj h).symm
        _ ≤ ∑ i : Fin nfin, |val i.succ - val i.castSucc| :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg _
    exact (ENNReal.ofReal_le_ofReal hsum_ge).trans htv_est
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have htv_top := hharm.eventually_gt_atTop
    (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v).toReal
  obtain ⟨N, hN⟩ := htv_top.exists
  have hpos : 0 < ∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) :=
    lt_of_le_of_lt ENNReal.toReal_nonneg hN
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hN
  rw [ENNReal.ofReal_toReal hv_tv_lt.ne] at hlt
  have hlt' : totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v <
      ENNReal.ofReal (∑ m ∈ Finset.range N, ((m : ℝ) + 1)⁻¹) := by
    simpa only [one_div] using hlt
  exact (hlower N).not_gt hlt'

/-- **Failure of compact embedding at `p = ∞`**: for every `a < b`, there exists a norm-bounded
sequence `u : ℕ → TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` whose images in
`Lp ℝ ∞ (volume.restrict (Set.Ioo a b))` remain pairwise at distance at least `1`; consequently no
subsequence converges in `L^∞(a, b)` and `BV.toLpIoo hab ∞` is not a compact operator. -/
theorem not_exists_subseq_tendsto_Linf_of_bv_bdd {a b : ℝ} (hab : a < b) :
    ∃ (u : ℕ → BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩) (C : ℝ),
      (∀ n, ‖u n‖ ≤ C) ∧
      (∀ j k, j ≠ k → 1 ≤ dist (toLpIoo hab ∞ (u j)) (toLpIoo hab ∞ (u k))) ∧
      (¬ ∃ (φ : ℕ → ℕ) (w : Lp ℝ ∞ (volume.restrict (Set.Ioo a b))),
        StrictMono φ ∧ Tendsto (fun k ↦ toLpIoo hab ∞ (u (φ k))) atTop (𝓝 w)) ∧
      ¬ IsCompactOperator (toLpIoo hab ∞) := by
  let t : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 2)
  let u : ℕ → BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ := fun n ↦ stepIooBV a b (t n)
  have ht_mem : ∀ n, t n ∈ Set.Ioo a b := fun n ↦ by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hdiv_pos : 0 < (b - a) / ((n : ℝ) + 2) := by positivity
    have hdiv_lt : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self hba hn
    exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hnorm_le : ∀ n, ‖u n‖ ≤ (b - a) + 1 := fun n ↦ by
    have hL1_le : ‖(u n).toL1‖ ≤ b - a := by
      rw [L1.norm_eq_integral_norm]
      have hae : (fun x ↦ ‖(u n : ℝ → ℝ) x‖) =ᵐ[volume.restrict (Set.Ioo a b)]
          fun x ↦ ‖(Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) x‖ := by
        filter_upwards [coeFn_stepIooBV a b (t n)] with x hx
        rw [hx]
      simp only [Opens.coe_mk]
      rw [integral_congr_ae hae]
      have hvol_ne : volume (Set.Ioo a b) ≠ ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
      have hsub_le : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo a b) volume :=
        integrableOn_const hvol_ne
      have hint_ind : IntegrableOn (fun x ↦ ‖(Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) x‖)
          (Set.Ioo a b) volume := by
        have h1 : IntegrableOn (u n : ℝ → ℝ) (Set.Ioo a b) volume := (u n).integrableOn
        exact (h1.congr_fun_ae (coeFn_stepIooBV a b (t n))).norm
      calc
        ∫ x in Set.Ioo a b, ‖(Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) x‖
            ≤ ∫ _ in Set.Ioo a b, (1 : ℝ) := by
              refine setIntegral_mono_on hint_ind hsub_le measurableSet_Ioo fun x _ ↦ ?_
              rw [Real.norm_eq_abs]; by_cases hx : x ∈ Set.Ioo a (t n) <;> simp [hx]
        _ = b - a := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
                Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
    have hvar_le : totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n : ℝ → ℝ) ≤ 1 := by
      have hae := coeFn_stepIooBV a b (t n)
      rw [totalVariationOn_congr_ae hae]
      have hloc :
          LocallyIntegrableOn ((Set.Ioo a (t n)).indicator (1 : ℝ → ℝ)) (Set.Ioo a b) volume :=
        ((u n).integrableOn.congr_fun_ae hae).locallyIntegrableOn
      rw [TauCeti.totalVariationOn_Ioo_eq_eEssVariationOn hloc]
      refine (eEssVariationOn_le_eVariationOn _ _).trans (iSup_le fun ⟨m, p, hp_mono, hp_mem⟩ ↦ ?_)
      let S : Finset ℕ := (Finset.range m).filter fun i ↦ p i < t n ∧ t n ≤ p (i + 1)
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
        rcases lt_trichotomy i j with hij | rfl | hji
        · have h1 := (Finset.mem_filter.mp hi).2.2
          have h2 := (Finset.mem_filter.mp hj).2.1
          have hle : p (i + 1) ≤ p j := hp_mono hij
          linarith
        · rfl
        · have h1 := (Finset.mem_filter.mp hj).2.2
          have h2 := (Finset.mem_filter.mp hi).2.1
          have hle : p (j + 1) ≤ p i := hp_mono hji
          linarith
      have hed_le : ∀ x y, edist ((Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) x)
          ((Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) y) ≤ 1 := fun x y ↦ by
        rw [edist_dist, Real.dist_eq]
        by_cases hx : x ∈ Set.Ioo a (t n) <;> by_cases hy : y ∈ Set.Ioo a (t n) <;> simp [hx, hy]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m)
        fun i ↦ p i < t n ∧ t n ≤ p (i + 1)]
      have hzero : ∑ i ∈ (Finset.range m).filter (fun i ↦ ¬ (p i < t n ∧ t n ≤ p (i + 1))),
          edist ((Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) (p (i + 1)))
            ((Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) (p i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot := (Finset.mem_filter.mp hi).2
        have hpa := (hp_mem i).1
        have hpb := (hp_mem (i + 1)).1
        by_cases hlt : p i < t n
        · have hlt1 : p (i + 1) < t n := lt_of_not_ge fun hge ↦ hnot ⟨hlt, hge⟩
          simp [hlt, hlt1, hpa, hpb]
        · have hle : t n ≤ p i := le_of_not_gt hlt
          have hle1 : t n ≤ p (i + 1) := hle.trans (hp_mono (Nat.le_succ i))
          simp [not_lt_of_ge hle, not_lt_of_ge hle1]
      rw [hzero, add_zero]
      calc
        ∑ i ∈ S, edist ((Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) (p (i + 1)))
            ((Set.Ioo a (t n)).indicator (1 : ℝ → ℝ) (p i))
            ≤ ∑ _ ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ hed_le _ _
        _ = (S.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 1 := by exact_mod_cast hcard
    have hvar_toReal :
        (totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ (u n : ℝ → ℝ)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hvar_le)
    rw [TauCeti.BV.norm_def]
    linarith
  have hsep : ∀ j k, j ≠ k → 1 ≤ dist (toLpIoo hab ∞ (u j)) (toLpIoo hab ∞ (u k)) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · rw [dist_comm]
      exact this k j hjk.symm (lt_of_le_of_ne (le_of_not_gt hlt) hjk.symm)
    have htk_lt : t k < t j := by
      dsimp [t]
      have hba : 0 < b - a := sub_pos.mpr hab
      gcongr
    have hsub : Set.Ioo (t k) (t j) ⊆ Set.Ioo a b := fun x hx ↦
      ⟨(ht_mem k).1.trans hx.1, hx.2.trans (ht_mem j).2⟩
    let μ₀ := volume.restrict (Set.Ioo a b)
    let d := toLpIoo hab ∞ (u j) - toLpIoo hab ∞ (u k)
    have hae_diff : ∀ᵐ x ∂μ₀, x ∈ Set.Ioo (t k) (t j) → ‖(d : ℝ → ℝ) x‖ₑ = 1 := by
      filter_upwards [Lp.coeFn_sub (toLpIoo hab ∞ (u j)) (toLpIoo hab ∞ (u k)),
        coeFn_toLpIoo hab ∞ (u j), coeFn_toLpIoo hab ∞ (u k),
        coeFn_stepIooBV a b (t j), coeFn_stepIooBV a b (t k)] with x hsub_x hj1 hk1 hj2 hk2 hx
      change ((toLpIoo hab ∞ (u j) - toLpIoo hab ∞ (u k) : Lp ℝ ∞ μ₀) : ℝ → ℝ) x = _ at hsub_x
      rw [hsub_x, Pi.sub_apply, hj1, hk1, hj2, hk2]
      have h1 : x ∈ Set.Ioo a (t j) := ⟨(ht_mem k).1.trans hx.1, hx.2⟩
      have h2 : x ∉ Set.Ioo a (t k) := fun h ↦ h.2.not_ge hx.1.le
      simp [h1, h2]
    rw [dist_eq_norm]
    change 1 ≤ ‖d‖
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable d)]
    have hone_le : (1 : ℝ≥0∞) ≤ eLpNormEssSup (d : ℝ → ℝ) μ₀ := by
      by_contra hlt_one
      push Not at hlt_one
      dsimp only [eLpNormEssSup] at hlt_one
      have hae_lt : ∀ᵐ x ∂μ₀, ‖(d : ℝ → ℝ) x‖ₑ < 1 := ae_lt_of_essSup_lt hlt_one
      have hnot_mem : ∀ᵐ x ∂μ₀, x ∉ Set.Ioo (t k) (t j) := by
        filter_upwards [hae_diff, hae_lt] with x hdiff hlt1 hx
        have h1 := hdiff hx
        rw [h1] at hlt1
        exact lt_irrefl 1 hlt1
      have hmeas0 : μ₀ (Set.Ioo (t k) (t j)) = 0 := by
        simpa [Set.Ioo] using ae_iff.mp hnot_mem
      have hvol_eq : μ₀ (Set.Ioo (t k) (t j)) = volume (Set.Ioo (t k) (t j)) := by
        dsimp only [μ₀]
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
      rw [hvol_eq, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hmeas0
      linarith
    have hd_ne_top : eLpNormEssSup (d : ℝ → ℝ) μ₀ ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable d)]
      exact Lp.eLpNorm_ne_top d
    exact (ENNReal.toReal_mono hd_ne_top hone_le).trans_eq' ENNReal.toReal_one
  refine ⟨u, (b - a) + 1, hnorm_le, hsep, ?_, ?_⟩
  · rintro ⟨φ, w, hφ, hw⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw (1 / 2) (by norm_num)
    have htri := dist_triangle (toLpIoo hab ∞ (u (φ N))) w (toLpIoo hab ∞ (u (φ (N + 1))))
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    rw [dist_comm w] at htri
    have hsep1 := hsep (φ N) (φ (N + 1)) (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))
    linarith
  · intro hcomp
    have hCpos : 0 < (b - a) + 2 := by linarith [sub_pos.mpr hab]
    have hseq : IsSeqCompact (closure (toLpIoo hab ∞ '' closedBall 0 ((b - a) + 2))) :=
      ((isCompactOperator_iff_isCompact_closure_image_closedBall
        (toLpIoo hab ∞).toLinearMap hCpos).mp hcomp).isSeqCompact
    have hu_in : ∀ n, toLpIoo hab ∞ (u n) ∈
        closure (toLpIoo hab ∞ '' closedBall 0 ((b - a) + 2)) := fun n ↦
      subset_closure ⟨u n, mem_closedBall_zero_iff.mpr (by linarith [hnorm_le n]), rfl⟩
    obtain ⟨w, -, φ, hφ, hw⟩ := hseq hu_in
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw (1 / 2) (by norm_num)
    have htri := dist_triangle (toLpIoo hab ∞ (u (φ N))) w (toLpIoo hab ∞ (u (φ (N + 1))))
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    rw [dist_comm w] at htri
    have hsep1 := hsep (φ N) (φ (N + 1)) (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))
    dsimp only [Function.comp_def] at h1 h2
    linarith

end TauCeti.BV
