module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gillet–Soulé and Bismut–Vasserot Arithmetic Hilbert–Samuel Asymptotics

For a regular projective arithmetic variety $\mathcal{X} \to \mathrm{Spec}\,\mathcal{O}_F$ of
relative dimension $d \ge 1$ over $\mathcal{O}_F$ for a number field $F$ and a relatively ample
smoothly positively metrized Hermitian line bundle $\overline{\mathcal{L}}$, the arithmetic
Hilbert–Samuel theorem of Gillet–Soulé (1988, 1992) and Bismut–Vasserot (1989) expands
$$
  \widehat{\chi}\bigl(H^0(\mathcal{X}, m\overline{\mathcal{L}}), \|\cdot\|_{L^2}\bigr)
  = \frac{(\overline{\mathcal{L}}^{d+1})}{(d + 1)!}\, m^{d+1} + O(m^d \log m).
$$
This module develops `covolumeEulerChar` and `minkowskiEulerChar` on `Submodule ℤ E`, proves Haar
invariance, metric-rescaling laws, Minkowski small-section existence, Gromov–Bernstein–Markov norm
comparison, `IsArithmeticChowRing` rescaling compatibility, normalized arithmetic volume and slope
limits, the global section lattices of $\mathbb{P}^d_{\mathcal{O}_F}$ for arbitrary $d \ge 1$ and
`[NumberField F]`, closed $d = 2$ and $d = 3$ ground lattices, and remainder/volume sharpness.

## Main declarations

- `AlgebraicGeometry.Arakelov.latticeRank`, `AlgebraicGeometry.Arakelov.rescaledSectionLattice`,
  `AlgebraicGeometry.Arakelov.covolumeEulerChar`, `AlgebraicGeometry.Arakelov.minkowskiEulerChar`,
  `AlgebraicGeometry.Arakelov.exists_ne_zero_mem_of_lt_minkowskiEulerChar`,
  `AlgebraicGeometry.Arakelov.abs_minkowskiEulerChar_sub_le_of_norm_equiv`.
- `AlgebraicGeometry.Arakelov.IsHilbertRankAsymptotic`,
  `AlgebraicGeometry.Arakelov.IsArithmeticHilbertSamuel`,
  `AlgebraicGeometry.Arakelov.isArithmeticHilbertSamuel_of_gromovBernsteinMarkov`,
  `AlgebraicGeometry.Arakelov.isArithmeticHilbertSamuel_rescaled_constMetric`,
  `AlgebraicGeometry.Arakelov.tendsto_normalized_arithmeticEulerChar`,
  `AlgebraicGeometry.Arakelov.eventually_exists_exp_small_section_of_arithVol_pos`.
- `AlgebraicGeometry.Arakelov.projectiveSectionLattice`,
  `AlgebraicGeometry.Arakelov.covolumeEulerChar_projectiveSectionLattice`,
  `AlgebraicGeometry.Arakelov.isArithmeticHilbertSamuel_projectiveSectionLattice`,
  `AlgebraicGeometry.Arakelov.isArithmeticHilbertSamuel_projectiveChow`,
  `AlgebraicGeometry.Arakelov.projectiveThreefoldLattice`,
  `AlgebraicGeometry.Arakelov.projectiveFourfoldLattice`,
  `AlgebraicGeometry.Arakelov.not_isBigO_pow_of_choose_mul_log`,
  `AlgebraicGeometry.Arakelov.eventually_eulerChar_neg_of_arithVol_neg`.

 Published sources: Gillet–Soulé, *Invent. Math.* 93 (1988),
93–105 and *Invent. Math.* 110 (1992), 473–543, Bismut–Vasserot, *Comm. Math. Phys.* 125 (1989),
355–367.
-/

@[expose] public section

open Filter Topology Asymptotics MeasureTheory Real Module Metric NumberField
open scoped NNReal ENNReal Pointwise nonZeroDivisors

namespace AlgebraicGeometry.Arakelov

/-! ### Part 1: Normed `ℤ`-Lattices, Metric Rescaling, and Arithmetic Euler Characteristics -/

section NormedLatticeEulerChar

/-- The real ambient rank $\mathrm{rk}_{\mathbb{R}}(E) = \dim_{\mathbb{R}} E$ of a real module. -/
noncomputable def latticeRank (E : Type*) [AddCommGroup E] [Module ℝ E] : ℕ :=
  Module.finrank ℝ E

/-- Definitional unfolding of `latticeRank`. -/
theorem latticeRank_def (E : Type*) [AddCommGroup E] [Module ℝ E] :
    latticeRank E = Module.finrank ℝ E := rfl

/-- On a finite coordinate space `ι → ℝ`, `latticeRank (ι → ℝ)` equals `Fintype.card ι`. -/
@[scoped simp]
theorem latticeRank_pi_real (ι : Type*) [Fintype ι] :
    latticeRank (ι → ℝ) = Fintype.card ι := by
  rw [latticeRank_def, Module.finrank_fintype_fun_eq_card]

/-- Continuous real-linear dilation $v \mapsto e^{-c} v$ representing metric rescaling. -/
noncomputable def expNegScaleEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (exp (-c)) (exp_ne_zero (-c)))

/-- Evaluation of `expNegScaleEquiv E c` on `v : E`. -/
@[scoped simp]
theorem expNegScaleEquiv_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v : E) : expNegScaleEquiv E c v = exp (-c) • v := rfl

/-- Evaluation of `(expNegScaleEquiv E c).symm` on `v : E`. -/
@[scoped simp]
theorem expNegScaleEquiv_symm_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v : E) : (expNegScaleEquiv E c).symm v = exp c • v := by
  apply (expNegScaleEquiv E c).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, expNegScaleEquiv_apply, smul_smul, ← exp_add,
    neg_add_cancel, exp_zero, one_smul]

/-- The rescaled `ℤ`-lattice $e^{-c} \Lambda \subseteq E$, defined via `ZLattice.comap` along
`expNegScaleEquiv E (-c)` so `DiscreteTopology` and `IsZLattice ℝ` synthesize automatically. -/
noncomputable abbrev rescaledSectionLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (Λ : Submodule ℤ E) : Submodule ℤ E :=
  ZLattice.comap ℝ Λ (expNegScaleEquiv E (-c)).toLinearMap

/-- Membership characterization for `rescaledSectionLattice c Λ`. -/
@[scoped simp]
theorem mem_rescaledSectionLattice_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (Λ : Submodule ℤ E) (w : E) :
    w ∈ rescaledSectionLattice c Λ ↔ ∃ v ∈ Λ, exp (-c) • v = w := by
  change exp (- -c) • w ∈ Λ ↔ ∃ v ∈ Λ, exp (-c) • v = w
  rw [neg_neg]
  refine ⟨fun hw ↦ ⟨exp c • w, hw, ?_⟩, ?_⟩
  · rw [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
  · rintro ⟨v, hv, rfl⟩
    rwa [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

/-- Rescaling by `0` leaves any section lattice unchanged. -/
@[scoped simp]
theorem rescaledSectionLattice_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Submodule ℤ E) : rescaledSectionLattice 0 Λ = Λ := by
  ext w
  simp [mem_rescaledSectionLattice_iff]

/-- Iterated metric rescaling adds the real logarithmic shift parameters. -/
theorem rescaledSectionLattice_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₁ c₂ : ℝ) (Λ : Submodule ℤ E) :
    rescaledSectionLattice c₁ (rescaledSectionLattice c₂ Λ) =
      rescaledSectionLattice (c₁ + c₂) Λ := by
  ext w
  simp only [mem_rescaledSectionLattice_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [smul_smul, ← exp_add, neg_add_rev, add_comm (-c₂)]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨exp (-c₂) • v, ⟨v, hv, rfl⟩, ?_⟩
    rw [smul_smul, ← exp_add, neg_add_rev, add_comm (-c₂)]

/-- Scaling law for `ZLattice.covolume` under `rescaledSectionLattice c Λ`. -/
theorem covolume_rescaledSectionLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : ℝ) (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.covolume (rescaledSectionLattice c Λ) μ =
      exp (-c * (latticeRank E : ℝ)) * ZLattice.covolume Λ μ := by
  let b : Basis (Module.Free.ChooseBasisIndex ℤ Λ) ℝ E :=
    (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  have hspan₀ : Submodule.span ℤ (Set.range b) = Λ :=
    (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis_span ℝ Λ
  let e := (expNegScaleEquiv E c).toLinearEquiv
  let b' : Basis (Module.Free.ChooseBasisIndex ℤ Λ) ℝ E := b.map e
  have hspan' : Submodule.span ℤ (Set.range b') = rescaledSectionLattice c Λ := by
    have hrng : Set.range b' = (e.toLinearMap.restrictScalars ℤ) '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [hrng, ← Submodule.map_span, hspan₀]
    ext w
    simp [e, mem_rescaledSectionLattice_iff, expNegScaleEquiv_apply]
  have hfund₀ : IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain b) μ :=
    Eq.rec (motive := fun (M : Submodule ℤ E) _ ↦
      IsAddFundamentalDomain M (ZSpan.fundamentalDomain b) μ)
      (ZSpan.isAddFundamentalDomain b μ) hspan₀
  have hfund' : IsAddFundamentalDomain (rescaledSectionLattice c Λ)
      (ZSpan.fundamentalDomain b') μ :=
    Eq.rec (motive := fun (M : Submodule ℤ E) _ ↦
      IsAddFundamentalDomain M (ZSpan.fundamentalDomain b') μ)
      (ZSpan.isAddFundamentalDomain b' μ) hspan'
  have hmap_fd : ZSpan.fundamentalDomain b' = exp (-c) • ZSpan.fundamentalDomain b := by
    rw [← ZSpan.map_fundamentalDomain b e]
    ext x
    simp [e, expNegScaleEquiv_apply, Set.mem_smul_set]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ hfund',
    ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hfund₀, hmap_fd, measureReal_def,
    measureReal_def, Measure.addHaar_smul_of_nonneg μ (exp_pos (-c)).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (exp_pos (-c)).le _), ← exp_nat_mul, latticeRank_def]
  ring_nf

/-- Covolume arithmetic Euler–Poincaré characteristic $-\log \mathrm{covolume}(\Lambda, \mu)$. -/
noncomputable def covolumeEulerChar {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (Λ : Submodule ℤ E) (μ : Measure E) : ℝ :=
  -log (ZLattice.covolume Λ μ)

/-- Definitional unfolding of `covolumeEulerChar`. -/
@[scoped simp]
theorem covolumeEulerChar_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (Λ : Submodule ℤ E) (μ : Measure E) :
    covolumeEulerChar Λ μ = -log (ZLattice.covolume Λ μ) := rfl

/-- Exponentiating `-covolumeEulerChar Λ μ` recovers `ZLattice.covolume Λ μ`. -/
theorem exp_neg_covolumeEulerChar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    exp (-covolumeEulerChar Λ μ) = ZLattice.covolume Λ μ := by
  rw [covolumeEulerChar_def, neg_neg, exp_log (ZLattice.covolume_pos Λ μ)]

/-- Exact metric-rescaling formula for `covolumeEulerChar`. -/
theorem covolumeEulerChar_rescaledSectionLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : ℝ) (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    covolumeEulerChar (rescaledSectionLattice c Λ) μ =
      covolumeEulerChar Λ μ + c * (latticeRank E : ℝ) := by
  rw [covolumeEulerChar_def, covolumeEulerChar_def, covolume_rescaledSectionLattice μ c Λ,
    log_mul (exp_pos _).ne' (ZLattice.covolume_pos Λ μ).ne', log_exp]
  ring

/-- Sublattice index formula for `covolumeEulerChar` in `ι → ℝ`. -/
theorem covolumeEulerChar_sub_of_le {ι : Type*} [Fintype ι]
    (Λ₁ Λ₂ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂] (hle : Λ₁ ≤ Λ₂) :
    covolumeEulerChar Λ₂ volume - covolumeEulerChar Λ₁ volume =
      log (Λ₁.toAddSubgroup.relIndex Λ₂.toAddSubgroup : ℝ) := by
  have hpos₁ : 0 < ZLattice.covolume Λ₁ volume := ZLattice.covolume_pos Λ₁ volume
  have hpos₂ : 0 < ZLattice.covolume Λ₂ volume := ZLattice.covolume_pos Λ₂ volume
  rw [covolumeEulerChar_def, covolumeEulerChar_def,
    ← ZLattice.covolume_div_covolume_eq_relIndex Λ₁ Λ₂ hle, log_div hpos₁.ne' hpos₂.ne']
  ring

/-- Haar-invariant Minkowski unit-ball arithmetic Euler characteristic (Gillet–Soulé 1988). -/
noncomputable def minkowskiEulerChar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (Λ : Submodule ℤ E) (μ : Measure E) : ℝ :=
  log (μ.real (ball (0 : E) 1)) - (latticeRank E : ℝ) * log 2 + covolumeEulerChar Λ μ

/-- Definitional unfolding of `minkowskiEulerChar`. -/
@[scoped simp]
theorem minkowskiEulerChar_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (Λ : Submodule ℤ E) (μ : Measure E) :
    minkowskiEulerChar Λ μ =
      log (μ.real (ball (0 : E) 1)) - (latticeRank E : ℝ) * log 2 + covolumeEulerChar Λ μ := rfl

private lemma measureReal_ball_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) :
    0 < μ.real (ball (0 : E) R) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos μ ⟨0, mem_ball_self hR⟩).ne'
    isBounded_ball.measure_lt_top.ne

private lemma measureReal_ball_eq_pow_mul_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) :
    μ.real (ball (0 : E) R) = R ^ latticeRank E * μ.real (ball (0 : E) 1) := by
  have hball : ball (0 : E) R = R • ball (0 : E) 1 := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_ball_zero_iff, mem_ball_zero_iff,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_one]
  rw [hball, measureReal_def, measureReal_def, Measure.addHaar_smul_of_nonneg μ hR.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _), latticeRank_def]

/-- Haar-measure independence of `minkowskiEulerChar` under positive scalar multiples. -/
theorem minkowskiEulerChar_smul_measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a : ℝ≥0} (ha : 0 < a) :
    minkowskiEulerChar Λ (a • μ) = minkowskiEulerChar Λ μ := by
  have ha_real : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha
  have hball_pos : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ zero_lt_one
  have hcov_pos : 0 < ZLattice.covolume Λ μ := ZLattice.covolume_pos Λ μ
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  have hspan : Submodule.span ℤ (Set.range b) = Λ :=
    (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis_span ℝ Λ
  have hfund₁ : IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain b) μ :=
    Eq.rec (motive := fun (M : Submodule ℤ E) _ ↦
      IsAddFundamentalDomain M (ZSpan.fundamentalDomain b) μ)
      (ZSpan.isAddFundamentalDomain b μ) hspan
  have hfund₂ : IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain b) (a • μ) :=
    Eq.rec (motive := fun (M : Submodule ℤ E) _ ↦
      IsAddFundamentalDomain M (ZSpan.fundamentalDomain b) (a • μ))
      (ZSpan.isAddFundamentalDomain b (a • μ)) hspan
  have hhaar : (a • μ).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul μ ha.ne'
  have hcov_smul : ZLattice.covolume Λ (a • μ) = (a : ℝ) * ZLattice.covolume Λ μ := by
    rw [@ZLattice.covolume_eq_measure_fundamentalDomain E _ _ _ _ _ Λ _ _ (a • μ) hhaar _ hfund₂,
      ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hfund₁,
      measureReal_def, measureReal_def, smul_apply, ENNReal.toReal_smul, NNReal.smul_def,
      smul_eq_mul]
  have hball_smul : (a • μ).real (ball (0 : E) 1) = (a : ℝ) * μ.real (ball (0 : E) 1) := by
    rw [measureReal_def, measureReal_def, smul_apply, ENNReal.toReal_smul, NNReal.smul_def,
      smul_eq_mul]
  rw [minkowskiEulerChar_def, minkowskiEulerChar_def, covolumeEulerChar_def, covolumeEulerChar_def,
    hball_smul, hcov_smul, log_mul ha_real.ne' hball_pos.ne', log_mul ha_real.ne' hcov_pos.ne']
  ring

/-- On `ι → ℝ` with supremum norm and `volume`, `minkowskiEulerChar` equals `covolumeEulerChar`. -/
theorem minkowskiEulerChar_pi_eq_covolumeEulerChar {ι : Type*} [Fintype ι]
    (Λ : Submodule ℤ (ι → ℝ)) :
    minkowskiEulerChar Λ volume = covolumeEulerChar Λ volume := by
  have hvol : (volume : Measure (ι → ℝ)).real (ball (0 : ι → ℝ) 1) =
      (2 : ℝ) ^ Fintype.card ι := by
    rw [measureReal_def, MeasureTheory.volume_pi_ball (0 : ι → ℝ) zero_lt_one]
    simp only [Real.volume_ball, mul_one, Finset.prod_const, Finset.card_univ]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_two]
  rw [minkowskiEulerChar_def, hvol, latticeRank_pi_real, log_pow, sub_self, zero_add]

/-- Metric-rescaling law for `minkowskiEulerChar`. -/
theorem minkowskiEulerChar_rescaledSectionLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : ℝ) (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    minkowskiEulerChar (rescaledSectionLattice c Λ) μ =
      minkowskiEulerChar Λ μ + c * (latticeRank E : ℝ) := by
  rw [minkowskiEulerChar_def, minkowskiEulerChar_def,
    covolumeEulerChar_rescaledSectionLattice μ c Λ]
  ring

/-- **Minkowski's Convex Body Theorem in Gillet–Soulé Euler-characteristic form**: if
`-(latticeRank E : ℝ) * log R < minkowskiEulerChar Λ μ` (`0 < R`), `Λ` has a nonzero element of
norm `< R`. -/
theorem exists_ne_zero_mem_of_lt_minkowskiEulerChar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R)
    (hχ : -(latticeRank E : ℝ) * log R < minkowskiEulerChar Λ μ) :
    ∃ s : E, s ∈ Λ ∧ s ≠ 0 ∧ ‖s‖ < R := by
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let b := b₀.ofZLatticeBasis ℝ Λ
  have hspan : Submodule.span ℤ (Set.range b) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
  have hcnt : Countable Λ.toAddSubgroup := Function.Injective.countable b₀.equivFun.injective
  have hfund : IsAddFundamentalDomain Λ.toAddSubgroup (ZSpan.fundamentalDomain b) μ :=
    Eq.rec (motive := fun (M : Submodule ℤ E) _ ↦
      IsAddFundamentalDomain M.toAddSubgroup (ZSpan.fundamentalDomain b) μ)
      (ZSpan.isAddFundamentalDomain' b μ) hspan
  have hfund_mod : IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain b) μ :=
    Eq.rec (motive := fun (M : Submodule ℤ E) _ ↦
      IsAddFundamentalDomain M (ZSpan.fundamentalDomain b) μ)
      (ZSpan.isAddFundamentalDomain b μ) hspan
  have hball_pos : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ zero_lt_one
  have hcov_pos : 0 < ZLattice.covolume Λ μ := ZLattice.covolume_pos Λ μ
  have hlog_ineq :
      log (ZLattice.covolume Λ μ * (2 : ℝ) ^ latticeRank E) <
        log (R ^ latticeRank E * μ.real (ball (0 : E) 1)) := by
    rw [log_mul hcov_pos.ne' (pow_pos zero_lt_two _).ne',
      log_mul (pow_pos hR _).ne' hball_pos.ne', log_pow, log_pow]
    rw [minkowskiEulerChar_def, covolumeEulerChar_def] at hχ
    linarith
  have hreal_ineq :
      ZLattice.covolume Λ μ * (2 : ℝ) ^ latticeRank E < μ.real (ball (0 : E) R) := by
    rw [measureReal_ball_eq_pow_mul_unit μ hR]
    exact (log_lt_log_iff (mul_pos hcov_pos (pow_pos zero_lt_two _))
      (mul_pos (pow_pos hR _) hball_pos)).mp hlog_ineq
  have hcov_eq : ZLattice.covolume Λ μ = μ.real (ZSpan.fundamentalDomain b) :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hfund_mod
  have hfd_fin : μ (ZSpan.fundamentalDomain b) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have henn : μ (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ E < μ (ball (0 : E) R) := by
    rw [← ENNReal.ofReal_toReal hfd_fin, ← ENNReal.ofReal_toReal isBounded_ball.measure_lt_top.ne]
    have h2 : (2 : ℝ≥0∞) ^ Module.finrank ℝ E = ENNReal.ofReal ((2 : ℝ) ^ latticeRank E) := by
      rw [latticeRank_def, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    change ENNReal.ofReal (μ.real (ZSpan.fundamentalDomain b) * (2 : ℝ) ^ latticeRank E) <
      ENNReal.ofReal (μ.real (ball (0 : E) R))
    rwa [ENNReal.ofReal_lt_ofReal_iff (measureReal_ball_pos μ hR), ← hcov_eq]
  obtain ⟨x, hx_ne, hx_mem⟩ :=
    @MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      E _ _ (ZSpan.fundamentalDomain b) (ball (0 : E) R) _ _ _ _ _
      Λ.toAddSubgroup hcnt hfund (fun y hy ↦ by simpa using hy) (convex_ball (0 : E) R) henn
  exact ⟨(x : E), x.2, Subtype.coe_ne_coe.mpr hx_ne, by simpa using hx_mem⟩

/-- Strictly positive `minkowskiEulerChar` forces a nonzero lattice element of norm `< 1`. -/
theorem exists_ne_zero_norm_lt_one_of_minkowskiEulerChar_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hpos : 0 < minkowskiEulerChar Λ μ) :
    ∃ s : E, s ∈ Λ ∧ s ≠ 0 ∧ ‖s‖ < 1 := by
  refine exists_ne_zero_mem_of_lt_minkowskiEulerChar Λ μ zero_lt_one ?_
  simpa using hpos

/-- **Gromov–Bernstein–Markov norm-comparison inequality for `minkowskiEulerChar`**: under two-sided
norm bounds `a * ‖v‖ ≤ ‖φ v‖ ≤ b * ‖v‖`, `minkowskiEulerChar` shifts by at most rank times log
distortion. -/
theorem abs_minkowskiEulerChar_sub_le_of_norm_equiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (Λ₁ : Submodule ℤ E₁)
    (Λ₂ : Submodule ℤ E₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure]
    (φ : E₁ ≃L[ℝ] E₂) (hΛ : Λ₁ = ZLattice.comap ℝ Λ₂ φ.toLinearMap)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlow : ∀ v : E₁, a * ‖v‖ ≤ ‖φ v‖) (hupp : ∀ v : E₁, ‖φ v‖ ≤ b * ‖v‖) :
    -(latticeRank E₁ : ℝ) * log b ≤ minkowskiEulerChar Λ₂ μ₂ - minkowskiEulerChar Λ₁ μ₁ ∧
      minkowskiEulerChar Λ₂ μ₂ - minkowskiEulerChar Λ₁ μ₁ ≤ -(latticeRank E₁ : ℝ) * log a := by
  let ν : Measure E₂ := Measure.map φ μ₁
  have hmp : MeasurePreserving φ μ₁ ν := ⟨φ.continuous.measurable, rfl⟩
  have hhaar_ν : ν.IsAddHaarMeasure := φ.isAddHaarMeasure_map μ₁
  let c : ℝ≥0 := Measure.addHaarScalarFactor ν μ₂
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ₂
  have hν_eq : ν = c • μ₂ := Measure.isAddLeftInvariant_eq_smul_of_regular ν μ₂
  have hmink_eq : minkowskiEulerChar Λ₂ ν = minkowskiEulerChar Λ₂ μ₂ := by
    rw [hν_eq, minkowskiEulerChar_smul_measure Λ₂ μ₂ hc_pos]
  have hcov_eq : ZLattice.covolume Λ₁ μ₁ = ZLattice.covolume Λ₂ ν := by
    rw [hΛ]
    exact @ZLattice.covolume_comap E₂ _ _ _ _ _ Λ₂ _ _ ν hhaar_ν E₁ _ _ _ _ _ μ₁ _ φ hmp
  have hrk_eq : latticeRank E₂ = latticeRank E₁ := by
    rw [latticeRank_def, latticeRank_def]
    exact φ.toLinearEquiv.symm.finrank_eq
  have hsub_low : ball (0 : E₁) b⁻¹ ⊆ φ ⁻¹' ball (0 : E₂) 1 := fun v hv ↦ by
    rw [Set.mem_preimage, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hv
    exact (hupp v).trans_lt ((mul_lt_mul_of_pos_left hv hb).trans_eq (mul_inv_cancel₀ hb.ne'))
  have hsub_upp : φ ⁻¹' ball (0 : E₂) 1 ⊆ ball (0 : E₁) a⁻¹ := fun v hv ↦ by
    rw [Set.mem_preimage, mem_ball_zero_iff] at hv
    rw [mem_ball_zero_iff]
    have hmul : a * ‖v‖ < a * a⁻¹ := by
      rw [mul_inv_cancel₀ ha.ne']
      exact (hlow v).trans_lt hv
    exact lt_of_mul_lt_mul_left hmul ha.le
  have hpre_meas : ν.real (ball (0 : E₂) 1) = μ₁.real (φ ⁻¹' ball (0 : E₂) 1) := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply φ.continuous.measurable isOpen_ball.measurableSet]
  have hfin_a : μ₁ (ball (0 : E₁) a⁻¹) ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  have hle_low : μ₁.real (ball (0 : E₁) b⁻¹) ≤ ν.real (ball (0 : E₂) 1) := by
    rw [hpre_meas]
    exact measureReal_mono hsub_low (ne_top_of_le_ne_top hfin_a (measure_mono hsub_upp))
  have hle_upp : ν.real (ball (0 : E₂) 1) ≤ μ₁.real (ball (0 : E₁) a⁻¹) := by
    rw [hpre_meas]
    exact measureReal_mono hsub_upp hfin_a
  have hpos_unit : 0 < μ₁.real (ball (0 : E₁) 1) := measureReal_ball_pos μ₁ zero_lt_one
  have hpos_b : 0 < μ₁.real (ball (0 : E₁) b⁻¹) := measureReal_ball_pos μ₁ (inv_pos.mpr hb)
  have hlog_low := log_le_log hpos_b hle_low
  have hlog_upp := log_le_log (lt_of_lt_of_le hpos_b hle_low) hle_upp
  rw [measureReal_ball_eq_pow_mul_unit μ₁ (inv_pos.mpr hb),
    log_mul (pow_pos (inv_pos.mpr hb) _).ne' hpos_unit.ne', log_pow, log_inv] at hlog_low
  rw [measureReal_ball_eq_pow_mul_unit μ₁ (inv_pos.mpr ha),
    log_mul (pow_pos (inv_pos.mpr ha) _).ne' hpos_unit.ne', log_pow, log_inv] at hlog_upp
  rw [← hmink_eq, minkowskiEulerChar_def, minkowskiEulerChar_def, covolumeEulerChar_def,
    covolumeEulerChar_def, hcov_eq, hrk_eq]
  exact ⟨by linarith, by linarith⟩

end NormedLatticeEulerChar

/-! ### Part 2: Geometric Hilbert–Samuel Rank Asymptotics and Binomial Monomial Identities -/

section HilbertRankAndMonomials

/-- Geometric Hilbert–Samuel rank expansion: `rk m = (volC / d!) * m^d + O(m^{d-1})`. -/
def IsHilbertRankAsymptotic (d : ℕ) (volC : ℝ) (rk : ℕ → ℕ) : Prop :=
  (fun m : ℕ ↦ (rk m : ℝ) - volC / (d.factorial : ℝ) * (m : ℝ) ^ d) =O[atTop]
    (fun m : ℕ ↦ (m : ℝ) ^ (d - 1))

/-- Definitional unfolding of `IsHilbertRankAsymptotic`. -/
@[scoped simp]
theorem isHilbertRankAsymptotic_iff (d : ℕ) (volC : ℝ) (rk : ℕ → ℕ) :
    IsHilbertRankAsymptotic d volC rk ↔
      (fun m : ℕ ↦ (rk m : ℝ) - volC / (d.factorial : ℝ) * (m : ℝ) ^ d) =O[atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (d - 1)) := Iff.rfl

/-- Polynomial upper bound `rk m = O(m^d)` from `IsHilbertRankAsymptotic d volC rk`. -/
theorem isBigO_hilbertRank_pow {d : ℕ} {volC : ℝ} {rk : ℕ → ℕ}
    (hrk : IsHilbertRankAsymptotic d volC rk) :
    (fun m : ℕ ↦ (rk m : ℝ)) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d) := by
  have hpow : (fun m : ℕ ↦ (m : ℝ) ^ (d - 1)) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg m) _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg m) _), one_mul]
    exact pow_le_pow_right₀ hm1 (Nat.sub_le d 1)
  have hlead := Asymptotics.isBigO_const_mul_self (volC / (d.factorial : ℝ))
    (fun m : ℕ ↦ (m : ℝ) ^ d) atTop
  simpa only [sub_add_cancel] using (hrk.trans hpow).add hlead

/-- Normalized Hilbert–Samuel rank limit: for `1 ≤ d`, `d! * rk m / m^d → volC` as `m → ∞`. -/
theorem tendsto_hilbertRank_div_pow {d : ℕ} (hd : 1 ≤ d) {volC : ℝ} {rk : ℕ → ℕ}
    (hrk : IsHilbertRankAsymptotic d volC rk) :
    Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (rk m : ℝ) / (m : ℝ) ^ d) atTop (𝓝 volC) := by
  obtain ⟨C, _, hC⟩ := hrk.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hinv : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * C / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdiff : Tendsto
      (fun m : ℕ ↦ (d.factorial : ℝ) * (rk m : ℝ) / (m : ℝ) ^ d - volC) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [hC, eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
    have hrewrite : (d.factorial : ℝ) * (rk m : ℝ) / (m : ℝ) ^ d - volC =
        (d.factorial : ℝ) * ((rk m : ℝ) - volC / (d.factorial : ℝ) * (m : ℝ) ^ d) /
          (m : ℝ) ^ d := by
      field_simp [hpow_pos.ne', hfac_pos.ne']
    rw [hrewrite, norm_div, norm_mul, Real.norm_of_nonneg hfac_pos.le,
      Real.norm_of_nonneg hpow_pos.le]
    have hnorm_le : ‖(rk m : ℝ) - volC / (d.factorial : ℝ) * (m : ℝ) ^ d‖ ≤
        C * (m : ℝ) ^ (d - 1) := by
      simpa [Real.norm_of_nonneg (pow_nonneg hm_pos.le _)] using hm
    have hpow_split : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    calc
      (d.factorial : ℝ) * ‖(rk m : ℝ) - volC / (d.factorial : ℝ) * (m : ℝ) ^ d‖ / (m : ℝ) ^ d
        ≤ (d.factorial : ℝ) * (C * (m : ℝ) ^ (d - 1)) / ((m : ℝ) ^ (d - 1) * (m : ℝ)) := by
          rw [← hpow_split]
          gcongr
      _ = (d.factorial : ℝ) * C / (m : ℝ) := by
          have hp1 : (m : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hm_pos _).ne'
          field_simp [hp1, hm_pos.ne']
  simpa using hdiff.add_const volC

/-- Eventual strict positivity of `rk m` when `1 ≤ d` and `0 < volC`. -/
theorem eventually_hilbertRank_pos {d : ℕ} (hd : 1 ≤ d) {volC : ℝ} (hvol : 0 < volC)
    {rk : ℕ → ℕ} (hrk : IsHilbertRankAsymptotic d volC rk) :
    ∀ᶠ m in atTop, 0 < rk m := by
  have hev := (tendsto_order.mp (tendsto_hilbertRank_div_pow hd hrk)).1 (volC / 2)
    (half_lt_self hvol)
  filter_upwards [hev, eventually_ge_atTop 1] with m hm _
  by_contra hle
  rw [Nat.eq_zero_of_not_pos hle] at hm
  simp only [Nat.cast_zero, mul_zero, zero_div] at hm
  linarith

private lemma succ_mul_choose_eq_mul_succ (n j : ℕ) :
    (n + 1) * Nat.choose n j = Nat.choose (n + 1) (j + 1) * (j + 1) := by
  have hsr : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) := Nat.choose_succ_right_eq n j
  have hss : (n + 1).choose (j + 1) = n.choose j + n.choose (j + 1) := Nat.choose_succ_succ n j
  conv_rhs => rw [hss, Nat.add_mul, hsr]
  by_cases hjn : j ≤ n
  · have hsum : (j + 1) + (n - j) = n + 1 := by omega
    calc
      (n + 1) * n.choose j = n.choose j * ((j + 1) + (n - j)) := by rw [hsum, mul_comm]
      _ = n.choose j * (j + 1) + n.choose j * (n - j) := Nat.mul_add _ _ _
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]

/-- Stars-and-bars count `(Finset.Nat.antidiagonalTuple (d + 1) m).card = (m + d).choose d`. -/
theorem card_antidiagonalTuple_eq_choose (d m : ℕ) :
    (Finset.Nat.antidiagonalTuple (d + 1) m).card = Nat.choose (m + d) d := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    let consEmb (a : ℕ) : (Fin (d + 1) → ℕ) ↪ (Fin (d + 2) → ℕ) :=
      ⟨@Fin.cons (d + 1) (fun _ ↦ ℕ) a, fun f g hfg ↦ funext fun i ↦ by
        simpa using congrFun hfg i.succ⟩
    have hsplit : Finset.Nat.antidiagonalTuple (d + 2) m =
        (Finset.antidiagonal m).biUnion fun p ↦
          (Finset.Nat.antidiagonalTuple (d + 1) p.2).map (consEmb p.1) := by
      ext x
      rw [Finset.Nat.mem_antidiagonalTuple, Finset.mem_biUnion]
      constructor
      · intro hx
        refine ⟨(x 0, ∑ i : Fin (d + 1), x i.succ), ?_, ?_⟩
        · rw [Finset.mem_antidiagonal]
          rwa [Fin.sum_univ_succ] at hx
        · rw [Finset.mem_map]
          refine ⟨fun i ↦ x i.succ, Finset.Nat.mem_antidiagonalTuple.mpr rfl, ?_⟩
          ext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · rintro ⟨⟨a, b⟩, hab, hxmap⟩
        rw [Finset.mem_antidiagonal] at hab
        rw [Finset.mem_map] at hxmap
        obtain ⟨y, hy, rfl⟩ := hxmap
        rw [Finset.Nat.mem_antidiagonalTuple] at hy
        rw [Fin.sum_univ_succ]
        have hsum_eq : consEmb a y 0 + ∑ i : Fin (d + 1), consEmb a y i.succ =
            a + ∑ i : Fin (d + 1), y i := rfl
        rw [hsum_eq]
        omega
    rw [hsplit, Finset.card_biUnion]
    · simp only [Finset.card_map, ih, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hrev := Finset.sum_range_reflect (fun k ↦ Nat.choose (k + d) d) (m + 1)
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero] at hrev
      rw [hrev]
      clear hrev hsplit ih
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        have hidx0 : m + (d + 1) = m + d + 1 := by omega
        have hidx1 : m + 1 + d = m + d + 1 := by omega
        have hidx2 : m + 1 + (d + 1) = (m + d + 1) + 1 := by omega
        rw [hidx0, hidx1, hidx2, Nat.choose_succ_succ (m + d + 1) d, add_comm]
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hne
      have ha₁ : a₁ + b₁ = m := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp h₁)
      have ha₂ : a₂ + b₂ = m := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp h₂)
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rw [Finset.mem_map] at hz₁ hz₂
      obtain ⟨_, _, rfl⟩ := hz₁
      obtain ⟨_, _, hcons⟩ := hz₂
      have ha : a₁ = a₂ := (congrFun hcons 0).symm
      exact hne (Prod.ext ha (by omega))

/-- Coordinate sum `∑ α ∈ antidiagonalTuple (d + 1) m, α j = Nat.choose (m + d) (d + 1)`. -/
theorem sum_antidiagonalTuple_coord_eq_choose (d m : ℕ) (j : Fin (d + 1)) :
    (∑ α ∈ Finset.Nat.antidiagonalTuple (d + 1) m, α j) = Nat.choose (m + d) (d + 1) := by
  have hall_eq : ∀ i : Fin (d + 1),
      (∑ α ∈ Finset.Nat.antidiagonalTuple (d + 1) m, α i) =
        ∑ α ∈ Finset.Nat.antidiagonalTuple (d + 1) m, α 0 := fun i ↦ by
    let τ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i
    refine Finset.sum_bij (fun α _ ↦ α ∘ τ) ?_ ?_ ?_ (fun _ _ ↦ by simp [τ])
    · intro α hα
      rw [Finset.Nat.mem_antidiagonalTuple] at hα ⊢
      exact (Equiv.sum_comp τ α).trans hα
    · intro α₁ _ α₂ _ heq
      ext k
      simpa [Function.comp_apply] using congrFun heq (τ.symm k)
    · intro β hβ
      refine ⟨β ∘ τ.symm, ?_, funext fun _ ↦ by simp [Function.comp_apply]⟩
      rw [Finset.Nat.mem_antidiagonalTuple] at hβ ⊢
      exact (Equiv.sum_comp τ.symm β).trans hβ
  have htotal : (∑ i : Fin (d + 1), ∑ α ∈ Finset.Nat.antidiagonalTuple (d + 1) m, α i) =
      m * Nat.choose (m + d) d := by
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ hα ↦ Finset.Nat.mem_antidiagonalTuple.mp hα),
      Finset.sum_const, card_antidiagonalTuple_eq_choose, smul_eq_mul, mul_comm]
  simp only [hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htotal
  have hchoose_id : (d + 1) * Nat.choose (m + d) (d + 1) = m * Nat.choose (m + d) d := by
    have hsr := Nat.choose_succ_right_eq (m + d) d
    rw [Nat.add_sub_cancel] at hsr
    linarith
  rw [hall_eq j]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) (htotal.trans hchoose_id.symm)

/-- Binomial polynomial expansion `(Nat.choose (m + d) d : ℝ) - (1 / d!) * m^d = O(m^{d-1})`. -/
theorem choose_add_sub_leading_isBigO (d : ℕ) :
    (fun m : ℕ ↦ (Nat.choose (m + d) d : ℝ) - 1 / (d.factorial : ℝ) * (m : ℝ) ^ d) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (d - 1)) := by
  induction d with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, div_one,
      pow_zero, mul_one, sub_self]
    exact Asymptotics.isBigO_zero _ _
  | succ d ih =>
    cases d with
    | zero =>
      simp only [zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.factorial_one,
        div_one, pow_one, one_mul, Nat.sub_self, pow_zero]
      simpa using (Asymptotics.isBigO_refl (fun _ : ℕ ↦ (1 : ℝ)) atTop)
    | succ k =>
      have hid : ∀ m : ℕ,
          ((k + 2 : ℕ) : ℝ) * (Nat.choose (m + (k + 2)) (k + 2) : ℝ) =
            ((m : ℝ) + ((k + 2 : ℕ) : ℝ)) * (Nat.choose (m + (k + 1)) (k + 1) : ℝ) := fun m ↦ by
        have heq := succ_mul_choose_eq_mul_succ (m + (k + 1)) (k + 1)
        have hidx : m + (k + 1) + 1 = m + (k + 2) := by omega
        rw [hidx] at heq
        have hcast := congrArg (Nat.cast (R := ℝ)) heq.symm
        push_cast at hcast ⊢
        linarith
      have hterm₁ :
          (fun m : ℕ ↦ (m : ℝ) * ((Nat.choose (m + (k + 1)) (k + 1) : ℝ) -
            1 / ((k + 1).factorial : ℝ) * (m : ℝ) ^ (k + 1))) =O[atTop]
            (fun m : ℕ ↦ (m : ℝ) ^ (k + 1)) := by
        simpa only [Nat.add_sub_cancel, ← pow_succ'] using
          (Asymptotics.isBigO_refl (fun m : ℕ ↦ (m : ℝ)) atTop).mul ih
      have hterm₂ := (isBigO_hilbertRank_pow (d := k + 1) (volC := 1)
        (rk := fun m ↦ Nat.choose (m + (k + 1)) (k + 1)) ih).const_mul_left ((k + 2 : ℕ) : ℝ)
      refine ((hterm₁.add hterm₂).const_mul_left (((k + 2 : ℕ) : ℝ)⁻¹)).congr' ?_
        (Eventually.of_forall fun _ ↦ by simp only [Nat.add_sub_cancel])
      filter_upwards with m
      have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
      have hfac_succ : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (k + 1)
      have hch_eq : (Nat.choose (m + (k + 2)) (k + 2) : ℝ) = (((k + 2 : ℕ) : ℝ)⁻¹) *
          (((m : ℝ) + ((k + 2 : ℕ) : ℝ)) * (Nat.choose (m + (k + 1)) (k + 1) : ℝ)) := by
        rw [← hid m, inv_mul_cancel_left₀ hk2_ne]
      rw [hch_eq, hfac_succ]
      field_simp [hk2_ne, hfac_ne]
      ring

/-- Shifted binomial expansion `(Nat.choose (m + d) (d + 1) : ℝ) - m^{d+1}/(d+1)! = O(m^d)`. -/
theorem choose_coord_sum_sub_leading_isBigO (d : ℕ) :
    (fun m : ℕ ↦ (Nat.choose (m + d) (d + 1) : ℝ) -
      1 / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1)) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d) := by
  have hmul_id : ∀ m : ℕ, ((d + 1 : ℕ) : ℝ) * (Nat.choose (m + d) (d + 1) : ℝ) =
      (m : ℝ) * (Nat.choose (m + d) d : ℝ) := fun m ↦ by
    have hsr := Nat.choose_succ_right_eq (m + d) d
    rw [Nat.add_sub_cancel] at hsr
    exact_mod_cast (by linarith : (d + 1) * Nat.choose (m + d) (d + 1) = m * Nat.choose (m + d) d)
  cases d with
  | zero =>
    simp only [add_zero, zero_add, Nat.choose_one_right, Nat.factorial_one, Nat.cast_one,
      div_one, pow_one, one_mul, sub_self, pow_zero]
    exact Asymptotics.isBigO_zero _ _
  | succ k =>
    have hbase := choose_add_sub_leading_isBigO (k + 1)
    simp only [Nat.add_sub_cancel] at hbase
    have hprod : (fun m : ℕ ↦ (m : ℝ) * ((Nat.choose (m + (k + 1)) (k + 1) : ℝ) -
        1 / ((k + 1).factorial : ℝ) * (m : ℝ) ^ (k + 1))) =O[atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (k + 1)) := by
      simpa only [← pow_succ'] using
        (Asymptotics.isBigO_refl (fun m : ℕ ↦ (m : ℝ)) atTop).mul hbase
    refine (hprod.const_mul_left (((k + 2 : ℕ) : ℝ)⁻¹)).congr' ?_ EventuallyEq.rfl
    filter_upwards with m
    have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hfac_succ : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    have hch_eq : (Nat.choose (m + (k + 1)) (k + 2) : ℝ) =
        (((k + 2 : ℕ) : ℝ)⁻¹) * ((m : ℝ) * (Nat.choose (m + (k + 1)) (k + 1) : ℝ)) := by
      rw [← hmul_id m, inv_mul_cancel_left₀ hk2_ne]
    rw [hch_eq, hfac_succ]
    field_simp [hk2_ne, hfac_ne]
    ring

/-- Projective section rank `m ↦ nF * (m + d).choose d` satisfies `IsHilbertRankAsymptotic d nF`. -/
theorem isHilbertRankAsymptotic_mul_choose (nF d : ℕ) :
    IsHilbertRankAsymptotic d (nF : ℝ) (fun m ↦ nF * Nat.choose (m + d) d) := by
  rw [isHilbertRankAsymptotic_iff]
  refine ((choose_add_sub_leading_isBigO d).const_mul_left (nF : ℝ)).congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  push_cast
  ring

end HilbertRankAndMonomials

/-! ### Part 3: Gillet–Soulé and Bismut–Vasserot Arithmetic Hilbert–Samuel Asymptotics -/

section ArithmeticHilbertSamuel

/-- **Gillet–Soulé and Bismut–Vasserot arithmetic Hilbert–Samuel asymptotic**:
`χ(m) = (volArith / (d + 1)!) * m^{d+1} + O(m^d * log m)` as `m → ∞`. -/
def IsArithmeticHilbertSamuel (d : ℕ) (volArith : ℝ) (χ : ℕ → ℝ) : Prop :=
  (fun m : ℕ ↦ χ m - volArith / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1)) =O[atTop]
    (fun m : ℕ ↦ (m : ℝ) ^ d * log (m : ℝ))

/-- Definitional characterization of `IsArithmeticHilbertSamuel`. -/
@[scoped simp]
theorem isArithmeticHilbertSamuel_iff (d : ℕ) (volArith : ℝ) (χ : ℕ → ℝ) :
    IsArithmeticHilbertSamuel d volArith χ ↔
      (fun m : ℕ ↦ χ m - volArith / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1)) =O[atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ d * log (m : ℝ)) := Iff.rfl

private lemma isBigO_pow_pow_mul_log (d : ℕ) :
    (fun m : ℕ ↦ (m : ℝ) ^ d) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d * log (m : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(log 3)⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  have hlog_le : log 3 ≤ log (m : ℝ) := log_le_log (by norm_num) hm3
  have hp_nonneg : 0 ≤ (m : ℝ) ^ d := pow_nonneg (by positivity) d
  rw [Real.norm_of_nonneg hp_nonneg,
    Real.norm_of_nonneg (mul_nonneg hp_nonneg (lt_of_lt_of_le hlog3 hlog_le).le)]
  calc
    (m : ℝ) ^ d = (m : ℝ) ^ d * 1 := (mul_one _).symm
    _ ≤ (m : ℝ) ^ d * (log (m : ℝ) / log 3) :=
        mul_le_mul_of_nonneg_left ((one_le_div hlog3).mpr hlog_le) hp_nonneg
    _ = (log 3)⁻¹ * ((m : ℝ) ^ d * log (m : ℝ)) := by ring

private lemma isBigO_log_succ_log :
    (fun m : ℕ ↦ log ((m : ℝ) + 1)) =O[atTop] (fun m : ℕ ↦ log (m : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.norm_of_nonneg (log_nonneg (by linarith)),
    Real.norm_of_nonneg (log_nonneg (by linarith)), ← log_rpow (by linarith : (0 : ℝ) < m),
    Real.rpow_ofNat (m : ℝ) 2]
  exact log_le_log (by linarith) (by nlinarith)

/-- Invariance of `IsArithmeticHilbertSamuel` under perturbations of size `O(m^d * log m)`. -/
theorem isArithmeticHilbertSamuel_of_sub_isBigO {d : ℕ} {volArith : ℝ} {χ₁ χ₂ : ℕ → ℝ}
    (hχ₁ : IsArithmeticHilbertSamuel d volArith χ₁)
    (hdiff : (fun m : ℕ ↦ χ₂ m - χ₁ m) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d * log (m : ℝ))) :
    IsArithmeticHilbertSamuel d volArith χ₂ := by
  rw [isArithmeticHilbertSamuel_iff] at hχ₁ ⊢
  exact (hdiff.add hχ₁).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- **Bismut–Vasserot / Gromov–Bernstein–Markov $L^2$-to-$\sup$ norm-distortion theorem**. -/
theorem isArithmeticHilbertSamuel_of_gromovBernsteinMarkov
    {d : ℕ} {volArith volC C₀ κ : ℝ} {rk : ℕ → ℕ} {χ₁ χ₂ : ℕ → ℝ}
    (hχ₁ : IsArithmeticHilbertSamuel d volArith χ₁)
    (hrk : IsHilbertRankAsymptotic d volC rk)
    (hdist : ∀ᶠ m : ℕ in atTop,
      |χ₂ m - χ₁ m| ≤ (rk m : ℝ) * (|C₀| + |κ| * log ((m : ℝ) + 1))) :
    IsArithmeticHilbertSamuel d volArith χ₂ := by
  have hconst : (fun _ : ℕ ↦ |C₀|) =O[atTop] (fun m : ℕ ↦ log (m : ℝ)) := by
    simpa using (isBigO_pow_pow_mul_log 0).const_mul_left |C₀|
  have hprod := (isBigO_hilbertRank_pow hrk).mul
    (hconst.add (isBigO_log_succ_log.const_mul_left |κ|))
  refine isArithmeticHilbertSamuel_of_sub_isBigO hχ₁ (Asymptotics.IsBigO.trans ?_ hprod)
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hdist] with m hm
  have hnonneg : 0 ≤ (rk m : ℝ) * (|C₀| + |κ| * log ((m : ℝ) + 1)) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _)
      (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))))
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg hnonneg, one_mul]

/-- **Constant-metric rescaling compatibility with `IsArithmeticChowRing`**: rescaling `Λ m` by
`m * c` shifts the Gillet–Soulé leading coefficient to `arithVol ... (L + constMetric ... c)`. -/
theorem isArithmeticHilbertSamuel_rescaled_constMetric
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {d : ℕ} (hd : 1 ≤ d)
    {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed]
    (L : R) (c : ℝ)
    {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℝ (E m)]
    [∀ m, FiniteDimensional ℝ (E m)] [∀ m, MeasurableSpace (E m)] [∀ m, BorelSpace (E m)]
    (μ : ∀ m, Measure (E m)) [∀ m, (μ m).IsAddHaarMeasure]
    (Λ : ∀ m, Submodule ℤ (E m)) [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    (hrk : IsHilbertRankAsymptotic d (complexVol chern complexInt (d + 1) L)
      (fun m ↦ latticeRank (E m)))
    (hGS : IsArithmeticHilbertSamuel d (arithVol arithDeg (d + 1) L)
      (fun m ↦ covolumeEulerChar (Λ m) (μ m))) :
    IsArithmeticHilbertSamuel d
      (arithVol arithDeg (d + 1) (L + constMetric pureArchClosed c))
      (fun m ↦ covolumeEulerChar (rescaledSectionLattice ((m : ℝ) * c) (Λ m)) (μ m)) := by
  rw [isArithmeticHilbertSamuel_iff] at hGS ⊢
  rw [arithVol_add_constMetric (dim := d + 1) (pureArchClosed := pureArchClosed)
    (Nat.succ_pos d) L c]
  have hm_lin : (fun m : ℕ ↦ (m : ℝ) * c) =O[atTop] (fun m : ℕ ↦ (m : ℝ)) := by
    simpa [mul_comm] using Asymptotics.isBigO_const_mul_self c (fun m : ℕ ↦ (m : ℝ)) atTop
  have hrk_pow :
      (fun m : ℕ ↦ ((m : ℝ) * c) * ((latticeRank (E m) : ℝ) -
        complexVol chern complexInt (d + 1) L / (d.factorial : ℝ) * (m : ℝ) ^ d)) =O[atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ d) := by
    refine (hm_lin.mul hrk).congr' EventuallyEq.rfl ?_
    filter_upwards with m
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  refine (hGS.add (hrk_pow.trans (isBigO_pow_pow_mul_log d))).congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  rw [covolumeEulerChar_rescaledSectionLattice (μ m) ((m : ℝ) * c) (Λ m)]
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_succ : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ d
  rw [hfac_succ, pow_succ]
  field_simp [hfac_ne, hd1_ne]
  ring

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun m : ℕ ↦ log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- **Normalized arithmetic volume limit**: `(d + 1)! * χ(m) / m^{d+1} → volArith` as `m → ∞`. -/
theorem tendsto_normalized_arithmeticEulerChar {d : ℕ} {volArith : ℝ} {χ : ℕ → ℝ}
    (hGS : IsArithmeticHilbertSamuel d volArith χ) :
    Tendsto (fun m : ℕ ↦ ((d + 1).factorial : ℝ) * χ m / (m : ℝ) ^ (d + 1)) atTop
      (𝓝 volArith) := by
  obtain ⟨C, _, hC⟩ := hGS.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hzero : Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) * C * (log (m : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_log_div_self_atTop.const_mul (((d + 1).factorial : ℝ) * C)
  have hdiff : Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) * χ m / (m : ℝ) ^ (d + 1) - volArith) atTop
        (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [hC, eventually_ge_atTop 2] with m hm hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos hm_pos (d + 1)
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (d + 1).factorial_pos
    have hrewrite :
        ((d + 1).factorial : ℝ) * χ m / (m : ℝ) ^ (d + 1) - volArith =
          ((d + 1).factorial : ℝ) *
            (χ m - volArith / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1)) /
              (m : ℝ) ^ (d + 1) := by
      field_simp [hpow_pos.ne', hfac_pos.ne']
    rw [hrewrite, norm_div, norm_mul, Real.norm_of_nonneg hfac_pos.le,
      Real.norm_of_nonneg hpow_pos.le]
    have hnorm_le :
        ‖χ m - volArith / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1)‖ ≤
          C * ((m : ℝ) ^ d * log (m : ℝ)) := by
      simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hm_pos.le d) hlog_nonneg)] using hm
    calc
      ((d + 1).factorial : ℝ) *
          ‖χ m - volArith / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1)‖ / (m : ℝ) ^ (d + 1)
        ≤ ((d + 1).factorial : ℝ) * (C * ((m : ℝ) ^ d * log (m : ℝ))) /
            ((m : ℝ) ^ d * (m : ℝ)) := by
          rw [← pow_succ]
          gcongr
      _ = ((d + 1).factorial : ℝ) * C * (log (m : ℝ) / (m : ℝ)) := by
          have hpd : (m : ℝ) ^ d ≠ 0 := (pow_pos hm_pos d).ne'
          field_simp [hpd, hm_pos.ne']
  simpa using hdiff.add_const volArith

/-- Uniqueness of the leading arithmetic self-intersection coefficient `volArith`. -/
theorem arithVol_unique_of_isArithmeticHilbertSamuel {d : ℕ} {v₁ v₂ : ℝ} {χ : ℕ → ℝ}
    (h₁ : IsArithmeticHilbertSamuel d v₁ χ) (h₂ : IsArithmeticHilbertSamuel d v₂ χ) :
    v₁ = v₂ :=
  tendsto_nhds_unique (tendsto_normalized_arithmeticEulerChar h₁)
    (tendsto_normalized_arithmeticEulerChar h₂)

/-- **Asymptotic slope limit**: `χ m / (m * rk m) → volArith / ((d + 1) * volC)` as `m → ∞`. -/
theorem tendsto_eulerChar_div_mul_rank {d : ℕ} {volArith volC : ℝ} (hvolC : 0 < volC)
    {rk : ℕ → ℕ} {χ : ℕ → ℝ}
    (hrk : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (rk m : ℝ) / (m : ℝ) ^ d) atTop (𝓝 volC))
    (hGS : IsArithmeticHilbertSamuel d volArith χ) :
    Tendsto (fun m : ℕ ↦ χ m / ((m : ℝ) * (rk m : ℝ))) atTop
      (𝓝 (volArith / (((d + 1 : ℕ) : ℝ) * volC))) := by
  have hnum := tendsto_normalized_arithmeticEulerChar hGS
  have hden := hrk.const_mul ((d + 1 : ℕ) : ℝ)
  have hden_ne : ((d + 1 : ℕ) : ℝ) * volC ≠ 0 := mul_ne_zero (by positivity) hvolC.ne'
  have hrk_ev_pos : ∀ᶠ m in atTop, 0 < (rk m : ℝ) := by
    filter_upwards [(tendsto_order.mp hrk).1 (volC / 2) (half_lt_self hvolC),
      eventually_ge_atTop 1] with m hm hm1
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (by exact_mod_cast hm1) d
    exact pos_of_mul_pos_right
      ((div_pos_iff_of_pos_right hpow_pos).mp (lt_trans (half_pos hvolC) hm))
      (Nat.cast_pos.mpr d.factorial_pos).le
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [hrk_ev_pos, eventually_ge_atTop 1] with m hrk_pos hm1
  dsimp only [Pi.div_apply]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hpd_ne : (m : ℝ) ^ d ≠ 0 := pow_ne_zero d hm_ne
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_succ : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ d
  rw [hfac_succ, pow_succ']
  field_simp [hm_ne, hpd_ne, hfac_ne, hd1_ne, hrk_pos.ne']

/-- Eventual strict positivity of `χ m` whenever `0 < volArith`. -/
theorem eventually_eulerChar_pos_of_arithVol_pos {d : ℕ} {volArith : ℝ} (hpos : 0 < volArith)
    {χ : ℕ → ℝ} (hGS : IsArithmeticHilbertSamuel d volArith χ) :
    ∀ᶠ m in atTop, 0 < χ m := by
  filter_upwards [(tendsto_order.mp (tendsto_normalized_arithmeticEulerChar hGS)).1
    (volArith / 2) (half_lt_self hpos), eventually_ge_atTop 1] with m hm hm1
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (by exact_mod_cast hm1) (d + 1)
  exact pos_of_mul_pos_right
    ((div_pos_iff_of_pos_right hpow_pos).mp (lt_trans (half_pos hpos) hm))
    (Nat.cast_pos.mpr (d + 1).factorial_pos).le

/-- **Gillet–Soulé + Minkowski small-section existence**: for every
`ε < volArith / ((d + 1) * volC)` and sufficiently large `m`, `Λ m` contains a nonzero section of
norm `< exp (-ε * m)`. -/
theorem eventually_exists_exp_small_section_of_arithVol_pos
    {d : ℕ} {volArith volC ε : ℝ} (hvolC : 0 < volC)
    (hε : ε < volArith / (((d + 1 : ℕ) : ℝ) * volC))
    {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℝ (E m)]
    [∀ m, FiniteDimensional ℝ (E m)] [∀ m, MeasurableSpace (E m)] [∀ m, BorelSpace (E m)]
    (μ : ∀ m, Measure (E m)) [∀ m, (μ m).IsAddHaarMeasure]
    (Λ : ∀ m, Submodule ℤ (E m)) [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    (hrk : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (latticeRank (E m) : ℝ) / (m : ℝ) ^ d)
      atTop (𝓝 volC))
    (hGS : IsArithmeticHilbertSamuel d volArith
      (fun m ↦ minkowskiEulerChar (Λ m) (μ m))) :
    ∀ᶠ m in atTop, ∃ s : E m, s ∈ Λ m ∧ s ≠ 0 ∧ ‖s‖ < exp (-ε * (m : ℝ)) := by
  have hev_slope := (tendsto_order.mp (tendsto_eulerChar_div_mul_rank hvolC hrk hGS)).1 ε hε
  have hev_rk : ∀ᶠ m in atTop, 0 < (latticeRank (E m) : ℝ) := by
    filter_upwards [(tendsto_order.mp hrk).1 (volC / 2) (half_lt_self hvolC),
      eventually_ge_atTop 1] with m hm hm1
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (by exact_mod_cast hm1) d
    exact pos_of_mul_pos_right
      ((div_pos_iff_of_pos_right hpow_pos).mp (lt_trans (half_pos hvolC) hm))
      (Nat.cast_pos.mpr d.factorial_pos).le
  filter_upwards [hev_slope, hev_rk, eventually_ge_atTop 1] with m hm hrk_pos hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hgt : ε * ((m : ℝ) * (latticeRank (E m) : ℝ)) < minkowskiEulerChar (Λ m) (μ m) :=
    (lt_div_iff₀ (mul_pos hm_pos hrk_pos)).mp hm
  refine exists_ne_zero_mem_of_lt_minkowskiEulerChar (Λ m) (μ m) (exp_pos (-ε * (m : ℝ))) ?_
  rw [log_exp]
  linarith

end ArithmeticHilbertSamuel

/-! ### Part 4: Projective Space Realization over General `[NumberField F]` and Sharpness -/

section ProjectiveRealizationAndSharpness

/-- Homogeneous degree-`m` multi-indices in `d + 1` projective coordinates $X_0, \dots, X_d$. -/
abbrev MonomialIdx (d m : ℕ) : Type :=
  {α : Fin (d + 1) → ℕ // α ∈ Finset.Nat.antidiagonalTuple (d + 1) m}

/-- Cardinality of `MonomialIdx d m` equals `Nat.choose (m + d) d`. -/
@[scoped simp]
theorem card_monomialIdx (d m : ℕ) :
    Fintype.card (MonomialIdx d m) = Nat.choose (m + d) d := by
  rw [Fintype.card_coe, card_antidiagonalTuple_eq_choose]

/-- Logarithmic toric metric weight $\sum_{j=0}^d \alpha_j w_j$ of `α : MonomialIdx d m`. -/
def monomialWeight {d m : ℕ} (w : Fin (d + 1) → ℝ) (α : MonomialIdx d m) : ℝ :=
  ∑ j : Fin (d + 1), (α.1 j : ℝ) * w j

/-- Definitional unfolding of `monomialWeight`. -/
@[scoped simp]
theorem monomialWeight_def {d m : ℕ} (w : Fin (d + 1) → ℝ) (α : MonomialIdx d m) :
    monomialWeight w α = ∑ j : Fin (d + 1), (α.1 j : ℝ) * w j := rfl

/-- Sum of `monomialWeight w α` on `MonomialIdx d m` equals `(∑ j, w j) * (m + d).choose (d+1)`. -/
theorem sum_monomialWeight (d m : ℕ) (w : Fin (d + 1) → ℝ) :
    (∑ α : MonomialIdx d m, monomialWeight w α) =
      (∑ j : Fin (d + 1), w j) * (Nat.choose (m + d) (d + 1) : ℝ) := by
  simp only [monomialWeight_def]
  rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple (d + 1) m)
    (fun α ↦ ∑ j : Fin (d + 1), (α j : ℝ) * w j), Finset.sum_comm]
  have hcoord : ∀ j : Fin (d + 1),
      (∑ x ∈ Finset.Nat.antidiagonalTuple (d + 1) m, (x j : ℝ) * w j) =
        w j * (Nat.choose (m + d) (d + 1) : ℝ) := fun j ↦ by
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_antidiagonalTuple_coord_eq_choose, mul_comm]
  simp only [hcoord, ← Finset.sum_mul]

/-- The field extension degree $[F : \mathbb{Q}]$. -/
noncomputable def numberFieldRank (F : Type*) [Field F] [Algebra ℚ F] : ℕ :=
  Module.finrank ℚ F

/-- `numberFieldRank ℚ` equals `1`. -/
@[scoped simp]
theorem numberFieldRank_rat : numberFieldRank ℚ = 1 := Module.finrank_self ℚ

/-- Canonical bijection between `mixedEmbedding.index F` and `Fin (numberFieldRank F)`. -/
noncomputable def numberFieldIndexEquiv (F : Type*) [Field F] [NumberField F] :
    mixedEmbedding.index F ≃ Fin (numberFieldRank F) := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F), mixedEmbedding.finrank,
    Fintype.card_fin]
  rfl

/-- Bijection between `ChooseBasisIndex ℤ (𝓞 F)` and `Fin (numberFieldRank F)`. -/
noncomputable def integerBasisFinEquiv (F : Type*) [Field F] [NumberField F] :
    Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin (numberFieldRank F) := by
  refine Fintype.equivOfCardEq ?_
  rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank,
    Fintype.card_fin]
  rfl

/-- Canonical real coordinate representation `F →ₗ[ℚ] (Fin (numberFieldRank F) → ℝ)` via
`mixedEmbedding.stdBasis F`. -/
noncomputable def numberFieldCoord (F : Type*) [Field F] [NumberField F] :
    F →ₗ[ℚ] (Fin (numberFieldRank F) → ℝ) :=
  (((mixedEmbedding.stdBasis F).reindex
      (numberFieldIndexEquiv F)).equivFun.toLinearMap.restrictScalars ℚ).comp
    (mixedEmbedding F).toRatAlgHom.toLinearMap

/-- Coordinatewise evaluation of `numberFieldCoord F`. -/
@[scoped simp]
theorem numberFieldCoord_apply (F : Type*) [Field F] [NumberField F]
    (x : F) (k : Fin (numberFieldRank F)) :
    numberFieldCoord F x k =
      (mixedEmbedding.stdBasis F).repr (mixedEmbedding F x) ((numberFieldIndexEquiv F).symm k) := by
  simp [numberFieldCoord]

/-- `numberFieldCoord F` is injective for every number field `F`. -/
theorem numberFieldCoord_injective (F : Type*) [Field F] [NumberField F] :
    Function.Injective (numberFieldCoord F) := by
  intro x y hxy
  apply mixedEmbedding_injective F
  apply (mixedEmbedding.stdBasis F).repr.injective
  ext idx
  simpa [numberFieldCoord_apply] using congrFun hxy (numberFieldIndexEquiv F idx)

/-- Canonical `ℝ`-basis of `Fin (numberFieldRank F) → ℝ` spanning the Minkowski image of `𝓞 F`. -/
noncomputable def integerCoordBasis (F : Type*) [Field F] [NumberField F] :
    Basis (Fin (numberFieldRank F)) ℝ (Fin (numberFieldRank F) → ℝ) :=
  ((mixedEmbedding.latticeBasis F).reindex (integerBasisFinEquiv F)).map
    (((mixedEmbedding.stdBasis F).reindex (numberFieldIndexEquiv F)).equivFun)

/-- Full `ℤ`-lattice in `Fin (numberFieldRank F) → ℝ` realizing $\mathcal{O}_F$. -/
noncomputable abbrev integerCoordLattice (F : Type*) [Field F] [NumberField F] :
    Submodule ℤ (Fin (numberFieldRank F) → ℝ) :=
  Submodule.span ℤ (Set.range (integerCoordBasis F))

/-- Elements of `integerCoordLattice F` are `numberFieldCoord F (x : F)` for `x : 𝓞 F`. -/
theorem mem_integerCoordLattice_iff (F : Type*) [Field F] [NumberField F]
    (v : Fin (numberFieldRank F) → ℝ) :
    v ∈ integerCoordLattice F ↔ ∃ x : 𝓞 F, numberFieldCoord F (x : F) = v := by
  let e : mixedEmbedding.mixedSpace F ≃ₗ[ℝ] (Fin (numberFieldRank F) → ℝ) :=
    ((mixedEmbedding.stdBasis F).reindex (numberFieldIndexEquiv F)).equivFun
  have hrng : Set.range (integerCoordBasis F) =
      (e.toLinearMap.restrictScalars ℤ) '' Set.range (mixedEmbedding.latticeBasis F) := by
    ext z
    simp only [integerCoordBasis, Basis.map_apply, Basis.reindex_apply, Set.mem_range,
      Set.mem_image, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨(integerBasisFinEquiv F).symm i, rfl⟩, hi⟩,
      fun ⟨_, ⟨j, rfl⟩, hz⟩ ↦ ⟨integerBasisFinEquiv F j, by
        rw [Equiv.symm_apply_apply]
        exact hz⟩⟩
  change v ∈ Submodule.span ℤ (Set.range (integerCoordBasis F)) ↔ _
  rw [hrng, ← Submodule.map_span, mixedEmbedding.span_latticeBasis, Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, funext fun k ↦ ?_⟩
    simp only [numberFieldCoord_apply, e, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Basis.equivFun_apply, Basis.repr_reindex_apply]
    rfl
  · rintro ⟨x, rfl⟩
    refine ⟨mixedEmbedding F (x : F), ⟨x, rfl⟩, funext fun k ↦ ?_⟩
    simp only [numberFieldCoord_apply, e, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Basis.equivFun_apply, Basis.repr_reindex_apply]

/-- Coordinatewise `ℝ`-basis for $H^0(\mathbb{P}^d_{\mathcal{O}_F}, m\overline{\mathcal{L}}_w)$
over an arbitrary number field `F` and relative dimension `d`. -/
noncomputable def projectiveSectionBasis (F : Type*) [Field F] [NumberField F]
    (d : ℕ) (w : Fin (d + 1) → ℝ) (m : ℕ) :
    Basis (Fin (numberFieldRank F) × MonomialIdx d m) ℝ
      (Fin (numberFieldRank F) × MonomialIdx d m → ℝ) :=
  ((Pi.basis fun α : MonomialIdx d m ↦
      (integerCoordBasis F).map
        (expNegScaleEquiv (Fin (numberFieldRank F) → ℝ)
          (monomialWeight w α)).toLinearEquiv).reindex
    { toFun := fun s ↦ (s.2, s.1)
      invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }).map
    { toFun := fun g p ↦ g p.2 p.1
      invFun := fun f α k ↦ f (k, α)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Evaluation of `projectiveSectionBasis F d w m` on `(i, α)` at coordinate `(k, β)`. -/
@[scoped simp]
theorem projectiveSectionBasis_apply (F : Type*) [Field F] [NumberField F]
    (d : ℕ) (w : Fin (d + 1) → ℝ) (m : ℕ)
    (i k : Fin (numberFieldRank F)) (α β : MonomialIdx d m) :
    projectiveSectionBasis F d w m (i, α) (k, β) =
      if β = α then exp (-monomialWeight w α) * integerCoordBasis F i k else 0 := by
  simp [projectiveSectionBasis, Pi.basis_apply, Pi.single_apply, expNegScaleEquiv_apply]
  split_ifs
  · rfl
  · rfl

/-- Global section `ℤ`-lattice $H^0(\mathbb{P}^d_{\mathcal{O}_F}, m\overline{\mathcal{L}}_w)$. -/
noncomputable abbrev projectiveSectionLattice (F : Type*) [Field F] [NumberField F]
    (d : ℕ) (w : Fin (d + 1) → ℝ) (m : ℕ) :
    Submodule ℤ (Fin (numberFieldRank F) × MonomialIdx d m → ℝ) :=
  Submodule.span ℤ (Set.range (projectiveSectionBasis F d w m))

/-- Real ambient rank of `Fin (numberFieldRank F) × MonomialIdx d m → ℝ`. -/
theorem latticeRank_projectiveSectionSpace (F : Type*) [Field F] [NumberField F] (d m : ℕ) :
    latticeRank (Fin (numberFieldRank F) × MonomialIdx d m → ℝ) =
      numberFieldRank F * Nat.choose (m + d) d := by
  rw [latticeRank_pi_real, Fintype.card_prod, Fintype.card_fin, card_monomialIdx]

/-- Closed-form covolume arithmetic Euler characteristic of `projectiveSectionLattice F d w m`. -/
theorem covolumeEulerChar_projectiveSectionLattice (F : Type*) [Field F] [NumberField F]
    (d : ℕ) (w : Fin (d + 1) → ℝ) (m : ℕ) :
    covolumeEulerChar (projectiveSectionLattice F d w m) volume =
      (numberFieldRank F : ℝ) * (∑ j : Fin (d + 1), w j) *
          (Nat.choose (m + d) (d + 1) : ℝ) +
        (Nat.choose (m + d) d : ℝ) * covolumeEulerChar (integerCoordLattice F) volume := by
  have hcov_sec : ZLattice.covolume (projectiveSectionLattice F d w m) volume =
      |(Matrix.of (projectiveSectionBasis F d w m)).det| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain (projectiveSectionBasis F d w m) volume),
      ZSpan.volume_real_fundamentalDomain]
  have hcov_F : ZLattice.covolume (integerCoordLattice F) volume =
      |(Matrix.of (integerCoordBasis F)).det| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain (integerCoordBasis F) volume),
      ZSpan.volume_real_fundamentalDomain]
  have hmat_eq : Matrix.of (projectiveSectionBasis F d w m) =
      Matrix.blockDiagonal (fun α : MonomialIdx d m ↦
        exp (-monomialWeight w α) • Matrix.of (integerCoordBasis F)) := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [Matrix.of_apply, projectiveSectionBasis_apply, Matrix.blockDiagonal_apply,
      Matrix.smul_apply, smul_eq_mul, eq_comm]
  have hfactor : ∀ α : MonomialIdx d m,
      |(exp (-monomialWeight w α) • Matrix.of (integerCoordBasis F)).det| =
        exp (-monomialWeight w α * (numberFieldRank F : ℝ)) *
          ZLattice.covolume (integerCoordLattice F) volume := fun α ↦ by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (exp_pos _),
      ← exp_nat_mul, ← hcov_F]
    congr 2
    ring
  have hprod_pos : ∀ α : MonomialIdx d m,
      0 < exp (-monomialWeight w α * (numberFieldRank F : ℝ)) *
        ZLattice.covolume (integerCoordLattice F) volume :=
    fun α ↦ mul_pos (exp_pos _) (ZLattice.covolume_pos (integerCoordLattice F) volume)
  have hcov_prod : ZLattice.covolume (projectiveSectionLattice F d w m) volume =
      ∏ α : MonomialIdx d m,
        (exp (-monomialWeight w α * (numberFieldRank F : ℝ)) *
          ZLattice.covolume (integerCoordLattice F) volume) := by
    rw [hcov_sec, hmat_eq, Matrix.det_blockDiagonal, Finset.abs_prod]
    exact Finset.prod_congr rfl fun α _ ↦ hfactor α
  rw [covolumeEulerChar_def, hcov_prod, log_prod (fun α _ ↦ (hprod_pos α).ne')]
  have hterm : ∀ α : MonomialIdx d m,
      log (exp (-monomialWeight w α * (numberFieldRank F : ℝ)) *
          ZLattice.covolume (integerCoordLattice F) volume) =
        -monomialWeight w α * (numberFieldRank F : ℝ) -
          covolumeEulerChar (integerCoordLattice F) volume := fun α ↦ by
    rw [log_mul (exp_pos _).ne' (ZLattice.covolume_pos (integerCoordLattice F) volume).ne',
      log_exp, covolumeEulerChar_def]
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_monomialIdx,
    nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_monomialWeight]
  ring

/-- **Gillet–Soulé arithmetic Hilbert–Samuel theorem for $\mathbb{P}^d_{\mathcal{O}_F}$**. -/
theorem isArithmeticHilbertSamuel_projectiveSectionLattice (F : Type*) [Field F] [NumberField F]
    (d : ℕ) (w : Fin (d + 1) → ℝ) :
    IsArithmeticHilbertSamuel d
      ((numberFieldRank F : ℝ) * ∑ j : Fin (d + 1), w j)
      (fun m ↦ covolumeEulerChar (projectiveSectionLattice F d w m) volume) := by
  rw [isArithmeticHilbertSamuel_iff]
  let W : ℝ := (numberFieldRank F : ℝ) * ∑ j : Fin (d + 1), w j
  let cF : ℝ := covolumeEulerChar (integerCoordLattice F) volume
  have h₁ := (choose_coord_sum_sub_leading_isBigO d).const_mul_left W
  have h₂ : (fun m : ℕ ↦ (Nat.choose (m + d) d : ℝ) * cF) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d) := by
    simpa [mul_comm] using (isBigO_hilbertRank_pow (d := d) (volC := 1)
      (rk := fun m ↦ Nat.choose (m + d) d) (choose_add_sub_leading_isBigO d)).const_mul_left cF
  refine ((h₁.add h₂).trans (isBigO_pow_pow_mul_log d)).congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  rw [covolumeEulerChar_projectiveSectionLattice F d w m]
  dsimp only [W, cF]
  ring

/-- Compatibility of `projectiveSectionLattice F d w` with `ProjectiveArithChowRing (d + 1)`. -/
theorem isArithmeticHilbertSamuel_projectiveChow (F : Type*) [Field F] [NumberField F]
    (d : ℕ) (w : Fin (d + 1) → ℝ) :
    IsArithmeticHilbertSamuel d
      (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (projectiveHyperplaneClass (d + 1)
          ((numberFieldRank F : ℝ) * (∑ j : Fin (d + 1), w j) / ((d + 1 : ℕ) : ℝ))))
      (fun m ↦ covolumeEulerChar (projectiveSectionLattice F d w m) volume) := by
  have hd1_pos : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [arithVol_projectiveHyperplaneClass (Nat.succ_pos d) 0, mul_div_cancel₀ _ hd1_pos]
  exact isArithmeticHilbertSamuel_projectiveSectionLattice F d w

/-- Over `ℚ`, `numberFieldCoord ℚ q` is the constant vector `fun _ ↦ (q : ℝ)`. -/
theorem numberFieldCoord_rat_apply (q : ℚ) (k : Fin (numberFieldRank ℚ)) :
    numberFieldCoord ℚ q k = (q : ℝ) := by
  have h1 : numberFieldCoord ℚ 1 k = 1 := by
    rw [numberFieldCoord_apply]
    rcases (numberFieldIndexEquiv ℚ).symm k with w | ⟨w, _⟩
    · rw [mixedEmbedding.stdBasis_apply_isReal, map_one]
      rfl
    · exfalso
      classical
      have hrk := InfinitePlace.card_add_two_mul_card_eq_rank (K := ℚ)
      rw [Module.finrank_self] at hrk
      have hpos : 0 < InfinitePlace.nrComplexPlaces ℚ := Fintype.card_pos_iff.mpr ⟨w⟩
      omega
  simpa [Rat.smul_def, h1] using congrFun ((numberFieldCoord ℚ).map_smul q 1) k

/-- Over `ℚ`, `covolumeEulerChar (integerCoordLattice ℚ) volume = 0`. -/
theorem covolumeEulerChar_integerCoordLattice_rat :
    covolumeEulerChar (integerCoordLattice ℚ) volume = 0 := by
  have heq : integerCoordLattice ℚ =
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (numberFieldRank ℚ)))) := by
    ext v
    rw [mem_integerCoordLattice_iff, Basis.mem_span_iff_repr_mem]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp x.2
      refine fun k ↦ ⟨n, ?_⟩
      have hnx : (x : ℚ) = (n : ℚ) := by exact_mod_cast hn.symm
      change (n : ℝ) = numberFieldCoord ℚ (x : ℚ) k
      rw [hnx, numberFieldCoord_rat_apply, Rat.cast_intCast]
    · intro hv
      let k₀ : Fin (numberFieldRank ℚ) := ⟨0, by simp [numberFieldRank_rat]⟩
      obtain ⟨n, hn⟩ := hv k₀
      refine ⟨algebraMap ℤ (𝓞 ℚ) n, funext fun k ↦ ?_⟩
      have hk_lt : k.1 < 1 := k.2.trans_eq numberFieldRank_rat
      have hk0 : k₀.1 = 0 := rfl
      have hk : k = k₀ := Fin.ext (by omega)
      subst hk
      have hcast : ((algebraMap ℤ (𝓞 ℚ) n : 𝓞 ℚ) : ℚ) = (n : ℚ) := rfl
      rw [hcast, numberFieldCoord_rat_apply, Rat.cast_intCast]
      simpa using hn
  rw [covolumeEulerChar_def, heq,
    ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin (numberFieldRank ℚ))) volume),
    ZSpan.volume_real_fundamentalDomain]
  have hone : Matrix.of (Pi.basisFun ℝ (Fin (numberFieldRank ℚ))) = 1 := by
    ext i j
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [hone, Matrix.det_one, abs_one, log_one, neg_zero]

/-- Over `ℚ`, every entry of `integerCoordBasis ℚ` has absolute value `1`. -/
theorem abs_integerCoordBasis_rat_apply (i k : Fin (numberFieldRank ℚ)) :
    |integerCoordBasis ℚ i k| = 1 := by
  have hcov : |(Matrix.of (integerCoordBasis ℚ)).det| = 1 := by
    have h0 := covolumeEulerChar_integerCoordLattice_rat
    rw [covolumeEulerChar_def,
      ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZSpan.isAddFundamentalDomain (integerCoordBasis ℚ) volume),
      ZSpan.volume_real_fundamentalDomain, neg_eq_zero] at h0
    have hpos := ZLattice.covolume_pos (integerCoordLattice ℚ) volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain (integerCoordBasis ℚ) volume),
      ZSpan.volume_real_fundamentalDomain] at hpos
    have hexp := congrArg exp h0
    rwa [exp_log hpos, exp_zero] at hexp
  let e : Fin (numberFieldRank ℚ) ≃ Fin 1 := finCongr numberFieldRank_rat
  have hi : i = e.symm 0 := e.injective (Subsingleton.elim _ _)
  have hk : k = e.symm 0 := e.injective (Subsingleton.elim _ _)
  have hdet : (Matrix.of (integerCoordBasis ℚ)).det =
      integerCoordBasis ℚ (e.symm 0) (e.symm 0) := by
    rw [← Matrix.det_reindex_self e (Matrix.of (integerCoordBasis ℚ)), Matrix.det_fin_one]
    rfl
  rw [hi, hk, ← hdet, hcov]

/-- Closed `0`-binder ground realization in relative dimension `d = 2` ($\mathbb{P}^2_{\mathbb{Z}}$
with coordinate weights `![1, 1, 1]`). -/
noncomputable def projectiveThreefoldLattice (m : ℕ) :
    Submodule ℤ (Fin (numberFieldRank ℚ) × MonomialIdx 2 m → ℝ) :=
  projectiveSectionLattice ℚ 2 ![1, 1, 1] m

/-- Closed `0`-binder ground realization in relative dimension `d = 3` ($\mathbb{P}^3_{\mathbb{Z}}$
with coordinate weights `![1, 2, 1, 2]`). -/
noncomputable def projectiveFourfoldLattice (m : ℕ) :
    Submodule ℤ (Fin (numberFieldRank ℚ) × MonomialIdx 3 m → ℝ) :=
  projectiveSectionLattice ℚ 3 ![1, 2, 1, 2] m

/-- Ground verification on `projectiveThreefoldLattice` (`d = 2`, volume `3`). -/
theorem isArithmeticHilbertSamuel_projectiveThreefoldLattice :
    IsHilbertRankAsymptotic 2 1
      (fun m ↦ latticeRank (Fin (numberFieldRank ℚ) × MonomialIdx 2 m → ℝ)) ∧
      IsArithmeticHilbertSamuel 2 3
        (fun m ↦ covolumeEulerChar (projectiveThreefoldLattice m) volume) := by
  constructor
  · have hfn : (fun m ↦ latticeRank (Fin (numberFieldRank ℚ) × MonomialIdx 2 m → ℝ)) =
        (fun m ↦ 1 * Nat.choose (m + 2) 2) :=
      funext fun m ↦ by rw [latticeRank_projectiveSectionSpace, numberFieldRank_rat]
    rw [hfn]
    simpa using isHilbertRankAsymptotic_mul_choose 1 2
  · have hgs := isArithmeticHilbertSamuel_projectiveSectionLattice ℚ 2 ![1, 1, 1]
    have hsum : (numberFieldRank ℚ : ℝ) * (∑ j : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) j) = 3 := by
      rw [numberFieldRank_rat, Fin.sum_univ_three]
      norm_num
    rwa [hsum] at hgs

/-- Ground verification on `projectiveFourfoldLattice` (`d = 3`, volume `6`). -/
theorem isArithmeticHilbertSamuel_projectiveFourfoldLattice :
    IsHilbertRankAsymptotic 3 1
      (fun m ↦ latticeRank (Fin (numberFieldRank ℚ) × MonomialIdx 3 m → ℝ)) ∧
      IsArithmeticHilbertSamuel 3 6
        (fun m ↦ covolumeEulerChar (projectiveFourfoldLattice m) volume) := by
  constructor
  · have hfn : (fun m ↦ latticeRank (Fin (numberFieldRank ℚ) × MonomialIdx 3 m → ℝ)) =
        (fun m ↦ 1 * Nat.choose (m + 3) 3) :=
      funext fun m ↦ by rw [latticeRank_projectiveSectionSpace, numberFieldRank_rat]
    rw [hfn]
    simpa using isHilbertRankAsymptotic_mul_choose 1 3
  · have hgs := isArithmeticHilbertSamuel_projectiveSectionLattice ℚ 3 ![1, 2, 1, 2]
    have hsum : (numberFieldRank ℚ : ℝ) * (∑ j : Fin 4, (![1, 2, 1, 2] : Fin 4 → ℝ) j) = 6 := by
      rw [numberFieldRank_rat, Fin.sum_univ_four]
      norm_num
    rwa [hsum] at hgs

/-- Direct geometric Hilbert–Samuel rank witness on `projectiveThreefoldLattice` (`d = 2`). -/
theorem isHilbertRankAsymptotic_projectiveThreefold :
    IsHilbertRankAsymptotic 2 1
      (fun m ↦ latticeRank (Fin (numberFieldRank ℚ) × MonomialIdx 2 m → ℝ)) :=
  isArithmeticHilbertSamuel_projectiveThreefoldLattice.1

/-- Direct geometric Hilbert–Samuel rank witness on `projectiveFourfoldLattice` (`d = 3`). -/
theorem isHilbertRankAsymptotic_projectiveFourfold :
    IsHilbertRankAsymptotic 3 1
      (fun m ↦ latticeRank (Fin (numberFieldRank ℚ) × MonomialIdx 3 m → ℝ)) :=
  isArithmeticHilbertSamuel_projectiveFourfoldLattice.1

/-- Direct Gillet–Soulé covolume asymptotic witness on `projectiveThreefoldLattice` (`d = 2`). -/
theorem isArithmeticHilbertSamuel_threefoldCovolume :
    IsArithmeticHilbertSamuel 2 3
      (fun m ↦ covolumeEulerChar (projectiveThreefoldLattice m) volume) :=
  isArithmeticHilbertSamuel_projectiveThreefoldLattice.2

/-- Direct Gillet–Soulé covolume asymptotic witness on `projectiveFourfoldLattice` (`d = 3`). -/
theorem isArithmeticHilbertSamuel_fourfoldCovolume :
    IsArithmeticHilbertSamuel 3 6
      (fun m ↦ covolumeEulerChar (projectiveFourfoldLattice m) volume) :=
  isArithmeticHilbertSamuel_projectiveFourfoldLattice.2

/-- **Sharpness of the $O(m^d \log m)$ remainder**: `κ * (m + d).choose d * log (m + 1)` is
`O(m^d * log m)` yet is **not** `O(m^d)` for any `d : ℕ` and `0 < κ`. -/
theorem not_isBigO_pow_of_choose_mul_log (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ((fun m : ℕ ↦ κ * (Nat.choose (m + d) d : ℝ) * log ((m : ℝ) + 1)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ d * log (m : ℝ))) ∧
    ¬ ((fun m : ℕ ↦ κ * (Nat.choose (m + d) d : ℝ) * log ((m : ℝ) + 1)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ d)) := by
  constructor
  · have hch := isBigO_hilbertRank_pow (d := d) (volC := 1)
      (rk := fun m ↦ Nat.choose (m + d) d) (choose_add_sub_leading_isBigO d)
    simpa only [mul_assoc] using (hch.const_mul_left κ).mul isBigO_log_succ_log
  · intro hbig
    obtain ⟨C, _, hC⟩ := hbig.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    have hchoose_nat : ∀ (k m : ℕ), m ^ k ≤ Nat.choose (m + k) k * k.factorial := by
      intro k
      induction k with
      | zero => exact fun _ ↦ by simp
      | succ k ih =>
        intro m
        calc
          m ^ (k + 1) = m * m ^ k := pow_succ' m k
          _ ≤ (m + k + 1) * (Nat.choose (m + k) k * k.factorial) :=
              Nat.mul_le_mul (by omega) (ih m)
          _ = (Nat.choose (m + k + 1) (k + 1) * (k + 1)) * k.factorial := by
              rw [← Nat.mul_assoc, succ_mul_choose_eq_mul_succ (m + k) k]
          _ = Nat.choose (m + (k + 1)) (k + 1) * (k + 1).factorial := by
              rw [Nat.add_assoc m k 1, Nat.mul_assoc, ← Nat.factorial_succ]
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
    have hlog_unbdd : ∀ᶠ m : ℕ in atTop, C * (d.factorial : ℝ) / κ < log ((m : ℝ) + 1) :=
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds)).eventually_gt_atTop (C * (d.factorial : ℝ) / κ)
    obtain ⟨m, hm_big, hm_gt, hm1⟩ := (hC.and (hlog_unbdd.and (eventually_ge_atTop 1))).exists
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
    have hlog_nonneg : 0 ≤ log ((m : ℝ) + 1) := log_nonneg (by linarith)
    have hch_real : (m : ℝ) ^ d / (d.factorial : ℝ) ≤ (Nat.choose (m + d) d : ℝ) := by
      rw [div_le_iff₀ hfac_pos]
      exact_mod_cast hchoose_nat d m
    have hlhs_nonneg : 0 ≤ κ * (Nat.choose (m + d) d : ℝ) * log ((m : ℝ) + 1) :=
      mul_nonneg (mul_nonneg hκ.le (Nat.cast_nonneg _)) hlog_nonneg
    have h1 : κ * (Nat.choose (m + d) d : ℝ) * log ((m : ℝ) + 1) ≤ C * (m : ℝ) ^ d := by
      simpa [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hpow_pos.le] using hm_big
    have hbound : κ * ((m : ℝ) ^ d / (d.factorial : ℝ)) * log ((m : ℝ) + 1) ≤ C * (m : ℝ) ^ d :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch_real hκ.le) hlog_nonneg).trans h1
    have hκ_mul : C * (d.factorial : ℝ) < κ * log ((m : ℝ) + 1) := by
      linarith [(div_lt_iff₀ hκ).mp hm_gt]
    have hmul_pow := mul_lt_mul_of_pos_right hκ_mul (div_pos hpow_pos hfac_pos)
    have hstrict : C * (m : ℝ) ^ d <
        κ * ((m : ℝ) ^ d / (d.factorial : ℝ)) * log ((m : ℝ) + 1) := by
      calc
        C * (m : ℝ) ^ d = (C * (d.factorial : ℝ)) * ((m : ℝ) ^ d / (d.factorial : ℝ)) := by
            field_simp [hfac_pos.ne']
        _ < (κ * log ((m : ℝ) + 1)) * ((m : ℝ) ^ d / (d.factorial : ℝ)) := hmul_pow
        _ = κ * ((m : ℝ) ^ d / (d.factorial : ℝ)) * log ((m : ℝ) + 1) := by ring
    linarith

/-- **Sharpness of strict volume positivity**: when `volArith < 0`, `χ m < 0` eventually. -/
theorem eventually_eulerChar_neg_of_arithVol_neg {d : ℕ} {volArith : ℝ} (hneg : volArith < 0)
    {χ : ℕ → ℝ} (hGS : IsArithmeticHilbertSamuel d volArith χ) :
    ∀ᶠ m in atTop, χ m < 0 := by
  filter_upwards [(tendsto_order.mp (tendsto_normalized_arithmeticEulerChar hGS)).2
    (volArith / 2) (by linarith), eventually_ge_atTop 1] with m hm hm1
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (by exact_mod_cast hm1) (d + 1)
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (d + 1).factorial_pos
  have hnum_neg : ((d + 1).factorial : ℝ) * χ m < 0 := by
    have hlt0 : ((d + 1).factorial : ℝ) * χ m / (m : ℝ) ^ (d + 1) < 0 := hm.trans (by linarith)
    by_contra hge
    push Not at hge
    linarith [div_nonneg hge hpow_pos.le]
  by_contra hχ_ge
  push Not at hχ_ge
  linarith [mul_nonneg hfac_pos.le hχ_ge]

/-- Boundary sharpness at `volArith = 0` on $\mathbb{P}^d_{\mathbb{Z}}$. -/
theorem not_eventually_pos_projectiveSectionLattice_of_sum_eq_zero (d : ℕ)
    (w : Fin (d + 1) → ℝ) (hw : ∑ j : Fin (d + 1), w j = 0) :
    (∀ m : ℕ, covolumeEulerChar (projectiveSectionLattice ℚ d w m) volume = 0) ∧
      ¬ (∀ᶠ m in atTop, 0 < covolumeEulerChar (projectiveSectionLattice ℚ d w m) volume) := by
  have hall : ∀ m : ℕ, covolumeEulerChar (projectiveSectionLattice ℚ d w m) volume = 0 := fun m ↦ by
    rw [covolumeEulerChar_projectiveSectionLattice, hw, covolumeEulerChar_integerCoordLattice_rat]
    ring
  refine ⟨hall, fun hev ↦ ?_⟩
  obtain ⟨m, hm⟩ := hev.exists
  rw [hall m] at hm
  exact lt_irrefl 0 hm

end ProjectiveRealizationAndSharpness

end AlgebraicGeometry.Arakelov
