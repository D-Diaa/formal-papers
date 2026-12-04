module

public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Correlation

/-!
# Positive and Negative Quadrant Dependence, Survival Duality, and Copula Order

This module develops Lehmann's bivariate positive and negative quadrant dependence on `ℝ × ℝ` and
on general probability spaces, symmetry and almost-everywhere congruence, pushforward bridges,
quadrant indicator covariance and survival equivalences, independence as the intersection of PQD
and NQD, polarity of monotone and antithetic quantile couplings, implication from positive
association, and concordance characterizations via Sklar's copula for atomless marginals.

## Main declarations

* `ProbabilityTheory.IsPosQuadrantDep`, `ProbabilityTheory.IsNegQuadrantDep`: measure-level
  positive and negative quadrant dependence on `Measure (ℝ × ℝ)`.
* `ProbabilityTheory.IsPosQuadrantDepFun`, `ProbabilityTheory.IsNegQuadrantDepFun`: random-variable
  positive and negative quadrant dependence on `(Ω, μ)`.
* `ProbabilityTheory.isPosQuadrantDepFun_iff_map`,
  `ProbabilityTheory.isNegQuadrantDepFun_iff_map`: pushforward characterizations on `ℝ × ℝ`.
* `ProbabilityTheory.jointSurvival_sub_eq_jointCdf_sub`,
  `ProbabilityTheory.covariance_indicator_Iic`, `ProbabilityTheory.covariance_indicator_Ioi`,
  `ProbabilityTheory.covariance_indicator_Iic_eq_Ioi`: quadrant indicator covariance and survival
  surplus identities.
* `ProbabilityTheory.isPosQuadrantDep_iff_jointSurvival`,
  `ProbabilityTheory.isNegQuadrantDep_iff_jointSurvival`: survival equivalences.
* `ProbabilityTheory.isPosQuadrantDep_and_isNegQuadrantDep_iff`,
  `ProbabilityTheory.isPosQuadrantDepFun_and_isNegQuadrantDepFun_iff_indepFun`: independence as the
  intersection of positive and negative quadrant dependence.
* `ProbabilityTheory.isPosQuadrantDep_quantileCoupling`,
  `ProbabilityTheory.isNegQuadrantDep_antitheticCoupling`: polarity of monotone and antithetic
  quantile couplings.
* `ProbabilityTheory.IsAssociated.isPosQuadrantDep`,
  `ProbabilityTheory.IsAssociated.isPosQuadrantDepFun`: positive association implies positive
  quadrant dependence.
* `ProbabilityTheory.isPosQuadrantDep_iff_indep_le_sklarCopula`,
  `ProbabilityTheory.isNegQuadrantDep_iff_sklarCopula_le_indep`: concordance comparisons against
  `Copula.indep` for atomless marginals.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Positive and Negative Quadrant Dependence -/

section Definitions

/-- A Borel probability measure `π` on `ℝ × ℝ` is **positively quadrant dependent** (`PQD`) if
`cdf π.fst x * cdf π.snd y ≤ jointCdf π x y` for every `(x, y) ∈ ℝ × ℝ`. -/
def IsPosQuadrantDep (π : Measure (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ, cdf π.fst x * cdf π.snd y ≤ jointCdf π x y

/-- Pointwise CDF characterization of `ProbabilityTheory.IsPosQuadrantDep`. -/
@[simp, grind =]
theorem isPosQuadrantDep_iff {π : Measure (ℝ × ℝ)} :
    IsPosQuadrantDep π ↔ ∀ x y : ℝ, cdf π.fst x * cdf π.snd y ≤ jointCdf π x y := Iff.rfl

/-- A Borel probability measure `π` on `ℝ × ℝ` is **negatively quadrant dependent** (`NQD`) if
`jointCdf π x y ≤ cdf π.fst x * cdf π.snd y` for every `(x, y) ∈ ℝ × ℝ`. -/
def IsNegQuadrantDep (π : Measure (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ, jointCdf π x y ≤ cdf π.fst x * cdf π.snd y

/-- Pointwise CDF characterization of `ProbabilityTheory.IsNegQuadrantDep`. -/
@[simp, grind =]
theorem isNegQuadrantDep_iff {π : Measure (ℝ × ℝ)} :
    IsNegQuadrantDep π ↔ ∀ x y : ℝ, jointCdf π x y ≤ cdf π.fst x * cdf π.snd y := Iff.rfl

/-- A pair `(X, Y)` of real-valued functions on `(Ω, μ)` is **positively quadrant dependent** if
`μ.real {ω | X ω ≤ x} * μ.real {ω | Y ω ≤ y} ≤ μ.real {ω | X ω ≤ x ∧ Y ω ≤ y}` for all
`x, y : ℝ`. -/
def IsPosQuadrantDepFun {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ x y : ℝ, μ.real {ω | X ω ≤ x} * μ.real {ω | Y ω ≤ y} ≤ μ.real {ω | X ω ≤ x ∧ Y ω ≤ y}

/-- Pointwise sublevel-probability characterization of `ProbabilityTheory.IsPosQuadrantDepFun`. -/
@[simp, grind =]
theorem isPosQuadrantDepFun_iff {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω} :
    IsPosQuadrantDepFun X Y μ ↔
      ∀ x y : ℝ, μ.real {ω | X ω ≤ x} * μ.real {ω | Y ω ≤ y} ≤ μ.real {ω | X ω ≤ x ∧ Y ω ≤ y} :=
  Iff.rfl

/-- A pair `(X, Y)` of real-valued functions on `(Ω, μ)` is **negatively quadrant dependent** if
`μ.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ μ.real {ω | X ω ≤ x} * μ.real {ω | Y ω ≤ y}` for all
`x, y : ℝ`. -/
def IsNegQuadrantDepFun {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ x y : ℝ, μ.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ μ.real {ω | X ω ≤ x} * μ.real {ω | Y ω ≤ y}

/-- Pointwise sublevel-probability characterization of `ProbabilityTheory.IsNegQuadrantDepFun`. -/
@[simp, grind =]
theorem isNegQuadrantDepFun_iff {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω} :
    IsNegQuadrantDepFun X Y μ ↔
      ∀ x y : ℝ, μ.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ μ.real {ω | X ω ≤ x} * μ.real {ω | Y ω ≤ y} :=
  Iff.rfl

end Definitions

section BasicBridges

variable {Ω : Type*} [MeasurableSpace Ω] {X X' Y Y' : Ω → ℝ} {μ : Measure Ω}

/-- Positive quadrant dependence of random variables is symmetric in `X` and `Y`. -/
theorem IsPosQuadrantDepFun.symm (h : IsPosQuadrantDepFun X Y μ) : IsPosQuadrantDepFun Y X μ := by
  intro x y
  have heq : {ω | Y ω ≤ x ∧ X ω ≤ y} = {ω | X ω ≤ y ∧ Y ω ≤ x} := by ext ω; exact and_comm
  rw [mul_comm, heq]; exact h y x

/-- Symmetry equivalence for `ProbabilityTheory.IsPosQuadrantDepFun`. -/
theorem isPosQuadrantDepFun_comm : IsPosQuadrantDepFun X Y μ ↔ IsPosQuadrantDepFun Y X μ :=
  ⟨IsPosQuadrantDepFun.symm, IsPosQuadrantDepFun.symm⟩

/-- Negative quadrant dependence of random variables is symmetric in `X` and `Y`. -/
theorem IsNegQuadrantDepFun.symm (h : IsNegQuadrantDepFun X Y μ) : IsNegQuadrantDepFun Y X μ := by
  intro x y
  have heq : {ω | Y ω ≤ x ∧ X ω ≤ y} = {ω | X ω ≤ y ∧ Y ω ≤ x} := by ext ω; exact and_comm
  rw [mul_comm, heq]; exact h y x

/-- Symmetry equivalence for `ProbabilityTheory.IsNegQuadrantDepFun`. -/
theorem isNegQuadrantDepFun_comm : IsNegQuadrantDepFun X Y μ ↔ IsNegQuadrantDepFun Y X μ :=
  ⟨IsNegQuadrantDepFun.symm, IsNegQuadrantDepFun.symm⟩

private lemma setOf_le_congr_ae {Z Z' : Ω → ℝ} (hZ : Z =ᵐ[μ] Z') (z : ℝ) :
    ({ω | Z ω ≤ z} : Set Ω) =ᵐ[μ] {ω | Z' ω ≤ z} :=
  hZ.mono fun _ hω ↦ by simp [hω]

private lemma setOf_le_and_congr_ae (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') (x y : ℝ) :
    ({ω | X ω ≤ x ∧ Y ω ≤ y} : Set Ω) =ᵐ[μ] {ω | X' ω ≤ x ∧ Y' ω ≤ y} :=
  (hX.and hY).mono fun _ hω ↦ by simp [hω.1, hω.2]

/-- Positive quadrant dependence of random variables is invariant under almost-everywhere
modification. -/
theorem IsPosQuadrantDepFun.congr_ae (h : IsPosQuadrantDepFun X Y μ)
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') : IsPosQuadrantDepFun X' Y' μ := fun x y ↦ by
  rw [← measureReal_congr (setOf_le_congr_ae hX x), ← measureReal_congr (setOf_le_congr_ae hY y),
    ← measureReal_congr (setOf_le_and_congr_ae hX hY x y)]
  exact h x y

/-- Almost-everywhere congruence equivalence for `ProbabilityTheory.IsPosQuadrantDepFun`. -/
theorem isPosQuadrantDepFun_congr_ae (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    IsPosQuadrantDepFun X Y μ ↔ IsPosQuadrantDepFun X' Y' μ :=
  ⟨fun h ↦ h.congr_ae hX hY, fun h ↦ h.congr_ae hX.symm hY.symm⟩

/-- Negative quadrant dependence of random variables is invariant under almost-everywhere
modification. -/
theorem IsNegQuadrantDepFun.congr_ae (h : IsNegQuadrantDepFun X Y μ)
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') : IsNegQuadrantDepFun X' Y' μ := fun x y ↦ by
  rw [← measureReal_congr (setOf_le_congr_ae hX x), ← measureReal_congr (setOf_le_congr_ae hY y),
    ← measureReal_congr (setOf_le_and_congr_ae hX hY x y)]
  exact h x y

/-- Almost-everywhere congruence equivalence for `ProbabilityTheory.IsNegQuadrantDepFun`. -/
theorem isNegQuadrantDepFun_congr_ae (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    IsNegQuadrantDepFun X Y μ ↔ IsNegQuadrantDepFun X' Y' μ :=
  ⟨fun h ↦ h.congr_ae hX hY, fun h ↦ h.congr_ae hX.symm hY.symm⟩

private lemma fst_map_prodMk (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (μ.map fun ω ↦ (X ω, Y ω)).fst = μ.map X := by
  rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hX.prodMk hY)]
  rfl

private lemma snd_map_prodMk (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (μ.map fun ω ↦ (X ω, Y ω)).snd = μ.map Y := by
  rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hX.prodMk hY)]
  rfl

private lemma jointCdf_map_prodMk (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (x y : ℝ) :
    jointCdf (μ.map fun ω ↦ (X ω, Y ω)) x y = μ.real {ω | X ω ≤ x ∧ Y ω ≤ y} := by
  rw [jointCdf_def,
    map_measureReal_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_Iic.prod measurableSet_Iic)]
  rfl

/-- An `AEMeasurable` pair `(X, Y)` on a probability space `(Ω, μ)` is positively quadrant dependent
if and only if its joint law `μ.map (fun ω ↦ (X ω, Y ω))` satisfies `IsPosQuadrantDep`. -/
theorem isPosQuadrantDepFun_iff_map [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) :
    IsPosQuadrantDepFun X Y μ ↔ IsPosQuadrantDep (μ.map fun ω ↦ (X ω, Y ω)) := by
  rw [isPosQuadrantDepFun_iff, isPosQuadrantDep_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [fst_map_prodMk hX hY, snd_map_prodMk hX hY, jointCdf_map_prodMk hX hY,
    μ.cdf_map X hX x, μ.cdf_map Y hY y]; rfl

/-- An `AEMeasurable` pair `(X, Y)` on a probability space `(Ω, μ)` is negatively quadrant dependent
if and only if its joint law `μ.map (fun ω ↦ (X ω, Y ω))` satisfies `IsNegQuadrantDep`. -/
theorem isNegQuadrantDepFun_iff_map [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) :
    IsNegQuadrantDepFun X Y μ ↔ IsNegQuadrantDep (μ.map fun ω ↦ (X ω, Y ω)) := by
  rw [isNegQuadrantDepFun_iff, isNegQuadrantDep_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [fst_map_prodMk hX hY, snd_map_prodMk hX hY, jointCdf_map_prodMk hX hY,
    μ.cdf_map X hX x, μ.cdf_map Y hY y]; rfl

/-- A probability measure `π` on `ℝ × ℝ` is positively quadrant dependent if and only if the
coordinate projections `(Prod.fst, Prod.snd)` satisfy `IsPosQuadrantDepFun` under `π`. -/
theorem isPosQuadrantDep_iff_fst_snd {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] :
    IsPosQuadrantDep π ↔ IsPosQuadrantDepFun Prod.fst Prod.snd π := by
  rw [isPosQuadrantDepFun_iff_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have hid : (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id := rfl
  rw [hid, Measure.map_id]

/-- A probability measure `π` on `ℝ × ℝ` is negatively quadrant dependent if and only if the
coordinate projections `(Prod.fst, Prod.snd)` satisfy `IsNegQuadrantDepFun` under `π`. -/
theorem isNegQuadrantDep_iff_fst_snd {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] :
    IsNegQuadrantDep π ↔ IsNegQuadrantDepFun Prod.fst Prod.snd π := by
  rw [isNegQuadrantDepFun_iff_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have hid : (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id := rfl
  rw [hid, Measure.map_id]

/-- Pushing a positively quadrant dependent probability measure on `ℝ × ℝ` forward along
`Prod.swap` preserves positive quadrant dependence. -/
theorem IsPosQuadrantDep.map_swap {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (h : IsPosQuadrantDep π) : IsPosQuadrantDep (π.map Prod.swap) := by
  have hfun : IsPosQuadrantDepFun Prod.snd Prod.fst π := (isPosQuadrantDep_iff_fst_snd.mp h).symm
  rwa [isPosQuadrantDepFun_iff_map measurable_snd.aemeasurable measurable_fst.aemeasurable]
    at hfun

/-- Coordinate-swap invariance of `ProbabilityTheory.IsPosQuadrantDep` for probability measures. -/
theorem isPosQuadrantDep_map_swap_iff {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] :
    IsPosQuadrantDep (π.map Prod.swap) ↔ IsPosQuadrantDep π := by
  refine ⟨fun h ↦ ?_, IsPosQuadrantDep.map_swap⟩
  have hswap := h.map_swap
  rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at hswap

/-- Pushing a negatively quadrant dependent probability measure on `ℝ × ℝ` forward along
`Prod.swap` preserves negative quadrant dependence. -/
theorem IsNegQuadrantDep.map_swap {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (h : IsNegQuadrantDep π) : IsNegQuadrantDep (π.map Prod.swap) := by
  have hfun : IsNegQuadrantDepFun Prod.snd Prod.fst π := (isNegQuadrantDep_iff_fst_snd.mp h).symm
  rwa [isNegQuadrantDepFun_iff_map measurable_snd.aemeasurable measurable_fst.aemeasurable]
    at hfun

/-- Coordinate-swap invariance of `ProbabilityTheory.IsNegQuadrantDep` for probability measures. -/
theorem isNegQuadrantDep_map_swap_iff {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] :
    IsNegQuadrantDep (π.map Prod.swap) ↔ IsNegQuadrantDep π := by
  refine ⟨fun h ↦ ?_, IsNegQuadrantDep.map_swap⟩
  have hswap := h.map_swap
  rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at hswap

end BasicBridges

/-! ### 2. Survival Equivalence, Independence Intersection, Association, and Copula Order -/

section Hierarchy

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}

/-- **Survival–CDF quadrant surplus identity**: for any probability measure `π` on `ℝ × ℝ`, the
upper-right survival surplus equals the lower-left distribution surplus at every `(x, y)`. -/
theorem jointSurvival_sub_eq_jointCdf_sub {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (x y : ℝ) :
    jointSurvival π x y - (1 - cdf π.fst x) * (1 - cdf π.snd y) =
      jointCdf π x y - cdf π.fst x * cdf π.snd y := by
  rw [jointSurvival_eq]; ring

private lemma memLp_indicator_one_comp {s : Set ℝ} (hs : MeasurableSet s) [IsFiniteMeasure μ]
    (hX : AEMeasurable X μ) : MemLp (s.indicator (1 : ℝ → ℝ) ∘ X) 2 μ := by
  have hmeas : AEMeasurable (s.indicator (1 : ℝ → ℝ) ∘ X) μ :=
    (measurable_const.indicator hs).comp_aemeasurable hX
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
  by_cases h : X ω ∈ s <;> simp [h]

private lemma covariance_indicator_comp {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    cov[s.indicator (1 : ℝ → ℝ) ∘ X, t.indicator (1 : ℝ → ℝ) ∘ Y; μ] =
      (μ.map fun ω ↦ (X ω, Y ω)).real (s ×ˢ t) - (μ.map X).real s * (μ.map Y).real t := by
  rw [covariance_eq_sub (memLp_indicator_one_comp hs hX) (memLp_indicator_one_comp ht hY)]
  have hintX : μ[s.indicator (1 : ℝ → ℝ) ∘ X] = (μ.map X).real s :=
    (integral_map hX (f := s.indicator (1 : ℝ → ℝ))
      (measurable_const.indicator hs).aestronglyMeasurable).symm.trans (integral_indicator_one hs)
  have hintY : μ[t.indicator (1 : ℝ → ℝ) ∘ Y] = (μ.map Y).real t :=
    (integral_map hY (f := t.indicator (1 : ℝ → ℝ))
      (measurable_const.indicator ht).aestronglyMeasurable).symm.trans (integral_indicator_one ht)
  have hmul_eq : (s.indicator (1 : ℝ → ℝ) ∘ X) * (t.indicator (1 : ℝ → ℝ) ∘ Y) =
      fun ω ↦ (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ) (X ω, Y ω) := by
    ext ω; by_cases hx : X ω ∈ s <;> by_cases hy : Y ω ∈ t <;> simp [hx, hy]
  have hintXY : μ[(s.indicator (1 : ℝ → ℝ) ∘ X) * (t.indicator (1 : ℝ → ℝ) ∘ Y)] =
      (μ.map fun ω ↦ (X ω, Y ω)).real (s ×ˢ t) := by
    rw [hmul_eq]
    exact (integral_map (hX.prodMk hY) (f := (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ))
      (measurable_const.indicator (hs.prod ht)).aestronglyMeasurable).symm.trans
      (integral_indicator_one (hs.prod ht))
  rw [hintXY, hintX, hintY]

/-- Covariance of lower-ray indicators `1_{(-∞, x]} ∘ X` and `1_{(-∞, y]} ∘ Y` equals the
bivariate CDF surplus `jointCdf π x y - cdf μ_X x * cdf μ_Y y`. -/
theorem covariance_indicator_Iic [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (x y : ℝ) :
    cov[(Set.Iic x).indicator (1 : ℝ → ℝ) ∘ X, (Set.Iic y).indicator (1 : ℝ → ℝ) ∘ Y; μ] =
      jointCdf (μ.map fun ω ↦ (X ω, Y ω)) x y - cdf (μ.map X) x * cdf (μ.map Y) y := by
  rw [covariance_indicator_comp measurableSet_Iic measurableSet_Iic hX hY, ← jointCdf_def,
    ← cdf_eq_real, ← cdf_eq_real]

/-- Covariance of upper-ray indicators `1_{(x, ∞)} ∘ X` and `1_{(y, ∞)} ∘ Y` equals the bivariate
survival surplus `jointSurvival π x y - (1 - cdf μ_X x) * (1 - cdf μ_Y y)`. -/
theorem covariance_indicator_Ioi [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (x y : ℝ) :
    cov[(Set.Ioi x).indicator (1 : ℝ → ℝ) ∘ X, (Set.Ioi y).indicator (1 : ℝ → ℝ) ∘ Y; μ] =
      jointSurvival (μ.map fun ω ↦ (X ω, Y ω)) x y -
        (1 - cdf (μ.map X) x) * (1 - cdf (μ.map Y) y) := by
  rw [covariance_indicator_comp measurableSet_Ioi measurableSet_Ioi hX hY, ← jointSurvival_def,
    Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Equality of lower-ray and upper-ray indicator covariances at every threshold pair `(x, y)`. -/
theorem covariance_indicator_Iic_eq_Ioi [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (x y : ℝ) :
    cov[(Set.Iic x).indicator (1 : ℝ → ℝ) ∘ X, (Set.Iic y).indicator (1 : ℝ → ℝ) ∘ Y; μ] =
      cov[(Set.Ioi x).indicator (1 : ℝ → ℝ) ∘ X, (Set.Ioi y).indicator (1 : ℝ → ℝ) ∘ Y; μ] := by
  rw [covariance_indicator_Iic hX hY, covariance_indicator_Ioi hX hY,
    ← fst_map_prodMk hX hY, ← snd_map_prodMk hX hY, jointSurvival_sub_eq_jointCdf_sub]

/-- **Survival characterization of PQD**: a probability measure `π` on `ℝ × ℝ` is positively
quadrant dependent iff `(1 - cdf π.fst x) * (1 - cdf π.snd y) ≤ jointSurvival π x y` for all
`x, y : ℝ`. -/
theorem isPosQuadrantDep_iff_jointSurvival {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] :
    IsPosQuadrantDep π ↔
      ∀ x y : ℝ, (1 - cdf π.fst x) * (1 - cdf π.snd y) ≤ jointSurvival π x y := by
  rw [isPosQuadrantDep_iff]
  refine forall₂_congr fun x y ↦ ?_
  have h := jointSurvival_sub_eq_jointCdf_sub (π := π) x y
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

/-- **Survival characterization of NQD**: a probability measure `π` on `ℝ × ℝ` is negatively
quadrant dependent iff `jointSurvival π x y ≤ (1 - cdf π.fst x) * (1 - cdf π.snd y)` for all
`x, y : ℝ`. -/
theorem isNegQuadrantDep_iff_jointSurvival {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] :
    IsNegQuadrantDep π ↔
      ∀ x y : ℝ, jointSurvival π x y ≤ (1 - cdf π.fst x) * (1 - cdf π.snd y) := by
  rw [isNegQuadrantDep_iff]
  refine forall₂_congr fun x y ↦ ?_
  have h := jointSurvival_sub_eq_jointCdf_sub (π := π) x y
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

/-- Any product of two probability measures on `ℝ` is positively quadrant dependent. -/
theorem isPosQuadrantDep_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsPosQuadrantDep (μ.prod ν) := fun x y ↦ by
  rw [jointCdf_prod, Measure.fst_prod, Measure.snd_prod]

/-- Any product of two probability measures on `ℝ` is negatively quadrant dependent. -/
theorem isNegQuadrantDep_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsNegQuadrantDep (μ.prod ν) := fun x y ↦ by
  rw [jointCdf_prod, Measure.fst_prod, Measure.snd_prod]

/-- **Independence intersection (measure form)**: a probability measure `π` on `ℝ × ℝ` is
simultaneously positively and negatively quadrant dependent if and only if
`π = π.fst.prod π.snd`. -/
theorem isPosQuadrantDep_and_isNegQuadrantDep_iff {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] :
    IsPosQuadrantDep π ∧ IsNegQuadrantDep π ↔ π = π.fst.prod π.snd := by
  refine ⟨fun ⟨hpos, hneg⟩ ↦ eq_of_jointCdf_eq fun x y ↦ ?_, fun hπ ↦ ?_⟩
  · rw [jointCdf_prod]; exact le_antisymm (hneg x y) (hpos x y)
  · set μ₁ := π.fst; set μ₂ := π.snd
    change π = μ₁.prod μ₂ at hπ
    rw [hπ]; exact ⟨isPosQuadrantDep_prod μ₁ μ₂, isNegQuadrantDep_prod μ₁ μ₂⟩

/-- Independent real-valued random variables are positively quadrant dependent. -/
theorem IndepFun.isPosQuadrantDepFun (h : X ⟂ᵢ[μ] Y) : IsPosQuadrantDepFun X Y μ := fun x y ↦ by
  change μ.real (X ⁻¹' Set.Iic x) * μ.real (Y ⁻¹' Set.Iic y) ≤
    μ.real (X ⁻¹' Set.Iic x ∩ Y ⁻¹' Set.Iic y)
  rw [measureReal_def, measureReal_def, measureReal_def,
    h.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic, ENNReal.toReal_mul]

/-- Independent real-valued random variables are negatively quadrant dependent. -/
theorem IndepFun.isNegQuadrantDepFun (h : X ⟂ᵢ[μ] Y) : IsNegQuadrantDepFun X Y μ := fun x y ↦ by
  change μ.real (X ⁻¹' Set.Iic x ∩ Y ⁻¹' Set.Iic y) ≤
    μ.real (X ⁻¹' Set.Iic x) * μ.real (Y ⁻¹' Set.Iic y)
  rw [measureReal_def, measureReal_def, measureReal_def,
    h.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic, ENNReal.toReal_mul]

/-- **Independence intersection (random-variable form)**: an `AEMeasurable` pair `(X, Y)` on a
probability space is both positively and negatively quadrant dependent if and only if
`X ⟂ᵢ[μ] Y`. -/
theorem isPosQuadrantDepFun_and_isNegQuadrantDepFun_iff_indepFun [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    IsPosQuadrantDepFun X Y μ ∧ IsNegQuadrantDepFun X Y μ ↔ X ⟂ᵢ[μ] Y := by
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ?_, fun h ↦ ⟨h.isPosQuadrantDepFun, h.isNegQuadrantDepFun⟩⟩
  have hmap := isPosQuadrantDep_and_isNegQuadrantDep_iff.mp
    ⟨(isPosQuadrantDepFun_iff_map hX hY).mp hpos, (isNegQuadrantDepFun_iff_map hX hY).mp hneg⟩
  rw [fst_map_prodMk hX hY, snd_map_prodMk hX hY] at hmap
  exact (indepFun_iff_map_prod_eq_prod_map_map hX hY).mpr hmap

/-- The monotone quantile coupling `μ.quantileCoupling ν` of any two probability measures on `ℝ`
is positively quadrant dependent. -/
theorem isPosQuadrantDep_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsPosQuadrantDep (μ.quantileCoupling ν) := fun x y ↦ by
  rw [(μ.isCoupling_quantileCoupling ν).fst_eq, (μ.isCoupling_quantileCoupling ν).snd_eq,
    jointCdf_quantileCoupling]
  simpa only [Copula.indep_apply, coe_cdfUnit] using
    Copula.indep.le_frechetUpper (cdfUnit μ x) (cdfUnit ν y)

/-- The antithetic quantile coupling `μ.antitheticCoupling ν` of any two probability measures on `ℝ`
is negatively quadrant dependent. -/
theorem isNegQuadrantDep_antitheticCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsNegQuadrantDep (μ.antitheticCoupling ν) := fun x y ↦ by
  rw [(μ.isCoupling_antitheticCoupling ν).fst_eq, (μ.isCoupling_antitheticCoupling ν).snd_eq,
    jointCdf_antitheticCoupling]
  simpa only [Copula.indep_apply, coe_cdfUnit] using
    Copula.indep.frechetLower_le (cdfUnit μ x) (cdfUnit ν y)

private lemma monotone_indicator_Ioi (a : ℝ) :
    Monotone ((Set.Ioi a).indicator (1 : ℝ → ℝ)) := fun s t hst ↦ by
  by_cases hs : a < s
  · simp [hs, hs.trans_le hst]
  · by_cases ht : a < t <;> simp [hs, ht]

/-- **Positive association implies PQD (measure form)**: if `id : ℝ × ℝ → ℝ × ℝ` is positively
associated under a probability measure `π`, then `π` is positively quadrant dependent. -/
theorem IsAssociated.isPosQuadrantDep {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (h : IsAssociated (id : ℝ × ℝ → ℝ × ℝ) π) : IsPosQuadrantDep π := fun x y ↦ by
  let f : ℝ × ℝ → ℝ := (Set.Ioi x).indicator (1 : ℝ → ℝ) ∘ Prod.fst
  let g : ℝ × ℝ → ℝ := (Set.Ioi y).indicator (1 : ℝ → ℝ) ∘ Prod.snd
  have hcov : 0 ≤ cov[f, g; π] := h.covariance_comp_nonneg
    ((monotone_indicator_Ioi x).comp monotone_fst)
    ((monotone_indicator_Ioi y).comp monotone_snd)
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_fst)
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd)
    (memLp_indicator_one_comp measurableSet_Ioi measurable_fst.aemeasurable)
    (memLp_indicator_one_comp measurableSet_Ioi measurable_snd.aemeasurable)
  change 0 ≤ cov[(Set.Ioi x).indicator (1 : ℝ → ℝ) ∘ Prod.fst,
    (Set.Ioi y).indicator (1 : ℝ → ℝ) ∘ Prod.snd; π] at hcov
  rw [← covariance_indicator_Iic_eq_Ioi measurable_fst.aemeasurable measurable_snd.aemeasurable,
    covariance_indicator_Iic measurable_fst.aemeasurable measurable_snd.aemeasurable] at hcov
  have hid : (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id := rfl
  rw [hid, Measure.map_id, ← Measure.fst, ← Measure.snd] at hcov
  linarith

/-- **Positive association implies PQD (random-variable form)**: if `(X, Y)` is positively
associated on a probability space `(Ω, μ)` with `X` and `Y` `AEMeasurable`, then
`IsPosQuadrantDepFun X Y μ`. -/
theorem IsAssociated.isPosQuadrantDepFun [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (h : IsAssociated (fun ω ↦ (X ω, Y ω)) μ) :
    IsPosQuadrantDepFun X Y μ :=
  (isPosQuadrantDepFun_iff_map hX hY).mpr
    ((isAssociated_map_iff (hX.prodMk hY)).mp h).isPosQuadrantDep

private lemma copula_le_iff_forall_cdfUnit (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (C₁ C₂ : Copula) :
    C₁ ≤ C₂ ↔
      ∀ x y : ℝ, C₁ (cdfUnit π.fst x) (cdfUnit π.snd y) ≤
        C₂ (cdfUnit π.fst x) (cdfUnit π.snd y) := by
  rw [Copula.le_def]
  refine ⟨fun h x y ↦ h _ _, fun h u v ↦ ?_⟩
  have hd : Dense (Set.range (Prod.map (cdfUnit π.fst) (cdfUnit π.snd))) := by
    rw [Set.range_prodMap]
    exact (dense_range_cdfUnit π.fst).prod (dense_range_cdfUnit π.snd)
  let T : Set (unitInterval × unitInterval) :=
    {p | Function.uncurry C₁ p ≤ Function.uncurry C₂ p}
  have hclosed : IsClosed T := isClosed_le C₁.continuous_uncurry C₂.continuous_uncurry
  have hsub : Set.range (Prod.map (cdfUnit π.fst) (cdfUnit π.snd)) ⊆ T := by
    rintro _ ⟨⟨x, y⟩, rfl⟩; exact h x y
  have huniv : T = Set.univ :=
    Set.eq_univ_of_univ_subset (hd.closure_eq ▸ hclosed.closure_subset_iff.mpr hsub)
  exact (huniv ▸ trivial : (u, v) ∈ T)

/-- **Copula concordance characterization of PQD**: for a bivariate probability measure `π` with
atomless marginals, `π` is positively quadrant dependent iff `Copula.indep ≤ sklarCopula π`. -/
theorem isPosQuadrantDep_iff_indep_le_sklarCopula {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    IsPosQuadrantDep π ↔ Copula.indep ≤ sklarCopula π := by
  rw [isPosQuadrantDep_iff, copula_le_iff_forall_cdfUnit π Copula.indep (sklarCopula π)]
  refine forall₂_congr fun x y ↦ ?_
  rw [Copula.indep_apply, coe_cdfUnit, coe_cdfUnit, ← jointCdf_eq_sklarCopula]

/-- **Copula concordance characterization of NQD**: for a bivariate probability measure `π` with
atomless marginals, `π` is negatively quadrant dependent iff `sklarCopula π ≤ Copula.indep`. -/
theorem isNegQuadrantDep_iff_sklarCopula_le_indep {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    IsNegQuadrantDep π ↔ sklarCopula π ≤ Copula.indep := by
  rw [isNegQuadrantDep_iff, copula_le_iff_forall_cdfUnit π (sklarCopula π) Copula.indep]
  refine forall₂_congr fun x y ↦ ?_
  rw [Copula.indep_apply, coe_cdfUnit, coe_cdfUnit, ← jointCdf_eq_sklarCopula]

end Hierarchy

end ProbabilityTheory

end

end
