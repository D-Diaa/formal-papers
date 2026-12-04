module

public import PaperLib.Dynamics.ConformalIFS.OneDimCIFS
public import PaperLib.Dynamics.ConformalIFS.IntervalDichotomy
public import PaperLib.Dynamics.ThermodynamicFormalism.MultifractalSlope
public import PaperLib.MeasureTheory.Geometric.DistributionHolder
public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.Cdf

import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.CalibratedSubaction
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.Measure.Real

/-!
# Gibbs Measure Pushforwards, Coding CDF Intervals, and Pointwise Dimension Bounds

Bridges one-sided full-shift Gibbs measures (`Dynamics.IsOneSidedGibbsMeasure`) with pushforward
measures under 1D conformal IFS coding maps `ν := μ.map (fun ω ↦ h.codingMap ω.1)`:

1. **Symbolic Gibbs dynamics**: cylinder quasi-mixing, ergodicity for
   `oneSidedMarkovShift (FullRel ι)`, and uniform exponential cylinder decay for nontrivial `ι`.
2. **Coding pushforward**: Borel measurability, `ν.support = h.limitSet`, atomlessness
   `NullSingletonClass ν`, and exact values on open/half-open/closed cylinders and `cdf ν`.
3. **Interior ball inclusion**: existence of a length-2 word mapping `[a, b]` inside `(a, b)`
   and uniform inner balls around coded points whose shifted orbits enter it.
4. **Pressure & pointwise dimension**: `sftTopologicalPressure (FullRel ι) (t • φ) =
   (cifsPressure Φ V t).toReal` (`φ := oneDimGeometricPotential h`), `α₋ ≤ lowerPointwiseDim ν x`
   (`x : ℝ`), `lowerPointwiseDim ν x ≤ α₊` (`x ∈ h.limitSet`), and empty level sets outside
   `[α₋, α₊]`.

## Main declarations

- `Dynamics.IsOneSidedGibbsMeasure.cylinder_quasi_mixing`,
  `Dynamics.IsOneSidedGibbsMeasure.ergodic`,
  `Dynamics.IsOneSidedGibbsMeasure.exists_lt_one_cylinder_le`.
- `Dynamics.measurable_codingMap_oneSided`, `Dynamics.isProbabilityMeasure_map_codingMap`,
  `Dynamics.support_map_codingMap_eq_limitSet`, `Dynamics.noAtoms_map_codingMap`,
  `Dynamics.map_codingMap_wordMap_intervals`.
- `Dynamics.IsConformalIFS.exists_word_length_two_image_Icc_subset_Ioo`,
  `Dynamics.IsConformalIFS.exists_ball_subset_wordMap_Ioo_of_shift_mem`.
- `Dynamics.sftTopologicalPressure_smul_oneDimGeometricPotential`,
  `Dynamics.birkhoffRatioLower_le_lowerPointwiseDim`,
  `Dynamics.lowerPointwiseDim_le_birkhoffRatioUpper`,
  `Dynamics.lowerPointwiseDimLevelSet_map_codingMap_eq_empty_of_notMem_Icc`.
-/

@[expose] public section

open Filter Metric MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal symmDiff Topology

namespace Dynamics

/-! ### Section 1: Quasi-Mixing, Ergodicity, and Exponential Cylinder Decay -/

section SymbolicGibbsDynamics

private def concatWordOneSided {ι : Type*} {m : ℕ} (u : Fin m → ι)
    (y : OneSidedMarkovSpace (FullRel ι)) : OneSidedMarkovSpace (FullRel ι) :=
  ⟨fun k ↦ if hk : k < m then u ⟨k, hk⟩ else y.1 (k - m), fun _ ↦ trivial⟩

private lemma concatWordOneSided_mem_cylinder {ι : Type*} {m : ℕ} (u : Fin m → ι)
    (y : OneSidedMarkovSpace (FullRel ι)) :
    concatWordOneSided u y ∈ oneSidedCylinder (FullRel ι) u := fun j ↦ by
  simp [concatWordOneSided, j.2]

private lemma iterate_shift_concatWordOneSided {ι : Type*} {m : ℕ} (u : Fin m → ι)
    (y : OneSidedMarkovSpace (FullRel ι)) :
    (oneSidedMarkovShift (FullRel ι))^[m] (concatWordOneSided u y) = y := by
  ext k; rw [oneSidedMarkovShift_iterate_val_apply]
  dsimp only [concatWordOneSided]; rw [dite_eq_right (by omega)]; simp

private lemma oneSidedCylinder_inter_preimage_eq {ι : Type*} {m n : ℕ}
    (u : Fin m → ι) (v : Fin n → ι) :
    oneSidedCylinder (FullRel ι) u ∩
        (oneSidedMarkovShift (FullRel ι))^[m] ⁻¹' oneSidedCylinder (FullRel ι) v =
      oneSidedCylinder (FullRel ι) (fun k : Fin (m + n) ↦
        if hk : k.1 < m then u ⟨k.1, hk⟩ else v ⟨k.1 - m, by omega⟩) := by
  ext x; simp only [mem_inter_iff, mem_preimage, mem_oneSidedCylinder_iff]; constructor
  · rintro ⟨hu, hv⟩ ⟨k, hk⟩; by_cases hkm : k < m
    · rw [dite_eq_left hkm]; exact hu ⟨k, hkm⟩
    · rw [dite_eq_right hkm]
      simpa [oneSidedMarkovShift_iterate_val_apply, show k - m + m = k by omega] using
        hv ⟨k - m, by omega⟩
  · intro huv; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa [j.2] using huv ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_add_right m n)⟩
    · simpa [oneSidedMarkovShift_iterate_val_apply, show ¬ (j.1 + m < m) by omega] using
        huv ⟨j.1 + m, by omega⟩

private lemma oneSidedCylinder_eq_of_mem {ι : Type*} {n : ℕ} {w : Fin n → ι}
    {x : OneSidedMarkovSpace (FullRel ι)} (hx : x ∈ oneSidedCylinder (FullRel ι) w) :
    oneSidedCylinder (FullRel ι) w = oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ x.1 j.1) := by
  ext y; simp only [mem_oneSidedCylinder_iff]; exact forall_congr' fun j ↦ by rw [hx j]

/-- **Quasi-mixing on cylinders** for a one-sided full-shift Gibbs measure: there exists `c₀ > 0`
such that `c₀ * μ([u]) * μ([v]) ≤ μ([u] ∩ σ⁻ᵐ[v])` for all `u : Fin m → ι`, `v : Fin n → ι`. -/
theorem IsOneSidedGibbsMeasure.cylinder_quasi_mixing {ι : Type*} [Nonempty ι] [MeasurableSpace ι]
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {P ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ P μ)
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₀ > 0, ∀ {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι),
      c₀ * μ.real (oneSidedCylinder (FullRel ι) u) * μ.real (oneSidedCylinder (FullRel ι) v) ≤
        μ.real (oneSidedCylinder (FullRel ι) u ∩
          (oneSidedMarkovShift (FullRel ι))^[m] ⁻¹' oneSidedCylinder (FullRel ι) v) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hb⟩ := hμ.exists_pos_mul_bounds
  let D : ℝ := oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ))
  refine ⟨(c₁ / c₂ ^ 2) * Real.exp (-D), by positivity, fun {m n} u v ↦ ?_⟩
  let x₀ : OneSidedMarkovSpace (FullRel ι) := constOneSidedFull (Classical.arbitrary ι)
  let x_u := concatWordOneSided u x₀; let x_v := concatWordOneSided v x₀
  let z := concatWordOneSided u x_v
  have hz_shift : (oneSidedMarkovShift (FullRel ι))^[m] z = x_v :=
    iterate_shift_concatWordOneSided u x_v
  have hagr : OneSidedAgreesUpTo m z x_u := fun k hk ↦ by simp [z, x_u, concatWordOneSided, hk]
  have hS_le : birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ m x_u ≤
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ m z + D := by
    linarith [(abs_le.mp (abs_birkhoffSum_sub_le_of_agrees hρ.1 hρ.2 hψ hagr)).1]
  have hzu_v : z ∈ oneSidedCylinder (FullRel ι) (fun k : Fin (m + n) ↦
      if hk : k.1 < m then u ⟨k.1, hk⟩ else v ⟨k.1 - m, by omega⟩) := by
    rw [← oneSidedCylinder_inter_preimage_eq]
    exact ⟨concatWordOneSided_mem_cylinder u x_v, by
      rw [Set.mem_preimage, hz_shift]; exact concatWordOneSided_mem_cylinder v x₀⟩
  have heq_uv : oneSidedCylinder (FullRel ι) u ∩
      (oneSidedMarkovShift (FullRel ι))^[m] ⁻¹' oneSidedCylinder (FullRel ι) v =
      oneSidedCylinder (FullRel ι) (fun j : Fin (m + n) ↦ z.1 j.1) :=
    (oneSidedCylinder_inter_preimage_eq u v).trans (oneSidedCylinder_eq_of_mem hzu_v)
  have hlo := (hb (m + n) z).1; rw [← heq_uv] at hlo
  have hup_u := (hb m x_u).2
  rw [← oneSidedCylinder_eq_of_mem (concatWordOneSided_mem_cylinder u x₀)] at hup_u
  have hup_v := (hb n x_v).2
  rw [← oneSidedCylinder_eq_of_mem (concatWordOneSided_mem_cylinder v x₀)] at hup_v
  have hexp_mul : Real.exp (-D) *
      (Real.exp (-P * (m : ℝ) + birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ m x_u) *
       Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n x_v)) ≤
      Real.exp (-P * ((m + n : ℕ) : ℝ) +
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ (m + n) z) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [Nat.cast_add, birkhoffSum_add_right_apply, hz_shift]; linarith
  calc (c₁ / c₂ ^ 2) * Real.exp (-D) * μ.real (oneSidedCylinder (FullRel ι) u) *
        μ.real (oneSidedCylinder (FullRel ι) v)
      ≤ (c₁ / c₂ ^ 2) * Real.exp (-D) *
          (c₂ * Real.exp (-P * (m : ℝ) + birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ m x_u)) *
          (c₂ * Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n x_v)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hup_u (by positivity)) hup_v
          measureReal_nonneg (by positivity)
    _ = c₁ * (Real.exp (-D) *
          (Real.exp (-P * (m : ℝ) + birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ m x_u) *
           Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n x_v))) := by
        field_simp [hc₂.ne']
    _ ≤ c₁ * Real.exp (-P * ((m + n : ℕ) : ℝ) +
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ (m + n) z) :=
        mul_le_mul_of_nonneg_left hexp_mul hc₁.le
    _ ≤ μ.real (oneSidedCylinder (FullRel ι) u ∩
          (oneSidedMarkovShift (FullRel ι))^[m] ⁻¹' oneSidedCylinder (FullRel ι) v) := hlo

private lemma cylinderFinset_lift {ι : Type*} [Fintype ι] {k m : ℕ} (hkm : k ≤ m)
    (S : Finset (Fin k → ι)) :
    let S' : Finset (Fin m → ι) := by
      classical
      exact Finset.univ.filter fun w ↦ (fun j : Fin k ↦ w ⟨j.1, lt_of_lt_of_le j.2 hkm⟩) ∈ S
    (⋃ w ∈ S', oneSidedCylinder (FullRel ι) w) = ⋃ u ∈ S, oneSidedCylinder (FullRel ι) u := by
  classical
  intro S'; ext x
  simp only [mem_iUnion, mem_oneSidedCylinder_iff, S', Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨w, hwS, hxw⟩ ↦ ⟨fun j ↦ x.1 j.1, ?_, fun _ ↦ rfl⟩,
    fun ⟨u, huS, hxu⟩ ↦ ⟨fun j ↦ x.1 j.1, ?_, fun _ ↦ rfl⟩⟩
  · convert hwS using 1; ext j; exact hxw ⟨j.1, lt_of_lt_of_le j.2 hkm⟩
  · convert huS using 1; ext j; exact hxu j

private lemma exists_cylinder_finset_symmDiff_lt {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    [IsFiniteMeasure μ] {s : Set (OneSidedMarkovSpace (FullRel ι))} (hs : MeasurableSet s)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (m : ℕ) (S : Finset (Fin m → ι)),
      μ ((⋃ w ∈ S, oneSidedCylinder (FullRel ι) w) ∆ s) < ε := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι
  let C : Set (Set (OneSidedMarkovSpace (FullRel ι))) :=
    {t | ∃ (m : ℕ) (S : Finset (Fin m → ι)), t = ⋃ w ∈ S, oneSidedCylinder (FullRel ι) w}
  let lift : ∀ {k m : ℕ}, k ≤ m → Finset (Fin k → ι) → Finset (Fin m → ι) :=
    fun hkm S ↦ Finset.univ.filter fun w ↦ (fun j ↦ w ⟨j.1, lt_of_lt_of_le j.2 hkm⟩) ∈ S
  have hC_ring : IsSetRing C := by
    refine ⟨⟨0, ∅, by simp⟩, ?_, ?_⟩
    · intro s₁ s₂ hs₁ hs₂
      rw [Set.mem_ofPred_eq] at hs₁ hs₂
      rcases hs₁ with ⟨m₁, S₁, rfl⟩; rcases hs₂ with ⟨m₂, S₂, rfl⟩
      refine ⟨max m₁ m₂, lift (le_max_left _ _) S₁ ∪ lift (le_max_right _ _) S₂, ?_⟩
      rw [← cylinderFinset_lift (le_max_left m₁ m₂) S₁,
        ← cylinderFinset_lift (le_max_right m₁ m₂) S₂]
      ext x; simp only [mem_union, mem_iUnion, Finset.mem_union]
      exact ⟨by rintro (⟨w, hw, hx⟩ | ⟨w, hw, hx⟩) <;> exact ⟨w, by tauto, hx⟩,
        by rintro ⟨w, hw1 | hw2, hx⟩ <;>
          [exact Or.inl ⟨w, hw1, hx⟩; exact Or.inr ⟨w, hw2, hx⟩]⟩
    · intro s₁ s₂ hs₁ hs₂
      rw [Set.mem_ofPred_eq] at hs₁ hs₂
      rcases hs₁ with ⟨m₁, S₁, rfl⟩; rcases hs₂ with ⟨m₂, S₂, rfl⟩
      refine ⟨max m₁ m₂, lift (le_max_left _ _) S₁ \ lift (le_max_right _ _) S₂, ?_⟩
      rw [← cylinderFinset_lift (le_max_left m₁ m₂) S₁,
        ← cylinderFinset_lift (le_max_right m₁ m₂) S₂]
      ext x
      simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_sdiff, mem_oneSidedCylinder_iff]
      refine ⟨fun ⟨⟨w, hw1, hxw⟩, hnot⟩ ↦ ⟨w, ⟨hw1, fun hw2 ↦ hnot ⟨w, hw2, hxw⟩⟩, hxw⟩,
        fun ⟨w, ⟨hw1, hw2⟩, hxw⟩ ↦ ⟨⟨w, hw1, hxw⟩, fun ⟨w', hw2', hxw'⟩ ↦ hw2 ?_⟩⟩
      convert hw2' using 1; ext j; exact (hxw j).symm.trans (hxw' j)
  have hD : ∃ D : Set (Set (OneSidedMarkovSpace (FullRel ι))),
      D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, countable_singleton _, fun t ht ↦ ?_, by simp⟩
    rw [mem_singleton_iff.mp ht]
    exact ⟨0, {Fin.elim0}, by ext x; simp [mem_oneSidedCylinder_iff]⟩
  have hgen : (inferInstance : MeasurableSpace (OneSidedMarkovSpace (FullRel ι))) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨_, _, h⟩ ↦ h ▸
      Finset.measurableSet_biUnion _ fun w _ ↦ measurableSet_oneSidedCylinder _ w)
    rw [generateFrom_oneSidedCylinders]
    exact MeasurableSpace.generateFrom_le fun _ ⟨n, w, hw⟩ ↦
      MeasurableSpace.measurableSet_generateFrom (hw ▸ ⟨n, {w}, by simp⟩)
  obtain ⟨_, ⟨m, S, rfl⟩, ht⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hD hgen hs hε
  exact ⟨m, S, ht⟩

private lemma pairwiseDisjoint_oneSidedCylinder {ι : Type*} (n : ℕ) :
    (Set.univ : Set (Fin n → ι)).PairwiseDisjoint (oneSidedCylinder (FullRel ι)) := by
  intro u _ v _ huv; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro x hxu hxv; exact huv (funext fun j ↦ (hxu j).symm.trans (hxv j))

private lemma measureReal_symmDiff_abs_sub_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {U A : Set α} {δ : ℝ} (hU : μ.real (U ∆ A) < δ) :
    |μ.real U - μ.real A| ≤ δ := by
  classical
  have h1 : μ.real A ≤ μ.real U + μ.real (U ∆ A) :=
    (measureReal_mono (fun x hx ↦ if hxu : x ∈ U then Or.inl hxu else Or.inr (Or.inr ⟨hx, hxu⟩))
      (measure_ne_top μ _)).trans (measureReal_union_le U (U ∆ A))
  have h2 : μ.real U ≤ μ.real A + μ.real (U ∆ A) :=
    (measureReal_mono (fun x hx ↦ if hxa : x ∈ A then Or.inl hxa else Or.inr (Or.inl ⟨hx, hxa⟩))
      (measure_ne_top μ _)).trans (measureReal_union_le A (U ∆ A))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Ergodicity of one-sided full-shift Gibbs measures**: every `IsOneSidedGibbsMeasure` of a
`ρ`-Hölder potential (`ρ ∈ (0, 1)`) on `OneSidedMarkovSpace (FullRel ι)` is ergodic for
`oneSidedMarkovShift (FullRel ι)`. -/
theorem IsOneSidedGibbsMeasure.ergodic {ι : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {P ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ P μ)
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Ergodic (oneSidedMarkovShift (FullRel ι)) μ := by
  have hfin : Fintype ι := Fintype.ofFinite ι; have hprob : IsProbabilityMeasure μ := hμ.1
  obtain ⟨c₀, hc₀, hmix⟩ := hμ.cylinder_quasi_mixing hψ hρ
  refine Ergodic.of_preimage_eq hμ.2.1 fun A hAm hAinv ↦ ?_
  have hAiter : ∀ m : ℕ, (oneSidedMarkovShift (FullRel ι))^[m] ⁻¹' A = A := fun m ↦ by
    induction m with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ, preimage_comp, ih, hAinv]
  have hAB : c₀ * μ.real Aᶜ * μ.real A ≤ μ.real (Aᶜ ∩ A) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min 1 (ε / (2 * (c₀ + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    obtain ⟨m, S, hS⟩ := exists_cylinder_finset_symmDiff_lt (μ := μ) hAm.compl
      (ENNReal.ofReal_pos.mpr hδ_pos)
    obtain ⟨n, T, hT⟩ := exists_cylinder_finset_symmDiff_lt (μ := μ) hAm
      (ENNReal.ofReal_pos.mpr hδ_pos)
    let U := ⋃ u ∈ S, oneSidedCylinder (FullRel ι) u
    let V := ⋃ v ∈ T, oneSidedCylinder (FullRel ι) v
    have hU_m : MeasurableSet U :=
      Finset.measurableSet_biUnion S fun u _ ↦ measurableSet_oneSidedCylinder _ u
    have hV_m : MeasurableSet V :=
      Finset.measurableSet_biUnion T fun v _ ↦ measurableSet_oneSidedCylinder _ v
    have hmp_m := hμ.2.1.iterate m; let σm := (oneSidedMarkovShift (FullRel ι))^[m]
    have hstep1 : ∀ v : Fin n → ι, c₀ * μ.real U * μ.real (oneSidedCylinder (FullRel ι) v) ≤
        μ.real (U ∩ σm ⁻¹' oneSidedCylinder (FullRel ι) v) := fun v ↦ by
      have hU_sum : μ.real U = ∑ u ∈ S, μ.real (oneSidedCylinder (FullRel ι) u) :=
        measureReal_biUnion_finset (fun u _ u' _ huu' ↦
          pairwiseDisjoint_oneSidedCylinder m (mem_univ u) (mem_univ u') huu')
          fun u _ ↦ measurableSet_oneSidedCylinder _ u
      have hUV_sum : μ.real (U ∩ σm ⁻¹' oneSidedCylinder (FullRel ι) v) =
          ∑ u ∈ S, μ.real (oneSidedCylinder (FullRel ι) u ∩
            σm ⁻¹' oneSidedCylinder (FullRel ι) v) := by
        rw [show U ∩ σm ⁻¹' oneSidedCylinder (FullRel ι) v = ⋃ u ∈ S,
            (oneSidedCylinder (FullRel ι) u ∩ σm ⁻¹' oneSidedCylinder (FullRel ι) v) by
              ext x; simp only [U, mem_inter_iff, mem_iUnion, mem_preimage, exists_prop]; tauto,
          measureReal_biUnion_finset (fun u _ u' _ huu' ↦ (pairwiseDisjoint_oneSidedCylinder m
            (mem_univ u) (mem_univ u') huu').mono inter_subset_left inter_subset_left)
            fun u _ ↦ (measurableSet_oneSidedCylinder _ u).inter
              ((measurableSet_oneSidedCylinder _ v).preimage hmp_m.measurable)]
      rw [hU_sum, hUV_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun u _ ↦ hmix u v
    have hUV_mix : c₀ * μ.real U * μ.real V ≤ μ.real (U ∩ σm ⁻¹' V) := by
      have hV_sum : μ.real V = ∑ v ∈ T, μ.real (oneSidedCylinder (FullRel ι) v) :=
        measureReal_biUnion_finset (fun v _ v' _ hvv' ↦
          pairwiseDisjoint_oneSidedCylinder n (mem_univ v) (mem_univ v') hvv')
          fun v _ ↦ measurableSet_oneSidedCylinder _ v
      have hUV_sum : μ.real (U ∩ σm ⁻¹' V) =
          ∑ v ∈ T, μ.real (U ∩ σm ⁻¹' oneSidedCylinder (FullRel ι) v) := by
        rw [show U ∩ σm ⁻¹' V = ⋃ v ∈ T, (U ∩ σm ⁻¹' oneSidedCylinder (FullRel ι) v) by
              ext x; simp only [V, mem_inter_iff, mem_iUnion, mem_preimage, exists_prop]; tauto,
          measureReal_biUnion_finset (fun v _ v' _ hvv' ↦ ((pairwiseDisjoint_oneSidedCylinder n
            (mem_univ v) (mem_univ v') hvv').preimage σm).mono
            inter_subset_right inter_subset_right) fun v _ ↦ hU_m.inter
              ((measurableSet_oneSidedCylinder _ v).preimage hmp_m.measurable)]
      rw [hV_sum, hUV_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun v _ ↦ hstep1 v
    have hS_real : μ.real (U ∆ Aᶜ) < δ := Measure.real_def .. ▸ ENNReal.toReal_lt_of_lt_ofReal hS
    have hT_real : μ.real (V ∆ A) < δ := Measure.real_def .. ▸ ENNReal.toReal_lt_of_lt_ofReal hT
    have hpre_diff : μ.real ((U ∩ σm ⁻¹' V) ∆ (Aᶜ ∩ A)) ≤ 2 * δ := by
      have hsub : (U ∩ σm ⁻¹' V) ∆ (Aᶜ ∩ A) ⊆ (U ∆ Aᶜ) ∪ σm ⁻¹' (V ∆ A) := fun x hx ↦ by
        have hAeq : (x ∈ σm ⁻¹' A) ↔ x ∈ A := by
          rw [Set.mem_preimage, ← Set.mem_preimage (f := σm) (s := A), hAiter m]
        rcases hx with ⟨⟨hxU, hxV⟩, hnot⟩ | ⟨⟨hxAc, hxA⟩, hnot⟩
        · by_cases hxAc : x ∈ Aᶜ
          · exact Or.inr (Or.inl ⟨hxV, fun hxA ↦ hnot ⟨hxAc, hAeq.mp hxA⟩⟩)
          · exact Or.inl (Or.inl ⟨hxU, hxAc⟩)
        · by_cases hxU : x ∈ U
          · exact Or.inr (Or.inr ⟨hAeq.mpr hxA, fun hxV ↦ hnot ⟨hxU, hxV⟩⟩)
          · exact Or.inl (Or.inr ⟨hxAc, hxU⟩)
      have hmV : μ.real (σm ⁻¹' (V ∆ A)) = μ.real (V ∆ A) := by
        rw [Measure.real_def, hmp_m.measure_preimage (hV_m.symmDiff hAm).nullMeasurableSet,
          Measure.real_def]
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans
        ((measureReal_union_le _ _).trans (by rw [hmV]; linarith))
    have hUV_le_inter : μ.real (U ∩ σm ⁻¹' V) ≤ μ.real (Aᶜ ∩ A) + 2 * δ :=
      (measureReal_mono (fun x hx ↦ Or.inr (Or.inl ⟨hx, by simp⟩)) (measure_ne_top μ _)).trans
        ((measureReal_union_le (Aᶜ ∩ A) ((U ∩ σm ⁻¹' V) ∆ (Aᶜ ∩ A))).trans
          (add_le_add le_rfl hpre_diff))
    have hU_ge : μ.real Aᶜ - δ ≤ μ.real U := by
      linarith [(abs_le.mp (measureReal_symmDiff_abs_sub_le μ hS_real)).1]
    have hV_ge : μ.real A - δ ≤ μ.real V := by
      linarith [(abs_le.mp (measureReal_symmDiff_abs_sub_le μ hT_real)).1]
    have hV_le1 : μ.real V ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq (by simp)
    have hAc_le1 : μ.real Aᶜ ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq (by simp)
    have hmul_ge : c₀ * μ.real Aᶜ * μ.real A - c₀ * 2 * δ ≤ c₀ * μ.real U * μ.real V := by
      have h1 := mul_le_mul_of_nonneg_right hU_ge (measureReal_nonneg (μ := μ) (s := V))
      have h2 := mul_le_mul_of_nonneg_left hV_ge (measureReal_nonneg (μ := μ) (s := Aᶜ))
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith :
        μ.real Aᶜ * μ.real A - 2 * δ ≤ μ.real U * μ.real V) hc₀.le]
    have hδ_bound : (c₀ * 2 + 2) * δ ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 2 * (c₀ + 1))).trans_eq
        (mul_div_cancel₀ _ (by positivity)) |>.trans_eq' (by ring)
    linarith
  have hzero : μ.real (Aᶜ ∩ A) = 0 := by simp
  rw [hzero] at hAB
  have hmul_zero : μ.real Aᶜ = 0 ∨ μ.real A = 0 := by
    by_contra hnot; push Not at hnot
    linarith [mul_pos (mul_pos hc₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hnot.1)))
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm hnot.2))]
  rw [eventuallyEmptyOrUniv_iff']
  rcases hmul_zero with hc0 | ha0
  · right; rwa [ae_eq_univ, ← measureReal_eq_zero_iff]
  · left; rwa [ae_eq_empty, ← measureReal_eq_zero_iff]

/-- **Uniform exponential decay of cylinder measures**: for a nontrivial finite alphabet, any
one-sided full-shift Gibbs measure of a Hölder potential satisfies `μ([w]) ≤ c * θ ^ n` for some
`c > 0`, `θ ∈ (0, 1)`, and all `w : Fin n → ι`. -/
theorem IsOneSidedGibbsMeasure.exists_lt_one_cylinder_le {ι : Type*} [Finite ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {P ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ P μ)
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ (n : ℕ) (w : Fin n → ι),
      μ.real (oneSidedCylinder (FullRel ι) w) ≤ c * θ ^ n := by
  have hfin : Fintype ι := Fintype.ofFinite ι; have hprob : IsProbabilityMeasure μ := hμ.1
  obtain ⟨c₀, hc₀, hmix⟩ := hμ.cylinder_quasi_mixing hψ hρ
  let cyl₁ : ι → Set (OneSidedMarkovSpace (FullRel ι)) :=
    fun a ↦ oneSidedCylinder (FullRel ι) (fun _ : Fin 1 ↦ a)
  have hc₁_pos : ∀ a : ι, 0 < μ.real (cyl₁ a) := fun a ↦ by
    rw [show cyl₁ a = oneSidedCylinder (FullRel ι) (fun j : Fin 1 ↦ (constOneSidedFull a).1 j.1)
      from oneSidedCylinder_eq_of_mem (x := constOneSidedFull a) (fun _ ↦ rfl)]
    exact hμ.cylinder_measureReal_pos (constOneSidedFull a) 1
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun a : ι ↦ μ.real (cyl₁ a))
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hc₁_pos a
  let θ : ℝ := 1 - c₀ * δ₀
  have hstep : ∀ (n : ℕ) (w : Fin (n + 1) → ι),
      μ.real (oneSidedCylinder (FullRel ι) w) ≤
        θ * μ.real (oneSidedCylinder (FullRel ι) (Fin.init w)) := fun n w ↦ by
    let w' : Fin n → ι := Fin.init w; obtain ⟨b, hba⟩ := exists_ne (w (Fin.last n))
    let Cw := oneSidedCylinder (FullRel ι) w; let Cw' := oneSidedCylinder (FullRel ι) w'
    let D := Cw' ∩ (oneSidedMarkovShift (FullRel ι))^[n] ⁻¹' cyl₁ b
    have hdisj : Disjoint Cw D := by
      rw [Set.disjoint_left]; intro x hxC hxD
      have h2 : x.1 n = b := by
        simpa [D, cyl₁, oneSidedMarkovShift_iterate_val_apply] using hxD.2 ⟨0, zero_lt_one⟩
      exact hba (h2.symm.trans (hxC (Fin.last n)))
    have hD_m : MeasurableSet D := (measurableSet_oneSidedCylinder _ w').inter
      ((measurableSet_oneSidedCylinder _ _).preimage (hμ.2.1.iterate n).measurable)
    have hsum_le : μ.real Cw + μ.real D ≤ μ.real Cw' := by
      rw [← measureReal_union hdisj hD_m]
      exact measureReal_mono (union_subset (fun x hx j ↦ hx j.castSucc) inter_subset_left)
        (measure_ne_top μ _)
    have hD_ge : c₀ * δ₀ * μ.real Cw' ≤ μ.real D :=
      calc c₀ * δ₀ * μ.real Cw' = c₀ * μ.real Cw' * δ₀ := by ring
        _ ≤ c₀ * μ.real Cw' * μ.real (cyl₁ b) := mul_le_mul_of_nonneg_left
            (Finset.inf'_le (fun a : ι ↦ μ.real (cyl₁ a)) (Finset.mem_univ b))
            (mul_nonneg hc₀.le measureReal_nonneg)
        _ ≤ μ.real D := hmix w' (fun _ : Fin 1 ↦ b)
    dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by
    let a₀ : ι := Classical.arbitrary ι
    have hs := hstep 0 (fun _ : Fin 1 ↦ a₀)
    have h0_eq : oneSidedCylinder (FullRel ι) (Fin.init (fun _ : Fin 1 ↦ a₀)) = Set.univ := by
      ext x; simp [mem_oneSidedCylinder_iff]
    change μ.real (cyl₁ a₀) ≤ θ * μ.real (oneSidedCylinder (FullRel ι) _) at hs
    rw [h0_eq, probReal_univ, mul_one] at hs; exact (hc₁_pos a₀).trans_le hs
  refine ⟨1, one_pos, θ, ⟨hθ_pos, by dsimp [θ]; linarith [mul_pos hc₀ hδ₀_pos]⟩, fun n ↦ ?_⟩
  induction n with
  | zero => intro w; simp [show oneSidedCylinder (FullRel ι) w = Set.univ by
      ext x; simp [mem_oneSidedCylinder_iff]]
  | succ m ih =>
    intro w; exact (hstep m w).trans
      ((mul_le_mul_of_nonneg_left (ih (Fin.init w)) hθ_pos.le).trans_eq (by rw [pow_succ']; ring))

end SymbolicGibbsDynamics

/-! ### Section 2: Coding Map Pushforward, Support, Atomlessness, and CDF Intervals -/

section CodingPushforward

private lemma seqRestrict_eq_list_ofFn {ι : Type*} (f : ℕ → ι) (n : ℕ) :
    seqRestrict f n = List.ofFn (fun j : Fin n ↦ f j.1) := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih => rw [seqRestrict_succ, List.ofFn_succ]; congr 1; exact ih (fun m ↦ f (m + 1))

private lemma seqRestrict_of_mem_cylinder {ι : Type*} {w : Word ι}
    {ω : OneSidedMarkovSpace (FullRel ι)}
    (hω : ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w)) :
    seqRestrict ω.1 w.length = w := by
  rw [seqRestrict_eq_list_ofFn]
  exact List.ext_getElem (by simp) fun j hj _ ↦ by
    simpa [wordToFin_apply] using hω ⟨j, by simpa using hj⟩

private lemma isClosed_limitSet_of_finite {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    [Finite ι] (h : IsConformalIFS Φ (Icc a b) V) : IsClosed h.limitSet := by
  let _ : TopologicalSpace ι := ⊥; let _ : DiscreteTopology ι := ⟨rfl⟩
  have hcomp : CompactSpace (ℕ → ι) := Pi.compactSpace
  rw [show h.limitSet = h.codingMap '' univ by ext y; simp [IsConformalIFS.limitSet_def]]
  exact (isCompact_univ.image h.continuous_codingMap).isClosed

/-- Borel measurability of the 1D CIFS coding map `ω ↦ h.codingMap ω.1` on
`OneSidedMarkovSpace (FullRel ι)`. -/
theorem measurable_codingMap_oneSided {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) :
    Measurable (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  let f : ℕ → OneSidedMarkovSpace (FullRel ι) → ℝ := fun n ω ↦ wordMap Φ (seqRestrict ω.1 n) a
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n s _ ↦ by
    have hpre : f n ⁻¹' s = ⋃ (w : Fin n → ι) (_ : wordMap Φ (List.ofFn w) a ∈ s),
        oneSidedCylinder (FullRel ι) w := by
      ext ω; simp only [f, Set.mem_preimage, mem_iUnion, mem_oneSidedCylinder_iff, exists_prop]
      refine ⟨fun hs ↦ ⟨fun j ↦ ω.1 j.1, by simpa [seqRestrict_eq_list_ofFn] using hs,
        fun _ ↦ rfl⟩, fun ⟨w, hw, hω⟩ ↦ ?_⟩
      have hseq : seqRestrict ω.1 n = List.ofFn w := by
        rw [seqRestrict_eq_list_ofFn]; congr 1; ext j; exact hω j
      simpa [hseq] using hw
    rw [hpre]
    exact MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_oneSidedCylinder _ w
  have hab : a < b := h.lt_of_Icc
  obtain ⟨C, _, ξ, hξ, hdiam⟩ := h.exists_diam_wordMap_le_pow
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun ω ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  have hC0 : Tendsto (fun n : ℕ ↦ C * ξ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
  filter_upwards [hC0.eventually (gt_mem_nhds hε)] with n hn
  have hle : diam (wordMap Φ (seqRestrict ω.1 n) '' Icc a b) ≤ C * ξ ^ n := by
    simpa [length_seqRestrict] using hdiam (seqRestrict ω.1 n)
  exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded
    (mem_image_of_mem _ (left_mem_Icc.mpr hab.le))
    (h.codingMap_mem_wordMap_image ω.1 n)).trans_lt (hle.trans_lt hn)

/-- Pushforward of a probability measure under `ω ↦ h.codingMap ω.1` is a probability measure. -/
theorem isProbabilityMeasure_map_codingMap {ι : Type*} [MeasurableSpace ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) :=
  inferInstance

/-- Topological support of the Gibbs coding pushforward equals the CIFS limit set `h.limitSet`. -/
theorem support_map_codingMap_eq_limitSet {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {P : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ P μ) :
    (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)).support =
      h.limitSet := by
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  let ν := μ.map π
  have hπ_m : Measurable π := measurable_codingMap_oneSided h
  refine subset_antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed (isClosed_limitSet_of_finite h) ?_
    rw [mem_ae_iff,
      Measure.map_apply hπ_m (isClosed_limitSet_of_finite h).isOpen_compl.measurableSet]
    have hemp : π ⁻¹' h.limitSetᶜ = ∅ := by ext ω; simp [π, IsConformalIFS.limitSet_def]
    rw [hemp, measure_empty]
  · intro x hx; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨ω₀, hω₀⟩ := hx; let ω : OneSidedMarkovSpace (FullRel ι) := ⟨ω₀, fun _ ↦ trivial⟩
    obtain ⟨C, _, ξ, hξ, hdiam⟩ := h.exists_diam_wordMap_le_pow
    have hC0 : Tendsto (fun n : ℕ ↦ C * ξ ^ n) atTop (𝓝 0) := by
      simpa [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
    obtain ⟨n, hn⟩ := (hC0.eventually (gt_mem_nhds hr_pos)).exists
    let cyl := oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ ω.1 j.1)
    have hcyl_sub : cyl ⊆ π ⁻¹' ball x r := fun ω' hω' ↦ by
      have hseq : seqRestrict ω'.1 n = seqRestrict ω.1 n := by
        rw [seqRestrict_eq_list_ofFn, seqRestrict_eq_list_ofFn]; congr 1; ext j; exact hω' j
      have hmem1 := h.codingMap_mem_wordMap_image ω'.1 n; rw [hseq] at hmem1
      have hle : diam (wordMap Φ (seqRestrict ω.1 n) '' Icc a b) ≤ C * ξ ^ n := by
        simpa [length_seqRestrict] using hdiam (seqRestrict ω.1 n)
      rw [Set.mem_preimage, mem_ball, ← hω₀]
      exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded hmem1
        (h.codingMap_mem_wordMap_image ω.1 n)).trans_lt (hle.trans_lt hn)
    calc 0 < μ cyl := (ENNReal.toReal_pos_iff.mp (hμ.cylinder_measureReal_pos ω n)).1
      _ ≤ μ (π ⁻¹' ball x r) := measure_mono hcyl_sub
      _ = ν (ball x r) := (Measure.map_apply hπ_m isOpen_ball.measurableSet).symm
      _ ≤ ν U := measure_mono hr_sub

private lemma wordMap_Ioo_fin_disjoint {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {n : ℕ} {w₁ w₂ : Fin n → ι} (hne : w₁ ≠ w₂) :
    Disjoint (Ioo (min (wordMap Φ (List.ofFn w₁) a) (wordMap Φ (List.ofFn w₁) b))
      (max (wordMap Φ (List.ofFn w₁) a) (wordMap Φ (List.ofFn w₁) b)))
      (Ioo (min (wordMap Φ (List.ofFn w₂) a) (wordMap Φ (List.ofFn w₂) b))
      (max (wordMap Φ (List.ofFn w₂) a) (wordMap Φ (List.ofFn w₂) b))) := by
  rw [← h.wordMap_image_Ioo_eq_Ioo (List.ofFn w₁), ← h.wordMap_image_Ioo_eq_Ioo (List.ofFn w₂),
    ← interior_Icc]
  apply h.wordMap_osc_pairwise
  have hne_l : List.ofFn w₁ ≠ List.ofFn w₂ := fun h' ↦ hne (List.ofFn_injective h')
  exact ⟨fun hp ↦ hne_l (hp.eq_of_length (by simp)),
    fun hp ↦ hne_l (hp.eq_of_length (by simp)).symm⟩

/-- Pushforward of any one-sided Gibbs measure of a Hölder potential under a nontrivial-alphabet
1D CIFS coding map is atomless (`NullSingletonClass`). -/
theorem noAtoms_map_codingMap {ι : Type*} [Finite ι] [Nontrivial ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {P ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ P μ)
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    NullSingletonClass
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι; have hprob : IsProbabilityMeasure μ := hμ.1
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  have hπ_m : Measurable π := measurable_codingMap_oneSided h
  obtain ⟨c, hc_pos, θ, hθ, hdec⟩ := hμ.exists_lt_one_cylinder_le hψ hρ
  refine ⟨fun x ↦ ?_⟩
  rw [Measure.map_apply hπ_m (measurableSet_singleton x)]
  suffices hreal : μ.real (π ⁻¹' {x}) = 0 from
    (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal
  refine le_antisymm ?_ measureReal_nonneg
  have hbound : ∀ n : ℕ, μ.real (π ⁻¹' {x}) ≤ 2 * c * θ ^ n := fun n ↦ by
    let Sn : Finset (Fin n → ι) :=
      Finset.univ.filter fun w ↦ x ∈ wordMap Φ (List.ofFn w) '' Icc a b
    have hpre_sub : π ⁻¹' {x} ⊆ ⋃ w ∈ Sn, oneSidedCylinder (FullRel ι) w := fun ω hω ↦ by
      have hx : x ∈ wordMap Φ (seqRestrict ω.1 n) '' Icc a b := by
        simpa [π, Set.mem_preimage, mem_singleton_iff.mp hω] using
          h.codingMap_mem_wordMap_image ω.1 n
      rw [seqRestrict_eq_list_ofFn] at hx
      exact mem_iUnion₂.mpr ⟨fun j ↦ ω.1 j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
        fun _ ↦ rfl⟩
    let sEnd : (Fin n → ι) → ℝ :=
      fun w ↦ min (wordMap Φ (List.ofFn w) a) (wordMap Φ (List.ofFn w) b)
    let tEnd : (Fin n → ι) → ℝ :=
      fun w ↦ max (wordMap Φ (List.ofFn w) a) (wordMap Φ (List.ofFn w) b)
    have hst_lt : ∀ w : Fin n → ι, sEnd w < tEnd w := fun w ↦
      min_lt_max.mpr (h.wordMap_endpoints_ne (List.ofFn w))
    let Sleft := Sn.filter fun w ↦ sEnd w < x
    let Sright := Sn.filter fun w ↦ x ≤ sEnd w
    have hleft_card : Sleft.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
      by_contra hne
      have hw₁' := Finset.mem_filter.mp hw₁; have hw₂' := Finset.mem_filter.mp hw₂
      have hx₁ : x ∈ Icc (sEnd w₁) (tEnd w₁) :=
        h.wordMap_image_Icc_eq_Icc (List.ofFn w₁) ▸ (Finset.mem_filter.mp hw₁'.1).2
      have hx₂ : x ∈ Icc (sEnd w₂) (tEnd w₂) :=
        h.wordMap_image_Icc_eq_Icc (List.ofFn w₂) ▸ (Finset.mem_filter.mp hw₂'.1).2
      have hm := max_lt hw₁'.2 hw₂'.2
      exact Set.disjoint_left.mp (wordMap_Ioo_fin_disjoint h hne)
        (show (max (sEnd w₁) (sEnd w₂) + x) / 2 ∈ Ioo (sEnd w₁) (tEnd w₁) from
          ⟨by linarith [le_max_left (sEnd w₁) (sEnd w₂)], by linarith [hx₁.2]⟩)
        (show (max (sEnd w₁) (sEnd w₂) + x) / 2 ∈ Ioo (sEnd w₂) (tEnd w₂) from
          ⟨by linarith [le_max_right (sEnd w₁) (sEnd w₂)], by linarith [hx₂.2]⟩)
    have hright_card : Sright.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
      by_contra hne
      have hw₁' := Finset.mem_filter.mp hw₁; have hw₂' := Finset.mem_filter.mp hw₂
      have hx₁ : x ∈ Icc (sEnd w₁) (tEnd w₁) :=
        h.wordMap_image_Icc_eq_Icc (List.ofFn w₁) ▸ (Finset.mem_filter.mp hw₁'.1).2
      have hx₂ : x ∈ Icc (sEnd w₂) (tEnd w₂) :=
        h.wordMap_image_Icc_eq_Icc (List.ofFn w₂) ▸ (Finset.mem_filter.mp hw₂'.1).2
      have hs₁ : sEnd w₁ = x := le_antisymm hx₁.1 hw₁'.2
      have hs₂ : sEnd w₂ = x := le_antisymm hx₂.1 hw₂'.2
      have hx_lt_t : x < min (tEnd w₁) (tEnd w₂) := lt_min (hs₁ ▸ hst_lt w₁) (hs₂ ▸ hst_lt w₂)
      exact Set.disjoint_left.mp (wordMap_Ioo_fin_disjoint h hne)
        (show (x + min (tEnd w₁) (tEnd w₂)) / 2 ∈ Ioo (sEnd w₁) (tEnd w₁) from
          ⟨by linarith [hs₁], by linarith [min_le_left (tEnd w₁) (tEnd w₂)]⟩)
        (show (x + min (tEnd w₁) (tEnd w₂)) / 2 ∈ Ioo (sEnd w₂) (tEnd w₂) from
          ⟨by linarith [hs₂], by linarith [min_le_right (tEnd w₁) (tEnd w₂)]⟩)
    have hSn_sub : Sn ⊆ Sleft ∪ Sright := fun w hw ↦ (lt_or_ge (sEnd w) x).elim
      (fun hlt ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hlt⟩))
      (fun hge ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hge⟩))
    have hSn_card : (Sn.card : ℝ) ≤ 2 := by
      have hcard : Sn.card ≤ 2 :=
        (Finset.card_le_card hSn_sub).trans ((Finset.card_union_le Sleft Sright).trans (by omega))
      exact_mod_cast hcard
    calc μ.real (π ⁻¹' {x})
        ≤ μ.real (⋃ w ∈ Sn, oneSidedCylinder (FullRel ι) w) :=
          measureReal_mono hpre_sub (measure_ne_top μ _)
      _ = ∑ w ∈ Sn, μ.real (oneSidedCylinder (FullRel ι) w) :=
          measureReal_biUnion_finset (fun w₁ _ w₂ _ hw ↦
            pairwiseDisjoint_oneSidedCylinder n (mem_univ w₁) (mem_univ w₂) hw)
            fun w _ ↦ measurableSet_oneSidedCylinder _ w
      _ ≤ ∑ _w ∈ Sn, c * θ ^ n := Finset.sum_le_sum fun w _ ↦ hdec n w
      _ = (Sn.card : ℝ) * (c * θ ^ n) := by simp
      _ ≤ 2 * c * θ ^ n := by nlinarith [mul_nonneg hc_pos.le (pow_nonneg hθ.1.le n)]
  have htend : Tendsto (fun n : ℕ ↦ 2 * c * θ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound

/-- For an atomless coding pushforward `ν = μ.map (fun ω ↦ h.codingMap ω.1)`, the measure of the
open, half-open, or closed image interval of `w : Word ι` (and the CDF increment across its
endpoints) equals `μ (oneSidedCylinder (FullRel ι) (wordToFin w))`. -/
theorem map_codingMap_wordMap_intervals {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    [IsProbabilityMeasure μ]
    (hno : NullSingletonClass (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)))
    (w : Word ι) :
    let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
    let ν := μ.map π
    let s := min (wordMap Φ w a) (wordMap Φ w b)
    let t := max (wordMap Φ w a) (wordMap Φ w b)
    ν (Ioo s t) = μ (oneSidedCylinder (FullRel ι) (wordToFin w)) ∧
      ν (Ioc s t) = μ (oneSidedCylinder (FullRel ι) (wordToFin w)) ∧
      ν (Icc s t) = μ (oneSidedCylinder (FullRel ι) (wordToFin w)) ∧
      ProbabilityTheory.cdf ν t - ProbabilityTheory.cdf ν s =
        μ.real (oneSidedCylinder (FullRel ι) (wordToFin w)) := by
  intro π ν s t; have hπ_m : Measurable π := measurable_codingMap_oneSided h
  have hcyl_sub : oneSidedCylinder (FullRel ι) (wordToFin w) ⊆ π ⁻¹' Icc s t := fun ω hω ↦ by
    rw [Set.mem_preimage, ← h.wordMap_image_Icc_eq_Icc w, ← seqRestrict_of_mem_cylinder hω]
    exact h.codingMap_mem_wordMap_image ω.1 w.length
  have hpre_sub : π ⁻¹' Ioo s t ⊆ oneSidedCylinder (FullRel ι) (wordToFin w) := fun ω hω ↦ by
    by_contra hnot
    let w' : Word ι := List.ofFn (fun j : Fin w.length ↦ ω.1 j.1)
    have hne : w' ≠ w := fun heq ↦ hnot fun j ↦ by
      have hj : w'[j.1]'(by simp [w']) = w[j.1] := by simp [heq]
      simpa [w'] using hj
    have hdisj : Disjoint (wordMap Φ w '' Ioo a b) (wordMap Φ w' '' Ioo a b) := by
      rw [← interior_Icc]; apply h.wordMap_osc_pairwise
      exact ⟨fun hp ↦ hne (hp.eq_of_length (by simp [w'])).symm,
        fun hp ↦ hne (hp.eq_of_length (by simp [w']))⟩
    have hdisj_cl : Disjoint (wordMap Φ w '' Ioo a b) (closure (wordMap Φ w' '' Ioo a b)) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ (Set.mem_compl_iff _ _).mp
        (closure_minimal hdisj.subset_compl_left (by
          rw [h.wordMap_image_Ioo_eq_Ioo w]; exact isOpen_Ioo.isClosed_compl) hz2) hz1
    have hcl_eq : closure (wordMap Φ w' '' Ioo a b) = wordMap Φ w' '' Icc a b := by
      rw [h.wordMap_image_Ioo_eq_Ioo w', h.wordMap_image_Icc_eq_Icc w',
        closure_Ioo (min_lt_max.mpr (h.wordMap_endpoints_ne w')).ne]
    have hmem1 : π ω ∈ wordMap Φ w '' Ioo a b := by rw [h.wordMap_image_Ioo_eq_Ioo w]; exact hω
    have hmem2 : π ω ∈ wordMap Φ w' '' Icc a b := by
      have hm := h.codingMap_mem_wordMap_image ω.1 w.length; rwa [seqRestrict_eq_list_ofFn] at hm
    exact Set.disjoint_left.mp hdisj_cl hmem1 (hcl_eq ▸ hmem2)
  have hIoo_eq_Icc : ν (Ioo s t) = ν (Icc s t) := by
    refine le_antisymm (measure_mono Ioo_subset_Icc_self) ?_
    have hsub : Icc s t ⊆ Ioo s t ∪ ({s} ∪ {t}) := fun y hy ↦ by
      rcases eq_or_lt_of_le hy.1 with rfl | h1; · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hy.2 with rfl | h2; · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨h1, h2⟩
    have hnull : ν ({s} ∪ {t}) = 0 :=
      measure_union_null (hno.measure_singleton s) (hno.measure_singleton t)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  have hIoo : ν (Ioo s t) = μ (oneSidedCylinder (FullRel ι) (wordToFin w)) :=
    le_antisymm (by rw [Measure.map_apply hπ_m measurableSet_Ioo]; exact measure_mono hpre_sub)
      ((by rw [Measure.map_apply hπ_m measurableSet_Icc]; exact measure_mono hcyl_sub :
        μ _ ≤ ν (Icc s t)).trans_eq hIoo_eq_Icc.symm)
  have hIcc : ν (Icc s t) = μ (oneSidedCylinder (FullRel ι) (wordToFin w)) :=
    hIoo_eq_Icc.symm.trans hIoo
  have hIoc : ν (Ioc s t) = μ (oneSidedCylinder (FullRel ι) (wordToFin w)) :=
    le_antisymm ((measure_mono Set.Ioc_subset_Icc_self).trans_eq hIcc)
      (hIoo.symm.trans_le (measure_mono Ioo_subset_Ioc_self))
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_map_codingMap h
  have hcdf : ProbabilityTheory.cdf ν t - ProbabilityTheory.cdf ν s =
      μ.real (oneSidedCylinder (FullRel ι) (wordToFin w)) := by
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
      ← measureReal_sdiff (Iic_subset_Iic.mpr (min_le_max : s ≤ t)) measurableSet_Iic,
      show Iic t \ Iic s = Ioc s t by ext z; simp [and_comm], Measure.real_def, Measure.real_def,
      hIoc]
  exact ⟨hIoo, hIoc, hIcc, hcdf⟩

end CodingPushforward

/-! ### Section 3: Interior Length-2 Word and Uniform Interior Ball Inclusion -/

section InteriorBallInclusion

/-- For any nontrivial finite-alphabet 1D CIFS on `[a, b]`, there exists a word `w₀` of length `2`
whose closed cylinder `wordMap Φ w₀ '' Icc a b` is strictly contained in the open interval
`Ioo a b`. -/
theorem IsConformalIFS.exists_word_length_two_image_Icc_subset_Ioo {ι : Type*} [Finite ι]
    [Nontrivial ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ w₀ : Word ι, w₀.length = 2 ∧ wordMap Φ w₀ '' Icc a b ⊆ Ioo a b := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι
  let W₂ : Finset (Fin 2 → ι) := Finset.univ
  let sEnd : (Fin 2 → ι) → ℝ := fun f ↦ min (wordMap Φ (List.ofFn f) a) (wordMap Φ (List.ofFn f) b)
  let tEnd : (Fin 2 → ι) → ℝ := fun f ↦ max (wordMap Φ (List.ofFn f) a) (wordMap Φ (List.ofFn f) b)
  have hst_lt : ∀ f : Fin 2 → ι, sEnd f < tEnd f := fun f ↦
    min_lt_max.mpr (h.wordMap_endpoints_ne (List.ofFn f))
  have him_sub : ∀ f : Fin 2 → ι, Icc (sEnd f) (tEnd f) ⊆ Icc a b := fun f ↦ by
    rw [← h.wordMap_image_Icc_eq_Icc (List.ofFn f)]
    exact (h.wordMap_mapsTo_X (List.ofFn f)).image_subset
  let Sa := W₂.filter fun f ↦ a ∈ wordMap Φ (List.ofFn f) '' Icc a b
  let Sb := W₂.filter fun f ↦ b ∈ wordMap Φ (List.ofFn f) '' Icc a b
  have hSa_card : Sa.card ≤ 1 := Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ by
    by_contra hne
    have ha₁ : a ∈ Icc (sEnd f₁) (tEnd f₁) :=
      h.wordMap_image_Icc_eq_Icc (List.ofFn f₁) ▸ (Finset.mem_filter.mp hf₁).2
    have ha₂ : a ∈ Icc (sEnd f₂) (tEnd f₂) :=
      h.wordMap_image_Icc_eq_Icc (List.ofFn f₂) ▸ (Finset.mem_filter.mp hf₂).2
    have hs₁ : sEnd f₁ = a := le_antisymm ha₁.1 (him_sub f₁ (left_mem_Icc.mpr (hst_lt f₁).le)).1
    have hs₂ : sEnd f₂ = a := le_antisymm ha₂.1 (him_sub f₂ (left_mem_Icc.mpr (hst_lt f₂).le)).1
    have hm_lt : a < min (tEnd f₁) (tEnd f₂) := lt_min (hs₁ ▸ hst_lt f₁) (hs₂ ▸ hst_lt f₂)
    exact Set.disjoint_left.mp (wordMap_Ioo_fin_disjoint h hne)
      (show (a + min (tEnd f₁) (tEnd f₂)) / 2 ∈ Ioo (sEnd f₁) (tEnd f₁) from
        ⟨by linarith [hs₁], by linarith [min_le_left (tEnd f₁) (tEnd f₂)]⟩)
      (show (a + min (tEnd f₁) (tEnd f₂)) / 2 ∈ Ioo (sEnd f₂) (tEnd f₂) from
        ⟨by linarith [hs₂], by linarith [min_le_right (tEnd f₁) (tEnd f₂)]⟩)
  have hSb_card : Sb.card ≤ 1 := Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ by
    by_contra hne
    have hb₁ : b ∈ Icc (sEnd f₁) (tEnd f₁) :=
      h.wordMap_image_Icc_eq_Icc (List.ofFn f₁) ▸ (Finset.mem_filter.mp hf₁).2
    have hb₂ : b ∈ Icc (sEnd f₂) (tEnd f₂) :=
      h.wordMap_image_Icc_eq_Icc (List.ofFn f₂) ▸ (Finset.mem_filter.mp hf₂).2
    have ht₁ : tEnd f₁ = b := le_antisymm (him_sub f₁ (right_mem_Icc.mpr (hst_lt f₁).le)).2 hb₁.2
    have ht₂ : tEnd f₂ = b := le_antisymm (him_sub f₂ (right_mem_Icc.mpr (hst_lt f₂).le)).2 hb₂.2
    have hm_gt : max (sEnd f₁) (sEnd f₂) < b := max_lt (ht₁ ▸ hst_lt f₁) (ht₂ ▸ hst_lt f₂)
    exact Set.disjoint_left.mp (wordMap_Ioo_fin_disjoint h hne)
      (show (max (sEnd f₁) (sEnd f₂) + b) / 2 ∈ Ioo (sEnd f₁) (tEnd f₁) from
        ⟨by linarith [le_max_left (sEnd f₁) (sEnd f₂)], by linarith [ht₁]⟩)
      (show (max (sEnd f₁) (sEnd f₂) + b) / 2 ∈ Ioo (sEnd f₂) (tEnd f₂) from
        ⟨by linarith [le_max_right (sEnd f₁) (sEnd f₂)], by linarith [ht₂]⟩)
  have hcard_W₂ : 4 ≤ W₂.card := by
    have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; nlinarith
  obtain ⟨f₀, hf₀⟩ : (W₂ \ (Sa ∪ Sb)).Nonempty := by
    rw [← Finset.card_pos]
    have := (Finset.card_union_le Sa Sb).trans (by omega : Sa.card + Sb.card ≤ 2)
    have := Finset.le_card_sdiff (Sa ∪ Sb) W₂; omega
  have hf₀' := Finset.mem_sdiff.mp hf₀
  have hna : a ∉ wordMap Φ (List.ofFn f₀) '' Icc a b := fun ha ↦
    hf₀'.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
  have hnb : b ∉ wordMap Φ (List.ofFn f₀) '' Icc a b := fun hb ↦
    hf₀'.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
  refine ⟨List.ofFn f₀, by simp, fun y hy ↦ ?_⟩
  have hyIcc := (h.wordMap_mapsTo_X (List.ofFn f₀)).image_subset hy
  exact ⟨hyIcc.1.lt_of_ne' fun heq ↦ hna (heq ▸ hy), hyIcc.2.lt_of_ne fun heq ↦ hnb (heq ▸ hy)⟩

/-- **Uniform interior ball inclusion**: there exist `c₀ > 0` and a length-2 word `w₀` such that
whenever `(oneSidedMarkovShift (FullRel ι))^[m] ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w₀)`,
the ball of radius `c₀ * diam (wordMap Φ (ω|_m) '' Icc a b)` around `h.codingMap ω.1` is contained
in the open cylinder interval `wordMap Φ (ω|_m) '' Ioo a b`. -/
theorem IsConformalIFS.exists_ball_subset_wordMap_Ioo_of_shift_mem {ι : Type*} [Finite ι]
    [Nontrivial ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ c₀ > 0, ∃ w₀ : Word ι, w₀.length = 2 ∧
      ∀ (m : ℕ) (ω : OneSidedMarkovSpace (FullRel ι)),
        (oneSidedMarkovShift (FullRel ι))^[m] ω ∈
            oneSidedCylinder (FullRel ι) (wordToFin w₀) →
          Metric.ball (h.codingMap ω.1)
              (c₀ * diam (wordMap Φ (List.ofFn fun j : Fin m ↦ ω.1 j.1) '' Icc a b)) ⊆
            wordMap Φ (List.ofFn fun j : Fin m ↦ ω.1 j.1) '' Ioo a b := by
  obtain ⟨w₀, hw₀_len, hw₀_sub⟩ := h.exists_word_length_two_image_Icc_subset_Ioo
  let s₀ := min (wordMap Φ w₀ a) (wordMap Φ w₀ b)
  let t₀ := max (wordMap Φ w₀ a) (wordMap Φ w₀ b)
  have hw₀_Icc : wordMap Φ w₀ '' Icc a b = Icc s₀ t₀ := h.wordMap_image_Icc_eq_Icc w₀
  have hs₀_lt : s₀ < t₀ := min_lt_max.mpr (h.wordMap_endpoints_ne w₀)
  have hs₀_mem : s₀ ∈ Ioo a b := hw₀_sub (hw₀_Icc ▸ left_mem_Icc.mpr hs₀_lt.le)
  have ht₀_mem : t₀ ∈ Ioo a b := hw₀_sub (hw₀_Icc ▸ right_mem_Icc.mpr hs₀_lt.le)
  let δin : ℝ := min (s₀ - a) (b - t₀)
  have hδin_pos : 0 < δin := lt_min (sub_pos.mpr hs₀_mem.1) (sub_pos.mpr ht₀_mem.2)
  obtain ⟨D, hD_ge1, hdist⟩ := h.exists_dist_bounds
  obtain ⟨D₁, hD₁_ge1, hdiam⟩ := h.exists_diam_image_X_bounds
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hD₁_pos : 0 < D₁ := zero_lt_one.trans_le hD₁_ge1
  let c₀ : ℝ := δin / (D * D₁)
  refine ⟨c₀, by positivity, w₀, hw₀_len, fun m ω hshift ↦ ?_⟩
  let u : Word ι := List.ofFn fun j : Fin m ↦ ω.1 j.1
  let ωm := (oneSidedMarkovShift (FullRel ι))^[m] ω; let ym : ℝ := h.codingMap ωm.1
  have hym_Icc : ym ∈ Icc s₀ t₀ := by
    rw [← hw₀_Icc, ← seqRestrict_of_mem_cylinder hshift]
    exact h.codingMap_mem_wordMap_image ωm.1 w₀.length
  have hym_Ioo : ym ∈ Ioo a b := hw₀_sub (hw₀_Icc ▸ hym_Icc)
  have hω_eq : ω.1 = seqAppendWord u ωm.1 := by
    have haux : ∀ (v : Word ι) (η : OneSidedMarkovSpace (FullRel ι)),
        η ∈ oneSidedCylinder (FullRel ι) (wordToFin v) →
        seqAppendWord v ((oneSidedMarkovShift (FullRel ι))^[v.length] η).1 = η.1 := by
      intro v; induction v with
      | nil => intro _ _; rfl
      | cons i t ih =>
        intro η hη; ext k; cases k with
        | zero => simpa using (hη ⟨0, by simp⟩).symm
        | succ r =>
          have hηs : oneSidedMarkovShift (FullRel ι) η ∈
              oneSidedCylinder (FullRel ι) (wordToFin t) := fun j ↦ by
            simpa using hη ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          have hr := congr_fun (ih _ hηs) r
          have hsh : (oneSidedMarkovShift (FullRel ι) η).1 r = η.1 (r + 1) := rfl
          rw [List.length_cons, Function.iterate_succ_apply]; exact hr.trans hsh
    simpa [show u.length = m by simp [u]] using (haux u ω fun j ↦ by simp [u]).symm
  have hπ_eq : h.codingMap ω.1 = wordMap Φ u ym := by rw [hω_eq, h.codingMap_seqAppendWord]
  have hym_a : δin ≤ dist ym a :=
    (min_le_left _ _).trans (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hym_Ioo.1)]; linarith [hym_Icc.1])
  have hym_b : δin ≤ dist ym b :=
    (min_le_right _ _).trans
      (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hym_Ioo.2), neg_sub]; linarith [hym_Icc.2])
  have hab : a < b := h.lt_of_Icc
  have hd_a := (mul_le_mul_of_nonneg_left hym_a (mul_nonneg (inv_nonneg.mpr hD_pos.le)
    (derivSupNorm_nonneg Φ V u))).trans
    (hdist u ym (Ioo_subset_Icc_self hym_Ioo) a (left_mem_Icc.mpr hab.le)).1
  have hd_b := (mul_le_mul_of_nonneg_left hym_b (mul_nonneg (inv_nonneg.mpr hD_pos.le)
    (derivSupNorm_nonneg Φ V u))).trans
    (hdist u ym (Ioo_subset_Icc_self hym_Ioo) b (right_mem_Icc.mpr hab.le)).1
  have hrad_le : c₀ * diam (wordMap Φ u '' Icc a b) ≤ D⁻¹ * derivSupNorm Φ V u * δin :=
    (mul_le_mul_of_nonneg_left (hdiam u).2 (by positivity)).trans_eq
      (by dsimp [c₀]; field_simp [hD_pos.ne', hD₁_pos.ne'])
  have hy_in_Ioo : wordMap Φ u ym ∈ Ioo (min (wordMap Φ u a) (wordMap Φ u b))
      (max (wordMap Φ u a) (wordMap Φ u b)) := by
    rw [← h.wordMap_image_Ioo_eq_Ioo u]; exact mem_image_of_mem _ hym_Ioo
  intro z hz; rw [h.wordMap_image_Ioo_eq_Ioo u]
  rw [mem_ball, hπ_eq, Real.dist_eq, abs_lt] at hz
  have hz_lt := (abs_lt.mpr hz).trans_le hrad_le
  have hmin_ge : D⁻¹ * derivSupNorm Φ V u * δin ≤
      wordMap Φ u ym - min (wordMap Φ u a) (wordMap Φ u b) := by
    rcases le_total (wordMap Φ u a) (wordMap Φ u b) with hle | hle
    · rw [min_eq_left hle]
      rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr (min_eq_left hle ▸ hy_in_Ioo.1))] at hd_a
    · rw [min_eq_right hle]
      rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr (min_eq_right hle ▸ hy_in_Ioo.1))] at hd_b
  have hmax_ge : D⁻¹ * derivSupNorm Φ V u * δin ≤
      max (wordMap Φ u a) (wordMap Φ u b) - wordMap Φ u ym := by
    rcases le_total (wordMap Φ u a) (wordMap Φ u b) with hle | hle
    · rw [max_eq_right hle]
      rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_eq_right hle ▸ hy_in_Ioo.2)),
        neg_sub] at hd_b
    · rw [max_eq_left hle]
      rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_eq_left hle ▸ hy_in_Ioo.2)),
        neg_sub] at hd_a
  have hzab := abs_lt.mp hz_lt; exact ⟨by linarith, by linarith⟩

end InteriorBallInclusion

/-! ### Section 4: Pressure Bridge and Pointwise Dimension Bounds -/

section PressureAndPointwiseDim

private lemma norm_fderiv_real_eq_abs_deriv (f : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ f x‖ = |deriv f x| := by
  have hL : ∀ L : ℝ →L[ℝ] ℝ, ‖L‖ = |L 1| := fun L ↦
    le_antisymm (ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) fun v ↦ by
      rw [show L v = v * L 1 by
        simpa [smul_eq_mul] using (L.map_smul v (1 : ℝ)).trans (by simp),
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm])
      (by simpa [Real.norm_eq_abs] using L.le_opNorm (1 : ℝ))
  exact (hL (fderiv ℝ f x)).trans rfl

private lemma cifsPressureSum_toReal_eq_sum {ι : Type*} [Fintype ι] (Φ : ι → ℝ → ℝ)
    (V : Set ℝ) (hnn : ∀ w : Word ι, 0 ≤ derivSupNorm Φ V w) (n : ℕ) (t : ℝ) :
    (cifsPressureSum Φ V n t).toReal = ∑ w : Fin n → ι, derivSupNorm Φ V (List.ofFn w) ^ t := by
  let e : (Fin n → ι) ≃ {w : Word ι // w.length = n} :=
    ⟨fun f ↦ ⟨List.ofFn f, by simp⟩, fun w j ↦ w.1[j.1]'(by rw [w.2]; exact j.2),
     fun f ↦ by ext j; simp,
     fun w ↦ Subtype.ext (List.ext_getElem (by simp [w.2]) fun j hj _ ↦ by simp)⟩
  rw [cifsPressureSum_def, ← e.tsum_eq, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun w _ ↦ ENNReal.toReal_ofReal (Real.rpow_nonneg (hnn _) t)

private lemma isOneSidedHolder_abs_bound_oneDimGeometricPotential {ι : Type*} [Finite ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ M : ℝ, ∀ y : OneSidedMarkovSpace (FullRel ι), |oneDimGeometricPotential h y| ≤ M := by
  obtain ⟨_, _, hhol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  exact ⟨oneSidedSupNorm (oneDimGeometricPotential h), abs_apply_le_oneSidedSupNorm hhol⟩

/-- **Pressure bridge** for 1D CIFSs: for any finite nonempty alphabet and `t : ℝ`,
`cifsPressure Φ V t` is finite (`≠ ⊤` and `≠ ⊥`) and equals
`sftTopologicalPressure (FullRel ι) (t • oneDimGeometricPotential h)`. -/
theorem sftTopologicalPressure_smul_oneDimGeometricPotential {ι : Type*} [Fintype ι] [Nonempty ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) (t : ℝ) :
    cifsPressure Φ V t ≠ ⊤ ∧ cifsPressure Φ V t ≠ ⊥ ∧
      sftTopologicalPressure (FullRel ι) (t • oneDimGeometricPotential h) =
        (cifsPressure Φ V t).toReal := by
  have h1lt : cifsPressureSum Φ V 1 t < ⊤ := by
    rw [cifsPressureSum_one, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have htend_cifs := h.tendsto_cifsPressure t
  have hpos_sum : ∀ n : ℕ, 0 < (cifsPressureSum Φ V n t).toReal := fun n ↦
    ENNReal.toReal_pos (h.cifsPressureSum_pos n t).ne'
      (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne
  have hcifs_eq : ∀ n : ℕ, 1 ≤ n →
      (if cifsPressureSum Φ V n t = ⊤ then (⊤ : EReal)
      else if cifsPressureSum Φ V n t = 0 then (⊥ : EReal)
      else ((Real.log (cifsPressureSum Φ V n t).toReal / (n : ℝ) : ℝ) : EReal)) =
        ((Real.log (cifsPressureSum Φ V n t).toReal / (n : ℝ) : ℝ) : EReal) := fun n _ ↦ by
    rw [ite_eq_right (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne,
      ite_eq_right (h.cifsPressureSum_pos n t).ne']
  obtain ⟨K, hK1, hbdp⟩ := h.bdp; have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let Ct : ℝ := K ^ |t|; have hCt_ge1 : 1 ≤ Ct := Real.one_le_rpow hK1 (abs_nonneg t)
  have hCt_pos : 0 < Ct := zero_lt_one.trans_le hCt_ge1
  have hne_sp : Nonempty (OneSidedMarkovSpace (FullRel ι)) :=
    ⟨constOneSidedFull (Classical.arbitrary ι)⟩
  obtain ⟨M₀, hM₀⟩ := isOneSidedHolder_abs_bound_oneDimGeometricPotential h
  have hM_smul : ∀ y : OneSidedMarkovSpace (FullRel ι),
      |(t • oneDimGeometricPotential h) y| ≤ |t| * M₀ := fun y ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using
      mul_le_mul_of_nonneg_left (hM₀ y) (abs_nonneg t)
  have hZ_cmp : ∀ n : ℕ,
      Ct⁻¹ * (cifsPressureSum Φ V n t).toReal ≤
          sftPartitionSum (FullRel ι) (t • oneDimGeometricPotential h) n ∧
        sftPartitionSum (FullRel ι) (t • oneDimGeometricPotential h) n ≤
          Ct * (cifsPressureSum Φ V n t).toReal := fun n ↦ by
    classical
    have hterm : ∀ (x : OneSidedMarkovSpace (FullRel ι)) (w : Fin n → ι)
        (hw : IsOneSidedPrefix (FullRel ι) n x w),
        Ct⁻¹ * derivSupNorm Φ V (List.ofFn w) ^ t ≤
          Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι))
            (t • oneDimGeometricPotential h) n (oneSidedPrefixCons w x hw)) ∧
        Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι))
            (t • oneDimGeometricPotential h) n (oneSidedPrefixCons w x hw)) ≤
          Ct * derivSupNorm Φ V (List.ofFn w) ^ t := fun x w hw ↦ by
      let y := oneSidedPrefixCons w x hw; let u := List.ofFn w
      have hy_cyl : y ∈ oneSidedCylinder (FullRel ι) (wordToFin u) := fun j ↦ by
        simp only [y, u, wordToFin_apply, List.getElem_ofFn]
        exact oneSidedPrefixCons_val_of_lt w x hw (by simpa [u] using j.2)
      have hbirk : birkhoffSum (oneSidedMarkovShift (FullRel ι))
          (t • oneDimGeometricPotential h) n y =
          t * birkhoffSum (oneSidedMarkovShift (FullRel ι))
            (oneDimGeometricPotential h) u.length y := by
        simp [u, birkhoffSum, Finset.mul_sum]
      rw [hbirk, birkhoffSum_oneDimGeometricPotential_eq h hy_cyl]
      let z : ℝ := h.codingMap ((oneSidedMarkovShift (FullRel ι))^[u.length] y).1
      have hzV : z ∈ V := h.X_subset_V (h.codingMap_mem_X _)
      have hpos_d : 0 < |deriv (wordMap Φ u) z| := by
        rw [← norm_fderiv_real_eq_abs_deriv]
        exact norm_pos_iff.mpr
          (conformalAt_iff_isConformalMap_fderiv.mp (h.wordMap_conformalAt_V u hzV)).ne_zero
      rw [show t * Real.log |deriv (wordMap Φ u) z| = Real.log (|deriv (wordMap Φ u) z| ^ t) from
          (Real.log_rpow hpos_d t).symm,
        Real.exp_log (Real.rpow_pos_of_pos hpos_d t), ← norm_fderiv_real_eq_abs_deriv]
      have hlo_f := h.derivSupNorm_bdp_lower hK_pos hbdp u hzV
      have hhi_f := h.le_derivSupNorm u hzV; have hd_pos := h.derivSupNorm_pos u
      have hnf_pos : 0 < ‖fderiv ℝ (wordMap Φ u) z‖ :=
        lt_of_lt_of_le (mul_pos (inv_pos.mpr hK_pos) hd_pos) hlo_f
      rcases le_or_gt 0 t with ht | ht
      · have hCt_eq : Ct = K ^ t := by simp [Ct, abs_of_nonneg ht]
        refine ⟨?_, (Real.rpow_le_rpow hnf_pos.le hhi_f ht).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hd_pos.le t) hCt_ge1)⟩
        rw [hCt_eq, ← Real.inv_rpow hK_pos.le, ← Real.mul_rpow (inv_nonneg.mpr hK_pos.le) hd_pos.le]
        exact Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hK_pos.le) hd_pos.le) hlo_f ht
      · have hCt_eq : Ct = K ^ (-t) := by simp [Ct, abs_of_neg ht]
        refine ⟨(mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le t)
          (inv_le_one_of_one_le₀ hCt_ge1)).trans (Real.rpow_le_rpow_of_nonpos hnf_pos hhi_f ht.le),
          (Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hK_pos) hd_pos)
            hlo_f ht.le).trans_eq
            (by rw [Real.mul_rpow (inv_nonneg.mpr hK_pos.le) hd_pos.le, Real.inv_rpow hK_pos.le,
              ← Real.rpow_neg hK_pos.le, hCt_eq])⟩
    have hx_bounds : ∀ x : OneSidedMarkovSpace (FullRel ι),
        Ct⁻¹ * (cifsPressureSum Φ V n t).toReal ≤
          (sftTransferOp (FullRel ι) (t • oneDimGeometricPotential h))^[n] (fun _ ↦ 1) x ∧
        (sftTransferOp (FullRel ι) (t • oneDimGeometricPotential h))^[n] (fun _ ↦ 1) x ≤
          Ct * (cifsPressureSum Φ V n t).toReal := fun x ↦ by
      rw [sftTransferOp_iterate_eq_sum_prefixes,
        cifsPressureSum_toReal_eq_sum Φ V (derivSupNorm_nonneg Φ V) n t,
        Finset.mul_sum, Finset.mul_sum]
      refine ⟨Finset.sum_le_sum fun w _ ↦ ?_, Finset.sum_le_sum fun w _ ↦ ?_⟩ <;>
        [ (split_ifs with hw; · rw [mul_one]; exact (hterm x w hw).1
           · exact absurd ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩ hw);
          (split_ifs with hw; · rw [mul_one]; exact (hterm x w hw).2
           · exact absurd ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩ hw) ]
    rw [sftPartitionSum_def]
    exact ⟨(hx_bounds hne_sp.some).1.trans (le_csSup (bddAbove_sftTransferOp_iterate_one
      (fun y ↦ (le_abs_self _).trans (hM_smul y)) n) ⟨hne_sp.some, rfl⟩),
      csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ (hx_bounds x).2⟩
  have hS_tend := tendsto_log_sftPartitionSum_div (T := FullRel ι) hM_smul
  have hcifs_lt_top : cifsPressure Φ V t < ⊤ :=
    (h.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top t).mpr h1lt
  have h0_ct : Tendsto (fun n : ℕ ↦ Real.log Ct / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnot_bot : cifsPressure Φ V t ≠ ⊥ := by
    intro hbot
    have hlim_lo : Tendsto (fun n : ℕ ↦
        Real.log (sftPartitionSum (FullRel ι) (t • oneDimGeometricPotential h) n) / (n : ℝ) -
          Real.log Ct / (n : ℝ)) atTop
        (𝓝 (sftTopologicalPressure (FullRel ι) (t • oneDimGeometricPotential h))) := by
      simpa [sub_zero] using hS_tend.sub h0_ct
    have hcmp : ∀ᶠ n : ℕ in atTop,
        ((Real.log (sftPartitionSum (FullRel ι) (t • oneDimGeometricPotential h) n) / (n : ℝ) -
          Real.log Ct / (n : ℝ) : ℝ) : EReal) ≤
        if cifsPressureSum Φ V n t = ⊤ then (⊤ : EReal)
        else if cifsPressureSum Φ V n t = 0 then (⊥ : EReal)
        else ((Real.log (cifsPressureSum Φ V n t).toReal / (n : ℝ) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hcifs_eq n hn, EReal.coe_le_coe_iff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 := Real.log_le_log (sftPartitionSum_pos hM_smul n) (hZ_cmp n).2
      rw [Real.log_mul hCt_pos.ne' (hpos_sum n).ne'] at h1
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le; rw [add_div] at h2; linarith
    exact EReal.coe_ne_bot _ (le_antisymm (le_of_tendsto_of_tendsto
      (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim_lo)
      (hbot ▸ htend_cifs) hcmp) bot_le)
  have hP_eq : ((cifsPressure Φ V t).toReal : EReal) = cifsPressure Φ V t :=
    EReal.coe_toReal hcifs_lt_top.ne hnot_bot
  let L := (cifsPressure Φ V t).toReal
  have hL : Tendsto (fun n : ℕ ↦ Real.log (cifsPressureSum Φ V n t).toReal / (n : ℝ)) atTop
      (𝓝 L) := by
    refine EReal.tendsto_coe.mp ?_
    rw [show (L : EReal) = cifsPressure Φ V t from hP_eq]
    exact htend_cifs.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ hcifs_eq n hn⟩)
  have hS_eq_L : sftTopologicalPressure (FullRel ι) (t • oneDimGeometricPotential h) = L := by
    refine tendsto_nhds_unique hS_tend (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [sub_zero] using hL.sub h0_ct) (by simpa [add_zero] using hL.add h0_ct)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 := Real.log_le_log (mul_pos (inv_pos.mpr hCt_pos) (hpos_sum n)) (hZ_cmp n).1
      rw [Real.log_mul (inv_pos.mpr hCt_pos).ne' (hpos_sum n).ne', Real.log_inv] at h1
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le; rw [add_div, neg_div] at h2; linarith
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 := Real.log_le_log (sftPartitionSum_pos hM_smul n) (hZ_cmp n).2
      rw [Real.log_mul hCt_pos.ne' (hpos_sum n).ne'] at h1
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le; rw [add_div] at h2; linarith
  exact ⟨hP_eq ▸ EReal.coe_ne_top L, hP_eq ▸ EReal.coe_ne_bot L, hS_eq_L⟩

private lemma oneDimGeometricPotential_birkhoffRatio_abs_le {ι : Type*}
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (hφ_neg : ∀ y : OneSidedMarkovSpace (FullRel ι), oneDimGeometricPotential h y < Real.log ξ) :
    0 < -Real.log ξ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (y : OneSidedMarkovSpace (FullRel ι)),
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) n y ≤
        -(n : ℝ) * (-Real.log ξ) ∧
      |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n y /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) n y| ≤
        oneSidedSupNorm ψ / (-Real.log ξ) := by
  have hδφ_pos : 0 < -Real.log ξ := neg_pos.mpr (Real.log_neg hξ.1 hξ.2)
  refine ⟨hδφ_pos, fun n hn y ↦ ?_⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSφ_le : birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) n y ≤
      -(n : ℝ) * (-Real.log ξ) := by
    rw [birkhoffSum]
    exact (Finset.sum_le_sum fun k _ ↦ (hφ_neg _).le).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hSφ_neg : birkhoffSum (oneSidedMarkovShift (FullRel ι))
      (oneDimGeometricPotential h) n y < 0 := by linarith [mul_pos hn_pos hδφ_pos]
  have hSψ_le : |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n y| ≤
      (n : ℝ) * oneSidedSupNorm ψ := by
    rw [birkhoffSum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ abs_apply_le_oneSidedSupNorm hψ _).trans_eq (by simp))
  refine ⟨hSφ_le, ?_⟩; rw [abs_div, abs_of_neg hSφ_neg]
  exact (div_le_div₀ (mul_nonneg hn_pos.le (oneSidedSupNorm_nonneg ψ)) hSψ_le
    (mul_pos hn_pos hδφ_pos) (by linarith)).trans_eq (mul_div_mul_left _ _ hn_pos.ne')

private lemma birkhoffRatioLower_nonneg_of_gibbs {ι : Type*} [Finite ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ)
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ birkhoffRatioLower (oneDimGeometricPotential h) ψ := by
  have hne_i : Nonempty ι := inferInstance
  obtain ⟨c₁, hc₁, _, _, hb⟩ := hμ.exists_pos_mul_bounds
  obtain ⟨c, hc_pos, θ, hθ, hdec⟩ := hμ.exists_lt_one_cylinder_le hψ hρ
  obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let σ := oneSidedMarkovShift (FullRel ι)
  have hratio_nonneg : ∀ ω : OneSidedMarkovSpace (FullRel ι),
      0 ≤ Filter.liminf (fun n : ℕ ↦
        birkhoffSum σ ψ n ω / birkhoffSum σ (oneDimGeometricPotential h) n ω) atTop := fun ω ↦ by
    have hlogθ : Real.log θ < 0 := Real.log_neg hθ.1 hθ.2
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (c / c₁) / (-Real.log θ))
    have hevt : ∀ᶠ n : ℕ in atTop,
        0 ≤ birkhoffSum σ ψ n ω / birkhoffSum σ (oneDimGeometricPotential h) n ω := by
      refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hexp : Real.exp (birkhoffSum σ ψ n ω) ≤ (c / c₁) * θ ^ n := by
        have h1 : c₁ * Real.exp (birkhoffSum σ ψ n ω) ≤ c * θ ^ n := by
          simpa [zero_mul, zero_add] using (hb n ω).1.trans (hdec n (fun j : Fin n ↦ ω.1 j.1))
        exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)).trans_eq'
          (by field_simp [hc₁.ne']) |>.trans_eq (by ring)
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp, Real.log_mul (div_pos hc_pos hc₁).ne' (pow_pos hθ.1 n).ne',
        Real.log_pow] at hlog
      have hSψ_neg : birkhoffSum σ ψ n ω < 0 := by
        have hm := (div_lt_iff₀ (neg_pos.mpr hlogθ)).mp
          (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn)))
        linarith
      have hSφ_neg : birkhoffSum σ (oneDimGeometricPotential h) n ω < 0 := by
        rw [birkhoffSum]
        exact Finset.sum_neg (fun k _ ↦ (hφ_neg _).2) ⟨0, Finset.mem_range.mpr hn1⟩
      exact (div_pos_of_neg_of_neg hSψ_neg hSφ_neg).le
    obtain ⟨_, hbd⟩ :=
      oneDimGeometricPotential_birkhoffRatio_abs_le h hψ hξ fun y ↦ (hφ_neg y).1
    exact le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge ⟨oneSidedSupNorm ψ / (-Real.log ξ),
      eventually_atTop.mpr ⟨1, fun n hn ↦ (abs_le.mp (hbd n hn ω).2).2⟩⟩) hevt
  rw [birkhoffRatioLower_def]; exact Real.sInf_nonneg fun _ ⟨ω, hω⟩ ↦ hω ▸ hratio_nonneg ω

private lemma periodicSeq_wordToFin_eq {ι : Type*} {w : Word ι} (hw : 0 < w.length) :
    periodicSeq hw (wordToFin w) = periodicOneSidedSeq hw := by ext n; rfl

/-- **Upper pointwise dimension bound**: for a one-sided Gibbs measure `μ` of a `ρ`-Hölder
zero-pressure potential `ψ` (`P = 0`) and `x ∈ h.limitSet`, the lower pointwise dimension of the
pushforward `ν = μ.map (fun ω ↦ h.codingMap ω.1)` at `x` satisfies
`lowerPointwiseDim ν x ≤ ENNReal.ofReal (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)`. -/
theorem lowerPointwiseDim_le_birkhoffRatioUpper {ι : Type*} [Finite ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ)
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ h.limitSet) :
    lowerPointwiseDim (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) x ≤
      ENNReal.ofReal (birkhoffRatioUpper (oneDimGeometricPotential h) ψ) := by
  have hne_i : Nonempty ι := inferInstance
  let φ := oneDimGeometricPotential h; let σ := oneSidedMarkovShift (FullRel ι)
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1; let ν := μ.map π
  have hπ_m : Measurable π := measurable_codingMap_oneSided h
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
  have h_le := birkhoffRatioLower_le_birkhoffRatioUpper (max_lt hρφ.2 hρ.2)
    (hφ_hol.mono (le_max_left _ _)) (hψ.mono (le_max_right _ _)) fun y ↦ (hφ_neg y).2
  have hu_nn : 0 ≤ birkhoffRatioUpper φ ψ :=
    (birkhoffRatioLower_nonneg_of_gibbs h hμ hψ hρ).trans h_le
  rw [lowerPointwiseDim_le_ofReal_iff hu_nn]; intro t ht
  let t' := (birkhoffRatioUpper φ ψ + t) / 2
  have ht'_gt : birkhoffRatioUpper φ ψ < t' := by dsimp [t']; linarith
  have ht'_lt : t' < t := by dsimp [t']; linarith
  obtain ⟨ω₀, hω₀⟩ := hx; let ω : OneSidedMarkovSpace (FullRel ι) := ⟨ω₀, fun _ ↦ trivial⟩
  obtain ⟨hδφ_pos, hbd⟩ :=
    oneDimGeometricPotential_birkhoffRatio_abs_le h hψ hξ fun y ↦ (hφ_neg y).1
  let δφ := -Real.log ξ; let B := oneSidedSupNorm ψ / δφ
  have hbdd_sup : BddAbove (Set.range fun y : OneSidedMarkovSpace (FullRel ι) ↦
      Filter.limsup (fun n : ℕ ↦ birkhoffSum σ ψ n y / birkhoffSum σ φ n y) atTop) := by
    refine ⟨B, ?_⟩; rintro _ ⟨y, rfl⟩
    exact limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
      ⟨-B, eventually_atTop.mpr ⟨1, fun n hn ↦ (abs_le.mp (hbd n hn y).2).1⟩⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (abs_le.mp (hbd n hn y).2).2⟩)
  have hlimsup_lt : Filter.limsup (fun n : ℕ ↦ birkhoffSum σ ψ n ω / birkhoffSum σ φ n ω)
      atTop < t' :=
    lt_of_le_of_lt (by rw [birkhoffRatioUpper_def]; exact le_csSup hbdd_sup ⟨ω, rfl⟩) ht'_gt
  have hevt_rat : ∀ᶠ n : ℕ in atTop, birkhoffSum σ ψ n ω / birkhoffSum σ φ n ω < t' :=
    eventually_lt_of_limsup_lt hlimsup_lt ⟨B, eventually_atTop.mpr ⟨1, fun n hn ↦
      (abs_le.mp (hbd n hn ω).2).2⟩⟩
  obtain ⟨c₁, hc₁, _, _, hb⟩ := hμ.exists_pos_mul_bounds
  obtain ⟨Cd, hCd_ge1, hdiam_bds⟩ := exists_diam_wordMap_Icc_birkhoffSum_bounds h
  obtain ⟨Cpow, _, ξpow, hξpow, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  have hCd_pos : 0 < Cd := zero_lt_one.trans_le hCd_ge1; have ht_pos : 0 < t := hu_nn.trans_lt ht
  have hevt_exp : ∀ᶠ n : ℕ in atTop, (2 * Cd) ^ t ≤ c₁ * Real.exp ((t - t') * ((n : ℝ) * δφ)) := by
    have htend := Tendsto.const_mul_atTop hc₁ (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (mul_pos (sub_pos.mpr ht'_lt) hδφ_pos) tendsto_natCast_atTop_atTop))
    refine (htend.eventually_ge_atTop ((2 * Cd) ^ t)).mono fun n hn ↦ ?_
    dsimp only [Function.comp_apply] at hn
    rwa [show (t - t') * ((n : ℝ) * δφ) = (t - t') * δφ * (n : ℝ) by ring]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevt_rat.and (hevt_exp.and (eventually_ge_atTop 1)))
  have hCpow_tend : Tendsto (fun n : ℕ ↦ 2 * (Cpow * ξpow ^ n)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξpow.1.le hξpow.2))
  rw [(nhdsGT_basis 0).frequently_iff]; intro δ hδ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hCpow_tend.eventually (gt_mem_nhds hδ))
  let n := max N M₀; obtain ⟨hn_rat, hn_exp, hn1⟩ := hN n (le_max_left N M₀)
  let u : Word ι := List.ofFn fun j : Fin n ↦ ω.1 j.1
  let d_n := diam (wordMap Φ u '' Icc a b); let r_n := 2 * d_n
  have hd_bds := hdiam_bds u ω fun j ↦ by simp [u]
  have hu_len : u.length = n := by simp [u]
  rw [hu_len] at hd_bds
  have hd_pos : 0 < d_n := (mul_pos (inv_pos.mpr hCd_pos) (Real.exp_pos _)).trans_le hd_bds.1
  have hr_pos : 0 < r_n := mul_pos two_pos hd_pos
  have hr_lt_δ : r_n < δ :=
    (mul_le_mul_of_nonneg_left (by simpa [hu_len] using hdiam_pow u) zero_le_two).trans_lt
      (hM₀ n (le_max_right N M₀))
  refine ⟨r_n, ⟨hr_pos, hr_lt_δ⟩, ?_⟩
  have hSφ_le := (hbd n hn1 ω).1
  have hSφ_neg : birkhoffSum σ φ n ω < 0 := by linarith [mul_pos (Nat.cast_pos.mpr hn1) hδφ_pos]
  have hSψ_gt : t' * birkhoffSum σ φ n ω < birkhoffSum σ ψ n ω :=
    (div_lt_iff_of_neg hSφ_neg).mp hn_rat
  have hmul_pow : r_n ^ t ≤ c₁ * Real.exp (birkhoffSum σ ψ n ω) := by
    have hr_le : r_n ≤ (2 * Cd) * Real.exp (birkhoffSum σ φ n ω) := by
      dsimp [r_n]; linarith [hd_bds.2]
    calc r_n ^ t ≤ ((2 * Cd) * Real.exp (birkhoffSum σ φ n ω)) ^ t :=
          Real.rpow_le_rpow hr_pos.le hr_le ht_pos.le
      _ = (2 * Cd) ^ t * Real.exp (t * birkhoffSum σ φ n ω) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm _ t]
      _ ≤ (c₁ * Real.exp ((t - t') * ((n : ℝ) * δφ))) * Real.exp (t * birkhoffSum σ φ n ω) :=
          mul_le_mul_of_nonneg_right hn_exp (Real.exp_pos _).le
      _ ≤ (c₁ * Real.exp ((t - t') * (-birkhoffSum σ φ n ω))) *
            Real.exp (t * birkhoffSum σ φ n ω) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr ht'_lt).le)) hc₁.le)
            (Real.exp_pos _).le
      _ = c₁ * Real.exp (t' * birkhoffSum σ φ n ω) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ c₁ * Real.exp (birkhoffSum σ ψ n ω) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hSψ_gt.le) hc₁.le
  have hcyl_sub : oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ ω.1 j.1) ⊆ π ⁻¹' ball x r_n :=
    fun ω' hω' ↦ by
      have hseq : seqRestrict ω'.1 n = u := by
        rw [seqRestrict_eq_list_ofFn]; congr 1; ext j; exact hω' j
      have hm1 : π ω' ∈ wordMap Φ u '' Icc a b := by
        simpa [π, hseq] using h.codingMap_mem_wordMap_image ω'.1 n
      have hm2 : x ∈ wordMap Φ u '' Icc a b := by
        have hm := h.codingMap_mem_wordMap_image ω.1 n
        rw [seqRestrict_eq_list_ofFn] at hm; change x ∈ wordMap Φ u '' Icc a b; rwa [← hω₀]
      rw [Set.mem_preimage, mem_ball]
      exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X u).isBounded hm1 hm2).trans_lt
        (by dsimp [r_n]; linarith)
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hlo_enn : ENNReal.ofReal (c₁ * Real.exp (birkhoffSum σ ψ n ω)) ≤
      μ (oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ ω.1 j.1)) := by
    have h1 := ENNReal.ofReal_le_ofReal (by simpa [zero_mul, zero_add] using (hb n ω).1)
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at h1
  exact (ENNReal.ofReal_le_ofReal hmul_pow).trans (hlo_enn.trans
    ((measure_mono hcyl_sub).trans (Measure.map_apply hπ_m isOpen_ball.measurableSet).symm.le))

/-- **Lower pointwise dimension bound**: for a one-sided Gibbs measure `μ` of a `ρ`-Hölder
zero-pressure potential `ψ` (`P = 0`) and any `x : ℝ`, the lower pointwise dimension of the
pushforward `ν = μ.map (fun ω ↦ h.codingMap ω.1)` at `x` satisfies
`ENNReal.ofReal (birkhoffRatioLower (oneDimGeometricPotential h) ψ) ≤ lowerPointwiseDim ν x`. -/
theorem birkhoffRatioLower_le_lowerPointwiseDim {ι : Type*} [Finite ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ)
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    ENNReal.ofReal (birkhoffRatioLower (oneDimGeometricPotential h) ψ) ≤
      lowerPointwiseDim (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) x := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι; have hprob : IsProbabilityMeasure μ := hμ.1
  let φ := oneDimGeometricPotential h; let σ := oneSidedMarkovShift (FullRel ι)
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1; let ν := μ.map π
  have hπ_m : Measurable π := measurable_codingMap_oneSided h
  have h_pos_imp : ∀ t : ℝ, 0 < t → t < birkhoffRatioLower φ ψ →
      ENNReal.ofReal t ≤ lowerPointwiseDim ν x := by
    intro t ht_pos ht_lt
    obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
    obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
    have hIcc_eq := Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios
      (lt_of_lt_of_le hρφ.1 (le_max_left _ _)) (max_lt hρφ.2 hρ.2)
      (hφ_hol.mono (le_max_left _ _)) (hψ.mono (le_max_right _ _)) (fun y ↦ (hφ_neg y).2) 1
    obtain ⟨_, _, c₂, hc₂, hb⟩ := hμ.exists_pos_mul_bounds
    obtain ⟨Cd, hCd_ge1, hdiam_per⟩ := exists_diam_wordMap_Icc_periodic_birkhoffSum_bounds h
    have hCd_pos : 0 < Cd := zero_lt_one.trans_le hCd_ge1
    have hcyl_pow : ∀ u : Word ι, 1 ≤ u.length →
        μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ≤
          (c₂ * Cd ^ t) * diam (wordMap Φ u '' Icc a b) ^ t := fun u hu ↦ by
      let w : Fin u.length → ι := wordToFin u; let p := periodicSeq hu w
      have hp_Icc : birkhoffSum σ ψ u.length p / birkhoffSum σ φ u.length p ∈
          Icc (birkhoffRatioLower φ ψ) (birkhoffRatioUpper φ ψ) :=
        hIcc_eq ▸ subset_closure ⟨u.length, hu, hu, w, rfl⟩
      have hSφ_neg : birkhoffSum σ φ u.length p < 0 := by
        rw [birkhoffSum]
        exact Finset.sum_neg (fun k _ ↦ (hφ_neg _).2) ⟨0, Finset.mem_range.mpr hu⟩
      have hSψ_le := (le_div_iff_of_neg hSφ_neg).mp (ht_lt.trans_le hp_Icc.1).le
      rw [show oneSidedCylinder (FullRel ι) (wordToFin u) =
          oneSidedCylinder (FullRel ι) (fun j : Fin u.length ↦ p.1 j.1) by
        ext y; simp [p, w, mem_oneSidedCylinder_iff, Nat.mod_eq_of_lt]]
      have hμ_le := ((by simpa [zero_mul, zero_add] using (hb u.length p).2 :
          μ.real _ ≤ c₂ * Real.exp (birkhoffSum σ ψ u.length p))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hSψ_le) hc₂.le)
      have hdiam_p := (hdiam_per u hu).1; rw [← periodicSeq_wordToFin_eq hu] at hdiam_p
      change Cd⁻¹ * Real.exp (birkhoffSum σ φ u.length p) ≤ _ at hdiam_p
      have hexp_le : Real.exp (birkhoffSum σ φ u.length p) ≤ Cd * diam (wordMap Φ u '' Icc a b) :=
        (mul_le_mul_of_nonneg_left hdiam_p hCd_pos.le).trans_eq' (by field_simp [hCd_pos.ne'])
      exact (hμ_le.trans_eq (by rw [mul_comm t, Real.exp_mul])).trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_pos _).le hexp_le ht_pos.le)
          hc₂.le).trans_eq (by rw [Real.mul_rpow hCd_pos.le diam_nonneg]; ring))
    obtain ⟨Dx, hDx_ge1, hdiam_x⟩ := h.exists_diam_image_X_bounds
    obtain ⟨K, hK_ge1, hbdp⟩ := h.bdp
    have hDx_pos : 0 < Dx := zero_lt_one.trans_le hDx_ge1
    have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
    let dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ derivSupNorm Φ V [i]
    have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ h.derivSupNorm_pos [i]
    let cstep : ℝ := Dx⁻¹ * K⁻¹ * Dx⁻¹ * dmin; have hcstep_pos : 0 < cstep := by positivity
    let Mcard : ℕ := Nat.ceil (4 / cstep); have hab : a < b := h.lt_of_Icc
    obtain ⟨Cpow, _, ξpow, hξpow, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
    refine ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow
      (C := (Mcard : ℝ) * (c₂ * Cd ^ t)) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hab) one_pos)] with r hr
    have hr_pos : 0 < r := hr.1
    let IsMinWord : Word ι → Prop := fun u ↦
      (ball x r ∩ (wordMap Φ u '' Icc a b)).Nonempty ∧ diam (wordMap Φ u '' Icc a b) < r ∧
      ∀ k < u.length, r ≤ diam (wordMap Φ (u.take k) '' Icc a b)
    have hmin_len_pos : ∀ u : Word ι, IsMinWord u → 1 ≤ u.length := fun u hu ↦ by
      by_contra h0; have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega); subst hu0
      linarith [hu.2.1, show diam (wordMap Φ [] '' Icc a b) = b - a by
        rw [wordMap_nil, image_id, Real.diam_Icc hab.le], hr.2.trans_le (min_le_left _ _)]
    have hCpow_tend : Tendsto (fun n : ℕ ↦ Cpow * ξpow ^ n) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hξpow.1.le hξpow.2)
    obtain ⟨N₀, hN₀⟩ := (hCpow_tend.eventually (gt_mem_nhds hr_pos)).exists
    have hmin_len_le : ∀ u : Word ι, IsMinWord u → u.length ≤ N₀ := fun u hu ↦ by
      have hu1 := hmin_len_pos u hu; have hprev := hu.2.2 (u.length - 1) (by omega)
      have hpow := hdiam_pow (u.take (u.length - 1)); simp only [List.length_take] at hpow
      by_contra hgt
      have hC0 : 0 ≤ Cpow := by
        by_contra hCneg; push Not at hCneg
        linarith [diam_nonneg (s := wordMap Φ (u.take (u.length - 1)) '' Icc a b),
          mul_neg_of_neg_of_pos hCneg (pow_pos hξpow.1 (min (u.length - 1) u.length))]
      have hmin : min (u.length - 1) u.length = u.length - 1 := by omega
      linarith [hmin ▸ hpow, mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hξpow.1.le hξpow.2.le (by omega : N₀ ≤ u.length - 1)) hC0]
    have hfin_words : {u : Word ι | IsMinWord u}.Finite :=
      Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Finset.range (N₀ + 1)))
        fun n _ ↦ Set.finite_range fun f : Fin n → ι ↦ List.ofFn f) fun u hu ↦
        mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (hmin_len_le u hu)))
          ⟨fun j ↦ u[j.1], List.ext_getElem (by simp) fun j hj _ ↦ by simp⟩
    let Sr : Finset (Word ι) := hfin_words.toFinset
    have hSr_mem : ∀ {u}, u ∈ Sr ↔ IsMinWord u := fun {u} ↦ hfin_words.mem_toFinset
    have hpair : (Sr : Set (Word ι)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u := by
      have hnot_pre : ∀ {u₀ v₀ : Word ι},
          IsMinWord u₀ → IsMinWord v₀ → u₀ ≠ v₀ → ¬ u₀ <+: v₀ :=
        fun {u₀ v₀} hu₀ hv₀ huv₀ ⟨t, ht⟩ ↦ by
          have hlt : u₀.length < v₀.length := by
            by_contra hge; have ht0 : t = [] := List.length_eq_zero_iff.mp
              (by have := congrArg List.length ht; simp at this; omega)
            exact huv₀ (by simpa [ht0] using ht)
          have := hv₀.2.2 u₀.length hlt; rw [← ht, List.take_left' rfl] at this
          linarith [hu₀.2.1]
      exact fun u hu v hv huv ↦ ⟨hnot_pre (hSr_mem.mp hu) (hSr_mem.mp hv) huv,
        hnot_pre (hSr_mem.mp hv) (hSr_mem.mp hu) huv.symm⟩
    have hdiam_ge : ∀ u ∈ Sr, cstep * r ≤ diam (wordMap Φ u '' Icc a b) := fun u hu ↦ by
      have hu' := hSr_mem.mp hu; have hu1 := hmin_len_pos u hu'
      let v := u.take (u.length - 1); let i := u[u.length - 1]'(by omega)
      have huv : u = v ++ [i] := List.ext_getElem (by simp [v]; omega) fun j hj _ ↦ by
        by_cases hjm : j < u.length - 1
        · simp [v, List.getElem_append_left, hjm]
        · have hjeq : j = u.length - 1 := by omega
          subst hjeq; simp [v, i]
      have hv_norm : Dx⁻¹ * r ≤ derivSupNorm Φ V v :=
        (mul_le_mul_of_nonneg_left (hu'.2.2 (u.length - 1) (by omega))
          (inv_nonneg.mpr hDx_pos.le)).trans ((inv_mul_le_iff₀ hDx_pos).mpr (hdiam_x v).2)
      calc cstep * r = Dx⁻¹ * (K⁻¹ * (Dx⁻¹ * r) * dmin) := by dsimp [cstep]; ring
        _ ≤ Dx⁻¹ * (K⁻¹ * derivSupNorm Φ V v * derivSupNorm Φ V [i]) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hv_norm
              (inv_nonneg.mpr hK_pos.le)) (Finset.inf'_le _ (Finset.mem_univ i)) hdmin_pos.le
              (mul_nonneg (inv_nonneg.mpr hK_pos.le) (derivSupNorm_nonneg Φ V v)))
              (inv_nonneg.mpr hDx_pos.le)
        _ ≤ Dx⁻¹ * derivSupNorm Φ V u := by
            rw [huv]; exact mul_le_mul_of_nonneg_left
              (h.le_derivSupNorm_append hK_pos hbdp v [i]) (inv_nonneg.mpr hDx_pos.le)
        _ ≤ diam (wordMap Φ u '' Icc a b) := (hdiam_x u).1
    have hcard_le : Sr.card ≤ Mcard := by
      let sEnd : Word ι → ℝ := fun u ↦ min (wordMap Φ u a) (wordMap Φ u b)
      let tEnd : Word ι → ℝ := fun u ↦ max (wordMap Φ u a) (wordMap Φ u b)
      have hdisj : (Sr : Set (Word ι)).PairwiseDisjoint fun u ↦ Ioo (sEnd u) (tEnd u) :=
        fun u hu v hv huv ↦ by
          dsimp only [Function.onFun]
          rw [← h.wordMap_image_Ioo_eq_Ioo u, ← h.wordMap_image_Ioo_eq_Ioo v, ← interior_Icc]
          exact h.wordMap_osc_pairwise (hpair hu hv huv)
      have hsub_4r : ∀ u ∈ Sr, Ioo (sEnd u) (tEnd u) ⊆ Ioo (x - 2 * r) (x + 2 * r) := fun u hu ↦ by
        have hu' := hSr_mem.mp hu; obtain ⟨y, hy_ball, hy_im⟩ := hu'.1
        have hy_Icc : y ∈ Icc (sEnd u) (tEnd u) := by rwa [← h.wordMap_image_Icc_eq_Icc u]
        have hlen_lt : tEnd u - sEnd u < r := by
          rw [← Real.diam_Icc (min_le_max : sEnd u ≤ tEnd u), ← h.wordMap_image_Icc_eq_Icc u]
          exact hu'.2.1
        have hy_ball' := abs_lt.mp (Real.dist_eq y x ▸ mem_ball.mp hy_ball)
        exact fun z hz ↦ ⟨by linarith [hz.1, hy_Icc.2, hy_ball'.1, hlen_lt],
          by linarith [hz.2, hy_Icc.1, hy_ball'.2, hlen_lt]⟩
      have hsum_enn : ∑ _u ∈ Sr, ENNReal.ofReal (cstep * r) ≤ ENNReal.ofReal (4 * r) :=
        (Finset.sum_le_sum fun u hu ↦ by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by
            rw [← Real.diam_Icc (min_le_max : sEnd u ≤ tEnd u), ← h.wordMap_image_Icc_eq_Icc u]
            exact hdiam_ge u hu)).trans
          ((measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo).symm ▸
            (measure_mono (iUnion₂_subset hsub_4r)).trans_eq
              (by rw [Real.volume_Ioo]; congr 1; ring))
      have hsum_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (mul_pos hcstep_pos hr_pos).le,
        ENNReal.toReal_ofReal (by positivity)] at hsum_real
      exact Nat.cast_le.mp (((le_div_iff₀ hcstep_pos).mpr
        (le_of_mul_le_mul_right (by linarith) hr_pos)).trans (Nat.le_ceil (4 / cstep)))
    have hcov : π ⁻¹' ball x r ⊆ ⋃ u ∈ Sr, oneSidedCylinder (FullRel ι) (wordToFin u) := by
      intro ω hω
      have hex_n : ∃ n : ℕ, diam (wordMap Φ (seqRestrict ω.1 n) '' Icc a b) < r :=
        (hCpow_tend.eventually (gt_mem_nhds hr_pos)).mono (fun n hn ↦ by
          have := hdiam_pow (seqRestrict ω.1 n)
          rw [length_seqRestrict] at this; exact this.trans_lt hn) |>.exists
      let k₀ := Nat.find hex_n; let u := seqRestrict ω.1 k₀
      have hu_mem : u ∈ Sr := by
        rw [hSr_mem]
        refine ⟨⟨π ω, hω, h.codingMap_mem_wordMap_image ω.1 k₀⟩, Nat.find_spec hex_n, fun k hk ↦ ?_⟩
        have hlen_k : k < k₀ := by simpa [u, length_seqRestrict] using hk
        have htake : u.take k = seqRestrict ω.1 k := by
          rw [show u = seqRestrict ω.1 k₀ from rfl, seqRestrict_eq_list_ofFn,
            seqRestrict_eq_list_ofFn]
          exact List.ext_getElem (by simp [hlen_k.le]) fun j hj _ ↦ by simp
        rw [htake]; exact not_lt.mp (Nat.find_min hex_n hlen_k)
      refine mem_iUnion₂.mpr ⟨u, hu_mem, fun j ↦ ?_⟩
      simp [u, seqRestrict_eq_list_ofFn, wordToFin_apply]
    have hν_real : μ.real (π ⁻¹' ball x r) ≤ (Mcard : ℝ) * (c₂ * Cd ^ t) * r ^ t := by
      have h_enn : μ (π ⁻¹' ball x r) ≤ ∑ u ∈ Sr, μ (oneSidedCylinder (FullRel ι) (wordToFin u)) :=
        (measure_mono hcov).trans
          (measure_biUnion_finset_le (μ := μ) Sr fun u ↦ oneSidedCylinder (FullRel ι) (wordToFin u))
      have h_sum_real : μ.real (π ⁻¹' ball x r) ≤
          ∑ u ∈ Sr, μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := by
        simp_rw [Measure.real_def]; rw [← ENNReal.toReal_sum fun u _ ↦ measure_ne_top μ _]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun u _ ↦ measure_ne_top μ _) h_enn
      calc μ.real (π ⁻¹' ball x r)
          ≤ ∑ u ∈ Sr, μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := h_sum_real
        _ ≤ ∑ u ∈ Sr, (c₂ * Cd ^ t) * diam (wordMap Φ u '' Icc a b) ^ t :=
            Finset.sum_le_sum fun u hu ↦ hcyl_pow u (hmin_len_pos u (hSr_mem.mp hu))
        _ ≤ ∑ _u ∈ Sr, (c₂ * Cd ^ t) * r ^ t := Finset.sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow diam_nonneg
              (hSr_mem.mp hu).2.1.le ht_pos.le) (by positivity)
        _ ≤ (Mcard : ℝ) * ((c₂ * Cd ^ t) * r ^ t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = (Mcard : ℝ) * (c₂ * Cd ^ t) * r ^ t := by ring
    calc ν (ball x r) = μ (π ⁻¹' ball x r) := Measure.map_apply hπ_m isOpen_ball.measurableSet
      _ = ENNReal.ofReal (μ.real (π ⁻¹' ball x r)) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((Mcard : ℝ) * (c₂ * Cd ^ t) * r ^ t) := ENNReal.ofReal_le_ofReal hν_real
  by_cases hα_nn : birkhoffRatioLower φ ψ ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hα_nn]; exact zero_le
  push Not at hα_nn
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_le
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  have halt : a.toReal < birkhoffRatioLower φ ψ := by
    rw [← ENNReal.toReal_ofReal hα_nn.le]
    exact (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha
  rw [← ENNReal.ofReal_toReal hatop]; exact h_pos_imp a.toReal (ENNReal.toReal_pos ha0 hatop) halt

/-- For any `α` outside the closed Birkhoff-ratio interval `[α₋, α₊]`, the lower pointwise
dimension `α`-level set of the Gibbs coding pushforward `ν = μ.map (fun ω ↦ h.codingMap ω.1)` is
empty. -/
theorem lowerPointwiseDimLevelSet_map_codingMap_eq_empty_of_notMem_Icc {ι : Type*} [Finite ι]
    [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ)
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : α ∉ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) :
    lowerPointwiseDimLevelSet
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α = ∅ := by
  let ν := μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)
  by_cases hneg : α < 0
  · exact lowerPointwiseDimLevelSet_eq_empty_of_neg ν hneg
  push Not at hneg
  ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
  have hx_supp : x ∈ ν.support := lowerPointwiseDimLevelSet_subset_support ν α hx
  rw [support_map_codingMap_eq_limitSet h hμ] at hx_supp
  have hdim : lowerPointwiseDim ν x = ENNReal.ofReal α :=
    (mem_lowerPointwiseDimLevelSet_iff_of_nonneg hneg).mp hx
  have hα_lo : birkhoffRatioLower (oneDimGeometricPotential h) ψ ≤ α :=
    (ENNReal.ofReal_le_ofReal_iff hneg).mp
      (hdim ▸ birkhoffRatioLower_le_lowerPointwiseDim h hμ hψ hρ x)
  have hne_i : Nonempty ι := inferInstance
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨ξ, _, hφ_neg⟩ := oneDimGeometricPotential_neg h
  have hu_nn : 0 ≤ birkhoffRatioUpper (oneDimGeometricPotential h) ψ :=
    (birkhoffRatioLower_nonneg_of_gibbs h hμ hψ hρ).trans
      (birkhoffRatioLower_le_birkhoffRatioUpper (max_lt hρφ.2 hρ.2)
        (hφ_hol.mono (le_max_left _ _)) (hψ.mono (le_max_right _ _)) fun y ↦ (hφ_neg y).2)
  have hα_hi : α ≤ birkhoffRatioUpper (oneDimGeometricPotential h) ψ :=
    (ENNReal.ofReal_le_ofReal_iff hu_nn).mp
      (hdim ▸ lowerPointwiseDim_le_birkhoffRatioUpper h hμ hψ hρ hx_supp)
  exact hα ⟨hα_lo, hα_hi⟩

end PressureAndPointwiseDim

end Dynamics
