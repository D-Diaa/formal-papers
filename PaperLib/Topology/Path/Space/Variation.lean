module

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Topology.PathSpace.Moore.FreeLoop
public import TauCeti.Topology.PathSpace.Moore.Truncate

import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Closed Embeddings, Metric Variation, and Arzelà–Ascoli Compactness on Moore Path Spaces

Point-set separation transfer, Hausdorff closed-subspace embeddings, extended geometric length
(`eLength`), bounded-variation calculus, lower semicontinuity, Arzelà–Ascoli compactness, and
Euclidean sharpness counterexamples for `TauCeti.MoorePath`, `TauCeti.MooreFreeLoopSpace`, and
`TauCeti.MooreLoopSpace`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.MoorePath.eLength`: extended geometric length `eVariationOn γ (Set.Icc 0 γ.length)`
  of a stopped Moore path.
- `PaperLib.MooreFreeLoopSpace.eLength`: extended geometric length of a free Moore loop via its
  underlying Moore path.
- `PaperLib.MooreLoopSpace.eLength`: extended geometric length of a based Moore loop via its
  underlying Moore path.
- `PaperLib.MoorePath.rampPath`: canonical affine ramp Moore path `t ↦ min (t : ℝ) 1` of
  duration `1` in `ℝ`.
- `PaperLib.MooreLoopSpace.oscLoop`: oscillatory unit-duration based Moore loops
  `t ↦ (1 - cos (2π (n + 1) min(t, 1))) / (n + 1)` in `ℝ`.

## Main results

- **Separation and closed embeddings**:
  `PaperLib.MoorePath.range_refl`, `PaperLib.MoorePath.isClosedEmbedding_refl`,
  `PaperLib.MoorePath.t0Space_iff` .. `PaperLib.MoorePath.t3Space_iff`,
  `PaperLib.MooreFreeLoopSpace.t0Space_iff` .. `PaperLib.MooreFreeLoopSpace.t3Space_iff`,
  `PaperLib.MooreLoopSpace.instT0Space` .. `PaperLib.MooreLoopSpace.instT3Space`,
  `PaperLib.MoorePath.range_length_toContinuousMap`,
  `PaperLib.MoorePath.isClosedEmbedding_length_toContinuousMap`,
  `PaperLib.MooreFreeLoopSpace.range_toMoorePath`,
  `PaperLib.MooreFreeLoopSpace.isClosedEmbedding_toMoorePath`,
  `PaperLib.MooreLoopSpace.range_toMoorePath`,
  `PaperLib.MooreLoopSpace.isClosedEmbedding_toFreeLoop`,
  `PaperLib.MooreLoopSpace.isClosedEmbedding_toMoorePath`.
- **Extended geometric length calculus**:
  `PaperLib.MoorePath.truncate_truncate`, `PaperLib.MoorePath.drop_drop`,
  `PaperLib.MoorePath.eVariationOn_Icc_of_length_le`,
  `PaperLib.MoorePath.eVariationOn_univ`, `PaperLib.MoorePath.eLength_refl`,
  `PaperLib.MoorePath.eLength_constOfLength`,
  `PaperLib.MoorePath.edist_apply_le_eLength`,
  `PaperLib.MoorePath.edist_source_target_le_eLength`,
  `PaperLib.MoorePath.eLength_eq_zero_iff`,
  `PaperLib.MoorePath.eLength_eq_zero_iff_eq_constOfLength`,
  `PaperLib.MoorePath.eLength_trans`, `PaperLib.MoorePath.eLength_symm`,
  `PaperLib.MoorePath.eLength_rescale`, `PaperLib.MoorePath.eLength_rescale_zero`,
  `PaperLib.MoorePath.eVariationOn_toUnitPath_univ`,
  `PaperLib.MoorePath.eLength_ofUnitPath`,
  `PaperLib.MoorePath.eLength_truncate_add_eLength_drop`,
  `PaperLib.MoorePath.monotone_eLength_truncate`,
  `PaperLib.MoorePath.antitone_eLength_drop`,
  `PaperLib.LipschitzWith.eLength_map_le`, `PaperLib.LipschitzWith.eLength_le`,
  `PaperLib.Isometry.eLength_map`,
  `PaperLib.MooreFreeLoopSpace.eLength_toMoorePath`,
  `PaperLib.MooreFreeLoopSpace.eLength_const`,
  `PaperLib.MooreLoopSpace.eLength_toMoorePath`,
  `PaperLib.MooreLoopSpace.eLength_toFreeLoop`,
  `PaperLib.MooreLoopSpace.eLength_one`,
  `PaperLib.MooreLoopSpace.eLength_constOfLength`,
  `PaperLib.MooreLoopSpace.eLength_mul`.
- **Semicontinuity, closed loci, and Arzelà–Ascoli compactness**:
  `PaperLib.MoorePath.lowerSemicontinuous_eLength`,
  `PaperLib.MooreFreeLoopSpace.lowerSemicontinuous_eLength`,
  `PaperLib.MooreLoopSpace.lowerSemicontinuous_eLength`,
  `PaperLib.MoorePath.isClosed_setOf_eLength_le`,
  `PaperLib.MooreFreeLoopSpace.isClosed_setOf_eLength_le`,
  `PaperLib.MooreLoopSpace.isClosed_setOf_eLength_le`,
  `PaperLib.MoorePath.isClosed_setOf_lipschitzWith`,
  `PaperLib.MooreFreeLoopSpace.isClosed_setOf_lipschitzWith`,
  `PaperLib.MooreLoopSpace.isClosed_setOf_lipschitzWith`,
  `PaperLib.MoorePath.isCompact_setOf_source_mem_and_length_le_and_lipschitzWith`,
  `PaperLib.MooreFreeLoopSpace.isCompact_setOf_basepoint_mem_and_length_le_and_lipschitzWith`,
  `PaperLib.MooreLoopSpace.isCompact_setOf_length_le_and_lipschitzWith`.
- **Unit-speed comparison and sharpness counterexamples on `ℝ`**:
  `PaperLib.MoorePath.lipschitzWith_one_of_hasUnitSpeedOn`,
  `PaperLib.MoorePath.eLength_of_hasUnitSpeedOn`,
  `PaperLib.MoorePath.lipschitzWith_rampPath`, `PaperLib.MoorePath.eLength_rampPath`,
  `PaperLib.MooreLoopSpace.tendsto_oscLoop`,
  `PaperLib.MooreLoopSpace.four_le_eLength_oscLoop`,
  `PaperLib.MooreLoopSpace.not_upperSemicontinuous_eLength`,
  `PaperLib.MooreLoopSpace.not_continuous_eLength`,
  `PaperLib.MooreLoopSpace.not_isClosed_setOf_length_le_eLength`,
  `PaperLib.MooreFreeLoopSpace.not_upperSemicontinuous_eLength`,
  `PaperLib.MooreFreeLoopSpace.not_continuous_eLength`,
  `PaperLib.MooreFreeLoopSpace.not_isClosed_setOf_length_le_eLength`,
  `PaperLib.MoorePath.not_upperSemicontinuous_eLength`,
  `PaperLib.MoorePath.not_continuous_eLength`,
  `PaperLib.MoorePath.not_isClosed_setOf_length_le_eLength`,
  `PaperLib.MooreLoopSpace.not_isCompact_setOf_lipschitzWith_zero`,
  `PaperLib.MoorePath.not_isCompact_univ_source_length_le_zero_lipschitzWith_zero`,
  `PaperLib.MooreLoopSpace.not_isCompact_setOf_length_le_one_and_mem_Icc`.

## References

- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics 33, American Mathematical Society, 2001 (`doi:10.1090/gsm/033`).
- L. Ambrosio and P. Tilli, *Topics on Analysis in Metric Spaces*, Oxford Lecture Series in
  Mathematics and Its Applications 25, Oxford University Press, 2004
  (`doi:10.1093/oso/9780198529385.001.0001`).
- R. Engelking, *General Topology*, Sigma Series in Pure Mathematics 6, Heldermann Verlag, 1989
  (`ISBN 3-88538-006-4`).
- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer, 1996
  (`doi:10.1007/978-3-642-62010-2`).
- E. H. Spanier, *Algebraic Topology*, Springer, 1981 (`doi:10.1007/978-1-4684-9322-1`).

## Tags

Moore path space, free Moore loop space, based Moore loop space, closed embedding,
total variation, geometric length, lower semicontinuity, Arzelà–Ascoli
-/

public noncomputable section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal unitInterval

namespace PaperLib

/-! ### Separation transfer and Hausdorff closed embeddings -/

namespace MoorePath
open TauCeti.MoorePath
section TopologicalSpace
variable {X : Type*} [TopologicalSpace X]
/-- Duration-zero constant Moore paths are precisely the Moore paths of duration `0`. -/
theorem range_refl : Set.range (refl : X → MoorePath X) = {γ | γ.length = 0} := by
  ext γ; exact ⟨by rintro ⟨x, rfl⟩; exact length_refl x,
    fun h ↦ ⟨γ.source, (eq_refl_of_length_eq_zero h).symm⟩⟩

/-- Unconditionally on `X`, `refl : X → MoorePath X` is a closed embedding (section of `source`). -/
theorem isClosedEmbedding_refl : IsClosedEmbedding (refl : X → MoorePath X) where
  toIsEmbedding := .of_leftInverse source_refl continuous_source continuous_refl
  isClosed_range := by rw [range_refl]; exact isClosed_eq continuous_length continuous_const

/-- Stopped Moore paths in a `T₀` space form a `T₀` space. -/
scoped instance instT0Space [T0Space X] : T0Space (MoorePath X) :=
  isEmbedding_length_toContinuousMap.t0Space

/-- Stopped Moore paths in a `T₁` space form a `T₁` space. -/
scoped instance instT1Space [T1Space X] : T1Space (MoorePath X) :=
  isEmbedding_length_toContinuousMap.t1Space

/-- Stopped Moore paths in a Hausdorff space form a Hausdorff space. -/
scoped instance instT2Space [T2Space X] : T2Space (MoorePath X) :=
  isEmbedding_length_toContinuousMap.t2Space

/-- Stopped Moore paths in a regular space form a regular space. -/
scoped instance instRegularSpace [RegularSpace X] : RegularSpace (MoorePath X) :=
  isEmbedding_length_toContinuousMap.regularSpace

/-- Stopped Moore paths in a `T₃` space form a `T₃` space. -/
scoped instance instT3Space [T3Space X] : T3Space (MoorePath X) :=
  isEmbedding_length_toContinuousMap.t3Space

/-- `MoorePath X` satisfies `T₀` if and only if `X` does. -/
theorem t0Space_iff : T0Space (MoorePath X) ↔ T0Space X :=
  ⟨fun _ ↦ isClosedEmbedding_refl.isEmbedding.t0Space, fun _ ↦ inferInstance⟩

/-- `MoorePath X` satisfies `T₁` if and only if `X` does. -/
theorem t1Space_iff : T1Space (MoorePath X) ↔ T1Space X :=
  ⟨fun _ ↦ isClosedEmbedding_refl.isEmbedding.t1Space, fun _ ↦ inferInstance⟩

/-- `MoorePath X` is Hausdorff (`T₂`) if and only if `X` is Hausdorff. -/
theorem t2Space_iff : T2Space (MoorePath X) ↔ T2Space X :=
  ⟨fun _ ↦ isClosedEmbedding_refl.isEmbedding.t2Space, fun _ ↦ inferInstance⟩

/-- `MoorePath X` is regular if and only if `X` is regular. -/
theorem regularSpace_iff : RegularSpace (MoorePath X) ↔ RegularSpace X :=
  ⟨fun _ ↦ isClosedEmbedding_refl.isEmbedding.regularSpace, fun _ ↦ inferInstance⟩

/-- `MoorePath X` is `T₃` if and only if `X` is `T₃`. -/
theorem t3Space_iff : T3Space (MoorePath X) ↔ T3Space X :=
  ⟨fun _ ↦ isClosedEmbedding_refl.isEmbedding.t3Space, fun _ ↦ inferInstance⟩

/-- Range of `γ ↦ (γ.length, γ.toContinuousMap)` via `f (max t ℓ) = f ℓ` (`∀ t : ℝ≥0`). -/
theorem range_length_toContinuousMap :
    Set.range (fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap)) =
      {p : ℝ≥0 × C(ℝ≥0, X) | ∀ t : ℝ≥0, p.2 (max t p.1) = p.2 p.1} := by
  ext ⟨ℓ, f⟩
  refine ⟨by rintro ⟨γ, h⟩ t; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
             exact (γ.apply_of_length_le (le_max_right t γ.length)).trans γ.target_def,
    fun hp ↦ ⟨{ toContinuousMap := f, length := ℓ, apply_of_length_le' := fun t ht ↦ ?_ }, rfl⟩⟩
  change f t = f ℓ; simpa only [max_eq_left ht] using hp t

/-- When `X` is Hausdorff, `γ ↦ (γ.length, γ.toContinuousMap)` is a closed embedding. -/
theorem isClosedEmbedding_length_toContinuousMap [T2Space X] :
    IsClosedEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap) where
  toIsEmbedding := isEmbedding_length_toContinuousMap
  isClosed_range := by
    rw [range_length_toContinuousMap, (by ext p; simp :
      {p : ℝ≥0 × C(ℝ≥0, X) | ∀ t : ℝ≥0, p.2 (max t p.1) = p.2 p.1} =
        ⋂ t : ℝ≥0, {p : ℝ≥0 × C(ℝ≥0, X) | p.2 (max t p.1) = p.2 p.1})]
    exact isClosed_iInter fun t ↦ isClosed_eq
      (ContinuousEval.continuous_eval.comp
        (continuous_snd.prodMk (continuous_const.max continuous_fst)))
      (ContinuousEval.continuous_eval.comp (continuous_snd.prodMk continuous_fst))

/-- Iterated truncation of a Moore path simplifies to truncating at `min s₁ s₂`. -/
@[scoped simp, grind =] theorem truncate_truncate (γ : MoorePath X) (s₁ s₂ : ℝ≥0) :
    (γ.truncate s₂).truncate s₁ = γ.truncate (min s₁ s₂) :=
  ext (by simp [min_assoc]) fun t ↦ by simp [min_assoc]

/-- Iterated dropping of a Moore path simplifies to dropping `s₁ + s₂`. -/
@[scoped simp, grind =] theorem drop_drop (γ : MoorePath X) (s₁ s₂ : ℝ≥0) :
    (γ.drop s₁).drop s₂ = γ.drop (s₁ + s₂) :=
  ext (by simp [tsub_tsub]) fun t ↦ by simp [add_assoc]
end TopologicalSpace
end MoorePath

namespace MooreFreeLoopSpace
open TauCeti.MooreFreeLoopSpace
section TopologicalSpace
open scoped MoorePath
variable {X : Type*} [TopologicalSpace X]
/-- Free Moore loops in a `T₀` space form a `T₀` space. -/
scoped instance instT0Space [T0Space X] : T0Space (MooreFreeLoopSpace X) :=
  isEmbedding_toMoorePath.t0Space

/-- Free Moore loops in a `T₁` space form a `T₁` space. -/
scoped instance instT1Space [T1Space X] : T1Space (MooreFreeLoopSpace X) :=
  isEmbedding_toMoorePath.t1Space

/-- Free Moore loops in a Hausdorff space form a Hausdorff space. -/
scoped instance instT2Space [T2Space X] : T2Space (MooreFreeLoopSpace X) :=
  isEmbedding_toMoorePath.t2Space

/-- Free Moore loops in a regular space form a regular space. -/
scoped instance instRegularSpace [RegularSpace X] : RegularSpace (MooreFreeLoopSpace X) :=
  isEmbedding_toMoorePath.regularSpace

/-- Free Moore loops in a `T₃` space form a `T₃` space. -/
scoped instance instT3Space [T3Space X] : T3Space (MooreFreeLoopSpace X) :=
  isEmbedding_toMoorePath.t3Space

/-- `MooreFreeLoopSpace X` satisfies `T₀` if and only if `X` does. -/
theorem t0Space_iff : T0Space (MooreFreeLoopSpace X) ↔ T0Space X :=
  ⟨fun _ ↦ isClosedEmbedding_const.isEmbedding.t0Space, fun _ ↦ inferInstance⟩

/-- `MooreFreeLoopSpace X` satisfies `T₁` if and only if `X` does. -/
theorem t1Space_iff : T1Space (MooreFreeLoopSpace X) ↔ T1Space X :=
  ⟨fun _ ↦ isClosedEmbedding_const.isEmbedding.t1Space, fun _ ↦ inferInstance⟩

/-- `MooreFreeLoopSpace X` is Hausdorff (`T₂`) if and only if `X` is Hausdorff. -/
theorem t2Space_iff : T2Space (MooreFreeLoopSpace X) ↔ T2Space X :=
  ⟨fun _ ↦ isClosedEmbedding_const.isEmbedding.t2Space, fun _ ↦ inferInstance⟩

/-- `MooreFreeLoopSpace X` is regular if and only if `X` is regular. -/
theorem regularSpace_iff : RegularSpace (MooreFreeLoopSpace X) ↔ RegularSpace X :=
  ⟨fun _ ↦ isClosedEmbedding_const.isEmbedding.regularSpace, fun _ ↦ inferInstance⟩

/-- `MooreFreeLoopSpace X` is `T₃` if and only if `X` is `T₃`. -/
theorem t3Space_iff : T3Space (MooreFreeLoopSpace X) ↔ T3Space X :=
  ⟨fun _ ↦ isClosedEmbedding_const.isEmbedding.t3Space, fun _ ↦ inferInstance⟩

/-- The image of `MooreFreeLoopSpace X` in `MoorePath X` is `{γ | γ.target = γ.source}`. -/
theorem range_toMoorePath :
    Set.range (toMoorePath : MooreFreeLoopSpace X → MoorePath X) = {γ | γ.target = γ.source} := by
  ext γ; exact ⟨by rintro ⟨δ, rfl⟩; exact δ.target_eq_source, fun h ↦ ⟨⟨γ, h⟩, rfl⟩⟩

/-- When `X` is Hausdorff, `MooreFreeLoopSpace X → MoorePath X` is a closed embedding. -/
theorem isClosedEmbedding_toMoorePath [T2Space X] :
    IsClosedEmbedding (toMoorePath : MooreFreeLoopSpace X → MoorePath X) where
  toIsEmbedding := isEmbedding_toMoorePath
  isClosed_range := by
    rw [range_toMoorePath]
    exact isClosed_eq TauCeti.MoorePath.continuous_target TauCeti.MoorePath.continuous_source
end TopologicalSpace
end MooreFreeLoopSpace

namespace MooreLoopSpace
open TauCeti.MooreLoopSpace
section TopologicalSpace
open scoped MoorePath
variable {X : Type*} [TopologicalSpace X]
/-- Based Moore loops in a `T₀` space form a `T₀` space. -/
scoped instance instT0Space [T0Space X] (x : X) : T0Space (MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.t0Space

/-- Based Moore loops in a `T₁` space form a `T₁` space. -/
scoped instance instT1Space [T1Space X] (x : X) : T1Space (MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.t1Space

/-- Based Moore loops in a Hausdorff space form a Hausdorff space. -/
scoped instance instT2Space [T2Space X] (x : X) : T2Space (MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.t2Space

/-- Based Moore loops in a regular space form a regular space. -/
scoped instance instRegularSpace [RegularSpace X] (x : X) : RegularSpace (MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.regularSpace

/-- Based Moore loops in a `T₃` space form a `T₃` space. -/
scoped instance instT3Space [T3Space X] (x : X) : T3Space (MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.t3Space
variable {x : X}
/-- The image of `MooreLoopSpace X x` in `MoorePath X` is `{γ | γ.source = x ∧ γ.target = x}`. -/
theorem range_toMoorePath :
    Set.range (toMoorePath : MooreLoopSpace X x → MoorePath X) =
      {γ | γ.source = x ∧ γ.target = x} := by
  ext γ; exact ⟨by rintro ⟨δ, rfl⟩; exact ⟨δ.source_eq, δ.target_eq⟩,
    fun ⟨hs, ht⟩ ↦ ⟨⟨γ, hs, ht⟩, rfl⟩⟩

/-- When `X` is Hausdorff, `MooreLoopSpace X x → MooreFreeLoopSpace X` is a closed embedding. -/
theorem isClosedEmbedding_toFreeLoop [T2Space X] :
    IsClosedEmbedding (toFreeLoop : MooreLoopSpace X x → MooreFreeLoopSpace X) where
  toIsEmbedding := isEmbedding_toFreeLoop
  isClosed_range := by
    rw [range_toFreeLoop]
    exact isClosed_singleton.preimage TauCeti.MooreFreeLoopSpace.continuous_basepoint

/-- When `X` is Hausdorff, `MooreLoopSpace X x → MoorePath X` is a closed topological embedding. -/
theorem isClosedEmbedding_toMoorePath [T2Space X] :
    IsClosedEmbedding (toMoorePath : MooreLoopSpace X x → MoorePath X) := by
  rw [(funext fun γ ↦ (toMoorePath_toFreeLoop γ).symm :
    (toMoorePath : MooreLoopSpace X x → MoorePath X) =
      TauCeti.MooreFreeLoopSpace.toMoorePath ∘ toFreeLoop)]
  exact MooreFreeLoopSpace.isClosedEmbedding_toMoorePath.comp isClosedEmbedding_toFreeLoop
end TopologicalSpace
end MooreLoopSpace

/-! ### Extended geometric length and variation calculus -/

namespace MoorePath
open TauCeti.MoorePath
section PseudoEMetricSpace
variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
/-- Extended geometric length of `γ : MoorePath X`, defined as `eVariationOn γ (Icc 0 γ.length)`. -/
def eLength (γ : MoorePath X) : ℝ≥0∞ := eVariationOn γ (Set.Icc 0 γ.length)

/-- Definitional expansion of `PaperLib.MoorePath.eLength`. -/
theorem eLength_def (γ : MoorePath X) :
    eLength γ = eVariationOn γ (Set.Icc 0 γ.length) := by rfl

private lemma eVariationOn_eq_eLength_of_Icc_subset {γ : MoorePath X} {s : Set ℝ≥0}
    (hs : Set.Icc 0 γ.length ⊆ s) : eVariationOn γ s = eLength γ := by
  let ρ : ℝ≥0 → ℝ≥0 := fun t ↦ min t γ.length
  have hmono : MonotoneOn ρ s := fun a _ b _ hab ↦ min_le_min_right γ.length hab
  have himg : ρ '' s = Set.Icc 0 γ.length := by
    ext u; exact ⟨by rintro ⟨t, -, rfl⟩; exact ⟨zero_le, min_le_right t γ.length⟩,
      fun hu ↦ ⟨u, hs hu, min_eq_left hu.2⟩⟩
  rw [(funext fun t ↦ (γ.apply_min_length t).symm : (γ : ℝ≥0 → X) = γ ∘ ρ),
    eVariationOn.comp_eq_of_monotoneOn γ ρ hmono, himg, ← eLength_def]

/-- Since `γ` stops at `γ.length`, `eVariationOn γ (Icc 0 T) = eLength γ` for `γ.length ≤ T`. -/
theorem eVariationOn_Icc_of_length_le {γ : MoorePath X} {T : ℝ≥0} (hT : γ.length ≤ T) :
    eVariationOn γ (Set.Icc 0 T) = eLength γ :=
  eVariationOn_eq_eLength_of_Icc_subset (Set.Icc_subset_Icc_right hT)

/-- Total variation of a stopped Moore path over `[0, ∞)` equals `eLength γ`. -/
@[scoped simp, grind =] theorem eVariationOn_univ (γ : MoorePath X) :
    eVariationOn γ Set.univ = eLength γ :=
  eVariationOn_eq_eLength_of_Icc_subset (Set.subset_univ _)

/-- Duration-zero constant Moore paths have extended geometric length `0`. -/
@[simp, grind =] theorem eLength_refl (x : X) : eLength (refl x) = 0 := by
  rw [eLength_def, length_refl, Set.Icc_self]
  exact eVariationOn.subsingleton _ Set.subsingleton_singleton

/-- Constant Moore paths of arbitrary duration `L` have extended geometric length `0`. -/
@[simp, grind =] theorem eLength_constOfLength (x : X) (L : ℝ≥0) :
    eLength (constOfLength x L) = 0 := by
  rw [← eVariationOn_univ]
  exact eVariationOn.constant_on (by rintro _ ⟨t, -, rfl⟩ _ ⟨s, -, rfl⟩; simp)

/-- Extended distance between any two evaluations of `γ` is at most `eLength γ`. -/
theorem edist_apply_le_eLength (γ : MoorePath X) (s t : ℝ≥0) :
    edist (γ s) (γ t) ≤ eLength γ := by
  rw [← eVariationOn_univ]; exact eVariationOn.edist_le γ (Set.mem_univ s) (Set.mem_univ t)

/-- Extended distance between source and target of `γ` is at most `eLength γ`. -/
theorem edist_source_target_le_eLength (γ : MoorePath X) :
    edist γ.source γ.target ≤ eLength γ := by
  rw [source_def, target_def]; exact edist_apply_le_eLength γ 0 γ.length

/-- `eLength γ = 0` iff every point of `γ` has zero extended distance from `γ.source`. -/
theorem eLength_eq_zero_iff {γ : MoorePath X} :
    eLength γ = 0 ↔ ∀ t, edist (γ t) γ.source = 0 := by
  rw [← eVariationOn_univ, eVariationOn.eq_zero_iff]
  refine ⟨fun h t ↦ ?_, fun h s _ t _ ↦ ?_⟩
  · rw [source_def]; exact h t (Set.mem_univ t) 0 (Set.mem_univ 0)
  · rw [← nonpos_iff_eq_zero]
    exact (edist_triangle (γ s) γ.source (γ t)).trans_eq
      (by rw [h s, edist_comm γ.source (γ t), h t, add_zero])

/-- Extended geometric length is strictly additive under concatenation of Moore paths. -/
@[simp, grind =] theorem eLength_trans (γ δ : MoorePath X) (h : γ.target = δ.source) :
    eLength (γ.trans δ h) = eLength γ + eLength δ := by
  rw [eLength_def, length_trans]
  have hsplit := eVariationOn.Icc_add_Icc (γ.trans δ h) (s := Set.univ)
    (a := 0) (b := γ.length) (c := γ.length + δ.length) zero_le le_self_add
    (Set.mem_univ γ.length)
  simp only [Set.univ_inter] at hsplit; rw [← hsplit]; congr 1
  · rw [eLength_def]; exact eVariationOn.congr fun t ht ↦ trans_apply_of_le γ δ h ht.2
  · let φ : ℝ≥0 → ℝ≥0 := fun u ↦ γ.length + u
    have hmono : MonotoneOn φ (Set.Icc 0 δ.length) :=
      fun a _ b _ hab ↦ add_le_add_right hab γ.length
    have himg : φ '' Set.Icc 0 δ.length = Set.Icc γ.length (γ.length + δ.length) := by
      ext t; exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨le_self_add, add_le_add_right hu.2 γ.length⟩,
        fun ht ↦ ⟨t - γ.length, ⟨zero_le, tsub_le_iff_left.mpr ht.2⟩,
          add_tsub_cancel_of_le ht.1⟩⟩
    rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn (γ.trans δ h) φ hmono,
      (funext (trans_apply_length_add γ δ h) : (γ.trans δ h) ∘ φ = δ), eLength_def]

/-- Reversing a Moore path preserves its extended geometric length. -/
@[simp, grind =] theorem eLength_symm (γ : MoorePath X) : eLength γ.symm = eLength γ := by
  rw [eLength_def, length_symm, eLength_def]
  let φ : ℝ≥0 → ℝ≥0 := fun t ↦ γ.length - t
  have hant : AntitoneOn φ (Set.Icc 0 γ.length) := fun a _ b _ hab ↦ tsub_le_tsub_left hab γ.length
  have himg : φ '' Set.Icc 0 γ.length = Set.Icc 0 γ.length := by
    ext u; exact ⟨by rintro ⟨t, -, rfl⟩; exact ⟨zero_le, tsub_le_self⟩,
      fun hu ↦ ⟨γ.length - u, ⟨zero_le, tsub_le_self⟩, tsub_tsub_cancel_of_le hu.2⟩⟩
  rw [(funext γ.symm_apply : (γ.symm : ℝ≥0 → X) = γ ∘ φ),
    eVariationOn.comp_eq_of_antitoneOn γ φ hant, himg]

/-- Rescaling a Moore path to any nonzero duration preserves its extended geometric length. -/
@[simp] theorem eLength_rescale (γ : MoorePath X) {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) :
    eLength (γ.rescale ℓ) = eLength γ := by
  by_cases hL : γ.length = 0
  · rw [γ.eq_refl_of_length_eq_zero hL, eLength_refl, ← eVariationOn_univ]
    exact eVariationOn.constant_on (by rintro _ ⟨t, -, rfl⟩ _ ⟨s, -, rfl⟩; simp)
  · rw [eLength_def, length_rescale, eLength_def]
    let φ : ℝ≥0 → ℝ≥0 := fun t ↦ γ.length * t / ℓ
    have hmono : MonotoneOn φ (Set.Icc 0 ℓ) := fun a _ b _ hab ↦ by dsimp only [φ]; gcongr
    have himg : φ '' Set.Icc 0 ℓ = Set.Icc 0 γ.length := by
      ext u; refine ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨zero_le,
          (by gcongr; exact ht.2 : γ.length * t / ℓ ≤ γ.length * ℓ / ℓ).trans_eq
            (mul_div_cancel_right₀ γ.length hℓ)⟩, fun hu ↦ ?_⟩
      refine ⟨ℓ * u / γ.length, ⟨zero_le,
        (by gcongr; exact hu.2 : ℓ * u / γ.length ≤ ℓ * γ.length / γ.length).trans_eq
          (mul_div_cancel_right₀ ℓ hL)⟩, by dsimp only [φ]; field_simp⟩
    rw [(funext (γ.rescale_apply ℓ) : (γ.rescale ℓ : ℝ≥0 → X) = γ ∘ φ),
      eVariationOn.comp_eq_of_monotoneOn γ φ hmono, himg]

-- Not `@[simp]`: `TauCeti.MoorePath.rescale_zero` already rewrites `γ.rescale 0` to
-- `refl γ.source`.
/-- Rescaling a Moore path to duration `0` collapses its extended geometric length to `0`. -/
theorem eLength_rescale_zero (γ : MoorePath X) : eLength (γ.rescale 0) = 0 := by
  rw [rescale_zero, eLength_refl]

/-- Unconditionally on `γ.length`, `γ.toUnitPath` preserves total variation. -/
@[scoped simp, grind =] theorem eVariationOn_toUnitPath_univ (γ : MoorePath X) :
    eVariationOn γ.toUnitPath Set.univ = eLength γ := by
  by_cases hL : γ.length = 0
  · rw [γ.eq_refl_of_length_eq_zero hL, toUnitPath_refl, eLength_refl]
    exact eVariationOn.constant_on (by rintro _ ⟨t, -, rfl⟩ _ ⟨s, -, rfl⟩; simp)
  · let φ : I → ℝ≥0 := fun s ↦ γ.length * unitInterval.toNNReal s
    have hmono : MonotoneOn φ Set.univ := fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal]; exact hab)
      zero_le
    have himg : φ '' Set.univ = Set.Icc 0 γ.length := by
      ext u; refine ⟨by rintro ⟨s, -, rfl⟩; exact ⟨zero_le,
          mul_le_of_le_one_right zero_le (unitInterval.toNNReal_le_one s)⟩, fun hu ↦ ?_⟩
      let r : ℝ≥0 := u / γ.length
      let s : I := ⟨(r : ℝ), r.coe_nonneg,
        NNReal.coe_le_one.mpr ((div_le_one₀ (pos_iff_ne_zero.mpr hL)).mpr hu.2)⟩
      have hs : unitInterval.toNNReal s = r := NNReal.eq (unitInterval.coe_toNNReal s)
      exact ⟨s, Set.mem_univ s, by dsimp only [φ]; rw [hs]; exact mul_div_cancel₀ u hL⟩
    rw [(funext γ.toUnitPath_apply : (γ.toUnitPath : I → X) = γ ∘ φ),
      eVariationOn.comp_eq_of_monotoneOn γ φ hmono, himg, ← eLength_def]

/-- Viewing `f : C(I, X)` as a duration-one Moore path preserves its total variation. -/
@[simp, grind =] theorem eLength_ofUnitPath (f : C(I, X)) :
    eLength (ofUnitPath f) = eVariationOn f Set.univ := by
  rw [← eVariationOn_toUnitPath_univ, toUnitPath_ofUnitPath]

/-- For every cut time `s : ℝ≥0`, `eLength (γ.truncate s) + eLength (γ.drop s) = eLength γ`. -/
theorem eLength_truncate_add_eLength_drop (γ : MoorePath X) (s : ℝ≥0) :
    eLength (γ.truncate s) + eLength (γ.drop s) = eLength γ := by
  rw [← eLength_trans (γ.truncate s) (γ.drop s) (by rw [target_truncate, source_drop]),
    truncate_trans_drop]

/-- `s ↦ eLength (γ.truncate s)` is monotone on `[0, ∞)`. -/
theorem monotone_eLength_truncate (γ : MoorePath X) :
    Monotone fun s ↦ eLength (γ.truncate s) := fun s₁ s₂ hs ↦ by
  change eLength (γ.truncate s₁) ≤ eLength (γ.truncate s₂)
  rw [← eLength_truncate_add_eLength_drop (γ.truncate s₂) s₁, truncate_truncate, min_eq_left hs]
  exact le_self_add

/-- `s ↦ eLength (γ.drop s)` is antitone on `[0, ∞)`. -/
theorem antitone_eLength_drop (γ : MoorePath X) :
    Antitone fun s ↦ eLength (γ.drop s) := fun s₁ s₂ hs ↦ by
  change eLength (γ.drop s₂) ≤ eLength (γ.drop s₁)
  rw [← eLength_truncate_add_eLength_drop (γ.drop s₁) (s₂ - s₁), drop_drop,
    add_tsub_cancel_of_le hs]
  exact le_add_self
end PseudoEMetricSpace

section EMetricSpace
variable {X : Type*} [EMetricSpace X]
/-- In an extended metric space, `eLength γ = 0` iff `γ = constOfLength γ.source γ.length`. -/
@[simp] theorem eLength_eq_zero_iff_eq_constOfLength {γ : MoorePath X} :
    eLength γ = 0 ↔ γ = constOfLength γ.source γ.length := by
  rw [eLength_eq_zero_iff]
  refine ⟨fun h ↦ ext (length_constOfLength _ _).symm fun t ↦ ?_, fun h t ↦ ?_⟩
  · rw [constOfLength_apply]; exact edist_eq_zero.mp (h t)
  · rw [h, constOfLength_apply, source_constOfLength, edist_self]
end EMetricSpace
end MoorePath

namespace LipschitzWith
section PseudoEMetricSpace
variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
/-- Postcomposing a Moore path with a `K`-Lipschitz map scales `PaperLib.MoorePath.eLength` by at
most `K`. -/
theorem eLength_map_le {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (γ : MoorePath X) :
    MoorePath.eLength (γ.map ⟨f, hf.continuous⟩) ≤ K * MoorePath.eLength γ := by
  rw [MoorePath.eLength_def, MoorePath.eLength_def, TauCeti.MoorePath.length_map,
    (funext (γ.map_apply ⟨f, hf.continuous⟩) : (γ.map ⟨f, hf.continuous⟩ : ℝ≥0 → Y) = f ∘ γ)]
  exact hf.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ γ (Set.Icc 0 γ.length))

/-- A Moore path that is `K`-Lipschitz as a map `ℝ≥0 → X` satisfies
`PaperLib.MoorePath.eLength γ ≤ K * γ.length`. -/
theorem eLength_le {γ : MoorePath X} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    MoorePath.eLength γ ≤ (K : ℝ≥0∞) * (γ.length : ℝ≥0∞) := by
  rw [MoorePath.eLength_def]
  have hid : eVariationOn (id : ℝ≥0 → ℝ≥0) (Set.Icc 0 γ.length) = (γ.length : ℝ≥0∞) := by
    let ι : ℝ≥0 → ℝ := NNReal.toReal
    have hmono : MonotoneOn ι (Set.Icc 0 γ.length) := fun a _ b _ hab ↦ NNReal.coe_le_coe.mpr hab
    have himg : ι '' Set.Icc 0 γ.length = Set.Icc 0 (γ.length : ℝ) := by
      ext x; exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht.2⟩,
        fun hx ↦ ⟨x.toNNReal, ⟨zero_le, (Real.toNNReal_le_toNNReal hx.2).trans_eq
          (Real.toNNReal_coe (r := γ.length))⟩, Real.coe_toNNReal x hx.1⟩⟩
    calc eVariationOn (id : ℝ≥0 → ℝ≥0) (Set.Icc 0 γ.length)
        = eVariationOn (id ∘ ι) (Set.Icc 0 γ.length) :=
            (eVariationOn.comp_eq_of_edist_eq (f := id) (g := ι) fun _ _ _ _ ↦ rfl).symm
      _ = eVariationOn (id : ℝ → ℝ) (ι '' Set.Icc 0 γ.length) :=
            eVariationOn.comp_eq_of_monotoneOn id ι hmono
      _ = (γ.length : ℝ≥0∞) := by
            rw [himg, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]
  simpa only [Function.comp_id, hid] using
    hγ.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_id (Set.Icc 0 γ.length))
end PseudoEMetricSpace
end LipschitzWith

namespace Isometry
section PseudoEMetricSpace
variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
/-- Postcomposing a Moore path with an isometry preserves `PaperLib.MoorePath.eLength`. -/
theorem eLength_map {f : X → Y} (hf : Isometry f) (γ : MoorePath X) :
    MoorePath.eLength (γ.map ⟨f, hf.continuous⟩) = MoorePath.eLength γ := by
  rw [MoorePath.eLength_def, MoorePath.eLength_def, TauCeti.MoorePath.length_map,
    (funext (γ.map_apply ⟨f, hf.continuous⟩) : (γ.map ⟨f, hf.continuous⟩ : ℝ≥0 → Y) = f ∘ γ)]
  exact eVariationOn.comp_eq_of_edist_eq fun s _ t _ ↦ hf.edist_eq (γ s) (γ t)
end PseudoEMetricSpace
end Isometry

namespace MooreFreeLoopSpace
open TauCeti.MooreFreeLoopSpace
section PseudoEMetricSpace
variable {X : Type*} [PseudoEMetricSpace X]
/-- Extended geometric length of a free Moore loop, defined via its underlying Moore path. -/
def eLength (γ : MooreFreeLoopSpace X) : ℝ≥0∞ := MoorePath.eLength γ.toMoorePath

/-- Definitional expansion of `PaperLib.MooreFreeLoopSpace.eLength`. -/
theorem eLength_def (γ : MooreFreeLoopSpace X) :
    eLength γ = MoorePath.eLength γ.toMoorePath := by rfl

/-- The extended geometric length of `γ.toMoorePath` equals `eLength γ`. -/
@[simp, grind =] theorem eLength_toMoorePath (γ : MooreFreeLoopSpace X) :
    MoorePath.eLength γ.toMoorePath = eLength γ := by rfl

/-- Duration-zero constant free Moore loops have extended geometric length `0`. -/
@[simp, grind =] theorem eLength_const (x : X) : eLength (const x) = 0 := by
  rw [eLength_def, toMoorePath_const, MoorePath.eLength_refl]
end PseudoEMetricSpace
end MooreFreeLoopSpace

namespace MooreLoopSpace
open TauCeti.MooreLoopSpace
section PseudoEMetricSpace
variable {X : Type*} [PseudoEMetricSpace X] {x : X}
/-- Extended geometric length of a based Moore loop, defined via its underlying Moore path. -/
def eLength (γ : MooreLoopSpace X x) : ℝ≥0∞ := MoorePath.eLength γ.toMoorePath

/-- Definitional expansion of `PaperLib.MooreLoopSpace.eLength`. -/
theorem eLength_def (γ : MooreLoopSpace X x) :
    eLength γ = MoorePath.eLength γ.toMoorePath := by rfl

/-- The extended geometric length of `γ.toMoorePath` equals `eLength γ`. -/
@[simp, grind =] theorem eLength_toMoorePath (γ : MooreLoopSpace X x) :
    MoorePath.eLength γ.toMoorePath = eLength γ := by rfl

/-- Viewing a based Moore loop as a free Moore loop preserves extended geometric length. -/
@[simp, grind =] theorem eLength_toFreeLoop (γ : MooreLoopSpace X x) :
    MooreFreeLoopSpace.eLength γ.toFreeLoop = eLength γ := by
  rw [MooreFreeLoopSpace.eLength_def, toMoorePath_toFreeLoop, eLength_def]

/-- The unit based Moore loop `1` has extended geometric length `0`. -/
@[simp, grind =] theorem eLength_one : eLength (1 : MooreLoopSpace X x) = 0 := by
  rw [eLength_def, toMoorePath_one, MoorePath.eLength_refl]

/-- Constant based Moore loops of arbitrary duration `L` have extended geometric length `0`. -/
@[simp, grind =] theorem eLength_constOfLength (L : ℝ≥0) :
    eLength (constOfLength x L) = 0 := by
  rw [eLength_def, toMoorePath_constOfLength, MoorePath.eLength_constOfLength]

/-- Extended geometric length is strictly additive under multiplication of based Moore loops. -/
@[simp, grind =] theorem eLength_mul (γ δ : MooreLoopSpace X x) :
    eLength (γ * δ) = eLength γ + eLength δ := by
  rw [eLength_def, toMoorePath_mul, MoorePath.eLength_trans, eLength_toMoorePath,
    eLength_toMoorePath]
end PseudoEMetricSpace
end MooreLoopSpace

/-! ### Lower semicontinuity, closed loci, unit-speed comparison, and Arzelà–Ascoli compactness -/

namespace MoorePath
open TauCeti.MoorePath
section Semicontinuity
variable {X : Type*} [PseudoEMetricSpace X]
/-- Extended geometric length is lower semicontinuous on `MoorePath X`. -/
theorem lowerSemicontinuous_eLength : LowerSemicontinuous (eLength : MoorePath X → ℝ≥0∞) := by
  rw [(funext fun γ ↦ (eVariationOn_univ γ).symm : (eLength : MoorePath X → ℝ≥0∞) =
    (fun f : C(ℝ≥0, X) ↦ eVariationOn f Set.univ) ∘ TauCeti.MoorePath.toContinuousMap)]
  exact (ContinuousMap.lowerSemicontinuous_eVariationOn Set.univ).comp continuous_toContinuousMap

/-- For every bound `B : ℝ≥0∞`, `{γ | eLength γ ≤ B}` is closed in `MoorePath X`. -/
theorem isClosed_setOf_eLength_le (B : ℝ≥0∞) : IsClosed {γ : MoorePath X | eLength γ ≤ B} :=
  lowerSemicontinuous_eLength.isClosed_preimage B

/-- Every Moore path with unit speed on `[0, γ.length]` is `1`-Lipschitz on `[0, ∞)`. -/
theorem lipschitzWith_one_of_hasUnitSpeedOn {γ : MoorePath X}
    (h : HasUnitSpeedOn (fun t : ℝ ↦ γ t.toNNReal) (Set.Icc 0 (γ.length : ℝ))) :
    LipschitzWith 1 γ := by
  have hlip := h.lipschitzOnWith
  intro s t
  let us : ℝ≥0 := min s γ.length
  let ut : ℝ≥0 := min t γ.length
  have hs : (us : ℝ) ∈ Set.Icc (0 : ℝ) γ.length :=
    ⟨us.coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right s γ.length)⟩
  have ht : (ut : ℝ) ∈ Set.Icc (0 : ℝ) γ.length :=
    ⟨ut.coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right t γ.length)⟩
  calc edist (γ s) (γ t)
      = edist (γ us) (γ ut) := by rw [γ.apply_min_length, γ.apply_min_length]
    _ = edist ((fun u : ℝ ↦ γ u.toNNReal) (us : ℝ)) ((fun u : ℝ ↦ γ u.toNNReal) (ut : ℝ)) := by
        rw [congrArg γ (Real.toNNReal_coe (r := us)).symm,
          congrArg γ (Real.toNNReal_coe (r := ut)).symm]
    _ ≤ 1 * edist (us : ℝ) (ut : ℝ) := hlip hs ht
    _ = edist us ut := by rw [one_mul]; rfl
    _ ≤ 1 * edist s t := (LipschitzWith.id.min_const γ.length) s t

/-- Every Moore path with unit speed on `[0, γ.length]` satisfies `eLength γ = γ.length`. -/
theorem eLength_of_hasUnitSpeedOn {γ : MoorePath X}
    (h : HasUnitSpeedOn (fun t : ℝ ↦ γ t.toNNReal) (Set.Icc 0 (γ.length : ℝ))) :
    eLength γ = (γ.length : ℝ≥0∞) := by
  have hvar := h ⟨le_rfl, γ.length.coe_nonneg⟩ ⟨γ.length.coe_nonneg, le_rfl⟩
  rw [Set.inter_self, NNReal.coe_one, one_mul, sub_zero, ENNReal.ofReal_coe_nnreal] at hvar
  let φ : ℝ → ℝ≥0 := Real.toNNReal
  have hmono : MonotoneOn φ (Set.Icc 0 (γ.length : ℝ)) :=
    fun a _ b _ hab ↦ Real.toNNReal_le_toNNReal hab
  have himg : φ '' Set.Icc 0 (γ.length : ℝ) = Set.Icc 0 γ.length := by
    ext u; exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨zero_le,
      (Real.toNNReal_le_toNNReal ht.2).trans_eq (Real.toNNReal_coe (r := γ.length))⟩,
      fun hu ↦ ⟨(u : ℝ), ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr hu.2⟩, Real.toNNReal_coe (r := u)⟩⟩
  rw [eLength_def, ← himg, ← eVariationOn.comp_eq_of_monotoneOn γ φ hmono]
  exact hvar
end Semicontinuity

section LipschitzClosed
variable {X : Type*} [PseudoMetricSpace X]
/-- For every `K : ℝ≥0`, the `K`-Lipschitz locus is closed in `MoorePath X`. -/
theorem isClosed_setOf_lipschitzWith (K : ℝ≥0) :
    IsClosed {γ : MoorePath X | LipschitzWith K γ} :=
  ((isClosed_setOfPred_lipschitzWith K).preimage continuous_coeFun).preimage
    continuous_toContinuousMap
end LipschitzClosed

section Ascoli
variable {X : Type*} [MetricSpace X] [ProperSpace X]
/-- **Moore-path Arzelà–Ascoli compactness.** In a proper metric space `X`, for any compact subset
`A ⊆ X` and bounds `L₀, K : ℝ≥0`, the set of `K`-Lipschitz Moore paths starting in `A` of duration
at most `L₀` is compact in `MoorePath X`. -/
theorem isCompact_setOf_source_mem_and_length_le_and_lipschitzWith {A : Set X}
    (hA : IsCompact A) (L₀ K : ℝ≥0) :
    IsCompact {γ : MoorePath X | γ.source ∈ A ∧ γ.length ≤ L₀ ∧ LipschitzWith K γ} := by
  set S : Set (MoorePath X) :=
    {γ : MoorePath X | γ.source ∈ A ∧ γ.length ≤ L₀ ∧ LipschitzWith K γ}
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · rw [Set.eq_empty_of_forall_notMem fun _ (hγ : _ ∈ S) ↦ hγ.1]; exact isCompact_empty
  have hS_closed : IsClosed S :=
    (hA.isClosed.preimage continuous_source).inter
      ((isClosed_le continuous_length continuous_const).inter (isClosed_setOf_lipschitzWith K))
  let J : MoorePath X → ℝ≥0 × C(ℝ≥0, X) := fun γ ↦ (γ.length, γ.toContinuousMap)
  rw [isClosedEmbedding_length_toContinuousMap.isEmbedding.isCompact_iff]
  have hJS_closed : IsClosed (J '' S) :=
    isClosedEmbedding_length_toContinuousMap.isClosedMap S hS_closed
  obtain ⟨R, hAR⟩ := hA.isBounded.subset_closedBall x₀
  let φ : S → C(ℝ≥0, X) := fun γ ↦ γ.1.toContinuousMap
  have hequi : Equicontinuous fun γ : S ↦ ⇑(φ γ) :=
    (LipschitzWith.uniformEquicontinuous (fun γ : S ↦ ⇑(φ γ)) K (fun γ ↦ γ.2.2.2)).equicontinuous
  have hfpt (t : ℝ≥0) : ∃ Q : Set X, IsCompact Q ∧ ∀ γ : S, φ γ t ∈ Q := by
    refine ⟨Metric.closedBall x₀ ((K : ℝ) * (L₀ : ℝ) + R),
      isCompact_closedBall x₀ ((K : ℝ) * (L₀ : ℝ) + R), fun γ ↦ Metric.mem_closedBall.mpr ?_⟩
    have hmin : (min t γ.1.length : ℝ) ≤ (L₀ : ℝ) :=
      NNReal.coe_le_coe.mpr ((min_le_right t γ.1.length).trans γ.2.2.1)
    have hsrc : dist (γ.1 0) x₀ ≤ R := by
      rw [← source_def]; exact Metric.mem_closedBall.mp (hAR γ.2.1)
    calc dist (γ.1 t) x₀
        = dist (γ.1 (min t γ.1.length)) x₀ := by rw [γ.1.apply_min_length]
      _ ≤ dist (γ.1 (min t γ.1.length)) (γ.1 0) + dist (γ.1 0) x₀ := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist (min t γ.1.length) 0 + R := add_le_add (γ.2.2.2.dist_le_mul _ _) hsrc
      _ = (K : ℝ) * (min t γ.1.length : ℝ) + R := by simp [NNReal.dist_eq]
      _ ≤ (K : ℝ) * (L₀ : ℝ) + R := by gcongr
  refine ((isCompact_Icc (a := (0 : ℝ≥0)) (b := L₀)).prod
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hfpt)).of_isClosed_subset
    hJS_closed ?_
  rintro _ ⟨γ, hγ, rfl⟩; exact ⟨⟨zero_le, hγ.2.1⟩, subset_closure ⟨⟨γ, hγ⟩, rfl⟩⟩
end Ascoli
end MoorePath

namespace MooreFreeLoopSpace
open TauCeti.MooreFreeLoopSpace
section Semicontinuity
variable {X : Type*} [PseudoEMetricSpace X]
/-- Extended geometric length is lower semicontinuous on `MooreFreeLoopSpace X`. -/
theorem lowerSemicontinuous_eLength :
    LowerSemicontinuous (eLength : MooreFreeLoopSpace X → ℝ≥0∞) :=
  MoorePath.lowerSemicontinuous_eLength.comp continuous_toMoorePath

/-- For every bound `B : ℝ≥0∞`, `{γ | eLength γ ≤ B}` is closed in `MooreFreeLoopSpace X`. -/
theorem isClosed_setOf_eLength_le (B : ℝ≥0∞) :
    IsClosed {γ : MooreFreeLoopSpace X | eLength γ ≤ B} :=
  lowerSemicontinuous_eLength.isClosed_preimage B
end Semicontinuity

section LipschitzClosed
variable {X : Type*} [PseudoMetricSpace X]
/-- For every `K : ℝ≥0`, the `K`-Lipschitz locus is closed in `MooreFreeLoopSpace X`. -/
theorem isClosed_setOf_lipschitzWith (K : ℝ≥0) :
    IsClosed {γ : MooreFreeLoopSpace X | LipschitzWith K γ.toMoorePath} :=
  (MoorePath.isClosed_setOf_lipschitzWith K).preimage continuous_toMoorePath
end LipschitzClosed

section Ascoli
variable {X : Type*} [MetricSpace X] [ProperSpace X]
/-- Proper-space Arzelà–Ascoli compactness for `K`-Lipschitz free Moore loops (`basepoint ∈ A`,
`length ≤ L₀`). -/
theorem isCompact_setOf_basepoint_mem_and_length_le_and_lipschitzWith {A : Set X}
    (hA : IsCompact A) (L₀ K : ℝ≥0) :
    IsCompact {γ : MooreFreeLoopSpace X |
      γ.basepoint ∈ A ∧ γ.length ≤ L₀ ∧ LipschitzWith K γ.toMoorePath} := by
  have hS := MoorePath.isCompact_setOf_source_mem_and_length_le_and_lipschitzWith hA L₀ K
  rw [isClosedEmbedding_toMoorePath.isEmbedding.isCompact_iff, (by ext γ; simp :
    {γ : MooreFreeLoopSpace X |
      γ.basepoint ∈ A ∧ γ.length ≤ L₀ ∧ LipschitzWith K γ.toMoorePath} =
      toMoorePath ⁻¹' {γ : MoorePath X | γ.source ∈ A ∧ γ.length ≤ L₀ ∧ LipschitzWith K γ}),
    Set.image_preimage_eq_inter_range]
  exact hS.inter_right isClosedEmbedding_toMoorePath.isClosed_range
end Ascoli
end MooreFreeLoopSpace

namespace MooreLoopSpace
open TauCeti.MooreLoopSpace
section Semicontinuity
variable {X : Type*} [PseudoEMetricSpace X] {x : X}
/-- Extended geometric length is lower semicontinuous on `MooreLoopSpace X x`. -/
theorem lowerSemicontinuous_eLength :
    LowerSemicontinuous (eLength : MooreLoopSpace X x → ℝ≥0∞) :=
  MoorePath.lowerSemicontinuous_eLength.comp continuous_toMoorePath

/-- For every bound `B : ℝ≥0∞`, `{γ | eLength γ ≤ B}` is closed in `MooreLoopSpace X x`. -/
theorem isClosed_setOf_eLength_le (B : ℝ≥0∞) :
    IsClosed {γ : MooreLoopSpace X x | eLength γ ≤ B} :=
  lowerSemicontinuous_eLength.isClosed_preimage B
end Semicontinuity

section LipschitzClosed
variable {X : Type*} [PseudoMetricSpace X] {x : X}
/-- For every `K : ℝ≥0`, the `K`-Lipschitz locus is closed in `MooreLoopSpace X x`. -/
theorem isClosed_setOf_lipschitzWith (K : ℝ≥0) :
    IsClosed {γ : MooreLoopSpace X x | LipschitzWith K γ.toMoorePath} :=
  (MoorePath.isClosed_setOf_lipschitzWith K).preimage continuous_toMoorePath
end LipschitzClosed

section Ascoli
variable {X : Type*} [MetricSpace X] [ProperSpace X]
/-- Proper-space Arzelà–Ascoli compactness for `K`-Lipschitz based Moore loops at `x`
(`length ≤ L₀`). -/
theorem isCompact_setOf_length_le_and_lipschitzWith (x : X) (L₀ K : ℝ≥0) :
    IsCompact {γ : MooreLoopSpace X x | γ.length ≤ L₀ ∧ LipschitzWith K γ.toMoorePath} := by
  have hS := MoorePath.isCompact_setOf_source_mem_and_length_le_and_lipschitzWith
    (isCompact_singleton (x := x)) L₀ K
  rw [isClosedEmbedding_toMoorePath.isEmbedding.isCompact_iff, (by ext γ; simp :
    {γ : MooreLoopSpace X x | γ.length ≤ L₀ ∧ LipschitzWith K γ.toMoorePath} =
      toMoorePath ⁻¹' {γ : MoorePath X |
        γ.source ∈ ({x} : Set X) ∧ γ.length ≤ L₀ ∧ LipschitzWith K γ}),
    Set.image_preimage_eq_inter_range]
  exact hS.inter_right isClosedEmbedding_toMoorePath.isClosed_range
end Ascoli
end MooreLoopSpace

/-! ### Sharpness witnesses and necessity counterexamples on `ℝ` -/

namespace MoorePath
open TauCeti.MoorePath
/-- The canonical affine ramp Moore path `t ↦ min (t : ℝ) 1` of duration `1` in `ℝ`. -/
def rampPath : MoorePath ℝ where
  toFun t := min (t : ℝ) 1
  continuous_toFun := NNReal.continuous_coe.min continuous_const
  length := 1
  apply_of_length_le' t ht := by
    have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [min_eq_right ht', NNReal.coe_one, min_self]

/-- Evaluating `rampPath` at `t : ℝ≥0` yields `min (t : ℝ) 1`. -/
@[simp, grind =] theorem rampPath_apply (t : ℝ≥0) : rampPath t = min (t : ℝ) 1 := by rfl

/-- The duration of `rampPath` is `1`. -/
@[simp, grind =] theorem length_rampPath : rampPath.length = 1 := by rfl

/-- The initial point of `rampPath` is `0`. -/
@[simp, grind =] theorem source_rampPath : rampPath.source = 0 := by simp [source_def]

/-- The terminal point of `rampPath` is `1`. -/
@[simp, grind =] theorem target_rampPath : rampPath.target = 1 := by simp [target_def]

/-- The ramp Moore path `t ↦ min (t : ℝ) 1` is `1`-Lipschitz on `[0, ∞)`. -/
theorem lipschitzWith_rampPath : LipschitzWith 1 rampPath :=
  (Isometry.lipschitzWith (f := (NNReal.toReal : ℝ≥0 → ℝ)) fun _ _ ↦ rfl).min_const 1

/-- The ramp Moore path has exact extended geometric length `1`. -/
@[simp, grind =] theorem eLength_rampPath : eLength rampPath = 1 :=
  le_antisymm (by simpa using PaperLib.LipschitzWith.eLength_le lipschitzWith_rampPath)
    (by simpa [edist_dist] using edist_source_target_le_eLength rampPath)

/-- Compactness of `A` is necessary: for `A = ℝ` (`L₀ = 0`, `K = 0`), the locus is not compact. -/
theorem not_isCompact_univ_source_length_le_zero_lipschitzWith_zero :
    ¬ IsCompact {γ : MoorePath ℝ |
      γ.source ∈ (Set.univ : Set ℝ) ∧ γ.length ≤ 0 ∧ LipschitzWith 0 γ} := by
  intro hK
  have himg : source '' {γ : MoorePath ℝ |
      γ.source ∈ (Set.univ : Set ℝ) ∧ γ.length ≤ 0 ∧ LipschitzWith 0 γ} = Set.univ := by
    ext x; refine ⟨fun _ ↦ Set.mem_univ x,
      fun _ ↦ ⟨refl x, ⟨Set.mem_univ _, by rw [length_refl], fun s t ↦ by simp⟩, source_refl x⟩⟩
  obtain ⟨R, hR⟩ := (himg ▸ hK.image continuous_source : IsCompact (Set.univ : Set ℝ)).isBounded
    |>.subset_closedBall (0 : ℝ)
  have hmem := Metric.mem_closedBall.mp (hR (Set.mem_univ (max R 0 + 1)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
  linarith [le_max_left R 0]
end MoorePath

namespace MooreLoopSpace
open TauCeti.MooreLoopSpace
/-- Oscillatory based Moore loop `t ↦ (1 - cos(2π(n + 1) min(t, 1))) / (n + 1)` of duration `1`. -/
def oscLoop (n : ℕ) : MooreLoopSpace ℝ 0 where
  toMoorePath := {
    toFun := fun t ↦ (1 - Real.cos (2 * Real.pi * (n + 1 : ℝ) * min (t : ℝ) 1)) / (n + 1 : ℝ)
    continuous_toFun := by fun_prop
    length := 1
    apply_of_length_le' := fun t ht ↦ by
      have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      rw [min_eq_right ht', NNReal.coe_one, min_self] }
  source_eq := by simp [TauCeti.MoorePath.source_def]
  target_eq := by
    rw [TauCeti.MoorePath.target_def]
    change (1 - Real.cos (2 * Real.pi * (n + 1 : ℝ) * min ((1 : ℝ≥0) : ℝ) 1)) / (n + 1 : ℝ) = 0
    rw [NNReal.coe_one, min_self, mul_one,
      (by push_cast; ring : 2 * Real.pi * (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)),
      Real.cos_nat_mul_two_pi, sub_self, zero_div]

/-- Evaluating `(oscLoop n).toMoorePath` at `t : ℝ≥0` yields
`(1 - cos (2π(n + 1) min(t, 1))) / (n + 1)`. -/
@[simp, grind =] theorem oscLoop_apply (n : ℕ) (t : ℝ≥0) :
    (oscLoop n).toMoorePath t =
      (1 - Real.cos (2 * Real.pi * (n + 1 : ℝ) * min (t : ℝ) 1)) / (n + 1 : ℝ) := by rfl

/-- Every oscillatory Moore loop `oscLoop n` has duration `1`. -/
@[simp, grind =] theorem length_oscLoop (n : ℕ) : (oscLoop n).length = 1 := by
  rw [← length_toMoorePath]; rfl

/-- As `n → ∞`, `oscLoop n` converges in `MooreLoopSpace ℝ 0` to `constOfLength 0 1`. -/
theorem tendsto_oscLoop : Tendsto oscLoop atTop (𝓝 (constOfLength (0 : ℝ) 1)) := by
  rw [isEmbedding_toMoorePath.tendsto_nhds_iff,
    TauCeti.MoorePath.isEmbedding_length_toContinuousMap.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds ?_ (ContinuousMap.tendsto_of_tendstoLocallyUniformly
    (TendstoUniformly.tendstoLocallyUniformly (F := fun n t ↦ (oscLoop n).toMoorePath t)
      (f := fun t ↦ (constOfLength (0 : ℝ) 1).toMoorePath t) ?_))
  · simp only [Function.comp_apply, length_toMoorePath, length_oscLoop, length_constOfLength]
    exact tendsto_const_nhds
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop N] with n hn t
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hcos_le := Real.cos_le_one (2 * Real.pi * (n + 1 : ℝ) * min (t : ℝ) 1)
  have hcos_ge := Real.neg_one_le_cos (2 * Real.pi * (n + 1 : ℝ) * min (t : ℝ) 1)
  have hnonneg :
      0 ≤ (1 - Real.cos (2 * Real.pi * (n + 1 : ℝ) * min (t : ℝ) 1)) / (n + 1 : ℝ) :=
    div_nonneg (by linarith) hn1.le
  have hn' : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hn 1
  rw [toMoorePath_constOfLength, TauCeti.MoorePath.constOfLength_apply, oscLoop_apply,
    dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc (1 - Real.cos (2 * Real.pi * (n + 1 : ℝ) * min (t : ℝ) 1)) / (n + 1 : ℝ)
      ≤ 2 / (n + 1 : ℝ) := by rw [div_le_div_iff_of_pos_right hn1]; linarith
    _ ≤ 2 / (N + 1 : ℝ) := div_le_div_of_nonneg_left (by norm_num) hNpos hn'
    _ < ε := by rw [div_lt_iff₀ hNpos]; linarith [(div_lt_iff₀ hε).mp hN]

/-- Every oscillatory Moore loop `oscLoop n` has extended geometric length at least `4`. -/
theorem four_le_eLength_oscLoop (n : ℕ) : 4 ≤ MoorePath.eLength (oscLoop n).toMoorePath := by
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let u : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) / (2 * (m : ℝ≥0))
  have hu_mono : Monotone u := fun a b hab ↦ by dsimp only [u]; gcongr
  have hval (k : ℕ) (hk : k ≤ 2 * m) :
      (oscLoop n).toMoorePath (u k) = (1 - (-1 : ℝ) ^ k) / (m : ℝ) := by
    have hk' : (u k : ℝ) ≤ 1 := by
      dsimp only [u]; push_cast; rw [div_le_one (by positivity)]; exact_mod_cast hk
    have harg : 2 * Real.pi * (n + 1 : ℝ) * min (u k : ℝ) 1 = (k : ℝ) * Real.pi := by
      rw [min_eq_left hk']; dsimp only [u, m]; push_cast; field_simp
    rw [oscLoop_apply, harg, Real.cos_nat_mul_pi]; dsimp only [m]; push_cast; rfl
  have hstep (k : ℕ) (hk : k < 2 * m) :
      edist ((oscLoop n).toMoorePath (u k)) ((oscLoop n).toMoorePath (u (k + 1))) =
        ENNReal.ofReal (2 / (m : ℝ)) := by
    rw [hval k hk.le, hval (k + 1) hk, edist_dist, Real.dist_eq]; congr 1
    rw [(by rw [pow_succ]; ring :
        (1 - (-1 : ℝ) ^ k) / (m : ℝ) - (1 - (-1 : ℝ) ^ (k + 1)) / (m : ℝ) =
          (-2 * (-1 : ℝ) ^ k) / (m : ℝ)),
      abs_div, abs_mul, abs_neg_one_pow, mul_one, abs_of_pos hm_pos]
    norm_num
  have hsum : ∑ k ∈ Finset.range (2 * m),
      edist ((oscLoop n).toMoorePath (u k)) ((oscLoop n).toMoorePath (u (k + 1))) = 4 := by
    rw [Finset.sum_congr rfl fun k hk ↦ hstep k (Finset.mem_range.mp hk), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      (by push_cast; field_simp; ring : ((2 * m : ℕ) : ℝ) * (2 / (m : ℝ)) = 4)]
    norm_num
  rw [← MoorePath.eVariationOn_univ, ← hsum,
    ← eVariationOn.image_range_of_monotone (oscLoop n).toMoorePath hu_mono (2 * m)]
  exact eVariationOn.mono (oscLoop n).toMoorePath (Set.subset_univ _)

/-- Extended geometric length is not upper semicontinuous on `MooreLoopSpace ℝ 0`. -/
theorem not_upperSemicontinuous_eLength :
    ¬ UpperSemicontinuous (eLength : MooreLoopSpace ℝ 0 → ℝ≥0∞) := by
  intro husc
  have h0 : eLength (constOfLength (0 : ℝ) 1) < 1 := by simp
  obtain ⟨n, hn⟩ := (tendsto_oscLoop.eventually (husc (constOfLength (0 : ℝ) 1) 1 h0)).exists
  exact absurd (((four_le_eLength_oscLoop n) : (4 : ℝ≥0∞) ≤ eLength (oscLoop n)).trans_lt hn)
    (by norm_num)

/-- Extended geometric length is not continuous on `MooreLoopSpace ℝ 0`. -/
theorem not_continuous_eLength : ¬ Continuous (eLength : MooreLoopSpace ℝ 0 → ℝ≥0∞) :=
  fun h ↦ not_upperSemicontinuous_eLength h.upperSemicontinuous

/-- `{γ | (γ.length : ℝ≥0∞) ≤ eLength γ}` is not closed in `MooreLoopSpace ℝ 0`. -/
theorem not_isClosed_setOf_length_le_eLength :
    ¬ IsClosed {γ : MooreLoopSpace ℝ 0 | (γ.length : ℝ≥0∞) ≤ eLength γ} := by
  intro hclosed
  have hmem := hclosed.mem_of_tendsto tendsto_oscLoop (Eventually.of_forall fun n ↦ by
    change ((oscLoop n).length : ℝ≥0∞) ≤ eLength (oscLoop n)
    rw [length_oscLoop, ENNReal.coe_one, ← eLength_toMoorePath]
    exact (by norm_num : (1 : ℝ≥0∞) ≤ 4).trans (four_le_eLength_oscLoop n))
  change ((constOfLength (0 : ℝ) 1).length : ℝ≥0∞) ≤ eLength (constOfLength (0 : ℝ) 1) at hmem
  simp at hmem

/-- Bounded duration is necessary: `0`-Lipschitz loops in `MooreLoopSpace ℝ 0` are not compact. -/
theorem not_isCompact_setOf_lipschitzWith_zero :
    ¬ IsCompact {γ : MooreLoopSpace ℝ 0 | LipschitzWith 0 γ.toMoorePath} := by
  intro hK
  have himg : length '' {γ : MooreLoopSpace ℝ 0 | LipschitzWith 0 γ.toMoorePath} = Set.univ := by
    ext L; refine ⟨fun _ ↦ Set.mem_univ L,
      fun _ ↦ ⟨constOfLength (0 : ℝ) L, fun s t ↦ ?_, length_constOfLength 0 L⟩⟩
    change edist ((constOfLength (0 : ℝ) L).toMoorePath s)
      ((constOfLength (0 : ℝ) L).toMoorePath t) ≤ 0 * edist s t
    simp
  obtain ⟨R, hR⟩ := (himg ▸ hK.image continuous_length : IsCompact (Set.univ : Set ℝ≥0)).isBounded
    |>.subset_closedBall (0 : ℝ≥0)
  have hmem := Metric.mem_closedBall.mp (hR (Set.mem_univ (R.toNNReal + 1)))
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
    NNReal.coe_add, NNReal.coe_one] at hmem
  linarith [Real.le_coe_toNNReal R]

/-- Uniform Lipschitz regularity is necessary: bounded-duration `[-1, 1]`-valued based loops are
not compact in `MooreLoopSpace ℝ 0`. -/
theorem not_isCompact_setOf_length_le_one_and_mem_Icc :
    ¬ IsCompact {γ : MooreLoopSpace ℝ 0 |
      γ.length ≤ 1 ∧ ∀ t, γ.toMoorePath t ∈ Set.Icc (-1 : ℝ) 1} := by
  intro hK
  set K₀ : Set (MooreLoopSpace ℝ 0) :=
    {γ : MooreLoopSpace ℝ 0 | γ.length ≤ 1 ∧ ∀ t, γ.toMoorePath t ∈ Set.Icc (-1 : ℝ) 1}
  let normUnit : MooreLoopSpace ℝ 0 → C(I, ℝ) := fun γ ↦ γ.toMoorePath.toUnitPath
  set U : Set C(I, ℝ) := normUnit '' K₀
  have hU_equi : Equicontinuous fun g : U ↦ ⇑(g : C(I, ℝ)) :=
    (hK.image (TauCeti.MoorePath.continuous_toUnitPath.comp continuous_toMoorePath)).equicontinuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp (hU_equi (0 : I)) 1 zero_lt_one
  have hmin_pos : 0 < min δ 1 := lt_min hδ_pos zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ 1)
  have hN1 : (0 : ℝ) < 4 * (N + 1 : ℝ) := by positivity
  let r : ℝ := 1 / (4 * (N + 1 : ℝ))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < min δ 1 := by rw [div_lt_iff₀ hN1]; nlinarith [(div_lt_iff₀ hmin_pos).mp hN]
  let s : I := ⟨r, hr_nonneg, (hr_lt.trans_le (min_le_right δ 1)).le⟩
  let ηp : MoorePath ℝ := {
    toFun := fun t ↦ Real.sin (2 * Real.pi * (N + 1 : ℝ) * min (t : ℝ) 1)
    continuous_toFun := by fun_prop
    length := 1
    apply_of_length_le' := fun t ht ↦ by
      have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      rw [min_eq_right ht', NNReal.coe_one, min_self] }
  have hηp_len : ηp.length = 1 := rfl
  have hηp_apply (t : ℝ≥0) : ηp t = Real.sin (2 * Real.pi * (N + 1 : ℝ) * min (t : ℝ) 1) := rfl
  let η : MooreLoopSpace ℝ 0 := {
    toMoorePath := ηp
    source_eq := by rw [TauCeti.MoorePath.source_def, hηp_apply]; simp
    target_eq := by
      rw [TauCeti.MoorePath.target_def, hηp_len, hηp_apply, NNReal.coe_one, min_self, mul_one,
        (by push_cast; ring : 2 * Real.pi * (N + 1 : ℝ) = ((2 * (N + 1) : ℕ) : ℝ) * Real.pi),
        Real.sin_nat_mul_pi] }
  have hη_mem : η ∈ K₀ := by
    refine ⟨by rw [← length_toMoorePath, hηp_len], fun t ↦ ?_⟩
    change ηp t ∈ Set.Icc (-1 : ℝ) 1
    rw [hηp_apply]; exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hdist_s : dist s (0 : I) < δ := by
    rw [Subtype.dist_eq, Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg hr_nonneg]
    exact hr_lt.trans_le (min_le_left δ 1)
  let u₀ : U := ⟨normUnit η, ⟨η, hη_mem, rfl⟩⟩
  have hlt := hδ s hdist_s u₀
  have hη0 : (u₀ : C(I, ℝ)) 0 = 0 := by
    change ηp.toUnitPath 0 = 0
    rw [TauCeti.MoorePath.toUnitPath_zero, TauCeti.MoorePath.source_def, hηp_apply]; simp
  have hηs : (u₀ : C(I, ℝ)) s = 1 := by
    change ηp.toUnitPath s = 1
    rw [TauCeti.MoorePath.toUnitPath_apply, hηp_len, one_mul, hηp_apply, unitInterval.coe_toNNReal,
      min_eq_left s.2.2,
      (by dsimp only [r]; field_simp; ring : 2 * Real.pi * (N + 1 : ℝ) * r = Real.pi / 2),
      Real.sin_pi_div_two]
  rw [hη0, hηs, Real.dist_eq, zero_sub, abs_neg, abs_one] at hlt
  exact lt_irrefl 1 hlt
end MooreLoopSpace

namespace MooreFreeLoopSpace
/-- Extended geometric length is not upper semicontinuous on `MooreFreeLoopSpace ℝ`. -/
theorem not_upperSemicontinuous_eLength :
    ¬ UpperSemicontinuous (eLength : MooreFreeLoopSpace ℝ → ℝ≥0∞) := by
  intro h
  have hcomp := h.comp (TauCeti.MooreLoopSpace.continuous_toFreeLoop (X := ℝ) (x := 0))
  rw [(funext MooreLoopSpace.eLength_toFreeLoop :
      (eLength : MooreFreeLoopSpace ℝ → ℝ≥0∞) ∘ TauCeti.MooreLoopSpace.toFreeLoop =
        (MooreLoopSpace.eLength : MooreLoopSpace ℝ 0 → ℝ≥0∞))] at hcomp
  exact MooreLoopSpace.not_upperSemicontinuous_eLength hcomp

/-- Extended geometric length is not continuous on `MooreFreeLoopSpace ℝ`. -/
theorem not_continuous_eLength : ¬ Continuous (eLength : MooreFreeLoopSpace ℝ → ℝ≥0∞) :=
  fun h ↦ not_upperSemicontinuous_eLength h.upperSemicontinuous

/-- `{γ | (γ.length : ℝ≥0∞) ≤ eLength γ}` is not closed in `MooreFreeLoopSpace ℝ`. -/
theorem not_isClosed_setOf_length_le_eLength :
    ¬ IsClosed {γ : MooreFreeLoopSpace ℝ | (γ.length : ℝ≥0∞) ≤ eLength γ} := by
  intro h
  have hpre := h.preimage (TauCeti.MooreLoopSpace.continuous_toFreeLoop (X := ℝ) (x := 0))
  rw [(by ext γ; simp : TauCeti.MooreLoopSpace.toFreeLoop ⁻¹'
      {γ : MooreFreeLoopSpace ℝ | (γ.length : ℝ≥0∞) ≤ eLength γ} =
      {γ : MooreLoopSpace ℝ 0 | (γ.length : ℝ≥0∞) ≤ MooreLoopSpace.eLength γ})] at hpre
  exact MooreLoopSpace.not_isClosed_setOf_length_le_eLength hpre
end MooreFreeLoopSpace

namespace MoorePath
/-- Extended geometric length is not upper semicontinuous on `MoorePath ℝ`. -/
theorem not_upperSemicontinuous_eLength :
    ¬ UpperSemicontinuous (eLength : MoorePath ℝ → ℝ≥0∞) := by
  intro h
  have hcomp := h.comp (TauCeti.MooreFreeLoopSpace.continuous_toMoorePath (X := ℝ))
  rw [(funext MooreFreeLoopSpace.eLength_toMoorePath :
      (eLength : MoorePath ℝ → ℝ≥0∞) ∘ TauCeti.MooreFreeLoopSpace.toMoorePath =
        (MooreFreeLoopSpace.eLength : MooreFreeLoopSpace ℝ → ℝ≥0∞))] at hcomp
  exact MooreFreeLoopSpace.not_upperSemicontinuous_eLength hcomp

/-- Extended geometric length is not continuous on `MoorePath ℝ`. -/
theorem not_continuous_eLength : ¬ Continuous (eLength : MoorePath ℝ → ℝ≥0∞) :=
  fun h ↦ not_upperSemicontinuous_eLength h.upperSemicontinuous

/-- `{γ | (γ.length : ℝ≥0∞) ≤ eLength γ}` is not closed in `MoorePath ℝ`. -/
theorem not_isClosed_setOf_length_le_eLength :
    ¬ IsClosed {γ : MoorePath ℝ | (γ.length : ℝ≥0∞) ≤ eLength γ} := by
  intro h
  have hpre := h.preimage (TauCeti.MooreFreeLoopSpace.continuous_toMoorePath (X := ℝ))
  rw [(by ext γ; simp : TauCeti.MooreFreeLoopSpace.toMoorePath ⁻¹'
      {γ : MoorePath ℝ | (γ.length : ℝ≥0∞) ≤ eLength γ} =
      {γ : MooreFreeLoopSpace ℝ | (γ.length : ℝ≥0∞) ≤ MooreFreeLoopSpace.eLength γ})] at hpre
  exact MooreFreeLoopSpace.not_isClosed_setOf_length_le_eLength hpre
end MoorePath

end PaperLib

end
