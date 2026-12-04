/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dyadic Maximal Operator and Calderón–Zygmund Decomposition

This module develops generation-indexed dyadic cubes on `ι → ℝ`, the dyadic Hardy–Littlewood
maximal operator, Doob's sharp constant-`1` stopping-time weak `(1, 1)` inequality and exact
`p / (p - 1)` strong `(p, p)` inequality, and the Calderón–Zygmund decomposition for integrable
Banach-space-valued functions, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf`,
  `PaperLib.Analysis.HarmonicAnalysis.dyadicCubeIndex`,
  `PaperLib.Analysis.HarmonicAnalysis.dyadicParent`,
  `PaperLib.Analysis.HarmonicAnalysis.dyadicChildren`: generation-indexed half-open dyadic cubes of
  side length `2 ^ (-k)`, coordinate indices, parent maps, and `2 ^ d`-child partitions.
* `PaperLib.Analysis.HarmonicAnalysis.dyadicMaximal`: the dyadic Hardy–Littlewood maximal operator
  on `ι → ℝ`.
* `PaperLib.Analysis.HarmonicAnalysis.czCubes`, `PaperLib.Analysis.HarmonicAnalysis.czGood`,
  `PaperLib.Analysis.HarmonicAnalysis.czBad`: Calderón–Zygmund stopping cubes, good part, and bad
  parts at height `lam > 0`.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.iUnion_dyadicChildren_eq`,
  `PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf_subset_or_disjoint`,
  `PaperLib.Analysis.HarmonicAnalysis.volume_dyadicCubeOf`: dyadic tree nesting, child partition,
  and Lebesgue measure formulas.
* `PaperLib.Analysis.HarmonicAnalysis.dyadicMaximal_weak_one_one_setLIntegral`,
  `PaperLib.Analysis.HarmonicAnalysis.dyadicMaximal_weak_one_one`,
  `PaperLib.Analysis.HarmonicAnalysis.lintegral_rpow_dyadicMaximal_le`,
  `PaperLib.Analysis.HarmonicAnalysis.dyadicMaximal_strong_lp`,
  `PaperLib.Analysis.HarmonicAnalysis.dyadicMaximal_strong_lp_of_one_lt`,
  `PaperLib.Analysis.HarmonicAnalysis.MemLp.dyadicMaximal`: Doob stopping-time weak `(1, 1)` and
  sharp strong `(p, p)` bounds with exact constant `p / (p - 1)`.
* `PaperLib.Analysis.HarmonicAnalysis.calderon_zygmund_decomp`,
  `PaperLib.Analysis.HarmonicAnalysis.setAverage_norm_czBad_le`,
  `PaperLib.Analysis.HarmonicAnalysis.ae_norm_czGood_le`,
  `PaperLib.Analysis.HarmonicAnalysis.integral_norm_czGood_le`: Calderón–Zygmund decomposition and
  endpoint `L¹`/`L^∞` estimates, together with one-dimensional sharpness results.

## References

* A. P. Calderón and A. Zygmund, *On the existence of certain singular integrals* (1952), Acta
  Math. 88, 85–139, doi:10.1007/bf02392130.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions* (1970), Princeton
  University Press, Chapter I, doi:10.1515/9781400883882.
* L. Grafakos, *Classical Fourier Analysis* (2014), 3rd ed., GTM 249, Springer,
  doi:10.1007/978-1-4939-1194-3.
* A. K. Lerner and F. Nazarov, *Intuitive dyadic calculus: The basics* (2019), Expo. Math. 37(3),
  225–265, doi:10.1016/j.exmath.2018.01.001.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space* (2012), Colloq.
  Math. 126(1), 1–33, doi:10.4064/cm126-1-1.

## Tags

dyadic maximal operator, Doob inequality, Calderon-Zygmund decomposition, dyadic cubes
-/

public section

namespace PaperLib.Analysis.HarmonicAnalysis

open Filter MeasureTheory Set
open scoped ENNReal

section DyadicCubes

variable {ι : Type*}

/-- The generation-`k` half-open dyadic cube of side length `2 ^ (-k)` at lattice index
`m : ι → ℤ`, defined as `∏ᵢ [mᵢ · 2⁻ᵏ, (mᵢ + 1) · 2⁻ᵏ)`. -/
noncomputable def dyadicCubeOf (k : ℤ) (m : ι → ℤ) : Set (ι → ℝ) :=
  Set.univ.pi fun i ↦
    Set.Ico ((m i : ℝ) * (2 : ℝ) ^ (-k)) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-k))

/-- Definitional unfolding of `dyadicCubeOf`. -/
theorem dyadicCubeOf_def (k : ℤ) (m : ι → ℤ) :
    dyadicCubeOf k m =
      Set.univ.pi fun i ↦
        Set.Ico ((m i : ℝ) * (2 : ℝ) ^ (-k)) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-k)) := by
  rfl

/-- Membership characterization for a generation-`k` dyadic cube. -/
theorem mem_dyadicCubeOf_iff {k : ℤ} {m : ι → ℤ} {x : ι → ℝ} :
    x ∈ dyadicCubeOf k m ↔
      ∀ i, (m i : ℝ) * (2 : ℝ) ^ (-k) ≤ x i ∧ x i < ((m i : ℝ) + 1) * (2 : ℝ) ^ (-k) := by
  simp [dyadicCubeOf_def]

/-- Generation-`k` dyadic cubes coincide with `TauCeti.dyadicCube` at scale `-k`. -/
theorem dyadicCubeOf_eq_tauCeti_dyadicCube (k : ℤ) (m : ι → ℤ) :
    dyadicCubeOf k m = TauCeti.dyadicCube (-k) m :=
  (TauCeti.dyadicCube_eq_pi (-k) m).symm

/-- The lattice index of the unique generation-`k` dyadic cube containing `x`. -/
noncomputable def dyadicCubeIndex (k : ℤ) (x : ι → ℝ) : ι → ℤ :=
  fun i ↦ ⌊x i * (2 : ℝ) ^ k⌋

/-- Definitional unfolding of `dyadicCubeIndex`. -/
theorem dyadicCubeIndex_def (k : ℤ) (x : ι → ℝ) :
    dyadicCubeIndex k x = fun i ↦ ⌊x i * (2 : ℝ) ^ k⌋ := by
  rfl

/-- Coordinatewise evaluation of `dyadicCubeIndex`. -/
@[simp]
theorem dyadicCubeIndex_apply (k : ℤ) (x : ι → ℝ) (i : ι) :
    dyadicCubeIndex k x i = ⌊x i * (2 : ℝ) ^ k⌋ := by
  rfl

/-- `dyadicCubeIndex` at generation `k` agrees with `TauCeti.dyadicIndex` at scale `-k`. -/
theorem dyadicCubeIndex_eq_tauCeti_dyadicIndex (k : ℤ) (x : ι → ℝ) :
    dyadicCubeIndex k x = TauCeti.dyadicIndex (-k) x := by
  ext i
  simp [dyadicCubeIndex_apply, TauCeti.dyadicIndex_apply, zpow_neg, div_inv_eq_mul]

/-- Every point belongs to its own generation-`k` dyadic cube. -/
theorem mem_dyadicCubeOf_self (k : ℤ) (x : ι → ℝ) :
    x ∈ dyadicCubeOf k (dyadicCubeIndex k x) := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube, dyadicCubeIndex_eq_tauCeti_dyadicIndex]
  exact TauCeti.mem_dyadicCube_dyadicIndex (-k) x

/-- A point lies in `dyadicCubeOf k m` if and only if its generation-`k` index equals `m`. -/
theorem mem_dyadicCubeOf_iff_index_eq {k : ℤ} {m : ι → ℤ} {x : ι → ℝ} :
    x ∈ dyadicCubeOf k m ↔ dyadicCubeIndex k x = m := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube, dyadicCubeIndex_eq_tauCeti_dyadicIndex,
    TauCeti.mem_dyadicCube]

/-- Every dyadic cube is nonempty. -/
theorem dyadicCubeOf_nonempty (k : ℤ) (m : ι → ℤ) : (dyadicCubeOf k m).Nonempty := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube]
  exact TauCeti.dyadicCube_nonempty (-k) m

/-- Generation-`k` dyadic cubes cover the entire ambient space `ι → ℝ`. -/
theorem iUnion_dyadicCubeOf_eq_univ (k : ℤ) :
    ⋃ m : ι → ℤ, dyadicCubeOf k m = (Set.univ : Set (ι → ℝ)) := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨dyadicCubeIndex k x, mem_dyadicCubeOf_self k x⟩

/-- Two generation-`k` dyadic cubes are disjoint if and only if their indices differ. -/
@[simp]
theorem disjoint_dyadicCubeOf_iff {k : ℤ} {m m' : ι → ℤ} :
    Disjoint (dyadicCubeOf k m) (dyadicCubeOf k m') ↔ m ≠ m' := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube, dyadicCubeOf_eq_tauCeti_dyadicCube,
    TauCeti.disjoint_dyadicCube]

/-- Distinct dyadic cubes of the same generation are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicCubeOf (k : ℤ) :
    Pairwise fun m m' : ι → ℤ ↦ Disjoint (dyadicCubeOf k m) (dyadicCubeOf k m') :=
  fun _ _ hne ↦ disjoint_dyadicCubeOf_iff.2 hne

/-- If `k₂ ≤ k₁`, then a finer generation-`k₁` dyadic cube is either contained in a coarser
generation-`k₂` dyadic cube or disjoint from it. -/
theorem dyadicCubeOf_subset_or_disjoint {k₁ k₂ : ℤ} (h : k₂ ≤ k₁) (m₁ m₂ : ι → ℤ) :
    dyadicCubeOf k₁ m₁ ⊆ dyadicCubeOf k₂ m₂ ∨
      Disjoint (dyadicCubeOf k₁ m₁) (dyadicCubeOf k₂ m₂) := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube, dyadicCubeOf_eq_tauCeti_dyadicCube]
  exact TauCeti.dyadicCube_subset_or_disjoint (neg_le_neg h) m₁ m₂

/-- Any two dyadic cubes are either nested or disjoint. -/
theorem dyadicCubeOf_trichotomy (k₁ k₂ : ℤ) (m₁ m₂ : ι → ℤ) :
    dyadicCubeOf k₁ m₁ ⊆ dyadicCubeOf k₂ m₂ ∨
      dyadicCubeOf k₂ m₂ ⊆ dyadicCubeOf k₁ m₁ ∨
      Disjoint (dyadicCubeOf k₁ m₁) (dyadicCubeOf k₂ m₂) := by
  rcases le_total k₂ k₁ with h | h
  · rcases dyadicCubeOf_subset_or_disjoint h m₁ m₂ with hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr (Or.inr hdisj)
  · rcases dyadicCubeOf_subset_or_disjoint h m₂ m₁ with hsub | hdisj
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj.symm)

/-- The parent cube coordinates `(k - 1, fun i ↦ m i / 2)` of the generation-`k` cube at `m`. -/
def dyadicParent (k : ℤ) (m : ι → ℤ) : ℤ × (ι → ℤ) :=
  (k - 1, fun i ↦ m i / 2)

/-- Definitional unfolding of `dyadicParent`. -/
theorem dyadicParent_def (k : ℤ) (m : ι → ℤ) :
    dyadicParent k m = (k - 1, fun i ↦ m i / 2) := by
  rfl

/-- Every dyadic cube is contained in its parent cube. -/
theorem dyadicCubeOf_subset_dyadicParent (k : ℤ) (m : ι → ℤ) :
    dyadicCubeOf k m ⊆ dyadicCubeOf (dyadicParent k m).1 (dyadicParent k m).2 := by
  intro x hx
  rw [dyadicParent_def, mem_dyadicCubeOf_iff_index_eq,
    dyadicCubeIndex_eq_tauCeti_dyadicIndex]
  rw [mem_dyadicCubeOf_iff_index_eq, dyadicCubeIndex_eq_tauCeti_dyadicIndex] at hx
  have hneg : -(k - 1) = -k + 1 := by omega
  rw [hneg, TauCeti.dyadicIndex_add_one, hx]

/-- A generation-`k` dyadic cube is the union of its `2 ^ d` generation-`(k + 1)` children. -/
theorem iUnion_dyadicChildren_eq (k : ℤ) (m : ι → ℤ) :
    ⋃ b : ι → Bool,
      dyadicCubeOf (k + 1) (fun i ↦ 2 * m i + if b i then 1 else 0) = dyadicCubeOf k m := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨b, hb⟩
    have hsub := dyadicCubeOf_subset_dyadicParent (k + 1)
      (fun i ↦ 2 * m i + if b i then 1 else 0) hb
    rw [dyadicParent_def] at hsub
    have hparent :
        (fun i ↦ (2 * m i + if b i then (1 : ℤ) else 0) / 2) = m := by
      ext i
      cases b i
      · simp
      · simp
        omega
    simpa only [add_sub_cancel_right, hparent] using hsub
  · intro hx
    set n : ι → ℤ := dyadicCubeIndex (k + 1) x
    have hxn : x ∈ dyadicCubeOf (k + 1) n := mem_dyadicCubeOf_self (k + 1) x
    have hpar := dyadicCubeOf_subset_dyadicParent (k + 1) n hxn
    rw [dyadicParent_def, add_sub_cancel_right, mem_dyadicCubeOf_iff_index_eq] at hpar
    rw [mem_dyadicCubeOf_iff_index_eq] at hx
    have hdiv : (fun i ↦ n i / 2) = m := hpar.symm.trans hx
    refine ⟨fun i ↦ decide (n i % 2 = 1), ?_⟩
    have hchild : (fun i ↦ 2 * m i + if decide (n i % 2 = 1) then (1 : ℤ) else 0) = n := by
      ext i
      have hi : n i / 2 = m i := congr_fun hdiv i
      have hmod : n i % 2 = 0 ∨ n i % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]
        omega
      · simp [h1]
        omega
    rwa [hchild]

/-- Every dyadic cube in a countable product is Borel measurable. -/
theorem measurableSet_dyadicCubeOf [Countable ι] (k : ℤ) (m : ι → ℤ) :
    MeasurableSet (dyadicCubeOf k m) := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube]
  exact TauCeti.measurableSet_dyadicCube (-k) m

section Volume

variable [Fintype ι]

/-- The Lebesgue measure of a generation-`k` dyadic cube in `ι → ℝ` is `(2 ^ (-k)) ^ d`. -/
theorem volume_dyadicCubeOf (k : ℤ) (m : ι → ℤ) :
    volume (dyadicCubeOf k m) = ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ Fintype.card ι) := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube]
  exact TauCeti.volume_dyadicCube (-k) m

/-- Every dyadic cube has strictly positive Lebesgue measure. -/
theorem volume_dyadicCubeOf_pos (k : ℤ) (m : ι → ℤ) :
    0 < volume (dyadicCubeOf k m) := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube]
  exact TauCeti.volume_dyadicCube_pos (-k) m

/-- Every dyadic cube has finite Lebesgue measure. -/
theorem volume_dyadicCubeOf_ne_top (k : ℤ) (m : ι → ℤ) :
    volume (dyadicCubeOf k m) ≠ ∞ := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube]
  exact TauCeti.volume_dyadicCube_ne_top (-k) m

/-- Passing from a dyadic cube to its parent multiplies the Lebesgue measure by `2 ^ d`. -/
theorem volume_dyadicParent_eq (k : ℤ) (m : ι → ℤ) :
    volume (dyadicCubeOf (k - 1) (fun i ↦ m i / 2)) =
      2 ^ Fintype.card ι * volume (dyadicCubeOf k m) := by
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube, dyadicCubeOf_eq_tauCeti_dyadicCube]
  have hneg : -(k - 1) = -k + 1 := by omega
  rw [hneg]
  exact TauCeti.volume_dyadicCube_add_one (-k) m (fun i ↦ m i / 2)

end Volume

end DyadicCubes

section DyadicMaximal

variable {ι F : Type*} [Fintype ι] [ENorm F]

/-- The **dyadic Hardy–Littlewood maximal operator** on `ι → ℝ`, taking the supremum of the
extended averages of `‖f‖ₑ` over all dyadic cubes containing `x`. -/
noncomputable def dyadicMaximal (f : (ι → ℝ) → F) (x : ι → ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (m : ι → ℤ) (_ : x ∈ dyadicCubeOf k m),
    (volume (dyadicCubeOf k m))⁻¹ * ∫⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume

/-- Definitional unfolding of `dyadicMaximal`. -/
theorem dyadicMaximal_def (f : (ι → ℝ) → F) (x : ι → ℝ) :
    dyadicMaximal f x =
      ⨆ (k : ℤ) (m : ι → ℤ) (_ : x ∈ dyadicCubeOf k m),
        (volume (dyadicCubeOf k m))⁻¹ * ∫⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume := by
  rfl

private theorem inv_volume_mul_setLIntegral_eq_setLAverage (k : ℤ) (m : ι → ℤ)
    (g : (ι → ℝ) → ℝ≥0∞) :
    (volume (dyadicCubeOf k m))⁻¹ * ∫⁻ y in dyadicCubeOf k m, g y ∂volume =
      ⨍⁻ y in dyadicCubeOf k m, g y ∂volume := by
  rw [setLAverage_eq, div_eq_mul_inv, mul_comm]

/-- `dyadicMaximal` coincides pointwise with `TauCeti.dyadicMaximalFunction`. -/
theorem dyadicMaximal_eq_tauCeti_dyadicMaximalFunction (f : (ι → ℝ) → F) (x : ι → ℝ) :
    dyadicMaximal f x = TauCeti.dyadicMaximalFunction f x := by
  rw [dyadicMaximal_def, TauCeti.dyadicMaximalFunction_def]
  apply le_antisymm
  · refine iSup_le fun k ↦ iSup_le fun m ↦ iSup_le fun hx ↦ ?_
    rw [inv_volume_mul_setLIntegral_eq_setLAverage, dyadicCubeOf_eq_tauCeti_dyadicCube]
    rw [dyadicCubeOf_eq_tauCeti_dyadicCube, TauCeti.mem_dyadicCube] at hx
    rw [← hx]
    exact le_iSup (fun j : ℤ ↦
      ⨍⁻ y in TauCeti.dyadicCube j (TauCeti.dyadicIndex j x), ‖f y‖ₑ ∂volume) (-k)
  · refine iSup_le fun j ↦ ?_
    have hmem : x ∈ dyadicCubeOf (-j) (TauCeti.dyadicIndex j x) := by
      rw [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg]
      exact TauCeti.mem_dyadicCube_dyadicIndex j x
    refine le_iSup_of_le (-j) (le_iSup_of_le (TauCeti.dyadicIndex j x)
      (le_iSup_of_le hmem ?_))
    rw [inv_volume_mul_setLIntegral_eq_setLAverage, dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg]

/-- The extended average of `‖f‖ₑ` over any dyadic cube containing `x` is bounded above by
`dyadicMaximal f x`. -/
theorem setLAverage_le_dyadicMaximal (f : (ι → ℝ) → F) {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCubeOf k m) :
    ⨍⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume ≤ dyadicMaximal f x := by
  rw [dyadicMaximal_eq_tauCeti_dyadicMaximalFunction, dyadicCubeOf_eq_tauCeti_dyadicCube]
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube] at hx
  exact TauCeti.setLAverage_le_dyadicMaximalFunction f hx

/-- If every dyadic cube containing `x` has average of `‖f‖ₑ` at most `a`, then
`dyadicMaximal f x ≤ a`. -/
theorem dyadicMaximal_le {f : (ι → ℝ) → F} {x : ι → ℝ} {a : ℝ≥0∞}
    (h : ∀ k m, x ∈ dyadicCubeOf k m →
      ⨍⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume ≤ a) :
    dyadicMaximal f x ≤ a := by
  rw [dyadicMaximal_eq_tauCeti_dyadicMaximalFunction]
  refine TauCeti.dyadicMaximalFunction_le fun j m hx ↦ ?_
  have hx' : x ∈ dyadicCubeOf (-j) m := by
    rwa [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg]
  simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg] using h (-j) m hx'

/-- Characterization of strict lower bounds on `dyadicMaximal f x`. -/
theorem lt_dyadicMaximal_iff {f : (ι → ℝ) → F} {x : ι → ℝ} {t : ℝ≥0∞} :
    t < dyadicMaximal f x ↔
      ∃ k m, x ∈ dyadicCubeOf k m ∧ t < ⨍⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume := by
  rw [dyadicMaximal_eq_tauCeti_dyadicMaximalFunction, TauCeti.lt_dyadicMaximalFunction_iff]
  constructor
  · rintro ⟨j, m, hx, hlt⟩
    refine ⟨-j, m, ?_, ?_⟩
    · rwa [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg]
    · rwa [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg]
  · rintro ⟨k, m, hx, hlt⟩
    refine ⟨-k, m, ?_, ?_⟩
    · rwa [dyadicCubeOf_eq_tauCeti_dyadicCube] at hx
    · rwa [dyadicCubeOf_eq_tauCeti_dyadicCube] at hlt

/-- The dyadic maximal function is Borel measurable for every function `f`. -/
@[fun_prop]
theorem measurable_dyadicMaximal (f : (ι → ℝ) → F) :
    Measurable (dyadicMaximal f) := by
  have heq : dyadicMaximal f = TauCeti.dyadicMaximalFunction f :=
    funext (dyadicMaximal_eq_tauCeti_dyadicMaximalFunction f)
  rw [heq]
  exact TauCeti.measurable_dyadicMaximalFunction f

/-- The dyadic maximal function of the zero function vanishes identically. -/
@[simp]
theorem dyadicMaximal_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (x : ι → ℝ) :
    dyadicMaximal (0 : (ι → ℝ) → G) x = 0 := by
  refine le_antisymm (dyadicMaximal_le fun k m _ ↦ ?_) zero_le
  simp

/-- The dyadic maximal function of a constant function equals its extended norm. -/
@[simp]
theorem dyadicMaximal_const (c : F) (x : ι → ℝ) :
    dyadicMaximal (fun _ : ι → ℝ ↦ c) x = ‖c‖ₑ := by
  refine le_antisymm (dyadicMaximal_le fun k m _ ↦ ?_) ?_
  · rw [setLAverage_const (volume_dyadicCubeOf_pos k m).ne' (volume_dyadicCubeOf_ne_top k m) ‖c‖ₑ]
  · have hmem := mem_dyadicCubeOf_self (0 : ℤ) x
    calc ‖c‖ₑ
        = ⨍⁻ _ in dyadicCubeOf 0 (dyadicCubeIndex 0 x), ‖c‖ₑ ∂volume :=
          (setLAverage_const (volume_dyadicCubeOf_pos 0 _).ne'
            (volume_dyadicCubeOf_ne_top 0 _) ‖c‖ₑ).symm
      _ ≤ dyadicMaximal (fun _ ↦ c) x := setLAverage_le_dyadicMaximal _ hmem

/-- Positive homogeneity of the dyadic maximal operator. -/
@[simp]
theorem dyadicMaximal_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (c : 𝕜) (f : (ι → ℝ) → F) (x : ι → ℝ) :
    dyadicMaximal (c • f) x = ‖c‖ₑ * dyadicMaximal f x := by
  rw [dyadicMaximal_def, dyadicMaximal_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  refine iSup_congr fun k ↦ iSup_congr fun m ↦ iSup_congr fun _ ↦ ?_
  rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

/-- Almost-everywhere monotonicity of the dyadic maximal operator in the extended norm. -/
theorem dyadicMaximal_mono_ae {G : Type*} [ENorm G] {f : (ι → ℝ) → F} {g : (ι → ℝ) → G}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : ι → ℝ) :
    dyadicMaximal f x ≤ dyadicMaximal g x := by
  refine dyadicMaximal_le fun k m hx ↦ ?_
  have hle :
      ⨍⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume ≤
        ⨍⁻ y in dyadicCubeOf k m, ‖g y‖ₑ ∂volume := by
    rw [setLAverage_eq, setLAverage_eq]
    exact ENNReal.div_le_div_right (lintegral_mono_ae (ae_restrict_of_ae h)) _
  exact hle.trans (setLAverage_le_dyadicMaximal g hx)

/-- Almost-everywhere congruence of the dyadic maximal operator in the extended norm. -/
theorem dyadicMaximal_congr_ae {G : Type*} [ENorm G] {f : (ι → ℝ) → F} {g : (ι → ℝ) → G}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ = ‖g y‖ₑ) (x : ι → ℝ) :
    dyadicMaximal f x = dyadicMaximal g x :=
  le_antisymm (dyadicMaximal_mono_ae (h.mono fun _ hy ↦ hy.le) x)
    (dyadicMaximal_mono_ae (h.mono fun _ hy ↦ hy.ge) x)

/-- The `L^∞` endpoint bound: `dyadicMaximal f x ≤ eLpNormEssSup f volume`. -/
theorem dyadicMaximal_le_eLpNormEssSup (f : (ι → ℝ) → F) (x : ι → ℝ) :
    dyadicMaximal f x ≤ eLpNormEssSup f volume := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact dyadicMaximal_le fun k m _ ↦ setLAverage_le_essSup _ _

/-- Pointwise comparison with the centered Hardy–Littlewood maximal operator:
`dyadicMaximal f x ≤ 2 ^ d * maximalFunction volume f x`. -/
theorem dyadicMaximal_le_two_pow_mul_maximalFunction (f : (ι → ℝ) → F) (x : ι → ℝ) :
    dyadicMaximal f x ≤ 2 ^ Fintype.card ι * TauCeti.maximalFunction volume f x := by
  rw [dyadicMaximal_eq_tauCeti_dyadicMaximalFunction]
  exact TauCeti.dyadicMaximalFunction_le_two_pow_mul_maximalFunction f x

/-- **Sharp constant-1 weak `(1, 1)` bound (Doob stopping-time inequality)**: for any function
`f : (ι → ℝ) → F` and any threshold `lam : ℝ≥0∞`,
`lam * volume {x | lam < dyadicMaximal f x} ≤ ∫⁻ x in {x | lam < dyadicMaximal f x}, ‖f x‖ₑ`. -/
theorem dyadicMaximal_weak_one_one_setLIntegral (f : (ι → ℝ) → F) (lam : ℝ≥0∞) :
    lam * volume {x | lam < dyadicMaximal f x} ≤
      ∫⁻ x in {x | lam < dyadicMaximal f x}, ‖f x‖ₑ ∂volume := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hQ (k : ℤ) (m : ι → ℤ) : dyadicCubeOf k m = Set.univ :=
      eq_univ_of_forall fun y ↦ mem_dyadicCubeOf_iff_index_eq.2 (Subsingleton.elim _ _)
    have hvol : volume (Set.univ : Set (ι → ℝ)) = 1 := by
      rw [← hQ 0 0, volume_dyadicCubeOf, Fintype.card_eq_zero, pow_zero, ENNReal.ofReal_one]
    have hM (x : ι → ℝ) : dyadicMaximal f x = ∫⁻ y, ‖f y‖ₑ ∂volume := by
      rw [dyadicMaximal_eq_tauCeti_dyadicMaximalFunction, TauCeti.dyadicMaximalFunction_def]
      have hQ' (k : ℤ) (m : ι → ℤ) : TauCeti.dyadicCube k m = Set.univ := by
        simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg] using hQ (-k) m
      simp only [hQ', Measure.restrict_univ, laverage_eq, hvol, div_one, iSup_const]
    simp only [hM]
    by_cases hlt : lam < ∫⁻ y, ‖f y‖ₑ ∂volume
    · simp [hlt, hvol, hlt.le]
    · simp [hlt]
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  set S : Set (ι → ℝ) := {x | lam < dyadicMaximal f x}
  rcases eq_or_ne (∫⁻ x in S, ‖f x‖ₑ ∂volume) ∞ with hS_top | hS_fin
  · simp [hS_top]
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (measurable_dyadicMaximal f)
  set g : (ι → ℝ) → ℝ≥0∞ := S.indicator fun x ↦ ‖f x‖ₑ
  have hg_fin : ∫⁻ x, g x ∂volume ≠ ∞ := by
    rwa [lintegral_indicator hS_meas]
  have hS_eq :
      S = ⋃ q ∈ TauCeti.calderonZygmundCubes g lam, TauCeti.dyadicCube q.1 q.2 := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hx
      have hx' : lam < TauCeti.dyadicMaximalFunction f x := by
        simpa only [S, mem_ofPred_eq, dyadicMaximal_eq_tauCeti_dyadicMaximalFunction] using hx
      obtain ⟨k, m, hxk, hlt⟩ := TauCeti.lt_dyadicMaximalFunction_iff.1 hx'
      have hsubS : TauCeti.dyadicCube k m ⊆ S := fun y hy ↦ by
        change lam < dyadicMaximal f y
        rw [dyadicMaximal_eq_tauCeti_dyadicMaximalFunction]
        exact hlt.trans_le (TauCeti.setLAverage_le_dyadicMaximalFunction f hy)
      have hlt_g : lam < ⨍⁻ y in TauCeti.dyadicCube k m, g y ∂volume := by
        have hcongr :
            ∫⁻ y in TauCeti.dyadicCube k m, g y ∂volume =
              ∫⁻ y in TauCeti.dyadicCube k m, ‖f y‖ₑ ∂volume :=
          setLIntegral_congr_fun (TauCeti.measurableSet_dyadicCube k m)
            fun y hy ↦ indicator_of_mem (hsubS hy) _
        simpa only [setLAverage_eq, hcongr] using hlt
      obtain ⟨q, hq, -, hsub⟩ :=
        TauCeti.exists_mem_calderonZygmundCubes_of_lt_setLAverage
          le_rfl (by simpa using hg_fin) hlam hlt_g
      exact ⟨q, hq, hsub hxk⟩
    · rintro ⟨q, hq, hxq⟩
      change lam < dyadicMaximal f x
      rw [dyadicMaximal_eq_tauCeti_dyadicMaximalFunction]
      have hg_le : ∀ y, g y ≤ ‖f y‖ₑ := fun y ↦ indicator_le_self _ _ y
      calc lam
          < ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, g y ∂volume :=
            TauCeti.lt_setLAverage_of_mem_calderonZygmundCubes hq
        _ ≤ ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume :=
            setLAverage_mono_ae _ (.of_forall hg_le)
        _ ≤ TauCeti.dyadicMaximalFunction f x :=
            TauCeti.setLAverage_le_dyadicMaximalFunction f hxq
  calc lam * volume S
      = lam * volume (⋃ q ∈ TauCeti.calderonZygmundCubes g lam, TauCeti.dyadicCube q.1 q.2) := by
          rw [← hS_eq]
    _ ≤ ∫⁻ x in ⋃ q ∈ TauCeti.calderonZygmundCubes g lam, TauCeti.dyadicCube q.1 q.2,
          g x ∂volume :=
        TauCeti.mul_volume_biUnion_calderonZygmundCubes_le
    _ = ∫⁻ x in S, g x ∂volume := by rw [← hS_eq]
    _ = ∫⁻ x in S, ‖f x‖ₑ ∂volume :=
        setLIntegral_congr_fun hS_meas fun x hx ↦ indicator_of_mem hx _

/-- Quotient form of the sharp constant-`1` weak `(1, 1)` inequality. -/
theorem dyadicMaximal_weak_one_one (f : (ι → ℝ) → F) {lam : ℝ≥0∞} (hlam : lam ≠ 0) :
    volume {x | lam < dyadicMaximal f x} ≤
      lam⁻¹ * ∫⁻ x in {x | lam < dyadicMaximal f x}, ‖f x‖ₑ ∂volume := by
  rcases eq_or_ne lam ∞ with rfl | hlam_top
  · simp
  calc volume {x | lam < dyadicMaximal f x}
      = lam⁻¹ * (lam * volume {x | lam < dyadicMaximal f x}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hlam hlam_top, one_mul]
    _ ≤ lam⁻¹ * ∫⁻ x in {x | lam < dyadicMaximal f x}, ‖f x‖ₑ ∂volume :=
        mul_le_mul_right (dyadicMaximal_weak_one_one_setLIntegral f lam) _

/-- Global weak `(1, 1)` bound for the dyadic maximal operator with constant `1`. -/
theorem mul_volume_lt_dyadicMaximal_le (f : (ι → ℝ) → F) (lam : ℝ≥0∞) :
    lam * volume {x | lam < dyadicMaximal f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂volume :=
  (dyadicMaximal_weak_one_one_setLIntegral f lam).trans (setLIntegral_le_lintegral _ _)

private theorem setLIntegral_Ioo_rpow_sub_two {r a : ℝ} (hr : 1 < r) (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ (r - 2)) ∂volume =
      ENNReal.ofReal (a ^ (r - 1) / (r - 1)) := by
  rcases eq_or_lt_of_le ha with rfl | _
  · simp [Real.zero_rpow (sub_pos.2 hr).ne']
  have hr2 : (-1 : ℝ) < r - 2 := by linarith
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hr2
  have hion : IntegrableOn (fun t : ℝ ↦ t ^ (r - 2)) (Set.Ioo 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).1 hint
  have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) a, 0 ≤ t ^ (r - 2) :=
    fun t ht ↦ Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hion (ae_restrict_of_forall_mem measurableSet_Ioo hnn)]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha]
  rw [_root_.integral_rpow (Or.inl hr2)]
  have hr1 : r - 2 + 1 = r - 1 := by ring
  rw [hr1, Real.zero_rpow (sub_pos.2 hr).ne', sub_zero]

/-- **Sharp Doob strong `(p, p)` inequality** (integral form) with exact constant
`(p / (p - 1)) ^ p` for all `1 < p < ∞`. -/
theorem lintegral_rpow_dyadicMaximal_le {f : (ι → ℝ) → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, dyadicMaximal f x ^ p ∂volume ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp
  have hC_pos : 0 < p / (p - 1) := div_pos hp_pos hp1_pos
  set A : ℝ≥0∞ := ∫⁻ x, dyadicMaximal f x ^ p ∂volume
  set B : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ p ∂volume
  rcases eq_or_ne B ∞ with hB_top | hB_fin
  · have hC_ne : ENNReal.ofReal (p / (p - 1)) ^ p ≠ 0 := by
      refine (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hC_pos) ENNReal.ofReal_ne_top).ne'
    simp [B, hB_top, ENNReal.mul_top hC_ne]
  have hA_lt_top : A < ∞ := by
    have hM_fin : ∫⁻ x, TauCeti.maximalFunction volume f x ^ p ∂volume < ∞ :=
      (TauCeti.lintegral_rpow_maximalFunction_le volume hf hp).trans_lt
        (ENNReal.mul_lt_top (by finiteness) hB_fin.lt_top)
    calc A
        ≤ ∫⁻ x, (2 ^ Fintype.card ι * TauCeti.maximalFunction volume f x) ^ p ∂volume :=
          lintegral_mono fun x ↦
            ENNReal.rpow_le_rpow (dyadicMaximal_le_two_pow_mul_maximalFunction f x) hp_pos.le
      _ = (2 ^ Fintype.card ι : ℝ≥0∞) ^ p *
            ∫⁻ x, TauCeti.maximalFunction volume f x ^ p ∂volume := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          exact lintegral_const_mul'' _
            ((TauCeti.measurable_maximalFunction volume f).pow_const p).aemeasurable
      _ < ∞ := ENNReal.mul_lt_top (by finiteness) hM_fin
  have hM_ae_lt : ∀ᵐ x ∂volume, dyadicMaximal f x < ∞ := by
    have hpow_lt : ∀ᵐ x ∂volume, dyadicMaximal f x ^ p < ∞ :=
      ae_lt_top ((measurable_dyadicMaximal f).pow_const p) hA_lt_top.ne
    filter_upwards [hpow_lt] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx
    exact lt_irrefl ∞ hx
  set u : (ι → ℝ) → ℝ := fun x ↦ (dyadicMaximal f x).toReal
  have hu_meas : Measurable u := (measurable_dyadicMaximal f).ennreal_toReal
  have hA_eq : A = ∫⁻ x, ENNReal.ofReal (u x ^ p) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hM_ae_lt] with x hx
    dsimp only [u]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
      ENNReal.ofReal_toReal hx.ne]
  have hstep1 :
      A ≤ ENNReal.ofReal (p / (p - 1)) *
        ∫⁻ x, ‖f x‖ₑ * dyadicMaximal f x ^ (p - 1) ∂volume := by
    rw [hA_eq, MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul volume
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) hu_meas.aemeasurable hp_pos]
    set S_pair : Set (ℝ × (ι → ℝ)) := {q | ENNReal.ofReal q.1 < dyadicMaximal f q.2}
    have hS_pair_meas : MeasurableSet S_pair :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
        ((measurable_dyadicMaximal f).comp measurable_snd)
    set F_prod : ℝ × (ι → ℝ) → ℝ≥0∞ := fun q ↦
      S_pair.indicator (fun q ↦ ‖f q.2‖ₑ * ENNReal.ofReal (q.1 ^ (p - 2))) q
    have hF_meas : AEMeasurable F_prod ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      refine AEMeasurable.indicator ?_ hS_pair_meas
      exact hf.comp_snd.mul
        ((ENNReal.measurable_ofReal.comp
          ((measurable_id.pow_const (p - 2)).comp measurable_fst)).aemeasurable)
    have hslice :
        ∀ t ∈ Set.Ioi (0 : ℝ),
          volume {x | t < u x} * ENNReal.ofReal (t ^ (p - 1)) ≤
            ∫⁻ x, F_prod (t, x) ∂volume := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hsub : {x | t < u x} ⊆ {x | ENNReal.ofReal t < dyadicMaximal f x} := by
        intro x hx
        by_cases htop : dyadicMaximal f x = ∞
        · simp [htop]
        · exact (ENNReal.ofReal_lt_iff_lt_toReal ht_pos.le htop).2 hx
      have hpow_split : t ^ (p - 1) = t * t ^ (p - 2) := by
        calc t ^ (p - 1) = t ^ (1 + (p - 2)) := by ring_nf
          _ = t ^ (1 : ℝ) * t ^ (p - 2) := Real.rpow_add ht_pos 1 (p - 2)
          _ = t * t ^ (p - 2) := by rw [Real.rpow_one]
      have hSt_meas : MeasurableSet {x | ENNReal.ofReal t < dyadicMaximal f x} :=
        measurableSet_lt measurable_const (measurable_dyadicMaximal f)
      calc volume {x | t < u x} * ENNReal.ofReal (t ^ (p - 1))
          = (ENNReal.ofReal t * volume {x | t < u x}) * ENNReal.ofReal (t ^ (p - 2)) := by
              rw [hpow_split, ENNReal.ofReal_mul ht_pos.le]
              ring
        _ ≤ (ENNReal.ofReal t * volume {x | ENNReal.ofReal t < dyadicMaximal f x}) *
              ENNReal.ofReal (t ^ (p - 2)) := by
              gcongr
        _ ≤ (∫⁻ x in {x | ENNReal.ofReal t < dyadicMaximal f x}, ‖f x‖ₑ ∂volume) *
              ENNReal.ofReal (t ^ (p - 2)) := by
              gcongr
              exact dyadicMaximal_weak_one_one_setLIntegral f (ENNReal.ofReal t)
        _ = ∫⁻ x in {x | ENNReal.ofReal t < dyadicMaximal f x},
              ‖f x‖ₑ * ENNReal.ofReal (t ^ (p - 2)) ∂volume := by
              rw [lintegral_mul_const'' _ hf.restrict]
        _ = ∫⁻ x, F_prod (t, x) ∂volume := by
              rw [← lintegral_indicator hSt_meas]
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : ENNReal.ofReal t < dyadicMaximal f x
              · simp [F_prod, S_pair, hx]
              · simp [F_prod, S_pair, hx]
    have htonelli :
        ∫⁻ t in Set.Ioi (0 : ℝ), volume {x | t < u x} * ENNReal.ofReal (t ^ (p - 1)) ∂volume ≤
          ENNReal.ofReal (p - 1)⁻¹ * ∫⁻ x, ‖f x‖ₑ * dyadicMaximal f x ^ (p - 1) ∂volume := by
      calc ∫⁻ t in Set.Ioi (0 : ℝ), volume {x | t < u x} * ENNReal.ofReal (t ^ (p - 1)) ∂volume
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x, F_prod (t, x) ∂volume ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hslice)
        _ = ∫⁻ x, ∫⁻ t in Set.Ioi (0 : ℝ), F_prod (t, x) ∂volume ∂volume :=
            lintegral_lintegral_swap hF_meas
        _ = ∫⁻ x, ENNReal.ofReal (p - 1)⁻¹ * (‖f x‖ₑ * dyadicMaximal f x ^ (p - 1)) ∂volume := by
            refine lintegral_congr_ae ?_
            filter_upwards [hM_ae_lt] with x hx
            have hinner :
                ∫⁻ t in Set.Ioi (0 : ℝ), F_prod (t, x) ∂volume =
                  ‖f x‖ₑ * ∫⁻ t in Set.Ioo (0 : ℝ) (u x), ENNReal.ofReal (t ^ (p - 2)) ∂volume := by
              have hset_eq :
                  Set.Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal t < dyadicMaximal f x} =
                    Set.Ioo (0 : ℝ) (u x) := by
                ext t
                simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
                constructor
                · rintro ⟨ht, hlt⟩
                  exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht.le hx.ne).1 hlt⟩
                · rintro ⟨ht, hlt⟩
                  exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht.le hx.ne).2 hlt⟩
              have hcongr_t :
                  ∫⁻ t in Set.Ioi (0 : ℝ), F_prod (t, x) ∂volume =
                    ∫⁻ t in Set.Ioi (0 : ℝ),
                      {t | ENNReal.ofReal t < dyadicMaximal f x}.indicator
                        (fun t ↦ ‖f x‖ₑ * ENNReal.ofReal (t ^ (p - 2))) t ∂volume := by
                refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
                by_cases ht : ENNReal.ofReal t < dyadicMaximal f x
                · simp [F_prod, S_pair, ht]
                · simp [F_prod, S_pair, ht]
              have hmeas_t : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 2)) :=
                ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2))
              rw [hcongr_t,
                lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
                Measure.restrict_restrict
                  (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
                inter_comm, hset_eq,
                lintegral_const_mul'' _ hmeas_t.aemeasurable]
            rw [hinner, setLIntegral_Ioo_rpow_sub_two hp ENNReal.toReal_nonneg,
              div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
              ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp1_pos.le,
              ENNReal.ofReal_toReal hx.ne]
            ring
        _ = ENNReal.ofReal (p - 1)⁻¹ *
              ∫⁻ x, ‖f x‖ₑ * dyadicMaximal f x ^ (p - 1) ∂volume := by
            exact lintegral_const_mul'' _
              (hf.mul ((measurable_dyadicMaximal f).pow_const (p - 1)).aemeasurable)
    calc ENNReal.ofReal p *
            ∫⁻ t in Set.Ioi (0 : ℝ), volume {x | t < u x} * ENNReal.ofReal (t ^ (p - 1)) ∂volume
        ≤ ENNReal.ofReal p *
            (ENNReal.ofReal (p - 1)⁻¹ * ∫⁻ x, ‖f x‖ₑ * dyadicMaximal f x ^ (p - 1) ∂volume) :=
          mul_le_mul_right htonelli _
      _ = ENNReal.ofReal (p / (p - 1)) *
            ∫⁻ x, ‖f x‖ₑ * dyadicMaximal f x ^ (p - 1) ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hp_pos.le, div_eq_mul_inv]
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [q]
    field_simp
    ring
  have hholder :
      ∫⁻ x, ‖f x‖ₑ * dyadicMaximal f x ^ (p - 1) ∂volume ≤
        B ^ (1 / p) * A ^ (1 / q) := by
    have hq_exp : ∀ x, (dyadicMaximal f x ^ (p - 1)) ^ q = dyadicMaximal f x ^ p := fun x ↦ by
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp [q]
      field_simp
    simpa only [Pi.mul_apply, hq_exp] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf
        ((measurable_dyadicMaximal f).pow_const (p - 1)).aemeasurable
  have hA_bound : A ≤ ENNReal.ofReal q * B ^ (1 / p) * A ^ (1 / q) := by
    calc A ≤ ENNReal.ofReal q * ∫⁻ x, ‖f x‖ₑ * dyadicMaximal f x ^ (p - 1) ∂volume := hstep1
      _ ≤ ENNReal.ofReal q * (B ^ (1 / p) * A ^ (1 / q)) := mul_le_mul_right hholder _
      _ = ENNReal.ofReal q * B ^ (1 / p) * A ^ (1 / q) := by rw [mul_assoc]
  have hA_rpow : A ^ (1 / p) ≤ ENNReal.ofReal q * B ^ (1 / p) := by
    rcases eq_or_ne A 0 with hA0 | hA_ne
    · rw [hA0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp_pos)]
      exact zero_le
    have hAq_ne0 : A ^ (1 / q) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA_ne) hA_lt_top.ne).ne'
    have hAq_top : A ^ (1 / q) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hC_pos.le) hA_lt_top.ne).ne
    have hA_split : A ^ (1 / p) * A ^ (1 / q) = A := by
      rw [← ENNReal.rpow_add _ _ hA_ne hA_lt_top.ne, one_div, one_div,
        hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hA_bound' : A ^ (1 / p) * A ^ (1 / q) ≤ ENNReal.ofReal q * B ^ (1 / p) * A ^ (1 / q) :=
      hA_split.le.trans hA_bound
    exact (ENNReal.mul_le_mul_iff_left hAq_ne0 hAq_top).1 hA_bound'
  calc A = (A ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal q * B ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hA_rpow hp_pos.le
    _ = ENNReal.ofReal q ^ p * (B ^ (1 / p)) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
    _ = ENNReal.ofReal q ^ p * B := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **Sharp Doob strong `(p, p)` inequality** in `Lᵖ` seminorm form for `1 < p < ∞`, with exact
constant `p / (p - 1)`. -/
theorem dyadicMaximal_strong_lp [TopologicalSpace F] {f : (ι → ℝ) → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (dyadicMaximal f) p volume ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr
  have hfle : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) ≤ eLpNorm f p volume := by
    by_cases hfm : AEStronglyMeasurable f volume
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hfm).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hfm]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (measurable_dyadicMaximal f).aestronglyMeasurable]
  calc (∫⁻ x, ‖dyadicMaximal f x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (p.toReal / (p.toReal - 1)) ^ p.toReal *
          ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        simpa only [eNorm_eq_self] using lintegral_rpow_dyadicMaximal_le hf hpr
    _ = (ENNReal.ofReal (p.toReal / (p.toReal - 1)) ^ p.toReal) ^ (1 / p.toReal) *
          (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
          (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm f p volume := by
        gcongr

/-- Unified sharp strong `(p, p)` inequality for all `1 < p ≤ ∞`, with constant `1` at `p = ∞`
and `p / (p - 1)` for `1 < p < ∞`. -/
theorem dyadicMaximal_strong_lp_of_one_lt [TopologicalSpace F] {f : (ι → ℝ) → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (dyadicMaximal f) p volume ≤
      (if p = ∞ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1))) *
        eLpNorm f p volume := by
  split_ifs with htop
  · subst htop
    rw [one_mul, eLpNorm_exponent_top (measurable_dyadicMaximal f).aestronglyMeasurable]
    by_cases hfm : AEStronglyMeasurable f volume
    · rw [eLpNorm_exponent_top hfm]
      exact eLpNormEssSup_le_of_ae_eNorm_bound
        (.of_forall fun x ↦ by simpa only [eNorm_eq_self] using dyadicMaximal_le_eLpNormEssSup f x)
    · simp [eLpNorm_of_not_aestronglyMeasurable hfm]
  · exact dyadicMaximal_strong_lp hf hp htop

end DyadicMaximal

/-- The dyadic maximal function preserves `MemLp` for all `1 < p ≤ ∞`. -/
theorem MemLp.dyadicMaximal {ι F : Type*} [Fintype ι] [TopologicalSpace F] [ContinuousENorm F]
    {f : (ι → ℝ) → F} {p : ℝ≥0∞} (hf : MemLp f p volume) (hp : 1 < p) :
    MemLp (dyadicMaximal f) p volume := by
  refine memLp_iff.2 ?_
  refine (dyadicMaximal_strong_lp_of_one_lt hf.aestronglyMeasurable.eNorm hp).trans_lt ?_
  split_ifs with htop
  · simpa using hf.eLpNorm_lt_top
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top

section CalderonZygmund

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The set of generation-indexed Calderón–Zygmund cubes of `f` at threshold `lam : ℝ`. -/
def czCubes (f : (ι → ℝ) → E) (lam : ℝ) : Set (ℤ × (ι → ℤ)) :=
  {q | (-q.1, q.2) ∈ TauCeti.calderonZygmundCubes (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal lam)}

/-- Definitional unfolding of `czCubes`. -/
theorem czCubes_def (f : (ι → ℝ) → E) (lam : ℝ) :
    czCubes f lam =
      {q | (-q.1, q.2) ∈ TauCeti.calderonZygmundCubes (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal lam)} := by
  rfl

/-- Characterization of membership in `czCubes`: maximal dyadic cubes on which the average of
`‖f‖ₑ` strictly exceeds `ENNReal.ofReal lam`. -/
theorem mem_czCubes_iff {f : (ι → ℝ) → E} {lam : ℝ} {q : ℤ × (ι → ℤ)} :
    q ∈ czCubes f lam ↔
      ENNReal.ofReal lam < ⨍⁻ x in dyadicCubeOf q.1 q.2, ‖f x‖ₑ ∂volume ∧
        ∀ j m, j < q.1 → dyadicCubeOf q.1 q.2 ⊆ dyadicCubeOf j m →
          ⨍⁻ x in dyadicCubeOf j m, ‖f x‖ₑ ∂volume ≤ ENNReal.ofReal lam := by
  rw [czCubes_def, mem_ofPred_eq, TauCeti.mem_calderonZygmundCubes,
    dyadicCubeOf_eq_tauCeti_dyadicCube]
  constructor
  · rintro ⟨hgt, hmax⟩
    refine ⟨hgt, fun j m hj hsub ↦ ?_⟩
    rw [dyadicCubeOf_eq_tauCeti_dyadicCube] at hsub ⊢
    exact hmax (-j) m (neg_lt_neg hj) hsub
  · rintro ⟨hgt, hmax⟩
    refine ⟨hgt, fun j m hj hsub ↦ ?_⟩
    have hj' : -j < q.1 := by omega
    have hsub' : TauCeti.dyadicCube (-q.1) q.2 ⊆ dyadicCubeOf (-j) m := by
      simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg] using hsub
    simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg] using hmax (-j) m hj' hsub'

private def czCubesEquiv (f : (ι → ℝ) → E) (lam : ℝ) :
    czCubes f lam ≃ TauCeti.calderonZygmundCubes (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal lam) where
  toFun q := ⟨(-q.1.1, q.1.2), q.2⟩
  invFun q := ⟨(-q.1.1, q.1.2), by simpa only [czCubes_def, mem_ofPred_eq, neg_neg] using q.2⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

/-- The Calderón–Zygmund cubes are pairwise disjoint. -/
theorem pairwiseDisjoint_czCubes (f : (ι → ℝ) → E) (lam : ℝ) :
    (czCubes f lam).PairwiseDisjoint fun q ↦ dyadicCubeOf q.1 q.2 := by
  intro q₁ hq₁ q₂ hq₂ hne
  change Disjoint (dyadicCubeOf q₁.1 q₁.2) (dyadicCubeOf q₂.1 q₂.2)
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube, dyadicCubeOf_eq_tauCeti_dyadicCube]
  rw [czCubes_def, mem_ofPred_eq] at hq₁ hq₂
  have hne' : (-q₁.1, q₁.2) ≠ (-q₂.1, q₂.2) := by
    intro heq
    apply hne
    have hpair := Prod.mk.inj heq
    exact Prod.ext (neg_inj.1 hpair.1) hpair.2
  exact TauCeti.pairwiseDisjoint_calderonZygmundCubes hq₁ hq₂ hne'

/-- Measure bound on the sum of volumes of all Calderón–Zygmund cubes. -/
theorem tsum_volume_czCubes_le (f : (ι → ℝ) → E) {lam : ℝ} (hlam : 0 < lam) :
    ∑' q : czCubes f lam, volume (dyadicCubeOf q.1.1 q.1.2) ≤
      (ENNReal.ofReal lam)⁻¹ * ∫⁻ x, ‖f x‖ₑ ∂volume := by
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have hsum_eq :
      ∑' q : czCubes f lam, volume (dyadicCubeOf q.1.1 q.1.2) =
        volume (⋃ q ∈ TauCeti.calderonZygmundCubes (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal lam),
          TauCeti.dyadicCube q.1 q.2) := by
    rw [measure_biUnion (to_countable _) TauCeti.pairwiseDisjoint_calderonZygmundCubes
      fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _]
    simp_rw [dyadicCubeOf_eq_tauCeti_dyadicCube]
    exact (czCubesEquiv f lam).tsum_eq fun q ↦ volume (TauCeti.dyadicCube q.1.1 q.1.2)
  rw [hsum_eq]
  have hmul := TauCeti.mul_volume_biUnion_calderonZygmundCubes_le
    (g := fun x ↦ ‖f x‖ₑ) (t := ENNReal.ofReal lam)
  calc volume (⋃ q ∈ TauCeti.calderonZygmundCubes (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal lam),
          TauCeti.dyadicCube q.1 q.2)
      = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam *
          volume (⋃ q ∈ TauCeti.calderonZygmundCubes (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal lam),
            TauCeti.dyadicCube q.1 q.2)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hlam0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal lam)⁻¹ *
          ∫⁻ x in ⋃ q ∈ TauCeti.calderonZygmundCubes (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal lam),
            TauCeti.dyadicCube q.1 q.2, ‖f x‖ₑ ∂volume := mul_le_mul_right hmul _
    _ ≤ (ENNReal.ofReal lam)⁻¹ * ∫⁻ x, ‖f x‖ₑ ∂volume :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _

variable [NormedSpace ℝ E]

/-- The good part of the Calderón–Zygmund decomposition of `f` at height `lam`. -/
noncomputable def czGood (f : (ι → ℝ) → E) (lam : ℝ) : (ι → ℝ) → E :=
  TauCeti.calderonZygmundGood f (ENNReal.ofReal lam)

/-- Definitional unfolding of `czGood`. -/
theorem czGood_def (f : (ι → ℝ) → E) (lam : ℝ) :
    czGood f lam = TauCeti.calderonZygmundGood f (ENNReal.ofReal lam) := by
  rfl

/-- The bad part of `f` associated with a generation-indexed dyadic cube `q`. -/
noncomputable def czBad (f : (ι → ℝ) → E) (q : ℤ × (ι → ℤ)) : (ι → ℝ) → E :=
  TauCeti.calderonZygmundBad f (-q.1, q.2)

/-- Definitional unfolding of `czBad`. -/
theorem czBad_def (f : (ι → ℝ) → E) (q : ℤ × (ι → ℤ)) :
    czBad f q = TauCeti.calderonZygmundBad f (-q.1, q.2) := by
  rfl

/-- On its cube `q`, `czBad f q` equals `f` minus the average of `f` over that cube. -/
@[simp]
theorem czBad_of_mem {f : (ι → ℝ) → E} {q : ℤ × (ι → ℤ)} {x : ι → ℝ}
    (hx : x ∈ dyadicCubeOf q.1 q.2) :
    czBad f q x = f x - ⨍ y in dyadicCubeOf q.1 q.2, f y ∂volume := by
  rw [czBad_def, dyadicCubeOf_eq_tauCeti_dyadicCube]
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube] at hx
  exact TauCeti.calderonZygmundBad_of_mem hx

/-- Outside its cube `q`, `czBad f q` vanishes. -/
@[simp]
theorem czBad_of_notMem {f : (ι → ℝ) → E} {q : ℤ × (ι → ℤ)} {x : ι → ℝ}
    (hx : x ∉ dyadicCubeOf q.1 q.2) :
    czBad f q x = 0 := by
  rw [czBad_def]
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube] at hx
  exact TauCeti.calderonZygmundBad_of_notMem hx

/-- On any Calderón–Zygmund cube, `czGood f lam` equals the average of `f` over that cube. -/
theorem czGood_of_mem {f : (ι → ℝ) → E} {lam : ℝ} {q : ℤ × (ι → ℤ)} {x : ι → ℝ}
    (hq : q ∈ czCubes f lam) (hx : x ∈ dyadicCubeOf q.1 q.2) :
    czGood f lam x = ⨍ y in dyadicCubeOf q.1 q.2, f y ∂volume := by
  rw [czGood_def, dyadicCubeOf_eq_tauCeti_dyadicCube]
  rw [czCubes_def, mem_ofPred_eq] at hq
  rw [dyadicCubeOf_eq_tauCeti_dyadicCube] at hx
  exact TauCeti.calderonZygmundGood_of_mem hq hx

/-- Off all Calderón–Zygmund cubes, `czGood f lam` agrees with `f`. -/
theorem czGood_of_forall_notMem {f : (ι → ℝ) → E} {lam : ℝ} {x : ι → ℝ}
    (hx : ∀ q ∈ czCubes f lam, x ∉ dyadicCubeOf q.1 q.2) :
    czGood f lam x = f x := by
  rw [czGood_def]
  refine TauCeti.calderonZygmundGood_of_forall_notMem fun q hq hxq ↦ ?_
  have hq' : (-q.1, q.2) ∈ czCubes f lam := by
    simpa only [czCubes_def, mem_ofPred_eq, neg_neg] using hq
  have hxq' : x ∈ dyadicCubeOf (-q.1) q.2 := by
    simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg] using hxq
  exact hx (-q.1, q.2) hq' hxq'

/-- Pointwise Calderón–Zygmund decomposition identity: `g + ∑' q, b q = f`. -/
theorem czGood_add_tsum_czBad (f : (ι → ℝ) → E) (lam : ℝ) (x : ι → ℝ) :
    czGood f lam x + ∑' q : czCubes f lam, czBad f q.1 x = f x := by
  rw [czGood_def]
  have htsum :
      ∑' q : czCubes f lam, czBad f q.1 x =
        ∑' q : TauCeti.calderonZygmundCubes (fun y ↦ ‖f y‖ₑ) (ENNReal.ofReal lam),
          TauCeti.calderonZygmundBad f q.1 x := by
    exact (czCubesEquiv f lam).tsum_eq
      (fun q ↦ TauCeti.calderonZygmundBad f q.1 x)
  rw [htsum]
  exact TauCeti.calderonZygmundGood_add_tsum_calderonZygmundBad f (ENNReal.ofReal lam) x

/-- The good part of an integrable function is integrable. -/
theorem integrable_czGood {f : (ι → ℝ) → E} (hf : Integrable f volume) (lam : ℝ) :
    Integrable (czGood f lam) volume := by
  rw [czGood_def]
  exact TauCeti.integrable_calderonZygmundGood hf (ENNReal.ofReal lam)

/-- Every bad part of an integrable function is integrable. -/
theorem integrable_czBad {f : (ι → ℝ) → E} (hf : Integrable f volume) (q : ℤ × (ι → ℤ)) :
    Integrable (czBad f q) volume := by
  rw [czBad_def]
  exact TauCeti.integrable_calderonZygmundBad hf (-q.1, q.2)

/-- Each bad part has vanishing Bochner integral over its supporting dyadic cube. -/
theorem integral_czBad_cube_eq_zero (f : (ι → ℝ) → E) (q : ℤ × (ι → ℤ)) :
    ∫ x in dyadicCubeOf q.1 q.2, czBad f q x ∂volume = 0 := by
  have hind : (dyadicCubeOf q.1 q.2).indicator (czBad f q) = czBad f q := by
    ext x
    by_cases hx : x ∈ dyadicCubeOf q.1 q.2
    · simp [hx]
    · simp [hx]
  rw [← integral_indicator (measurableSet_dyadicCubeOf q.1 q.2), hind, czBad_def]
  exact TauCeti.integral_calderonZygmundBad f (-q.1, q.2)

/-- Extended average bound for each bad part on its Calderón–Zygmund cube. -/
theorem setLAverage_czBad_le {f : (ι → ℝ) → E} {lam : ℝ} {q : ℤ × (ι → ℤ)}
    (hq : q ∈ czCubes f lam) :
    ⨍⁻ x in dyadicCubeOf q.1 q.2, ‖czBad f q x‖ₑ ∂volume ≤
      2 ^ (Fintype.card ι + 1) * ENNReal.ofReal lam := by
  have hind :
      ∫⁻ x in dyadicCubeOf q.1 q.2, ‖czBad f q x‖ₑ ∂volume =
        ∫⁻ x, ‖czBad f q x‖ₑ ∂volume := by
    rw [← lintegral_indicator (measurableSet_dyadicCubeOf q.1 q.2)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ dyadicCubeOf q.1 q.2
    · simp [hx]
    · simp [hx]
  have hbad_le :
      ∫⁻ x, ‖czBad f q x‖ₑ ∂volume ≤ 2 * ∫⁻ x in dyadicCubeOf q.1 q.2, ‖f x‖ₑ ∂volume := by
    rw [czBad_def, dyadicCubeOf_eq_tauCeti_dyadicCube]
    exact TauCeti.lintegral_enorm_calderonZygmundBad_le f (-q.1, q.2)
  have havg_f :
      ⨍⁻ x in dyadicCubeOf q.1 q.2, ‖f x‖ₑ ∂volume ≤
        2 ^ Fintype.card ι * ENNReal.ofReal lam := by
    rw [czCubes_def, mem_ofPred_eq] at hq
    rw [dyadicCubeOf_eq_tauCeti_dyadicCube]
    have h := TauCeti.setLAverage_le_of_mem_calderonZygmundCubes hq
    exact h
  calc ⨍⁻ x in dyadicCubeOf q.1 q.2, ‖czBad f q x‖ₑ ∂volume
      = (∫⁻ x in dyadicCubeOf q.1 q.2, ‖czBad f q x‖ₑ ∂volume) /
          volume (dyadicCubeOf q.1 q.2) := setLAverage_eq _ _ _
    _ = (∫⁻ x, ‖czBad f q x‖ₑ ∂volume) / volume (dyadicCubeOf q.1 q.2) := by rw [hind]
    _ ≤ (2 * ∫⁻ x in dyadicCubeOf q.1 q.2, ‖f x‖ₑ ∂volume) /
          volume (dyadicCubeOf q.1 q.2) := ENNReal.div_le_div_right hbad_le _
    _ = 2 * ⨍⁻ x in dyadicCubeOf q.1 q.2, ‖f x‖ₑ ∂volume := by
          rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, setLAverage_eq]
    _ ≤ 2 * (2 ^ Fintype.card ι * ENNReal.ofReal lam) := mul_le_mul_right havg_f 2
    _ = 2 ^ (Fintype.card ι + 1) * ENNReal.ofReal lam := by
          rw [pow_succ', mul_assoc]

/-- Bochner average bound for each bad part on its Calderón–Zygmund cube. -/
theorem setAverage_norm_czBad_le {f : (ι → ℝ) → E} (hf : Integrable f volume) {lam : ℝ}
    (hlam : 0 ≤ lam) {q : ℤ × (ι → ℤ)} (hq : q ∈ czCubes f lam) :
    ⨍ x in dyadicCubeOf q.1 q.2, ‖czBad f q x‖ ∂volume ≤
      (2 : ℝ) ^ (Fintype.card ι + 1) * lam := by
  have hb : Integrable (czBad f q) volume := integrable_czBad hf q
  have hvol_pos : (0 : ℝ≥0∞) < volume (dyadicCubeOf q.1 q.2) := volume_dyadicCubeOf_pos q.1 q.2
  have hvol_ne_top : volume (dyadicCubeOf q.1 q.2) ≠ ∞ := volume_dyadicCubeOf_ne_top q.1 q.2
  have hvol_real_pos : 0 < (volume (dyadicCubeOf q.1 q.2)).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_ne_top
  have hle_enn :
      ENNReal.ofReal (⨍ x in dyadicCubeOf q.1 q.2, ‖czBad f q x‖ ∂volume) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (Fintype.card ι + 1) * lam) := by
    have hlhs :
        ENNReal.ofReal (⨍ x in dyadicCubeOf q.1 q.2, ‖czBad f q x‖ ∂volume) =
          ⨍⁻ x in dyadicCubeOf q.1 q.2, ‖czBad f q x‖ₑ ∂volume := by
      rw [setAverage_eq, smul_eq_mul, Measure.real_def,
        ENNReal.ofReal_mul (inv_nonneg.2 hvol_real_pos.le),
        ENNReal.ofReal_inv_of_pos hvol_real_pos, ENNReal.ofReal_toReal hvol_ne_top,
        ofReal_integral_norm_eq_lintegral_eNorm hb.integrableOn,
        setLAverage_eq, div_eq_mul_inv, mul_comm]
    have hrhs :
        ENNReal.ofReal ((2 : ℝ) ^ (Fintype.card ι + 1) * lam) =
          2 ^ (Fintype.card ι + 1) * ENNReal.ofReal lam := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [hlhs, hrhs]
    exact setLAverage_czBad_le hq
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_enn

/-- Pointwise almost-everywhere `L^∞` bound on the good part in positive dimension. -/
theorem ae_norm_czGood_le [Nonempty ι] {f : (ι → ℝ) → E} (hf : Integrable f volume) {lam : ℝ}
    (hlam : 0 < lam) :
    ∀ᵐ x ∂volume, ‖czGood f lam x‖ ≤ (2 : ℝ) ^ Fintype.card ι * lam := by
  have hlam' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  filter_upwards [TauCeti.ae_enorm_calderonZygmundGood_le hf hlam'] with x hx
  rw [← czGood_def] at hx
  have hrhs :
      (2 : ℝ≥0∞) ^ Fintype.card ι * ENNReal.ofReal lam =
        ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι * lam) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [hrhs, ← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hx

/-- Extended `L¹` norm contraction for the good part. -/
theorem lintegral_enorm_czGood_le (f : (ι → ℝ) → E) (lam : ℝ) :
    ∫⁻ x, ‖czGood f lam x‖ₑ ∂volume ≤ ∫⁻ x, ‖f x‖ₑ ∂volume := by
  rw [czGood_def]
  exact TauCeti.lintegral_enorm_calderonZygmundGood_le f (ENNReal.ofReal lam)

/-- Bochner `L¹` norm contraction for the good part. -/
theorem integral_norm_czGood_le {f : (ι → ℝ) → E} (hf : Integrable f volume) (lam : ℝ) :
    ∫ x, ‖czGood f lam x‖ ∂volume ≤ ∫ x, ‖f x‖ ∂volume := by
  have hg := integrable_czGood hf lam
  have hle :
      ENNReal.ofReal (∫ x, ‖czGood f lam x‖ ∂volume) ≤
        ENNReal.ofReal (∫ x, ‖f x‖ ∂volume) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hg, ofReal_integral_norm_eq_lintegral_eNorm hf]
    exact lintegral_enorm_czGood_le f lam
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 hle

/-- `L²` energy estimate for the good part in positive dimension. -/
theorem sq_eLpNorm_czGood_le [Nonempty ι] {f : (ι → ℝ) → E} (hf : Integrable f volume) {lam : ℝ}
    (hlam : 0 < lam) :
    eLpNorm (czGood f lam) 2 volume ^ 2 ≤
      2 ^ Fintype.card ι * ENNReal.ofReal lam * ∫⁻ x, ‖f x‖ₑ ∂volume := by
  rw [czGood_def]
  exact TauCeti.sq_eLpNorm_calderonZygmundGood_le hf (ENNReal.ofReal_pos.2 hlam).ne'

/-- **Calderón–Zygmund decomposition** of an integrable normed-space-valued function on `ι → ℝ`
at height `lam > 0`. -/
theorem calderon_zygmund_decomp [Nonempty ι]
    {f : (ι → ℝ) → E} (hf : Integrable f volume) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (g : (ι → ℝ) → E) (I : Set (ℤ × (ι → ℤ))) (b : I → (ι → ℝ) → E),
      I.PairwiseDisjoint (fun q ↦ dyadicCubeOf q.1 q.2) ∧
      (∀ x, f x = g x + ∑' q : I, b q x) ∧
      Integrable g volume ∧
      (∀ᵐ x, ‖g x‖ ≤ (2 : ℝ) ^ Fintype.card ι * lam) ∧
      (∫ x, ‖g x‖ ∂volume ≤ ∫ x, ‖f x‖ ∂volume) ∧
      (∀ q : I, ∀ x, x ∉ dyadicCubeOf q.1.1 q.1.2 → b q x = 0) ∧
      (∀ q : I, Integrable (b q) volume) ∧
      (∀ q : I, ∫ x in dyadicCubeOf q.1.1 q.1.2, b q x ∂volume = 0) ∧
      (∀ q : I, ⨍ x in dyadicCubeOf q.1.1 q.1.2, ‖b q x‖ ∂volume ≤
        (2 : ℝ) ^ (Fintype.card ι + 1) * lam) ∧
      (∑' q : I, volume (dyadicCubeOf q.1.1 q.1.2) ≤
        (ENNReal.ofReal lam)⁻¹ * ∫⁻ x, ‖f x‖ₑ ∂volume) :=
  ⟨czGood f lam, czCubes f lam, fun q ↦ czBad f q.1,
    pairwiseDisjoint_czCubes f lam,
    fun x ↦ (czGood_add_tsum_czBad f lam x).symm,
    integrable_czGood hf lam,
    ae_norm_czGood_le hf hlam,
    integral_norm_czGood_le hf lam,
    fun _ _ hx ↦ czBad_of_notMem hx,
    fun q ↦ integrable_czBad hf q.1,
    fun q ↦ integral_czBad_cube_eq_zero f q.1,
    fun q ↦ setAverage_norm_czBad_le hf hlam.le q.2,
    tsum_volume_czCubes_le f hlam⟩

end CalderonZygmund

section Witnesses

/-- Non-vacuity witness: the unit dyadic cube at generation `0` in `Fin 1 → ℝ` has volume `1`. -/
theorem volume_dyadicCubeOf_zero_fin1 :
    volume (dyadicCubeOf (ι := Fin 1) 0 0) = 1 := by
  simp [volume_dyadicCubeOf]

/-- Explicit two-child dyadic partition of the unit interval cube `[0, 1)` in `Fin 1 → ℝ`. -/
theorem iUnion_dyadicChildren_zero_fin1 :
    dyadicCubeOf (ι := Fin 1) 1 (fun _ ↦ 0) ∪ dyadicCubeOf (ι := Fin 1) 1 (fun _ ↦ 1) =
      dyadicCubeOf (ι := Fin 1) 0 0 := by
  rw [← iUnion_dyadicChildren_eq (ι := Fin 1) 0 0]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (h0 | h1)
    · exact ⟨fun _ ↦ false, by simpa using h0⟩
    · exact ⟨fun _ ↦ true, by simpa using h1⟩
  · rintro ⟨b, hb⟩
    cases h : b 0
    · left
      have heq : (fun i : Fin 1 ↦ 2 * (0 : Fin 1 → ℤ) i + if b i then (1 : ℤ) else 0) =
          fun _ ↦ 0 := by
        ext i; fin_cases i; simp [h]
      rwa [heq] at hb
    · right
      have heq : (fun i : Fin 1 ↦ 2 * (0 : Fin 1 → ℤ) i + if b i then (1 : ℤ) else 0) =
          fun _ ↦ 1 := by
        ext i; fin_cases i; simp [h]
      rwa [heq] at hb

/-- Sharpness witness for `dyadicMaximal_weak_one_one_setLIntegral` on `Fin 1 → ℝ`: for the
indicator of `[0, 1)` and any threshold `lam ∈ [1/2, 1)`, the superlevel set `{lam < M_d f}` is
exactly `[0, 1)` of volume `1`, while `∫⁻ ‖f‖ₑ = 1`. -/
theorem dyadicMaximal_indicator_unit_cube_fin1 :
    let f : (Fin 1 → ℝ) → ℝ := (dyadicCubeOf 0 0).indicator fun _ ↦ 1
    (∫⁻ x, ‖f x‖ₑ ∂volume = 1) ∧
    (∀ x ∈ dyadicCubeOf (ι := Fin 1) 0 0, dyadicMaximal f x = 1) ∧
    (∀ lam : ℝ≥0∞, (2 : ℝ≥0∞)⁻¹ ≤ lam → lam < 1 →
      {x | lam < dyadicMaximal f x} = dyadicCubeOf 0 0 ∧
      lam * volume {x | lam < dyadicMaximal f x} = lam) := by
  intro f
  have hQ0_meas : MeasurableSet (dyadicCubeOf (ι := Fin 1) 0 0) :=
    measurableSet_dyadicCubeOf 0 0
  have hint_f : ∫⁻ x, ‖f x‖ₑ ∂volume = 1 := by
    have hnorm :
        (fun x ↦ ‖f x‖ₑ) = (dyadicCubeOf (ι := Fin 1) 0 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ dyadicCubeOf (ι := Fin 1) 0 0 <;> simp [f, hx]
    rw [hnorm, lintegral_indicator hQ0_meas, setLIntegral_const, one_mul,
      volume_dyadicCubeOf_zero_fin1]
  have hf_le_one : ∀ x, ‖f x‖ₑ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ dyadicCubeOf (ι := Fin 1) 0 0 <;> simp [f, hx]
  have hM_le_one : ∀ x, dyadicMaximal f x ≤ 1 := fun x ↦ by
    refine dyadicMaximal_le fun k m _ ↦ ?_
    calc ⨍⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume
        ≤ ⨍⁻ _ in dyadicCubeOf k m, (1 : ℝ≥0∞) ∂volume :=
          setLAverage_mono_ae _ (.of_forall hf_le_one)
      _ = 1 := setLAverage_const (volume_dyadicCubeOf_pos k m).ne'
          (volume_dyadicCubeOf_ne_top k m) 1
  have hM_on : ∀ x ∈ dyadicCubeOf (ι := Fin 1) 0 0, dyadicMaximal f x = 1 := fun x hx ↦ by
    refine le_antisymm (hM_le_one x) ?_
    have havg : ⨍⁻ y in dyadicCubeOf (ι := Fin 1) 0 0, ‖f y‖ₑ ∂volume = 1 := by
      rw [setLAverage_eq, volume_dyadicCubeOf_zero_fin1, div_one]
      have hcongr :
          ∫⁻ y in dyadicCubeOf (ι := Fin 1) 0 0, ‖f y‖ₑ ∂volume =
            ∫⁻ _ in dyadicCubeOf (ι := Fin 1) 0 0, (1 : ℝ≥0∞) ∂volume :=
        setLIntegral_congr_fun hQ0_meas fun y hy ↦ by simp [f, hy]
      rw [hcongr, setLIntegral_const, one_mul, volume_dyadicCubeOf_zero_fin1]
    rw [← havg]
    exact setLAverage_le_dyadicMaximal f hx
  have hM_off : ∀ x ∉ dyadicCubeOf (ι := Fin 1) 0 0, dyadicMaximal f x ≤ (2 : ℝ≥0∞)⁻¹ := by
    intro x hx
    refine dyadicMaximal_le fun k m hxm ↦ ?_
    by_cases hk : 0 ≤ k
    · rcases dyadicCubeOf_subset_or_disjoint hk m 0 with hsub | hdisj
      · exact False.elim (hx (hsub hxm))
      · have hzero : ∫⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume = 0 := by
          have hcongr :
              ∫⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume =
                ∫⁻ _ in dyadicCubeOf k m, (0 : ℝ≥0∞) ∂volume :=
            setLIntegral_congr_fun (measurableSet_dyadicCubeOf k m) fun y hy ↦ by
              have hnot : y ∉ dyadicCubeOf (ι := Fin 1) 0 0 := Set.disjoint_left.1 hdisj hy
              simp [f, hnot]
          rw [hcongr, lintegral_zero]
        simp [setLAverage_eq, hzero]
    · push Not at hk
      have hneg : 1 ≤ -k := by omega
      have hvol_ge : (2 : ℝ≥0∞) ≤ volume (dyadicCubeOf k m) := by
        rw [volume_dyadicCubeOf, Fintype.card_fin, pow_one]
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (-k) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ (-k) := zpow_le_zpow_right₀ one_le_two hneg
        simpa using ENNReal.ofReal_le_ofReal h2
      calc ⨍⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume
          = (∫⁻ y in dyadicCubeOf k m, ‖f y‖ₑ ∂volume) / volume (dyadicCubeOf k m) :=
            setLAverage_eq _ _ _
        _ ≤ (∫⁻ y, ‖f y‖ₑ ∂volume) / (2 : ℝ≥0∞) :=
            ENNReal.div_le_div (setLIntegral_le_lintegral _ _) hvol_ge
        _ = (2 : ℝ≥0∞)⁻¹ := by rw [hint_f, one_div]
  refine ⟨hint_f, hM_on, fun lam hlam_lo hlam_hi ↦ ?_⟩
  have hset : {x | lam < dyadicMaximal f x} = dyadicCubeOf (ι := Fin 1) 0 0 := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro hlt
      by_contra hx
      exact not_lt_of_ge ((hM_off x hx).trans hlam_lo) hlt
    · intro hx
      rwa [hM_on x hx]
  exact ⟨hset, by rw [hset, volume_dyadicCubeOf_zero_fin1, mul_one]⟩

/-- Non-degenerate Calderón–Zygmund witness on `Fin 1 → ℝ`: for `f = 2 · 1_{[0, 1/2)}` at
threshold `lam = 1 / 2`, the unit cube `(0, 0)` is selected in `czCubes f (1 / 2)`, `czGood`
evaluates to `1` at `0`, `czBad` evaluates to `1 ≠ 0` at `0`, and `czBad` has integral `0` over
`[0, 1)`. -/
theorem calderonZygmund_witness_fin1 :
    let f : (Fin 1 → ℝ) → ℝ := (dyadicCubeOf 1 0).indicator fun _ ↦ 2
    ((0 : ℤ), (0 : Fin 1 → ℤ)) ∈ czCubes f (1 / 2) ∧
    czGood f (1 / 2) 0 = 1 ∧
    czBad f (0, 0) 0 = 1 ∧
    czBad f (0, 0) 0 ≠ 0 ∧
    ∫ x in dyadicCubeOf (ι := Fin 1) 0 0, czBad f (0, 0) x ∂volume = 0 := by
  intro f
  have hQ1_meas : MeasurableSet (dyadicCubeOf (ι := Fin 1) 1 0) :=
    measurableSet_dyadicCubeOf 1 0
  have hQ1_vol : volume (dyadicCubeOf (ι := Fin 1) 1 0) = ENNReal.ofReal (1 / 2) := by
    rw [volume_dyadicCubeOf, Fintype.card_fin, pow_one]
    norm_num
  have hQ1_sub : dyadicCubeOf (ι := Fin 1) 1 0 ⊆ dyadicCubeOf (ι := Fin 1) 0 0 := by
    have h := dyadicCubeOf_subset_dyadicParent (ι := Fin 1) 1 0
    have hpar : dyadicParent (ι := Fin 1) 1 0 = (0, 0) := by
      ext <;> simp [dyadicParent_def]
    simpa [hpar] using h
  have hnorm2 : ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 := by
    rw [← ofReal_norm]
    norm_num
  have hnorm_eq : (fun x ↦ ‖f x‖ₑ) =
      (dyadicCubeOf (ι := Fin 1) 1 0).indicator (fun _ ↦ ENNReal.ofReal 2) := by
    ext x
    by_cases hx : x ∈ dyadicCubeOf (ι := Fin 1) 1 0
    · simp [f, hx, hnorm2]
    · simp [f, hx]
  have hint_enorm : ∫⁻ x, ‖f x‖ₑ ∂volume = 1 := by
    rw [hnorm_eq, lintegral_indicator hQ1_meas, setLIntegral_const, hQ1_vol,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hint_Q0_enorm : ∫⁻ x in dyadicCubeOf (ι := Fin 1) 0 0, ‖f x‖ₑ ∂volume = 1 := by
    rw [hnorm_eq, lintegral_indicator hQ1_meas, Measure.restrict_restrict hQ1_meas,
      inter_eq_self_of_subset_left hQ1_sub, setLIntegral_const, hQ1_vol,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hmem_cz : ((0 : ℤ), (0 : Fin 1 → ℤ)) ∈ czCubes f (1 / 2) := by
    rw [mem_czCubes_iff]
    refine ⟨?_, fun j m hj _ ↦ ?_⟩
    · rw [setLAverage_eq, hint_Q0_enorm, volume_dyadicCubeOf_zero_fin1, div_one]
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) < ENNReal.ofReal 1 :=
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
      simp [ENNReal.ofReal_one] at hhalf ⊢
    · have hneg : 1 ≤ -j := by omega
      have hvol_ge : (2 : ℝ≥0∞) ≤ volume (dyadicCubeOf j m) := by
        rw [volume_dyadicCubeOf, Fintype.card_fin, pow_one]
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (-j) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ (-j) := zpow_le_zpow_right₀ one_le_two hneg
        simpa using ENNReal.ofReal_le_ofReal h2
      calc ⨍⁻ x in dyadicCubeOf j m, ‖f x‖ₑ ∂volume
          = (∫⁻ x in dyadicCubeOf j m, ‖f x‖ₑ ∂volume) / volume (dyadicCubeOf j m) :=
            setLAverage_eq _ _ _
        _ ≤ (∫⁻ x, ‖f x‖ₑ ∂volume) / (2 : ℝ≥0∞) :=
            ENNReal.div_le_div (setLIntegral_le_lintegral _ _) hvol_ge
        _ = ENNReal.ofReal (1 / 2) := by
            rw [hint_enorm, one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos,
              ENNReal.ofReal_ofNat]
  have h0_Q1 : (0 : Fin 1 → ℝ) ∈ dyadicCubeOf (ι := Fin 1) 1 0 := by
    simp [mem_dyadicCubeOf_iff]
  have h0_Q0 : (0 : Fin 1 → ℝ) ∈ dyadicCubeOf (ι := Fin 1) 0 0 := hQ1_sub h0_Q1
  have havg_f : ⨍ y in dyadicCubeOf (ι := Fin 1) 0 0, f y ∂volume = 1 := by
    rw [setAverage_eq, Measure.real_def, volume_dyadicCubeOf_zero_fin1, ENNReal.toReal_one,
      inv_one, one_smul]
    rw [integral_indicator hQ1_meas, Measure.restrict_restrict hQ1_meas,
      inter_eq_self_of_subset_left hQ1_sub, setIntegral_const, smul_eq_mul,
      Measure.real_def, hQ1_vol, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hgood0 : czGood f (1 / 2) 0 = 1 := by
    rw [czGood_of_mem hmem_cz h0_Q0, havg_f]
  have hbad0 : czBad f (0, 0) 0 = 1 := by
    rw [czBad_of_mem h0_Q0, havg_f]
    simp [f, h0_Q1]
    norm_num
  exact ⟨hmem_cz, hgood0, hbad0, by rw [hbad0]; norm_num,
    integral_czBad_cube_eq_zero f (0, 0)⟩

end Witnesses

end PaperLib.Analysis.HarmonicAnalysis
