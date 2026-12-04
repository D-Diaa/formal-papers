/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.Linarith

/-!
# Unit-Interval Fuzzy Sets, Łukasiewicz Operations, and Fuzzy Points

This module develops foundational operations and point-set duality for unit-interval fuzzy sets
`FuzzySet.LFuzzySet unitInterval Y` on a universe `Y`, serving as the basis for Chang–Goguen and
Pu–Liu fuzzy topology:

1. **Standard complement and Łukasiewicz connectives** (`PaperLib.FuzzySet.LFuzzySet`):
   - `PaperLib.FuzzySet.LFuzzySet.compl`: pointwise involutive complement $\mu^c(y) = 1 - \mu(y)$
     via `unitInterval.symm`, with order-reversing and complete-lattice De Morgan laws
     (`compl_compl`, `compl_antitone`, `compl_le_compl_iff`, `compl_bot`, `compl_top`,
     `compl_sup`, `compl_inf`, `compl_sSup`, `compl_sInf`, `compl_iSup`, `compl_iInf`).
   - `PaperLib.FuzzySet.LFuzzySet.lukAdd`, `PaperLib.FuzzySet.LFuzzySet.lukMul`,
     `PaperLib.FuzzySet.LFuzzySet.lukSub`: pointwise Łukasiewicz bounded sum
     $(\mu \oplus \nu)(y) = \min(\mu(y) + \nu(y), 1)$, Łukasiewicz product
     $(\mu \odot \nu)(y) = \max(\mu(y) + \nu(y) - 1, 0)$, and bounded difference
     $(\mu \ominus \nu)(y) = \max(\mu(y) - \nu(y), 0)$, with commutativity, associativity,
     identity/absorbing laws, monotonicity, De Morgan dualities, and residual inequalities.
2. **Crisp subsets and set quasi-coincidence** (`PaperLib.FuzzySet.LFuzzySet.crisp`,
   `PaperLib.FuzzySet.LFuzzySet.IsCrisp`, `PaperLib.FuzzySet.LFuzzySet.QuasiCoincident`):
   - Characteristic fuzzy sets `crisp s`, crispness predicate `IsCrisp`, Boolean complementation
     laws on crisp sets, the disjoint-join identity `lukAdd_eq_sup_of_inf_eq_bot`, and
     set quasi-coincidence $\mu \mathbin{q} \nu \iff \exists y,\, 1 < \mu(y) + \nu(y)$ with
     `le_iff_not_quasiCoincident_compl`.
3. **Fuzzy points, membership, quasi-coincidence, and resolution**
   (`PaperLib.FuzzyTopology.FuzzyPoint`):
   - Bundled fuzzy points `FuzzyPoint Y` with support `support : Y` and strictly positive
     grade `val : unitInterval`, smart constructor `FuzzyPoint.mk'`, singleton fuzzy set
     embedding `FuzzyPoint.toFuzzySet`, point membership `p ∈ μ` (`p.val ≤ μ p.support`),
     point quasi-coincidence `p.QuasiCoincident μ` (`1 < p.val + μ p.support`), complement
     duality between `∈` and `QuasiCoincident`, fuzzy-point extensionality and resolution
     (`PaperLib.FuzzySet.LFuzzySet.le_iff_forall_fuzzyPoint`,
     `PaperLib.FuzzySet.LFuzzySet.ext_fuzzyPoint`,
     `PaperLib.FuzzySet.LFuzzySet.iSup_fuzzyPoint_eq`), and non-vacuity/separation witnesses
     (`PaperLib.FuzzyTopology.exists_fuzzyPoint`,
     `PaperLib.FuzzyTopology.exists_quasiCoincident_not_mem`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.FuzzySet.LFuzzySet.compl`, `PaperLib.FuzzySet.LFuzzySet.lukAdd`,
  `PaperLib.FuzzySet.LFuzzySet.lukMul`, `PaperLib.FuzzySet.LFuzzySet.lukSub`,
  `PaperLib.FuzzySet.LFuzzySet.crisp`, `PaperLib.FuzzySet.LFuzzySet.IsCrisp`,
  `PaperLib.FuzzySet.LFuzzySet.QuasiCoincident`: standard complement, Łukasiewicz connectives,
  crisp subsets, and set quasi-coincidence on `FuzzySet.LFuzzySet unitInterval Y`.
- `PaperLib.FuzzyTopology.FuzzyPoint`, `PaperLib.FuzzyTopology.FuzzyPoint.mk'`,
  `PaperLib.FuzzyTopology.FuzzyPoint.toFuzzySet`, `PaperLib.FuzzyTopology.FuzzyPoint.Mem`,
  `PaperLib.FuzzyTopology.FuzzyPoint.QuasiCoincident`: fuzzy points, singleton fuzzy sets,
  membership, and quasi-coincidence.
- `PaperLib.FuzzySet.LFuzzySet.le_iff_forall_fuzzyPoint`,
  `PaperLib.FuzzySet.LFuzzySet.ext_fuzzyPoint`,
  `PaperLib.FuzzySet.LFuzzySet.iSup_fuzzyPoint_eq`: order, extensionality, and supremum resolution
  by fuzzy points.
- `PaperLib.FuzzyTopology.exists_fuzzyPoint`,
  `PaperLib.FuzzyTopology.exists_quasiCoincident_not_mem`: non-vacuity of `FuzzyPoint` and
  separation between quasi-coincidence and membership.

## References

- L. A. Zadeh, *Fuzzy sets*, Information and Control 8 (1965), 338–353.
- J. A. Goguen, *L-fuzzy sets*, J. Math. Anal. Appl. 18 (1967), 145–174,
  DOI `10.1016/0022-247x(67)90189-8`.
- P.-M. Pu and Y.-M. Liu, *Fuzzy topology. I. Neighborhood structure of a fuzzy point and
  Moore-Smith convergence*, J. Math. Anal. Appl. 76 (1980), 571–599,
  DOI `10.1016/0022-247x(80)90048-7`.
- Y.-M. Liu and M.-K. Luo, *Fuzzy Topology*, World Scientific, River Edge, NJ, 1997,
  ISBN `978-981-02-2894-1`.
- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic, Kluwer Academic
  Publishers, Dordrecht, 2000, DOI `10.1007/978-94-015-9540-7`.

## Tags

fuzzy set, unit interval, Lukasiewicz connectives, fuzzy point, quasi-coincidence
-/

public section

namespace PaperLib.FuzzySet.LFuzzySet

open _root_.FuzzySet _root_.FuzzySet.LFuzzySet

variable {Y : Type*}

/-! ### Standard Complement on Unit-Interval Fuzzy Sets -/

/-- Standard involutive fuzzy complement $\mu^c(y) = 1 - \mu(y)$ on
`LFuzzySet unitInterval Y`, defined pointwise via `unitInterval.symm`. -/
@[expose] def compl (μ : LFuzzySet unitInterval Y) : LFuzzySet unitInterval Y :=
  ⟨fun y ↦ unitInterval.symm (μ y)⟩

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.compl`. -/
lemma compl_def (μ : LFuzzySet unitInterval Y) :
    compl μ = ⟨fun y ↦ unitInterval.symm (μ y)⟩ := rfl

/-- Pointwise evaluation of `PaperLib.FuzzySet.LFuzzySet.compl`. -/
@[simp, grind =] lemma compl_apply (μ : LFuzzySet unitInterval Y) (y : Y) :
    compl μ y = unitInterval.symm (μ y) := rfl

/-- Real-valued coercion formula for `PaperLib.FuzzySet.LFuzzySet.compl`. -/
lemma coe_compl_apply (μ : LFuzzySet unitInterval Y) (y : Y) :
    (compl μ y : ℝ) = 1 - μ y := rfl

/-- Double complementation is the identity on `LFuzzySet unitInterval Y`. -/
@[simp, grind =] theorem compl_compl (μ : LFuzzySet unitInterval Y) :
    compl (compl μ) = μ := by
  refine LFuzzySet.ext (funext fun y ↦ ?_)
  simp only [compl_apply, unitInterval.symm_symm]

/-- Complementation is antitone on `LFuzzySet unitInterval Y`. -/
theorem compl_antitone :
    Antitone (compl : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y) :=
  fun _ _ h y ↦ unitInterval.symm_le_symm.mpr (h y)

/-- Complementation reverses order on `LFuzzySet unitInterval Y`. -/
@[grind =] theorem compl_le_compl_iff {μ ν : LFuzzySet unitInterval Y} :
    compl μ ≤ compl ν ↔ ν ≤ μ :=
  ⟨fun h y ↦ unitInterval.symm_le_symm.mp (h y), fun h ↦ compl_antitone h⟩

/-- The complement of the bottom fuzzy set `⊥` is `⊤`. -/
@[simp, grind =] theorem compl_bot :
    compl (⊥ : LFuzzySet unitInterval Y) = ⊤ := by
  refine LFuzzySet.ext (funext fun y ↦ ?_)
  rw [compl_apply, bot_apply, top_apply]
  exact unitInterval.symm_zero

/-- The complement of the top fuzzy set `⊤` is `⊥`. -/
@[simp, grind =] theorem compl_top :
    compl (⊤ : LFuzzySet unitInterval Y) = ⊥ := by
  refine LFuzzySet.ext (funext fun y ↦ ?_)
  rw [compl_apply, top_apply, bot_apply]
  exact unitInterval.symm_one

/-- De Morgan law for binary joins: `compl (μ ⊔ ν) = compl μ ⊓ compl ν`. -/
@[simp, grind =] theorem compl_sup (μ ν : LFuzzySet unitInterval Y) :
    compl (μ ⊔ ν) = compl μ ⊓ compl ν := by
  ext y
  simp only [compl_apply, unitInterval.coe_symm_eq, sup_apply, inf_apply,
    Set.Icc.coe_sup, Set.Icc.coe_inf]
  rcases le_total (μ y : ℝ) (ν y) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- De Morgan law for binary meets: `compl (μ ⊓ ν) = compl μ ⊔ compl ν`. -/
@[simp, grind =] theorem compl_inf (μ ν : LFuzzySet unitInterval Y) :
    compl (μ ⊓ ν) = compl μ ⊔ compl ν := by
  ext y
  simp only [compl_apply, unitInterval.coe_symm_eq, inf_apply, sup_apply,
    Set.Icc.coe_inf, Set.Icc.coe_sup]
  rcases le_total (μ y : ℝ) (ν y) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

/-- Complete De Morgan law for set suprema: `compl (sSup S) = sInf (compl '' S)`. -/
theorem compl_sSup (S : Set (LFuzzySet unitInterval Y)) :
    compl (sSup S) = sInf (compl '' S) := by
  refine LFuzzySet.ext (funext fun y ↦ ?_)
  rw [LFuzzySet.sInf_apply]
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨ν, ⟨μ, hμ, rfl⟩, rfl⟩
    exact compl_antitone (le_sSup hμ) y
  · rw [compl_apply, LFuzzySet.sSup_apply, unitInterval.le_symm_comm]
    refine sSup_le ?_
    rintro _ ⟨μ, hμ, rfl⟩
    rw [unitInterval.le_symm_comm, ← compl_apply]
    exact sInf_le ⟨compl μ, ⟨μ, hμ, rfl⟩, rfl⟩

/-- Complete De Morgan law for set infima: `compl (sInf S) = sSup (compl '' S)`. -/
theorem compl_sInf (S : Set (LFuzzySet unitInterval Y)) :
    compl (sInf S) = sSup (compl '' S) := by
  refine LFuzzySet.ext (funext fun y ↦ ?_)
  rw [LFuzzySet.sSup_apply]
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [compl_apply, LFuzzySet.sInf_apply, unitInterval.symm_le_comm]
    refine le_sInf ?_
    rintro _ ⟨μ, hμ, rfl⟩
    rw [unitInterval.symm_le_comm, ← compl_apply]
    exact le_sSup ⟨compl μ, ⟨μ, hμ, rfl⟩, rfl⟩
  · rintro _ ⟨ν, ⟨μ, hμ, rfl⟩, rfl⟩
    exact compl_antitone (sInf_le hμ) y

/-- Complete De Morgan law for indexed suprema:
`compl (⨆ i, μ i) = ⨅ i, compl (μ i)`. -/
theorem compl_iSup {ι : Sort*} (μ : ι → LFuzzySet unitInterval Y) :
    compl (⨆ i, μ i) = ⨅ i, compl (μ i) := by
  refine LFuzzySet.ext (funext fun y ↦ ?_)
  rw [LFuzzySet.iInf_apply]
  refine le_antisymm (le_iInf fun i ↦ compl_antitone (le_iSup μ i) y) ?_
  rw [compl_apply, LFuzzySet.iSup_apply, unitInterval.le_symm_comm]
  refine iSup_le fun i ↦ ?_
  rw [unitInterval.le_symm_comm, ← compl_apply]
  exact iInf_le (fun j ↦ compl (μ j) y) i

/-- Complete De Morgan law for indexed infima:
`compl (⨅ i, μ i) = ⨆ i, compl (μ i)`. -/
theorem compl_iInf {ι : Sort*} (μ : ι → LFuzzySet unitInterval Y) :
    compl (⨅ i, μ i) = ⨆ i, compl (μ i) := by
  refine LFuzzySet.ext (funext fun y ↦ ?_)
  rw [LFuzzySet.iSup_apply]
  refine le_antisymm ?_ (iSup_le fun i ↦ compl_antitone (iInf_le μ i) y)
  rw [compl_apply, LFuzzySet.iInf_apply, unitInterval.symm_le_comm]
  refine le_iInf fun i ↦ ?_
  rw [unitInterval.symm_le_comm, ← compl_apply]
  exact le_iSup (fun j ↦ compl (μ j) y) i

/-! ### Łukasiewicz Operations on Unit-Interval Fuzzy Sets -/

/-- Łukasiewicz bounded sum $(\mu \oplus \nu)(y) = \min(\mu(y) + \nu(y), 1)$ on
`LFuzzySet unitInterval Y`. -/
@[expose] def lukAdd (μ ν : LFuzzySet unitInterval Y) : LFuzzySet unitInterval Y :=
  ⟨fun y ↦ ⟨min ((μ y : ℝ) + ν y) 1,
    le_min (add_nonneg (μ y).2.1 (ν y).2.1) zero_le_one, min_le_right _ _⟩⟩

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.lukAdd`. -/
lemma lukAdd_def (μ ν : LFuzzySet unitInterval Y) :
    lukAdd μ ν = ⟨fun y ↦ ⟨min ((μ y : ℝ) + ν y) 1,
      le_min (add_nonneg (μ y).2.1 (ν y).2.1) zero_le_one, min_le_right _ _⟩⟩ := rfl

/-- Pointwise evaluation of `PaperLib.FuzzySet.LFuzzySet.lukAdd` coerced to `ℝ`. -/
@[simp, grind =] lemma lukAdd_apply (μ ν : LFuzzySet unitInterval Y) (y : Y) :
    (lukAdd μ ν y : ℝ) = min ((μ y : ℝ) + ν y) 1 := rfl

/-- Łukasiewicz product (strong conjunction)
$(\mu \odot \nu)(y) = \max(\mu(y) + \nu(y) - 1, 0)$ on `LFuzzySet unitInterval Y`. -/
@[expose] def lukMul (μ ν : LFuzzySet unitInterval Y) : LFuzzySet unitInterval Y :=
  ⟨fun y ↦ ⟨max ((μ y : ℝ) + ν y - 1) 0,
    le_max_right _ _, max_le (by linarith [(μ y).2.2, (ν y).2.2]) zero_le_one⟩⟩

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.lukMul`. -/
lemma lukMul_def (μ ν : LFuzzySet unitInterval Y) :
    lukMul μ ν = ⟨fun y ↦ ⟨max ((μ y : ℝ) + ν y - 1) 0,
      le_max_right _ _, max_le (by linarith [(μ y).2.2, (ν y).2.2]) zero_le_one⟩⟩ := rfl

/-- Pointwise evaluation of `PaperLib.FuzzySet.LFuzzySet.lukMul` coerced to `ℝ`. -/
@[simp, grind =] lemma lukMul_apply (μ ν : LFuzzySet unitInterval Y) (y : Y) :
    (lukMul μ ν y : ℝ) = max ((μ y : ℝ) + ν y - 1) 0 := rfl

/-- Łukasiewicz bounded difference $(\mu \ominus \nu)(y) = \max(\mu(y) - \nu(y), 0)$ on
`LFuzzySet unitInterval Y`. -/
@[expose] def lukSub (μ ν : LFuzzySet unitInterval Y) : LFuzzySet unitInterval Y :=
  ⟨fun y ↦ ⟨max ((μ y : ℝ) - ν y) 0,
    le_max_right _ _, max_le (by linarith [(μ y).2.2, (ν y).2.1]) zero_le_one⟩⟩

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.lukSub`. -/
lemma lukSub_def (μ ν : LFuzzySet unitInterval Y) :
    lukSub μ ν = ⟨fun y ↦ ⟨max ((μ y : ℝ) - ν y) 0,
      le_max_right _ _, max_le (by linarith [(μ y).2.2, (ν y).2.1]) zero_le_one⟩⟩ := rfl

/-- Pointwise evaluation of `PaperLib.FuzzySet.LFuzzySet.lukSub` coerced to `ℝ`. -/
@[simp, grind =] lemma lukSub_apply (μ ν : LFuzzySet unitInterval Y) (y : Y) :
    (lukSub μ ν y : ℝ) = max ((μ y : ℝ) - ν y) 0 := rfl

/-- Commutativity of Łukasiewicz addition `lukAdd`. -/
theorem lukAdd_comm (μ ν : LFuzzySet unitInterval Y) : lukAdd μ ν = lukAdd ν μ := by
  ext y
  simp only [lukAdd_apply, add_comm]

/-- Associativity of Łukasiewicz addition `lukAdd`. -/
theorem lukAdd_assoc (μ ν η : LFuzzySet unitInterval Y) :
    lukAdd (lukAdd μ ν) η = lukAdd μ (lukAdd ν η) := by
  ext y
  simp only [lukAdd_apply]
  rcases le_total ((μ y : ℝ) + ν y) 1 with hab | hab <;>
    rcases le_total ((ν y : ℝ) + η y) 1 with hbc | hbc
  · rw [min_eq_left hab, min_eq_left hbc, add_assoc]
  · rw [min_eq_left hab, min_eq_right hbc, min_eq_right (by linarith [(μ y).2.1]),
      min_eq_right (by linarith [(μ y).2.1])]
  · rw [min_eq_right hab, min_eq_left hbc, min_eq_right (by linarith [(η y).2.1]),
      min_eq_right (by linarith [(η y).2.1])]
  · rw [min_eq_right hab, min_eq_right hbc, min_eq_right (by linarith [(η y).2.1]),
      min_eq_right (by linarith [(μ y).2.1])]

/-- Right identity law for `lukAdd`: `lukAdd μ ⊥ = μ`. -/
@[simp, grind =] theorem lukAdd_bot (μ : LFuzzySet unitInterval Y) : lukAdd μ ⊥ = μ := by
  ext y
  simp only [lukAdd_apply, bot_apply, Set.Icc.coe_bot, add_zero, min_eq_left (μ y).2.2]

/-- Left identity law for `lukAdd`: `lukAdd ⊥ μ = μ`. -/
@[simp, grind =] theorem bot_lukAdd (μ : LFuzzySet unitInterval Y) :
    lukAdd (⊥ : LFuzzySet unitInterval Y) μ = μ := by
  rw [lukAdd_comm, lukAdd_bot]

/-- Right absorbing law for `lukAdd`: `lukAdd μ ⊤ = ⊤`. -/
@[simp, grind =] theorem lukAdd_top (μ : LFuzzySet unitInterval Y) : lukAdd μ ⊤ = ⊤ := by
  ext y
  simp only [lukAdd_apply, top_apply, Set.Icc.coe_top,
    min_eq_right (le_add_of_nonneg_left (μ y).2.1)]

/-- Left absorbing law for `lukAdd`: `lukAdd ⊤ μ = ⊤`. -/
@[simp, grind =] theorem top_lukAdd (μ : LFuzzySet unitInterval Y) :
    lukAdd (⊤ : LFuzzySet unitInterval Y) μ = ⊤ := by
  rw [lukAdd_comm, lukAdd_top]

/-- Joint monotonicity of `lukAdd`. -/
theorem lukAdd_mono {μ₁ μ₂ ν₁ ν₂ : LFuzzySet unitInterval Y}
    (hμ : μ₁ ≤ μ₂) (hν : ν₁ ≤ ν₂) : lukAdd μ₁ ν₁ ≤ lukAdd μ₂ ν₂ := by
  intro y
  change (lukAdd μ₁ ν₁ y : ℝ) ≤ (lukAdd μ₂ ν₂ y : ℝ)
  simp only [lukAdd_apply]
  have hμy : (μ₁ y : ℝ) ≤ μ₂ y := hμ y
  have hνy : (ν₁ y : ℝ) ≤ ν₂ y := hν y
  exact min_le_min (add_le_add hμy hνy) le_rfl

/-- Left monotonicity of `lukAdd`. -/
theorem lukAdd_mono_left {μ₁ μ₂ : LFuzzySet unitInterval Y}
    (hμ : μ₁ ≤ μ₂) (ν : LFuzzySet unitInterval Y) : lukAdd μ₁ ν ≤ lukAdd μ₂ ν :=
  lukAdd_mono hμ le_rfl

/-- Right monotonicity of `lukAdd`. -/
theorem lukAdd_mono_right (μ : LFuzzySet unitInterval Y)
    {ν₁ ν₂ : LFuzzySet unitInterval Y} (hν : ν₁ ≤ ν₂) : lukAdd μ ν₁ ≤ lukAdd μ ν₂ :=
  lukAdd_mono le_rfl hν

/-- Every fuzzy set is bounded above by its Łukasiewicz sum with any fuzzy set on the right. -/
theorem le_lukAdd_left (μ ν : LFuzzySet unitInterval Y) : μ ≤ lukAdd μ ν := by
  simpa only [lukAdd_bot] using lukAdd_mono_right μ (bot_le : (⊥ : LFuzzySet unitInterval Y) ≤ ν)

/-- Every fuzzy set is bounded above by its Łukasiewicz sum with any fuzzy set on the left. -/
theorem le_lukAdd_right (μ ν : LFuzzySet unitInterval Y) : ν ≤ lukAdd μ ν := by
  rw [lukAdd_comm]
  exact le_lukAdd_left ν μ

/-- Distributivity inequality of `lukAdd` over binary meets:
`lukAdd μ η ⊓ lukAdd ν η ≤ lukAdd (μ ⊓ ν) η`. -/
theorem inf_lukAdd_le (μ ν η : LFuzzySet unitInterval Y) :
    lukAdd μ η ⊓ lukAdd ν η ≤ lukAdd (μ ⊓ ν) η := by
  intro y
  change ((lukAdd μ η ⊓ lukAdd ν η) y : ℝ) ≤ (lukAdd (μ ⊓ ν) η y : ℝ)
  simp only [inf_apply, Set.Icc.coe_inf, lukAdd_apply, min_add]
  rw [min_min_min_comm, min_self]

/-- De Morgan duality between `lukAdd` and `lukMul`:
`compl (lukAdd μ ν) = lukMul (compl μ) (compl ν)`. -/
theorem compl_lukAdd (μ ν : LFuzzySet unitInterval Y) :
    compl (lukAdd μ ν) = lukMul (compl μ) (compl ν) := by
  ext y
  simp only [compl_apply, unitInterval.coe_symm_eq, lukAdd_apply, lukMul_apply]
  rcases le_total ((μ y : ℝ) + ν y) 1 with hab | hab
  · rw [min_eq_left hab, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right hab, max_eq_right (by linarith)]
    ring

/-- De Morgan duality between `lukMul` and `lukAdd`:
`compl (lukMul μ ν) = lukAdd (compl μ) (compl ν)`. -/
theorem compl_lukMul (μ ν : LFuzzySet unitInterval Y) :
    compl (lukMul μ ν) = lukAdd (compl μ) (compl ν) := by
  ext y
  simp only [compl_apply, unitInterval.coe_symm_eq, lukMul_apply, lukAdd_apply]
  rcases le_total 1 ((μ y : ℝ) + ν y) with hab | hab
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring

/-- Commutativity of Łukasiewicz multiplication `lukMul`. -/
theorem lukMul_comm (μ ν : LFuzzySet unitInterval Y) : lukMul μ ν = lukMul ν μ := by
  ext y
  simp only [lukMul_apply, add_comm]

/-- Associativity of Łukasiewicz multiplication `lukMul`. -/
theorem lukMul_assoc (μ ν η : LFuzzySet unitInterval Y) :
    lukMul (lukMul μ ν) η = lukMul μ (lukMul ν η) := by
  rw [← compl_compl (lukMul (lukMul μ ν) η), ← compl_compl (lukMul μ (lukMul ν η))]
  congr 1
  simp only [compl_lukMul, lukAdd_assoc]

/-- Right identity law for `lukMul`: `lukMul μ ⊤ = μ`. -/
@[simp, grind =] theorem lukMul_top (μ : LFuzzySet unitInterval Y) : lukMul μ ⊤ = μ := by
  rw [← compl_compl (lukMul μ ⊤), compl_lukMul, compl_top, lukAdd_bot, compl_compl]

/-- Left identity law for `lukMul`: `lukMul ⊤ μ = μ`. -/
@[simp, grind =] theorem top_lukMul (μ : LFuzzySet unitInterval Y) :
    lukMul (⊤ : LFuzzySet unitInterval Y) μ = μ := by
  rw [lukMul_comm, lukMul_top]

/-- Right absorbing law for `lukMul`: `lukMul μ ⊥ = ⊥`. -/
@[simp, grind =] theorem lukMul_bot (μ : LFuzzySet unitInterval Y) : lukMul μ ⊥ = ⊥ := by
  rw [← compl_compl (lukMul μ ⊥), compl_lukMul, compl_bot, lukAdd_top, compl_top]

/-- Left absorbing law for `lukMul`: `lukMul ⊥ μ = ⊥`. -/
@[simp, grind =] theorem bot_lukMul (μ : LFuzzySet unitInterval Y) :
    lukMul (⊥ : LFuzzySet unitInterval Y) μ = ⊥ := by
  rw [lukMul_comm, lukMul_bot]

/-- Joint monotonicity of `lukMul`. -/
theorem lukMul_mono {μ₁ μ₂ ν₁ ν₂ : LFuzzySet unitInterval Y}
    (hμ : μ₁ ≤ μ₂) (hν : ν₁ ≤ ν₂) : lukMul μ₁ ν₁ ≤ lukMul μ₂ ν₂ := by
  intro y
  change (lukMul μ₁ ν₁ y : ℝ) ≤ (lukMul μ₂ ν₂ y : ℝ)
  simp only [lukMul_apply]
  have hμy : (μ₁ y : ℝ) ≤ μ₂ y := hμ y
  have hνy : (ν₁ y : ℝ) ≤ ν₂ y := hν y
  exact max_le_max (sub_le_sub_right (add_le_add hμy hνy) 1) le_rfl

/-- Bounded difference with `⊥` on the right is the identity: `lukSub μ ⊥ = μ`. -/
@[simp, grind =] theorem lukSub_bot (μ : LFuzzySet unitInterval Y) : lukSub μ ⊥ = μ := by
  ext y
  simp only [lukSub_apply, bot_apply, Set.Icc.coe_bot, sub_zero, max_eq_left (μ y).2.1]

/-- Bounded difference from `⊥` on the left is `⊥`: `lukSub ⊥ μ = ⊥`. -/
@[simp, grind =] theorem bot_lukSub (μ : LFuzzySet unitInterval Y) :
    lukSub (⊥ : LFuzzySet unitInterval Y) μ = ⊥ := by
  ext y
  simp only [lukSub_apply, bot_apply, Set.Icc.coe_bot, zero_sub,
    max_eq_right (neg_nonpos.mpr (μ y).2.1)]

/-- Bounded difference with `⊤` on the right is `⊥`: `lukSub μ ⊤ = ⊥`. -/
@[simp, grind =] theorem lukSub_top (μ : LFuzzySet unitInterval Y) : lukSub μ ⊤ = ⊥ := by
  ext y
  simp only [lukSub_apply, top_apply, Set.Icc.coe_top, bot_apply, Set.Icc.coe_bot,
    max_eq_right (sub_nonpos.mpr (μ y).2.2)]

/-- Self bounded difference vanishes: `lukSub μ μ = ⊥`. -/
@[simp, grind =] theorem lukSub_self (μ : LFuzzySet unitInterval Y) : lukSub μ μ = ⊥ := by
  ext y
  simp only [lukSub_apply, bot_apply, Set.Icc.coe_bot, sub_self, max_self]

/-- Bounded difference is bounded above by its left argument: `lukSub μ ν ≤ μ`. -/
theorem lukSub_le_left (μ ν : LFuzzySet unitInterval Y) : lukSub μ ν ≤ μ := by
  intro y
  change (lukSub μ ν y : ℝ) ≤ (μ y : ℝ)
  simp only [lukSub_apply]
  exact max_le (sub_le_self _ (ν y).2.1) (μ y).2.1

/-- Left monotonicity of `lukSub`. -/
theorem lukSub_mono_left {μ₁ μ₂ : LFuzzySet unitInterval Y}
    (hμ : μ₁ ≤ μ₂) (ν : LFuzzySet unitInterval Y) : lukSub μ₁ ν ≤ lukSub μ₂ ν := by
  intro y
  change (lukSub μ₁ ν y : ℝ) ≤ (lukSub μ₂ ν y : ℝ)
  simp only [lukSub_apply]
  have hμy : (μ₁ y : ℝ) ≤ μ₂ y := hμ y
  exact max_le_max (sub_le_sub_right hμy _) le_rfl

/-- Right antitonicity of `lukSub`. -/
theorem lukSub_antitone_right (μ : LFuzzySet unitInterval Y) : Antitone (lukSub μ) := by
  intro ν₁ ν₂ hν y
  change (lukSub μ ν₂ y : ℝ) ≤ (lukSub μ ν₁ y : ℝ)
  simp only [lukSub_apply]
  have hνy : (ν₁ y : ℝ) ≤ ν₂ y := hν y
  exact max_le_max (sub_le_sub_left hνy _) le_rfl

/-- Identity relating bounded difference and Łukasiewicz multiplication:
`lukSub μ (compl ν) = lukMul μ ν`. -/
theorem lukSub_compl_eq_lukMul (μ ν : LFuzzySet unitInterval Y) :
    lukSub μ (compl ν) = lukMul μ ν := by
  ext y
  simp only [lukSub_apply, compl_apply, unitInterval.coe_symm_eq, lukMul_apply]
  ring_nf

/-- Complement of `lukSub μ (compl ν)`:
`compl (lukSub μ (compl ν)) = lukAdd (compl μ) (compl ν)`. -/
theorem compl_lukSub_compl (μ ν : LFuzzySet unitInterval Y) :
    compl (lukSub μ (compl ν)) = lukAdd (compl μ) (compl ν) := by
  rw [lukSub_compl_eq_lukMul, compl_lukMul]

/-- Residuation inequality for Łukasiewicz operations:
`ν ≤ lukAdd (lukSub μ (compl ν)) (compl μ)`. -/
theorem lukSub_compl_lukAdd_le (μ ν : LFuzzySet unitInterval Y) :
    ν ≤ lukAdd (lukSub μ (compl ν)) (compl μ) := by
  intro y
  change (ν y : ℝ) ≤ (lukAdd (lukSub μ (compl ν)) (compl μ) y : ℝ)
  simp only [lukAdd_apply, lukSub_apply, compl_apply, unitInterval.coe_symm_eq]
  refine le_min ?_ (ν y).2.2
  have h1 : (μ y : ℝ) - (1 - (ν y : ℝ)) ≤ max ((μ y : ℝ) - (1 - (ν y : ℝ))) 0 :=
    le_max_left _ _
  linarith

/-! ### Crisp Subsets and Set Quasi-Coincidence -/

/-- Characteristic unit-interval fuzzy set of a crisp subset `s : Set Y`, taking value `1` on
`s` and `0` outside `s`. -/
@[expose] noncomputable def crisp (s : Set Y) : LFuzzySet unitInterval Y :=
  by classical exact ⟨fun y ↦ if y ∈ s then 1 else 0⟩

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.crisp`. -/
lemma crisp_def (s : Set Y) :
    crisp s = by classical exact ⟨fun y ↦ if y ∈ s then 1 else 0⟩ := rfl

/-- Pointwise evaluation of `PaperLib.FuzzySet.LFuzzySet.crisp`. -/
@[simp, grind =] lemma crisp_apply (s : Set Y) (y : Y) :
    crisp s y = by classical exact if y ∈ s then 1 else 0 := rfl

/-- A unit-interval fuzzy set `μ` is crisp if every membership grade is `0` or `1`. -/
@[expose] def IsCrisp (μ : LFuzzySet unitInterval Y) : Prop :=
  ∀ y, μ y = 0 ∨ μ y = 1

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.IsCrisp`. -/
@[grind =] lemma isCrisp_iff {μ : LFuzzySet unitInterval Y} :
    IsCrisp μ ↔ ∀ y, μ y = 0 ∨ μ y = 1 := Iff.rfl

/-- Every characteristic fuzzy set `crisp s` is crisp. -/
theorem isCrisp_crisp (s : Set Y) : IsCrisp (crisp s) := by
  classical
  intro y
  by_cases hy : y ∈ s <;> simp [hy]

/-- The bottom fuzzy set `⊥` is crisp. -/
theorem isCrisp_bot : IsCrisp (⊥ : LFuzzySet unitInterval Y) :=
  fun _ ↦ Or.inl rfl

/-- The top fuzzy set `⊤` is crisp. -/
theorem isCrisp_top : IsCrisp (⊤ : LFuzzySet unitInterval Y) :=
  fun _ ↦ Or.inr rfl

/-- Crispness is preserved under standard complementation. -/
theorem isCrisp_compl {μ : LFuzzySet unitInterval Y} (h : IsCrisp μ) : IsCrisp (compl μ) := by
  intro y
  rcases h y with hy | hy
  · exact Or.inr (by simp [hy])
  · exact Or.inl (by simp [hy])

/-- Crispness is preserved under binary joins. -/
theorem isCrisp_sup {μ ν : LFuzzySet unitInterval Y} (hμ : IsCrisp μ) (hν : IsCrisp ν) :
    IsCrisp (μ ⊔ ν) := by
  intro y
  rcases hμ y with h1 | h1 <;> rcases hν y with h2 | h2 <;> simp [h1, h2]

/-- Crispness is preserved under binary meets. -/
theorem isCrisp_inf {μ ν : LFuzzySet unitInterval Y} (hμ : IsCrisp μ) (hν : IsCrisp ν) :
    IsCrisp (μ ⊓ ν) := by
  intro y
  rcases hμ y with h1 | h1 <;> rcases hν y with h2 | h2 <;> simp [h1, h2]

/-- Law of non-contradiction for crisp fuzzy sets: `μ ⊓ compl μ = ⊥`. -/
theorem inf_compl_eq_bot_of_isCrisp {μ : LFuzzySet unitInterval Y} (h : IsCrisp μ) :
    μ ⊓ compl μ = ⊥ := by
  ext y
  rcases h y with hy | hy <;> simp [hy]

/-- Law of excluded middle for crisp fuzzy sets: `μ ⊔ compl μ = ⊤`. -/
theorem sup_compl_eq_top_of_isCrisp {μ : LFuzzySet unitInterval Y} (h : IsCrisp μ) :
    μ ⊔ compl μ = ⊤ := by
  ext y
  rcases h y with hy | hy <;> simp [hy]

/-- When two unit-interval fuzzy sets have trivial meet `μ ⊓ ν = ⊥`, their Łukasiewicz sum
coincides with their pointwise join: `lukAdd μ ν = μ ⊔ ν`. -/
theorem lukAdd_eq_sup_of_inf_eq_bot {μ ν : LFuzzySet unitInterval Y} (h : μ ⊓ ν = ⊥) :
    lukAdd μ ν = μ ⊔ ν := by
  ext y
  have hy : μ y ⊓ ν y = 0 := congrArg (fun η ↦ η y) h
  rcases le_total (μ y) (ν y) with hle | hle
  · have hμ0 : μ y = 0 := (inf_eq_left.mpr hle).symm.trans hy
    simp only [lukAdd_apply, sup_apply, Set.Icc.coe_sup, hμ0, Set.Icc.coe_zero, zero_add,
      min_eq_left (ν y).2.2, max_eq_right (ν y).2.1]
  · have hν0 : ν y = 0 := (inf_eq_right.mpr hle).symm.trans hy
    simp only [lukAdd_apply, sup_apply, Set.Icc.coe_sup, hν0, Set.Icc.coe_zero, add_zero,
      min_eq_left (μ y).2.2, max_eq_left (μ y).2.1]

/-- Quasi-coincidence of two unit-interval fuzzy sets: $\mu \mathbin{q} \nu$ holds when
`1 < (μ y : ℝ) + ν y` for some `y : Y`. -/
@[expose] def QuasiCoincident (μ ν : LFuzzySet unitInterval Y) : Prop :=
  ∃ y, 1 < (μ y : ℝ) + ν y

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.QuasiCoincident`. -/
lemma quasiCoincident_def (μ ν : LFuzzySet unitInterval Y) :
    QuasiCoincident μ ν = ∃ y, 1 < (μ y : ℝ) + ν y := rfl

/-- Characterization of set quasi-coincidence `PaperLib.FuzzySet.LFuzzySet.QuasiCoincident`. -/
@[grind =] lemma quasiCoincident_iff {μ ν : LFuzzySet unitInterval Y} :
    QuasiCoincident μ ν ↔ ∃ y, 1 < (μ y : ℝ) + ν y := Iff.rfl

/-- Symmetry of set quasi-coincidence `PaperLib.FuzzySet.LFuzzySet.QuasiCoincident`. -/
theorem quasiCoincident_symm {μ ν : LFuzzySet unitInterval Y} :
    QuasiCoincident μ ν ↔ QuasiCoincident ν μ := by
  simp only [quasiCoincident_iff, add_comm]

/-- Monotonicity of set quasi-coincidence in both arguments. -/
theorem QuasiCoincident.mono {μ₁ μ₂ ν₁ ν₂ : LFuzzySet unitInterval Y}
    (h : QuasiCoincident μ₁ ν₁) (hμ : μ₁ ≤ μ₂) (hν : ν₁ ≤ ν₂) :
    QuasiCoincident μ₂ ν₂ := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, lt_of_lt_of_le hy (add_le_add (hμ y) (hν y))⟩

/-- If `μ` and `ν` are quasi-coincident, then `μ` is strictly positive at some point. -/
theorem QuasiCoincident.pos_left {μ ν : LFuzzySet unitInterval Y}
    (h : QuasiCoincident μ ν) : ∃ y, 0 < μ y := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, unitInterval.coe_pos.mp (by linarith [(ν y).2.2])⟩

/-- If `μ` and `ν` are quasi-coincident, then `ν` is strictly positive at some point. -/
theorem QuasiCoincident.pos_right {μ ν : LFuzzySet unitInterval Y}
    (h : QuasiCoincident μ ν) : ∃ y, 0 < ν y :=
  (quasiCoincident_symm.mp h).pos_left

/-- Order inclusion is dual to non-quasi-coincidence with the complement:
`μ ≤ ν ↔ ¬ QuasiCoincident μ (compl ν)`. -/
theorem le_iff_not_quasiCoincident_compl {μ ν : LFuzzySet unitInterval Y} :
    μ ≤ ν ↔ ¬ QuasiCoincident μ (compl ν) := by
  simp only [quasiCoincident_iff, compl_apply, unitInterval.coe_symm_eq, not_exists, not_lt,
    le_iff, ← Subtype.coe_le_coe]
  refine forall_congr' fun y ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end PaperLib.FuzzySet.LFuzzySet

/-! ### Fuzzy Points, Membership, Quasi-Coincidence, and Resolution -/

namespace PaperLib.FuzzyTopology

open _root_.FuzzySet

/-- A fuzzy point $y_\lambda$ in a universe `Y`, consisting of a support point `support : Y`
and a strictly positive membership grade `val : unitInterval` (`0 < val`). -/
@[ext]
structure FuzzyPoint (Y : Type*) where
  /-- The support point $y \in Y$ of the fuzzy point. -/
  support : Y
  /-- The membership grade $\lambda \in (0, 1]$ of the fuzzy point. -/
  val : unitInterval
  /-- Positivity of the membership grade: $0 < \lambda$. -/
  val_pos : 0 < val

namespace FuzzyPoint

variable {Y : Type*}

/-- Construct a fuzzy point at `y : Y` with real membership grade `t : ℝ` satisfying `0 < t`
and `t ≤ 1`. -/
@[expose] def mk' (y : Y) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : FuzzyPoint Y where
  support := y
  val := ⟨t, ht0.le, ht1⟩
  val_pos := ht0

/-- Support of `FuzzyPoint.mk'`. -/
@[simp] lemma mk'_support (y : Y) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (mk' y t ht0 ht1).support = y := rfl

/-- Real-coerced membership grade of `FuzzyPoint.mk'`. -/
@[simp] lemma coe_mk'_val (y : Y) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((mk' y t ht0 ht1).val : ℝ) = t := rfl

/-- Nonemptiness of `FuzzyPoint Y` whenever `Y` is nonempty. -/
instance instNonempty [Nonempty Y] : Nonempty (FuzzyPoint Y) :=
  ⟨⟨Classical.arbitrary Y, 1, zero_lt_one⟩⟩

/-- View a fuzzy point `p : FuzzyPoint Y` as the singleton-supported unit-interval fuzzy set
taking value `p.val` at `p.support` and `0` elsewhere. -/
@[expose] noncomputable def toFuzzySet (p : FuzzyPoint Y) : LFuzzySet unitInterval Y :=
  by classical exact ⟨fun z ↦ if z = p.support then p.val else 0⟩

/-- Definitional unfolding of `FuzzyPoint.toFuzzySet`. -/
lemma toFuzzySet_def (p : FuzzyPoint Y) :
    p.toFuzzySet = by classical exact ⟨fun z ↦ if z = p.support then p.val else 0⟩ := rfl

/-- Pointwise evaluation of `FuzzyPoint.toFuzzySet`. -/
@[simp, grind =] lemma toFuzzySet_apply (p : FuzzyPoint Y) (z : Y) :
    p.toFuzzySet z = by classical exact if z = p.support then p.val else 0 := rfl

/-- Evaluation of `p.toFuzzySet` at its own support `p.support`. -/
lemma toFuzzySet_apply_self (p : FuzzyPoint Y) :
    p.toFuzzySet p.support = p.val := by
  classical simp [toFuzzySet]

/-- Evaluation of `p.toFuzzySet` away from its support `p.support`. -/
lemma toFuzzySet_apply_of_ne (p : FuzzyPoint Y) {z : Y} (hz : z ≠ p.support) :
    p.toFuzzySet z = 0 := by
  classical simp [toFuzzySet, hz]

/-- Membership of a fuzzy point `p : FuzzyPoint Y` in a unit-interval fuzzy set `μ`:
`p.val ≤ μ p.support`. -/
@[expose] def Mem (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y) : Prop :=
  p.val ≤ μ p.support

/-- Membership instance `p ∈ μ` for `p : FuzzyPoint Y` and
`μ : LFuzzySet unitInterval Y`. -/
instance instMembershipLFuzzySet (Y : Type*) :
    Membership (FuzzyPoint Y) (LFuzzySet unitInterval Y) where
  mem μ p := p.Mem μ

/-- Definitional unfolding of fuzzy point membership `p ∈ μ`. -/
lemma mem_def (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y) :
    (p ∈ μ) = (p.val ≤ μ p.support) := rfl

/-- Characterization of fuzzy point membership `p ∈ μ`. -/
@[simp, grind =] lemma mem_iff {p : FuzzyPoint Y} {μ : LFuzzySet unitInterval Y} :
    p ∈ μ ↔ p.val ≤ μ p.support := Iff.rfl

/-- Inclusion of `p.toFuzzySet` into `μ` is equivalent to `p ∈ μ`. -/
lemma toFuzzySet_le_iff {p : FuzzyPoint Y} {μ : LFuzzySet unitInterval Y} :
    p.toFuzzySet ≤ μ ↔ p ∈ μ := by
  refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
  · simpa [mem_iff, toFuzzySet_apply_self] using h p.support
  · by_cases hz : z = p.support
    · subst hz; rw [toFuzzySet_apply_self]; exact h
    · rw [toFuzzySet_apply_of_ne p hz]; exact bot_le

/-- No fuzzy point belongs to the bottom fuzzy set `⊥`. -/
theorem mem_bot (p : FuzzyPoint Y) :
    ¬ p ∈ (⊥ : LFuzzySet unitInterval Y) := by
  rw [mem_iff, _root_.FuzzySet.LFuzzySet.bot_apply]
  exact not_le_of_gt p.val_pos

/-- Every fuzzy point belongs to the top fuzzy set `⊤`. -/
theorem mem_top (p : FuzzyPoint Y) :
    p ∈ (⊤ : LFuzzySet unitInterval Y) := by
  rw [mem_iff, _root_.FuzzySet.LFuzzySet.top_apply]
  exact le_top

/-- A fuzzy point belongs to `μ ⊔ ν` if and only if it belongs to `μ` or to `ν`. -/
@[grind =] theorem mem_sup_iff {p : FuzzyPoint Y}
    {μ ν : LFuzzySet unitInterval Y} :
    p ∈ μ ⊔ ν ↔ p ∈ μ ∨ p ∈ ν := by
  simp only [mem_iff, _root_.FuzzySet.LFuzzySet.sup_apply, le_sup_iff]

/-- A fuzzy point belongs to `μ ⊓ ν` if and only if it belongs to both `μ` and `ν`. -/
@[grind =] theorem mem_inf_iff {p : FuzzyPoint Y}
    {μ ν : LFuzzySet unitInterval Y} :
    p ∈ μ ⊓ ν ↔ p ∈ μ ∧ p ∈ ν := by
  simp only [mem_iff, _root_.FuzzySet.LFuzzySet.inf_apply, le_inf_iff]

/-- Fuzzy point membership is monotone in the fuzzy set. -/
theorem mem_of_le {p : FuzzyPoint Y} {μ ν : LFuzzySet unitInterval Y}
    (hp : p ∈ μ) (h : μ ≤ ν) : p ∈ ν :=
  hp.trans (h p.support)

/-- Fuzzy point membership is antitone in the grade value at fixed support. -/
theorem mem_antitone_val {p q : FuzzyPoint Y} {μ : LFuzzySet unitInterval Y}
    (hsup : p.support = q.support) (hval : q.val ≤ p.val) (hp : p ∈ μ) : q ∈ μ := by
  rw [mem_iff] at hp ⊢
  exact hval.trans (hsup ▸ hp)

/-- Quasi-coincidence of a fuzzy point `p : FuzzyPoint Y` with a unit-interval fuzzy set `μ`:
`1 < (p.val : ℝ) + μ p.support`. -/
@[expose] def QuasiCoincident (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y) : Prop :=
  1 < (p.val : ℝ) + μ p.support

/-- Definitional unfolding of `FuzzyPoint.QuasiCoincident`. -/
lemma quasiCoincident_def (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y) :
    p.QuasiCoincident μ = (1 < (p.val : ℝ) + μ p.support) := rfl

/-- Characterization of fuzzy point quasi-coincidence `p.QuasiCoincident μ`. -/
@[simp, grind =] lemma quasiCoincident_iff {p : FuzzyPoint Y}
    {μ : LFuzzySet unitInterval Y} :
    p.QuasiCoincident μ ↔ 1 < (p.val : ℝ) + μ p.support := Iff.rfl

/-- No fuzzy point is quasi-coincident with the bottom fuzzy set `⊥`. -/
theorem not_quasiCoincident_bot (p : FuzzyPoint Y) :
    ¬ p.QuasiCoincident (⊥ : LFuzzySet unitInterval Y) := by
  rw [quasiCoincident_iff, _root_.FuzzySet.LFuzzySet.bot_apply, Set.Icc.coe_bot, add_zero]
  exact not_lt_of_ge p.val.2.2

/-- Every fuzzy point is quasi-coincident with the top fuzzy set `⊤`. -/
theorem quasiCoincident_top (p : FuzzyPoint Y) :
    p.QuasiCoincident (⊤ : LFuzzySet unitInterval Y) := by
  rw [quasiCoincident_iff, _root_.FuzzySet.LFuzzySet.top_apply, Set.Icc.coe_top]
  linarith [unitInterval.coe_pos.mpr p.val_pos]

/-- A fuzzy point is quasi-coincident with `μ ⊓ ν` if and only if it is quasi-coincident with
both `μ` and `ν`. -/
@[grind =] theorem quasiCoincident_inf_iff {p : FuzzyPoint Y}
    {μ ν : LFuzzySet unitInterval Y} :
    p.QuasiCoincident (μ ⊓ ν) ↔ p.QuasiCoincident μ ∧ p.QuasiCoincident ν := by
  simp only [quasiCoincident_iff, _root_.FuzzySet.LFuzzySet.inf_apply, Set.Icc.coe_inf]
  rw [← sub_lt_iff_lt_add', lt_min_iff, sub_lt_iff_lt_add', sub_lt_iff_lt_add']

/-- A fuzzy point is quasi-coincident with `μ ⊔ ν` if and only if it is quasi-coincident with
`μ` or with `ν`. -/
@[grind =] theorem quasiCoincident_sup_iff {p : FuzzyPoint Y}
    {μ ν : LFuzzySet unitInterval Y} :
    p.QuasiCoincident (μ ⊔ ν) ↔ p.QuasiCoincident μ ∨ p.QuasiCoincident ν := by
  simp only [quasiCoincident_iff, _root_.FuzzySet.LFuzzySet.sup_apply, Set.Icc.coe_sup]
  rw [← sub_lt_iff_lt_add', lt_max_iff, sub_lt_iff_lt_add', sub_lt_iff_lt_add']

/-- Fuzzy point quasi-coincidence is monotone in the grade value at fixed support. -/
theorem quasiCoincident_mono_val {p q : FuzzyPoint Y} {μ : LFuzzySet unitInterval Y}
    (hsup : p.support = q.support) (hval : p.val ≤ q.val) (hp : p.QuasiCoincident μ) :
    q.QuasiCoincident μ := by
  rw [quasiCoincident_iff] at hp ⊢
  have hle : (p.val : ℝ) ≤ q.val := hval
  rw [hsup] at hp
  linarith

/-- Fuzzy point quasi-coincidence is monotone in the fuzzy set. -/
theorem quasiCoincident_mono_set {p : FuzzyPoint Y} {μ ν : LFuzzySet unitInterval Y}
    (hp : p.QuasiCoincident μ) (h : μ ≤ ν) : p.QuasiCoincident ν := by
  rw [quasiCoincident_iff] at hp ⊢
  have hle : (μ p.support : ℝ) ≤ ν p.support := h p.support
  linarith

/-- Duality between membership and quasi-coincidence with the complement:
`p ∈ μ ↔ ¬ p.QuasiCoincident (PaperLib.FuzzySet.LFuzzySet.compl μ)`. -/
theorem mem_iff_not_quasiCoincident_compl {p : FuzzyPoint Y}
    {μ : LFuzzySet unitInterval Y} :
    p ∈ μ ↔ ¬ p.QuasiCoincident (PaperLib.FuzzySet.LFuzzySet.compl μ) := by
  rw [mem_iff, quasiCoincident_iff, PaperLib.FuzzySet.LFuzzySet.compl_apply,
    unitInterval.coe_symm_eq, not_lt, ← Subtype.coe_le_coe]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Duality between quasi-coincidence and non-membership in the complement:
`p.QuasiCoincident μ ↔ ¬ p ∈ PaperLib.FuzzySet.LFuzzySet.compl μ`. -/
theorem quasiCoincident_iff_not_mem_compl {p : FuzzyPoint Y}
    {μ : LFuzzySet unitInterval Y} :
    p.QuasiCoincident μ ↔ ¬ p ∈ PaperLib.FuzzySet.LFuzzySet.compl μ := by
  rw [mem_iff_not_quasiCoincident_compl, PaperLib.FuzzySet.LFuzzySet.compl_compl, not_not]

/-- Set quasi-coincidence of `p.toFuzzySet` with `μ` coincides with point quasi-coincidence
`p.QuasiCoincident μ`. -/
theorem toFuzzySet_quasiCoincident_iff {p : FuzzyPoint Y}
    {μ : LFuzzySet unitInterval Y} :
    PaperLib.FuzzySet.LFuzzySet.QuasiCoincident p.toFuzzySet μ ↔ p.QuasiCoincident μ := by
  rw [PaperLib.FuzzySet.LFuzzySet.quasiCoincident_iff, quasiCoincident_iff]
  constructor
  · rintro ⟨z, hz⟩
    by_cases hzp : z = p.support
    · subst hzp
      rwa [toFuzzySet_apply_self] at hz
    · rw [toFuzzySet_apply_of_ne p hzp, Set.Icc.coe_zero, zero_add] at hz
      exact False.elim ((not_lt_of_ge (μ z).2.2) hz)
  · intro hp
    exact ⟨p.support, by rwa [toFuzzySet_apply_self]⟩

end FuzzyPoint

end PaperLib.FuzzyTopology

namespace PaperLib.FuzzySet.LFuzzySet

open _root_.FuzzySet _root_.FuzzySet.LFuzzySet PaperLib.FuzzyTopology

variable {Y : Type*}

/-- Pointwise order on `LFuzzySet unitInterval Y` is determined by fuzzy point membership:
`μ ≤ ν ↔ ∀ p : FuzzyPoint Y, p ∈ μ → p ∈ ν`. -/
theorem le_iff_forall_fuzzyPoint {μ ν : LFuzzySet unitInterval Y} :
    μ ≤ ν ↔ ∀ p : FuzzyPoint Y, p ∈ μ → p ∈ ν := by
  refine ⟨fun h _ hp ↦ FuzzyPoint.mem_of_le hp h, fun h y ↦ ?_⟩
  by_cases hy : μ y = 0
  · rw [hy]
    exact bot_le
  · have hpos : (0 : unitInterval) < μ y := unitInterval.pos_iff_ne_zero.mpr hy
    exact h ⟨y, μ y, hpos⟩ (le_rfl : μ y ≤ μ y)

/-- Extensionality for `LFuzzySet unitInterval Y` via fuzzy point membership. -/
theorem ext_fuzzyPoint {μ ν : LFuzzySet unitInterval Y}
    (h : ∀ p : FuzzyPoint Y, p ∈ μ ↔ p ∈ ν) : μ = ν :=
  le_antisymm (le_iff_forall_fuzzyPoint.mpr fun p hp ↦ (h p).mp hp)
    (le_iff_forall_fuzzyPoint.mpr fun p hp ↦ (h p).mpr hp)

/-- Resolution identity for `LFuzzySet unitInterval Y`: every unit-interval fuzzy set is the
supremum of the singleton fuzzy sets of the fuzzy points belonging to it. -/
theorem iSup_fuzzyPoint_eq (μ : LFuzzySet unitInterval Y) :
    (⨆ p : {p : FuzzyPoint Y // p ∈ μ}, p.1.toFuzzySet) = μ := by
  refine LFuzzySet.ext (funext fun y ↦ ?_)
  rw [LFuzzySet.iSup_apply]
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · by_cases hy : y = p.1.support
    · subst hy
      rw [p.1.toFuzzySet_apply_self]
      exact p.2
    · rw [p.1.toFuzzySet_apply_of_ne hy]
      exact bot_le
  · by_cases hy : μ y = 0
    · rw [hy]
      exact bot_le
    · have hpos : (0 : unitInterval) < μ y := unitInterval.pos_iff_ne_zero.mpr hy
      let p : {q : FuzzyPoint Y // q ∈ μ} := ⟨⟨y, μ y, hpos⟩, (le_rfl : μ y ≤ μ y)⟩
      have hle : p.1.toFuzzySet y ≤ ⨆ q : {q : FuzzyPoint Y // q ∈ μ}, q.1.toFuzzySet y :=
        le_iSup (fun q : {q : FuzzyPoint Y // q ∈ μ} ↦ q.1.toFuzzySet y) p
      rw [FuzzyPoint.toFuzzySet_apply_self] at hle
      exact hle

end PaperLib.FuzzySet.LFuzzySet

/-! ### Non-Vacuity and Separation Witnesses -/

namespace PaperLib.FuzzyTopology

open _root_.FuzzySet

/-- Non-vacuity witness: there exists a fuzzy point on `ℝ`. -/
theorem exists_fuzzyPoint : ∃ p : FuzzyPoint ℝ, p.val = 1 :=
  ⟨FuzzyPoint.mk' 0 1 zero_lt_one le_rfl, rfl⟩

/-- Separation witness: quasi-coincidence does not imply membership — there exist a fuzzy point
`p` and a unit-interval fuzzy set `μ` on `ℝ` with `p.QuasiCoincident μ` and `¬ p ∈ μ`. -/
theorem exists_quasiCoincident_not_mem :
    ∃ (p : FuzzyPoint ℝ) (μ : LFuzzySet unitInterval ℝ),
      p.QuasiCoincident μ ∧ ¬ p ∈ μ := by
  refine ⟨FuzzyPoint.mk' 0 (3 / 4) (by norm_num) (by norm_num),
    ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩⟩, ?_, ?_⟩
  · rw [FuzzyPoint.quasiCoincident_iff]
    norm_num
  · rw [FuzzyPoint.mem_iff, ← Subtype.coe_le_coe]
    norm_num

end PaperLib.FuzzyTopology
