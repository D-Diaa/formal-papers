module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Continuous-Space Deformed Polynuclear Growth ($t$-PNG)

This module defines the continuous-space deformed polynuclear growth ($t$-PNG) model on the unit
square $[0, 1]^2$, following the droplet nucleations-and-crossings formulation of Aggarwal, Borodin,
and Wheeler (IMRN 2022).

A configuration `cfg : TPNGConfig` consists of a finite number `m : ℕ` of nucleation events,
ordered chronologically by their vertical arrival times, together with their horizontal positions
`u : Fin m → ℝ` and integer crossing counts `k : Fin m → ℕ`. At each nucleation event `(x, c)`,
the newly created line at `x` either forms a corner with the `c`-th active line strictly to its
right (annihilating that line and leaving `x` active) or, if fewer than `c + 1` active lines lie
to the right of `x`, crosses over all of them without annihilation. The droplet height at `(1, 1)`
is the number of active lines remaining after all `m` events.

Under `tpngMeasure lam t`, the number of nucleations is Poisson with intensity `lam ≥ 0`, the
horizontal positions are i.i.d. uniform on `[0, 1]`, and the crossing counts are i.i.d.
zero-based geometric with parameter `t ∈ [0, 1)`.

All definitions and theorems in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.TPNGConfig`: configuration space
  $\coprod_{m \in \mathbb{N}} (\mathbb{R}^m \times \mathbb{N}^m)$.
- `PaperLib.ProbabilityTheory.tpngRightLines`, `PaperLib.ProbabilityTheory.tpngStepCorner`,
  `PaperLib.ProbabilityTheory.tpngStep`, `PaperLib.ProbabilityTheory.tpngActiveLines`,
  `PaperLib.ProbabilityTheory.tpngHeight`: deterministic active-line dynamics and droplet height.
- `PaperLib.ProbabilityTheory.tpngGeomZeroMeasure`, `PaperLib.ProbabilityTheory.tpngPoissonWeight`,
  `PaperLib.ProbabilityTheory.tpngMeasure`: continuous-space deformed $t$-PNG law.

## Main results

- `PaperLib.ProbabilityTheory.tpngHeight_comp_strictMonoOn`,
  `PaperLib.ProbabilityTheory.tpngHeight_comp_strictMono`,
  `PaperLib.ProbabilityTheory.tpngHeight_eq_of_lt_iff`: order-invariance of droplet height.
- `PaperLib.ProbabilityTheory.measurable_tpngHeight`: measurability of `tpngHeight`.
- `PaperLib.ProbabilityTheory.isProbabilityMeasure_tpngMeasure`,
  `PaperLib.ProbabilityTheory.tpngMeasure_real_height_eq_zero`,
  `PaperLib.ProbabilityTheory.tpngMeasure_real_univ_of_one_le`: probability law and boundary
  masses.

## References

- A. Aggarwal, A. Borodin, and M. Wheeler, *Deformed Polynuclear Growth in $(1+1)$ Dimensions*,
  *Int. Math. Res. Not. IMRN* (2022).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Configurations and deterministic dynamics -/

/-- A continuous-space $t$-PNG configuration: a nucleation count `m : ℕ` together with
chronologically ordered horizontal nucleation coordinates `u : Fin m → ℝ` and zero-based
geometric crossing counts `k : Fin m → ℕ`. -/
abbrev TPNGConfig : Type :=
  Σ m : ℕ, (Fin m → ℝ) × (Fin m → ℕ)

/-- The active lines strictly to the right of a nucleation position `x`. -/
noncomputable def tpngRightLines (S : Finset ℝ) (x : ℝ) : Finset ℝ :=
  S.filter fun w ↦ x < w

/-- The active line with which a nucleation at `(x, c)` forms a corner, if at least `c + 1`
active lines lie strictly to the right of `x`, and `none` otherwise. -/
noncomputable def tpngStepCorner (S : Finset ℝ) (x : ℝ) (c : ℕ) : Option ℝ :=
  if h : c < (tpngRightLines S x).card then
    some ((tpngRightLines S x).orderEmbOfFin rfl ⟨c, h⟩)
  else
    none

/-- One step of the deformed $t$-PNG active-line evolution upon processing a nucleation at
horizontal coordinate `x` with crossing count `c`. -/
noncomputable def tpngStep (S : Finset ℝ) (x : ℝ) (c : ℕ) : Finset ℝ :=
  match tpngStepCorner S x c with
  | some w => insert x (S.erase w)
  | none => insert x S

/-- The set of active lines after processing the first `r` nucleation events of `(u, k)`. -/
noncomputable def tpngActiveLines {m : ℕ} (u : Fin m → ℝ) (k : Fin m → ℕ) : ℕ → Finset ℝ
  | 0 => ∅
  | r + 1 =>
    if hr : r < m then
      tpngStep (tpngActiveLines u k r) (u ⟨r, hr⟩) (k ⟨r, hr⟩)
    else
      tpngActiveLines u k r

/-- The $t$-PNG droplet height of a configuration, equal to the number of active lines after all
nucleation events have been processed. -/
noncomputable def tpngHeight (cfg : TPNGConfig) : ℕ :=
  (tpngActiveLines cfg.2.1 cfg.2.2 cfg.1).card

/-! ### Probability measures -/

/-- The zero-based geometric measure on `ℕ` assigning weight `ENNReal.ofReal ((1 - t) * t ^ j)`
to `{j}`. For `0 ≤ t < 1` this is a probability measure; for `1 ≤ t` it is the zero measure. -/
noncomputable def tpngGeomZeroMeasure (t : ℝ) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal ((1 - t) * t ^ j) • Measure.dirac j

/-- The Poisson weight `e^{-λ} λ^m / m!` as an extended nonnegative real number. -/
noncomputable def tpngPoissonWeight (lam : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam) * lam ^ m / (m.factorial : ℝ))

/-- The law of the continuous-space deformed $t$-PNG configuration with Poisson nucleation
intensity `lam` and geometric crossing parameter `t`. -/
noncomputable def tpngMeasure (lam t : ℝ) : Measure TPNGConfig :=
  Measure.sum fun m : ℕ ↦
    tpngPoissonWeight lam m •
      Measure.map (Sigma.mk m)
        ((Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (Measure.pi fun _ : Fin m ↦ tpngGeomZeroMeasure t))

/-! ### Basic API lemmas -/

/-- Definitional unfolding of `tpngRightLines`. -/
theorem tpngRightLines_def (S : Finset ℝ) (x : ℝ) :
    tpngRightLines S x = S.filter fun w ↦ x < w := by
  rfl

/-- Membership characterization for `tpngRightLines`. -/
@[simp] theorem mem_tpngRightLines {S : Finset ℝ} {x w : ℝ} :
    w ∈ tpngRightLines S x ↔ w ∈ S ∧ x < w := by
  simp [tpngRightLines_def]

/-- No active lines lie to the right of `x` in the empty set. -/
@[simp] theorem tpngRightLines_empty (x : ℝ) :
    tpngRightLines ∅ x = ∅ := by
  simp [tpngRightLines_def]

/-- Definitional unfolding of `tpngStepCorner`. -/
theorem tpngStepCorner_def (S : Finset ℝ) (x : ℝ) (c : ℕ) :
    tpngStepCorner S x c =
      if h : c < (tpngRightLines S x).card then
        some ((tpngRightLines S x).orderEmbOfFin rfl ⟨c, h⟩)
      else
        none := by
  rfl

/-- Explicit evaluation of `tpngStepCorner` when strictly more than `c` active lines lie to the
right of `x`. -/
theorem tpngStepCorner_of_lt {S : Finset ℝ} {x : ℝ} {c : ℕ}
    (h : c < (tpngRightLines S x).card) :
    tpngStepCorner S x c = some ((tpngRightLines S x).orderEmbOfFin rfl ⟨c, h⟩) := by
  simp [tpngStepCorner_def, h]

/-- Evaluation of `tpngStepCorner` when at most `c` active lines lie to the right of `x`. -/
theorem tpngStepCorner_of_le {S : Finset ℝ} {x : ℝ} {c : ℕ}
    (h : (tpngRightLines S x).card ≤ c) :
    tpngStepCorner S x c = none := by
  simp [tpngStepCorner_def, not_lt.mpr h]

/-- If `tpngStepCorner S x c = some w`, then `w ∈ S` and `x < w`. -/
theorem mem_and_lt_of_tpngStepCorner_eq_some {S : Finset ℝ} {x w : ℝ} {c : ℕ}
    (hw : tpngStepCorner S x c = some w) : w ∈ S ∧ x < w := by
  rw [tpngStepCorner_def] at hw
  split_ifs at hw with h
  · injection hw with hw'
    rw [← hw']
    exact mem_tpngRightLines.mp (Finset.orderEmbOfFin_mem (tpngRightLines S x) rfl ⟨c, h⟩)

/-- Definitional unfolding of `tpngStep`. -/
theorem tpngStep_def (S : Finset ℝ) (x : ℝ) (c : ℕ) :
    tpngStep S x c =
      match tpngStepCorner S x c with
      | some w => insert x (S.erase w)
      | none => insert x S := by
  rfl

/-- The newly nucleated coordinate `x` is always active after a step. -/
@[simp] theorem mem_tpngStep_self (S : Finset ℝ) (x : ℝ) (c : ℕ) :
    x ∈ tpngStep S x c := by
  rw [tpngStep_def]
  cases tpngStepCorner S x c <;> simp

/-- Every step produces a nonempty set of active lines. -/
theorem tpngStep_nonempty (S : Finset ℝ) (x : ℝ) (c : ℕ) :
    (tpngStep S x c).Nonempty :=
  ⟨x, mem_tpngStep_self S x c⟩

/-- Every active line after a step is either the newly nucleated coordinate or previously active. -/
theorem tpngStep_subset_insert (S : Finset ℝ) (x : ℝ) (c : ℕ) :
    tpngStep S x c ⊆ insert x S := by
  rw [tpngStep_def]
  cases tpngStepCorner S x c with
  | none => exact Finset.Subset.rfl
  | some w => exact Finset.insert_subset_insert x (Finset.erase_subset w S)

/-- Each nucleation step increases the number of active lines by at most one. -/
theorem card_tpngStep_le (S : Finset ℝ) (x : ℝ) (c : ℕ) :
    (tpngStep S x c).card ≤ S.card + 1 := by
  classical
  calc
    (tpngStep S x c).card ≤ (insert x S).card := Finset.card_le_card (tpngStep_subset_insert S x c)
    _ ≤ S.card + 1 := Finset.card_insert_le x S

/-- Initially there are no active lines. -/
@[simp] theorem tpngActiveLines_zero {m : ℕ} (u : Fin m → ℝ) (k : Fin m → ℕ) :
    tpngActiveLines u k 0 = ∅ := by
  rfl

/-- Recursive step equation for `tpngActiveLines`. -/
theorem tpngActiveLines_succ {m : ℕ} (u : Fin m → ℝ) (k : Fin m → ℕ) (r : ℕ) :
    tpngActiveLines u k (r + 1) =
      if hr : r < m then
        tpngStep (tpngActiveLines u k r) (u ⟨r, hr⟩) (k ⟨r, hr⟩)
      else
        tpngActiveLines u k r := by
  rfl

/-- Active-line update at an in-range step `r < m`. -/
theorem tpngActiveLines_succ_of_lt {m : ℕ} (u : Fin m → ℝ) (k : Fin m → ℕ) {r : ℕ} (hr : r < m) :
    tpngActiveLines u k (r + 1) =
      tpngStep (tpngActiveLines u k r) (u ⟨r, hr⟩) (k ⟨r, hr⟩) := by
  simp [tpngActiveLines_succ, hr]

/-- Active lines stabilize once all `m` events have been processed. -/
theorem tpngActiveLines_succ_of_le {m : ℕ} (u : Fin m → ℝ) (k : Fin m → ℕ) {r : ℕ} (hr : m ≤ r) :
    tpngActiveLines u k (r + 1) = tpngActiveLines u k r := by
  simp [tpngActiveLines_succ, not_lt.mpr hr]

/-- Definitional unfolding of `tpngHeight`. -/
theorem tpngHeight_def (cfg : TPNGConfig) :
    tpngHeight cfg = (tpngActiveLines cfg.2.1 cfg.2.2 cfg.1).card := by
  rfl

/-- Definitional unfolding of `tpngGeomZeroMeasure`. -/
theorem tpngGeomZeroMeasure_def (t : ℝ) :
    tpngGeomZeroMeasure t =
      Measure.sum fun j : ℕ ↦ ENNReal.ofReal ((1 - t) * t ^ j) • Measure.dirac j := by
  rfl

/-- Singleton mass under `tpngGeomZeroMeasure`. -/
@[simp] theorem tpngGeomZeroMeasure_singleton (t : ℝ) (j : ℕ) :
    tpngGeomZeroMeasure t {j} = ENNReal.ofReal ((1 - t) * t ^ j) := by
  rw [tpngGeomZeroMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Definitional unfolding of `tpngPoissonWeight`. -/
theorem tpngPoissonWeight_def (lam : ℝ) (m : ℕ) :
    tpngPoissonWeight lam m =
      ENNReal.ofReal (Real.exp (-lam) * lam ^ m / (m.factorial : ℝ)) := by
  rfl

/-- The `m = 0` Poisson weight is `ENNReal.ofReal (Real.exp (-lam))`. -/
@[simp] theorem tpngPoissonWeight_zero (lam : ℝ) :
    tpngPoissonWeight lam 0 = ENNReal.ofReal (Real.exp (-lam)) := by
  simp [tpngPoissonWeight_def]

/-- Definitional unfolding of `tpngMeasure`. -/
theorem tpngMeasure_def (lam t : ℝ) :
    tpngMeasure lam t =
      Measure.sum fun m : ℕ ↦
        tpngPoissonWeight lam m •
          Measure.map (Sigma.mk m)
            ((Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).prod
              (Measure.pi fun _ : Fin m ↦ tpngGeomZeroMeasure t)) := by
  rfl

/-! ### Elementary properties of the height function -/

/-- Every active line at step `r` belongs to the range of the nucleation coordinates `u`. -/
theorem tpngActiveLines_subset_range {m : ℕ} (u : Fin m → ℝ) (k : Fin m → ℕ) (r : ℕ) :
    (tpngActiveLines u k r : Set ℝ) ⊆ Set.range u := by
  classical
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [tpngActiveLines_succ]
    split_ifs with hr
    · intro x hx
      have hx' := tpngStep_subset_insert _ _ _ hx
      rw [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx''
      · exact ⟨⟨r, hr⟩, rfl⟩
      · exact ih hx''
    · exact ih

private theorem card_tpngActiveLines_le {m : ℕ} (u : Fin m → ℝ) (k : Fin m → ℕ) (r : ℕ) :
    (tpngActiveLines u k r).card ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [tpngActiveLines_succ]
    split_ifs with hr
    · exact (card_tpngStep_le _ _ _).trans (Nat.add_le_add_right ih 1)
    · exact ih.trans (Nat.le_succ r)

/-- The droplet height is bounded above by the total number of nucleation events. -/
theorem tpngHeight_le_fst (cfg : TPNGConfig) : tpngHeight cfg ≤ cfg.1 :=
  card_tpngActiveLines_le cfg.2.1 cfg.2.2 cfg.1

/-- A configuration with zero nucleation events has height zero. -/
@[simp] theorem tpngHeight_zero_eq_zero (u : Fin 0 → ℝ) (k : Fin 0 → ℕ) :
    tpngHeight ⟨0, u, k⟩ = 0 := by
  simp [tpngHeight_def]

/-- The droplet height vanishes if and only if there are zero nucleation events. -/
theorem tpngHeight_eq_zero_iff (cfg : TPNGConfig) : tpngHeight cfg = 0 ↔ cfg.1 = 0 := by
  rcases cfg with ⟨m, u, k⟩
  cases m with
  | zero => simp
  | succ n =>
    simp only [tpngHeight_def, Finset.card_eq_zero, Nat.succ_ne_zero, iff_false]
    rw [tpngActiveLines_succ_of_lt u k (Nat.lt_succ_self n)]
    exact (tpngStep_nonempty _ _ _).ne_empty

/-! ### Order invariance and measurability of `tpngHeight` -/

private theorem tpngRightLines_image_strictMonoOn {f : ℝ → ℝ} {A : Set ℝ}
    (hf : StrictMonoOn f A) {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ A) {x : ℝ} (hx : x ∈ A) :
    tpngRightLines (S.image f) (f x) = (tpngRightLines S x).image f := by
  classical
  ext y
  simp only [mem_tpngRightLines, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hwS, rfl⟩, hlt⟩
    refine ⟨w, ⟨hwS, ?_⟩, rfl⟩
    exact (hf.lt_iff_lt hx (hS hwS)).mp hlt
  · rintro ⟨w, ⟨hwS, hlt⟩, rfl⟩
    exact ⟨⟨w, hwS, rfl⟩, hf hx (hS hwS) hlt⟩

private theorem orderEmbOfFin_image_strictMonoOn {f : ℝ → ℝ} {A : Set ℝ}
    (hf : StrictMonoOn f A) {T : Finset ℝ} (hT : (T : Set ℝ) ⊆ A)
    {n : ℕ} (h1 : T.card = n) (h2 : (T.image f).card = n) (i : Fin n) :
    (T.image f).orderEmbOfFin h2 i = f (T.orderEmbOfFin h1 i) := by
  classical
  let g : Fin n → ℝ := fun j ↦ f (T.orderEmbOfFin h1 j)
  have hg_mono : StrictMono g := by
    intro a b hab
    have ha : T.orderEmbOfFin h1 a ∈ A := hT (Finset.orderEmbOfFin_mem T h1 a)
    have hb : T.orderEmbOfFin h1 b ∈ A := hT (Finset.orderEmbOfFin_mem T h1 b)
    exact hf ha hb ((T.orderEmbOfFin h1).strictMono hab)
  have hg_mem : ∀ j : Fin n, g j ∈ T.image f := fun j ↦
    Finset.mem_image_of_mem f (Finset.orderEmbOfFin_mem T h1 j)
  exact (congrFun (Finset.orderEmbOfFin_unique (s := T.image f) h2 hg_mem hg_mono) i).symm

private theorem orderEmbOfFin_eq_of_eq {s : Finset ℝ} {n₁ n₂ : ℕ} (h₁ : s.card = n₁)
    (h₂ : s.card = n₂) {c : ℕ} (hc₁ : c < n₁) (hc₂ : c < n₂) :
    s.orderEmbOfFin h₁ ⟨c, hc₁⟩ = s.orderEmbOfFin h₂ ⟨c, hc₂⟩ := by
  subst h₁
  subst h₂
  rfl

private theorem tpngStepCorner_image_strictMonoOn {f : ℝ → ℝ} {A : Set ℝ}
    (hf : StrictMonoOn f A) {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ A) {x : ℝ} (hx : x ∈ A) (c : ℕ) :
    tpngStepCorner (S.image f) (f x) c = (tpngStepCorner S x c).map f := by
  classical
  have hR : tpngRightLines (S.image f) (f x) = (tpngRightLines S x).image f :=
    tpngRightLines_image_strictMonoOn hf hS hx
  have hRA : (tpngRightLines S x : Set ℝ) ⊆ A := fun w hw ↦
    hS (mem_tpngRightLines.mp hw).1
  have hcard : (tpngRightLines (S.image f) (f x)).card = (tpngRightLines S x).card := by
    rw [hR, Finset.card_image_of_injOn (hf.injOn.mono hRA)]
  rw [tpngStepCorner_def, tpngStepCorner_def]
  by_cases hc : c < (tpngRightLines S x).card
  · have hc' : c < (tpngRightLines (S.image f) (f x)).card := hcard.symm ▸ hc
    rw [dite_eq_left hc', dite_eq_left hc, Option.map_some]
    congr 1
    have h2 : ((tpngRightLines S x).image f).card = (tpngRightLines S x).card :=
      Finset.card_image_of_injOn (hf.injOn.mono hRA)
    have hEq := orderEmbOfFin_image_strictMonoOn hf hRA rfl h2 ⟨c, hc⟩
    have hCast :
        (tpngRightLines (S.image f) (f x)).orderEmbOfFin rfl ⟨c, hc'⟩ =
          ((tpngRightLines S x).image f).orderEmbOfFin h2 ⟨c, hc⟩ := by
      have hsub : ∀ j : Fin (tpngRightLines S x).card,
          ((tpngRightLines S x).image f).orderEmbOfFin h2 j ∈ tpngRightLines (S.image f) (f x) := by
        intro j
        rw [hR]
        exact Finset.orderEmbOfFin_mem _ h2 j
      have huniq := congrFun
        (Finset.orderEmbOfFin_unique (s := tpngRightLines (S.image f) (f x)) hcard
          hsub (((tpngRightLines S x).image f).orderEmbOfFin h2).strictMono)
        ⟨c, hc⟩
      rw [orderEmbOfFin_eq_of_eq rfl hcard hc' hc, ← huniq]
    rw [hCast, hEq]
  · have hc' : ¬ c < (tpngRightLines (S.image f) (f x)).card := hcard.symm ▸ hc
    rw [dite_eq_right hc', dite_eq_right hc, Option.map_none]

private theorem tpngStep_image_strictMonoOn {f : ℝ → ℝ} {A : Set ℝ}
    (hf : StrictMonoOn f A) {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ A) {x : ℝ} (hx : x ∈ A) (c : ℕ) :
    tpngStep (S.image f) (f x) c = (tpngStep S x c).image f := by
  classical
  rw [tpngStep_def, tpngStep_def, tpngStepCorner_image_strictMonoOn hf hS hx c]
  cases h : tpngStepCorner S x c with
  | none =>
    simp [Finset.image_insert]
  | some w =>
    have hwS : w ∈ S := (mem_and_lt_of_tpngStepCorner_eq_some h).1
    simp only [Option.map_some, Finset.image_insert]
    congr 1
    ext y
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hyne, ⟨z, hzS, rfl⟩⟩
      refine ⟨z, ⟨?_, hzS⟩, rfl⟩
      rintro rfl
      exact hyne rfl
    · rintro ⟨z, ⟨hzne, hzS⟩, rfl⟩
      refine ⟨?_, ⟨z, hzS, rfl⟩⟩
      intro hfz
      exact hzne (hf.injOn (hS hzS) (hS hwS) hfz)

/-- Active-line evolution commutes with any function that is strictly monotone on a set containing
all nucleation coordinates. -/
theorem tpngActiveLines_comp_strictMonoOn {m : ℕ} {f : ℝ → ℝ} {A : Set ℝ}
    (hf : StrictMonoOn f A) {u : Fin m → ℝ} (hu : ∀ i, u i ∈ A) (k : Fin m → ℕ) (r : ℕ) :
    tpngActiveLines (f ∘ u) k r = (tpngActiveLines u k r).image f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [tpngActiveLines_succ, tpngActiveLines_succ]
    split_ifs with hr
    · rw [ih]
      have hS : (tpngActiveLines u k r : Set ℝ) ⊆ A := by
        intro x hx
        rcases tpngActiveLines_subset_range u k r hx with ⟨i, rfl⟩
        exact hu i
      exact tpngStep_image_strictMonoOn hf hS (hu ⟨r, hr⟩) (k ⟨r, hr⟩)
    · exact ih

/-- The droplet height is invariant under strictly monotone reparametrizations on a set containing
all nucleation coordinates. -/
theorem tpngHeight_comp_strictMonoOn {m : ℕ} {f : ℝ → ℝ} {A : Set ℝ}
    (hf : StrictMonoOn f A) {u : Fin m → ℝ} (hu : ∀ i, u i ∈ A) (k : Fin m → ℕ) :
    tpngHeight ⟨m, f ∘ u, k⟩ = tpngHeight ⟨m, u, k⟩ := by
  rw [tpngHeight_def, tpngHeight_def, tpngActiveLines_comp_strictMonoOn hf hu k m]
  have hS : (tpngActiveLines u k m : Set ℝ) ⊆ A := by
    intro x hx
    rcases tpngActiveLines_subset_range u k m hx with ⟨i, rfl⟩
    exact hu i
  exact Finset.card_image_of_injOn (hf.injOn.mono hS)

/-- Active-line evolution commutes with every globally strictly monotone map `f : ℝ → ℝ`. -/
theorem tpngActiveLines_comp_strictMono {m : ℕ} {f : ℝ → ℝ} (hf : StrictMono f)
    (u : Fin m → ℝ) (k : Fin m → ℕ) (r : ℕ) :
    tpngActiveLines (f ∘ u) k r = (tpngActiveLines u k r).image f :=
  tpngActiveLines_comp_strictMonoOn (hf.strictMonoOn Set.univ) (fun _ ↦ Set.mem_univ _) k r

/-- The droplet height is invariant under every strictly monotone transformation of the horizontal
nucleation coordinates. -/
theorem tpngHeight_comp_strictMono {m : ℕ} {f : ℝ → ℝ} (hf : StrictMono f)
    (u : Fin m → ℝ) (k : Fin m → ℕ) :
    tpngHeight ⟨m, f ∘ u, k⟩ = tpngHeight ⟨m, u, k⟩ :=
  tpngHeight_comp_strictMonoOn (hf.strictMonoOn Set.univ) (fun _ ↦ Set.mem_univ _) k

/-- Two coordinate vectors with the same pairwise strict-order relation produce the same droplet
height for every crossing-count vector. -/
theorem tpngHeight_eq_of_lt_iff {m : ℕ} {u v : Fin m → ℝ}
    (huv : ∀ i j, u i < u j ↔ v i < v j) (k : Fin m → ℕ) :
    tpngHeight ⟨m, u, k⟩ = tpngHeight ⟨m, v, k⟩ := by
  classical
  have heq : ∀ i j, u i = u j → v i = v j := by
    intro i j hij
    have h1 : ¬ u i < u j := by simp [hij]
    have h2 : ¬ u j < u i := by simp [hij]
    have h1' : ¬ v i < v j := (not_congr (huv i j)).mp h1
    have h2' : ¬ v j < v i := (not_congr (huv j i)).mp h2
    exact le_antisymm (not_lt.mp h2') (not_lt.mp h1')
  let f : ℝ → ℝ := fun x ↦ if h : ∃ i : Fin m, u i = x then v h.choose else 0
  have hfu : f ∘ u = v := by
    ext i
    simp only [Function.comp_apply, f]
    have hex : ∃ j : Fin m, u j = u i := ⟨i, rfl⟩
    rw [dite_eq_left hex]
    exact heq hex.choose i hex.choose_spec
  have hf_mono : StrictMonoOn f (Set.range u) := by
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hxy
    have hfx : f (u i) = v i := congrFun hfu i
    have hfy : f (u j) = v j := congrFun hfu j
    rw [hfx, hfy]
    exact (huv i j).mp hxy
  rw [← hfu]
  exact (tpngHeight_comp_strictMonoOn hf_mono (fun i ↦ ⟨i, rfl⟩) k).symm

private theorem measurable_tpngHeight_fiber (m : ℕ) :
    Measurable fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦ tpngHeight ⟨m, p⟩ := by
  classical
  let φ : (Fin m → ℝ) × (Fin m → ℕ) → (Fin m → Fin m → Bool) × (Fin m → ℕ) :=
    fun p ↦ (fun i j ↦ decide (p.1 i < p.1 j), p.2)
  have hφ : Measurable φ := by
    refine Measurable.prodMk ?_ measurable_snd
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have hlt : MeasurableSet {p : (Fin m → ℝ) × (Fin m → ℕ) | p.1 i < p.1 j} :=
      measurableSet_lt ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_fst)
    have hEq : (fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦ decide (p.1 i < p.1 j)) =
        fun p ↦ if p.1 i < p.1 j then true else false := by
      ext p
      by_cases h : p.1 i < p.1 j <;> simp [h]
    rw [hEq]
    exact Measurable.ite hlt measurable_const measurable_const
  let g : (Fin m → Fin m → Bool) × (Fin m → ℕ) → ℕ :=
    fun d ↦ if h : ∃ p, φ p = d then tpngHeight ⟨m, h.choose⟩ else 0
  have hfactor : (fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦ tpngHeight ⟨m, p⟩) = g ∘ φ := by
    ext ⟨u, k⟩
    simp only [Function.comp_apply, g]
    have hex : ∃ p, φ p = φ (u, k) := ⟨(u, k), rfl⟩
    rw [dite_eq_left hex]
    have hspec := hex.choose_spec
    have hk : hex.choose.2 = k := congrArg Prod.snd hspec
    have hu : ∀ i j, hex.choose.1 i < hex.choose.1 j ↔ u i < u j := by
      intro i j
      have hb : decide (hex.choose.1 i < hex.choose.1 j) = decide (u i < u j) :=
        congrFun (congrFun (congrArg Prod.fst hspec) i) j
      simpa using hb
    rcases hp : hex.choose with ⟨u', k'⟩
    simp only [hp] at hk hu
    subst hk
    exact (tpngHeight_eq_of_lt_iff hu k').symm
  rw [hfactor]
  exact (measurable_of_countable g).comp hφ

private theorem measurable_sigmaMk_tpng (m : ℕ) :
    Measurable (fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦ (⟨m, p⟩ : TPNGConfig)) := fun _ hs ↦
  (MeasurableSpace.measurableSet_iInf.mp hs) m

/-- The $t$-PNG droplet height `tpngHeight` is measurable on `TPNGConfig`. -/
theorem measurable_tpngHeight : Measurable tpngHeight := fun _ hs ↦
  MeasurableSpace.measurableSet_iInf.mpr fun m ↦ measurable_tpngHeight_fiber m hs

/-! ### Measure-theoretic properties -/

/-- `tpngGeomZeroMeasure t` is σ-finite for every real parameter `t`. -/
theorem sigmaFinite_tpngGeomZeroMeasure (t : ℝ) : SigmaFinite (tpngGeomZeroMeasure t) := by
  refine ⟨⟨{
    set := fun n ↦ {n}
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun n ↦ by
      rw [tpngGeomZeroMeasure_singleton]
      exact ENNReal.ofReal_lt_top
    spanning := Set.iUnion_of_singleton ℕ
  }⟩⟩

/-- For `t ≥ 1`, the zero-based geometric measure vanishes identically. -/
theorem tpngGeomZeroMeasure_eq_zero_of_one_le {t : ℝ} (ht1 : 1 ≤ t) :
    tpngGeomZeroMeasure t = 0 := by
  rw [tpngGeomZeroMeasure_def]
  have hzero : ∀ j : ℕ, ENNReal.ofReal ((1 - t) * t ^ j) = 0 := by
    intro j
    refine ENNReal.ofReal_eq_zero.mpr ?_
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht1) (pow_nonneg ht0 j)
  simp [hzero]

/-- For `0 ≤ t < 1`, `tpngGeomZeroMeasure t` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_tpngGeomZeroMeasure {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IsProbabilityMeasure (tpngGeomZeroMeasure t) := by
  refine ⟨?_⟩
  rw [tpngGeomZeroMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ j : ℕ,
      (ENNReal.ofReal ((1 - t) * t ^ j) • Measure.dirac j) Set.univ =
        ENNReal.ofReal (1 - t) * (ENNReal.ofReal t) ^ j := by
    intro j
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, ENNReal.ofReal_mul (sub_nonneg.mpr ht1.le),
      ENNReal.ofReal_pow ht0]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : 1 - ENNReal.ofReal t = ENNReal.ofReal (1 - t) := by
    rw [ENNReal.ofReal_sub 1 ht0, ENNReal.ofReal_one]
  rw [hsub]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne' ENNReal.ofReal_ne_top

/-- For `λ ≥ 0`, the Poisson weights sum to `1` in `ℝ≥0∞`. -/
theorem tsum_tpngPoissonWeight {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑' m : ℕ, tpngPoissonWeight lam m = 1 := by
  have hterm : ∀ m : ℕ,
      tpngPoissonWeight lam m =
        ENNReal.ofReal (Real.exp (-lam)) * ENNReal.ofReal (lam ^ m / (m.factorial : ℝ)) := by
    intro m
    rw [tpngPoissonWeight_def, mul_div_assoc, ENNReal.ofReal_mul (Real.exp_nonneg (-lam))]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hnonneg : ∀ m : ℕ, 0 ≤ lam ^ m / (m.factorial : ℝ) := fun m ↦
    div_nonneg (pow_nonneg hlam m) (Nat.cast_nonneg _)
  have hsumb : Summable fun m : ℕ ↦ lam ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial lam
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumb]
  have hexp : ∑' m : ℕ, lam ^ m / (m.factorial : ℝ) = Real.exp lam := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) lam).symm
  rw [hexp, ← ENNReal.ofReal_mul (Real.exp_nonneg (-lam)), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one]

private theorem isProbabilityMeasure_unitIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- Evaluation of `tpngMeasure lam t` on a measurable set `s`. -/
theorem tpngMeasure_apply (lam t : ℝ) {s : Set TPNGConfig} (hs : MeasurableSet s) :
    tpngMeasure lam t s =
      ∑' m : ℕ, tpngPoissonWeight lam m *
        ((Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (Measure.pi fun _ : Fin m ↦ tpngGeomZeroMeasure t))
          ((fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦ (⟨m, p⟩ : TPNGConfig)) ⁻¹' s) := by
  rw [tpngMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun m ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_tpng m) hs]

/-- Lebesgue integral formula with respect to `tpngMeasure lam t`. -/
theorem lintegral_tpngMeasure (lam t : ℝ) {F : TPNGConfig → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ cfg, F cfg ∂tpngMeasure lam t =
      ∑' m : ℕ, tpngPoissonWeight lam m *
        ∫⁻ p, F ⟨m, p⟩ ∂
          ((Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            (Measure.pi fun _ : Fin m ↦ tpngGeomZeroMeasure t)) := by
  rw [tpngMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun m ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF (measurable_sigmaMk_tpng m)]

/-- For `λ ≥ 0` and `0 ≤ t < 1`, `tpngMeasure lam t` is a probability measure on `TPNGConfig`. -/
theorem isProbabilityMeasure_tpngMeasure {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IsProbabilityMeasure (tpngMeasure lam t) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitIcc
  have : IsProbabilityMeasure (tpngGeomZeroMeasure t) :=
    isProbabilityMeasure_tpngGeomZeroMeasure ht0 ht1
  refine ⟨?_⟩
  rw [tpngMeasure_apply lam t MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  exact tsum_tpngPoissonWeight hlam

/-- The real-valued mass assigned by `tpngMeasure lam t` to the zero-height event is `e^{-λ}`. -/
theorem tpngMeasure_real_height_eq_zero (lam t : ℝ) :
    (tpngMeasure lam t).real {cfg : TPNGConfig | tpngHeight cfg = 0} = Real.exp (-lam) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitIcc
  have : SigmaFinite (tpngGeomZeroMeasure t) := sigmaFinite_tpngGeomZeroMeasure t
  have hmeas : MeasurableSet {cfg : TPNGConfig | tpngHeight cfg = 0} :=
    measurable_tpngHeight (measurableSet_singleton 0)
  have hset : {cfg : TPNGConfig | tpngHeight cfg = 0} = {cfg : TPNGConfig | cfg.1 = 0} := by
    ext cfg
    exact tpngHeight_eq_zero_iff cfg
  rw [Measure.real, tpngMeasure_apply lam t hmeas, hset]
  have hzero : ∀ m : ℕ, m ≠ 0 →
      tpngPoissonWeight lam m *
        ((Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (Measure.pi fun _ : Fin m ↦ tpngGeomZeroMeasure t))
          ((fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦ (⟨m, p⟩ : TPNGConfig)) ⁻¹'
            {cfg : TPNGConfig | cfg.1 = 0}) = 0 := by
    intro m hm
    have hemp : (fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦ (⟨m, p⟩ : TPNGConfig)) ⁻¹'
        {cfg : TPNGConfig | cfg.1 = 0} = ∅ := by
      ext p
      simp [hm]
    rw [hemp, measure_empty, mul_zero]
  rw [tsum_eq_single 0 hzero]
  have huniv : (fun p : (Fin 0 → ℝ) × (Fin 0 → ℕ) ↦ (⟨0, p⟩ : TPNGConfig)) ⁻¹'
      {cfg : TPNGConfig | cfg.1 = 0} = Set.univ := by
    ext p
    simp
  rw [huniv, ← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ, Measure.pi_univ,
    Fintype.prod_empty, Fintype.prod_empty, mul_one, mul_one, tpngPoissonWeight_zero,
    ENNReal.toReal_ofReal (Real.exp_nonneg (-lam))]

/-- For `t ≥ 1`, all positive-nucleation fibers vanish and the total real mass of
`tpngMeasure lam t` collapses to `e^{-λ}`. -/
theorem tpngMeasure_real_univ_of_one_le (lam : ℝ) {t : ℝ} (ht1 : 1 ≤ t) :
    (tpngMeasure lam t).real Set.univ = Real.exp (-lam) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitIcc
  have : SigmaFinite (tpngGeomZeroMeasure t) := sigmaFinite_tpngGeomZeroMeasure t
  rw [Measure.real, tpngMeasure_apply lam t MeasurableSet.univ]
  have hgeom0 : tpngGeomZeroMeasure t = 0 := tpngGeomZeroMeasure_eq_zero_of_one_le ht1
  have hzero : ∀ m : ℕ, m ≠ 0 →
      tpngPoissonWeight lam m *
        ((Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (Measure.pi fun _ : Fin m ↦ tpngGeomZeroMeasure t))
          ((fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦ (⟨m, p⟩ : TPNGConfig)) ⁻¹' Set.univ) = 0 := by
    intro m hm
    rw [Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ,
      Measure.pi_univ, hgeom0]
    have hprod0 : (∏ _i : Fin m, (0 : Measure ℕ) Set.univ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hm⟩) rfl
    rw [hprod0, mul_zero, mul_zero]
  rw [tsum_eq_single 0 hzero, Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.pi_univ, Measure.pi_univ, Fintype.prod_empty, Fintype.prod_empty, mul_one, mul_one,
    tpngPoissonWeight_zero, ENNReal.toReal_ofReal (Real.exp_nonneg (-lam))]

/-! ### Worked examples -/

/-- Worked example of corner formation: with `u = ![2, 1]` and `k = ![0, 0]`, the second
nucleation forms a corner with the first line at `2`, leaving a single active line `{1}` and
height `1`. -/
theorem tpngHeight_example_corner :
    tpngHeight ⟨2, ![(2 : ℝ), 1], ![0, 0]⟩ = 1 := by
  classical
  have h1 : tpngActiveLines ![(2 : ℝ), 1] ![0, 0] 1 = {2} := by
    rw [tpngActiveLines_succ_of_lt _ _ (by decide : 0 < 2), tpngActiveLines_zero,
      tpngStep_def, tpngStepCorner_of_le (by simp)]
    simp
  have hright : tpngRightLines ({2} : Finset ℝ) 1 = {2} := by
    ext w
    simp only [mem_tpngRightLines, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, by norm_num⟩
  have hcorner : tpngStepCorner ({2} : Finset ℝ) 1 0 = some 2 := by
    have hlt : 0 < (tpngRightLines ({2} : Finset ℝ) 1).card := by
      rw [hright]
      simp
    rw [tpngStepCorner_of_lt hlt]
    congr 1
    have hmem : (tpngRightLines ({2} : Finset ℝ) 1).orderEmbOfFin rfl ⟨0, hlt⟩ ∈
        tpngRightLines ({2} : Finset ℝ) 1 :=
      Finset.orderEmbOfFin_mem _ rfl ⟨0, hlt⟩
    exact Finset.mem_singleton.mp (mem_tpngRightLines.mp hmem).1
  have h2 : tpngActiveLines ![(2 : ℝ), 1] ![0, 0] 2 = {1} := by
    rw [tpngActiveLines_succ_of_lt _ _ (by decide : 1 < 2), h1, tpngStep_def]
    change (match tpngStepCorner ({2} : Finset ℝ) 1 0 with
      | some w => insert (1 : ℝ) (({2} : Finset ℝ).erase w)
      | none => insert (1 : ℝ) ({2} : Finset ℝ)) = {1}
    rw [hcorner]
    simp
  rw [tpngHeight_def, h2]
  simp

/-- Worked example of line crossing: with `u = ![2, 1]` and `k = ![0, 1]`, the second nucleation
crosses over the existing line at `2`, leaving active lines `{1, 2}` and height `2`. -/
theorem tpngHeight_example_crossing :
    tpngHeight ⟨2, ![(2 : ℝ), 1], ![0, 1]⟩ = 2 := by
  classical
  have h1 : tpngActiveLines ![(2 : ℝ), 1] ![0, 1] 1 = {2} := by
    rw [tpngActiveLines_succ_of_lt _ _ (by decide : 0 < 2), tpngActiveLines_zero,
      tpngStep_def, tpngStepCorner_of_le (by simp)]
    simp
  have hright : tpngRightLines ({2} : Finset ℝ) 1 = {2} := by
    ext w
    simp only [mem_tpngRightLines, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, by norm_num⟩
  have hcorner : tpngStepCorner ({2} : Finset ℝ) 1 1 = none := by
    apply tpngStepCorner_of_le
    rw [hright]
    simp
  have h2 : tpngActiveLines ![(2 : ℝ), 1] ![0, 1] 2 = {1, 2} := by
    rw [tpngActiveLines_succ_of_lt _ _ (by decide : 1 < 2), h1, tpngStep_def]
    change (match tpngStepCorner ({2} : Finset ℝ) 1 1 with
      | some w => insert (1 : ℝ) (({2} : Finset ℝ).erase w)
      | none => insert (1 : ℝ) ({2} : Finset ℝ)) = {1, 2}
    rw [hcorner]
  rw [tpngHeight_def, h2]
  have hne : (1 : ℝ) ≠ 2 := by norm_num
  simp [hne]

end PaperLib.ProbabilityTheory
