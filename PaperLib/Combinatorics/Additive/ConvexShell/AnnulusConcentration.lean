module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Thin Spherical Annulus Concentration in Discrete Hypercubes

## Overview

This module develops the discrete measure-concentration and Euclidean shell geometry on the
integer hypercube `[0, H)^d` underlying thin spherical annulus constructions of progression-free
sets. Whereas F. A. Behrend (1946), *On sets of integers which contain no three terms in
arithmetical progression*, Proc. Nat. Acad. Sci. USA 32, 331–332, intersects `[0, H)^d` with a
single exact sphere `‖u‖₂² = r`, M. Elkin (2011), *An improved construction of progression-free
sets*, Israel J. Math. 184, 93–128, and B. Green and J. Wolf (2010), *A note on Elkin's
improvement of Behrend's construction*, in *Additive Number Theory: Festschrift in Honor of
Melvyn B. Nathanson*, Springer, New York, pp. 141–144, thicken the sphere to a spherical annulus
`r ≤ ‖u‖₂² < r + W` of width `W = δ H²` around the central shell where `‖u‖₂²` concentrates.

Because the coordinates of a uniformly chosen point `u ∈ [0, H)^d` are independent, the squared
Euclidean norm `annulusNormSq u = ∑ j, (u j : ℝ)²` has expectation `d * coordSqMean H` and
variance `O(d H⁴)`, so its standard deviation is `O(√d H²)` rather than the naive range `d H²`.
Chebyshev's inequality therefore places at least `(3 / 4) H^d` lattice points inside a central
spherical band of half-width `√d H²`, and pigeonholing over shifted annuli of width `δ H²` yields
a thin spherical annulus of cardinality at least `(3 / 16) (δ / √d) H^d`. Meanwhile, the
parallelogram identity restricts every three-term arithmetic progression inside an annulus of
width `W` to have midpoint half-chord `∑ j, (u₁ j - u₂ j)² < W`.

## Main results

* `Additive.ConvexShell.AnnulusConcentration.mem_annulusBox` and
  `Additive.ConvexShell.AnnulusConcentration.card_annulusBox`: membership characterization and
  cardinality `H ^ d` of the discrete box `annulusBox d H`.
* `Additive.ConvexShell.AnnulusConcentration.sum_annulusNormSq_eq`: exact first-moment formula
  `∑ u ∈ annulusBox d H, annulusNormSq u = (H : ℝ) ^ d * boxNormSqMean d H`.
* `Additive.ConvexShell.AnnulusConcentration.sum_sq_sub_boxNormSqMean_le`: coordinatewise
  orthogonality and centered variance bound
  `∑ u ∈ annulusBox d H, (annulusNormSq u - boxNormSqMean d H) ^ 2 ≤ (d / 4) * H ^ 4 * H ^ d`.
* `Additive.ConvexShell.AnnulusConcentration.card_centralShellBand_ge`: Chebyshev concentration
  guaranteeing `#(centralShellBand d H) ≥ (3 / 4) * H ^ d` for `1 ≤ d` and `1 ≤ H`.
* `Additive.ConvexShell.AnnulusConcentration.exists_thinAnnulus_card_ge`: pigeonhole extraction of
  a nonnegative radius `0 ≤ r` whose thin annulus of width `δ * H ^ 2` contains at least
  `(3 / 16) * (δ / √d) * H ^ d` lattice points whenever `0 < δ ≤ 2 * √d`.
* `Additive.ConvexShell.AnnulusConcentration.thinAnnulus_midpoint_chord_lt`,
  `Additive.ConvexShell.AnnulusConcentration.thinAnnulus_three_ap_trivial_of_width_le_one`, and
  `Additive.ConvexShell.AnnulusConcentration.exists_nontrivial_three_ap_in_thick_annulus`:
  parallelogram midpoint-chord bound `< W`, unit-width Behrend sphere rigidity (`W ≤ 1`), and an
  explicit nontrivial three-term arithmetic progression inside a thick annulus (`W = 5`).
-/

@[expose] public section

open scoped BigOperators Finset

namespace Additive.ConvexShell.AnnulusConcentration

/-! ### 1. Discrete hypercube `[0, H)^d` and squared Euclidean norm -/

/-- The discrete integer hypercube `[0, H)^d` represented as `Fin d → ℕ`. -/
def annulusBox (d H : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range H

/-- Definitional unfolding of `annulusBox`. -/
theorem annulusBox_def (d H : ℕ) :
    annulusBox d H = Fintype.piFinset fun _ : Fin d ↦ Finset.range H :=
  rfl

/-- Membership in `annulusBox d H` holds if and only if every coordinate is strictly below `H`. -/
@[scoped simp]
theorem mem_annulusBox {d H : ℕ} {u : Fin d → ℕ} :
    u ∈ annulusBox d H ↔ ∀ j : Fin d, u j < H := by
  simp [annulusBox]

/-- The integer hypercube `annulusBox d H` has exact cardinality `H ^ d`. -/
@[scoped simp]
theorem card_annulusBox (d H : ℕ) : #(annulusBox d H) = H ^ d := by
  simp [annulusBox]

/-- In dimension zero, `annulusBox 0 H` consists solely of the unique empty tuple `Fin.elim0`. -/
theorem annulusBox_zero_left (H : ℕ) : annulusBox 0 H = {Fin.elim0} := by
  ext u
  simp only [mem_annulusBox, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩

/-- When `H = 0` and `1 ≤ d`, the integer hypercube `annulusBox d 0` is empty. -/
theorem annulusBox_eq_empty_of_zero {d : ℕ} (hd : 1 ≤ d) : annulusBox d 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  have h0 : u ⟨0, hd⟩ < 0 := (mem_annulusBox.mp hu) ⟨0, hd⟩
  omega

/-- The zero vector belongs to `annulusBox d H` whenever `1 ≤ H`. -/
theorem zero_mem_annulusBox (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : (0 : Fin d → ℕ) ∈ annulusBox d H := by
  rw [mem_annulusBox]
  intro _
  exact hH

/-- Every constant vector `(fun _ ↦ c)` with `c < H` belongs to `annulusBox d H`. -/
theorem const_mem_annulusBox (d : ℕ) {H c : ℕ} (hc : c < H) :
    (fun _ : Fin d ↦ c) ∈ annulusBox d H := by
  rw [mem_annulusBox]
  intro _
  exact hc

/-- The integer hypercube `annulusBox d H` is nonempty whenever `1 ≤ H`. -/
theorem annulusBox_nonempty (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : (annulusBox d H).Nonempty :=
  ⟨0, zero_mem_annulusBox d hH⟩

/-- Monotonicity of `annulusBox d H` in the side length `H`. -/
theorem annulusBox_mono (d : ℕ) {H₁ H₂ : ℕ} (hH : H₁ ≤ H₂) :
    annulusBox d H₁ ⊆ annulusBox d H₂ := by
  intro u hu
  rw [mem_annulusBox] at hu ⊢
  intro j
  exact lt_of_lt_of_le (hu j) hH

/-- Membership in `annulusBox d H` is invariant under coordinate permutations. -/
theorem perm_mem_annulusBox_iff {d H : ℕ} (e : Equiv.Perm (Fin d)) {u : Fin d → ℕ} :
    (u ∘ e) ∈ annulusBox d H ↔ u ∈ annulusBox d H := by
  simp only [mem_annulusBox, Function.comp_apply]
  constructor
  · intro h j
    simpa using h (e.symm j)
  · intro h j
    exact h (e j)

/-- Order-reversing reflection `j ↦ H - 1 - u j` preserves `annulusBox d H`. -/
theorem reflect_mem_annulusBox {d H : ℕ} {u : Fin d → ℕ}
    (hu : u ∈ annulusBox d H) :
    (fun j : Fin d ↦ H - 1 - u j) ∈ annulusBox d H := by
  rw [mem_annulusBox] at hu ⊢
  intro j
  have hj : u j < H := hu j
  omega

/-- The squared Euclidean norm `∑ j : Fin d, (u j : ℝ) ^ 2` of an integer vector `u`. -/
def annulusNormSq {d : ℕ} (u : Fin d → ℕ) : ℝ :=
  ∑ j : Fin d, (u j : ℝ) ^ 2

/-- Definitional unfolding of `annulusNormSq`. -/
theorem annulusNormSq_def {d : ℕ} (u : Fin d → ℕ) :
    annulusNormSq u = ∑ j : Fin d, (u j : ℝ) ^ 2 :=
  rfl

/-- The squared Euclidean norm `annulusNormSq u` is always nonnegative. -/
theorem annulusNormSq_nonneg {d : ℕ} (u : Fin d → ℕ) : 0 ≤ annulusNormSq u := by
  rw [annulusNormSq_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j : ℝ)

/-- The zero vector has squared Euclidean norm zero. -/
@[scoped simp]
theorem annulusNormSq_zero (d : ℕ) : annulusNormSq (0 : Fin d → ℕ) = 0 := by
  simp [annulusNormSq]

/-- `annulusNormSq u` coincides with the real cast of the natural-number sum of squares. -/
theorem annulusNormSq_eq_natCast {d : ℕ} (u : Fin d → ℕ) :
    annulusNormSq u = ((∑ j : Fin d, u j ^ 2 : ℕ) : ℝ) := by
  rw [annulusNormSq_def]
  push_cast
  rfl

/-- `annulusNormSq u` vanishes if and only if `u` is the zero vector. -/
theorem annulusNormSq_eq_zero_iff {d : ℕ} {u : Fin d → ℕ} :
    annulusNormSq u = 0 ↔ u = 0 := by
  rw [annulusNormSq_eq_natCast, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext j
    change u j = 0
    have hj : u j ^ 2 = 0 := h j (Finset.mem_univ j)
    nlinarith
  · intro hu j _
    rw [hu]
    simp

/-- `annulusNormSq u` is strictly positive if and only if `u` is nonzero. -/
theorem annulusNormSq_pos_iff {d : ℕ} {u : Fin d → ℕ} :
    0 < annulusNormSq u ↔ u ≠ 0 := by
  constructor
  · intro hpos hzero
    rw [hzero, annulusNormSq_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hnonneg : 0 ≤ annulusNormSq u := annulusNormSq_nonneg u
    have hne_zero : annulusNormSq u ≠ 0 := mt annulusNormSq_eq_zero_iff.mp hne
    exact lt_of_le_of_ne hnonneg hne_zero.symm

/-- Squared Euclidean norm of a constant vector `(fun _ : Fin d ↦ c)`. -/
theorem annulusNormSq_const (d c : ℕ) :
    annulusNormSq (fun _ : Fin d ↦ c) = (d : ℝ) * (c : ℝ) ^ 2 := by
  simp [annulusNormSq]

/-- `annulusNormSq` is invariant under arbitrary permutations of the coordinates. -/
theorem annulusNormSq_comp_perm {d : ℕ} (e : Equiv.Perm (Fin d)) (u : Fin d → ℕ) :
    annulusNormSq (u ∘ e) = annulusNormSq u := by
  rw [annulusNormSq_def, annulusNormSq_def]
  exact Equiv.sum_comp e fun j : Fin d ↦ (u j : ℝ) ^ 2

/-- Pointwise upper bound `annulusNormSq u ≤ d * (H - 1) ^ 2` on `annulusBox d H` for `1 ≤ H`. -/
theorem annulusNormSq_le_of_mem_annulusBox {d H : ℕ} (hH : 1 ≤ H) {u : Fin d → ℕ}
    (hu : u ∈ annulusBox d H) :
    annulusNormSq u ≤ (d : ℝ) * ((H : ℝ) - 1) ^ 2 := by
  rw [annulusNormSq_def]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      (u j : ℝ) ^ 2 ≤ ((H : ℝ) - 1) ^ 2 := by
    intro j _
    have hj_lt : u j < H := (mem_annulusBox.mp hu) j
    have hj_le : u j ≤ H - 1 := by omega
    have hj_real : (u j : ℝ) ≤ (H : ℝ) - 1 := by
      have hcast : (u j : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
      rw [Nat.cast_sub hH, Nat.cast_one] at hcast
      exact hcast
    have h_nonneg : 0 ≤ (u j : ℝ) := Nat.cast_nonneg (u j)
    nlinarith
  calc
    ∑ j : Fin d, (u j : ℝ) ^ 2 ≤ ∑ _j : Fin d, ((H : ℝ) - 1) ^ 2 :=
      Finset.sum_le_sum hterm
    _ = (d : ℝ) * ((H : ℝ) - 1) ^ 2 := by simp

/-- Strict upper bound `annulusNormSq u < d * H ^ 2` on `annulusBox d H` for `1 ≤ d`, `1 ≤ H`. -/
theorem annulusNormSq_lt_of_mem_annulusBox {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H)
    {u : Fin d → ℕ} (hu : u ∈ annulusBox d H) :
    annulusNormSq u < (d : ℝ) * (H : ℝ) ^ 2 := by
  have hle : annulusNormSq u ≤ (d : ℝ) * ((H : ℝ) - 1) ^ 2 :=
    annulusNormSq_le_of_mem_annulusBox hH hu
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hH_pos : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hsq_lt : ((H : ℝ) - 1) ^ 2 < (H : ℝ) ^ 2 := by nlinarith
  have hmul_lt : (d : ℝ) * ((H : ℝ) - 1) ^ 2 < (d : ℝ) * (H : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_left hsq_lt hd_pos
  exact lt_of_le_of_lt hle hmul_lt

/-! ### 2. One-dimensional and box squared-coordinate means -/

/-- Mean squared value `(∑ k ∈ Finset.range H, (k : ℝ) ^ 2) / H` of a uniform coordinate in
`[0, H)`. -/
noncomputable def coordSqMean (H : ℕ) : ℝ :=
  (∑ k ∈ Finset.range H, (k : ℝ) ^ 2) / (H : ℝ)

/-- Definitional unfolding of `coordSqMean`. -/
theorem coordSqMean_def (H : ℕ) :
    coordSqMean H = (∑ k ∈ Finset.range H, (k : ℝ) ^ 2) / (H : ℝ) :=
  rfl

/-- Expected squared Euclidean norm `d * coordSqMean H` over `annulusBox d H`. -/
noncomputable def boxNormSqMean (d H : ℕ) : ℝ :=
  (d : ℝ) * coordSqMean H

/-- Definitional unfolding of `boxNormSqMean`. -/
theorem boxNormSqMean_def (d H : ℕ) :
    boxNormSqMean d H = (d : ℝ) * coordSqMean H :=
  rfl

/-- At `H = 0`, `coordSqMean 0 = 0`. -/
@[scoped simp]
theorem coordSqMean_zero : coordSqMean 0 = 0 := by
  simp [coordSqMean]

/-- At `H = 1`, `coordSqMean 1 = 0` since `0` is the sole coordinate in `[0, 1)`. -/
@[scoped simp]
theorem coordSqMean_one : coordSqMean 1 = 0 := by
  simp [coordSqMean]

/-- In dimension zero, `boxNormSqMean 0 H = 0`. -/
@[scoped simp]
theorem boxNormSqMean_zero_left (H : ℕ) : boxNormSqMean 0 H = 0 := by
  simp [boxNormSqMean]

/-- At `H = 0`, `boxNormSqMean d 0 = 0`. -/
@[scoped simp]
theorem boxNormSqMean_zero_right (d : ℕ) : boxNormSqMean d 0 = 0 := by
  simp [boxNormSqMean, coordSqMean]

/-- `coordSqMean H` is nonnegative for every `H : ℕ`. -/
theorem coordSqMean_nonneg (H : ℕ) : 0 ≤ coordSqMean H := by
  rw [coordSqMean_def]
  apply div_nonneg
  · exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (k : ℝ)
  · exact Nat.cast_nonneg H

/-- `boxNormSqMean d H` is nonnegative for all `d H : ℕ`. -/
theorem boxNormSqMean_nonneg (d H : ℕ) : 0 ≤ boxNormSqMean d H := by
  rw [boxNormSqMean_def]
  exact mul_nonneg (Nat.cast_nonneg d) (coordSqMean_nonneg H)

/-- Clearing the denominator `(H : ℝ)` in `coordSqMean H` when `1 ≤ H`. -/
theorem mul_coordSqMean_eq_sum {H : ℕ} (hH : 1 ≤ H) :
    (H : ℝ) * coordSqMean H = ∑ k ∈ Finset.range H, (k : ℝ) ^ 2 := by
  rw [coordSqMean_def]
  have hH_ne : (H : ℝ) ≠ 0 := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    exact ne_of_gt hH_pos
  exact mul_div_cancel₀ _ hH_ne

/-- Faulhaber's sum-of-squares identity `6 * ∑_{k < H} k^2 = (H - 1) * H * (2H - 1)` in `ℝ`. -/
theorem six_mul_sum_range_sq (H : ℕ) :
    6 * ∑ k ∈ Finset.range H, (k : ℝ) ^ 2 =
      ((H : ℝ) - 1) * (H : ℝ) * (2 * (H : ℝ) - 1) := by
  induction H with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- Closed-form evaluation `coordSqMean H = (H - 1) * (2H - 1) / 6` for `1 ≤ H`. -/
theorem coordSqMean_eq_closed_form {H : ℕ} (hH : 1 ≤ H) :
    coordSqMean H = ((H : ℝ) - 1) * (2 * (H : ℝ) - 1) / 6 := by
  have hH_ne : (H : ℝ) ≠ 0 := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    exact ne_of_gt hH_pos
  have hsum : 6 * ((H : ℝ) * coordSqMean H) =
      ((H : ℝ) - 1) * (H : ℝ) * (2 * (H : ℝ) - 1) := by
    rw [mul_coordSqMean_eq_sum hH]
    exact six_mul_sum_range_sq H
  have hmul : (H : ℝ) * (6 * coordSqMean H) =
      (H : ℝ) * (((H : ℝ) - 1) * (2 * (H : ℝ) - 1)) := by
    linarith
  have hsix : 6 * coordSqMean H = ((H : ℝ) - 1) * (2 * (H : ℝ) - 1) :=
    mul_left_cancel₀ hH_ne hmul
  linarith

/-- Closed-form evaluation `boxNormSqMean d H = d * (H - 1) * (2H - 1) / 6` for `1 ≤ H`. -/
theorem boxNormSqMean_eq_closed_form (d : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    boxNormSqMean d H = (d : ℝ) * ((H : ℝ) - 1) * (2 * (H : ℝ) - 1) / 6 := by
  rw [boxNormSqMean_def, coordSqMean_eq_closed_form hH]
  ring

/-- Upper bound `coordSqMean H ≤ H ^ 2 / 3` valid for all `H : ℕ`. -/
theorem coordSqMean_le_sq_div_three (H : ℕ) : coordSqMean H ≤ (H : ℝ) ^ 2 / 3 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  · rw [coordSqMean_eq_closed_form hH]
    have hH_one : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith

/-- Upper bound `boxNormSqMean d H ≤ d * H ^ 2 / 3` valid for all `d H : ℕ`. -/
theorem boxNormSqMean_le (d H : ℕ) : boxNormSqMean d H ≤ (d : ℝ) * (H : ℝ) ^ 2 / 3 := by
  rw [boxNormSqMean_def]
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmul := mul_le_mul_of_nonneg_left (coordSqMean_le_sq_div_three H) hd
  linarith

/-- Strict positivity `0 < coordSqMean H` whenever `2 ≤ H`. -/
theorem coordSqMean_pos_of_two_le {H : ℕ} (hH : 2 ≤ H) : 0 < coordSqMean H := by
  have hH1 : 1 ≤ H := by omega
  rw [coordSqMean_eq_closed_form hH1]
  have hH_real : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  nlinarith

/-- The one-dimensional centered deviations `(k : ℝ) ^ 2 - coordSqMean H` sum to zero over
`Finset.range H` whenever `1 ≤ H`. -/
theorem sum_range_sq_sub_coordSqMean {H : ℕ} (hH : 1 ≤ H) :
    ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_coordSqMean_eq_sum hH]
  ring

/-! ### 3. Product-box marginal expectations and coordinate independence -/

/-- Splitting `Fintype.piFinset (fun _ : ι ↦ s)` at a distinguished coordinate `i : ι`. -/
private lemma sum_piFinset_split_at {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (i : ι) (F : α → (({x : ι // x ≠ i} → α) → ℝ)) :
    ∑ u ∈ Fintype.piFinset (fun _ : ι ↦ s), F (u i) (fun x ↦ u x.1) =
      ∑ a ∈ s, ∑ v ∈ Fintype.piFinset (fun _ : {x : ι // x ≠ i} ↦ s), F a v := by
  let rest : Finset ({x : ι // x ≠ i} → α) := Fintype.piFinset fun _ ↦ s
  let fwd : (ι → α) → α × ({x : ι // x ≠ i} → α) := fun u ↦ (u i, fun x ↦ u x.1)
  let bwd : α × ({x : ι // x ≠ i} → α) → (ι → α) :=
    fun p y ↦ if hy : y = i then p.1 else p.2 ⟨y, hy⟩
  have hbij :
      ∑ u ∈ Fintype.piFinset (fun _ : ι ↦ s), F (u i) (fun x ↦ u x.1) =
        ∑ p ∈ s ×ˢ rest, F p.1 p.2 := by
    refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_product]
      refine ⟨Fintype.mem_piFinset.mp hu i, ?_⟩
      exact Fintype.mem_piFinset.mpr fun x ↦ Fintype.mem_piFinset.mp hu x.1
    · intro p hp
      rw [Finset.mem_product] at hp
      refine Fintype.mem_piFinset.mpr fun y ↦ ?_
      dsimp only [bwd]
      split_ifs with hy
      · exact hp.1
      · exact Fintype.mem_piFinset.mp hp.2 ⟨y, hy⟩
    · intro u _
      funext y
      dsimp only [fwd, bwd]
      split_ifs with hy
      · rw [hy]
      · rfl
    · intro p _
      ext1
      · dsimp only [fwd, bwd]
        simp
      · funext x
        dsimp only [fwd, bwd]
        simp [x.2]
    · intro _ _
      rfl
  rw [hbij, Finset.sum_product]

/-- Cardinality of the complement subtype `{x : Fin d // x ≠ j}` equals `d - 1`. -/
private lemma card_compl_fin_singleton {d : ℕ} (j : Fin d) :
    Fintype.card {x : Fin d // x ≠ j} = d - 1 := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun x : Fin d ↦ x ≠ j) = Finset.univ.erase j := by
    ext x
    simp [and_comm]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

/-- Exact one-coordinate marginal sum over `annulusBox d H`. -/
theorem sum_annulusBox_coord (d H : ℕ) (j : Fin d) (f : ℕ → ℝ) :
    ∑ u ∈ annulusBox d H, f (u j) =
      (H : ℝ) ^ (d - 1) * ∑ k ∈ Finset.range H, f k := by
  rw [annulusBox_def]
  have hsplit := sum_piFinset_split_at (Finset.range H) j (fun a _ ↦ f a)
  rw [hsplit]
  have hcard : #(Fintype.piFinset fun _ : {x : Fin d // x ≠ j} ↦ Finset.range H) = H ^ (d - 1) := by
    simp [card_compl_fin_singleton j]
  calc
    ∑ a ∈ Finset.range H,
        ∑ _v ∈ Fintype.piFinset (fun _ : {x : Fin d // x ≠ j} ↦ Finset.range H), f a
      = ∑ a ∈ Finset.range H, ((H ^ (d - 1) : ℕ) : ℝ) * f a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (H : ℝ) ^ (d - 1) * ∑ k ∈ Finset.range H, f k := by
          rw [← Finset.mul_sum]
          push_cast
          rfl

/-- Marginal sum of a single squared coordinate `(u j : ℝ) ^ 2` over `annulusBox d H`. -/
theorem sum_annulusBox_coord_sq {d H : ℕ} (hH : 1 ≤ H) (j : Fin d) :
    ∑ u ∈ annulusBox d H, (u j : ℝ) ^ 2 = (H : ℝ) ^ d * coordSqMean H := by
  rw [sum_annulusBox_coord d H j (fun k : ℕ ↦ (k : ℝ) ^ 2)]
  rw [← mul_coordSqMean_eq_sum hH]
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt j.pos
  calc
    (H : ℝ) ^ (d - 1) * ((H : ℝ) * coordSqMean H) =
        ((H : ℝ) ^ (d - 1) * (H : ℝ)) * coordSqMean H := by ring
    _ = (H : ℝ) ^ (d - 1 + 1) * coordSqMean H := by rw [← pow_succ]
    _ = (H : ℝ) ^ d * coordSqMean H := by rw [Nat.sub_add_cancel hd_pos]

/-- Exact first-moment identity for `annulusNormSq` over `annulusBox d H`. -/
theorem sum_annulusNormSq_eq (d : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    ∑ u ∈ annulusBox d H, annulusNormSq u = (H : ℝ) ^ d * boxNormSqMean d H := by
  simp only [annulusNormSq_def]
  rw [Finset.sum_comm]
  calc
    ∑ j : Fin d, ∑ u ∈ annulusBox d H, (u j : ℝ) ^ 2 =
        ∑ _j : Fin d, (H : ℝ) ^ d * coordSqMean H := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact sum_annulusBox_coord_sq hH j
    _ = (d : ℝ) * ((H : ℝ) ^ d * coordSqMean H) := by simp
    _ = (H : ℝ) ^ d * boxNormSqMean d H := by
          rw [boxNormSqMean_def]
          ring

/-- Pairwise product sum over `annulusBox d H` vanishes whenever `i ≠ j` and the `i`-factor has
mean zero on `Finset.range H`. -/
theorem sum_annulusBox_mul_coord_eq_zero {d H : ℕ} {i j : Fin d} (hij : i ≠ j)
    (f g : ℕ → ℝ) (hf : ∑ k ∈ Finset.range H, f k = 0) :
    ∑ u ∈ annulusBox d H, f (u i) * g (u j) = 0 := by
  rw [annulusBox_def]
  have hji : j ≠ i := hij.symm
  have hsplit := sum_piFinset_split_at (Finset.range H) i
    (fun a (v : {x : Fin d // x ≠ i} → ℕ) ↦ f a * g (v ⟨j, hji⟩))
  have hlhs :
      (∑ u ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range H), f (u i) * g (u j)) =
        ∑ u ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range H),
          f (u i) * g ((fun x : {x : Fin d // x ≠ i} ↦ u x.1) ⟨j, hji⟩) :=
    rfl
  rw [hlhs, hsplit]
  calc
    ∑ a ∈ Finset.range H,
        ∑ v ∈ Fintype.piFinset (fun _ : {x : Fin d // x ≠ i} ↦ Finset.range H),
          f a * g (v ⟨j, hji⟩)
      = ∑ a ∈ Finset.range H,
          f a * ∑ v ∈ Fintype.piFinset (fun _ : {x : Fin d // x ≠ i} ↦ Finset.range H),
            g (v ⟨j, hji⟩) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = (∑ a ∈ Finset.range H, f a) *
          ∑ v ∈ Fintype.piFinset (fun _ : {x : Fin d // x ≠ i} ↦ Finset.range H),
            g (v ⟨j, hji⟩) := by
          rw [← Finset.sum_mul]
    _ = 0 := by
          rw [hf, zero_mul]

/-- Pairwise orthogonality of centered squared coordinates on `annulusBox d H` for distinct
indices `i ≠ j`. -/
theorem sum_annulusBox_centered_cov_eq_zero {d H : ℕ} (hH : 1 ≤ H) {i j : Fin d}
    (hij : i ≠ j) :
    ∑ u ∈ annulusBox d H,
      ((u i : ℝ) ^ 2 - coordSqMean H) * ((u j : ℝ) ^ 2 - coordSqMean H) = 0 :=
  sum_annulusBox_mul_coord_eq_zero hij
    (fun k : ℕ ↦ (k : ℝ) ^ 2 - coordSqMean H)
    (fun k : ℕ ↦ (k : ℝ) ^ 2 - coordSqMean H)
    (sum_range_sq_sub_coordSqMean hH)

/-! ### 4. Variance additivity and fourth-power moment bound -/

/-- Centered decomposition of `annulusNormSq u - boxNormSqMean d H` as a sum of centered
coordinate squares. -/
theorem annulusNormSq_sub_boxNormSqMean {d : ℕ} (H : ℕ) (u : Fin d → ℕ) :
    annulusNormSq u - boxNormSqMean d H =
      ∑ j : Fin d, ((u j : ℝ) ^ 2 - coordSqMean H) := by
  rw [annulusNormSq_def, boxNormSqMean_def, Finset.sum_sub_distrib]
  simp

/-- Exact variance additivity: the centered second moment of `annulusNormSq` over `annulusBox d H`
equals the sum of its `d` coordinatewise centered second moments. -/
theorem sum_sq_sub_boxNormSqMean_eq_sum_coord (d : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    ∑ u ∈ annulusBox d H, (annulusNormSq u - boxNormSqMean d H) ^ 2 =
      ∑ i : Fin d, ∑ u ∈ annulusBox d H, ((u i : ℝ) ^ 2 - coordSqMean H) ^ 2 := by
  have hexpand : ∀ u : Fin d → ℕ,
      (annulusNormSq u - boxNormSqMean d H) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d,
          ((u i : ℝ) ^ 2 - coordSqMean H) * ((u j : ℝ) ^ 2 - coordSqMean H) := by
    intro u
    rw [annulusNormSq_sub_boxNormSqMean H u, sq, Finset.sum_mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  · intro j _ hji
    exact sum_annulusBox_centered_cov_eq_zero hH hji.symm
  · intro hi_not_mem
    exact absurd (Finset.mem_univ i) hi_not_mem

/-- Reduction of the `d`-dimensional centered second moment to `d * H ^ (d - 1)` times the
one-dimensional centered second moment. -/
theorem sum_sq_sub_boxNormSqMean_eq_mul_one_dim {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    ∑ u ∈ annulusBox d H, (annulusNormSq u - boxNormSqMean d H) ^ 2 =
      (d : ℝ) * (H : ℝ) ^ (d - 1) *
        ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [sum_sq_sub_boxNormSqMean_eq_sum_coord d hH]
  calc
    ∑ i : Fin d, ∑ u ∈ annulusBox d H, ((u i : ℝ) ^ 2 - coordSqMean H) ^ 2 =
        ∑ _i : Fin d,
          (H : ℝ) ^ (d - 1) * ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact sum_annulusBox_coord d H i (fun k : ℕ ↦ ((k : ℝ) ^ 2 - coordSqMean H) ^ 2)
    _ = (d : ℝ) * ((H : ℝ) ^ (d - 1) *
          ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2) := by
          simp
    _ = (d : ℝ) * (H : ℝ) ^ (d - 1) *
          ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 := by
          ring

/-- Variational optimality of `coordSqMean H`: for every shift `c`, centering at `coordSqMean H`
minimizes `∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - c) ^ 2`. -/
theorem sum_range_sq_sub_coordSqMean_le {H : ℕ} (hH : 1 ≤ H) (c : ℝ) :
    ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 ≤
      ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - c) ^ 2 := by
  have hdecomp : ∀ k : ℕ,
      ((k : ℝ) ^ 2 - c) ^ 2 =
        ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 +
          2 * (coordSqMean H - c) * ((k : ℝ) ^ 2 - coordSqMean H) +
          (coordSqMean H - c) ^ 2 := by
    intro k
    ring
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_range_sq_sub_coordSqMean hH, mul_zero, add_zero]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnonneg : 0 ≤ (H : ℝ) * (coordSqMean H - c) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg H) (sq_nonneg (coordSqMean H - c))
  linarith

/-- One-dimensional fourth-power variance bound
`∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 ≤ H * (H ^ 4 / 4)`. -/
theorem sum_range_sq_sub_coordSqMean_le_fourth {H : ℕ} (hH : 1 ≤ H) :
    ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 ≤
      (H : ℝ) * ((H : ℝ) ^ 4 / 4) := by
  have hopt :
      ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 ≤
        ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - (H : ℝ) ^ 2 / 2) ^ 2 :=
    sum_range_sq_sub_coordSqMean_le hH ((H : ℝ) ^ 2 / 2)
  have hterm : ∀ k ∈ Finset.range H,
      ((k : ℝ) ^ 2 - (H : ℝ) ^ 2 / 2) ^ 2 ≤ (H : ℝ) ^ 4 / 4 := by
    intro k hk
    have hk_lt : k < H := Finset.mem_range.mp hk
    have hk_le : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.le_of_lt hk_lt)
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsq_nonneg : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
    have hsq_le : (k : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsum :
      ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - (H : ℝ) ^ 2 / 2) ^ 2 ≤
        ∑ _k ∈ Finset.range H, ((H : ℝ) ^ 4 / 4) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  exact le_trans hopt hsum

/-- Centered variance bound for `annulusNormSq` over `annulusBox d H`:
`∑ u ∈ annulusBox d H, (annulusNormSq u - boxNormSqMean d H) ^ 2 ≤ (d / 4) * H ^ 4 * H ^ d`. -/
theorem sum_sq_sub_boxNormSqMean_le (d : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    ∑ u ∈ annulusBox d H, (annulusNormSq u - boxNormSqMean d H) ^ 2 ≤
      ((d : ℝ) / 4) * (H : ℝ) ^ 4 * (H : ℝ) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [annulusBox_zero_left, Finset.sum_singleton, boxNormSqMean_zero_left]
    have hzero : annulusNormSq (Fin.elim0 : Fin 0 → ℕ) = 0 := by
      simp [annulusNormSq]
    rw [hzero]
    norm_num
  · have hd : 1 ≤ d := Nat.succ_le_of_lt hd_pos
    rw [sum_sq_sub_boxNormSqMean_eq_mul_one_dim hd hH]
    have h1d :
        ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 ≤
          (H : ℝ) * ((H : ℝ) ^ 4 / 4) :=
      sum_range_sq_sub_coordSqMean_le_fourth hH
    have hfac_nonneg : 0 ≤ (d : ℝ) * (H : ℝ) ^ (d - 1) := by positivity
    have hmul :
        (d : ℝ) * (H : ℝ) ^ (d - 1) *
            ∑ k ∈ Finset.range H, ((k : ℝ) ^ 2 - coordSqMean H) ^ 2 ≤
          (d : ℝ) * (H : ℝ) ^ (d - 1) * ((H : ℝ) * ((H : ℝ) ^ 4 / 4)) :=
      mul_le_mul_of_nonneg_left h1d hfac_nonneg
    have hpow : (H : ℝ) ^ (d - 1) * (H : ℝ) = (H : ℝ) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hrhs :
        (d : ℝ) * (H : ℝ) ^ (d - 1) * ((H : ℝ) * ((H : ℝ) ^ 4 / 4)) =
          ((d : ℝ) / 4) * (H : ℝ) ^ 4 * (H : ℝ) ^ d := by
      calc
        (d : ℝ) * (H : ℝ) ^ (d - 1) * ((H : ℝ) * ((H : ℝ) ^ 4 / 4)) =
            ((d : ℝ) / 4) * (H : ℝ) ^ 4 * ((H : ℝ) ^ (d - 1) * (H : ℝ)) := by ring
        _ = ((d : ℝ) / 4) * (H : ℝ) ^ 4 * (H : ℝ) ^ d := by rw [hpow]
    linarith

/-! ### 5. Chebyshev concentration in the central spherical band -/

/-- The central spherical shell band inside `annulusBox d H` where `annulusNormSq u` deviates
from `boxNormSqMean d H` by at most `√d * H ^ 2`. -/
noncomputable def centralShellBand (d H : ℕ) : Finset (Fin d → ℕ) :=
  (annulusBox d H).filter fun u ↦
    |annulusNormSq u - boxNormSqMean d H| ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2

/-- Definitional unfolding of `centralShellBand`. -/
theorem centralShellBand_def (d H : ℕ) :
    centralShellBand d H =
      (annulusBox d H).filter fun u ↦
        |annulusNormSq u - boxNormSqMean d H| ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 :=
  rfl

/-- Membership characterization for `centralShellBand d H`. -/
@[scoped simp]
theorem mem_centralShellBand {d H : ℕ} {u : Fin d → ℕ} :
    u ∈ centralShellBand d H ↔
      u ∈ annulusBox d H ∧
        |annulusNormSq u - boxNormSqMean d H| ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 := by
  simp [centralShellBand]

/-- `centralShellBand d H` is a subset of `annulusBox d H`. -/
theorem centralShellBand_subset_annulusBox (d H : ℕ) :
    centralShellBand d H ⊆ annulusBox d H :=
  Finset.filter_subset _ _

/-- Upper bound `#(centralShellBand d H) ≤ H ^ d`. -/
theorem card_centralShellBand_le (d H : ℕ) :
    #(centralShellBand d H) ≤ H ^ d := by
  calc
    #(centralShellBand d H) ≤ #(annulusBox d H) :=
      Finset.card_le_card (centralShellBand_subset_annulusBox d H)
    _ = H ^ d := card_annulusBox d H

/-- `centralShellBand d H` is invariant under arbitrary coordinate permutations. -/
theorem perm_mem_centralShellBand_iff {d H : ℕ} (e : Equiv.Perm (Fin d)) {u : Fin d → ℕ} :
    (u ∘ e) ∈ centralShellBand d H ↔ u ∈ centralShellBand d H := by
  rw [mem_centralShellBand, mem_centralShellBand]
  rw [perm_mem_annulusBox_iff e, annulusNormSq_comp_perm e]

/-- Lower bound on `annulusNormSq u` for points in `centralShellBand d H`. -/
theorem boxNormSqMean_sub_le_of_mem_centralShellBand {d H : ℕ} {u : Fin d → ℕ}
    (hu : u ∈ centralShellBand d H) :
    boxNormSqMean d H - Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 ≤ annulusNormSq u := by
  have habs : |annulusNormSq u - boxNormSqMean d H| ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 :=
    (mem_centralShellBand.mp hu).2
  have hlow : -(Real.sqrt (d : ℝ) * (H : ℝ) ^ 2) ≤ annulusNormSq u - boxNormSqMean d H :=
    (abs_le.mp habs).1
  linarith

/-- Upper bound on `annulusNormSq u` for points in `centralShellBand d H`. -/
theorem annulusNormSq_le_boxNormSqMean_add_of_mem_centralShellBand {d H : ℕ} {u : Fin d → ℕ}
    (hu : u ∈ centralShellBand d H) :
    annulusNormSq u ≤ boxNormSqMean d H + Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 := by
  have habs : |annulusNormSq u - boxNormSqMean d H| ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 :=
    (mem_centralShellBand.mp hu).2
  have hhigh : annulusNormSq u - boxNormSqMean d H ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 :=
    (abs_le.mp habs).2
  linarith

/-- Chebyshev concentration: at least `(3 / 4) * H ^ d` points of `annulusBox d H` lie in
`centralShellBand d H` whenever `1 ≤ d` and `1 ≤ H`. -/
theorem card_centralShellBand_ge {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    ((3 : ℝ) / 4) * (H : ℝ) ^ d ≤ (#(centralShellBand d H) : ℝ) := by
  let pred : (Fin d → ℕ) → Prop := fun u ↦
    |annulusNormSq u - boxNormSqMean d H| ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2
  let outer : Finset (Fin d → ℕ) := (annulusBox d H).filter fun u ↦ ¬ pred u
  have hpart_nat : #(centralShellBand d H) + #outer = H ^ d := by
    classical
    have hsplit := Finset.card_filter_add_card_filter_not (s := annulusBox d H) pred
    simpa [centralShellBand, outer, pred] using hsplit
  have hpart : (#(centralShellBand d H) : ℝ) + (#outer : ℝ) = (H : ℝ) ^ d := by
    exact_mod_cast hpart_nat
  have houter_sub : outer ⊆ annulusBox d H := Finset.filter_subset _ _
  have hterm_ge : ∀ u ∈ outer,
      (d : ℝ) * (H : ℝ) ^ 4 ≤ (annulusNormSq u - boxNormSqMean d H) ^ 2 := by
    intro u hu
    have hnot : ¬ |annulusNormSq u - boxNormSqMean d H| ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 :=
      (Finset.mem_filter.mp hu).2
    have hlt : Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 < |annulusNormSq u - boxNormSqMean d H| :=
      lt_of_not_ge hnot
    have hrad_nonneg : 0 ≤ Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 := by positivity
    have hsq_le :
        (Real.sqrt (d : ℝ) * (H : ℝ) ^ 2) ^ 2 ≤
          |annulusNormSq u - boxNormSqMean d H| ^ 2 := by
      nlinarith
    have hlhs_eq : (Real.sqrt (d : ℝ) * (H : ℝ) ^ 2) ^ 2 = (d : ℝ) * (H : ℝ) ^ 4 := by
      calc
        (Real.sqrt (d : ℝ) * (H : ℝ) ^ 2) ^ 2 =
            Real.sqrt (d : ℝ) ^ 2 * (H : ℝ) ^ 4 := by ring
        _ = (d : ℝ) * (H : ℝ) ^ 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    rw [hlhs_eq, sq_abs] at hsq_le
    exact hsq_le
  have hmarkov_chain :
      (#outer : ℝ) * ((d : ℝ) * (H : ℝ) ^ 4) ≤
        ((1 : ℝ) / 4 * (H : ℝ) ^ d) * ((d : ℝ) * (H : ℝ) ^ 4) := by
    calc
      (#outer : ℝ) * ((d : ℝ) * (H : ℝ) ^ 4) =
          ∑ _u ∈ outer, (d : ℝ) * (H : ℝ) ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ outer, (annulusNormSq u - boxNormSqMean d H) ^ 2 :=
            Finset.sum_le_sum hterm_ge
      _ ≤ ∑ u ∈ annulusBox d H, (annulusNormSq u - boxNormSqMean d H) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg houter_sub
              (fun u _ _ ↦ sq_nonneg (annulusNormSq u - boxNormSqMean d H))
      _ ≤ ((d : ℝ) / 4) * (H : ℝ) ^ 4 * (H : ℝ) ^ d :=
            sum_sq_sub_boxNormSqMean_le d hH
      _ = ((1 : ℝ) / 4 * (H : ℝ) ^ d) * ((d : ℝ) * (H : ℝ) ^ 4) := by ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hscale_pos : 0 < (d : ℝ) * (H : ℝ) ^ 4 := by positivity
  have houter_le : (#outer : ℝ) ≤ (1 : ℝ) / 4 * (H : ℝ) ^ d :=
    le_of_mul_le_mul_right hmarkov_chain hscale_pos
  linarith

/-- `centralShellBand d H` is nonempty whenever `1 ≤ d` and `1 ≤ H`. -/
theorem centralShellBand_nonempty {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    (centralShellBand d H).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hge := card_centralShellBand_ge hd hH
  rw [hemp, Finset.card_empty, Nat.cast_zero] at hge
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlhs_pos : 0 < ((3 : ℝ) / 4) * (H : ℝ) ^ d := by positivity
  linarith

/-! ### 6. Thin spherical annuli and pigeonhole shell extraction -/

/-- The discrete spherical annulus in `annulusBox d H` of inner squared-radius `r` and squared-norm
width `W`, consisting of points with `r ≤ annulusNormSq u < r + W`. -/
noncomputable def thinAnnulus (d H : ℕ) (r W : ℝ) : Finset (Fin d → ℕ) :=
  (annulusBox d H).filter fun u ↦ r ≤ annulusNormSq u ∧ annulusNormSq u < r + W

/-- Definitional unfolding of `thinAnnulus`. -/
theorem thinAnnulus_def (d H : ℕ) (r W : ℝ) :
    thinAnnulus d H r W =
      (annulusBox d H).filter fun u ↦ r ≤ annulusNormSq u ∧ annulusNormSq u < r + W :=
  rfl

/-- Membership characterization for `thinAnnulus d H r W`. -/
@[scoped simp]
theorem mem_thinAnnulus {d H : ℕ} {r W : ℝ} {u : Fin d → ℕ} :
    u ∈ thinAnnulus d H r W ↔
      u ∈ annulusBox d H ∧ r ≤ annulusNormSq u ∧ annulusNormSq u < r + W := by
  simp [thinAnnulus]

/-- Every thin spherical annulus is contained in `annulusBox d H`. -/
theorem thinAnnulus_subset_annulusBox (d H : ℕ) (r W : ℝ) :
    thinAnnulus d H r W ⊆ annulusBox d H :=
  Finset.filter_subset _ _

/-- Cardinality upper bound `#(thinAnnulus d H r W) ≤ H ^ d`. -/
theorem card_thinAnnulus_le (d H : ℕ) (r W : ℝ) : #(thinAnnulus d H r W) ≤ H ^ d := by
  calc
    #(thinAnnulus d H r W) ≤ #(annulusBox d H) :=
      Finset.card_le_card (thinAnnulus_subset_annulusBox d H r W)
    _ = H ^ d := card_annulusBox d H

/-- A spherical annulus of width `0` is empty. -/
@[scoped simp]
theorem thinAnnulus_zero_width (d H : ℕ) (r : ℝ) : thinAnnulus d H r 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_thinAnnulus] at hu
  linarith

/-- Whenever `W ≤ 0`, `thinAnnulus d H r W` is empty. -/
theorem thinAnnulus_eq_empty_of_nonpos (d H : ℕ) (r : ℝ) {W : ℝ} (hW : W ≤ 0) :
    thinAnnulus d H r W = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_thinAnnulus] at hu
  linarith

/-- Monotonicity of `thinAnnulus d H r W` in the width parameter `W`. -/
theorem thinAnnulus_mono_width (d H : ℕ) (r : ℝ) {W₁ W₂ : ℝ} (hW : W₁ ≤ W₂) :
    thinAnnulus d H r W₁ ⊆ thinAnnulus d H r W₂ := by
  intro u hu
  rw [mem_thinAnnulus] at hu ⊢
  refine ⟨hu.1, hu.2.1, ?_⟩
  linarith

/-- `thinAnnulus d H r W` is invariant under arbitrary coordinate permutations. -/
theorem perm_mem_thinAnnulus_iff {d H : ℕ} {r W : ℝ} (e : Equiv.Perm (Fin d))
    {u : Fin d → ℕ} :
    (u ∘ e) ∈ thinAnnulus d H r W ↔ u ∈ thinAnnulus d H r W := by
  rw [mem_thinAnnulus, mem_thinAnnulus]
  rw [perm_mem_annulusBox_iff e, annulusNormSq_comp_perm e]

/-- Non-overlapping half-open radius intervals `[r₁, r₁ + W₁)` and `[r₂, r₂ + W₂)` with
`r₁ + W₁ ≤ r₂` yield disjoint spherical annuli. -/
theorem thinAnnulus_disjoint_of_add_le (d H : ℕ) {r₁ W₁ r₂ W₂ : ℝ} (hle : r₁ + W₁ ≤ r₂) :
    Disjoint (thinAnnulus d H r₁ W₁) (thinAnnulus d H r₂ W₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_thinAnnulus] at hu₁ hu₂
  linarith

/-- Consecutive equal-width shifted annuli `k ↦ thinAnnulus d H (r₀ + k * W) W` are pairwise
disjoint for `0 ≤ W`. -/
theorem pairwiseDisjoint_thinAnnulus_shift (d H : ℕ) (r₀ : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    (Set.univ : Set ℕ).PairwiseDisjoint
      (fun k : ℕ ↦ thinAnnulus d H (r₀ + (k : ℝ) * W) W) := by
  intro i _ j _ hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hi1 : i + 1 ≤ j := Nat.succ_le_of_lt hlt
    have hi1_real : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hi1
    have hmul : ((i : ℝ) + 1) * W ≤ (j : ℝ) * W := mul_le_mul_of_nonneg_right hi1_real hW
    apply thinAnnulus_disjoint_of_add_le
    linarith
  · exact absurd rfl hij
  · have hj1 : j + 1 ≤ i := Nat.succ_le_of_lt hgt
    have hj1_real : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hj1
    have hmul : ((j : ℝ) + 1) * W ≤ (i : ℝ) * W := mul_le_mul_of_nonneg_right hj1_real hW
    exact (thinAnnulus_disjoint_of_add_le d H (by linarith)).symm

/-- Exact cardinality of a finite disjoint union of equal-width shifted spherical annuli. -/
theorem card_biUnion_thinAnnulus_shift (d H K : ℕ) (r₀ : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    #((Finset.range K).biUnion fun k ↦ thinAnnulus d H (r₀ + (k : ℝ) * W) W) =
      ∑ k ∈ Finset.range K, #(thinAnnulus d H (r₀ + (k : ℝ) * W) W) := by
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact pairwiseDisjoint_thinAnnulus_shift d H r₀ hW (Set.mem_univ i) (Set.mem_univ j) hij

/-- Ceiling bound `(⌈2 * q + 1 / 2⌉₊ : ℝ) ≤ 4 * q` valid for every real `q ≥ 1 / 2`. -/
private lemma nat_ceil_two_mul_add_half_le {q : ℝ} (hq : (1 : ℝ) / 2 ≤ q) :
    (Nat.ceil (2 * q + 1 / 2) : ℝ) ≤ 4 * q := by
  by_cases hcase : q ≤ (3 : ℝ) / 4
  · have hle_two_real : 2 * q + 1 / 2 ≤ ((2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hle_two_nat : Nat.ceil (2 * q + 1 / 2) ≤ 2 := Nat.ceil_le.mpr hle_two_real
    have hcast : (Nat.ceil (2 * q + 1 / 2) : ℝ) ≤ 2 := by exact_mod_cast hle_two_nat
    linarith
  · have hgt : (3 : ℝ) / 4 < q := lt_of_not_ge hcase
    have hpos : 0 ≤ 2 * q + 1 / 2 := by linarith
    have hlt_succ : (Nat.ceil (2 * q + 1 / 2) : ℝ) < (2 * q + 1 / 2) + 1 :=
      Nat.ceil_lt_add_one hpos
    linarith

/-- `centralShellBand d H` is covered by `K` shifted thin annuli of width `W > 0` starting at
`L₀ = max 0 (boxNormSqMean d H - √d * H ^ 2)` whenever `2 * √d * H ^ 2 < K * W`. -/
theorem centralShellBand_subset_biUnion_thinAnnulus (d H K : ℕ) (W : ℝ) (hW : 0 < W)
    (hcover : 2 * Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 < (K : ℝ) * W) :
    centralShellBand d H ⊆
      (Finset.range K).biUnion fun k ↦
        thinAnnulus d H
          (max 0 (boxNormSqMean d H - Real.sqrt (d : ℝ) * (H : ℝ) ^ 2) + (k : ℝ) * W) W := by
  let L₀ : ℝ := max 0 (boxNormSqMean d H - Real.sqrt (d : ℝ) * (H : ℝ) ^ 2)
  intro u hu
  have hu_box : u ∈ annulusBox d H := centralShellBand_subset_annulusBox d H hu
  have hu_low_mean : boxNormSqMean d H - Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 ≤ annulusNormSq u :=
    boxNormSqMean_sub_le_of_mem_centralShellBand hu
  have hu_high_mean : annulusNormSq u ≤ boxNormSqMean d H + Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 :=
    annulusNormSq_le_boxNormSqMean_add_of_mem_centralShellBand hu
  have hL_le_u : L₀ ≤ annulusNormSq u := max_le (annulusNormSq_nonneg u) hu_low_mean
  have hmean_le_L : boxNormSqMean d H - Real.sqrt (d : ℝ) * (H : ℝ) ^ 2 ≤ L₀ :=
    le_max_right 0 _
  have hu_lt_top : annulusNormSq u - L₀ < (K : ℝ) * W := by linarith
  let t : ℝ := (annulusNormSq u - L₀) / W
  have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hW)
  have ht_lt_K : t < (K : ℝ) := (div_lt_iff₀ hW).mpr hu_lt_top
  let k : ℕ := Nat.floor t
  have hk_lt : k < K := (Nat.floor_lt ht_nonneg).mpr ht_lt_K
  have hk_le_t : (k : ℝ) ≤ t := Nat.floor_le ht_nonneg
  have ht_lt_succ : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hlow_k : L₀ + (k : ℝ) * W ≤ annulusNormSq u := by
    have hmul : (k : ℝ) * W ≤ annulusNormSq u - L₀ := (le_div_iff₀ hW).mp hk_le_t
    linarith
  have hhigh_k : annulusNormSq u < (L₀ + (k : ℝ) * W) + W := by
    have hmul : annulusNormSq u - L₀ < ((k : ℝ) + 1) * W := (div_lt_iff₀ hW).mp ht_lt_succ
    linarith
  rw [Finset.mem_biUnion]
  refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
  rw [mem_thinAnnulus]
  exact ⟨hu_box, hlow_k, hhigh_k⟩

/-- Thin spherical annulus pigeonhole theorem: for `1 ≤ d`, `1 ≤ H`, and `0 < δ ≤ 2 * √d`, there
exists a nonnegative radius `0 ≤ r` whose thin spherical annulus of width `δ * H ^ 2` contains at
least `(3 / 16) * (δ / √d) * H ^ d` points of `annulusBox d H`. -/
theorem exists_thinAnnulus_card_ge {d H : ℕ} {δ : ℝ}
    (hd : 1 ≤ d) (hH : 1 ≤ H) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 2 * Real.sqrt (d : ℝ)) :
    ∃ r : ℝ, 0 ≤ r ∧
      ((3 : ℝ) / 16) * (δ / Real.sqrt (d : ℝ)) * (H : ℝ) ^ d ≤
        (#(thinAnnulus d H r (δ * (H : ℝ) ^ 2)) : ℝ) := by
  let s : ℝ := Real.sqrt (d : ℝ)
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos_real
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let W : ℝ := δ * (H : ℝ) ^ 2
  have hW_pos : 0 < W := by positivity
  let q : ℝ := s / δ
  have hq_ge : (1 : ℝ) / 2 ≤ q := by
    rw [le_div_iff₀ hδ_pos]
    linarith
  let K : ℕ := Nat.ceil (2 * q + 1 / 2)
  have hK_pos_arg : 0 < 2 * q + 1 / 2 := by linarith
  have hK_pos : 0 < K := Nat.ceil_pos.mpr hK_pos_arg
  have hK_le : (K : ℝ) ≤ 4 * q := nat_ceil_two_mul_add_half_le hq_ge
  have hK_ge : 2 * q + 1 / 2 ≤ (K : ℝ) := Nat.le_ceil (2 * q + 1 / 2)
  have hcover_ineq : 2 * s * (H : ℝ) ^ 2 < (K : ℝ) * W := by
    have hmul : (2 * q + 1 / 2) * W ≤ (K : ℝ) * W :=
      mul_le_mul_of_nonneg_right hK_ge (le_of_lt hW_pos)
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    have hexpand : (2 * q + 1 / 2) * W = 2 * s * (H : ℝ) ^ 2 + W / 2 := by
      dsimp only [q, W]
      field_simp
    linarith
  let L₀ : ℝ := max 0 (boxNormSqMean d H - s * (H : ℝ) ^ 2)
  have hL_nonneg : 0 ≤ L₀ := le_max_left 0 _
  have hsub := centralShellBand_subset_biUnion_thinAnnulus d H K W hW_pos hcover_ineq
  have hcard_cover_nat :
      #(centralShellBand d H) ≤
        ∑ k ∈ Finset.range K, #(thinAnnulus d H (L₀ + (k : ℝ) * W) W) := by
    calc
      #(centralShellBand d H) ≤
          #((Finset.range K).biUnion fun k ↦ thinAnnulus d H (L₀ + (k : ℝ) * W) W) :=
        Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range K, #(thinAnnulus d H (L₀ + (k : ℝ) * W) W) :=
        Finset.card_biUnion_le
  have hrange_nonempty : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ :=
    Finset.exists_max_image (Finset.range K)
      (fun k : ℕ ↦ #(thinAnnulus d H (L₀ + (k : ℝ) * W) W)) hrange_nonempty
  let M : ℕ := #(thinAnnulus d H (L₀ + (k₀ : ℝ) * W) W)
  have hsum_le_nat :
      ∑ k ∈ Finset.range K, #(thinAnnulus d H (L₀ + (k : ℝ) * W) W) ≤ K * M := by
    calc
      ∑ k ∈ Finset.range K, #(thinAnnulus d H (L₀ + (k : ℝ) * W) W) ≤
          ∑ _k ∈ Finset.range K, M := Finset.sum_le_sum fun k hk ↦ hk₀_max k hk
      _ = K * M := by simp
  have hband_le_KM : (#(centralShellBand d H) : ℝ) ≤ (K : ℝ) * (M : ℝ) := by
    exact_mod_cast le_trans hcard_cover_nat hsum_le_nat
  have hband_ge : ((3 : ℝ) / 4) * (H : ℝ) ^ d ≤ (#(centralShellBand d H) : ℝ) :=
    card_centralShellBand_ge hd hH
  have hM_nonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hKM_le : (K : ℝ) * (M : ℝ) ≤ (4 * q) * (M : ℝ) :=
    mul_le_mul_of_nonneg_right hK_le hM_nonneg
  have hmain_chain : ((3 : ℝ) / 4) * (H : ℝ) ^ d ≤ (4 * q) * (M : ℝ) :=
    le_trans hband_ge (le_trans hband_le_KM hKM_le)
  have hscale_pos : 0 ≤ δ / (4 * s) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmain_chain hscale_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
  have hlhs_simp :
      (δ / (4 * s)) * (((3 : ℝ) / 4) * (H : ℝ) ^ d) =
        ((3 : ℝ) / 16) * (δ / s) * (H : ℝ) ^ d := by
    ring
  have hrhs_simp : (δ / (4 * s)) * ((4 * q) * (M : ℝ)) = (M : ℝ) := by
    dsimp only [q]
    field_simp
  rw [hlhs_simp, hrhs_simp] at hscaled
  refine ⟨L₀ + (k₀ : ℝ) * W, ?_, hscaled⟩
  have hk₀_nonneg : 0 ≤ (k₀ : ℝ) * W := mul_nonneg (Nat.cast_nonneg k₀) (le_of_lt hW_pos)
  linarith

/-- Under the hypotheses of `exists_thinAnnulus_card_ge`, there exists a nonnegative radius `0 ≤ r`
for which `thinAnnulus d H r (δ * H ^ 2)` is nonempty. -/
theorem exists_thinAnnulus_nonempty {d H : ℕ} {δ : ℝ}
    (hd : 1 ≤ d) (hH : 1 ≤ H) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 2 * Real.sqrt (d : ℝ)) :
    ∃ r : ℝ, 0 ≤ r ∧ (thinAnnulus d H r (δ * (H : ℝ) ^ 2)).Nonempty := by
  obtain ⟨r, hr_nonneg, hcard⟩ := exists_thinAnnulus_card_ge hd hH hδ_pos hδ_le
  refine ⟨r, hr_nonneg, ?_⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlhs_pos : 0 < ((3 : ℝ) / 16) * (δ / Real.sqrt (d : ℝ)) * (H : ℝ) ^ d := by positivity
  linarith

/-! ### 7. Parallelogram identity, midpoint chord bounds, and unit-width sphere rigidity -/

/-- Discrete parallelogram midpoint identity: if `u₁ + u₃ = 2 • u₂` coordinatewise, then
`annulusNormSq u₁ + annulusNormSq u₃ - 2 * annulusNormSq u₂ = 2 * ∑ j, (u₁ j - u₂ j) ^ 2`. -/
theorem annulusNormSq_add_sub_two_mul_of_midpoint {d : ℕ} {u₁ u₂ u₃ : Fin d → ℕ}
    (hmid : ∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j) :
    annulusNormSq u₁ + annulusNormSq u₃ - 2 * annulusNormSq u₂ =
      2 * ∑ j : Fin d, ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 := by
  rw [annulusNormSq_def, annulusNormSq_def, annulusNormSq_def]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (u₁ j : ℝ) + (u₃ j : ℝ) = 2 * (u₂ j : ℝ) := by exact_mod_cast hmid j
  have hu₃ : (u₃ j : ℝ) = 2 * (u₂ j : ℝ) - (u₁ j : ℝ) := by linarith
  rw [hu₃]
  ring

/-- Symmetry of the two half-chord squared distances around a coordinatewise midpoint `u₂`. -/
theorem sum_sq_sub_midpoint_symm {d : ℕ} {u₁ u₂ u₃ : Fin d → ℕ}
    (hmid : ∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j) :
    ∑ j : Fin d, ((u₃ j : ℝ) - (u₂ j : ℝ)) ^ 2 =
      ∑ j : Fin d, ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (u₁ j : ℝ) + (u₃ j : ℝ) = 2 * (u₂ j : ℝ) := by exact_mod_cast hmid j
  have hu₃ : (u₃ j : ℝ) - (u₂ j : ℝ) = -((u₁ j : ℝ) - (u₂ j : ℝ)) := by linarith
  rw [hu₃]
  ring

/-- Thin-annulus midpoint chord bound: any three-term arithmetic progression `u₁, u₂, u₃` inside
`thinAnnulus d H r W` satisfies `∑ j, ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 < W`. -/
theorem thinAnnulus_midpoint_chord_lt {d H : ℕ} {r W : ℝ}
    {u₁ u₂ u₃ : Fin d → ℕ}
    (hu₁ : u₁ ∈ thinAnnulus d H r W)
    (hu₂ : u₂ ∈ thinAnnulus d H r W)
    (hu₃ : u₃ ∈ thinAnnulus d H r W)
    (hmid : ∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j) :
    ∑ j : Fin d, ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 < W := by
  have h₁_lt : annulusNormSq u₁ < r + W := (mem_thinAnnulus.mp hu₁).2.2
  have h₂_ge : r ≤ annulusNormSq u₂ := (mem_thinAnnulus.mp hu₂).2.1
  have h₃_lt : annulusNormSq u₃ < r + W := (mem_thinAnnulus.mp hu₃).2.2
  have hpara := annulusNormSq_add_sub_two_mul_of_midpoint hmid
  linarith

/-- Coordinatewise step bound: for any three-term arithmetic progression `u₁, u₂, u₃` inside
`thinAnnulus d H r W`, every coordinate step satisfies `((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 < W`. -/
theorem thinAnnulus_midpoint_coord_sq_lt {d H : ℕ} {r W : ℝ}
    {u₁ u₂ u₃ : Fin d → ℕ}
    (hu₁ : u₁ ∈ thinAnnulus d H r W)
    (hu₂ : u₂ ∈ thinAnnulus d H r W)
    (hu₃ : u₃ ∈ thinAnnulus d H r W)
    (hmid : ∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j)
    (j : Fin d) :
    ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 < W := by
  have hsum_lt : ∑ i : Fin d, ((u₁ i : ℝ) - (u₂ i : ℝ)) ^ 2 < W :=
    thinAnnulus_midpoint_chord_lt hu₁ hu₂ hu₃ hmid
  have hj_le : ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 ≤ ∑ i : Fin d, ((u₁ i : ℝ) - (u₂ i : ℝ)) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ((u₁ i : ℝ) - (u₂ i : ℝ))) (Finset.mem_univ j)
  exact lt_of_le_of_lt hj_le hsum_lt

/-- Behrend unit-width sphere rigidity: whenever `W ≤ 1`, every three-term arithmetic progression
in `thinAnnulus d H r W` is trivial (`u₁ = u₂` and `u₃ = u₂`). -/
theorem thinAnnulus_three_ap_trivial_of_width_le_one {d H : ℕ} {r W : ℝ}
    (hW : W ≤ 1)
    {u₁ u₂ u₃ : Fin d → ℕ}
    (hu₁ : u₁ ∈ thinAnnulus d H r W)
    (hu₂ : u₂ ∈ thinAnnulus d H r W)
    (hu₃ : u₃ ∈ thinAnnulus d H r W)
    (hmid : ∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j) :
    u₁ = u₂ ∧ u₃ = u₂ := by
  have heq₁₂ : ∀ j : Fin d, u₁ j = u₂ j := by
    intro j
    have hcoord_lt : ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 < 1 :=
      lt_of_lt_of_le (thinAnnulus_midpoint_coord_sq_lt hu₁ hu₂ hu₃ hmid j) hW
    have hint_cast : (((u₁ j : ℤ) - (u₂ j : ℤ)) ^ 2 : ℝ) < (1 : ℝ) := by
      simpa using hcoord_lt
    have hint_lt : ((u₁ j : ℤ) - (u₂ j : ℤ)) ^ 2 < 1 := by exact_mod_cast hint_cast
    have hsub_zero : (u₁ j : ℤ) - (u₂ j : ℤ) = 0 := by nlinarith
    omega
  refine ⟨funext heq₁₂, funext fun j ↦ ?_⟩
  have hj := hmid j
  have hj₁₂ := heq₁₂ j
  omega

/-! ### 8. Concrete evaluations, producer witnesses, and thick-annulus three-term progression -/

/-- Two-dimensional pair membership criterion for `annulusBox 2 H`. -/
private lemma vec_two_mem_annulusBox {H a b : ℕ} (ha : a < H) (hb : b < H) :
    (![a, b] : Fin 2 → ℕ) ∈ annulusBox 2 H := by
  rw [mem_annulusBox, Fin.forall_fin_two]
  exact ⟨ha, hb⟩

/-- Two-dimensional pair membership criterion for `thinAnnulus 2 H r W`. -/
private lemma vec_two_mem_thinAnnulus {H a b : ℕ} {r W : ℝ}
    (ha : a < H) (hb : b < H)
    (hlow : r ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2)
    (hhigh : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 < r + W) :
    (![a, b] : Fin 2 → ℕ) ∈ thinAnnulus 2 H r W := by
  rw [mem_thinAnnulus]
  have hnorm : annulusNormSq (![a, b] : Fin 2 → ℕ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [annulusNormSq_def, Fin.sum_univ_two]
    simp
  rw [hnorm]
  exact ⟨vec_two_mem_annulusBox ha hb, hlow, hhigh⟩

/-- Concrete witness: the origin `(0 : Fin 2 → ℕ)` lies in `annulusBox 2 3`. -/
theorem zero_mem_annulusBox_two_three : (0 : Fin 2 → ℕ) ∈ annulusBox 2 3 :=
  zero_mem_annulusBox 2 (by decide)

/-- Concrete witness: the vector `![1, 2]` lies in `annulusBox 2 3`. -/
theorem vec_one_two_mem_annulusBox_two_three : (![1, 2] : Fin 2 → ℕ) ∈ annulusBox 2 3 :=
  vec_two_mem_annulusBox (by decide) (by decide)

/-- Concrete cardinality evaluation `#(annulusBox 2 3) = 9`. -/
theorem card_annulusBox_two_three : #(annulusBox 2 3) = 9 := by
  rw [card_annulusBox]
  norm_num

/-- Concrete norm evaluation `annulusNormSq ![1, 2] = 5`. -/
theorem annulusNormSq_vec_one_two : annulusNormSq (![1, 2] : Fin 2 → ℕ) = 5 := by
  rw [annulusNormSq_def, Fin.sum_univ_two]
  norm_num

/-- Concrete norm evaluation `annulusNormSq ![2, 1] = 5`. -/
theorem annulusNormSq_vec_two_one : annulusNormSq (![2, 1] : Fin 2 → ℕ) = 5 := by
  rw [annulusNormSq_def, Fin.sum_univ_two]
  norm_num

/-- Concrete evaluation `coordSqMean 2 = 1 / 2`. -/
theorem coordSqMean_two : coordSqMean 2 = 1 / 2 := by
  rw [coordSqMean_eq_closed_form (by decide)]
  norm_num

/-- Concrete evaluation `coordSqMean 3 = 5 / 3`. -/
theorem coordSqMean_three : coordSqMean 3 = 5 / 3 := by
  rw [coordSqMean_eq_closed_form (by decide)]
  norm_num

/-- Concrete evaluation `boxNormSqMean 2 2 = 1`. -/
theorem boxNormSqMean_two_two : boxNormSqMean 2 2 = 1 := by
  rw [boxNormSqMean_def, coordSqMean_two]
  norm_num

/-- Concrete evaluation `boxNormSqMean 2 3 = 10 / 3`. -/
theorem boxNormSqMean_two_three : boxNormSqMean 2 3 = 10 / 3 := by
  rw [boxNormSqMean_def, coordSqMean_three]
  norm_num

/-- Concrete witness: the origin `(0 : Fin 2 → ℕ)` belongs to `centralShellBand 2 2`. -/
theorem zero_mem_centralShellBand_two_two : (0 : Fin 2 → ℕ) ∈ centralShellBand 2 2 := by
  rw [mem_centralShellBand]
  refine ⟨zero_mem_annulusBox 2 (by decide), ?_⟩
  rw [annulusNormSq_zero, boxNormSqMean_two_two]
  push_cast
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlhs : |(0 : ℝ) - 1| = 1 := by norm_num
  rw [hlhs]
  nlinarith

/-- Concrete witness: `![1, 1]` belongs to `centralShellBand 2 3`. -/
theorem vec_one_one_mem_centralShellBand_two_three :
    (![1, 1] : Fin 2 → ℕ) ∈ centralShellBand 2 3 := by
  rw [mem_centralShellBand]
  refine ⟨vec_two_mem_annulusBox (by decide) (by decide), ?_⟩
  have hnorm : annulusNormSq (![1, 1] : Fin 2 → ℕ) = 2 := by
    rw [annulusNormSq_def, Fin.sum_univ_two]
    norm_num
  rw [hnorm, boxNormSqMean_two_three]
  push_cast
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlhs : |(2 : ℝ) - 10 / 3| = 4 / 3 := by norm_num
  rw [hlhs]
  nlinarith

/-- Concrete cardinality evaluation `#(centralShellBand 2 2) = 4`: every point of `annulusBox 2 2`
lies in `centralShellBand 2 2`. -/
theorem card_centralShellBand_two_two : #(centralShellBand 2 2) = 4 := by
  have heq : centralShellBand 2 2 = annulusBox 2 2 := by
    apply Finset.Subset.antisymm (centralShellBand_subset_annulusBox 2 2)
    intro u hu
    rw [mem_centralShellBand]
    refine ⟨hu, ?_⟩
    have hu_le : annulusNormSq u ≤ 2 := by
      have hbound := annulusNormSq_le_of_mem_annulusBox (by decide) hu
      norm_num at hbound
      exact hbound
    have hu_nonneg : 0 ≤ annulusNormSq u := annulusNormSq_nonneg u
    rw [boxNormSqMean_two_two]
    push_cast
    have habs : |annulusNormSq u - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  rw [heq, card_annulusBox]
  norm_num

/-- Concrete producer witness: `![0, 1] ∈ thinAnnulus 2 3 1 5`. -/
theorem vec_zero_one_mem_thinAnnulus_two_three : (![0, 1] : Fin 2 → ℕ) ∈ thinAnnulus 2 3 1 5 :=
  vec_two_mem_thinAnnulus (by decide) (by decide) (by norm_num) (by norm_num)

/-- Concrete producer witness: `![1, 1] ∈ thinAnnulus 2 3 1 5`. -/
theorem vec_one_one_mem_thinAnnulus_two_three : (![1, 1] : Fin 2 → ℕ) ∈ thinAnnulus 2 3 1 5 :=
  vec_two_mem_thinAnnulus (by decide) (by decide) (by norm_num) (by norm_num)

/-- Concrete producer witness: `![2, 1] ∈ thinAnnulus 2 3 1 5`. -/
theorem vec_two_one_mem_thinAnnulus_two_three : (![2, 1] : Fin 2 → ℕ) ∈ thinAnnulus 2 3 1 5 :=
  vec_two_mem_thinAnnulus (by decide) (by decide) (by norm_num) (by norm_num)

/-- Sharpness of unit-width sphere rigidity: the thick spherical annulus `thinAnnulus 2 3 1 5` of
width `W = 5 > 1` contains the nontrivial three-term arithmetic progression
`![0, 1], ![1, 1], ![2, 1]` prior to alteration. -/
theorem exists_nontrivial_three_ap_in_thick_annulus :
    ∃ u₁ u₂ u₃ : Fin 2 → ℕ,
      u₁ ∈ thinAnnulus 2 3 1 5 ∧
      u₂ ∈ thinAnnulus 2 3 1 5 ∧
      u₃ ∈ thinAnnulus 2 3 1 5 ∧
      u₁ ≠ u₂ ∧
      (∀ j : Fin 2, u₁ j + u₃ j = 2 * u₂ j) := by
  refine ⟨![0, 1], ![1, 1], ![2, 1],
    vec_zero_one_mem_thinAnnulus_two_three,
    vec_one_one_mem_thinAnnulus_two_three,
    vec_two_one_mem_thinAnnulus_two_three, ?_, ?_⟩
  · intro h_eq
    have h0 : (![0, 1] : Fin 2 → ℕ) 0 = (![1, 1] : Fin 2 → ℕ) 0 := congrArg (fun f ↦ f 0) h_eq
    norm_num at h0
  · rw [Fin.forall_fin_two]
    decide

end Additive.ConvexShell.AnnulusConcentration

end
