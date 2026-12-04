module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Convexity of Spheres, Behrend's Construction, and Skew Corner-Free Lifts

This module develops the algebraic and convex-geometric foundations underlying Behrend's sphere
construction of dense sets without three-term arithmetic progressions and the Ajtai–Szemerédi
skew lift to two-dimensional corner-free sets, proved under standard Lean axioms.

1. **Weighted quadratic forms and midpoint defect**: defines `intWeightedQuad` and
   `natWeightedQuad`, proves `two_mul_intWeightedQuad_add_sub_add` and
   `intWeightedQuad_midpoint_defect`, deduces that positive-definite spheres and
   `weightedBoxSphere` (generalizing `Behrend.sphere`) satisfy `ThreeAPFree`, and proves the
   pigeonhole bound `exists_large_weightedBoxSphere`.
2. **Higher even-power Fermat spheres**: defines `natEvenPowerSum`, proves strict midpoint
   convexity of `t ↦ t ^ (2 * m)` (`m ≥ 1`) over `ℤ` and `ℝ` with equality characterization, and
   deduces that Fermat spheres of degree `2 * m` are `ThreeAPFree`.
3. **Ajtai–Szemerédi skew corner-free construction**: defines `IsCornerFree2D`, `skewCornerSet`,
   and `skewCornerLift`, proves `isCornerFree2D_of_threeAPFree` over arbitrary additive
   commutative groups, establishes the `#A * N` injection into `Finset.range (3 * N)` squares,
   and combines it with `Behrend.roth_lower_bound` on `Finset.range M ×ˢ Finset.range M`.
4. **Classical witnesses and sharpness obstructions**: evaluates `Behrend.sphere 2 6 25`,
   `weightedBoxSphere ![4, 4] ![1, 2] 9`, and the quartic sphere at radius `17`, and proves
   sharpness obstructions for `ℓ¹` spheres, `ℓ^∞` spheres, zero-weight quadratic level sets,
   degree-zero/cubic Fermat loci, and non-`ThreeAPFree` skew lifts.

## Main declarations

* Weighted quadratic forms and spheres: `intWeightedQuad`, `intWeightedQuad_def`,
  `intWeightedQuad_add_add_intWeightedQuad_sub`, `two_mul_intWeightedQuad_add_sub_add`,
  `intWeightedQuad_sub_eq_four_mul_of_midpoint`, `intWeightedQuad_midpoint_defect`,
  `intWeightedQuad_midpoint_defect_add`, `threeAPFree_setOf_intWeightedQuad_eq`,
  `natWeightedQuad`, `natWeightedQuad_def`, `weightedBoxSphere`, `weightedBoxSphere_def`,
  `weightedBoxSphere_const_one`, `threeAPFree_weightedBoxSphere`,
  `natWeightedQuad_le_of_mem_piFinset`, `exists_large_weightedBoxSphere`.
* Higher even-power Fermat spheres: `natEvenPowerSum`, `natEvenPowerSum_def`,
  `int_add_pow_two_mul_le`, `int_add_pow_two_mul_eq_iff`, `real_add_pow_two_mul_le`,
  `real_add_pow_two_mul_eq_iff`, `threeAPFree_setOf_int_evenPower_eq_int`,
  `threeAPFree_setOf_int_evenPower_eq`, `threeAPFree_setOf_natEvenPowerSum_eq`.
* Skew corner-free lifts: `IsCornerFree2D`, `isCornerFree2D_def`, `skewCornerSet`,
  `skewCornerSet_def`, `isCornerFree2D_of_threeAPFree`, `skewCornerLift`, `skewCornerLift_def`,
  `isCornerFree2D_skewCornerLift`, `card_mul_le_card_skewCornerLift_range`,
  `exists_cornerFree2D_subset_range_of_threeAPFree`,
  `exists_behrend_cornerFree2D_range_explicit`, `exists_behrend_cornerFree2D_range`.
* Witnesses and sharpness: `behrend_sphere_two_six_twentyFive`,
  `card_behrend_sphere_two_six_twentyFive`, `weightedBoxSphere_four_one_two_nine`,
  `card_weightedBoxSphere_four_one_two_nine`, `setOf_natEvenPowerSum_two_seventeen`,
  `not_threeAPFree_l1BoxSphere`, `not_threeAPFree_linfBoxSphere`,
  `not_threeAPFree_weightedBoxSphere_deg`, `not_threeAPFree_setOf_intWeightedQuad_deg`,
  `not_threeAPFree_setOf_natEvenPowerSum_zero`, `not_threeAPFree_setOf_int_cube_zero`,
  `not_isCornerFree2D_unitCorner`, `not_isCornerFree2D_skewCornerSet_threeAP`,
  `not_isCornerFree2D_skewCornerLift_threeAP`.

## References

* F. A. Behrend, *Proc. Nat. Acad. Sci. U.S.A.* **32** (1946), 331–332.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006, §10.2.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.ConvexSphere

/-! ### 1. Weighted Quadratic Forms, Midpoint Defect, and Weighted Box Spheres -/

section WeightedQuadraticForms

/-- Diagonal integer-weighted quadratic form `∑ i, w i * x i ^ 2` on `Fin n → ℤ`. -/
def intWeightedQuad {n : ℕ} (w : Fin n → ℤ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, w i * x i ^ 2

/-- Definitional unfolding of `intWeightedQuad`. -/
theorem intWeightedQuad_def {n : ℕ} (w : Fin n → ℤ) (x : Fin n → ℤ) :
    intWeightedQuad w x = ∑ i, w i * x i ^ 2 := rfl

@[simp] theorem intWeightedQuad_zero_right {n : ℕ} (w : Fin n → ℤ) :
    intWeightedQuad w 0 = 0 := by simp [intWeightedQuad]

@[simp] theorem intWeightedQuad_zero_left {n : ℕ} (x : Fin n → ℤ) :
    intWeightedQuad 0 x = 0 := by simp [intWeightedQuad]

@[simp] theorem intWeightedQuad_fin_zero (w x : Fin 0 → ℤ) :
    intWeightedQuad w x = 0 := by simp [intWeightedQuad]

/-- Sign-reversal invariance `Q_w(-x) = Q_w(x)` of `intWeightedQuad`. -/
@[simp] theorem intWeightedQuad_neg {n : ℕ} (w x : Fin n → ℤ) :
    intWeightedQuad w (-x) = intWeightedQuad w x := by simp [intWeightedQuad]

/-- Evaluation of `intWeightedQuad` on a coordinate basis multiple `Pi.single i c`. -/
@[simp] theorem intWeightedQuad_single {n : ℕ} (w : Fin n → ℤ) (i : Fin n) (c : ℤ) :
    intWeightedQuad w (Pi.single i c) = w i * c ^ 2 := by
  rw [intWeightedQuad_def, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [hj]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Quadratic homogeneity `Q_w(c • x) = c ^ 2 * Q_w(x)` on `Fin n → ℤ`. -/
theorem intWeightedQuad_smul {n : ℕ} (w : Fin n → ℤ) (c : ℤ) (x : Fin n → ℤ) :
    intWeightedQuad w (c • x) = c ^ 2 * intWeightedQuad w x := by
  rw [intWeightedQuad_def, intWeightedQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Simultaneous coordinate-permutation invariance of `intWeightedQuad`. -/
theorem intWeightedQuad_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (w x : Fin n → ℤ) :
    intWeightedQuad (w ∘ σ) (x ∘ σ) = intWeightedQuad w x :=
  Equiv.sum_comp σ (fun i ↦ w i * x i ^ 2)

/-- Coordinate-permutation invariance of uniformly weighted integer quadratic forms. -/
theorem intWeightedQuad_const_comp_perm {n : ℕ} (c : ℤ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℤ) :
    intWeightedQuad (fun _ ↦ c) (x ∘ σ) = intWeightedQuad (fun _ ↦ c) x :=
  intWeightedQuad_comp_perm σ (fun _ ↦ c) x

/-- Nonnegativity of `intWeightedQuad` under nonnegative weights `0 ≤ w i`. -/
theorem intWeightedQuad_nonneg {n : ℕ} {w : Fin n → ℤ} (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℤ) :
    0 ≤ intWeightedQuad w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (x i))

/-- Positive-definiteness of `intWeightedQuad` when every weight satisfies `0 < w i`:
the quadratic form vanishes if and only if `x = 0`. -/
theorem intWeightedQuad_eq_zero_iff {n : ℕ} {w : Fin n → ℤ} (hw : ∀ i, 0 < w i)
    (x : Fin n → ℤ) : intWeightedQuad w x = 0 ↔ x = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hx ↦ ?_⟩
  · rw [intWeightedQuad_def] at hzero
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * x i ^ 2 :=
      fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg (x i))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hzero
    ext i
    rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hwi | hxi
    · exact False.elim ((hw i).ne' hwi)
    · by_contra hne
      exact (sq_pos_of_ne_zero hne).ne' hxi
  · rw [hx, intWeightedQuad_zero_right]

/-- Strict positivity of `intWeightedQuad` at nonzero integer vectors when `0 < w i`. -/
theorem intWeightedQuad_pos_of_ne_zero {n : ℕ} {w : Fin n → ℤ} (hw : ∀ i, 0 < w i)
    {x : Fin n → ℤ} (hx : x ≠ 0) : 0 < intWeightedQuad w x := by
  refine lt_of_le_of_ne (intWeightedQuad_nonneg (fun i ↦ (hw i).le) x) ?_
  exact fun hzero ↦ hx ((intWeightedQuad_eq_zero_iff hw x).mp hzero.symm)

/-- Symmetric parallelogram law `Q_w(x + z) + Q_w(x - z) = 2 * Q_w(x) + 2 * Q_w(z)`. -/
theorem intWeightedQuad_add_add_intWeightedQuad_sub {n : ℕ} (w x z : Fin n → ℤ) :
    intWeightedQuad w (x + z) + intWeightedQuad w (x - z) =
      2 * intWeightedQuad w x + 2 * intWeightedQuad w z := by
  simp only [intWeightedQuad_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Exact algebraic parallelogram identity:
`2 * Q_w(x) + 2 * Q_w(z) - Q_w(x + z) = Q_w(x - z)`. -/
theorem two_mul_intWeightedQuad_add_sub_add {n : ℕ} (w x z : Fin n → ℤ) :
    2 * intWeightedQuad w x + 2 * intWeightedQuad w z - intWeightedQuad w (x + z) =
      intWeightedQuad w (x - z) := by
  linarith [intWeightedQuad_add_add_intWeightedQuad_sub w x z]

/-- Whenever `x + z = 2 • y` in `Fin n → ℤ`, `Q_w(x - z) = 4 * Q_w(x - y)`. -/
theorem intWeightedQuad_sub_eq_four_mul_of_midpoint {n : ℕ} (w : Fin n → ℤ)
    {x y z : Fin n → ℤ} (hmid : x + z = 2 • y) :
    intWeightedQuad w (x - z) = 4 * intWeightedQuad w (x - y) := by
  have hsub : x - z = (2 : ℤ) • (x - y) := by
    ext i
    have hi : x i + z i = (2 • y) i := congr_fun hmid i
    simp only [Pi.sub_apply, Pi.smul_apply, two_smul, smul_eq_mul] at hi ⊢
    linarith
  rw [hsub, intWeightedQuad_smul]
  ring

/-- Exact three-term progression midpoint defect identity for `intWeightedQuad`:
whenever `x + z = 2 • y` in `Fin n → ℤ`, both
`Q_w(x) + Q_w(z) - 2 * Q_w(y) = 2 * Q_w(x - y)` and `Q_w(x - z) = 4 * Q_w(x - y)` hold. -/
theorem intWeightedQuad_midpoint_defect {n : ℕ} (w : Fin n → ℤ)
    {x y z : Fin n → ℤ} (hmid : x + z = 2 • y) :
    intWeightedQuad w x + intWeightedQuad w z - 2 * intWeightedQuad w y =
        2 * intWeightedQuad w (x - y) ∧
      intWeightedQuad w (x - z) = 4 * intWeightedQuad w (x - y) := by
  have hfour := intWeightedQuad_sub_eq_four_mul_of_midpoint w hmid
  have hsum : intWeightedQuad w (x + z) = 4 * intWeightedQuad w y := by
    rw [hmid, two_smul, ← two_smul ℤ y, intWeightedQuad_smul]
    ring
  have hpar := two_mul_intWeightedQuad_add_sub_add w x z
  exact ⟨by linarith, hfour⟩

/-- Additive-doubling form `x + z = y + y` of the midpoint defect identity. -/
theorem intWeightedQuad_midpoint_defect_add {n : ℕ} (w : Fin n → ℤ)
    {x y z : Fin n → ℤ} (hmid : x + z = y + y) :
    intWeightedQuad w x + intWeightedQuad w z - 2 * intWeightedQuad w y =
      2 * intWeightedQuad w (x - y) := by
  have hsmul : x + z = 2 • y := by rwa [two_smul]
  exact (intWeightedQuad_midpoint_defect w hsmul).1

/-- Strict convexity of positive-definite integer quadratic spheres: for `∀ i, 0 < w i` and
any `R : ℤ`, `{x | intWeightedQuad w x = R}` is `ThreeAPFree`. -/
theorem threeAPFree_setOf_intWeightedQuad_eq {n : ℕ} {w : Fin n → ℤ}
    (hw : ∀ i : Fin n, 0 < w i) (R : ℤ) :
    ThreeAPFree {x : Fin n → ℤ | intWeightedQuad w x = R} := by
  intro x hx y hy z hz hxz
  have hdef := intWeightedQuad_midpoint_defect_add w hxz
  rw [Set.mem_ofPred] at hx hy hz
  have hzero : intWeightedQuad w (x - y) = 0 := by linarith
  exact sub_eq_zero.mp ((intWeightedQuad_eq_zero_iff hw (x - y)).mp hzero)

/-- Diagonal natural-weighted quadratic form `∑ i, w i * x i ^ 2` on `Fin n → ℕ`. -/
def natWeightedQuad {n : ℕ} (w : Fin n → ℕ) (x : Fin n → ℕ) : ℕ :=
  ∑ i, w i * x i ^ 2

/-- Definitional unfolding of `natWeightedQuad`. -/
theorem natWeightedQuad_def {n : ℕ} (w : Fin n → ℕ) (x : Fin n → ℕ) :
    natWeightedQuad w x = ∑ i, w i * x i ^ 2 := rfl

@[simp] theorem natWeightedQuad_zero_right {n : ℕ} (w : Fin n → ℕ) :
    natWeightedQuad w 0 = 0 := by simp [natWeightedQuad]

@[simp] theorem natWeightedQuad_zero_left {n : ℕ} (x : Fin n → ℕ) :
    natWeightedQuad 0 x = 0 := by simp [natWeightedQuad]

@[simp] theorem natWeightedQuad_fin_zero (w x : Fin 0 → ℕ) :
    natWeightedQuad w x = 0 := by simp [natWeightedQuad]

/-- Evaluation of `natWeightedQuad` on a coordinate basis multiple `Pi.single i c`. -/
@[simp] theorem natWeightedQuad_single {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (c : ℕ) :
    natWeightedQuad w (Pi.single i c) = w i * c ^ 2 := by
  rw [natWeightedQuad_def, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [hj]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Integer cast compatibility between `natWeightedQuad` and `intWeightedQuad`. -/
theorem intCast_natWeightedQuad {n : ℕ} (w x : Fin n → ℕ) :
    (natWeightedQuad w x : ℤ) =
      intWeightedQuad (fun i ↦ (w i : ℤ)) (fun i ↦ (x i : ℤ)) := by
  simp [natWeightedQuad_def, intWeightedQuad_def]

/-- Simultaneous coordinate-permutation invariance of `natWeightedQuad`. -/
theorem natWeightedQuad_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (w x : Fin n → ℕ) :
    natWeightedQuad (w ∘ σ) (x ∘ σ) = natWeightedQuad w x :=
  Equiv.sum_comp σ (fun i ↦ w i * x i ^ 2)

/-- Coordinate-permutation invariance of uniformly weighted natural quadratic forms. -/
theorem natWeightedQuad_const_comp_perm {n : ℕ} (c : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℕ) :
    natWeightedQuad (fun _ ↦ c) (x ∘ σ) = natWeightedQuad (fun _ ↦ c) x :=
  natWeightedQuad_comp_perm σ (fun _ ↦ c) x

/-- Under strictly positive weights `∀ i, 0 < w i`, `natWeightedQuad w x = 0 ↔ x = 0`. -/
theorem natWeightedQuad_eq_zero_iff {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (x : Fin n → ℕ) : natWeightedQuad w x = 0 ↔ x = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hx ↦ ?_⟩
  · have hw_int : ∀ i : Fin n, (0 : ℤ) < (w i : ℤ) := fun i ↦ Nat.cast_pos.mpr (hw i)
    have hint : intWeightedQuad (fun i ↦ (w i : ℤ)) (fun i ↦ (x i : ℤ)) = 0 := by
      rw [← intCast_natWeightedQuad]
      exact_mod_cast hzero
    have hx_int := (intWeightedQuad_eq_zero_iff hw_int (fun i ↦ (x i : ℤ))).mp hint
    ext i
    exact Nat.cast_injective (congr_fun hx_int i)
  · rw [hx, natWeightedQuad_zero_right]

/-- Every positive-definite natural quadratic sphere `{x : Fin n → ℕ | natWeightedQuad w x = R}`
is `ThreeAPFree`. -/
theorem threeAPFree_setOf_natWeightedQuad_eq {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, 0 < w i) (R : ℕ) :
    ThreeAPFree {x : Fin n → ℕ | natWeightedQuad w x = R} := by
  intro x hx y hy z hz hxz
  have hw_int : ∀ i : Fin n, (0 : ℤ) < (w i : ℤ) := fun i ↦ Nat.cast_pos.mpr (hw i)
  rw [Set.mem_ofPred] at hx hy hz
  have hxZ : (fun i ↦ (x i : ℤ)) ∈
      {u : Fin n → ℤ | intWeightedQuad (fun i ↦ (w i : ℤ)) u = (R : ℤ)} := by
    rw [Set.mem_ofPred, ← intCast_natWeightedQuad]
    exact_mod_cast hx
  have hyZ : (fun i ↦ (y i : ℤ)) ∈
      {u : Fin n → ℤ | intWeightedQuad (fun i ↦ (w i : ℤ)) u = (R : ℤ)} := by
    rw [Set.mem_ofPred, ← intCast_natWeightedQuad]
    exact_mod_cast hy
  have hzZ : (fun i ↦ (z i : ℤ)) ∈
      {u : Fin n → ℤ | intWeightedQuad (fun i ↦ (w i : ℤ)) u = (R : ℤ)} := by
    rw [Set.mem_ofPred, ← intCast_natWeightedQuad]
    exact_mod_cast hz
  have hxzZ : (fun i ↦ (x i : ℤ)) + (fun i ↦ (z i : ℤ)) =
      (fun i ↦ (y i : ℤ)) + (fun i ↦ (y i : ℤ)) := by
    ext i
    dsimp only [Pi.add_apply]
    exact_mod_cast congr_fun hxz i
  have heqZ := threeAPFree_setOf_intWeightedQuad_eq hw_int (R : ℤ) hxZ hyZ hzZ hxzZ
  ext i
  exact Nat.cast_injective (congr_fun heqZ i)

/-- Finite box weighted quadratic sphere in `∏ i, {0, ..., d i - 1}` at radius `R`. -/
def weightedBoxSphere {n : ℕ} (d : Fin n → ℕ) (w : Fin n → ℕ) (R : ℕ) :
    Finset (Fin n → ℕ) :=
  {x ∈ Fintype.piFinset (fun i ↦ Finset.range (d i)) | natWeightedQuad w x = R}

/-- Definitional unfolding of `weightedBoxSphere`. -/
theorem weightedBoxSphere_def {n : ℕ} (d : Fin n → ℕ) (w : Fin n → ℕ) (R : ℕ) :
    weightedBoxSphere d w R =
      {x ∈ Fintype.piFinset (fun i ↦ Finset.range (d i)) | natWeightedQuad w x = R} := rfl

/-- Membership characterization for `weightedBoxSphere`. -/
@[simp] theorem mem_weightedBoxSphere {n : ℕ} {d w : Fin n → ℕ} {R : ℕ} {x : Fin n → ℕ} :
    x ∈ weightedBoxSphere d w R ↔ (∀ i, x i < d i) ∧ natWeightedQuad w x = R := by
  simp [weightedBoxSphere]

/-- Inclusion of `weightedBoxSphere` in the ambient coordinate box. -/
theorem weightedBoxSphere_subset_piFinset {n : ℕ} (d w : Fin n → ℕ) (R : ℕ) :
    weightedBoxSphere d w R ⊆ Fintype.piFinset (fun i ↦ Finset.range (d i)) :=
  Finset.filter_subset _ _

/-- Uniform side lengths `d` and unit weights `1` recover `Behrend.sphere n d k`. -/
theorem weightedBoxSphere_const_one (n d k : ℕ) :
    weightedBoxSphere (fun _ : Fin n ↦ d) (fun _ : Fin n ↦ 1) k = Behrend.sphere n d k := by
  ext x
  simp [weightedBoxSphere, natWeightedQuad, Behrend.sphere, Behrend.box]

/-- Strict convexity of finite weighted box spheres: for positive weights `∀ i, 0 < w i`,
`weightedBoxSphere d w R` is `ThreeAPFree`. -/
theorem threeAPFree_weightedBoxSphere {n : ℕ} (d : Fin n → ℕ) {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, 0 < w i) (R : ℕ) :
    ThreeAPFree (weightedBoxSphere d w R : Set (Fin n → ℕ)) :=
  (threeAPFree_setOf_natWeightedQuad_eq hw R).mono fun _ hx ↦ (mem_weightedBoxSphere.mp hx).2

/-- Upper bound on `natWeightedQuad w x` across `∏ i, {0, ..., d i - 1}`. -/
theorem natWeightedQuad_le_of_mem_piFinset {n : ℕ} {d : Fin n → ℕ} (w : Fin n → ℕ)
    (_hd : ∀ i, 0 < d i) {x : Fin n → ℕ}
    (hx : x ∈ Fintype.piFinset (fun i ↦ Finset.range (d i))) :
    natWeightedQuad w x ≤ ∑ i, w i * (d i - 1) ^ 2 := by
  rw [natWeightedQuad_def, Fintype.mem_piFinset] at *
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Nat.mul_le_mul_left (w i)
    (Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (Finset.mem_range.mp (hx i))) 2)

/-- Pigeonhole fiber bound for `weightedBoxSphere`: for positive box dimensions `∀ i, 0 < d i`
and weights `w : Fin n → ℕ`, some radius `R ≤ ∑ i, w i * (d i - 1) ^ 2` achieves fiber size at
least `(∏ i, d i) / (∑ i, w i * (d i - 1) ^ 2 + 1)`. -/
theorem exists_large_weightedBoxSphere {n : ℕ} (d w : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ R ≤ ∑ i, w i * (d i - 1) ^ 2,
      (∏ i, (d i : ℝ)) / (((∑ i, w i * (d i - 1) ^ 2 : ℕ) : ℝ) + 1) ≤
        (#(weightedBoxSphere d w R) : ℝ) := by
  set M : ℕ := ∑ i, w i * (d i - 1) ^ 2
  set B : Finset (Fin n → ℕ) := Fintype.piFinset (fun i ↦ Finset.range (d i))
  have hmaps : ∀ x ∈ B, natWeightedQuad w x ∈ Finset.range (M + 1) := fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (natWeightedQuad_le_of_mem_piFinset w hd hx))
  have hcardB : (#B : ℝ) = ∏ i, (d i : ℝ) := by
    have hnat : #B = ∏ i, d i := by simp [B]
    rw [hnat, Nat.cast_prod]
  have hmul :
      #(Finset.range (M + 1)) • ((∏ i, (d i : ℝ)) / ((M : ℝ) + 1)) ≤ (#B : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add_one, hcardB]
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [mul_div_cancel₀ _ hpos.ne']
  obtain ⟨R, hR_mem, hR_card⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
      Finset.nonempty_range_add_one hmul
  exact ⟨R, Nat.lt_succ_iff.mp (Finset.mem_range.mp hR_mem), hR_card⟩

end WeightedQuadraticForms

/-! ### 2. Higher Even-Power Fermat Spheres and Strict Midpoint Convexity -/

section EvenPowerSpheres

/-- Sum of `2 * m`-th powers `∑ i, x i ^ (2 * m)` on `Fin n → ℕ`. -/
def natEvenPowerSum {n : ℕ} (m : ℕ) (x : Fin n → ℕ) : ℕ :=
  ∑ i, x i ^ (2 * m)

/-- Definitional unfolding of `natEvenPowerSum`. -/
theorem natEvenPowerSum_def {n : ℕ} (m : ℕ) (x : Fin n → ℕ) :
    natEvenPowerSum m x = ∑ i, x i ^ (2 * m) := rfl

@[simp] theorem natEvenPowerSum_zero_exp {n : ℕ} (x : Fin n → ℕ) :
    natEvenPowerSum 0 x = n := by simp [natEvenPowerSum]

@[simp] theorem natEvenPowerSum_fin_zero (m : ℕ) (x : Fin 0 → ℕ) :
    natEvenPowerSum m x = 0 := by simp [natEvenPowerSum]

/-- At positive degree `1 ≤ m`, `natEvenPowerSum m 0 = 0`. -/
@[simp] theorem natEvenPowerSum_zero_right {n m : ℕ} (hm : 1 ≤ m) :
    natEvenPowerSum m (0 : Fin n → ℕ) = 0 := by
  rw [natEvenPowerSum_def]
  have hne : 2 * m ≠ 0 := by omega
  simp [zero_pow hne]

/-- Evaluation of `natEvenPowerSum` on `Pi.single i c` for `1 ≤ m`. -/
@[simp] theorem natEvenPowerSum_single {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) (c : ℕ) :
    natEvenPowerSum m (Pi.single i c) = c ^ (2 * m) := by
  have hne : 2 * m ≠ 0 := by omega
  rw [natEvenPowerSum_def, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [hj, zero_pow hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Degree `m = 1` of `natEvenPowerSum` coincides with unweighted `natWeightedQuad`. -/
theorem natEvenPowerSum_one_eq_natWeightedQuad {n : ℕ} (x : Fin n → ℕ) :
    natEvenPowerSum 1 x = natWeightedQuad (fun _ ↦ 1) x := by
  simp [natEvenPowerSum, natWeightedQuad]

/-- Coordinate-permutation invariance of `natEvenPowerSum`. -/
theorem natEvenPowerSum_comp_perm {n : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℕ) :
    natEvenPowerSum m (x ∘ σ) = natEvenPowerSum m x :=
  Equiv.sum_comp σ (fun i ↦ x i ^ (2 * m))

private lemma even_pow_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : ℕ) (x : R) : 0 ≤ x ^ (2 * k) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg x) k

private lemma even_pow_pos_of_ne_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : ℕ) {x : R} (hx : x ≠ 0) : 0 < x ^ (2 * k) := by
  rw [pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hx) k

private lemma even_pow_mul_sq_sum_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : ℕ) (x y : R) :
    (x ^ (2 * k) + y ^ (2 * k)) * (x ^ 2 + y ^ 2) ≤
      2 * (x ^ (2 * k + 2) + y ^ (2 * k + 2)) := by
  have hprod : 0 ≤ (x ^ (2 * k) - y ^ (2 * k)) * (x ^ 2 - y ^ 2) := by
    rcases le_total (x ^ 2) (y ^ 2) with hle | hge
    · have hpow : (x ^ 2) ^ k ≤ (y ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg x) hle k
      rw [← pow_mul, ← pow_mul] at hpow
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpow) (sub_nonpos.mpr hle)
    · have hpow : (y ^ 2) ^ k ≤ (x ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg y) hge k
      rw [← pow_mul, ← pow_mul] at hpow
      exact mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hge)
  have hexp :
      2 * (x ^ (2 * k + 2) + y ^ (2 * k + 2)) -
          (x ^ (2 * k) + y ^ (2 * k)) * (x ^ 2 + y ^ 2) =
        (x ^ (2 * k) - y ^ (2 * k)) * (x ^ 2 - y ^ 2) := by
    rw [pow_add x (2 * k) 2, pow_add y (2 * k) 2]
    ring
  linarith

private lemma even_pow_step_upper {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m' : ℕ} (hm' : 1 ≤ m') (x y : R) :
    ((2 : R) ^ (2 * m' - 1) * (x ^ (2 * m') + y ^ (2 * m'))) * (2 * (x ^ 2 + y ^ 2)) ≤
      (2 : R) ^ (2 * (m' + 1) - 1) * (x ^ (2 * (m' + 1)) + y ^ (2 * (m' + 1))) := by
  have h2pow : (2 : R) ^ (2 * m') = (2 : R) ^ (2 * m' - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h2next : (2 : R) ^ (2 * (m' + 1) - 1) = (2 : R) ^ (2 * m') * 2 := by
    rw [(by omega : 2 * (m' + 1) - 1 = 2 * m' + 1), pow_succ]
  have hxy : x ^ (2 * (m' + 1)) + y ^ (2 * (m' + 1)) = x ^ (2 * m' + 2) + y ^ (2 * m' + 2) := by
    rw [(by omega : 2 * (m' + 1) = 2 * m' + 2)]
  have hmid :
      ((2 : R) ^ (2 * m' - 1) * (x ^ (2 * m') + y ^ (2 * m'))) * (2 * (x ^ 2 + y ^ 2)) =
        (2 : R) ^ (2 * m') * ((x ^ (2 * m') + y ^ (2 * m')) * (x ^ 2 + y ^ 2)) := by
    rw [h2pow]
    ring
  have hright :
      (2 : R) ^ (2 * m') * (2 * (x ^ (2 * m' + 2) + y ^ (2 * m' + 2))) =
        (2 : R) ^ (2 * (m' + 1) - 1) * (x ^ (2 * (m' + 1)) + y ^ (2 * (m' + 1))) := by
    rw [h2next, hxy]
    ring
  have hpow2 : (0 : R) ≤ 2 ^ (2 * m') := by positivity
  calc
    ((2 : R) ^ (2 * m' - 1) * (x ^ (2 * m') + y ^ (2 * m'))) * (2 * (x ^ 2 + y ^ 2))
        = (2 : R) ^ (2 * m') * ((x ^ (2 * m') + y ^ (2 * m')) * (x ^ 2 + y ^ 2)) := hmid
    _ ≤ (2 : R) ^ (2 * m') * (2 * (x ^ (2 * m' + 2) + y ^ (2 * m' + 2))) :=
          mul_le_mul_of_nonneg_left (even_pow_mul_sq_sum_le m' x y) hpow2
    _ = (2 : R) ^ (2 * (m' + 1) - 1) * (x ^ (2 * (m' + 1)) + y ^ (2 * (m' + 1))) := hright

private lemma add_pow_two_mul_le_ring {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} (hm : 1 ≤ m) (x y : R) :
    (x + y) ^ (2 * m) ≤ 2 ^ (2 * m - 1) * (x ^ (2 * m) + y ^ (2 * m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    have hid :
        (2 : R) ^ (2 * (0 + 1) - 1) * (x ^ (2 * (0 + 1)) + y ^ (2 * (0 + 1))) -
          (x + y) ^ (2 * (0 + 1)) = (x - y) ^ 2 := by
      norm_num
      ring
    linarith [sq_nonneg (x - y)]
  | succ k ih =>
    set m' : ℕ := k + 1
    have hm' : 1 ≤ m' := Nat.succ_pos k
    have hih := ih hm'
    have hquad : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by linarith [sq_nonneg (x - y)]
    have hrhs : 0 ≤ (2 : R) ^ (2 * m' - 1) * (x ^ (2 * m') + y ^ (2 * m')) :=
      le_trans (even_pow_nonneg m' (x + y)) hih
    have hleft : (x + y) ^ (2 * (m' + 1)) = (x + y) ^ (2 * m') * (x + y) ^ 2 := by
      rw [(by omega : 2 * (m' + 1) = 2 * m' + 2), pow_add]
    calc
      (x + y) ^ (2 * (m' + 1)) = (x + y) ^ (2 * m') * (x + y) ^ 2 := hleft
      _ ≤ (2 ^ (2 * m' - 1) * (x ^ (2 * m') + y ^ (2 * m'))) * (2 * (x ^ 2 + y ^ 2)) :=
            mul_le_mul hih hquad (sq_nonneg (x + y)) hrhs
      _ ≤ 2 ^ (2 * (m' + 1) - 1) * (x ^ (2 * (m' + 1)) + y ^ (2 * (m' + 1))) :=
            even_pow_step_upper hm' x y

private lemma add_pow_two_mul_eq_iff_ring {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} (hm : 1 ≤ m) (x y : R) :
    (x + y) ^ (2 * m) = 2 ^ (2 * m - 1) * (x ^ (2 * m) + y ^ (2 * m)) ↔ x = y := by
  refine ⟨fun heq ↦ ?_, fun hxy ↦ ?_⟩
  · rcases eq_or_ne (x + y) 0 with hsum0 | hsum_ne
    · rw [hsum0, zero_pow (by omega : 2 * m ≠ 0)] at heq
      have hpow2_pos : (0 : R) < 2 ^ (2 * m - 1) := by positivity
      have hsum_pow0 : x ^ (2 * m) + y ^ (2 * m) = 0 :=
        (mul_eq_zero.mp heq.symm).resolve_left hpow2_pos.ne'
      have hx0 : x = 0 := by
        by_contra hne
        linarith [even_pow_pos_of_ne_zero m hne, even_pow_nonneg m y]
      have hy0 : y = 0 := by
        by_contra hne
        linarith [even_pow_pos_of_ne_zero m hne, even_pow_nonneg m x]
      rw [hx0, hy0]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      cases k with
      | zero =>
        by_contra hne_xy
        have hpos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_xy)
        have hid :
            (2 : R) ^ (2 * (0 + 1) - 1) * (x ^ (2 * (0 + 1)) + y ^ (2 * (0 + 1))) -
              (x + y) ^ (2 * (0 + 1)) = (x - y) ^ 2 := by
          norm_num
          ring
        linarith
      | succ k =>
        by_contra hne_xy
        set m' : ℕ := k + 1
        have hm' : 1 ≤ m' := Nat.succ_pos k
        have hpos_m' : 0 < (x + y) ^ (2 * m') := even_pow_pos_of_ne_zero m' hsum_ne
        have hquad_lt : (x + y) ^ 2 < 2 * (x ^ 2 + y ^ 2) := by
          linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne_xy)]
        have hquad_pos : 0 < 2 * (x ^ 2 + y ^ 2) := lt_of_le_of_lt (sq_nonneg (x + y)) hquad_lt
        have hleft : (x + y) ^ (2 * (m' + 1)) = (x + y) ^ (2 * m') * (x + y) ^ 2 := by
          rw [(by omega : 2 * (m' + 1) = 2 * m' + 2), pow_add]
        have hstrict :
            (x + y) ^ (2 * (m' + 1)) <
              (2 : R) ^ (2 * (m' + 1) - 1) * (x ^ (2 * (m' + 1)) + y ^ (2 * (m' + 1))) := by
          calc
            (x + y) ^ (2 * (m' + 1)) = (x + y) ^ (2 * m') * (x + y) ^ 2 := hleft
            _ < (x + y) ^ (2 * m') * (2 * (x ^ 2 + y ^ 2)) :=
                  mul_lt_mul_of_pos_left hquad_lt hpos_m'
            _ ≤ (2 ^ (2 * m' - 1) * (x ^ (2 * m') + y ^ (2 * m'))) * (2 * (x ^ 2 + y ^ 2)) :=
                  mul_le_mul_of_nonneg_right (add_pow_two_mul_le_ring hm' x y) hquad_pos.le
            _ ≤ 2 ^ (2 * (m' + 1) - 1) * (x ^ (2 * (m' + 1)) + y ^ (2 * (m' + 1))) :=
                  even_pow_step_upper hm' x y
        exact hstrict.ne heq
  · rw [hxy, ← two_mul, mul_pow]
    have h2pow : (2 : R) ^ (2 * m) = (2 : R) ^ (2 * m - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h2pow]
    ring

/-- Midpoint convexity of `t ↦ t ^ (2 * m)` (`1 ≤ m`) on `ℤ`. -/
theorem int_add_pow_two_mul_le {m : ℕ} (hm : 1 ≤ m) (a c : ℤ) :
    (a + c) ^ (2 * m) ≤ 2 ^ (2 * m - 1) * (a ^ (2 * m) + c ^ (2 * m)) :=
  add_pow_two_mul_le_ring hm a c

/-- Strict midpoint convexity equality characterization on `ℤ` for `1 ≤ m`. -/
theorem int_add_pow_two_mul_eq_iff {m : ℕ} (hm : 1 ≤ m) (a c : ℤ) :
    (a + c) ^ (2 * m) = 2 ^ (2 * m - 1) * (a ^ (2 * m) + c ^ (2 * m)) ↔ a = c :=
  add_pow_two_mul_eq_iff_ring hm a c

/-- Midpoint convexity of `t ↦ t ^ (2 * m)` (`1 ≤ m`) on `ℝ`. -/
theorem real_add_pow_two_mul_le {m : ℕ} (hm : 1 ≤ m) (a c : ℝ) :
    (a + c) ^ (2 * m) ≤ 2 ^ (2 * m - 1) * (a ^ (2 * m) + c ^ (2 * m)) :=
  add_pow_two_mul_le_ring hm a c

/-- Strict midpoint convexity equality characterization on `ℝ` for `1 ≤ m`. -/
theorem real_add_pow_two_mul_eq_iff {m : ℕ} (hm : 1 ≤ m) (a c : ℝ) :
    (a + c) ^ (2 * m) = 2 ^ (2 * m - 1) * (a ^ (2 * m) + c ^ (2 * m)) ↔ a = c :=
  add_pow_two_mul_eq_iff_ring hm a c

/-- Every integer Fermat level set `{x : Fin n → ℤ | ∑ i, x i ^ (2 * m) = R}` (`1 ≤ m`,
`R : ℤ`) is `ThreeAPFree`. -/
theorem threeAPFree_setOf_int_evenPower_eq_int {n m : ℕ} (hm : 1 ≤ m) (R : ℤ) :
    ThreeAPFree {x : Fin n → ℤ | ∑ i, x i ^ (2 * m) = R} := by
  intro x hx y hy z hz hxz
  rw [Set.mem_ofPred] at hx hy hz
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (x i + z i) ^ (2 * m) ≤ 2 ^ (2 * m - 1) * (x i ^ (2 * m) + z i ^ (2 * m)) :=
    fun i _ ↦ int_add_pow_two_mul_le hm (x i) (z i)
  have hsum_lhs : ∑ i : Fin n, (x i + z i) ^ (2 * m) = (2 : ℤ) ^ (2 * m) * R := by
    calc
      ∑ i : Fin n, (x i + z i) ^ (2 * m)
          = ∑ i : Fin n, (2 * y i) ^ (2 * m) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi : x i + z i = y i + y i := congr_fun hxz i
            rw [hi, ← two_mul]
      _ = ∑ i : Fin n, (2 : ℤ) ^ (2 * m) * y i ^ (2 * m) :=
            Finset.sum_congr rfl fun i _ ↦ mul_pow 2 (y i) (2 * m)
      _ = (2 : ℤ) ^ (2 * m) * ∑ i : Fin n, y i ^ (2 * m) := (Finset.mul_sum _ _ _).symm
      _ = (2 : ℤ) ^ (2 * m) * R := by rw [hy]
  have hsum_rhs :
      ∑ i : Fin n, (2 : ℤ) ^ (2 * m - 1) * (x i ^ (2 * m) + z i ^ (2 * m)) =
        (2 : ℤ) ^ (2 * m) * R := by
    have h2pow : (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (2 * m - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hx, hz, h2pow]
    ring
  have hall_eq := (Finset.sum_eq_sum_iff_of_le hle).mp (hsum_lhs.trans hsum_rhs.symm)
  ext i
  have hxz_eq : x i = z i :=
    (int_add_pow_two_mul_eq_iff hm (x i) (z i)).mp (hall_eq i (Finset.mem_univ i))
  have hi_ap : x i + z i = y i + y i := congr_fun hxz i
  linarith

/-- For every `1 ≤ m` and `R : ℕ`, `{x : Fin n → ℤ | ∑ i, x i ^ (2 * m) = (R : ℤ)}` is
`ThreeAPFree`. -/
theorem threeAPFree_setOf_int_evenPower_eq {n m : ℕ} (hm : 1 ≤ m) (R : ℕ) :
    ThreeAPFree {x : Fin n → ℤ | ∑ i, x i ^ (2 * m) = (R : ℤ)} :=
  threeAPFree_setOf_int_evenPower_eq_int hm (R : ℤ)

/-- For every `1 ≤ m` and `R : ℕ`, `{x : Fin n → ℕ | natEvenPowerSum m x = R}` is
`ThreeAPFree`. -/
theorem threeAPFree_setOf_natEvenPowerSum_eq {n m : ℕ} (hm : 1 ≤ m) (R : ℕ) :
    ThreeAPFree {x : Fin n → ℕ | natEvenPowerSum m x = R} := by
  intro x hx y hy z hz hxz
  rw [Set.mem_ofPred, natEvenPowerSum_def] at hx hy hz
  have hxZ : (fun i ↦ (x i : ℤ)) ∈ {u : Fin n → ℤ | ∑ i, u i ^ (2 * m) = (R : ℤ)} := by
    rw [Set.mem_ofPred]
    dsimp only
    exact_mod_cast hx
  have hyZ : (fun i ↦ (y i : ℤ)) ∈ {u : Fin n → ℤ | ∑ i, u i ^ (2 * m) = (R : ℤ)} := by
    rw [Set.mem_ofPred]
    dsimp only
    exact_mod_cast hy
  have hzZ : (fun i ↦ (z i : ℤ)) ∈ {u : Fin n → ℤ | ∑ i, u i ^ (2 * m) = (R : ℤ)} := by
    rw [Set.mem_ofPred]
    dsimp only
    exact_mod_cast hz
  have hxzZ : (fun i ↦ (x i : ℤ)) + (fun i ↦ (z i : ℤ)) =
      (fun i ↦ (y i : ℤ)) + (fun i ↦ (y i : ℤ)) := by
    ext i
    dsimp only [Pi.add_apply]
    exact_mod_cast congr_fun hxz i
  have heqZ := threeAPFree_setOf_int_evenPower_eq hm R hxZ hyZ hzZ hxzZ
  ext i
  exact Nat.cast_injective (congr_fun heqZ i)

end EvenPowerSpheres

/-! ### 3. Ajtai–Szemerédi Skew Corner-Free Construction from `ThreeAPFree` Sets -/

section SkewCornerFree

/-- Two-dimensional axis-aligned corner-freeness in `G × G`: every triple
`(x, y), (x + h, y), (x, y + h)` in `S` has step `h = 0`. -/
def IsCornerFree2D {G : Type*} [AddCommGroup G] (S : Set (G × G)) : Prop :=
  ∀ x y h : G, (x, y) ∈ S → (x + h, y) ∈ S → (x, y + h) ∈ S → h = 0

/-- Definitional unfolding of `IsCornerFree2D`. -/
theorem isCornerFree2D_def {G : Type*} [AddCommGroup G] (S : Set (G × G)) :
    IsCornerFree2D S =
      (∀ x y h : G, (x, y) ∈ S → (x + h, y) ∈ S → (x, y + h) ∈ S → h = 0) := rfl

/-- Logical equivalence characterization of `IsCornerFree2D`. -/
theorem isCornerFree2D_iff {G : Type*} [AddCommGroup G] {S : Set (G × G)} :
    IsCornerFree2D S ↔
      ∀ x y h : G, (x, y) ∈ S → (x + h, y) ∈ S → (x, y + h) ∈ S → h = 0 := Iff.rfl

/-- The empty subset of `G × G` is trivially corner-free. -/
@[simp] theorem isCornerFree2D_empty {G : Type*} [AddCommGroup G] :
    IsCornerFree2D (∅ : Set (G × G)) :=
  fun _ _ _ hx _ _ ↦ False.elim hx

/-- Every singleton `{p} ⊆ G × G` is corner-free. -/
@[simp] theorem isCornerFree2D_singleton {G : Type*} [AddCommGroup G] (p : G × G) :
    IsCornerFree2D ({p} : Set (G × G)) := by
  intro x _ h hx hxh _
  rw [Set.mem_singleton_iff] at hx hxh
  have hx1 : x = p.1 := congr_arg Prod.fst hx
  have hx2 : x + h = p.1 := congr_arg Prod.fst hxh
  have heq : x + h = x + 0 := by rw [add_zero, hx2, hx1]
  exact add_left_cancel heq

/-- Hereditariness of `IsCornerFree2D` under set inclusion. -/
theorem IsCornerFree2D.mono {G : Type*} [AddCommGroup G] {S T : Set (G × G)}
    (hST : S ⊆ T) (hT : IsCornerFree2D T) : IsCornerFree2D S :=
  fun x y h hx hxh hyh ↦ hT x y h (hST hx) (hST hxh) (hST hyh)

/-- Skew linear fiber preimage `{(x, y) : G × G | x + 2 • y ∈ A}` associated to `A ⊆ G`. -/
def skewCornerSet {G : Type*} [AddCommGroup G] (A : Set G) : Set (G × G) :=
  {p : G × G | p.1 + 2 • p.2 ∈ A}

/-- Definitional unfolding of `skewCornerSet`. -/
theorem skewCornerSet_def {G : Type*} [AddCommGroup G] (A : Set G) :
    skewCornerSet A = {p : G × G | p.1 + 2 • p.2 ∈ A} := rfl

@[simp] theorem mem_skewCornerSet {G : Type*} [AddCommGroup G] {A : Set G} {p : G × G} :
    p ∈ skewCornerSet A ↔ p.1 + 2 • p.2 ∈ A := Iff.rfl

@[simp] theorem skewCornerSet_empty {G : Type*} [AddCommGroup G] :
    skewCornerSet (∅ : Set G) = ∅ := by
  ext p
  simp [skewCornerSet]

/-- Monotonicity of `skewCornerSet` with respect to `A`. -/
theorem skewCornerSet_mono {G : Type*} [AddCommGroup G] {A₁ A₂ : Set G} (h : A₁ ⊆ A₂) :
    skewCornerSet A₁ ⊆ skewCornerSet A₂ :=
  fun _ hp ↦ h hp

/-- **Ajtai–Szemerédi skew pullback (`isCornerFree2D_of_threeAPFree`)**: over any additive
commutative group `G` (including groups with `2`-torsion), if `A ⊆ G` is `ThreeAPFree`, then
`{(x, y) | x + 2 • y ∈ A}` is corner-free. -/
theorem isCornerFree2D_of_threeAPFree {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : ThreeAPFree A) : IsCornerFree2D (skewCornerSet A) := by
  intro x y h hx hxh hyh
  rw [mem_skewCornerSet] at hx hxh hyh
  have habc : (x + 2 • y) + (x + 2 • (y + h)) = ((x + h) + 2 • y) + ((x + h) + 2 • y) := by
    rw [two_smul, two_smul]
    abel
  have hab : x + 2 • y = (x + h) + 2 • y := hA hx hxh hyh habc
  have hcancel : x + 0 = x + h := by
    rw [add_zero]
    exact add_right_cancel hab
  exact (add_left_cancel hcancel).symm

/-- Any subset `S ⊆ G × G` mapped into a `ThreeAPFree` set `A` by `(x, y) ↦ x + 2 • y`
satisfies `IsCornerFree2D`. -/
theorem isCornerFree2D_of_mapsTo_skew {G : Type*} [AddCommGroup G]
    {S : Set (G × G)} {A : Set G} (hA : ThreeAPFree A)
    (hS : ∀ p ∈ S, p.1 + 2 • p.2 ∈ A) : IsCornerFree2D S :=
  IsCornerFree2D.mono (fun p hp ↦ hS p hp) (isCornerFree2D_of_threeAPFree hA)

/-- Finite skew corner lift `{(x, y) ∈ B ×ˢ B | x + 2 • y ∈ A}` inside `B ×ˢ B`. -/
def skewCornerLift {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (A : Finset G) : Finset (G × G) :=
  {p ∈ B ×ˢ B | p.1 + 2 • p.2 ∈ A}

/-- Definitional unfolding of `skewCornerLift`. -/
theorem skewCornerLift_def {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (A : Finset G) :
    skewCornerLift B A = {p ∈ B ×ˢ B | p.1 + 2 • p.2 ∈ A} := rfl

@[simp] theorem mem_skewCornerLift {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B A : Finset G} {p : G × G} :
    p ∈ skewCornerLift B A ↔ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 + 2 • p.2 ∈ A := by
  simp [skewCornerLift, and_assoc]

@[simp] theorem skewCornerLift_empty_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : skewCornerLift (∅ : Finset G) A = ∅ := by simp [skewCornerLift]

@[simp] theorem skewCornerLift_empty_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) : skewCornerLift B (∅ : Finset G) = ∅ := by simp [skewCornerLift]

/-- Inclusion of `skewCornerLift B A` in `B ×ˢ B`. -/
theorem skewCornerLift_subset_product {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B A : Finset G) : skewCornerLift B A ⊆ B ×ˢ B :=
  Finset.filter_subset _ _

/-- For every `B : Finset G` and `ThreeAPFree` finset `A : Finset G`, `skewCornerLift B A`
satisfies `IsCornerFree2D`. -/
theorem isCornerFree2D_skewCornerLift {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    IsCornerFree2D (skewCornerLift B A : Set (G × G)) :=
  isCornerFree2D_of_mapsTo_skew hA fun _ hp ↦ (mem_skewCornerLift.mp hp).2.2

private lemma threeAPFree_image_natCast_add (A : Finset ℕ) (hA : ThreeAPFree (A : Set ℕ))
    (shift : ℤ) : ThreeAPFree ((A.image (fun a : ℕ ↦ (a : ℤ) + shift)) : Set ℤ) := by
  intro u hu v hv w hw huvw
  rw [Finset.mem_coe, Finset.mem_image] at hu hv hw
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  obtain ⟨c, hc, rfl⟩ := hw
  rw [hA ha hb hc (by omega)]

/-- Explicit `#A * N` cardinality bound for `skewCornerLift` on `{0, ..., 3 * N - 1}^2 ⊆ ℤ^2`
via `(a, y) ↦ (a + 2 * (N - 1 - y), y)`. -/
theorem card_mul_le_card_skewCornerLift_range {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.range N) :
    #A * N ≤
      #(skewCornerLift
          ((Finset.range (3 * N)).image (Nat.cast : ℕ → ℤ))
          (A.image (fun a : ℕ ↦ (a : ℤ) + 2 * ((N : ℤ) - 1)))) := by
  have hN_cast : (((N - 1 : ℕ) : ℤ)) = (N : ℤ) - 1 := by omega
  set B : Finset ℤ := (Finset.range (3 * N)).image (Nat.cast : ℕ → ℤ)
  set A_shift : Finset ℤ := A.image (fun a : ℕ ↦ (a : ℤ) + 2 * ((N : ℤ) - 1))
  let φ : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ) + 2 * ((N : ℤ) - 1 - (p.2 : ℤ)), (p.2 : ℤ))
  have hinj : Set.InjOn φ ((A ×ˢ Finset.range N : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p _ q _ hpq
    have hy_int : (φ p).2 = (φ q).2 := congr_arg Prod.snd hpq
    have hx_int : (φ p).1 = (φ q).1 := congr_arg Prod.fst hpq
    dsimp only [φ] at hy_int hx_int
    exact Prod.ext (by omega) (Nat.cast_injective hy_int)
  have hmaps : (A ×ˢ Finset.range N).image φ ⊆ skewCornerLift B A_shift := by
    intro q hq
    obtain ⟨⟨a, y⟩, hay, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_product] at hay
    have ha_lt : a < N := Finset.mem_range.mp (hA_sub hay.1)
    have hy_lt : y < N := Finset.mem_range.mp hay.2
    rw [mem_skewCornerLift]
    refine ⟨?_, Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
    · rw [Finset.mem_image]
      refine ⟨a + 2 * (N - 1 - y), Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [φ]
      omega
    · rw [Finset.mem_image]
      refine ⟨a, hay.1, ?_⟩
      dsimp only [φ]
      rw [two_smul, ← hN_cast]
      omega
  calc
    #A * N = #(A ×ˢ Finset.range N) := by rw [Finset.card_product, Finset.card_range]
    _ = #((A ×ˢ Finset.range N).image φ) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(skewCornerLift B A_shift) := Finset.card_le_card hmaps

/-- Explicit skew lift from a `ThreeAPFree` subset `A ⊆ Finset.range N` (`1 ≤ N`) to a
corner-free subset `S ⊆ Finset.range (3 * N) ×ˢ Finset.range (3 * N)` of size `#S ≥ #A * N`. -/
theorem exists_cornerFree2D_subset_range_of_threeAPFree {N : ℕ} (hN : 1 ≤ N)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.range N) (hA_free : ThreeAPFree (A : Set ℕ)) :
    ∃ S ⊆ Finset.range (3 * N) ×ˢ Finset.range (3 * N),
      IsCornerFree2D
          ((Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)) '' (S : Set (ℕ × ℕ))) ∧
        #A * N ≤ #S := by
  have hN_pos : 0 < N := hN
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 2 * (N - 1 - p.2), p.2)
  let S : Finset (ℕ × ℕ) := (A ×ˢ Finset.range N).image φ
  have hS_sub : S ⊆ Finset.range (3 * N) ×ˢ Finset.range (3 * N) := by
    intro q hq
    obtain ⟨⟨a, y⟩, hay, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_product] at hay ⊢
    have ha_lt : a < N := Finset.mem_range.mp (hA_sub hay.1)
    have hy_lt : y < N := Finset.mem_range.mp hay.2
    dsimp only [φ]
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hinj : Set.InjOn φ ((A ×ˢ Finset.range N : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    have hp_lt : p.2 < N := Finset.mem_range.mp hp.2
    have hq_lt : q.2 < N := Finset.mem_range.mp hq.2
    have hy : (φ p).2 = (φ q).2 := congr_arg Prod.snd hpq
    have hx_sum : (φ p).1 = (φ q).1 := congr_arg Prod.fst hpq
    dsimp only [φ] at hy hx_sum
    exact Prod.ext (by omega) hy
  have hS_card : #A * N ≤ #S := by
    have heq : #S = #A * N := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
    exact heq.ge
  set A_shift : Finset ℤ := A.image (fun a : ℕ ↦ (a : ℤ) + 2 * ((N : ℤ) - 1))
  have hA_shift_free := threeAPFree_image_natCast_add A hA_free (2 * ((N : ℤ) - 1))
  have hS_cf :
      IsCornerFree2D
        ((Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)) '' (S : Set (ℕ × ℕ))) := by
    refine isCornerFree2D_of_mapsTo_skew hA_shift_free ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨a, y⟩, hay, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    rw [Finset.mem_product] at hay
    have hy_lt : y < N := Finset.mem_range.mp hay.2
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨a, hay.1, ?_⟩
    dsimp only [Prod.map, φ]
    rw [two_smul]
    omega
  exact ⟨S, hS_sub, hS_cf, hS_card⟩

/-- **Quantitative Behrend–Ajtai–Szemerédi corner-free lower bound (explicit constants)**:
for every `M ≥ 1`, `Finset.range M ×ˢ Finset.range M` contains a subset `S` whose integer grid
image is `IsCornerFree2D` and satisfies
`(1 / 36) * M ^ 2 * Real.exp (-4 * Real.sqrt (Real.log M)) ≤ #S`. -/
theorem exists_behrend_cornerFree2D_range_explicit {M : ℕ} (hM : 1 ≤ M) :
    ∃ S ⊆ Finset.range M ×ˢ Finset.range M,
      IsCornerFree2D
          ((Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)) '' (S : Set (ℕ × ℕ))) ∧
        (1 / 36 : ℝ) * (M : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log M)) ≤ (#S : ℝ) := by
  rcases lt_or_ge M 3 with hM_small | hM_ge3
  · refine ⟨{(0, 0)}, ?_, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · rw [Finset.coe_singleton, Set.image_singleton]
      exact isCornerFree2D_singleton _
    · rw [Finset.card_singleton, Nat.cast_one]
      have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_nonneg _
      have hexp_le_one : Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      have hM_le_two : (M : ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
      have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith [(Real.exp_pos (-4 * Real.sqrt (Real.log (M : ℝ)))).le]
  · set N : ℕ := M / 3
    have hN_pos : 1 ≤ N := Nat.div_pos hM_ge3 (by decide)
    have h3N_le : 3 * N ≤ M := Nat.mul_div_le M 3
    have hM_le_6N : M ≤ 6 * N := by
      dsimp only [N]
      omega
    obtain ⟨A, hA_sub, hA_card, hA_free⟩ := rothNumberNat_spec N
    obtain ⟨S, hS_sub3N, hS_cf, hS_card⟩ :=
      exists_cornerFree2D_subset_range_of_threeAPFree hN_pos hA_sub hA_free
    have hrange_sub : Finset.range (3 * N) ⊆ Finset.range M := Finset.range_mono h3N_le
    refine ⟨S, hS_sub3N.trans (Finset.product_subset_product hrange_sub hrange_sub), hS_cf, ?_⟩
    have hbeh : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ (rothNumberNat N : ℝ) :=
      Behrend.roth_lower_bound
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_le_M : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.div_le_self M 3)
    have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (M : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hN_real_pos hN_le_M)
    have hexp_le :
        Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤
          Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsq_le : (1 / 36 : ℝ) * (M : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have hcast : (M : ℝ) ≤ 6 * (N : ℝ) := by exact_mod_cast hM_le_6N
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have hprod_le :
        (1 / 36 : ℝ) * (M : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤
          (N : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) :=
      mul_le_mul hsq_le hexp_le (Real.exp_pos _).le (sq_nonneg (N : ℝ))
    have hbeh_mul :
        (N : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤
          (rothNumberNat N : ℝ) * (N : ℝ) := by
      have hrew :
          (N : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) =
            ((N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ)))) * (N : ℝ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hbeh hN_real_pos.le
    have hcard_real : (rothNumberNat N : ℝ) * (N : ℝ) ≤ (#S : ℝ) := by
      rw [← hA_card]
      exact_mod_cast hS_card
    exact le_trans hprod_le (le_trans hbeh_mul hcard_real)

/-- Existential Behrend–Ajtai–Szemerédi lower bound producing corner-free subsets of
`Finset.range M ×ˢ Finset.range M` of size at least `c * M ^ 2 * exp (-C * √(log M))`. -/
theorem exists_behrend_cornerFree2D_range :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ M : ℕ, 1 ≤ M →
      ∃ S ⊆ Finset.range M ×ˢ Finset.range M,
        IsCornerFree2D
            ((Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)) '' (S : Set (ℕ × ℕ))) ∧
          c * (M : ℝ) ^ 2 * Real.exp (-C * Real.sqrt (Real.log M)) ≤ (#S : ℝ) := by
  refine ⟨1 / 36, by norm_num, 4, by norm_num, fun M hM ↦ ?_⟩
  simpa using exists_behrend_cornerFree2D_range_explicit hM

end SkewCornerFree

/-! ### 4. Concrete Classical Witnesses and Hypothesis-Sharpness Obstructions -/

section WitnessesAndSharpness

/-- Concrete anisotropic evaluations of `intWeightedQuad ![1, 2]` at `![1, 2]` and `![3, 0]`. -/
theorem intWeightedQuad_witness_anisotropic :
    intWeightedQuad ![1, 2] ![1, 2] = 9 ∧ intWeightedQuad ![1, 2] ![3, 0] = 9 := by
  refine ⟨?_, ?_⟩
  · simp [intWeightedQuad, Fin.sum_univ_two]
  · simp [intWeightedQuad, Fin.sum_univ_two]

/-- Concrete Pythagorean evaluations of `intWeightedQuad ![1, 1]` at `![3, 4]` and
`![0, -5]`. -/
theorem intWeightedQuad_witness_pythagorean :
    intWeightedQuad ![1, 1] ![3, 4] = 25 ∧ intWeightedQuad ![1, 1] ![0, -5] = 25 := by
  refine ⟨?_, ?_⟩
  · simp [intWeightedQuad, Fin.sum_univ_two]
  · simp [intWeightedQuad, Fin.sum_univ_two]

/-- Concrete evaluation `natWeightedQuad ![1, 1] ![3, 4] = 25`. -/
theorem natWeightedQuad_witness_pythagorean : natWeightedQuad ![1, 1] ![3, 4] = 25 := by
  simp [natWeightedQuad, Fin.sum_univ_two]

/-- Concrete evaluation `natWeightedQuad ![1, 2] ![1, 2] = 9`. -/
theorem natWeightedQuad_witness_anisotropic : natWeightedQuad ![1, 2] ![1, 2] = 9 := by
  simp [natWeightedQuad, Fin.sum_univ_two]

private lemma eq_pair_iff_fin_two {α : Type*} {x : Fin 2 → α} {a b : α} :
    x = ![a, b] ↔ x 0 = a ∧ x 1 = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact ⟨rfl, rfl⟩
  · ext i
    fin_cases i
    · exact h.1
    · exact h.2

/-- Explicit enumeration of `Behrend.sphere 2 6 25 = {![0, 5], ![3, 4], ![4, 3], ![5, 0]}`. -/
theorem behrend_sphere_two_six_twentyFive :
    Behrend.sphere 2 6 25 = {![0, 5], ![3, 4], ![4, 3], ![5, 0]} := by
  rw [← weightedBoxSphere_const_one 2 6 25]
  ext x
  rw [mem_weightedBoxSphere, Fin.forall_fin_two, natWeightedQuad_def, Fin.sum_univ_two]
  simp only [Finset.mem_insert, Finset.mem_singleton, eq_pair_iff_fin_two, one_mul]
  refine ⟨fun ⟨⟨hx0, hx1⟩, hsum⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · interval_cases x 0
    all_goals interval_cases x 1
    all_goals omega
  · rcases hmem with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals
      rw [h0, h1]
      decide

/-- Cardinality `#(Behrend.sphere 2 6 25) = 4` of the radius-`5` Pythagorean box sphere. -/
theorem card_behrend_sphere_two_six_twentyFive : #(Behrend.sphere 2 6 25) = 4 := by
  rw [behrend_sphere_two_six_twentyFive]
  decide

/-- Explicit enumeration `weightedBoxSphere ![4, 4] ![1, 2] 9 = {![1, 2], ![3, 0]}`. -/
theorem weightedBoxSphere_four_one_two_nine :
    weightedBoxSphere ![4, 4] ![1, 2] 9 = {![1, 2], ![3, 0]} := by
  ext x
  rw [mem_weightedBoxSphere, Fin.forall_fin_two, natWeightedQuad_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Finset.mem_insert, Finset.mem_singleton, eq_pair_iff_fin_two]
  refine ⟨fun ⟨⟨hx0, hx1⟩, hsum⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · interval_cases x 0
    all_goals interval_cases x 1
    all_goals omega
  · rcases hmem with ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals
      rw [h0, h1]
      decide

/-- Cardinality `#(weightedBoxSphere ![4, 4] ![1, 2] 9) = 2` and `ThreeAPFree` property. -/
theorem card_weightedBoxSphere_four_one_two_nine :
    #(weightedBoxSphere ![4, 4] ![1, 2] 9) = 2 ∧
      ThreeAPFree (weightedBoxSphere ![4, 4] ![1, 2] 9 : Set (Fin 2 → ℕ)) := by
  refine ⟨?_, threeAPFree_weightedBoxSphere ![4, 4] ?_ 9⟩
  · rw [weightedBoxSphere_four_one_two_nine]
    decide
  · intro i
    fin_cases i
    all_goals decide

/-- Concrete evaluation `natEvenPowerSum 2 ![1, 2] = 17` on the quartic Fermat sphere. -/
theorem natEvenPowerSum_two_witness_one_two :
    natEvenPowerSum 2 (![1, 2] : Fin 2 → ℕ) = 17 := by
  simp [natEvenPowerSum, Fin.sum_univ_two]

/-- Concrete evaluation `natEvenPowerSum 2 ![2, 1] = 17` on the quartic Fermat sphere. -/
theorem natEvenPowerSum_two_witness_two_one :
    natEvenPowerSum 2 (![2, 1] : Fin 2 → ℕ) = 17 := by
  simp [natEvenPowerSum, Fin.sum_univ_two]

/-- Exact characterization `{x : Fin 2 → ℕ | natEvenPowerSum 2 x = 17} = {![1, 2], ![2, 1]}`. -/
theorem setOf_natEvenPowerSum_two_seventeen :
    {x : Fin 2 → ℕ | natEvenPowerSum 2 x = 17} = ({![1, 2], ![2, 1]} : Set (Fin 2 → ℕ)) := by
  ext x
  simp only [Set.mem_ofPred, natEvenPowerSum_def, Fin.sum_univ_two, Set.mem_insert_iff,
    Set.mem_singleton_iff, eq_pair_iff_fin_two]
  refine ⟨fun hsum ↦ ?_, fun hmem ↦ ?_⟩
  · have hx0 : x 0 < 3 := by
      by_contra hge
      have hpow : 3 ^ 4 ≤ x 0 ^ (2 * 2) := Nat.pow_le_pow_left (Nat.not_lt.mp hge) 4
      omega
    have hx1 : x 1 < 3 := by
      by_contra hge
      have hpow : 3 ^ 4 ≤ x 1 ^ (2 * 2) := Nat.pow_le_pow_left (Nat.not_lt.mp hge) 4
      omega
    interval_cases x 0
    all_goals interval_cases x 1
    all_goals omega
  · rcases hmem with ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals
      rw [h0, h1]
      norm_num

/-- The quartic Fermat sphere `{x : Fin 2 → ℕ | natEvenPowerSum 2 x = 17}` is `ThreeAPFree`. -/
theorem threeAPFree_natEvenPowerSum_two_seventeen :
    ThreeAPFree {x : Fin 2 → ℕ | natEvenPowerSum 2 x = 17} :=
  threeAPFree_setOf_natEvenPowerSum_eq (by decide : 1 ≤ 2) 17

/-- Concrete witness for `skewCornerLift`: `{0, 3, 4} ⊆ ℤ` is `ThreeAPFree`, so its skew lift
inside `{0, 1, 2}^2` is corner-free and has cardinality `4`. -/
theorem isCornerFree2D_skewCornerLift_zero_three_four :
    ThreeAPFree (({0, 3, 4} : Finset ℤ) : Set ℤ) ∧
      IsCornerFree2D (skewCornerLift ({0, 1, 2} : Finset ℤ) ({0, 3, 4} : Finset ℤ) :
        Set (ℤ × ℤ)) ∧
      #(skewCornerLift ({0, 1, 2} : Finset ℤ) ({0, 3, 4} : Finset ℤ)) = 4 := by
  have hfree : ThreeAPFree (({0, 3, 4} : Finset ℤ) : Set ℤ) := by decide
  exact ⟨hfree, isCornerFree2D_skewCornerLift ({0, 1, 2} : Finset ℤ) hfree, by decide⟩

private lemma not_threeAPFree_of_witness {α : Type*} [AddCommMonoid α] {s : Set α}
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hap : a + c = b + b)
    (hne : a ≠ b) : ¬ ThreeAPFree s :=
  fun hfree ↦ hne (hfree ha hb hc hap)

private lemma fin_two_add_eq {α : Type*} [Add α] (a₀ a₁ c₀ c₁ : α) :
    (![a₀, a₁] : Fin 2 → α) + ![c₀, c₁] = ![a₀ + c₀, a₁ + c₁] := by
  ext i
  fin_cases i
  all_goals rfl

private lemma not_isCornerFree2D_of_witness {G : Type*} [AddCommGroup G] {S : Set (G × G)}
    {x y h : G} (hx : (x, y) ∈ S) (hxh : (x + h, y) ∈ S) (hyh : (x, y + h) ∈ S)
    (hne : h ≠ 0) : ¬ IsCornerFree2D S :=
  fun hcf ↦ hne (hcf x y h hx hxh hyh)

/-- **Sharpness obstruction 1 (`ℓ¹` hyperplane sphere)**: the `ℓ¹` sphere slice
`{x ∈ Behrend.box 2 3 | x 0 + x 1 = 2}` is NOT `ThreeAPFree`
(`![0, 2] + ![2, 0] = 2 • ![1, 1]`). -/
theorem not_threeAPFree_l1BoxSphere :
    ¬ ThreeAPFree
        (({x ∈ Behrend.box 2 3 | x 0 + x 1 = 2} : Finset (Fin 2 → ℕ)) :
          Set (Fin 2 → ℕ)) := by
  refine not_threeAPFree_of_witness (a := ![0, 2]) (b := ![1, 1]) (c := ![2, 0]) ?_ ?_ ?_ ?_ ?_
  · rw [Finset.mem_coe, Finset.mem_filter, Behrend.mem_box, Fin.forall_fin_two]
    decide
  · rw [Finset.mem_coe, Finset.mem_filter, Behrend.mem_box, Fin.forall_fin_two]
    decide
  · rw [Finset.mem_coe, Finset.mem_filter, Behrend.mem_box, Fin.forall_fin_two]
    decide
  · rw [fin_two_add_eq, fin_two_add_eq]
  · intro hab
    exact absurd (congr_fun hab 0) (by decide)

/-- **Sharpness obstruction 2 (`ℓ^∞` Chebyshev sphere)**: the `ℓ^∞` sphere slice
`{x ∈ Behrend.box 2 3 | max (x 0) (x 1) = 2}` is NOT `ThreeAPFree`
(`![0, 2] + ![2, 2] = 2 • ![1, 2]`). -/
theorem not_threeAPFree_linfBoxSphere :
    ¬ ThreeAPFree
        (({x ∈ Behrend.box 2 3 | max (x 0) (x 1) = 2} : Finset (Fin 2 → ℕ)) :
          Set (Fin 2 → ℕ)) := by
  refine not_threeAPFree_of_witness (a := ![0, 2]) (b := ![1, 2]) (c := ![2, 2]) ?_ ?_ ?_ ?_ ?_
  · rw [Finset.mem_coe, Finset.mem_filter, Behrend.mem_box, Fin.forall_fin_two]
    decide
  · rw [Finset.mem_coe, Finset.mem_filter, Behrend.mem_box, Fin.forall_fin_two]
    decide
  · rw [Finset.mem_coe, Finset.mem_filter, Behrend.mem_box, Fin.forall_fin_two]
    decide
  · rw [fin_two_add_eq, fin_two_add_eq]
  · intro hab
    exact absurd (congr_fun hab 0) (by decide)

/-- **Sharpness obstruction 3 (degenerate zero-weight quadratic box sphere)**:
`weightedBoxSphere ![3, 3] ![1, 0] 1` is NOT `ThreeAPFree`
(`![1, 0] + ![1, 2] = 2 • ![1, 1]`). -/
theorem not_threeAPFree_weightedBoxSphere_deg :
    ¬ ThreeAPFree (weightedBoxSphere ![3, 3] ![1, 0] 1 : Set (Fin 2 → ℕ)) := by
  refine not_threeAPFree_of_witness (a := ![1, 0]) (b := ![1, 1]) (c := ![1, 2]) ?_ ?_ ?_ ?_ ?_
  · rw [Finset.mem_coe, mem_weightedBoxSphere, Fin.forall_fin_two, natWeightedQuad_def,
      Fin.sum_univ_two]
    decide
  · rw [Finset.mem_coe, mem_weightedBoxSphere, Fin.forall_fin_two, natWeightedQuad_def,
      Fin.sum_univ_two]
    decide
  · rw [Finset.mem_coe, mem_weightedBoxSphere, Fin.forall_fin_two, natWeightedQuad_def,
      Fin.sum_univ_two]
    decide
  · rw [fin_two_add_eq, fin_two_add_eq]
  · intro hab
    exact absurd (congr_fun hab 1) (by decide)

/-- Degenerate integer quadratic level set `{x : Fin 2 → ℤ | intWeightedQuad ![1, 0] x = 1}`
is NOT `ThreeAPFree`. -/
theorem not_threeAPFree_setOf_intWeightedQuad_deg :
    ¬ ThreeAPFree {x : Fin 2 → ℤ | intWeightedQuad ![1, 0] x = 1} := by
  refine not_threeAPFree_of_witness (a := ![1, 0]) (b := ![1, 1]) (c := ![1, 2]) ?_ ?_ ?_ ?_ ?_
  · simp [intWeightedQuad, Fin.sum_univ_two]
  · simp [intWeightedQuad, Fin.sum_univ_two]
  · simp [intWeightedQuad, Fin.sum_univ_two]
  · rw [fin_two_add_eq, fin_two_add_eq]
    norm_num
  · intro hab
    exact absurd (congr_fun hab 1) (by decide)

/-- Sharpness of `1 ≤ m` in `threeAPFree_setOf_natEvenPowerSum_eq`: at `m = 0`,
`{x : Fin 2 → ℕ | natEvenPowerSum 0 x = 2}` is NOT `ThreeAPFree`. -/
theorem not_threeAPFree_setOf_natEvenPowerSum_zero :
    ¬ ThreeAPFree {x : Fin 2 → ℕ | natEvenPowerSum 0 x = 2} := by
  refine not_threeAPFree_of_witness (a := ![0, 0]) (b := ![1, 0]) (c := ![2, 0]) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · rw [fin_two_add_eq, fin_two_add_eq]
  · intro hab
    exact absurd (congr_fun hab 0) (by decide)

/-- Sharpness of evenness of the exponent on `ℤ`: `{x : Fin 2 → ℤ | x 0 ^ 3 + x 1 ^ 3 = 0}`
is NOT `ThreeAPFree` (`![-1, 1] + ![1, -1] = 2 • ![0, 0]`). -/
theorem not_threeAPFree_setOf_int_cube_zero :
    ¬ ThreeAPFree {x : Fin 2 → ℤ | x 0 ^ 3 + x 1 ^ 3 = 0} := by
  refine not_threeAPFree_of_witness (a := ![-1, 1]) (b := ![0, 0]) (c := ![1, -1]) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · rw [fin_two_add_eq, fin_two_add_eq]
    norm_num
  · intro hab
    exact absurd (congr_fun hab 0) (by decide)

/-- The unit right triangle `{(0, 0), (1, 0), (0, 1)} ⊆ ℤ × ℤ` is NOT `IsCornerFree2D`. -/
theorem not_isCornerFree2D_unitCorner :
    ¬ IsCornerFree2D ({((0 : ℤ), (0 : ℤ)), (1, 0), (0, 1)} : Set (ℤ × ℤ)) :=
  not_isCornerFree2D_of_witness (x := 0) (y := 0) (h := 1)
    (by simp) (by simp) (by simp) one_ne_zero

/-- Sharpness of `ThreeAPFree A` in `isCornerFree2D_of_threeAPFree`: for `A = {0, 1, 2} ⊆ ℤ`,
`skewCornerSet A` fails `IsCornerFree2D` at `(0, 0), (1, 0), (0, 1)`. -/
theorem not_isCornerFree2D_skewCornerSet_threeAP :
    ¬ IsCornerFree2D (skewCornerSet ({(0 : ℤ), 1, 2} : Set ℤ)) :=
  not_isCornerFree2D_of_witness (x := 0) (y := 0) (h := 1)
    (by simp [skewCornerSet]) (by simp [skewCornerSet]) (by simp [skewCornerSet]) one_ne_zero

/-- Finite grid sharpness of `ThreeAPFree` in `isCornerFree2D_skewCornerLift`:
`skewCornerLift {0, 1} {0, 1, 2}` in `ℤ × ℤ` is NOT `IsCornerFree2D`. -/
theorem not_isCornerFree2D_skewCornerLift_threeAP :
    ¬ IsCornerFree2D
        (skewCornerLift ({0, 1} : Finset ℤ) ({0, 1, 2} : Finset ℤ) : Set (ℤ × ℤ)) :=
  not_isCornerFree2D_of_witness (x := 0) (y := 0) (h := 1)
    (Finset.mem_coe.mpr (by decide))
    (Finset.mem_coe.mpr (by decide))
    (Finset.mem_coe.mpr (by decide))
    one_ne_zero

end WitnessesAndSharpness

end Additive.ConvexSphere
