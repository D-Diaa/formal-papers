module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Lee Metric, Lee Spheres, Double Lee Spheres, Tilings, Perfect Lee Codes, and Lee Anticodes

This module develops foundational Lee-metric coding theory on the integer lattice `Fin n → ℤ`
under standard Lean axioms:

1. **Lee norm, Lee distance, and geodesic interpolation**: defines
   `PaperLib.InformationTheory.leeNorm` and `PaperLib.InformationTheory.leeDist`, establishes
   metric-space and translation-invariance laws, single-coordinate weight
   `PaperLib.InformationTheory.leeNorm_single`, and discrete geodesic midpoint interpolation
   `PaperLib.InformationTheory.exists_leeDist_le_and_leeDist_le`.
2. **Lee spheres, double Lee spheres, and exact combinatorial volumes**: defines computable finite
   closed Lee spheres `PaperLib.InformationTheory.leeSphere` and unit-separated unions
   `PaperLib.InformationTheory.doubleLeeSphere`, alongside combinatorial volume polynomials
   `PaperLib.InformationTheory.leeSphereVolume` and
   `PaperLib.InformationTheory.doubleLeeSphereVolume`, proving the Delannoy recurrence,
   `doubleLeeSphereVolume n r = leeSphereVolume n r + leeSphereVolume (n - 1) r`,
   exact cardinalities `PaperLib.InformationTheory.card_leeSphere` and
   `PaperLib.InformationTheory.card_doubleLeeSphere`, and the closed form
   `doubleLeeSphereVolume n 2 = 4 * n ^ 2 + 2` for `1 ≤ n`.
3. **Transversals, $\mathbb{Z}^n$-tilings, perfect Lee codes, and the Golomb–Welch conjecture**:
   defines `PaperLib.InformationTheory.IsSetTransversal`,
   `PaperLib.InformationTheory.IsZznTiling`, `PaperLib.InformationTheory.IsLatticeTiling`,
   `PaperLib.InformationTheory.IsPerfectLeeCode`, and
   `PaperLib.InformationTheory.GolombWelchConjecture`, proving disjoint-translate and tiling
   equivalences as well as parameter-sharpness constructions in dimension `1`, radius `1` (for
   every dimension `n`), and `(n, r) = (2, 2)`.
4. **Minimum-distance Lee codes and Lee anticodes**: defines
   `PaperLib.InformationTheory.IsLeeDiamCode`, `PaperLib.InformationTheory.IsLeeAnticode`, and
   `PaperLib.InformationTheory.maxLeeAnticodeCard`, proving sphere-packing disjointness
   characterizations, unconditional upper boundedness and attainment of `maxLeeAnticodeCard`, and
   lower bounds from Lee spheres and double Lee spheres.

## Main definitions

* `PaperLib.InformationTheory.leeNorm`, `PaperLib.InformationTheory.leeDist`,
  `PaperLib.InformationTheory.leeSphere`, `PaperLib.InformationTheory.doubleLeeSphere`,
  `PaperLib.InformationTheory.leeSphereVolume`, `PaperLib.InformationTheory.doubleLeeSphereVolume`.
* `PaperLib.InformationTheory.IsSetTransversal`, `PaperLib.InformationTheory.IsZznTiling`,
  `PaperLib.InformationTheory.IsLatticeTiling`, `PaperLib.InformationTheory.IsPerfectLeeCode`,
  `PaperLib.InformationTheory.GolombWelchConjecture`.
* `PaperLib.InformationTheory.IsLeeDiamCode`, `PaperLib.InformationTheory.IsLeeAnticode`,
  `PaperLib.InformationTheory.maxLeeAnticodeCard`.

## Main results

* `PaperLib.InformationTheory.leeNorm_single`, `PaperLib.InformationTheory.leeDist_triangle`,
  `PaperLib.InformationTheory.exists_leeDist_le_and_leeDist_le`.
* `PaperLib.InformationTheory.card_leeSphere`, `PaperLib.InformationTheory.card_doubleLeeSphere`,
  `PaperLib.InformationTheory.doubleLeeSphereVolume_eq_add_leeSphereVolume`,
  `PaperLib.InformationTheory.leeSphereVolume_succ_succ`,
  `PaperLib.InformationTheory.doubleLeeSphereVolume_two`.
* `PaperLib.InformationTheory.isPerfectLeeCode_iff_isZznTiling`,
  `PaperLib.InformationTheory.isPerfectLeeCode_fin_one`,
  `PaperLib.InformationTheory.exists_addSubgroup_isPerfectLeeCode_one`,
  `PaperLib.InformationTheory.exists_addSubgroup_isPerfectLeeCode_fin_two_two`.
* `PaperLib.InformationTheory.pairwiseDisjoint_leeSphere_iff_isLeeDiamCode`,
  `PaperLib.InformationTheory.card_le_maxLeeAnticodeCard`,
  `PaperLib.InformationTheory.exists_isLeeAnticode_card_eq_maxLeeAnticodeCard`.

## References

* C. Y. Lee, "Some properties of nonbinary error-correcting codes",
  *IRE Trans. Inform. Theory* 4 (1958), 77–82, doi:10.1109/TIT.1958.1057446.
* S. W. Golomb and L. R. Welch, "Perfect codes in the Lee metric and the packing of polyominoes",
  *SIAM J. Appl. Math.* 18 (1970), 302–317, doi:10.1137/0118025.
* R. Ahlswede and V. Blinovsky, *Lectures on Advances in Combinatorics*, Springer, 2008,
  doi:10.1007/978-3-540-78602-3.
-/

public section

open Finset Function Set

namespace PaperLib.InformationTheory

/-! ### 1. Lee norm, Lee distance, and discrete geodesic interpolation on `Fin n → ℤ` -/

section LeeMetric

/-- The Lee ($\ell_1$) norm $\|x\|_{\mathrm{L}} = \sum_{i = 0}^{n - 1} |x_i|$ of an integer vector
`x : Fin n → ℤ`. -/
@[expose] def leeNorm {n : ℕ} (x : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (x i).natAbs

/-- Definitional expansion of `PaperLib.InformationTheory.leeNorm`. -/
theorem leeNorm_def {n : ℕ} (x : Fin n → ℤ) :
    leeNorm x = ∑ i : Fin n, (x i).natAbs := rfl

/-- The Lee ($\ell_1$) distance $d_{\mathrm{L}}(x, y) = \sum_{i = 0}^{n - 1} |x_i - y_i|$ on
`Fin n → ℤ`. -/
@[expose] def leeDist {n : ℕ} (x y : Fin n → ℤ) : ℕ :=
  leeNorm (x - y)

/-- Definitional expansion of `PaperLib.InformationTheory.leeDist`. -/
theorem leeDist_def {n : ℕ} (x y : Fin n → ℤ) :
    leeDist x y = leeNorm (x - y) := rfl

/-- The Lee norm of the zero vector is `0`. -/
@[simp, grind =] theorem leeNorm_zero {n : ℕ} : leeNorm (0 : Fin n → ℤ) = 0 := by
  simp [leeNorm_def]

/-- The Lee norm is invariant under negation. -/
@[simp, grind =] theorem leeNorm_neg {n : ℕ} (x : Fin n → ℤ) : leeNorm (-x) = leeNorm x := by
  simp [leeNorm_def]

/-- The Lee norm of `x` vanishes if and only if `x = 0`. -/
@[simp, grind =] theorem leeNorm_eq_zero_iff {n : ℕ} {x : Fin n → ℤ} :
    leeNorm x = 0 ↔ x = 0 := by
  rw [leeNorm_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ Int.natAbs_eq_zero.mp (h i (mem_univ i)), ?_⟩
  rintro rfl i _; simp

/-- Positivity characterization of `PaperLib.InformationTheory.leeNorm`. -/
theorem leeNorm_pos_iff {n : ℕ} {x : Fin n → ℤ} : 0 < leeNorm x ↔ x ≠ 0 :=
  Nat.pos_iff_ne_zero.trans leeNorm_eq_zero_iff.not

/-- Subadditivity of `PaperLib.InformationTheory.leeNorm`. -/
theorem leeNorm_add_le {n : ℕ} (x y : Fin n → ℤ) :
    leeNorm (x + y) ≤ leeNorm x + leeNorm y := by
  rw [leeNorm_def, leeNorm_def, leeNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

/-- Triangle inequality for `PaperLib.InformationTheory.leeNorm` on differences. -/
theorem leeNorm_sub_le {n : ℕ} (x y : Fin n → ℤ) :
    leeNorm (x - y) ≤ leeNorm x + leeNorm y := by
  simpa [sub_eq_add_neg] using leeNorm_add_le x (-y)

/-- Each coordinate magnitude `(x i).natAbs` is bounded above by `leeNorm x`. -/
theorem natAbs_le_leeNorm {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (x i).natAbs ≤ leeNorm x := by
  rw [leeNorm_def]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ (x j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

/-- The Lee norm of a single-coordinate vector `Pi.single i c` equals `c.natAbs`. -/
@[simp, grind =] theorem leeNorm_single {n : ℕ} (i : Fin n) (c : ℤ) :
    leeNorm (Pi.single i c) = c.natAbs := by
  rw [leeNorm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (mem_univ i))

/-- The Lee distance from any vector to itself is `0`. -/
@[simp, grind =] theorem leeDist_self {n : ℕ} (x : Fin n → ℤ) : leeDist x x = 0 := by
  simp [leeDist_def]

/-- Symmetry of `PaperLib.InformationTheory.leeDist`. -/
theorem leeDist_comm {n : ℕ} (x y : Fin n → ℤ) : leeDist x y = leeDist y x := by
  rw [leeDist_def, leeDist_def, ← neg_sub, leeNorm_neg]

/-- Identity of indiscernibles for `PaperLib.InformationTheory.leeDist`. -/
@[simp, grind =] theorem leeDist_eq_zero_iff {n : ℕ} {x y : Fin n → ℤ} :
    leeDist x y = 0 ↔ x = y := by
  rw [leeDist_def, leeNorm_eq_zero_iff, sub_eq_zero]

/-- Strict positivity of `PaperLib.InformationTheory.leeDist` on distinct vectors. -/
theorem leeDist_pos_iff {n : ℕ} {x y : Fin n → ℤ} : 0 < leeDist x y ↔ x ≠ y :=
  Nat.pos_iff_ne_zero.trans leeDist_eq_zero_iff.not

/-- Triangle inequality for `PaperLib.InformationTheory.leeDist`. -/
theorem leeDist_triangle {n : ℕ} (x y z : Fin n → ℤ) :
    leeDist x z ≤ leeDist x y + leeDist y z := by
  rw [leeDist_def, leeDist_def, leeDist_def, ← sub_add_sub_cancel x y z]
  exact leeNorm_add_le (x - y) (y - z)

/-- Right-translation invariance of `PaperLib.InformationTheory.leeDist`. -/
@[simp, grind =] theorem leeDist_add_right {n : ℕ} (x y z : Fin n → ℤ) :
    leeDist (x + z) (y + z) = leeDist x y := by
  rw [leeDist_def, leeDist_def, add_sub_add_right_eq_sub]

/-- Left-translation invariance of `PaperLib.InformationTheory.leeDist`. -/
@[simp, grind =] theorem leeDist_add_left {n : ℕ} (z x y : Fin n → ℤ) :
    leeDist (z + x) (z + y) = leeDist x y := by
  rw [leeDist_def, leeDist_def, add_sub_add_left_eq_sub]

/-- Right-subtraction invariance of `PaperLib.InformationTheory.leeDist`. -/
@[simp, grind =] theorem leeDist_sub_right {n : ℕ} (x y z : Fin n → ℤ) :
    leeDist (x - z) (y - z) = leeDist x y := by
  rw [leeDist_def, leeDist_def, sub_sub_sub_cancel_right]

/-- Lee distance to `0` equals `leeNorm`. -/
@[simp, grind =] theorem leeDist_zero_right {n : ℕ} (x : Fin n → ℤ) :
    leeDist x 0 = leeNorm x := by
  simp [leeDist_def]

/-- Lee distance from `0` equals `leeNorm`. -/
@[simp, grind =] theorem leeDist_zero_left {n : ℕ} (x : Fin n → ℤ) :
    leeDist 0 x = leeNorm x := by
  simp [leeDist_def]

/-- Negation invariance of `PaperLib.InformationTheory.leeDist`. -/
@[simp, grind =] theorem leeDist_neg_neg {n : ℕ} (x y : Fin n → ℤ) :
    leeDist (-x) (-y) = leeDist x y := by
  rw [leeDist_def, leeDist_def, neg_sub_neg, ← leeDist_def, leeDist_comm, leeDist_def]

/-- Coordinatewise difference bound `|x i - y i| ≤ leeDist x y`. -/
theorem natAbs_sub_le_leeDist {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    (x i - y i).natAbs ≤ leeDist x y :=
  natAbs_le_leeNorm (x - y) i

/-- **Discrete geodesic interpolation for `leeDist`**: whenever `leeDist u v ≤ r₁ + r₂`, there
exists an integer lattice point `w : Fin n → ℤ` with `leeDist u w ≤ r₁` and `leeDist w v ≤ r₂`. -/
theorem exists_leeDist_le_and_leeDist_le {n : ℕ} {u v : Fin n → ℤ} {r₁ r₂ : ℕ}
    (h : leeDist u v ≤ r₁ + r₂) :
    ∃ w : Fin n → ℤ, leeDist u w ≤ r₁ ∧ leeDist w v ≤ r₂ := by
  generalize hd : leeDist u v = d at h
  induction d generalizing u r₁ with
  | zero =>
    obtain rfl := leeDist_eq_zero_iff.mp hd
    exact ⟨u, by simp [leeDist_self], by simp [leeDist_self]⟩
  | succ d ih =>
    rcases r₁ with _ | k
    · exact ⟨u, by simp [leeDist_self], by omega⟩
    · have hne : u ≠ v := leeDist_pos_iff.mp (by omega)
      obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ v i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      let step : ℤ := if u i < v i then u i + 1 else u i - 1
      let u' : Fin n → ℤ := Function.update u i step
      have huu' : leeDist u u' = 1 := by
        have hsub : u - u' = Pi.single i (u i - step) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [u']
          · simp [u', hj]
        rw [leeDist_def, hsub, leeNorm_single]
        dsimp [step]; split_ifs <;> omega
      have hu'v : leeDist u' v = d := by
        rw [leeDist_def, leeNorm_def] at hd ⊢
        rw [← Finset.add_sum_erase _ _ (mem_univ i)] at hd ⊢
        have hrest : ∑ x ∈ univ.erase i, ((u' - v) x).natAbs =
            ∑ x ∈ univ.erase i, ((u - v) x).natAbs :=
          Finset.sum_congr rfl fun j hj ↦ by simp [u', (mem_erase.mp hj).1]
        have hcoord : (step - v i).natAbs + 1 = (u i - v i).natAbs := by
          dsimp [step]; split_ifs with hlt
          · omega
          · have hgt : v i < u i := lt_of_le_of_ne (le_of_not_gt hlt) hi.symm
            omega
        have hu'_i : ((u' - v) i).natAbs = (step - v i).natAbs := by simp [u']
        have hu_i : ((u - v) i).natAbs = (u i - v i).natAbs := rfl
        rw [hu'_i, hrest]
        rw [hu_i] at hd
        omega
      obtain ⟨w, hu'w, hwv⟩ := ih (u := u') (r₁ := k) hu'v (by omega)
      exact ⟨w, (leeDist_triangle u u' w).trans (by omega), hwv⟩

end LeeMetric

/-! ### 2. Lee spheres, double Lee spheres, and exact combinatorial volumes -/

section SpheresAndVolumes

/-- The closed Lee sphere (Lee ball)
$S_{n, r}(u) = \{y \in \mathbb{Z}^n : d_{\mathrm{L}}(u, y) \le r\}$
constructed computably inside the coordinate bounding box $\prod_i [u_i - r, u_i + r]$. -/
@[expose] def leeSphere {n : ℕ} (u : Fin n → ℤ) (r : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (u i - r) (u i + r)).filter
    fun y ↦ leeDist u y ≤ r

/-- Definitional expansion of `PaperLib.InformationTheory.leeSphere`. -/
theorem leeSphere_def {n : ℕ} (u : Fin n → ℤ) (r : ℕ) :
    leeSphere u r =
      (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (u i - r) (u i + r)).filter
        fun y ↦ leeDist u y ≤ r := rfl

/-- Membership characterization of `PaperLib.InformationTheory.leeSphere`:
`y ∈ leeSphere u r ↔ leeDist u y ≤ r`. -/
@[simp, grind =] theorem mem_leeSphere {n : ℕ} {u y : Fin n → ℤ} {r : ℕ} :
    y ∈ leeSphere u r ↔ leeDist u y ≤ r := by
  rw [leeSphere_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hi : (u i - y i).natAbs ≤ r := (natAbs_sub_le_leeDist u y i).trans h
  rw [Finset.mem_Icc]
  omega

/-- Every center belongs to its own Lee sphere of any radius `r`. -/
theorem self_mem_leeSphere {n : ℕ} (u : Fin n → ℤ) (r : ℕ) : u ∈ leeSphere u r := by simp

/-- At radius `0`, `leeSphere u 0` is the singleton `{u}`. -/
@[simp] theorem leeSphere_zero_right {n : ℕ} (u : Fin n → ℤ) : leeSphere u 0 = {u} := by
  ext y; simp only [mem_leeSphere, Nat.le_zero, leeDist_eq_zero_iff, Finset.mem_singleton]
  exact _root_.eq_comm

/-- Monotonicity of `leeSphere` in the radius `r`. -/
theorem leeSphere_mono {n : ℕ} (u : Fin n → ℤ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    leeSphere u r₁ ⊆ leeSphere u r₂ :=
  fun _ hy ↦ mem_leeSphere.mpr ((mem_leeSphere.mp hy).trans hr)

/-- Translating `leeSphere 0 r` by `u` on the right yields `leeSphere u r`. -/
theorem image_add_right_leeSphere_zero {n : ℕ} (u : Fin n → ℤ) (r : ℕ) :
    (leeSphere (0 : Fin n → ℤ) r).image (· + u) = leeSphere u r := by
  ext y; simp only [Finset.mem_image, mem_leeSphere]
  refine ⟨fun ⟨v, hv, hy⟩ ↦ ?_, fun hy ↦ ⟨y - u, ?_, sub_add_cancel y u⟩⟩
  · subst hy
    rw [leeDist_comm, leeDist_def, add_sub_cancel_right]
    simpa [leeDist_zero_left] using hv
  · rw [leeDist_zero_left, ← leeDist_def, leeDist_comm]
    exact hy

/-- The double Lee sphere $DS_{n, r}(u, v) = S_{n, r}(u) \cup S_{n, r}(v)$ centered at `u` and `v`
(typically with $d_{\mathrm{L}}(u, v) = 1$). -/
@[expose] def doubleLeeSphere {n : ℕ} (u v : Fin n → ℤ) (r : ℕ) : Finset (Fin n → ℤ) :=
  leeSphere u r ∪ leeSphere v r

/-- Definitional expansion of `PaperLib.InformationTheory.doubleLeeSphere`. -/
theorem doubleLeeSphere_def {n : ℕ} (u v : Fin n → ℤ) (r : ℕ) :
    doubleLeeSphere u v r = leeSphere u r ∪ leeSphere v r := rfl

/-- Membership characterization of `PaperLib.InformationTheory.doubleLeeSphere`. -/
@[simp, grind =] theorem mem_doubleLeeSphere {n : ℕ} {u v y : Fin n → ℤ} {r : ℕ} :
    y ∈ doubleLeeSphere u v r ↔ leeDist u y ≤ r ∨ leeDist v y ≤ r := by
  rw [doubleLeeSphere_def, Finset.mem_union, mem_leeSphere, mem_leeSphere]

/-- Symmetry of `doubleLeeSphere` in its two centers. -/
theorem doubleLeeSphere_comm {n : ℕ} (u v : Fin n → ℤ) (r : ℕ) :
    doubleLeeSphere u v r = doubleLeeSphere v u r :=
  Finset.union_comm _ _

/-- A double Lee sphere with identical centers reduces to a single Lee sphere. -/
@[simp] theorem doubleLeeSphere_self {n : ℕ} (u : Fin n → ℤ) (r : ℕ) :
    doubleLeeSphere u u r = leeSphere u r :=
  Finset.union_idempotent (leeSphere u r)

/-- Combinatorial volume $|S_{n, r}| = \sum_{j = 0}^{\min(n, r)} 2^j \binom{n}{j} \binom{r}{j}$ of a
closed Lee sphere of radius `r` in $\mathbb{Z}^n$. -/
@[expose] def leeSphereVolume (n r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min n r + 1), 2 ^ j * n.choose j * r.choose j

/-- Definitional expansion of `PaperLib.InformationTheory.leeSphereVolume`. -/
theorem leeSphereVolume_def (n r : ℕ) :
    leeSphereVolume n r = ∑ j ∈ Finset.range (min n r + 1), 2 ^ j * n.choose j * r.choose j := rfl

/-- Combinatorial volume of a double Lee sphere of radius `r` in $\mathbb{Z}^n$: `1` when `n = 0`,
and $\sum_{i = 0}^{\min(n - 1, r)} 2^{i + 1} \binom{n - 1}{i} \binom{r + 1}{i + 1}$ for `1 ≤ n`. -/
@[expose] def doubleLeeSphereVolume (n r : ℕ) : ℕ :=
  if n = 0 then 1
  else
    ∑ i ∈ Finset.range (min (n - 1) r + 1),
      2 ^ (i + 1) * (n - 1).choose i * (r + 1).choose (i + 1)

/-- Definitional expansion of `PaperLib.InformationTheory.doubleLeeSphereVolume`. -/
theorem doubleLeeSphereVolume_def (n r : ℕ) :
    doubleLeeSphereVolume n r =
      if n = 0 then 1
      else
        ∑ i ∈ Finset.range (min (n - 1) r + 1),
          2 ^ (i + 1) * (n - 1).choose i * (r + 1).choose (i + 1) := rfl

private lemma leeSphereVolume_eq_sum_range (n r N : ℕ) (hN : min n r + 1 ≤ N) :
    leeSphereVolume n r = ∑ j ∈ Finset.range N, 2 ^ j * n.choose j * r.choose j := by
  rw [leeSphereVolume_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun j _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rcases le_total n r with hnr | hrn
  · rw [min_eq_left hnr] at hnot
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]
  · rw [min_eq_right hrn] at hnot
    simp [Nat.choose_eq_zero_of_lt (show r < j by omega)]

private lemma doubleLeeSphereVolume_eq_sum_range {n : ℕ} (hn : 1 ≤ n) (r N : ℕ)
    (hN : min (n - 1) r + 1 ≤ N) :
    doubleLeeSphereVolume n r =
      ∑ i ∈ Finset.range N, 2 ^ (i + 1) * (n - 1).choose i * (r + 1).choose (i + 1) := by
  rw [doubleLeeSphereVolume_def, ite_eq_right (by omega : ¬ n = 0)]
  refine Finset.sum_subset (Finset.range_mono hN) fun i _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rcases le_total (n - 1) r with hnr | hrn
  · rw [min_eq_left hnr] at hnot
    simp [Nat.choose_eq_zero_of_lt (show n - 1 < i by omega)]
  · rw [min_eq_right hrn] at hnot
    simp [Nat.choose_eq_zero_of_lt (show r + 1 < i + 1 by omega)]

/-- In dimension `0`, `leeSphereVolume 0 r = 1`. -/
@[simp, grind =] theorem leeSphereVolume_zero_left (r : ℕ) : leeSphereVolume 0 r = 1 := by
  simp [leeSphereVolume_def]

/-- At radius `0`, `leeSphereVolume n 0 = 1`. -/
@[simp, grind =] theorem leeSphereVolume_zero_right (n : ℕ) : leeSphereVolume n 0 = 1 := by
  simp [leeSphereVolume_def]

/-- Duality symmetry `leeSphereVolume n r = leeSphereVolume r n` between dimension and radius. -/
theorem leeSphereVolume_symm (n r : ℕ) : leeSphereVolume n r = leeSphereVolume r n := by
  rw [leeSphereVolume_def, leeSphereVolume_def, min_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- In dimension `1`, `leeSphereVolume 1 r = 2 * r + 1`. -/
@[simp] theorem leeSphereVolume_one_left (r : ℕ) : leeSphereVolume 1 r = 2 * r + 1 := by
  rcases r with _ | r
  · simp
  · rw [leeSphereVolume_def, show min 1 (r + 1) = 1 by omega]
    simp [Finset.sum_range_succ]; ring

/-- At radius `1`, `leeSphereVolume n 1 = 2 * n + 1`. -/
@[simp] theorem leeSphereVolume_one_right (n : ℕ) : leeSphereVolume n 1 = 2 * n + 1 := by
  rw [leeSphereVolume_symm, leeSphereVolume_one_left]

/-- Strict positivity of `leeSphereVolume n r` for all `n, r : ℕ`. -/
theorem leeSphereVolume_pos (n r : ℕ) : 0 < leeSphereVolume n r := by
  rw [leeSphereVolume_eq_sum_range n r (n + r + 1) (by omega), Finset.sum_range_succ']
  simp

/-- Monotonicity of `leeSphereVolume` in the dimension `n`. -/
theorem leeSphereVolume_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (r : ℕ) :
    leeSphereVolume n₁ r ≤ leeSphereVolume n₂ r := by
  rw [leeSphereVolume_eq_sum_range n₁ r (n₂ + r + 1) (by omega),
    leeSphereVolume_eq_sum_range n₂ r (n₂ + r + 1) (by omega)]
  exact Finset.sum_le_sum fun j _ ↦
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose j hn))

/-- Monotonicity of `leeSphereVolume` in the radius `r`. -/
theorem leeSphereVolume_mono_right (n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    leeSphereVolume n r₁ ≤ leeSphereVolume n r₂ := by
  rw [leeSphereVolume_symm n r₁, leeSphereVolume_symm n r₂]
  exact leeSphereVolume_mono_left hr n

/-- In dimension `0`, `doubleLeeSphereVolume 0 r = 1`. -/
@[simp, grind =] theorem doubleLeeSphereVolume_zero_left (r : ℕ) :
    doubleLeeSphereVolume 0 r = 1 := rfl

/-- At radius `0` (`1 ≤ n`), `doubleLeeSphereVolume n 0 = 2`. -/
theorem doubleLeeSphereVolume_zero_right {n : ℕ} (hn : 1 ≤ n) :
    doubleLeeSphereVolume n 0 = 2 := by
  rw [doubleLeeSphereVolume_def, ite_eq_right (by omega : ¬ n = 0)]
  simp

/-- In dimension `1`, `doubleLeeSphereVolume 1 r = 2 * r + 2`. -/
@[simp] theorem doubleLeeSphereVolume_one_left (r : ℕ) :
    doubleLeeSphereVolume 1 r = 2 * r + 2 := by
  simp [doubleLeeSphereVolume_def]; ring

/-- Strict positivity of `doubleLeeSphereVolume n r` for all `n, r : ℕ`. -/
theorem doubleLeeSphereVolume_pos (n r : ℕ) : 0 < doubleLeeSphereVolume n r := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [doubleLeeSphereVolume_eq_sum_range (Nat.pos_of_ne_zero hn0) r (n + r + 1) (by omega),
      Finset.sum_range_succ']
    simp

/-- Monotonicity of `doubleLeeSphereVolume` in the dimension `n`. -/
theorem doubleLeeSphereVolume_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (r : ℕ) :
    doubleLeeSphereVolume n₁ r ≤ doubleLeeSphereVolume n₂ r := by
  rcases eq_or_ne n₁ 0 with rfl | hn₁
  · rcases eq_or_ne n₂ 0 with rfl | hn₂
    · exact le_rfl
    · rw [doubleLeeSphereVolume_zero_left,
        doubleLeeSphereVolume_eq_sum_range (Nat.pos_of_ne_zero hn₂) r (n₂ + r + 1) (by omega),
        Finset.sum_range_succ']
      have : 2 ≤ 2 ^ (0 + 1) * (n₂ - 1).choose 0 * (r + 1).choose (0 + 1) := by simp
      omega
  · rw [doubleLeeSphereVolume_eq_sum_range (Nat.pos_of_ne_zero hn₁) r (n₂ + r + 1) (by omega),
      doubleLeeSphereVolume_eq_sum_range (by omega) r (n₂ + r + 1) (by omega)]
    exact Finset.sum_le_sum fun i _ ↦
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose i (by omega)))

/-- Monotonicity of `doubleLeeSphereVolume` in the radius `r`. -/
theorem doubleLeeSphereVolume_mono_right (n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    doubleLeeSphereVolume n r₁ ≤ doubleLeeSphereVolume n r₂ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [doubleLeeSphereVolume_eq_sum_range (Nat.pos_of_ne_zero hn0) r₁ (n + r₂ + 1) (by omega),
      doubleLeeSphereVolume_eq_sum_range (Nat.pos_of_ne_zero hn0) r₂ (n + r₂ + 1) (by omega)]
    exact Finset.sum_le_sum fun i _ ↦
      Nat.mul_le_mul_left _ (Nat.choose_le_choose (i + 1) (by omega))

/-- Decomposition of `doubleLeeSphereVolume n r` (`1 ≤ n`) into the sum of two Lee sphere volumes
`leeSphereVolume n r + leeSphereVolume (n - 1) r`. -/
theorem doubleLeeSphereVolume_eq_add_leeSphereVolume {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    doubleLeeSphereVolume n r = leeSphereVolume n r + leeSphereVolume (n - 1) r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set N := m + r + 2
  rw [doubleLeeSphereVolume_eq_sum_range (by omega : 1 ≤ m + 1) r N (by omega),
    leeSphereVolume_eq_sum_range (m + 1) r (N + 1) (by omega),
    leeSphereVolume_eq_sum_range m r N (by omega),
    Finset.sum_range_succ' _ N]
  simp only [Nat.add_sub_cancel, pow_zero, Nat.choose_zero_right, mul_one]
  have hsplit : ∑ k ∈ Finset.range N,
      2 ^ (k + 1) * (m + 1).choose (k + 1) * r.choose (k + 1) =
      (∑ k ∈ Finset.range N, 2 ^ (k + 1) * m.choose (k + 1) * r.choose (k + 1)) +
      (∑ k ∈ Finset.range N, 2 ^ (k + 1) * m.choose k * r.choose (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ m k]; ring
  have hshift : (∑ k ∈ Finset.range N, 2 ^ (k + 1) * m.choose (k + 1) * r.choose (k + 1)) + 1 =
      ∑ j ∈ Finset.range N, 2 ^ j * m.choose j * r.choose j := by
    have h1 := Finset.sum_range_succ' (fun j ↦ 2 ^ j * m.choose j * r.choose j) N
    rw [Finset.sum_range_succ (fun j ↦ 2 ^ j * m.choose j * r.choose j) N] at h1
    have hzero : 2 ^ N * m.choose N * r.choose N = 0 := by
      simp [Nat.choose_eq_zero_of_lt (show m < N by omega)]
    simp only [hzero, add_zero, pow_zero, Nat.choose_zero_right, mul_one] at h1
    exact h1.symm
  have hcomb : (∑ j ∈ Finset.range N, 2 ^ j * m.choose j * r.choose j) +
      (∑ k ∈ Finset.range N, 2 ^ (k + 1) * m.choose k * r.choose (k + 1)) +
      (∑ j ∈ Finset.range N, 2 ^ j * m.choose j * r.choose j) =
      ∑ i ∈ Finset.range N, 2 ^ (i + 1) * m.choose i * (r + 1).choose (i + 1) := by
    calc (∑ j ∈ Finset.range N, 2 ^ j * m.choose j * r.choose j) +
          (∑ k ∈ Finset.range N, 2 ^ (k + 1) * m.choose k * r.choose (k + 1)) +
          (∑ j ∈ Finset.range N, 2 ^ j * m.choose j * r.choose j)
        = ∑ i ∈ Finset.range N, (2 ^ i * m.choose i * r.choose i +
            2 ^ (i + 1) * m.choose i * r.choose (i + 1) +
            2 ^ i * m.choose i * r.choose i) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = ∑ i ∈ Finset.range N, 2 ^ (i + 1) * m.choose i * (r + 1).choose (i + 1) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Nat.choose_succ_succ r i]; ring
  omega

/-- At radius `1` (`1 ≤ n`), `doubleLeeSphereVolume n 1 = 4 * n`. -/
theorem doubleLeeSphereVolume_one_right {n : ℕ} (hn : 1 ≤ n) :
    doubleLeeSphereVolume n 1 = 4 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [doubleLeeSphereVolume_eq_add_leeSphereVolume hn 1, Nat.add_sub_cancel,
    leeSphereVolume_one_right, leeSphereVolume_one_right]
  ring

/-- **Delannoy recurrence for Lee sphere volumes**:
`leeSphereVolume (n + 1) (r + 1) =
  leeSphereVolume (n + 1) r + leeSphereVolume n (r + 1) + leeSphereVolume n r`. -/
theorem leeSphereVolume_succ_succ (n r : ℕ) :
    leeSphereVolume (n + 1) (r + 1) =
      leeSphereVolume (n + 1) r + leeSphereVolume n (r + 1) + leeSphereVolume n r := by
  have hd := doubleLeeSphereVolume_eq_add_leeSphereVolume (by omega : 1 ≤ n + 1) r
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub] at hd
  have hlhs : leeSphereVolume (n + 1) r + leeSphereVolume n r = doubleLeeSphereVolume (n + 1) r :=
    hd.symm
  rw [add_right_comm, hlhs]
  set N := n + r + 2
  rw [leeSphereVolume_eq_sum_range (n + 1) (r + 1) (N + 1) (by omega),
    leeSphereVolume_eq_sum_range n (r + 1) (N + 1) (by omega),
    doubleLeeSphereVolume_eq_sum_range (by omega : 1 ≤ n + 1) r N (by omega),
    Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N]
  simp only [Nat.add_sub_cancel, pow_zero, Nat.choose_zero_right, mul_one]
  have hsum : ∑ i ∈ Finset.range N,
      2 ^ (i + 1) * (n + 1).choose (i + 1) * (r + 1).choose (i + 1) =
      (∑ i ∈ Finset.range N, 2 ^ (i + 1) * n.choose i * (r + 1).choose (i + 1)) +
      (∑ i ∈ Finset.range N, 2 ^ (i + 1) * n.choose (i + 1) * (r + 1).choose (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.choose_succ_succ n i]; ring
  omega

/-- At radius `2`, `leeSphereVolume n 2 = 2 * n ^ 2 + 2 * n + 1`. -/
theorem leeSphereVolume_two_right (n : ℕ) :
    leeSphereVolume n 2 = 2 * n ^ 2 + 2 * n + 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [leeSphereVolume_succ_succ m 1, leeSphereVolume_one_right, leeSphereVolume_one_right, ih]
    ring

/-- Closed-form volume of a radius-`2` double Lee sphere (`1 ≤ n`):
`doubleLeeSphereVolume n 2 = 4 * n ^ 2 + 2`. -/
theorem doubleLeeSphereVolume_two (n : ℕ) (hn : 1 ≤ n) :
    doubleLeeSphereVolume n 2 = 4 * n ^ 2 + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [doubleLeeSphereVolume_eq_add_leeSphereVolume hn 2, Nat.add_sub_cancel,
    leeSphereVolume_two_right, leeSphereVolume_two_right]
  ring

private lemma leeNorm_cons {n : ℕ} (a : ℤ) (x : Fin n → ℤ) :
    leeNorm (Fin.cons a x) = a.natAbs + leeNorm x := by
  rw [leeNorm_def, leeNorm_def, Fin.sum_univ_succ]; simp

private lemma card_leeSphere_zero :
    ∀ n r : ℕ, #(leeSphere (0 : Fin n → ℤ) r) = leeSphereVolume n r
  | 0, r => by
    have heq : leeSphere (0 : Fin 0 → ℤ) r = {0} := by
      ext y; simp [Subsingleton.elim y 0]
    rw [heq, Finset.card_singleton, leeSphereVolume_zero_left]
  | n + 1, 0 => by
    rw [leeSphere_zero_right, Finset.card_singleton, leeSphereVolume_zero_right]
  | n + 1, r + 1 => by
    set B₁ := leeSphere (0 : Fin (n + 1) → ℤ) (r + 1)
    set B₀ := leeSphere (0 : Fin (n + 1) → ℤ) r
    have hpos : #{x ∈ B₁ | 0 < x 0} = #{y ∈ B₀ | 0 ≤ y 0} := by
      refine Finset.card_nbij' (fun x ↦ Function.update x 0 (x 0 - 1))
        (fun y ↦ Function.update y 0 (y 0 + 1)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_coe, mem_filter, mem_leeSphere, leeDist_zero_left] at hx ⊢
        have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        have hupd : Function.update x 0 (x 0 - 1) = Fin.cons (x 0 - 1) (Fin.tail x) := by
          ext i; cases i using Fin.cases <;> simp [Fin.tail]
        have hnorm := hx.1; rw [hcons, leeNorm_cons] at hnorm
        dsimp only; rw [hupd, leeNorm_cons]; simp only [Fin.cons_zero]; omega
      · intro y hy
        rw [mem_coe, mem_filter, mem_leeSphere, leeDist_zero_left] at hy ⊢
        have hcons : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
        have hupd : Function.update y 0 (y 0 + 1) = Fin.cons (y 0 + 1) (Fin.tail y) := by
          ext i; cases i using Fin.cases <;> simp [Fin.tail]
        have hnorm := hy.1; rw [hcons, leeNorm_cons] at hnorm
        dsimp only; rw [hupd, leeNorm_cons]; simp only [Fin.cons_zero]; omega
      · intro x _; ext i; by_cases hi : i = 0 <;> simp [hi]
      · intro y _; ext i; by_cases hi : i = 0 <;> simp [hi]
    have hneg : #{x ∈ B₁ | x 0 < 0} = #{y ∈ B₀ | y 0 ≤ 0} := by
      refine Finset.card_nbij' (fun x ↦ Function.update x 0 (x 0 + 1))
        (fun y ↦ Function.update y 0 (y 0 - 1)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_coe, mem_filter, mem_leeSphere, leeDist_zero_left] at hx ⊢
        have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        have hupd : Function.update x 0 (x 0 + 1) = Fin.cons (x 0 + 1) (Fin.tail x) := by
          ext i; cases i using Fin.cases <;> simp [Fin.tail]
        have hnorm := hx.1; rw [hcons, leeNorm_cons] at hnorm
        dsimp only; rw [hupd, leeNorm_cons]; simp only [Fin.cons_zero]; omega
      · intro y hy
        rw [mem_coe, mem_filter, mem_leeSphere, leeDist_zero_left] at hy ⊢
        have hcons : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
        have hupd : Function.update y 0 (y 0 - 1) = Fin.cons (y 0 - 1) (Fin.tail y) := by
          ext i; cases i using Fin.cases <;> simp [Fin.tail]
        have hnorm := hy.1; rw [hcons, leeNorm_cons] at hnorm
        dsimp only; rw [hupd, leeNorm_cons]; simp only [Fin.cons_zero]; omega
      · intro x _; ext i; by_cases hi : i = 0 <;> simp [hi]
      · intro y _; ext i; by_cases hi : i = 0 <;> simp [hi]
    have hzero_slice (R : ℕ) :
        #{x ∈ leeSphere (0 : Fin (n + 1) → ℤ) R | x 0 = 0} =
          #(leeSphere (0 : Fin n → ℤ) R) := by
      refine Finset.card_nbij' Fin.tail (fun z : Fin n → ℤ ↦ Fin.cons (0 : ℤ) z) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_coe, mem_filter, mem_leeSphere, leeDist_zero_left] at hx
        rw [mem_coe, mem_leeSphere, leeDist_zero_left]
        have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        have hx0 := hx.1
        rw [hcons, hx.2, leeNorm_cons, Int.natAbs_zero, zero_add] at hx0
        exact hx0
      · intro z hz
        rw [mem_coe, mem_leeSphere, leeDist_zero_left] at hz
        rw [mem_coe, mem_filter, mem_leeSphere, leeDist_zero_left, leeNorm_cons]
        exact ⟨by simpa using hz, rfl⟩
      · intro x hx
        rw [mem_coe, mem_filter] at hx
        conv_rhs => rw [← Fin.cons_self_tail x]
        rw [hx.2]
      · intro z _; simp
    have hsplit₁ : #B₁ = #{x ∈ B₁ | 0 < x 0} + #{x ∈ B₁ | x 0 = 0} + #{x ∈ B₁ | x 0 < 0} := by
      have hp1 : #{x ∈ B₁ | 0 < x 0} + #{x ∈ B₁ | ¬ 0 < x 0} = #B₁ :=
        Finset.card_filter_add_card_filter_not _
      have hp2 : {x ∈ B₁ | ¬ 0 < x 0} = {x ∈ B₁ | x 0 = 0} ∪ {x ∈ B₁ | x 0 < 0} := by
        ext x; simp only [mem_filter, Finset.mem_union]
        by_cases hxB : x ∈ B₁ <;> simp [hxB]; omega
      have hdisj : Disjoint {x ∈ B₁ | x 0 = 0} {x ∈ B₁ | x 0 < 0} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [mem_filter] at hx1 hx2; omega
      rw [hp2, card_union_of_disjoint hdisj] at hp1; omega
    have hsplit₀ : #{y ∈ B₀ | 0 ≤ y 0} + #{y ∈ B₀ | y 0 ≤ 0} = #B₀ + #{y ∈ B₀ | y 0 = 0} := by
      have hp1 : #{y ∈ B₀ | 0 ≤ y 0} + #{y ∈ B₀ | ¬ 0 ≤ y 0} = #B₀ :=
        Finset.card_filter_add_card_filter_not _
      have hp2 : {y ∈ B₀ | y 0 ≤ 0} = {y ∈ B₀ | y 0 = 0} ∪ {y ∈ B₀ | ¬ 0 ≤ y 0} := by
        ext y; simp only [mem_filter, Finset.mem_union]
        by_cases hyB : y ∈ B₀ <;> simp [hyB]; omega
      have hdisj : Disjoint {y ∈ B₀ | y 0 = 0} {y ∈ B₀ | ¬ 0 ≤ y 0} := by
        rw [Finset.disjoint_left]; intro y hy1 hy2; rw [mem_filter] at hy1 hy2; omega
      rw [hp2, card_union_of_disjoint hdisj]; omega
    rw [hsplit₁, hpos, hneg, hzero_slice (r + 1),
      show #{y ∈ B₀ | 0 ≤ y 0} + #(leeSphere (0 : Fin n → ℤ) (r + 1)) + #{y ∈ B₀ | y 0 ≤ 0} =
        (#{y ∈ B₀ | 0 ≤ y 0} + #{y ∈ B₀ | y 0 ≤ 0}) + #(leeSphere (0 : Fin n → ℤ) (r + 1)) by ring,
      hsplit₀, hzero_slice r, card_leeSphere_zero (n + 1) r, card_leeSphere_zero n r,
      card_leeSphere_zero n (r + 1), leeSphereVolume_succ_succ]
    ring

/-- **Exact cardinality of closed Lee spheres**: every closed Lee sphere `leeSphere u r` in
`Fin n → ℤ` has cardinality `leeSphereVolume n r`. -/
@[simp] theorem card_leeSphere {n : ℕ} (u : Fin n → ℤ) (r : ℕ) :
    #(leeSphere u r) = leeSphereVolume n r := by
  rw [← image_add_right_leeSphere_zero u r,
    Finset.card_image_of_injective _ (add_left_injective u), card_leeSphere_zero]

private lemma card_doubleLeeSphere_std (n r : ℕ) :
    #(doubleLeeSphere (0 : Fin (n + 1) → ℤ) (Pi.single 0 1) r) =
      doubleLeeSphereVolume (n + 1) r := by
  have hunion : doubleLeeSphere (0 : Fin (n + 1) → ℤ) (Pi.single 0 1) r =
      leeSphere (0 : Fin (n + 1) → ℤ) r ∪
        (leeSphere (Pi.single 0 1) r \ leeSphere (0 : Fin (n + 1) → ℤ) r) := by
    rw [doubleLeeSphere_def, Finset.union_sdiff_self_eq_union]
  have hdisj : Disjoint (leeSphere (0 : Fin (n + 1) → ℤ) r)
      (leeSphere (Pi.single 0 1) r \ leeSphere (0 : Fin (n + 1) → ℤ) r) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 hx
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_leeSphere,
    doubleLeeSphereVolume_eq_add_leeSphereVolume (Nat.succ_pos n) r, Nat.succ_sub_one]
  congr 1
  rw [← card_leeSphere (0 : Fin n → ℤ) r]
  refine Finset.card_nbij' (Fin.tail : (Fin (n + 1) → ℤ) → Fin n → ℤ)
    (fun z : Fin n → ℤ ↦ Fin.cons ((r : ℤ) - (leeNorm z : ℤ) + 1) z) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, Finset.mem_sdiff, mem_leeSphere, mem_leeSphere] at hx
    rw [mem_coe, mem_leeSphere, leeDist_zero_left]
    have he1 : Pi.single (0 : Fin (n + 1)) (1 : ℤ) - x = Fin.cons (1 - x 0) (-Fin.tail x) := by
      ext i; cases i using Fin.cases <;> simp [Fin.tail]
    have h1 : leeDist (Pi.single 0 1) x ≤ r := hx.1
    rw [leeDist_def, he1, leeNorm_cons, leeNorm_neg] at h1
    omega
  · intro z hz
    rw [mem_coe, mem_leeSphere, leeDist_zero_left] at hz
    rw [mem_coe, Finset.mem_sdiff, mem_leeSphere, mem_leeSphere, leeDist_zero_left]
    set a : ℤ := (r : ℤ) - (leeNorm z : ℤ) + 1
    have he1 : Pi.single (0 : Fin (n + 1)) (1 : ℤ) - Fin.cons (α := fun _ ↦ ℤ) a z =
        Fin.cons (α := fun _ ↦ ℤ) (1 - a) (-z) := by
      ext i; cases i using Fin.cases <;> simp
    rw [leeDist_def, he1, leeNorm_cons, leeNorm_neg, leeNorm_cons]
    omega
  · intro x hx
    rw [mem_coe, Finset.mem_sdiff, mem_leeSphere, mem_leeSphere, leeDist_zero_left] at hx
    have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have he1 : Pi.single (0 : Fin (n + 1)) (1 : ℤ) - x = Fin.cons (1 - x 0) (-Fin.tail x) := by
      ext i; cases i using Fin.cases <;> simp [Fin.tail]
    have h1 := hx.1; have h2 := hx.2
    rw [leeDist_def, he1, leeNorm_cons, leeNorm_neg] at h1
    rw [hcons, leeNorm_cons] at h2
    have hx0 : x 0 = (r : ℤ) - (leeNorm (Fin.tail x) : ℤ) + 1 := by omega
    conv_rhs => rw [hcons]
    rw [hx0]
  · intro z _; simp

/-- **Exact cardinality of double Lee spheres**: for `1 ≤ n` and any centers `u, v : Fin n → ℤ`
satisfying `leeDist u v = 1`, `#(doubleLeeSphere u v r) = doubleLeeSphereVolume n r`. -/
theorem card_doubleLeeSphere {n : ℕ} (hn : 1 ≤ n) {u v : Fin n → ℤ} (huv : leeDist u v = 1)
    (r : ℕ) : #(doubleLeeSphere u v r) = doubleLeeSphereVolume n r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hex : ∃ i₀ : Fin (m + 1), (u i₀ - v i₀).natAbs = 1 ∧ ∀ j ≠ i₀, u j = v j := by
    have hpos : ∃ i₀ : Fin (m + 1), u i₀ ≠ v i₀ := by
      by_contra hall; push Not at hall; rw [funext hall, leeDist_self] at huv; omega
    obtain ⟨i₀, hi₀⟩ := hpos
    have hsum := huv
    rw [leeDist_def, leeNorm_def, ← Finset.add_sum_erase _ _ (mem_univ i₀), Pi.sub_apply] at hsum
    have hge1 : 1 ≤ (u i₀ - v i₀).natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hi₀))
    have hrest0 : ∑ x ∈ univ.erase i₀, ((u - v) x).natAbs = 0 := by omega
    refine ⟨i₀, by omega, fun j hj ↦ sub_eq_zero.mp (Int.natAbs_eq_zero.mp ?_)⟩
    exact (Finset.sum_eq_zero_iff.mp hrest0) j (mem_erase.mpr ⟨hj, mem_univ j⟩)
  obtain ⟨i₀, hi₀_abs, hi₀_eq⟩ := hex
  wlog hlt : u i₀ < v i₀ generalizing u v
  · have hgt : v i₀ < u i₀ := by omega
    rw [doubleLeeSphere_comm]
    exact this (leeDist_comm u v ▸ huv) (by omega) (fun j hj ↦ (hi₀_eq j hj).symm) hgt
  have hv_eq : v = u + Pi.single i₀ 1 := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp; omega
    · simp [hj, hi₀_eq j hj]
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i₀ 0
  let φ : (Fin (m + 1) → ℤ) ≃ (Fin (m + 1) → ℤ) :=
    { toFun := fun z ↦ u + Equiv.arrowCongr σ (Equiv.refl ℤ) z
      invFun := fun w ↦ Equiv.arrowCongr σ.symm (Equiv.refl ℤ) (w - u)
      left_inv := fun z ↦ by ext j; simp
      right_inv := fun w ↦ by ext j; simp }
  have hnorm_swap (z : Fin (m + 1) → ℤ) :
      leeNorm (Equiv.arrowCongr σ (Equiv.refl ℤ) z) = leeNorm z := by
    rw [leeNorm_def, leeNorm_def]
    exact Equiv.sum_comp σ.symm (fun i ↦ (z i).natAbs)
  have hφ_zero : φ 0 = u := by ext j; simp [φ]
  have hφ_e0 : φ (Pi.single 0 1) = v := by
    rw [hv_eq]; ext j
    simp only [φ, Equiv.coe_fn_mk, Pi.add_apply, Equiv.arrowCongr_apply, add_right_inj]
    by_cases hj : j = i₀
    · subst hj; simp [σ]
    · have hne : σ.symm j ≠ 0 := fun h0 ↦ hj (by simpa [σ] using congrArg σ h0)
      simp [hj, hne]
  have hdist_φ (a b : Fin (m + 1) → ℤ) : leeDist (φ a) (φ b) = leeDist a b := by
    simp only [φ, Equiv.coe_fn_mk, leeDist_add_left]
    rw [leeDist_def, leeDist_def]
    have hsub : Equiv.arrowCongr σ (Equiv.refl ℤ) a - Equiv.arrowCongr σ (Equiv.refl ℤ) b =
        Equiv.arrowCongr σ (Equiv.refl ℤ) (a - b) := rfl
    rw [hsub, hnorm_swap]
  have hbij : #(doubleLeeSphere (0 : Fin (m + 1) → ℤ) (Pi.single 0 1) r) =
      #(doubleLeeSphere u v r) := by
    refine Finset.card_nbij' φ φ.symm ?_ ?_ (fun _ _ ↦ φ.symm_apply_apply _)
      (fun _ _ ↦ φ.apply_symm_apply _)
    · intro x hx
      rw [mem_coe, mem_doubleLeeSphere] at hx ⊢
      rw [← hφ_zero, ← hφ_e0, hdist_φ, hdist_φ]; exact hx
    · intro y hy
      rw [mem_coe, mem_doubleLeeSphere] at hy ⊢
      have h1 : leeDist 0 (φ.symm y) = leeDist u y := by
        rw [← hdist_φ 0 (φ.symm y), hφ_zero, φ.apply_symm_apply]
      have h2 : leeDist (Pi.single 0 1) (φ.symm y) = leeDist v y := by
        rw [← hdist_φ (Pi.single 0 1) (φ.symm y), hφ_e0, φ.apply_symm_apply]
      rwa [h1, h2]
  rw [← hbij, card_doubleLeeSphere_std]

end SpheresAndVolumes

/-! ### 3. Transversals, $\mathbb{Z}^n$-tilings, perfect Lee codes, and Golomb–Welch conjecture -/

section TilingsAndPerfectCodes

/-- A set `T : Set α` is a transversal of an indexed family `S : ι → Set α` if each `T ∩ S i` is a
singleton and `T ∩ S i ≠ T ∩ S j` for all `i ≠ j`. -/
def IsSetTransversal {α ι : Type*} (T : Set α) (S : ι → Set α) : Prop :=
  (∀ i : ι, ∃! x : α, x ∈ T ∧ x ∈ S i) ∧ Pairwise fun i j : ι ↦ T ∩ S i ≠ T ∩ S j

/-- Definitional expansion of `PaperLib.InformationTheory.IsSetTransversal`. -/
theorem isSetTransversal_def {α ι : Type*} (T : Set α) (S : ι → Set α) :
    IsSetTransversal T S =
      ((∀ i : ι, ∃! x : α, x ∈ T ∧ x ∈ S i) ∧
        Pairwise fun i j : ι ↦ T ∩ S i ≠ T ∩ S j) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsSetTransversal`. -/
theorem isSetTransversal_iff {α ι : Type*} {T : Set α} {S : ι → Set α} :
    IsSetTransversal T S ↔
      (∀ i : ι, ∃! x : α, x ∈ T ∧ x ∈ S i) ∧ Pairwise fun i j : ι ↦ T ∩ S i ≠ T ∩ S j := by
  rfl

/-- For a pairwise disjoint family `S`, the distinct-intersections condition in `IsSetTransversal`
is automatic from `∀ i, ∃! x, x ∈ T ∧ x ∈ S i`. -/
theorem isSetTransversal_iff_of_pairwiseDisjoint {α ι : Type*} {T : Set α} {S : ι → Set α}
    (hdisj : Pairwise fun i j : ι ↦ Disjoint (S i) (S j)) :
    IsSetTransversal T S ↔ ∀ i : ι, ∃! x : α, x ∈ T ∧ x ∈ S i := by
  rw [isSetTransversal_iff, and_iff_left_iff_imp]
  intro hex i j hij heq
  obtain ⟨x, hx, -⟩ := hex i
  have hx' : x ∈ T ∩ S j := heq ▸ hx
  exact Set.disjoint_left.mp (hdisj hij) hx.2 hx'.2

/-- A subset `T ⊆ Fin n → ℤ` forms a $\mathbb{Z}^n$-tiling by translates of a finite tile
`V : Finset (Fin n → ℤ)` (`IsZznTiling V T`) if every `x : Fin n → ℤ` has a unique representation
`x = v + t` with `v ∈ V` and `t ∈ T`. -/
def IsZznTiling {n : ℕ} (V : Finset (Fin n → ℤ)) (T : Set (Fin n → ℤ)) : Prop :=
  ∀ x : Fin n → ℤ, ∃! p : (Fin n → ℤ) × (Fin n → ℤ), p.1 ∈ V ∧ p.2 ∈ T ∧ p.1 + p.2 = x

/-- Definitional expansion of `PaperLib.InformationTheory.IsZznTiling`. -/
theorem isZznTiling_def {n : ℕ} (V : Finset (Fin n → ℤ)) (T : Set (Fin n → ℤ)) :
    IsZznTiling V T =
      (∀ x : Fin n → ℤ, ∃! p : (Fin n → ℤ) × (Fin n → ℤ),
        p.1 ∈ V ∧ p.2 ∈ T ∧ p.1 + p.2 = x) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsZznTiling`. -/
theorem isZznTiling_iff {n : ℕ} {V : Finset (Fin n → ℤ)}
    {T : Set (Fin n → ℤ)} :
    IsZznTiling V T ↔
      ∀ x : Fin n → ℤ, ∃! p : (Fin n → ℤ) × (Fin n → ℤ),
        p.1 ∈ V ∧ p.2 ∈ T ∧ p.1 + p.2 = x := by
  rfl

/-- Unique-translate characterization of `IsZznTiling`: every `x : Fin n → ℤ` satisfies `x - t ∈ V`
for a unique center `t ∈ T`. -/
theorem isZznTiling_iff_existsUnique_translate {n : ℕ} {V : Finset (Fin n → ℤ)}
    {T : Set (Fin n → ℤ)} :
    IsZznTiling V T ↔ ∀ x : Fin n → ℤ, ∃! t : Fin n → ℤ, t ∈ T ∧ x - t ∈ V := by
  rw [isZznTiling_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨⟨v, t⟩, ⟨hv, ht, hvt⟩, huniq⟩ := h
    have hsub : x - t = v := by rw [← hvt, add_sub_cancel_right]
    refine ⟨t, ⟨ht, hsub ▸ hv⟩, fun t' ⟨ht', hxt'⟩ ↦ ?_⟩
    have heq := huniq (x - t', t') ⟨hxt', ht', sub_add_cancel x t'⟩
    exact congrArg Prod.snd heq
  · obtain ⟨t, ⟨ht, hxt⟩, huniq⟩ := h
    refine ⟨(x - t, t), ⟨hxt, ht, sub_add_cancel x t⟩, fun ⟨v', t'⟩ ⟨hv', ht', hvt'⟩ ↦ ?_⟩
    have hsub' : x - t' = v' := by rw [← hvt', add_sub_cancel_right]
    have htt' : t' = t := huniq t' ⟨ht', hsub' ▸ hv'⟩
    subst htt'
    exact Prod.ext hsub'.symm rfl

/-- Disjoint-translates covering characterization of `IsZznTiling V T`: the translated tiles
`V + t` (`t ∈ T`) are pairwise disjoint and cover `Set.univ`. -/
theorem isZznTiling_iff_pairwiseDisjoint_and_cover {n : ℕ} {V : Finset (Fin n → ℤ)}
    {T : Set (Fin n → ℤ)} :
    IsZznTiling V T ↔
      T.PairwiseDisjoint (fun t ↦ V.image (· + t)) ∧
        (⋃ t ∈ T, (V.image (· + t) : Set (Fin n → ℤ))) = Set.univ := by
  rw [isZznTiling_iff_existsUnique_translate, Set.eq_univ_iff_forall]
  have hmem (x t : Fin n → ℤ) : x ∈ V.image (· + t) ↔ x - t ∈ V := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨v, hv, hvt⟩ ↦ by subst hvt; simpa using hv,
      fun h ↦ ⟨x - t, h, sub_add_cancel x t⟩⟩
  constructor
  · intro h
    refine ⟨fun t₁ ht₁ t₂ ht₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_, fun x ↦ ?_⟩
    · obtain ⟨_, -, huniq⟩ := h x
      exact (huniq t₁ ⟨ht₁, (hmem x t₁).mp hx₁⟩).trans
        (huniq t₂ ⟨ht₂, (hmem x t₂).mp hx₂⟩).symm
    · obtain ⟨t, ⟨ht, hxt⟩, -⟩ := h x
      exact Set.mem_iUnion₂.mpr ⟨t, ht, mem_coe.mpr ((hmem x t).mpr hxt)⟩
  · rintro ⟨hdisj, hcov⟩ x
    obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.mp (hcov x)
    refine ⟨t, ⟨ht, (hmem x t).mp (mem_coe.mp hx)⟩, fun t' ⟨ht', hxt'⟩ ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj ht' ht hne) ((hmem x t').mpr hxt') (mem_coe.mp hx)

/-- An additive subgroup `L : AddSubgroup (Fin n → ℤ)` forms a lattice tiling of $\mathbb{Z}^n$ by
`V` if `(L : Set (Fin n → ℤ))` tiles $\mathbb{Z}^n$ by `V`. -/
def IsLatticeTiling {n : ℕ} (V : Finset (Fin n → ℤ)) (L : AddSubgroup (Fin n → ℤ)) : Prop :=
  IsZznTiling V (L : Set (Fin n → ℤ))

/-- Definitional expansion of `PaperLib.InformationTheory.IsLatticeTiling`. -/
theorem isLatticeTiling_def {n : ℕ} (V : Finset (Fin n → ℤ)) (L : AddSubgroup (Fin n → ℤ)) :
    IsLatticeTiling V L = IsZznTiling V (L : Set (Fin n → ℤ)) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsLatticeTiling`. -/
@[simp, grind =] theorem isLatticeTiling_iff {n : ℕ} {V : Finset (Fin n → ℤ)}
    {L : AddSubgroup (Fin n → ℤ)} :
    IsLatticeTiling V L ↔ IsZznTiling V (L : Set (Fin n → ℤ)) := by
  rfl

/-- A subset `C ⊆ Fin n → ℤ` is an `r`-perfect Lee code (`PL(n, r)`) if the closed radius-`r` Lee
spheres centered at `C` are pairwise disjoint and cover `Fin n → ℤ`. -/
def IsPerfectLeeCode {n : ℕ} (C : Set (Fin n → ℤ)) (r : ℕ) : Prop :=
  C.PairwiseDisjoint (fun c ↦ leeSphere c r) ∧ ∀ x : Fin n → ℤ, ∃ c ∈ C, x ∈ leeSphere c r

/-- Definitional expansion of `PaperLib.InformationTheory.IsPerfectLeeCode`. -/
theorem isPerfectLeeCode_def {n : ℕ} (C : Set (Fin n → ℤ)) (r : ℕ) :
    IsPerfectLeeCode C r =
      (C.PairwiseDisjoint (fun c ↦ leeSphere c r) ∧
        ∀ x : Fin n → ℤ, ∃ c ∈ C, x ∈ leeSphere c r) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsPerfectLeeCode`. -/
theorem isPerfectLeeCode_iff {n : ℕ} {C : Set (Fin n → ℤ)} {r : ℕ} :
    IsPerfectLeeCode C r ↔
      C.PairwiseDisjoint (fun c ↦ leeSphere c r) ∧
        ∀ x : Fin n → ℤ, ∃ c ∈ C, x ∈ leeSphere c r := by
  rfl

/-- Unique-decoding characterization of `IsPerfectLeeCode`: `C` is `r`-perfect if and only if every
point `x : Fin n → ℤ` lies within Lee distance `r` of a unique codeword `c ∈ C`. -/
theorem isPerfectLeeCode_iff_existsUnique {n : ℕ} {C : Set (Fin n → ℤ)} {r : ℕ} :
    IsPerfectLeeCode C r ↔ ∀ x : Fin n → ℤ, ∃! c : Fin n → ℤ, c ∈ C ∧ leeDist c x ≤ r := by
  rw [isPerfectLeeCode_iff]
  constructor
  · rintro ⟨hdisj, hcov⟩ x
    obtain ⟨c, hc, hx⟩ := hcov x
    exact ⟨c, ⟨hc, mem_leeSphere.mp hx⟩, fun c' ⟨hc', hx'⟩ ↦
      by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hc' hc hne)
        (mem_leeSphere.mpr hx') hx⟩
  · intro h
    refine ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_, fun x ↦ ?_⟩
    · obtain ⟨_, -, huniq⟩ := h x
      exact (huniq c₁ ⟨hc₁, mem_leeSphere.mp hx₁⟩).trans
        (huniq c₂ ⟨hc₂, mem_leeSphere.mp hx₂⟩).symm
    · obtain ⟨c, ⟨hc, hx⟩, -⟩ := h x
      exact ⟨c, hc, mem_leeSphere.mpr hx⟩

/-- Every `r`-perfect Lee code is nonempty. -/
theorem IsPerfectLeeCode.nonempty {n : ℕ} {C : Set (Fin n → ℤ)} {r : ℕ}
    (h : IsPerfectLeeCode C r) : C.Nonempty :=
  let ⟨c, hc, _⟩ := h.2 0; ⟨c, hc⟩

/-- **Tiling equivalence for perfect Lee codes**: `IsPerfectLeeCode C r` holds if and only if `C`
tiles $\mathbb{Z}^n$ by `leeSphere 0 r`. -/
theorem isPerfectLeeCode_iff_isZznTiling {n : ℕ} {C : Set (Fin n → ℤ)} {r : ℕ} :
    IsPerfectLeeCode C r ↔ IsZznTiling (leeSphere (0 : Fin n → ℤ) r) C := by
  rw [isPerfectLeeCode_iff_existsUnique, isZznTiling_iff_existsUnique_translate]
  refine forall_congr' fun x ↦ existsUnique_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [mem_leeSphere, leeDist_zero_left, leeDist_comm, leeDist_def]

/-- **Golomb–Welch Conjecture (1970)**: for all integers $n \ge 3$ and $r \ge 2$, there does not
exist an $r$-perfect Lee code in $\mathbb{Z}^n$.

Reference: S. W. Golomb and L. R. Welch, *"Perfect codes in the Lee metric and the packing of
polyominoes"*, SIAM J. Appl. Math. 18(2), 302–317 (1970). -/
def GolombWelchConjecture : Prop :=
  ∀ n r : ℕ, 3 ≤ n → 2 ≤ r → ¬ ∃ C : Set (Fin n → ℤ), IsPerfectLeeCode C r

/-- Definitional expansion of `PaperLib.InformationTheory.GolombWelchConjecture`. -/
theorem golombWelchConjecture_def :
    GolombWelchConjecture =
      (∀ n r : ℕ, 3 ≤ n → 2 ≤ r → ¬ ∃ C : Set (Fin n → ℤ), IsPerfectLeeCode C r) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.GolombWelchConjecture`. -/
theorem golombWelchConjecture_iff :
    GolombWelchConjecture ↔
      ∀ n r : ℕ, 3 ≤ n → 2 ≤ r → ¬ ∃ C : Set (Fin n → ℤ), IsPerfectLeeCode C r := by
  rfl

end TilingsAndPerfectCodes

/-! ### 4. Diameter Lee codes, Lee anticodes, and extremal anticode cardinality -/

section DiamCodesAndAnticodes

/-- A subset `C ⊆ Fin n → ℤ` is a diameter-`d` Lee code (`IsLeeDiamCode C d`) if every pair of
distinct codewords `u, v ∈ C` satisfies `d ≤ leeDist u v`. -/
def IsLeeDiamCode {n : ℕ} (C : Set (Fin n → ℤ)) (d : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ leeDist u v

/-- Definitional expansion of `PaperLib.InformationTheory.IsLeeDiamCode`. -/
theorem isLeeDiamCode_def {n : ℕ} (C : Set (Fin n → ℤ)) (d : ℕ) :
    IsLeeDiamCode C d = (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ leeDist u v) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsLeeDiamCode`. -/
theorem isLeeDiamCode_iff {n : ℕ} {C : Set (Fin n → ℤ)} {d : ℕ} :
    IsLeeDiamCode C d ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ leeDist u v := by
  rfl

/-- Antitonicity of `IsLeeDiamCode` in the minimum-distance threshold `d`. -/
theorem IsLeeDiamCode.anti {n : ℕ} {C : Set (Fin n → ℤ)} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hC : IsLeeDiamCode C d₂) : IsLeeDiamCode C d₁ :=
  fun u hu v hv hne ↦ hd.trans (hC u hu v hv hne)

/-- Antitonicity of `IsLeeDiamCode` under code subsets. -/
theorem IsLeeDiamCode.subset {n : ℕ} {C₁ C₂ : Set (Fin n → ℤ)} {d : ℕ}
    (hC : IsLeeDiamCode C₂ d) (hsub : C₁ ⊆ C₂) : IsLeeDiamCode C₁ d :=
  fun u hu v hv hne ↦ hC u (hsub hu) v (hsub hv) hne

/-- For an additive subgroup `L : AddSubgroup (Fin n → ℤ)`, `IsLeeDiamCode (L : Set _) d` is
equivalent to every nonzero codeword having Lee norm at least `d`. -/
theorem isLeeDiamCode_coe_addSubgroup_iff {n : ℕ} {L : AddSubgroup (Fin n → ℤ)} {d : ℕ} :
    IsLeeDiamCode (L : Set (Fin n → ℤ)) d ↔ ∀ c ∈ L, c ≠ 0 → d ≤ leeNorm c := by
  rw [isLeeDiamCode_iff]
  refine ⟨fun h c hc hne ↦ by simpa using h c hc 0 L.zero_mem hne,
    fun h u hu v hv hne ↦ h (u - v) (L.sub_mem hu hv) (sub_ne_zero.mpr hne)⟩

/-- **Sphere-packing equivalence for Lee distance**: the closed radius-`r` Lee spheres around `C`
are pairwise disjoint if and only if `IsLeeDiamCode C (2 * r + 1)`. -/
theorem pairwiseDisjoint_leeSphere_iff_isLeeDiamCode {n : ℕ} {C : Set (Fin n → ℤ)} {r : ℕ} :
    C.PairwiseDisjoint (fun c ↦ leeSphere c r) ↔ IsLeeDiamCode C (2 * r + 1) := by
  rw [isLeeDiamCode_iff]
  constructor
  · intro hdisj u hu v hv hne
    by_contra hlt; push Not at hlt
    have hle : leeDist u v ≤ r + r := by omega
    obtain ⟨w, huw, hwv⟩ := exists_leeDist_le_and_leeDist_le hle
    exact Finset.disjoint_left.mp (hdisj hu hv hne)
      (mem_leeSphere.mpr huw) (mem_leeSphere.mpr (leeDist_comm w v ▸ hwv))
  · intro hd u hu v hv hne
    refine Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_
    rw [mem_leeSphere] at hxu hxv
    have htri := leeDist_triangle u x v
    have hle := hd u hu v hv hne
    rw [leeDist_comm v x] at hxv
    omega

/-- Every `r`-perfect Lee code has pairwise Lee distance at least `2 * r + 1`. -/
theorem IsPerfectLeeCode.isLeeDiamCode {n : ℕ} {C : Set (Fin n → ℤ)} {r : ℕ}
    (h : IsPerfectLeeCode C r) : IsLeeDiamCode C (2 * r + 1) :=
  pairwiseDisjoint_leeSphere_iff_isLeeDiamCode.mp h.1

/-- A finite set `A : Finset (Fin n → ℤ)` is a Lee `m`-anticode (`IsLeeAnticode A m`) if its Lee
diameter is at most `m`, i.e., `leeDist u v ≤ m` for all `u, v ∈ A`. -/
def IsLeeAnticode {n : ℕ} (A : Finset (Fin n → ℤ)) (m : ℕ) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, leeDist u v ≤ m

/-- Definitional expansion of `PaperLib.InformationTheory.IsLeeAnticode`. -/
theorem isLeeAnticode_def {n : ℕ} (A : Finset (Fin n → ℤ)) (m : ℕ) :
    IsLeeAnticode A m = (∀ u ∈ A, ∀ v ∈ A, leeDist u v ≤ m) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsLeeAnticode`. -/
theorem isLeeAnticode_iff {n : ℕ} {A : Finset (Fin n → ℤ)} {m : ℕ} :
    IsLeeAnticode A m ↔ ∀ u ∈ A, ∀ v ∈ A, leeDist u v ≤ m := by
  rfl

/-- The empty set is a Lee `m`-anticode for every `m`. -/
theorem isLeeAnticode_empty {n : ℕ} (m : ℕ) : IsLeeAnticode (∅ : Finset (Fin n → ℤ)) m := by
  simp [isLeeAnticode_iff]

/-- Every singleton `{x}` is a Lee `m`-anticode for every `m`. -/
theorem isLeeAnticode_singleton {n : ℕ} (x : Fin n → ℤ) (m : ℕ) :
    IsLeeAnticode ({x} : Finset (Fin n → ℤ)) m := by
  simp [isLeeAnticode_iff]

/-- Monotonicity of `IsLeeAnticode` in the diameter bound `m`. -/
theorem IsLeeAnticode.mono {n : ℕ} {A : Finset (Fin n → ℤ)} {m₁ m₂ : ℕ}
    (hA : IsLeeAnticode A m₁) (hm : m₁ ≤ m₂) : IsLeeAnticode A m₂ :=
  fun u hu v hv ↦ (hA u hu v hv).trans hm

/-- Antitonicity of `IsLeeAnticode` under subsets. -/
theorem IsLeeAnticode.subset {n : ℕ} {A B : Finset (Fin n → ℤ)} {m : ℕ}
    (hB : IsLeeAnticode B m) (hAB : A ⊆ B) : IsLeeAnticode A m :=
  fun u hu v hv ↦ hB u (hAB hu) v (hAB hv)

/-- Translation invariance of `IsLeeAnticode`. -/
theorem IsLeeAnticode.image_add_right {n : ℕ} {A : Finset (Fin n → ℤ)} {m : ℕ}
    (hA : IsLeeAnticode A m) (t : Fin n → ℤ) : IsLeeAnticode (A.image (· + t)) m := by
  intro u hu v hv
  obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
  obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
  simpa using hA u' hu' v' hv'

/-- Every closed Lee sphere `leeSphere u r` is a `(2 * r)`-anticode. -/
theorem isLeeAnticode_leeSphere {n : ℕ} (u : Fin n → ℤ) (r : ℕ) :
    IsLeeAnticode (leeSphere u r) (2 * r) := by
  intro x hx y hy
  rw [mem_leeSphere] at hx hy
  have htri := leeDist_triangle x u y
  rw [leeDist_comm x u] at htri
  omega

/-- Whenever `leeDist u v ≤ 1`, `doubleLeeSphere u v r` is a `(2 * r + 1)`-anticode. -/
theorem isLeeAnticode_doubleLeeSphere {n : ℕ} {u v : Fin n → ℤ} (huv : leeDist u v ≤ 1) (r : ℕ) :
    IsLeeAnticode (doubleLeeSphere u v r) (2 * r + 1) := by
  intro x hx y hy
  rw [mem_doubleLeeSphere] at hx hy
  rcases hx with hux | hvx <;> rcases hy with huy | hvy
  · have htri := leeDist_triangle x u y; rw [leeDist_comm x u] at htri; omega
  · have htri1 := leeDist_triangle x u v; have htri2 := leeDist_triangle x v y
    rw [leeDist_comm x u] at htri1; omega
  · have htri1 := leeDist_triangle x v u; have htri2 := leeDist_triangle x u y
    rw [leeDist_comm x v] at htri1; rw [leeDist_comm v u] at htri1; omega
  · have htri := leeDist_triangle x v y; rw [leeDist_comm x v] at htri; omega

/-- Every Lee `m`-anticode `A` in `Fin n → ℤ` lies inside a radius-`m` Lee sphere around any member
(when nonempty), so `#A ≤ leeSphereVolume n m` unconditionally. -/
theorem IsLeeAnticode.card_le_leeSphereVolume_diam {n : ℕ} {A : Finset (Fin n → ℤ)} {m : ℕ}
    (hA : IsLeeAnticode A m) : #A ≤ leeSphereVolume n m := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [leeSphereVolume_pos n m |>.le]
  · have hsub : A ⊆ leeSphere x₀ m := fun y hy ↦ mem_leeSphere.mpr (hA x₀ hx₀ y hy)
    exact (Finset.card_le_card hsub).trans_eq (card_leeSphere x₀ m)

/-- The maximum cardinality of a Lee `m`-anticode in `Fin n → ℤ`. -/
noncomputable def maxLeeAnticodeCard (n m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (Fin n → ℤ), IsLeeAnticode A m ∧ #A = k}

/-- Definitional expansion of `PaperLib.InformationTheory.maxLeeAnticodeCard`. -/
theorem maxLeeAnticodeCard_def (n m : ℕ) :
    maxLeeAnticodeCard n m =
      sSup {k : ℕ | ∃ A : Finset (Fin n → ℤ), IsLeeAnticode A m ∧ #A = k} := by
  rfl

private lemma bddAbove_leeAnticodeCard_set (n m : ℕ) :
    BddAbove {k : ℕ | ∃ A : Finset (Fin n → ℤ), IsLeeAnticode A m ∧ #A = k} :=
  ⟨leeSphereVolume n m, fun _ ⟨_, hA, hcard⟩ ↦ hcard ▸ hA.card_le_leeSphereVolume_diam⟩

private lemma nonempty_leeAnticodeCard_set (n m : ℕ) :
    ({k : ℕ | ∃ A : Finset (Fin n → ℤ), IsLeeAnticode A m ∧ #A = k}).Nonempty :=
  ⟨1, {0}, isLeeAnticode_singleton 0 m, Finset.card_singleton 0⟩

/-- Every Lee `m`-anticode `A` in `Fin n → ℤ` has cardinality at most `maxLeeAnticodeCard n m`. -/
theorem card_le_maxLeeAnticodeCard {n m : ℕ} {A : Finset (Fin n → ℤ)} (hA : IsLeeAnticode A m) :
    #A ≤ maxLeeAnticodeCard n m :=
  le_csSup (bddAbove_leeAnticodeCard_set n m) ⟨A, hA, rfl⟩

/-- Upper-bound characterization of `maxLeeAnticodeCard n m`. -/
theorem maxLeeAnticodeCard_le_iff {n m k : ℕ} :
    maxLeeAnticodeCard n m ≤ k ↔ ∀ A : Finset (Fin n → ℤ), IsLeeAnticode A m → #A ≤ k := by
  rw [maxLeeAnticodeCard_def,
    csSup_le_iff (bddAbove_leeAnticodeCard_set n m) (nonempty_leeAnticodeCard_set n m)]
  exact ⟨fun h A hA ↦ h #A ⟨A, hA, rfl⟩, fun h _ ⟨A, hA, hcard⟩ ↦ hcard ▸ h A hA⟩

/-- **Attainment of `maxLeeAnticodeCard`**: for every `n, m : ℕ`, there exists a finite Lee
`m`-anticode `A : Finset (Fin n → ℤ)` with `#A = maxLeeAnticodeCard n m`. -/
theorem exists_isLeeAnticode_card_eq_maxLeeAnticodeCard (n m : ℕ) :
    ∃ A : Finset (Fin n → ℤ), IsLeeAnticode A m ∧ #A = maxLeeAnticodeCard n m :=
  Nat.sSup_mem (nonempty_leeAnticodeCard_set n m) (bddAbove_leeAnticodeCard_set n m)

/-- Strict positivity `1 ≤ maxLeeAnticodeCard n m` (from singleton anticodes). -/
theorem maxLeeAnticodeCard_pos (n m : ℕ) : 0 < maxLeeAnticodeCard n m :=
  Nat.lt_of_lt_of_le Nat.one_pos
    (by simpa using card_le_maxLeeAnticodeCard (isLeeAnticode_singleton (0 : Fin n → ℤ) m))

/-- Monotonicity of `maxLeeAnticodeCard n m` in the diameter `m`. -/
theorem maxLeeAnticodeCard_mono (n : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    maxLeeAnticodeCard n m₁ ≤ maxLeeAnticodeCard n m₂ :=
  maxLeeAnticodeCard_le_iff.mpr fun _ hA ↦ card_le_maxLeeAnticodeCard (hA.mono hm)

/-- At diameter `0`, `maxLeeAnticodeCard n 0 = 1`. -/
@[simp] theorem maxLeeAnticodeCard_zero_right (n : ℕ) : maxLeeAnticodeCard n 0 = 1 :=
  le_antisymm
    (maxLeeAnticodeCard_le_iff.mpr fun _ hA ↦
      hA.card_le_leeSphereVolume_diam.trans_eq (leeSphereVolume_zero_right n))
    (maxLeeAnticodeCard_pos n 0)

/-- In dimension `0`, `maxLeeAnticodeCard 0 m = 1`. -/
@[simp] theorem maxLeeAnticodeCard_zero_left (m : ℕ) : maxLeeAnticodeCard 0 m = 1 :=
  le_antisymm
    (maxLeeAnticodeCard_le_iff.mpr fun _ hA ↦
      hA.card_le_leeSphereVolume_diam.trans_eq (leeSphereVolume_zero_left m))
    (maxLeeAnticodeCard_pos 0 m)

/-- Lower bound `leeSphereVolume n r ≤ maxLeeAnticodeCard n (2 * r)` from `leeSphere 0 r`. -/
theorem leeSphereVolume_le_maxLeeAnticodeCard_even (n r : ℕ) :
    leeSphereVolume n r ≤ maxLeeAnticodeCard n (2 * r) := by
  simpa using card_le_maxLeeAnticodeCard (isLeeAnticode_leeSphere (0 : Fin n → ℤ) r)

/-- Lower bound `doubleLeeSphereVolume n r ≤ maxLeeAnticodeCard n (2 * r + 1)` (`1 ≤ n`) from a
unit-separated double Lee sphere. -/
theorem doubleLeeSphereVolume_le_maxLeeAnticodeCard_odd {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    doubleLeeSphereVolume n r ≤ maxLeeAnticodeCard n (2 * r + 1) := by
  have huv : leeDist (0 : Fin n → ℤ) (Pi.single ⟨0, hn⟩ 1) = 1 := by simp
  have hcard := card_doubleLeeSphere hn huv r
  exact hcard ▸ card_le_maxLeeAnticodeCard (isLeeAnticode_doubleLeeSphere huv.le r)

end DiamCodesAndAnticodes

/-! ### 5. Concrete `[Nontrivial]` witnesses and Golomb–Welch parameter-sharpness constructions -/

section ConcreteWitnesses

/-- **Dimension-`1` perfect Lee codes**: for every radius `r : ℕ`, the sublattice
`{(2 * r + 1) * k | k : ℤ}` in `Fin 1 → ℤ` is an `r`-perfect Lee code. -/
theorem isPerfectLeeCode_fin_one (r : ℕ) :
    IsPerfectLeeCode {c : Fin 1 → ℤ | ((2 * r + 1 : ℕ) : ℤ) ∣ c 0} r := by
  set m : ℤ := ((2 * r + 1 : ℕ) : ℤ)
  have hm : 0 < m := by positivity
  rw [isPerfectLeeCode_iff_existsUnique]
  intro x
  let q : ℤ := (x 0 + r) / m
  let c₀ : Fin 1 → ℤ := fun _ ↦ m * q
  have hdiv := Int.mul_ediv_add_emod (x 0 + r) m
  have hmod0 : 0 ≤ (x 0 + r) % m := Int.emod_nonneg _ hm.ne'
  have hmod1 : (x 0 + r) % m < m := Int.emod_lt_of_pos _ hm
  have hc₀_dist : leeDist c₀ x ≤ r := by
    rw [leeDist_def, leeNorm_def, Fin.sum_univ_one, Pi.sub_apply]
    have hm_eq : m = 2 * (r : ℤ) + 1 := by simp [m]
    dsimp [c₀, q]; rw [hm_eq] at hdiv hmod0 hmod1 ⊢; omega
  refine ⟨c₀, ⟨⟨q, rfl⟩, hc₀_dist⟩, fun c' ⟨⟨k, hk⟩, hdist'⟩ ↦ funext fun i ↦ ?_⟩
  rw [Fin.eq_zero i]
  rw [leeDist_def, leeNorm_def, Fin.sum_univ_one, Pi.sub_apply] at hdist'
  have hdiff : (m * (k - q)).natAbs ≤ 2 * r := by
    have heq : m * (k - q) = (c' 0 - x 0) - (c₀ 0 - x 0) := by
      dsimp [c₀]; rw [hk]; ring
    rw [heq]
    have htri := Int.natAbs_add_le (c' 0 - x 0) (-(c₀ 0 - x 0))
    simp only [Int.natAbs_neg] at htri
    have h0 := hc₀_dist
    rw [leeDist_def, leeNorm_def, Fin.sum_univ_one, Pi.sub_apply] at h0
    omega
  rw [Int.natAbs_mul, show m.natAbs = 2 * r + 1 by omega] at hdiff
  have hkq : (k - q).natAbs = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (k - q).natAbs := Nat.pos_of_ne_zero hne
    have hmul := Nat.mul_le_mul_left (2 * r + 1) hge1
    omega
  have heq_kq : k = q := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hkq)
  dsimp [c₀]; rw [hk, heq_kq]

/-- **Golomb–Welch (1970) `r = 1` construction (sharpness of `2 ≤ r`)**: for every dimension
`n : ℕ`, there exists an additive subgroup `L : AddSubgroup (Fin n → ℤ)` that forms a `1`-perfect
Lee code in `Fin n → ℤ`. -/
theorem exists_addSubgroup_isPerfectLeeCode_one (n : ℕ) :
    ∃ L : AddSubgroup (Fin n → ℤ), IsPerfectLeeCode (L : Set (Fin n → ℤ)) 1 := by
  let φ : (Fin n → ℤ) →+ ZMod (2 * n + 1) :=
    { toFun := fun x ↦ ∑ i : Fin n, ((i.val + 1 : ℕ) : ZMod (2 * n + 1)) * (x i : ZMod (2 * n + 1))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib] }
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have hφ_single (i : Fin n) (c : ℤ) :
      φ (Pi.single i c) = ((i.val + 1 : ℕ) : ZMod (2 * n + 1)) * (c : ZMod (2 * n + 1)) := by
    dsimp [φ]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (mem_univ i))
  have hbij : Set.BijOn φ (leeSphere (0 : Fin n → ℤ) 1) Set.univ := by
    have hinj : Set.InjOn φ (leeSphere (0 : Fin n → ℤ) 1) := by
      intro u hu v hv huv
      rw [mem_coe, mem_leeSphere, leeDist_zero_left] at hu hv
      have classify (w : Fin n → ℤ) (hw : leeNorm w ≤ 1) :
          w = 0 ∨ ∃ i : Fin n, w = Pi.single i 1 ∨ w = Pi.single i (-1) := by
        by_cases hw0 : w = 0
        · exact Or.inl hw0
        · refine Or.inr ?_
          have hpos : ∃ i, w i ≠ 0 := by
            by_contra hall; push Not at hall; exact hw0 (funext hall)
          obtain ⟨i, hi⟩ := hpos
          have hsum := hw
          rw [leeNorm_def, ← Finset.add_sum_erase _ _ (mem_univ i)] at hsum
          have hi1 : 1 ≤ (w i).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi)
          have hrest : ∑ j ∈ univ.erase i, (w j).natAbs = 0 := by omega
          have hj0 : ∀ j ≠ i, w j = 0 := fun j hj ↦ Int.natAbs_eq_zero.mp
            ((Finset.sum_eq_zero_iff.mp hrest) j (mem_erase.mpr ⟨hj, mem_univ j⟩))
          have hw_abs : (w i).natAbs = 1 := by omega
          rcases Int.natAbs_eq_iff.mp hw_abs with hwi | hwi
          · refine ⟨i, Or.inl (funext fun j ↦ ?_)⟩
            by_cases hj : j = i
            · subst hj; simpa using hwi
            · simp [hj, hj0 j hj]
          · refine ⟨i, Or.inr (funext fun j ↦ ?_)⟩
            by_cases hj : j = i
            · subst hj; simpa using hwi
            · simp [hj, hj0 j hj]
      have hval_ne_zero (i : Fin n) : ((i.val + 1 : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) (2 * n + 1)).mp h0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases classify u hu with rfl | ⟨i, rfl | rfl⟩ <;>
        rcases classify v hv with rfl | ⟨j, rfl | rfl⟩
      · rfl
      · simp only [map_zero, hφ_single, Int.cast_one, mul_one] at huv
        exact False.elim (hval_ne_zero j huv.symm)
      · simp only [map_zero, hφ_single, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
          zero_eq_neg] at huv
        exact False.elim (hval_ne_zero j huv)
      · simp only [map_zero, hφ_single, Int.cast_one, mul_one] at huv
        exact False.elim (hval_ne_zero i huv)
      · simp only [hφ_single, Int.cast_one, mul_one] at huv
        have heq : i.val + 1 = j.val + 1 := by
          have h1 : (i.val + 1) % (2 * n + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (j.val + 1) % (2 * n + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [← h1, ← h2, ← ZMod.val_natCast, ← ZMod.val_natCast, huv]
        rw [Fin.ext (by omega : i.val = j.val)]
      · simp only [hφ_single, Int.cast_one, Int.cast_neg, mul_one, mul_neg] at huv
        have hsum0 : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod (2 * n + 1)) = 0 := by
          rw [Nat.cast_add, huv, neg_add_cancel]
        have hdvd := (ZMod.natCast_eq_zero_iff _ (2 * n + 1)).mp hsum0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · simp only [map_zero, hφ_single, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
          neg_eq_zero] at huv
        exact False.elim (hval_ne_zero i huv)
      · simp only [hφ_single, Int.cast_one, Int.cast_neg, mul_one, mul_neg] at huv
        have hsum0 : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod (2 * n + 1)) = 0 := by
          rw [Nat.cast_add, ← huv, add_neg_cancel]
        have hdvd := (ZMod.natCast_eq_zero_iff _ (2 * n + 1)).mp hsum0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · simp only [hφ_single, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_inj] at huv
        have heq : i.val + 1 = j.val + 1 := by
          have h1 : (i.val + 1) % (2 * n + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (j.val + 1) % (2 * n + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [← h1, ← h2, ← ZMod.val_natCast, ← ZMod.val_natCast, huv]
        rw [Fin.ext (by omega : i.val = j.val)]
    have hcard : #((leeSphere (0 : Fin n → ℤ) 1).image φ) = Fintype.card (ZMod (2 * n + 1)) := by
      rw [Finset.card_image_of_injOn hinj, card_leeSphere, leeSphereVolume_one_right,
        ZMod.card (2 * n + 1)]
    have himg : (leeSphere (0 : Fin n → ℤ) 1).image φ = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    refine ⟨Set.mapsTo_univ _ _, hinj, fun g _ ↦ ?_⟩
    have hg : g ∈ (leeSphere (0 : Fin n → ℤ) 1).image φ := himg ▸ Finset.mem_univ g
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨v, hv, rfl⟩
  refine ⟨φ.ker, isPerfectLeeCode_iff_isZznTiling.mpr
    (isZznTiling_iff_existsUnique_translate.mpr fun x ↦ ?_)⟩
  obtain ⟨v, hv, hv_eq⟩ := hbij.2.2 (Set.mem_univ (φ x))
  have hc_mem : x - v ∈ φ.ker := by simp [AddMonoidHom.mem_ker, map_sub, hv_eq]
  have hv_mem : x - (x - v) ∈ leeSphere (0 : Fin n → ℤ) 1 := by
    rw [sub_sub_cancel]; exact mem_coe.mp hv
  refine ⟨x - v, ⟨hc_mem, hv_mem⟩, fun c' ⟨hc', hxc'⟩ ↦ ?_⟩
  have hφ_eq : φ (x - c') = φ v := by
    rw [map_sub, AddMonoidHom.mem_ker.mp hc', sub_zero, hv_eq]
  have hv' := hbij.2.1 (mem_coe.mpr hxc') hv hφ_eq
  rw [← sub_sub_cancel x c', hv']

/-- **Golomb–Welch (1970) `(n, r) = (2, 2)` construction (sharpness of `3 ≤ n`)**: there exists an
additive subgroup `L : AddSubgroup (Fin 2 → ℤ)` forming a `2`-perfect Lee code in `Fin 2 → ℤ`
(with index `leeSphereVolume 2 2 = 13`). -/
theorem exists_addSubgroup_isPerfectLeeCode_fin_two_two :
    ∃ L : AddSubgroup (Fin 2 → ℤ), IsPerfectLeeCode (L : Set (Fin 2 → ℤ)) 2 := by
  let φ : (Fin 2 → ℤ) →+ ZMod 13 :=
    { toFun := fun x ↦ (x 0 : ZMod 13) + 5 * (x 1 : ZMod 13)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, Int.cast_add]; ring }
  have hinj : ∀ u ∈ leeSphere (0 : Fin 2 → ℤ) 2, ∀ v ∈ leeSphere (0 : Fin 2 → ℤ) 2,
      (u 0 : ZMod 13) + 5 * (u 1 : ZMod 13) = (v 0 : ZMod 13) + 5 * (v 1 : ZMod 13) → u = v := by
    decide
  have hinj' : Set.InjOn φ (leeSphere (0 : Fin 2 → ℤ) 2) := fun u hu v hv h ↦
    hinj u (mem_coe.mp hu) v (mem_coe.mp hv) h
  have hcard : #((leeSphere (0 : Fin 2 → ℤ) 2).image φ) = Fintype.card (ZMod 13) := by
    rw [Finset.card_image_of_injOn hinj', card_leeSphere]
    decide
  have himg : (leeSphere (0 : Fin 2 → ℤ) 2).image φ = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  refine ⟨φ.ker, isPerfectLeeCode_iff_isZznTiling.mpr
    (isZznTiling_iff_existsUnique_translate.mpr fun x ↦ ?_)⟩
  have hmem : φ x ∈ (leeSphere (0 : Fin 2 → ℤ) 2).image φ := himg ▸ Finset.mem_univ (φ x)
  obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp hmem
  have hc_mem : x - v ∈ φ.ker := by simp [AddMonoidHom.mem_ker, map_sub, hv_eq]
  refine ⟨x - v, ⟨hc_mem, (sub_sub_cancel x v).symm ▸ hv⟩, fun c' ⟨hc', hxc'⟩ ↦ ?_⟩
  have hφ_eq : φ (x - c') = φ v := by
    rw [map_sub, AddMonoidHom.mem_ker.mp hc', sub_zero, hv_eq]
  have hv' := hinj' (mem_coe.mpr hxc') (mem_coe.mpr hv) hφ_eq
  rw [← sub_sub_cancel x c', hv']

/-- Concrete computable witness on `n = 2, r = 2` certifying
`#(doubleLeeSphere 0 (1, 0) 2) = 18`. -/
theorem card_doubleLeeSphere_fin_two_two :
    #(doubleLeeSphere (0 : Fin 2 → ℤ) (Pi.single 0 1) 2) = 18 := by
  decide

end ConcreteWitnesses

end PaperLib.InformationTheory
