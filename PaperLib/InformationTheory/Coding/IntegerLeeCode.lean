module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Lee Metric, Lee Sphere Volumes, and Almost Perfect Linear Lee Codes

Over the infinite integer lattice $\mathbb{Z}^\iota$ on a finite coordinate set $\iota$ of
cardinality $n = |\iota|$, the *Lee weight* (or $\ell_1$ lattice norm) of $x \in \mathbb{Z}^\iota$
is $\mathrm{wt}_{\mathrm{L}}(x) = \sum_{i \in \iota} |x_i|$, and the *Lee distance* between words
$x, y \in \mathbb{Z}^\iota$ is $d_{\mathrm{L}}(x, y) = \mathrm{wt}_{\mathrm{L}}(x - y)$. Closed
Lee balls (historically called Lee spheres) of radius $r \in \mathbb{N}$ have cardinality given by
the Golomb–Welch–Stanton polynomial
$$V(n, r) = \sum_{i = 0}^{\min(n, r)} 2^i \binom{n}{i} \binom{r}{i}.$$

This module develops the foundational metric, symmetry, combinatorial volume, and lattice-packing
theory of integer Lee codes under standard Lean axioms:

1. **Integer Lee weight and Lee distance** (`InformationTheory.intLeeWeight`,
   `InformationTheory.intLeeDist`): positivity, symmetry, triangle inequality, translation
   invariance, coordinate bounds, and discrete midpoint decomposition.
2. **Hyperoctahedral Lee isometries** (`InformationTheory.SignedPerm`): group structure on signed
   coordinate permutations of $\iota$, additive automorphism action on $\mathbb{Z}^\iota$, and
   preservation of Lee weight and Lee distance.
3. **Closed Lee balls and the Golomb–Welch–Stanton volume formula** (`InformationTheory.intLeeBall`,
   `InformationTheory.intLeeBallVolume`, `InformationTheory.card_intLeeBall`): Delannoy recurrence
   $V(n + 1, r + 1) = V(n + 1, r) + V(n, r + 1) + V(n, r)$, $(n, r)$-symmetry, low-radius closed
   forms, strict shell growth $|B_{\mathrm{L}}(\iota, r)| + 2 \le |B_{\mathrm{L}}(\iota, r + 1)|$,
   and exact cardinality $|B_{\mathrm{L}}(\iota, r)| = V(|\iota|, r)$.
4. **Lee packings, coverings, perfect, quasi-perfect, and almost perfect linear Lee codes**
   (`Set.IsLeePacking`, `Set.IsLeeCovering`, `Set.IsPerfectLeeCode`, `Set.IsQuasiPerfectLeeCode`,
   `AddSubgroup.leePackingDensity`, `AddSubgroup.IsAlmostPerfectLinearLeeCode`): minimum-distance
   and pairwise-disjointness equivalences, subgroup index characterizations, uncovered-coset
   partition, quasi-perfection of almost perfect linear Lee codes, and exact minimum Lee weight
   dichotomy ($2r + 2$ for $|\iota| = 1$ versus $2r + 1$ for $|\iota| > 1$ and $r \ge 1$).
5. **Canonical open conjecture and concrete lattice witnesses**
   (`InformationTheory.AlmostPerfectLinearLeeRadiusTwoConjecture`): one-dimensional perfect and
   almost perfect linear Lee codes for all radii, and explicit two-dimensional radius-$2$ perfect
   and almost perfect linear Lee lattices of indices $13$ and $14$.

## Main declarations

* `InformationTheory.intLeeWeight`, `InformationTheory.intLeeDist`
* `InformationTheory.SignedPerm`, `InformationTheory.SignedPerm.toAddEquiv`,
  `InformationTheory.intLeeWeight_signedPerm`, `InformationTheory.intLeeDist_signedPerm`
* `InformationTheory.intLeeBall`, `InformationTheory.intLeeBallVolume`,
  `InformationTheory.intLeeBallVolume_succ_succ`, `InformationTheory.card_intLeeBall`
* `Set.IsLeePacking`, `Set.IsLeeCovering`, `Set.IsPerfectLeeCode`, `Set.IsQuasiPerfectLeeCode`
* `AddSubgroup.leePackingDensity`, `AddSubgroup.isPerfectLeeCode_iff_index_eq`,
  `AddSubgroup.IsAlmostPerfectLinearLeeCode`,
  `AddSubgroup.isAlmostPerfectLinearLeeCode_iff_index_eq`,
  `AddSubgroup.IsAlmostPerfectLinearLeeCode.exists_uncovered_coset`,
  `AddSubgroup.IsAlmostPerfectLinearLeeCode.isQuasiPerfectLeeCode`,
  `AddSubgroup.IsAlmostPerfectLinearLeeCode.exists_intLeeWeight_eq_two_mul_add_one`
* `InformationTheory.AlmostPerfectLinearLeeRadiusTwoConjecture`
-/

public section

open scoped Finset

namespace InformationTheory

/-! ### Part 1: Integer Lee Weight and Lee Distance -/

section Metric

variable {ι : Type*} [Fintype ι]

/-- The integer Lee weight ($\ell_1$ lattice norm) of a word `x : ι → ℤ`, defined as the sum of
coordinatewise absolute values `∑ i, (x i).natAbs`. -/
def intLeeWeight (x : ι → ℤ) : ℕ := ∑ i : ι, (x i).natAbs

/-- Definitional expansion of `InformationTheory.intLeeWeight`. -/
theorem intLeeWeight_def (x : ι → ℤ) : intLeeWeight x = ∑ i : ι, (x i).natAbs := by rfl

@[simp, grind =] theorem intLeeWeight_zero : intLeeWeight (0 : ι → ℤ) = 0 := by
  simp [intLeeWeight_def]

@[simp, grind =] theorem intLeeWeight_neg (x : ι → ℤ) : intLeeWeight (-x) = intLeeWeight x := by
  simp [intLeeWeight_def]

@[simp, grind =] theorem intLeeWeight_eq_zero_iff {x : ι → ℤ} : intLeeWeight x = 0 ↔ x = 0 := by
  simp [intLeeWeight_def, Finset.sum_eq_zero_iff, funext_iff]

/-- Subadditivity (triangle inequality) of `InformationTheory.intLeeWeight`. -/
theorem intLeeWeight_add_le (x y : ι → ℤ) :
    intLeeWeight (x + y) ≤ intLeeWeight x + intLeeWeight y := by
  rw [intLeeWeight_def, intLeeWeight_def, intLeeWeight_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

/-- Subadditivity of `InformationTheory.intLeeWeight` on differences. -/
theorem intLeeWeight_sub_le (x y : ι → ℤ) :
    intLeeWeight (x - y) ≤ intLeeWeight x + intLeeWeight y := by
  simpa [sub_eq_add_neg] using intLeeWeight_add_le x (-y)

/-- The integer Lee weight of a single-coordinate vector `Pi.single i a` is `a.natAbs`. -/
theorem intLeeWeight_single [DecidableEq ι] (i : ι) (a : ℤ) :
    intLeeWeight (Pi.single i a) = a.natAbs := by
  rw [intLeeWeight_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every coordinate magnitude `(x i).natAbs` is bounded above by `intLeeWeight x`. -/
theorem natAbs_apply_le_intLeeWeight (x : ι → ℤ) (i : ι) : (x i).natAbs ≤ intLeeWeight x := by
  rw [intLeeWeight_def]
  exact Finset.single_le_sum (f := fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

private lemma exists_add_eq_of_intLeeWeight_le {d : ι → ℤ} {a b : ℕ}
    (hd : intLeeWeight d ≤ a + b) :
    ∃ u v : ι → ℤ, d = u + v ∧ intLeeWeight u ≤ a ∧ intLeeWeight v ≤ b := by
  classical
  induction a generalizing d with
  | zero => exact ⟨0, d, by simp, by simp, by simpa using hd⟩
  | succ a ih =>
    by_cases h0 : d = 0
    · exact ⟨0, 0, by simp [h0], by simp, by simp⟩
    · have hex : ∃ i : ι, d i ≠ 0 := by by_contra! hall; exact h0 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      let s : ℤ := if 0 < d i₀ then 1 else -1
      let d' : ι → ℤ := d - Pi.single i₀ s
      have hs_abs : s.natAbs = 1 := by dsimp [s]; split_ifs <;> rfl
      have hcoord : (d' i₀).natAbs + 1 = (d i₀).natAbs := by
        simp only [d', s, Pi.sub_apply, Pi.single_eq_same]; split_ifs <;> omega
      have hwt : intLeeWeight d' + 1 = intLeeWeight d := by
        rw [intLeeWeight_def, intLeeWeight_def,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, (d' j).natAbs =
            ∑ j ∈ Finset.univ.erase i₀, (d j).natAbs :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp [d', Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]; omega
      obtain ⟨u', v, hd'_eq, hu', hv⟩ := ih (d := d') (by omega)
      refine ⟨u' + Pi.single i₀ s, v, ?_, ?_, hv⟩
      · ext j
        have hj := congr_fun hd'_eq j
        simp only [d', Pi.sub_apply, Pi.add_apply] at hj ⊢
        omega
      · calc
          intLeeWeight (u' + Pi.single i₀ s)
            ≤ intLeeWeight u' + intLeeWeight (Pi.single i₀ s) := intLeeWeight_add_le _ _
          _ = intLeeWeight u' + 1 := by rw [intLeeWeight_single, hs_abs]
          _ ≤ a + 1 := Nat.add_le_add_right hu' 1

/-- The integer Lee distance ($\ell_1$ lattice metric) between words `x, y : ι → ℤ`, defined as
`intLeeWeight (x - y)`. -/
def intLeeDist (x y : ι → ℤ) : ℕ := intLeeWeight (x - y)

/-- Definitional expansion of `InformationTheory.intLeeDist`. -/
theorem intLeeDist_def (x y : ι → ℤ) : intLeeDist x y = intLeeWeight (x - y) := by rfl

/-- Coordinatewise sum expansion of `InformationTheory.intLeeDist`. -/
theorem intLeeDist_eq_sum (x y : ι → ℤ) : intLeeDist x y = ∑ i : ι, (x i - y i).natAbs := by rfl

@[simp, grind =] theorem intLeeDist_self (x : ι → ℤ) : intLeeDist x x = 0 := by
  simp [intLeeDist_def]

/-- Symmetry of `InformationTheory.intLeeDist`. -/
theorem intLeeDist_comm (x y : ι → ℤ) : intLeeDist x y = intLeeDist y x := by
  rw [intLeeDist_def, intLeeDist_def, ← intLeeWeight_neg, neg_sub]

/-- Triangle inequality for `InformationTheory.intLeeDist`. -/
theorem intLeeDist_triangle (x y z : ι → ℤ) :
    intLeeDist x z ≤ intLeeDist x y + intLeeDist y z := by
  rw [intLeeDist_def, intLeeDist_def, intLeeDist_def]
  have hsub : x - z = (x - y) + (y - z) := by abel
  rw [hsub]
  exact intLeeWeight_add_le (x - y) (y - z)

@[simp, grind =] theorem intLeeDist_eq_zero_iff {x y : ι → ℤ} : intLeeDist x y = 0 ↔ x = y := by
  rw [intLeeDist_def, intLeeWeight_eq_zero_iff, sub_eq_zero]

@[simp] theorem intLeeDist_zero_right (x : ι → ℤ) : intLeeDist x 0 = intLeeWeight x := by
  simp [intLeeDist_def]

@[simp] theorem intLeeDist_zero_left (x : ι → ℤ) : intLeeDist 0 x = intLeeWeight x := by
  simp [intLeeDist_def]

@[simp] theorem intLeeDist_add_right (x y z : ι → ℤ) :
    intLeeDist (x + z) (y + z) = intLeeDist x y := by
  simp [intLeeDist_def, add_sub_add_right_eq_sub]

@[simp] theorem intLeeDist_add_left (z x y : ι → ℤ) :
    intLeeDist (z + x) (z + y) = intLeeDist x y := by
  simp [intLeeDist_def, add_sub_add_left_eq_sub]

end Metric

/-! ### Part 2: Signed Coordinate Permutations (Hyperoctahedral Isometries) -/

/-- A signed coordinate permutation of `ι` (an element of the hyperoctahedral group
$\mathbb{Z}_2 \wr \mathfrak{S}_\iota$), consisting of a permutation `perm : Equiv.Perm ι` and a
coordinatewise sign map `sign : ι → ℤˣ`. -/
@[ext]
structure SignedPerm (ι : Type*) where
  /-- Underlying coordinate permutation of `ι`. -/
  perm : Equiv.Perm ι
  /-- Coordinatewise unit sign in `ℤˣ = {±1}`. -/
  sign : ι → ℤˣ

namespace SignedPerm

section Group

variable {ι : Type*}

/-- Identity signed permutation. -/
instance : One (SignedPerm ι) := ⟨⟨1, 1⟩⟩

/-- Composition of signed permutations matching `(g • x) i = g.sign i * x (g.perm⁻¹ i)`. -/
instance : Mul (SignedPerm ι) :=
  ⟨fun g h ↦ ⟨g.perm * h.perm, fun i ↦ g.sign i * h.sign (g.perm⁻¹ i)⟩⟩

/-- Inverse of a signed permutation. -/
instance : Inv (SignedPerm ι) := ⟨fun g ↦ ⟨g.perm⁻¹, fun i ↦ (g.sign (g.perm i))⁻¹⟩⟩

instance : Inhabited (SignedPerm ι) := ⟨1⟩

@[simp, grind =] theorem one_perm : (1 : SignedPerm ι).perm = 1 := by rfl

@[simp, grind =] theorem one_sign (i : ι) : (1 : SignedPerm ι).sign i = 1 := by rfl

@[simp, grind =] theorem mul_perm (g h : SignedPerm ι) : (g * h).perm = g.perm * h.perm := by rfl

@[simp, grind =] theorem mul_sign (g h : SignedPerm ι) (i : ι) :
    (g * h).sign i = g.sign i * h.sign (g.perm⁻¹ i) := by rfl

@[simp, grind =] theorem inv_perm (g : SignedPerm ι) : g⁻¹.perm = g.perm⁻¹ := by rfl

@[simp, grind =] theorem inv_sign (g : SignedPerm ι) (i : ι) :
    g⁻¹.sign i = (g.sign (g.perm i))⁻¹ := by rfl

/-- Group structure on `SignedPerm ι` realizing the hyperoctahedral group on `ι`. -/
instance : Group (SignedPerm ι) where
  mul_assoc f g h := SignedPerm.ext (mul_assoc f.perm g.perm h.perm)
    (funext fun i ↦ by simp [mul_assoc, Equiv.Perm.mul_def])
  one_mul g := SignedPerm.ext (one_mul g.perm) (funext fun i ↦ by simp)
  mul_one g := SignedPerm.ext (mul_one g.perm) (funext fun i ↦ by simp)
  inv_mul_cancel g := SignedPerm.ext (inv_mul_cancel g.perm) (funext fun i ↦ by simp)

/-- Additive automorphism of `ι → ℤ` induced by `g : SignedPerm ι`, acting via
`(g.toAddEquiv x) i = (g.sign i : ℤ) * x (g.perm⁻¹ i)`. -/
def toAddEquiv (g : SignedPerm ι) : (ι → ℤ) ≃+ (ι → ℤ) where
  toFun x i := (g.sign i : ℤ) * x (g.perm⁻¹ i)
  invFun y i := ((g⁻¹).sign i : ℤ) * y ((g⁻¹).perm⁻¹ i)
  left_inv x := by ext i; simp [← mul_assoc, ← Units.val_mul]
  right_inv y := by ext i; simp [← mul_assoc, ← Units.val_mul]
  map_add' x y := by ext i; simp [mul_add]

/-- Definitional expansion of `SignedPerm.toAddEquiv` as a function on `ι → ℤ`. -/
theorem toAddEquiv_def (g : SignedPerm ι) :
    (g.toAddEquiv : (ι → ℤ) → (ι → ℤ)) = fun x i ↦ (g.sign i : ℤ) * x (g.perm⁻¹ i) := by rfl

@[simp, grind =] theorem toAddEquiv_apply (g : SignedPerm ι) (x : ι → ℤ) (i : ι) :
    g.toAddEquiv x i = (g.sign i : ℤ) * x (g.perm⁻¹ i) := by rfl

@[simp] theorem toAddEquiv_symm (g : SignedPerm ι) : g.toAddEquiv.symm = g⁻¹.toAddEquiv := by
  ext x i; rfl

@[simp] theorem toAddEquiv_one : (1 : SignedPerm ι).toAddEquiv = AddEquiv.refl (ι → ℤ) := by
  ext x i; simp

@[simp] theorem toAddEquiv_mul (g h : SignedPerm ι) :
    (g * h).toAddEquiv = h.toAddEquiv.trans g.toAddEquiv := by
  ext x i; simp [mul_assoc, Equiv.Perm.mul_def]

end Group

end SignedPerm

/-- Signed coordinate permutations preserve the integer Lee weight. -/
@[simp, grind =]
theorem intLeeWeight_signedPerm {ι : Type*} [Fintype ι] (g : SignedPerm ι) (x : ι → ℤ) :
    intLeeWeight (g.toAddEquiv x) = intLeeWeight x := by
  rw [intLeeWeight_def, intLeeWeight_def]
  have hunit : ∀ i : ι, ((g.sign i : ℤ) * x (g.perm⁻¹ i)).natAbs = (x (g.perm⁻¹ i)).natAbs :=
    fun i ↦ by rw [Int.natAbs_mul, Int.natAbs_of_isUnit (g.sign i).isUnit, one_mul]
  simp_rw [SignedPerm.toAddEquiv_apply, hunit]
  exact Equiv.sum_comp g.perm⁻¹ fun i ↦ (x i).natAbs

/-- Signed coordinate permutations are isometries of the integer Lee distance. -/
@[simp, grind =]
theorem intLeeDist_signedPerm {ι : Type*} [Fintype ι] (g : SignedPerm ι) (x y : ι → ℤ) :
    intLeeDist (g.toAddEquiv x) (g.toAddEquiv y) = intLeeDist x y := by
  rw [intLeeDist_def, ← map_sub, intLeeWeight_signedPerm, intLeeDist_def]

/-! ### Part 3: Closed Lee Balls and the Golomb–Welch–Stanton Volume Formula -/

/-- The closed integer Lee ball (Lee sphere) of radius `r` centered at the origin in `ι → ℤ`,
consisting of all integer words `x` with `intLeeWeight x ≤ r`. -/
noncomputable def intLeeBall (ι : Type*) [Fintype ι] (r : ℕ) : Finset (ι → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
    fun x ↦ intLeeWeight x ≤ r

/-- Definitional expansion of `InformationTheory.intLeeBall`. -/
theorem intLeeBall_def (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    intLeeBall ι r =
      (Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
        fun x ↦ intLeeWeight x ≤ r := by
  ext x; unfold intLeeBall; simp [Fintype.mem_piFinset]

@[simp, grind =]
theorem mem_intLeeBall {ι : Type*} [Fintype ι] {r : ℕ} {x : ι → ℤ} :
    x ∈ intLeeBall ι r ↔ intLeeWeight x ≤ r := by
  classical
  rw [intLeeBall_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  rw [Finset.mem_Icc]
  have hi := (natAbs_apply_le_intLeeWeight x i).trans h
  omega

/-- The origin belongs to every closed integer Lee ball. -/
theorem zero_mem_intLeeBall (ι : Type*) [Fintype ι] (r : ℕ) :
    (0 : ι → ℤ) ∈ intLeeBall ι r := by simp

/-- Closed integer Lee balls are symmetric under negation. -/
theorem neg_mem_intLeeBall {ι : Type*} [Fintype ι] {r : ℕ} {x : ι → ℤ} :
    -x ∈ intLeeBall ι r ↔ x ∈ intLeeBall ι r := by simp

@[simp, grind =]
theorem intLeeBall_zero (ι : Type*) [Fintype ι] : intLeeBall ι 0 = {0} := by ext x; simp

/-- Monotonicity of `intLeeBall ι r` in the radius `r`. -/
theorem intLeeBall_mono {ι : Type*} [Fintype ι] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    intLeeBall ι r₁ ⊆ intLeeBall ι r₂ := fun _ hx ↦
  mem_intLeeBall.mpr ((mem_intLeeBall.mp hx).trans h)

/-- On a nonempty coordinate set `ι`, advancing the radius from `r` to `r + 1` adds at least two
new integer points (`±(r + 1) • e_{i₀}`) to `intLeeBall ι r`. -/
theorem card_intLeeBall_add_two_le (ι : Type*) [Fintype ι] [Nonempty ι] (r : ℕ) :
    #(intLeeBall ι r) + 2 ≤ #(intLeeBall ι (r + 1)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let uPos : ι → ℤ := Pi.single i₀ (r + 1 : ℤ)
  let uNeg : ι → ℤ := Pi.single i₀ (-(r + 1 : ℤ))
  have hwPos : intLeeWeight uPos = r + 1 := by rw [intLeeWeight_single]; omega
  have hwNeg : intLeeWeight uNeg = r + 1 := by rw [intLeeWeight_single]; omega
  have hnotPos : uPos ∉ intLeeBall ι r := by rw [mem_intLeeBall, hwPos]; omega
  have hnotNeg : uNeg ∉ intLeeBall ι r := by rw [mem_intLeeBall, hwNeg]; omega
  have hne : uPos ≠ uNeg := fun h ↦ by
    have hi := congr_fun h i₀; simp [uPos, uNeg] at hi; omega
  have hsub : insert uPos (insert uNeg (intLeeBall ι r)) ⊆ intLeeBall ι (r + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [hwPos]
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [hwNeg]
      · exact intLeeBall_mono (Nat.le_succ r) hx
  have hcard : #(insert uPos (insert uNeg (intLeeBall ι r))) = #(intLeeBall ι r) + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hnotPos]),
      Finset.card_insert_of_notMem hnotNeg]
  exact hcard ▸ Finset.card_le_card hsub

/-- Strict inclusion `intLeeBall ι r ⊂ intLeeBall ι (r + 1)` on any nonempty coordinate set. -/
theorem intLeeBall_ssubset_succ (ι : Type*) [Fintype ι] [Nonempty ι] (r : ℕ) :
    intLeeBall ι r ⊂ intLeeBall ι (r + 1) := by
  refine ssubset_iff_subset_ne.mpr ⟨intLeeBall_mono (Nat.le_succ r), fun heq ↦ ?_⟩
  have hle := card_intLeeBall_add_two_le ι r
  rw [heq] at hle; omega

/-- The Golomb–Welch–Stanton Lee ball volume polynomial
$V(n, r) = \sum_{i = 0}^{\min(n, r)} 2^i \binom{n}{i} \binom{r}{i}$, giving the cardinality of the
closed Lee ball of radius `r` in $\mathbb{Z}^n$. -/
def intLeeBallVolume (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (min n r + 1), 2 ^ i * n.choose i * r.choose i

/-- Definitional expansion of `InformationTheory.intLeeBallVolume`. -/
theorem intLeeBallVolume_def (n r : ℕ) :
    intLeeBallVolume n r =
      ∑ i ∈ Finset.range (min n r + 1), 2 ^ i * n.choose i * r.choose i := by rfl

private lemma intLeeBallVolume_eq_sum_range_left (n r : ℕ) :
    intLeeBallVolume n r = ∑ i ∈ Finset.range (n + 1), 2 ^ i * n.choose i * r.choose i := by
  rw [intLeeBallVolume_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_left n r) 1)) ?_
  intro i hi hnot
  rw [Finset.mem_range] at hi hnot
  simp [Nat.choose_eq_zero_of_lt (by omega : r < i)]

/-- Symmetry (duality) `V(n, r) = V(r, n)` of the Golomb–Welch–Stanton Lee ball volume. -/
theorem intLeeBallVolume_comm (n r : ℕ) : intLeeBallVolume n r = intLeeBallVolume r n := by
  rw [intLeeBallVolume_def, intLeeBallVolume_def, min_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem intLeeBallVolume_zero_left (r : ℕ) : intLeeBallVolume 0 r = 1 := by
  simp [intLeeBallVolume_def]

@[simp, grind =] theorem intLeeBallVolume_zero_right (n : ℕ) : intLeeBallVolume n 0 = 1 := by
  simp [intLeeBallVolume_def]

/-- Delannoy recurrence for Lee ball volumes (Stanton–Cowan 1970):
$V(n + 1, r + 1) = V(n + 1, r) + V(n, r + 1) + V(n, r)$. -/
theorem intLeeBallVolume_succ_succ (n r : ℕ) :
    intLeeBallVolume (n + 1) (r + 1) =
      intLeeBallVolume (n + 1) r + intLeeBallVolume n (r + 1) + intLeeBallVolume n r := by
  rw [intLeeBallVolume_eq_sum_range_left (n + 1) (r + 1),
    intLeeBallVolume_eq_sum_range_left (n + 1) r,
    intLeeBallVolume_eq_sum_range_left n (r + 1),
    intLeeBallVolume_eq_sum_range_left n r,
    Finset.sum_range_succ' (fun i ↦ 2 ^ i * (n + 1).choose i * (r + 1).choose i) (n + 1),
    Finset.sum_range_succ' (fun i ↦ 2 ^ i * (n + 1).choose i * r.choose i) (n + 1),
    Finset.sum_range_succ' (fun i ↦ 2 ^ i * n.choose i * (r + 1).choose i) n]
  simp only [pow_zero, Nat.choose_zero_right, one_mul]
  have h1 :
      ∑ k ∈ Finset.range (n + 1), 2 ^ (k + 1) * (n + 1).choose (k + 1) * (r + 1).choose (k + 1) =
        (∑ k ∈ Finset.range (n + 1), 2 ^ (k + 1) * (n + 1).choose (k + 1) * r.choose (k + 1)) +
        (∑ k ∈ Finset.range (n + 1), 2 ^ (k + 1) * (n + 1).choose (k + 1) * r.choose k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ r k]; ring
  have h2 :
      ∑ k ∈ Finset.range (n + 1), 2 ^ (k + 1) * (n + 1).choose (k + 1) * r.choose k =
        (∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * r.choose k) +
        ((∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * r.choose k) +
         (∑ k ∈ Finset.range n, 2 ^ (k + 1) * n.choose (k + 1) * r.choose k)) := by
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), 2 ^ (k + 1) * (n + 1).choose (k + 1) * r.choose k =
          (∑ k ∈ Finset.range (n + 1),
            (2 ^ k * n.choose k * r.choose k + 2 ^ k * n.choose k * r.choose k)) +
          (∑ k ∈ Finset.range (n + 1), 2 ^ (k + 1) * n.choose (k + 1) * r.choose k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ n k]; ring
    rw [hsplit, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun k ↦ 2 ^ (k + 1) * n.choose (k + 1) * r.choose k) n]
    simp [add_assoc]
  have h3 :
      (∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * r.choose k) +
        (∑ k ∈ Finset.range n, 2 ^ (k + 1) * n.choose (k + 1) * r.choose k) =
        (∑ k ∈ Finset.range n, 2 ^ (k + 1) * n.choose (k + 1) * (r + 1).choose (k + 1)) + 1 := by
    rw [Finset.sum_range_succ' (fun k ↦ 2 ^ k * n.choose k * r.choose k) n]
    simp only [pow_zero, Nat.choose_zero_right, one_mul]
    have hcomb :
        (∑ k ∈ Finset.range n, 2 ^ (k + 1) * n.choose (k + 1) * r.choose (k + 1)) +
          (∑ k ∈ Finset.range n, 2 ^ (k + 1) * n.choose (k + 1) * r.choose k) =
          ∑ k ∈ Finset.range n, 2 ^ (k + 1) * n.choose (k + 1) * (r + 1).choose (k + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ r k]; ring
    omega
  rw [h1, h2, h3]
  ring

@[simp] theorem intLeeBallVolume_one_right (n : ℕ) : intLeeBallVolume n 1 = 2 * n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [intLeeBallVolume_succ_succ n 0, ih, intLeeBallVolume_zero_right,
      intLeeBallVolume_zero_right]; ring

@[simp] theorem intLeeBallVolume_one_left (r : ℕ) : intLeeBallVolume 1 r = 2 * r + 1 := by
  rw [intLeeBallVolume_comm, intLeeBallVolume_one_right]

@[simp] theorem intLeeBallVolume_two_right (n : ℕ) :
    intLeeBallVolume n 2 = 2 * n ^ 2 + 2 * n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [intLeeBallVolume_succ_succ n 1, ih, intLeeBallVolume_one_right,
      intLeeBallVolume_one_right]; ring

/-- Every Lee ball volume `intLeeBallVolume n r` is strictly positive. -/
theorem intLeeBallVolume_pos (n r : ℕ) : 0 < intLeeBallVolume n r := by
  rw [intLeeBallVolume_def, Finset.sum_range_succ']; simp

private lemma intLeeWeight_cons {n : ℕ} (a : ℤ) (y : Fin n → ℤ) :
    intLeeWeight (Fin.cons a y) = a.natAbs + intLeeWeight y := by
  rw [intLeeWeight_def, Fin.sum_univ_succ, Fin.cons_zero]
  simp [intLeeWeight_def]

private lemma card_intLeeBall_fin :
    ∀ n r : ℕ, #(intLeeBall (Fin n) r) = intLeeBallVolume n r
  | 0, r => by
    have heq : intLeeBall (Fin 0) r = {0} := by ext x; simp [Subsingleton.elim x 0]
    simp [heq]
  | n + 1, 0 => by simp
  | n + 1, r + 1 => by
    classical
    have hsub : intLeeBall (Fin (n + 1)) r ⊆ intLeeBall (Fin (n + 1)) (r + 1) :=
      intLeeBall_mono (Nat.le_succ r)
    let S := intLeeBall (Fin (n + 1)) (r + 1) \ intLeeBall (Fin (n + 1)) r
    have hcard_split :
        #(intLeeBall (Fin (n + 1)) (r + 1)) = #(intLeeBall (Fin (n + 1)) r) + #S :=
      (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (add_comm _ _)
    let φPos : (Fin n → ℤ) → (Fin (n + 1) → ℤ) :=
      fun y ↦ Fin.cons ((r + 1 : ℤ) - (intLeeWeight y : ℤ)) y
    let φNeg : (Fin n → ℤ) → (Fin (n + 1) → ℤ) :=
      fun y ↦ Fin.cons (-((r + 1 : ℤ) - (intLeeWeight y : ℤ))) y
    have hinjPos : Function.Injective φPos := fun _ _ h ↦ by
      simpa [φPos] using congr_arg Fin.tail h
    have hinjNeg : Function.Injective φNeg := fun _ _ h ↦ by
      simpa [φNeg] using congr_arg Fin.tail h
    have hdisj :
        Disjoint ((intLeeBall (Fin n) (r + 1)).image φPos)
          ((intLeeBall (Fin n) r).image φNeg) := by
      rw [Finset.disjoint_left]
      rintro x hxPos hxNeg
      rcases Finset.mem_image.mp hxPos with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hxNeg with ⟨y₂, hy₂, heq⟩
      rw [mem_intLeeBall] at hy₁ hy₂
      have h0 := congr_fun heq 0
      simp only [φPos, φNeg, Fin.cons_zero] at h0
      omega
    have hS_eq :
        S = (intLeeBall (Fin n) (r + 1)).image φPos ∪ (intLeeBall (Fin n) r).image φNeg := by
      ext x
      simp only [S, Finset.mem_sdiff, mem_intLeeBall, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hle, hgt⟩
        have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        have hwt_tail : (x 0).natAbs + intLeeWeight (Fin.tail x) = r + 1 := by
          have := intLeeWeight_cons (x 0) (Fin.tail x)
          rw [← hcons] at this; omega
        by_cases hx0 : 0 ≤ x 0
        · left
          refine ⟨Fin.tail x, by omega, ?_⟩
          have ha : x 0 = (r + 1 : ℤ) - (intLeeWeight (Fin.tail x) : ℤ) := by omega
          dsimp [φPos]; rw [← ha]; exact hcons.symm
        · right
          refine ⟨Fin.tail x, by omega, ?_⟩
          have ha : x 0 = -((r + 1 : ℤ) - (intLeeWeight (Fin.tail x) : ℤ)) := by omega
          dsimp [φNeg]; rw [← ha]; exact hcons.symm
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · have hwt : intLeeWeight (φPos y) = r + 1 := by
            dsimp [φPos]; rw [intLeeWeight_cons]; omega
          omega
        · have hwt : intLeeWeight (φNeg y) = r + 1 := by
            dsimp [φNeg]; rw [intLeeWeight_cons]; omega
          omega
    have hcard_S : #S = #(intLeeBall (Fin n) (r + 1)) + #(intLeeBall (Fin n) r) := by
      rw [hS_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinjPos, Finset.card_image_of_injective _ hinjNeg]
    rw [hcard_split, hcard_S, card_intLeeBall_fin (n + 1) r, card_intLeeBall_fin n (r + 1),
      card_intLeeBall_fin n r, intLeeBallVolume_succ_succ]
    ring

/-- **Golomb–Welch–Stanton Lee Sphere Volume Formula** (Golomb & Welch 1970; Stanton & Cowan 1970):
for any finite index type `ι` and radius `r : ℕ`, the closed Lee ball `intLeeBall ι r` in `ι → ℤ`
has cardinality `intLeeBallVolume (Fintype.card ι) r`. -/
theorem card_intLeeBall (ι : Type*) [Fintype ι] (r : ℕ) :
    #(intLeeBall ι r) = intLeeBallVolume (Fintype.card ι) r := by
  let e := Fintype.equivFin ι
  let f : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ)
  have hwt : ∀ x : ι → ℤ, intLeeWeight (f x) = intLeeWeight x := fun x ↦ by
    rw [intLeeWeight_def, intLeeWeight_def]
    exact Equiv.sum_comp e.symm fun i ↦ (x i).natAbs
  have himg : (intLeeBall ι r).map f.toEmbedding = intLeeBall (Fin (Fintype.card ι)) r := by
    ext y
    simp only [Finset.mem_map_equiv, mem_intLeeBall]
    rw [← hwt (f.symm y), f.apply_symm_apply]
  rw [← Finset.card_map f.toEmbedding, himg, card_intLeeBall_fin]

end InformationTheory

/-! ### Part 4: Lee Packings, Perfect, Quasi-Perfect, and Almost Perfect Linear Lee Codes -/

namespace Set

section Codes

variable {ι : Type*} [Fintype ι]

/-- A subset `C ⊆ ι → ℤ` is an integer Lee packing of radius `r` ($r$-error-correcting Lee code) if
every ambient word `x : ι → ℤ` lies within Lee distance `r` of at most one codeword in `C`. -/
def IsLeePacking (C : Set (ι → ℤ)) (r : ℕ) : Prop :=
  ∀ x : ι → ℤ, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
    InformationTheory.intLeeDist x c₁ ≤ r → InformationTheory.intLeeDist x c₂ ≤ r → c₁ = c₂

/-- Definitional expansion of `Set.IsLeePacking`. -/
theorem isLeePacking_def (C : Set (ι → ℤ)) (r : ℕ) :
    C.IsLeePacking r = (∀ x : ι → ℤ, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      InformationTheory.intLeeDist x c₁ ≤ r →
        InformationTheory.intLeeDist x c₂ ≤ r → c₁ = c₂) := by rfl

@[simp, grind =]
theorem isLeePacking_iff {C : Set (ι → ℤ)} {r : ℕ} :
    C.IsLeePacking r ↔ ∀ x : ι → ℤ, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      InformationTheory.intLeeDist x c₁ ≤ r →
        InformationTheory.intLeeDist x c₂ ≤ r → c₁ = c₂ := by rfl

/-- `C` is a radius-`r` Lee packing if and only if the translated Lee balls `intLeeBall ι r + c`
(`c ∈ C`) are pairwise disjoint in `ι → ℤ`. -/
theorem isLeePacking_iff_pairwiseDisjoint {C : Set (ι → ℤ)} {r : ℕ} :
    C.IsLeePacking r ↔
      C.PairwiseDisjoint fun c ↦
        ((InformationTheory.intLeeBall ι r : Set (ι → ℤ)).image (· + c)) := by
  have hmem : ∀ x c : ι → ℤ,
      x ∈ ((InformationTheory.intLeeBall ι r : Set (ι → ℤ)).image (· + c)) ↔
        InformationTheory.intLeeDist x c ≤ r := fun x c ↦ by
    simp only [Set.mem_image, Finset.mem_coe, InformationTheory.mem_intLeeBall,
      InformationTheory.intLeeDist_def]
    exact ⟨fun ⟨e, he, hxc⟩ ↦ by simpa [← hxc] using he, fun h ↦ ⟨x - c, h, sub_add_cancel x c⟩⟩
  rw [isLeePacking_iff]
  refine ⟨fun h c₁ hc₁ c₂ hc₂ hne ↦ ?_, fun h x c₁ hc₁ c₂ hc₂ hx₁ hx₂ ↦ ?_⟩
  · change Disjoint _ _
    rw [Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦ hne (h x c₁ hc₁ c₂ hc₂ ((hmem x c₁).mp hx₁) ((hmem x c₂).mp hx₂))
  · by_contra hne
    exact Set.disjoint_left.mp (h hc₁ hc₂ hne) ((hmem x c₁).mpr hx₁) ((hmem x c₂).mpr hx₂)

/-- Minimum-distance characterization of integer Lee packings: `C` is a radius-`r` Lee packing if
and only if all distinct codewords `c₁ ≠ c₂` in `C` satisfy `2 * r + 1 ≤ intLeeDist c₁ c₂`. -/
theorem isLeePacking_iff_two_mul_add_one_le_intLeeDist {C : Set (ι → ℤ)} {r : ℕ} :
    C.IsLeePacking r ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * r + 1 ≤ InformationTheory.intLeeDist c₁ c₂ := by
  rw [isLeePacking_iff]
  constructor
  · intro h c₁ hc₁ c₂ hc₂ hne
    by_contra! hlt
    have hle : InformationTheory.intLeeWeight (c₂ - c₁) ≤ r + r := by
      rw [← InformationTheory.intLeeDist_def, InformationTheory.intLeeDist_comm]; omega
    obtain ⟨u, v, huv, hu, hv⟩ := InformationTheory.exists_add_eq_of_intLeeWeight_le hle
    refine hne (h (c₁ + u) c₁ hc₁ c₂ hc₂ (by simpa [InformationTheory.intLeeDist_def] using hu) ?_)
    have hsub : c₁ + u - c₂ = -v := by
      ext i; have hi := congr_fun huv i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢; omega
    simpa [InformationTheory.intLeeDist_def, hsub] using hv
  · intro h x c₁ hc₁ c₂ hc₂ hx₁ hx₂
    by_contra hne
    have hmin := h c₁ hc₁ c₂ hc₂ hne
    have htri := InformationTheory.intLeeDist_triangle c₁ x c₂
    rw [InformationTheory.intLeeDist_comm c₁ x] at htri
    omega

/-- A subset `C ⊆ ι → ℤ` is an integer Lee covering of radius `r` if every ambient word `x : ι → ℤ`
lies within Lee distance `r` of at least one codeword in `C`. -/
def IsLeeCovering (C : Set (ι → ℤ)) (r : ℕ) : Prop :=
  ∀ x : ι → ℤ, ∃ c ∈ C, InformationTheory.intLeeDist x c ≤ r

/-- Definitional expansion of `Set.IsLeeCovering`. -/
theorem isLeeCovering_def (C : Set (ι → ℤ)) (r : ℕ) :
    C.IsLeeCovering r = (∀ x : ι → ℤ, ∃ c ∈ C, InformationTheory.intLeeDist x c ≤ r) := by rfl

@[simp, grind =]
theorem isLeeCovering_iff {C : Set (ι → ℤ)} {r : ℕ} :
    C.IsLeeCovering r ↔ ∀ x : ι → ℤ, ∃ c ∈ C, InformationTheory.intLeeDist x c ≤ r := by rfl

/-- A subset `C ⊆ ι → ℤ` is a perfect Lee code of radius `r` if every ambient word `x : ι → ℤ` lies
within Lee distance `r` of a unique codeword in `C` (i.e. translated radius-`r` Lee balls tile
$\mathbb{Z}^\iota$). -/
def IsPerfectLeeCode (C : Set (ι → ℤ)) (r : ℕ) : Prop :=
  ∀ x : ι → ℤ, ∃! c, c ∈ C ∧ InformationTheory.intLeeDist x c ≤ r

/-- Definitional expansion of `Set.IsPerfectLeeCode`. -/
theorem isPerfectLeeCode_def (C : Set (ι → ℤ)) (r : ℕ) :
    C.IsPerfectLeeCode r =
      (∀ x : ι → ℤ, ∃! c, c ∈ C ∧ InformationTheory.intLeeDist x c ≤ r) := by rfl

@[simp, grind =]
theorem isPerfectLeeCode_iff {C : Set (ι → ℤ)} {r : ℕ} :
    C.IsPerfectLeeCode r ↔
      ∀ x : ι → ℤ, ∃! c, c ∈ C ∧ InformationTheory.intLeeDist x c ≤ r := by rfl

/-- A code `C ⊆ ι → ℤ` is a perfect Lee code of radius `r` if and only if it is simultaneously a
Lee packing of radius `r` and a Lee covering of radius `r`. -/
theorem isPerfectLeeCode_iff_packing_and_covering {C : Set (ι → ℤ)} {r : ℕ} :
    C.IsPerfectLeeCode r ↔ C.IsLeePacking r ∧ C.IsLeeCovering r := by
  rw [isPerfectLeeCode_iff, isLeePacking_iff, isLeeCovering_iff]
  refine ⟨fun h ↦ ⟨fun x c₁ hc₁ c₂ hc₂ hx₁ hx₂ ↦ ?_, fun x ↦ ?_⟩, fun ⟨hpack, hcov⟩ x ↦ ?_⟩
  · obtain ⟨_, -, huniq⟩ := h x
    exact (huniq c₁ ⟨hc₁, hx₁⟩).trans (huniq c₂ ⟨hc₂, hx₂⟩).symm
  · obtain ⟨c, ⟨hc, hx⟩, -⟩ := h x; exact ⟨c, hc, hx⟩
  · obtain ⟨c, hc, hx⟩ := hcov x
    exact ⟨c, ⟨hc, hx⟩, fun c' ⟨hc', hx'⟩ ↦ hpack x c' hc' c hc hx' hx⟩

/-- A subset `C ⊆ ι → ℤ` is a quasi-perfect Lee code of packing radius `t` if `C` packs at radius
`t` (and no larger radius) and covers $\mathbb{Z}^\iota$ at radius `t + 1` (and not at radius `t`).
-/
def IsQuasiPerfectLeeCode (C : Set (ι → ℤ)) (t : ℕ) : Prop :=
  C.IsLeePacking t ∧ ¬ C.IsLeePacking (t + 1) ∧ C.IsLeeCovering (t + 1) ∧ ¬ C.IsLeeCovering t

/-- Definitional expansion of `Set.IsQuasiPerfectLeeCode`. -/
theorem isQuasiPerfectLeeCode_def (C : Set (ι → ℤ)) (t : ℕ) :
    C.IsQuasiPerfectLeeCode t =
      (C.IsLeePacking t ∧ ¬ C.IsLeePacking (t + 1) ∧
        C.IsLeeCovering (t + 1) ∧ ¬ C.IsLeeCovering t) := by rfl

@[simp, grind =]
theorem isQuasiPerfectLeeCode_iff {C : Set (ι → ℤ)} {t : ℕ} :
    C.IsQuasiPerfectLeeCode t ↔
      C.IsLeePacking t ∧ ¬ C.IsLeePacking (t + 1) ∧
        C.IsLeeCovering (t + 1) ∧ ¬ C.IsLeeCovering t := by rfl

end Codes

end Set

namespace AddSubgroup

section LinearLeeCodes

variable {ι : Type*} [Fintype ι]

/-- The rational Lee sphere-packing density of a linear Lee code (sublattice)
`C : AddSubgroup (ι → ℤ)` at radius `r`, defined as `#(intLeeBall ι r) / C.index` when `C` has
finite index (`C.index ≠ 0`) and `0` when `C` has infinite index (`C.index = 0`). -/
noncomputable def leePackingDensity (C : AddSubgroup (ι → ℤ)) (r : ℕ) : ℚ :=
  if C.index = 0 then 0 else (#(InformationTheory.intLeeBall ι r) : ℚ) / (C.index : ℚ)

/-- Definitional expansion of `AddSubgroup.leePackingDensity`. -/
theorem leePackingDensity_def (C : AddSubgroup (ι → ℤ)) (r : ℕ) :
    C.leePackingDensity r =
      if C.index = 0 then 0 else (#(InformationTheory.intLeeBall ι r) : ℚ) / (C.index : ℚ) := by rfl

@[simp, grind =]
theorem leePackingDensity_of_index_eq_zero {C : AddSubgroup (ι → ℤ)} (h : C.index = 0) (r : ℕ) :
    C.leePackingDensity r = 0 := by simp [leePackingDensity_def, h]

/-- Formula for `AddSubgroup.leePackingDensity` on finite-index subgroups (`C.index ≠ 0`). -/
theorem leePackingDensity_of_index_ne_zero {C : AddSubgroup (ι → ℤ)} (h : C.index ≠ 0) (r : ℕ) :
    C.leePackingDensity r = (#(InformationTheory.intLeeBall ι r) : ℚ) / (C.index : ℚ) := by
  simp [leePackingDensity_def, h]

private lemma isLeePacking_iff_injOn_quotientMk {C : AddSubgroup (ι → ℤ)} {r : ℕ} :
    (C : Set (ι → ℤ)).IsLeePacking r ↔
      Set.InjOn (QuotientAddGroup.mk' C) (InformationTheory.intLeeBall ι r : Set (ι → ℤ)) := by
  rw [Set.isLeePacking_iff]
  constructor
  · intro h x hx y hy hxy
    rw [Finset.mem_coe, InformationTheory.mem_intLeeBall] at hx hy
    have hmem : -x + y ∈ C := QuotientAddGroup.eq.mp hxy
    have h0 : -x + y = 0 := by
      refine h y (-x + y) hmem 0 C.zero_mem ?_ (by simpa using hy)
      have hyx : y - (-x + y) = x := by abel
      simpa [InformationTheory.intLeeDist_def, hyx] using hx
    ext i
    have hi := congr_fun h0 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi
    omega
  · intro hinj x c₁ hc₁ c₂ hc₂ hx₁ hx₂
    have he₁ : x - c₁ ∈ (InformationTheory.intLeeBall ι r : Set (ι → ℤ)) := by
      simpa [InformationTheory.intLeeDist_def] using hx₁
    have he₂ : x - c₂ ∈ (InformationTheory.intLeeBall ι r : Set (ι → ℤ)) := by
      simpa [InformationTheory.intLeeDist_def] using hx₂
    have hmk : QuotientAddGroup.mk' C (x - c₁) = QuotientAddGroup.mk' C (x - c₂) := by
      apply QuotientAddGroup.eq.mpr
      have hdiff : -(x - c₁) + (x - c₂) = c₁ - c₂ := by abel
      rw [hdiff]; exact C.sub_mem hc₁ hc₂
    have heq := hinj he₁ he₂ hmk
    ext i; have hi := congr_fun heq i; simp only [Pi.sub_apply] at hi; omega

private lemma card_intLeeBall_le_index_of_isLeePacking {C : AddSubgroup (ι → ℤ)} {r : ℕ}
    (hpack : (C : Set (ι → ℤ)).IsLeePacking r) (hfin : C.index ≠ 0) :
    #(InformationTheory.intLeeBall ι r) ≤ C.index := by
  classical
  have hcard_ne : Nat.card ((ι → ℤ) ⧸ C) ≠ 0 := by simpa [AddSubgroup.index] using hfin
  have : Finite ((ι → ℤ) ⧸ C) := Nat.finite_of_card_ne_zero hcard_ne
  let _ : Fintype ((ι → ℤ) ⧸ C) := Fintype.ofFinite ((ι → ℤ) ⧸ C)
  have hinj := isLeePacking_iff_injOn_quotientMk.mp hpack
  have hle : #((InformationTheory.intLeeBall ι r).image (QuotientAddGroup.mk' C)) ≤
      Fintype.card ((ι → ℤ) ⧸ C) := Finset.card_le_univ _
  rw [Finset.card_image_of_injOn hinj] at hle
  simpa [AddSubgroup.index, Nat.card_eq_fintype_card] using hle

/-- Every nonzero codeword of a linear Lee packing of radius `r` has Lee weight at least
`2 * r + 1`. -/
theorem two_mul_add_one_le_intLeeWeight_of_isLeePacking {C : AddSubgroup (ι → ℤ)} {r : ℕ}
    (hpack : (C : Set (ι → ℤ)).IsLeePacking r) {c : ι → ℤ} (hc : c ∈ C) (hne : c ≠ 0) :
    2 * r + 1 ≤ InformationTheory.intLeeWeight c := by
  simpa using Set.isLeePacking_iff_two_mul_add_one_le_intLeeDist.mp hpack c hc 0 C.zero_mem hne

/-- Index characterization of linear perfect Lee codes: a subgroup `C : AddSubgroup (ι → ℤ)` is a
perfect Lee code of radius `r` if and only if `C` is a radius-`r` Lee packing of index
`#(intLeeBall ι r)`. -/
theorem isPerfectLeeCode_iff_index_eq {C : AddSubgroup (ι → ℤ)} {r : ℕ} :
    (C : Set (ι → ℤ)).IsPerfectLeeCode r ↔
      (C : Set (ι → ℤ)).IsLeePacking r ∧ C.index = #(InformationTheory.intLeeBall ι r) := by
  classical
  rw [Set.isPerfectLeeCode_iff_packing_and_covering]
  refine ⟨fun ⟨hpack, hcov⟩ ↦ ⟨hpack, ?_⟩, fun ⟨hpack, hidx⟩ ↦ ⟨hpack, ?_⟩⟩
  · have hinj := isLeePacking_iff_injOn_quotientMk.mp hpack
    let f : InformationTheory.intLeeBall ι r → (ι → ℤ) ⧸ C := fun e ↦ QuotientAddGroup.mk' C e.1
    have hbij : Function.Bijective f := by
      refine ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab), fun q ↦ ?_⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective C q
      obtain ⟨c, hc, hxc⟩ := Set.isLeeCovering_iff.mp hcov x
      refine ⟨⟨x - c, InformationTheory.mem_intLeeBall.mpr hxc⟩, QuotientAddGroup.eq.mpr ?_⟩
      have hdiff : -(x - c) + x = c := by abel
      rw [hdiff]; exact hc
    rw [AddSubgroup.index, ← Nat.card_congr (Equiv.ofBijective f hbij),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  · have hpos : 0 < #(InformationTheory.intLeeBall ι r) := by
      rw [InformationTheory.card_intLeeBall]; exact InformationTheory.intLeeBallVolume_pos _ _
    have hcard_ne : Nat.card ((ι → ℤ) ⧸ C) ≠ 0 := by rw [← AddSubgroup.index, hidx]; omega
    have : Finite ((ι → ℤ) ⧸ C) := Nat.finite_of_card_ne_zero hcard_ne
    let _ : Fintype ((ι → ℤ) ⧸ C) := Fintype.ofFinite ((ι → ℤ) ⧸ C)
    have hinj := isLeePacking_iff_injOn_quotientMk.mp hpack
    have hcard_img :
        #((InformationTheory.intLeeBall ι r).image (QuotientAddGroup.mk' C)) =
          Fintype.card ((ι → ℤ) ⧸ C) := by
      rw [Finset.card_image_of_injOn hinj, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, hidx]
    have huniv := Finset.eq_univ_of_card _ hcard_img
    rw [Set.isLeeCovering_iff]
    intro x
    have hx : QuotientAddGroup.mk' C x ∈
        (InformationTheory.intLeeBall ι r).image (QuotientAddGroup.mk' C) := by
      rw [huniv]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hx with ⟨e, he, hex⟩
    have hmem : -e + x ∈ C := QuotientAddGroup.eq.mp hex
    refine ⟨-e + x, hmem, ?_⟩
    have hxe : x - (-e + x) = e := by abel
    rw [InformationTheory.intLeeDist_def, hxe]
    exact InformationTheory.mem_intLeeBall.mp he

/-- An additive subgroup `C : AddSubgroup (ι → ℤ)` is an *almost perfect linear Lee (APLL) code* of
packing radius `r` (Horak & AlBdaiwi 2012; Xu & Zhou 2023) if `C` is a Lee packing of radius `r`
attaining the rational packing density `#(intLeeBall ι r) / (#(intLeeBall ι r) + 1)`. -/
def IsAlmostPerfectLinearLeeCode (C : AddSubgroup (ι → ℤ)) (r : ℕ) : Prop :=
  (C : Set (ι → ℤ)).IsLeePacking r ∧
    C.leePackingDensity r =
      (#(InformationTheory.intLeeBall ι r) : ℚ) / (#(InformationTheory.intLeeBall ι r) + 1 : ℚ)

/-- Definitional expansion of `AddSubgroup.IsAlmostPerfectLinearLeeCode`. -/
theorem isAlmostPerfectLinearLeeCode_def (C : AddSubgroup (ι → ℤ)) (r : ℕ) :
    C.IsAlmostPerfectLinearLeeCode r =
      ((C : Set (ι → ℤ)).IsLeePacking r ∧
        C.leePackingDensity r =
          (#(InformationTheory.intLeeBall ι r) : ℚ) /
            (#(InformationTheory.intLeeBall ι r) + 1 : ℚ)) := by rfl

@[simp, grind =]
theorem isAlmostPerfectLinearLeeCode_iff {C : AddSubgroup (ι → ℤ)} {r : ℕ} :
    C.IsAlmostPerfectLinearLeeCode r ↔
      (C : Set (ι → ℤ)).IsLeePacking r ∧
        C.leePackingDensity r =
          (#(InformationTheory.intLeeBall ι r) : ℚ) /
            (#(InformationTheory.intLeeBall ι r) + 1 : ℚ) := by rfl

/-- Every almost perfect linear Lee code of radius `r` has subgroup index equal to
`#(intLeeBall ι r) + 1`. -/
theorem IsAlmostPerfectLinearLeeCode.index_eq {C : AddSubgroup (ι → ℤ)} {r : ℕ}
    (h : C.IsAlmostPerfectLinearLeeCode r) :
    C.index = #(InformationTheory.intLeeBall ι r) + 1 := by
  rcases isAlmostPerfectLinearLeeCode_iff.mp h with ⟨_, hdens⟩
  set B := #(InformationTheory.intLeeBall ι r)
  have hBpos : 0 < B := by
    dsimp [B]
    rw [InformationTheory.card_intLeeBall]
    exact InformationTheory.intLeeBallVolume_pos _ _
  have hB_q : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB1_q : (B : ℚ) + 1 ≠ 0 := by positivity
  have hidx_ne : C.index ≠ 0 := fun h0 ↦ by
    rw [leePackingDensity_of_index_eq_zero h0, eq_comm, div_eq_zero_iff] at hdens
    exact hdens.elim hB_q hB1_q
  rw [leePackingDensity_of_index_ne_zero hidx_ne,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hidx_ne) hB1_q] at hdens
  exact Nat.cast_inj.mp (by push_cast; exact (mul_left_cancel₀ hB_q hdens).symm)

/-- Subgroup-index characterization of almost perfect linear Lee codes: `C` is an APLL code of
radius `r` if and only if `C` is a radius-`r` Lee packing and `C.index = #(intLeeBall ι r) + 1`. -/
theorem isAlmostPerfectLinearLeeCode_iff_index_eq {C : AddSubgroup (ι → ℤ)} {r : ℕ} :
    C.IsAlmostPerfectLinearLeeCode r ↔
      (C : Set (ι → ℤ)).IsLeePacking r ∧ C.index = #(InformationTheory.intLeeBall ι r) + 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.index_eq⟩, fun ⟨hpack, hidx⟩ ↦ ?_⟩
  rw [isAlmostPerfectLinearLeeCode_iff]
  refine ⟨hpack, ?_⟩
  rw [leePackingDensity_of_index_ne_zero (by omega), hidx]
  push_cast; rfl

/-- Almost perfect linear Lee codes are invariant under signed coordinate permutations. -/
theorem IsAlmostPerfectLinearLeeCode.signedPerm {C : AddSubgroup (ι → ℤ)} {r : ℕ}
    (h : C.IsAlmostPerfectLinearLeeCode r) (g : InformationTheory.SignedPerm ι) :
    (C.map g.toAddEquiv.toAddMonoidHom).IsAlmostPerfectLinearLeeCode r := by
  rw [isAlmostPerfectLinearLeeCode_iff_index_eq] at h ⊢
  rcases h with ⟨hpack, hidx⟩
  refine ⟨?_, ?_⟩
  · rw [Set.isLeePacking_iff] at hpack ⊢
    rintro x _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hx₁ hx₂
    have hy₁ : InformationTheory.intLeeDist (g⁻¹.toAddEquiv x) a₁ ≤ r := by
      have := InformationTheory.intLeeDist_signedPerm g⁻¹ x (g.toAddEquiv a₁)
      simpa [← InformationTheory.SignedPerm.toAddEquiv_symm] using this.trans_le hx₁
    have hy₂ : InformationTheory.intLeeDist (g⁻¹.toAddEquiv x) a₂ ≤ r := by
      have := InformationTheory.intLeeDist_signedPerm g⁻¹ x (g.toAddEquiv a₂)
      simpa [← InformationTheory.SignedPerm.toAddEquiv_symm] using this.trans_le hx₂
    exact congr_arg g.toAddEquiv (hpack (g⁻¹.toAddEquiv x) a₁ ha₁ a₂ ha₂ hy₁ hy₂)
  · have heq := QuotientAddGroup.congr C (C.map g.toAddEquiv.toAddMonoidHom) g.toAddEquiv rfl
    rw [AddSubgroup.index, ← Nat.card_congr heq.toEquiv, ← AddSubgroup.index, hidx]

/-- **Uncovered-Coset Partition for Almost Perfect Linear Lee Codes** (Horak & AlBdaiwi 2012):
if `C : AddSubgroup (ι → ℤ)` is an almost perfect linear Lee code of radius `r`, then there exists
a coset representative `w : ι → ℤ` such that a word `z : ι → ℤ` lies in `intLeeBall ι r + c` for a
unique `c ∈ C` if and only if `z` does not belong to the uncovered coset `w + C` (`z - w ∉ C`). -/
theorem IsAlmostPerfectLinearLeeCode.exists_uncovered_coset {C : AddSubgroup (ι → ℤ)} {r : ℕ}
    (h : C.IsAlmostPerfectLinearLeeCode r) :
    ∃ w : ι → ℤ, ∀ z : ι → ℤ,
      (∃! c : ι → ℤ, c ∈ C ∧ z - c ∈ InformationTheory.intLeeBall ι r) ↔ z - w ∉ C := by
  classical
  have hpack := h.1
  have hidx := h.index_eq
  have hcard_ne : Nat.card ((ι → ℤ) ⧸ C) ≠ 0 := by rw [← AddSubgroup.index, hidx]; omega
  have : Finite ((ι → ℤ) ⧸ C) := Nat.finite_of_card_ne_zero hcard_ne
  let _ : Fintype ((ι → ℤ) ⧸ C) := Fintype.ofFinite ((ι → ℤ) ⧸ C)
  let π := QuotientAddGroup.mk' C
  let I : Finset ((ι → ℤ) ⧸ C) := (InformationTheory.intLeeBall ι r).image π
  have hcard_I : #I = #(InformationTheory.intLeeBall ι r) :=
    Finset.card_image_of_injOn (isLeePacking_iff_injOn_quotientMk.mp hpack)
  have hcard_univ : Fintype.card ((ι → ℤ) ⧸ C) = #(InformationTheory.intLeeBall ι r) + 1 := by
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index, hidx]
  have hcard_compl : #(Finset.univ \ I) = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    rw [Finset.card_univ, hcard_univ, hcard_I] at this; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_compl
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective C u
  refine ⟨w, fun z ↦ ?_⟩
  have hzw : z - w ∉ C ↔ π z ≠ u := by
    rw [← hw]
    refine not_iff_not.mpr ⟨fun hmem ↦ QuotientAddGroup.eq.mpr ?_, fun heq ↦ ?_⟩
    · have hd : -z + w = -(z - w) := by abel
      exact hd ▸ C.neg_mem hmem
    · have hd : z - w = -(-z + w) := by abel
      exact hd ▸ C.neg_mem (QuotientAddGroup.eq.mp heq)
  have hzI : π z ∈ I ↔ π z ≠ u := by
    have hmem_sdiff : π z ∈ Finset.univ \ I ↔ π z = u := by rw [hu, Finset.mem_singleton]
    rw [Finset.mem_sdiff, and_iff_right (Finset.mem_univ _)] at hmem_sdiff
    simpa using not_iff_not.mpr hmem_sdiff
  rw [hzw, ← hzI]
  constructor
  · rintro ⟨c, ⟨hc, hzc⟩, -⟩
    refine Finset.mem_image.mpr ⟨z - c, hzc, QuotientAddGroup.eq.mpr ?_⟩
    have hd : -(z - c) + z = c := by abel
    rw [hd]; exact hc
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨e, he, hez⟩
    have hce : -e + z ∈ C := QuotientAddGroup.eq.mp hez
    have hzc : z - (-e + z) = e := by abel
    have hze : z - (-e + z) ∈ InformationTheory.intLeeBall ι r := by rw [hzc]; exact he
    refine ⟨-e + z, ⟨hce, hze⟩, fun c' ⟨hc', hzc'⟩ ↦ ?_⟩
    exact Set.isLeePacking_iff.mp hpack z c' hc' (-e + z) hce
      (InformationTheory.mem_intLeeBall.mp hzc') (InformationTheory.mem_intLeeBall.mp hze)

/-- Every almost perfect linear Lee code of packing radius `r` on a nonempty coordinate set `ι` is
a quasi-perfect Lee code of radius `r`: it packs at radius `r`, fails to pack at radius `r + 1`,
fails to cover at radius `r`, and covers $\mathbb{Z}^\iota$ at radius `r + 1`. -/
theorem IsAlmostPerfectLinearLeeCode.isQuasiPerfectLeeCode [Nonempty ι] {C : AddSubgroup (ι → ℤ)}
    {r : ℕ} (h : C.IsAlmostPerfectLinearLeeCode r) :
    (C : Set (ι → ℤ)).IsQuasiPerfectLeeCode r := by
  classical
  obtain ⟨w, hw⟩ := h.exists_uncovered_coset
  rw [Set.isQuasiPerfectLeeCode_iff]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro hpack1
    have hidx := h.index_eq
    have hle := card_intLeeBall_le_index_of_isLeePacking hpack1 (by omega)
    have hgt := InformationTheory.card_intLeeBall_add_two_le ι r
    omega
  · rw [Set.isLeeCovering_iff]
    have hex_single : ∃ i₀ : ι, Pi.single i₀ (1 : ℤ) ∉ C := by
      by_contra! hall
      have hw_mem : w ∈ C := by
        have hsum : w = ∑ i : ι, w i • Pi.single i (1 : ℤ) := by
          ext j
          change w j = Pi.evalAddMonoidHom (fun _ : ι ↦ ℤ) j (∑ i : ι, w i • Pi.single i (1 : ℤ))
          rw [map_sum]
          simp [Pi.single_apply]
        rw [hsum]; exact C.sum_mem fun i _ ↦ C.zsmul_mem (hall i) (w i)
      have h0 : ∃! c : ι → ℤ, c ∈ C ∧ (0 : ι → ℤ) - c ∈ InformationTheory.intLeeBall ι r :=
        ⟨0, ⟨C.zero_mem, by simp⟩, fun c ⟨hc, h0c⟩ ↦
          Set.isLeePacking_iff.mp h.1 0 c hc 0 C.zero_mem
            (by simpa [InformationTheory.intLeeDist_def] using
              InformationTheory.mem_intLeeBall.mp h0c) (by simp)⟩
      exact (hw 0).mp h0 (by simpa using C.neg_mem hw_mem)
    obtain ⟨i₀, hi₀⟩ := hex_single
    let e₀ : ι → ℤ := Pi.single i₀ (1 : ℤ)
    have he₀_wt : InformationTheory.intLeeWeight e₀ = 1 := by
      dsimp [e₀]; rw [InformationTheory.intLeeWeight_single]; rfl
    intro x
    by_cases hxw : x - w ∈ C
    · have hzw : (x - e₀) - w ∉ C := fun hmem ↦ by
        have hdiff : (x - w) - ((x - e₀) - w) = e₀ := by abel
        have he₀_mem : e₀ ∈ C := by rw [← hdiff]; exact C.sub_mem hxw hmem
        exact hi₀ he₀_mem
      obtain ⟨c, ⟨hc, hzc⟩, -⟩ := (hw (x - e₀)).mpr hzw
      refine ⟨c, hc, ?_⟩
      rw [InformationTheory.mem_intLeeBall] at hzc
      have hsplit : x - c = ((x - e₀) - c) + e₀ := by abel
      rw [InformationTheory.intLeeDist_def, hsplit]
      have hle := InformationTheory.intLeeWeight_add_le ((x - e₀) - c) e₀
      omega
    · obtain ⟨c, ⟨hc, hxc⟩, -⟩ := (hw x).mpr hxw
      exact ⟨c, hc, (InformationTheory.mem_intLeeBall.mp hxc).trans (Nat.le_succ r)⟩
  · intro hcov
    obtain ⟨c, hc, hwc⟩ := Set.isLeeCovering_iff.mp hcov w
    have hexu : ∃! c' : ι → ℤ, c' ∈ C ∧ w - c' ∈ InformationTheory.intLeeBall ι r :=
      ⟨c, ⟨hc, InformationTheory.mem_intLeeBall.mpr hwc⟩, fun c' ⟨hc', hwc'⟩ ↦
        Set.isLeePacking_iff.mp h.1 w c' hc' c hc (InformationTheory.mem_intLeeBall.mp hwc') hwc⟩
    exact (hw w).mp hexu (by simp)

/-- Every nonzero codeword of an almost perfect linear Lee code of radius `r` has Lee weight at
least `2 * r + 1`. -/
theorem IsAlmostPerfectLinearLeeCode.two_mul_add_one_le_intLeeWeight {C : AddSubgroup (ι → ℤ)}
    {r : ℕ} (h : C.IsAlmostPerfectLinearLeeCode r) {c : ι → ℤ} (hc : c ∈ C) (hne : c ≠ 0) :
    2 * r + 1 ≤ InformationTheory.intLeeWeight c :=
  two_mul_add_one_le_intLeeWeight_of_isLeePacking h.1 hc hne

/-- **Minimum Weight of Almost Perfect Linear Lee Codes in Dimension $> 1$**: when `1 ≤ r` and
`1 < Fintype.card ι`, every almost perfect linear Lee code `C : AddSubgroup (ι → ℤ)` of radius `r`
contains a nonzero codeword of Lee weight `2 * r + 1`. -/
theorem IsAlmostPerfectLinearLeeCode.exists_intLeeWeight_eq_two_mul_add_one
    {C : AddSubgroup (ι → ℤ)} {r : ℕ} (h : C.IsAlmostPerfectLinearLeeCode r) (hr : 1 ≤ r)
    (hn : 1 < Fintype.card ι) :
    ∃ c ∈ C, c ≠ 0 ∧ InformationTheory.intLeeWeight c = 2 * r + 1 := by
  classical
  by_contra! hall
  obtain ⟨w, hw⟩ := h.exists_uncovered_coset
  have hshell : ∀ y : ι → ℤ, InformationTheory.intLeeWeight y = r + 1 → y - w ∈ C := by
    intro y hy
    by_contra hyw
    obtain ⟨c, ⟨hc, hyc⟩, -⟩ := (hw y).mpr hyw
    rw [InformationTheory.mem_intLeeBall] at hyc
    have hc0 : c ≠ 0 := by rintro rfl; simp only [sub_zero] at hyc; omega
    have hmin := h.two_mul_add_one_le_intLeeWeight hc hc0
    have hmax : InformationTheory.intLeeWeight c ≤ 2 * r + 1 := by
      have heq : c = y - (y - c) := by abel
      rw [heq]
      exact (InformationTheory.intLeeWeight_sub_le _ _).trans (by omega)
    exact hall c hc hc0 (by omega)
  obtain ⟨i₁, i₂, hi₁₂⟩ := Fintype.one_lt_card_iff.mp hn
  let y₁ : ι → ℤ := Pi.single i₁ (r + 1 : ℤ)
  let y₂ : ι → ℤ := Pi.single i₁ (r : ℤ) + Pi.single i₂ (1 : ℤ)
  have hy₁ : InformationTheory.intLeeWeight y₁ = r + 1 := by
    dsimp [y₁]; rw [InformationTheory.intLeeWeight_single]; omega
  have hy₂ : InformationTheory.intLeeWeight y₂ = r + 1 := by
    have hle : InformationTheory.intLeeWeight y₂ ≤ r + 1 := by
      have h1 := InformationTheory.intLeeWeight_add_le
        (Pi.single i₁ (r : ℤ) : ι → ℤ) (Pi.single i₂ (1 : ℤ) : ι → ℤ)
      rw [InformationTheory.intLeeWeight_single, InformationTheory.intLeeWeight_single] at h1
      dsimp [y₂]; omega
    have hge : r + 1 ≤ InformationTheory.intLeeWeight y₂ := by
      have hpair : ∑ j ∈ ({i₁, i₂} : Finset ι), (y₂ j).natAbs ≤
          InformationTheory.intLeeWeight y₂ := by
        rw [InformationTheory.intLeeWeight_def]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair hi₁₂] at hpair
      have hy₂_1 : y₂ i₁ = r := by simp [y₂, Pi.single_eq_of_ne hi₁₂]
      have hy₂_2 : y₂ i₂ = 1 := by simp [y₂, Pi.single_eq_of_ne hi₁₂.symm]
      rw [hy₂_1, hy₂_2] at hpair
      omega
    omega
  have hmem : y₁ - y₂ ∈ C := by
    have hdiff : y₁ - y₂ = (y₁ - w) - (y₂ - w) := by abel
    rw [hdiff]; exact C.sub_mem (hshell y₁ hy₁) (hshell y₂ hy₂)
  have hne : y₁ - y₂ ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 i₁; simp [y₁, y₂, Pi.single_eq_of_ne hi₁₂] at h1
  have hwt_le : InformationTheory.intLeeWeight (y₁ - y₂) ≤ 2 := by
    have hdiff : y₁ - y₂ = Pi.single i₁ (1 : ℤ) - Pi.single i₂ (1 : ℤ) := by
      ext j; simp only [y₁, y₂, Pi.sub_apply, Pi.add_apply]
      by_cases hj₁ : j = i₁
      · subst hj₁; simp
      · simp [Pi.single_eq_of_ne hj₁]
    rw [hdiff]
    calc
      InformationTheory.intLeeWeight (Pi.single i₁ (1 : ℤ) - Pi.single i₂ (1 : ℤ))
        ≤ InformationTheory.intLeeWeight (Pi.single i₁ (1 : ℤ)) +
            InformationTheory.intLeeWeight (Pi.single i₂ (1 : ℤ)) :=
          InformationTheory.intLeeWeight_sub_le _ _
      _ = 2 := by simp [InformationTheory.intLeeWeight_single]
  have hmin := h.two_mul_add_one_le_intLeeWeight hmem hne
  omega

/-- **One-Dimensional Minimum Weight Lower Bound**: when `Fintype.card ι = 1`, every nonzero
codeword of an almost perfect linear Lee code `C : AddSubgroup (ι → ℤ)` of radius `r` has Lee
weight at least `2 * r + 2`. -/
theorem IsAlmostPerfectLinearLeeCode.two_mul_add_two_le_intLeeWeight_of_card_eq_one
    {C : AddSubgroup (ι → ℤ)} {r : ℕ} (h : C.IsAlmostPerfectLinearLeeCode r)
    (hn : Fintype.card ι = 1) {c : ι → ℤ} (hc : c ∈ C) (hne : c ≠ 0) :
    2 * r + 2 ≤ InformationTheory.intLeeWeight c := by
  classical
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hn
  have hidx : C.index = 2 * r + 2 := by
    rw [h.index_eq, InformationTheory.card_intLeeBall, hn,
      InformationTheory.intLeeBallVolume_one_left]
  let g₀ : ι → ℤ := fun _ ↦ 1
  have hg₀_mem : ((2 * r + 2 : ℕ) • g₀) ∈ C := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change (2 * r + 2 : ℕ) • QuotientAddGroup.mk' C g₀ = 0
    rw [← hidx, AddSubgroup.index]
    exact card_nsmul_eq_zero'
  have hmin := h.two_mul_add_one_le_intLeeWeight hc hne
  by_contra! hlt
  have hwt_eq : InformationTheory.intLeeWeight c = 2 * r + 1 := by omega
  have hci₀ : (c i₀).natAbs = 2 * r + 1 := by
    have huniq : Finset.univ = ({i₀} : Finset ι) := by ext j; simp [hi₀ j]
    rw [InformationTheory.intLeeWeight_def, huniq, Finset.sum_singleton] at hwt_eq
    exact hwt_eq
  have hpos_mem : ((2 * r + 1 : ℕ) • g₀) ∈ C := by
    by_cases hsign : 0 ≤ c i₀
    · have hceq : c = (2 * r + 1 : ℕ) • g₀ := by
        ext j; rw [hi₀ j]; simp only [g₀, Pi.smul_apply, nsmul_eq_mul, mul_one]; omega
      exact hceq ▸ hc
    · have hceq : -c = (2 * r + 1 : ℕ) • g₀ := by
        ext j; rw [hi₀ j]; simp only [g₀, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]; omega
      exact hceq ▸ C.neg_mem hc
  have hone_mem : g₀ ∈ C := by
    have hdiff : ((2 * r + 2 : ℕ) • g₀) - ((2 * r + 1 : ℕ) • g₀) = g₀ := by
      ext j; simp only [g₀, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]; push_cast; ring
    exact hdiff ▸ C.sub_mem hg₀_mem hpos_mem
  have htop : C = ⊤ := by
    rw [eq_top_iff']; intro x
    have hx : x = (x i₀) • g₀ := by ext j; rw [hi₀ j]; simp [g₀]
    exact hx ▸ C.zsmul_mem hone_mem (x i₀)
  rw [htop, AddSubgroup.index_top] at hidx; omega

/-- **One-Dimensional Minimum Weight Attainment**: when `Fintype.card ι = 1`, every almost perfect
linear Lee code `C : AddSubgroup (ι → ℤ)` of radius `r` contains a nonzero codeword of Lee weight
`2 * r + 2`. -/
theorem IsAlmostPerfectLinearLeeCode.exists_intLeeWeight_eq_of_card_eq_one
    {C : AddSubgroup (ι → ℤ)} {r : ℕ} (h : C.IsAlmostPerfectLinearLeeCode r)
    (hn : Fintype.card ι = 1) :
    ∃ c ∈ C, c ≠ 0 ∧ InformationTheory.intLeeWeight c = 2 * r + 2 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hn
  have hidx : C.index = 2 * r + 2 := by
    rw [h.index_eq, InformationTheory.card_intLeeBall, hn,
      InformationTheory.intLeeBallVolume_one_left]
  let c : ι → ℤ := (2 * r + 2 : ℕ) • fun _ ↦ (1 : ℤ)
  have hc_mem : c ∈ C := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change (2 * r + 2 : ℕ) • QuotientAddGroup.mk' C (fun _ ↦ (1 : ℤ)) = 0
    rw [← hidx, AddSubgroup.index]
    exact card_nsmul_eq_zero'
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 i₀
    simp only [c, Pi.smul_apply, nsmul_eq_mul, mul_one, Pi.zero_apply] at h1; omega
  have hwt : InformationTheory.intLeeWeight c = 2 * r + 2 := by
    have huniq : Finset.univ = ({i₀} : Finset ι) := by ext j; simp [hi₀ j]
    rw [InformationTheory.intLeeWeight_def, huniq, Finset.sum_singleton]
    simp only [c, Pi.smul_apply, nsmul_eq_mul, mul_one]; omega
  exact ⟨c, hc_mem, hc_ne, hwt⟩

end LinearLeeCodes

end AddSubgroup

/-! ### Part 5: Canonical Open Conjecture and Concrete Lattice Witnesses -/

namespace InformationTheory

/-- **Almost Perfect Linear Lee Radius-Two Classification Conjecture**
(Xu & Zhou, *IEEE Trans. Inform. Theory* 69(9):5699–5707, 2023): among dimensions
$n \equiv 1, 2, 5 \pmod{6}$, $n = 1$ and $n = 2$ are the only dimensions admitting an almost
perfect linear Lee code of packing radius $2$ in $\mathbb{Z}^n$ (equivalently, for $n \ge 2$ with
$n \equiv 1, 2, 5 \pmod{6}$, existence holds iff $n = 2$). -/
def AlmostPerfectLinearLeeRadiusTwoConjecture : Prop :=
  ∀ n : ℕ, (n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 5) →
    ((∃ C : AddSubgroup (Fin n → ℤ), C.IsAlmostPerfectLinearLeeCode 2) ↔ n = 1 ∨ n = 2)

/-- Definitional expansion of `InformationTheory.AlmostPerfectLinearLeeRadiusTwoConjecture`. -/
theorem almostPerfectLinearLeeRadiusTwoConjecture_def :
    AlmostPerfectLinearLeeRadiusTwoConjecture =
      (∀ n : ℕ, (n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 5) →
        ((∃ C : AddSubgroup (Fin n → ℤ), C.IsAlmostPerfectLinearLeeCode 2) ↔
          n = 1 ∨ n = 2)) := by rfl

@[simp, grind =]
theorem almostPerfectLinearLeeRadiusTwoConjecture_iff :
    AlmostPerfectLinearLeeRadiusTwoConjecture ↔
      ∀ n : ℕ, (n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 5) →
        ((∃ C : AddSubgroup (Fin n → ℤ), C.IsAlmostPerfectLinearLeeCode 2) ↔
          n = 1 ∨ n = 2) := by rfl

private lemma index_zmultiples_fin_one {m : ℕ} (hm : 0 < m) :
    (AddSubgroup.zmultiples (fun _ : Fin 1 ↦ (m : ℤ))).index = m := by
  have : NeZero m := ⟨by omega⟩
  let φ : (Fin 1 → ℤ) →+ ZMod m :=
    { toFun := fun x ↦ (x 0 : ZMod m)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have hsurj : Function.Surjective φ := fun z ↦ ⟨fun _ ↦ (z.val : ℤ), by simp [φ]⟩
  have hker : φ.ker = AddSubgroup.zmultiples (fun _ : Fin 1 ↦ (m : ℤ)) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      ext i; fin_cases i; simpa [Pi.smul_apply, zsmul_eq_mul, mul_comm] using hq.symm
    · rintro ⟨q, rfl⟩
      exact ⟨q, by simp [Pi.smul_apply, mul_comm]⟩
  rw [← hker, AddSubgroup.index,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, Nat.card_zmod]

/-- For every radius `r : ℕ`, the one-dimensional lattice `(2 * r + 1)ℤ` inside `Fin 1 → ℤ` is a
perfect linear Lee code of radius `r`. -/
theorem isPerfectLeeCode_zmultiples_fin_one (r : ℕ) :
    ((AddSubgroup.zmultiples (fun _ : Fin 1 ↦ (2 * r + 1 : ℤ)) : AddSubgroup (Fin 1 → ℤ)) :
      Set (Fin 1 → ℤ)).IsPerfectLeeCode r := by
  rw [AddSubgroup.isPerfectLeeCode_iff_index_eq]
  refine ⟨?_, ?_⟩
  · rw [Set.isLeePacking_iff_two_mul_add_one_le_intLeeDist]
    intro c₁ hc₁ c₂ hc₂ hne
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at hc₁ hc₂
    rcases hc₁ with ⟨q₁, rfl⟩; rcases hc₂ with ⟨q₂, rfl⟩
    have hq : q₁ ≠ q₂ := fun h ↦ hne (by rw [h])
    rw [intLeeDist_eq_sum, Fintype.sum_unique]
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    have hsub : q₁ * (2 * (r : ℤ) + 1) - q₂ * (2 * (r : ℤ) + 1) =
        (q₁ - q₂) * (2 * (r : ℤ) + 1) := by ring
    rw [hsub, Int.natAbs_mul]
    have hm : (2 * (r : ℤ) + 1).natAbs = 2 * r + 1 := by omega
    rw [hm]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Int.natAbs_pos.mpr (sub_ne_zero.mpr hq))
  · have hcast : (fun _ : Fin 1 ↦ (2 * (r : ℤ) + 1)) =
        (fun _ : Fin 1 ↦ ((2 * r + 1 : ℕ) : ℤ)) := by ext _; push_cast; rfl
    rw [hcast, index_zmultiples_fin_one (by omega), card_intLeeBall, Fintype.card_fin,
      intLeeBallVolume_one_left]

/-- For every radius `r : ℕ`, the one-dimensional lattice `(2 * r + 2)ℤ` inside `Fin 1 → ℤ` is an
almost perfect linear Lee code of radius `r`. -/
theorem isAlmostPerfectLinearLeeCode_zmultiples_fin_one (r : ℕ) :
    (AddSubgroup.zmultiples (fun _ : Fin 1 ↦ (2 * r + 2 : ℤ))).IsAlmostPerfectLinearLeeCode r := by
  rw [AddSubgroup.isAlmostPerfectLinearLeeCode_iff_index_eq]
  refine ⟨?_, ?_⟩
  · rw [Set.isLeePacking_iff_two_mul_add_one_le_intLeeDist]
    intro c₁ hc₁ c₂ hc₂ hne
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at hc₁ hc₂
    rcases hc₁ with ⟨q₁, rfl⟩; rcases hc₂ with ⟨q₂, rfl⟩
    have hq : q₁ ≠ q₂ := fun h ↦ hne (by rw [h])
    rw [intLeeDist_eq_sum, Fintype.sum_unique]
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    have hsub : q₁ * (2 * (r : ℤ) + 2) - q₂ * (2 * (r : ℤ) + 2) =
        (q₁ - q₂) * (2 * (r : ℤ) + 2) := by ring
    rw [hsub, Int.natAbs_mul]
    have hm : (2 * (r : ℤ) + 2).natAbs = 2 * r + 2 := by omega
    rw [hm]
    have hmul := le_mul_of_one_le_left (b := 2 * r + 2) (Nat.zero_le _)
      (Int.natAbs_pos.mpr (sub_ne_zero.mpr hq))
    omega
  · have hcast : (fun _ : Fin 1 ↦ (2 * (r : ℤ) + 2)) =
        (fun _ : Fin 1 ↦ ((2 * r + 2 : ℕ) : ℤ)) := by ext _; push_cast; rfl
    rw [hcast, index_zmultiples_fin_one (by omega), card_intLeeBall, Fintype.card_fin,
      intLeeBallVolume_one_left]

/-- **Golomb–Welch Planar Perfect Lee Lattice at Radius $2$**: the sublattice of $\mathbb{Z}^2$
generated by $(2, 3)$ and $(-3, 2)$ has index $13 = V(2, 2)$ and forms a perfect Lee code of
packing radius $2$. -/
theorem isPerfectLeeCode_fin_two_radius_two :
    ((AddSubgroup.closure ({![2, 3], ![-3, 2]} : Set (Fin 2 → ℤ)) : AddSubgroup (Fin 2 → ℤ)) :
      Set (Fin 2 → ℤ)).IsPerfectLeeCode 2 := by
  let L := AddSubgroup.closure ({![2, 3], ![-3, 2]} : Set (Fin 2 → ℤ))
  let ψ : (Fin 2 → ℤ) →+ ZMod 13 :=
    { toFun := fun x ↦ 3 * (x 0 : ZMod 13) - 2 * (x 1 : ZMod 13)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, Int.cast_add]; ring }
  have hsurj : Function.Surjective ψ := fun z ↦
    ⟨![(z.val : ℤ), (z.val : ℤ)], by
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring⟩
  have hker : L = ψ.ker := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker]; decide
      · rw [Set.mem_singleton_iff.mp hv, SetLike.mem_coe, AddMonoidHom.mem_ker]; decide
    · intro x hx
      rw [AddMonoidHom.mem_ker] at hx
      have hdvd : ((13 : ℕ) : ℤ) ∣ 3 * x 0 - 2 * x 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hx
      rcases hdvd with ⟨k, hk⟩
      have hdvd2 : (13 : ℤ) ∣ x 1 + 5 * x 0 := ⟨6 * k - x 0 + x 1, by omega⟩
      rcases hdvd2 with ⟨q, hq⟩
      have h1 : ![(2 : ℤ), 3] ∈ L := AddSubgroup.subset_closure (by simp)
      have h2 : ![(-3 : ℤ), 2] ∈ L := AddSubgroup.subset_closure (by simp)
      have hu₁ : ![(1 : ℤ), -5] ∈ L := by
        have heq : ![(1 : ℤ), -5] = -![(2 : ℤ), 3] - ![(-3 : ℤ), 2] := by ext i; fin_cases i <;> rfl
        exact heq ▸ L.sub_mem (L.neg_mem h1) h2
      have hu₂ : ![(0 : ℤ), 13] ∈ L := by
        have heq : ![(0 : ℤ), 13] = (3 : ℤ) • ![(2 : ℤ), 3] + (2 : ℤ) • ![(-3 : ℤ), 2] := by
          ext i; fin_cases i <;> rfl
        exact heq ▸ L.add_mem (L.zsmul_mem h1 3) (L.zsmul_mem h2 2)
      have hx_eq : x = (x 0) • ![(1 : ℤ), -5] + q • ![(0 : ℤ), 13] := by
        ext i; fin_cases i <;> simp; omega
      exact hx_eq ▸ L.add_mem (L.zsmul_mem hu₁ (x 0)) (L.zsmul_mem hu₂ q)
  change (L : Set (Fin 2 → ℤ)).IsPerfectLeeCode 2
  rw [AddSubgroup.isPerfectLeeCode_iff_index_eq]
  refine ⟨?_, ?_⟩
  · rw [Set.isLeePacking_iff_two_mul_add_one_le_intLeeDist]
    intro c₁ hc₁ c₂ hc₂ hne
    have hdiff_mem : c₁ - c₂ ∈ ψ.ker := hker ▸ L.sub_mem hc₁ hc₂
    rw [AddMonoidHom.mem_ker] at hdiff_mem
    have hdvd : ((13 : ℕ) : ℤ) ∣ 3 * (c₁ 0 - c₂ 0) - 2 * (c₁ 1 - c₂ 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa [ψ] using hdiff_mem
    rcases hdvd with ⟨k, hk⟩
    have hne_coord : c₁ 0 ≠ c₂ 0 ∨ c₁ 1 ≠ c₂ 1 := by
      by_contra! hall; apply hne; ext i; fin_cases i
      · exact hall.1
      · exact hall.2
    rw [intLeeDist_eq_sum, Fin.sum_univ_two]
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    rcases hne_coord with h0 | h1 <;> omega
  · rw [hker, AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv,
      Nat.card_zmod, card_intLeeBall, Fintype.card_fin, intLeeBallVolume_two_right]
    rfl

/-- **Planar Almost Perfect Linear Lee Lattice at Radius $2$** (Xu & Zhou 2023): there exists an
almost perfect linear Lee code of packing radius $2$ in $\mathbb{Z}^2$ (realized by the index-$14$
lattice $\ker(3 x_0 - 2 x_1 \bmod 14)$, generated by $(2, 3)$ and $(-4, 1)$), witnessing the
$n = 2$ direction of `AlmostPerfectLinearLeeRadiusTwoConjecture`. -/
theorem exists_isAlmostPerfectLinearLeeCode_fin_two_radius_two :
    ∃ C : AddSubgroup (Fin 2 → ℤ), C.IsAlmostPerfectLinearLeeCode 2 := by
  let ψ : (Fin 2 → ℤ) →+ ZMod 14 :=
    { toFun := fun x ↦ 3 * (x 0 : ZMod 14) - 2 * (x 1 : ZMod 14)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, Int.cast_add]; ring }
  have hsurj : Function.Surjective ψ := fun z ↦
    ⟨![(z.val : ℤ), (z.val : ℤ)], by
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring⟩
  refine ⟨ψ.ker, ?_⟩
  rw [AddSubgroup.isAlmostPerfectLinearLeeCode_iff_index_eq]
  refine ⟨?_, ?_⟩
  · rw [Set.isLeePacking_iff_two_mul_add_one_le_intLeeDist]
    intro c₁ hc₁ c₂ hc₂ hne
    have hdiff_mem : c₁ - c₂ ∈ ψ.ker := ψ.ker.sub_mem hc₁ hc₂
    rw [AddMonoidHom.mem_ker] at hdiff_mem
    have hdvd : ((14 : ℕ) : ℤ) ∣ 3 * (c₁ 0 - c₂ 0) - 2 * (c₁ 1 - c₂ 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa [ψ] using hdiff_mem
    rcases hdvd with ⟨k, hk⟩
    have hne_coord : c₁ 0 ≠ c₂ 0 ∨ c₁ 1 ≠ c₂ 1 := by
      by_contra! hall; apply hne; ext i; fin_cases i
      · exact hall.1
      · exact hall.2
    rw [intLeeDist_eq_sum, Fin.sum_univ_two]
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    rcases hne_coord with h0 | h1 <;> omega
  · rw [AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv,
      Nat.card_zmod, card_intLeeBall, Fintype.card_fin, intLeeBallVolume_two_right]
    rfl

end InformationTheory
