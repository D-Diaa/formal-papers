module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.LowDimTopology.Plumbing.NegativeDefinite

import PaperLib.LowDimTopology.Plumbing.Basic

/-!
# Antinef Cone and Artin's Fundamental Cycle on Plumbing Lattices

This module develops the order-theoretic foundation for effective cycles on finite plumbing
lattices `TauCeti.PlumbingGraph`:

1. **Off-diagonal monotonicity and the antinef cone**: because off-diagonal entries of
   `P.intersectionMatrix` are nonnegative, `z ↦ P.intersectionForm z (Pi.single v 1)` is monotone in
   coordinates `i ≠ v`. Consequently the **antinef cone** `P.IsAntinef z` (`(A *ᵥ z) v ≤ 0` for all
   `v`) is closed under componentwise infimum `x ⊓ y`. On a negative-definite plumbing, every
   antinef vector satisfies `0 ≤ z`, strict positivity `1 ≤ z v` propagates along graph walks (hence
   holds everywhere for nonzero antinef cycles on preconnected graphs), and the cofactor vector
   `(-P.intersectionMatrix).adjugate *ᵥ 1` satisfies `1 ≤ u v` and `P.IsAntinef u`.
2. **Artin's fundamental cycle**: every finite negative-definite plumbing `P` admits a unique
   componentwise minimum `P.fundamentalCycle hP` among antinef vectors with `1 ≤ z v` for all `v`
   (coinciding with the minimum over `0 < z` when `P` is preconnected and `V` is nonempty), with
   `P.fundamentalCycle hP = 1` iff `degree v ≤ -P.weight v` everywhere.

## Main declarations

- `TauCeti.PlumbingGraph.IsAntinef`, `TauCeti.PlumbingGraph.isAntinef_iff`,
  `TauCeti.PlumbingGraph.IsAntinef.inf`,
  `TauCeti.PlumbingGraph.IsNegativeDefinite.nonneg_of_isAntinef`,
  `TauCeti.PlumbingGraph.IsNegativeDefinite.one_le_of_isAntinef_of_ne_zero`:
  the antinef cone, lattice infimum closure, and positivity on negative-definite plumbings.
- `TauCeti.PlumbingGraph.fundamentalCycle`,
  `TauCeti.PlumbingGraph.IsNegativeDefinite.existsUnique_fundamentalCycle`,
  `TauCeti.PlumbingGraph.fundamentalCycle_le_of_pos_of_isAntinef`,
  `TauCeti.PlumbingGraph.fundamentalCycle_eq_ones_iff`:
  Artin's fundamental cycle, preconnected positivity characterization, and weak diagonal dominance.
-/

open scoped Matrix

public section

namespace TauCeti

namespace PlumbingGraph

/-! ### Part 1: Off-Diagonal Monotonicity, the Antinef Cone, and Positivity -/

section AntinefMatrix

variable {V : Type*} [DecidableEq V]

/-- Off-diagonal entries of a plumbing intersection matrix are nonnegative (`0` or `1`). -/
theorem intersectionMatrix_nonneg_of_ne (P : PlumbingGraph V) {i j : V} (h : i ≠ j) :
    0 ≤ P.intersectionMatrix i j := by
  rw [P.intersectionMatrix_apply_of_ne h]; split_ifs <;> decide

end AntinefMatrix

section Antinef

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Off-diagonal monotonicity of sphere pairings**: if `x ≤ y` in `V → ℤ` and `x v = y v`, then
`P.intersectionForm x (Pi.single v 1) ≤ P.intersectionForm y (Pi.single v 1)`. -/
theorem intersectionForm_single_right_mono_of_eq (P : PlumbingGraph V) {x y : V → ℤ} {v : V}
    (hxy : x ≤ y) (hv : x v = y v) :
    P.intersectionForm x (Pi.single v 1) ≤ P.intersectionForm y (Pi.single v 1) := by
  rw [P.intersectionForm_single_right, P.intersectionForm_single_right]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hiv : i = v
  · subst hiv; rw [hv]
  · exact mul_le_mul_of_nonneg_right (hxy i) (P.intersectionMatrix_nonneg_of_ne hiv)

/-- Nonnegative lattice vectors with disjoint supports have nonnegative intersection pairing. -/
theorem intersectionForm_nonneg_of_disjoint (P : PlumbingGraph V) {x y : V → ℤ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hdisj : ∀ i : V, x i = 0 ∨ y i = 0) : 0 ≤ P.intersectionForm x y := by
  rw [P.intersectionForm_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; rcases hdisj i with hxi | hyi
    · simp [hxi]
    · simp [hyi]
  · exact mul_nonneg (mul_nonneg (by simpa using hx i) (P.intersectionMatrix_nonneg_of_ne hij))
      (by simpa using hy j)

/-- A lattice vector `z : V → ℤ` is **antinef** (`IsAntinef`) if its intersection pairing with
every basis sphere `Pi.single v 1` is nonpositive. -/
def IsAntinef (P : PlumbingGraph V) (z : V → ℤ) : Prop :=
  ∀ v : V, P.intersectionForm z (Pi.single v 1) ≤ 0

/-- Defining characterization of `IsAntinef`: every basis sphere pairs nonpositively with `z`. -/
@[simp, grind =]
theorem isAntinef_iff (P : PlumbingGraph V) (z : V → ℤ) :
    P.IsAntinef z ↔ ∀ v : V, P.intersectionForm z (Pi.single v 1) ≤ 0 := Iff.rfl

/-- Matrix-vector characterization of `IsAntinef`: `(P.intersectionMatrix *ᵥ z) v ≤ 0`
everywhere. -/
theorem isAntinef_iff_mulVec_nonpos (P : PlumbingGraph V) (z : V → ℤ) :
    P.IsAntinef z ↔ ∀ v : V, (P.intersectionMatrix *ᵥ z) v ≤ 0 := by
  simp_rw [isAntinef_iff, P.intersectionForm_single_right_eq_mulVec_apply]

/-- The zero lattice vector is antinef. -/
theorem IsAntinef.zero (P : PlumbingGraph V) : P.IsAntinef 0 := fun _ ↦ by simp

/-- The antinef cone is closed under addition. -/
theorem IsAntinef.add {P : PlumbingGraph V} {x y : V → ℤ} (hx : P.IsAntinef x)
    (hy : P.IsAntinef y) : P.IsAntinef (x + y) := fun v ↦ by
  rw [map_add, LinearMap.add_apply]; exact add_nonpos (hx v) (hy v)

/-- The antinef cone is closed under natural-number scalar multiplication. -/
theorem IsAntinef.nsmul {P : PlumbingGraph V} {x : V → ℤ} (hx : P.IsAntinef x) :
    ∀ n : ℕ, P.IsAntinef (n • x)
  | 0 => by rw [zero_nsmul]; exact IsAntinef.zero P
  | n + 1 => by rw [succ_nsmul]; exact (hx.nsmul n).add hx

/-- Pairing any nonnegative vector against an antinef vector is nonpositive. -/
theorem IsAntinef.intersectionForm_nonpos_of_nonneg {P : PlumbingGraph V} {z : V → ℤ}
    (hz : P.IsAntinef z) {y : V → ℤ} (hy : 0 ≤ y) : P.intersectionForm y z ≤ 0 := by
  rw [← P.sum_intersectionMatrix_mulVec_mul z y]
  exact Finset.sum_nonpos fun v _ ↦ mul_nonpos_of_nonpos_of_nonneg
    ((P.isAntinef_iff_mulVec_nonpos z).mp hz v) (by simpa using hy v)

/-- **Lattice infimum closure of the antinef cone**: if `x` and `y` are antinef, then `x ⊓ y` is
antinef. -/
theorem IsAntinef.inf {P : PlumbingGraph V} {x y : V → ℤ} (hx : P.IsAntinef x)
    (hy : P.IsAntinef y) : P.IsAntinef (x ⊓ y) := fun v ↦ by
  rcases le_total (x v) (y v) with hle | hle
  · exact (P.intersectionForm_single_right_mono_of_eq inf_le_left (inf_of_le_left hle)).trans (hx v)
  · exact (P.intersectionForm_single_right_mono_of_eq inf_le_right
      (inf_of_le_right hle)).trans (hy v)

/-- **Nonnegativity of antinef cycles on negative-definite plumbings**: if `P` is negative definite
and `z` is antinef, then `0 ≤ z`. -/
theorem IsNegativeDefinite.nonneg_of_isAntinef {P : PlumbingGraph V} (hP : P.IsNegativeDefinite)
    {z : V → ℤ} (hz : P.IsAntinef z) : 0 ≤ z := by
  set zPos : V → ℤ := z ⊔ 0
  set zNeg : V → ℤ := (-z) ⊔ 0
  have hdecomp : z = zPos - zNeg := funext fun i ↦ by
    simp only [zPos, zNeg, Pi.sub_apply, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]; omega
  have hdisj : ∀ i : V, zNeg i = 0 ∨ zPos i = 0 := fun i ↦ by
    simp only [zPos, zNeg, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]; omega
  have hcross := P.intersectionForm_nonneg_of_disjoint le_sup_right le_sup_right hdisj
  have hpair := hz.intersectionForm_nonpos_of_nonneg (y := zNeg) le_sup_right
  have hexp : P.intersectionForm zNeg z =
      P.intersectionForm zNeg zPos - P.intersectionForm zNeg zNeg := by
    conv_lhs => rw [hdecomp]
    rw [map_sub]
  have hzNeg_zero : zNeg = 0 := (hP.intersectionForm_self_eq_zero_iff zNeg).mp
    (le_antisymm (hP.intersectionForm_self_nonpos zNeg) (by linarith))
  intro i
  have hi : ((-z) ⊔ 0) i = (0 : V → ℤ) i := congrFun hzNeg_zero i
  simp only [Pi.sup_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega

/-- On a negative-definite plumbing, every nonzero antinef vector pairs strictly negatively with at
least one basis sphere. -/
theorem IsNegativeDefinite.exists_intersectionForm_single_neg_of_isAntinef {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) {z : V → ℤ} (hz : P.IsAntinef z) (hz0 : z ≠ 0) :
    ∃ v : V, P.intersectionForm z (Pi.single v 1) < 0 := by
  by_contra hcon; push Not at hcon
  refine hz0 (hP.mulVec_injective (funext fun v ↦ ?_))
  dsimp only
  rw [Matrix.mulVec_zero, Pi.zero_apply, ← P.intersectionForm_single_right_eq_mulVec_apply]
  exact le_antisymm (hz v) (hcon v)

/-- On a negative-definite plumbing, strict positivity `1 ≤ z u` of an antinef cycle `z` propagates
along reachability in `P.toSimpleGraph`. -/
theorem IsNegativeDefinite.one_le_of_isAntinef_of_reachable {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) {z : V → ℤ} (hz : P.IsAntinef z) {u v : V}
    (hreach : P.toSimpleGraph.Reachable u v) (hu : 1 ≤ z u) : 1 ≤ z v := by
  have hnonneg : ∀ i : V, 0 ≤ z i := fun i ↦ by simpa using hP.nonneg_of_isAntinef hz i
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact hu
  | @cons a b _ hadj _ ih =>
    refine ih ?_; by_contra hb
    have hzb : z b = 0 := by have := hnonneg b; omega
    have hle : z a * P.intersectionMatrix a b ≤ P.intersectionForm z (Pi.single b 1) := by
      rw [P.intersectionForm_single_right]
      refine Finset.single_le_sum (f := fun i ↦ z i * P.intersectionMatrix i b)
        (fun i _ ↦ ?_) (Finset.mem_univ a)
      by_cases hib : i = b
      · subst hib; simp [hzb]
      · exact mul_nonneg (hnonneg i) (P.intersectionMatrix_nonneg_of_ne hib)
    rw [P.intersectionMatrix_of_adj hadj, mul_one] at hle
    have := hz b; omega

/-- **Strict positivity of nonzero antinef cycles on preconnected negative-definite plumbings**: if
`P` is negative definite, `P.toSimpleGraph` is preconnected, and `z ≠ 0` is antinef, then
`1 ≤ z v` for every `v : V`. -/
theorem IsNegativeDefinite.one_le_of_isAntinef_of_ne_zero {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) {z : V → ℤ}
    (hz : P.IsAntinef z) (hz0 : z ≠ 0) (v : V) : 1 ≤ z v := by
  obtain ⟨u, hu0⟩ := Function.ne_iff.mp hz0; rw [Pi.zero_apply] at hu0
  have hnn : 0 ≤ z u := by simpa using hP.nonneg_of_isAntinef hz u
  exact hP.one_le_of_isAntinef_of_reachable hz (hconn u v) (by omega)

/-- Pairing `(-P.intersectionMatrix).adjugate *ᵥ 1` with any basis sphere gives
`-(-P.intersectionMatrix).det`. -/
theorem intersectionForm_adjugate_neg_ones_single (P : PlumbingGraph V) (v : V) :
    P.intersectionForm ((-P.intersectionMatrix).adjugate *ᵥ fun _ ↦ 1) (Pi.single v 1) =
      -(-P.intersectionMatrix).det := by
  have hmul : P.intersectionMatrix *ᵥ ((-P.intersectionMatrix).adjugate *ᵥ fun _ : V ↦ (1 : ℤ)) =
      -(((-P.intersectionMatrix) * (-P.intersectionMatrix).adjugate) *ᵥ fun _ ↦ 1) := by
    rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, neg_neg, Matrix.mulVec_mulVec]
  rw [P.intersectionForm_single_right_eq_mulVec_apply, hmul, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec]; simp

/-- On a negative-definite plumbing, `(-P.intersectionMatrix).adjugate *ᵥ 1` pairs strictly
negatively (`= -det(-A) < 0`) with every basis sphere. -/
theorem IsNegativeDefinite.intersectionForm_adjugate_neg_ones_single_neg {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (v : V) :
    P.intersectionForm ((-P.intersectionMatrix).adjugate *ᵥ fun _ ↦ 1) (Pi.single v 1) < 0 := by
  rw [P.intersectionForm_adjugate_neg_ones_single]
  linarith [(P.isNegativeDefinite_iff.mp hP).det_pos]

/-- On a negative-definite plumbing, `(-P.intersectionMatrix).adjugate *ᵥ 1` is antinef and every
coordinate is at least `1`. -/
theorem IsNegativeDefinite.one_le_adjugate_neg_ones {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) :
    (∀ v : V, 1 ≤ ((-P.intersectionMatrix).adjugate *ᵥ fun _ ↦ 1) v) ∧
      P.IsAntinef ((-P.intersectionMatrix).adjugate *ᵥ fun _ ↦ 1) := by
  set u : V → ℤ := (-P.intersectionMatrix).adjugate *ᵥ fun _ ↦ 1
  have hneg : ∀ v : V, P.intersectionForm u (Pi.single v 1) < 0 := fun v ↦ by
    rw [P.intersectionForm_adjugate_neg_ones_single]
    linarith [(P.isNegativeDefinite_iff.mp hP).det_pos]
  have hant : P.IsAntinef u := fun v ↦ (hneg v).le
  have hnn : ∀ i : V, 0 ≤ u i := fun i ↦ by simpa using hP.nonneg_of_isAntinef hant i
  refine ⟨fun v ↦ ?_, hant⟩; by_contra hv
  have huv : u v = 0 := by have := hnn v; omega
  refine not_lt_of_ge ?_ (hneg v)
  rw [P.intersectionForm_single_right]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hiv : i = v
  · subst hiv; simp [huv]
  · exact mul_nonneg (hnn i) (P.intersectionMatrix_nonneg_of_ne hiv)

end Antinef

/-! ### Part 2: Artin's Fundamental Cycle -/

section FundamentalCycle

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Existence and uniqueness of Artin's fundamental cycle**: on any finite negative-definite
plumbing `P`, `{z : V → ℤ | (∀ v, 1 ≤ z v) ∧ P.IsAntinef z}` has a unique componentwise minimum. -/
theorem IsNegativeDefinite.existsUnique_fundamentalCycle {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) :
    ∃! z : V → ℤ, ((∀ v, 1 ≤ z v) ∧ P.IsAntinef z) ∧
      ∀ w : V → ℤ, (∀ v, 1 ≤ w v) → P.IsAntinef w → z ≤ w := by
  classical
  let A₁ : Set (V → ℤ) := {z | (∀ v, 1 ≤ z v) ∧ P.IsAntinef z}
  have hne : ((fun z : V → ℤ ↦ ∑ v : V, (z v).toNat) '' A₁).Nonempty :=
    ⟨_, ⟨(-P.intersectionMatrix).adjugate *ᵥ fun _ ↦ 1, hP.one_le_adjugate_neg_ones, rfl⟩⟩
  obtain ⟨z₀, hz₀A, hdeg⟩ := Nat.find_spec hne
  dsimp only at hdeg
  have hz₀_le : ∀ w ∈ A₁, z₀ ≤ w := fun w hw ↦ by
    have hinf : z₀ ⊓ w ∈ A₁ := ⟨fun v ↦ le_inf (hz₀A.1 v) (hw.1 v), hz₀A.2.inf hw.2⟩
    have hmin : (∑ v : V, (z₀ v).toNat) ≤ ∑ v : V, ((z₀ ⊓ w) v).toNat := by
      rw [hdeg]; exact Nat.find_min' hne ⟨z₀ ⊓ w, hinf, rfl⟩
    have hterm : ∀ v ∈ (Finset.univ : Finset V), ((z₀ ⊓ w) v).toNat ≤ (z₀ v).toNat :=
      fun v _ ↦ Int.toNat_le_toNat (inf_le_left (a := z₀) (b := w) v)
    have hall := (Finset.sum_eq_sum_iff_of_le hterm).mp (le_antisymm (Finset.sum_le_sum hterm) hmin)
    intro v
    have hv : (((z₀ ⊓ w) v).toNat : ℤ) = ((z₀ v).toNat : ℤ) :=
      congrArg Nat.cast (hall v (Finset.mem_univ v))
    have h1 := hinf.1 v; have h2 := hz₀A.1 v
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hv
    exact hv ▸ inf_le_right (a := z₀) (b := w) v
  refine ⟨z₀, ⟨hz₀A, fun w hw₁ hwA ↦ hz₀_le w ⟨hw₁, hwA⟩⟩, fun z₁ ⟨hz₁A, hz₁_le⟩ ↦ ?_⟩
  exact le_antisymm (hz₁_le z₀ hz₀A.1 hz₀A.2) (hz₀_le z₁ hz₁A)

/-- **Artin's fundamental cycle** `P.fundamentalCycle hP` of a finite negative-definite plumbing
`P`: the unique componentwise minimum of `{z : V → ℤ | (∀ v, 1 ≤ z v) ∧ P.IsAntinef z}`. -/
noncomputable def fundamentalCycle (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) : V → ℤ :=
  hP.existsUnique_fundamentalCycle.choose

/-- Defining witness specification of `P.fundamentalCycle hP`. -/
theorem fundamentalCycle_def (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    P.fundamentalCycle hP = hP.existsUnique_fundamentalCycle.choose := by rfl

/-- Proof-irrelevant congruence of `fundamentalCycle` across equal plumbing graphs. -/
theorem fundamentalCycle_congr {P Q : PlumbingGraph V} (hPQ : P = Q) (hP : P.IsNegativeDefinite)
    (hQ : Q.IsNegativeDefinite) : P.fundamentalCycle hP = Q.fundamentalCycle hQ := by
  subst hPQ; rfl

/-- Every coordinate of `P.fundamentalCycle hP` is at least `1`. -/
theorem one_le_fundamentalCycle (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) (v : V) :
    1 ≤ P.fundamentalCycle hP v := hP.existsUnique_fundamentalCycle.choose_spec.1.1.1 v

/-- `P.fundamentalCycle hP` is componentwise nonnegative. -/
theorem fundamentalCycle_nonneg (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    0 ≤ P.fundamentalCycle hP := fun v ↦ by
  rw [Pi.zero_apply]; linarith [P.one_le_fundamentalCycle hP v]

/-- `P.fundamentalCycle hP` is antinef. -/
theorem fundamentalCycle_isAntinef (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    P.IsAntinef (P.fundamentalCycle hP) := hP.existsUnique_fundamentalCycle.choose_spec.1.1.2

/-- `P.fundamentalCycle hP` is `≤` every antinef vector `z` satisfying `∀ v, 1 ≤ z v`. -/
theorem fundamentalCycle_le (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) {z : V → ℤ}
    (hz₁ : ∀ v, 1 ≤ z v) (hz : P.IsAntinef z) : P.fundamentalCycle hP ≤ z :=
  hP.existsUnique_fundamentalCycle.choose_spec.1.2 z hz₁ hz

/-- Uniqueness characterization of `P.fundamentalCycle hP`. -/
theorem fundamentalCycle_eq_iff (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) (z : V → ℤ) :
    P.fundamentalCycle hP = z ↔
      ((∀ v, 1 ≤ z v) ∧ P.IsAntinef z) ∧
        ∀ w : V → ℤ, (∀ v, 1 ≤ w v) → P.IsAntinef w → z ≤ w :=
  ⟨by rintro rfl; exact hP.existsUnique_fundamentalCycle.choose_spec.1,
    fun hz ↦ hP.existsUnique_fundamentalCycle.unique
      hP.existsUnique_fundamentalCycle.choose_spec.1 hz⟩

/-- On an empty vertex type, Artin's fundamental cycle is identically zero. -/
@[simp]
theorem fundamentalCycle_of_isEmpty [IsEmpty V] (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) : P.fundamentalCycle hP = 0 := Subsingleton.elim _ _

/-- On a nonempty vertex set, `P.fundamentalCycle hP` is nonzero. -/
theorem fundamentalCycle_ne_zero [Nonempty V] (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    P.fundamentalCycle hP ≠ 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro h0; have hv := P.one_le_fundamentalCycle hP v₀; rw [h0, Pi.zero_apply] at hv; omega

/-- On a nonempty vertex set, `0 < P.fundamentalCycle hP`. -/
theorem fundamentalCycle_pos [Nonempty V] (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    0 < P.fundamentalCycle hP :=
  lt_of_le_of_ne (P.fundamentalCycle_nonneg hP) (P.fundamentalCycle_ne_zero hP).symm

/-- On a nonempty vertex set, the self-intersection of `P.fundamentalCycle hP` is negative. -/
theorem intersectionForm_fundamentalCycle_self_neg [Nonempty V] (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) :
    P.intersectionForm (P.fundamentalCycle hP) (P.fundamentalCycle hP) < 0 :=
  hP.intersectionForm_self_neg (P.fundamentalCycle_ne_zero hP)

/-- **Preconnected minimality of Artin's fundamental cycle**: if `P` is negative definite and
`P.toSimpleGraph` is preconnected, then `P.fundamentalCycle hP ≤ z` for every positive antinef
cycle `0 < z`. -/
theorem fundamentalCycle_le_of_pos_of_isAntinef (P : PlumbingGraph V) (hP : P.IsNegativeDefinite)
    (hconn : P.toSimpleGraph.Preconnected) {z : V → ℤ} (hz_pos : 0 < z) (hz : P.IsAntinef z) :
    P.fundamentalCycle hP ≤ z :=
  P.fundamentalCycle_le hP (hP.one_le_of_isAntinef_of_ne_zero hconn hz hz_pos.ne') hz

/-- On a nonempty preconnected negative-definite plumbing, `P.fundamentalCycle hP` is the unique
componentwise minimum of `{z : V → ℤ | 0 < z ∧ P.IsAntinef z}`. -/
theorem existsUnique_pos_isAntinef_minimal [Nonempty V] (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) :
    ∃! z : V → ℤ, (0 < z ∧ P.IsAntinef z) ∧ ∀ w : V → ℤ, 0 < w → P.IsAntinef w → z ≤ w := by
  refine ⟨P.fundamentalCycle hP, ⟨⟨P.fundamentalCycle_pos hP, P.fundamentalCycle_isAntinef hP⟩,
    fun w hw_pos hw ↦ P.fundamentalCycle_le_of_pos_of_isAntinef hP hconn hw_pos hw⟩, ?_⟩
  rintro z ⟨⟨hz_pos, hz⟩, hz_le⟩
  exact le_antisymm
    (hz_le (P.fundamentalCycle hP) (P.fundamentalCycle_pos hP) (P.fundamentalCycle_isAntinef hP))
    (P.fundamentalCycle_le_of_pos_of_isAntinef hP hconn hz_pos hz)

/-- Pairing `fun _ ↦ 1` with the `v`-th basis sphere computes `P.weight v + degree v`. -/
theorem intersectionForm_ones_single_right (P : PlumbingGraph V) (v : V) :
    P.intersectionForm (fun _ ↦ 1) (Pi.single v 1) =
      P.weight v + (P.toSimpleGraph.degree v : ℤ) := by
  rw [P.intersectionForm_single_right]
  simp_rw [one_mul, P.intersectionMatrix_apply, Finset.sum_add_distrib, P.toSimpleGraph.adj_comm]
  simp [P.sum_ite_adj_const]

/-- **Weak diagonal-dominance characterization of `Z_P = 1`**: on a negative-definite plumbing `P`,
`P.fundamentalCycle hP = fun _ ↦ 1` holds if and only if `degree v ≤ -P.weight v` for all `v`. -/
theorem fundamentalCycle_eq_ones_iff (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    P.fundamentalCycle hP = (fun _ ↦ 1) ↔
      ∀ v : V, (P.toSimpleGraph.degree v : ℤ) ≤ -P.weight v := by
  have hones : P.IsAntinef (fun _ ↦ 1) ↔
      ∀ v : V, (P.toSimpleGraph.degree v : ℤ) ≤ -P.weight v := by
    simp_rw [isAntinef_iff, P.intersectionForm_ones_single_right]
    exact forall_congr' fun _ ↦ by omega
  rw [← hones]
  exact ⟨fun heq ↦ heq ▸ P.fundamentalCycle_isAntinef hP, fun ha ↦
    le_antisymm (P.fundamentalCycle_le hP (fun _ ↦ le_rfl) ha)
      (fun v ↦ P.one_le_fundamentalCycle hP v)⟩

end FundamentalCycle

end PlumbingGraph

end TauCeti
