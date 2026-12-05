module

public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Elliptic Hall Algebra, Positive-Slope Half-Algebras, and Floor-Step Exponents

This module formalizes planar lattice half-plane geometry and empty lattice triangles, floor-step
exponent combinatorics and pole-at-zero regularity criteria, and the algebraic structure factors,
ribbon and complete generator recursions, central specialization cancellations, and positive-slope
half-subalgebra cones $\mathcal{A}^{(r)}$ of the Burban–Schiffmann elliptic Hall algebra.

## Main declarations

- `EllipticHallAlgebra.InUpperHalfPlane`, `EllipticHallAlgebra.InLowerHalfPlane`,
  `EllipticHallAlgebra.latticeGcd`, `EllipticHallAlgebra.IsPrimitiveLatticePoint`,
  `EllipticHallAlgebra.primitiveRayDir`, `EllipticHallAlgebra.latticeCross`,
  `EllipticHallAlgebra.latticeCrossBilin`, `EllipticHallAlgebra.AreCollinearLatticePoints`,
  `EllipticHallAlgebra.InOpenLatticeTriangleInterior`,
  `EllipticHallAlgebra.HasAtLeastTwoPrimitiveEdges`,
  `EllipticHallAlgebra.IsEmptyLatticeTriangle`, `EllipticHallAlgebra.triangleGcdFactor`
- `EllipticHallAlgebra.floorStepExponent`, `EllipticHallAlgebra.floorStepSuffixSum`,
  `EllipticHallAlgebra.ellipticHallBoxFactor`, `EllipticHallAlgebra.reducedBoxFactor`,
  `EllipticHallAlgebra.emptyTriangleCentralMultiplier`, `EllipticHallAlgebra.reducedRibbonAux`,
  `EllipticHallAlgebra.reducedRibbonSeq`, `EllipticHallAlgebra.ribbonSeq`,
  `EllipticHallAlgebra.completeFromRibbonSum`, `EllipticHallAlgebra.collinearCentralQuotient`,
  `EllipticHallAlgebra.InPositiveHalfIndex`, `EllipticHallAlgebra.InZeroSlopeIndex`,
  `EllipticHallAlgebra.InNegativeHalfIndex`, `EllipticHallAlgebra.InSlopeHalfAlgebraIndex`
-/

@[expose] public section

namespace EllipticHallAlgebra

/-- Upper (right) half-plane $\mathbb{Z}_+^2$: $n > 0$, or $n = 0$ and $m > 0$. -/
def InUpperHalfPlane (p : ℤ × ℤ) : Prop := 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)

/-- Unfolded characterization of `EllipticHallAlgebra.InUpperHalfPlane`. -/
lemma inUpperHalfPlane_iff {p : ℤ × ℤ} :
    InUpperHalfPlane p ↔ 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2) := Iff.rfl

/-- Membership in $\mathbb{Z}_+^2$ is equivalent to $(0, 0) <_{\mathrm{lex}} p$. -/
theorem inUpperHalfPlane_iff_toLex_lt {p : ℤ × ℤ} :
    InUpperHalfPlane p ↔ toLex (0, 0) < toLex p := by
  rw [Prod.Lex.toLex_lt_toLex, inUpperHalfPlane_iff]; simp [eq_comm]

/-- Non-vacuity witness for `EllipticHallAlgebra.InUpperHalfPlane`. -/
lemma exists_inUpperHalfPlane : ∃ p : ℤ × ℤ, InUpperHalfPlane p := ⟨(1, 0), Or.inl zero_lt_one⟩

/-- Non-tautology witness for `EllipticHallAlgebra.InUpperHalfPlane`. -/
lemma exists_not_inUpperHalfPlane : ∃ p : ℤ × ℤ, ¬ InUpperHalfPlane p :=
  ⟨(0, 0), by simp [InUpperHalfPlane]⟩

/-- Lower (left) half-plane $\mathbb{Z}_-^2$: $n < 0$, or $n = 0$ and $m < 0$. -/
def InLowerHalfPlane (p : ℤ × ℤ) : Prop := p.1 < 0 ∨ (p.1 = 0 ∧ p.2 < 0)

/-- Unfolded characterization of `EllipticHallAlgebra.InLowerHalfPlane`. -/
lemma inLowerHalfPlane_iff {p : ℤ × ℤ} :
    InLowerHalfPlane p ↔ p.1 < 0 ∨ (p.1 = 0 ∧ p.2 < 0) := Iff.rfl

/-- Membership in $\mathbb{Z}_-^2$ is equivalent to $p <_{\mathrm{lex}} (0, 0)$. -/
theorem inLowerHalfPlane_iff_toLex_lt {p : ℤ × ℤ} :
    InLowerHalfPlane p ↔ toLex p < toLex (0, 0) := by
  rw [Prod.Lex.toLex_lt_toLex, inLowerHalfPlane_iff]

/-- Non-vacuity witness for `EllipticHallAlgebra.InLowerHalfPlane`. -/
lemma exists_inLowerHalfPlane : ∃ p : ℤ × ℤ, InLowerHalfPlane p := ⟨(-1, 0), Or.inl (by omega)⟩

/-- Non-tautology witness for `EllipticHallAlgebra.InLowerHalfPlane`. -/
lemma exists_not_inLowerHalfPlane : ∃ p : ℤ × ℤ, ¬ InLowerHalfPlane p :=
  ⟨(0, 0), by simp [InLowerHalfPlane]⟩

/-- Every lattice point in $\mathbb{Z}_+^2$ is nonzero. -/
theorem inUpperHalfPlane_ne_zero {p : ℤ × ℤ} (hp : InUpperHalfPlane p) : p ≠ (0, 0) := by
  rintro rfl; simp [InUpperHalfPlane] at hp

/-- Every lattice point in $\mathbb{Z}_-^2$ is nonzero. -/
theorem inLowerHalfPlane_ne_zero {p : ℤ × ℤ} (hp : InLowerHalfPlane p) : p ≠ (0, 0) := by
  rintro rfl; simp [InLowerHalfPlane] at hp

/-- The upper half-plane $\mathbb{Z}_+^2$ and lower half-plane $\mathbb{Z}_-^2$ are disjoint. -/
theorem not_inUpperHalfPlane_and_inLowerHalfPlane (p : ℤ × ℤ) :
    ¬ (InUpperHalfPlane p ∧ InLowerHalfPlane p) := by
  rintro ⟨h1 | ⟨h1, h2⟩, h3 | ⟨h3, h4⟩⟩ <;> omega

/-- Trichotomy on $\mathbb{Z}^2 \setminus \{(0, 0)\}$ into $\mathbb{Z}_+^2$ and $\mathbb{Z}_-^2$. -/
theorem ne_zero_iff_inUpperHalfPlane_or_inLowerHalfPlane {p : ℤ × ℤ} :
    p ≠ (0, 0) ↔ InUpperHalfPlane p ∨ InLowerHalfPlane p := by
  simp only [InUpperHalfPlane, InLowerHalfPlane, ne_eq, Prod.ext_iff]; omega

/-- Negation on $\mathbb{Z}^2$ maps $\mathbb{Z}_-^2$ onto $\mathbb{Z}_+^2$. -/
theorem inUpperHalfPlane_neg_iff {p : ℤ × ℤ} : InUpperHalfPlane (-p) ↔ InLowerHalfPlane p := by
  simp only [InUpperHalfPlane, InLowerHalfPlane, Prod.fst_neg, Prod.snd_neg]; omega

/-- Negation on $\mathbb{Z}^2$ maps $\mathbb{Z}_+^2$ onto $\mathbb{Z}_-^2$. -/
theorem inLowerHalfPlane_neg_iff {p : ℤ × ℤ} : InLowerHalfPlane (-p) ↔ InUpperHalfPlane p := by
  simp only [InUpperHalfPlane, InLowerHalfPlane, Prod.fst_neg, Prod.snd_neg]; omega

/-- The upper half-plane $\mathbb{Z}_+^2$ is closed under addition. -/
theorem InUpperHalfPlane.add {p q : ℤ × ℤ} (hp : InUpperHalfPlane p) (hq : InUpperHalfPlane q) :
    InUpperHalfPlane (p + q) := by
  simp only [InUpperHalfPlane, Prod.fst_add, Prod.snd_add] at *
  rcases hp with h1 | ⟨h1, h2⟩ <;> rcases hq with h3 | ⟨h3, h4⟩ <;> omega

/-- The lower half-plane $\mathbb{Z}_-^2$ is closed under addition. -/
theorem InLowerHalfPlane.add {p q : ℤ × ℤ} (hp : InLowerHalfPlane p) (hq : InLowerHalfPlane q) :
    InLowerHalfPlane (p + q) := by
  simp only [InLowerHalfPlane, Prod.fst_add, Prod.snd_add] at *
  rcases hp with h1 | ⟨h1, h2⟩ <;> rcases hq with h3 | ⟨h3, h4⟩ <;> omega

/-- Positive integer ray scaling preserves membership in $\mathbb{Z}_+^2$. -/
theorem inUpperHalfPlane_smul_iff {k : ℤ} (hk : 0 < k) {p : ℤ × ℤ} :
    InUpperHalfPlane (k • p) ↔ InUpperHalfPlane p := by
  simp only [InUpperHalfPlane, Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, Int.cast_id,
    mul_pos_iff_of_pos_left hk, mul_eq_zero, hk.ne', false_or]

/-- Positive integer ray scaling preserves membership in $\mathbb{Z}_-^2$. -/
theorem inLowerHalfPlane_smul_iff {k : ℤ} (hk : 0 < k) {p : ℤ × ℤ} :
    InLowerHalfPlane (k • p) ↔ InLowerHalfPlane p := by
  rw [← inUpperHalfPlane_neg_iff, ← smul_neg, inUpperHalfPlane_smul_iff hk,
    inUpperHalfPlane_neg_iff]

/-- Lattice greatest common divisor $\gcd(n, m) \in \mathbb{N}$ of $p = (n, m) \in \mathbb{Z}^2$. -/
def latticeGcd (p : ℤ × ℤ) : ℕ := Int.gcd p.1 p.2

/-- Unfolded definition of `EllipticHallAlgebra.latticeGcd`. -/
lemma latticeGcd_def (p : ℤ × ℤ) : latticeGcd p = Int.gcd p.1 p.2 := rfl

/-- The lattice greatest common divisor of `(0, 0)` is `0`. -/
@[simp, grind =] lemma latticeGcd_zero : latticeGcd (0, 0) = 0 := by simp [latticeGcd]

/-- Negating a lattice point preserves `EllipticHallAlgebra.latticeGcd`. -/
@[simp, grind =] lemma latticeGcd_neg (p : ℤ × ℤ) : latticeGcd (-p) = latticeGcd p := by
  simp [latticeGcd]

/-- The lattice greatest common divisor is symmetric under swapping coordinates. -/
theorem latticeGcd_swap (p : ℤ × ℤ) : latticeGcd p.swap = latticeGcd p := by
  simp [latticeGcd, Int.gcd_comm]

/-- A lattice point $p = (n, m) \in \mathbb{Z}^2$ is primitive if $\gcd(n, m) = 1$. -/
def IsPrimitiveLatticePoint (p : ℤ × ℤ) : Prop := latticeGcd p = 1

/-- Unfolded characterization of `EllipticHallAlgebra.IsPrimitiveLatticePoint`. -/
lemma isPrimitiveLatticePoint_iff {p : ℤ × ℤ} :
    IsPrimitiveLatticePoint p ↔ latticeGcd p = 1 := Iff.rfl

/-- A lattice point $p = (n, m)$ is primitive iff `IsCoprime p.1 p.2` holds in $\mathbb{Z}$. -/
theorem isPrimitiveLatticePoint_iff_isCoprime {p : ℤ × ℤ} :
    IsPrimitiveLatticePoint p ↔ IsCoprime p.1 p.2 := Int.isCoprime_iff_gcd_eq_one.symm

/-- Non-vacuity witness for `EllipticHallAlgebra.IsPrimitiveLatticePoint`. -/
lemma exists_isPrimitiveLatticePoint : ∃ p : ℤ × ℤ, IsPrimitiveLatticePoint p := ⟨(1, 0), rfl⟩

/-- Non-tautology witness for `EllipticHallAlgebra.IsPrimitiveLatticePoint`. -/
lemma exists_not_isPrimitiveLatticePoint : ∃ p : ℤ × ℤ, ¬ IsPrimitiveLatticePoint p :=
  ⟨(2, 2), by simp [IsPrimitiveLatticePoint, latticeGcd]⟩

/-- Primitive ray direction $(n / \gcd(n, m), m / \gcd(n, m)) \in \mathbb{Z}^2$ of $p = (n, m)$
(mapping $(0, 0)$ to $(0, 0)$ by convention; primitivity holds for $p \neq (0, 0)$). -/
def primitiveRayDir (p : ℤ × ℤ) : ℤ × ℤ := (p.1 / (latticeGcd p : ℤ), p.2 / (latticeGcd p : ℤ))

/-- Coordinate evaluation of `EllipticHallAlgebra.primitiveRayDir`. -/
lemma primitiveRayDir_apply (p : ℤ × ℤ) :
    primitiveRayDir p = (p.1 / (latticeGcd p : ℤ), p.2 / (latticeGcd p : ℤ)) := rfl

/-- For any nonzero lattice point $p \neq (0, 0)$, `latticeGcd p` is strictly positive. -/
theorem latticeGcd_pos_of_ne_zero {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : 0 < latticeGcd p := by
  rw [Nat.pos_iff_ne_zero, ne_eq, latticeGcd, Int.gcd_eq_zero_iff]
  exact fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)

/-- Every $p \in \mathbb{Z}^2$ decomposes as $p = \gcd(n, m) \cdot \mathrm{primitiveRayDir}(p)$. -/
theorem eq_latticeGcd_smul_primitiveRayDir (p : ℤ × ℤ) :
    ((latticeGcd p : ℤ) • primitiveRayDir p) = p :=
  Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left p.1 p.2))
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right p.1 p.2))

/-- For any nonzero lattice point $p \neq (0, 0)$, `primitiveRayDir p` is primitive. -/
theorem isPrimitiveLatticePoint_primitiveRayDir {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    IsPrimitiveLatticePoint (primitiveRayDir p) := by
  have hg : 0 < latticeGcd p := latticeGcd_pos_of_ne_zero hp
  dsimp [IsPrimitiveLatticePoint, latticeGcd, primitiveRayDir]
  rw [Int.gcd_ediv (Int.gcd_dvd_left p.1 p.2) (Int.gcd_dvd_right p.1 p.2)]
  exact Nat.div_self hg

/-- For $p \neq (0, 0)$, `primitiveRayDir p` lies in $\mathbb{Z}_+^2$ iff $p \in \mathbb{Z}_+^2$. -/
theorem inUpperHalfPlane_primitiveRayDir_iff {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    InUpperHalfPlane (primitiveRayDir p) ↔ InUpperHalfPlane p := by
  have hg : (0 : ℤ) < (latticeGcd p : ℤ) := Int.natCast_pos.mpr (latticeGcd_pos_of_ne_zero hp)
  rw [← inUpperHalfPlane_smul_iff hg, eq_latticeGcd_smul_primitiveRayDir]

/-- For $p \neq (0, 0)$, `primitiveRayDir p` lies in $\mathbb{Z}_-^2$ iff $p \in \mathbb{Z}_-^2$. -/
theorem inLowerHalfPlane_primitiveRayDir_iff {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    InLowerHalfPlane (primitiveRayDir p) ↔ InLowerHalfPlane p := by
  have hg : (0 : ℤ) < (latticeGcd p : ℤ) := Int.natCast_pos.mpr (latticeGcd_pos_of_ne_zero hp)
  rw [← inLowerHalfPlane_smul_iff hg, eq_latticeGcd_smul_primitiveRayDir]

/-- Planar lattice cross-product $\mathrm{latticeCross}((n, m), (n', m')) = n m' - n' m$. -/
def latticeCross (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - q.1 * p.2

/-- Unfolded definition of `EllipticHallAlgebra.latticeCross`. -/
lemma latticeCross_def (p q : ℤ × ℤ) : latticeCross p q = p.1 * q.2 - q.1 * p.2 := rfl

/-- Alternating property: `latticeCross p p = 0`. -/
@[simp, grind =] lemma latticeCross_self (p : ℤ × ℤ) : latticeCross p p = 0 := by
  simp [latticeCross]

/-- Skew-symmetry: $\mathrm{latticeCross}(p, q) = -\mathrm{latticeCross}(q, p)$. -/
theorem latticeCross_anticomm (p q : ℤ × ℤ) : latticeCross p q = -latticeCross q p := by
  dsimp [latticeCross]; ring

/-- `EllipticHallAlgebra.latticeCross` vanishes when its left argument is `0`. -/
@[simp, grind =] lemma latticeCross_zero_left (q : ℤ × ℤ) : latticeCross 0 q = 0 := by
  simp [latticeCross]

/-- `EllipticHallAlgebra.latticeCross` vanishes when its right argument is `0`. -/
@[simp, grind =] lemma latticeCross_zero_right (p : ℤ × ℤ) : latticeCross p 0 = 0 := by
  simp [latticeCross]

/-- Negation in the left argument negates `EllipticHallAlgebra.latticeCross`. -/
@[simp, grind =] lemma latticeCross_neg_left (p q : ℤ × ℤ) :
    latticeCross (-p) q = -latticeCross p q := by dsimp [latticeCross]; ring

/-- Negation in the right argument negates `EllipticHallAlgebra.latticeCross`. -/
@[simp, grind =] lemma latticeCross_neg_right (p q : ℤ × ℤ) :
    latticeCross p (-q) = -latticeCross p q := by dsimp [latticeCross]; ring

/-- Right additivity of `EllipticHallAlgebra.latticeCross`. -/
@[simp, grind =] lemma latticeCross_add_right (p q r : ℤ × ℤ) :
    latticeCross p (q + r) = latticeCross p q + latticeCross p r := by dsimp [latticeCross]; ring

/-- Left additivity of `EllipticHallAlgebra.latticeCross`. -/
@[simp, grind =] lemma latticeCross_add_left (p q r : ℤ × ℤ) :
    latticeCross (p + q) r = latticeCross p r + latticeCross q r := by dsimp [latticeCross]; ring

/-- Left $\mathbb{Z}$-scalar homogeneity of `EllipticHallAlgebra.latticeCross`. -/
lemma latticeCross_smul_left (c : ℤ) (p q : ℤ × ℤ) :
    latticeCross (c • p) q = c * latticeCross p q := by dsimp [latticeCross]; ring

/-- Right $\mathbb{Z}$-scalar homogeneity of `EllipticHallAlgebra.latticeCross`. -/
lemma latticeCross_smul_right (c : ℤ) (p q : ℤ × ℤ) :
    latticeCross p (c • q) = c * latticeCross p q := by dsimp [latticeCross]; ring

/-- Planar lattice cross-product bundled as a $\mathbb{Z}$-bilinear form on $\mathbb{Z}^2$. -/
def latticeCrossBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ latticeCross latticeCross_add_left latticeCross_smul_left
    latticeCross_add_right latticeCross_smul_right

/-- Pointwise evaluation of `EllipticHallAlgebra.latticeCrossBilin`. -/
@[simp, grind =] lemma latticeCrossBilin_apply (p q : ℤ × ℤ) :
    latticeCrossBilin p q = latticeCross p q := rfl

/-- Two lattice points $p = (n, m)$ and $q = (n', m')$ are collinear if $n m' - n' m = 0$. -/
def AreCollinearLatticePoints (p q : ℤ × ℤ) : Prop := latticeCross p q = 0

/-- Unfolded characterization of `EllipticHallAlgebra.AreCollinearLatticePoints`. -/
@[simp, grind =] lemma areCollinearLatticePoints_iff {p q : ℤ × ℤ} :
    AreCollinearLatticePoints p q ↔ latticeCross p q = 0 := Iff.rfl

/-- Non-vacuity witness for distinct collinear lattice points. -/
lemma exists_areCollinearLatticePoints_ne :
    ∃ p q : ℤ × ℤ, p ≠ q ∧ AreCollinearLatticePoints p q := ⟨(1, 2), (2, 4), by decide, rfl⟩

/-- Non-tautology witness for `EllipticHallAlgebra.AreCollinearLatticePoints`. -/
lemma exists_not_areCollinearLatticePoints : ∃ p q : ℤ × ℤ, ¬ AreCollinearLatticePoints p q :=
  ⟨(1, 0), (0, 1), by simp [AreCollinearLatticePoints, latticeCross]⟩

/-- Open triangle interior predicate for vertices $(0, 0), p, p + q$. -/
def InOpenLatticeTriangleInterior (p q v : ℤ × ℤ) : Prop :=
  0 < latticeCross p v ∧ latticeCross p v < latticeCross v q ∧ latticeCross v q < latticeCross p q

/-- Unfolded characterization of `EllipticHallAlgebra.InOpenLatticeTriangleInterior`. -/
@[simp, grind =] lemma inOpenLatticeTriangleInterior_iff {p q v : ℤ × ℤ} :
    InOpenLatticeTriangleInterior p q v ↔ 0 < latticeCross p v ∧
      latticeCross p v < latticeCross v q ∧ latticeCross v q < latticeCross p q := Iff.rfl

/-- Non-vacuity witness for `EllipticHallAlgebra.InOpenLatticeTriangleInterior`. -/
lemma exists_inOpenLatticeTriangleInterior :
    ∃ p q v : ℤ × ℤ, InOpenLatticeTriangleInterior p q v :=
  ⟨(3, 0), (0, 3), (2, 1), by simp [InOpenLatticeTriangleInterior, latticeCross]⟩

/-- Non-tautology witness for `EllipticHallAlgebra.InOpenLatticeTriangleInterior`. -/
lemma exists_not_inOpenLatticeTriangleInterior :
    ∃ p q v : ℤ × ℤ, ¬ InOpenLatticeTriangleInterior p q v :=
  ⟨(1, 0), (0, 1), (0, 0), by simp [InOpenLatticeTriangleInterior, latticeCross]⟩

/-- At least two of the three triangle edge vectors $p, q, p + q$ are primitive. -/
def HasAtLeastTwoPrimitiveEdges (p q : ℤ × ℤ) : Prop :=
  (IsPrimitiveLatticePoint p ∧ IsPrimitiveLatticePoint q) ∨
    (IsPrimitiveLatticePoint p ∧ IsPrimitiveLatticePoint (p + q)) ∨
    (IsPrimitiveLatticePoint q ∧ IsPrimitiveLatticePoint (p + q))

/-- Unfolded characterization of `EllipticHallAlgebra.HasAtLeastTwoPrimitiveEdges`. -/
@[simp, grind =] lemma hasAtLeastTwoPrimitiveEdges_iff {p q : ℤ × ℤ} :
    HasAtLeastTwoPrimitiveEdges p q ↔
      (IsPrimitiveLatticePoint p ∧ IsPrimitiveLatticePoint q) ∨
        (IsPrimitiveLatticePoint p ∧ IsPrimitiveLatticePoint (p + q)) ∨
        (IsPrimitiveLatticePoint q ∧ IsPrimitiveLatticePoint (p + q)) := Iff.rfl

/-- Non-vacuity witness for `EllipticHallAlgebra.HasAtLeastTwoPrimitiveEdges`. -/
lemma exists_hasAtLeastTwoPrimitiveEdges :
    ∃ p q : ℤ × ℤ, p ≠ q ∧ HasAtLeastTwoPrimitiveEdges p q :=
  ⟨(1, 0), (0, 1), by decide, Or.inl ⟨rfl, rfl⟩⟩

/-- Non-tautology witness for `EllipticHallAlgebra.HasAtLeastTwoPrimitiveEdges`. -/
lemma exists_not_hasAtLeastTwoPrimitiveEdges : ∃ p q : ℤ × ℤ, ¬ HasAtLeastTwoPrimitiveEdges p q :=
  ⟨(2, 0), (0, 2), by simp [HasAtLeastTwoPrimitiveEdges, IsPrimitiveLatticePoint, latticeGcd]⟩

/-- Symmetry of `EllipticHallAlgebra.HasAtLeastTwoPrimitiveEdges` under swapping $p$ and $q$. -/
theorem hasAtLeastTwoPrimitiveEdges_comm {p q : ℤ × ℤ} :
    HasAtLeastTwoPrimitiveEdges p q ↔ HasAtLeastTwoPrimitiveEdges q p := by
  simp only [hasAtLeastTwoPrimitiveEdges_iff, add_comm p q]; tauto

/-- Empty lattice triangle with vertices $(0, 0), p, p + q$. -/
def IsEmptyLatticeTriangle (p q : ℤ × ℤ) : Prop :=
  0 < latticeCross p q ∧ (∀ v : ℤ × ℤ, ¬ InOpenLatticeTriangleInterior p q v) ∧
    HasAtLeastTwoPrimitiveEdges p q

/-- Unfolded characterization of `EllipticHallAlgebra.IsEmptyLatticeTriangle`. -/
@[simp, grind =] lemma isEmptyLatticeTriangle_iff {p q : ℤ × ℤ} :
    IsEmptyLatticeTriangle p q ↔ 0 < latticeCross p q ∧
      (∀ v : ℤ × ℤ, ¬ InOpenLatticeTriangleInterior p q v) ∧ HasAtLeastTwoPrimitiveEdges p q :=
  Iff.rfl

/-- Triangle greatest common divisor factor $d = \gcd(n, m)\gcd(n', m') \in \mathbb{N}$. -/
def triangleGcdFactor (p q : ℤ × ℤ) : ℕ := latticeGcd p * latticeGcd q

/-- Evaluation of `EllipticHallAlgebra.triangleGcdFactor` as $\gcd(p)\gcd(q)$. -/
@[simp, grind =] lemma triangleGcdFactor_apply (p q : ℤ × ℤ) :
    triangleGcdFactor p q = latticeGcd p * latticeGcd q := rfl

/-- Positivity of the cross-product in an empty lattice triangle. -/
theorem IsEmptyLatticeTriangle.latticeCross_pos {p q : ℤ × ℤ} (h : IsEmptyLatticeTriangle p q) :
    0 < latticeCross p q := h.1

/-- Emptiness of the open triangle interior in an empty lattice triangle. -/
theorem IsEmptyLatticeTriangle.not_inOpenLatticeTriangleInterior {p q : ℤ × ℤ}
    (h : IsEmptyLatticeTriangle p q) (v : ℤ × ℤ) : ¬ InOpenLatticeTriangleInterior p q v := h.2.1 v

/-- Edge primitivity condition in an empty lattice triangle. -/
theorem IsEmptyLatticeTriangle.hasAtLeastTwoPrimitiveEdges {p q : ℤ × ℤ}
    (h : IsEmptyLatticeTriangle p q) : HasAtLeastTwoPrimitiveEdges p q := h.2.2

/-- In any empty lattice triangle, at least one of $p$ or $q$ is primitive. -/
theorem IsEmptyLatticeTriangle.isPrimitive_left_or_right {p q : ℤ × ℤ}
    (h : IsEmptyLatticeTriangle p q) : IsPrimitiveLatticePoint p ∨ IsPrimitiveLatticePoint q := by
  rcases h.hasAtLeastTwoPrimitiveEdges with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hq, _⟩
  exacts [Or.inl hp, Or.inl hp, Or.inr hq]

/-- Whenever $\mathrm{latticeCross}(p, q) = 1$, the first vector $p$ is primitive. -/
theorem isPrimitiveLatticePoint_left_of_latticeCross_eq_one {p q : ℤ × ℤ}
    (h : latticeCross p q = 1) : IsPrimitiveLatticePoint p := by
  rw [IsPrimitiveLatticePoint, latticeGcd, ← Int.ofNat_inj]
  refine le_antisymm ?_ ?_
  · have hdvd : (Int.gcd p.1 p.2 : ℤ) ∣ latticeCross p q :=
      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left p.1 p.2) q.2)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right p.1 p.2) q.1)
    rw [h] at hdvd; exact Int.le_of_dvd zero_lt_one hdvd
  · have hne : p ≠ (0, 0) := by rintro rfl; simp [latticeCross] at h
    exact Int.natCast_pos.mpr (latticeGcd_pos_of_ne_zero hne)

/-- Whenever $\mathrm{latticeCross}(p, q) = 1$, the second vector $q$ is primitive. -/
theorem isPrimitiveLatticePoint_right_of_latticeCross_eq_one {p q : ℤ × ℤ}
    (h : latticeCross p q = 1) : IsPrimitiveLatticePoint q :=
  isPrimitiveLatticePoint_left_of_latticeCross_eq_one (q := -p)
    (by dsimp [latticeCross] at h ⊢; linarith)

/-- Whenever $\mathrm{latticeCross}(p, q) = 1$, the sum vector $p + q$ is also primitive. -/
theorem isPrimitiveLatticePoint_add_of_latticeCross_eq_one {p q : ℤ × ℤ}
    (h : latticeCross p q = 1) : IsPrimitiveLatticePoint (p + q) :=
  isPrimitiveLatticePoint_left_of_latticeCross_eq_one (q := q)
    (by rw [latticeCross_add_left, latticeCross_self, add_zero, h])

/-- Any pair $(p, q)$ with $\mathrm{latticeCross}(p, q) = 1$ forms an empty lattice triangle. -/
theorem isEmptyLatticeTriangle_of_latticeCross_eq_one {p q : ℤ × ℤ}
    (h : latticeCross p q = 1) : IsEmptyLatticeTriangle p q :=
  ⟨by omega, fun v hv ↦ by rw [InOpenLatticeTriangleInterior, h] at hv; omega,
    Or.inl ⟨isPrimitiveLatticePoint_left_of_latticeCross_eq_one h,
      isPrimitiveLatticePoint_right_of_latticeCross_eq_one h⟩⟩

/-- When $\mathrm{latticeCross}(p, q) = 1$, the triangle GCD factor equals $1$. -/
theorem triangleGcdFactor_eq_one_of_latticeCross_eq_one {p q : ℤ × ℤ}
    (h : latticeCross p q = 1) : triangleGcdFactor p q = 1 := by
  simp [triangleGcdFactor,
    isPrimitiveLatticePoint_iff.mp (isPrimitiveLatticePoint_left_of_latticeCross_eq_one h),
    isPrimitiveLatticePoint_iff.mp (isPrimitiveLatticePoint_right_of_latticeCross_eq_one h)]

/-- Non-vacuity witness for `EllipticHallAlgebra.IsEmptyLatticeTriangle`. -/
lemma exists_isEmptyLatticeTriangle : ∃ p q : ℤ × ℤ, IsEmptyLatticeTriangle p q :=
  ⟨(1, 0), (0, 1), isEmptyLatticeTriangle_of_latticeCross_eq_one rfl⟩

/-- Non-tautology witness for `EllipticHallAlgebra.IsEmptyLatticeTriangle`. -/
lemma exists_not_isEmptyLatticeTriangle : ∃ p q : ℤ × ℤ, ¬ IsEmptyLatticeTriangle p q :=
  ⟨(0, 1), (1, 0), by simp [IsEmptyLatticeTriangle, latticeCross]⟩

section FloorStepExponents
open scoped BigOperators

/-- Floor-step exponent $d_i(n, m) = \lfloor m i / n \rfloor - \lfloor m(i - 1) / n \rfloor$. -/
def floorStepExponent (n : ℕ) (m : ℤ) (i : ℕ) : ℤ :=
  (m * (i : ℤ)) / (n : ℤ) - (m * ((i : ℤ) - 1)) / (n : ℤ)

/-- Unfolded definition of `EllipticHallAlgebra.floorStepExponent`. -/
lemma floorStepExponent_def (n : ℕ) (m : ℤ) (i : ℕ) :
    floorStepExponent n m i = (m * (i : ℤ)) / (n : ℤ) - (m * ((i : ℤ) - 1)) / (n : ℤ) := rfl

/-- Suffix sum $\sum_{i=k}^n d_i(n, m)$ of floor-step exponents over $z_k, \dots, z_n$. -/
def floorStepSuffixSum (n : ℕ) (m : ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc k n, floorStepExponent n m i

/-- Unfolded definition of `EllipticHallAlgebra.floorStepSuffixSum`. -/
lemma floorStepSuffixSum_def (n : ℕ) (m : ℤ) (k : ℕ) :
    floorStepSuffixSum n m k = ∑ i ∈ Finset.Icc k n, floorStepExponent n m i := rfl

/-- Compatibility of `floorStepExponent` with the rational floor function on $\mathbb{Q}$. -/
theorem floorStepExponent_eq_floor_sub_floor (n : ℕ) (m : ℤ) (i : ℕ) :
    floorStepExponent n m i =
      ⌊((m * (i : ℤ) : ℤ) : ℚ) / (n : ℚ)⌋ - ⌊((m * ((i : ℤ) - 1) : ℤ) : ℚ) / (n : ℚ)⌋ := by
  rw [Rat.floor_intCast_div_natCast, Rat.floor_intCast_div_natCast]; rfl

/-- At $i = 1$, the floor-step exponent $d_1(n, m)$ equals $\lfloor m / n \rfloor$. -/
@[simp, grind =] theorem floorStepExponent_one (n : ℕ) (m : ℤ) :
    floorStepExponent n m 1 = m / (n : ℤ) := by simp [floorStepExponent]

/-- Telescopic partial sum identity: $\sum_{i=1}^k d_i(n, m) = \lfloor m k / n \rfloor$. -/
theorem sum_Icc_one_floorStepExponent (n : ℕ) (m : ℤ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, floorStepExponent n m i = (m * (k : ℤ)) / (n : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]; dsimp [floorStepExponent]; ring_nf

/-- Telescopic sum identity: for $n > 0$ and $m \in \mathbb{Z}$, $\sum_{i=1}^n d_i(n, m) = m$. -/
theorem sum_Icc_floorStepExponent {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ i ∈ Finset.Icc 1 n, floorStepExponent n m i = m := by
  rw [sum_Icc_one_floorStepExponent]; exact Int.mul_ediv_cancel m (Nat.cast_ne_zero.mpr hn.ne')

/-- Suffix sum identity: for $n > 0$ and $1 \le k \le n$,
$\sum_{i=k}^n d_i(n, m) = m - \lfloor m(k - 1) / n \rfloor$. -/
theorem floorStepSuffixSum_eq_sub_ediv {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (m : ℤ) : floorStepSuffixSum n m k = m - (m * ((k : ℤ) - 1)) / (n : ℤ) := by
  dsimp [floorStepSuffixSum]
  have hunion : Finset.Icc 1 (k - 1) ∪ Finset.Icc k n = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum := Finset.sum_union hdisj (f := floorStepExponent n m)
  rw [hunion, sum_Icc_floorStepExponent hn, sum_Icc_one_floorStepExponent,
    Int.natCast_pred_of_pos hk1] at hsum; linarith

/-- Reversal symmetry: for $n > 0$ and $i \le n$, $d_{n + 1 - i}(n, m) + d_i(n, -m) = 0$. -/
theorem floorStepExponent_rev_add_neg {n i : ℕ} (hn : 0 < n) (hin : i ≤ n) (m : ℤ) :
    floorStepExponent n m (n + 1 - i) + floorStepExponent n (-m) i = 0 := by
  have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcast : ((n + 1 - i : ℕ) : ℤ) = (n : ℤ) + 1 - (i : ℤ) := by omega
  dsimp [floorStepExponent]; rw [hcast]
  have h1 : m * ((n : ℤ) + 1 - (i : ℤ)) = (-m) * ((i : ℤ) - 1) + m * (n : ℤ) := by ring
  have h2 : m * ((n : ℤ) + 1 - (i : ℤ) - 1) = (-m) * (i : ℤ) + m * (n : ℤ) := by ring
  rw [h1, h2, Int.add_mul_ediv_right _ _ hn', Int.add_mul_ediv_right _ _ hn']; ring

/-- Periodicity under $m \mapsto m + k n$: for $n > 0$, $d_i(n, m + k n) = d_i(n, m) + k$. -/
theorem floorStepExponent_add_mul {n i : ℕ} (hn : 0 < n) (m k : ℤ) :
    floorStepExponent n (m + k * (n : ℤ)) i = floorStepExponent n m i + k := by
  have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp [floorStepExponent]
  have h1 : (m + k * (n : ℤ)) * (i : ℤ) = m * (i : ℤ) + (k * (i : ℤ)) * (n : ℤ) := by ring
  have h2 : (m + k * (n : ℤ)) * ((i : ℤ) - 1) =
      m * ((i : ℤ) - 1) + (k * ((i : ℤ) - 1)) * (n : ℤ) := by ring
  rw [h1, h2, Int.add_mul_ediv_right _ _ hn', Int.add_mul_ediv_right _ _ hn']; ring

/-- Sharp lower bound: for $n > 0$ and $i \in \mathbb{N}$, $\lfloor m / n \rfloor \le d_i(n, m)$. -/
theorem ediv_le_floorStepExponent {n i : ℕ} (hn : 0 < n) (m : ℤ) :
    m / (n : ℤ) ≤ floorStepExponent n m i := by
  have hdecomp : m = m % (n : ℤ) + (m / (n : ℤ)) * (n : ℤ) := by
    have := Int.ediv_mul_add_emod m (n : ℤ); linarith
  conv_rhs => rw [hdecomp, floorStepExponent_add_mul hn]
  have hrem_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
  have hmono : (m % (n : ℤ) * ((i : ℤ) - 1)) / (n : ℤ) ≤ (m % (n : ℤ) * (i : ℤ)) / (n : ℤ) :=
    Int.ediv_le_ediv (by omega) (by nlinarith)
  dsimp [floorStepExponent]; linarith

/-- Sharp upper bound: for $n > 0$, $d_i(n, m) \le \lfloor m / n \rfloor + 1$. -/
theorem floorStepExponent_le_ediv_add_one {n i : ℕ} (hn : 0 < n) (m : ℤ) :
    floorStepExponent n m i ≤ m / (n : ℤ) + 1 := by
  have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdecomp : m = m % (n : ℤ) + (m / (n : ℤ)) * (n : ℤ) := by
    have := Int.ediv_mul_add_emod m (n : ℤ); linarith
  conv_lhs => rw [hdecomp, floorStepExponent_add_mul hn]
  have hrem_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
  have hle : (m % (n : ℤ) * (i : ℤ)) / (n : ℤ) ≤
      (m % (n : ℤ) * ((i : ℤ) - 1) + 1 * (n : ℤ)) / (n : ℤ) :=
    Int.ediv_le_ediv (by omega) (by nlinarith)
  rw [Int.add_mul_ediv_right _ _ hn'] at hle; dsimp [floorStepExponent]; linarith

/-- At $i = n > 0$, $d_n(n, m) = m - \lfloor m (n - 1) / n \rfloor$. -/
theorem floorStepExponent_self_eq_sub_ediv {n : ℕ} (hn : 0 < n) (m : ℤ) :
    floorStepExponent n m n = m - (m * ((n : ℤ) - 1)) / (n : ℤ) := by
  dsimp [floorStepExponent]; rw [Int.mul_ediv_cancel m (Nat.cast_ne_zero.mpr hn.ne')]

/-- At $i = n > 0$, $d_n(n, m) = -\lfloor -m / n \rfloor = \lceil m / n \rceil$. -/
theorem floorStepExponent_self {n : ℕ} (hn : 0 < n) (m : ℤ) :
    floorStepExponent n m n = -((-m) / (n : ℤ)) := by
  have hrev := floorStepExponent_rev_add_neg hn (le_refl n) (-m)
  have hsub : n + 1 - n = 1 := by omega
  rw [hsub, neg_neg, floorStepExponent_one] at hrev; linarith

/-- For $n > 0$ and $i \le n$, $d_i(n, m) \le d_n(n, m)$. -/
theorem floorStepExponent_le_self {n i : ℕ} (hn : 0 < n) (hin : i ≤ n) (m : ℤ) :
    floorStepExponent n m i ≤ floorStepExponent n m n := by
  have hrev := floorStepExponent_rev_add_neg hn hin (-m)
  have hle := ediv_le_floorStepExponent hn (-m) (i := n + 1 - i)
  rw [neg_neg] at hrev; rw [floorStepExponent_self hn]; linarith

/-- For $n > 0$, $d_i(n, m) \ge c$ for all $1 \le i \le n$ iff $m \ge c n$. -/
theorem forall_Icc_floorStepExponent_ge_iff {n : ℕ} (hn : 0 < n) (m c : ℤ) :
    (∀ i ∈ Finset.Icc 1 n, c ≤ floorStepExponent n m i) ↔ c * (n : ℤ) ≤ m := by
  refine ⟨fun h ↦ ?_, fun hm i _ ↦ le_trans ((Int.le_ediv_iff_mul_le (by omega)).mpr hm)
    (ediv_le_floorStepExponent hn m)⟩
  have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩)
  rw [floorStepExponent_one] at h1; exact (Int.le_ediv_iff_mul_le (by omega)).mp h1

/-- For $n > 0$, $d_i(n, m) \ge 1 - r$ for all $1 \le i \le n$ iff $m \ge (1 - r) n$. -/
theorem forall_Icc_floorStepExponent_ge_one_sub_iff {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    (∀ i ∈ Finset.Icc 1 n, 1 - (r : ℤ) ≤ floorStepExponent n m i) ↔
      (1 - (r : ℤ)) * (n : ℤ) ≤ m := forall_Icc_floorStepExponent_ge_iff hn m (1 - (r : ℤ))

/-- For $n > 0$, $d_i(n, m) \ge 1 - r$ for all $1 \le i \le n$ iff $m > -n r + (n - 1)$. -/
theorem forall_Icc_floorStepExponent_ge_one_sub_iff_gt {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    (∀ i ∈ Finset.Icc 1 n, 1 - (r : ℤ) ≤ floorStepExponent n m i) ↔
      -(n : ℤ) * (r : ℤ) + ((n : ℤ) - 1) < m := by
  rw [forall_Icc_floorStepExponent_ge_one_sub_iff hn]; constructor <;> intro h <;> linarith

/-- For $n > 0$, $d_i(n, m) \ge r + 1$ for all $1 \le i \le n$ iff $m \ge (r + 1) n$. -/
theorem forall_Icc_floorStepExponent_ge_add_one_iff {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    (∀ i ∈ Finset.Icc 1 n, (r : ℤ) + 1 ≤ floorStepExponent n m i) ↔
      ((r : ℤ) + 1) * (n : ℤ) ≤ m := forall_Icc_floorStepExponent_ge_iff hn m ((r : ℤ) + 1)

/-- For $n > 0$, $d_i(n, m) \ge r + 1$ for all $1 \le i \le n$ iff $m > n r + (n - 1)$. -/
theorem forall_Icc_floorStepExponent_ge_add_one_iff_gt {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    (∀ i ∈ Finset.Icc 1 n, (r : ℤ) + 1 ≤ floorStepExponent n m i) ↔
      (n : ℤ) * (r : ℤ) + ((n : ℤ) - 1) < m := by
  rw [forall_Icc_floorStepExponent_ge_add_one_iff hn]; constructor <;> intro h <;> linarith

/-- At $n = 1$, $m > -r$ holds iff $d_1(1, m) \ge 1 - r$. -/
theorem floorStepExponent_one_one_ge_one_sub_iff (m : ℤ) (r : ℕ) :
    -(r : ℤ) < m ↔ 1 - (r : ℤ) ≤ floorStepExponent 1 m 1 := by
  simp only [floorStepExponent_one, Nat.cast_one, Int.ediv_one]; omega

/-- At $n = 1$, $m > r$ holds iff $d_1(1, m) \ge r + 1$. -/
theorem floorStepExponent_one_one_ge_add_one_iff (m : ℤ) (r : ℕ) :
    (r : ℤ) < m ↔ (r : ℤ) + 1 ≤ floorStepExponent 1 m 1 := by
  simp only [floorStepExponent_one, Nat.cast_one, Int.ediv_one]; omega

/-- Positive-slope bound at $i = n$: for $n > 0$, $m > -n r$ iff $d_n(n, m) \ge 1 - r$. -/
theorem neg_mul_lt_iff_floorStepExponent_self_ge_one_sub {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    -(n : ℤ) * (r : ℤ) < m ↔ 1 - (r : ℤ) ≤ floorStepExponent n m n := by
  rw [floorStepExponent_self hn]
  have h1 : 1 - (r : ℤ) ≤ -((-m) / (n : ℤ)) ↔ (-m) / (n : ℤ) < (r : ℤ) := by omega
  rw [h1, Int.ediv_lt_iff_lt_mul (by omega)]; constructor <;> intro h <;> linarith

/-- Negative-slope bound at $i = n$: for $n > 0$, $m > n r$ iff $d_n(n, m) \ge r + 1$. -/
theorem mul_lt_iff_floorStepExponent_self_ge_add_one {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    (n : ℤ) * (r : ℤ) < m ↔ (r : ℤ) + 1 ≤ floorStepExponent n m n := by
  rw [floorStepExponent_self hn]
  have h1 : (r : ℤ) + 1 ≤ -((-m) / (n : ℤ)) ↔ (-m) / (n : ℤ) < -(r : ℤ) := by omega
  rw [h1, Int.ediv_lt_iff_lt_mul (by omega)]; constructor <;> intro h <;> linarith

private lemma neg_mul_lt_iff_forall_Icc_sum_add_ge_one_int {n : ℕ} (hn : 0 < n) (m c : ℤ) :
    -(n : ℤ) * c < m ↔
      ∀ k ∈ Finset.Icc 1 n, 1 ≤ ∑ i ∈ Finset.Icc k n, (floorStepExponent n m i + c) := by
  constructor
  · intro hm k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
    have hcard : ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - (k : ℤ) := by omega
    have hbound : (m * ((k : ℤ) - 1)) / (n : ℤ) ≤ m + ((n : ℤ) + 1 - (k : ℤ)) * c - 1 := by
      rw [Int.ediv_le_iff_le_mul (by omega)]
      have hprod : 0 ≤ (m + (n : ℤ) * c - 1) * ((n : ℤ) - ((k : ℤ) - 1)) :=
        mul_nonneg (by linarith) (by omega)
      nlinarith
    have hsuf := floorStepSuffixSum_eq_sub_ediv hn hk1 hkn m
    dsimp [floorStepSuffixSum] at hsuf; rw [nsmul_eq_mul, hcard, hsuf]; linarith
  · intro h
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩)
    rw [Finset.sum_add_distrib, sum_Icc_floorStepExponent hn, Finset.sum_const, Nat.card_Icc] at h1
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub, nsmul_eq_mul] at h1; linarith

/-- Cluster suffix sum criterion ($n > 0$): $m > -n r$ iff $\sum_{i=k}^n (d_i(n, m) + r) \ge 1$
for all $1 \le k \le n$. -/
theorem neg_mul_lt_iff_forall_Icc_sum_add_ge_one {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    -(n : ℤ) * (r : ℤ) < m ↔
      ∀ k ∈ Finset.Icc 1 n, 1 ≤ ∑ i ∈ Finset.Icc k n, (floorStepExponent n m i + (r : ℤ)) :=
  neg_mul_lt_iff_forall_Icc_sum_add_ge_one_int hn m (r : ℤ)

/-- Cluster suffix sum criterion ($n > 0$): $m > n r$ iff $\sum_{i=k}^n (d_i(n, m) - r) \ge 1$
for all $1 \le k \le n$. -/
theorem mul_lt_iff_forall_Icc_sum_sub_ge_one {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    (n : ℤ) * (r : ℤ) < m ↔
      ∀ k ∈ Finset.Icc 1 n, 1 ≤ ∑ i ∈ Finset.Icc k n, (floorStepExponent n m i - (r : ℤ)) := by
  simpa [sub_eq_add_neg] using neg_mul_lt_iff_forall_Icc_sum_add_ge_one_int hn m (-(r : ℤ))

/-- Whenever $m > -n r$ ($n > 0$), every floor-step exponent satisfies $d_i(n, m) \ge -r$. -/
theorem floorStepExponent_ge_neg_of_neg_mul_lt {n i : ℕ} (hn : 0 < n) {m : ℤ} {r : ℕ}
    (hm : -(n : ℤ) * (r : ℤ) < m) : -(r : ℤ) ≤ floorStepExponent n m i :=
  le_trans ((Int.le_ediv_iff_mul_le (by omega)).mpr (by linarith)) (ediv_le_floorStepExponent hn m)

/-- Whenever $m > n r$ ($n > 0$), every floor-step exponent satisfies $d_i(n, m) \ge r$. -/
theorem floorStepExponent_ge_of_mul_lt {n i : ℕ} (hn : 0 < n) {m : ℤ} {r : ℕ}
    (hm : (n : ℤ) * (r : ℤ) < m) : (r : ℤ) ≤ floorStepExponent n m i :=
  le_trans ((Int.le_ediv_iff_mul_le (by omega)).mpr (by linarith)) (ediv_le_floorStepExponent hn m)

end FloorStepExponents

section ReducedBoxFactor
open scoped BigOperators
variable {R : Type*} [Semiring R]

/-- Reduced box factor $(\sum_{i=0}^{d-1} q_1^i)(\sum_{j=0}^{d-1} q_2^j)$ over a semiring $R$. -/
def reducedBoxFactor (q₁ q₂ : R) (d : ℕ) : R :=
  (∑ i ∈ Finset.range d, q₁ ^ i) * (∑ j ∈ Finset.range d, q₂ ^ j)

/-- Definitional equality for `EllipticHallAlgebra.reducedBoxFactor`. -/
lemma reducedBoxFactor_def (q₁ q₂ : R) (d : ℕ) :
    reducedBoxFactor q₁ q₂ d = (∑ i ∈ Finset.range d, q₁ ^ i) * (∑ j ∈ Finset.range d, q₂ ^ j) :=
  rfl

/-- At degree $d = 0$, `EllipticHallAlgebra.reducedBoxFactor` vanishes. -/
@[simp, grind =] lemma reducedBoxFactor_zero (q₁ q₂ : R) : reducedBoxFactor q₁ q₂ 0 = 0 := by
  simp [reducedBoxFactor]
end ReducedBoxFactor

section EllipticHallCommutators
variable {A : Type*} [Ring A]

section ReducedBracket
variable (c : A) (redComm : A → A → A)

/-- Left Leibniz rule for a reduced commutator $[x, y] = c \cdot \{x, y\}_{\mathrm{red}}$. -/
theorem reducedCommutator_leibniz (hcomm : ∀ x : A, c * x = x * c)
    (hred : ∀ x y : A, ⁅x, y⁆ = c * redComm x y)
    (hc : Function.Injective (fun x : A ↦ c * x)) (a b g : A) :
    redComm (a * b) g = a * redComm b g + redComm a g * b := by
  apply hc; dsimp
  have h1 : c * (a * redComm b g) = a * (c * redComm b g) := by rw [← mul_assoc, hcomm a, mul_assoc]
  rw [mul_add, h1, ← mul_assoc c (redComm a g) b, ← hred, ← hred, ← hred]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

/-- Right Leibniz rule for a reduced commutator $[x, y] = c \cdot \{x, y\}_{\mathrm{red}}$. -/
theorem reducedCommutator_leibniz_right (hcomm : ∀ x : A, c * x = x * c)
    (hred : ∀ x y : A, ⁅x, y⁆ = c * redComm x y)
    (hc : Function.Injective (fun x : A ↦ c * x)) (a b g : A) :
    redComm a (b * g) = redComm a b * g + b * redComm a g := by
  apply hc; dsimp
  have h1 : c * (b * redComm a g) = b * (c * redComm a g) := by rw [← mul_assoc, hcomm b, mul_assoc]
  rw [mul_add, ← mul_assoc c (redComm a b) g, h1, ← hred, ← hred, ← hred]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

/-- Jacobi identity for a reduced commutator $[x, y] = c \cdot \{x, y\}_{\mathrm{red}}$. -/
theorem reducedCommutator_jacobi (hcomm : ∀ x : A, c * x = x * c)
    (hred : ∀ x y : A, ⁅x, y⁆ = c * redComm x y)
    (hc : Function.Injective (fun x : A ↦ c * x)) (a b g : A) :
    redComm a (redComm b g) + redComm b (redComm g a) + redComm g (redComm a b) = 0 := by
  have hcomm_mul : ∀ x y : A, ⁅x, c * y⁆ = c * ⁅x, y⁆ := fun x y ↦ by
    simp only [Ring.lie_def]
    have hx : x * (c * y) = c * (x * y) := by rw [← mul_assoc, ← hcomm x, mul_assoc]
    rw [hx, mul_assoc c y x, ← mul_sub]
  apply hc; apply hc; dsimp
  calc
    c * (c * (redComm a (redComm b g) + redComm b (redComm g a) + redComm g (redComm a b))) =
        c * ⁅a, redComm b g⁆ + c * ⁅b, redComm g a⁆ + c * ⁅g, redComm a b⁆ := by
      simp only [mul_add, add_assoc, ← hred]
    _ = ⁅a, c * redComm b g⁆ + ⁅b, c * redComm g a⁆ + ⁅g, c * redComm a b⁆ := by
      rw [← hcomm_mul, ← hcomm_mul, ← hcomm_mul]
    _ = 0 := by
      rw [← hred, ← hred, ← hred]; simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel
    _ = c * (c * 0) := by simp
end ReducedBracket

/-- Empty-triangle central charge multiplier for central units $c_1, c_2 \in A^\times$. -/
noncomputable def emptyTriangleCentralMultiplier (c₁ c₂ : Aˣ) (p p' : ℤ × ℤ) : A :=
  @ite _ (InLowerHalfPlane p ∧ InUpperHalfPlane p' ∧ InUpperHalfPlane (p + p')) (Classical.dec _)
    ((c₁ ^ p.1 : Aˣ) * (c₂ ^ p.2 : Aˣ) : A)
    (@ite _ (InLowerHalfPlane p ∧ InUpperHalfPlane p' ∧ InLowerHalfPlane (p + p'))
      (Classical.dec _) ((c₁ ^ (-p'.1) : Aˣ) * (c₂ ^ (-p'.2) : Aˣ) : A) 1)

/-- When $p \notin \mathbb{Z}_-^2$, `emptyTriangleCentralMultiplier` equals $1$. -/
theorem emptyTriangleCentralMultiplier_of_not_inLowerHalfPlane_left
    (c₁ c₂ : Aˣ) {p p' : ℤ × ℤ} (hp : ¬ InLowerHalfPlane p) :
    emptyTriangleCentralMultiplier c₁ c₂ p p' = 1 := by
  simp only [emptyTriangleCentralMultiplier, hp, false_and, ↓reduceIte]

/-- When $p \in \mathbb{Z}_+^2$, `emptyTriangleCentralMultiplier` equals $1$. -/
theorem emptyTriangleCentralMultiplier_of_inUpperHalfPlane_left
    (c₁ c₂ : Aˣ) {p p' : ℤ × ℤ} (hp : InUpperHalfPlane p) :
    emptyTriangleCentralMultiplier c₁ c₂ p p' = 1 :=
  emptyTriangleCentralMultiplier_of_not_inLowerHalfPlane_left c₁ c₂
    fun hlow ↦ not_inUpperHalfPlane_and_inLowerHalfPlane p ⟨hp, hlow⟩

/-- When $p' \notin \mathbb{Z}_+^2$, `emptyTriangleCentralMultiplier` equals $1$. -/
theorem emptyTriangleCentralMultiplier_of_not_inUpperHalfPlane_right
    (c₁ c₂ : Aˣ) {p p' : ℤ × ℤ} (hp' : ¬ InUpperHalfPlane p') :
    emptyTriangleCentralMultiplier c₁ c₂ p p' = 1 := by
  simp only [emptyTriangleCentralMultiplier, hp', false_and, and_false, ↓reduceIte]

/-- When $p \in \mathbb{Z}_-^2$, $p' \in \mathbb{Z}_+^2$, and $p + p' \in \mathbb{Z}_+^2$,
`emptyTriangleCentralMultiplier` equals $c_1^n c_2^m$. -/
theorem emptyTriangleCentralMultiplier_of_inUpperHalfPlane_add
    (c₁ c₂ : Aˣ) {p p' : ℤ × ℤ} (hp : InLowerHalfPlane p) (hp' : InUpperHalfPlane p')
    (hadd : InUpperHalfPlane (p + p')) :
    emptyTriangleCentralMultiplier c₁ c₂ p p' = ((c₁ ^ p.1 : Aˣ) * (c₂ ^ p.2 : Aˣ) : A) := by
  simp only [emptyTriangleCentralMultiplier, hp, hp', hadd, and_self, ↓reduceIte]

/-- When $p \in \mathbb{Z}_-^2$, $p' \in \mathbb{Z}_+^2$, and $p + p' \in \mathbb{Z}_-^2$,
`emptyTriangleCentralMultiplier` equals $c_1^{-n'} c_2^{-m'}$. -/
theorem emptyTriangleCentralMultiplier_of_inLowerHalfPlane_add
    (c₁ c₂ : Aˣ) {p p' : ℤ × ℤ} (hp : InLowerHalfPlane p) (hp' : InUpperHalfPlane p')
    (hadd : InLowerHalfPlane (p + p')) :
    emptyTriangleCentralMultiplier c₁ c₂ p p' =
      ((c₁ ^ (-p'.1) : Aˣ) * (c₂ ^ (-p'.2) : Aˣ) : A) := by
  have hnot : ¬ InUpperHalfPlane (p + p') := fun hup ↦
    not_inUpperHalfPlane_and_inLowerHalfPlane (p + p') ⟨hup, hadd⟩
  simp only [emptyTriangleCentralMultiplier, hp, hp', hadd, hnot, and_false, and_self, ↓reduceIte]

end EllipticHallCommutators

section EllipticHallRibbonSeries
open scoped BigOperators
variable {R : Type*} [Ring R]

/-- Box structure factor $(1 - q_1^d)(1 - q_2^d)$ of the Burban–Schiffmann elliptic Hall algebra. -/
def ellipticHallBoxFactor (q₁ q₂ : R) (d : ℕ) : R := (1 - q₁ ^ d) * (1 - q₂ ^ d)

/-- Definitional equality for `EllipticHallAlgebra.ellipticHallBoxFactor`. -/
lemma ellipticHallBoxFactor_def (q₁ q₂ : R) (d : ℕ) :
    ellipticHallBoxFactor q₁ q₂ d = (1 - q₁ ^ d) * (1 - q₂ ^ d) := rfl

/-- At degree $d = 0$, `EllipticHallAlgebra.ellipticHallBoxFactor` vanishes. -/
@[simp, grind =] lemma ellipticHallBoxFactor_zero (q₁ q₂ : R) :
    ellipticHallBoxFactor q₁ q₂ 0 = 0 := by simp [ellipticHallBoxFactor]

/-- Fuel-indexed auxiliary recursion for reduced ribbon elements $\widetilde{Q}_k$ along a ray. -/
def reducedRibbonAux (qInv : R) (H : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 0
  | N + 1, k =>
    if k = 0 then 0
    else (∑ i ∈ Finset.range k, qInv ^ i) * H k -
      ∑ j ∈ Finset.Ico 1 k, reducedRibbonAux qInv H N j * qInv ^ (k - j) * H (k - j)

/-- Reduced ribbon sequence $\widetilde{Q}_k$ along a primitive ray. -/
def reducedRibbonSeq (qInv : R) (H : ℕ → R) (k : ℕ) : R := reducedRibbonAux qInv H k k

/-- Definitional equality for `EllipticHallAlgebra.reducedRibbonSeq`. -/
lemma reducedRibbonSeq_def (qInv : R) (H : ℕ → R) (k : ℕ) :
    reducedRibbonSeq qInv H k = reducedRibbonAux qInv H k k := rfl

/-- At degree $0$, `EllipticHallAlgebra.reducedRibbonSeq` vanishes. -/
@[simp, grind =] lemma reducedRibbonSeq_zero (qInv : R) (H : ℕ → R) :
    reducedRibbonSeq qInv H 0 = 0 := rfl

/-- Ribbon sequence $Q_k$ along a primitive ray, with $Q_0 = 1$ and
$Q_k = (1 - q^{-1}) \widetilde{Q}_k$ for $k \ge 1$. -/
def ribbonSeq (qInv : R) (H : ℕ → R) (k : ℕ) : R :=
  if k = 0 then 1 else (1 - qInv) * reducedRibbonSeq qInv H k

/-- Definitional equality for `EllipticHallAlgebra.ribbonSeq`. -/
lemma ribbonSeq_def (qInv : R) (H : ℕ → R) (k : ℕ) :
    ribbonSeq qInv H k = if k = 0 then 1 else (1 - qInv) * reducedRibbonSeq qInv H k := rfl

/-- At degree $0$, `EllipticHallAlgebra.ribbonSeq` evaluates to $1$. -/
@[simp, grind =] lemma ribbonSeq_zero (qInv : R) (H : ℕ → R) : ribbonSeq qInv H 0 = 1 := rfl

/-- Convolution sum $\sum_{j=0}^k Q_j q^{-(k - j)} H_{k - j}$ recovering $H_k$ from $Q_j$. -/
def completeFromRibbonSum (qInv : R) (H : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range (k + 1), ribbonSeq qInv H j * qInv ^ (k - j) * H (k - j)

/-- Definitional equality for `EllipticHallAlgebra.completeFromRibbonSum`. -/
lemma completeFromRibbonSum_def (qInv : R) (H : ℕ → R) (k : ℕ) :
    completeFromRibbonSum qInv H k =
      ∑ j ∈ Finset.range (k + 1), ribbonSeq qInv H j * qInv ^ (k - j) * H (k - j) := rfl

/-- Fuel-independence of `EllipticHallAlgebra.reducedRibbonAux` for fuel bounds $\ge k$. -/
lemma reducedRibbonAux_eq_of_le (qInv : R) (H : ℕ → R) :
    ∀ (N M k : ℕ), k ≤ N → k ≤ M → reducedRibbonAux qInv H N k = reducedRibbonAux qInv H M k
  | 0, 0, _, _, _ => rfl
  | 0, M + 1, k, hkN, _ => by obtain rfl : k = 0 := Nat.le_zero.mp hkN; simp [reducedRibbonAux]
  | N + 1, 0, k, _, hkM => by obtain rfl : k = 0 := Nat.le_zero.mp hkM; simp [reducedRibbonAux]
  | N + 1, M + 1, k, hkN, hkM => by
    dsimp [reducedRibbonAux]; split_ifs with hk0
    · rfl
    · congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
      rw [reducedRibbonAux_eq_of_le qInv H N M j (by omega) (by omega)]

/-- Unfolding recurrence for `EllipticHallAlgebra.reducedRibbonSeq` at positive degree $k > 0$. -/
lemma reducedRibbonSeq_pos (qInv : R) (H : ℕ → R) {k : ℕ} (hk : 0 < k) :
    reducedRibbonSeq qInv H k = (∑ i ∈ Finset.range k, qInv ^ i) * H k -
      ∑ j ∈ Finset.Ico 1 k, reducedRibbonSeq qInv H j * qInv ^ (k - j) * H (k - j) := by
  cases k with
  | zero => omega
  | succ m =>
    dsimp [reducedRibbonSeq, reducedRibbonAux]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m + 1 := (Finset.mem_Ico.mp hj).2
    rw [reducedRibbonAux_eq_of_le qInv H m j j (by omega) (le_refl j)]

/-- For every $k \ge 1$, $Q_k = (1 - q^{-1}) \widetilde{Q}_k$. -/
theorem ribbonSeq_eq_one_sub_mul_reducedRibbonSeq (qInv : R) (H : ℕ → R) {k : ℕ} (hk : 0 < k) :
    ribbonSeq qInv H k = (1 - qInv) * reducedRibbonSeq qInv H k := by simp [ribbonSeq, hk.ne']

/-- For every $k \ge 1$, $Q_k = -(q^{-1} - 1) \widetilde{Q}_k$. -/
theorem ribbonSeq_eq_neg_sub_one_mul_reducedRibbonSeq (qInv : R) (H : ℕ → R) {k : ℕ} (hk : 0 < k) :
    ribbonSeq qInv H k = -(qInv - 1) * reducedRibbonSeq qInv H k := by
  rw [ribbonSeq_eq_one_sub_mul_reducedRibbonSeq qInv H hk, ← neg_sub, neg_mul]

/-- Series identity relating $Q_k$ and $H_k$: for every $k \in \mathbb{N}$ with $H_0 = 1$,
$\sum_{j=0}^k Q_j q^{-(k - j)} H_{k - j} = H_k$. -/
theorem completeFromRibbonSum_eq (qInv : R) (H : ℕ → R) (hH0 : H 0 = 1) (k : ℕ) :
    completeFromRibbonSum qInv H k = H k := by
  cases k with
  | zero => simp [completeFromRibbonSum, hH0]
  | succ m =>
    dsimp [completeFromRibbonSum]; rw [Finset.sum_range_succ]
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htop : ribbonSeq qInv H (m + 1) * qInv ^ (m + 1 - (m + 1)) * H (m + 1 - (m + 1)) =
        (1 - qInv) * reducedRibbonSeq qInv H (m + 1) := by simp [ribbonSeq, hH0]
    have hbot : ribbonSeq qInv H 0 * qInv ^ (m + 1 - 0) * H (m + 1 - 0) =
        qInv ^ (m + 1) * H (m + 1) := by simp [ribbonSeq]
    have hmid : ∑ x ∈ Finset.Ico 1 (m + 1),
        ribbonSeq qInv H x * qInv ^ (m + 1 - x) * H (m + 1 - x) =
        (1 - qInv) * ∑ x ∈ Finset.Ico 1 (m + 1),
          reducedRibbonSeq qInv H x * qInv ^ (m + 1 - x) * H (m + 1 - x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ribbonSeq_eq_one_sub_mul_reducedRibbonSeq qInv H (Finset.mem_Ico.mp hx).1,
        mul_assoc, mul_assoc, ← mul_assoc (reducedRibbonSeq qInv H x)]
    rw [htop, hbot, hmid, reducedRibbonSeq_pos qInv H (Nat.succ_pos m), mul_sub,
      ← mul_assoc (1 - qInv) (∑ i ∈ Finset.range (m + 1), qInv ^ i) (H (m + 1)),
      mul_neg_geom_sum]
    refine (?_ : _ = qInv ^ (m + 1) * H (m + 1) + (1 - qInv ^ (m + 1)) * H (m + 1)).trans ?_
    · abel
    · rw [← add_mul, add_sub_cancel, one_mul]

end EllipticHallRibbonSeries

section EllipticHallCentralSpecialization
open scoped BigOperators
variable {R : Type*} [CommRing R]

/-- Factorization $(1 - q_1^d)(1 - q_2^d) = (1 - q_1)(1 - q_2) \mathrm{reducedBoxFactor}$. -/
theorem ellipticHallBoxFactor_eq_mul_reducedBoxFactor (q₁ q₂ : R) (d : ℕ) :
    ellipticHallBoxFactor q₁ q₂ d = (1 - q₁) * (1 - q₂) * reducedBoxFactor q₁ q₂ d := by
  dsimp [ellipticHallBoxFactor, reducedBoxFactor]
  rw [← mul_neg_geom_sum q₁ d, ← mul_neg_geom_sum q₂ d]; ring

/-- Laurent polynomial quotient $(1 - q^{-d k}) / (q^{-d} - 1)$ for $q \in R^\times$. -/
def collinearCentralQuotient (q : Rˣ) (d : ℕ) : ℤ → R
  | Int.ofNat m => -∑ i ∈ Finset.range m, (((q⁻¹ : Rˣ) : R) ^ d) ^ i
  | Int.negSucc m =>
    ((q : R) ^ (d * (m + 1))) * ∑ i ∈ Finset.range (m + 1), (((q⁻¹ : Rˣ) : R) ^ d) ^ i

/-- At exponent $0$, `EllipticHallAlgebra.collinearCentralQuotient` vanishes. -/
@[simp, grind =] lemma collinearCentralQuotient_zero (q : Rˣ) (d : ℕ) :
    collinearCentralQuotient q d 0 = 0 := by simp [collinearCentralQuotient]

/-- Exact divisibility of $1 - (q^{-1})^{d k}$ by $q^{-d} - 1$ in $R$. -/
theorem zpow_neg_sub_one_mul_collinearCentralQuotient (q : Rˣ) (d : ℕ) (k : ℤ) :
    ((((q⁻¹ : Rˣ) : R) ^ d) - 1) * collinearCentralQuotient q d k =
      1 - ((q⁻¹ ^ ((d : ℤ) * k) : Rˣ) : R) := by
  cases k with
  | ofNat m =>
    dsimp [collinearCentralQuotient]
    have hpow : ((q⁻¹ ^ ((d : ℤ) * (m : ℤ)) : Rˣ) : R) = (((q⁻¹ : Rˣ) : R) ^ d) ^ m := by
      rw [← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]
    rw [hpow, ← mul_neg_geom_sum (((q⁻¹ : Rˣ) : R) ^ d) m]; ring
  | negSucc m =>
    dsimp [collinearCentralQuotient]
    have hpow : ((q⁻¹ ^ ((d : ℤ) * Int.negSucc m) : Rˣ) : R) = (q : R) ^ (d * (m + 1)) := by
      rw [Int.negSucc_eq, mul_neg, zpow_neg, inv_zpow, inv_inv, ← Nat.cast_add_one,
        ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    have hinv : ((q : R) ^ (d * (m + 1))) * ((((q⁻¹ : Rˣ) : R) ^ d) ^ (m + 1)) = 1 := by
      rw [← pow_mul, ← mul_pow, Units.mul_inv, one_pow]
    rw [hpow]
    calc
      ((((q⁻¹ : Rˣ) : R) ^ d) - 1) * ((q : R) ^ (d * (m + 1)) *
          ∑ i ∈ Finset.range (m + 1), (((q⁻¹ : Rˣ) : R) ^ d) ^ i) =
          -((q : R) ^ (d * (m + 1)) * ((1 - (((q⁻¹ : Rˣ) : R) ^ d)) *
            ∑ i ∈ Finset.range (m + 1), (((q⁻¹ : Rˣ) : R) ^ d) ^ i)) := by ring
      _ = -((q : R) ^ (d * (m + 1)) * (1 - (((q⁻¹ : Rˣ) : R) ^ d) ^ (m + 1))) := by
        rw [mul_neg_geom_sum]
      _ = 1 - (q : R) ^ (d * (m + 1)) := by rw [mul_sub, mul_one, hinv]; ring

/-- Denominator cancellation under framed-sheaf specialization $(c_1, c_2) = (q^r, 1)$. -/
theorem collinear_specialization_framed_cancel (q : Rˣ) (r d : ℕ) (a m : ℤ) :
    1 - ((((q ^ (r : ℤ)) ^ (-(d : ℤ) * a) * (1 : Rˣ) ^ (-m) : Rˣ) : R)) =
      ((((q⁻¹ : Rˣ) : R) ^ d) - 1) * collinearCentralQuotient q d ((r : ℤ) * a) := by
  rw [zpow_neg_sub_one_mul_collinearCentralQuotient]; congr 1
  refine congrArg Units.val ?_; rw [one_zpow, mul_one, ← zpow_mul, inv_zpow']; congr 1; ring

/-- Denominator cancellation under Fock specialization $(c_1, c_2) = (1, q^{-1})$. -/
theorem collinear_specialization_fock_cancel (q : Rˣ) (d : ℕ) (n b : ℤ) :
    1 - ((((1 : Rˣ) ^ (-n) * (q⁻¹) ^ (-(d : ℤ) * b) : Rˣ) : R)) =
      ((((q⁻¹ : Rˣ) : R) ^ d) - 1) * collinearCentralQuotient q d (-b) := by
  rw [zpow_neg_sub_one_mul_collinearCentralQuotient]; congr 1
  refine congrArg Units.val ?_; rw [one_zpow, one_mul]; congr 1; ring

end EllipticHallCentralSpecialization

/-- Positive triangular half index $p = (n, m)$: $n > 0$. -/
def InPositiveHalfIndex (p : ℤ × ℤ) : Prop := 0 < p.1

/-- Unfolded characterization of `EllipticHallAlgebra.InPositiveHalfIndex`. -/
@[simp, grind =] lemma inPositiveHalfIndex_iff {p : ℤ × ℤ} : InPositiveHalfIndex p ↔ 0 < p.1 :=
  Iff.rfl

/-- Non-emptiness witness for `EllipticHallAlgebra.InPositiveHalfIndex`. -/
lemma exists_inPositiveHalfIndex : ∃ p : ℤ × ℤ, InPositiveHalfIndex p := ⟨(1, 0), zero_lt_one⟩

/-- Non-tautology witness for `EllipticHallAlgebra.InPositiveHalfIndex`. -/
lemma exists_not_inPositiveHalfIndex : ∃ p : ℤ × ℤ, ¬ InPositiveHalfIndex p := ⟨(0, 1), by simp⟩

/-- Vertical zero-slope index $p = (n, m)$: $n = 0$ and $m \neq 0$. -/
def InZeroSlopeIndex (p : ℤ × ℤ) : Prop := p.1 = 0 ∧ p.2 ≠ 0

/-- Unfolded characterization of `EllipticHallAlgebra.InZeroSlopeIndex`. -/
@[simp, grind =] lemma inZeroSlopeIndex_iff {p : ℤ × ℤ} :
    InZeroSlopeIndex p ↔ p.1 = 0 ∧ p.2 ≠ 0 := Iff.rfl

/-- Non-emptiness witness for `EllipticHallAlgebra.InZeroSlopeIndex`. -/
lemma exists_inZeroSlopeIndex : ∃ p : ℤ × ℤ, InZeroSlopeIndex p := ⟨(0, 1), ⟨rfl, one_ne_zero⟩⟩

/-- Non-tautology witness for `EllipticHallAlgebra.InZeroSlopeIndex`. -/
lemma exists_not_inZeroSlopeIndex : ∃ p : ℤ × ℤ, ¬ InZeroSlopeIndex p := ⟨(1, 0), by simp⟩

/-- Negative triangular half index $p = (n, m)$: $n < 0$. -/
def InNegativeHalfIndex (p : ℤ × ℤ) : Prop := p.1 < 0

/-- Unfolded characterization of `EllipticHallAlgebra.InNegativeHalfIndex`. -/
@[simp, grind =] lemma inNegativeHalfIndex_iff {p : ℤ × ℤ} : InNegativeHalfIndex p ↔ p.1 < 0 :=
  Iff.rfl

/-- Non-emptiness witness for `EllipticHallAlgebra.InNegativeHalfIndex`. -/
lemma exists_inNegativeHalfIndex : ∃ p : ℤ × ℤ, InNegativeHalfIndex p := ⟨(-1, 0), by simp⟩

/-- Non-tautology witness for `EllipticHallAlgebra.InNegativeHalfIndex`. -/
lemma exists_not_inNegativeHalfIndex : ∃ p : ℤ × ℤ, ¬ InNegativeHalfIndex p := ⟨(1, 0), by simp⟩

/-- Triangular trichotomy of $\mathbb{Z}^2 \setminus \{(0, 0)\}$. -/
theorem ne_zero_iff_inPositiveHalf_or_inZeroSlope_or_inNegativeHalf {p : ℤ × ℤ} :
    p ≠ (0, 0) ↔ InPositiveHalfIndex p ∨ InZeroSlopeIndex p ∨ InNegativeHalfIndex p := by
  simp only [InPositiveHalfIndex, InZeroSlopeIndex, InNegativeHalfIndex, ne_eq, Prod.ext_iff]; omega

/-- The positive and zero-slope index sets are disjoint. -/
theorem not_inPositiveHalfIndex_and_inZeroSlopeIndex (p : ℤ × ℤ) :
    ¬ (InPositiveHalfIndex p ∧ InZeroSlopeIndex p) := fun ⟨h1, h2, _⟩ ↦ absurd h2 h1.ne'

/-- The positive and negative index sets are disjoint. -/
theorem not_inPositiveHalfIndex_and_inNegativeHalfIndex (p : ℤ × ℤ) :
    ¬ (InPositiveHalfIndex p ∧ InNegativeHalfIndex p) := fun ⟨h1, h2⟩ ↦ lt_asymm h1 h2

/-- The zero-slope and negative index sets are disjoint. -/
theorem not_inZeroSlopeIndex_and_inNegativeHalfIndex (p : ℤ × ℤ) :
    ¬ (InZeroSlopeIndex p ∧ InNegativeHalfIndex p) := fun ⟨⟨h1, _⟩, h2⟩ ↦ absurd h1 h2.ne

/-- The positive triangular half index set is closed under addition. -/
theorem InPositiveHalfIndex.add {p q : ℤ × ℤ}
    (hp : InPositiveHalfIndex p) (hq : InPositiveHalfIndex q) : InPositiveHalfIndex (p + q) :=
  add_pos hp hq

/-- The negative triangular half index set is closed under addition. -/
theorem InNegativeHalfIndex.add {p q : ℤ × ℤ}
    (hp : InNegativeHalfIndex p) (hq : InNegativeHalfIndex q) : InNegativeHalfIndex (p + q) :=
  add_neg hp hq

/-- Every positive-half index belongs to $\mathbb{Z}_+^2$. -/
theorem InPositiveHalfIndex.inUpperHalfPlane {p : ℤ × ℤ} (hp : InPositiveHalfIndex p) :
    InUpperHalfPlane p := Or.inl hp

/-- Every negative-half index belongs to $\mathbb{Z}_-^2$. -/
theorem InNegativeHalfIndex.inLowerHalfPlane {p : ℤ × ℤ} (hp : InNegativeHalfIndex p) :
    InLowerHalfPlane p := Or.inl hp

/-- Decomposition of $\mathbb{Z}_+^2$ into positive-half indices and positive vertical rays. -/
theorem inUpperHalfPlane_iff_inPositiveHalfIndex_or {p : ℤ × ℤ} :
    InUpperHalfPlane p ↔ InPositiveHalfIndex p ∨ (p.1 = 0 ∧ 0 < p.2) := Iff.rfl

/-- Decomposition of $\mathbb{Z}_-^2$ into negative-half indices and negative vertical rays. -/
theorem inLowerHalfPlane_iff_inNegativeHalfIndex_or {p : ℤ × ℤ} :
    InLowerHalfPlane p ↔ InNegativeHalfIndex p ∨ (p.1 = 0 ∧ p.2 < 0) := Iff.rfl

/-- Positive-slope half-subalgebra index $p = (n, m) \in \mathcal{A}^{(r)}$: $p \neq (0, 0)$ and
$m > -n r$. -/
def InSlopeHalfAlgebraIndex (r : ℕ) (p : ℤ × ℤ) : Prop := p ≠ (0, 0) ∧ -(p.1 * (r : ℤ)) < p.2

/-- Unfolded characterization of `EllipticHallAlgebra.InSlopeHalfAlgebraIndex`. -/
@[simp, grind =] lemma inSlopeHalfAlgebraIndex_iff {r : ℕ} {p : ℤ × ℤ} :
    InSlopeHalfAlgebraIndex r p ↔ p ≠ (0, 0) ∧ -(p.1 * (r : ℤ)) < p.2 := Iff.rfl

/-- Non-emptiness witness for `EllipticHallAlgebra.InSlopeHalfAlgebraIndex`. -/
lemma exists_inSlopeHalfAlgebraIndex (r : ℕ) : ∃ p : ℤ × ℤ, InSlopeHalfAlgebraIndex r p :=
  ⟨(0, 1), ⟨by decide, by simp⟩⟩

/-- Non-tautology witness for `EllipticHallAlgebra.InSlopeHalfAlgebraIndex`. -/
lemma exists_not_inSlopeHalfAlgebraIndex (r : ℕ) : ∃ p : ℤ × ℤ, ¬ InSlopeHalfAlgebraIndex r p :=
  ⟨(0, -1), by simp⟩

/-- At slope parameter $r = 0$, $p = (n, m) \in \mathcal{A}^{(0)}$ iff $m > 0$. -/
theorem inSlopeHalfAlgebraIndex_zero_iff {p : ℤ × ℤ} :
    InSlopeHalfAlgebraIndex 0 p ↔ 0 < p.2 := by
  simp only [InSlopeHalfAlgebraIndex, Nat.cast_zero, mul_zero, neg_zero, ne_eq, Prod.ext_iff]; omega

/-- No two indices $p, q$ in $\mathcal{A}^{(r)}$ can sum to $(0, 0)$. -/
theorem InSlopeHalfAlgebraIndex.add_ne_zero {r : ℕ} {p q : ℤ × ℤ}
    (hp : InSlopeHalfAlgebraIndex r p) (hq : InSlopeHalfAlgebraIndex r q) : p + q ≠ (0, 0) := by
  intro hsum
  have h1 : p.1 + q.1 = 0 := congrArg Prod.fst hsum
  have h2 : p.2 + q.2 = 0 := congrArg Prod.snd hsum
  have hp2 := hp.2; have hq2 := hq.2
  have hlin : (p.1 + q.1) * (r : ℤ) + (p.2 + q.2) > 0 := by linarith
  rw [h1, h2] at hlin; simp at hlin

/-- The index set of $\mathcal{A}^{(r)}$ is closed under addition. -/
theorem InSlopeHalfAlgebraIndex.add {r : ℕ} {p q : ℤ × ℤ}
    (hp : InSlopeHalfAlgebraIndex r p) (hq : InSlopeHalfAlgebraIndex r q) :
    InSlopeHalfAlgebraIndex r (p + q) := by
  refine ⟨hp.add_ne_zero hq, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add]; have hp2 := hp.2; have hq2 := hq.2; linarith

/-- Collinear indices $p, q \in \mathcal{A}^{(r)}$ with $n + n' = 0$ satisfy $n = 0$. -/
theorem InSlopeHalfAlgebraIndex.collinear_opposite_fst_left_eq_zero {r : ℕ} {p q : ℤ × ℤ}
    (hp : InSlopeHalfAlgebraIndex r p) (hq : InSlopeHalfAlgebraIndex r q)
    (hcol : AreCollinearLatticePoints p q) (hn : p.1 + q.1 = 0) : p.1 = 0 := by
  have hp2 := hp.2; have hq2 := hq.2
  have h0 : (p.1 + q.1) * (r : ℤ) = 0 := by rw [hn, zero_mul]
  have hm_sum : 0 < p.2 + q.2 := by linarith
  by_contra hne
  have hq1 : q.1 = -p.1 := by omega
  rw [AreCollinearLatticePoints, latticeCross, hq1] at hcol
  rcases mul_eq_zero.mp (by linarith : p.1 * (p.2 + q.2) = 0) with h0' | h0'
  · exact hne h0'
  · omega

/-- Collinear indices $p, q \in \mathcal{A}^{(r)}$ with $n + n' = 0$ satisfy $n' = 0$. -/
theorem InSlopeHalfAlgebraIndex.collinear_opposite_fst_right_eq_zero {r : ℕ} {p q : ℤ × ℤ}
    (hp : InSlopeHalfAlgebraIndex r p) (hq : InSlopeHalfAlgebraIndex r q)
    (hcol : AreCollinearLatticePoints p q) (hn : p.1 + q.1 = 0) : q.1 = 0 := by
  have hp1 := hp.collinear_opposite_fst_left_eq_zero hq hcol hn; omega

/-- Collinear indices $p, q \in \mathcal{A}^{(r)}$ with $n + n' = 0$ satisfy $m > 0$. -/
theorem InSlopeHalfAlgebraIndex.collinear_opposite_snd_left_pos {r : ℕ} {p q : ℤ × ℤ}
    (hp : InSlopeHalfAlgebraIndex r p) (hq : InSlopeHalfAlgebraIndex r q)
    (hcol : AreCollinearLatticePoints p q) (hn : p.1 + q.1 = 0) : 0 < p.2 := by
  have hp1 := hp.collinear_opposite_fst_left_eq_zero hq hcol hn
  have hp2 := hp.2; rw [hp1] at hp2; simpa using hp2

/-- Collinear indices $p, q \in \mathcal{A}^{(r)}$ with $n + n' = 0$ satisfy $m' > 0$. -/
theorem InSlopeHalfAlgebraIndex.collinear_opposite_snd_right_pos {r : ℕ} {p q : ℤ × ℤ}
    (hp : InSlopeHalfAlgebraIndex r p) (hq : InSlopeHalfAlgebraIndex r q)
    (hcol : AreCollinearLatticePoints p q) (hn : p.1 + q.1 = 0) : 0 < q.2 := by
  have hq1 := hp.collinear_opposite_fst_right_eq_zero hq hcol hn
  have hq2 := hq.2; rw [hq1] at hq2; simpa using hq2

/-- Bridge between $(n, m) \in \mathcal{A}^{(r)}$ ($n > 0$) and $d_n(n, m) \ge 1 - r$. -/
theorem inSlopeHalfAlgebraIndex_pos_iff_floorStepExponent {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    InSlopeHalfAlgebraIndex r (n, m) ↔ 1 - (r : ℤ) ≤ floorStepExponent n m n := by
  rw [InSlopeHalfAlgebraIndex, ← neg_mul_lt_iff_floorStepExponent_self_ge_one_sub hn m r]
  have hne : ((n : ℤ), m) ≠ (0, 0) := fun h ↦ by have := congrArg Prod.fst h; omega
  simp [hne, neg_mul]

/-- Bridge between $(-n, m) \in \mathcal{A}^{(r)}$ ($n > 0$) and $d_n(n, m) \ge r + 1$. -/
theorem inSlopeHalfAlgebraIndex_neg_iff_floorStepExponent {n : ℕ} (hn : 0 < n) (m : ℤ) (r : ℕ) :
    InSlopeHalfAlgebraIndex r (-(n : ℤ), m) ↔ (r : ℤ) + 1 ≤ floorStepExponent n m n := by
  rw [InSlopeHalfAlgebraIndex, ← mul_lt_iff_floorStepExponent_self_ge_add_one hn m r]
  have hne : (-(n : ℤ), m) ≠ (0, 0) := fun h ↦ by have := congrArg Prod.fst h; omega
  simp [hne]

end EllipticHallAlgebra
