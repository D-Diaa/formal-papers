module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Fichera Function and Boundary Partition for Second-Order Operators

This module formalizes Fichera's boundary classification for linear second-order differential
operators in non-divergence form on `EuclideanSpace ℝ (Fin m)`:
`ℒ u (x) = ∑ i, ∑ j, a x i j * ∂ᵢ∂ⱼ u (x) + Du(x)(b x) + c x * u x`.

Given a boundary set `S : Set (EuclideanSpace ℝ (Fin m))` and an inward normal vector field
`n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)`, the characteristic (degenerate) boundary
locus `ficheraDegenerateSet a S n` where `(a x).toQuadraticForm' (n x) = 0` is partitioned according
to the sign of the Fichera function
`ficheraFunction a b x (n x) = ∑ i, (b x i - ∑ j, ∂ⱼ (a · i j) (x)) * n x i`
into `ficheraSigma0` (`= 0`), `ficheraSigma1` (`> 0`), and `ficheraSigma2` (`< 0`), while the
non-characteristic locus `ficheraSigma3 a S n = S \ ficheraDegenerateSet a S n` carries nonvanishing
principal quadratic form. Together `ficheraSigma2 ∪ ficheraSigma3` forms the Fichera–Dirichlet
boundary locus on which boundary data are prescribed.

## Main declarations

* `PaperLib.DegenerateParabolic.ellipticParabolicOp`: general second-order linear differential
  operator in non-divergence form on `EuclideanSpace ℝ (Fin m)`, with linearity lemmas and
  divergence decomposition
  `PaperLib.DegenerateParabolic.ellipticParabolicOp_eq_sum_fderiv_add_ficheraVector`.
* `PaperLib.DegenerateParabolic.ficheraVector` and `PaperLib.DegenerateParabolic.ficheraFunction`:
  the divergence-corrected Fichera drift vector `b x i - ∑ j, ∂ⱼ aᵢⱼ(x)` and its pairing with a
  boundary normal direction `n`.
* `PaperLib.DegenerateParabolic.ficheraDegenerateSet`,
  `PaperLib.DegenerateParabolic.ficheraSigma0`, `PaperLib.DegenerateParabolic.ficheraSigma1`,
  `PaperLib.DegenerateParabolic.ficheraSigma2`, `PaperLib.DegenerateParabolic.ficheraSigma3`:
  the characteristic boundary locus and the four-way Fichera partition of `S`.
* `PaperLib.DegenerateParabolic.ficheraSigma0_union_ficheraSigma1_union_ficheraSigma2`,
  `ficheraSigma0_union_ficheraSigma1_union_ficheraSigma2_union_ficheraSigma3` (in
  `PaperLib.DegenerateParabolic`), and
  `PaperLib.DegenerateParabolic.mem_ficheraSigma2_union_ficheraSigma3_iff`: pairwise
  disjointness, partition identities, and Fichera–Dirichlet boundary characterization.
* `PaperLib.DegenerateParabolic.planarHeatMatrix`,
  `PaperLib.DegenerateParabolic.planarForwardHeatDrift`,
  `PaperLib.DegenerateParabolic.planarBackwardHeatDrift`,
  `PaperLib.DegenerateParabolic.planarDegenerateDiffMatrix`,
  `PaperLib.DegenerateParabolic.planarForwardHeat_fichera_classification`,
  `PaperLib.DegenerateParabolic.planarBackwardHeat_fichera_classification`, and
  `PaperLib.DegenerateParabolic.planarDegenerateWall_fichera_classification`: concrete space-time
  benchmarks on `EuclideanSpace ℝ (Fin 2)` classifying the faces of space-time rectangles for
  forward heat, backward heat, and degenerate diffusion `y² ∂ᵧᵧ - ∂ₜ` across all four Fichera sets.

## References

* O. A. Oleĭnik and E. V. Radkevič, *Second Order Equations with Nonnegative Characteristic Form*,
  Springer, 1973, doi:10.1007/978-1-4684-8965-1.
* J. J. Kohn and L. Nirenberg, *Degenerate elliptic-parabolic equations of second order*,
  Comm. Pure Appl. Math. 20 (1967), 797–872, doi:10.1002/cpa.3160200410.
-/

public section

noncomputable section

open Matrix Set

namespace PaperLib.DegenerateParabolic

/-! ### 1. Second-Order Non-Divergence Operator and Fichera Function -/

section OperatorAndFichera

variable {m : ℕ}

/-- General linear second-order differential operator in non-divergence form on
`EuclideanSpace ℝ (Fin m)`:
`ℒ u (x) = ∑ i, ∑ j, a x i j * ∂ᵢ∂ⱼ u (x) + Du(x)(b x) + c x * u x`. -/
def ellipticParabolicOp
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    fderiv ℝ u x (b x) + c x * u x

theorem ellipticParabolicOp_def
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ellipticParabolicOp a b c u x =
      ∑ i : Fin m, ∑ j : Fin m,
        a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (b x) + c x * u x := by
  rfl

/-- Applying `ellipticParabolicOp` to the zero function yields `0`. -/
@[simp, grind =]
theorem ellipticParabolicOp_zero
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ellipticParabolicOp a b c 0 x = 0 := by
  have h0 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin m) → ℝ) = 0 :=
    funext fun _ ↦ fderiv_const_apply 0
  simp [ellipticParabolicOp, h0]

/-- Applying `ellipticParabolicOp` to a constant function `fun _ ↦ κ` yields `c x * κ`. -/
theorem ellipticParabolicOp_const
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → ℝ)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ellipticParabolicOp a b c (fun _ ↦ κ) x = c x * κ := by
  have hκ : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin m) ↦ κ) = 0 :=
    funext fun _ ↦ fderiv_const_apply κ
  have h0 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) = 0 :=
    funext fun _ ↦ fderiv_const_apply 0
  simp [ellipticParabolicOp, hκ, h0]

/-- `ellipticParabolicOp` commutes with negation without regularity assumptions. -/
@[simp, grind =]
theorem ellipticParabolicOp_neg
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ellipticParabolicOp a b c (-u) x = -ellipticParabolicOp a b c u x := by
  have hprin := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg (a x) u x (b x)
  simp only [ellipticParabolicOp, hprin, Pi.neg_apply, mul_neg]
  ring

/-- `ellipticParabolicOp` is homogeneous with respect to scalar multiplication `r • u`. -/
@[simp, grind =]
theorem ellipticParabolicOp_smul
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → ℝ)
    (r : ℝ) (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ellipticParabolicOp a b c (r • u) x = r * ellipticParabolicOp a b c u x := by
  have hprin : ∑ i : Fin m, ∑ j : Fin m,
      a x i j * fderiv ℝ (fderiv ℝ (r • u)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) =
      r * ∑ i : Fin m, ∑ j : Fin m,
        a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) :=
    TauCeti.PDE.sum_mul_fderiv_fderiv_const_mul (a x) u r x
  rw [ellipticParabolicOp, ellipticParabolicOp, hprin, fderiv_const_smul_field]
  simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Pointwise scalar-multiple form of `ellipticParabolicOp_smul`. -/
theorem ellipticParabolicOp_const_mul
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → ℝ)
    (r : ℝ) (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ellipticParabolicOp a b c (fun y ↦ r * u y) x = r * ellipticParabolicOp a b c u x :=
  ellipticParabolicOp_smul a b c r u x

/-- Additivity of `ellipticParabolicOp` on functions that are `C²` at `x`. -/
theorem ellipticParabolicOp_add
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin m) → ℝ}
    {u v : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellipticParabolicOp a b c (u + v) x =
      ellipticParabolicOp a b c u x + ellipticParabolicOp a b c v x := by
  have hlin := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a x) hu hv 1 (b x)
  rw [one_smul, one_mul] at hlin
  simp only [ellipticParabolicOp, hlin, Pi.add_apply, mul_add]
  ring

/-- Subtraction linearity of `ellipticParabolicOp` on functions that are `C²` at `x`. -/
theorem ellipticParabolicOp_sub
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin m) → ℝ}
    {u v : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellipticParabolicOp a b c (u - v) x =
      ellipticParabolicOp a b c u x - ellipticParabolicOp a b c v x := by
  have hnv : ContDiffAt ℝ 2 (-v) x := hv.neg
  rw [sub_eq_add_neg, ellipticParabolicOp_add hu hnv, ellipticParabolicOp_neg, sub_eq_add_neg]

/-- The `i`-th component of the divergence-corrected Fichera drift vector:
`βᵢ(x) = bᵢ(x) - ∑ j, ∂ⱼ aᵢⱼ(x)`. -/
def ficheraVector
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  b x i - ∑ j : Fin m, fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single j 1)

theorem ficheraVector_def
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ficheraVector a b x i =
      b x i - ∑ j : Fin m, fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single j 1) := by
  rfl

/-- For a spatially constant principal matrix `A`, the Fichera drift vector reduces to `b x`. -/
@[simp]
theorem ficheraVector_const_left
    (A : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ficheraVector (fun _ ↦ A) b x i = b x i := by
  simp [ficheraVector]

@[simp, grind =]
theorem ficheraVector_zero_left
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ficheraVector 0 b x i = b x i := by
  simp [ficheraVector]

/-- Divergence decomposition of `ellipticParabolicOp`: when each entry `a · i j` is differentiable
at `x` and `u` is `C²` at `x`, subtracting the divergence of the principal flux produces the
Fichera drift vector `ficheraVector a b x`. -/
theorem ellipticParabolicOp_eq_sum_fderiv_add_ficheraVector
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (ha : ∀ i j : Fin m, DifferentiableAt ℝ (fun y ↦ a y i j) x)
    (hu : ContDiffAt ℝ 2 u x) :
    ellipticParabolicOp a b c u x =
      ∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun y ↦ a y i j * fderiv ℝ u y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) +
      ∑ i : Fin m, ficheraVector a b x i * fderiv ℝ u x (EuclideanSpace.single i 1) +
      c x * u x := by
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  have hprod (i j : Fin m) :
      fderiv ℝ (fun y ↦ a y i j * fderiv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single j 1) *
        fderiv ℝ u x (EuclideanSpace.single i 1) +
      a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    have hdu := hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
    have hmul := (ha i j).hasFDerivAt.fun_mul hdu
    rw [hmul.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hsymm (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
    ring
  have hb : fderiv ℝ u x (b x) =
      ∑ i : Fin m, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (b x)]
    simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      smul_eq_mul]
  simp only [ellipticParabolicOp, ficheraVector, hprod, hb, sub_mul, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The Fichera function `H(x, n) = ∑ i, (bᵢ(x) - ∑ j, ∂ⱼ aᵢⱼ(x)) * nᵢ` pairing the Fichera drift
vector with a boundary direction `n`. -/
def ficheraFunction
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x n : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ficheraVector a b x i * n i

theorem ficheraFunction_def
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x n : EuclideanSpace ℝ (Fin m)) :
    ficheraFunction a b x n = ∑ i : Fin m, ficheraVector a b x i * n i := by
  rfl

/-- `ficheraFunction` vanishes when the direction vector is `0`. -/
@[simp, grind =]
theorem ficheraFunction_zero_right
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    ficheraFunction a b x 0 = 0 := by
  simp [ficheraFunction]

/-- `ficheraFunction` is odd in the direction argument `n`. -/
@[simp, grind =]
theorem ficheraFunction_neg_right
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x n : EuclideanSpace ℝ (Fin m)) :
    ficheraFunction a b x (-n) = -ficheraFunction a b x n := by
  simp [ficheraFunction, Finset.sum_neg_distrib]

/-- `ficheraFunction` is additive in the direction argument `n`. -/
@[simp, grind =]
theorem ficheraFunction_add_right
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x n₁ n₂ : EuclideanSpace ℝ (Fin m)) :
    ficheraFunction a b x (n₁ + n₂) =
      ficheraFunction a b x n₁ + ficheraFunction a b x n₂ := by
  simp [ficheraFunction, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem ficheraFunction_sub_right
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x n₁ n₂ : EuclideanSpace ℝ (Fin m)) :
    ficheraFunction a b x (n₁ - n₂) =
      ficheraFunction a b x n₁ - ficheraFunction a b x n₂ := by
  simp [ficheraFunction, mul_sub, Finset.sum_sub_distrib]

/-- `ficheraFunction` is homogeneous in the direction argument `n`. -/
@[simp, grind =]
theorem ficheraFunction_smul_right
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) (n : EuclideanSpace ℝ (Fin m)) :
    ficheraFunction a b x (r • n) = r * ficheraFunction a b x n := by
  simp only [ficheraFunction, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating `ficheraFunction` on a coordinate basis multiple `EuclideanSpace.single k r` selects
`r * ficheraVector a b x k`. -/
@[simp, grind =]
theorem ficheraFunction_single
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) (r : ℝ) :
    ficheraFunction a b x (EuclideanSpace.single k r) = r * ficheraVector a b x k := by
  simp [ficheraFunction, mul_comm]

/-- Coordinate-hyperplane formula for `ficheraFunction` along `r • EuclideanSpace.single k 1`. -/
theorem ficheraFunction_smul_single_one
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) (r : ℝ) :
    ficheraFunction a b x (r • EuclideanSpace.single k 1) = r * ficheraVector a b x k := by
  simp

end OperatorAndFichera

/-! ### 2. Characteristic Locus and Four-Way Fichera Boundary Partition -/

section BoundaryPartition

variable {m : ℕ}

/-- The characteristic (degenerate) boundary locus `Σ⁰ = {x ∈ S | ⟨a(x) n(x), n(x)⟩ = 0}` where the
principal quadratic form vanishes on the normal field `n`. -/
def ficheraDegenerateSet
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x ∈ S | (a x).toQuadraticForm' (n x) = 0}

/-- Fichera boundary set `Σ₀ = {x ∈ Σ⁰ | H(x, n(x)) = 0}` (characteristic with zero Fichera drift;
no boundary condition prescribed). -/
def ficheraSigma0
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x ∈ ficheraDegenerateSet a S n | ficheraFunction a b x (n x) = 0}

/-- Fichera boundary set `Σ₁ = {x ∈ Σ⁰ | H(x, n(x)) > 0}` (characteristic outflow/exit-free locus
with positive inward Fichera drift; no boundary condition prescribed). -/
def ficheraSigma1
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x ∈ ficheraDegenerateSet a S n | 0 < ficheraFunction a b x (n x)}

/-- Fichera boundary set `Σ₂ = {x ∈ Σ⁰ | H(x, n(x)) < 0}` (characteristic inflow locus with
negative inward Fichera drift; Dirichlet data prescribed). -/
def ficheraSigma2
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x ∈ ficheraDegenerateSet a S n | ficheraFunction a b x (n x) < 0}

/-- Fichera boundary set `Σ₃ = S \ Σ⁰` (non-characteristic boundary locus where the principal
quadratic form is nonzero along `n`; Dirichlet data prescribed). -/
def ficheraSigma3
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  S \ ficheraDegenerateSet a S n

theorem ficheraDegenerateSet_def
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraDegenerateSet a S n = {x ∈ S | (a x).toQuadraticForm' (n x) = 0} := by
  rfl

theorem ficheraSigma0_def
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma0 a b S n =
      {x ∈ ficheraDegenerateSet a S n | ficheraFunction a b x (n x) = 0} := by
  rfl

theorem ficheraSigma1_def
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma1 a b S n =
      {x ∈ ficheraDegenerateSet a S n | 0 < ficheraFunction a b x (n x)} := by
  rfl

theorem ficheraSigma2_def
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma2 a b S n =
      {x ∈ ficheraDegenerateSet a S n | ficheraFunction a b x (n x) < 0} := by
  rfl

theorem ficheraSigma3_def
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma3 a S n = S \ ficheraDegenerateSet a S n := by
  rfl

@[simp, grind =]
theorem mem_ficheraDegenerateSet_iff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ ficheraDegenerateSet a S n ↔ x ∈ S ∧ (a x).toQuadraticForm' (n x) = 0 := by
  rfl

@[grind =]
theorem mem_ficheraSigma0_iff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ ficheraSigma0 a b S n ↔
      x ∈ S ∧ (a x).toQuadraticForm' (n x) = 0 ∧ ficheraFunction a b x (n x) = 0 := by
  simp only [ficheraSigma0, mem_ofPred_eq, mem_ficheraDegenerateSet_iff, and_assoc]

@[grind =]
theorem mem_ficheraSigma1_iff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ ficheraSigma1 a b S n ↔
      x ∈ S ∧ (a x).toQuadraticForm' (n x) = 0 ∧ 0 < ficheraFunction a b x (n x) := by
  simp only [ficheraSigma1, mem_ofPred_eq, mem_ficheraDegenerateSet_iff, and_assoc]

@[grind =]
theorem mem_ficheraSigma2_iff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ ficheraSigma2 a b S n ↔
      x ∈ S ∧ (a x).toQuadraticForm' (n x) = 0 ∧ ficheraFunction a b x (n x) < 0 := by
  simp only [ficheraSigma2, mem_ofPred_eq, mem_ficheraDegenerateSet_iff, and_assoc]

@[simp, grind =]
theorem mem_ficheraSigma3_iff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ ficheraSigma3 a S n ↔ x ∈ S ∧ (a x).toQuadraticForm' (n x) ≠ 0 := by
  simp only [ficheraSigma3, mem_sdiff, mem_ficheraDegenerateSet_iff, not_and]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩⟩

/-- Under nonnegativity of the principal quadratic form along `n x`, membership in `ficheraSigma3`
is equivalent to strict positivity `0 < (a x).toQuadraticForm' (n x)`. -/
theorem mem_ficheraSigma3_iff_pos
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)}
    (ha : 0 ≤ (a x).toQuadraticForm' (n x)) :
    x ∈ ficheraSigma3 a S n ↔ x ∈ S ∧ 0 < (a x).toQuadraticForm' (n x) := by
  rw [mem_ficheraSigma3_iff]
  exact and_congr_right fun _ ↦ ⟨fun hne ↦ lt_of_le_of_ne ha hne.symm, ne_of_gt⟩

theorem ficheraDegenerateSet_subset
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraDegenerateSet a S n ⊆ S :=
  fun _ hx ↦ hx.1

theorem ficheraSigma0_subset_degenerateSet
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma0 a b S n ⊆ ficheraDegenerateSet a S n :=
  fun _ hx ↦ hx.1

theorem ficheraSigma1_subset_degenerateSet
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma1 a b S n ⊆ ficheraDegenerateSet a S n :=
  fun _ hx ↦ hx.1

theorem ficheraSigma2_subset_degenerateSet
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma2 a b S n ⊆ ficheraDegenerateSet a S n :=
  fun _ hx ↦ hx.1

theorem ficheraSigma0_subset
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma0 a b S n ⊆ S :=
  (ficheraSigma0_subset_degenerateSet a b S n).trans (ficheraDegenerateSet_subset a S n)

theorem ficheraSigma1_subset
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma1 a b S n ⊆ S :=
  (ficheraSigma1_subset_degenerateSet a b S n).trans (ficheraDegenerateSet_subset a S n)

theorem ficheraSigma2_subset
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma2 a b S n ⊆ S :=
  (ficheraSigma2_subset_degenerateSet a b S n).trans (ficheraDegenerateSet_subset a S n)

theorem ficheraSigma3_subset
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma3 a S n ⊆ S :=
  sdiff_subset

/-- `ficheraSigma0` and `ficheraSigma1` are disjoint. -/
theorem disjoint_ficheraSigma0_ficheraSigma1
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Disjoint (ficheraSigma0 a b S n) (ficheraSigma1 a b S n) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ h1.2.ne' h0.2

/-- `ficheraSigma0` and `ficheraSigma2` are disjoint. -/
theorem disjoint_ficheraSigma0_ficheraSigma2
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Disjoint (ficheraSigma0 a b S n) (ficheraSigma2 a b S n) :=
  Set.disjoint_left.mpr fun _ h0 h2 ↦ h2.2.ne h0.2

/-- `ficheraSigma0` and `ficheraSigma3` are disjoint. -/
theorem disjoint_ficheraSigma0_ficheraSigma3
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Disjoint (ficheraSigma0 a b S n) (ficheraSigma3 a S n) :=
  Set.disjoint_left.mpr fun _ h0 h3 ↦ h3.2 h0.1

/-- `ficheraSigma1` and `ficheraSigma2` are disjoint. -/
theorem disjoint_ficheraSigma1_ficheraSigma2
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Disjoint (ficheraSigma1 a b S n) (ficheraSigma2 a b S n) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.2

/-- `ficheraSigma1` and `ficheraSigma3` are disjoint. -/
theorem disjoint_ficheraSigma1_ficheraSigma3
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Disjoint (ficheraSigma1 a b S n) (ficheraSigma3 a S n) :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦ h3.2 h1.1

/-- `ficheraSigma2` and `ficheraSigma3` are disjoint. -/
theorem disjoint_ficheraSigma2_ficheraSigma3
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Disjoint (ficheraSigma2 a b S n) (ficheraSigma3 a S n) :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦ h3.2 h2.1

/-- The characteristic Fichera sets `Σ₀`, `Σ₁`, `Σ₂` partition `ficheraDegenerateSet a S n`. -/
theorem ficheraSigma0_union_ficheraSigma1_union_ficheraSigma2
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma0 a b S n ∪ ficheraSigma1 a b S n ∪ ficheraSigma2 a b S n =
      ficheraDegenerateSet a S n := by
  ext x
  simp only [mem_union, mem_ficheraSigma0_iff, mem_ficheraSigma1_iff, mem_ficheraSigma2_iff,
    mem_ficheraDegenerateSet_iff]
  constructor
  · rintro ((⟨hxS, hQ, _⟩ | ⟨hxS, hQ, _⟩) | ⟨hxS, hQ, _⟩) <;> exact ⟨hxS, hQ⟩
  · rintro ⟨hxS, hQ⟩
    rcases lt_trichotomy (ficheraFunction a b x (n x)) 0 with hlt | heq | hgt
    · exact Or.inr ⟨hxS, hQ, hlt⟩
    · exact Or.inl (Or.inl ⟨hxS, hQ, heq⟩)
    · exact Or.inl (Or.inr ⟨hxS, hQ, hgt⟩)

/-- The four Fichera sets `Σ₀`, `Σ₁`, `Σ₂`, `Σ₃` partition the full boundary `S`. -/
theorem ficheraSigma0_union_ficheraSigma1_union_ficheraSigma2_union_ficheraSigma3
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ficheraSigma0 a b S n ∪ ficheraSigma1 a b S n ∪ ficheraSigma2 a b S n ∪
      ficheraSigma3 a S n = S := by
  rw [ficheraSigma0_union_ficheraSigma1_union_ficheraSigma2, ficheraSigma3,
    union_sdiff_cancel (ficheraDegenerateSet_subset a S n)]

/-- Characterization of the Fichera–Dirichlet boundary locus `Σ₂ ∪ Σ₃`: boundary data are
prescribed at `x ∈ S` precisely when either `(a x).toQuadraticForm' (n x) ≠ 0` or
`ficheraFunction a b x (n x) < 0`. -/
@[grind =]
theorem mem_ficheraSigma2_union_ficheraSigma3_iff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ ficheraSigma2 a b S n ∪ ficheraSigma3 a S n ↔
      x ∈ S ∧ ((a x).toQuadraticForm' (n x) ≠ 0 ∨ ficheraFunction a b x (n x) < 0) := by
  simp only [mem_union, mem_ficheraSigma2_iff, mem_ficheraSigma3_iff]
  constructor
  · rintro (⟨hxS, _, hH⟩ | ⟨hxS, hQ⟩)
    · exact ⟨hxS, Or.inr hH⟩
    · exact ⟨hxS, Or.inl hQ⟩
  · rintro ⟨hxS, hQ | hH⟩
    · exact Or.inr ⟨hxS, hQ⟩
    · by_cases hQ0 : (a x).toQuadraticForm' (n x) = 0
      · exact Or.inl ⟨hxS, hQ0, hH⟩
      · exact Or.inr ⟨hxS, hQ0⟩

/-- Degenerate-elliptic form of `mem_ficheraSigma2_union_ficheraSigma3_iff` when
`0 ≤ (a x).toQuadraticForm' (n x)`. -/
theorem mem_ficheraSigma2_union_ficheraSigma3_iff_of_nonneg
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)}
    (ha : 0 ≤ (a x).toQuadraticForm' (n x)) :
    x ∈ ficheraSigma2 a b S n ∪ ficheraSigma3 a S n ↔
      x ∈ S ∧ (0 < (a x).toQuadraticForm' (n x) ∨
        ((a x).toQuadraticForm' (n x) = 0 ∧ ficheraFunction a b x (n x) < 0)) := by
  rw [mem_ficheraSigma2_union_ficheraSigma3_iff]
  constructor
  · rintro ⟨hxS, hQ | hH⟩
    · exact ⟨hxS, Or.inl (lt_of_le_of_ne ha hQ.symm)⟩
    · rcases eq_or_lt_of_le ha with hQ0 | hQpos
      · exact ⟨hxS, Or.inr ⟨hQ0.symm, hH⟩⟩
      · exact ⟨hxS, Or.inl hQpos⟩
  · rintro ⟨hxS, hQpos | ⟨_, hH⟩⟩
    · exact ⟨hxS, Or.inl (ne_of_gt hQpos)⟩
    · exact ⟨hxS, Or.inr hH⟩

private lemma toQuadraticForm'_single_eq
    (A : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) (r : ℝ) :
    A.toQuadraticForm' (EuclideanSpace.single k r) = r ^ 2 * A k k := by
  simp only [toQuadraticForm'_apply, dotProduct, mulVec, PiLp.single_apply, ite_mul, mul_ite,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Along a coordinate-hyperplane normal `n x = EuclideanSpace.single k r` with `r ≠ 0`, a boundary
point `x ∈ S` is characteristic if and only if the diagonal entry `a x k k` vanishes. -/
theorem mem_ficheraDegenerateSet_iff_diag_eq_zero_of_eq_single
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {n : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} {k : Fin m} {r : ℝ}
    (hn : n x = EuclideanSpace.single k r) (hr : r ≠ 0) :
    x ∈ ficheraDegenerateSet a S n ↔ x ∈ S ∧ a x k k = 0 := by
  rw [mem_ficheraDegenerateSet_iff, hn, toQuadraticForm'_single_eq,
    mul_eq_zero, sq_eq_zero_iff, or_iff_right hr]

end BoundaryPartition

/-! ### 3. Space-Time Heat, Backward-Heat, and Degenerate-Wall Benchmarks on `ℝ²` -/

section PlanarBenchmarks

/-- Principal coefficient matrix `diag(0, 1)` on `EuclideanSpace ℝ (Fin 2)` (with coordinate `0`
representing time `t` and coordinate `1` representing space `y`) for the one-dimensional forward and
backward heat operators `∂ᵧᵧ u ∓ ∂ₜ u`. -/
def planarHeatMatrix : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Drift field `(-1, 0)` on `EuclideanSpace ℝ (Fin 2)` corresponding to `-∂ₜ u` in the forward
heat operator `∂ᵧᵧ u - ∂ₜ u`. -/
def planarForwardHeatDrift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ -EuclideanSpace.single 0 1

/-- Drift field `(1, 0)` on `EuclideanSpace ℝ (Fin 2)` corresponding to `+∂ₜ u` in the backward
heat operator `∂ᵧᵧ u + ∂ₜ u`. -/
def planarBackwardHeatDrift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ EuclideanSpace.single 0 1

/-- Degenerate spatial diffusion matrix `diag(0, y²)` on `EuclideanSpace ℝ (Fin 2)` (coordinates
`(t, y)`) for the Cauchy–Euler / CEV (`α = 1`) operator `y² ∂ᵧᵧ u - ∂ₜ u`. -/
def planarDegenerateDiffMatrix : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun x ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (x 1) ^ 2 else 0

theorem planarHeatMatrix_def (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    planarHeatMatrix x i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  rfl

theorem planarForwardHeatDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarForwardHeatDrift x = -EuclideanSpace.single 0 1 := by
  rfl

theorem planarBackwardHeatDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarBackwardHeatDrift x = EuclideanSpace.single 0 1 := by
  rfl

theorem planarDegenerateDiffMatrix_def (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    planarDegenerateDiffMatrix x i j = if i = 1 ∧ j = 1 then (x 1) ^ 2 else 0 := by
  rfl

/-- Both `planarHeatMatrix` and `planarDegenerateDiffMatrix` have nonnegative quadratic form at
every point of `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarHeatMatrix_toQuadraticForm'_nonneg
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (planarHeatMatrix x).toQuadraticForm' ξ ∧
      0 ≤ (planarDegenerateDiffMatrix x).toQuadraticForm' ξ := by
  have h1 : (planarHeatMatrix x).toQuadraticForm' ξ = (ξ 1) ^ 2 := by
    simp [planarHeatMatrix, toQuadraticForm'_apply, dotProduct, mulVec, Fin.sum_univ_two, sq]
  have h2 : (planarDegenerateDiffMatrix x).toQuadraticForm' ξ = (x 1 * ξ 1) ^ 2 := by
    simp only [planarDegenerateDiffMatrix, toQuadraticForm'_apply, dotProduct, mulVec,
      Fin.sum_univ_two, of_apply]
    norm_num
    ring
  rw [h1, h2]
  exact ⟨sq_nonneg _, sq_nonneg _⟩

private lemma neg_single_one_eq_single_neg_one {m : ℕ} (k : Fin m) :
    -EuclideanSpace.single k (1 : ℝ) = EuclideanSpace.single k (-1 : ℝ) := by
  ext i
  by_cases hik : i = k <;> simp [hik]

private lemma ficheraVector_planarHeatMatrix_zero
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ficheraVector planarHeatMatrix b x 0 = b x 0 := by
  change ficheraVector (fun _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0) b x 0 =
    b x 0
  exact ficheraVector_const_left _ b x 0

/-- Forward heat operator benchmark on `EuclideanSpace ℝ (Fin 2)`:
* an initial-face point (`n x = e₀`) belongs to `ficheraSigma2` (`H = -1 < 0`);
* a terminal-face point (`n x = -e₀`) belongs to `ficheraSigma1` (`H = +1 > 0`);
* lateral-wall points (`n x = e₁` or `n x = -e₁`) belong to `ficheraSigma3` (`⟨A n, n⟩ = 1 ≠ 0`). -/
theorem planarForwardHeat_fichera_classification
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {xInit xTop xLeft xRight : EuclideanSpace ℝ (Fin 2)}
    (hInit : xInit ∈ S) (hnInit : n xInit = EuclideanSpace.single 0 1)
    (hTop : xTop ∈ S) (hnTop : n xTop = -EuclideanSpace.single 0 1)
    (hLeft : xLeft ∈ S) (hnLeft : n xLeft = EuclideanSpace.single 1 1)
    (hRight : xRight ∈ S) (hnRight : n xRight = -EuclideanSpace.single 1 1) :
    xInit ∈ ficheraSigma2 planarHeatMatrix planarForwardHeatDrift S n ∧
      xTop ∈ ficheraSigma1 planarHeatMatrix planarForwardHeatDrift S n ∧
      xLeft ∈ ficheraSigma3 planarHeatMatrix S n ∧
      xRight ∈ ficheraSigma3 planarHeatMatrix S n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_ficheraSigma2_iff, hnInit, toQuadraticForm'_single_eq, ficheraFunction_single,
      ficheraVector_planarHeatMatrix_zero]
    simp [hInit, planarHeatMatrix, planarForwardHeatDrift]
  · rw [mem_ficheraSigma1_iff, hnTop, neg_single_one_eq_single_neg_one,
      toQuadraticForm'_single_eq, ficheraFunction_single, ficheraVector_planarHeatMatrix_zero]
    simp [hTop, planarHeatMatrix, planarForwardHeatDrift]
  · rw [mem_ficheraSigma3_iff, hnLeft, toQuadraticForm'_single_eq]
    simp [hLeft, planarHeatMatrix]
  · rw [mem_ficheraSigma3_iff, hnRight, neg_single_one_eq_single_neg_one,
      toQuadraticForm'_single_eq]
    simp [hRight, planarHeatMatrix]

/-- Backward heat operator benchmark on `EuclideanSpace ℝ (Fin 2)`: reversing time swaps the
initial and terminal faces between `ficheraSigma1` (`t = 0`, `n x = e₀`, `H = +1 > 0`) and
`ficheraSigma2` (`t = T`, `n x = -e₀`, `H = -1 < 0`), while the lateral walls remain in
`ficheraSigma3`. -/
theorem planarBackwardHeat_fichera_classification
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {xInit xTop xLat : EuclideanSpace ℝ (Fin 2)}
    (hInit : xInit ∈ S) (hnInit : n xInit = EuclideanSpace.single 0 1)
    (hTop : xTop ∈ S) (hnTop : n xTop = -EuclideanSpace.single 0 1)
    (hLat : xLat ∈ S) (hnLat : n xLat = EuclideanSpace.single 1 1) :
    xInit ∈ ficheraSigma1 planarHeatMatrix planarBackwardHeatDrift S n ∧
      xTop ∈ ficheraSigma2 planarHeatMatrix planarBackwardHeatDrift S n ∧
      xLat ∈ ficheraSigma3 planarHeatMatrix S n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_ficheraSigma1_iff, hnInit, toQuadraticForm'_single_eq, ficheraFunction_single,
      ficheraVector_planarHeatMatrix_zero]
    simp [hInit, planarHeatMatrix, planarBackwardHeatDrift]
  · rw [mem_ficheraSigma2_iff, hnTop, neg_single_one_eq_single_neg_one,
      toQuadraticForm'_single_eq, ficheraFunction_single, ficheraVector_planarHeatMatrix_zero]
    simp [hTop, planarHeatMatrix, planarBackwardHeatDrift]
  · rw [mem_ficheraSigma3_iff, hnLat, toQuadraticForm'_single_eq]
    simp [hLat, planarHeatMatrix]

private lemma ficheraVector_planarDegenerateDiffMatrix_one
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ficheraVector planarDegenerateDiffMatrix b x 1 = b x 1 - 2 * x 1 := by
  have h10 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ planarDegenerateDiffMatrix y 1 0) =
      fun _ ↦ 0 := by
    ext y
    simp [planarDegenerateDiffMatrix]
  have h11 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ planarDegenerateDiffMatrix y 1 1) =
      fun y ↦ y 1 * y 1 := by
    ext y
    simp [planarDegenerateDiffMatrix, sq]
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [ficheraVector_def, Fin.sum_univ_two, h10, h11, (hp.fun_mul hp).fderiv]
  simp only [fderiv_const_apply, _root_.zero_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, EuclideanSpace.proj, zero_add]
  have he1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  change b x 1 - (x 1 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 +
    x 1 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) = b x 1 - 2 * x 1
  rw [he1]
  ring

/-- Characteristic degenerate-wall benchmark for `y² ∂ᵧᵧ u + μ ∂ᵧ u - ∂ₜ u` along `y = 0`
(`x 1 = 0`) with inward normal `e₁`: both `a₁₁(t, 0) = 0` and `∂ᵧ(y²)|_{y=0} = 0`, so
`ficheraFunction = μ`, placing `x` in `ficheraSigma0` (`μ = 0`), `ficheraSigma1` (`μ > 0`), or
`ficheraSigma2` (`μ < 0`). -/
theorem planarDegenerateWall_fichera_classification
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hxS : x ∈ S) (hx1 : x 1 = 0)
    (hn : n x = EuclideanSpace.single 1 1) (μ : ℝ) :
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ -EuclideanSpace.single 0 1 + μ • EuclideanSpace.single 1 1
    ficheraFunction planarDegenerateDiffMatrix b x (n x) = μ ∧
      (μ = 0 → x ∈ ficheraSigma0 planarDegenerateDiffMatrix b S n) ∧
      (0 < μ → x ∈ ficheraSigma1 planarDegenerateDiffMatrix b S n) ∧
      (μ < 0 → x ∈ ficheraSigma2 planarDegenerateDiffMatrix b S n) := by
  intro b
  have hQ : (planarDegenerateDiffMatrix x).toQuadraticForm' (n x) = 0 := by
    rw [hn, toQuadraticForm'_single_eq]
    simp [planarDegenerateDiffMatrix, hx1]
  have hH : ficheraFunction planarDegenerateDiffMatrix b x (n x) = μ := by
    rw [hn, ficheraFunction_single, one_mul, ficheraVector_planarDegenerateDiffMatrix_one]
    simp [b, hx1]
  refine ⟨hH, fun h0 ↦ ?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · exact ⟨⟨hxS, hQ⟩, hH.trans h0⟩
  · exact ⟨⟨hxS, hQ⟩, hH.symm ▸ hpos⟩
  · exact ⟨⟨hxS, hQ⟩, hH.symm ▸ hneg⟩

/- Simultaneous four-set benchmark on `EuclideanSpace ℝ (Fin 2)`: for the single degenerate
parabolic operator `y² ∂ᵧᵧ u - ∂ₜ u` (`planarDegenerateDiffMatrix`, `planarForwardHeatDrift`), the
four open sides of the unit space-time square `(0, 1) × (0, 1)` with inward unit normals inhabit
all four Fichera boundary sets `ficheraSigma0`, `ficheraSigma1`, `ficheraSigma2`, and
`ficheraSigma3` simultaneously. -/
private theorem exists_planarDegenerateSquare_fichera_witnesses :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)),
      x₀ ∈ ficheraSigma0 planarDegenerateDiffMatrix planarForwardHeatDrift S n ∧
      x₁ ∈ ficheraSigma1 planarDegenerateDiffMatrix planarForwardHeatDrift S n ∧
      x₂ ∈ ficheraSigma2 planarDegenerateDiffMatrix planarForwardHeatDrift S n ∧
      x₃ ∈ ficheraSigma3 planarDegenerateDiffMatrix S n := by
  let pt (t y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    t • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1
  let x₀ := pt (1 / 2) 0
  let x₁ := pt 1 (1 / 2)
  let x₂ := pt 0 (1 / 2)
  let x₃ := pt (1 / 2) 1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁, x₂, x₃}
  let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if x 1 = 0 then EuclideanSpace.single 1 1
    else if x 1 = 1 then -EuclideanSpace.single 1 1
    else if x 0 = 0 then EuclideanSpace.single 0 1
    else -EuclideanSpace.single 0 1
  have hfv0 (x : EuclideanSpace ℝ (Fin 2)) :
      ficheraVector planarDegenerateDiffMatrix planarForwardHeatDrift x 0 = -1 := by
    have h00 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ planarDegenerateDiffMatrix y 0 0) =
        fun _ ↦ 0 := by ext y; simp [planarDegenerateDiffMatrix]
    have h01 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ planarDegenerateDiffMatrix y 0 1) =
        fun _ ↦ 0 := by ext y; simp [planarDegenerateDiffMatrix]
    rw [ficheraVector_def, Fin.sum_univ_two, h00, h01]
    simp [planarForwardHeatDrift]
  refine ⟨S, n, x₀, x₁, x₂, x₃, ?_, ?_, ?_, ?_⟩
  · have hx₀S : x₀ ∈ S := Or.inl rfl
    have hx₀1 : x₀ 1 = 0 := by simp [x₀, pt]
    have hn₀ : n x₀ = EuclideanSpace.single 1 1 := by simp [n, hx₀1]
    have hwall := (planarDegenerateWall_fichera_classification hx₀S hx₀1 hn₀ 0).2.1 rfl
    have hb0 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        -EuclideanSpace.single 0 (1 : ℝ) + (0 : ℝ) • EuclideanSpace.single 1 1) =
        planarForwardHeatDrift := by
      ext y i
      simp [planarForwardHeatDrift]
    rwa [hb0] at hwall
  · have hx₁S : x₁ ∈ S := Or.inr (Or.inl rfl)
    have hn₁ : n x₁ = -EuclideanSpace.single 0 1 := by
      simp [n, x₁, pt]
    rw [mem_ficheraSigma1_iff, hn₁, neg_single_one_eq_single_neg_one,
      toQuadraticForm'_single_eq, ficheraFunction_single]
    simp [hx₁S, planarDegenerateDiffMatrix, hfv0]
  · have hx₂S : x₂ ∈ S := Or.inr (Or.inr (Or.inl rfl))
    have hn₂ : n x₂ = EuclideanSpace.single 0 1 := by
      simp [n, x₂, pt]
    rw [mem_ficheraSigma2_iff, hn₂, toQuadraticForm'_single_eq, ficheraFunction_single]
    simp [hx₂S, planarDegenerateDiffMatrix, hfv0]
  · have hx₃S : x₃ ∈ S := Or.inr (Or.inr (Or.inr rfl))
    have hx₃1 : x₃ 1 = 1 := by simp [x₃, pt]
    have hn₃ : n x₃ = -EuclideanSpace.single 1 1 := by
      simp [n, x₃, pt]
    rw [mem_ficheraSigma3_iff, hn₃, neg_single_one_eq_single_neg_one, toQuadraticForm'_single_eq]
    simp [hx₃S, planarDegenerateDiffMatrix, hx₃1]

end PlanarBenchmarks

end PaperLib.DegenerateParabolic
