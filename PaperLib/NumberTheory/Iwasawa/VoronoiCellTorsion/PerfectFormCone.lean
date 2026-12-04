module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Definite Matrix Cone, Voronoi Minimal Vectors, and Minkowski Stabilizer Bounds

Following G. Voronoi (*J. Reine Angew. Math.* **133** (1908), 97–178) and A. Ash (*Invent. Math.*
**42** (1977), 107–149, §1), together with H. Minkowski (*J. Reine Angew. Math.* **101** (1887),
196–202), this module formalizes the concrete positive-definite symmetric matrix cone over
`Matrix (Fin N) (Fin N) ℝ` (`2 ≤ N`):

1. **Quadratic Evaluation and Cone Closure**: `quadEval`, `intQuadEval`, `intCongruence`,
   `vecOuter`, `(Q * vecOuter x).trace = intQuadEval Q x`, and $\mathrm{GL}_N(\mathbb{Z})$ action.
2. **Coercivity and Minimal-Vector Attainment**: `coord_sq_le_inv_mul_quadEval`,
   `finite_sublevel_intQuadEval`, `arithMin`, `minimalVecs`, `IsMinimalVec`, and `MarkedForm`.
3. **Hermite Constant Bound**: `spectralSqrt`, `arithMin_le_dim_mul_det_rpow`, `hermiteRatio`,
   `hermiteConst`, and `arithMin_le_hermiteConst_mul`.
4. **Voronoi Perfect Forms**: `IsPerfectForm`, `isPerfectForm_hexForm`, `arithMin_fccCartan`, and
   `not_isPerfectForm_anisoDiag`.
5. **Finite Stabilizers and Minkowski Torsion**: `finite_intStabilizer`,
   `eq_one_of_modPrimeMat_eq_one`, `natCard_intStabilizer_le_pow`, `minkowskiExp`,
   and `minkowskiBound`.
6. **Singular and Indefinite Counterexamples**: `arithMin_zero_singQuadForm`
   and `not_bddBelow_indefForm`.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone

open Finset Matrix MeasureTheory Module Submodule
open scoped ComplexOrder

/-! ### 1. Real and Integral Quadratic Evaluation, Trace Duality, and Unimodular Congruence -/

/-- Real quadratic form evaluation $v^{\mathsf{T}} Q v = v \cdot (Q v)$ on `Fin N → ℝ`. -/
@[expose]
def quadEval {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : ℝ :=
  v ⬝ᵥ (Q *ᵥ v)

/-- Integral lattice quadratic evaluation $x^{\mathsf{T}} Q x$ on `Fin N → ℤ`. -/
@[expose]
def intQuadEval {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℤ) : ℝ :=
  quadEval Q (fun i ↦ (x i : ℝ))

/-- Congruence action $(g_{\mathbb{R}})^{\mathsf{T}} Q g_{\mathbb{R}}$ of an integer matrix
$g \in M_N(\mathbb{Z})$ on a real matrix $Q \in M_N(\mathbb{R})$. -/
@[expose]
def intCongruence {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (g : Matrix (Fin N) (Fin N) ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  (g.map Int.cast)ᵀ * Q * (g.map Int.cast)

/-- Rank-one symmetric outer-product matrix $x x^{\mathsf{T}} \in M_N(\mathbb{R})$ of an integer
vector $x \in \mathbb{Z}^N$, generating the rays of Voronoi's minimal-vector cone. -/
@[expose]
def vecOuter {N : ℕ} (x : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (x i : ℝ) * (x j : ℝ)

@[scoped simp]
theorem quadEval_zero {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    quadEval Q 0 = 0 := by
  simp [quadEval]

@[scoped simp]
theorem quadEval_neg {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    quadEval Q (-v) = quadEval Q v := by
  rw [quadEval, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, quadEval]

theorem quadEval_smul {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (v : Fin N → ℝ) :
    quadEval Q (t • v) = t ^ 2 * quadEval Q v := by
  rw [quadEval, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, quadEval]

theorem quadEval_linComb {N : ℕ} (Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ) (a b : ℝ) (v : Fin N → ℝ) :
    quadEval (a • Q₁ + b • Q₂) v = a * quadEval Q₁ v + b * quadEval Q₂ v := by
  simp [quadEval, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Convex-cone closure of `Matrix.PosDef` under strictly positive linear combinations. -/
theorem posDef_linComb {N : ℕ} {Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a • Q₁ + b • Q₂).PosDef :=
  (h₁.smul ha).add (h₂.smul hb)

@[scoped simp]
theorem intQuadEval_zero {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    intQuadEval Q 0 = 0 := by
  have h0 : (fun _ : Fin N ↦ ((0 : ℤ) : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
  change quadEval Q (fun _ : Fin N ↦ ((0 : ℤ) : ℝ)) = 0
  rw [h0, quadEval_zero]

@[scoped simp]
theorem intQuadEval_neg {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℤ) :
    intQuadEval Q (-x) = intQuadEval Q x := by
  have hcast : (fun i : Fin N ↦ ((-x) i : ℝ)) = -fun i : Fin N ↦ (x i : ℝ) :=
    funext fun _ ↦ Int.cast_neg _
  rw [intQuadEval, hcast, quadEval_neg, intQuadEval]

theorem intQuadEval_zsmul {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (k : ℤ) (x : Fin N → ℤ) :
    intQuadEval Q (k • x) = (k : ℝ) ^ 2 * intQuadEval Q x := by
  have hcast : (fun i : Fin N ↦ ((k • x) i : ℝ)) = (k : ℝ) • fun i : Fin N ↦ (x i : ℝ) :=
    funext fun _ ↦ by simp
  rw [intQuadEval, hcast, quadEval_smul, intQuadEval]

@[scoped simp]
theorem intQuadEval_single_one {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    intQuadEval Q (Pi.single j (1 : ℤ)) = Q j j := by
  have hcast : (fun i : Fin N ↦ ((Pi.single j (1 : ℤ) : Fin N → ℤ) i : ℝ)) =
      (Pi.single j (1 : ℝ) : Fin N → ℝ) := by
    ext i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Pi.single_eq_of_ne hij]
  rw [intQuadEval, quadEval, hcast, mulVec_single_one, single_dotProduct, one_mul, col_apply]

theorem quadEval_pos_of_posDef {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    {v : Fin N → ℝ} (hv : v ≠ 0) : 0 < quadEval Q v := by
  simpa [quadEval] using hQ.dotProduct_mulVec_pos hv

theorem intQuadEval_pos_of_posDef {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    {x : Fin N → ℤ} (hx : x ≠ 0) : 0 < intQuadEval Q x :=
  quadEval_pos_of_posDef hQ fun hcast ↦
    hx (funext fun i ↦ Int.cast_eq_zero.mp (congrFun hcast i))

theorem vecOuter_isSymm {N : ℕ} (x : Fin N → ℤ) : (vecOuter x).IsSymm :=
  Matrix.ext fun _ _ ↦ by simp [vecOuter, mul_comm]

theorem vecOuter_posSemidef {N : ℕ} (x : Fin N → ℤ) : (vecOuter x).PosSemidef := by
  have heq : vecOuter x = vecMulVec (fun i ↦ (x i : ℝ)) (star fun i ↦ (x i : ℝ)) :=
    Matrix.ext fun _ _ ↦ by simp [vecOuter, vecMulVec_apply]
  exact heq ▸ posSemidef_vecMulVec_self_star (fun i ↦ (x i : ℝ))

/-- Voronoi trace duality: pairing `Q` against the rank-one outer matrix `vecOuter x` via matrix
trace recovers `intQuadEval Q x`. -/
theorem trace_mul_vecOuter {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℤ) :
    (Q * vecOuter x).trace = intQuadEval Q x := by
  rw [Matrix.trace]
  simp only [diag_apply, Matrix.mul_apply, vecOuter, of_apply, intQuadEval, quadEval, dotProduct,
    mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

@[scoped simp]
theorem intCongruence_one {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    intCongruence Q 1 = Q := by
  have hone : ((1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by simp
  simp [intCongruence, hone]

theorem intCongruence_mul {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (g₁ g₂ : Matrix (Fin N) (Fin N) ℤ) :
    intCongruence (intCongruence Q g₁) g₂ = intCongruence Q (g₁ * g₂) := by
  have hmap : ((g₁ * g₂).map (Int.cast : ℤ → ℝ)) = (g₁.map Int.cast) * (g₂.map Int.cast) := by
    simpa using (Int.castRingHom ℝ).mapMatrix.map_mul g₁ g₂
  rw [intCongruence, intCongruence, intCongruence, hmap, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Equivariance of `intQuadEval` under integer matrix congruence:
`intQuadEval (intCongruence Q g) x = intQuadEval Q (g *ᵥ x)`. -/
theorem intQuadEval_intCongruence {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (g : Matrix (Fin N) (Fin N) ℤ) (x : Fin N → ℤ) :
    intQuadEval (intCongruence Q g) x = intQuadEval Q (g *ᵥ x) := by
  have hgx : (fun i : Fin N ↦ ((g *ᵥ x) i : ℝ)) =
      (g.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (x j : ℝ)) :=
    funext fun _ ↦ by simp [mulVec, dotProduct]
  rw [intQuadEval, intQuadEval, hgx, quadEval, quadEval, intCongruence, Matrix.mul_assoc,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem det_map_intCast_real {N : ℕ} (g : Matrix (Fin N) (Fin N) ℤ) :
    (g.map (Int.cast : ℤ → ℝ)).det = (g.det : ℝ) := by
  have hmap : g.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix g := Matrix.ext fun _ _ ↦ rfl
  rw [hmap, ← RingHom.map_det]
  rfl

theorem det_intCongruence {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (g : Matrix (Fin N) (Fin N) ℤ) :
    (intCongruence Q g).det = (g.det : ℝ) ^ 2 * Q.det := by
  rw [intCongruence, det_mul, det_mul, det_transpose, det_map_intCast_real]
  ring

theorem det_intCongruence_of_isUnit {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    {g : Matrix (Fin N) (Fin N) ℤ} (hg : IsUnit g.det) :
    (intCongruence Q g).det = Q.det := by
  rw [det_intCongruence]
  rcases Int.isUnit_iff.mp hg with h1 | hm1
  · norm_num [h1]
  · norm_num [hm1]

theorem posDef_intCongruence_unit {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    {g : Matrix (Fin N) (Fin N) ℤ} (hg : IsUnit g.det) :
    (intCongruence Q g).PosDef := by
  have hdet : (g.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [det_map_intCast_real]
    exact_mod_cast hg.ne_zero
  have hinj : Function.Injective (g.map (Int.cast : ℤ → ℝ)).mulVec :=
    mulVec_injective_of_det_ne_zero hdet
  simpa [intCongruence, conjTranspose_eq_transpose_of_trivial] using
    hQ.conjTranspose_mul_mul_same hinj

/-! ### 2. Coercivity, Finite Sublevel Sets, and Attainment of Voronoi's Arithmetic Minimum -/

/-- Inverse-matrix Cauchy–Schwarz coordinate coercivity: for every positive-definite real matrix
$Q \in M_N(\mathbb{R})$, vector $v \in \mathbb{R}^N$, and coordinate $j$,
$v_j^2 \le (Q^{-1})_{j, j} \, v^{\mathsf{T}} Q v$. -/
theorem coord_sq_le_inv_mul_quadEval {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    (v : Fin N → ℝ) (j : Fin N) :
    v j ^ 2 ≤ Q⁻¹ j j * quadEval Q v := by
  have hQinv : Q⁻¹.PosDef := hQ.inv
  have hdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hcs := hQinv.star_dotProduct_mulVec_mul_le (Pi.single j (1 : ℝ)) (Q *ᵥ v)
  have hleft : star (Pi.single j (1 : ℝ)) ⬝ᵥ (Q⁻¹ *ᵥ (Q *ᵥ v)) = v j := by
    rw [mulVec_mulVec, nonsing_inv_mul Q hdet, one_mulVec, star_trivial, single_dotProduct, one_mul]
  have hdiag : star (Pi.single j (1 : ℝ)) ⬝ᵥ (Q⁻¹ *ᵥ Pi.single j (1 : ℝ)) = Q⁻¹ j j := by
    rw [star_trivial, mulVec_single_one, single_dotProduct, one_mul, col_apply]
  have hquad : star (Q *ᵥ v) ⬝ᵥ (Q⁻¹ *ᵥ (Q *ᵥ v)) = quadEval Q v := by
    rw [mulVec_mulVec, nonsing_inv_mul Q hdet, one_mulVec, star_trivial,
      dotProduct_comm, quadEval]
  rw [hleft, hdiag, hquad, star_trivial, ← sq] at hcs
  exact hcs

/-- Every sublevel set $\{x \in \mathbb{Z}^N \mid x^{\mathsf{T}} Q x \le B\}$ of a positive-definite
real matrix $Q$ is finite. -/
theorem finite_sublevel_intQuadEval {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    (B : ℝ) :
    {x : Fin N → ℤ | intQuadEval Q x ≤ B}.Finite := by
  let M : ℤ := ⌈Real.sqrt ((∑ j : Fin N, Q⁻¹ j j) * max 0 B)⌉
  refine (Set.Finite.pi fun _ : Fin N ↦ Set.finite_Icc (-M) M).subset ?_
  intro x hx j
  simp only [Set.mem_univ, Set.mem_Icc, forall_const]
  have hnn_diag : 0 ≤ Q⁻¹ j j := (hQ.inv.diag_pos (i := j)).le
  have hle_sum : Q⁻¹ j j ≤ ∑ i : Fin N, Q⁻¹ i i :=
    Finset.single_le_sum (fun i _ ↦ (hQ.inv.diag_pos (i := i)).le) (Finset.mem_univ j)
  have hsq : (x j : ℝ) ^ 2 ≤ (∑ i : Fin N, Q⁻¹ i i) * max 0 B := by
    calc (x j : ℝ) ^ 2
        ≤ Q⁻¹ j j * intQuadEval Q x :=
          coord_sq_le_inv_mul_quadEval hQ (fun i ↦ (x i : ℝ)) j
      _ ≤ Q⁻¹ j j * max 0 B :=
          mul_le_mul_of_nonneg_left (hx.trans (le_max_right 0 B)) hnn_diag
      _ ≤ (∑ i : Fin N, Q⁻¹ i i) * max 0 B :=
          mul_le_mul_of_nonneg_right hle_sum (le_max_left 0 B)
  have habs_le : |(x j : ℝ)| ≤ (M : ℝ) := by
    calc |(x j : ℝ)|
        = Real.sqrt ((x j : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs (x j : ℝ)).symm
      _ ≤ Real.sqrt ((∑ i : Fin N, Q⁻¹ i i) * max 0 B) := Real.sqrt_le_sqrt hsq
      _ ≤ (M : ℝ) := Int.le_ceil _
  have habsZ : |x j| ≤ M := by exact_mod_cast habs_le
  exact abs_le.mp habsZ

/-- Set of quadratic values attained by nonzero integer vectors $0 \ne x \in \mathbb{Z}^N$. -/
@[expose]
def nonzeroVals {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : Set ℝ :=
  {r : ℝ | ∃ x : Fin N → ℤ, x ≠ 0 ∧ intQuadEval Q x = r}

/-- Voronoi's arithmetic minimum $\mu(Q) = \inf_{0 \ne x \in \mathbb{Z}^N} x^{\mathsf{T}} Q x$. -/
@[expose]
noncomputable def arithMin {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  sInf (nonzeroVals Q)

/-- Finite set $S(Q) = \{x \in \mathbb{Z}^N \setminus \{0\} \mid Q(x) = \mu(Q)\}$ of Voronoi
minimal vectors of $Q$. -/
@[expose]
def minimalVecs {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : Set (Fin N → ℤ) :=
  {x : Fin N → ℤ | x ≠ 0 ∧ intQuadEval Q x = arithMin Q}

/-- Predicate stating that $x \in \mathbb{Z}^N$ is a Voronoi minimal vector of $Q$. -/
@[expose]
def IsMinimalVec {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℤ) : Prop :=
  x ∈ minimalVecs Q

/-- Pure-data carrier pairing a real matrix $Q \in M_N(\mathbb{R})$ with a marked integer lattice
vector $x \in \mathbb{Z}^N$. -/
structure MarkedForm (N : ℕ) where
  /-- Underlying $N \times N$ real matrix of the quadratic form. -/
  gramMat : Matrix (Fin N) (Fin N) ℝ
  /-- Marked integer lattice vector in $\mathbb{Z}^N$. -/
  markVec : Fin N → ℤ

@[scoped ext]
theorem MarkedForm.ext {N : ℕ} {M₁ M₂ : MarkedForm N}
    (hQ : M₁.gramMat = M₂.gramMat) (hx : M₁.markVec = M₂.markVec) : M₁ = M₂ := by
  cases M₁
  cases M₂
  congr

/-- Predicate asserting that `M : MarkedForm N` carries a positive-definite matrix and a minimal
integer vector of that matrix. -/
@[expose]
def IsMarkedMin {N : ℕ} (M : MarkedForm N) : Prop :=
  M.gramMat.PosDef ∧ IsMinimalVec M.gramMat M.markVec

@[scoped simp]
theorem isMinimalVec_iff {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℤ) :
    IsMinimalVec Q x ↔ x ≠ 0 ∧ intQuadEval Q x = arithMin Q :=
  Iff.rfl

theorem bddBelow_of_posSemidef {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.PosSemidef) :
    BddBelow (nonzeroVals Q) := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, _, rfl⟩
  simpa [intQuadEval, quadEval] using hQ.dotProduct_mulVec_nonneg (fun i ↦ (x i : ℝ))

theorem arithMin_le_intQuadEval {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosSemidef)
    {x : Fin N → ℤ} (hx : x ≠ 0) :
    arithMin Q ≤ intQuadEval Q x :=
  csInf_le (bddBelow_of_posSemidef hQ) ⟨x, hx, rfl⟩

/-- Attainment and strict positivity of Voronoi's arithmetic minimum $\mu(Q) > 0$ on $\mathbb{Z}^N$
for every positive-definite $Q \in M_N(\mathbb{R})$ in rank $1 \le N$. -/
theorem arithMin_pos_and_nonempty {N : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    0 < arithMin Q ∧ (minimalVecs Q).Nonempty ∧ (minimalVecs Q).Finite := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let e₀ : Fin N → ℤ := Pi.single i₀ (1 : ℤ)
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀ i₀ = 0 := congrFun h0 i₀
    simp [e₀] at h1
  let S : Set (Fin N → ℤ) := {x : Fin N → ℤ | x ≠ 0 ∧ intQuadEval Q x ≤ intQuadEval Q e₀}
  have hS_fin : S.Finite :=
    (finite_sublevel_intQuadEval hQ (intQuadEval Q e₀)).subset fun x hx ↦ hx.2
  have hS_ne : S.Nonempty := ⟨e₀, he₀, le_rfl⟩
  obtain ⟨x₀, hx₀S, hmin⟩ :=
    Set.Finite.exists_minimalFor (f := intQuadEval Q) (s := S) hS_fin hS_ne
  have hle_all : ∀ x : Fin N → ℤ, x ≠ 0 → intQuadEval Q x₀ ≤ intQuadEval Q x := by
    intro x hx
    by_cases hxle : intQuadEval Q x ≤ intQuadEval Q e₀
    · have hxS : x ∈ S := ⟨hx, hxle⟩
      by_contra hlt
      push Not at hlt
      exact not_le_of_gt hlt (hmin hxS hlt.le)
    · push Not at hxle
      exact hx₀S.2.trans hxle.le
  have harith : arithMin Q = intQuadEval Q x₀ := by
    apply le_antisymm
    · exact arithMin_le_intQuadEval hQ.posSemidef hx₀S.1
    · refine le_csInf ⟨intQuadEval Q e₀, e₀, he₀, rfl⟩ ?_
      rintro r ⟨x, hx, rfl⟩
      exact hle_all x hx
  have hpos : 0 < arithMin Q := by
    rw [harith]
    exact intQuadEval_pos_of_posDef hQ hx₀S.1
  have hMin_fin : (minimalVecs Q).Finite :=
    (finite_sublevel_intQuadEval hQ (arithMin Q)).subset fun x hx ↦ hx.2.le
  exact ⟨hpos, ⟨x₀, hx₀S.1, harith.symm⟩, hMin_fin⟩

theorem neg_mem_minimalVecs_iff {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℤ) :
    -x ∈ minimalVecs Q ↔ x ∈ minimalVecs Q := by
  simp [minimalVecs, intQuadEval_neg]

/-- Unimodular $\mathrm{GL}_N(\mathbb{Z})$ invariance of Voronoi's arithmetic minimum $\mu(Q)$. -/
theorem arithMin_intCongruence_unit {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    {g : Matrix (Fin N) (Fin N) ℤ} (hg : IsUnit g.det) :
    arithMin (intCongruence Q g) = arithMin Q := by
  have hset : nonzeroVals (intCongruence Q g) = nonzeroVals Q := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨g *ᵥ x, fun h0 ↦ hx ?_, (intQuadEval_intCongruence Q g x).symm⟩
      simpa [mulVec_mulVec, nonsing_inv_mul g hg] using congrArg (g⁻¹ *ᵥ ·) h0
    · rintro ⟨y, hy, rfl⟩
      refine ⟨g⁻¹ *ᵥ y, fun h0 ↦ hy ?_, ?_⟩
      · simpa [mulVec_mulVec, mul_nonsing_inv g hg] using congrArg (g *ᵥ ·) h0
      · rw [intQuadEval_intCongruence, mulVec_mulVec, mul_nonsing_inv g hg, one_mulVec]
  rw [arithMin, arithMin, hset]

/-! ### 3. Spectral Square-Root Lattice and Sharp Hermite Constant Bound (`2 ≤ N`) -/

/-- Real spectral square root $S = \mathrm{diag}(\sqrt{\lambda_i})\, U^{\mathsf{T}}$ of a
positive-definite symmetric matrix $Q \in M_N(\mathbb{R})$, satisfying $S^{\mathsf{T}} S = Q$. -/
@[expose]
noncomputable def spectralSqrt {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (hQ.1.eigenvalues i)) *
    (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ

/-- Spectral factorization `(spectralSqrt hQ)ᵀ * spectralSqrt hQ = Q`. -/
theorem transpose_mul_spectralSqrt {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    (spectralSqrt hQ)ᵀ * spectralSqrt hQ = Q := by
  unfold spectralSqrt
  rw [transpose_mul, transpose_transpose, diagonal_transpose]
  have hdiag_mul :
      Matrix.diagonal (fun i ↦ Real.sqrt (hQ.1.eigenvalues i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hQ.1.eigenvalues i)) =
      Matrix.diagonal hQ.1.eigenvalues := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hQ.eigenvalues_pos i).le
  have hstar : (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ =
      star (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  calc (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hQ.1.eigenvalues i)) *
        (Matrix.diagonal (fun i ↦ Real.sqrt (hQ.1.eigenvalues i)) *
          (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ)
      = (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
          (Matrix.diagonal (fun i ↦ Real.sqrt (hQ.1.eigenvalues i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (hQ.1.eigenvalues i))) *
          (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal hQ.1.eigenvalues *
          star (hQ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
        rw [hdiag_mul, hstar]
    _ = Q := by
        symm
        simpa [Unitary.conjStarAlgAut_apply] using hQ.1.spectral_theorem

theorem sum_sq_spectralSqrt_mulVec {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    (x : Fin N → ℤ) :
    (∑ i : Fin N, ((spectralSqrt hQ) *ᵥ fun j ↦ (x j : ℝ)) i ^ 2) = intQuadEval Q x := by
  let v : Fin N → ℝ := fun j ↦ (x j : ℝ)
  have hdot : (∑ i : Fin N, ((spectralSqrt hQ) *ᵥ v) i ^ 2) =
      ((spectralSqrt hQ) *ᵥ v) ⬝ᵥ ((spectralSqrt hQ) *ᵥ v) := by
    simp [dotProduct, sq]
  have hvec : ((spectralSqrt hQ) *ᵥ v) ᵥ* spectralSqrt hQ =
      ((spectralSqrt hQ)ᵀ * spectralSqrt hQ) *ᵥ v := by
    calc ((spectralSqrt hQ) *ᵥ v) ᵥ* spectralSqrt hQ
        = ((spectralSqrt hQ) *ᵥ v) ᵥ* ((spectralSqrt hQ)ᵀ)ᵀ := by rw [transpose_transpose]
      _ = (spectralSqrt hQ)ᵀ *ᵥ ((spectralSqrt hQ) *ᵥ v) := vecMul_transpose _ _
      _ = ((spectralSqrt hQ)ᵀ * spectralSqrt hQ) *ᵥ v := mulVec_mulVec _ _ _
  have hstep : ((spectralSqrt hQ) *ᵥ v) ⬝ᵥ ((spectralSqrt hQ) *ᵥ v) =
      v ⬝ᵥ (((spectralSqrt hQ)ᵀ * spectralSqrt hQ) *ᵥ v) := by
    rw [dotProduct_mulVec, hvec, dotProduct_comm]
  rw [hdot, hstep, transpose_mul_spectralSqrt hQ]
  rfl

theorem abs_det_spectralSqrt {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    |(spectralSqrt hQ).det| = Real.sqrt Q.det := by
  have hsq : |(spectralSqrt hQ).det| ^ 2 = Q.det := by
    calc |(spectralSqrt hQ).det| ^ 2
        = (spectralSqrt hQ).det * (spectralSqrt hQ).det := by rw [sq_abs, sq]
      _ = (spectralSqrt hQ)ᵀ.det * (spectralSqrt hQ).det := by rw [det_transpose]
      _ = ((spectralSqrt hQ)ᵀ * spectralSqrt hQ).det := (det_mul _ _).symm
      _ = Q.det := by rw [transpose_mul_spectralSqrt hQ]
  rw [← hsq, Real.sqrt_sq (abs_nonneg _)]

/-- **Minkowski's Quadratic-Form Bound** (`1 ≤ N`): for every positive-definite real matrix
$Q \in M_N(\mathbb{R})$ in rank $1 \le N$, Minkowski's convex-body theorem yields
$\mu(Q) \le N (\det Q)^{1/N}$. -/
theorem arithMin_le_dim_mul_det_rpow {N : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    arithMin Q ≤ (N : ℝ) * Q.det ^ ((1 : ℝ) / N) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let S := spectralSqrt hQ
  have hS_det : S.det ≠ 0 := by
    intro h0
    have habs := abs_det_spectralSqrt hQ
    rw [h0, abs_zero] at habs
    linarith [Real.sqrt_pos.mpr hQ.det_pos]
  have hli : LinearIndependent ℝ S.col := linearIndependent_cols_of_det_ne_zero hS_det
  let b : Module.Basis (Fin N) ℝ (Fin N → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_apply : ∀ j : Fin N, b j = S.col j := fun j ↦ by simp [b]
  let L : Submodule ℤ (Fin N → ℝ) := Submodule.span ℤ (Set.range b)
  have : Countable L.toAddSubgroup := by
    let phi : (Fin N → ℤ) → L.toAddSubgroup := fun z ↦
      ⟨∑ j : Fin N, z j • b j,
        Submodule.sum_mem L fun j _ ↦ L.smul_mem (z j) (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hsurj : Function.Surjective phi := by
      rintro ⟨y, hy⟩
      have hyL : y ∈ L := hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hyL
      obtain ⟨z, rfl⟩ := hyL
      exact ⟨z, rfl⟩
    exact hsurj.countable
  let F := ZSpan.fundamentalDomain b
  have hfund : IsAddFundamentalDomain L.toAddSubgroup F volume :=
    ZSpan.isAddFundamentalDomain' b volume
  let R : ℝ := Q.det ^ ((1 : ℝ) / (2 * (N : ℝ)))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hQ.det_pos _
  let C : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-R) R
  have hC_symm : ∀ v ∈ C, -v ∈ C := by
    intro v hv i _
    have hvi := hv i (Set.mem_univ i)
    simp only [Set.mem_Icc, Pi.neg_apply] at hvi ⊢
    exact ⟨by linarith [hvi.2], by linarith [hvi.1]⟩
  have hC_conv : Convex ℝ C := convex_pi fun _ _ ↦ convex_Icc (-R) R
  have hC_cpt : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hb_det : |(Matrix.of b).det| = Real.sqrt Q.det := by
    have hmat : Matrix.of b = Sᵀ := by
      ext j i
      simp [hb_apply, col_apply, transpose_apply]
    rw [hmat, det_transpose, abs_det_spectralSqrt hQ]
  have hvol_le : volume F * 2 ^ Module.finrank ℝ (Fin N → ℝ) ≤ volume C := by
    rw [ZSpan.volume_fundamentalDomain b, hb_det, Module.finrank_fin_fun]
    have h2R : R - -R = 2 * R := by ring
    have hvolC : volume C = ENNReal.ofReal ((2 * R) ^ N) := by
      rw [volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, h2R]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by positivity)]
    rw [hvolC]
    have hpow2 : (2 : ENNReal) ^ N = ENNReal.ofReal ((2 : ℝ) ^ N) := by
      rw [ENNReal.ofReal_pow zero_le_two]
      simp
    rw [hpow2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hRN : R ^ N = Real.sqrt Q.det := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R N, ← Real.rpow_mul hQ.det_pos.le]
      congr 1
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
    rw [mul_pow, hRN, mul_comm]
  obtain ⟨v, hv0, hvC⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      hfund hC_symm hC_conv hC_cpt hvol_le
  have hvL : (v : Fin N → ℝ) ∈ L := v.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hvL
  obtain ⟨z, hz⟩ := hvL
  have hzv : S *ᵥ (fun j ↦ (z j : ℝ)) = (v : Fin N → ℝ) := by
    rw [← hz]
    ext i
    simp [hb_apply, mulVec, dotProduct, mul_comm]
  have hz0 : z ≠ 0 := by
    intro h0
    have h0cast : (fun j : Fin N ↦ ((0 : Fin N → ℤ) j : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
    have hv_zero : (v : Fin N → ℝ) = 0 := by
      rw [← hzv, h0, h0cast, mulVec_zero]
    exact hv0 (Subtype.ext hv_zero)
  have hquad_le : intQuadEval Q z ≤ (N : ℝ) * R ^ 2 := by
    rw [← sum_sq_spectralSqrt_mulVec hQ z]
    calc (∑ i : Fin N, (S *ᵥ fun j ↦ (z j : ℝ)) i ^ 2)
        ≤ ∑ _ : Fin N, R ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hzv]
          have hvi := hvC i (Set.mem_univ i)
          exact sq_le_sq.mpr (by rwa [abs_of_pos hR_pos, abs_le])
      _ = (N : ℝ) * R ^ 2 := by simp
  have hRsq : R ^ 2 = Q.det ^ ((1 : ℝ) / N) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hQ.det_pos.le]
    push_cast
    congr 1
    have hNne : (N : ℝ) ≠ 0 := by positivity
    field_simp [hNne]
  exact (arithMin_le_intQuadEval hQ.posSemidef hz0).trans (hquad_le.trans_eq (by rw [hRsq]))

/-- Scale- and congruence-invariant Hermite ratio $\mu(Q) / (\det Q)^{1/N}$ on $M_N(\mathbb{R})$. -/
@[expose]
noncomputable def hermiteRatio {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  arithMin Q / Q.det ^ ((1 : ℝ) / N)

/-- Hermite's constant $\gamma_N = \sup_{Q > 0} \mu(Q) / (\det Q)^{1/N}$ across the cone of
positive-definite real symmetric matrices (`2 ≤ N`, equal to `1` for `N < 2`). -/
@[expose]
noncomputable def hermiteConst (N : ℕ) : ℝ :=
  if 2 ≤ N then
    sSup {r : ℝ | ∃ Q : Matrix (Fin N) (Fin N) ℝ, Q.PosDef ∧ hermiteRatio Q = r}
  else 1

theorem hermiteRatio_congruence {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    {g : Matrix (Fin N) (Fin N) ℤ} (hg : IsUnit g.det) :
    hermiteRatio (intCongruence Q g) = hermiteRatio Q := by
  rw [hermiteRatio, hermiteRatio, arithMin_intCongruence_unit Q hg,
    det_intCongruence_of_isUnit Q hg]

theorem hermiteRatio_le_dim {N : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    hermiteRatio Q ≤ (N : ℝ) := by
  rw [hermiteRatio, div_le_iff₀ (Real.rpow_pos_of_pos hQ.det_pos _)]
  exact arithMin_le_dim_mul_det_rpow hN hQ

private theorem arithMin_one_eq_one {N : ℕ} (hN : 1 ≤ N) :
    arithMin (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let e₀ : Fin N → ℤ := Pi.single i₀ (1 : ℤ)
  have he0 : e₀ ≠ 0 := by
    intro h
    have h0 := congrFun h i₀
    simp [e₀] at h0
  apply le_antisymm
  · have hval : intQuadEval (1 : Matrix (Fin N) (Fin N) ℝ) e₀ = 1 := by
      simp [e₀]
    simpa [hval] using arithMin_le_intQuadEval PosDef.one.posSemidef he0
  · refine le_csInf ⟨1, e₀, he0, by simp [e₀]⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have h1 : (1 : ℝ) ≤ (x j : ℝ) ^ 2 := by
      have hz : 1 ≤ x j ^ 2 := by nlinarith [Int.one_le_abs hj, sq_abs (x j)]
      exact_mod_cast hz
    have hsum : intQuadEval (1 : Matrix (Fin N) (Fin N) ℝ) x = ∑ i : Fin N, (x i : ℝ) ^ 2 := by
      simp [intQuadEval, quadEval, dotProduct, sq]
    rw [hsum]
    exact h1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ j))

theorem hermiteConst_bounds {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ hermiteConst N ∧ hermiteConst N ≤ (N : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  let S := {r : ℝ | ∃ Q : Matrix (Fin N) (Fin N) ℝ, Q.PosDef ∧ hermiteRatio Q = r}
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨1, PosDef.one, ?_⟩
    rw [hermiteRatio, arithMin_one_eq_one hN1, det_one, Real.one_rpow, div_one]
  have hbdd : BddAbove S := by
    refine ⟨N, ?_⟩
    rintro r ⟨Q, hQ, rfl⟩
    exact hermiteRatio_le_dim hN1 hQ
  have heq : hermiteConst N = sSup S := by simp [hermiteConst, hN, S]
  rw [heq]
  exact ⟨le_csSup hbdd h1S, csSup_le ⟨1, h1S⟩ fun r ⟨Q, hQ, hr⟩ ↦ hr ▸ hermiteRatio_le_dim hN1 hQ⟩

/-- **Voronoi–Hermite Minimal-Vector Inequality** (`2 ≤ N`): for every positive-definite symmetric
matrix $Q \in M_N(\mathbb{R})$ with $2 \le N$, $\mu(Q) \le \gamma_N (\det Q)^{1/N}$. -/
theorem arithMin_le_hermiteConst_mul {N : ℕ} (hN : 2 ≤ N)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    arithMin Q ≤ hermiteConst N * Q.det ^ ((1 : ℝ) / N) := by
  have hN1 : 1 ≤ N := by omega
  have hpos : 0 < Q.det ^ ((1 : ℝ) / N) := Real.rpow_pos_of_pos hQ.det_pos _
  rw [← div_le_iff₀ hpos]
  change hermiteRatio Q ≤ hermiteConst N
  let S := {r : ℝ | ∃ M : Matrix (Fin N) (Fin N) ℝ, M.PosDef ∧ hermiteRatio M = r}
  have heq : hermiteConst N = sSup S := by simp [hermiteConst, hN, S]
  rw [heq]
  refine le_csSup ⟨N, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro r ⟨M, hM, rfl⟩
  exact hermiteRatio_le_dim hN1 hM

/-- Every marked-minimal form `(Q, x)` in rank `2 ≤ N` has positive integral evaluation bounded
above by Voronoi–Hermite scaling `γ_N (det Q)^(1 / N)`. -/
theorem markedMin_pos_and_le {N : ℕ} (hN : 2 ≤ N) {M : MarkedForm N} (hM : IsMarkedMin M) :
    0 < intQuadEval M.gramMat M.markVec ∧
      intQuadEval M.gramMat M.markVec ≤ hermiteConst N * M.gramMat.det ^ ((1 : ℝ) / N) := by
  obtain ⟨hx_ne, hx_eq⟩ := (isMinimalVec_iff M.gramMat M.markVec).mp hM.2
  exact ⟨intQuadEval_pos_of_posDef hM.1 hx_ne,
    hx_eq.trans_le (arithMin_le_hermiteConst_mul hN hM.1)⟩

/-! ### 4. Voronoi Perfect Forms and Concrete Rank-2 / Rank-3 Ground Realizations -/

/-- A real matrix $Q \in M_N(\mathbb{R})$ is a **Voronoi perfect form** (Voronoi 1908, §1 and Ash
1977, §1) if it is positive definite and the rank-one evaluations on `minimalVecs Q` separate all
symmetric matrices: every symmetric $H$ vanishing on `minimalVecs Q` is zero. -/
@[expose]
def IsPerfectForm {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Q.PosDef ∧
    ∀ H : Matrix (Fin N) (Fin N) ℝ, H.IsSymm →
      (∀ x ∈ minimalVecs Q, intQuadEval H x = 0) → H = 0

/-- Rank-$2$ hexagonal $A_2$ positive-definite Gram matrix `![![2, 1], ![1, 2]]`
of determinant $3$ and arithmetic minimum $2$. -/
@[expose]
def hexForm : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2, 1], ![1, 2]]

/-- Rank-$2$ anisotropic diagonal positive-definite matrix `![![1, 0], ![0, 2]]`
of determinant $2$ and arithmetic minimum $1$. -/
@[expose]
def anisoDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 0], ![0, 2]]

/-- Rank-$3$ face-centered cubic $A_3$ Cartan Gram matrix of determinant $4$ and minimum $2$. -/
@[expose]
def fccCartan : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]

/-- Closed rank-$2$ ground producer #1 for `MarkedForm`. -/
@[expose]
def hexMarkedForm : MarkedForm 2 where
  gramMat := hexForm
  markVec := ![1, 0]

/-- Closed rank-$3$ ground producer #2 for `MarkedForm`. -/
@[expose]
def fccMarkedForm : MarkedForm 3 where
  gramMat := fccCartan
  markVec := ![1, 0, 0]

@[scoped simp]
theorem hexForm_det : hexForm.det = 3 := by
  rw [Matrix.det_fin_two]
  norm_num [hexForm]

@[scoped simp]
theorem fccCartan_det : fccCartan.det = 4 := by
  rw [Matrix.det_fin_three]
  norm_num [fccCartan]

theorem intQuadEval_hexForm_eq (x : Fin 2 → ℤ) :
    intQuadEval hexForm x =
      (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + ((x 0 : ℝ) + (x 1 : ℝ)) ^ 2 := by
  simp only [intQuadEval, quadEval, hexForm, mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, cons_val_zero, cons_val_one]
  ring

theorem posDef_hexForm : hexForm.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← Matrix.ext_iff]
    intro i j
    rw [transpose_apply]
    revert i j
    simp [Fin.forall_fin_two, hexForm]
  · have hsum : star v ⬝ᵥ (hexForm *ᵥ v) =
        v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by
      simp only [star_trivial, hexForm, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, cons_val_zero, cons_val_one]
      ring
    rw [hsum]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv ((funext_iff.trans Fin.forall_fin_two).mpr ⟨hv0, hv1⟩)
      nlinarith [sq_pos_of_ne_zero hv1, sq_nonneg (v 0 + v 1)]
    · nlinarith [sq_pos_of_ne_zero hv0, sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]

theorem arithMin_hexForm : arithMin hexForm = 2 := by
  have he0 : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  apply le_antisymm
  · have hval : intQuadEval hexForm ![1, 0] = 2 := by
      rw [intQuadEval_hexForm_eq]
      norm_num
    simpa [hval] using arithMin_le_intQuadEval posDef_hexForm.posSemidef he0
  · refine le_csInf ⟨intQuadEval hexForm ![1, 0], ![1, 0], he0, rfl⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    have hZ : 2 ≤ x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx ((funext_iff.trans Fin.forall_fin_two).mpr ⟨hx0, hx1⟩)
        rw [hx0]
        nlinarith [Int.one_le_abs hx1, sq_abs (x 1)]
      · by_cases hx1 : x 1 = 0
        · rw [hx1]
          nlinarith [Int.one_le_abs hx0, sq_abs (x 0)]
        · nlinarith [Int.one_le_abs hx0, sq_abs (x 0), Int.one_le_abs hx1, sq_abs (x 1),
            sq_nonneg (x 0 + x 1)]
    rw [intQuadEval_hexForm_eq]
    exact_mod_cast hZ

/-- Closed `0`-binder positive witness #1 for `IsMinimalVec`. -/
theorem isMinimalVec_hexForm_e0 : IsMinimalVec hexForm ![1, 0] := by
  rw [isMinimalVec_iff, arithMin_hexForm, intQuadEval_hexForm_eq]
  exact ⟨fun h ↦ by simpa using congrFun h 0, by norm_num⟩

/-- Strict planar Hermite improvement $\gamma_2 \ge 2 / \sqrt{3} > 1$ witnessed by `hexForm`. -/
theorem le_hermiteConst_two :
    2 / Real.sqrt 3 ≤ hermiteConst 2 := by
  have hle := arithMin_le_hermiteConst_mul (by omega : 2 ≤ 2) posDef_hexForm
  rw [arithMin_hexForm, hexForm_det] at hle
  have hsqrt : (3 : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hsqrt] at hle
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hle

/-- Closed `0`-binder positive witness for `IsPerfectForm`: the rank-$2$ hexagonal root form
`hexForm` is Voronoi perfect. -/
theorem isPerfectForm_hexForm : IsPerfectForm hexForm := by
  refine ⟨posDef_hexForm, fun H hH hvan ↦ ?_⟩
  have hm0 : (![1, 0] : Fin 2 → ℤ) ∈ minimalVecs hexForm := isMinimalVec_hexForm_e0
  have hm1 : (![0, 1] : Fin 2 → ℤ) ∈ minimalVecs hexForm := by
    rw [minimalVecs, Set.mem_ofPred_eq, arithMin_hexForm, intQuadEval_hexForm_eq]
    exact ⟨fun h ↦ by simpa using congrFun h 1, by norm_num⟩
  have hm2 : (![1, -1] : Fin 2 → ℤ) ∈ minimalVecs hexForm := by
    rw [minimalVecs, Set.mem_ofPred_eq, arithMin_hexForm, intQuadEval_hexForm_eq]
    exact ⟨fun h ↦ by simpa using congrFun h 0, by norm_num⟩
  have hH00 : H 0 0 = 0 := by
    simpa [intQuadEval, quadEval, mulVec, dotProduct, Fin.sum_univ_two] using hvan ![1, 0] hm0
  have hH11 : H 1 1 = 0 := by
    simpa [intQuadEval, quadEval, mulVec, dotProduct, Fin.sum_univ_two] using hvan ![0, 1] hm1
  have hsym : H 1 0 = H 0 1 := by
    simpa [transpose_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hH
  have hH01 : H 0 1 = 0 := by
    have hv := hvan ![1, -1] hm2
    simp only [intQuadEval, quadEval, mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, cons_val_zero, cons_val_one, Int.cast_one, Int.cast_neg,
      hH00, hH11, hsym] at hv
    linarith
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Fin.isValue]
  exact ⟨⟨hH00, hH01⟩, ⟨hsym.trans hH01, hH11⟩⟩

theorem posDef_anisoDiag : anisoDiag.PosDef := by
  have hdiag : anisoDiag = Matrix.diagonal ![1, 2] := by
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_two, anisoDiag]
  rw [hdiag, Matrix.posDef_diagonal_iff]
  simp [Fin.forall_fin_two]

theorem arithMin_anisoDiag : arithMin anisoDiag = 1 := by
  have he0 : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  apply le_antisymm
  · have hval : intQuadEval anisoDiag ![1, 0] = 1 := by
      simp [intQuadEval, quadEval, anisoDiag, mulVec, dotProduct, Fin.sum_univ_two]
    simpa [hval] using arithMin_le_intQuadEval posDef_anisoDiag.posSemidef he0
  · refine le_csInf ⟨intQuadEval anisoDiag ![1, 0], ![1, 0], he0, rfl⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    have hform : intQuadEval anisoDiag x = (x 0 : ℝ) ^ 2 + 2 * (x 1 : ℝ) ^ 2 := by
      simp only [intQuadEval, quadEval, anisoDiag, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, cons_val_zero, cons_val_one]
      ring
    rw [hform]
    have hZ : 1 ≤ x 0 ^ 2 + 2 * x 1 ^ 2 := by
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx ((funext_iff.trans Fin.forall_fin_two).mpr ⟨hx0, hx1⟩)
        nlinarith [Int.one_le_abs hx1, sq_abs (x 1), sq_nonneg (x 0)]
      · nlinarith [Int.one_le_abs hx0, sq_abs (x 0), sq_nonneg (x 1)]
    exact_mod_cast hZ

/-- Closed `0`-binder negative witness for `IsMinimalVec`. -/
theorem not_isMinimalVec_anisoDiag : ¬ IsMinimalVec anisoDiag ![0, 1] := by
  rw [isMinimalVec_iff, arithMin_anisoDiag]
  rintro ⟨_, hval⟩
  have h2 : intQuadEval anisoDiag ![0, 1] = 2 := by
    simp [intQuadEval, quadEval, anisoDiag, mulVec, dotProduct, Fin.sum_univ_two]
  linarith

/-- Closed `0`-binder negative witness for `IsPerfectForm`: the anisotropic diagonal matrix
`anisoDiag = ![![1, 0], ![0, 2]]` has minimal vectors `(±1, 0)` and fails Voronoi perfection. -/
theorem not_isPerfectForm_anisoDiag : ¬ IsPerfectForm anisoDiag := by
  intro hperf
  let H : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  have hH_symm : H.IsSymm := by
    rw [IsSymm, ← Matrix.ext_iff]
    intro i j
    rw [transpose_apply]
    revert i j
    simp [Fin.forall_fin_two, H]
  have hvan : ∀ x ∈ minimalVecs anisoDiag, intQuadEval H x = 0 := by
    intro x hx
    have hval := hx.2
    rw [arithMin_anisoDiag] at hval
    have hform : intQuadEval anisoDiag x = (x 0 : ℝ) ^ 2 + 2 * (x 1 : ℝ) ^ 2 := by
      simp only [intQuadEval, quadEval, anisoDiag, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, cons_val_zero, cons_val_one]
      ring
    rw [hform] at hval
    have hZ : x 0 ^ 2 + 2 * x 1 ^ 2 = 1 := by exact_mod_cast hval
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp [intQuadEval, quadEval, H, mulVec, dotProduct, Fin.sum_univ_two, hx1]
  have h01 : H 0 1 = 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
    (hperf.2 H hH_symm hvan)
  norm_num [H] at h01

theorem intQuadEval_fccCartan_eq (x : Fin 3 → ℤ) :
    intQuadEval fccCartan x =
      (x 0 : ℝ) ^ 2 + ((x 0 : ℝ) - (x 1 : ℝ)) ^ 2 +
        ((x 1 : ℝ) - (x 2 : ℝ)) ^ 2 + (x 2 : ℝ) ^ 2 := by
  simp only [intQuadEval, quadEval, fccCartan, mulVec, dotProduct, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem posDef_fccCartan : fccCartan.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← Matrix.ext_iff]
    intro i j
    rw [transpose_apply]
    revert i j
    simp [Fin.forall_fin_succ, fccCartan]
  · have hsum : star v ⬝ᵥ (fccCartan *ᵥ v) =
        v 0 ^ 2 + (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + v 2 ^ 2 := by
      simp only [star_trivial, fccCartan, mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hsum]
    by_cases hv0 : v 0 = 0
    · by_cases hv1 : v 1 = 0
      · have hv2 : v 2 ≠ 0 := by
          intro hv2
          apply hv
          ext i
          fin_cases i
          · exact hv0
          · exact hv1
          · exact hv2
        nlinarith [sq_pos_of_ne_zero hv2, sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2),
          sq_nonneg (v 0)]
      · have hpos : 0 < (v 0 - v 1) ^ 2 := by
          rw [hv0, zero_sub, neg_sq]
          exact sq_pos_of_ne_zero hv1
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
    · nlinarith [sq_pos_of_ne_zero hv0, sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2),
        sq_nonneg (v 2)]

theorem arithMin_fccCartan : arithMin fccCartan = 2 := by
  have he0 : (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  apply le_antisymm
  · have hval : intQuadEval fccCartan ![1, 0, 0] = 2 := by
      rw [intQuadEval_fccCartan_eq]
      norm_num
    simpa [hval] using arithMin_le_intQuadEval posDef_fccCartan.posSemidef he0
  · refine le_csInf ⟨intQuadEval fccCartan ![1, 0, 0], ![1, 0, 0], he0, rfl⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    rw [intQuadEval_fccCartan_eq]
    have hZ : 2 ≤ x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + x 2 ^ 2 := by
      by_cases hx0 : x 0 = 0
      · by_cases hx1 : x 1 = 0
        · have hx2 : x 2 ≠ 0 := by
            intro hx2
            apply hx
            ext i
            fin_cases i
            · exact hx0
            · exact hx1
            · exact hx2
          rw [hx0, hx1]
          nlinarith [Int.one_le_abs hx2, sq_abs (x 2)]
        · by_cases hx2 : x 2 = 0
          · rw [hx0, hx2]
            nlinarith [Int.one_le_abs hx1, sq_abs (x 1)]
          · rw [hx0]
            nlinarith [Int.one_le_abs hx1, sq_abs (x 1), Int.one_le_abs hx2, sq_abs (x 2),
              sq_nonneg (x 1 - x 2)]
      · by_cases hx2 : x 2 = 0
        · by_cases h01 : x 0 = x 1
          · rw [← h01, hx2]
            nlinarith [Int.one_le_abs hx0, sq_abs (x 0)]
          · nlinarith [Int.one_le_abs hx0, sq_abs (x 0), Int.one_le_abs (sub_ne_zero.mpr h01),
              sq_abs (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
        · nlinarith [Int.one_le_abs hx0, sq_abs (x 0), Int.one_le_abs hx2, sq_abs (x 2),
            sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2)]
    exact_mod_cast hZ

/-- Closed `0`-binder positive witness #2 for `IsMinimalVec` (rank $3$). -/
theorem isMinimalVec_fccCartan_e0 : IsMinimalVec fccCartan ![1, 0, 0] := by
  rw [isMinimalVec_iff, arithMin_fccCartan, intQuadEval_fccCartan_eq]
  exact ⟨fun h ↦ by simpa using congrFun h 0, by norm_num⟩

/-- Closed `0`-binder positive witness #1 for `IsMarkedMin` on `hexMarkedForm`. -/
theorem isMarkedMin_hexMarkedForm : IsMarkedMin hexMarkedForm :=
  ⟨posDef_hexForm, isMinimalVec_hexForm_e0⟩

/-- Closed `0`-binder positive witness #2 for `IsMarkedMin` on `fccMarkedForm`. -/
theorem isMarkedMin_fccMarkedForm : IsMarkedMin fccMarkedForm :=
  ⟨posDef_fccCartan, isMinimalVec_fccCartan_e0⟩

/-! ### 5. Finite Integral Stabilizers and Minkowski Prime-Power Torsion Formula -/

/-- Integral orthogonal stabilizer $\{g \in M_N(\mathbb{Z}) \mid g^{\mathsf{T}} Q g = Q\}$ of a
quadratic form $Q \in M_N(\mathbb{R})$. -/
@[expose]
def intStabilizer {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : Set (Matrix (Fin N) (Fin N) ℤ) :=
  {g : Matrix (Fin N) (Fin N) ℤ | intCongruence Q g = Q}

/-- Entrywise reduction $M_N(\mathbb{Z}) \to M_N(\mathbb{Z}/p\mathbb{Z})$ modulo $p$. -/
@[expose]
def modPrimeMat {N : ℕ} (p : ℕ) (g : Matrix (Fin N) (Fin N) ℤ) :
    Matrix (Fin N) (Fin N) (ZMod p) :=
  g.map Int.cast

/-- Predicate stating that an integer matrix $g \in M_N(\mathbb{Z})$ has finite multiplicative
order ($g^m = 1$ for some $m \ge 1$). -/
@[expose]
def IsTorsionMat {N : ℕ} (g : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ g ^ m = 1

/-- Minkowski's prime-power $p$-torsion exponent
$M(N, p) = \sum_{k=0}^{N-1} \lfloor N / (p^k (p - 1)) \rfloor$ for primes $p \ge 2$. -/
@[expose]
def minkowskiExp (N p : ℕ) : ℕ :=
  if 2 ≤ p then ∑ k ∈ Finset.range N, N / (p ^ k * (p - 1)) else 0

/-- Minkowski's finite-group order envelope $\prod_{p \le N+1, p\text{ prime}} p^{M(N, p)}$
bounding the order of finite subgroups of $\mathrm{GL}_N(\mathbb{Z})$. -/
@[expose]
def minkowskiBound (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (N + 2)).filter Nat.Prime, p ^ minkowskiExp N p

theorem one_mem_intStabilizer {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    (1 : Matrix (Fin N) (Fin N) ℤ) ∈ intStabilizer Q := intCongruence_one Q

theorem mul_mem_intStabilizer {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    {g₁ g₂ : Matrix (Fin N) (Fin N) ℤ}
    (hg₁ : g₁ ∈ intStabilizer Q) (hg₂ : g₂ ∈ intStabilizer Q) :
    g₁ * g₂ ∈ intStabilizer Q := by
  change intCongruence Q (g₁ * g₂) = Q
  rw [← intCongruence_mul, hg₁, hg₂]

theorem isUnit_det_of_intStabilizer {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    {g : Matrix (Fin N) (Fin N) ℤ} (hg : g ∈ intStabilizer Q) : IsUnit g.det := by
  have hdet := det_intCongruence Q g
  rw [hg] at hdet
  have hsqR : (g.det : ℝ) ^ 2 = 1 := mul_right_cancel₀ hQ.det_pos.ne' (by linarith)
  exact Int.isUnit_iff.mpr (sq_eq_one_iff.mp (by exact_mod_cast hsqR))

/-- Unconditional finiteness of `intStabilizer Q` for every positive-definite real matrix
$Q \in M_N(\mathbb{R})$. -/
theorem finite_intStabilizer {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) :
    (intStabilizer Q).Finite := by
  let B : ℝ := ∑ j : Fin N, Q j j
  let colMap : Matrix (Fin N) (Fin N) ℤ → (Fin N → (Fin N → ℤ)) := fun g j i ↦ g i j
  have hinj : Function.Injective colMap := fun g₁ g₂ h ↦
    Matrix.ext fun i j ↦ congrFun (congrFun h j) i
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (Set.Finite.pi fun _ : Fin N ↦ finite_sublevel_intQuadEval hQ B).subset ?_
  rintro f ⟨g, hg, rfl⟩ j
  simp only [Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  have hcol : colMap g j = g *ᵥ Pi.single j (1 : ℤ) :=
    funext fun i ↦ (congrFun (mulVec_single_one g j) i).symm
  rw [hcol, ← intQuadEval_intCongruence Q g (Pi.single j (1 : ℤ)), hg, intQuadEval_single_one]
  exact Finset.single_le_sum (fun k _ ↦ (hQ.diag_pos (i := k)).le) (Finset.mem_univ j)

/-- Every element of `intStabilizer Q` for positive-definite `Q` has finite multiplicative order. -/
theorem isTorsionMat_of_stabilizer {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    {g : Matrix (Fin N) (Fin N) ℤ} (hg : g ∈ intStabilizer Q) : IsTorsionMat g := by
  have hpow : ∀ k : ℕ, g ^ k ∈ intStabilizer Q := fun k ↦
    Nat.rec (one_mem_intStabilizer Q) (fun _ ih ↦ pow_succ g _ ▸ mul_mem_intStabilizer ih hg) k
  have hfin : (Set.range fun k : ℕ ↦ g ^ k).Finite :=
    (finite_intStabilizer hQ).subset fun _ ⟨k, hk⟩ ↦ hk ▸ hpow k
  have hnotinj : ¬ Function.Injective (fun k : ℕ ↦ g ^ k) := fun hinj ↦
    Set.infinite_univ ((hfin.preimage hinj.injOn).subset fun k _ ↦ ⟨k, rfl⟩)
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnotinj
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hunit : IsUnit (g ^ a).det := det_pow g a ▸ (isUnit_det_of_intStabilizer hQ hg).pow a
  refine ⟨b - a, by omega, ?_⟩
  have hsplit : g ^ a * g ^ (b - a) = g ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hab]
  simpa [← Matrix.mul_assoc, nonsing_inv_mul (g ^ a) hunit] using
    congrArg (fun M ↦ (g ^ a)⁻¹ * M) hsplit

private theorem dvd_entry_pow_of_dvd_entry {N : ℕ} {A : Matrix (Fin N) (Fin N) ℤ}
    {d : ℤ} (hd : ∀ i j, d ∣ A i j) {k : ℕ} (hk : 1 ≤ k) :
    ∀ i j, d ^ k ∣ (A ^ k) i j := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · intro i j
        simpa using hd i j
      · have ih' := ih (by omega)
        intro i j
        have hpow_eq : (A ^ (k + 1)) i j = ∑ l : Fin N, (A ^ k) i l * A l j := by
          rw [pow_succ, Matrix.mul_apply]
        rw [pow_succ, hpow_eq]
        refine Finset.dvd_sum fun l _ ↦ ?_
        exact mul_dvd_mul (ih' i l) (hd l j)

private theorem modPrimeMat_eq_one_iff {N : ℕ} {p : ℕ} {g : Matrix (Fin N) (Fin N) ℤ} :
    modPrimeMat p g = 1 ↔ ∀ i j, (p : ℤ) ∣ (g - 1) i j := by
  have h1 : ∀ i j : Fin N, ((1 : Matrix (Fin N) (Fin N) ℤ) i j : ZMod p) =
      (1 : Matrix (Fin N) (Fin N) (ZMod p)) i j := fun i j ↦ by
    rcases eq_or_ne i j with rfl | heq
    · simp
    · simp [Matrix.one_apply_ne heq]
  constructor
  · intro h i j
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) (ZMod p) ↦ M i j) h
    have hsub : (((g - 1) i j : ℤ) : ZMod p) = 0 := by
      change ((g i j - (1 : Matrix (Fin N) (Fin N) ℤ) i j : ℤ) : ZMod p) = 0
      rw [Int.cast_sub, h1 i j, sub_eq_zero]
      simpa [modPrimeMat] using hij
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub
  · intro hdvd
    ext i j
    have hsub : (((g - 1) i j : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdvd i j)
    change ((g i j - (1 : Matrix (Fin N) (Fin N) ℤ) i j : ℤ) : ZMod p) = 0 at hsub
    rw [Int.cast_sub, h1 i j, sub_eq_zero] at hsub
    simpa [modPrimeMat] using hsub

/-- Prime-exponent step of Minkowski's congruence-kernel theorem: if $g \in M_N(\mathbb{Z})$
satisfies $g^q = 1$ for a prime $q$ and $g \equiv 1 \pmod p$ for an odd prime $p \ge 3$, then
$g = 1$. -/
private theorem eq_one_of_pow_prime_eq_one_mod_odd_prime {N : ℕ}
    {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    {g : Matrix (Fin N) (Fin N) ℤ} (hgq : g ^ q = 1)
    (hmod : ∀ i j, (p : ℤ) ∣ (g - 1) i j) :
    g = 1 := by
  classical
  by_contra hne
  let D : Matrix (Fin N) (Fin N) ℤ := g - 1
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ i₀ j₀, D i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hDne (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  let bnd : ℕ := (D i₀ j₀).natAbs
  have hnot_high : ∃ r : ℕ, ¬ ∀ i j, (p : ℤ) ^ (r + 1) ∣ D i j := by
    refine ⟨bnd, fun hall ↦ ?_⟩
    have hd := Int.natAbs_dvd_natAbs.mpr (hall i₀ j₀)
    rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
    have hle : p ^ (bnd + 1) ≤ bnd := Nat.le_of_dvd (Int.natAbs_pos.mpr hij₀) hd
    have hgt : bnd < p ^ (bnd + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self bnd) (Nat.lt_pow_self (by omega : 1 < p)).le
    omega
  let r := Nat.find hnot_high
  have hr_spec : ¬ ∀ i j, (p : ℤ) ^ (r + 1) ∣ D i j := Nat.find_spec hnot_high
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, zero_add, pow_one] at hr_spec
    exact hr_spec hmod
  have hr_dvd : ∀ i j, (p : ℤ) ^ r ∣ D i j := by
    have hlt : r - 1 < Nat.find hnot_high := by
      change r - 1 < r
      omega
    have hprev := Nat.find_min hnot_high hlt
    push Not at hprev
    simpa [Nat.sub_add_cancel hr_pos] using hprev
  have hg_eq : g = D + 1 := by
    ext i j
    change g i j = (g i j - (1 : Matrix (Fin N) (Fin N) ℤ) i j) +
      (1 : Matrix (Fin N) (Fin N) ℤ) i j
    ring
  have hbin : (D + 1) ^ q = ∑ k ∈ Finset.range (q + 1), (q.choose k) • D ^ k := by
    rw [Commute.add_pow (Commute.one_right D) q]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul]
  have hsum0 : ∑ k ∈ Finset.range (q + 1), (q.choose k) • D ^ k = 1 := by
    rw [← hbin, ← hg_eq, hgq]
  have hsplit : (1 : Matrix (Fin N) (Fin N) ℤ) + q • D +
      ∑ k ∈ Finset.Ico 2 (q + 1), (q.choose k) • D ^ k = 1 := by
    have hqt := hq.two_le
    have hrng : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Ico 2 (q + 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrng, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum0
    simpa [Nat.choose_zero_right, Nat.choose_one_right, add_assoc] using hsum0
  have hlin_entry : ∀ i j, (q : ℤ) * D i j =
      -∑ k ∈ Finset.Ico 2 (q + 1), (q.choose k : ℤ) * (D ^ k) i j := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ ↦ M i j) hsplit
    have hsum_ij : (∑ k ∈ Finset.Ico 2 (q + 1), (q.choose k) • D ^ k) i j =
        ∑ k ∈ Finset.Ico 2 (q + 1), (q.choose k : ℤ) * (D ^ k) i j := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_apply, nsmul_eq_mul]
    change (1 : Matrix (Fin N) (Fin N) ℤ) i j + (q • D) i j +
      (∑ k ∈ Finset.Ico 2 (q + 1), (q.choose k) • D ^ k) i j =
        (1 : Matrix (Fin N) (Fin N) ℤ) i j at hij
    have hqD_ij : (q • D) i j = (q : ℤ) * D i j := by
      rw [Matrix.smul_apply, nsmul_eq_mul]
    rw [hqD_ij, hsum_ij] at hij
    linarith
  by_cases hqp : q = p
  · apply hr_spec
    intro i j
    have hdvd_rhs : (p : ℤ) ^ (r + 2) ∣ (p : ℤ) * D i j := by
      have hlin_p := hlin_entry i j
      rw [hqp] at hlin_p
      rw [hlin_p, dvd_neg]
      refine Finset.dvd_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hDk : (p : ℤ) ^ (r * k) ∣ (D ^ k) i j := by
        have h1 := dvd_entry_pow_of_dvd_entry hr_dvd (by omega : 1 ≤ k) i j
        rwa [← pow_mul] at h1
      by_cases hkp : k < p
      · have hch : (p : ℤ) ∣ (p.choose k : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hkp)
        have hexp : r + 2 ≤ 1 + r * k := by nlinarith [hr_pos, hk.1]
        refine dvd_trans (pow_dvd_pow (p : ℤ) hexp) ?_
        simpa [pow_add, pow_one] using mul_dvd_mul hch hDk
      · have hkeq : k = p := by omega
        rw [hkeq] at hDk ⊢
        have hexp : r + 2 ≤ r * p := by nlinarith [hr_pos, hp3]
        exact dvd_trans (pow_dvd_pow (p : ℤ) hexp) (dvd_mul_of_dvd_right hDk _)
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpow_split : (p : ℤ) ^ (r + 2) = (p : ℤ) * (p : ℤ) ^ (r + 1) := by ring
    rw [hpow_split] at hdvd_rhs
    exact (mul_dvd_mul_iff_left hp_ne).mp hdvd_rhs
  · apply hr_spec
    intro i j
    have hdvd_qD : (p : ℤ) ^ (r + 1) ∣ (q : ℤ) * D i j := by
      rw [hlin_entry i j, dvd_neg]
      refine Finset.dvd_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hDk : (p : ℤ) ^ (r * k) ∣ (D ^ k) i j := by
        have hp1 := dvd_entry_pow_of_dvd_entry hr_dvd (by omega : 1 ≤ k) i j
        rwa [← pow_mul] at hp1
      have hexp : r + 1 ≤ r * k := by nlinarith [hr_pos, hk.1]
      exact dvd_trans (pow_dvd_pow (p : ℤ) hexp) (dvd_mul_of_dvd_right hDk _)
    have hcop_nat : Nat.Coprime (p ^ (r + 1)) q :=
      ((hp.coprime_iff_not_dvd.mpr fun hdiv ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv).symm).pow_left (r + 1))
    have hcop : IsCoprime ((p : ℤ) ^ (r + 1)) (q : ℤ) := by
      simpa using hcop_nat.isCoprime
    exact hcop.dvd_of_dvd_mul_left hdvd_qD

/-- **Minkowski's Congruence-Kernel Torsion-Freeness** (Minkowski 1887): if $g \in M_N(\mathbb{Z})$
has finite multiplicative order (`IsTorsionMat g`) and $g \equiv 1 \pmod p$ for an odd prime
$p \ge 3$, then $g = 1$. -/
theorem eq_one_of_modPrimeMat_eq_one {N : ℕ}
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {g : Matrix (Fin N) (Fin N) ℤ} (htors : IsTorsionMat g)
    (hmod : modPrimeMat p g = 1) :
    g = 1 := by
  have hmain : ∀ m : ℕ, ∀ A : Matrix (Fin N) (Fin N) ℤ,
      1 ≤ m → A ^ m = 1 → modPrimeMat p A = 1 → A = 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro A hm1 hAm hAmod
      by_cases hm_eq : m = 1
      · subst hm_eq
        simpa using hAm
      · have hm2 : 2 ≤ m := by omega
        let q := m.minFac
        have hq_prime : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd : q ∣ m := Nat.minFac_dvd m
        let k := m / q
        have hk_mul : k * q = m := Nat.div_mul_cancel hq_dvd
        have hk_pos : 1 ≤ k := by
          have hpos : 0 < k * q := by
            rw [hk_mul]
            omega
          exact Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hpos
        have hk_lt : k < m := Nat.div_lt_self (by omega) hq_prime.one_lt
        have hAk_pow : (A ^ k) ^ q = 1 := by
          rw [← pow_mul, hk_mul, hAm]
        have hAk_mod : ∀ i j, (p : ℤ) ∣ (A ^ k - 1) i j := by
          rw [← modPrimeMat_eq_one_iff]
          have hhom : modPrimeMat p (A ^ k) = (modPrimeMat p A) ^ k := by
            simpa [modPrimeMat] using ((Int.castRingHom (ZMod p)).mapMatrix).map_pow A k
          rw [hhom, hAmod, one_pow]
        have hAk_one : A ^ k = 1 :=
          eq_one_of_pow_prime_eq_one_mod_odd_prime hp hp3 hq_prime hAk_pow hAk_mod
        exact ih k hk_lt A hk_pos hAk_one hAmod
  obtain ⟨m, hm1, hgm⟩ := htors
  exact hmain m g hm1 hgm hmod

/-- Injectivity of mod-$p$ matrix reduction on `intStabilizer Q` for every positive-definite real
matrix $Q$ and every odd prime $p \ge 3$. -/
theorem injOn_modPrimeMat_stabilizer {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Set.InjOn (modPrimeMat p) (intStabilizer Q) := by
  intro g₁ hg₁ g₂ hg₂ heq
  have hunit₂ : IsUnit g₂.det := isUnit_det_of_intStabilizer hQ hg₂
  have hinv_mem : g₂⁻¹ ∈ intStabilizer Q := by
    change intCongruence Q g₂⁻¹ = Q
    have hmul : intCongruence (intCongruence Q g₂) g₂⁻¹ = intCongruence Q (g₂ * g₂⁻¹) :=
      intCongruence_mul Q g₂ g₂⁻¹
    rw [hg₂, mul_nonsing_inv g₂ hunit₂, intCongruence_one] at hmul
    exact hmul
  let h := g₁ * g₂⁻¹
  have hh_mem : h ∈ intStabilizer Q := mul_mem_intStabilizer hg₁ hinv_mem
  have hh_tors : IsTorsionMat h := isTorsionMat_of_stabilizer hQ hh_mem
  have hh_mod : modPrimeMat p h = 1 := by
    have hmul_mod : modPrimeMat p (g₁ * g₂⁻¹) = modPrimeMat p g₁ * modPrimeMat p g₂⁻¹ := by
      simpa [modPrimeMat] using ((Int.castRingHom (ZMod p)).mapMatrix).map_mul g₁ g₂⁻¹
    have hinv_mod : modPrimeMat p g₂ * modPrimeMat p g₂⁻¹ = 1 := by
      have hprod : modPrimeMat p (g₂ * g₂⁻¹) = modPrimeMat p g₂ * modPrimeMat p g₂⁻¹ := by
        simpa [modPrimeMat] using ((Int.castRingHom (ZMod p)).mapMatrix).map_mul g₂ g₂⁻¹
      rw [← hprod, mul_nonsing_inv g₂ hunit₂]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [modPrimeMat]
      · simp [modPrimeMat, Matrix.one_apply_ne hij]
    rw [show h = g₁ * g₂⁻¹ from rfl, hmul_mod, heq, hinv_mod]
  have hh_one : g₁ * g₂⁻¹ = 1 :=
    eq_one_of_modPrimeMat_eq_one hp hp3 hh_tors hh_mod
  have hmul_g₂ := congrArg (fun M ↦ M * g₂) hh_one
  simpa [Matrix.mul_assoc, nonsing_inv_mul g₂ hunit₂] using hmul_g₂

/-- Uniform Minkowski cardinality bound on the integral stabilizer of any positive-definite real
form $Q \in M_N(\mathbb{R})$: for every odd prime $p \ge 3$, $|\mathrm{Aut}_{\mathbb{Z}}(Q)| \le
p^{N^2}$ (in particular $\le 3^{N^2}$ independent of $Q$). -/
theorem natCard_intStabilizer_le_pow {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Nat.card (intStabilizer Q) ≤ p ^ (N * N) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (intStabilizer Q) := (finite_intStabilizer hQ).to_subtype
  let f : intStabilizer Q → Matrix (Fin N) (Fin N) (ZMod p) := fun g ↦ modPrimeMat p g.1
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (injOn_modPrimeMat_stabilizer hQ hp hp3 a.2 b.2 hab)
  calc Nat.card (intStabilizer Q)
      ≤ Nat.card (Matrix (Fin N) (Fin N) (ZMod p)) := Nat.card_le_card_of_injective f hf_inj
    _ = p ^ (N * N) := by
        let e : Matrix (Fin N) (Fin N) (ZMod p) ≃ (Fin N × Fin N → ZMod p) :=
          Matrix.of.symm.trans (Equiv.curry (Fin N) (Fin N) (ZMod p)).symm
        rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_prod,
          Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Vanishing of Minkowski's prime-power exponent `minkowskiExp N p = 0` for all primes
$p > N + 1$ (`N + 1 < p`), showing that primes $\ell > N + 1$ are coprime to Minkowski's bound. -/
@[scoped simp]
theorem minkowskiExp_eq_zero_of_gt {N p : ℕ} (hp : N + 1 < p) :
    minkowskiExp N p = 0 := by
  unfold minkowskiExp
  split_ifs with hp2
  · refine Finset.sum_eq_zero fun k _ ↦ Nat.div_eq_zero_iff.mpr (Or.inr ?_)
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have hp1 : N + 1 ≤ p - 1 := by omega
    nlinarith
  · rfl

theorem coprime_minkowskiBound_of_gt {N ℓ : ℕ} (hℓ : ℓ.Prime) (hgt : N + 1 < ℓ) :
    Nat.Coprime (minkowskiBound N) ℓ := by
  unfold minkowskiBound
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have hne : p ≠ ℓ := by omega
  exact ((hp.2.coprime_iff_not_dvd.mpr fun hdvd ↦
    hne ((Nat.prime_dvd_prime_iff_eq hp.2 hℓ).mp hdvd)).pow_left _)

@[scoped simp]
theorem minkowskiBound_two : minkowskiBound 2 = 24 := by
  decide

@[scoped simp]
theorem minkowskiBound_three : minkowskiBound 3 = 48 := by
  decide

/-- Concrete order-$3$ rotation matrix $\begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$ stabilizing
`hexForm`. -/
@[expose]
def hexRotMat : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![0, -1], ![1, -1]]

/-- Closed `0`-binder positive witness for `IsTorsionMat`. -/
theorem isTorsionMat_hexRotMat : IsTorsionMat hexRotMat := by
  refine ⟨3, by omega, ?_⟩
  decide

/-! ### 6. Singular and Indefinite Quadratic Form Unboundedness Counterexamples -/

/-- Rank-$2$ singular positive-semidefinite matrix `![![4, -2], ![-2, 1]]`
representing $(2 x_0 - x_1)^2$. -/
@[expose]
def singQuadForm : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![4, -2], ![-2, 1]]

/-- Unipotent shear family `![![1 + 2 * k, -k], ![4 * k, 1 - 2 * k]]` in $\mathrm{SL}_2(\mathbb{Z})$
stabilizing `singQuadForm` for every $k \in \mathbb{Z}$. -/
@[expose]
def singShear (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1 + 2 * k, -k], ![4 * k, 1 - 2 * k]]

/-- Marked singular form providing the closed `0`-binder negative witness for `IsMarkedMin`. -/
@[expose]
def singMarkedForm : MarkedForm 2 where
  gramMat := singQuadForm
  markVec := ![1, 2]

/-- Rank-$2$ nonsingular indefinite symmetric matrix `![![1, 2], ![2, -1]]` of determinant $-5$. -/
@[expose]
def indefForm : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 2], ![2, -1]]

theorem posSemidef_singQuadForm :
    singQuadForm.PosSemidef ∧ singQuadForm.det = 0 := by
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← Matrix.ext_iff]
    intro i j
    rw [transpose_apply]
    revert i j
    simp [Fin.forall_fin_two, singQuadForm]
  · have hsq : star v ⬝ᵥ (singQuadForm *ᵥ v) = (2 * v 0 - v 1) ^ 2 := by
      simp only [star_trivial, singQuadForm, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, cons_val_zero, cons_val_one]
      ring
    exact hsq ▸ sq_nonneg _
  · rw [Matrix.det_fin_two]
    norm_num [singQuadForm]

/-- Closed `0`-binder negative witness for `IsMarkedMin`. -/
theorem not_isMarkedMin_singMarked : ¬ IsMarkedMin singMarkedForm := fun hM ↦ by
  have hpos : 0 < singQuadForm.det := hM.1.det_pos
  linarith [posSemidef_singQuadForm.2]

theorem singShear_add (k l : ℤ) : singShear k * singShear l = singShear (k + l) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  revert i j
  simp only [Fin.forall_fin_two, Fin.isValue, singShear, cons_val_zero, cons_val_one]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

theorem singShear_pow (k : ℤ) (m : ℕ) : (singShear k) ^ m = singShear ((m : ℤ) * k) := by
  induction m with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      rw [← Matrix.ext_iff]
      simp [Fin.forall_fin_two, singShear]
  | succ m ih =>
      rw [pow_succ, ih, singShear_add]
      congr 1
      push_cast
      ring

/-- Closed `0`-binder negative witness for `IsTorsionMat`: `singShear 1` has infinite order in
$\mathrm{SL}_2(\mathbb{Z})$. -/
theorem not_isTorsionMat_singShear : ¬ IsTorsionMat (singShear 1) := by
  rintro ⟨m, hm1, hpow⟩
  rw [singShear_pow, mul_one] at hpow
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hpow
  simp only [singShear, Fin.isValue, cons_val_zero, cons_val_one] at h01
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := rfl
  rw [h1] at h01
  omega

/-- Singular counterexample: `singQuadForm` has `arithMin singQuadForm = 0` and an infinite
integral stabilizer inside $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem arithMin_zero_singQuadForm :
    arithMin singQuadForm = 0 ∧ ¬ (intStabilizer singQuadForm).Finite := by
  have hk0 : (![1, 2] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · have hval : intQuadEval singQuadForm ![1, 2] = 0 := by
        simp only [intQuadEval, quadEval, singQuadForm, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, cons_val_zero, cons_val_one]
        norm_num
      simpa [hval] using
        arithMin_le_intQuadEval posSemidef_singQuadForm.1 hk0
    · refine le_csInf ⟨intQuadEval singQuadForm ![1, 2], ![1, 2], hk0, rfl⟩ ?_
      rintro r ⟨x, _, rfl⟩
      simpa [intQuadEval, quadEval] using
        posSemidef_singQuadForm.1.dotProduct_mulVec_nonneg (fun i ↦ (x i : ℝ))
  · intro hfin
    have hmem : ∀ k : ℤ, singShear k ∈ intStabilizer singQuadForm := by
      intro k
      ext i j
      let G : Matrix (Fin 2) (Fin 2) ℝ := (singShear k).map (Int.cast : ℤ → ℝ)
      change (Gᵀ * singQuadForm * G) i j = singQuadForm i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, G, map_apply]
      revert i j
      simp only [Fin.forall_fin_two, Fin.isValue, singQuadForm, singShear,
        cons_val_zero, cons_val_one]
      push_cast
      exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
    have hinj : Function.Injective singShear := by
      intro k₁ k₂ heq
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) heq
      simp only [singShear, Fin.isValue, cons_val_zero, cons_val_one] at h01
      linarith
    exact Set.infinite_univ ((hfin.preimage hinj.injOn).subset fun k _ ↦ hmem k)

/-- Indefinite nonsingular counterexample: `indefForm` has $\det = -5 \ne 0$ and its nonzero
integral values `nonzeroVals indefForm` are unbounded below (`∀ B, ∃ x ≠ 0, Q(x) < B`). -/
theorem not_bddBelow_indefForm :
    indefForm.det = -5 ∧ ¬ BddBelow (nonzeroVals indefForm) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two]
    norm_num [indefForm]
  · rintro ⟨B, hB⟩
    let k : ℤ := max 1 (⌈|B|⌉ + 1)
    have hk_ne : (![0, k] : Fin 2 → ℤ) ≠ 0 := by
      intro h
      have h1 := congrFun h 1
      simp only [Fin.isValue, cons_val_one, cons_val_zero, Pi.zero_apply] at h1
      have hk1 : 1 ≤ k := le_max_left 1 _
      linarith
    have hval : intQuadEval indefForm ![0, k] = -((k : ℝ) ^ 2) := by
      simp only [intQuadEval, quadEval, indefForm, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, cons_val_zero, cons_val_one]
      ring
    have hle : B ≤ -((k : ℝ) ^ 2) := hB ⟨![0, k], hk_ne, hval⟩
    have hkR : |B| + 1 ≤ (k : ℝ) := by
      have hk2 : ⌈|B|⌉ + 1 ≤ k := le_max_right 1 _
      have hk2R : (⌈|B|⌉ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith [Int.le_ceil |B|]
    nlinarith [neg_abs_le B, abs_nonneg B]

end PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone

end
