/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.VoronoiReductionNerve.WellRoundedRetract
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard–Smith Incidence Torsion and Equivariant Voronoï Cellular Homology Bounds

Textbook foundations for Hadamard subdeterminant and Smith normal form torsion bounds (Hadamard
1893; Gabber–Soulé; Ash–McConnell 1992), combined with integral and rational cellular chain
homology of equivariant Voronoï cell complexes on the Ash–Voronoï spine (Borel–Serre 1973; Brown
1982, Chapter VII; Soulé 1979) to establish genuine Hadamard–Smith homology torsion bounds and
single-exponential Voronoï discriminant bounds on rational Betti dimension and integral cellular
homology torsion.

For an $m \times n$ boundary matrix $\partial_q : \mathbb{Z}^{c_q} \to \mathbb{Z}^{c_{q-1}}$
whose columns satisfy $\| \partial_q(\sigma) \|_1 \le B_{\mathrm{inc}}$ ($B_{\mathrm{inc}} = q +
1$ for simplicial $q$-cells having at most $q + 1$ codimension-$1$ faces), we prove Hadamard's
subdeterminant inequality $|\det M| \le \prod_j \| M_{\bullet, j} \|_1 \le B_{\mathrm{inc}}^r$ on
all $r \times r$ minors, construct the exact Smith normal form decomposition of the cokernel
$\mathrm{coker}(\partial_q) \simeq \bigl(\prod_{k=1}^r \mathbb{Z}/d_k\mathbb{Z}\bigr) \oplus
\mathbb{Z}^{m-r}$, prove that for any two-step integer chain complex $\mathbb{Z}^n
\xrightarrow{D_{\mathrm{in}}} \mathbb{Z}^m \xrightarrow{D_{\mathrm{out}}} \mathbb{Z}^k$ with
$D_{\mathrm{out}} D_{\mathrm{in}} = 0$ the homology torsion subgroup
$(\ker D_{\mathrm{out}} / \mathrm{im}\, D_{\mathrm{in}})_{\mathrm{tors}}$ is canonically isomorphic
to $\mathrm{coker}(D_{\mathrm{in}})_{\mathrm{tors}}$ and bounded by $B_{\mathrm{inc}}^r$, prove
rational vanishing of finite-stabilizer transfer torsion, and combine `voronoiCellExpBound` from
`WellRoundedRetract` to bound both $\dim_{\mathbb{Q}} H_q^{\mathrm{cell}}(C; \mathbb{Q})$ and
$\log |H_q^{\mathrm{cell}}(C; \mathbb{Z})_{\mathrm{tors}}|$.

Closed concrete ground instantiations are proved unconditionally for:
1. The $\mathrm{SL}_2(\mathbb{Z}) \simeq \mathbb{Z}/4\mathbb{Z} *_{\mathbb{Z}/2\mathbb{Z}}
   \mathbb{Z}/6\mathbb{Z}$ amalgam on the $1$-dimensional Serre–Voronoï tree, establishing an
   explicit isomorphism $H_1(\mathrm{SL}_2(\mathbb{Z}), \mathbb{Z}) \simeq \mathbb{Z}/12\mathbb{Z}$
   of order $12$;
2. A non-trivial two-step integer chain complex $\mathbb{Z}^2 \xrightarrow{\mathrm{diag}(2,3,0)}
   \mathbb{Z}^3 \xrightarrow{(0,0,1)} \mathbb{Z}^1$ of homology torsion order $6 \le 3^2$, plus
   $2 \cdot I_3$ on $\mathbb{Z}^3$ of torsion order $8 \le 2^3$ (sharp Hadamard equality);
3. Two sharpness counterexamples showing that unbounded incidence weights $(k + 2) \cdot I_1$ on a
   single cell orbit produce unbounded torsion order $k + 2 \to \infty$, and an infinite cell count
   $\prod_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ violates torsion finiteness even with bounded
   exponent $2$.

## Main definitions

* `colL1Norm`, `colL2SqNorm`, `colSupportFinset`, `HasBoundedColNorm`,
  `IsSimplicialIncidenceMatrix`: column $\ell^1$ and squared $\ell^2$ norms and simplicial face
  support bounds.
* `intBoundaryHom`, `IntBoundaryCoker`, `intCokerTorsion`, `SmithNormalDecomposition`,
  `smithDiagMatrix`, `HasSmithDiagonalForm`, `smithTorsionProduct`, `rectSmithBlock`: integer
  boundary cokernels, torsion subgroups, and rectangular Smith normal forms.
* `intCycleSubgroup`, `intImageInCycles`, `IntChainHomology`, `intChainHomologyToCoker`,
  `intChainHomologyTorsionEquiv`: two-step integer chain homology $\ker D_{\mathrm{out}} /
  \mathrm{im}\, D_{\mathrm{in}}$ and canonical torsion isomorphism onto `intCokerTorsion`.
* `EquivariantVoronoiComplex`, `IsEquivariantChainComplex`,
  `IntVoronoiCellularHomology`, `ratBoundaryLin`, `ratOutgoingLin`, `RatVoronoiCellularHomology`,
  `voronoiCellularHomologyCap`: cellular chain homology and single-exponential discriminant caps.
* `sl2VoronoiTreeComplex`, `sl2AmalgamHom`, `SL2FirstHomology`, `sl2AbelianizationEquiv`,
  `mixedTwoStepOutMat`, `mixedTwoStepInMat`, `twoSmulIdMat3`, `twoSmulIdSmith3`,
  `weightedRankOneMat`: closed ground models and sharpness families.

## Main results

* `colL2SqNorm_le_sq_colL1Norm`, `simplicialIncidence_colNorm_bounds`,
  `hadamard_det_le_prod_colL1Norm`, `hadamard_minor_le_pow`: Hadamard determinant and $r \times r$
  minor bounds.
* `smithTorsionProduct_dvd_minor_det`, `smithTorsionProduct_le_hadamard_and_simplex`,
  `intBoundaryCokerEquivOfUnimod`, `rectSmithBlockCokerEquiv`,
  `smith_coker_torsion_natCard_eq`, `smith_coker_torsion_le_hadamard`,
  `intChainHomologyToCoker_injective`, `chain_homology_torsion_le_hadamard`: exact Smith cokernel
  and two-step chain-homology torsion order $\prod d_k \le B_{\mathrm{inc}}^r \le (q + 1)^n$.
* `ratModule_eq_zero_of_pos_nsmul`, `finrank_ratVoronoiCellularHomology_le`,
  `voronoi_cellular_betti_and_log_torsion_bounds`,
  `voronoi_cellular_single_exp_discriminant_bound`: rational collapse of finite-stabilizer torsion
  and single-exponential Voronoï cellular Betti and log-torsion discriminant bounds.
* `sl2_voronoi_tree_amalgam_ground`, `mixed_two_step_chain_homology_ground`,
  `smith_two_id_z3_ground`, `unbounded_weight_and_infinite_cells_sharpness`: closed ground
  verifications and sharpness refutations.

## References

* J. Hadamard, *Résolution d'une question relative aux déterminants*, Bull. Sci. Math. (2) **17**
  (1893), 240–246.
* A. Borel and J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. **48** (1973),
  436–491.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Math., Vol. 87, Springer, 1982, Ch. VII.
* C. Soulé, *The cohomology of $\mathrm{SL}_3(\mathbb{Z})$*, Topology **17** (1978), 1–22;
  *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517** (1999), 209–221.
* A. Ash and M. McConnell, *Experimental indications of three-dimensional Galois representations
  from the cohomology of $\mathrm{SL}(3, \mathbb{Z})$*, Exp. Math. **1** (1992), 209–223.
-/

public section

open scoped BigOperators
open PaperLib.NumberTheory.Iwasawa.VoronoiReductionNerve.WellRoundedRetract

namespace PaperLib.NumberTheory.Iwasawa.VoronoiReductionNerve.EquivariantSmithTorsion

/-! ### 1. Column Norms, Simplicial Incidence Bounds, and Hadamard's Subdeterminant Inequality -/

/-- $\ell^1$ norm $\sum_{i=1}^m |D_{i,j}|$ of column $j$ of an integer matrix $D \in M_{m \times
n}(\mathbb{Z})$. -/
@[expose] def colL1Norm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : ℕ :=
  ∑ i : Fin m, (D i j).natAbs

/-- Squared $\ell^2$ Euclidean norm $\sum_{i=1}^m |D_{i,j}|^2$ of column $j$ of $D \in M_{m \times
n}(\mathbb{Z})$. -/
@[expose] def colL2SqNorm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : ℕ :=
  ∑ i : Fin m, (D i j).natAbs ^ 2

/-- Support `{i : Fin m | D i j ≠ 0}` of column $j$ of $D$, counting the codimension-$1$ faces
incident to $q$-cell orbit $j$. -/
@[expose] def colSupportFinset {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun i ↦ D i j ≠ 0

/-- Uniform column $\ell^1$ norm bound $\forall j,\; \| D_{\bullet, j} \|_1 \le B_{\mathrm{inc}}$.
-/
@[expose] def HasBoundedColNorm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) (Binc : ℕ) : Prop :=
  ∀ j : Fin n, colL1Norm D j ≤ Binc

/-- Simplicial $q$-cell incidence condition: entries lie in $\{-1, 0, 1\}$ (`|D_{i,j}| ≤ 1`) and
each $q$-simplex has at most $q + 1$ nonzero boundary faces. -/
@[expose] def IsSimplicialIncidenceMatrix (q : ℕ) {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (∀ (i : Fin m) (j : Fin n), (D i j).natAbs ≤ 1) ∧
    ∀ j : Fin n, (colSupportFinset D j).card ≤ q + 1

private theorem sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ a ∈ s, f a ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have hsq : (f a + ∑ b ∈ t, f b) ^ 2 =
        f a ^ 2 + (∑ b ∈ t, f b) ^ 2 + 2 * f a * ∑ b ∈ t, f b := by ring
    have hstep : f a ^ 2 + (∑ b ∈ t, f b) ^ 2 ≤ (f a + ∑ b ∈ t, f b) ^ 2 := by omega
    exact le_trans (Nat.add_le_add_left ih (f a ^ 2)) hstep

/-- Euclidean vs. $\ell^1$ column inequality: $\| D_{\bullet, j} \|_2^2 \le \| D_{\bullet, j}
\|_1^2$. -/
theorem colL2SqNorm_le_sq_colL1Norm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    colL2SqNorm D j ≤ (colL1Norm D j) ^ 2 :=
  sum_sq_le_sq_sum Finset.univ fun i ↦ (D i j).natAbs

/-- Every simplicial $q$-cell incidence matrix satisfies $\| D_{\bullet, j} \|_1 \le q + 1$,
$\| D_{\bullet, j} \|_2^2 \le q + 1$, and `HasBoundedColNorm D (q + 1)`. -/
theorem simplicialIncidence_colNorm_bounds {q m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (hD : IsSimplicialIncidenceMatrix q D) :
    HasBoundedColNorm D (q + 1) ∧ ∀ j : Fin n, colL2SqNorm D j ≤ q + 1 := by
  have hL1 : ∀ j : Fin n, colL1Norm D j ≤ q + 1 := fun j ↦ by
    dsimp only [colL1Norm]
    have hsplit : ∑ i : Fin m, (D i j).natAbs =
        ∑ i ∈ colSupportFinset D j, (D i j).natAbs := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [colSupportFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    rw [hsplit]
    calc ∑ i ∈ colSupportFinset D j, (D i j).natAbs
        ≤ ∑ _i ∈ colSupportFinset D j, 1 := Finset.sum_le_sum fun i _ ↦ hD.1 i j
      _ = (colSupportFinset D j).card := by simp
      _ ≤ q + 1 := hD.2 j
  have hL2 : ∀ j : Fin n, colL2SqNorm D j ≤ colL1Norm D j := fun j ↦ by
    dsimp only [colL2SqNorm, colL1Norm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle1 := hD.1 i j
    rcases (by omega : (D i j).natAbs = 0 ∨ (D i j).natAbs = 1) with h0 | h1
    · rw [h0]
      omega
    · rw [h1]
      omega
  exact ⟨hL1, fun j ↦ le_trans (hL2 j) (hL1 j)⟩

private theorem natAbs_finset_sum_le {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ a ∈ s, f a).natAbs ≤ ∑ a ∈ s, (f a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem natAbs_finset_prod {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∏ a ∈ s, f a).natAbs = ∏ a ∈ s, (f a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Int.natAbs_mul, ih]

private theorem natAbs_units_zsmul (u : ℤˣ) (z : ℤ) :
    ((u : ℤ) * z).natAbs = z.natAbs := by
  rw [Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp u.isUnit, one_mul]

/-- **Hadamard Determinant Inequality ($\ell^1$ Form)** (Hadamard 1893):
for every $r \in \mathbb{N}$ and $M \in M_r(\mathbb{Z})$,
$|\det M| \le \prod_{j=1}^r \| M_{\bullet, j} \|_1$. -/
theorem hadamard_det_le_prod_colL1Norm {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    (M.det).natAbs ≤ ∏ j : Fin r, colL1Norm M j := by
  rw [Matrix.det_apply]
  calc (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ j : Fin r, M (σ j) j).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin r),
          (Equiv.Perm.sign σ • ∏ j : Fin r, M (σ j) j).natAbs :=
        natAbs_finset_sum_le Finset.univ _
    _ = ∑ σ : Equiv.Perm (Fin r), ∏ j : Fin r, (M (σ j) j).natAbs := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, smul_eq_mul, natAbs_units_zsmul, natAbs_finset_prod]
    _ = ∑ f ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin r) ↦ (σ : Fin r → Fin r)),
          ∏ j : Fin r, (M (f j) j).natAbs := by
        symm
        exact Finset.sum_image fun σ₁ _ σ₂ _ h ↦ Equiv.ext (congrFun h)
    _ ≤ ∑ f : Fin r → Fin r, ∏ j : Fin r, (M (f j) j).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∏ j : Fin r, colL1Norm M j := by
        dsimp only [colL1Norm]
        exact (Fintype.prod_sum fun j i ↦ (M i j).natAbs).symm

private theorem finset_nat_prod_le {α : Type*} (s : Finset α) (f g : α → ℕ)
    (hfg : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))

/-- **Hadamard Subdeterminant Minor Bound**: for any $D \in M_{m \times n}(\mathbb{Z})$ satisfying
`HasBoundedColNorm D Binc` and any $r \times r$ minor $(I, J)$ (`I : Fin r ↪ Fin m`,
`J : Fin r ↪ Fin n`), $|\det D_{I, J}| \le B_{\mathrm{inc}}^r$. -/
theorem hadamard_minor_le_pow {m n r Binc : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (hB : HasBoundedColNorm D Binc) (I : Fin r ↪ Fin m) (J : Fin r ↪ Fin n) :
    ((D.submatrix I J).det).natAbs ≤ Binc ^ r := by
  have hcol : ∀ j : Fin r, colL1Norm (D.submatrix I J) j ≤ Binc := fun j ↦ by
    dsimp only [colL1Norm, Matrix.submatrix_apply]
    have hmap : ∑ k : Fin r, (D (I k) (J j)).natAbs =
        ∑ i ∈ Finset.univ.map I, (D i (J j)).natAbs :=
      (Finset.sum_map Finset.univ I fun i ↦ (D i (J j)).natAbs).symm
    rw [hmap]
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) (hB (J j))
  calc ((D.submatrix I J).det).natAbs
      ≤ ∏ j : Fin r, colL1Norm (D.submatrix I J) j := hadamard_det_le_prod_colL1Norm _
    _ ≤ ∏ _j : Fin r, Binc := finset_nat_prod_le Finset.univ _ _ fun j _ ↦ hcol j
    _ = Binc ^ r := by simp

/-! ### 2. Integer Boundary Cokernels, Smith Normal Form, and Invariant-Factor Torsion Bounds -/

/-- Additive homomorphism $\mathbb{Z}^n \to_+ \mathbb{Z}^m$ defined by $w \mapsto D w$. -/
@[expose] def intBoundaryHom {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) :
    (Fin n → ℤ) →+ (Fin m → ℤ) :=
  (Matrix.mulVecLin D).toAddMonoidHom

/-- Integral boundary cokernel $\mathrm{coker}(D) = \mathbb{Z}^m / D(\mathbb{Z}^n)$. -/
@[expose] def IntBoundaryCoker {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) : Type :=
  (Fin m → ℤ) ⧸ (intBoundaryHom D).range

instance instAddCommGroupIntBoundaryCoker {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) :
    AddCommGroup (IntBoundaryCoker D) :=
  QuotientAddGroup.Quotient.addCommGroup (intBoundaryHom D).range

/-- Torsion subgroup $\mathrm{coker}(D)_{\mathrm{tors}} \le \mathrm{coker}(D)$ of finite-order
homology classes. -/
@[expose] def intCokerTorsion {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) :
    AddSubgroup (IntBoundaryCoker D) :=
  AddCommGroup.torsion (IntBoundaryCoker D)

/-- Smith normal form witness of rank $r$ for an $m \times n$ integer matrix: unimodular row/column
operations $U \in \mathrm{GL}_m(\mathbb{Z})$, $V \in \mathrm{GL}_n(\mathbb{Z})$, pivot embeddings
`rowEmbed : Fin r ↪ Fin m`, `colEmbed : Fin r ↪ Fin n`, and positive invariant factors
$d_1, \dots, d_r \in \mathbb{N}$. -/
@[ext]
structure SmithNormalDecomposition {m n : ℕ} (r : ℕ) where
  /-- Left unimodular row transformation $U \in \mathrm{GL}_m(\mathbb{Z})$. -/
  leftUnimod : Matrix.GeneralLinearGroup (Fin m) ℤ
  /-- Right unimodular column transformation $V \in \mathrm{GL}_n(\mathbb{Z})$. -/
  rightUnimod : Matrix.GeneralLinearGroup (Fin n) ℤ
  /-- Injective row pivot embedding $\mathrm{Fin}\, r \hookrightarrow \mathrm{Fin}\, m$. -/
  rowEmbed : Fin r ↪ Fin m
  /-- Injective column pivot embedding $\mathrm{Fin}\, r \hookrightarrow \mathrm{Fin}\, n$. -/
  colEmbed : Fin r ↪ Fin n
  /-- Smith invariant factors $d_1, \dots, d_r \in \mathbb{N}$ along the pivots. -/
  invFactor : Fin r → ℕ

/-- Rectangular Smith diagonal matrix $\sum_{k=1}^r d_k E_{\mathrm{row}(k), \mathrm{col}(k)} \in
M_{m \times n}(\mathbb{Z})$. -/
@[expose] def smithDiagMatrix {m n r : ℕ} (rowEmb : Fin r ↪ Fin m) (colEmb : Fin r ↪ Fin n)
    (d : Fin r → ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ ∑ k : Fin r, if rowEmb k = i ∧ colEmb k = j then (d k : ℤ) else 0

/-- Diagonal-form predicate for a Smith normal form decomposition: $d_k \ge 1$ for all $k$, and
$U D V = \mathrm{smithDiagMatrix}(d_1, \dots, d_r)$. -/
@[expose] def HasSmithDiagonalForm {m n r : ℕ} (D : Matrix (Fin m) (Fin n) ℤ)
    (S : SmithNormalDecomposition (m := m) (n := n) r) : Prop :=
  (∀ k : Fin r, 1 ≤ S.invFactor k) ∧
    S.leftUnimod.val * D * S.rightUnimod.val =
      smithDiagMatrix S.rowEmbed S.colEmbed S.invFactor

/-- Product $\prod_{k=1}^r d_k$ of the positive Smith invariant factors. -/
@[expose] def smithTorsionProduct {m n r : ℕ}
    (S : SmithNormalDecomposition (m := m) (n := n) r) : ℕ :=
  ∏ k : Fin r, S.invFactor k

/-- **Smith Invariant-Factor Minor Divisibility**: if `HasSmithDiagonalForm D S`, then
$\prod_{k=1}^r d_k$ divides $\det(D_{I, J})$ for **every** $r \times r$ minor $(I, J)$ of $D$. -/
theorem smithTorsionProduct_dvd_minor_det {m n r : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    {S : SmithNormalDecomposition (m := m) (n := n) r} (hS : HasSmithDiagonalForm D S)
    (I : Fin r ↪ Fin m) (J : Fin r ↪ Fin n) :
    (smithTorsionProduct S : ℤ) ∣ (D.submatrix I J).det := by
  let Uinv : Matrix (Fin m) (Fin m) ℤ := S.leftUnimod.inv
  let Vinv : Matrix (Fin n) (Fin n) ℤ := S.rightUnimod.inv
  have hD_eq : D = Uinv * smithDiagMatrix S.rowEmbed S.colEmbed S.invFactor * Vinv := by
    calc D = (1 : Matrix (Fin m) (Fin m) ℤ) * D * (1 : Matrix (Fin n) (Fin n) ℤ) := by
            rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Uinv * S.leftUnimod.val) * D * (S.rightUnimod.val * Vinv) := by
            rw [S.leftUnimod.inv_val, S.rightUnimod.val_inv]
      _ = Uinv * (S.leftUnimod.val * D * S.rightUnimod.val) * Vinv := by
            simp only [Matrix.mul_assoc]
      _ = Uinv * smithDiagMatrix S.rowEmbed S.colEmbed S.invFactor * Vinv := by rw [hS.2]
  let Aleft : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun a k ↦ Uinv (I a) (S.rowEmbed k)
  let Dmid : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal fun k ↦ (S.invFactor k : ℤ)
  let Bright : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun k b ↦ Vinv (S.colEmbed k) (J b)
  have hsub_eq : D.submatrix I J = Aleft * Dmid * Bright := by
    rw [hD_eq]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, smithDiagMatrix,
      Aleft, Dmid, Bright, Matrix.of_apply, Matrix.diagonal_apply]
    have hL : ∑ x : Fin n,
        (∑ y : Fin m, Uinv (I a) y *
          ∑ k : Fin r, (if S.rowEmbed k = y ∧ S.colEmbed k = x then (S.invFactor k : ℤ) else 0)) *
        Vinv x (J b) =
        ∑ k : Fin r, Uinv (I a) (S.rowEmbed k) * (S.invFactor k : ℤ) *
          Vinv (S.colEmbed k) (J b) := by
      trans ∑ x : Fin n, ∑ y : Fin m, ∑ k : Fin r,
          Uinv (I a) y *
            (if S.rowEmbed k = y ∧ S.colEmbed k = x then (S.invFactor k : ℤ) else 0) *
            Vinv x (J b)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      · rw [Finset.sum_comm]
        trans ∑ y : Fin m, ∑ k : Fin r, ∑ x : Fin n,
            Uinv (I a) y *
              (if S.rowEmbed k = y ∧ S.colEmbed k = x then (S.invFactor k : ℤ) else 0) *
              Vinv x (J b)
        · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single (S.rowEmbed k)]
          · rw [Finset.sum_eq_single (S.colEmbed k)]
            · simp
            · intro x _ hxk
              simp [hxk.symm]
            · exact fun habs ↦ absurd (Finset.mem_univ _) habs
          · intro y _ hyk
            exact Finset.sum_eq_zero fun x _ ↦ by simp [hyk.symm]
          · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    have hR : ∑ x : Fin r,
        (∑ y : Fin r, Uinv (I a) (S.rowEmbed y) *
          (if y = x then (S.invFactor y : ℤ) else 0)) * Vinv (S.colEmbed x) (J b) =
        ∑ k : Fin r, Uinv (I a) (S.rowEmbed k) * (S.invFactor k : ℤ) *
          Vinv (S.colEmbed k) (J b) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro y _ hyk
        simp [hyk]
      · exact fun habs ↦ absurd (Finset.mem_univ k) habs
    exact hL.trans hR.symm
  rw [hsub_eq, Matrix.det_mul, Matrix.det_mul]
  have hdet_mid : Dmid.det = (smithTorsionProduct S : ℤ) := by
    dsimp only [Dmid, smithTorsionProduct]
    rw [Matrix.det_diagonal, Nat.cast_prod]
  rw [hdet_mid]
  exact ⟨Aleft.det * Bright.det, by ring⟩

/-- **Hadamard–Smith Subdeterminant Bound**: for any matrix $D$ with valid rank-$r$ Smith
decomposition `S`, column bound `HasBoundedColNorm D Binc`, and nonzero $r \times r$ minor $(I, J)$,
$\prod_{k=1}^r d_k \le |\det D_{I, J}| \le B_{\mathrm{inc}}^r$; for simplicial $q$-cell boundaries
($r \le n = c_q$), $\prod_{k=1}^r d_k \le (q + 1)^r \le (q + 1)^{c_q}$. -/
theorem smithTorsionProduct_le_hadamard_and_simplex {m n r Binc q : ℕ}
    {D : Matrix (Fin m) (Fin n) ℤ} {S : SmithNormalDecomposition (m := m) (n := n) r}
    (hS : HasSmithDiagonalForm D S) (hB : HasBoundedColNorm D Binc)
    {I : Fin r ↪ Fin m} {J : Fin r ↪ Fin n} (hminor : (D.submatrix I J).det ≠ 0) :
    smithTorsionProduct S ≤ ((D.submatrix I J).det).natAbs ∧
      smithTorsionProduct S ≤ Binc ^ r ∧
      (IsSimplicialIncidenceMatrix q D → r ≤ n → smithTorsionProduct S ≤ (q + 1) ^ n) := by
  have hdvd_z := smithTorsionProduct_dvd_minor_det hS I J
  obtain ⟨c, hc⟩ := hdvd_z
  have hdvd_nat : smithTorsionProduct S ∣ ((D.submatrix I J).det).natAbs :=
    ⟨c.natAbs, by
      have h1 := congrArg Int.natAbs hc
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1⟩
  have hle_det : smithTorsionProduct S ≤ ((D.submatrix I J).det).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hminor) hdvd_nat
  have hle_B : ((D.submatrix I J).det).natAbs ≤ Binc ^ r := hadamard_minor_le_pow hB I J
  refine ⟨hle_det, le_trans hle_det hle_B, fun hsimp hrn ↦ ?_⟩
  have hcol_q := (simplicialIncidence_colNorm_bounds hsimp).1
  have hle_qr : ((D.submatrix I J).det).natAbs ≤ (q + 1) ^ r := hadamard_minor_le_pow hcol_q I J
  exact le_trans hle_det (le_trans hle_qr (Nat.pow_le_pow_right (by omega) hrn))

/-- Unimodular row and column transformations $U \in \mathrm{GL}_m(\mathbb{Z})$, $V \in
\mathrm{GL}_n(\mathbb{Z})$ induce an explicit additive isomorphism
$\mathrm{coker}(U D V) \simeq_+ \mathrm{coker}(D)$. -/
def intBoundaryCokerEquivOfUnimod {m n : ℕ} (U : Matrix.GeneralLinearGroup (Fin m) ℤ)
    (V : Matrix.GeneralLinearGroup (Fin n) ℤ) (D : Matrix (Fin m) (Fin n) ℤ) :
    IntBoundaryCoker (U.val * D * V.val) ≃+ IntBoundaryCoker D := by
  let mkD := QuotientAddGroup.mk' (intBoundaryHom D).range
  let mkUDV := QuotientAddGroup.mk' (intBoundaryHom (U.val * D * V.val)).range
  let fwdPre : (Fin m → ℤ) →+ IntBoundaryCoker D :=
    mkD.comp (Matrix.mulVecLin U.inv).toAddMonoidHom
  let bwdPre : (Fin m → ℤ) →+ IntBoundaryCoker (U.val * D * V.val) :=
    mkUDV.comp (Matrix.mulVecLin U.val).toAddMonoidHom
  have hfwd_ker : ∀ w ∈ (intBoundaryHom (U.val * D * V.val)).range, fwdPre w = 0 := by
    rintro _ ⟨x, rfl⟩
    change mkD (U.inv.mulVec ((U.val * D * V.val).mulVec x)) = 0
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨V.val.mulVec x, ?_⟩
    change D.mulVec (V.val.mulVec x) = U.inv.mulVec ((U.val * D * V.val).mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : U.inv * (U.val * D * V.val) = D * V.val := by
      calc U.inv * (U.val * D * V.val)
          = (U.inv * U.val) * D * V.val := by simp only [Matrix.mul_assoc]
        _ = D * V.val := by rw [U.inv_val, Matrix.one_mul]
    rw [hmat]
  have hbwd_ker : ∀ z ∈ (intBoundaryHom D).range, bwdPre z = 0 := by
    rintro _ ⟨y, rfl⟩
    change mkUDV (U.val.mulVec (D.mulVec y)) = 0
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨V.inv.mulVec y, ?_⟩
    change (U.val * D * V.val).mulVec (V.inv.mulVec y) = U.val.mulVec (D.mulVec y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : (U.val * D * V.val) * V.inv = U.val * D := by
      rw [Matrix.mul_assoc, V.val_inv, Matrix.mul_one]
    rw [hmat]
  let fwd := QuotientAddGroup.lift (intBoundaryHom (U.val * D * V.val)).range fwdPre hfwd_ker
  let bwd := QuotientAddGroup.lift (intBoundaryHom D).range bwdPre hbwd_ker
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun q ↦ by
        obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
        change mkUDV (U.val.mulVec (U.inv.mulVec v)) = mkUDV v
        rw [Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
      right_inv := fun q ↦ by
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
        change mkD (U.inv.mulVec (U.val.mulVec z)) = mkD z
        rw [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec]
      map_add' := fwd.map_add }

/-- Canonical rectangular Smith block matrix `diag(d_0, ..., d_{r-1}, 0, ..., 0)` of size $m \times
n$ for $r \le m$ and $r \le n$. -/
@[expose] def rectSmithBlock {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n) (d : Fin r → ℕ) :
    Matrix (Fin m) (Fin n) ℤ :=
  smithDiagMatrix (Fin.castLEEmb hrm) (Fin.castLEEmb hrn) d

private theorem rectSmithBlock_mulVec_lt {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (d : Fin r → ℕ) (w : Fin n → ℤ) {i : Fin m} (hi : i.val < r) :
    (rectSmithBlock hrm hrn d).mulVec w i =
      (d ⟨i.val, hi⟩ : ℤ) * w (Fin.castLE hrn ⟨i.val, hi⟩) := by
  dsimp only [rectSmithBlock, smithDiagMatrix, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply]
  let k0 : Fin r := ⟨i.val, hi⟩
  trans ∑ j : Fin n, (if j = Fin.castLE hrn k0 then (d k0 : ℤ) else 0) * w j
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single k0]
    · have hrow : Fin.castLEEmb hrm k0 = i := Fin.ext rfl
      by_cases hj : j = Fin.castLE hrn k0
      · have hcol : Fin.castLEEmb hrn k0 = j := Fin.ext (congrArg Fin.val hj).symm
        simp only [hrow, hcol, hj, and_self, ↓reduceIte]
      · have hcol : ¬ (Fin.castLEEmb hrn k0 = j) := fun hc ↦
          hj (Fin.ext (congrArg Fin.val hc).symm)
        simp only [hrow, hcol, hj, true_and, ↓reduceIte]
    · intro k _ hne
      have hrow_ne : ¬ (Fin.castLEEmb hrm k = i) := fun h ↦
        hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      simp only [hrow_ne, false_and, ↓reduceIte]
    · exact fun habs ↦ absurd (Finset.mem_univ k0) habs
  · rw [Finset.sum_eq_single (Fin.castLE hrn k0)]
    · simp only [↓reduceIte]
      rfl
    · intro j _ hj
      simp only [hj, ↓reduceIte, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private theorem rectSmithBlock_mulVec_ge {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (d : Fin r → ℕ) (w : Fin n → ℤ) {i : Fin m} (hi : ¬ i.val < r) :
    (rectSmithBlock hrm hrn d).mulVec w i = 0 := by
  dsimp only [rectSmithBlock, smithDiagMatrix, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hz : (∑ k : Fin r,
      if Fin.castLEEmb hrm k = i ∧ Fin.castLEEmb hrn k = j then (d k : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hrow_ne : ¬ (Fin.castLEEmb hrm k = i) := fun h ↦ hi (by
      have hv : k.val = i.val := congrArg Fin.val h
      omega)
    simp only [hrow_ne, false_and, ↓reduceIte]
  rw [hz, zero_mul]

private def quotAddEquivOfEq {A : Type*} [AddCommGroup A] {R S : AddSubgroup A} (h : R = S) :
    (A ⧸ R) ≃+ (A ⧸ S) :=
  h ▸ AddEquiv.refl (A ⧸ R)

/-- **Structure Theorem for Rectangular Smith Cokernels**:
$\mathrm{coker}(\mathrm{rectSmithBlock}\;d) \simeq_+ \bigl(\prod_{k=1}^r
\mathbb{Z}/d_k\mathbb{Z}\bigr) \times \mathbb{Z}^{m-r}$ whenever $d_k \ge 1$ for all $k$. -/
noncomputable def rectSmithBlockCokerEquiv {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {d : Fin r → ℕ} (hd : ∀ k : Fin r, 1 ≤ d k) :
    IntBoundaryCoker (rectSmithBlock hrm hrn d) ≃+
      ((∀ k : Fin r, ZMod (d k)) × (Fin (m - r) → ℤ)) := by
  let projHom : (Fin m → ℤ) →+ ((∀ k : Fin r, ZMod (d k)) × (Fin (m - r) → ℤ)) :=
    { toFun := fun v ↦
        (fun k ↦ (v (Fin.castLE hrm k) : ZMod (d k)),
          fun t ↦ v ⟨r + t.val, by omega⟩)
      map_zero' := Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ rfl)
      map_add' := fun u v ↦ Prod.ext (funext fun _ ↦ Int.cast_add _ _) (funext fun _ ↦ rfl) }
  have hsurj : Function.Surjective projHom := by
    rintro ⟨z, f⟩
    refine ⟨fun i ↦ if hi : i.val < r then ((z ⟨i.val, hi⟩).val : ℤ) else f ⟨i.val - r, by omega⟩,
      Prod.ext (funext fun k ↦ ?_) (funext fun t ↦ ?_)⟩
    · dsimp only [projHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hk : (Fin.castLE hrm k).val < r := k.isLt
      simp only [hk, ↓reduceDIte]
      have hne0 : NeZero (d k) := ⟨Nat.ne_of_gt (hd k)⟩
      rw [Int.cast_natCast]
      exact ZMod.natCast_zmod_val (z k)
    · dsimp only [projHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hnot : ¬ ((⟨r + t.val, by omega⟩ : Fin m).val < r) := by
        dsimp only
        omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  have hker : (intBoundaryHom (rectSmithBlock hrm hrn d)).range = projHom.ker := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      change projHom ((rectSmithBlock hrm hrn d).mulVec w) = 0
      refine Prod.ext (funext fun k ↦ ?_) (funext fun t ↦ ?_)
      · dsimp only [projHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hk_lt : (Fin.castLE hrm k).val < r := k.isLt
        rw [rectSmithBlock_mulVec_lt hrm hrn d w hk_lt]
        have hk_eq : (⟨(Fin.castLE hrm k).val, hk_lt⟩ : Fin r) = k := Fin.ext rfl
        rw [hk_eq, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
        rfl
      · dsimp only [projHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hnot : ¬ ((⟨r + t.val, by omega⟩ : Fin m).val < r) := by
          dsimp only
          omega
        exact rectSmithBlock_mulVec_ge hrm hrn d w hnot
    · intro hv
      have hv1 : ∀ k : Fin r, (v (Fin.castLE hrm k) : ZMod (d k)) = 0 :=
        fun k ↦ congrFun (congrArg Prod.fst hv) k
      have hv2 : ∀ t : Fin (m - r), v ⟨r + t.val, by omega⟩ = 0 :=
        fun t ↦ congrFun (congrArg Prod.snd hv) t
      refine ⟨fun j ↦ if hj : j.val < r then v ⟨j.val, by omega⟩ / (d ⟨j.val, hj⟩ : ℤ) else 0, ?_⟩
      ext i
      by_cases hi : i.val < r
      · let k : Fin r := ⟨i.val, hi⟩
        change (rectSmithBlock hrm hrn d).mulVec _ i = v i
        rw [rectSmithBlock_mulVec_lt hrm hrn d _ hi]
        have hj_lt : (Fin.castLE hrn ⟨i.val, hi⟩).val < r := hi
        simp only [hj_lt, ↓reduceDIte]
        have hk_eq : (⟨(Fin.castLE hrn ⟨i.val, hi⟩).val, hj_lt⟩ : Fin r) = k := Fin.ext rfl
        have hi_eq : (⟨(Fin.castLE hrn ⟨i.val, hi⟩).val, by omega⟩ : Fin m) = i := Fin.ext rfl
        rw [hk_eq, hi_eq]
        have hdvd : (d k : ℤ) ∣ v (Fin.castLE hrm k) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hv1 k)
        have hveq : v (Fin.castLE hrm k) = v i := congrArg v (Fin.ext rfl)
        rw [hveq] at hdvd
        exact Int.mul_ediv_cancel' hdvd
      · change (rectSmithBlock hrm hrn d).mulVec _ i = v i
        rw [rectSmithBlock_mulVec_ge hrm hrn d _ hi]
        have h0 := hv2 ⟨i.val - r, by omega⟩
        have hieq : (⟨r + (⟨i.val - r, by omega⟩ : Fin (m - r)).val, by omega⟩ : Fin m) = i := by
          apply Fin.ext
          dsimp only
          omega
        rw [hieq] at h0
        exact h0.symm
  exact (quotAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective projHom hsurj)

private theorem torsion_equiv_natCard {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) :
    Nat.card ↥(AddCommGroup.torsion A) = Nat.card ↥(AddCommGroup.torsion B) := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, ?_⟩
      invFun := fun y ↦ ⟨e.symm y.1, ?_⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  · obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk_pos, by rw [← map_nsmul, hk0, map_zero]⟩
  · obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp y.2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk_pos, by rw [← map_nsmul, hk0, map_zero]⟩

/-- **Exact Cardinality of the Integer Cokernel Torsion Subgroup**:
for any $D \in M_{m \times n}(\mathbb{Z})$ admitting a standard-block Smith normal form
$U D V = \mathrm{rectSmithBlock}(d_1, \dots, d_r)$ with $d_k \ge 1$,
$|\mathrm{coker}(D)_{\mathrm{tors}}| = \prod_{k=1}^r d_k$. -/
theorem smith_coker_torsion_natCard_eq {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {D : Matrix (Fin m) (Fin n) ℤ} {U : Matrix.GeneralLinearGroup (Fin m) ℤ}
    {V : Matrix.GeneralLinearGroup (Fin n) ℤ} {d : Fin r → ℕ}
    (hd : ∀ k : Fin r, 1 ≤ d k) (hUDV : U.val * D * V.val = rectSmithBlock hrm hrn d) :
    Nat.card ↥(intCokerTorsion D) = ∏ k : Fin r, d k := by
  have heq1 : Nat.card ↥(intCokerTorsion D) =
      Nat.card ↥(intCokerTorsion (rectSmithBlock hrm hrn d)) := by
    rw [← hUDV]
    exact (torsion_equiv_natCard (intBoundaryCokerEquivOfUnimod U V D)).symm
  rw [heq1, intCokerTorsion, torsion_equiv_natCard (rectSmithBlockCokerEquiv hrm hrn hd)]
  let P := ∏ k : Fin r, d k
  have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ hd k
  let eTors : ↥(AddCommGroup.torsion ((∀ k : Fin r, ZMod (d k)) × (Fin (m - r) → ℤ))) ≃
      (∀ k : Fin r, ZMod (d k)) :=
    { toFun := fun x ↦ x.1.1
      invFun := fun z ↦ ⟨(z, 0), isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨P, hP_pos, by
        refine Prod.ext (funext fun k ↦ ?_) rfl
        change P • z k = 0
        dsimp only [P]
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ k)
        rw [nsmul_eq_mul, hq, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]⟩⟩
      left_inv := fun x ↦ by
        obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
        have hf0 : x.1.2 = 0 := by
          ext t
          have ht : k • x.1.2 t = 0 := congrFun (congrArg Prod.snd hk0) t
          rw [nsmul_eq_mul] at ht
          have hk_ne : (k : ℤ) ≠ 0 := by omega
          exact (mul_eq_zero.mp ht).resolve_left hk_ne
        exact Subtype.ext (Prod.ext rfl hf0.symm)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eTors, Nat.card_pi]
  exact Finset.prod_congr rfl fun k _ ↦ Nat.card_zmod (d k)

/-- **Combined Hadamard–Smith Cokernel Torsion Theorem** (Gabber–Soulé; Ash–McConnell):
for any integer boundary matrix $D \in M_{m \times n}(\mathbb{Z})$ with rank-$r$ Smith normal form
($r \le m, n$), nonzero $r \times r$ minor $(I, J)$, and column norm $\le B_{\mathrm{inc}}$,
$|\mathrm{coker}(D)_{\mathrm{tors}}| \le B_{\mathrm{inc}}^r$; for simplicial $q$-cell boundaries,
$|\mathrm{coker}(D)_{\mathrm{tors}}| \le (q + 1)^n$. -/
theorem smith_coker_torsion_le_hadamard {m n r Binc q : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {D : Matrix (Fin m) (Fin n) ℤ} {U : Matrix.GeneralLinearGroup (Fin m) ℤ}
    {V : Matrix.GeneralLinearGroup (Fin n) ℤ} {d : Fin r → ℕ}
    (hd : ∀ k : Fin r, 1 ≤ d k) (hUDV : U.val * D * V.val = rectSmithBlock hrm hrn d)
    (hB : HasBoundedColNorm D Binc) {I : Fin r ↪ Fin m} {J : Fin r ↪ Fin n}
    (hminor : (D.submatrix I J).det ≠ 0) :
    Nat.card ↥(intCokerTorsion D) ≤ Binc ^ r ∧
      (IsSimplicialIncidenceMatrix q D → Nat.card ↥(intCokerTorsion D) ≤ (q + 1) ^ n) := by
  let S : SmithNormalDecomposition (m := m) (n := n) r :=
    ⟨U, V, Fin.castLEEmb hrm, Fin.castLEEmb hrn, d⟩
  have hvalid : HasSmithDiagonalForm D S := ⟨hd, hUDV⟩
  have hcard := smith_coker_torsion_natCard_eq hrm hrn hd hUDV
  have hhad := smithTorsionProduct_le_hadamard_and_simplex (q := q) hvalid hB hminor
  change Nat.card ↥(intCokerTorsion D) ≤ Binc ^ r ∧ _
  rw [hcard]
  exact ⟨hhad.2.1, fun hsimp ↦ hhad.2.2 hsimp hrn⟩

/-! ### 3. Two-Step Integer Chain Homology and Equivariant Voronoï Cellular Complexes -/

/-- Cycle subgroup $\ker(D_{\mathrm{out}}) \le \mathbb{Z}^m$ of an integer differential matrix
$D_{\mathrm{out}} \in M_{k \times m}(\mathbb{Z})$. -/
@[expose] def intCycleSubgroup {k m : ℕ} (Dout : Matrix (Fin k) (Fin m) ℤ) :
    AddSubgroup (Fin m → ℤ) :=
  (intBoundaryHom Dout).ker

/-- Boundary subgroup $\mathrm{im}(D_{\mathrm{in}}) \cap \ker(D_{\mathrm{out}}) \le
\ker(D_{\mathrm{out}})$ pulled back along the cycle inclusion. -/
@[expose] def intImageInCycles {k m n : ℕ} (Dout : Matrix (Fin k) (Fin m) ℤ)
    (Din : Matrix (Fin m) (Fin n) ℤ) : AddSubgroup ↥(intCycleSubgroup Dout) :=
  (intBoundaryHom Din).range.comap (intCycleSubgroup Dout).subtype

/-- Integral chain homology group $H(D_{\mathrm{out}}, D_{\mathrm{in}}) = \ker(D_{\mathrm{out}}) /
(\mathrm{im}(D_{\mathrm{in}}) \cap \ker(D_{\mathrm{out}}))$ of a two-step integer chain complex
$\mathbb{Z}^n \xrightarrow{D_{\mathrm{in}}} \mathbb{Z}^m \xrightarrow{D_{\mathrm{out}}}
\mathbb{Z}^k$. -/
@[expose] def IntChainHomology {k m n : ℕ} (Dout : Matrix (Fin k) (Fin m) ℤ)
    (Din : Matrix (Fin m) (Fin n) ℤ) : Type :=
  ↥(intCycleSubgroup Dout) ⧸ intImageInCycles Dout Din

instance instAddCommGroupIntChainHomology {k m n : ℕ} (Dout : Matrix (Fin k) (Fin m) ℤ)
    (Din : Matrix (Fin m) (Fin n) ℤ) : AddCommGroup (IntChainHomology Dout Din) :=
  QuotientAddGroup.Quotient.addCommGroup (intImageInCycles Dout Din)

/-- Canonical inclusion homomorphism $H(D_{\mathrm{out}}, D_{\mathrm{in}}) \to_+
\mathrm{coker}(D_{\mathrm{in}})$ induced by $\ker(D_{\mathrm{out}}) \hookrightarrow \mathbb{Z}^m$.
-/
@[expose] def intChainHomologyToCoker {k m n : ℕ} (Dout : Matrix (Fin k) (Fin m) ℤ)
    (Din : Matrix (Fin m) (Fin n) ℤ) :
    IntChainHomology Dout Din →+ IntBoundaryCoker Din :=
  QuotientAddGroup.lift (intImageInCycles Dout Din)
    ((QuotientAddGroup.mk' (intBoundaryHom Din).range).comp (intCycleSubgroup Dout).subtype)
    (fun z hz ↦ (QuotientAddGroup.eq_zero_iff z.1).mpr hz)

/-- The canonical homomorphism $H(D_{\mathrm{out}}, D_{\mathrm{in}}) \to_+
\mathrm{coker}(D_{\mathrm{in}})$ is always injective. -/
theorem intChainHomologyToCoker_injective {k m n : ℕ} (Dout : Matrix (Fin k) (Fin m) ℤ)
    (Din : Matrix (Fin m) (Fin n) ℤ) :
    Function.Injective (intChainHomologyToCoker Dout Din) := by
  intro q₁ q₂ h12
  obtain ⟨z₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
  obtain ⟨z₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
  have hsub : QuotientAddGroup.mk' (intBoundaryHom Din).range (z₁.1 - z₂.1) = 0 := by
    change QuotientAddGroup.mk' (intBoundaryHom Din).range (z₁.1) -
      QuotientAddGroup.mk' (intBoundaryHom Din).range (z₂.1) = 0
    exact sub_eq_zero.mpr h12
  have hmem : z₁ - z₂ ∈ intImageInCycles Dout Din :=
    (QuotientAddGroup.eq_zero_iff (z₁.1 - z₂.1)).mp hsub
  exact sub_eq_zero.mp
    (map_sub (QuotientAddGroup.mk' (intImageInCycles Dout Din)) z₁ z₂ ▸
      (QuotientAddGroup.eq_zero_iff (z₁ - z₂)).mpr hmem)

/-- **Homology–Cokernel Torsion Isomorphism**: in any two-step integer chain complex
$\mathbb{Z}^n \xrightarrow{D_{\mathrm{in}}} \mathbb{Z}^m \xrightarrow{D_{\mathrm{out}}}
\mathbb{Z}^k$ with $D_{\mathrm{out}} D_{\mathrm{in}} = 0$, torsion-freeness of $\mathbb{Z}^k$ forces
every torsion class in $\mathrm{coker}(D_{\mathrm{in}})$ to be represented by a cycle in
$\ker(D_{\mathrm{out}})$, giving a canonical additive isomorphism
$H(D_{\mathrm{out}}, D_{\mathrm{in}})_{\mathrm{tors}} \simeq_+
\mathrm{coker}(D_{\mathrm{in}})_{\mathrm{tors}}$. -/
noncomputable def intChainHomologyTorsionEquiv {k m n : ℕ}
    {Dout : Matrix (Fin k) (Fin m) ℤ} {Din : Matrix (Fin m) (Fin n) ℤ}
    (hcomp : Dout * Din = 0) :
    ↥(AddCommGroup.torsion (IntChainHomology Dout Din)) ≃+ ↥(intCokerTorsion Din) := by
  let fHom : ↥(AddCommGroup.torsion (IntChainHomology Dout Din)) →+ ↥(intCokerTorsion Din) :=
    { toFun := fun x ↦ ⟨intChainHomologyToCoker Dout Din x.1, by
        obtain ⟨t, ht_pos, ht0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨t, ht_pos, by rw [← map_nsmul, ht0, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
  have hinj : Function.Injective fHom := fun a b hab ↦
    Subtype.ext (intChainHomologyToCoker_injective Dout Din (congrArg Subtype.val hab))
  have hsurj : Function.Surjective fHom := fun y ↦ by
    obtain ⟨z, hz_eq⟩ := QuotientAddGroup.mk_surjective y.1
    obtain ⟨t, ht_pos, ht0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp y.2
    have htz_mem : t • z ∈ (intBoundaryHom Din).range := by
      apply (QuotientAddGroup.eq_zero_iff (t • z)).mp
      have hz_mk' : QuotientAddGroup.mk' (intBoundaryHom Din).range z = y.1 := hz_eq
      change QuotientAddGroup.mk' (intBoundaryHom Din).range (t • z) = 0
      rw [map_nsmul, hz_mk']
      exact ht0
    obtain ⟨w, hw⟩ := htz_mem
    have hz_ker : z ∈ intCycleSubgroup Dout := by
      change Dout.mulVec z = 0
      ext i
      have hti : (t • Dout.mulVec z) i = 0 := by
        have hvec : t • Dout.mulVec z = 0 := by
          calc t • Dout.mulVec z
              = Dout.mulVec (t • z) := (map_nsmul (Matrix.mulVecLin Dout) t z).symm
            _ = Dout.mulVec (Din.mulVec w) := by rw [← hw]; rfl
            _ = (Dout * Din).mulVec w := Matrix.mulVec_mulVec w Dout Din
            _ = 0 := by rw [hcomp, Matrix.zero_mulVec]
        exact congrFun hvec i
      change (t : ℤ) * (Dout.mulVec z i) = 0 at hti
      have ht_ne : (t : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hti).resolve_left ht_ne
    let zc : ↥(intCycleSubgroup Dout) := ⟨z, hz_ker⟩
    let qz : IntChainHomology Dout Din := QuotientAddGroup.mk' (intImageInCycles Dout Din) zc
    have hqz_tors : qz ∈ AddCommGroup.torsion (IntChainHomology Dout Din) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨t, ht_pos, by
        change (t • (QuotientAddGroup.mk' (intImageInCycles Dout Din) zc :
          ↥(intCycleSubgroup Dout) ⧸ intImageInCycles Dout Din)) = 0
        rw [← map_nsmul]
        exact (QuotientAddGroup.eq_zero_iff (t • zc)).mpr ⟨w, hw⟩⟩
    exact ⟨⟨qz, hqz_tors⟩, Subtype.ext hz_eq⟩
  exact AddEquiv.ofBijective fHom ⟨hinj, hsurj⟩

/-- **Hadamard–Smith Chain Homology Torsion Bound**: for any two-step integer chain complex
$\mathbb{Z}^n \xrightarrow{D_{\mathrm{in}}} \mathbb{Z}^m \xrightarrow{D_{\mathrm{out}}}
\mathbb{Z}^k$ with $D_{\mathrm{out}} D_{\mathrm{in}} = 0$, rank-$r$ Smith normal form of
$D_{\mathrm{in}}$ ($r \le m, n$), nonzero $r \times r$ minor, and column norm bounded by
$B_{\mathrm{inc}}$, $|H(D_{\mathrm{out}}, D_{\mathrm{in}})_{\mathrm{tors}}| = \prod_{j=1}^r d_j \le
B_{\mathrm{inc}}^r$ (and $\le (q + 1)^n$ for simplicial $q$-cell boundaries). -/
theorem chain_homology_torsion_le_hadamard {k m n r Binc q : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {Dout : Matrix (Fin k) (Fin m) ℤ} {Din : Matrix (Fin m) (Fin n) ℤ}
    (hcomp : Dout * Din = 0)
    {U : Matrix.GeneralLinearGroup (Fin m) ℤ} {V : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, 1 ≤ d j)
    (hUDV : U.val * Din * V.val = rectSmithBlock hrm hrn d)
    (hB : HasBoundedColNorm Din Binc) {I : Fin r ↪ Fin m} {J : Fin r ↪ Fin n}
    (hminor : (Din.submatrix I J).det ≠ 0) :
    Nat.card ↥(AddCommGroup.torsion (IntChainHomology Dout Din)) = ∏ j : Fin r, d j ∧
      Nat.card ↥(AddCommGroup.torsion (IntChainHomology Dout Din)) ≤ Binc ^ r ∧
      (IsSimplicialIncidenceMatrix q Din →
        Nat.card ↥(AddCommGroup.torsion (IntChainHomology Dout Din)) ≤ (q + 1) ^ n) := by
  have heqv := Nat.card_congr (intChainHomologyTorsionEquiv hcomp).toEquiv
  have hcoker_eq := smith_coker_torsion_natCard_eq hrm hrn hd hUDV
  have hcoker_le := smith_coker_torsion_le_hadamard (q := q) hrm hrn hd hUDV hB hminor
  rw [heqv]
  exact ⟨hcoker_eq, hcoker_le.1, hcoker_le.2⟩

/-- Finite-dimensional cellular complex data on an Ash–Voronoï spine $W_N(F)$, recording the top
spine dimension, orbit counts $c_q$ of $q$-cells, and integer incidence boundary matrices
$\partial_{q+1} : \mathbb{Z}^{c_{q+1}} \to \mathbb{Z}^{c_q}$. -/
@[ext]
structure EquivariantVoronoiComplex where
  /-- Top cellular dimension $\dim W_N(F)$ of the Voronoï spine. -/
  spineDim : ℕ
  /-- Number $c_q$ of $\Gamma$-orbits of $q$-cells in degree $q$. -/
  cellOrbits : ℕ → ℕ
  /-- Cellular boundary matrix $\partial_{q+1} : \mathbb{Z}^{c_{q+1}} \to \mathbb{Z}^{c_q}$. -/
  boundaryMat : ∀ q : ℕ, Matrix (Fin (cellOrbits q)) (Fin (cellOrbits (q + 1))) ℤ

/-- Chain-complex, dimension-cutoff, and simplicial face-incidence conditions on an
`EquivariantVoronoiComplex`. -/
@[expose] def IsEquivariantChainComplex (C : EquivariantVoronoiComplex) : Prop :=
  (∀ q : ℕ, C.spineDim < q → C.cellOrbits q = 0) ∧
    (∀ q : ℕ, C.boundaryMat q * C.boundaryMat (q + 1) = 0) ∧
    ∀ q : ℕ, IsSimplicialIncidenceMatrix (q + 1) (C.boundaryMat q)

/-- **Rational Collapse of Finite-Stabilizer Homology** ($H_q(\Gamma_\sigma, \mathbb{Q}_\sigma) = 0$
for $q \ge 1$): in any $\mathbb{Q}$-vector space $V$, any element annihilated by multiplication by a
positive stabilizer order $m = |\Gamma_\sigma| \ge 1$ (via finite-group transfer-restriction
$\mathrm{tr} \circ \mathrm{res} = m \cdot \mathrm{id}$) vanishes identically. -/
theorem ratModule_eq_zero_of_pos_nsmul {V : Type*} [AddCommGroup V] [Module ℚ V]
    {m : ℕ} (hm : 1 ≤ m) {v : V} (hv : m • v = 0) : v = 0 := by
  have hrat : (m : ℚ) • v = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  have hne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := congrArg (fun w : V ↦ (m : ℚ)⁻¹ • w) hrat
  simpa [smul_smul, inv_mul_cancel₀ hne] using h1

/-! ### 4. Cellular Homology and Single-Exponential Voronoï Discriminant Bounds -/

/-- Degree-$q$ integral cellular homology $H_q^{\mathrm{cell}}(C; \mathbb{Z})$ of an
`EquivariantVoronoiComplex` $C$. -/
@[expose] def IntVoronoiCellularHomology (C : EquivariantVoronoiComplex) : ℕ → Type
  | 0 => IntChainHomology (0 : Matrix (Fin 0) (Fin (C.cellOrbits 0)) ℤ) (C.boundaryMat 0)
  | p + 1 => IntChainHomology (C.boundaryMat p) (C.boundaryMat (p + 1))

instance instAddCommGroupIntVoronoiCellularHomology (C : EquivariantVoronoiComplex) :
    ∀ q : ℕ, AddCommGroup (IntVoronoiCellularHomology C q)
  | 0 => inferInstanceAs
      (AddCommGroup
        (IntChainHomology (0 : Matrix (Fin 0) (Fin (C.cellOrbits 0)) ℤ) (C.boundaryMat 0)))
  | p + 1 => inferInstanceAs
      (AddCommGroup (IntChainHomology (C.boundaryMat p) (C.boundaryMat (p + 1))))

/-- Rational boundary linear map $\mathbb{Q}^n \to_{\mathbb{Q}} \mathbb{Q}^m$ induced by an integer
matrix $D \in M_{m \times n}(\mathbb{Z})$. -/
@[expose] def ratBoundaryLin {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
  Matrix.mulVecLin (D.map Int.cast)

/-- Degree-$q$ outgoing rational differential $\partial_q^{\mathbb{Q}}$ of an
`EquivariantVoronoiComplex` ($0$ at $q = 0$, and $\partial_p^{\mathbb{Q}}$ at $q = p + 1$). -/
@[expose] def ratOutgoingLin (C : EquivariantVoronoiComplex) :
    ∀ q : ℕ,
      (Fin (C.cellOrbits q) → ℚ) →ₗ[ℚ]
        (Fin (match q with | 0 => 0 | p + 1 => C.cellOrbits p) → ℚ)
  | 0 => 0
  | p + 1 => ratBoundaryLin (C.boundaryMat p)

/-- Degree-$q$ rational cellular homology $H_q^{\mathrm{cell}}(C; \mathbb{Q}) =
\ker(\partial_q^{\mathbb{Q}}) / (\mathrm{im}(\partial_{q+1}^{\mathbb{Q}}) \cap
\ker(\partial_q^{\mathbb{Q}}))$. -/
@[expose] def RatVoronoiCellularHomology (C : EquivariantVoronoiComplex) (q : ℕ) : Type :=
  ↥(LinearMap.ker (ratOutgoingLin C q)) ⧸
    ((LinearMap.range (ratBoundaryLin (C.boundaryMat q))).comap
      (LinearMap.ker (ratOutgoingLin C q)).subtype)

instance instAddCommGroupRatVoronoiCellularHomology (C : EquivariantVoronoiComplex) (q : ℕ) :
    AddCommGroup (RatVoronoiCellularHomology C q) :=
  Submodule.Quotient.addCommGroup _

instance instModuleRatVoronoiCellularHomology (C : EquivariantVoronoiComplex) (q : ℕ) :
    Module ℚ (RatVoronoiCellularHomology C q) :=
  Submodule.Quotient.module _

/-- **Cellular Rational Betti Dimension Bound**: for every `C : EquivariantVoronoiComplex` and
degree $q$, $\dim_{\mathbb{Q}} H_q^{\mathrm{cell}}(C; \mathbb{Q}) \le c_q(C)$. -/
theorem finrank_ratVoronoiCellularHomology_le (C : EquivariantVoronoiComplex) (q : ℕ) :
    Module.finrank ℚ (RatVoronoiCellularHomology C q) ≤ C.cellOrbits q := by
  calc Module.finrank ℚ (RatVoronoiCellularHomology C q)
      ≤ Module.finrank ℚ ↥(LinearMap.ker (ratOutgoingLin C q)) :=
        Submodule.finrank_quotient_le _
    _ ≤ Module.finrank ℚ (Fin (C.cellOrbits q) → ℚ) :=
        Submodule.finrank_le _
    _ = C.cellOrbits q := Module.finrank_fin_fun ℚ

/-- Single-exponential cellular log-torsion bound $\log(q + 2) \cdot \mathrm{voronoiCellExpBound}$
governing $\log |H_q^{\mathrm{cell}}(C; \mathbb{Z})_{\mathrm{tors}}|$. -/
noncomputable def voronoiCellularHomologyCap (P : VoronoiDiscriminantCap)
    (q d N discAbs : ℕ) : ℝ :=
  Real.log (q + 2 : ℝ) * voronoiCellExpBound P d N discAbs

private theorem log_nat_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hab)

private theorem intVoronoiCellularHomology_torsion_equiv (C : EquivariantVoronoiComplex)
    (hC : IsEquivariantChainComplex C) (q : ℕ) :
    Nat.card ↥(AddCommGroup.torsion (IntVoronoiCellularHomology C q)) =
      Nat.card ↥(intCokerTorsion (C.boundaryMat q)) := by
  cases q with
  | zero =>
    have hcomp : (0 : Matrix (Fin 0) (Fin (C.cellOrbits 0)) ℤ) * C.boundaryMat 0 = 0 :=
      Matrix.zero_mul _
    exact Nat.card_congr (intChainHomologyTorsionEquiv hcomp).toEquiv
  | succ p =>
    exact Nat.card_congr (intChainHomologyTorsionEquiv (hC.2.1 p)).toEquiv

/-- **Explicit Voronoï Cellular Betti and Log-Torsion Bounds** (Borel–Serre 1973; Gabber–Soulé):
for an `EquivariantVoronoiComplex` $C$ whose cell-orbit counts in degrees $q$ and $q + 1$ are
bounded by `voronoiCellExpBound P d N discAbs`:
1. $\dim_{\mathbb{Q}} H_q^{\mathrm{cell}}(C; \mathbb{Q}) \le \exp(C (d N)^B \log(2 |D_F|))$, and
   vanishes identically when $q > \dim W_N(F)$;
2. When $\partial_{q+1} = C.\mathrm{boundaryMat}\;q$ admits a rank-$r$ Smith normal form with a
   nonzero $r \times r$ minor, $\log |H_q^{\mathrm{cell}}(C; \mathbb{Z})_{\mathrm{tors}}| \le
   \log(q + 2) \cdot \exp(C (d N)^B \log(2 |D_F|))$. -/
theorem voronoi_cellular_betti_and_log_torsion_bounds {C : EquivariantVoronoiComplex}
    (hC : IsEquivariantChainComplex C) {q r : ℕ}
    (hrm : r ≤ C.cellOrbits q) (hrn : r ≤ C.cellOrbits (q + 1))
    {U : Matrix.GeneralLinearGroup (Fin (C.cellOrbits q)) ℤ}
    {V : Matrix.GeneralLinearGroup (Fin (C.cellOrbits (q + 1))) ℤ}
    {invF : Fin r → ℕ} (hinvF : ∀ k : Fin r, 1 ≤ invF k)
    (hUDV : U.val * C.boundaryMat q * V.val = rectSmithBlock hrm hrn invF)
    {I : Fin r ↪ Fin (C.cellOrbits q)} {J : Fin r ↪ Fin (C.cellOrbits (q + 1))}
    (hminor : ((C.boundaryMat q).submatrix I J).det ≠ 0)
    {P : VoronoiDiscriminantCap} {d N discAbs : ℕ}
    (hcells_q : (C.cellOrbits q : ℝ) ≤ voronoiCellExpBound P d N discAbs)
    (hcells_q1 : (C.cellOrbits (q + 1) : ℝ) ≤ voronoiCellExpBound P d N discAbs) :
    (Module.finrank ℚ (RatVoronoiCellularHomology C q) : ℝ) ≤
        voronoiCellExpBound P d N discAbs ∧
      (C.spineDim < q → Module.finrank ℚ (RatVoronoiCellularHomology C q) = 0) ∧
      Real.log (Nat.card ↥(AddCommGroup.torsion (IntVoronoiCellularHomology C q)) : ℝ) ≤
        voronoiCellularHomologyCap P q d N discAbs := by
  have hfr_le := finrank_ratVoronoiCellularHomology_le C q
  have hbetti : (Module.finrank ℚ (RatVoronoiCellularHomology C q) : ℝ) ≤
      voronoiCellExpBound P d N discAbs :=
    le_trans (Nat.cast_le.mpr hfr_le) hcells_q
  have hvanish : C.spineDim < q → Module.finrank ℚ (RatVoronoiCellularHomology C q) = 0 :=
    fun hgt ↦ by
      have hc0 := hC.1 q hgt
      omega
  refine ⟨hbetti, hvanish, ?_⟩
  have hcard_eq := intVoronoiCellularHomology_torsion_equiv C hC q
  have hsimp := hC.2.2 q
  have hcol := (simplicialIncidence_colNorm_bounds hsimp).1
  have hcoker := smith_coker_torsion_le_hadamard (q := q + 1) hrm hrn hinvF hUDV hcol hminor
  have htors_le :
      Nat.card ↥(AddCommGroup.torsion (IntVoronoiCellularHomology C q)) ≤
        (q + 2) ^ (C.cellOrbits (q + 1)) := by
    rw [hcard_eq]
    exact hcoker.2 hsimp
  have htors_pos :
      1 ≤ Nat.card ↥(AddCommGroup.torsion (IntVoronoiCellularHomology C q)) := by
    rw [hcard_eq, smith_coker_torsion_natCard_eq hrm hrn hinvF hUDV]
    exact Finset.one_le_prod fun k _ ↦ hinvF k
  have hlog1 := log_nat_le_of_le htors_pos htors_le
  rw [Nat.cast_pow, Real.log_pow] at hlog1
  have hcast : ((q + 2 : ℕ) : ℝ) = (q : ℝ) + 2 := by
    push_cast
    ring
  rw [hcast] at hlog1
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) + 2) :=
    Real.log_nonneg (by
      have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith)
  have hmul := mul_le_mul_of_nonneg_left hcells_q1 hlog_nn
  dsimp only [voronoiCellularHomologyCap]
  linarith

/-- **Single-Exponential Discriminant Form** (Soulé 1979; Gabber–Soulé):
under the hypotheses of `voronoi_cellular_betti_and_log_torsion_bounds` with $C \ge 0$ and
$|D_F| \ge 1$, both $\dim_{\mathbb{Q}} H_q^{\mathrm{cell}}(C; \mathbb{Q})$ and
$\log |H_q^{\mathrm{cell}}(C; \mathbb{Z})_{\mathrm{tors}}|$ are bounded above by the explicit
single exponential $\exp\bigl((C + \log(q + 2) / \log 2)(d N + 1)^B \log(2 |D_F|)\bigr)$. -/
theorem voronoi_cellular_single_exp_discriminant_bound {C : EquivariantVoronoiComplex}
    (hC : IsEquivariantChainComplex C) {q r : ℕ}
    (hrm : r ≤ C.cellOrbits q) (hrn : r ≤ C.cellOrbits (q + 1))
    {U : Matrix.GeneralLinearGroup (Fin (C.cellOrbits q)) ℤ}
    {V : Matrix.GeneralLinearGroup (Fin (C.cellOrbits (q + 1))) ℤ}
    {invF : Fin r → ℕ} (hinvF : ∀ k : Fin r, 1 ≤ invF k)
    (hUDV : U.val * C.boundaryMat q * V.val = rectSmithBlock hrm hrn invF)
    {I : Fin r ↪ Fin (C.cellOrbits q)} {J : Fin r ↪ Fin (C.cellOrbits (q + 1))}
    (hminor : ((C.boundaryMat q).submatrix I J).det ≠ 0)
    {P : VoronoiDiscriminantCap} {d N discAbs : ℕ} (hP : 0 ≤ P.constFactor)
    (hdisc : 1 ≤ discAbs)
    (hcells_q : (C.cellOrbits q : ℝ) ≤ voronoiCellExpBound P d N discAbs)
    (hcells_q1 : (C.cellOrbits (q + 1) : ℝ) ≤ voronoiCellExpBound P d N discAbs) :
    (Module.finrank ℚ (RatVoronoiCellularHomology C q) : ℝ) ≤
      Real.exp ((P.constFactor + Real.log (q + 2 : ℝ) / Real.log 2) *
        ((d * N + 1 : ℝ) ^ P.degRankExp) * Real.log (2 * (discAbs : ℝ))) ∧
    Real.log (Nat.card ↥(AddCommGroup.torsion (IntVoronoiCellularHomology C q)) : ℝ) ≤
      Real.exp ((P.constFactor + Real.log (q + 2 : ℝ) / Real.log 2) *
        ((d * N + 1 : ℝ) ^ P.degRankExp) * Real.log (2 * (discAbs : ℝ))) := by
  have hbase := voronoi_cellular_betti_and_log_torsion_bounds hC hrm hrn hinvF hUDV hminor
    hcells_q hcells_q1
  have hq2_pos : (0 : ℝ) < (q + 2 : ℝ) := by positivity
  have hq2_ge1 : (1 : ℝ) ≤ (q + 2 : ℝ) := by
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have hlogq2_nn : 0 ≤ Real.log (q + 2 : ℝ) := Real.log_nonneg hq2_ge1
  have hlog2 : Real.log 2 ≤ Real.log (2 * (discAbs : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have hd1 : (1 : ℝ) ≤ (discAbs : ℝ) := Nat.one_le_cast.mpr hdisc
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_nn : 0 ≤ Real.log (q + 2 : ℝ) / Real.log 2 := div_nonneg hlogq2_nn hlog2_pos.le
  have hC'_nn : 0 ≤ P.constFactor + Real.log (q + 2 : ℝ) / Real.log 2 := by linarith
  have hpow_le : (d * N : ℝ) ^ P.degRankExp ≤ (d * N + 1 : ℝ) ^ P.degRankExp :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hlogD_nn : 0 ≤ Real.log (2 * (discAbs : ℝ)) := by linarith
  refine ⟨?_, ?_⟩
  · have hexp_mono : voronoiCellExpBound P d N discAbs ≤
        Real.exp ((P.constFactor + Real.log (q + 2 : ℝ) / Real.log 2) *
          ((d * N + 1 : ℝ) ^ P.degRankExp) * Real.log (2 * (discAbs : ℝ))) := by
      rw [voronoiCellExpBound_eq, Real.exp_le_exp]
      apply mul_le_mul_of_nonneg_right _ hlogD_nn
      calc P.constFactor * ((d * N : ℝ) ^ P.degRankExp)
          ≤ (P.constFactor + Real.log (q + 2 : ℝ) / Real.log 2) *
              ((d * N : ℝ) ^ P.degRankExp) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith
        _ ≤ (P.constFactor + Real.log (q + 2 : ℝ) / Real.log 2) *
              ((d * N + 1 : ℝ) ^ P.degRankExp) :=
            mul_le_mul_of_nonneg_left hpow_le hC'_nn
    exact le_trans hbase.1 hexp_mono
  · have hpow_ge1 : (1 : ℝ) ≤ (d * N + 1 : ℝ) ^ P.degRankExp :=
      one_le_pow₀ (by
        have : (0 : ℝ) ≤ (d * N : ℝ) := by positivity
        linarith)
    have hlogq2_le_pow : Real.log (q + 2 : ℝ) ≤
        (Real.log (q + 2 : ℝ) / Real.log 2) * ((d * N + 1 : ℝ) ^ P.degRankExp) *
          Real.log (2 * (discAbs : ℝ)) := by
      have h1 : Real.log (q + 2 : ℝ) =
          (Real.log (q + 2 : ℝ) / Real.log 2) * 1 * Real.log 2 := by
        rw [mul_one, div_mul_cancel₀ _ hlog2_pos.ne']
      conv_lhs => rw [h1]
      have hstep1 : (Real.log (q + 2 : ℝ) / Real.log 2) * 1 ≤
          (Real.log (q + 2 : ℝ) / Real.log 2) * ((d * N + 1 : ℝ) ^ P.degRankExp) :=
        mul_le_mul_of_nonneg_left hpow_ge1 hdiv_nn
      exact mul_le_mul hstep1 hlog2 hlog2_pos.le (by positivity)
    have hlogq2_le_self : Real.log (q + 2 : ℝ) ≤ (q + 2 : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos hq2_pos
      linarith
    have hq2_mul : voronoiCellularHomologyCap P q d N discAbs ≤
        (q + 2 : ℝ) * voronoiCellExpBound P d N discAbs :=
      mul_le_mul_of_nonneg_right hlogq2_le_self
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_voronoiCellExpBound hP d N hdisc))
    have hexp_q2 : (q + 2 : ℝ) * voronoiCellExpBound P d N discAbs ≤
        Real.exp ((P.constFactor + Real.log (q + 2 : ℝ) / Real.log 2) *
          ((d * N + 1 : ℝ) ^ P.degRankExp) * Real.log (2 * (discAbs : ℝ))) := by
      rw [voronoiCellExpBound_eq]
      conv_lhs => rw [← Real.exp_log hq2_pos]
      rw [← Real.exp_add, Real.exp_le_exp, add_mul, add_mul]
      have hP_part :
          P.constFactor * ((d * N : ℝ) ^ P.degRankExp) * Real.log (2 * (discAbs : ℝ)) ≤
          P.constFactor * ((d * N + 1 : ℝ) ^ P.degRankExp) * Real.log (2 * (discAbs : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hP) hlogD_nn
      linarith
    exact le_trans hbase.2.2 (le_trans hq2_mul hexp_q2)

/-! ### 5. Concrete Ground Instantiations (`SL_2(ℤ)` Amalgam, `2 • I_3`) & Sharpness -/

/-- The $1$-dimensional $\mathrm{SL}_2(\mathbb{Z})$ Serre–Voronoï tree cellular complex:
$c_0 = 2$ vertex orbits ($[I_2]$ and $[A_2]$), $c_1 = 1$ geodesic edge orbit with incidence matrix
$\partial_1 = \begin{pmatrix} 1 \\ -1 \end{pmatrix}$, and $c_q = 0$ for $q \ge 2$. -/
@[expose] def sl2VoronoiTreeComplex : EquivariantVoronoiComplex where
  spineDim := 1
  cellOrbits q :=
    match q with
    | 0 => 2
    | 1 => 1
    | _ + 2 => 0
  boundaryMat q :=
    match q with
    | 0 => ![![1], ![-1]]
    | 1 => 0
    | _ + 2 => 0

/-- Mayer–Vietoris / equivariant $E^1$ differential
$d^1 : H_1(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}) \to H_1(\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}) \times
H_1(\mathbb{Z}/6\mathbb{Z})$ sending $1 \mapsto (2, 3)$ for the amalgam $\mathrm{SL}_2(\mathbb{Z})
\simeq \mathbb{Z}/4\mathbb{Z} *_{\mathbb{Z}/2\mathbb{Z}} \mathbb{Z}/6\mathbb{Z}$. -/
@[expose] def sl2AmalgamHom : ZMod 2 →+ (ZMod 4 × ZMod 6) where
  toFun z := (((2 * z.val : ℕ) : ZMod 4), ((3 * z.val : ℕ) : ZMod 6))
  map_zero' := rfl
  map_add' x y := by
    have hdiv := (Nat.div_add_mod (x.val + y.val) 2).symm
    have h4 : (((2 * (x + y).val : ℕ) : ZMod 4)) =
        (((2 * x.val : ℕ) : ZMod 4)) + (((2 * y.val : ℕ) : ZMod 4)) := by
      rw [ZMod.val_add x y]
      have hmul4 : 2 * (x.val + y.val) =
          4 * ((x.val + y.val) / 2) + 2 * ((x.val + y.val) % 2) := by linarith
      have hc : (((2 * (x.val + y.val) : ℕ) : ZMod 4)) =
          (((2 * ((x.val + y.val) % 2) : ℕ) : ZMod 4)) := by
        rw [hmul4, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [← hc]
      push_cast
      ring
    have h6 : (((3 * (x + y).val : ℕ) : ZMod 6)) =
        (((3 * x.val : ℕ) : ZMod 6)) + (((3 * y.val : ℕ) : ZMod 6)) := by
      rw [ZMod.val_add x y]
      have hmul6 : 3 * (x.val + y.val) =
          6 * ((x.val + y.val) / 2) + 3 * ((x.val + y.val) % 2) := by linarith
      have hc : (((3 * (x.val + y.val) : ℕ) : ZMod 6)) =
          (((3 * ((x.val + y.val) % 2) : ℕ) : ZMod 6)) := by
        rw [hmul6, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [← hc]
      push_cast
      ring
    exact Prod.ext h4 h6

/-- Integral first homology $H_1(\mathrm{SL}_2(\mathbb{Z}), \mathbb{Z}) = (\mathbb{Z}/4\mathbb{Z}
\times \mathbb{Z}/6\mathbb{Z}) / \langle (2, 3) \rangle$ of the $\mathrm{SL}_2(\mathbb{Z})$ amalgam.
-/
@[expose] def SL2FirstHomology : Type :=
  (ZMod 4 × ZMod 6) ⧸ sl2AmalgamHom.range

instance instAddCommGroupSL2FirstHomology : AddCommGroup SL2FirstHomology :=
  QuotientAddGroup.Quotient.addCommGroup sl2AmalgamHom.range

private def sl2ToZMod12Hom : (ZMod 4 × ZMod 6) →+ ZMod 12 where
  toFun p := ((3 * p.1.val + 10 * p.2.val : ℕ) : ZMod 12)
  map_zero' := rfl
  map_add' p q := by
    have hd4 := (Nat.div_add_mod (p.1.val + q.1.val) 4).symm
    have hd6 := (Nat.div_add_mod (p.2.val + q.2.val) 6).symm
    have h4 : (((3 * (p.1 + q.1).val : ℕ) : ZMod 12)) =
        (((3 * p.1.val : ℕ) : ZMod 12)) + (((3 * q.1.val : ℕ) : ZMod 12)) := by
      rw [ZMod.val_add p.1 q.1]
      have hm : 3 * (p.1.val + q.1.val) =
          12 * ((p.1.val + q.1.val) / 4) + 3 * ((p.1.val + q.1.val) % 4) := by linarith
      have hc : (((3 * (p.1.val + q.1.val) : ℕ) : ZMod 12)) =
          (((3 * ((p.1.val + q.1.val) % 4) : ℕ) : ZMod 12)) := by
        rw [hm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [← hc]
      push_cast
      ring
    have h6 : (((10 * (p.2 + q.2).val : ℕ) : ZMod 12)) =
        (((10 * p.2.val : ℕ) : ZMod 12)) + (((10 * q.2.val : ℕ) : ZMod 12)) := by
      rw [ZMod.val_add p.2 q.2]
      have hm : 10 * (p.2.val + q.2.val) =
          12 * (5 * ((p.2.val + q.2.val) / 6)) + 10 * ((p.2.val + q.2.val) % 6) := by linarith
      have hc : (((10 * (p.2.val + q.2.val) : ℕ) : ZMod 12)) =
          (((10 * ((p.2.val + q.2.val) % 6) : ℕ) : ZMod 12)) := by
        rw [hm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [← hc]
      push_cast
      ring
    rw [Prod.fst_add, Prod.snd_add, Nat.cast_add, h4, h6]
    push_cast
    ring

/-- **Explicit Abelianization Isomorphism $H_1(\mathrm{SL}_2(\mathbb{Z}), \mathbb{Z}) \simeq_+
\mathbb{Z}/12\mathbb{Z}$** sending $[(a, b)] \mapsto 3a - 2b \bmod 12$. -/
noncomputable def sl2AbelianizationEquiv : SL2FirstHomology ≃+ ZMod 12 := by
  have h11 : sl2ToZMod12Hom (1, 1) = 1 := ZMod.val_injective 12 rfl
  have hsurj : Function.Surjective sl2ToZMod12Hom := fun z ↦ by
    refine ⟨z.val • (1, 1), ?_⟩
    rw [map_nsmul, h11, nsmul_one, ZMod.natCast_zmod_val]
  have hker : sl2AmalgamHom.range = sl2ToZMod12Hom.ker := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨z, hz⟩
      have ha : ((2 * z.val : ℕ) : ZMod 4) = a := congrArg Prod.fst hz
      have hb : ((3 * z.val : ℕ) : ZMod 6) = b := congrArg Prod.snd hz
      rw [← ha, ← hb]
      have hz_lt : z.val < 2 := ZMod.val_lt z
      rcases (by omega : z.val = 0 ∨ z.val = 1) with hzv | hzv
      · rw [hzv]
        rfl
      · rw [hzv]
        exact ZMod.val_injective 12 rfl
    · intro hk
      change (((3 * a.val + 10 * b.val : ℕ) : ZMod 12)) = 0 at hk
      rw [ZMod.natCast_eq_zero_iff] at hk
      have ha_lt : a.val < 4 := ZMod.val_lt a
      have hb_lt : b.val < 6 := ZMod.val_lt b
      have hab : (a.val = 0 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 3) := by omega
      rcases hab with ⟨ha0, hb0⟩ | ⟨ha2, hb3⟩
      · refine ⟨0, ?_⟩
        have ha_eq : a = 0 := by rw [← ZMod.natCast_zmod_val a, ha0, Nat.cast_zero]
        have hb_eq : b = 0 := by rw [← ZMod.natCast_zmod_val b, hb0, Nat.cast_zero]
        rw [ha_eq, hb_eq]
        rfl
      · refine ⟨1, ?_⟩
        have ha_eq : a = 2 := by rw [← ZMod.natCast_zmod_val a, ha2, Nat.cast_ofNat]
        have hb_eq : b = 3 := by rw [← ZMod.natCast_zmod_val b, hb3, Nat.cast_ofNat]
        rw [ha_eq, hb_eq]
        rfl
  exact (quotAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective sl2ToZMod12Hom hsurj)

/-- **Closed Ground Verification for the $\mathrm{SL}_2(\mathbb{Z})$ Voronoï Tree Amalgam**:
1. `sl2VoronoiTreeComplex` is a valid $1$-dimensional simplicial cellular complex;
2. `sl2AmalgamHom` is injective and $H_1(\mathrm{SL}_2(\mathbb{Z}), \mathbb{Z})$ has exact order
   $12$ via `sl2AbelianizationEquiv`;
3. Above spine dimension $1$, rational cellular homology vanishes
   (`Module.finrank ℚ (RatVoronoiCellularHomology sl2VoronoiTreeComplex 2) = 0`). -/
theorem sl2_voronoi_tree_amalgam_ground :
    IsEquivariantChainComplex sl2VoronoiTreeComplex ∧
    (Function.Injective sl2AmalgamHom ∧
      Nat.card SL2FirstHomology = 12) ∧
    Module.finrank ℚ (RatVoronoiCellularHomology sl2VoronoiTreeComplex 2) = 0 := by
  have hC : IsEquivariantChainComplex sl2VoronoiTreeComplex := by
    dsimp only [IsEquivariantChainComplex, sl2VoronoiTreeComplex]
    refine ⟨fun q hq ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
      rfl
    · cases q with
      | zero =>
        ext i j
        exact Fin.elim0 j
      | succ k =>
        cases k with
        | zero =>
          ext i j
          exact Fin.elim0 j
        | succ m =>
          ext i j
          exact Fin.elim0 i
    · cases q with
      | zero =>
        dsimp only
        refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_, fun j ↦ ?_⟩
        · interval_cases i
          · interval_cases j
            norm_num
          · interval_cases j
            norm_num
        · exact le_trans (Finset.card_le_univ _) (by norm_num)
      | succ k =>
        refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
        · cases k with
          | zero => exact Fin.elim0 j
          | succ m => exact Fin.elim0 i
        · cases k with
          | zero => exact Fin.elim0 j
          | succ m => exact Fin.elim0 j
  have hinj : Function.Injective sl2AmalgamHom := by
    intro x y hxy
    have hx_lt : x.val < 2 := ZMod.val_lt x
    have hy_lt : y.val < 2 := ZMod.val_lt y
    have hfst : ((2 * x.val : ℕ) : ZMod 4).val = ((2 * y.val : ℕ) : ZMod 4).val :=
      congrArg ZMod.val (congrArg Prod.fst hxy)
    rcases (by omega : x.val = 0 ∨ x.val = 1) with hx0 | hx1
    · rcases (by omega : y.val = 0 ∨ y.val = 1) with hy0 | hy1
      · exact ZMod.val_injective 2 (hx0.trans hy0.symm)
      · rw [hx0, hy1] at hfst
        change 0 = 2 at hfst
        omega
    · rcases (by omega : y.val = 0 ∨ y.val = 1) with hy0 | hy1
      · rw [hx1, hy0] at hfst
        change 2 = 0 at hfst
        omega
      · exact ZMod.val_injective 2 (hx1.trans hy1.symm)
  have hcard12 : Nat.card SL2FirstHomology = 12 := by
    rw [Nat.card_congr sl2AbelianizationEquiv.toEquiv]
    exact Nat.card_zmod 12
  have hfr2 : Module.finrank ℚ (RatVoronoiCellularHomology sl2VoronoiTreeComplex 2) = 0 := by
    have hle := finrank_ratVoronoiCellularHomology_le sl2VoronoiTreeComplex 2
    change Module.finrank ℚ (RatVoronoiCellularHomology sl2VoronoiTreeComplex 2) ≤ 0 at hle
    omega
  exact ⟨hC, ⟨hinj, hcard12⟩, hfr2⟩

/-- Outgoing differential $D_{\mathrm{out}} = (0, 0, 1) \in M_{1 \times 3}(\mathbb{Z})$ of a
two-step chain complex $\mathbb{Z}^2 \to \mathbb{Z}^3 \to \mathbb{Z}^1$. -/
@[expose] def mixedTwoStepOutMat : Matrix (Fin 1) (Fin 3) ℤ :=
  ![![0, 0, 1]]

/-- Incoming differential $D_{\mathrm{in}} = \mathrm{diag}(2, 3, 0) \in M_{3 \times 2}(\mathbb{Z})$
with invariant factors $(2, 3)$ and infinite cokernel $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def mixedTwoStepInMat : Matrix (Fin 3) (Fin 2) ℤ :=
  rectSmithBlock (by omega : 2 ≤ 3) (le_refl 2) ![2, 3]

/-- **Closed Ground Verification for the Two-Step Chain Complex
$\mathbb{Z}^2 \xrightarrow{\mathrm{diag}(2,3,0)} \mathbb{Z}^3 \xrightarrow{(0,0,1)}
\mathbb{Z}^1$**:
`mixedTwoStepOutMat * mixedTwoStepInMat = 0`, column norms are bounded by $3$, and
`|AddCommGroup.torsion (IntChainHomology mixedTwoStepOutMat mixedTwoStepInMat)| = 6 ≤ 3^2`. -/
theorem mixed_two_step_chain_homology_ground :
    mixedTwoStepOutMat * mixedTwoStepInMat = 0 ∧
    HasBoundedColNorm mixedTwoStepInMat 3 ∧
    Nat.card ↥(AddCommGroup.torsion (IntChainHomology mixedTwoStepOutMat mixedTwoStepInMat)) = 6 ∧
    Nat.card ↥(AddCommGroup.torsion (IntChainHomology mixedTwoStepOutMat mixedTwoStepInMat)) ≤
      3 ^ 2 := by
  have hcomp : mixedTwoStepOutMat * mixedTwoStepInMat = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three]
    interval_cases i
    interval_cases j
    · norm_num [mixedTwoStepOutMat, mixedTwoStepInMat, rectSmithBlock, smithDiagMatrix,
        Matrix.of_apply]
    · norm_num [mixedTwoStepOutMat, mixedTwoStepInMat, rectSmithBlock, smithDiagMatrix,
        Matrix.of_apply]
  have hcol : HasBoundedColNorm mixedTwoStepInMat 3 := by
    rintro ⟨j, hj⟩
    interval_cases j
    · norm_num [colL1Norm, mixedTwoStepInMat, rectSmithBlock, smithDiagMatrix,
        Matrix.of_apply, Fin.sum_univ_three]
    · norm_num [colL1Norm, mixedTwoStepInMat, rectSmithBlock, smithDiagMatrix,
        Matrix.of_apply, Fin.sum_univ_three]
  have hminor :
      ((mixedTwoStepInMat.submatrix (Fin.castLEEmb (by omega : 2 ≤ 3))
        (Fin.castLEEmb (le_refl 2))).det) ≠ 0 := by
    norm_num [Matrix.det_fin_two, mixedTwoStepInMat, rectSmithBlock, smithDiagMatrix,
      Matrix.of_apply]
  have hchain := chain_homology_torsion_le_hadamard (q := 2) (by omega : 2 ≤ 3) (le_refl 2)
    hcomp (U := 1) (V := 1) (d := ![2, 3])
    (fun ⟨k, hk⟩ ↦ by interval_cases k <;> norm_num)
    (by simp [mixedTwoStepInMat]) hcol hminor
  have hprod6 : (∏ j : Fin 2, (![2, 3] : Fin 2 → ℕ) j) = 6 := by
    rw [Fin.prod_univ_two]
    norm_num
  exact ⟨hcomp, hcol, hchain.1.trans hprod6, hchain.2.1⟩

/-- Scalar boundary matrix $2 \cdot I_3 \in M_3(\mathbb{Z})$ on $\mathbb{Z}^3$. -/
@[expose] def twoSmulIdMat3 : Matrix (Fin 3) (Fin 3) ℤ :=
  rectSmithBlock (le_refl 3) (le_refl 3) (fun _ ↦ 2)

/-- Smith decomposition witness for `twoSmulIdMat3` with invariant factors $(2, 2, 2)$. -/
@[expose] def twoSmulIdSmith3 : SmithNormalDecomposition (m := 3) (n := 3) 3 where
  leftUnimod := 1
  rightUnimod := 1
  rowEmbed := Fin.castLEEmb (le_refl 3)
  colEmbed := Fin.castLEEmb (le_refl 3)
  invFactor _ := 2

/-- **Closed Ground Verification for $2 \cdot I_3$ on $\mathbb{Z}^3$**:
`twoSmulIdMat3` has column $\ell^1$ norm $2$, valid Smith decomposition `twoSmulIdSmith3`, and
exact cokernel torsion order $|\mathrm{coker}(2 I_3)_{\mathrm{tors}}| = 8 \le 2^3$ (sharp Hadamard
equality). -/
theorem smith_two_id_z3_ground :
    (HasSmithDiagonalForm twoSmulIdMat3 twoSmulIdSmith3 ∧
      ∀ j : Fin 3, colL1Norm twoSmulIdMat3 j = 2) ∧
    Nat.card ↥(intCokerTorsion twoSmulIdMat3) = 8 ∧
    (smithTorsionProduct twoSmulIdSmith3 = 8 ∧
      Nat.card ↥(intCokerTorsion twoSmulIdMat3) ≤ 2 ^ 3) := by
  have hvalid : HasSmithDiagonalForm twoSmulIdMat3 twoSmulIdSmith3 := by
    dsimp only [HasSmithDiagonalForm, twoSmulIdSmith3]
    refine ⟨fun _ ↦ by omega, ?_⟩
    change 1 * twoSmulIdMat3 * 1 = twoSmulIdMat3
    simp
  have hcol : ∀ j : Fin 3, colL1Norm twoSmulIdMat3 j = 2 := by
    rintro ⟨j, hj⟩
    interval_cases j
    · norm_num [colL1Norm, twoSmulIdMat3, rectSmithBlock, smithDiagMatrix, Fin.sum_univ_three]
    · norm_num [colL1Norm, twoSmulIdMat3, rectSmithBlock, smithDiagMatrix, Fin.sum_univ_three]
    · norm_num [colL1Norm, twoSmulIdMat3, rectSmithBlock, smithDiagMatrix, Fin.sum_univ_three]
  have hcard8 : Nat.card ↥(intCokerTorsion twoSmulIdMat3) = 8 := by
    have hc := smith_coker_torsion_natCard_eq (le_refl 3) (le_refl 3) (D := twoSmulIdMat3)
      (U := 1) (V := 1) (d := fun _ ↦ 2) (fun _ ↦ by omega) (by simp [twoSmulIdMat3])
    rw [hc]
    norm_num
  have hprod8 : smithTorsionProduct twoSmulIdSmith3 = 8 := by
    norm_num [smithTorsionProduct, twoSmulIdSmith3]
  exact ⟨⟨hvalid, hcol⟩, hcard8, ⟨hprod8, hcard8 ▸ le_refl 8⟩⟩

/-- Rank-$1$ integer boundary matrix $(k + 2) \in M_1(\mathbb{Z})$ with unbounded column $\ell^1$
norm $k + 2$. -/
@[expose] def weightedRankOneMat (k : ℕ) : Matrix (Fin 1) (Fin 1) ℤ :=
  rectSmithBlock (le_refl 1) (le_refl 1) (fun _ ↦ k + 2)

/-- **Sharpness Counterexamples (Unbounded Incidence Weights and Infinite Cell Counts)**:
1. On a fixed single cell orbit ($c_0 = c_1 = 1$), the sequence `weightedRankOneMat k` has
   $|\mathrm{coker}(D_k)_{\mathrm{tors}}| = k + 2$, refuting any uniform torsion upper bound when
   the incidence norm cap `HasBoundedColNorm` is dropped;
2. On an infinite $2$-torsion cellular family $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$ (dropping
   Hermite–Minkowski cell-orbit finiteness while keeping exponent $2$), every element is $2$-torsion
   yet $\neg \mathrm{Finite}(\mathbb{N} \to \mathbb{Z}/2\mathbb{Z})$. -/
theorem unbounded_weight_and_infinite_cells_sharpness :
    (∀ k : ℕ, colL1Norm (weightedRankOneMat k) 0 = k + 2 ∧
      Nat.card ↥(intCokerTorsion (weightedRankOneMat k)) = k + 2) ∧
    (¬ ∃ B : ℕ, ∀ k : ℕ, Nat.card ↥(intCokerTorsion (weightedRankOneMat k)) ≤ B) ∧
    ((∀ f : ℕ → ZMod 2, (2 : ℕ) • f = 0) ∧ ¬ Finite (ℕ → ZMod 2)) := by
  have hk_card : ∀ k : ℕ, colL1Norm (weightedRankOneMat k) 0 = k + 2 ∧
      Nat.card ↥(intCokerTorsion (weightedRankOneMat k)) = k + 2 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · have hc0 : Fin.castLEEmb (le_refl 1) 0 = 0 := Fin.ext rfl
      dsimp only [colL1Norm, weightedRankOneMat, rectSmithBlock, smithDiagMatrix]
      simp only [Fin.sum_univ_one, Matrix.of_apply, hc0, and_self, ↓reduceIte, Int.natAbs_natCast]
    · have hc := smith_coker_torsion_natCard_eq (le_refl 1) (le_refl 1)
        (D := weightedRankOneMat k) (U := 1) (V := 1) (d := fun _ ↦ k + 2)
        (fun _ ↦ by omega) (by simp [weightedRankOneMat])
      simpa using hc
  have hno_bound : ¬ ∃ B : ℕ, ∀ k : ℕ,
      Nat.card ↥(intCokerTorsion (weightedRankOneMat k)) ≤ B := by
    rintro ⟨B, hB⟩
    have hle := hB B
    rw [(hk_card B).2] at hle
    omega
  have h2tors : ∀ f : ℕ → ZMod 2, (2 : ℕ) • f = 0 := fun f ↦ by
    ext n
    change (2 : ℕ) • f n = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hinf : ¬ Finite (ℕ → ZMod 2) := by
    intro hfin
    let ind : ℕ → (ℕ → ZMod 2) := fun n m ↦ if m = n then 1 else 0
    have hinj : Function.Injective ind := fun a b hab ↦ by
      by_contra hne
      have heval := congrArg ZMod.val (congrFun hab a)
      simp only [ind, ↓reduceIte, hne] at heval
      change 1 = 0 at heval
      omega
    have hnat_fin : Finite ℕ := Finite.of_injective ind hinj
    exact Infinite.not_finite hnat_fin
  exact ⟨hk_card, hno_bound, ⟨h2tors, hinf⟩⟩

end PaperLib.NumberTheory.Iwasawa.VoronoiReductionNerve.EquivariantSmithTorsion
