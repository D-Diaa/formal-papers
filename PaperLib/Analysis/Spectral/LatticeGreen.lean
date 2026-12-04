module

public import PaperLib.Analysis.Spectral.PeriodicSchrodinger
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.InnerProductSpace.Compression

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Finite-Volume Lattice Green's Functions, Poisson Formula, Localization, and IDS on $\mathbb{Z}^d$

Finite-volume Dirichlet restrictions, Hermitian matrix representations, finite-volume Green's
operators and matrix entries, spectral-distance resolvent norm bounds, the boundary coupling
operator and Poisson formula for discrete Schrödinger operators on $\mathbb{Z}^d$, Anderson and
strong dynamical localization predicates, unitary time-evolution propagators, and the
finite-volume and infinite-volume integrated density of states (IDS).

All results are proved under standard Lean axioms.

## Main declarations

- `LatticeSchrodinger.L2Lattice`, `LatticeSchrodinger.l1Norm`, `LatticeSchrodinger.l1NormReal`,
  `LatticeSchrodinger.l1Ball`, `LatticeSchrodinger.outerBoundary`: $\ell^1$ geometry on
  $\mathbb{Z}^d$.
- `LatticeSchrodinger.BoxSpace`, `LatticeSchrodinger.boxInclusion`,
  `LatticeSchrodinger.boxRestriction`, `LatticeSchrodinger.dirichletOp`,
  `LatticeSchrodinger.dirichletMatrix`, `LatticeSchrodinger.toEuclideanLin_dirichletMatrix`,
  `LatticeSchrodinger.isHermitian_dirichletMatrix`: finite-volume Dirichlet compressions and
  matrix representations.
- `LatticeSchrodinger.greenOp`, `LatticeSchrodinger.greenEntry`,
  `LatticeSchrodinger.isUnit_dirichletOp_sub_iff`,
  `LatticeSchrodinger.norm_greenOp_le_of_forall_eigenvalue_dist`,
  `LatticeSchrodinger.couplingEntry`, `LatticeSchrodinger.poisson_formula`: Green's functions,
  resolvent distance bounds, and the Poisson formula.
- `LatticeSchrodinger.IsExponentiallyDecayingEigenvec`,
  `LatticeSchrodinger.HasAndersonLocalization`, `LatticeSchrodinger.propagator`,
  `LatticeSchrodinger.norm_propagator_apply_eq`,
  `LatticeSchrodinger.HasStrongDynamicalLocalization`, `LatticeSchrodinger.idsFiniteVol`,
  `LatticeSchrodinger.integratedDensityOfStates`: localization predicates, unitary propagators,
  integrated density of states, and concrete witnesses.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

namespace LatticeSchrodinger

/-! ### 1. $\ell^1$ Lattice Geometry on $\mathbb{Z}^d$ -/

/-- The lattice Hilbert space $\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
abbrev L2Lattice (d : ℕ) := lp (fun _ : Fin d → ℤ ↦ ℂ) 2

/-- The $\ell^1$ norm $\|x\|_1 = \sum_{i=0}^{d-1} |x_i| \in \mathbb{N}$ on $\mathbb{Z}^d$. -/
def l1Norm {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i : Fin d, (x i).natAbs

/-- Unfolding formula for `l1Norm`. -/
@[simp]
theorem l1Norm_def {d : ℕ} (x : Fin d → ℤ) :
    l1Norm x = ∑ i : Fin d, (x i).natAbs := by rfl

/-- The $\ell^1$ norm of the origin is zero. -/
theorem l1Norm_zero (d : ℕ) : l1Norm (0 : Fin d → ℤ) = 0 := by
  simp

/-- The $\ell^1$ norm is invariant under negation. -/
theorem l1Norm_neg {d : ℕ} (x : Fin d → ℤ) : l1Norm (-x) = l1Norm x := by
  simp

/-- Symmetry of $\ell^1$ distance: $\|x - y\|_1 = \|y - x\|_1$. -/
theorem l1Norm_sub_comm {d : ℕ} (x y : Fin d → ℤ) : l1Norm (x - y) = l1Norm (y - x) := by
  rw [← l1Norm_neg (x - y), neg_sub]

/-- Triangle inequality for the integer $\ell^1$ norm. -/
theorem l1Norm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

/-- A lattice vector has $\ell^1$ norm zero if and only if it is zero. -/
theorem l1Norm_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} : l1Norm x = 0 ↔ x = 0 := by
  simp only [l1Norm_def, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    Int.natAbs_eq_zero, funext_iff, Pi.zero_apply]

/-- The real-valued $\ell^1$ norm $\|x\|_1 \in \mathbb{R}$ on $\mathbb{Z}^d$. -/
def l1NormReal {d : ℕ} (x : Fin d → ℤ) : ℝ := (l1Norm x : ℝ)

/-- Unfolding formula for `l1NormReal`. -/
theorem l1NormReal_def {d : ℕ} (x : Fin d → ℤ) : l1NormReal x = (l1Norm x : ℝ) := by rfl

/-- The real $\ell^1$ norm equals $\sum_{i=0}^{d-1} |x_i|$. -/
theorem l1NormReal_eq_sum_abs {d : ℕ} (x : Fin d → ℤ) :
    l1NormReal x = ∑ i : Fin d, |(x i : ℝ)| := by
  rw [l1NormReal_def, l1Norm_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- Nonnegativity of `l1NormReal`. -/
theorem l1NormReal_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ l1NormReal x :=
  Nat.cast_nonneg _

/-- The real $\ell^1$ norm of the origin is zero. -/
@[simp]
theorem l1NormReal_zero (d : ℕ) : l1NormReal (0 : Fin d → ℤ) = 0 := by
  simp [l1NormReal_def]

/-- Triangle inequality for `l1NormReal`. -/
theorem l1NormReal_add_le {d : ℕ} (x y : Fin d → ℤ) :
    l1NormReal (x + y) ≤ l1NormReal x + l1NormReal y := by
  rw [l1NormReal_def, l1NormReal_def, l1NormReal_def, ← Nat.cast_add]
  exact Nat.cast_le.mpr (l1Norm_add_le x y)

/-- The finite $\ell^1$ ball $B_L = \{x \in \mathbb{Z}^d : \|x\|_1 \le L\}$. -/
def l1Ball (d : ℕ) (L : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌊max L 0⌋) ⌊max L 0⌋).filter
    fun x ↦ (l1Norm x : ℤ) ≤ ⌊L⌋

/-- Unfolding formula for `l1Ball`. -/
theorem l1Ball_def (d : ℕ) (L : ℝ) :
    l1Ball d L = (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌊max L 0⌋) ⌊max L 0⌋).filter
      fun x ↦ (l1Norm x : ℤ) ≤ ⌊L⌋ := by rfl

/-- Membership in `l1Ball d L` is equivalent to `l1NormReal x ≤ L`. -/
@[simp]
theorem mem_l1Ball_iff {d : ℕ} {L : ℝ} {x : Fin d → ℤ} :
    x ∈ l1Ball d L ↔ l1NormReal x ≤ L := by
  rw [l1Ball_def, Finset.mem_filter]
  have hfl_iff : (l1Norm x : ℤ) ≤ ⌊L⌋ ↔ l1NormReal x ≤ L := by
    rw [Int.le_floor, Int.cast_natCast, l1NormReal_def]
  rw [hfl_iff]
  refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 : ((x i).natAbs : ℤ) ≤ (l1Norm x : ℤ) :=
    Int.ofNat_le.mpr (Finset.single_le_sum (f := fun j ↦ (x j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have h2 : (l1Norm x : ℤ) ≤ ⌊max L 0⌋ :=
    Int.le_floor.mpr (by rw [Int.cast_natCast, ← l1NormReal_def]; exact hx.trans (le_max_left L 0))
  have habs : |x i| ≤ ⌊max L 0⌋ := by
    rw [← Int.natCast_natAbs]
    exact h1.trans h2
  exact abs_le.mp habs

/-- The origin belongs to `l1Ball d L` whenever $0 \le L$. -/
theorem zero_mem_l1Ball {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    (0 : Fin d → ℤ) ∈ l1Ball d L := by
  rw [mem_l1Ball_iff, l1NormReal_zero]
  exact hL

/-- The outer $\ell^1$-boundary $\partial^+ \Lambda = \{z' \notin \Lambda : \exists z \in \Lambda,
\|z - z'\|_1 = 1\}$ of a finite lattice subset $\Lambda \subset \mathbb{Z}^d$. -/
def outerBoundary {d : ℕ} (Λ : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  Λ.biUnion (PeriodicSchrodinger.l1SphereAt d) \ Λ

/-- Unfolding formula for `outerBoundary`. -/
theorem outerBoundary_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) :
    outerBoundary Λ = Λ.biUnion (PeriodicSchrodinger.l1SphereAt d) \ Λ := by rfl

/-- Membership in `outerBoundary Λ` characterizes sites outside `Λ` at $\ell^1$-distance $1$
from `Λ`. -/
@[simp]
theorem mem_outerBoundary_iff {d : ℕ} {Λ : Finset (Fin d → ℤ)} {z' : Fin d → ℤ} :
    z' ∈ outerBoundary Λ ↔ z' ∉ Λ ∧ ∃ z ∈ Λ, l1Norm (z - z') = 1 := by
  rw [outerBoundary_def, Finset.mem_sdiff, Finset.mem_biUnion, and_comm]
  refine and_congr_right fun _ ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [PeriodicSchrodinger.mem_l1SphereAt_iff]
  change l1Norm (z' - z) = 1 ↔ l1Norm (z - z') = 1
  rw [l1Norm_sub_comm]

/-! ### 2. Finite-Volume Dirichlet Restrictions and Matrix Representations -/

/-- The finite-dimensional Hilbert space $\ell^2(\Lambda; \mathbb{C})$ over a finite subset
$\Lambda \subset \mathbb{Z}^d$. -/
abbrev BoxSpace {d : ℕ} (Λ : Finset (Fin d → ℤ)) := EuclideanSpace ℂ Λ

private lemma memℓp_boxExtend {d : ℕ} (Λ : Finset (Fin d → ℤ)) (u : BoxSpace Λ) :
    Memℓp (fun n : Fin d → ℤ ↦ if hn : n ∈ Λ then u ⟨n, hn⟩ else 0) 2 := by
  refine memℓp_gen (summable_of_ne_finset_zero (s := Λ) fun n hn ↦ ?_)
  simp [hn]

private lemma norm_boxExtend {d : ℕ} (Λ : Finset (Fin d → ℤ)) (u : BoxSpace Λ) :
    ‖(⟨fun n : Fin d → ℤ ↦ if hn : n ∈ Λ then u ⟨n, hn⟩ else 0,
        memℓp_boxExtend Λ u⟩ : L2Lattice d)‖ = ‖u‖ := by
  let g : L2Lattice d :=
    ⟨fun n : Fin d → ℤ ↦ if hn : n ∈ Λ then u ⟨n, hn⟩ else 0, memℓp_boxExtend Λ u⟩
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hhas_lp : HasSum (fun n : Fin d → ℤ ↦ ‖g n‖ ^ 2) (‖g‖ ^ 2) := by
    simpa using lp.hasSum_norm hp2 g
  have hhas_fin : HasSum (fun n : Fin d → ℤ ↦ ‖g n‖ ^ 2) (∑ n ∈ Λ, ‖g n‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [g, hn]
  have hsum_eq : (∑ n ∈ Λ, ‖g n‖ ^ 2) = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_attach Λ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hgx : g (x : Fin d → ℤ) = u x := by simp [g, x.2]
    rw [hgx]
  exact sq_eq_sq₀ (norm_nonneg g) (norm_nonneg u) |>.mp (hhas_lp.unique (hsum_eq ▸ hhas_fin))

/-- Isometric zero-extension $\iota_\Lambda : \ell^2(\Lambda; \mathbb{C}) \to
\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
def boxInclusion {d : ℕ} (Λ : Finset (Fin d → ℤ)) : BoxSpace Λ →ₗᵢ[ℂ] L2Lattice d where
  toFun u := ⟨fun n : Fin d → ℤ ↦ if hn : n ∈ Λ then u ⟨n, hn⟩ else 0, memℓp_boxExtend Λ u⟩
  map_add' u v := by
    ext n; simp only [lp.coeFn_add, Pi.add_apply]
    by_cases hn : n ∈ Λ <;> simp [hn]
  map_smul' c u := by
    ext n; simp only [lp.coeFn_smul, Pi.smul_apply]
    by_cases hn : n ∈ Λ <;> simp [hn]
  norm_map' u := norm_boxExtend Λ u

/-- Pointwise unfolding formula for `boxInclusion`. -/
theorem boxInclusion_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (u : BoxSpace Λ) (n : Fin d → ℤ) :
    boxInclusion Λ u n = if hn : n ∈ Λ then u ⟨n, hn⟩ else 0 := by rfl

/-- Evaluation of `boxInclusion Λ u` at a coerced site `x : Λ`. -/
@[simp, grind =]
theorem boxInclusion_apply_coe {d : ℕ} (Λ : Finset (Fin d → ℤ)) (u : BoxSpace Λ) (x : Λ) :
    boxInclusion Λ u (x : Fin d → ℤ) = u x := by
  simp [boxInclusion_def, x.2]

/-- Evaluation of `boxInclusion Λ u` at a site in `Λ`. -/
theorem boxInclusion_apply_of_mem {d : ℕ} (Λ : Finset (Fin d → ℤ)) (u : BoxSpace Λ)
    {n : Fin d → ℤ} (hn : n ∈ Λ) :
    boxInclusion Λ u n = u ⟨n, hn⟩ := by
  simp [boxInclusion_def, hn]

/-- Evaluation of `boxInclusion Λ u` outside `Λ` vanishes. -/
@[simp, grind =]
theorem boxInclusion_apply_of_notMem {d : ℕ} (Λ : Finset (Fin d → ℤ)) (u : BoxSpace Λ)
    {n : Fin d → ℤ} (hn : n ∉ Λ) :
    boxInclusion Λ u n = 0 := by
  simp [boxInclusion_def, hn]

/-- `boxInclusion Λ` sends a single-site basis vector in `BoxSpace Λ` to
`lp.single 2 (x : Fin d → ℤ) c`. -/
@[simp]
theorem boxInclusion_single {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Λ) (c : ℂ) :
    boxInclusion Λ (EuclideanSpace.single x c) = lp.single 2 (x : Fin d → ℤ) c := by
  ext n
  by_cases hn : n ∈ Λ
  · rw [boxInclusion_apply_of_mem Λ _ hn]
    by_cases hnx : (⟨n, hn⟩ : Λ) = x
    · subst hnx; simp
    · have hne : n ≠ (x : Fin d → ℤ) := fun h ↦ hnx (Subtype.ext h)
      rw [PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
        lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (x : Fin d → ℤ) c hne]
  · have hne : n ≠ (x : Fin d → ℤ) := fun h ↦ hn (h ▸ x.2)
    rw [boxInclusion_apply_of_notMem Λ _ hn,
      lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (x : Fin d → ℤ) c hne]

/-- Orthogonal finite-volume restriction $R_\Lambda := \iota_\Lambda^* :
\ell^2(\mathbb{Z}^d; \mathbb{C}) \to \ell^2(\Lambda; \mathbb{C})$. -/
def boxRestriction {d : ℕ} (Λ : Finset (Fin d → ℤ)) : L2Lattice d →L[ℂ] BoxSpace Λ :=
  ContinuousLinearMap.adjoint (boxInclusion Λ).toContinuousLinearMap

/-- Unfolding formula for `boxRestriction`. -/
theorem boxRestriction_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) :
    boxRestriction Λ =
      ContinuousLinearMap.adjoint (boxInclusion Λ).toContinuousLinearMap := by rfl

/-- Coordinatewise evaluation of `boxRestriction Λ`. -/
@[simp, grind =]
theorem boxRestriction_apply {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ψ : L2Lattice d) (x : Λ) :
    boxRestriction Λ ψ x = ψ (x : Fin d → ℤ) := by
  have h1 : ⟪EuclideanSpace.single x (1 : ℂ), boxRestriction Λ ψ⟫_ℂ = boxRestriction Λ ψ x := by
    simp [EuclideanSpace.inner_single_left]
  rw [← h1, boxRestriction_def, ContinuousLinearMap.adjoint_inner_right]
  change ⟪boxInclusion Λ (EuclideanSpace.single x (1 : ℂ)), ψ⟫_ℂ = _
  rw [boxInclusion_single, lp.inner_single_left]
  simp

/-- Restricting a zero-extended vector recovers the original vector on `Λ`. -/
@[simp]
theorem boxRestriction_boxInclusion {d : ℕ} (Λ : Finset (Fin d → ℤ)) (u : BoxSpace Λ) :
    boxRestriction Λ (boxInclusion Λ u) = u := by
  ext x; simp

/-- Finite-volume Dirichlet restriction $H_\Lambda := R_\Lambda H \iota_\Lambda$ on
`BoxSpace Λ`. -/
def dirichletOp {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ)) :
    BoxSpace Λ →L[ℂ] BoxSpace Λ :=
  H.compression (boxInclusion Λ).toContinuousLinearMap

/-- Unfolding formula for `dirichletOp`. -/
theorem dirichletOp_def {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ)) :
    dirichletOp H Λ = H.compression (boxInclusion Λ).toContinuousLinearMap := by rfl

/-- Coordinatewise evaluation of `dirichletOp H Λ`. -/
@[simp, grind =]
theorem dirichletOp_apply {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d)
    (Λ : Finset (Fin d → ℤ)) (u : BoxSpace Λ) (x : Λ) :
    dirichletOp H Λ u x = H (boxInclusion Λ u) (x : Fin d → ℤ) := by
  rw [dirichletOp_def, ContinuousLinearMap.compression_apply, ← boxRestriction_def,
    boxRestriction_apply]
  rfl

/-- Sesquilinear form of `dirichletOp H Λ`. -/
theorem inner_dirichletOp_apply {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d)
    (Λ : Finset (Fin d → ℤ)) (u v : BoxSpace Λ) :
    ⟪u, dirichletOp H Λ v⟫_ℂ = ⟪boxInclusion Λ u, H (boxInclusion Λ v)⟫_ℂ := by
  rw [dirichletOp_def, ContinuousLinearMap.inner_compression_apply]
  rfl

/-- The Dirichlet restriction of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_dirichletOp {d : ℕ} {H : L2Lattice d →L[ℂ] L2Lattice d}
    (hH : IsSelfAdjoint H) (Λ : Finset (Fin d → ℤ)) :
    IsSelfAdjoint (dirichletOp H Λ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', dirichletOp_def,
    ContinuousLinearMap.adjoint_compression, ← ContinuousLinearMap.star_eq_adjoint, hH.star_eq]

/-- Matrix representation of the finite-volume Dirichlet restriction $H_\Lambda$ in the
standard site basis of $\ell^2(\Lambda; \mathbb{C})$. -/
def dirichletMatrix {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ)) :
    Matrix Λ Λ ℂ :=
  fun x y ↦ ⟪lp.single 2 (x : Fin d → ℤ) (1 : ℂ), H (lp.single 2 (y : Fin d → ℤ) (1 : ℂ))⟫_ℂ

/-- Entrywise evaluation of `dirichletMatrix H Λ`. -/
@[simp, grind =]
theorem dirichletMatrix_apply {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d)
    (Λ : Finset (Fin d → ℤ)) (x y : Λ) :
    dirichletMatrix H Λ x y =
      ⟪lp.single 2 (x : Fin d → ℤ) (1 : ℂ), H (lp.single 2 (y : Fin d → ℤ) (1 : ℂ))⟫_ℂ := by rfl

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℂ ι) :
    u = ∑ y : ι, u y • EuclideanSpace.single y (1 : ℂ) := by
  ext x
  simp [Pi.single_apply]

/-- The Euclidean linear map of `dirichletMatrix H Λ` coincides with
`(dirichletOp H Λ).toLinearMap`. -/
theorem toEuclideanLin_dirichletMatrix {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d)
    (Λ : Finset (Fin d → ℤ)) :
    (dirichletMatrix H Λ).toEuclideanLin = (dirichletOp H Λ).toLinearMap := by
  ext u x
  change ((dirichletMatrix H Λ).toEuclideanLin u) x = dirichletOp H Λ u x
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  have h1 : ⟪EuclideanSpace.single x (1 : ℂ), dirichletOp H Λ u⟫_ℂ = dirichletOp H Λ u x := by
    simp [EuclideanSpace.inner_single_left]
  rw [← h1]
  conv_rhs => rw [euclideanSpace_eq_sum_single u]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, inner_dirichletOp_apply,
    boxInclusion_single, dirichletMatrix_apply, mul_comm]

/-- If `H` is self-adjoint, then `dirichletMatrix H Λ` is Hermitian. -/
theorem isHermitian_dirichletMatrix {d : ℕ} {H : L2Lattice d →L[ℂ] L2Lattice d}
    (hH : IsSelfAdjoint H) (Λ : Finset (Fin d → ℤ)) :
    (dirichletMatrix H Λ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, dirichletMatrix_apply, RCLike.star_def,
    inner_conj_symm]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hH.star_eq]

/-! ### 3. Green's Operator, Resolvent Bounds, Coupling Operator, and Poisson Formula -/

/-- The finite-volume Green's operator $G_\Lambda(E) := (H_\Lambda - E I)^{-1}$ defined via
`Ring.inverse` in $\mathcal{B}(\ell^2(\Lambda; \mathbb{C}))$. -/
def greenOp {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ)) (E : ℝ) :
    BoxSpace Λ →L[ℂ] BoxSpace Λ :=
  Ring.inverse (dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ))

/-- Unfolding formula for `greenOp`. -/
theorem greenOp_def {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ))
    (E : ℝ) :
    greenOp H Λ E =
      Ring.inverse
        (dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)) := by rfl

/-- The Green's function matrix entry $G_\Lambda(E; x, y) := \langle \delta_x, G_\Lambda(E)
\delta_y \rangle$ for $x, y \in \Lambda$. -/
def greenEntry {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ)) (E : ℝ)
    (x y : Λ) : ℂ :=
  ⟪EuclideanSpace.single x (1 : ℂ), greenOp H Λ E (EuclideanSpace.single y (1 : ℂ))⟫_ℂ

/-- Unfolding formula for `greenEntry`. -/
theorem greenEntry_def {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ))
    (E : ℝ) (x y : Λ) :
    greenEntry H Λ E x y =
      ⟪EuclideanSpace.single x (1 : ℂ),
        greenOp H Λ E (EuclideanSpace.single y (1 : ℂ))⟫_ℂ := by rfl

/-- Coordinatewise evaluation of `greenEntry`. -/
@[simp, grind =]
theorem greenEntry_eq_apply {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ))
    (E : ℝ) (x y : Λ) :
    greenEntry H Λ E x y = greenOp H Λ E (EuclideanSpace.single y (1 : ℂ)) x := by
  rw [greenEntry_def, EuclideanSpace.inner_single_left]
  simp

/-- Each Green's function entry is bounded by the operator norm of `greenOp`. -/
theorem norm_greenEntry_le {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (Λ : Finset (Fin d → ℤ))
    (E : ℝ) (x y : Λ) :
    ‖greenEntry H Λ E x y‖ ≤ ‖greenOp H Λ E‖ := by
  have hx : ‖EuclideanSpace.single x (1 : ℂ)‖ = 1 := EuclideanSpace.orthonormal_single.1 x
  have hy : ‖EuclideanSpace.single y (1 : ℂ)‖ = 1 := EuclideanSpace.orthonormal_single.1 y
  rw [greenEntry_def]
  calc ‖⟪EuclideanSpace.single x (1 : ℂ),
          greenOp H Λ E (EuclideanSpace.single y (1 : ℂ))⟫_ℂ‖
      ≤ ‖EuclideanSpace.single x (1 : ℂ)‖ *
          ‖greenOp H Λ E (EuclideanSpace.single y (1 : ℂ))‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖greenOp H Λ E‖ * ‖EuclideanSpace.single y (1 : ℂ)‖) := by
        rw [hx]; gcongr; exact (greenOp H Λ E).le_opNorm _
    _ = ‖greenOp H Λ E‖ := by rw [hy]; ring

private lemma isUnit_of_injective_boxSpace {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {T : BoxSpace Λ →L[ℂ] BoxSpace Λ} (hinj : Function.Injective T) : IsUnit T := by
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : BoxSpace Λ ≃L[ℂ] BoxSpace Λ :=
    (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨⟨T, (e.symm : BoxSpace Λ →L[ℂ] BoxSpace Λ),
    ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x,
    ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x⟩, rfl⟩

private lemma repr_dirichletOp_sub_apply {d : ℕ} {H : L2Lattice d →L[ℂ] L2Lattice d}
    (hH : IsSelfAdjoint H) (Λ : Finset (Fin d → ℤ)) (E : ℝ) (u : BoxSpace Λ)
    (i : Fin (Fintype.card Λ)) :
    let hA := isHermitian_dirichletMatrix hH Λ
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hS.eigenvectorBasis finrank_euclideanSpace
    b.repr ((dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)) u) i =
      (((hA.eigenvalues₀ i - E : ℝ) : ℂ)) * b.repr u i := by
  intro hA hS b
  have hlin : dirichletOp H Λ u = (dirichletMatrix H Λ).toEuclideanLin u := by
    rw [toEuclideanLin_dirichletMatrix]; rfl
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hlin]
  have heig : b.repr ((dirichletMatrix H Λ).toEuclideanLin u) i =
      (hA.eigenvalues₀ i : ℂ) * b.repr u i :=
    hS.eigenvectorBasis_apply_self_apply finrank_euclideanSpace u i
  rw [heig]
  push_cast
  ring

/-- For self-adjoint `H`, $H_\Lambda - E I$ is invertible in $\mathcal{B}(\ell^2(\Lambda))$ if
and only if $E$ is not an eigenvalue of `dirichletMatrix H Λ`. -/
theorem isUnit_dirichletOp_sub_iff {d : ℕ} {H : L2Lattice d →L[ℂ] L2Lattice d}
    (hH : IsSelfAdjoint H) (Λ : Finset (Fin d → ℤ)) (E : ℝ) :
    IsUnit (dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)) ↔
      ∀ i : Fin (Fintype.card Λ), (isHermitian_dirichletMatrix hH Λ).eigenvalues₀ i ≠ E := by
  let hA := isHermitian_dirichletMatrix hH Λ
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  let T := dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)
  refine ⟨fun hU i hEq ↦ ?_, fun hne ↦ ?_⟩
  · rcases hU with ⟨u, hu⟩
    have hT0 : T (b i) = 0 := by
      apply b.repr.injective
      ext j
      rw [map_zero, PiLp.zero_apply, repr_dirichletOp_sub_apply hH Λ E (b i) j]
      by_cases hji : j = i
      · subst hji; simp [hEq]
      · have hrepr : b.repr (b i) j = 0 := by
          rw [b.repr_self, PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        change ((hA.eigenvalues₀ j - E : ℝ) : ℂ) * b.repr (b i) j = 0
        rw [hrepr, mul_zero]
    have hbi0 : b i = 0 := by
      have h1 : (↑u⁻¹ : BoxSpace Λ →L[ℂ] BoxSpace Λ) (T (b i)) = b i := by
        change ((↑u⁻¹ * (dirichletOp H Λ -
          (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ))) (b i)) = b i
        rw [← hu, Units.inv_mul, one_apply_eq_self]
      rw [hT0, map_zero] at h1
      exact h1.symm
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbi0, norm_zero] at hnorm
    norm_num at hnorm
  · refine isUnit_of_injective_boxSpace fun u v huv ↦ ?_
    have hsub : T (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hrepr : b.repr (u - v) = 0 := by
      ext i
      have hi : b.repr (T (u - v)) i = 0 := by rw [hsub, map_zero, PiLp.zero_apply]
      rw [repr_dirichletOp_sub_apply hH Λ E (u - v) i] at hi
      have hnz : ((hA.eigenvalues₀ i - E : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (hne i)
      exact (mul_eq_zero.mp hi).resolve_left hnz
    exact sub_eq_zero.mp (b.repr.injective (by rw [hrepr, map_zero]))

/-- Right resolvent identity $(H_\Lambda - E I) G_\Lambda(E) = I$. -/
theorem dirichletOp_sub_mul_greenOp {d : ℕ} {H : L2Lattice d →L[ℂ] L2Lattice d}
    {Λ : Finset (Fin d → ℤ)} {E : ℝ}
    (hU : IsUnit (dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ))) :
    (dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)) * greenOp H Λ E = 1 := by
  rw [greenOp_def]
  exact Ring.mul_inverse_cancel _ hU

/-- Left resolvent identity $G_\Lambda(E) (H_\Lambda - E I) = I$. -/
theorem greenOp_mul_dirichletOp_sub {d : ℕ} {H : L2Lattice d →L[ℂ] L2Lattice d}
    {Λ : Finset (Fin d → ℤ)} {E : ℝ}
    (hU : IsUnit (dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ))) :
    greenOp H Λ E * (dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)) = 1 := by
  rw [greenOp_def]
  exact Ring.inverse_mul_cancel _ hU

/-- Spectral-distance resolvent norm bound: if every eigenvalue of $H_\Lambda$ lies at distance
at least $\delta > 0$ from $E$, then $H_\Lambda - E I$ is invertible and
$\|G_\Lambda(E)\| \le \delta^{-1}$. -/
theorem norm_greenOp_le_of_forall_eigenvalue_dist {d : ℕ}
    {H : L2Lattice d →L[ℂ] L2Lattice d} (hH : IsSelfAdjoint H) (Λ : Finset (Fin d → ℤ))
    (E : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ i : Fin (Fintype.card Λ),
      δ ≤ |(isHermitian_dirichletMatrix hH Λ).eigenvalues₀ i - E|) :
    IsUnit (dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)) ∧
      ‖greenOp H Λ E‖ ≤ δ⁻¹ := by
  let hA := isHermitian_dirichletMatrix hH Λ
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  let T := dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)
  have hU : IsUnit T := (isUnit_dirichletOp_sub_iff hH Λ E).mpr fun i hEq ↦ by
    have h1 := hdist i
    rw [hEq, sub_self, abs_zero] at h1
    linarith
  have hcoerc : ∀ u : BoxSpace Λ, δ * ‖u‖ ≤ ‖T u‖ := fun u ↦ by
    have hsq : (δ * ‖u‖) ^ 2 ≤ ‖T u‖ ^ 2 := by
      calc (δ * ‖u‖) ^ 2
          = δ ^ 2 * ‖b.repr u‖ ^ 2 := by rw [mul_pow, b.repr.norm_map]
        _ = δ ^ 2 * ∑ i, ‖b.repr u i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
        _ = ∑ i, δ ^ 2 * ‖b.repr u i‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ i, |hA.eigenvalues₀ i - E| ^ 2 * ‖b.repr u i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hδ.le (hdist i) 2) (sq_nonneg _)
        _ = ∑ i, ‖b.repr (T u) i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [repr_dirichletOp_sub_apply hH Λ E u i, norm_mul, mul_pow, Complex.norm_real,
              Real.norm_eq_abs]
        _ = ‖b.repr (T u)‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
        _ = ‖T u‖ ^ 2 := by rw [b.repr.norm_map]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  refine ⟨hU, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le) fun v ↦ ?_⟩
  have hv : T (greenOp H Λ E v) = v := by
    change (T * greenOp H Λ E) v = v
    rw [dirichletOp_sub_mul_greenOp hU, one_apply_eq_self]
  have hbd := hcoerc (greenOp H Λ E v)
  rw [hv] at hbd
  exact (le_inv_mul_iff₀ hδ).mpr hbd

/-- The boundary coupling matrix entry $\Gamma_\Lambda(z, z')$, equal to $\varepsilon$ when
$z \in \Lambda$, $z' \notin \Lambda$, and $\|z - z'\|_1 = 1$, and $0$ otherwise. -/
def couplingEntry {d : ℕ} (ε : ℝ) (Λ : Finset (Fin d → ℤ)) (z z' : Fin d → ℤ) : ℂ :=
  if z ∈ Λ ∧ z' ∉ Λ ∧ l1Norm (z - z') = 1 then (ε : ℂ) else 0

/-- Unfolding formula for `couplingEntry`. -/
theorem couplingEntry_def {d : ℕ} (ε : ℝ) (Λ : Finset (Fin d → ℤ)) (z z' : Fin d → ℤ) :
    couplingEntry ε Λ z z' =
      if z ∈ Λ ∧ z' ∉ Λ ∧ l1Norm (z - z') = 1 then (ε : ℂ) else 0 := by rfl

/-- The Poisson formula for discrete Schrödinger operators
$H = \varepsilon \Delta + V$ on $\mathbb{Z}^d$: any formal solution $\psi$ of $H \psi = E \psi$
recovers its interior values on $\Lambda$ from its values on the outer boundary
$\partial^+ \Lambda$ via the finite-volume Green's function $G_\Lambda(E)$. -/
theorem poisson_formula {d : ℕ} (ε : ℝ) (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤)
    (Λ : Finset (Fin d → ℤ)) (E : ℝ) (ψ : (Fin d → ℤ) → ℂ)
    (hψ : ∀ x : Fin d → ℤ,
      (ε : ℂ) * (∑ y ∈ PeriodicSchrodinger.l1SphereAt d x, ψ y) + (V x : ℂ) * ψ x =
        (E : ℂ) * ψ x)
    (hU : IsUnit (dirichletOp ((ε : ℂ) • PeriodicSchrodinger.discreteLaplacian d +
      PeriodicSchrodinger.diagonalPotential V) Λ -
      (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)))
    (x : Λ) :
    ψ x = - ∑ z : Λ, ∑ z' ∈ outerBoundary Λ,
      greenEntry ((ε : ℂ) • PeriodicSchrodinger.discreteLaplacian d +
        PeriodicSchrodinger.diagonalPotential V) Λ E x z *
        couplingEntry ε Λ z z' * ψ z' := by
  let H : L2Lattice d →L[ℂ] L2Lattice d :=
    (ε : ℂ) • PeriodicSchrodinger.discreteLaplacian d + PeriodicSchrodinger.diagonalPotential V
  let T : BoxSpace Λ →L[ℂ] BoxSpace Λ :=
    dirichletOp H Λ - (E : ℂ) • ContinuousLinearMap.id ℂ (BoxSpace Λ)
  let u : BoxSpace Λ := WithLp.toLp 2 (fun z : Λ ↦ ψ z)
  let w : BoxSpace Λ := WithLp.toLp 2 (fun z : Λ ↦
    ∑ z' ∈ outerBoundary Λ, couplingEntry ε Λ z z' * ψ z')
  have hTu : T u = -w := by
    ext z
    simp only [T, H, sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, dirichletOp_apply, add_apply, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, PeriodicSchrodinger.diagonalPotential_apply,
      PeriodicSchrodinger.discreteLaplacian_apply_eq_sum_l1Dist, boxInclusion_apply_coe]
    have hu_z : u z = ψ z := rfl
    have hw_z : w z = ∑ z' ∈ outerBoundary Λ, couplingEntry ε Λ z z' * ψ z' := rfl
    rw [hu_z, hw_z]
    have hsplit : ∑ y ∈ PeriodicSchrodinger.l1SphereAt d z, boxInclusion Λ u y =
        (∑ y ∈ PeriodicSchrodinger.l1SphereAt d z, ψ y) -
          ∑ y ∈ (PeriodicSchrodinger.l1SphereAt d z).filter (· ∉ Λ), ψ y := by
      have h1 := (Finset.sum_filter_add_sum_filter_not
        (PeriodicSchrodinger.l1SphereAt d z) (· ∈ Λ) (fun y ↦ boxInclusion Λ u y)).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (PeriodicSchrodinger.l1SphereAt d z) (· ∈ Λ) ψ).symm
      have hzero : ∑ y ∈ (PeriodicSchrodinger.l1SphereAt d z).filter (fun y ↦ ¬ y ∈ Λ),
          boxInclusion Λ u y = 0 :=
        Finset.sum_eq_zero fun y hy ↦
          boxInclusion_apply_of_notMem Λ u (Finset.mem_filter.mp hy).2
      have hsame : ∑ y ∈ (PeriodicSchrodinger.l1SphereAt d z).filter (· ∈ Λ),
          boxInclusion Λ u y =
          ∑ y ∈ (PeriodicSchrodinger.l1SphereAt d z).filter (· ∈ Λ), ψ y :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [boxInclusion_apply_of_mem Λ u (Finset.mem_filter.mp hy).2]
      rw [h1, hzero, add_zero, hsame]
      exact eq_sub_of_add_eq h2.symm
    have hbdry : ∑ z' ∈ outerBoundary Λ, couplingEntry ε Λ z z' * ψ z' =
        (ε : ℂ) * ∑ y ∈ (PeriodicSchrodinger.l1SphereAt d z).filter (· ∉ Λ), ψ y := by
      rw [Finset.mul_sum]
      have hfilt : (outerBoundary Λ).filter (fun z' ↦ l1Norm ((z : Fin d → ℤ) - z') = 1) =
          (PeriodicSchrodinger.l1SphereAt d z).filter (· ∉ Λ) := by
        ext y
        simp only [Finset.mem_filter, mem_outerBoundary_iff,
          PeriodicSchrodinger.mem_l1SphereAt_iff]
        have hsymm : (∑ j : Fin d, (y j - (z : Fin d → ℤ) j).natAbs = 1) ↔
            l1Norm ((z : Fin d → ℤ) - y) = 1 := by
          change l1Norm (y - (z : Fin d → ℤ)) = 1 ↔ l1Norm ((z : Fin d → ℤ) - y) = 1
          rw [l1Norm_sub_comm]
        rw [hsymm]
        exact ⟨fun ⟨⟨hy, _⟩, hd⟩ ↦ ⟨hd, hy⟩, fun ⟨hd, hy⟩ ↦ ⟨⟨hy, z, z.2, hd⟩, hd⟩⟩
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z' hz' ↦ ?_
      have hz'_not : z' ∉ Λ := (mem_outerBoundary_iff.mp hz').1
      rw [couplingEntry_def]
      by_cases hd : l1Norm ((z : Fin d → ℤ) - z') = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨z.2, hz'_not, hd⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hd),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd), zero_mul]
    rw [hsplit, hbdry]
    have hsol := hψ (z : Fin d → ℤ)
    linear_combination hsol
  have hu_eq : u = - greenOp H Λ E w := by
    have h1 : (greenOp H Λ E * T) u = greenOp H Λ E (-w) := congrArg (greenOp H Λ E) hTu
    rw [greenOp_mul_dirichletOp_sub hU, one_apply_eq_self, map_neg] at h1
    exact h1
  have hx : ψ x = - (greenOp H Λ E w) x := by
    change u x = - (greenOp H Λ E w) x
    rw [hu_eq, PiLp.neg_apply]
  have hgw : ⟪EuclideanSpace.single x (1 : ℂ), greenOp H Λ E w⟫_ℂ = (greenOp H Λ E w) x := by
    simp [EuclideanSpace.inner_single_left]
  rw [hx, ← hgw]
  congr 1
  conv_lhs => rw [euclideanSpace_eq_sum_single w]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, ← greenEntry_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change (∑ z' ∈ outerBoundary Λ, couplingEntry ε Λ z z' * ψ z') *
      greenEntry H Λ E x z = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z' _ ↦ by ring

/-! ### 4. Spectral and Dynamical Localization Predicates, Propagators, and IDS -/

/-- An exponentially decaying eigenvector $\psi \in \ell^2(\mathbb{Z}^d) \setminus \{0\}$ of $H$
at real energy $E$: $H \psi = E \psi$ and $|\psi(x)| \le C e^{-\gamma \|x\|_1}$ for some
$C, \gamma > 0$. -/
def IsExponentiallyDecayingEigenvec {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (E : ℝ)
    (ψ : L2Lattice d) : Prop :=
  ψ ≠ 0 ∧ H ψ = (E : ℂ) • ψ ∧
    ∃ C > 0, ∃ γ > 0, ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ C * Real.exp (-γ * l1NormReal x)

/-- Characterization of `IsExponentiallyDecayingEigenvec`. -/
theorem isExponentiallyDecayingEigenvec_iff {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (E : ℝ)
    (ψ : L2Lattice d) :
    IsExponentiallyDecayingEigenvec H E ψ ↔
      ψ ≠ 0 ∧ H ψ = (E : ℂ) • ψ ∧
        ∃ C > 0, ∃ γ > 0, ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ C * Real.exp (-γ * l1NormReal x) := by rfl

/-- Anderson localization for a bounded operator $H$ on $\ell^2(\mathbb{Z}^d)$: $H$ is
self-adjoint and its exponentially decaying eigenvectors span a dense subspace. -/
def HasAndersonLocalization {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) : Prop :=
  IsSelfAdjoint H ∧
    (Submodule.span ℂ {ψ | ∃ E : ℝ, IsExponentiallyDecayingEigenvec H E ψ}).topologicalClosure = ⊤

/-- Characterization of `HasAndersonLocalization`. -/
theorem hasAndersonLocalization_iff {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) :
    HasAndersonLocalization H ↔
      IsSelfAdjoint H ∧
        (Submodule.span ℂ
          {ψ | ∃ E : ℝ, IsExponentiallyDecayingEigenvec H E ψ}).topologicalClosure = ⊤ := by rfl

/-- The time-evolution propagator $e^{i t H}$ of a bounded operator $H$ on
$\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
def propagator {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (t : ℝ) :
    L2Lattice d →L[ℂ] L2Lattice d :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

/-- Unfolding formula for `propagator`. -/
theorem propagator_def {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (t : ℝ) :
    propagator H t = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by rfl

/-- At $t = 0$, the propagator is the identity operator. -/
@[simp]
theorem propagator_zero {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) :
    propagator H 0 = 1 := by
  simp [propagator_def]

/-- Group law for the propagator: $e^{i(s + t)H} = e^{isH} e^{itH}$. -/
theorem propagator_add {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (s t : ℝ) :
    propagator H (s + t) = propagator H s * propagator H t := by
  have : NormedAlgebra ℚ (L2Lattice d →L[ℂ] L2Lattice d) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [propagator_def, propagator_def, propagator_def]
  have hsum : (Complex.I * ((s + t : ℝ) : ℂ)) • H =
      (Complex.I * (s : ℂ)) • H + (Complex.I * (t : ℂ)) • H := by
    rw [Complex.ofReal_add, mul_add, add_smul]
  rw [hsum]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl H).smul_left (Complex.I * (s : ℂ))).smul_right (Complex.I * (t : ℂ)))

/-- For self-adjoint $H$, `propagator H t` is unitary in $\mathcal{B}(\ell^2(\mathbb{Z}^d))$. -/
theorem propagator_mem_unitary {d : ℕ} {H : L2Lattice d →L[ℂ] L2Lattice d}
    (hH : IsSelfAdjoint H) (t : ℝ) :
    propagator H t ∈ unitary (L2Lattice d →L[ℂ] L2Lattice d) := by
  have : NormedAlgebra ℚ (L2Lattice d →L[ℂ] L2Lattice d) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [propagator_def]
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hH.star_eq, star_mul', RCLike.star_def,
    Complex.conj_I, Complex.conj_ofReal]
  simp only [mul_neg, neg_smul, mul_comm]

/-- For self-adjoint $H$, `propagator H t` preserves the $\ell^2$ norm of every vector. -/
theorem norm_propagator_apply_eq {d : ℕ} {H : L2Lattice d →L[ℂ] L2Lattice d}
    (hH : IsSelfAdjoint H) (t : ℝ) (ψ : L2Lattice d) :
    ‖propagator H t ψ‖ = ‖ψ‖ := by
  have hu := (Unitary.mem_iff.mp (propagator_mem_unitary hH t)).1
  have hinner : ⟪propagator H t ψ, propagator H t ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪ψ, (star (propagator H t) * propagator H t) ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ
    rw [hu, one_apply_eq_self]
  have hsq : ‖propagator H t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 := congrArg Complex.re hinner
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h1
    exact h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Strong dynamical localization in expectation over the phase parameter
$\theta \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$ for a family of lattice operators
$H(\theta)$ on $\ell^2(\mathbb{Z}^d)$. -/
def HasStrongDynamicalLocalization {d : ℕ}
    (H : UnitAddCircle → L2Lattice d →L[ℂ] L2Lattice d) : Prop :=
  ∀ q : ℝ, 0 < q →
    (∫⁻ θ : UnitAddCircle, ⨆ t : ℝ, ∑' x : Fin d → ℤ,
      ENNReal.ofReal ((1 + l1NormReal x) ^ q *
        ‖⟪propagator (H θ) t (lp.single 2 0 (1 : ℂ)),
          lp.single 2 x (1 : ℂ)⟫_ℂ‖) ∂MeasureTheory.volume) < ⊤

/-- Characterization of `HasStrongDynamicalLocalization`. -/
theorem hasStrongDynamicalLocalization_iff {d : ℕ}
    (H : UnitAddCircle → L2Lattice d →L[ℂ] L2Lattice d) :
    HasStrongDynamicalLocalization H ↔
      ∀ q : ℝ, 0 < q →
        (∫⁻ θ : UnitAddCircle, ⨆ t : ℝ, ∑' x : Fin d → ℤ,
          ENNReal.ofReal ((1 + l1NormReal x) ^ q *
            ‖⟪propagator (H θ) t (lp.single 2 0 (1 : ℂ)),
              lp.single 2 x (1 : ℂ)⟫_ℂ‖) ∂MeasureTheory.volume) < ⊤ := by rfl

/-- Finite-volume integrated density of states (normalized eigenvalue counting function)
$N_\Lambda(E) = |\Lambda|^{-1} \#\{\lambda_i(H_\Lambda) \le E\}$. -/
def idsFiniteVol {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (hH : IsSelfAdjoint H)
    (Λ : Finset (Fin d → ℤ)) (E : ℝ) : ℝ :=
  ((@Finset.filter _ (fun i : Fin (Fintype.card Λ) ↦
    (isHermitian_dirichletMatrix hH Λ).eigenvalues₀ i ≤ E)
    (Classical.decPred _) Finset.univ).card : ℝ) / (Λ.card : ℝ)

/-- Unfolding formula for `idsFiniteVol`. -/
theorem idsFiniteVol_def {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (hH : IsSelfAdjoint H)
    (Λ : Finset (Fin d → ℤ)) (E : ℝ) :
    idsFiniteVol H hH Λ E =
      ((@Finset.filter _ (fun i : Fin (Fintype.card Λ) ↦
        (isHermitian_dirichletMatrix hH Λ).eigenvalues₀ i ≤ E)
        (Classical.decPred _) Finset.univ).card : ℝ) / (Λ.card : ℝ) := by rfl

/-- Nonnegativity of `idsFiniteVol`. -/
theorem idsFiniteVol_nonneg {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (hH : IsSelfAdjoint H)
    (Λ : Finset (Fin d → ℤ)) (E : ℝ) :
    0 ≤ idsFiniteVol H hH Λ E :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `idsFiniteVol H hH Λ E ≤ 1`. -/
theorem idsFiniteVol_le_one {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (hH : IsSelfAdjoint H)
    (Λ : Finset (Fin d → ℤ)) (E : ℝ) :
    idsFiniteVol H hH Λ E ≤ 1 := by
  rw [idsFiniteVol_def]
  by_cases hΛ : Λ.card = 0
  · simp [hΛ]
  · have hpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΛ)
    rw [div_le_one hpos]
    have hcard : (@Finset.filter _ (fun i : Fin (Fintype.card Λ) ↦
        (isHermitian_dirichletMatrix hH Λ).eigenvalues₀ i ≤ E)
        (Classical.decPred _) Finset.univ).card ≤ Λ.card := by
      calc (@Finset.filter _ (fun i : Fin (Fintype.card Λ) ↦
            (isHermitian_dirichletMatrix hH Λ).eigenvalues₀ i ≤ E)
            (Classical.decPred _) Finset.univ).card
          ≤ (Finset.univ : Finset (Fin (Fintype.card Λ))).card := Finset.card_filter_le _ _
        _ = Fintype.card Λ := by simp
        _ = Λ.card := Fintype.card_coe Λ
    exact Nat.cast_le.mpr hcard

/-- Monotonicity of `idsFiniteVol H hH Λ` in the energy parameter `E`. -/
theorem idsFiniteVol_mono {d : ℕ} (H : L2Lattice d →L[ℂ] L2Lattice d) (hH : IsSelfAdjoint H)
    (Λ : Finset (Fin d → ℤ)) :
    Monotone (idsFiniteVol H hH Λ) := by
  intro E₁ E₂ hE
  rw [idsFiniteVol_def, idsFiniteVol_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans hE⟩

/-- The infinite-volume integrated density of states (IDS) defined as the thermodynamic limit
over $\ell^1$-balls of the phase-averaged finite-volume eigenvalue counting function. -/
def integratedDensityOfStates {d : ℕ} (H : UnitAddCircle → L2Lattice d →L[ℂ] L2Lattice d)
    (hH : ∀ θ, IsSelfAdjoint (H θ)) (E : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun N : ℕ ↦ ∫ θ : UnitAddCircle, idsFiniteVol (H θ) (hH θ) (l1Ball d N) E
      ∂MeasureTheory.volume)

/-- Unfolding formula for `integratedDensityOfStates`. -/
theorem integratedDensityOfStates_def {d : ℕ}
    (H : UnitAddCircle → L2Lattice d →L[ℂ] L2Lattice d)
    (hH : ∀ θ, IsSelfAdjoint (H θ)) (E : ℝ) :
    integratedDensityOfStates H hH E =
      Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ ∫ θ : UnitAddCircle, idsFiniteVol (H θ) (hH θ) (l1Ball d N) E
          ∂MeasureTheory.volume) := by rfl

/-! ### 5. Positive and Negative Witnesses -/

/-- Every standard basis vector `lp.single 2 n 1` is an exponentially decaying eigenvector of
the zero operator at energy $0$. -/
theorem isExponentiallyDecayingEigenvec_zero_single {d : ℕ} (n : Fin d → ℤ) :
    IsExponentiallyDecayingEigenvec (0 : L2Lattice d →L[ℂ] L2Lattice d) 0
      (lp.single 2 n (1 : ℂ)) := by
  refine ⟨?_, by simp, Real.exp (l1NormReal n), Real.exp_pos _, 1, zero_lt_one, fun x ↦ ?_⟩
  · intro h
    have h0 : (lp.single 2 n (1 : ℂ) : L2Lattice d) n = 0 := by rw [h]; rfl
    simp at h0
  · by_cases hx : x = n
    · subst hx
      simp [← Real.exp_add]
    · rw [lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 n (1 : ℂ) hx, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- The zero operator on $\ell^2(\mathbb{Z}^d)$ satisfies `HasAndersonLocalization`. -/
theorem hasAndersonLocalization_zero (d : ℕ) :
    HasAndersonLocalization (0 : L2Lattice d →L[ℂ] L2Lattice d) := by
  refine ⟨IsSelfAdjoint.zero _, ?_⟩
  let K : Submodule ℂ (L2Lattice d) :=
    Submodule.span ℂ
      {ψ | ∃ E : ℝ, IsExponentiallyDecayingEigenvec (0 : L2Lattice d →L[ℂ] L2Lattice d) E ψ}
  have hKorth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    ext n
    have hmem : lp.single 2 n (1 : ℂ) ∈ K :=
      Submodule.subset_span ⟨0, isExponentiallyDecayingEigenvec_zero_single n⟩
    have h0 : ⟪lp.single 2 n (1 : ℂ), φ⟫_ℂ = 0 := by
      rw [Submodule.mem_orthogonal'] at hφ
      have := hφ (lp.single 2 n (1 : ℂ)) hmem
      rwa [inner_eq_zero_symm] at this
    rw [lp.inner_single_left] at h0
    simpa using h0
  calc K.topologicalClosure = Kᗮᗮ := (Submodule.orthogonal_orthogonal_eq_closure (K := K)).symm
    _ = (⊥ : Submodule ℂ (L2Lattice d))ᗮ := by rw [hKorth]
    _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- `PeriodicSchrodinger.diagonalPotential 0` satisfies `HasAndersonLocalization`. -/
theorem hasAndersonLocalization_diagonalPotential_zero (d : ℕ) :
    HasAndersonLocalization
      (PeriodicSchrodinger.diagonalPotential (0 : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤)) := by
  have h0 : PeriodicSchrodinger.diagonalPotential (0 : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) = 0 := by
    ext ψ n; simp
  rw [h0]
  exact hasAndersonLocalization_zero d

/-- The constant zero family satisfies `HasStrongDynamicalLocalization`. -/
theorem hasStrongDynamicalLocalization_zero (d : ℕ) :
    HasStrongDynamicalLocalization
      (fun _ : UnitAddCircle ↦ (0 : L2Lattice d →L[ℂ] L2Lattice d)) := by
  intro q _
  have hprop : ∀ t : ℝ, propagator (0 : L2Lattice d →L[ℂ] L2Lattice d) t = 1 := fun t ↦ by
    simp [propagator_def]
  have hinner : ∀ x : Fin d → ℤ,
      ‖⟪(1 : L2Lattice d →L[ℂ] L2Lattice d) (lp.single 2 0 (1 : ℂ)),
        lp.single 2 x (1 : ℂ)⟫_ℂ‖ = if x = 0 then 1 else 0 := fun x ↦ by
    rw [one_apply_eq_self, lp.inner_single_left]
    by_cases hx : x = 0
    · subst hx; simp
    · rw [lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 x (1 : ℂ) (Ne.symm hx)]
      simp [hx]
  have htsum : ∀ t : ℝ,
      (∑' x : Fin d → ℤ, ENNReal.ofReal ((1 + l1NormReal x) ^ q *
        ‖⟪propagator (0 : L2Lattice d →L[ℂ] L2Lattice d) t (lp.single 2 0 (1 : ℂ)),
          lp.single 2 x (1 : ℂ)⟫_ℂ‖)) = 1 := fun t ↦ by
    simp_rw [hprop t, hinner]
    rw [tsum_eq_single (0 : Fin d → ℤ)]
    · simp
    · intro x hx; simp [hx]
  simp_rw [htsum, ciSup_const]
  rw [MeasureTheory.lintegral_const, one_mul, AddCircle.volume_eq_smul_haarAddCircle]
  simp [MeasureTheory.measure_univ]

/-- The zero vector is never an exponentially decaying eigenvector. -/
theorem not_isExponentiallyDecayingEigenvec_zero {d : ℕ}
    (H : L2Lattice d →L[ℂ] L2Lattice d) (E : ℝ) :
    ¬ IsExponentiallyDecayingEigenvec H E 0 := fun h ↦ h.1 rfl

/-- The $1$-dimensional discrete Laplacian has no exponentially decaying eigenvector at
energy $E = 0$. -/
theorem not_isExponentiallyDecayingEigenvec_discreteLaplacian_one_zero (ψ : L2Lattice 1) :
    ¬ IsExponentiallyDecayingEigenvec (PeriodicSchrodinger.discreteLaplacian 1) 0 ψ := by
  rintro ⟨hψ_ne, heig, C, hC, γ, hγ, hdec⟩
  have hrec : ∀ n : ℤ, ψ (fun _ ↦ n + 2) = -ψ (fun _ ↦ n) := fun n ↦ by
    have h0 := congrArg (fun f : L2Lattice 1 ↦ f (fun _ ↦ n + 1)) heig
    simp only [PeriodicSchrodinger.discreteLaplacian_apply, Fin.sum_univ_one,
      Complex.ofReal_zero, zero_smul, lp.coeFn_zero, Pi.zero_apply] at h0
    have hadd : (fun _ : Fin 1 ↦ n + 1) + PeriodicSchrodinger.coordUnit 1 0 =
        fun _ ↦ n + 2 := by
      ext i; fin_cases i; simp [PeriodicSchrodinger.coordUnit_apply]; ring
    have hsub : (fun _ : Fin 1 ↦ n + 1) - PeriodicSchrodinger.coordUnit 1 0 =
        fun _ ↦ n := by
      ext i; fin_cases i; simp [PeriodicSchrodinger.coordUnit_apply]
    rw [hadd, hsub] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hstep : ∀ n : ℤ, ∀ k : ℕ, ‖ψ (fun _ ↦ n + 2 * (k : ℤ))‖ = ‖ψ (fun _ ↦ n)‖ := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : n + 2 * ((k + 1 : ℕ) : ℤ) = (n + 2 * (k : ℤ)) + 2 := by push_cast; ring
      rw [h1, hrec, norm_neg, ih]
  apply hψ_ne
  ext x
  have hx : x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
  rw [hx, lp.coeFn_zero, Pi.zero_apply]
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  by_contra hpos
  push Not at hpos
  have hlt : 0 < ‖ψ (fun _ ↦ x 0)‖ := hpos
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log (C / ‖ψ (fun _ ↦ x 0)‖) / γ + |(x 0 : ℝ)|) / 2)
  have hnorm_ge : l1NormReal (fun _ : Fin 1 ↦ x 0 + 2 * (k : ℤ)) ≥
      2 * (k : ℝ) - |(x 0 : ℝ)| := by
    rw [l1NormReal_eq_sum_abs, Fin.sum_univ_one]
    have htri : |(x 0 : ℝ) + 2 * (k : ℝ)| + |-(x 0 : ℝ)| ≥ |2 * (k : ℝ)| := by
      calc |2 * (k : ℝ)| = |(x 0 : ℝ) + 2 * (k : ℝ) + -(x 0 : ℝ)| := by ring_nf
        _ ≤ |(x 0 : ℝ) + 2 * (k : ℝ)| + |-(x 0 : ℝ)| := abs_add_le _ _
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))] at htri
    push_cast
    linarith
  have hbound : ‖ψ (fun _ ↦ x 0)‖ ≤ C * Real.exp (-γ * (2 * (k : ℝ) - |(x 0 : ℝ)|)) := by
    rw [← hstep (x 0) k]
    refine (hdec (fun _ ↦ x 0 + 2 * (k : ℤ))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) hC.le
  have hexp_lt : C * Real.exp (-γ * (2 * (k : ℝ) - |(x 0 : ℝ)|)) < ‖ψ (fun _ ↦ x 0)‖ := by
    have h1 : Real.log (C / ‖ψ (fun _ ↦ x 0)‖) < γ * (2 * (k : ℝ) - |(x 0 : ℝ)|) := by
      have h2 : Real.log (C / ‖ψ (fun _ ↦ x 0)‖) / γ < 2 * (k : ℝ) - |(x 0 : ℝ)| := by
        linarith
      linarith [(div_lt_iff₀ hγ).mp h2]
    have h2 : C / ‖ψ (fun _ ↦ x 0)‖ < Real.exp (γ * (2 * (k : ℝ) - |(x 0 : ℝ)|)) := by
      rw [← Real.exp_log (div_pos hC hlt)]
      exact Real.exp_lt_exp.mpr h1
    have h3 : C < ‖ψ (fun _ ↦ x 0)‖ * Real.exp (γ * (2 * (k : ℝ) - |(x 0 : ℝ)|)) := by
      linarith [(div_lt_iff₀ hlt).mp h2]
    calc C * Real.exp (-γ * (2 * (k : ℝ) - |(x 0 : ℝ)|))
        = C * (Real.exp (γ * (2 * (k : ℝ) - |(x 0 : ℝ)|)))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
      _ < ‖ψ (fun _ ↦ x 0)‖ * Real.exp (γ * (2 * (k : ℝ) - |(x 0 : ℝ)|)) *
            (Real.exp (γ * (2 * (k : ℝ) - |(x 0 : ℝ)|)))⁻¹ := by
            exact mul_lt_mul_of_pos_right h3 (inv_pos.mpr (Real.exp_pos _))
      _ = ‖ψ (fun _ ↦ x 0)‖ := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  linarith

/-- On the singleton box `{0}`, the Dirichlet matrix of `0` vanishes identically. -/
theorem dirichletMatrix_zero_singleton (d : ℕ) :
    dirichletMatrix (0 : L2Lattice d →L[ℂ] L2Lattice d) {(0 : Fin d → ℤ)} = 0 := by
  ext x y
  simp [dirichletMatrix_apply]

/-- For the constant zero family on $\mathbb{Z}^d$, the integrated density of states equals the
Heaviside step function $\mathbf{1}_{[0, \infty)}(E)$. -/
theorem integratedDensityOfStates_zero (d : ℕ) (E : ℝ) :
    integratedDensityOfStates
      (fun _ : UnitAddCircle ↦ (0 : L2Lattice d →L[ℂ] L2Lattice d))
      (fun _ ↦ IsSelfAdjoint.zero _) E = if 0 ≤ E then 1 else 0 := by
  have heig : ∀ (Λ : Finset (Fin d → ℤ)) (i : Fin (Fintype.card Λ)),
      Matrix.IsHermitian.eigenvalues₀
        (isHermitian_dirichletMatrix (IsSelfAdjoint.zero (L2Lattice d →L[ℂ] L2Lattice d)) Λ) i =
        0 := fun Λ i ↦ by
    let hA := isHermitian_dirichletMatrix (IsSelfAdjoint.zero (L2Lattice d →L[ℂ] L2Lattice d)) Λ
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hS.eigenvectorBasis finrank_euclideanSpace
    have h0 : b.repr ((dirichletMatrix (0 : L2Lattice d →L[ℂ] L2Lattice d) Λ).toEuclideanLin
        (b i)) i = 0 := by
      have hm : dirichletMatrix (0 : L2Lattice d →L[ℂ] L2Lattice d) Λ = 0 := by
        ext x y; simp [dirichletMatrix_apply]
      simp [hm]
    have h1 := hS.eigenvectorBasis_apply_self_apply finrank_euclideanSpace (b i) i
    rw [h0, b.repr_self] at h1
    simp only [PiLp.single_apply, ↓reduceIte, mul_one] at h1
    exact Complex.ofReal_eq_zero.mp h1.symm
  have hids : ∀ N : ℕ,
      idsFiniteVol (0 : L2Lattice d →L[ℂ] L2Lattice d) (IsSelfAdjoint.zero _)
        (l1Ball d N) E = if 0 ≤ E then 1 else 0 := fun N ↦ by
    rw [idsFiniteVol_def]
    have hne : (l1Ball d N).Nonempty := ⟨0, zero_mem_l1Ball (Nat.cast_nonneg N)⟩
    have hpos : ((l1Ball d N).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    by_cases hE : 0 ≤ E
    · have hfilt : (@Finset.filter _ (fun i : Fin (Fintype.card (l1Ball d N)) ↦
          Matrix.IsHermitian.eigenvalues₀
            (isHermitian_dirichletMatrix (IsSelfAdjoint.zero _) (l1Ball d N)) i ≤ E)
          (Classical.decPred _) Finset.univ) = Finset.univ := by
        ext i; simp [heig, hE]
      rw [hfilt, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, div_self hpos,
        ite_eq_left_iff.mpr fun h ↦ absurd hE h]
    · have hfilt : (@Finset.filter _ (fun i : Fin (Fintype.card (l1Ball d N)) ↦
          Matrix.IsHermitian.eigenvalues₀
            (isHermitian_dirichletMatrix (IsSelfAdjoint.zero _) (l1Ball d N)) i ≤ E)
          (Classical.decPred _) Finset.univ) = ∅ := by
        ext i; simp [heig, hE]
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div,
        ite_eq_right_iff.mpr fun h ↦ absurd h hE]
  rw [integratedDensityOfStates_def]
  simp_rw [hids, MeasureTheory.integral_const, smul_eq_mul,
    AddCircle.volume_eq_smul_haarAddCircle]
  simp only [MeasureTheory.measureReal_def, smul_apply,
    MeasureTheory.measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_mul]
  exact tendsto_const_nhds.limUnder_eq

end LatticeSchrodinger

end
end
