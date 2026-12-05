module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.Triangulation
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Topology.ContinuousMap.Algebra

import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.VertexStar
import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import PaperLib.NumericalAnalysis.FiniteElement.SimplexTriangulation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Conforming Lagrange and Discontinuous Galerkin Spaces on Freudenthal Meshes

Scalar and vector continuous Lagrange ($CG_k$, $CG_{k,0}$) and discontinuous Galerkin ($DG_m$)
finite element submodules on uniform Freudenthal–Kuhn triangulations of $(0, 1)^d$ inside
`TauCeti.W1p`, `TauCeti.W1p0`, `TauCeti.PDE.SobolevH1Vec`, `TauCeti.PDE.SobolevH10Vec`, and
`MeasureTheory.Lp`, with Sobolev lifts, continuous representatives, finite-dimensionality,
divergence-range inclusion into zero-mean $DG_{k-1}$, dyadic refinement nesting ($N \mapsto 2 N$),
quadratic subcube bubbles ($k \ge 2$), and $N = 1, k = 1$ boundary sharpness.

## Main declarations
- `unitCubeOpens`, `IsFreudenthalCGFun`, `IsFreudenthalCG0Fun`, `IsFreudenthalCGFun.toW1p`,
  `IsFreudenthalCGFun.existsUnique_w1p`, `IsFreudenthalCG0Fun.toW1p0`.
- `freudenthalScalarCGSubmodule`, `freudenthalScalarCG0Submodule`, `freudenthalCGVecSubmodule`,
  `freudenthalCG0VecSubmodule`, `freudenthalDGSubmodule`, `freudenthalDivRangeSubmodule`,
  `freudenthalScalarCGRep`, `freudenthalCGVecRep`, `freudenthalDivRangeSubmodule_le`,
  `freudenthalScalarCGSubmodule_le_two_mul`, `freudenthalDGSubmodule_le_two_mul`,
  `freudenthalSubcubeBubble`, `nontrivial_freudenthalDivRangeSubmodule`,
  `freudenthalDivRangeSubmodule_one_one_eq_bot`. -/
public section
noncomputable section
namespace FiniteElement
open MeasureTheory MvPolynomial Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev PolySub (d k : ℕ) := Module.polyFunSubmodule (Euc d) k

private abbrev fSimplex := freudenthalSimplex

private abbrev cellInt (d N : ℕ) (hN : 1 ≤ N) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) := interior
  (freudenthalSimplex d N hN b π).closedInterior

/-! ### 1. Open Unit Hypercube `unitCubeOpens` and Full-Measure Simplex Interiors -/

/-- The open unit hypercube $(0, 1)^d \subset \mathbb{R}^d$ bundled in `TopologicalSpace.Opens`. -/
@[expose, reducible] def unitCubeOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) := ⟨unitCubeOpen
  d, isOpen_unitCubeOpen d⟩

private abbrev CubeW1p (d : ℕ) := W1p volume (unitCubeOpens d) 2

private abbrev CubeW1p0 (d : ℕ) := W1p0 volume (unitCubeOpens d) 2

private abbrev CubeH10Vec (d : ℕ) := SobolevH10Vec (unitCubeOpens d)

private abbrev CubeOpenLp (d : ℕ) := Lp ℝ 2 (volume.restrict (unitCubeOpen d))

theorem unitCubeOpens_def (d : ℕ) : unitCubeOpens d = ⟨unitCubeOpen d, isOpen_unitCubeOpen d⟩ := rfl

@[simp, grind =] theorem coe_unitCubeOpens (d : ℕ) : (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin
  d))) = unitCubeOpen d := rfl

@[grind =] theorem mem_unitCubeOpens_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} : x ∈
  unitCubeOpens d ↔ x ∈ unitCubeOpen d := Iff.rfl

theorem volume_unitCubeOpens_lt_top (d : ℕ) : volume (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin
  d))) < ⊤ := by simp

private lemma convex_closedInterior_simplex {d : ℕ} (S : Affine.Simplex ℝ (Euc d) d) : Convex ℝ
  S.closedInterior := S.convexHull_eq_closedInterior ▸ convex_convexHull ℝ (Set.range S.points)

theorem interior_closedInterior_freudenthalSimplex_subset_unitCubeOpen {d N : ℕ} (hN : 1 ≤ N) {b :
  Fin d → ℤ} (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d)) : interior (freudenthalSimplex
  d N hN b π).closedInterior ⊆ unitCubeOpen d := (interior_mono
  (closedInterior_freudenthalSimplex_subset_unitCubeClosed hN (mem_cubeBaseFinset_iff.mp hb)
  π)).trans_eq (interior_unitCubeClosed d)

private lemma ae_cell {d N : ℕ} {hN : 1 ≤ N} {b : Fin d → ℤ} (hb : b ∈ cubeBaseFinset d N) (π :
  Equiv.Perm (Fin d)) {P : Euc d → Prop} (h : ∀ᵐ x ∂volume.restrict (unitCubeOpen d), P x) : ∀ᵐ x
  ∂volume.restrict (cellInt d N hN b π), P x := ae_restrict_of_ae_restrict_of_subset
  (interior_closedInterior_freudenthalSimplex_subset_unitCubeOpen hN hb π) h

theorem volume_closedInterior_diff_interior_freudenthalSimplex {d N : ℕ} (hN : 1 ≤ N) (b : Fin d →
    ℤ) (π : Equiv.Perm (Fin d)) : volume ((freudenthalSimplex d N hN b π).closedInterior \
    interior (freudenthalSimplex d N hN b π).closedInterior) = 0 := by
  let S := fSimplex d N hN b π
  rw [show S.closedInterior \ interior S.closedInterior = frontier S.closedInterior by
    rw [frontier, S.isClosed_closedInterior.closure_eq]]
  exact (convex_closedInterior_simplex S).addHaar_frontier volume

theorem volume_interior_closedInterior_freudenthalSimplex {d N : ℕ} (hN : 1 ≤ N) (b : Fin d → ℤ)
  (π : Equiv.Perm (Fin d)) : volume (interior (freudenthalSimplex d N hN b π).closedInterior) =
  volume (freudenthalSimplex d N hN b π).closedInterior := measure_interior_of_null_frontier
  ((convex_closedInterior_simplex (fSimplex d N hN b π)).addHaar_frontier volume)

/-- The $d! \, N^d$ open Freudenthal simplex interiors have full measure in $(0, 1)^d$. -/
theorem volume_unitCubeOpen_diff_biUnion_interior_freudenthalSimplex (d N : ℕ) (hN : 1 ≤ N) :
    volume (unitCubeOpen d \ ⋃ b ∈ cubeBaseFinset d N, ⋃ π : Equiv.Perm (Fin d), interior
    (freudenthalSimplex d N hN b π).closedInterior) = 0 := by
  refine measure_mono_null (fun x ⟨hx_op, hx_not⟩ ↦ ?_)
    ((measure_biUnion_null_iff (cubeBaseFinset d N).countable_toSet).mpr fun b _ ↦
      measure_iUnion_null fun π ↦ volume_closedInterior_diff_interior_freudenthalSimplex hN b π)
  obtain ⟨b, hb, hx_b⟩ := mem_iUnion₂.mp (iUnion_closedInterior_freudenthalSimplex d N hN ▸
    unitCubeOpen_subset_unitCubeClosed d hx_op)
  obtain ⟨π, hx_cell⟩ := mem_iUnion.mp hx_b
  exact mem_iUnion₂.mpr ⟨b, hb, mem_iUnion.mpr ⟨π, hx_cell, fun hx_int ↦
    hx_not (mem_iUnion₂.mpr ⟨b, hb, mem_iUnion.mpr ⟨π, hx_int⟩⟩)⟩⟩

theorem volume_interior_closedInterior_freudenthalSimplex_pos {d N : ℕ} (hN : 1 ≤ N) (b : Fin d →
  ℤ) (π : Equiv.Perm (Fin d)) : 0 < volume (interior (freudenthalSimplex d N hN b
  π).closedInterior) := isOpen_interior.measure_pos volume
  (nonempty_interior_closedInterior_freudenthalSimplex d N hN b π)

/-! ### 2. Polynomial Calculus and Cellwise Uniqueness on `EuclideanSpace ℝ (Fin d)` -/

private lemma inner_single_one {d : ℕ} (u : Euc d) (i : Fin d) : ⟪u, EuclideanSpace.single i (1 :
  ℝ)⟫_ℝ = u i := by simp [PiLp.inner_apply, PiLp.single_apply]

private def mvPolyEvalFun {d : ℕ} (q : MvPolynomial (Fin d) ℝ) (x : Euc d) : ℝ := eval x.ofLp q

private lemma gradient_mvPolyEvalFun_apply {d : ℕ} (q : MvPolynomial (Fin d) ℝ) (x : Euc d) (i :
    Fin d) : gradient (mvPolyEvalFun q) x i = mvPolyEvalFun (pderiv i q) x := by
  rw [← inner_single_one (gradient _ x) i, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  exact fderiv_eval_euclidean_single q x i

private lemma pderiv_mem_restrictTotalDegree {d k : ℕ} {q : MvPolynomial (Fin d) ℝ} (hq : q ∈
    restrictTotalDegree (Fin d) ℝ k) (i : Fin d) : pderiv i q ∈ restrictTotalDegree (Fin d) ℝ (k -
    1) := by
  rw [mem_restrictTotalDegree]; refine Finset.sup_le fun m hm ↦ ?_
  have hne : (pderiv i q).coeff m ≠ 0 := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
  have hqm : q.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
  have hq_deg := (mem_restrictTotalDegree (Fin d) k q).mp hq
  have hle : (m + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ k := by
    by_contra! hlt; exact hqm (coeff_eq_zero_of_totalDegree_lt (hq_deg.trans_lt hlt))
  have hsum : (m + Finsupp.single i 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

/-- Every polynomial in `Module.polyFunSubmodule` is differentiable with continuous `fderiv` and
coordinate gradients in degree $k - 1$. -/
theorem polyFun_differentiable_and_gradient_mem {d k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp :
    p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) : Differentiable ℝ p ∧ Continuous
    (fderiv ℝ p) ∧ ∀ i : Fin d, (fun x ↦ gradient p x i) ∈ Module.polyFunSubmodule (EuclideanSpace
    ℝ (Fin d)) (k - 1) := by
  obtain ⟨hdiff, hcont⟩ := differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp
  obtain ⟨q, hq, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  refine ⟨hdiff, hcont, fun i ↦ Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨pderiv i q,
    pderiv_mem_restrictTotalDegree hq i, fun x ↦ ?_⟩⟩
  have hp' : p = mvPolyEvalFun q := funext hpq; rw [hp', gradient_mvPolyEvalFun_apply]; rfl

theorem polyFun_eq_of_ae_eq_interior_freudenthalSimplex {d N m : ℕ} (hN : 1 ≤ N) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₁ : p₁ ∈
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) (hp₂ : p₂ ∈ Module.polyFunSubmodule
    (EuclideanSpace ℝ (Fin d)) m) (hae : ∀ᵐ x ∂volume.restrict (interior (freudenthalSimplex d N
    hN b π).closedInterior), p₁ x = p₂ x) : p₁ = p₂ := by
  have heq := MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_interior
    (polyFun_differentiable_and_gradient_mem hp₁).1.continuous.continuousOn
    (polyFun_differentiable_and_gradient_mem hp₂).1.continuous.continuousOn
  have hne : (interior (cellInt d N hN b π)).Nonempty := by
    rw [cellInt, interior_interior]
    exact nonempty_interior_closedInterior_freudenthalSimplex d N hN b π
  exact sub_eq_zero.mp <| polyFunSubmodule_eq_zero_of_eqOn_zero hne (Submodule.sub_mem _ hp₁ hp₂)
    fun x hx ↦ sub_eq_zero.mpr (heq hx)

/-! ### 3. Conforming Continuous Lagrange Predicates and Sobolev `W1p` / `W1p0` Lifts -/

/-- Scalar conforming continuous Lagrange predicate of degree at most $k$ on $[0, 1]^d$. -/
def IsFreudenthalCGFun (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn f (unitCubeClosed d) ∧ ∀ b ∈ cubeBaseFinset d N, ∀ π : Equiv.Perm (Fin d), ∃ p ∈
  Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k, Set.EqOn f p (freudenthalSimplex d N hN b
  π).closedInterior

theorem isFreudenthalCGFun_def (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
  IsFreudenthalCGFun d N hN k f ↔ ContinuousOn f (unitCubeClosed d) ∧ ∀ b ∈ cubeBaseFinset d N, ∀
  π : Equiv.Perm (Fin d), ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k, Set.EqOn f p
  (freudenthalSimplex d N hN b π).closedInterior := by rfl

@[simp, grind =] theorem isFreudenthalCGFun_iff {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {f : EuclideanSpace
  ℝ (Fin d) → ℝ} : IsFreudenthalCGFun d N hN k f ↔ ContinuousOn f (unitCubeClosed d) ∧ ∀ b ∈
  cubeBaseFinset d N, ∀ π : Equiv.Perm (Fin d), ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ
  (Fin d)) k, Set.EqOn f p (freudenthalSimplex d N hN b π).closedInterior := by rfl

/-- Homogeneous-Dirichlet conforming continuous Lagrange predicate on $[0, 1]^d$. -/
def IsFreudenthalCG0Fun (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsFreudenthalCGFun d N hN k f ∧ ∀ x ∈ unitCubeBoundary d, f x = 0

theorem isFreudenthalCG0Fun_def (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
  IsFreudenthalCG0Fun d N hN k f ↔ IsFreudenthalCGFun d N hN k f ∧ ∀ x ∈ unitCubeBoundary d, f x =
  0 := by rfl

@[simp, grind =] theorem isFreudenthalCG0Fun_iff {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {f :
  EuclideanSpace ℝ (Fin d) → ℝ} : IsFreudenthalCG0Fun d N hN k f ↔ IsFreudenthalCGFun d N hN k f ∧
  ∀ x ∈ unitCubeBoundary d, f x = 0 := by rfl

private lemma const_mem_polyFunSubmodule (d k : ℕ) (c : ℝ) : (fun _ : Euc d ↦ c) ∈ PolySub d k :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨C c, (mem_restrictTotalDegree _ _ _).mpr
  (totalDegree_C c ▸ Nat.zero_le k), fun _ ↦ by simp⟩

theorem isFreudenthalCGFun_of_mem_polyFunSubmodule {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} {p :
  EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
  IsFreudenthalCGFun d N hN k p := ⟨(polyFun_differentiable_and_gradient_mem
  hp).1.continuous.continuousOn, fun _ _ _ ↦ ⟨p, hp, Set.eqOn_refl p _⟩⟩

theorem isFreudenthalCGFun_zero (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) : IsFreudenthalCGFun d N hN k 0 :=
  isFreudenthalCGFun_of_mem_polyFunSubmodule hN (Submodule.zero_mem _)

theorem isFreudenthalCGFun_const (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (c : ℝ) : IsFreudenthalCGFun d N
  hN k (fun _ ↦ c) := isFreudenthalCGFun_of_mem_polyFunSubmodule hN (const_mem_polyFunSubmodule d
  k c)

theorem isFreudenthalCG0Fun_zero (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) : IsFreudenthalCG0Fun d N hN k 0 :=
  ⟨isFreudenthalCGFun_zero d N hN k, fun _ _ ↦ rfl⟩
section PredicatesAPI
variable {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
theorem IsFreudenthalCGFun.continuousOn (hf : IsFreudenthalCGFun d N hN k f) : ContinuousOn f
  (unitCubeClosed d) := hf.1

theorem IsFreudenthalCG0Fun.isFreudenthalCGFun (hf : IsFreudenthalCG0Fun d N hN k f) :
  IsFreudenthalCGFun d N hN k f := hf.1

theorem IsFreudenthalCGFun.add (hf : IsFreudenthalCGFun d N hN k f)
    (hg : IsFreudenthalCGFun d N hN k g) : IsFreudenthalCGFun d N hN k (f + g) :=
  ⟨hf.1.add hg.1, fun b hb π ↦ let ⟨p, hp, hfp⟩ := hf.2 b hb π; let ⟨q, hq, hgq⟩ := hg.2 b hb π
    ⟨p + q, Submodule.add_mem _ hp hq, fun _ hy ↦ by simp [hfp hy, hgq hy]⟩⟩

theorem IsFreudenthalCGFun.smul (c : ℝ) (hf : IsFreudenthalCGFun d N hN k f) :
    IsFreudenthalCGFun d N hN k (c • f) :=
  ⟨continuousOn_const.smul hf.1, fun b hb π ↦ let ⟨p, hp, hfp⟩ := hf.2 b hb π
    ⟨c • p, Submodule.smul_mem _ c hp, fun _ hy ↦ congrArg (c * ·) (hfp hy)⟩⟩

theorem IsFreudenthalCGFun.neg (hf : IsFreudenthalCGFun d N hN k f) :
    IsFreudenthalCGFun d N hN k (-f) :=
  ⟨hf.1.neg, fun b hb π ↦ let ⟨p, hp, hfp⟩ := hf.2 b hb π
    ⟨-p, Submodule.neg_mem _ hp, fun _ hy ↦ congrArg Neg.neg (hfp hy)⟩⟩

theorem IsFreudenthalCGFun.sub (hf : IsFreudenthalCGFun d N hN k f) (hg : IsFreudenthalCGFun d N
  hN k g) : IsFreudenthalCGFun d N hN k (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem IsFreudenthalCGFun.mono {k₂ : ℕ} (hk : k ≤ k₂) (hf : IsFreudenthalCGFun d N hN k f) :
  IsFreudenthalCGFun d N hN k₂ f := ⟨hf.1, fun b hb π ↦ let ⟨p, hp, hfp⟩ := hf.2 b hb π; ⟨p,
  Module.polyFunSubmodule_mono hk hp, hfp⟩⟩

theorem IsFreudenthalCGFun.dyadic_refine (h2N : 1 ≤ 2 * N) (hf : IsFreudenthalCGFun d N hN k f) :
    IsFreudenthalCGFun d (2 * N) h2N k f :=
  ⟨hf.1, fun _ hb π ↦ let ⟨b', hb', π', hsub⟩ := exists_dyadic_parent_freudenthalSimplex hN hb π
    let ⟨p, hp, hfp⟩ := hf.2 b' hb' π'; ⟨p, hp, hfp.mono hsub⟩⟩

theorem IsFreudenthalCG0Fun.add (hf : IsFreudenthalCG0Fun d N hN k f) (hg : IsFreudenthalCG0Fun d
  N hN k g) : IsFreudenthalCG0Fun d N hN k (f + g) := ⟨hf.1.add hg.1, fun x hx ↦ by simp [hf.2 x
  hx, hg.2 x hx]⟩

theorem IsFreudenthalCG0Fun.smul (c : ℝ) (hf : IsFreudenthalCG0Fun d N hN k f) :
  IsFreudenthalCG0Fun d N hN k (c • f) := ⟨hf.1.smul c, fun x hx ↦ by simp [hf.2 x hx]⟩

theorem IsFreudenthalCG0Fun.neg (hf : IsFreudenthalCG0Fun d N hN k f) : IsFreudenthalCG0Fun d N hN
  k (-f) := ⟨hf.1.neg, fun x hx ↦ by simp [hf.2 x hx]⟩

theorem IsFreudenthalCG0Fun.sub (hf : IsFreudenthalCG0Fun d N hN k f) (hg : IsFreudenthalCG0Fun d
  N hN k g) : IsFreudenthalCG0Fun d N hN k (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem IsFreudenthalCG0Fun.mono {k₂ : ℕ} (hk : k ≤ k₂) (hf : IsFreudenthalCG0Fun d N hN k f) :
  IsFreudenthalCG0Fun d N hN k₂ f := ⟨hf.1.mono hk, hf.2⟩

theorem IsFreudenthalCG0Fun.dyadic_refine (h2N : 1 ≤ 2 * N) (hf : IsFreudenthalCG0Fun d N hN k f)
  : IsFreudenthalCG0Fun d (2 * N) h2N k f := ⟨hf.1.dyadic_refine h2N, hf.2⟩

theorem IsFreudenthalCGFun.exists_lipschitzOnWith (hf : IsFreudenthalCGFun d N hN k f) : ∃ K :
    ℝ≥0, LipschitzOnWith K f (unitCubeClosed d) := by
  classical
  let Idx := ↥(cubeBaseFinset d N) × Equiv.Perm (Fin d)
  have hcell : ∀ s : Idx, ∃ K : ℝ≥0,
      LipschitzOnWith K f ((fSimplex d N hN s.1.1 s.2).closedInterior) := fun ⟨⟨b, hb⟩, π⟩ ↦ by
    obtain ⟨p, hp, hfp⟩ := hf.2 b hb π
    obtain ⟨hd, hc, _⟩ := polyFun_differentiable_and_gradient_mem hp
    obtain ⟨M, hM⟩ := (fSimplex d N hN b π).isCompact_closedInterior.exists_bound_of_continuousOn
      hc.continuousOn; exact ⟨⟨max M 0, le_max_right M 0⟩, fun x hx y hy ↦ by
      simpa only [hfp hx, hfp hy] using (convex_closedInterior_simplex (fSimplex d N hN b π))
        |>.lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ hd z)
        (fun z hz ↦ (hM z hz).trans (le_max_left M 0)) hx hy⟩
  let Kmax := (Finset.univ : Finset Idx).sup fun s ↦ (hcell s).choose
  refine ⟨Kmax, lipschitzOnWith_of_finite_closed_cover (convex_unitCubeClosed d) Finset.univ
    (fun s : Idx ↦ (fSimplex d N hN s.1.1 s.2).closedInterior) f Kmax
    (fun s _ ↦ (fSimplex d N hN s.1.1 s.2).isClosed_closedInterior) (fun x hx ↦ ?_) fun s hs ↦
      ((hcell s).choose_spec.mono inter_subset_right).weaken
        (Finset.le_sup (f := fun s : Idx ↦ (hcell s).choose) hs)⟩
  obtain ⟨b, hb, hx_b⟩ := mem_iUnion₂.mp (iUnion_closedInterior_freudenthalSimplex d N hN ▸ hx)
  obtain ⟨π, hx_c⟩ := mem_iUnion.mp hx_b
  exact mem_iUnion₂.mpr ⟨(⟨b, hb⟩, π), Finset.mem_univ _, hx_c⟩

private lemma exists_w1p_of_cg (hf : IsFreudenthalCGFun d N hN k f) : ∃ u : CubeW1p d, W1p.value u
    =ᵐ[volume.restrict (unitCubeOpen d)] f ∧ W1p.gradient u =ᵐ[volume.restrict (unitCubeOpen d)]
    gradient f := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith
  have hK_op := hK.mono (unitCubeOpen_subset_unitCubeClosed d)
  have hloc : LocallyLipschitzOn (unitCubeOpens d) f := fun _ _ ↦ ⟨K, _, self_mem_nhdsWithin, hK_op⟩
  have : IsFiniteMeasure (volume.restrict (unitCubeOpens d : Set (Euc d))) := ⟨by simp⟩
  have hmem_f : MemLp f 2 (volume.restrict (unitCubeOpens d)) :=
    hf.1.memLp_restrict_of_subset_isCompact (isCompact_unitCubeClosed d)
      (isOpen_unitCubeOpen d).measurableSet (unitCubeOpen_subset_unitCubeClosed d) 2
  have hmem_df : MemLp (fderiv ℝ f) 2 (volume.restrict (unitCubeOpens d)) :=
    MemLp.of_bound (measurable_fderiv ℝ f).aestronglyMeasurable (K : ℝ) <| by
      filter_upwards [ae_restrict_mem (isOpen_unitCubeOpen d).measurableSet] with x hx
      exact norm_fderiv_le_of_lipschitzOn ℝ ((isOpen_unitCubeOpen d).mem_nhds hx) hK_op
  exact W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_f hmem_df
    hloc.hasWeakFDerivOn_fderiv

/-- Canonical Sobolev lift in `W1p volume (unitCubeOpens d) 2` of `f`. -/
def IsFreudenthalCGFun.toW1p (hf : IsFreudenthalCGFun d N hN k f) : W1p volume (unitCubeOpens d) 2
  := (exists_w1p_of_cg hf).choose

theorem IsFreudenthalCGFun.value_toW1p_ae (hf : IsFreudenthalCGFun d N hN k f) : W1p.value
  hf.toW1p =ᵐ[volume.restrict (unitCubeOpen d)] f := (exists_w1p_of_cg hf).choose_spec.1

theorem IsFreudenthalCGFun.gradient_toW1p_ae (hf : IsFreudenthalCGFun d N hN k f) : W1p.gradient
  hf.toW1p =ᵐ[volume.restrict (unitCubeOpen d)] gradient f := (exists_w1p_of_cg hf).choose_spec.2

theorem IsFreudenthalCGFun.eq_toW1p_of_value_ae_eq (hf : IsFreudenthalCGFun d N hN k f) {u : W1p
  volume (unitCubeOpens d) 2} (hu : W1p.value u =ᵐ[volume.restrict (unitCubeOpen d)] f) : u =
  hf.toW1p := W1p.ext_value (Lp.ext (hu.trans hf.value_toW1p_ae.symm))

private lemma gradient_toW1p_cell_ae (hf : IsFreudenthalCGFun d N hN k f) {b : Fin d → ℤ} (hb : b
    ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d)) {p : Euc d → ℝ} (hfp : Set.EqOn f p (fSimplex d
    N hN b π).closedInterior) : W1p.gradient hf.toW1p =ᵐ[volume.restrict (cellInt d N hN b π)]
    gradient p := by
  filter_upwards [ae_cell hb π hf.gradient_toW1p_ae,
    ae_restrict_mem isOpen_interior.measurableSet] with x hxg hxU
  have hev := Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hxU) (hfp.mono interior_subset)
  exact hxg.trans (congrArg (InnerProductSpace.toDual ℝ (Euc d)).symm hev.fderiv_eq)

/-- Unique existence of the `W^{1,2}((0, 1)^d)` lift with cellwise weak gradient `gradient p`. -/
theorem IsFreudenthalCGFun.existsUnique_w1p (hf : IsFreudenthalCGFun d N hN k f) : ∃! u : W1p
  volume (unitCubeOpens d) 2, W1p.value u =ᵐ[volume.restrict (unitCubeOpen d)] f ∧ ∀ b ∈
  cubeBaseFinset d N, ∀ π : Equiv.Perm (Fin d), ∀ p : EuclideanSpace ℝ (Fin d) → ℝ, Set.EqOn f p
  (freudenthalSimplex d N hN b π).closedInterior → W1p.gradient u =ᵐ[volume.restrict (interior
  (freudenthalSimplex d N hN b π).closedInterior)] gradient p := ⟨hf.toW1p, ⟨hf.value_toW1p_ae,
  fun _ hb π _ hfp ↦ gradient_toW1p_cell_ae hf hb π hfp⟩, fun _ hu ↦ hf.eq_toW1p_of_value_ae_eq
  hu.1⟩

theorem w1pPartialDerivL_ae_eq_gradient_cell (hf : IsFreudenthalCGFun d N hN k f) {u : W1p volume
    (unitCubeOpens d) 2} (hu : W1p.value u =ᵐ[volume.restrict (unitCubeOpen d)] f) {b : Fin d → ℤ}
    (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ} (hfp
    : Set.EqOn f p (freudenthalSimplex d N hN b π).closedInterior) (i : Fin d) : ∀ᵐ x
    ∂volume.restrict (interior (freudenthalSimplex d N hN b π).closedInterior), w1pPartialDerivL i
    u x = gradient p x i := by
  rw [hf.eq_toW1p_of_value_ae_eq hu]
  filter_upwards [ae_cell hb π (w1pPartialDerivL_apply_ae i hf.toW1p),
    gradient_toW1p_cell_ae hf hb π hfp] with x hx1 hx2
  exact hx1.trans ((congrArg (⟪·, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) hx2).trans
    (inner_single_one (gradient p x) i))

theorem IsFreudenthalCG0Fun.toW1p_mem_w1p0Submodule (hf : IsFreudenthalCG0Fun d N hN k f) :
  hf.isFreudenthalCGFun.toW1p ∈ w1p0Submodule volume (unitCubeOpens d) 2 :=
  W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) (isBounded_unitCubeOpen d) (by simpa
  [closure_unitCubeOpen] using hf.1.1) (by simpa [frontier_unitCubeOpen] using hf.2)
  hf.1.value_toW1p_ae

/-- Canonical zero-boundary Sobolev lift in `W1p0` of a `CG_{k,0}` function `f`. -/
def IsFreudenthalCG0Fun.toW1p0 (hf : IsFreudenthalCG0Fun d N hN k f) :
    W1p0 volume (unitCubeOpens d) 2 := ⟨hf.isFreudenthalCGFun.toW1p, hf.toW1p_mem_w1p0Submodule⟩

@[simp, grind =] theorem IsFreudenthalCG0Fun.coe_toW1p0 (hf : IsFreudenthalCG0Fun d N hN k f) :
    (hf.toW1p0 : W1p volume (unitCubeOpens d) 2) = hf.isFreudenthalCGFun.toW1p := by rfl

theorem IsFreudenthalCG0Fun.value_toW1p0_ae (hf : IsFreudenthalCG0Fun d N hN k f) : W1p.value
  (hf.toW1p0 : W1p volume (unitCubeOpens d) 2) =ᵐ[volume.restrict (unitCubeOpen d)] f :=
  hf.isFreudenthalCGFun.value_toW1p_ae
end PredicatesAPI
theorem exists_isFreudenthalCGFun_ne_zero (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) : ∃ f : EuclideanSpace ℝ
  (Fin d) → ℝ, f ≠ 0 ∧ IsFreudenthalCGFun d N hN k f := ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun
  h 0), isFreudenthalCGFun_const d N hN k 1⟩

theorem exists_not_isFreudenthalCG0Fun {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (k : ℕ) : ∃ f :
  EuclideanSpace ℝ (Fin d) → ℝ, IsFreudenthalCGFun d N hN k f ∧ ¬ IsFreudenthalCG0Fun d N hN k f :=
  ⟨fun _ ↦ 1, isFreudenthalCGFun_const d N hN k 1, fun h ↦ one_ne_zero (h.2 0 ⟨fun _ ↦ ⟨le_rfl,
  zero_le_one⟩, fun ho ↦ (ho ⟨0, hd⟩).1.false⟩)⟩

theorem exists_not_isFreudenthalCGFun {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (k : ℕ) : ∃ f :
    EuclideanSpace ℝ (Fin d) → ℝ, ¬ IsFreudenthalCGFun d N hN k f := by
  let g : Euc d → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ)); refine ⟨g, fun hg ↦ ?_⟩
  obtain ⟨p, hp, hgp⟩ := hg.2 0 (mem_cubeBaseFinset_iff.mpr (isCubeBaseIndex_zero hN)) 1
  have hp0 : p = 0 := polyFun_eq_of_ae_eq_interior_freudenthalSimplex hN 0 1 hp
    (Submodule.zero_mem _) <| by
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      have hx_pos := (((mem_interior_closedInterior_freudenthalSimplex_iff hN 0 1 x).mp hx).1
        ⟨0, hd⟩).1
      simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at hx_pos
      refine (hgp (interior_subset hx)).symm.trans (Set.indicator_of_notMem (fun h0 ↦ ?_) _)
      rw [Set.mem_singleton_iff.mp h0, PiLp.zero_apply, mul_zero] at hx_pos; exact hx_pos.false
  let S := fSimplex d N hN 0 1
  have h10 := hgp (by simpa [S, freudenthalSimplex_points] using S.point_mem_closedInterior 0)
  simp [g, hp0] at h10
/-! ### 4. Canonical Finite Element Submodules and Dyadic Refinement Nesting -/
section SubmodulesDefs
variable (d N : ℕ) (hN : 1 ≤ N)
/-- Scalar conforming Lagrange submodule $CG_k(\mathcal{T}_N) \le W^{1,2}((0, 1)^d)$. -/
def freudenthalScalarCGSubmodule (k : ℕ) : Submodule ℝ (W1p volume (unitCubeOpens d) 2) where
  carrier := {u | ∃ f, IsFreudenthalCGFun d N hN k f ∧
    W1p.value u =ᵐ[volume.restrict (unitCubeOpen d)] f}
  zero_mem' := ⟨0, isFreudenthalCGFun_zero d N hN k, by
    rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _⟩
  add_mem' := fun {u₁ u₂} ⟨f₁, hf₁, hu₁⟩ ⟨f₂, hf₂, hu₂⟩ ↦
    ⟨f₁ + f₂, hf₁.add hf₂, (W1p.value_add_ae u₁ u₂).trans (hu₁.add hu₂)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.smul c, (W1p.value_smul_ae c u).trans (hu.const_smul c)⟩

/-- Zero-boundary scalar Lagrange submodule $CG_{k,0}(\mathcal{T}_N) \le W^{1,2}_0((0, 1)^d)$. -/
def freudenthalScalarCG0Submodule (k : ℕ) : Submodule ℝ (W1p0 volume (unitCubeOpens d) 2) where
  carrier := {u | ∃ f, IsFreudenthalCG0Fun d N hN k f ∧
    W1p.value (u : W1p volume (unitCubeOpens d) 2) =ᵐ[volume.restrict (unitCubeOpen d)] f}
  zero_mem' := ⟨0, isFreudenthalCG0Fun_zero d N hN k, by
    rw [ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _⟩
  add_mem' := fun {u₁ u₂} ⟨f₁, hf₁, hu₁⟩ ⟨f₂, hf₂, hu₂⟩ ↦
    ⟨f₁ + f₂, hf₁.add hf₂, (W1p.value_add_ae u₁.1 u₂.1).trans (hu₁.add hu₂)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.smul c, (W1p.value_smul_ae c u.1).trans (hu.const_smul c)⟩

/-- Vector Lagrange submodule $[CG_k(\mathcal{T}_N)]^d \le H^1((0, 1)^d; \mathbb{R}^d)$. -/
def freudenthalCGVecSubmodule (k : ℕ) : Submodule ℝ (SobolevH1Vec (unitCubeOpens d)) where
  carrier := {u | ∀ r : Fin d, u r ∈ freudenthalScalarCGSubmodule d N hN k}
  zero_mem' := fun _ ↦ Submodule.zero_mem _
  add_mem' := fun {_ _} hu hv r ↦ Submodule.add_mem _ (hu r) (hv r)
  smul_mem' := fun c {_} hu r ↦ Submodule.smul_mem _ c (hu r)

/-- Zero-boundary vector Lagrange submodule $[CG_{k,0}(\mathcal{T}_N)]^d$. -/
def freudenthalCG0VecSubmodule (k : ℕ) : Submodule ℝ (SobolevH10Vec (unitCubeOpens d)) where
  carrier := {u | ∀ r : Fin d, u r ∈ freudenthalScalarCG0Submodule d N hN k}
  zero_mem' := fun _ ↦ Submodule.zero_mem _
  add_mem' := fun {_ _} hu hv r ↦ Submodule.add_mem _ (hu r) (hv r)
  smul_mem' := fun c {_} hu r ↦ Submodule.smul_mem _ c (hu r)

/-- Discontinuous Galerkin submodule $DG_m(\mathcal{T}_N) \le L^2((0, 1)^d)$. -/
def freudenthalDGSubmodule (m : ℕ) : Submodule ℝ (Lp ℝ 2 (volume.restrict (unitCubeOpen d))) where
  carrier := {q | ∀ b ∈ cubeBaseFinset d N, ∀ π : Equiv.Perm (Fin d),
    ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
      ∀ᵐ x ∂volume.restrict (interior (freudenthalSimplex d N hN b π).closedInterior), q x = p x}
  zero_mem' := fun _ hb π ↦ ⟨0, Submodule.zero_mem _, ae_cell hb π (Lp.coeFn_zero ℝ 2 _)⟩
  add_mem' := fun {q₁ q₂} hq₁ hq₂ b hb π ↦ by
    obtain ⟨p₁, hp₁, ha₁⟩ := hq₁ b hb π; obtain ⟨p₂, hp₂, ha₂⟩ := hq₂ b hb π
    refine ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, ?_⟩
    filter_upwards [ae_cell hb π (Lp.coeFn_add q₁ q₂), ha₁, ha₂] with x hx h₁ h₂
    rw [hx, Pi.add_apply, h₁, h₂, Pi.add_apply]
  smul_mem' := fun c {q} hq b hb π ↦ by
    obtain ⟨p, hp, hae⟩ := hq b hb π; refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    filter_upwards [ae_cell hb π (Lp.coeFn_smul c q), hae] with x hx hxp
    rw [hx, Pi.smul_apply, hxp, Pi.smul_apply]

/-- Discrete divergence-range pressure space $\mathrm{div}([CG_{k,0}(\mathcal{T}_N)]^d)$. -/
def freudenthalDivRangeSubmodule (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (unitCubeOpen d))) :=
  (freudenthalCG0VecSubmodule d N hN k).map sobolevDivH10L.toLinearMap

theorem freudenthalDivRangeSubmodule_def (k : ℕ) : freudenthalDivRangeSubmodule d N hN k =
    (freudenthalCG0VecSubmodule d N hN k).map sobolevDivH10L.toLinearMap := by rfl

theorem freudenthalScalarCGSubmodule_mono : Monotone (freudenthalScalarCGSubmodule d N hN) := fun
  _ _ hk _ ⟨f, hf, hv⟩ ↦ ⟨f, hf.mono hk, hv⟩

theorem freudenthalScalarCG0Submodule_mono : Monotone (freudenthalScalarCG0Submodule d N hN) :=
  fun _ _ hk _ ⟨f, hf, hv⟩ ↦ ⟨f, hf.mono hk, hv⟩

theorem freudenthalCGVecSubmodule_mono : Monotone (freudenthalCGVecSubmodule d N hN) := fun _ _ hk
  _ hu r ↦ freudenthalScalarCGSubmodule_mono d N hN hk (hu r)

theorem freudenthalCG0VecSubmodule_mono : Monotone (freudenthalCG0VecSubmodule d N hN) := fun _ _
  hk _ hu r ↦ freudenthalScalarCG0Submodule_mono d N hN hk (hu r)

theorem freudenthalDGSubmodule_mono : Monotone (freudenthalDGSubmodule d N hN) := fun _ _ hm _ hq
  b hb π ↦ let ⟨p, hp, hae⟩ := hq b hb π; ⟨p, Module.polyFunSubmodule_mono hm hp, hae⟩

theorem freudenthalDivRangeSubmodule_mono : Monotone (freudenthalDivRangeSubmodule d N hN) := fun
  _ _ hk ↦ Submodule.map_mono (freudenthalCG0VecSubmodule_mono d N hN hk)

theorem freudenthalScalarCGSubmodule_le_two_mul (h2N : 1 ≤ 2 * N) (k : ℕ) :
  freudenthalScalarCGSubmodule d N hN k ≤ freudenthalScalarCGSubmodule d (2 * N) h2N k := fun _
  ⟨f, hf, hv⟩ ↦ ⟨f, hf.dyadic_refine h2N, hv⟩

theorem freudenthalScalarCG0Submodule_le_two_mul (h2N : 1 ≤ 2 * N) (k : ℕ) :
  freudenthalScalarCG0Submodule d N hN k ≤ freudenthalScalarCG0Submodule d (2 * N) h2N k := fun _
  ⟨f, hf, hv⟩ ↦ ⟨f, hf.dyadic_refine h2N, hv⟩

theorem freudenthalCGVecSubmodule_le_two_mul (h2N : 1 ≤ 2 * N) (k : ℕ) : freudenthalCGVecSubmodule
  d N hN k ≤ freudenthalCGVecSubmodule d (2 * N) h2N k := fun _ hu r ↦
  freudenthalScalarCGSubmodule_le_two_mul d N hN h2N k (hu r)

theorem freudenthalCG0VecSubmodule_le_two_mul (h2N : 1 ≤ 2 * N) (k : ℕ) :
  freudenthalCG0VecSubmodule d N hN k ≤ freudenthalCG0VecSubmodule d (2 * N) h2N k := fun _ hu r ↦
  freudenthalScalarCG0Submodule_le_two_mul d N hN h2N k (hu r)

theorem freudenthalDGSubmodule_le_two_mul (h2N : 1 ≤ 2 * N) (m : ℕ) :
    freudenthalDGSubmodule d N hN m ≤ freudenthalDGSubmodule d (2 * N) h2N m :=
  fun _ hq _ hb π ↦ let ⟨b', hb', π', hsub⟩ := exists_dyadic_parent_freudenthalSimplex hN hb π
    let ⟨p, hp, hae⟩ := hq b' hb' π'
    ⟨p, hp, ae_restrict_of_ae_restrict_of_subset (interior_mono hsub) hae⟩

theorem freudenthalDivRangeSubmodule_le_two_mul (h2N : 1 ≤ 2 * N) (k : ℕ) :
  freudenthalDivRangeSubmodule d N hN k ≤ freudenthalDivRangeSubmodule d (2 * N) h2N k :=
  Submodule.map_mono (freudenthalCG0VecSubmodule_le_two_mul d N hN h2N k)
end SubmodulesDefs
section SubmodulesMem
variable {d N : ℕ} {hN : 1 ≤ N} {k m : ℕ}
@[simp, grind =] theorem mem_freudenthalScalarCGSubmodule_iff {u : W1p volume (unitCubeOpens d) 2} :
  u ∈ freudenthalScalarCGSubmodule d N hN k ↔ ∃ f, IsFreudenthalCGFun d N hN k f ∧ W1p.value u
  =ᵐ[volume.restrict (unitCubeOpen d)] f := by rfl

@[simp, grind =] theorem mem_freudenthalScalarCG0Submodule_iff {u : W1p0 volume (unitCubeOpens d)
  2} : u ∈ freudenthalScalarCG0Submodule d N hN k ↔ ∃ f, IsFreudenthalCG0Fun d N hN k f ∧
  W1p.value (u : W1p volume (unitCubeOpens d) 2) =ᵐ[volume.restrict (unitCubeOpen d)] f := by rfl

theorem coe_mem_freudenthalScalarCGSubmodule {u : W1p0 volume (unitCubeOpens d) 2}
    (hu : u ∈ freudenthalScalarCG0Submodule d N hN k) :
    (u : W1p volume (unitCubeOpens d) 2) ∈ freudenthalScalarCGSubmodule d N hN k :=
  let ⟨f, hf, hv⟩ := hu; ⟨f, hf.isFreudenthalCGFun, hv⟩

@[simp, grind =] theorem mem_freudenthalCGVecSubmodule_iff {u : SobolevH1Vec (unitCubeOpens d)} :
  u ∈ freudenthalCGVecSubmodule d N hN k ↔ ∀ r : Fin d, u r ∈ freudenthalScalarCGSubmodule d N hN
  k := by rfl

@[simp, grind =] theorem mem_freudenthalCG0VecSubmodule_iff {u : SobolevH10Vec (unitCubeOpens d)} :
  u ∈ freudenthalCG0VecSubmodule d N hN k ↔ ∀ r : Fin d, u r ∈ freudenthalScalarCG0Submodule d N
  hN k := by rfl

theorem sobolevH10VecInclL_mem_freudenthalCGVecSubmodule {u : SobolevH10Vec (unitCubeOpens d)} (hu
  : u ∈ freudenthalCG0VecSubmodule d N hN k) : sobolevH10VecInclL u ∈ freudenthalCGVecSubmodule d
  N hN k := fun r ↦ (sobolevH10VecInclL_apply u r).symm ▸ coe_mem_freudenthalScalarCGSubmodule (hu
  r)

@[simp, grind =] theorem mem_freudenthalDGSubmodule_iff {q : Lp ℝ 2 (volume.restrict (unitCubeOpen
  d))} : q ∈ freudenthalDGSubmodule d N hN m ↔ ∀ b ∈ cubeBaseFinset d N, ∀ π : Equiv.Perm (Fin d),
  ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m, ∀ᵐ x ∂volume.restrict (interior
  (freudenthalSimplex d N hN b π).closedInterior), q x = p x := by rfl

@[simp, grind =] theorem mem_freudenthalDivRangeSubmodule_iff {q : Lp ℝ 2 (volume.restrict
  (unitCubeOpen d))} : q ∈ freudenthalDivRangeSubmodule d N hN k ↔ ∃ v ∈
  freudenthalCG0VecSubmodule d N hN k, sobolevDivH10L v = q := Submodule.mem_map
end SubmodulesMem
/-! ### 5. Continuous Representatives, Finite-Dimensionality, and Divergence Range -/
theorem eqOn_unitCubeClosed_of_ae_eq {d : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f₁ f₂ :
  EuclideanSpace ℝ (Fin d) → Y} (hf₁ : ContinuousOn f₁ (unitCubeClosed d)) (hf₂ : ContinuousOn f₂
  (unitCubeClosed d)) (hae : f₁ =ᵐ[volume.restrict (unitCubeOpen d)] f₂) : Set.EqOn f₁ f₂
  (unitCubeClosed d) := (MeasureTheory.Measure.eqOn_open_of_ae_eq hae (isOpen_unitCubeOpen d)
  (hf₁.mono (unitCubeOpen_subset_unitCubeClosed d)) (hf₂.mono (unitCubeOpen_subset_unitCubeClosed
  d))).of_subset_closure hf₁ hf₂ (unitCubeOpen_subset_unitCubeClosed d) (closure_unitCubeOpen
  d).ge
section RepsAndFinDim
variable (d N : ℕ) (hN : 1 ≤ N)
/-- Canonical linear continuous representative map into `C(unitCubeClosed d, ℝ)`. -/
def freudenthalScalarCGRep (k : ℕ) :
    ↥(freudenthalScalarCGSubmodule d N hN k) →ₗ[ℝ] C(unitCubeClosed d, ℝ) where
  toFun u := ⟨(unitCubeClosed d).domRestrict (mem_freudenthalScalarCGSubmodule_iff.mp u.2).choose,
    continuousOn_iff_continuous_domRestrict.mp
      (mem_freudenthalScalarCGSubmodule_iff.mp u.2).choose_spec.1.continuousOn⟩
  map_add' u₁ u₂ := ContinuousMap.ext fun x ↦ let h₁ := u₁.2.choose_spec
    let h₂ := u₂.2.choose_spec; let h₃ := (u₁ + u₂).2.choose_spec
    eqOn_unitCubeClosed_of_ae_eq h₃.1.1 (h₁.1.1.add h₂.1.1)
      (h₃.2.symm.trans ((W1p.value_add_ae u₁.1 u₂.1).trans (h₁.2.add h₂.2))) x.2
  map_smul' c u := ContinuousMap.ext fun x ↦ let hu := u.2.choose_spec
    let hcu := (c • u).2.choose_spec
    eqOn_unitCubeClosed_of_ae_eq hcu.1.1 (continuousOn_const.smul hu.1.1)
      (hcu.2.symm.trans ((W1p.value_smul_ae c u.1).trans (hu.2.const_smul c))) x.2

theorem freudenthalScalarCGRep_apply_of_ae_eq {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} (u :
  ↥(freudenthalScalarCGSubmodule d N hN k)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn
  f (unitCubeClosed d)) (hae : W1p.value u.1 =ᵐ[volume.restrict (unitCubeOpen d)] f) (x :
  unitCubeClosed d) : freudenthalScalarCGRep d N hN k u x = f x.1 := eqOn_unitCubeClosed_of_ae_eq
  u.2.choose_spec.1.1 hf (u.2.choose_spec.2.symm.trans hae) x.2

theorem freudenthalScalarCGRep_injective (k : ℕ) :
    Function.Injective (freudenthalScalarCGRep d N hN k) := fun u₁ u₂ h ↦
  Subtype.ext <| W1p.ext_value <| Lp.ext <| u₁.2.choose_spec.2.trans <| EventuallyEq.trans
    (by filter_upwards [ae_restrict_mem (isOpen_unitCubeOpen d).measurableSet] with x hx
        exact ContinuousMap.congr_fun h ⟨x, unitCubeOpen_subset_unitCubeClosed d hx⟩)
    u₂.2.choose_spec.2.symm

/-- Canonical linear continuous representative map for vector Lagrange fields on `[0, 1]^d`. -/
def freudenthalCGVecRep (k : ℕ) : ↥(freudenthalCGVecSubmodule d N hN k) →ₗ[ℝ]
    C(unitCubeClosed d, EuclideanSpace ℝ (Fin d)) where
  toFun u := ⟨fun x ↦ WithLp.toLp 2 fun r ↦
    freudenthalScalarCGRep d N hN k ⟨u.1 r, mem_freudenthalCGVecSubmodule_iff.mp u.2 r⟩ x,
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous.comp (continuous_pi fun r ↦
      (freudenthalScalarCGRep d N hN k ⟨u.1 r, u.2 r⟩).continuous)⟩
  map_add' u₁ u₂ := ContinuousMap.ext fun x ↦ PiLp.ext fun r ↦ ContinuousMap.congr_fun
    ((freudenthalScalarCGRep d N hN k).map_add ⟨u₁.1 r, u₁.2 r⟩ ⟨u₂.1 r, u₂.2 r⟩) x
  map_smul' c u := ContinuousMap.ext fun x ↦ PiLp.ext fun r ↦ ContinuousMap.congr_fun
    ((freudenthalScalarCGRep d N hN k).map_smul c ⟨u.1 r, u.2 r⟩) x

@[simp, grind =] theorem freudenthalCGVecRep_apply (k : ℕ) (u : ↥(freudenthalCGVecSubmodule d N hN
    k)) (x : unitCubeClosed d) (r : Fin d) : freudenthalCGVecRep d N hN k u x r =
    freudenthalScalarCGRep d N hN k ⟨u.1 r, mem_freudenthalCGVecSubmodule_iff.mp u.2 r⟩ x := by rfl

theorem freudenthalCGVecRep_injective (k : ℕ) :
    Function.Injective (freudenthalCGVecRep d N hN k) := fun u₁ u₂ h ↦
  Subtype.ext <| PiLp.ext fun r ↦ congrArg Subtype.val <| freudenthalScalarCGRep_injective d N hN k
    (by ext x; exact congrArg (fun v : Euc d ↦ v r) (ContinuousMap.congr_fun h x))

private def freudenthalDGCellPolyLM (m : ℕ) : ↥(freudenthalDGSubmodule d N hN m) →ₗ[ℝ]
    (↥(cubeBaseFinset d N) × Equiv.Perm (Fin d) → ↥(PolySub d m)) where
  toFun q idx := ⟨(q.2 idx.1.1 idx.1.2 idx.2).choose, (q.2 idx.1.1 idx.1.2 idx.2).choose_spec.1⟩
  map_add' q₁ q₂ := by
    ext ⟨⟨b, hb⟩, π⟩ x; let h₁ := q₁.2 b hb π; let h₂ := q₂.2 b hb π; let h₃ := (q₁ + q₂).2 b hb π
    refine congrFun (polyFun_eq_of_ae_eq_interior_freudenthalSimplex hN b π h₃.choose_spec.1
      (Submodule.add_mem _ h₁.choose_spec.1 h₂.choose_spec.1) ?_) x
    filter_upwards [h₃.choose_spec.2, h₁.choose_spec.2, h₂.choose_spec.2,
      ae_cell hb π (Lp.coeFn_add q₁.1 q₂.1)] with _ hy₃ hy₁ hy₂ ha
    exact hy₃.symm.trans (ha.trans (by rw [Pi.add_apply, hy₁, hy₂, Pi.add_apply]))
  map_smul' c q := by
    ext ⟨⟨b, hb⟩, π⟩ x; let hq := q.2 b hb π; let hcq := (c • q).2 b hb π
    refine congrFun (polyFun_eq_of_ae_eq_interior_freudenthalSimplex hN b π hcq.choose_spec.1
      (Submodule.smul_mem _ c hq.choose_spec.1) ?_) x
    filter_upwards [hcq.choose_spec.2, hq.choose_spec.2,
      ae_cell hb π (Lp.coeFn_smul c q.1)] with _ hyc hy hs
    exact hyc.symm.trans (hs.trans (by rw [Pi.smul_apply, hy, Pi.smul_apply]))

/-- `freudenthalDGSubmodule d N hN m` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalFreudenthalDGSubmodule (m : ℕ) : FiniteDimensional ℝ
    ↥(freudenthalDGSubmodule d N hN m) := by
  refine Module.Finite.of_injective (freudenthalDGCellPolyLM d N hN m) fun q₁ q₂ hq ↦
    Subtype.ext <| Lp.ext ?_
  change ∀ᵐ x ∂volume.restrict (unitCubeOpen d), q₁.1 x = q₂.1 x
  rw [ae_restrict_iff' (isOpen_unitCubeOpen d).measurableSet]
  have hall : ∀ᵐ x ∂volume, ∀ b ∈ cubeBaseFinset d N, ∀ π : Equiv.Perm (Fin d),
      x ∈ cellInt d N hN b π → q₁.1 x = q₂.1 x :=
    (ae_ball_iff (cubeBaseFinset d N).countable_toSet).mpr fun b hb ↦ ae_all_iff.mpr fun π ↦ by
      have hp : ((q₁.2 b hb π).choose : Euc d → ℝ) = (q₂.2 b hb π).choose :=
        congrArg Subtype.val (congrFun hq (⟨b, hb⟩, π))
      rw [← ae_restrict_iff' isOpen_interior.measurableSet]
      filter_upwards [(q₁.2 b hb π).choose_spec.2, (q₂.2 b hb π).choose_spec.2] with x hx₁ hx₂
      rw [hx₁, hp, hx₂]
  filter_upwards [hall, measure_eq_zero_iff_ae_notMem.mp
    (volume_unitCubeOpen_diff_biUnion_interior_freudenthalSimplex d N hN)] with x hcells hun ho
  obtain ⟨b, hb, hx_b⟩ := mem_iUnion₂.mp (by_contra fun hnot ↦ hun ⟨ho, hnot⟩)
  obtain ⟨π, hx_int⟩ := mem_iUnion.mp hx_b; exact hcells b hb π hx_int

theorem value_mem_freudenthalDGSubmodule {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {u : W1p volume
    (unitCubeOpens d) 2} (hu : u ∈ freudenthalScalarCGSubmodule d N hN k) : (W1p.value u : Lp ℝ 2
    (volume.restrict (unitCubeOpen d))) ∈ freudenthalDGSubmodule d N hN k := by
  obtain ⟨f, hf, hval⟩ := hu; intro b hb π; obtain ⟨p, hp, hfp⟩ := hf.2 b hb π; refine ⟨p, hp, ?_⟩
  filter_upwards [ae_cell hb π hval, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxi
  exact hx.trans (hfp (interior_subset hxi))

/-- `freudenthalScalarCGSubmodule d N hN k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalFreudenthalScalarCGSubmodule (k : ℕ) : FiniteDimensional ℝ
    ↥(freudenthalScalarCGSubmodule d N hN k) := Module.Finite.of_injective
  ({ toFun := fun u ↦ ⟨W1p.value u.1, value_mem_freudenthalDGSubmodule u.2⟩,
     map_add' := fun u v ↦ Subtype.ext <| Lp.ext <| (W1p.value_add_ae u.1 v.1).trans
       (Lp.coeFn_add (W1p.value u.1 : CubeOpenLp d) (W1p.value v.1 : CubeOpenLp d)).symm,
     map_smul' := fun c u ↦ Subtype.ext <| Lp.ext <| (W1p.value_smul_ae c u.1).trans
       (Lp.coeFn_smul c (W1p.value u.1 : CubeOpenLp d)).symm } :
    ↥(freudenthalScalarCGSubmodule d N hN k) →ₗ[ℝ] ↥(freudenthalDGSubmodule d N hN k))
  fun _ _ h ↦ Subtype.ext (W1p.ext_value (congrArg Subtype.val h))

/-- `freudenthalScalarCG0Submodule d N hN k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalFreudenthalScalarCG0Submodule (k : ℕ) : FiniteDimensional ℝ
    ↥(freudenthalScalarCG0Submodule d N hN k) := Module.Finite.of_injective
  ({ toFun := fun u ↦ ⟨u.1.1, coe_mem_freudenthalScalarCGSubmodule u.2⟩,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    ↥(freudenthalScalarCG0Submodule d N hN k) →ₗ[ℝ] ↥(freudenthalScalarCGSubmodule d N hN k))
  fun _ _ h ↦ Subtype.ext (Subtype.ext
    (congrArg (fun x : ↥(freudenthalScalarCGSubmodule d N hN k) ↦ x.1) h))

/-- `freudenthalCGVecSubmodule d N hN k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalFreudenthalCGVecSubmodule (k : ℕ) : FiniteDimensional ℝ
    ↥(freudenthalCGVecSubmodule d N hN k) := Module.Finite.of_injective
  ({ toFun := fun u r ↦ ⟨u.1 r, u.2 r⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    ↥(freudenthalCGVecSubmodule d N hN k) →ₗ[ℝ] Fin d → ↥(freudenthalScalarCGSubmodule d N hN k))
  fun _ _ h ↦ Subtype.ext (PiLp.ext fun r ↦ congrArg Subtype.val (congrFun h r))

/-- `freudenthalCG0VecSubmodule d N hN k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalFreudenthalCG0VecSubmodule (k : ℕ) : FiniteDimensional ℝ
    ↥(freudenthalCG0VecSubmodule d N hN k) := Module.Finite.of_injective
  ({ toFun := fun u r ↦ ⟨u.1 r, u.2 r⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    ↥(freudenthalCG0VecSubmodule d N hN k) →ₗ[ℝ] Fin d → ↥(freudenthalScalarCG0Submodule d N hN k))
  fun _ _ h ↦ Subtype.ext (PiLp.ext fun r ↦ congrArg Subtype.val (congrFun h r))

theorem sobolevDivL_mem_freudenthalDGSubmodule {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {u : SobolevH1Vec
    (unitCubeOpens d)} (hu : u ∈ freudenthalCGVecSubmodule d N hN k) : (sobolevDivL u : Lp ℝ 2
    (volume.restrict (unitCubeOpen d))) ∈ freudenthalDGSubmodule d N hN (k - 1) := by
  rw [sobolevDivL_apply]; refine Submodule.sum_mem _ fun i _ b hb π ↦ ?_
  obtain ⟨f, hf, hval⟩ := hu i; obtain ⟨p, hp, hfp⟩ := hf.2 b hb π
  exact ⟨fun x ↦ gradient p x i, (polyFun_differentiable_and_gradient_mem hp).2.2 i,
    w1pPartialDerivL_ae_eq_gradient_cell hf hval hb π hfp i⟩

theorem sobolevDivH10L_mem_freudenthalDGSubmodule_inf_l2ZeroMean {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {v
  : SobolevH10Vec (unitCubeOpens d)} (hv : v ∈ freudenthalCG0VecSubmodule d N hN k) :
  sobolevDivH10L v ∈ freudenthalDGSubmodule d N hN (k - 1) ⊓ l2ZeroMeanSubmodule (unitCubeOpens d)
  := Submodule.mem_inf.mpr ⟨sobolevDivH10L_apply v ▸ sobolevDivL_mem_freudenthalDGSubmodule
  (sobolevH10VecInclL_mem_freudenthalCGVecSubmodule hv),
  TauCeti.PDE.sobolevDivH10L_mem_l2ZeroMeanSubmodule (isBounded_unitCubeOpen d) v⟩

/-- `freudenthalDivRangeSubmodule d N hN k` lies in zero-mean $DG_{k - 1}$. -/
theorem freudenthalDivRangeSubmodule_le (k : ℕ) : freudenthalDivRangeSubmodule d N hN k ≤
  freudenthalDGSubmodule d N hN (k - 1) ⊓ l2ZeroMeanSubmodule (unitCubeOpens d) := fun _ ⟨_, hv,
  heq⟩ ↦ heq ▸ sobolevDivH10L_mem_freudenthalDGSubmodule_inf_l2ZeroMean hv

/-- `freudenthalDivRangeSubmodule d N hN k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalFreudenthalDivRangeSubmodule (k : ℕ) : FiniteDimensional ℝ
  ↥(freudenthalDivRangeSubmodule d N hN k) := Module.Finite.of_injective (Submodule.inclusion
  ((freudenthalDivRangeSubmodule_le d N hN k).trans inf_le_left)) (Submodule.inclusion_injective _)
end RepsAndFinDim
/-! ### 6. Subcube Quadratic Bubble Witnesses ($k \ge 2$) and $N = 1, k = 1$ Sharpness -/
/-- Continuous piecewise-quadratic subcube bubble supported on $[0, 1 / N]^d$. -/
def freudenthalSubcubeBubble (d N : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℝ := max 0 (1
  - Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun r ↦ (N : ℝ) * x r)) * max 0
  (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun r ↦ (N : ℝ) * x r))

theorem freudenthalSubcubeBubble_def (d N : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    freudenthalSubcubeBubble d N hd x = max 0 (1 - Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun r ↦ (N : ℝ) * x r)) * max 0 (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun r ↦
      (N : ℝ) * x r)) := by rfl

theorem freudenthalSubcubeBubble_apply_of_mem_subcube {d N : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ
    (Fin d)} (hx : ∀ r : Fin d, 0 ≤ (N : ℝ) * x r ∧ (N : ℝ) * x r ≤ 1) : freudenthalSubcubeBubble
    d N hd x = (1 - Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun r ↦ (N : ℝ) * x r)) *
    Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun r ↦ (N : ℝ) * x r) := by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [freudenthalSubcubeBubble_def,
    max_eq_right (sub_nonneg.mpr (Finset.sup'_le hne _ fun r _ ↦ (hx r).2)),
    max_eq_right (Finset.le_inf' hne _ fun r _ ↦ (hx r).1)]

theorem freudenthalSubcubeBubble_eq_zero_of_not_mem_open_subcube {d N : ℕ} (hd : 1 ≤ d) {x :
    EuclideanSpace ℝ (Fin d)} (hx : ¬ ∀ r : Fin d, 0 < (N : ℝ) * x r ∧ (N : ℝ) * x r < 1) :
    freudenthalSubcubeBubble d N hd x = 0 := by
  push Not at hx; obtain ⟨r, hr⟩ := hx; by_cases hr0 : 0 < (N : ℝ) * x r
  · have hsup := (hr hr0).trans (Finset.le_sup' (fun s ↦ (N : ℝ) * x s) (Finset.mem_univ r))
    rw [freudenthalSubcubeBubble_def, max_eq_left (by linarith), zero_mul]
  · have hinf := (Finset.inf'_le (fun s ↦ (N : ℝ) * x s) (Finset.mem_univ r)).trans (not_lt.mp hr0)
    rw [freudenthalSubcubeBubble_def, max_eq_left hinf, mul_zero]

private def bubbleQuadMvPoly (d N : ℕ) (r s : Fin d) : MvPolynomial (Fin d) ℝ := (1 - C (N : ℝ) *
  X r) * (C (N : ℝ) * X s)

private lemma bubbleQuadPoly_mem {d N k : ℕ} (hk : 2 ≤ k) (r s : Fin d) : mvPolyEvalFun
    (bubbleQuadMvPoly d N r s) ∈ PolySub d k := by
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨bubbleQuadMvPoly d N r s, ?_, fun _ ↦ rfl⟩
  have hCX (c : ℝ) (i : Fin d) : (C c * X i).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_X _).le)
  have h1 : (1 - C (N : ℝ) * X r).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← neg_mul, ← map_neg C]
    exact (totalDegree_add _ _).trans (max_le (totalDegree_one.le.trans zero_le_one) (hCX _ r))
  exact (mem_restrictTotalDegree _ _ _).mpr
    (((totalDegree_mul _ _).trans (Nat.add_le_add h1 (hCX _ s))).trans hk)

private lemma bubble_eqOn_origin_cell {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (π : Equiv.Perm (Fin d))
    : Set.EqOn (freudenthalSubcubeBubble d N hd) (mvPolyEvalFun (bubbleQuadMvPoly d N (π ⟨0, hd⟩)
    (π ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩))) (fSimplex d N hN 0 π).closedInterior := fun x hx_cell
    ↦ by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let j₀ : Fin d := ⟨0, hd⟩; let j₁ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  obtain ⟨hy01, hanti⟩ := (mem_closedInterior_freudenthalSimplex_iff hN 0 π x).mp hx_cell
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at hy01 hanti
  have hs : Finset.univ.sup' hne (fun r ↦ (N : ℝ) * x r) = (N : ℝ) * x (π j₀) :=
    le_antisymm (Finset.sup'_le hne _ fun r _ ↦ by
        simpa using hanti (Fin.mk_le_mk.mpr (Nat.zero_le _) : j₀ ≤ π.symm r))
      (Finset.le_sup' (fun r ↦ (N : ℝ) * x r) (Finset.mem_univ (π j₀)))
  have hi : Finset.univ.inf' hne (fun r ↦ (N : ℝ) * x r) = (N : ℝ) * x (π j₁) :=
    le_antisymm (Finset.inf'_le (fun r ↦ (N : ℝ) * x r) (Finset.mem_univ (π j₁)))
      (Finset.le_inf' hne _ fun r _ ↦ by
        have hj_le : π.symm r ≤ j₁ := by
          rw [Fin.le_iff_val_le_val]; dsimp only [j₁]; have := (π.symm r).isLt; omega
        simpa using hanti hj_le)
  rw [freudenthalSubcubeBubble_apply_of_mem_subcube hd hy01, hs, hi]
  simp only [mvPolyEvalFun, bubbleQuadMvPoly, map_mul, map_sub, map_one, eval_C, eval_X]; rfl

/-- Subcube bubble satisfies `IsFreudenthalCG0Fun d N hN k` for $d, N \ge 1$ and $k \ge 2$. -/
theorem isFreudenthalCG0Fun_freudenthalSubcubeBubble {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {k : ℕ}
    (hk : 2 ≤ k) : IsFreudenthalCG0Fun d N hN k (freudenthalSubcubeBubble d N hd) := by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hlin : ∀ r ∈ (Finset.univ : Finset (Fin d)), Continuous (fun x : Euc d ↦ (N : ℝ) * x r) :=
    fun r _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ r)
  refine ⟨⟨((continuous_const.max (continuous_const.sub (Continuous.finset_sup'_apply hne hlin)))
      |>.mul (continuous_const.max (Continuous.finset_inf'_apply hne hlin))).continuousOn,
    fun b hb π ↦ ?_⟩, fun x ⟨_, hx_not⟩ ↦ ?_⟩
  · by_cases hb0 : b = 0
    · subst hb0; exact ⟨_, bubbleQuadPoly_mem hk (π ⟨0, hd⟩)
        (π ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩), bubble_eqOn_origin_cell hd hN π⟩
    · refine ⟨0, Submodule.zero_mem _, fun x hx_cell ↦
        freudenthalSubcubeBubble_eq_zero_of_not_mem_open_subcube hd fun hall ↦
          hb0 (funext fun r ↦ ?_)⟩
      have hb_r := (mem_cubeBaseFinset_iff.mp hb) r
      have hx_r := ((mem_closedInterior_freudenthalSimplex_iff hN b π x).mp hx_cell).1 r
      have hbr1 : b r < 1 := by exact_mod_cast (by linarith [(hall r).2] : (b r : ℝ) < 1)
      simp only [Pi.zero_apply]; omega
  · refine freudenthalSubcubeBubble_eq_zero_of_not_mem_open_subcube hd fun hall ↦ hx_not fun r ↦ ?_
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ⟨pos_of_mul_pos_right (hall r).1 (by linarith), by nlinarith [(hall r).2]⟩

private lemma w1pPartialDerivL_bubble_ne_zero {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {k : ℕ} (hk : 2
    ≤ k) : w1pPartialDerivL ⟨0, hd⟩ (isFreudenthalCG0Fun_freudenthalSubcubeBubble hd hN
    hk).isFreudenthalCGFun.toW1p ≠ 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let r₀ : Fin d := ⟨0, hd⟩; let j₁ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let hf0 := isFreudenthalCG0Fun_freudenthalSubcubeBubble hd hN hk
  have hb0 := mem_cubeBaseFinset_iff.mpr (isCubeBaseIndex_zero (d := d) hN)
  let q := bubbleQuadMvPoly d N r₀ j₁; intro hzero
  have hdp0 : (fun x ↦ gradient (mvPolyEvalFun q) x r₀) = 0 :=
    polyFun_eq_of_ae_eq_interior_freudenthalSimplex hN 0 1
      ((polyFun_differentiable_and_gradient_mem (bubbleQuadPoly_mem hk r₀ j₁)).2.2 r₀)
      (Submodule.zero_mem _) <| by
        filter_upwards [w1pPartialDerivL_ae_eq_gradient_cell hf0.1 hf0.1.value_toW1p_ae hb0 1
          (bubble_eqOn_origin_cell hd hN 1) r₀, ae_cell hb0 1 (Lp.coeFn_zero ℝ 2 _)] with x hx1 h0
        rw [hzero] at hx1; exact hx1.symm.trans h0
  let x₀ : Euc d := WithLp.toLp 2 fun _ ↦ 1 / (3 * (N : ℝ))
  have hv := (gradient_mvPolyEvalFun_apply q x₀ r₀).symm.trans (congrFun hdp0 x₀)
  simp only [mvPolyEvalFun, q, bubbleQuadMvPoly, pderiv_mul, pderiv_one, pderiv_C, pderiv_X_self,
    mul_one, zero_mul, zero_add, zero_sub, map_add, map_mul, map_neg, map_sub, map_one, eval_C,
    eval_X, x₀, pderiv_X, Pi.zero_apply] at hv
  have hN3 : (N : ℝ) * (1 / (3 * (N : ℝ))) = 1 / 3 := by field_simp [hNpos.ne']
  simp only [Pi.single_apply, apply_ite (eval (fun _ : Fin d ↦ 1 / (3 * (N : ℝ)))), map_one,
    map_zero, hN3] at hv; split_ifs at hv <;> linarith

private def bubbleVecField {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {k : ℕ} (hk : 2 ≤ k) : CubeH10Vec d
  := WithLp.toLp 2 fun r : Fin d ↦ if r = ⟨0, hd⟩ then
  (isFreudenthalCG0Fun_freudenthalSubcubeBubble hd hN hk).toW1p0 else 0

private lemma bubbleVecField_mem {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {k : ℕ} (hk : 2 ≤ k) :
    bubbleVecField hd hN hk ∈ freudenthalCG0VecSubmodule d N hN k := fun r ↦ by
  let hf0 := isFreudenthalCG0Fun_freudenthalSubcubeBubble hd hN hk
  change (if r = ⟨0, hd⟩ then hf0.toW1p0 else 0) ∈ _; split_ifs
  exacts [⟨_, hf0, hf0.value_toW1p0_ae⟩, Submodule.zero_mem _]

theorem nontrivial_freudenthalScalarCG0Submodule {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {k : ℕ} (hk :
    2 ≤ k) : Nontrivial ↥(freudenthalScalarCG0Submodule d N hN k) := by
  let hf0 := isFreudenthalCG0Fun_freudenthalSubcubeBubble hd hN hk
  refine ⟨⟨0, ⟨hf0.toW1p0, _, hf0, hf0.value_toW1p0_ae⟩, fun h ↦ ?_⟩⟩
  have hu0 : hf0.1.toW1p = 0 := congrArg (fun x : ↥(freudenthalScalarCG0Submodule d N hN k) ↦
    x.1.1) h.symm; exact w1pPartialDerivL_bubble_ne_zero hd hN hk (by rw [hu0, map_zero])

theorem nontrivial_freudenthalCG0VecSubmodule {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {k : ℕ} (hk : 2
    ≤ k) : Nontrivial ↥(freudenthalCG0VecSubmodule d N hN k) := by
  refine ⟨⟨0, ⟨bubbleVecField hd hN hk, bubbleVecField_mem hd hN hk⟩, fun h ↦ ?_⟩⟩
  have hv0 := congrArg (fun u : CubeH10Vec d ↦ u ⟨0, hd⟩) (congrArg Subtype.val h.symm)
  have hu0 : (isFreudenthalCG0Fun_freudenthalSubcubeBubble hd hN hk).isFreudenthalCGFun.toW1p =
      0 := by simpa [bubbleVecField] using congrArg Subtype.val hv0
  exact w1pPartialDerivL_bubble_ne_zero hd hN hk (by rw [hu0, map_zero])

theorem nontrivial_freudenthalDivRangeSubmodule {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {k : ℕ} (hk :
    2 ≤ k) : Nontrivial ↥(freudenthalDivRangeSubmodule d N hN k) := by
  let r₀ : Fin d := ⟨0, hd⟩; let v := bubbleVecField hd hN hk
  have hdiv_eq : sobolevDivH10L v = w1pPartialDerivL r₀
      (isFreudenthalCG0Fun_freudenthalSubcubeBubble hd hN hk).isFreudenthalCGFun.toW1p := by
    rw [sobolevDivH10L_apply, sobolevDivL_apply, Finset.sum_eq_single r₀ (fun r _ hne ↦ by
        rw [sobolevH10VecInclL_apply]
        have hr : v r = 0 := by change (if r = r₀ then _ else 0) = 0; simp [hne]
        rw [hr, ZeroMemClass.coe_zero, map_zero])
      (fun hr ↦ (hr (Finset.mem_univ r₀)).elim), sobolevH10VecInclL_apply]
    simp [v, bubbleVecField, r₀]
  exact ⟨⟨0, ⟨sobolevDivH10L v, v, bubbleVecField_mem hd hN hk, rfl⟩, fun h ↦
    w1pPartialDerivL_bubble_ne_zero hd hN hk (hdiv_eq ▸ congrArg Subtype.val h.symm)⟩⟩

private lemma polyFun_deg_one_convex_zeroSet {d : ℕ} {p : Euc d → ℝ} (hp : p ∈ PolySub d 1) :
    Convex ℝ {x | p x = 0} := by
  obtain ⟨hdiff, _, hgrad⟩ := polyFun_differentiable_and_gradient_mem hp
  let S₀ := fSimplex d 1 le_rfl 0 1
  have hgc (i : Fin d) (x : Euc d) : gradient p x i = gradient p S₀.centroid i :=
    sub_eq_zero.mp <| congrFun (S₀.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero
      (Submodule.sub_mem _ (hgrad i) (const_mem_polyFunSubmodule d 0 (gradient p S₀.centroid i)))
      fun α ↦ by rw [Pi.sub_apply, S₀.principalNode_zero α]; exact sub_self _) x
  have hfd (x : Euc d) : fderiv ℝ p x = fderiv ℝ p 0 := by
    rw [← toDual_gradient, ← toDual_gradient]; congr 1; ext i; rw [hgc i x, hgc i 0]
  have haff (x : Euc d) : p x = p 0 + fderiv ℝ p 0 x := by
    have hc := is_const_of_fderiv_eq_zero (f := p - ⇑(fderiv ℝ p 0))
      (hdiff.sub (fderiv ℝ p 0).differentiable) (fun y ↦ by
        rw [fderiv_sub (hdiff y) (fderiv ℝ p 0).differentiableAt, (fderiv ℝ p 0).fderiv, hfd y,
          sub_self]) x 0; simp only [Pi.sub_apply, map_zero, sub_zero] at hc; linarith
  intro x hx y hy a b _ _ hab; change p x = 0 at hx; change p y = 0 at hy
  change p (a • x + b • y) = 0; rw [haff x] at hx; rw [haff y] at hy
  rw [haff (a • x + b • y), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith [show a * (p 0 + fderiv ℝ p 0 x) = 0 by rw [hx, mul_zero],
    show b * (p 0 + fderiv ℝ p 0 y) = 0 by rw [hy, mul_zero],
    show (a + b) * p 0 = p 0 by rw [hab, one_mul]]

theorem freudenthalScalarCG0Submodule_one_one_eq_bot {d : ℕ} (hd : 1 ≤ d) :
    freudenthalScalarCG0Submodule d 1 le_rfl 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u ⟨f, hf, hval⟩
  have hf_zero : Set.EqOn f 0 (unitCubeClosed d) := fun x hx ↦ by
    obtain ⟨b, hb, hx_b⟩ := mem_iUnion₂.mp
      (iUnion_closedInterior_freudenthalSimplex d 1 le_rfl ▸ hx)
    obtain ⟨π, hx_cell⟩ := mem_iUnion.mp hx_b
    obtain rfl : b = 0 := funext fun r ↦ by
      have hr := (mem_cubeBaseFinset_iff.mp hb) r
      simp only [Pi.zero_apply, Nat.cast_one] at hr ⊢; omega
    obtain ⟨p, hp, hfp⟩ := hf.1.2 0 hb π; let S := fSimplex d 1 le_rfl 0 π
    have hvert0 : Set.range S.points ⊆ {y | p y = 0} := by
      rintro _ ⟨m, rfl⟩; refine (hfp (S.point_mem_closedInterior m)).symm.trans (hf.2 _
        ⟨closedInterior_freudenthalSimplex_subset_unitCubeClosed le_rfl
          (isCubeBaseIndex_zero le_rfl) π (S.point_mem_closedInterior m), fun hopen ↦ ?_⟩)
      have hr := hopen ⟨0, hd⟩; simp only [S, freudenthalSimplex_points, freudenthalVertex_apply,
        Pi.zero_apply, Int.cast_zero, zero_add, Nat.cast_one, div_one] at hr
      split_ifs at hr <;> linarith
    exact (hfp hx_cell).trans ((S.convexHull_eq_closedInterior ▸ convexHull_min hvert0
      (polyFun_deg_one_convex_zeroSet hp)) hx_cell)
  refine Subtype.ext (W1p.ext_value (Lp.ext ?_))
  rw [show W1p.value ((0 : CubeW1p0 d) : CubeW1p d) = 0 by
    rw [ZeroMemClass.coe_zero, ← W1p.valueL_apply]; exact W1p.valueL.map_zero]
  refine hval.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 _).symm)
  filter_upwards [ae_restrict_mem (isOpen_unitCubeOpen d).measurableSet] with x hx
  exact hf_zero (unitCubeOpen_subset_unitCubeClosed d hx)

theorem freudenthalCG0VecSubmodule_one_one_eq_bot {d : ℕ} (hd : 1 ≤ d) :
    freudenthalCG0VecSubmodule d 1 le_rfl 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu; refine PiLp.ext fun r ↦ ?_
  have hr := hu r; rwa [freudenthalScalarCG0Submodule_one_one_eq_bot hd, Submodule.mem_bot] at hr

theorem freudenthalDivRangeSubmodule_one_one_eq_bot {d : ℕ} (hd : 1 ≤ d) :
    freudenthalDivRangeSubmodule d 1 le_rfl 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro q ⟨v, hv, rfl⟩
  rw [freudenthalCG0VecSubmodule_one_one_eq_bot hd] at hv
  rw [(Submodule.mem_bot ℝ).mp hv, map_zero]
end FiniteElement
end
