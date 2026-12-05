/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InnerTangentCone
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Semialgebraic Parameter Spaces, Zariski Boundaries, and Chernoff Regularity

Real algebraic and variational geometry of constrained and singular statistical parameter spaces in
`EuclideanSpace ℝ (Fin k)` and real seminormed spaces:

1. **Semialgebraic sets and real Zariski closure**: `IsSemialgebraicSet` and
   `euclideanZariskiClosure` via `TauCeti.IsSemialgebraic` and `MvPolynomial.zariskiClosure`, with
   Boolean laws, polynomial sign loci, idempotence, and union distributivity.
2. **Relative Zariski interior and boundary**: `IsZariskiRelOpen`, `zariskiRelInterior`, and
   `zariskiRelBoundary`, partition of `S`, open-slice and singleton boundary vanishing, and
   evaluation on `[a, b)` in `EuclideanSpace ℝ (Fin 1)`.
3. **Algebraic components, Jacobian rank, and parameter singularities**: `IsRealAlgebraicSet`,
   `IsIrreducibleAlgebraicSet`, `IsAlgebraicComponent`, `jacobianRowSpan`, `jacobianRank`,
   `genericJacobianRank`, `IsParameterSingularity`, and nonsingularity of affine subspaces.
4. **Chernoff regularity and Drton's theorem**: `IsChernoffRegularAt`, convex, interior, exterior,
   and continuous linear equivalence laws, and `IsSemialgebraicSet.isChernoffRegularAt`.
5. **Benchmark witnesses**: coordinate cross `{x | x 0 * x 1 = 0}`, cuspidal cubic
   `{x | x 1 ^ 2 - x 0 ^ 3 = 0}`, and `VariationalAnalysis.dyadicZeroSet`.

## Main definitions

- `PaperLib.ProbabilityTheory.IsSemialgebraicSet`,
  `PaperLib.ProbabilityTheory.euclideanZariskiClosure`,
  `PaperLib.ProbabilityTheory.IsZariskiRelOpen`,
  `PaperLib.ProbabilityTheory.zariskiRelInterior`,
  `PaperLib.ProbabilityTheory.zariskiRelBoundary`.
- `PaperLib.ProbabilityTheory.IsRealAlgebraicSet`,
  `PaperLib.ProbabilityTheory.IsIrreducibleAlgebraicSet`,
  `PaperLib.ProbabilityTheory.IsAlgebraicComponent`,
  `PaperLib.ProbabilityTheory.jacobianRowSpan`,
  `PaperLib.ProbabilityTheory.jacobianRank`,
  `PaperLib.ProbabilityTheory.genericJacobianRank`,
  `PaperLib.ProbabilityTheory.IsParameterSingularity`.
- `PaperLib.ProbabilityTheory.IsChernoffRegularAt`.

## Main results

- `PaperLib.ProbabilityTheory.euclideanZariskiClosure_union`,
  `PaperLib.ProbabilityTheory.zariskiRelBoundary_singleton`,
  `PaperLib.ProbabilityTheory.zariskiRelBoundary_Ico_fin1`.
- In `PaperLib.ProbabilityTheory`:
  `not_isParameterSingularity_of_euclideanZariskiClosure_eq_translate_submodule`,
  `not_isParameterSingularity_affineSubspace`.
- `PaperLib.ProbabilityTheory.IsSemialgebraicSet.isChernoffRegularAt`.
- `PaperLib.ProbabilityTheory.isParameterSingularity_coordinateCross_zero`,
  `PaperLib.ProbabilityTheory.isParameterSingularity_cuspidalCubic_zero`,
  `PaperLib.ProbabilityTheory.not_isChernoffRegularAt_dyadicZeroSet_zero`.

## References

- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI 10.1007/978-3-662-03718-8.
- H. Chernoff, *On the distribution of the likelihood ratio*, Ann. Math. Statist. 25 (1954),
  573–578, DOI 10.1214/aoms/1177728725.
- M. Drton, *Likelihood ratio tests and singularities*, Ann. Statist. 37 (2009), 979–1012,
  DOI 10.1214/07-aos571.
- S. G. Self and K.-Y. Liang, *Asymptotic properties of maximum likelihood estimators and
  likelihood ratio tests under nonstandard conditions*, J. Amer. Statist. Assoc. 82 (1987),
  605–610, DOI 10.1080/01621459.1987.10478472.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  DOI 10.1017/cbo9780511802256.
- S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*, Cambridge University Press,
  2009, DOI 10.1017/cbo9780511800474.
-/

public section

open Filter MvPolynomial Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Semialgebraic sets and real Zariski closure on `EuclideanSpace ℝ (Fin k)` -/

section SemialgebraicAndZariski
variable {k : ℕ}

/-- A subset `S` of `EuclideanSpace ℝ (Fin k)` is semialgebraic if its coordinate image
`WithLp.ofLp '' S` in `Fin k → ℝ` satisfies `TauCeti.IsSemialgebraic`. -/
def IsSemialgebraicSet (S : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  TauCeti.IsSemialgebraic (WithLp.ofLp '' S)

lemma isSemialgebraicSet_def (S : Set (EuclideanSpace ℝ (Fin k))) :
    IsSemialgebraicSet S = TauCeti.IsSemialgebraic (WithLp.ofLp '' S) := by rfl

@[simp, grind =] theorem isSemialgebraicSet_iff {S : Set (EuclideanSpace ℝ (Fin k))} :
    IsSemialgebraicSet S ↔ TauCeti.IsSemialgebraic (WithLp.ofLp '' S) := by rfl

private lemma image_ofLp_eq_preimage_toLp (S : Set (EuclideanSpace ℝ (Fin k))) :
    WithLp.ofLp '' S = WithLp.toLp 2 ⁻¹' S :=
  Set.ext fun x ↦ ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩

/-- The empty subset of `EuclideanSpace ℝ (Fin k)` is semialgebraic. -/
theorem isSemialgebraicSet_empty :
    IsSemialgebraicSet (∅ : Set (EuclideanSpace ℝ (Fin k))) := by simp [IsSemialgebraicSet]

/-- The ambient space `Set.univ` in `EuclideanSpace ℝ (Fin k)` is semialgebraic. -/
theorem isSemialgebraicSet_univ :
    IsSemialgebraicSet (Set.univ : Set (EuclideanSpace ℝ (Fin k))) := by
  rw [IsSemialgebraicSet, image_ofLp_eq_preimage_toLp, preimage_univ]
  exact TauCeti.isSemialgebraic_univ

/-- The complement of a semialgebraic subset of `EuclideanSpace ℝ (Fin k)` is semialgebraic. -/
theorem IsSemialgebraicSet.compl {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : IsSemialgebraicSet S) : IsSemialgebraicSet Sᶜ := by
  rw [IsSemialgebraicSet, image_ofLp_eq_preimage_toLp, preimage_compl]
  rw [IsSemialgebraicSet, image_ofLp_eq_preimage_toLp] at hS
  exact TauCeti.IsSemialgebraic.compl hS

/-- The union of two semialgebraic subsets of `EuclideanSpace ℝ (Fin k)` is semialgebraic. -/
theorem IsSemialgebraicSet.union {S T : Set (EuclideanSpace ℝ (Fin k))}
    (hS : IsSemialgebraicSet S) (hT : IsSemialgebraicSet T) : IsSemialgebraicSet (S ∪ T) := by
  rw [IsSemialgebraicSet, image_union]; exact TauCeti.IsSemialgebraic.union hS hT

/-- The intersection of two semialgebraic subsets of `EuclideanSpace ℝ (Fin k)` is semialgebraic. -/
theorem IsSemialgebraicSet.inter {S T : Set (EuclideanSpace ℝ (Fin k))}
    (hS : IsSemialgebraicSet S) (hT : IsSemialgebraicSet T) : IsSemialgebraicSet (S ∩ T) := by
  rw [IsSemialgebraicSet, image_ofLp_eq_preimage_toLp, preimage_inter]
  rw [IsSemialgebraicSet, image_ofLp_eq_preimage_toLp] at hS hT
  exact TauCeti.IsSemialgebraic.inter hS hT

/-- The zero locus of a multivariate polynomial on `EuclideanSpace ℝ (Fin k)` is semialgebraic. -/
theorem isSemialgebraicSet_poly_eq_zero (p : MvPolynomial (Fin k) ℝ) :
    IsSemialgebraicSet {x : EuclideanSpace ℝ (Fin k) | MvPolynomial.eval x.ofLp p = 0} := by
  rw [IsSemialgebraicSet, image_ofLp_eq_preimage_toLp]; exact TauCeti.isSemialgebraic_eval_eq_zero p

/-- The positivity locus of a multivariate polynomial on `EuclideanSpace ℝ (Fin k)` is
semialgebraic. -/
theorem isSemialgebraicSet_poly_pos (p : MvPolynomial (Fin k) ℝ) :
    IsSemialgebraicSet {x : EuclideanSpace ℝ (Fin k) | 0 < MvPolynomial.eval x.ofLp p} := by
  rw [IsSemialgebraicSet, image_ofLp_eq_preimage_toLp]; exact TauCeti.isSemialgebraic_eval_pos p

/-- The nonnegativity locus of a multivariate polynomial on `EuclideanSpace ℝ (Fin k)` is
semialgebraic. -/
theorem isSemialgebraicSet_poly_nonneg (p : MvPolynomial (Fin k) ℝ) :
    IsSemialgebraicSet {x : EuclideanSpace ℝ (Fin k) | 0 ≤ MvPolynomial.eval x.ofLp p} := by
  rw [IsSemialgebraicSet, image_ofLp_eq_preimage_toLp]; exact TauCeti.isSemialgebraic_eval_nonneg p

/-- The real Zariski closure of `S ⊆ EuclideanSpace ℝ (Fin k)`: the common real zero locus of all
polynomials in `MvPolynomial (Fin k) ℝ` vanishing on `S`. -/
noncomputable def euclideanZariskiClosure (S : Set (EuclideanSpace ℝ (Fin k))) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  WithLp.toLp 2 '' MvPolynomial.zariskiClosure ℝ (WithLp.ofLp '' S)

lemma euclideanZariskiClosure_def (S : Set (EuclideanSpace ℝ (Fin k))) :
    euclideanZariskiClosure S =
      WithLp.toLp 2 '' MvPolynomial.zariskiClosure ℝ (WithLp.ofLp '' S) := by rfl

private lemma ofLp_image_euclideanZariskiClosure (S : Set (EuclideanSpace ℝ (Fin k))) :
    WithLp.ofLp '' euclideanZariskiClosure S =
      MvPolynomial.zariskiClosure ℝ (WithLp.ofLp '' S) := by ext z; simp [euclideanZariskiClosure]

@[grind =] theorem mem_euclideanZariskiClosure_iff {S : Set (EuclideanSpace ℝ (Fin k))}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ euclideanZariskiClosure S ↔ ∀ p : MvPolynomial (Fin k) ℝ,
      (∀ y ∈ S, MvPolynomial.aeval y.ofLp p = 0) → MvPolynomial.aeval x.ofLp p = 0 := by
  rw [euclideanZariskiClosure_def]
  refine ⟨?_, fun hx ↦ ⟨x.ofLp, MvPolynomial.mem_zariskiClosure_iff.mpr fun p hp ↦
    hx p fun y hy ↦ hp y.ofLp (mem_image_of_mem _ hy), rfl⟩⟩
  rintro ⟨z, hz, rfl⟩ p hp
  exact MvPolynomial.mem_zariskiClosure_iff.mp hz p fun w hw ↦ by
    rcases hw with ⟨y, hy, rfl⟩; exact hp y hy

/-- Every set is contained in its real Zariski closure. -/
theorem subset_euclideanZariskiClosure (S : Set (EuclideanSpace ℝ (Fin k))) :
    S ⊆ euclideanZariskiClosure S :=
  fun _ hx ↦ mem_euclideanZariskiClosure_iff.mpr fun _ hp ↦ hp _ hx

/-- Real Zariski closure is monotone with respect to set inclusion. -/
theorem euclideanZariskiClosure_mono {S T : Set (EuclideanSpace ℝ (Fin k))} (hST : S ⊆ T) :
    euclideanZariskiClosure S ⊆ euclideanZariskiClosure T :=
  fun _ hx ↦ mem_euclideanZariskiClosure_iff.mpr fun p hp ↦
    mem_euclideanZariskiClosure_iff.mp hx p fun y hy ↦ hp y (hST hy)

/-- Real Zariski closure is idempotent. -/
@[simp] theorem euclideanZariskiClosure_idem (S : Set (EuclideanSpace ℝ (Fin k))) :
    euclideanZariskiClosure (euclideanZariskiClosure S) = euclideanZariskiClosure S := by
  rw [euclideanZariskiClosure_def, ofLp_image_euclideanZariskiClosure,
    (MvPolynomial.zariskiClosure ℝ).idempotent, ← euclideanZariskiClosure_def]

/-- The real Zariski closure of the empty set is empty. -/
@[simp] theorem euclideanZariskiClosure_empty :
    euclideanZariskiClosure (∅ : Set (EuclideanSpace ℝ (Fin k))) = ∅ := by
  simp [euclideanZariskiClosure]

/-- The real Zariski closure of `Set.univ` is `Set.univ`. -/
@[simp] theorem euclideanZariskiClosure_univ :
    euclideanZariskiClosure (Set.univ : Set (EuclideanSpace ℝ (Fin k))) = Set.univ := by
  have himg : WithLp.ofLp '' (Set.univ : Set (EuclideanSpace ℝ (Fin k))) = Set.univ := by
    rw [image_ofLp_eq_preimage_toLp, preimage_univ]
  rw [euclideanZariskiClosure_def, himg, MvPolynomial.zariskiClosure_univ]
  exact Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨x.ofLp, trivial, rfl⟩⟩

/-- Real Zariski closure distributes over binary unions. -/
theorem euclideanZariskiClosure_union (S₁ S₂ : Set (EuclideanSpace ℝ (Fin k))) :
    euclideanZariskiClosure (S₁ ∪ S₂) =
      euclideanZariskiClosure S₁ ∪ euclideanZariskiClosure S₂ := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (euclideanZariskiClosure_mono subset_union_left)
      (euclideanZariskiClosure_mono subset_union_right))
  by_contra hnot
  rcases not_or.mp hnot with ⟨hx1, hx2⟩
  rw [mem_euclideanZariskiClosure_iff] at hx hx1 hx2; push Not at hx1 hx2
  rcases hx1 with ⟨p₁, hp₁, hpx₁⟩; rcases hx2 with ⟨p₂, hp₂, hpx₂⟩
  refine mul_ne_zero hpx₁ hpx₂ (map_mul (MvPolynomial.aeval x.ofLp) p₁ p₂ ▸
    hx (p₁ * p₂) fun y hy ↦ ?_)
  rw [map_mul]; exact hy.elim (fun h ↦ by simp [hp₁ y h]) (fun h ↦ by simp [hp₂ y h])

end SemialgebraicAndZariski

/-! ### Relative Zariski open sets, interior, and boundary -/

section ZariskiRelativeTopology
variable {k : ℕ}

/-- A subset `U` is Zariski-relatively open in `S ⊆ EuclideanSpace ℝ (Fin k)` if `U ⊆ S` and
`U = euclideanZariskiClosure S ∩ O` for some Euclidean-open set `O`. -/
def IsZariskiRelOpen (U S : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  U ⊆ S ∧ ∃ O : Set (EuclideanSpace ℝ (Fin k)), IsOpen O ∧ U = euclideanZariskiClosure S ∩ O

lemma isZariskiRelOpen_def (U S : Set (EuclideanSpace ℝ (Fin k))) :
    IsZariskiRelOpen U S = (U ⊆ S ∧ ∃ O : Set (EuclideanSpace ℝ (Fin k)),
      IsOpen O ∧ U = euclideanZariskiClosure S ∩ O) := by rfl

@[grind =] theorem isZariskiRelOpen_iff {U S : Set (EuclideanSpace ℝ (Fin k))} :
    IsZariskiRelOpen U S ↔ U ⊆ S ∧ ∃ O : Set (EuclideanSpace ℝ (Fin k)),
      IsOpen O ∧ U = euclideanZariskiClosure S ∩ O := by rfl

/-- The Zariski-relative interior of `S`: the union of all subsets Zariski-relatively open in
`S`. -/
def zariskiRelInterior (S : Set (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k)) :=
  ⋃₀ {U | IsZariskiRelOpen U S}

lemma zariskiRelInterior_def (S : Set (EuclideanSpace ℝ (Fin k))) :
    zariskiRelInterior S = ⋃₀ {U | IsZariskiRelOpen U S} := by rfl

@[grind =] theorem mem_zariskiRelInterior_iff {S : Set (EuclideanSpace ℝ (Fin k))}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ zariskiRelInterior S ↔ ∃ U, IsZariskiRelOpen U S ∧ x ∈ U := by exact mem_sUnion

/-- The Zariski-relative boundary of `S`: points of `S` outside `zariskiRelInterior S`. -/
def zariskiRelBoundary (S : Set (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k)) :=
  S \ zariskiRelInterior S

lemma zariskiRelBoundary_def (S : Set (EuclideanSpace ℝ (Fin k))) :
    zariskiRelBoundary S = S \ zariskiRelInterior S := by rfl

@[simp, grind =] theorem mem_zariskiRelBoundary_iff {S : Set (EuclideanSpace ℝ (Fin k))}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ zariskiRelBoundary S ↔ x ∈ S ∧ x ∉ zariskiRelInterior S := by rfl

/-- The Zariski-relative interior of `S` is contained in `S`. -/
theorem zariskiRelInterior_subset (S : Set (EuclideanSpace ℝ (Fin k))) :
    zariskiRelInterior S ⊆ S := by exact sUnion_subset fun _ hU ↦ hU.1

/-- The Zariski-relative boundary of `S` is contained in `S`. -/
theorem zariskiRelBoundary_subset (S : Set (EuclideanSpace ℝ (Fin k))) :
    zariskiRelBoundary S ⊆ S := by exact sdiff_subset

/-- Every set `S` is the union of its Zariski-relative interior and Zariski-relative boundary. -/
theorem zariskiRelInterior_union_zariskiRelBoundary (S : Set (EuclideanSpace ℝ (Fin k))) :
    zariskiRelInterior S ∪ zariskiRelBoundary S = S := by
  exact union_sdiff_cancel' (fun _ ↦ id) (zariskiRelInterior_subset S)

/-- The Zariski-relative interior and Zariski-relative boundary of `S` are disjoint. -/
theorem disjoint_zariskiRelInterior_zariskiRelBoundary (S : Set (EuclideanSpace ℝ (Fin k))) :
    Disjoint (zariskiRelInterior S) (zariskiRelBoundary S) := by exact disjoint_sdiff_self_right

/-- If `S = euclideanZariskiClosure S ∩ O` for an open set `O`, then `zariskiRelInterior S = S`. -/
theorem zariskiRelInterior_eq_self_of_eq_inter_isOpen {S O : Set (EuclideanSpace ℝ (Fin k))}
    (hO : IsOpen O) (hS : S = euclideanZariskiClosure S ∩ O) :
    zariskiRelInterior S = S := by
  exact Subset.antisymm (zariskiRelInterior_subset S) fun _ hx ↦
    mem_sUnion.mpr ⟨S, ⟨Subset.rfl, O, hO, hS⟩, hx⟩

/-- If `S = euclideanZariskiClosure S ∩ O` for an open set `O`, then `zariskiRelBoundary S = ∅`. -/
theorem zariskiRelBoundary_eq_empty_of_eq_inter_isOpen {S O : Set (EuclideanSpace ℝ (Fin k))}
    (hO : IsOpen O) (hS : S = euclideanZariskiClosure S ∩ O) :
    zariskiRelBoundary S = ∅ := by
  rw [zariskiRelBoundary_def, zariskiRelInterior_eq_self_of_eq_inter_isOpen hO hS, sdiff_self]

/-- Every singleton `{x}` in `EuclideanSpace ℝ (Fin k)` equals its real Zariski closure. -/
@[simp] theorem euclideanZariskiClosure_singleton (x : EuclideanSpace ℝ (Fin k)) :
    euclideanZariskiClosure ({x} : Set (EuclideanSpace ℝ (Fin k))) = {x} := by
  refine Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (PiLp.ext fun j ↦ ?_))
    (subset_euclideanZariskiClosure {x})
  have hvan : MvPolynomial.aeval y.ofLp (X j - C (x j)) = 0 :=
    mem_euclideanZariskiClosure_iff.mp hy (X j - C (x j)) fun z hz ↦ by
      rw [mem_singleton_iff.mp hz]; simp
  simpa [sub_eq_zero] using hvan

/-- Every singleton in `EuclideanSpace ℝ (Fin k)` has empty Zariski-relative boundary. -/
@[simp] theorem zariskiRelBoundary_singleton (x : EuclideanSpace ℝ (Fin k)) :
    zariskiRelBoundary ({x} : Set (EuclideanSpace ℝ (Fin k))) = ∅ :=
  zariskiRelBoundary_eq_empty_of_eq_inter_isOpen isOpen_univ (by simp)

end ZariskiRelativeTopology

section ZariskiIntervalFin1

/-- For `a < b`, `{x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b}` is Zariski dense in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem euclideanZariskiClosure_Ico_fin1 {a b : ℝ} (hab : a < b) :
    euclideanZariskiClosure {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b} = Set.univ := by
  have himg : WithLp.ofLp '' {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b} =
      Set.univ.pi (fun _ : Fin 1 ↦ Set.Ico a b) := by
    rw [image_ofLp_eq_preimage_toLp]; ext z; simp [Fin.forall_fin_one]
  rw [euclideanZariskiClosure_def, himg,
    MvPolynomial.zariskiClosure_pi_eq_univ fun _ ↦ (Set.Ioo_infinite hab).mono Ioo_subset_Ico_self]
  exact Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨x.ofLp, trivial, rfl⟩⟩

/-- For `a < b`, the Zariski-relative interior of
`{x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b}` is `{x | a < x 0 ∧ x 0 < b}`. -/
theorem zariskiRelInterior_Ico_fin1 {a b : ℝ} (hab : a < b) :
    zariskiRelInterior {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b} =
      {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | a ≤ x 0 ∧ x 0 < b}
  let I : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x 0 ∧ x 0 < b}
  have hIopen : IsOpen I := isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases mem_zariskiRelInterior_iff.mp hx with ⟨U, ⟨hUS, O, hO, hUO⟩, hxU⟩
    rw [euclideanZariskiClosure_Ico_fin1 hab, univ_inter] at hUO; subst hUO
    have hxS : x ∈ S := hUS hxU
    refine ⟨lt_of_le_of_ne hxS.1 fun hxa ↦ ?_, hxS.2⟩
    rcases Metric.isOpen_iff.mp hO x hxU with ⟨ε, hε, hball⟩
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![a - ε / 2]
    have hydist : dist y x < ε := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
      have hy0 : y 0 = a - ε / 2 := rfl
      rw [hy0, ← hxa, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hyS : y ∈ S := hUS (hball hydist)
    have hy0 : y 0 = a - ε / 2 := rfl
    linarith [hyS.1]
  · refine mem_zariskiRelInterior_iff.mpr ⟨I, ⟨fun y hy ↦ ⟨hy.1.le, hy.2⟩, I, hIopen, ?_⟩, hx⟩
    rw [euclideanZariskiClosure_Ico_fin1 hab, univ_inter]

/-- For `a < b`, the Zariski-relative boundary of
`{x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b}` is `{WithLp.toLp 2 ![a]}`. -/
theorem zariskiRelBoundary_Ico_fin1 {a b : ℝ} (hab : a < b) :
    zariskiRelBoundary {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b} =
      {WithLp.toLp 2 ![a]} := by
  rw [zariskiRelBoundary_def, zariskiRelInterior_Ico_fin1 hab]
  ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt, mem_singleton_iff]
  refine ⟨fun ⟨⟨hax, hxb⟩, hna⟩ ↦ PiLp.ext fun i ↦ ?_, ?_⟩
  · fin_cases i; exact le_antisymm (not_lt.mp fun hlt ↦ (hna hlt).not_gt hxb) hax
  · rintro rfl
    have ha0 : (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1)) 0 = a := rfl
    exact ⟨⟨ha0.symm.le, ha0 ▸ hab⟩, fun hlt ↦ (ha0 ▸ hlt).false.elim⟩

end ZariskiIntervalFin1

/-! ### Irreducible algebraic components, Jacobian rank, and parameter singularities -/

private lemma polynomial_eq_zero_of_forall_eval_zero {q : Polynomial ℝ}
    (hq : ∀ t : ℝ, q.eval t = 0) : q = 0 := by
  by_contra hne
  exact Set.infinite_univ (q.roots.toFinset.finite_toSet.subset fun t _ ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]; exact hq t)

section AlgebraicComponentsAndSingularities
variable {k : ℕ}

/-- A subset `V ⊆ EuclideanSpace ℝ (Fin k)` is a real algebraic set if it equals its real Zariski
closure. -/
def IsRealAlgebraicSet (V : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  euclideanZariskiClosure V = V

lemma isRealAlgebraicSet_def (V : Set (EuclideanSpace ℝ (Fin k))) :
    IsRealAlgebraicSet V = (euclideanZariskiClosure V = V) := by rfl

@[simp, grind =] theorem isRealAlgebraicSet_iff {V : Set (EuclideanSpace ℝ (Fin k))} :
    IsRealAlgebraicSet V ↔ euclideanZariskiClosure V = V := by rfl

/-- Every real Zariski closure is a real algebraic set. -/
theorem isRealAlgebraicSet_euclideanZariskiClosure (S : Set (EuclideanSpace ℝ (Fin k))) :
    IsRealAlgebraicSet (euclideanZariskiClosure S) := by exact euclideanZariskiClosure_idem S

/-- A subset `V ⊆ EuclideanSpace ℝ (Fin k)` is an irreducible real algebraic set if it is nonempty,
real algebraic, and cannot be covered by two real algebraic sets without lying in one of them. -/
def IsIrreducibleAlgebraicSet (V : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  V.Nonempty ∧ IsRealAlgebraicSet V ∧
    ∀ V₁ V₂, IsRealAlgebraicSet V₁ → IsRealAlgebraicSet V₂ → V ⊆ V₁ ∪ V₂ → V ⊆ V₁ ∨ V ⊆ V₂

lemma isIrreducibleAlgebraicSet_def (V : Set (EuclideanSpace ℝ (Fin k))) :
    IsIrreducibleAlgebraicSet V = (V.Nonempty ∧ IsRealAlgebraicSet V ∧
      ∀ V₁ V₂, IsRealAlgebraicSet V₁ → IsRealAlgebraicSet V₂ →
        V ⊆ V₁ ∪ V₂ → V ⊆ V₁ ∨ V ⊆ V₂) := by rfl

@[grind =] theorem isIrreducibleAlgebraicSet_iff {V : Set (EuclideanSpace ℝ (Fin k))} :
    IsIrreducibleAlgebraicSet V ↔ V.Nonempty ∧ IsRealAlgebraicSet V ∧
      ∀ V₁ V₂, IsRealAlgebraicSet V₁ → IsRealAlgebraicSet V₂ → V ⊆ V₁ ∪ V₂ → V ⊆ V₁ ∨ V ⊆ V₂ := by
  rfl

/-- `W` is an irreducible algebraic component of `S ⊆ EuclideanSpace ℝ (Fin k)` if `W` is a maximal
irreducible real algebraic subset of `euclideanZariskiClosure S`. -/
def IsAlgebraicComponent (W S : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  W ⊆ euclideanZariskiClosure S ∧ IsIrreducibleAlgebraicSet W ∧
    ∀ W', IsIrreducibleAlgebraicSet W' → W ⊆ W' → W' ⊆ euclideanZariskiClosure S → W' = W

lemma isAlgebraicComponent_def (W S : Set (EuclideanSpace ℝ (Fin k))) :
    IsAlgebraicComponent W S = (W ⊆ euclideanZariskiClosure S ∧ IsIrreducibleAlgebraicSet W ∧
      ∀ W', IsIrreducibleAlgebraicSet W' → W ⊆ W' →
        W' ⊆ euclideanZariskiClosure S → W' = W) := by rfl

@[grind =] theorem isAlgebraicComponent_iff {W S : Set (EuclideanSpace ℝ (Fin k))} :
    IsAlgebraicComponent W S ↔ W ⊆ euclideanZariskiClosure S ∧ IsIrreducibleAlgebraicSet W ∧
      ∀ W', IsIrreducibleAlgebraicSet W' → W ⊆ W' → W' ⊆ euclideanZariskiClosure S → W' = W := by
  rfl

/-- The Jacobian row span of `W ⊆ EuclideanSpace ℝ (Fin k)` at `x`: the `ℝ`-submodule of
`Fin k → ℝ` spanned by the evaluated gradients of all polynomials vanishing on `W`. -/
noncomputable def jacobianRowSpan (W : Set (EuclideanSpace ℝ (Fin k)))
    (x : EuclideanSpace ℝ (Fin k)) : Submodule ℝ (Fin k → ℝ) :=
  Submodule.span ℝ {g : Fin k → ℝ | ∃ p ∈ MvPolynomial.vanishingIdeal ℝ (WithLp.ofLp '' W),
    g = fun j : Fin k ↦ MvPolynomial.aeval x.ofLp (MvPolynomial.pderiv j p)}

lemma jacobianRowSpan_def (W : Set (EuclideanSpace ℝ (Fin k))) (x : EuclideanSpace ℝ (Fin k)) :
    jacobianRowSpan W x = Submodule.span ℝ
      {g : Fin k → ℝ | ∃ p ∈ MvPolynomial.vanishingIdeal ℝ (WithLp.ofLp '' W),
        g = fun j : Fin k ↦ MvPolynomial.aeval x.ofLp (MvPolynomial.pderiv j p)} := by rfl

/-- The gradient at `x` of any polynomial vanishing on `W` belongs to `jacobianRowSpan W x`. -/
theorem mem_jacobianRowSpan_of_mem_vanishingIdeal {W : Set (EuclideanSpace ℝ (Fin k))}
    {x : EuclideanSpace ℝ (Fin k)} {p : MvPolynomial (Fin k) ℝ}
    (hp : p ∈ MvPolynomial.vanishingIdeal ℝ (WithLp.ofLp '' W)) :
    (fun j : Fin k ↦ MvPolynomial.aeval x.ofLp (MvPolynomial.pderiv j p)) ∈
      jacobianRowSpan W x := by exact Submodule.subset_span ⟨p, hp, rfl⟩

/-- The Jacobian rank of `W ⊆ EuclideanSpace ℝ (Fin k)` at `x`:
`Module.finrank ℝ (jacobianRowSpan W x)`. -/
noncomputable def jacobianRank (W : Set (EuclideanSpace ℝ (Fin k)))
    (x : EuclideanSpace ℝ (Fin k)) : ℕ :=
  Module.finrank ℝ (jacobianRowSpan W x)

lemma jacobianRank_def (W : Set (EuclideanSpace ℝ (Fin k))) (x : EuclideanSpace ℝ (Fin k)) :
    jacobianRank W x = Module.finrank ℝ (jacobianRowSpan W x) := by rfl

/-- The Jacobian rank of any subset of `EuclideanSpace ℝ (Fin k)` at any point is at most `k`. -/
theorem jacobianRank_le (W : Set (EuclideanSpace ℝ (Fin k))) (x : EuclideanSpace ℝ (Fin k)) :
    jacobianRank W x ≤ k := by
  exact (Submodule.finrank_le (jacobianRowSpan W x)).trans_eq (Module.finrank_fin_fun ℝ)

/-- Every image of `jacobianRank W` is bounded above in `ℕ`. -/
theorem bddAbove_image_jacobianRank (W A : Set (EuclideanSpace ℝ (Fin k))) :
    BddAbove (jacobianRank W '' A) :=
  ⟨k, by rintro _ ⟨y, _, rfl⟩; exact jacobianRank_le W y⟩

/-- The generic Jacobian rank of `W ⊆ EuclideanSpace ℝ (Fin k)`: `sSup (jacobianRank W '' W)`. -/
noncomputable def genericJacobianRank (W : Set (EuclideanSpace ℝ (Fin k))) : ℕ :=
  sSup (jacobianRank W '' W)

lemma genericJacobianRank_def (W : Set (EuclideanSpace ℝ (Fin k))) :
    genericJacobianRank W = sSup (jacobianRank W '' W) := by rfl

@[simp] theorem genericJacobianRank_empty :
    genericJacobianRank (∅ : Set (EuclideanSpace ℝ (Fin k))) = 0 := by simp [genericJacobianRank]

/-- At every point `x ∈ W`, `jacobianRank W x ≤ genericJacobianRank W`. -/
theorem jacobianRank_le_genericJacobianRank {W : Set (EuclideanSpace ℝ (Fin k))}
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ W) :
    jacobianRank W x ≤ genericJacobianRank W := by
  exact le_csSup (bddAbove_image_jacobianRank W W) (mem_image_of_mem _ hx)

/-- The generic Jacobian rank of any subset of `EuclideanSpace ℝ (Fin k)` is at most `k`. -/
theorem genericJacobianRank_le (W : Set (EuclideanSpace ℝ (Fin k))) :
    genericJacobianRank W ≤ k := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le (hne.image _) (by rintro _ ⟨y, _, rfl⟩; exact jacobianRank_le W y)

/-- A point `x` is a parameter singularity of `S ⊆ EuclideanSpace ℝ (Fin k)` if `x ∈ S` and either
`x` lies in two distinct irreducible algebraic components of `S`, or `x` lies in a unique
irreducible algebraic component `W` of `S` at which `jacobianRank W x < genericJacobianRank W`. -/
def IsParameterSingularity (S : Set (EuclideanSpace ℝ (Fin k)))
    (x : EuclideanSpace ℝ (Fin k)) : Prop :=
  x ∈ S ∧ ((∃ W₁ W₂, W₁ ≠ W₂ ∧ IsAlgebraicComponent W₁ S ∧ IsAlgebraicComponent W₂ S ∧
      x ∈ W₁ ∧ x ∈ W₂) ∨
    (∃ W, IsAlgebraicComponent W S ∧ x ∈ W ∧ (∀ W', IsAlgebraicComponent W' S → x ∈ W' → W' = W) ∧
      jacobianRank W x < genericJacobianRank W))

lemma isParameterSingularity_def (S : Set (EuclideanSpace ℝ (Fin k)))
    (x : EuclideanSpace ℝ (Fin k)) :
    IsParameterSingularity S x = (x ∈ S ∧
      ((∃ W₁ W₂, W₁ ≠ W₂ ∧ IsAlgebraicComponent W₁ S ∧ IsAlgebraicComponent W₂ S ∧
          x ∈ W₁ ∧ x ∈ W₂) ∨
        (∃ W, IsAlgebraicComponent W S ∧ x ∈ W ∧
          (∀ W', IsAlgebraicComponent W' S → x ∈ W' → W' = W) ∧
          jacobianRank W x < genericJacobianRank W))) := by rfl

@[grind =] theorem isParameterSingularity_iff {S : Set (EuclideanSpace ℝ (Fin k))}
    {x : EuclideanSpace ℝ (Fin k)} :
    IsParameterSingularity S x ↔ x ∈ S ∧
      ((∃ W₁ W₂, W₁ ≠ W₂ ∧ IsAlgebraicComponent W₁ S ∧ IsAlgebraicComponent W₂ S ∧
          x ∈ W₁ ∧ x ∈ W₂) ∨
        (∃ W, IsAlgebraicComponent W S ∧ x ∈ W ∧
          (∀ W', IsAlgebraicComponent W' S → x ∈ W' → W' = W) ∧
          jacobianRank W x < genericJacobianRank W)) := by rfl

private lemma eval_aeval_polynomial (a : Fin k → Polynomial ℝ)
    (p : MvPolynomial (Fin k) ℝ) (t : ℝ) :
    (MvPolynomial.aeval a p).eval t = MvPolynomial.aeval (fun i ↦ (a i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ihp ihq => simp [ihp, ihq] | mul_X _ _ ihp => simp [ihp]

private lemma derivative_aeval_polynomial (a : Fin k → Polynomial ℝ)
    (p : MvPolynomial (Fin k) ℝ) (t : ℝ) :
    (Polynomial.derivative (MvPolynomial.aeval a p)).eval t =
      ∑ j : Fin k, (Polynomial.derivative (a j)).eval t *
        MvPolynomial.aeval (fun i ↦ (a i).eval t) (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq =>
    simp [map_add, Polynomial.eval_add, mul_add, Finset.sum_add_distrib, ihp, ihq]
  | mul_X p i ihp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, eval_aeval_polynomial, ihp]
    trans ∑ j : Fin k,
      ((Polynomial.derivative (a j)).eval t *
          MvPolynomial.aeval (fun m ↦ (a m).eval t) (MvPolynomial.pderiv j p) * (a i).eval t +
        MvPolynomial.aeval (fun m ↦ (a m).eval t) p *
          ((Polynomial.derivative (a j)).eval t * (if i = j then 1 else 0)))
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases hij : i = j <;> simp [hij] <;> ring

private lemma isIrreducibleAlgebraicSet_of_poly_connected
    {V : Set (EuclideanSpace ℝ (Fin k))} (hne : V.Nonempty) (hV : IsRealAlgebraicSet V)
    (hconn : ∀ y₁ ∈ V, ∀ y₂ ∈ V, ∃ (a : Fin k → Polynomial ℝ) (t₁ t₂ : ℝ),
      (∀ t : ℝ, WithLp.toLp 2 (fun j ↦ (a j).eval t) ∈ V) ∧
      (fun j ↦ (a j).eval t₁) = y₁.ofLp ∧ (fun j ↦ (a j).eval t₂) = y₂.ofLp) :
    IsIrreducibleAlgebraicSet V := by
  refine ⟨hne, hV, fun V₁ V₂ hV₁ hV₂ hcov ↦ ?_⟩
  by_contra hnot; rcases not_or.mp hnot with ⟨hnot1, hnot2⟩
  rcases Set.not_subset.mp hnot1 with ⟨y₁, hy₁V, hy₁⟩
  rcases Set.not_subset.mp hnot2 with ⟨y₂, hy₂V, hy₂⟩
  rw [← hV₁, mem_euclideanZariskiClosure_iff] at hy₁
  rw [← hV₂, mem_euclideanZariskiClosure_iff] at hy₂; push Not at hy₁ hy₂
  rcases hy₁ with ⟨p₁, hp₁, hpy₁⟩; rcases hy₂ with ⟨p₂, hp₂, hpy₂⟩
  rcases hconn y₁ hy₁V y₂ hy₂V with ⟨a, t₁, t₂, hmaps, ha1, ha2⟩
  have hq₁ : MvPolynomial.aeval a p₁ ≠ 0 := fun h0 ↦ hpy₁ <| by
    have hev := eval_aeval_polynomial a p₁ t₁; rw [h0, Polynomial.eval_zero, ha1] at hev
    exact hev.symm
  have hq₂ : MvPolynomial.aeval a p₂ ≠ 0 := fun h0 ↦ hpy₂ <| by
    have hev := eval_aeval_polynomial a p₂ t₂; rw [h0, Polynomial.eval_zero, ha2] at hev
    exact hev.symm
  refine mul_ne_zero hq₁ hq₂ (polynomial_eq_zero_of_forall_eval_zero fun t ↦ ?_)
  rw [Polynomial.eval_mul, eval_aeval_polynomial, eval_aeval_polynomial]
  exact (hcov (hmaps t)).elim (fun h ↦ by simp [hp₁ _ h]) (fun h ↦ by simp [hp₂ _ h])

private noncomputable def linearVanishingPoly
    (x₀ u : EuclideanSpace ℝ (Fin k)) : MvPolynomial (Fin k) ℝ :=
  ∑ j : Fin k, C (u j) * (X j - C (x₀ j))

private lemma aeval_linearVanishingPoly (x₀ u y : EuclideanSpace ℝ (Fin k)) :
    MvPolynomial.aeval y.ofLp (linearVanishingPoly x₀ u) = inner ℝ u (y - x₀) := by
  simp only [linearVanishingPoly, map_sum, map_mul, map_sub, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, PiLp.sub_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pderiv_linearVanishingPoly (x₀ u : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    MvPolynomial.pderiv j (linearVanishingPoly x₀ u) = C (u j) := by
  simp [linearVanishingPoly, map_sum, MvPolynomial.pderiv_X, Pi.single_apply]

/-- Every translated linear subspace `(x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))` is a real
algebraic set. -/
theorem isRealAlgebraicSet_translate_submodule (x₀ : EuclideanSpace ℝ (Fin k))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    IsRealAlgebraicSet ((x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))) := by
  refine Subset.antisymm (fun y hy ↦ ?_) (subset_euclideanZariskiClosure _)
  have north : y - x₀ ∈ Vᗮᗮ := (Submodule.mem_orthogonal' Vᗮ (y - x₀)).mpr fun u hu ↦ by
    rw [real_inner_comm, ← aeval_linearVanishingPoly x₀ u y]
    refine mem_euclideanZariskiClosure_iff.mp hy (linearVanishingPoly x₀ u) ?_
    rintro _ ⟨v, hv, rfl⟩; rw [aeval_linearVanishingPoly, add_sub_cancel_left]
    exact (Submodule.mem_orthogonal' V u).mp hu v hv
  rw [Submodule.orthogonal_orthogonal] at north; exact ⟨y - x₀, north, add_sub_cancel x₀ y⟩

/-- Every translated linear subspace `(x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))` is an
irreducible real algebraic set. -/
theorem isIrreducibleAlgebraicSet_translate_submodule (x₀ : EuclideanSpace ℝ (Fin k))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    IsIrreducibleAlgebraicSet ((x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))) := by
  refine isIrreducibleAlgebraicSet_of_poly_connected ⟨x₀, 0, V.zero_mem, add_zero x₀⟩
    (isRealAlgebraicSet_translate_submodule x₀ V) ?_
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
  refine ⟨fun j ↦ Polynomial.C ((x₀ + v₁) j) + Polynomial.C ((v₂ - v₁) j) * Polynomial.X,
    0, 1, fun t ↦ ⟨v₁ + t • (v₂ - v₁), V.add_mem hv₁ (V.smul_mem t (V.sub_mem hv₂ hv₁)),
      PiLp.ext fun j ↦ by simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring⟩,
    by ext j; simp, by ext j; simp [PiLp.add_apply, PiLp.sub_apply]⟩

private lemma derivative_eval_zero_line (x₀ v : EuclideanSpace ℝ (Fin k))
    (p : MvPolynomial (Fin k) ℝ) :
    (Polynomial.derivative (MvPolynomial.aeval
      (fun j : Fin k ↦ Polynomial.C (x₀ j) + Polynomial.C (v j) * Polynomial.X) p)).eval 0 =
      ∑ j : Fin k, v j * MvPolynomial.aeval x₀.ofLp (MvPolynomial.pderiv j p) := by
  let a : Fin k → Polynomial ℝ := fun j ↦ Polynomial.C (x₀ j) + Polynomial.C (v j) * Polynomial.X
  have h := derivative_aeval_polynomial a p 0
  have ha0 : (fun i ↦ (a i).eval 0) = x₀.ofLp := by ext i; simp [a]
  have had : ∀ j : Fin k, (Polynomial.derivative (a j)).eval 0 = v j := fun j ↦ by simp [a]
  simpa [a, ha0, had] using h

private lemma jacobianRowSpan_translate_submodule_eq (x₀ : EuclideanSpace ℝ (Fin k))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ (x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))) :
    jacobianRowSpan ((x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))) x =
      Submodule.map (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap Vᗮ := by
  let L : Set (EuclideanSpace ℝ (Fin k)) := (x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))
  rcases hx with ⟨v₀, hv₀, rfl⟩
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨p, hp, hg⟩ ↦ hg ▸ ?_) fun _ ⟨u, hu, hu_eq⟩ ↦ ?_
  · refine ⟨WithLp.toLp 2 (fun j ↦ MvPolynomial.aeval (x₀ + v₀).ofLp (MvPolynomial.pderiv j p)),
      (Submodule.mem_orthogonal' V _).mpr fun v hv ↦ ?_, rfl⟩
    let a : Fin k → Polynomial ℝ := fun j ↦
      Polynomial.C ((x₀ + v₀) j) + Polynomial.C (v j) * Polynomial.X
    have hq0 : MvPolynomial.aeval a p = 0 := polynomial_eq_zero_of_forall_eval_zero fun t ↦ by
      rw [eval_aeval_polynomial, show (fun i ↦ (a i).eval t) = (x₀ + (v₀ + t • v)).ofLp by
        ext i; simp [a, PiLp.add_apply, PiLp.smul_apply]; ring]
      exact MvPolynomial.mem_vanishingIdeal_iff.mp hp _
        (mem_image_of_mem _ ⟨v₀ + t • v, V.add_mem hv₀ (V.smul_mem t hv), rfl⟩)
    have hder := derivative_eval_zero_line (x₀ + v₀) v p
    rw [hq0, Polynomial.derivative_zero, Polynomial.eval_zero] at hder
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hder.symm
  · subst hu_eq
    have hvan : linearVanishingPoly x₀ u ∈ MvPolynomial.vanishingIdeal ℝ (WithLp.ofLp '' L) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]; rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [aeval_linearVanishingPoly, add_sub_cancel_left]
      exact (Submodule.mem_orthogonal' V u).mp hu v hv
    convert mem_jacobianRowSpan_of_mem_vanishingIdeal (x := x₀ + v₀) hvan using 1
    ext j; simp [pderiv_linearVanishingPoly]

/-- At every point `x` of `(x₀ + ·) '' V`, the Jacobian rank equals `k - Module.finrank ℝ V`. -/
theorem jacobianRank_translate_submodule (x₀ : EuclideanSpace ℝ (Fin k))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ (x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))) :
    jacobianRank ((x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))) x =
      k - Module.finrank ℝ V := by
  rw [jacobianRank_def, jacobianRowSpan_translate_submodule_eq x₀ V hx, LinearEquiv.finrank_map_eq]
  have hsum := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum; exact Nat.eq_sub_of_add_eq' hsum

/-- The generic Jacobian rank of `(x₀ + ·) '' V` equals `k - Module.finrank ℝ V`. -/
theorem genericJacobianRank_translate_submodule (x₀ : EuclideanSpace ℝ (Fin k))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    genericJacobianRank ((x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))) =
      k - Module.finrank ℝ V := by
  let L : Set (EuclideanSpace ℝ (Fin k)) := (x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))
  have hx₀ : x₀ ∈ L := ⟨0, V.zero_mem, add_zero x₀⟩
  have himg : jacobianRank L '' L = {k - Module.finrank ℝ V} := Set.ext fun n ↦
    ⟨fun ⟨_, hy, hyn⟩ ↦ hyn ▸ jacobianRank_translate_submodule x₀ V hy,
      fun hn ↦ ⟨x₀, hx₀, hn ▸ jacobianRank_translate_submodule x₀ V hx₀⟩⟩
  rw [genericJacobianRank_def, himg, csSup_singleton]

/-- Any parameter set `S ⊆ EuclideanSpace ℝ (Fin k)` whose real Zariski closure is a translated
subspace `(x₀ + ·) '' V` has no parameter singularities. -/
theorem not_isParameterSingularity_of_euclideanZariskiClosure_eq_translate_submodule
    {S : Set (EuclideanSpace ℝ (Fin k))} {x₀ : EuclideanSpace ℝ (Fin k)}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin k))}
    (hS : euclideanZariskiClosure S = (x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k))))
    (x : EuclideanSpace ℝ (Fin k)) : ¬ IsParameterSingularity S x := by
  let L : Set (EuclideanSpace ℝ (Fin k)) := (x₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin k)))
  have hL_irr : IsIrreducibleAlgebraicSet L := isIrreducibleAlgebraicSet_translate_submodule x₀ V
  have hcomp_eq : ∀ W, IsAlgebraicComponent W S → W = L := fun W hW ↦
    (hW.2.2 L hL_irr (hW.1.trans hS.le) (by rw [hS])).symm
  rintro ⟨_, ⟨W₁, W₂, hne, hW₁, hW₂, -, -⟩ | ⟨W, hW, hxW, -, hlt⟩⟩
  · exact hne ((hcomp_eq W₁ hW₁).trans (hcomp_eq W₂ hW₂).symm)
  · have hWL : W = L := hcomp_eq W hW; rw [hWL] at hxW hlt
    rw [jacobianRank_translate_submodule x₀ V hxW,
      genericJacobianRank_translate_submodule x₀ V] at hlt
    exact lt_irrefl _ hlt

private lemma coe_affineSubspace_eq_translate {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k))}
    {x₀ : EuclideanSpace ℝ (Fin k)} (hx₀ : x₀ ∈ L) :
    (L : Set (EuclideanSpace ℝ (Fin k))) =
      (x₀ + ·) '' (L.direction : Set (EuclideanSpace ℝ (Fin k))) :=
  Set.ext fun y ↦
    ⟨fun hy ↦ ⟨y -ᵥ x₀, AffineSubspace.vsub_mem_direction hy hx₀, by simp [vsub_eq_sub]⟩,
      fun ⟨v, hv, hy⟩ ↦ hy ▸ by
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv hx₀⟩

/-- Every nonempty affine subspace of `EuclideanSpace ℝ (Fin k)` is an irreducible real algebraic
set. -/
theorem isIrreducibleAlgebraicSet_affineSubspace
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin k))).Nonempty) :
    IsIrreducibleAlgebraicSet (L : Set (EuclideanSpace ℝ (Fin k))) := by
  rcases hL with ⟨x₀, hx₀⟩; rw [coe_affineSubspace_eq_translate hx₀]
  exact isIrreducibleAlgebraicSet_translate_submodule x₀ L.direction

/-- At every point `x ∈ L` of an affine subspace `L`, the Jacobian rank equals
`k - Module.finrank ℝ L.direction`. -/
theorem jacobianRank_affineSubspace (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)))
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ L) :
    jacobianRank (L : Set (EuclideanSpace ℝ (Fin k))) x = k - Module.finrank ℝ L.direction := by
  rw [coe_affineSubspace_eq_translate hx]
  exact jacobianRank_translate_submodule x L.direction ⟨0, L.direction.zero_mem, add_zero x⟩

/-- Every affine subspace `L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k))` has no parameter
singularities. -/
theorem not_isParameterSingularity_affineSubspace
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k))) (x : EuclideanSpace ℝ (Fin k)) :
    ¬ IsParameterSingularity (L : Set (EuclideanSpace ℝ (Fin k))) x := by
  intro hsing
  have hcl : euclideanZariskiClosure (L : Set (EuclideanSpace ℝ (Fin k))) =
      (x + ·) '' (L.direction : Set (EuclideanSpace ℝ (Fin k))) := by
    rw [coe_affineSubspace_eq_translate hsing.1]
    exact isRealAlgebraicSet_translate_submodule x L.direction
  exact not_isParameterSingularity_of_euclideanZariskiClosure_eq_translate_submodule hcl x hsing

end AlgebraicComponentsAndSingularities

/-! ### Chernoff regularity in seminormed spaces and Drton's semialgebraic theorem -/

section ChernoffRegularity
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- A subset `S ⊆ E` is Chernoff regular at `x ∈ E` if its inner (derivable) tangent cone
`VariationalAnalysis.innerTangentCone S x` coincides with `posTangentConeAt S x`. -/
def IsChernoffRegularAt (S : Set E) (x : E) : Prop :=
  VariationalAnalysis.innerTangentCone S x = posTangentConeAt S x

lemma isChernoffRegularAt_def (S : Set E) (x : E) :
    IsChernoffRegularAt S x =
      (VariationalAnalysis.innerTangentCone S x = posTangentConeAt S x) := by
  rfl

@[simp, grind =] theorem isChernoffRegularAt_iff {S : Set E} {x : E} :
    IsChernoffRegularAt S x ↔
      VariationalAnalysis.innerTangentCone S x = posTangentConeAt S x := by
  rfl

/-- Every convex set `S ⊆ E` is Chernoff regular at every point `x ∈ S`. -/
theorem isChernoffRegularAt_of_convex {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) :
    IsChernoffRegularAt S x := by
  exact VariationalAnalysis.innerTangentCone_eq_posTangentConeAt_of_convex hS hx

/-- If `S` is a neighborhood of `x` in `E`, then `S` is Chernoff regular at `x`. -/
theorem isChernoffRegularAt_of_mem_nhds {S : Set E} {x : E} (hS : S ∈ 𝓝 x) :
    IsChernoffRegularAt S x := by
  have hint : VariationalAnalysis.innerTangentCone S x = Set.univ := by
    ext v; simp only [VariationalAnalysis.mem_innerTangentCone_iff, mem_univ, iff_true]
    refine ⟨subset_closure (mem_of_mem_nhds hS), tendsto_const_nhds.congr' ?_⟩
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    filter_upwards [nhdsWithin_le_nhds (hcont.preimage_mem_nhds (by simpa using hS))] with t ht
    rw [Metric.infDist_zero_of_mem (mem_preimage.mp ht), zero_div]
  rw [IsChernoffRegularAt, hint]
  exact Subset.antisymm
    (hint ▸ VariationalAnalysis.innerTangentCone_subset_posTangentConeAt S x) (subset_univ _)

/-- If `x ∉ closure S`, then `S` is Chernoff regular at `x`. -/
theorem isChernoffRegularAt_of_notMem_closure {S : Set E} {x : E} (hx : x ∉ closure S) :
    IsChernoffRegularAt S x := by
  rw [IsChernoffRegularAt, VariationalAnalysis.innerTangentCone_of_notMem_closure hx,
    VariationalAnalysis.posTangentConeAt_of_notMem_closure hx]

/-- Continuous linear equivalences preserve Chernoff regularity under images. -/
theorem IsChernoffRegularAt.image_continuousLinearEquiv (e : E ≃L[ℝ] F) {S : Set E} {x : E}
    (h : IsChernoffRegularAt S x) : IsChernoffRegularAt (e '' S) (e x) := by
  refine Subset.antisymm (VariationalAnalysis.innerTangentCone_subset_posTangentConeAt _ _) ?_
  intro w hw
  have h1 := VariationalAnalysis.image_posTangentConeAt_subset (e.symm : F →L[ℝ] E) (e '' S) (e x)
    (mem_image_of_mem _ hw)
  have himg : (e.symm : F →L[ℝ] E) '' (e '' S) = S := by ext y; simp
  have heq : VariationalAnalysis.innerTangentCone S x = posTangentConeAt S x := h
  rw [himg, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, ← heq] at h1
  simpa using VariationalAnalysis.image_innerTangentCone_subset (e : E →L[ℝ] F) S x
    (mem_image_of_mem _ h1)

/-- Chernoff regularity is invariant under images of continuous linear equivalences. -/
theorem isChernoffRegularAt_image_continuousLinearEquiv_iff (e : E ≃L[ℝ] F)
    {S : Set E} {x : E} : IsChernoffRegularAt (e '' S) (e x) ↔ IsChernoffRegularAt S x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_continuousLinearEquiv e⟩
  have h' := h.image_continuousLinearEquiv e.symm
  have himg : e.symm '' (e '' S) = S := by ext y; simp
  rwa [himg, e.symm_apply_apply] at h'

/-- Chernoff regularity is invariant under preimages of continuous linear equivalences. -/
theorem isChernoffRegularAt_preimage_continuousLinearEquiv_iff (e : E ≃L[ℝ] F) {S : Set F}
    {x : E} : IsChernoffRegularAt (e ⁻¹' S) x ↔ IsChernoffRegularAt S (e x) := by
  have himg : e '' (e ⁻¹' S) = S := e.surjective.image_preimage S
  rw [← isChernoffRegularAt_image_continuousLinearEquiv_iff e, himg]

end ChernoffRegularity

section DrtonTheorem
open Real.OMinimalStructure

private lemma infDist_euclidean_le_sqrt_mul_pi {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))}
    (hSne : (WithLp.ofLp '' S).Nonempty) (z : EuclideanSpace ℝ (Fin k)) :
    Metric.infDist z S ≤ Real.sqrt k * Metric.infDist z.ofLp (WithLp.ofLp '' S) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc_pos : 0 < Real.sqrt k + 1 := by positivity
  rcases (Metric.infDist_lt_iff hSne).mp (lt_add_of_pos_right _ (div_pos hε hc_pos)) with
    ⟨_, ⟨y, hyS, rfl⟩, hyd⟩
  have hdist_le : dist z y ≤ Real.sqrt k * dist z.ofLp y.ofLp := by
    rw [EuclideanSpace.dist_eq]
    have hsq : ∑ j : Fin k, dist (z j) (y j) ^ 2 ≤ ∑ _ : Fin k, dist z.ofLp y.ofLp ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist z.ofLp y.ofLp j) 2
    calc
      Real.sqrt (∑ j : Fin k, dist (z j) (y j) ^ 2)
        ≤ Real.sqrt (k * dist z.ofLp y.ofLp ^ 2) := Real.sqrt_le_sqrt (by simpa using hsq)
      _ = Real.sqrt k * dist z.ofLp y.ofLp := by
          rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq dist_nonneg]
  have h1 := (Metric.infDist_le_dist_of_mem hyS).trans hdist_le
  have h2 := mul_le_mul_of_nonneg_left hyd.le (Real.sqrt_nonneg k)
  rw [mul_add] at h2
  have h3 : Real.sqrt k * (ε / (Real.sqrt k + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hc_pos, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
  exact h1.trans (h2.trans (add_le_add_right h3 _))

/-- **Drton's Semialgebraic Chernoff Regularity Theorem**: every semialgebraic subset
`S ⊆ EuclideanSpace ℝ (Fin k)` is Chernoff regular at every point `x : EuclideanSpace ℝ (Fin k)`. -/
theorem IsSemialgebraicSet.isChernoffRegularAt {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : IsSemialgebraicSet S) (x : EuclideanSpace ℝ (Fin k)) :
    IsChernoffRegularAt S x := by
  refine Subset.antisymm (VariationalAnalysis.innerTangentCone_subset_posTangentConeAt S x) ?_
  intro v hv
  have hxcl : x ∈ closure S := mem_closure_of_nonempty_tangentConeAt ⟨v, hv⟩
  have hxcl₀ : x.ofLp ∈ closure (WithLp.ofLp '' S) :=
    image_closure_subset_closure_image (PiLp.continuous_ofLp 2 _) (mem_image_of_mem _ hxcl)
  have hSne : (WithLp.ofLp '' S).Nonempty := by
    rcases closure_nonempty_iff.mp ⟨x, hxcl⟩ with ⟨y, hy⟩; exact ⟨y.ofLp, mem_image_of_mem _ hy⟩
  let D := Real.semialgebraicOMinimalStructure
  have hS₀ : D.IsDefinable (WithLp.ofLp '' S) :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr hS
  have hdom : {z : Fin (1 + k) → ℝ | ({y : Fin k → ℝ | Fin.append (splitLeft z) y ∈
      {u : Fin (1 + k) → ℝ | splitRight u ∈ WithLp.ofLp '' S}}).Nonempty} = Set.univ := by
    ext z; simp only [mem_ofPred_eq, splitRight_append, mem_univ, iff_true]; exact hSne
  have hinf := hdom ▸ IsDefinableFun.infDist_fiber (hS₀.preimage_splitRight (p := 1))
  let ray : (Fin 1 → ℝ) → Fin (1 + k) → ℝ := fun w ↦ Fin.append w (fun j : Fin k ↦ x j + w 0 * v j)
  have hray_def : D.IsDefinableMap Set.univ ray := ⟨.univ D 1, fun m ↦
    Fin.addCases (motive := fun m ↦ D.IsDefinableFun Set.univ (fun w ↦ ray w m))
      (fun i ↦ by
        fin_cases i
        exact (IsDefinableFun.proj (.univ D 1) 0).congr fun w _ ↦ (Fin.append_left ..).symm)
      (fun j ↦ ((IsDefinableFun.const (.univ D 1) (x j)).add
        ((IsDefinableFun.proj (.univ D 1) 0).mul (.const (.univ D 1) (v j)))).congr
        fun w _ ↦ by dsimp [ray]; rw [Fin.append_right]) m⟩
  let f : ℝ → ℝ := fun t ↦ Metric.infDist (fun j : Fin k ↦ x j + t * v j) (WithLp.ofLp '' S) / t
  let I : Set (Fin 1 → ℝ) := {w | 0 < w 0 ∧ w 0 < 1}
  have hId : D.IsDefinable I := (IsDefinable.const_lt_coord D 0 0).inter
    (IsDefinable.coord_lt_const D 0 1)
  have hf_def : D.IsDefinableFun I (fun w : Fin 1 → ℝ ↦ f (w 0)) := by
    have hnum := (hinf.comp_map hray_def fun _ _ ↦ trivial).mono hId (subset_univ I)
    refine (hnum.div (IsDefinableFun.proj hId 0) fun _ hw ↦ ne_of_gt hw.1).congr fun w _ ↦ ?_
    dsimp only [Function.comp_def, ray, f]; rw [splitRight_append]
    exact congrArg (· / w 0) (congrArg (Metric.infDist _) (Set.ext fun y ↦ by
      simp [splitRight_append]))
  have hf_def1 : D.lang.IsDefinable₁On Set.univ f (Set.Ioo 0 1) :=
    ⟨definable_lang_iff.mpr hId, definable_lang_iff.mpr (hf_def.of_eq (Set.ext fun z ↦ by
      simp only [mem_ofPred_eq, mem_graphOn, mem_Ioo, I]
      exact and_congr_right fun _ ↦ eq_comm))⟩
  have hbdd_lo : BddBelow (f '' Set.Ioo 0 1) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact div_nonneg Metric.infDist_nonneg ht.1.le⟩
  have hbdd_hi : BddAbove (f '' Set.Ioo 0 1) := ⟨‖v‖, by
    rintro _ ⟨t, ht, rfl⟩
    have htri := Metric.infDist_le_infDist_add_dist (x := fun j : Fin k ↦ x j + t * v j)
      (y := x.ofLp) (s := WithLp.ofLp '' S)
    rw [Metric.infDist_zero_of_mem_closure hxcl₀, zero_add] at htri
    have hd : dist (fun j : Fin k ↦ x j + t * v j) x.ofLp ≤ ‖v‖ * t :=
      (dist_pi_le_iff (mul_nonneg (norm_nonneg v) ht.1.le)).mpr fun j ↦ by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos ht.1, mul_comm t]
        have hj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v j
        exact mul_le_mul_of_nonneg_right hj ht.1.le
    exact (div_le_iff₀ ht.1).mpr (htri.trans hd)⟩
  obtain ⟨l, hl⟩ := FirstOrder.Language.exists_tendsto_nhdsWithin_Ioi_of_isDefinable₁On
    ⟨one_pos, le_rfl⟩ hf_def1 hbdd_lo hbdd_hi
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hv with
    ⟨hseq, wseq, hh_pos, hh_zero, hw_lim, hmem_seq⟩
  have hseq_gt : Tendsto hseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh_zero, Eventually.of_forall hh_pos⟩
  have hf_seq : Tendsto (f ∘ hseq) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg Metric.infDist_nonneg (hh_pos n).le) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim)
    have hmem' : (x + hseq n • wseq n).ofLp ∈ WithLp.ofLp '' S := mem_image_of_mem _ (hmem_seq n)
    have hd : dist (fun j : Fin k ↦ x j + hseq n * v j) (x + hseq n • wseq n).ofLp ≤
        hseq n * ‖wseq n - v‖ := (dist_pi_le_iff (mul_nonneg (hh_pos n).le (norm_nonneg _))).mpr
      fun j ↦ by
        rw [Real.dist_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          show x j + hseq n * v j - (x j + hseq n * wseq n j) = -(hseq n * (wseq n j - v j))
            by ring, abs_neg, abs_mul, abs_of_pos (hh_pos n)]
        have hj : |wseq n j - v j| ≤ ‖wseq n - v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (wseq n - v) j
        exact mul_le_mul_of_nonneg_left hj (hh_pos n).le
    calc
      f (hseq n) ≤ dist (fun j ↦ x j + hseq n * v j) (x + hseq n • wseq n).ofLp / hseq n :=
        div_le_div_of_nonneg_right (Metric.infDist_le_dist_of_mem hmem') (hh_pos n).le
      _ ≤ (hseq n * ‖wseq n - v‖) / hseq n := div_le_div_of_nonneg_right hd (hh_pos n).le
      _ = ‖wseq n - v‖ := mul_div_cancel_left₀ _ (hh_pos n).ne'
  rw [tendsto_nhds_unique (hl.comp hseq_gt) hf_seq] at hl
  refine ⟨hxcl, squeeze_zero' ?_ ?_ (by simpa using hl.const_mul (Real.sqrt k))⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg Metric.infDist_nonneg ht.le
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (div_le_div_of_nonneg_right (infDist_euclidean_le_sqrt_mul_pi hSne (x + t • v))
      ht.le).trans_eq (mul_div_assoc' _ _ _).symm

end DrtonTheorem

/-! ### Benchmark singularity and non-regularity witnesses -/

section BenchmarkWitnesses

private lemma isAlgebraicComponent_of_union {k : ℕ} {S W₁ W₂ : Set (EuclideanSpace ℝ (Fin k))}
    (hcl : euclideanZariskiClosure S = W₁ ∪ W₂)
    (h₁ : IsIrreducibleAlgebraicSet W₁) (h₂ : IsIrreducibleAlgebraicSet W₂)
    (hnot : ¬ W₁ ⊆ W₂) : IsAlgebraicComponent W₁ S :=
  ⟨hcl ▸ subset_union_left, h₁, fun _ hW' hsub1 hsub2 ↦
    (hW'.2.2 W₁ W₂ h₁.2.1 h₂.2.1 (hcl ▸ hsub2)).elim (Subset.antisymm · hsub1)
      fun h ↦ (hnot (hsub1.trans h)).elim⟩

/-- The irreducible algebraic components of the coordinate cross
`{x : EuclideanSpace ℝ (Fin 2) | x 0 * x 1 = 0}` are `{x | x 0 = 0}` and `{x | x 1 = 0}`. -/
theorem isAlgebraicComponent_coordinateCross_iff {W : Set (EuclideanSpace ℝ (Fin 2))} :
    IsAlgebraicComponent W {x : EuclideanSpace ℝ (Fin 2) | x 0 * x 1 = 0} ↔
      W = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∨
        W = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
  let Xset : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 * x 1 = 0}
  let W₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
  let W₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  let K₁ := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let K₂ := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have hW₁_eq : W₁ = ((0 : EuclideanSpace ℝ (Fin 2)) + ·) '' (K₁ : Set _) := by ext x; simp [W₁, K₁]
  have hW₂_eq : W₂ = ((0 : EuclideanSpace ℝ (Fin 2)) + ·) '' (K₂ : Set _) := by ext x; simp [W₂, K₂]
  have hW₁_irr := hW₁_eq ▸ isIrreducibleAlgebraicSet_translate_submodule 0 K₁
  have hW₂_irr := hW₂_eq ▸ isIrreducibleAlgebraicSet_translate_submodule 0 K₂
  have hX_cl : euclideanZariskiClosure Xset = W₁ ∪ W₂ := by
    have hX_u : Xset = W₁ ∪ W₂ := by ext x; simp [Xset, W₁, W₂, mul_eq_zero]
    rw [hX_u, euclideanZariskiClosure_union, hW₁_irr.2.1, hW₂_irr.2.1]
  have hW₁_comp := isAlgebraicComponent_of_union hX_cl hW₁_irr hW₂_irr fun h ↦ by
    have h2 : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := h (by simp [W₁])
    norm_num at h2
  have hW₂_comp := isAlgebraicComponent_of_union (hX_cl.trans (union_comm W₁ W₂))
    hW₂_irr hW₁_irr fun h ↦ by
      have h1 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := h (by simp [W₂])
      norm_num at h1
  refine ⟨fun hW ↦ ?_, fun h ↦ h.elim (· ▸ hW₁_comp) (· ▸ hW₂_comp)⟩
  exact (hW.2.1.2.2 W₁ W₂ hW₁_irr.2.1 hW₂_irr.2.1 (hX_cl ▸ hW.1)).imp
    (fun h1 ↦ (hW.2.2 W₁ hW₁_irr h1 (hX_cl ▸ subset_union_left)).symm)
    (fun h2 ↦ (hW.2.2 W₂ hW₂_irr h2 (hX_cl ▸ subset_union_right)).symm)

/-- The origin `0` is a multi-component parameter singularity of the coordinate cross
`{x : EuclideanSpace ℝ (Fin 2) | x 0 * x 1 = 0}`. -/
theorem isParameterSingularity_coordinateCross_zero :
    IsParameterSingularity {x : EuclideanSpace ℝ (Fin 2) | x 0 * x 1 = 0} 0 := by
  refine ⟨by simp, Or.inl ⟨{x | x 0 = 0}, {x | x 1 = 0}, fun heq ↦ ?_,
    isAlgebraicComponent_coordinateCross_iff.mpr (Or.inl rfl),
    isAlgebraicComponent_coordinateCross_iff.mpr (Or.inr rfl), by simp, by simp⟩⟩
  have hmem : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := by simp
  rw [heq] at hmem; change (1 : ℝ) = 0 at hmem; norm_num at hmem

private lemma exists_cusp_param {y : EuclideanSpace ℝ (Fin 2)} (hy : y 1 ^ 2 - y 0 ^ 3 = 0) :
    ∃ t : ℝ, (fun i : Fin 2 ↦ (![Polynomial.X ^ 2, Polynomial.X ^ 3] i : Polynomial ℝ).eval t) =
      y.ofLp := by
  by_cases hy0 : y 0 = 0
  · have hy1 : y 1 = 0 := by rw [hy0] at hy; simpa using hy
    exact ⟨0, by ext i; fin_cases i <;> simp [hy0, hy1]⟩
  · refine ⟨y 1 / y 0, ?_⟩
    have hy1_sq : y 1 ^ 2 = y 0 ^ 3 := sub_eq_zero.mp hy
    ext i; fin_cases i
    · change ((Polynomial.X : Polynomial ℝ) ^ 2).eval (y 1 / y 0) = y 0
      rw [Polynomial.eval_pow, Polynomial.eval_X, div_pow, hy1_sq]; field_simp [hy0]
    · change ((Polynomial.X : Polynomial ℝ) ^ 3).eval (y 1 / y 0) = y 1
      rw [Polynomial.eval_pow, Polynomial.eval_X, show (y 1 / y 0) ^ 3 =
        (y 1 / y 0) * (y 1 / y 0) ^ 2 by ring, div_pow, hy1_sq]; field_simp [hy0]

private lemma aeval_cusp_eq_zero_of_mem_vanishingIdeal {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.vanishingIdeal ℝ
      (WithLp.ofLp '' {x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0})) :
    MvPolynomial.aeval (![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial ℝ) p = 0 :=
  polynomial_eq_zero_of_forall_eval_zero fun t ↦ by
    rw [eval_aeval_polynomial]
    have hmem : (![t ^ 2, t ^ 3] : Fin 2 → ℝ) ∈
        WithLp.ofLp '' {x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0} :=
      ⟨WithLp.toLp 2 ![t ^ 2, t ^ 3], by change (t ^ 3) ^ 2 - (t ^ 2) ^ 3 = 0; ring, rfl⟩
    convert MvPolynomial.mem_vanishingIdeal_iff.mp hp _ hmem using 2
    ext i; fin_cases i <;> simp

/-- The cuspidal cubic `{x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0}` is an irreducible
real algebraic set. -/
theorem isIrreducibleAlgebraicSet_cuspidalCubic :
    IsIrreducibleAlgebraicSet {x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0} := by
  let Cset : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ^ 2 - x 0 ^ 3 = 0}
  have hC_alg : IsRealAlgebraicSet Cset := Subset.antisymm (fun x hx ↦ by
    have hvan := mem_euclideanZariskiClosure_iff.mp hx (X 1 ^ 2 - X 0 ^ 3) fun y hy ↦ by
      simpa [Cset, map_sub, map_pow, eval_X] using hy
    simpa [Cset, map_sub, map_pow, eval_X] using hvan) (subset_euclideanZariskiClosure Cset)
  refine isIrreducibleAlgebraicSet_of_poly_connected
    ⟨0, by change (0 : ℝ) ^ 2 - 0 ^ 3 = 0; norm_num⟩ hC_alg fun y₁ hy₁ y₂ hy₂ ↦ ?_
  obtain ⟨t₁, ht₁⟩ := exists_cusp_param hy₁; obtain ⟨t₂, ht₂⟩ := exists_cusp_param hy₂
  refine ⟨![Polynomial.X ^ 2, Polynomial.X ^ 3], t₁, t₂, fun t ↦ ?_, ht₁, ht₂⟩
  change ((![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial ℝ) 1).eval t ^ 2 -
    ((![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial ℝ) 0).eval t ^ 3 = 0
  simp; ring

private lemma coeff_aeval_cusp_single (p : MvPolynomial (Fin 2) ℝ) (n : ℕ) (j : Fin 2)
    (huniq : ∀ m : Fin 2 →₀ ℕ, 2 * m 0 + 3 * m 1 = n ↔ m = Finsupp.single j 1) :
    (MvPolynomial.aeval (![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial ℝ) p).coeff n =
      p.coeff (Finsupp.single j 1) := by
  have hexp : MvPolynomial.aeval (![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial ℝ) p =
      ∑ m ∈ p.support, Polynomial.monomial (2 * m 0 + 3 * m 1) (p.coeff m) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ ↦ by simp), Fin.prod_univ_two]
    change Polynomial.C (p.coeff m) * ((Polynomial.X ^ 2) ^ m 0 * (Polynomial.X ^ 3) ^ m 1) = _
    rw [← pow_mul, ← pow_mul, ← pow_add, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hexp, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, huniq]
  by_cases hmem : Finsupp.single j 1 ∈ p.support
  · rw [Finset.sum_eq_single (Finsupp.single j 1)]
    · simp
    · intro _ _ hm; exact ite_eq_right_iff.mpr fun h ↦ (hm h).elim
    · exact fun h ↦ (h hmem).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
    exact fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ (hmem (h ▸ hm)).elim

/-- At the cusp `0`, the Jacobian rank of `{x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0}`
vanishes. -/
theorem jacobianRank_cuspidalCubic_zero :
    jacobianRank {x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0} 0 = 0 := by
  let Cset : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ^ 2 - x 0 ^ 3 = 0}
  have hbot : jacobianRowSpan Cset 0 = ⊥ := by
    rw [eq_bot_iff, jacobianRowSpan_def, Submodule.span_le]; rintro g ⟨p, hp, rfl⟩
    have hq0 := aeval_cusp_eq_zero_of_mem_vanishingIdeal hp
    change (fun j : Fin 2 ↦ MvPolynomial.aeval (0 : Fin 2 → ℝ) (MvPolynomial.pderiv j p)) = 0
    ext j; rw [MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
      MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv, zero_add]
    fin_cases j <;>
      [have hc := coeff_aeval_cusp_single p 2 0 fun m ↦
        ⟨fun h ↦ Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega, fun h ↦ by subst h; simp⟩;
       have hc := coeff_aeval_cusp_single p 3 1 fun m ↦
        ⟨fun h ↦ Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega, fun h ↦ by subst h; simp⟩]
      <;> (rw [hq0, Polynomial.coeff_zero] at hc; simpa using hc.symm)
  rw [jacobianRank_def, hbot, finrank_bot]

/-- The generic Jacobian rank of `{x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0}` is `1`. -/
theorem genericJacobianRank_cuspidalCubic :
    genericJacobianRank {x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0} = 1 := by
  let Cset : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ^ 2 - x 0 ^ 3 = 0}
  refine le_antisymm (csSup_le ⟨jacobianRank Cset 0, mem_image_of_mem _ (by simp)⟩ ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hy0 : y = 0
    · subst hy0; simp [jacobianRank_cuspidalCubic_zero]
    · obtain ⟨t₀, hyt⟩ := exists_cusp_param hy
      have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ hy0 <| PiLp.ext fun i ↦ by
        have hi := congrFun hyt i; rw [h0] at hi; fin_cases i <;> simpa using hi.symm
      let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := (2 * t₀) • LinearMap.proj 0 + (3 * t₀ ^ 2) • LinearMap.proj 1
      have hsub : jacobianRowSpan Cset y ≤ LinearMap.ker φ := by
        rw [jacobianRowSpan_def, Submodule.span_le]; rintro g ⟨p, hp, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker]
        let a : Fin 2 → Polynomial ℝ := ![Polynomial.X ^ 2, Polynomial.X ^ 3]
        have hder := derivative_aeval_polynomial a p t₀
        rw [aeval_cusp_eq_zero_of_mem_vanishingIdeal hp, Polynomial.derivative_zero,
          Polynomial.eval_zero, Fin.sum_univ_two, hyt] at hder
        have hd0 : (Polynomial.derivative (a 0)).eval t₀ = 2 * t₀ := by
          simp only [a, Matrix.cons_val_zero, Polynomial.derivative_X_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
        have hd1 : (Polynomial.derivative (a 1)).eval t₀ = 3 * t₀ ^ 2 := by
          simp only [a, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.derivative_X_pow,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
        rw [hd0, hd1] at hder; simpa [φ] using hder.symm
      have hne_top : jacobianRowSpan Cset y ≠ ⊤ := fun htop ↦ by
        have h10 : (![1, 0] : Fin 2 → ℝ) ∈ LinearMap.ker φ := hsub (htop.symm ▸ Submodule.mem_top)
        rw [LinearMap.mem_ker] at h10
        exact mul_ne_zero two_ne_zero ht₀_ne (by simpa [φ] using h10)
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt hne_top).trans_eq (Module.finrank_fin_fun ℝ))
  · let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hy₁ : y₁ ∈ Cset := by change (1 : ℝ) ^ 2 - 1 ^ 3 = 0; norm_num
    refine le_trans ?_ (jacobianRank_le_genericJacobianRank hy₁)
    have hp₀ : (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ) ∈
        MvPolynomial.vanishingIdeal ℝ (WithLp.ofLp '' Cset) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨z, hz, rfl⟩; simpa [Cset, map_sub, map_pow, eval_X] using hz
    have hgrad := mem_jacobianRowSpan_of_mem_vanishingIdeal (x := y₁) hp₀
    have hne : (fun j : Fin 2 ↦ MvPolynomial.aeval y₁.ofLp
        (MvPolynomial.pderiv j (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ))) ≠ 0 := fun h0 ↦ by
      have hp1 : MvPolynomial.aeval y₁.ofLp
          (MvPolynomial.pderiv (1 : Fin 2) (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ)) = 2 := by
        simp [y₁, MvPolynomial.pderiv_X]
      exact two_ne_zero (hp1.symm.trans (congrFun h0 1))
    exact Nat.succ_le_of_lt
      (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hgrad⟩, Subtype.coe_ne_coe.mp hne⟩)

/-- The origin `0` is a single-component Jacobian-rank-drop parameter singularity of the cuspidal
cubic `{x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0}`. -/
theorem isParameterSingularity_cuspidalCubic_zero :
    IsParameterSingularity {x : EuclideanSpace ℝ (Fin 2) | x 1 ^ 2 - x 0 ^ 3 = 0} 0 := by
  let Cset : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ^ 2 - x 0 ^ 3 = 0}
  have hC0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Cset := by change (0 : ℝ) ^ 2 - 0 ^ 3 = 0; norm_num
  have hC_irr : IsIrreducibleAlgebraicSet Cset := isIrreducibleAlgebraicSet_cuspidalCubic
  have hC_comp : IsAlgebraicComponent Cset Cset :=
    ⟨by rw [hC_irr.2.1], hC_irr, fun _ _ h1 h2 ↦ Subset.antisymm (by rwa [hC_irr.2.1] at h2) h1⟩
  refine ⟨hC0, Or.inr ⟨Cset, hC_comp, hC0, fun W' hW' _ ↦
    (hW'.2.2 Cset hC_irr (by rw [← hC_irr.2.1]; exact hW'.1) (by rw [hC_irr.2.1])).symm, ?_⟩⟩
  rw [jacobianRank_cuspidalCubic_zero, genericJacobianRank_cuspidalCubic]; exact Nat.zero_lt_one

/-- The non-semialgebraic dyadic sequence `VariationalAnalysis.dyadicZeroSet` in `ℝ` fails to be
Chernoff regular at `0`. -/
theorem not_isChernoffRegularAt_dyadicZeroSet_zero :
    ¬ IsChernoffRegularAt VariationalAnalysis.dyadicZeroSet 0 := by
  intro hreg
  exact VariationalAnalysis.one_notMem_innerTangentCone_dyadicZeroSet_zero
    (hreg.symm ▸ VariationalAnalysis.one_mem_posTangentConeAt_dyadicZeroSet_zero)

end BenchmarkWitnesses

end PaperLib.ProbabilityTheory
