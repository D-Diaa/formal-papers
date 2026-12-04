module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Homotopy
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Homology.Homotopy

/-!
# Singular Barycentric Subdivision and Telescopic Prism Chain Homotopy Bridge

This module bridges affine barycentric subdivision and prism operators
(`TauCeti.AffineChain.subdivision`, `TauCeti.AffineChain.prism`, `TauCeti.AffineChain.prismModel`,
and `TauCeti.BarycentricSubdivision.vertex`) with iterated singular barycentric subdivision and
telescopic chain homotopies (`TauCeti.singularSubdivisionX`, `TauCeti.singularPrismX`, and
`TauCeti.singularSubdivisionHomotopy`).

All results are completely proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and are universe-polymorphic in the convex space, topological space, and preadditive
coefficient category.

## Main Definitions

- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.iteratedAffineSubdiv`: the `m`-fold
  iterated barycentric subdivision operator `S^m` on affine `k`-chains in a real convex space `E`.
- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.iteratedAffinePrism`: the telescopic
  `m`-fold affine prism operator `P^(m) = ∑_{j < m} P ∘ S^j` providing a chain homotopy from `id`
  to `S^m`.
- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.iteratedSingularSubdivisionX`: the
  degree-`n` `m`-fold iterated singular barycentric subdivision endomorphism on singular chains
  with coefficients in an object `R` of a preadditive category with coproducts.
- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.iteratedSingularSubdivisionChainMap`: the
  `m`-fold iterated singular barycentric subdivision chain map.
- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.iteratedSingularSubdivision`: the
  natural endomorphism of the singular chain complex functor given by `m`-fold iterated
  subdivision.
- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.iteratedSingularPrismX`: the telescopic
  `m`-fold singular prism operator `∑_{j < m} S^j ≫ P`.
- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.iteratedSingularSubdivisionHomotopy`: the
  explicit chain homotopy from `𝟙 _` to `iteratedSingularSubdivisionChainMap R X m`.

## Main Theorems

- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.affineChain_iteratedSubdiv_boundary_comm`:
  iterated affine barycentric subdivision commutes with the simplicial boundary operator `∂`.
- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.affinePrism_iteratedSubdiv_chainHomotopy`:
  telescopic prism chain-homotopy identity `∂ (P^(m) c) + P^(m) (∂ c) = c - S^m c`.
- `PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.singularChain_iteratedAffinePrism`:
  push-forward along a singular simplex intertwines `iteratedAffinePrism` with
  `iteratedSingularPrismX`.
- Singular homology identity (`homologyMap_iteratedSingularSubdivisionChainMap`, i.e.
PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop.homologyMap_iteratedSingularSubdivisionChainMap
  ): `m`-fold iterated barycentric subdivision induces the identity on singular homology.

## References

- A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.21 (barycentric subdivision and
  iterated prism chain homotopies).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Convexity Simplicial Equiv Finsupp
open TauCeti TauCeti.AffineChain

universe w v u

namespace PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop

/-! ### 1. Affine Naturality and Iterated Affine Barycentric Subdivision -/

section AffineIteratedSubdiv

variable {E F : Type*}

/-- Linear-map naturality of the affine boundary operator under any function `f : E → F`. -/
@[scoped simp]
theorem map_comp_boundary (f : E → F) (k : ℕ) :
    TauCeti.AffineChain.map f k ∘ₗ TauCeti.AffineChain.boundary E k =
      TauCeti.AffineChain.boundary F k ∘ₗ TauCeti.AffineChain.map f (k + 1) :=
  LinearMap.ext fun c ↦ TauCeti.AffineChain.map_boundary f c

variable (E) in
/-- Elementwise double-boundary vanishing on affine chains: `∂ (∂ c) = 0`. -/
@[scoped simp]
theorem boundary_boundary_apply (k : ℕ) (c : (Fin (k + 3) → E) →₀ ℤ) :
    TauCeti.AffineChain.boundary E k (TauCeti.AffineChain.boundary E (k + 1) c) = 0 := by
  have h := congrArg (fun L ↦ L c) (TauCeti.AffineChain.boundary_boundary (E := E) k)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

variable [ConvexSpace ℝ E] [ConvexSpace ℝ F]

/-- Linear-map naturality of affine barycentric subdivision under an affine map. -/
@[scoped simp]
theorem map_comp_subdivision (f : ConvexSpace.AffineMap ℝ E F) (k : ℕ) :
    TauCeti.AffineChain.map f k ∘ₗ TauCeti.AffineChain.subdivision E k =
      TauCeti.AffineChain.subdivision F k ∘ₗ TauCeti.AffineChain.map f k :=
  LinearMap.ext fun c ↦ TauCeti.AffineChain.map_subdivision f c

/-- Linear-map naturality of the affine prism operator under an affine map. -/
@[scoped simp]
theorem map_comp_prism (f : ConvexSpace.AffineMap ℝ E F) (k : ℕ) :
    TauCeti.AffineChain.map f (k + 1) ∘ₗ TauCeti.AffineChain.prism E k =
      TauCeti.AffineChain.prism F k ∘ₗ TauCeti.AffineChain.map f k :=
  LinearMap.ext fun c ↦ TauCeti.AffineChain.map_prism f c

variable (E) in
/-- Elementwise commutation of affine boundary and single barycentric subdivision. -/
theorem boundary_subdivision_apply (k : ℕ) (c : (Fin (k + 2) → E) →₀ ℤ) :
    TauCeti.AffineChain.boundary E k (TauCeti.AffineChain.subdivision E (k + 1) c) =
      TauCeti.AffineChain.subdivision E k (TauCeti.AffineChain.boundary E k c) := by
  have h := congrArg (fun L ↦ L c) (TauCeti.AffineChain.boundary_subdivision (E := E) k)
  simpa only [LinearMap.comp_apply] using h

variable (E) in
/-- The `m`-fold iterated affine barycentric subdivision operator `S^m` on affine `k`-chains in a
real convex space `E`. -/
def iteratedAffineSubdiv (k m : ℕ) :
    ((Fin (k + 1) → E) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 1) → E) →₀ ℤ) :=
  (TauCeti.AffineChain.subdivision E k) ^ m

variable (E) in
/-- Definitional equation for `iteratedAffineSubdiv`. -/
theorem iteratedAffineSubdiv_def (k m : ℕ) :
    iteratedAffineSubdiv E k m = (TauCeti.AffineChain.subdivision E k) ^ m := by
  rfl

variable (E) in
/-- Zero-fold iterated affine barycentric subdivision is the identity linear map. -/
@[simp]
theorem iteratedAffineSubdiv_zero (k : ℕ) :
    iteratedAffineSubdiv E k 0 = LinearMap.id := by
  simp [iteratedAffineSubdiv, Module.End.one_eq_id]

variable (E) in
/-- One-fold iterated affine barycentric subdivision is `TauCeti.AffineChain.subdivision`. -/
@[simp]
theorem iteratedAffineSubdiv_one (k : ℕ) :
    iteratedAffineSubdiv E k 1 = TauCeti.AffineChain.subdivision E k := by
  simp [iteratedAffineSubdiv]

variable (E) in
/-- Successor recurrence for iterated affine barycentric subdivision. -/
theorem iteratedAffineSubdiv_succ (k m : ℕ) :
    iteratedAffineSubdiv E k (m + 1) =
      iteratedAffineSubdiv E k m ∘ₗ TauCeti.AffineChain.subdivision E k := by
  simp [iteratedAffineSubdiv, pow_succ, Module.End.mul_eq_comp]

variable (E) in
/-- Left-step successor recurrence for iterated affine barycentric subdivision. -/
theorem iteratedAffineSubdiv_succ' (k m : ℕ) :
    iteratedAffineSubdiv E k (m + 1) =
      TauCeti.AffineChain.subdivision E k ∘ₗ iteratedAffineSubdiv E k m := by
  simp [iteratedAffineSubdiv, pow_succ', Module.End.mul_eq_comp]

variable (E) in
/-- Additivity of iteration counts for `iteratedAffineSubdiv`. -/
theorem iteratedAffineSubdiv_add (k m n : ℕ) :
    iteratedAffineSubdiv E k (m + n) =
      iteratedAffineSubdiv E k m ∘ₗ iteratedAffineSubdiv E k n := by
  simp [iteratedAffineSubdiv, pow_add, Module.End.mul_eq_comp]

variable (E) in
/-- Evaluation of `iteratedAffineSubdiv` agrees with functional iteration `^[m]`. -/
theorem iteratedAffineSubdiv_apply_eq_iterate (k m : ℕ) (c : (Fin (k + 1) → E) →₀ ℤ) :
    iteratedAffineSubdiv E k m c = (TauCeti.AffineChain.subdivision E k)^[m] c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedAffineSubdiv_succ', LinearMap.comp_apply, ih, Function.iterate_succ_apply']

variable (E) in
/-- In degree `0`, every iterated affine barycentric subdivision is the identity. -/
@[simp]
theorem iteratedAffineSubdiv_degree_zero (m : ℕ) :
    iteratedAffineSubdiv E 0 m = LinearMap.id := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedAffineSubdiv_succ, ih, TauCeti.AffineChain.subdivision_zero, LinearMap.comp_id]

/-- Naturality of `iteratedAffineSubdiv` under affine maps, elementwise. -/
@[simp]
theorem map_iteratedAffineSubdiv (f : ConvexSpace.AffineMap ℝ E F) {k m : ℕ}
    (c : (Fin (k + 1) → E) →₀ ℤ) :
    TauCeti.AffineChain.map f k (iteratedAffineSubdiv E k m c) =
      iteratedAffineSubdiv F k m (TauCeti.AffineChain.map f k c) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [iteratedAffineSubdiv_succ', LinearMap.comp_apply, TauCeti.AffineChain.map_subdivision,
      ih, iteratedAffineSubdiv_succ', LinearMap.comp_apply]

/-- Linear-map naturality of `iteratedAffineSubdiv` under affine maps. -/
@[simp]
theorem map_comp_iteratedAffineSubdiv (f : ConvexSpace.AffineMap ℝ E F) (k m : ℕ) :
    TauCeti.AffineChain.map f k ∘ₗ iteratedAffineSubdiv E k m =
      iteratedAffineSubdiv F k m ∘ₗ TauCeti.AffineChain.map f k :=
  LinearMap.ext fun c ↦ map_iteratedAffineSubdiv f c

/-- Iterated barycentric subdivision of a single affine simplex in `m + 1` steps expands through
the permutation sum over `TauCeti.BarycentricSubdivision.vertex`. -/
theorem iteratedAffineSubdiv_succ_single {k m : ℕ} (v : Fin (k + 1) → E) (a : ℤ) :
    iteratedAffineSubdiv E k (m + 1) (single v a) =
      ∑ π : Perm (Fin (k + 1)),
        iteratedAffineSubdiv E k m
          (single (StdSimplex.affineMapMk (R := ℝ) v ∘ BarycentricSubdivision.vertex π)
            (a * π.sign)) := by
  rw [iteratedAffineSubdiv_succ, LinearMap.comp_apply, TauCeti.AffineChain.subdivision_single,
    map_sum]

variable (E) in
/-- **Iterated affine barycentric subdivision commutes with the simplicial boundary operator.**
For all degrees `k` and iteration counts `m`, `∂_k ∘ S_{k+1}^m = S_k^m ∘ ∂_k`. -/
theorem affineChain_iteratedSubdiv_boundary_comm (k m : ℕ) :
    TauCeti.AffineChain.boundary E k ∘ₗ iteratedAffineSubdiv E (k + 1) m =
      iteratedAffineSubdiv E k m ∘ₗ TauCeti.AffineChain.boundary E k := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      TauCeti.AffineChain.boundary E k ∘ₗ iteratedAffineSubdiv E (k + 1) (m + 1)
          = (TauCeti.AffineChain.boundary E k ∘ₗ iteratedAffineSubdiv E (k + 1) m) ∘ₗ
              TauCeti.AffineChain.subdivision E (k + 1) := by
            rw [iteratedAffineSubdiv_succ, LinearMap.comp_assoc]
      _ = (iteratedAffineSubdiv E k m ∘ₗ TauCeti.AffineChain.boundary E k) ∘ₗ
            TauCeti.AffineChain.subdivision E (k + 1) := by
          rw [ih]
      _ = iteratedAffineSubdiv E k m ∘ₗ
            (TauCeti.AffineChain.boundary E k ∘ₗ TauCeti.AffineChain.subdivision E (k + 1)) := by
          rw [LinearMap.comp_assoc]
      _ = iteratedAffineSubdiv E k m ∘ₗ
            (TauCeti.AffineChain.subdivision E k ∘ₗ TauCeti.AffineChain.boundary E k) := by
          rw [TauCeti.AffineChain.boundary_subdivision]
      _ = iteratedAffineSubdiv E k (m + 1) ∘ₗ TauCeti.AffineChain.boundary E k := by
          rw [← LinearMap.comp_assoc, ← iteratedAffineSubdiv_succ]

variable (E) in
/-- Elementwise commutation of `boundary` and `iteratedAffineSubdiv`. -/
theorem affineChain_iteratedSubdiv_boundary_comm_apply (k m : ℕ)
    (c : (Fin (k + 2) → E) →₀ ℤ) :
    TauCeti.AffineChain.boundary E k (iteratedAffineSubdiv E (k + 1) m c) =
      iteratedAffineSubdiv E k m (TauCeti.AffineChain.boundary E k c) := by
  have h := congrArg (fun L ↦ L c) (affineChain_iteratedSubdiv_boundary_comm E k m)
  simpa only [LinearMap.comp_apply] using h

variable (E) in
/-- Double boundary vanishes across any number of iterated affine subdivisions. -/
@[simp]
theorem boundary_comp_iteratedAffineSubdiv_comp_boundary (k m : ℕ) :
    TauCeti.AffineChain.boundary E k ∘ₗ iteratedAffineSubdiv E (k + 1) m ∘ₗ
        TauCeti.AffineChain.boundary E (k + 1) = 0 := by
  rw [← LinearMap.comp_assoc, affineChain_iteratedSubdiv_boundary_comm, LinearMap.comp_assoc,
    TauCeti.AffineChain.boundary_boundary, LinearMap.comp_zero]

variable (E) in
/-- Iterated affine barycentric subdivision preserves affine cycles. -/
theorem mem_ker_boundary_iteratedAffineSubdiv (k m : ℕ)
    {c : (Fin (k + 2) → E) →₀ ℤ} (hc : c ∈ LinearMap.ker (TauCeti.AffineChain.boundary E k)) :
    iteratedAffineSubdiv E (k + 1) m c ∈ LinearMap.ker (TauCeti.AffineChain.boundary E k) := by
  rw [LinearMap.mem_ker] at hc ⊢
  rw [affineChain_iteratedSubdiv_boundary_comm_apply, hc, map_zero]

variable (E) in
/-- Iterated affine barycentric subdivision preserves affine boundaries. -/
theorem mem_range_boundary_iteratedAffineSubdiv (k m : ℕ)
    {c : (Fin (k + 1) → E) →₀ ℤ} (hc : c ∈ LinearMap.range (TauCeti.AffineChain.boundary E k)) :
    iteratedAffineSubdiv E k m c ∈ LinearMap.range (TauCeti.AffineChain.boundary E k) := by
  rcases hc with ⟨b, rfl⟩
  exact ⟨iteratedAffineSubdiv E (k + 1) m b,
    affineChain_iteratedSubdiv_boundary_comm_apply E k m b⟩

end AffineIteratedSubdiv

/-! ### 2. Telescopic Iterated Affine Prism Operator and Chain Homotopy -/

section AffineIteratedPrism

variable {E F : Type*} [ConvexSpace ℝ E] [ConvexSpace ℝ F]

variable (E) in
/-- The telescopic `m`-fold affine prism operator `P^(m) = ∑_{j < m} P ∘ S^j`, providing a chain
homotopy from the identity to `m`-fold iterated barycentric subdivision `S^m`. -/
def iteratedAffinePrism (k m : ℕ) :
    ((Fin (k + 1) → E) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 2) → E) →₀ ℤ) :=
  ∑ j ∈ Finset.range m, TauCeti.AffineChain.prism E k ∘ₗ iteratedAffineSubdiv E k j

variable (E) in
/-- Definitional equation for `iteratedAffinePrism`. -/
theorem iteratedAffinePrism_def (k m : ℕ) :
    iteratedAffinePrism E k m =
      ∑ j ∈ Finset.range m, TauCeti.AffineChain.prism E k ∘ₗ iteratedAffineSubdiv E k j := by
  rfl

variable (E) in
/-- Zero-fold iterated affine prism is zero. -/
@[simp]
theorem iteratedAffinePrism_zero (k : ℕ) :
    iteratedAffinePrism E k 0 = 0 := by
  simp [iteratedAffinePrism]

variable (E) in
/-- One-fold iterated affine prism is `TauCeti.AffineChain.prism`. -/
@[simp]
theorem iteratedAffinePrism_one (k : ℕ) :
    iteratedAffinePrism E k 1 = TauCeti.AffineChain.prism E k := by
  simp [iteratedAffinePrism]

variable (E) in
/-- Successor decomposition for `iteratedAffinePrism`. -/
theorem iteratedAffinePrism_succ (k m : ℕ) :
    iteratedAffinePrism E k (m + 1) =
      iteratedAffinePrism E k m + TauCeti.AffineChain.prism E k ∘ₗ iteratedAffineSubdiv E k m := by
  simp [iteratedAffinePrism, Finset.sum_range_succ]

variable (E) in
/-- Additivity decomposition for `iteratedAffinePrism`:
`P^(m + n) = P^(m) + P^(n) ∘ S^m`. -/
theorem iteratedAffinePrism_add (k m n : ℕ) :
    iteratedAffinePrism E k (m + n) =
      iteratedAffinePrism E k m + iteratedAffinePrism E k n ∘ₗ iteratedAffineSubdiv E k m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, iteratedAffinePrism_succ, ih, iteratedAffinePrism_succ,
      LinearMap.add_comp, LinearMap.comp_assoc, ← iteratedAffineSubdiv_add, add_comm n m,
      add_assoc]

variable (E) in
/-- In degree `0`, the iterated affine prism operator vanishes identically. -/
@[simp]
theorem iteratedAffinePrism_degree_zero (m : ℕ) :
    iteratedAffinePrism E 0 m = 0 := by
  simp [iteratedAffinePrism]

variable (E) in
/-- Elementwise evaluation of `iteratedAffinePrism` as a telescopic finite sum. -/
theorem iteratedAffinePrism_apply (k m : ℕ) (c : (Fin (k + 1) → E) →₀ ℤ) :
    iteratedAffinePrism E k m c =
      ∑ j ∈ Finset.range m, TauCeti.AffineChain.prism E k (iteratedAffineSubdiv E k j c) := by
  simp [iteratedAffinePrism, LinearMap.sum_apply]

/-- Naturality of `iteratedAffinePrism` under affine maps, elementwise. -/
@[simp]
theorem map_iteratedAffinePrism (f : ConvexSpace.AffineMap ℝ E F) {k m : ℕ}
    (c : (Fin (k + 1) → E) →₀ ℤ) :
    TauCeti.AffineChain.map f (k + 1) (iteratedAffinePrism E k m c) =
      iteratedAffinePrism F k m (TauCeti.AffineChain.map f k c) := by
  simp only [iteratedAffinePrism_apply, map_sum, TauCeti.AffineChain.map_prism,
    map_iteratedAffineSubdiv]

/-- Linear-map naturality of `iteratedAffinePrism` under affine maps. -/
@[simp]
theorem map_comp_iteratedAffinePrism (f : ConvexSpace.AffineMap ℝ E F) (k m : ℕ) :
    TauCeti.AffineChain.map f (k + 1) ∘ₗ iteratedAffinePrism E k m =
      iteratedAffinePrism F k m ∘ₗ TauCeti.AffineChain.map f k :=
  LinearMap.ext fun c ↦ map_iteratedAffinePrism f c

variable (E) in
/-- **Telescopic prism chain-homotopy formula for `m`-fold iterated affine barycentric
subdivision.** For every degree `k`, iteration count `m`, and affine `(k + 1)`-chain `c`,
`∂_{k+1} (P^(m)_{k+1} c) + P^(m)_k (∂_k c) = c - S_{k+1}^m c`. -/
theorem affinePrism_iteratedSubdiv_chainHomotopy (k m : ℕ) (c : (Fin (k + 2) → E) →₀ ℤ) :
    TauCeti.AffineChain.boundary E (k + 1) (iteratedAffinePrism E (k + 1) m c) +
        iteratedAffinePrism E k m (TauCeti.AffineChain.boundary E k c) =
      c - iteratedAffineSubdiv E (k + 1) m c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedAffinePrism_succ, LinearMap.add_apply, map_add,
      iteratedAffinePrism_succ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← affineChain_iteratedSubdiv_boundary_comm_apply]
    have hstep := TauCeti.AffineChain.boundary_prism_add_prism_boundary (E := E) k
      (iteratedAffineSubdiv E (k + 1) m c)
    rw [iteratedAffineSubdiv_succ', LinearMap.comp_apply]
    have hcalc :
        (TauCeti.AffineChain.boundary E (k + 1) (iteratedAffinePrism E (k + 1) m c) +
            iteratedAffinePrism E k m (TauCeti.AffineChain.boundary E k c)) +
          (TauCeti.AffineChain.boundary E (k + 1)
              (TauCeti.AffineChain.prism E (k + 1) (iteratedAffineSubdiv E (k + 1) m c)) +
            TauCeti.AffineChain.prism E k
              (TauCeti.AffineChain.boundary E k (iteratedAffineSubdiv E (k + 1) m c))) =
          c - TauCeti.AffineChain.subdivision E (k + 1) (iteratedAffineSubdiv E (k + 1) m c) := by
      rw [ih, hstep]
      abel
    rw [← hcalc]
    abel

variable (E) in
/-- Linear-map version of the telescopic affine prism chain-homotopy formula. -/
theorem affinePrism_iteratedSubdiv_chainHomotopy_comp (k m : ℕ) :
    TauCeti.AffineChain.boundary E (k + 1) ∘ₗ iteratedAffinePrism E (k + 1) m +
        iteratedAffinePrism E k m ∘ₗ TauCeti.AffineChain.boundary E k =
      LinearMap.id - iteratedAffineSubdiv E (k + 1) m :=
  LinearMap.ext fun c ↦ affinePrism_iteratedSubdiv_chainHomotopy E k m c

variable (E) in
/-- Every affine cycle is homologous to its `m`-fold barycentric subdivision via the telescopic
affine prism operator. -/
theorem affineCycle_sub_iteratedAffineSubdiv_eq_boundary (k m : ℕ)
    {c : (Fin (k + 2) → E) →₀ ℤ} (hc : TauCeti.AffineChain.boundary E k c = 0) :
    c - iteratedAffineSubdiv E (k + 1) m c =
      TauCeti.AffineChain.boundary E (k + 1) (iteratedAffinePrism E (k + 1) m c) := by
  have h := affinePrism_iteratedSubdiv_chainHomotopy E k m c
  rw [hc, map_zero, add_zero] at h
  exact h.symm

variable (E) in
/-- Difference between `m`-fold and `(m + n)`-fold affine barycentric subdivision via the
telescopic prism operator. -/
theorem iteratedAffineSubdiv_sub_add_eq_chainHomotopy (k m n : ℕ)
    (c : (Fin (k + 2) → E) →₀ ℤ) :
    iteratedAffineSubdiv E (k + 1) m c - iteratedAffineSubdiv E (k + 1) (m + n) c =
      TauCeti.AffineChain.boundary E (k + 1)
          (iteratedAffinePrism E (k + 1) n (iteratedAffineSubdiv E (k + 1) m c)) +
        iteratedAffinePrism E k n
          (TauCeti.AffineChain.boundary E k (iteratedAffineSubdiv E (k + 1) m c)) := by
  have h := affinePrism_iteratedSubdiv_chainHomotopy E k n (iteratedAffineSubdiv E (k + 1) m c)
  rw [← LinearMap.comp_apply (iteratedAffineSubdiv E (k + 1) n), ← iteratedAffineSubdiv_add,
    add_comm n m] at h
  exact h.symm

/-- On the boundary of the standard simplex, the `1`-fold iterated affine prism recovers
`TauCeti.AffineChain.prism_boundary_simplex` in terms of `prismModel`. -/
theorem iteratedAffinePrism_one_boundary_simplex (k : ℕ) :
    iteratedAffinePrism (StdSimplex ℝ (Fin (k + 2))) k 1
        (TauCeti.AffineChain.boundary _ k (TauCeti.AffineChain.simplex (k + 1))) =
      ∑ j : Fin (k + 2),
        ((-1 : ℤ) ^ (j : ℕ)) •
          TauCeti.AffineChain.map (StdSimplex.map j.succAbove) (k + 1)
            (TauCeti.AffineChain.prismModel k) := by
  rw [iteratedAffinePrism_one, TauCeti.AffineChain.prism_boundary_simplex]

end AffineIteratedPrism

/-! ### 3. Iterated Singular Barycentric Subdivision and Telescopic Singular Prism Homotopy -/

section SingularIteratedSubdiv

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

variable (R : C) (X : TopCat.{w})

/-- The `m`-fold iterated singular barycentric subdivision endomorphism in degree `n`. -/
def iteratedSingularSubdivisionX (n : ℕ) (m : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).X n ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n :=
  match m with
  | 0 => 𝟙 _
  | m + 1 => iteratedSingularSubdivisionX n m ≫ TauCeti.singularSubdivisionX R X n

/-- Zero-fold iterated singular subdivision is the identity morphism. -/
@[simp]
theorem iteratedSingularSubdivisionX_zero (n : ℕ) :
    iteratedSingularSubdivisionX R X n 0 = 𝟙 _ := by
  rfl

/-- Successor recurrence for `iteratedSingularSubdivisionX`. -/
theorem iteratedSingularSubdivisionX_succ (n m : ℕ) :
    iteratedSingularSubdivisionX R X n (m + 1) =
      iteratedSingularSubdivisionX R X n m ≫ TauCeti.singularSubdivisionX R X n := by
  rfl

/-- One-fold iterated singular subdivision is `TauCeti.singularSubdivisionX`. -/
@[simp]
theorem iteratedSingularSubdivisionX_one (n : ℕ) :
    iteratedSingularSubdivisionX R X n 1 = TauCeti.singularSubdivisionX R X n := by
  simp [iteratedSingularSubdivisionX_succ]

/-- Left-step successor recurrence for `iteratedSingularSubdivisionX`. -/
theorem iteratedSingularSubdivisionX_succ' (n m : ℕ) :
    iteratedSingularSubdivisionX R X n (m + 1) =
      TauCeti.singularSubdivisionX R X n ≫ iteratedSingularSubdivisionX R X n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedSingularSubdivisionX_succ, ih, Category.assoc,
      ← iteratedSingularSubdivisionX_succ, ih]

/-- Additivity of iteration counts for `iteratedSingularSubdivisionX`. -/
theorem iteratedSingularSubdivisionX_add (n m r : ℕ) :
    iteratedSingularSubdivisionX R X n (m + r) =
      iteratedSingularSubdivisionX R X n m ≫ iteratedSingularSubdivisionX R X n r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, iteratedSingularSubdivisionX_succ, ih, Category.assoc,
      ← iteratedSingularSubdivisionX_succ]

/-- Identification of `iteratedSingularSubdivisionX` with the endomorphism monoid power. -/
theorem iteratedSingularSubdivisionX_eq_endPow (n m : ℕ) :
    iteratedSingularSubdivisionX R X n m =
      ((CategoryTheory.End.of (TauCeti.singularSubdivisionX R X n)) ^ m).asHom := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedSingularSubdivisionX_succ', ih, pow_succ]
    rfl

/-- In degree `0`, every iterated singular barycentric subdivision is the identity. -/
@[simp]
theorem iteratedSingularSubdivisionX_degree_zero (m : ℕ) :
    iteratedSingularSubdivisionX R X 0 m = 𝟙 _ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedSingularSubdivisionX_succ, ih, TauCeti.singularSubdivisionX_zero, Category.comp_id]

/-- Iterated singular subdivision commutes with the singular chain differential. -/
@[reassoc]
theorem iteratedSingularSubdivisionX_comm_d (n m : ℕ) :
    iteratedSingularSubdivisionX R X (n + 1) m ≫
        ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n =
      ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫
        iteratedSingularSubdivisionX R X n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedSingularSubdivisionX_succ, Category.assoc,
      ← TauCeti.singularSubdivisionChainMap_f R X (n + 1),
      (TauCeti.singularSubdivisionChainMap R X).comm (n + 1) n,
      TauCeti.singularSubdivisionChainMap_f, ← Category.assoc, ih, Category.assoc,
      iteratedSingularSubdivisionX_succ]

/-- Naturality of `iteratedSingularSubdivisionX` under continuous maps `f : X ⟶ Y`. -/
@[reassoc]
theorem iteratedSingularSubdivisionX_naturality {Y : TopCat.{w}} (f : X ⟶ Y) (n m : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ iteratedSingularSubdivisionX R Y n m =
      iteratedSingularSubdivisionX R X n m ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnat : (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫
          TauCeti.singularSubdivisionX R Y n =
        TauCeti.singularSubdivisionX R X n ≫
          (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n := by
      refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) fun σ ↦ ?_
      simp [Preadditive.sum_comp, Units.smul_def]
    rw [iteratedSingularSubdivisionX_succ, ← Category.assoc, ih, Category.assoc, hnat,
      ← Category.assoc, ← iteratedSingularSubdivisionX_succ]

/-- Pushing an affine chain forward along a singular simplex intertwines `iteratedAffineSubdiv`
with `iteratedSingularSubdivisionX`. -/
theorem singularChain_iteratedAffineSubdiv {d k m : ℕ}
    (σ : C(StdSimplex ℝ (Fin (d + 1)), X))
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (d + 1))) →₀ ℤ) :
    TauCeti.AffineChain.singularChain R σ k (iteratedAffineSubdiv _ k m c) =
      TauCeti.AffineChain.singularChain R σ k c ≫ iteratedSingularSubdivisionX R X k m := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [iteratedAffineSubdiv_succ', LinearMap.comp_apply,
      TauCeti.AffineChain.singularChain_subdivision, ih, Category.assoc,
      ← iteratedSingularSubdivisionX_succ]

/-- The `m`-fold iterated singular barycentric subdivision chain map on `X`. -/
def iteratedSingularSubdivisionChainMap (m : ℕ) :
    (TopCat.toSSet.obj X).chainComplex R ⟶ (TopCat.toSSet.obj X).chainComplex R where
  f n := iteratedSingularSubdivisionX R X n m
  comm' i j h := by
    have hij : j + 1 = i := h
    subst hij
    exact iteratedSingularSubdivisionX_comm_d R X j m

/-- Component evaluation of `iteratedSingularSubdivisionChainMap`. -/
@[simp]
theorem iteratedSingularSubdivisionChainMap_f (m n : ℕ) :
    (iteratedSingularSubdivisionChainMap R X m).f n = iteratedSingularSubdivisionX R X n m := by
  rfl

/-- Zero-fold iterated singular subdivision chain map is the identity. -/
@[simp]
theorem iteratedSingularSubdivisionChainMap_zero :
    iteratedSingularSubdivisionChainMap R X 0 = 𝟙 _ := by
  ext n
  simp

/-- One-fold iterated singular subdivision chain map is `TauCeti.singularSubdivisionChainMap`. -/
@[simp]
theorem iteratedSingularSubdivisionChainMap_one :
    iteratedSingularSubdivisionChainMap R X 1 = TauCeti.singularSubdivisionChainMap R X := by
  ext n
  simp

/-- Successor recurrence for `iteratedSingularSubdivisionChainMap`. -/
theorem iteratedSingularSubdivisionChainMap_succ (m : ℕ) :
    iteratedSingularSubdivisionChainMap R X (m + 1) =
      iteratedSingularSubdivisionChainMap R X m ≫ TauCeti.singularSubdivisionChainMap R X := by
  ext n
  simp [iteratedSingularSubdivisionX_succ]

/-- Additivity of iteration counts for `iteratedSingularSubdivisionChainMap`. -/
theorem iteratedSingularSubdivisionChainMap_add (m r : ℕ) :
    iteratedSingularSubdivisionChainMap R X (m + r) =
      iteratedSingularSubdivisionChainMap R X m ≫ iteratedSingularSubdivisionChainMap R X r := by
  ext n
  simp [iteratedSingularSubdivisionX_add]

/-- The natural transformation of the singular chain complex functor given by `m`-fold iterated
barycentric subdivision. -/
def iteratedSingularSubdivision (m : ℕ) :
    (singularChainComplexFunctor C).obj R ⟶ (singularChainComplexFunctor C).obj R where
  app X := iteratedSingularSubdivisionChainMap R X m
  naturality _ _ f := by
    ext n : 1
    simpa [singularChainComplexFunctor] using
      iteratedSingularSubdivisionX_naturality R _ f n m

/-- Component evaluation of `iteratedSingularSubdivision`. -/
@[simp]
theorem iteratedSingularSubdivision_app (m : ℕ) (X : TopCat.{w}) :
    (iteratedSingularSubdivision R m).app X = iteratedSingularSubdivisionChainMap R X m := by
  rfl

/-- The telescopic `m`-fold singular prism operator `∑_{j < m} S_n^j ≫ P_n`. -/
def iteratedSingularPrismX (n m : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex R).X (n + 1) :=
  ∑ j ∈ Finset.range m, iteratedSingularSubdivisionX R X n j ≫ TauCeti.singularPrismX R X n

/-- Definitional equation for `iteratedSingularPrismX`. -/
theorem iteratedSingularPrismX_def (n m : ℕ) :
    iteratedSingularPrismX R X n m =
      ∑ j ∈ Finset.range m,
        iteratedSingularSubdivisionX R X n j ≫ TauCeti.singularPrismX R X n := by
  rfl

/-- Zero-fold iterated singular prism is zero. -/
@[simp]
theorem iteratedSingularPrismX_zero (n : ℕ) :
    iteratedSingularPrismX R X n 0 = 0 := by
  simp [iteratedSingularPrismX]

/-- One-fold iterated singular prism is `TauCeti.singularPrismX`. -/
@[simp]
theorem iteratedSingularPrismX_one (n : ℕ) :
    iteratedSingularPrismX R X n 1 = TauCeti.singularPrismX R X n := by
  simp [iteratedSingularPrismX]

/-- Successor recurrence for `iteratedSingularPrismX`. -/
theorem iteratedSingularPrismX_succ (n m : ℕ) :
    iteratedSingularPrismX R X n (m + 1) =
      iteratedSingularPrismX R X n m +
        iteratedSingularSubdivisionX R X n m ≫ TauCeti.singularPrismX R X n := by
  simp [iteratedSingularPrismX, Finset.sum_range_succ]

/-- In degree `0`, the iterated singular prism vanishes identically. -/
@[simp]
theorem iteratedSingularPrismX_degree_zero (m : ℕ) :
    iteratedSingularPrismX R X 0 m = 0 := by
  simp [iteratedSingularPrismX]

/-- Naturality of `iteratedSingularPrismX` under continuous maps `f : X ⟶ Y`. -/
@[reassoc]
theorem iteratedSingularPrismX_naturality {Y : TopCat.{w}} (f : X ⟶ Y) (n m : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ iteratedSingularPrismX R Y n m =
      iteratedSingularPrismX R X n m ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f) R).f (n + 1) := by
  simp only [iteratedSingularPrismX, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedSingularSubdivisionX_naturality_assoc, TauCeti.singularPrismX_naturality,
    Category.assoc]

/-- Pushing an affine chain forward along a singular simplex intertwines the single affine prism
with `TauCeti.singularPrismX`. -/
theorem singularChain_prism {d k : ℕ}
    (σ : C(StdSimplex ℝ (Fin (d + 1)), X))
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (d + 1))) →₀ ℤ) :
    TauCeti.AffineChain.singularChain R σ (k + 1) (TauCeti.AffineChain.prism _ k c) =
      TauCeti.AffineChain.singularChain R σ k c ≫ TauCeti.singularPrismX R X k := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [map_add, Preadditive.add_comp, h₁, h₂]
  | single v a =>
    rw [TauCeti.AffineChain.prism_single, map_zsmul, TauCeti.AffineChain.singularChain_single,
      Preadditive.zsmul_comp, TauCeti.ιChainComplex_singularPrismX]
    congr 1
    rw [(X.toSSetObjEquiv (Opposite.op ⦋k⦌)).apply_symm_apply]
    induction (TauCeti.AffineChain.prismModel k) using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | single w b =>
      rw [TauCeti.AffineChain.map_single, TauCeti.AffineChain.singularChain_single,
        TauCeti.AffineChain.singularChain_single]
      congr 1
      apply congrArg ((TopCat.toSSet.obj X).ιChainComplex (R := R))
      apply congrArg (X.toSSetObjEquiv (Opposite.op ⦋k + 1⦌)).symm
      ext t
      simp only [ContinuousMap.comp_apply, StdSimplex.continuousAffineMapMk_apply]
      exact congrArg σ (congrArg (fun g ↦ g t)
        (StdSimplex.comp_affineMapMk (R := ℝ) (StdSimplex.affineMapMk (R := ℝ) v) w)).symm

/-- Pushing an affine chain forward along a singular simplex intertwines `iteratedAffinePrism`
with `iteratedSingularPrismX`. -/
theorem singularChain_iteratedAffinePrism {d k m : ℕ}
    (σ : C(StdSimplex ℝ (Fin (d + 1)), X))
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (d + 1))) →₀ ℤ) :
    TauCeti.AffineChain.singularChain R σ (k + 1) (iteratedAffinePrism _ k m c) =
      TauCeti.AffineChain.singularChain R σ k c ≫ iteratedSingularPrismX R X k m := by
  rw [iteratedAffinePrism_apply, map_sum, iteratedSingularPrismX, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [singularChain_prism, singularChain_iteratedAffineSubdiv, Category.assoc]

/-- **Telescopic chain-homotopy identity for `m`-fold iterated singular barycentric subdivision**
in positive degrees: `d ≫ P^(m) + P^(m) ≫ d = 𝟙 - S^m`. -/
theorem iteratedSingularPrismX_boundary_add_boundary_iteratedSingularPrismX (n m : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫ iteratedSingularPrismX R X n m +
        iteratedSingularPrismX R X (n + 1) m ≫
          ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) =
      𝟙 _ - iteratedSingularSubdivisionX R X (n + 1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedSingularPrismX_succ, iteratedSingularPrismX_succ, Preadditive.comp_add,
      Preadditive.add_comp, iteratedSingularSubdivisionX_succ]
    have hstep :
        ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫
            iteratedSingularSubdivisionX R X n m ≫ TauCeti.singularPrismX R X n +
          (iteratedSingularSubdivisionX R X (n + 1) m ≫ TauCeti.singularPrismX R X (n + 1)) ≫
            ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) =
          iteratedSingularSubdivisionX R X (n + 1) m -
            iteratedSingularSubdivisionX R X (n + 1) m ≫
              TauCeti.singularSubdivisionX R X (n + 1) := by
      rw [← Category.assoc, ← iteratedSingularSubdivisionX_comm_d, Category.assoc, Category.assoc,
        ← Preadditive.comp_add, TauCeti.singularPrismX_boundary_add_boundary_singularPrismX,
        Preadditive.comp_sub, Category.comp_id]
    have hsum :
        (((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫ iteratedSingularPrismX R X n m +
          iteratedSingularPrismX R X (n + 1) m ≫
            ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1)) +
        (((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫
            iteratedSingularSubdivisionX R X n m ≫ TauCeti.singularPrismX R X n +
          (iteratedSingularSubdivisionX R X (n + 1) m ≫ TauCeti.singularPrismX R X (n + 1)) ≫
            ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1)) =
          𝟙 _ - iteratedSingularSubdivisionX R X (n + 1) m ≫
            TauCeti.singularSubdivisionX R X (n + 1) := by
      rw [ih, hstep]
      abel
    rw [← hsum]
    abel

/-- **Explicit chain homotopy from the identity to `m`-fold iterated singular barycentric
subdivision**, built from the telescopic singular prism operator `iteratedSingularPrismX`. -/
def iteratedSingularSubdivisionHomotopy (m : ℕ) :
    Homotopy (𝟙 _) (iteratedSingularSubdivisionChainMap R X m) :=
  Homotopy.equivSubZero.symm <|
    Homotopy.mkChainComplex _ (fun n ↦ iteratedSingularPrismX R X n m)
      (by simp)
      (fun n ↦ by
        simp [iteratedSingularPrismX_boundary_add_boundary_iteratedSingularPrismX])

/-- The `(n, n + 1)`-component of `iteratedSingularSubdivisionHomotopy` is
`iteratedSingularPrismX R X n m`. -/
@[simp]
theorem iteratedSingularSubdivisionHomotopy_hom (m n : ℕ) :
    (iteratedSingularSubdivisionHomotopy R X m).hom n (n + 1) =
      iteratedSingularPrismX R X n m :=
  Homotopy.mkChainComplex_hom_succ _ _ _ _ n

/-- **`m`-fold iterated singular barycentric subdivision induces the identity on singular
homology.** -/
@[simp]
theorem homologyMap_iteratedSingularSubdivisionChainMap [CategoryWithHomology C] (n m : ℕ) :
    HomologicalComplex.homologyMap (iteratedSingularSubdivisionChainMap R X m) n = 𝟙 _ := by
  rw [← (iteratedSingularSubdivisionHomotopy R X m).homologyMap_eq n,
    HomologicalComplex.homologyMap_id]

/-- Bidirectional transport of chain homotopies across `m`-fold iterated barycentric subdivision:
a chain map `f` is homotopic to `g` iff `f ≫ S^m` is homotopic to `g`. -/
theorem nonempty_homotopy_comp_iteratedSingularSubdivision_iff
    {K : ChainComplex C ℕ} (f g : K ⟶ (TopCat.toSSet.obj X).chainComplex R) (m : ℕ) :
    Nonempty (Homotopy (f ≫ iteratedSingularSubdivisionChainMap R X m) g) ↔
      Nonempty (Homotopy f g) := by
  constructor
  · rintro ⟨H⟩
    have hcomp : Homotopy f (f ≫ iteratedSingularSubdivisionChainMap R X m) := by
      simpa only [Category.comp_id] using
        Homotopy.compLeft (iteratedSingularSubdivisionHomotopy R X m) f
    exact ⟨hcomp.trans H⟩
  · rintro ⟨H⟩
    have hcomp : Homotopy (f ≫ iteratedSingularSubdivisionChainMap R X m) f := by
      simpa only [Category.comp_id] using
        Homotopy.compLeft (iteratedSingularSubdivisionHomotopy R X m).symm f
    exact ⟨hcomp.trans H⟩

end SingularIteratedSubdiv

/-! ### 4. Concrete Low-Dimensional Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuous witness on the standard `1`-simplex `Δ¹`: `simplex 1` has nonzero
boundary, `iteratedAffineSubdiv` commutes with `boundary`, and `iteratedAffinePrism` satisfies the
telescopic chain-homotopy identity for every iteration count `m`. -/
private theorem stdSimplex_one_iteratedSubdiv_witness (m : ℕ) :
    TauCeti.AffineChain.simplex 1 ≠ 0 ∧
      TauCeti.AffineChain.boundary (StdSimplex ℝ (Fin 2)) 0 (TauCeti.AffineChain.simplex 1) ≠ 0 ∧
      TauCeti.AffineChain.boundary (StdSimplex ℝ (Fin 2)) 1
          (iteratedAffinePrism (StdSimplex ℝ (Fin 2)) 1 m (TauCeti.AffineChain.simplex 1)) +
        iteratedAffinePrism (StdSimplex ℝ (Fin 2)) 0 m
          (TauCeti.AffineChain.boundary (StdSimplex ℝ (Fin 2)) 0 (TauCeti.AffineChain.simplex 1)) =
        TauCeti.AffineChain.simplex 1 -
          iteratedAffineSubdiv (StdSimplex ℝ (Fin 2)) 1 m (TauCeti.AffineChain.simplex 1) := by
  refine ⟨?_, ?_, affinePrism_iteratedSubdiv_chainHomotopy _ 0 m (TauCeti.AffineChain.simplex 1)⟩
  · intro h
    have h1 := DFunLike.congr_fun h StdSimplex.single
    rw [TauCeti.AffineChain.simplex_def, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
    exact one_ne_zero h1
  · intro h
    let v₀ : Fin 1 → StdSimplex ℝ (Fin 2) :=
      (StdSimplex.single : Fin 2 → StdSimplex ℝ (Fin 2)) ∘ (0 : Fin 2).succAbove
    have hne : v₀ ≠ (StdSimplex.single : Fin 2 → StdSimplex ℝ (Fin 2)) ∘ (1 : Fin 2).succAbove := by
      intro heq
      have h0 := congrArg (fun f ↦ (f 0 : StdSimplex ℝ (Fin 2)).1 1) heq
      simp [v₀, StdSimplex.single] at h0
    have heval := DFunLike.congr_fun h v₀
    rw [TauCeti.AffineChain.simplex_def, TauCeti.AffineChain.boundary_single, Fin.sum_univ_two,
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
      Finsupp.zero_apply] at heval
    norm_num at heval

/-- Concrete degree-`0` witness: on the standard `0`-simplex `Δ⁰`, `m`-fold iterated barycentric
subdivision fixes `simplex 0` and the `m`-fold iterated prism vanishes. -/
private theorem stdSimplex_zero_iteratedSubdiv_witness (m : ℕ) :
    iteratedAffineSubdiv (StdSimplex ℝ (Fin 1)) 0 m (TauCeti.AffineChain.simplex 0) =
        TauCeti.AffineChain.simplex 0 ∧
      iteratedAffinePrism (StdSimplex ℝ (Fin 1)) 0 m (TauCeti.AffineChain.simplex 0) = 0 := by
  simp

end Witnesses

end PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop
