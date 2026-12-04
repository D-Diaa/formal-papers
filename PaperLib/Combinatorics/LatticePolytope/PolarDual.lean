module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polar Duality, Reflexivity, and Unimodular Linear Transport for Lattice Polytopes

This module develops Batyrev polar duality, integral and reflexive lattice polytopes,
zero-dimensional singleton polytopes, and unimodular linear equivalence transport for subsets
$P \subseteq \mathbb{R}^\iota$ under standard Lean axioms:

1. **Polar Duality, Integral Polytopes, and Reflexivity**: the lower polar
   $P^\circ = \{y \in \mathbb{R}^\iota \mid \forall x \in P,\; -1 \le \sum_i x_i y_i\}$,
   bridges to `AlgebraicGeometry.batyrevPolar`, `AlgebraicGeometry.IsLatticePolytope`, and
   `AlgebraicGeometry.IsReflexivePolytope`, bipolarity, involutivity, and interior uniqueness.
2. **Singleton $\{0\}$ API**: integrality, empty-ambient reflexivity, affine dimension $0$,
   constant Ehrhart count $1$, rationality, and $h^*(\{0\}; X) = 1$.
3. **Unimodular Linear Equivalence Transport**: `LatticePolytope.IsUnimodularLinearEquiv`,
   coordinate dual transpose `LatticePolytope.coordDualEquiv`,
   $(L(P))^\circ = (L^*)^{-1}(P^\circ)$, and invariance of integrality, reflexivity, Ehrhart
   counts, rationality, and $h^*$-polynomials.
4. **Witnesses**: `LatticePolytope.symmUnitInterval` ($[-1, 1]$, reflexive) and
   `LatticePolytope.asymInterval` ($[-1, 2]$, integral with $0$ in its interior, non-reflexive).

## Main declarations

- `LatticePolytope.polarDual`, `LatticePolytope.IsIntegralPolytope`,
  `LatticePolytope.IsReflexive`, `LatticePolytope.toEuclideanSet`,
  `LatticePolytope.ofEuclideanSet`.
- `LatticePolytope.polarDual_polarDual_of_isClosed_of_convex`,
  `LatticePolytope.IsReflexive.polarDual`, `LatticePolytope.IsReflexive.intCast_mem_interior_iff`.
- `LatticePolytope.isIntegralPolytope_singleton_zero`,
  `LatticePolytope.isReflexive_singleton_zero_of_isEmpty`,
  `LatticePolytope.hasEhrhartRationalSeries_singleton_zero`,
  `LatticePolytope.hStarPoly_singleton_zero`.
- `LatticePolytope.IsUnimodularLinearEquiv`, `LatticePolytope.coordDualEquiv`,
  `LatticePolytope.polarDual_image_linearEquiv`,
  `LatticePolytope.IsUnimodularLinearEquiv.isReflexive_image`,
  `LatticePolytope.IsUnimodularLinearEquiv.hStarPoly_image`.
- `LatticePolytope.symmUnitInterval`, `LatticePolytope.asymInterval`.
-/

public section

open scoped Pointwise Polynomial

namespace LatticePolytope

/-! ### Polar duality, integral polytopes, reflexivity, and Euclidean bridges -/

section PolarAndBridges

/-- The Batyrev one-sided lower polar
$P^\circ = \{y \in \mathbb{R}^\iota \mid \forall x \in P,\; -1 \le \sum_i x_i y_i\}$. -/
def polarDual {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y : ι → ℝ | ∀ x ∈ P, -1 ≤ ∑ i : ι, x i * y i}

theorem polarDual_def {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    polarDual P = {y : ι → ℝ | ∀ x ∈ P, -1 ≤ ∑ i : ι, x i * y i} := by rfl

@[simp, grind =] lemma mem_polarDual_iff {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    {y : ι → ℝ} : y ∈ polarDual P ↔ ∀ x ∈ P, -1 ≤ ∑ i : ι, x i * y i := Iff.rfl

theorem zero_mem_polarDual {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    (0 : ι → ℝ) ∈ polarDual P := fun _ _ ↦ by simp

theorem convex_polarDual {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : Convex ℝ (polarDual P) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  have h1 := mul_le_mul_of_nonneg_left (hy₁ x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hy₂ x hx) hb
  have hsum : ∑ i : ι, x i * (a • y₁ + b • y₂) i =
      a * ∑ i : ι, x i * y₁ i + b * ∑ i : ι, x i * y₂ i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; nlinarith

theorem polarDual_antitone {ι : Type*} [Fintype ι] :
    Antitone (polarDual (ι := ι)) := fun _ _ hPQ _ hy x hx ↦ hy x (hPQ hx)

@[simp, grind =] theorem polarDual_convexHull {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    polarDual (convexHull ℝ P) = polarDual P := by
  refine Set.Subset.antisymm (polarDual_antitone (subset_convexHull ℝ P)) fun y hy ↦ ?_
  have hsub : convexHull ℝ P ⊆ {x : ι → ℝ | -1 ≤ ∑ i : ι, x i * y i} :=
    convexHull_min (fun x hx ↦ hy x hx) fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      have h1 := mul_le_mul_of_nonneg_left hx₁ ha
      have h2 := mul_le_mul_of_nonneg_left hx₂ hb
      have hsum : ∑ i : ι, (a • x₁ + b • x₂) i * y i =
          a * ∑ i : ι, x₁ i * y i + b * ∑ i : ι, x₂ i * y i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; nlinarith
  exact fun x hx ↦ hsub hx

@[simp, grind =] theorem polarDual_insert_zero {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    polarDual (insert (0 : ι → ℝ) P) = polarDual P := by ext y; simp

theorem polarDual_reindexPolytope {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (P : Set (ι → ℝ)) : polarDual (reindexPolytope e P) = reindexPolytope e (polarDual P) := by
  ext y; simp only [mem_polarDual_iff, mem_reindexPolytope]
  refine ⟨fun hy x hx ↦ ?_, fun hy z hz ↦ ?_⟩
  · have h := hy (x ∘ e.symm) (by simpa [Function.comp_def] using hx)
    rw [← e.symm.sum_comp (fun j ↦ x j * (y ∘ e) j)]; simpa [Function.comp_def] using h
  · have h := hy (z ∘ e) hz; rw [← e.sum_comp (fun j ↦ z j * y j)]; exact h

/-- Predicate stating that $P \subseteq \mathbb{R}^\iota$ is the convex hull of finitely many
integer lattice points. -/
def IsIntegralPolytope {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∃ S : Finset (ι → ℤ), P = convexHull ℝ (intCast '' (S : Set (ι → ℤ)))

theorem isIntegralPolytope_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsIntegralPolytope P ↔
      ∃ S : Finset (ι → ℤ), P = convexHull ℝ (intCast '' (S : Set (ι → ℤ))) := Iff.rfl

@[simp, grind =] theorem isIntegralPolytope_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsIntegralPolytope P ↔
      ∃ S : Finset (ι → ℤ), P = convexHull ℝ (intCast '' (S : Set (ι → ℤ))) := Iff.rfl

theorem IsIntegralPolytope.convex {ι : Type*} {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P) :
    Convex ℝ P := by obtain ⟨S, rfl⟩ := hP; exact convex_convexHull ℝ _

theorem IsIntegralPolytope.isCompact {ι : Type*} {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) : IsCompact P := by
  obtain ⟨S, rfl⟩ := hP; exact (S.finite_toSet.image intCast).isCompact_convexHull ℝ

theorem IsIntegralPolytope.isClosed {ι : Type*} {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) : IsClosed P := hP.isCompact.isClosed

theorem IsIntegralPolytope.isBounded {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) : Bornology.IsBounded P := by
  have := Fintype.ofFinite ι; exact hP.isCompact.isBounded

/-- Reflexivity predicate: $P$ is an integral polytope with $0 \in \mathrm{int}(P)$ whose polar
dual $P^\circ$ is also an integral polytope. -/
def IsReflexive {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : Prop :=
  IsIntegralPolytope P ∧ (0 : ι → ℝ) ∈ interior P ∧ IsIntegralPolytope (polarDual P)

theorem isReflexive_def {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    IsReflexive P ↔
      IsIntegralPolytope P ∧ (0 : ι → ℝ) ∈ interior P ∧ IsIntegralPolytope (polarDual P) :=
  Iff.rfl

@[simp, grind =] theorem isReflexive_iff {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} :
    IsReflexive P ↔
      IsIntegralPolytope P ∧ (0 : ι → ℝ) ∈ interior P ∧ IsIntegralPolytope (polarDual P) :=
  Iff.rfl

theorem IsReflexive.isIntegralPolytope {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsReflexive P) : IsIntegralPolytope P := hP.1

theorem IsReflexive.zero_mem_interior {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsReflexive P) : (0 : ι → ℝ) ∈ interior P := hP.2.1

theorem IsReflexive.zero_mem {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsReflexive P) : (0 : ι → ℝ) ∈ P := interior_subset hP.2.1

theorem IsReflexive.isIntegralPolytope_polarDual {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsReflexive P) : IsIntegralPolytope (polarDual P) := hP.2.2

/-- Transport $P \subseteq (\mathrm{Fin}\,n \to \mathbb{R})$ to
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
def toEuclideanSet {n : ℕ} (P : Set (Fin n → ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm '' P

theorem toEuclideanSet_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    toEuclideanSet P = (WithLp.equiv 2 (Fin n → ℝ)).symm '' P := by rfl

/-- Transport $P \subseteq \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ to
$(\mathrm{Fin}\,n \to \mathbb{R})$. -/
def ofEuclideanSet {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Set (Fin n → ℝ) :=
  (WithLp.equiv 2 (Fin n → ℝ)) '' P

theorem ofEuclideanSet_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) :
    ofEuclideanSet P = (WithLp.equiv 2 (Fin n → ℝ)) '' P := by rfl

private def euclideanHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toEquiv := (WithLp.equiv 2 (Fin n → ℝ)).symm
  continuous_toFun := PiLp.continuous_toLp 2 _
  continuous_invFun := PiLp.continuous_ofLp 2 _

private def reindexHomeomorph {ι κ : Type*} (e : ι ≃ κ) : (ι → ℝ) ≃ₜ (κ → ℝ) where
  toEquiv := Equiv.arrowCongr e (Equiv.refl ℝ)
  continuous_toFun := continuous_pi fun k ↦ continuous_apply (e.symm k)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (e i)

private lemma reindexPolytope_eq_image_homeomorph {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    reindexPolytope e P = reindexHomeomorph e '' P := by
  ext y; exact ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun _ ↦ by simp [reindexHomeomorph]⟩,
    fun ⟨_, hx, hk⟩ ↦ hk ▸ by
      simpa [mem_reindexPolytope, reindexHomeomorph, Function.comp_def] using hx⟩

private lemma reindexPolytope_eq_image_affineEquiv {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    reindexPolytope e P = (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv '' P := by
  ext y; exact ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun _ ↦ by simp⟩,
    fun ⟨_, hx, hk⟩ ↦ hk ▸ by simpa [mem_reindexPolytope, Function.comp_def] using hx⟩

@[simp] lemma ofEuclideanSet_toEuclideanSet {n : ℕ} (P : Set (Fin n → ℝ)) :
    ofEuclideanSet (toEuclideanSet P) = P := (WithLp.equiv 2 (Fin n → ℝ)).image_symm_image P

@[simp] lemma toEuclideanSet_ofEuclideanSet {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) :
    toEuclideanSet (ofEuclideanSet P) = P := (WithLp.equiv 2 (Fin n → ℝ)).symm_image_image P

theorem isIntegralPolytope_reindexPolytope {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) : IsIntegralPolytope (reindexPolytope e P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  let leq : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  refine ⟨S.image (fun z ↦ z ∘ e.symm), ?_⟩
  rw [reindexPolytope_eq_image_affineEquiv]
  change leq.toLinearMap '' convexHull ℝ (intCast '' (S : Set (ι → ℤ))) = _
  rw [leq.toLinearMap.image_convexHull]; congr 1; ext y
  simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩⟩ <;>
    (rw [← h]; ext k; simp [leq])

/-- Exact bridge identifying `LatticePolytope.polarDual` with `AlgebraicGeometry.batyrevPolar`. -/
theorem toEuclideanSet_polarDual {n : ℕ} (P : Set (Fin n → ℝ)) :
    toEuclideanSet (polarDual P) = AlgebraicGeometry.batyrevPolar (toEuclideanSet P) := by
  ext y; simp only [toEuclideanSet_def, mem_polarDual_iff,
    AlgebraicGeometry.mem_batyrevPolar_iff, Set.mem_image]
  refine ⟨?_, fun hy ↦ ⟨WithLp.equiv 2 (Fin n → ℝ) y, fun x₀ hx ↦ ?_,
    (WithLp.equiv 2 (Fin n → ℝ)).symm_apply_apply y⟩⟩
  · rintro ⟨y₀, hy, rfl⟩ _ ⟨x₀, hx, rfl⟩
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hy x₀ hx
  · have h := hy ((WithLp.equiv 2 (Fin n → ℝ)).symm x₀) ⟨x₀, hx, rfl⟩
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- Exact bridge identifying `AlgebraicGeometry.batyrevPolar` with `LatticePolytope.polarDual`. -/
theorem ofEuclideanSet_batyrevPolar {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) :
    ofEuclideanSet (AlgebraicGeometry.batyrevPolar P) = polarDual (ofEuclideanSet P) := by
  have h := toEuclideanSet_polarDual (ofEuclideanSet P)
  rw [toEuclideanSet_ofEuclideanSet] at h; rw [← h, ofEuclideanSet_toEuclideanSet]

/-- Exact bridge identifying `LatticePolytope.IsIntegralPolytope` with
`AlgebraicGeometry.IsLatticePolytope`. -/
theorem isIntegralPolytope_iff_isLatticePolytope {n : ℕ} (P : Set (Fin n → ℝ)) :
    IsIntegralPolytope P ↔ AlgebraicGeometry.IsLatticePolytope (toEuclideanSet P) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have himg : ∀ S : Finset (Fin n → ℤ),
      toEuclideanSet (convexHull ℝ (intCast '' (S : Set (Fin n → ℤ)))) =
        AlgebraicGeometry.latticePolytope S := fun S ↦ by
    change e.symm.toLinearMap '' convexHull ℝ (intCast '' (S : Set (Fin n → ℤ))) = _
    rw [e.symm.toLinearMap.image_convexHull, ← Set.image_comp,
      AlgebraicGeometry.latticePolytope_def]
    congr 2
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, hS ▸ himg S⟩, fun ⟨S, hS⟩ ↦ ⟨S, ?_⟩⟩
  rw [← ofEuclideanSet_toEuclideanSet P, hS, ← himg S, ofEuclideanSet_toEuclideanSet]

/-- Exact bridge identifying `LatticePolytope.IsReflexive` with
`AlgebraicGeometry.IsReflexivePolytope`. -/
theorem isReflexive_iff_isReflexivePolytope {n : ℕ} (P : Set (Fin n → ℝ)) :
    IsReflexive P ↔ AlgebraicGeometry.IsReflexivePolytope (toEuclideanSet P) := by
  have hint : ((0 : EuclideanSpace ℝ (Fin n)) ∈ interior (toEuclideanSet P)) ↔
      (0 : Fin n → ℝ) ∈ interior P := by
    rw [show (0 : EuclideanSpace ℝ (Fin n)) = euclideanHomeomorph n 0 from rfl,
      show toEuclideanSet P = euclideanHomeomorph n '' P from rfl,
      ← (euclideanHomeomorph n).image_interior P, (euclideanHomeomorph n).injective.mem_set_image]
  rw [isReflexive_iff, AlgebraicGeometry.isReflexivePolytope_iff,
    isIntegralPolytope_iff_isLatticePolytope P, hint,
    isIntegralPolytope_iff_isLatticePolytope (polarDual P), toEuclideanSet_polarDual]

/-- Exact bridge identifying `LatticePolytope.ehrCount P q` with the Euclidean lattice count. -/
theorem ehrCount_toEuclideanSet {n : ℕ} (P : Set (Fin n → ℝ)) (q : ℕ) :
    ehrCount P q =
      Set.ncard {z : Fin n → ℤ | AlgebraicGeometry.intToEuclidean n z ∈
        (q : ℝ) • toEuclideanSet P} := by
  have hset : latticeSet P q =
      {z : Fin n → ℤ | AlgebraicGeometry.intToEuclidean n z ∈ (q : ℝ) • toEuclideanSet P} := by
    ext z; simp only [mem_latticeSet, Set.mem_smul_set, toEuclideanSet_def, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hqx⟩ ↦ ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm x, ⟨x, hx, rfl⟩, ?_⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hqz⟩ ↦ ⟨x, hx, ?_⟩⟩
    · ext i; simpa [AlgebraicGeometry.intToEuclidean_apply] using congrFun hqx i
    · ext i; simpa [AlgebraicGeometry.intToEuclidean_apply] using
        congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) hqz
  rw [ehrCount_def, hset]

/-- Exact bridge identifying `LatticePolytope.affineDim P` with the Euclidean span dimension. -/
theorem affineDim_toEuclideanSet {n : ℕ} (P : Set (Fin n → ℝ)) :
    affineDim P = Module.finrank ℝ (vectorSpan ℝ (toEuclideanSet P)) := by
  let f := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hmap : Submodule.map f.toLinearMap (vectorSpan ℝ P) = vectorSpan ℝ (toEuclideanSet P) :=
    AffineMap.map_vectorSpan (k := ℝ) (f := f.toAffineEquiv.toAffineMap) (s := P)
  rw [← hmap, affineDim_def]
  exact (LinearEquiv.finrank_map_eq f (vectorSpan ℝ P)).symm

/-- Bipolar theorem: $(P^\circ)^\circ = P$ for any closed convex set $P$ containing $0$. -/
theorem polarDual_polarDual_of_isClosed_of_convex {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hclosed : IsClosed P) (hconv : Convex ℝ P) (h0 : (0 : ι → ℝ) ∈ P) :
    polarDual (polarDual P) = P := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let leq : (ι → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hcl' : IsClosed (toEuclideanSet (reindexPolytope e P)) := by
    rw [reindexPolytope_eq_image_homeomorph]
    exact (euclideanHomeomorph _).isClosed_image.mpr
      ((reindexHomeomorph e).isClosed_image.mpr hclosed)
  have hconv' : Convex ℝ (toEuclideanSet (reindexPolytope e P)) := by
    rw [reindexPolytope_eq_image_affineEquiv]
    exact (hconv.linear_image leq.toLinearMap).linear_image
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap
  have hb := AlgebraicGeometry.batyrevPolar_batyrevPolar_of_isClosed_of_convex
    hcl' hconv' ⟨0, h0, rfl⟩
  rw [← toEuclideanSet_polarDual, ← toEuclideanSet_polarDual,
    polarDual_reindexPolytope, polarDual_reindexPolytope] at hb
  have hre : reindexPolytope e (polarDual (polarDual P)) = reindexPolytope e P := by
    rw [← ofEuclideanSet_toEuclideanSet (reindexPolytope e (polarDual (polarDual P))), hb,
      ofEuclideanSet_toEuclideanSet]
  ext x; simpa [mem_reindexPolytope, Function.comp_def] using
    congrArg (fun S ↦ x ∘ e.symm ∈ S) hre

theorem isClosed_polarDual {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    IsClosed (polarDual P) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcl : IsClosed (toEuclideanSet (polarDual (reindexPolytope e P))) := by
    rw [toEuclideanSet_polarDual]; exact AlgebraicGeometry.isClosed_batyrevPolar _
  have hcl1 : IsClosed (polarDual (reindexPolytope e P)) := by
    have h1 := (euclideanHomeomorph _).symm.isClosed_image.mpr hcl
    change IsClosed (ofEuclideanSet (toEuclideanSet (polarDual (reindexPolytope e P)))) at h1
    rwa [ofEuclideanSet_toEuclideanSet] at h1
  rw [polarDual_reindexPolytope, reindexPolytope_eq_image_homeomorph] at hcl1
  exact (reindexHomeomorph e).isClosed_image.mp hcl1

theorem zero_mem_interior_polarDual_of_isBounded {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) : (0 : ι → ℝ) ∈ interior (polarDual P) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hbnd' : Bornology.IsBounded (toEuclideanSet (reindexPolytope e P)) :=
    ((isBounded_reindexPolytope e hP).isCompact_closure.image
      (euclideanHomeomorph _).continuous).isBounded.subset (Set.image_mono subset_closure)
  have hint := AlgebraicGeometry.zero_mem_interior_batyrevPolar_of_isBounded hbnd'
  rw [← toEuclideanSet_polarDual, polarDual_reindexPolytope] at hint
  rw [show (0 : EuclideanSpace ℝ (Fin (Fintype.card ι))) = euclideanHomeomorph _ 0 from rfl,
    show toEuclideanSet (reindexPolytope e (polarDual P)) =
      euclideanHomeomorph _ '' reindexPolytope e (polarDual P) from rfl,
    ← (euclideanHomeomorph _).image_interior, (euclideanHomeomorph _).injective.mem_set_image,
    reindexPolytope_eq_image_homeomorph,
    show (0 : Fin (Fintype.card ι) → ℝ) = reindexHomeomorph e 0 from
      funext fun k ↦ by simp [reindexHomeomorph],
    ← (reindexHomeomorph e).image_interior, (reindexHomeomorph e).injective.mem_set_image] at hint
  exact hint

theorem isReflexive_reindexPolytope {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {P : Set (ι → ℝ)} (hP : IsReflexive P) : IsReflexive (reindexPolytope e P) := by
  have h0 : (0 : κ → ℝ) = reindexHomeomorph e 0 := by ext k; simp [reindexHomeomorph]
  have hint : (0 : κ → ℝ) ∈ interior (reindexPolytope e P) := by
    rw [reindexPolytope_eq_image_homeomorph, h0, ← (reindexHomeomorph e).image_interior]
    exact ⟨0, hP.2.1, rfl⟩
  refine ⟨isIntegralPolytope_reindexPolytope e hP.1, hint, ?_⟩
  rw [polarDual_reindexPolytope]; exact isIntegralPolytope_reindexPolytope e hP.2.2

theorem IsReflexive.polarDual_polarDual {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsReflexive P) : polarDual (polarDual P) = P :=
  polarDual_polarDual_of_isClosed_of_convex hP.1.isClosed hP.1.convex hP.zero_mem

/-- **Involutivity of Reflexivity**: if $P$ is reflexive, then $P^\circ$ is reflexive. -/
theorem IsReflexive.polarDual {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} (hP : IsReflexive P) :
    IsReflexive (LatticePolytope.polarDual P) := by
  refine ⟨hP.2.2, zero_mem_interior_polarDual_of_isBounded hP.1.isBounded, ?_⟩
  rw [hP.polarDual_polarDual]; exact hP.1

/-- **Uniqueness of the Interior Lattice Point**: $\mathrm{intCast}(z) \in \mathrm{int}(P)$ iff
$z = 0$ for every reflexive polytope $P$. -/
theorem IsReflexive.intCast_mem_interior_iff {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsReflexive P) {z : ι → ℤ} : intCast z ∈ interior P ↔ z = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hE := (isReflexive_iff_isReflexivePolytope _).mp (isReflexive_reindexPolytope e hP)
  have hiff := hE.intToEuclidean_mem_interior_iff (z := z ∘ e.symm)
  have hpt : AlgebraicGeometry.intToEuclidean _ (z ∘ e.symm) =
      euclideanHomeomorph _ (reindexHomeomorph e (intCast z)) := by
    ext k; rw [AlgebraicGeometry.intToEuclidean_apply]; rfl
  rw [hpt, show toEuclideanSet (reindexPolytope e P) =
      euclideanHomeomorph _ '' reindexPolytope e P from rfl,
    ← (euclideanHomeomorph _).image_interior, (euclideanHomeomorph _).injective.mem_set_image,
    reindexPolytope_eq_image_homeomorph, ← (reindexHomeomorph e).image_interior,
    (reindexHomeomorph e).injective.mem_set_image] at hiff
  exact hiff.trans ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (e i), fun h ↦ h ▸ rfl⟩

end PolarAndBridges

/-! ### Zero-dimensional singleton `{0}` API -/

section SingletonZero

theorem isIntegralPolytope_singleton_zero (ι : Type*) :
    IsIntegralPolytope ({0} : Set (ι → ℝ)) := ⟨{0}, by simp [intCast_zero]⟩

theorem isReflexive_singleton_zero_of_isEmpty (ι : Type*) [Fintype ι] [IsEmpty ι] :
    IsReflexive ({0} : Set (ι → ℝ)) := by
  have huniv : ({0} : Set (ι → ℝ)) = Set.univ := by ext x; simp [Subsingleton.elim x 0]
  have hpol : polarDual ({0} : Set (ι → ℝ)) = {0} :=
    Set.ext fun y ↦ ⟨fun _ ↦ Subsingleton.elim y 0, fun hy ↦ hy.symm ▸ zero_mem_polarDual _⟩
  refine ⟨isIntegralPolytope_singleton_zero ι, ?_,
    by rw [hpol]; exact isIntegralPolytope_singleton_zero ι⟩
  rw [huniv, interior_univ]; trivial

theorem ehrCount_singleton_zero (ι : Type*) (q : ℕ) :
    ehrCount ({0} : Set (ι → ℝ)) q = 1 := by
  have hset : latticeSet ({0} : Set (ι → ℝ)) q = {0} := by
    ext z; simp only [mem_latticeSet, Set.smul_set_singleton, smul_zero, Set.mem_singleton_iff]
    exact ⟨fun h ↦ intCast_injective (h.trans intCast_zero.symm), fun h ↦ h ▸ intCast_zero⟩
  rw [ehrCount_def, hset, Set.ncard_singleton]

theorem affineDim_singleton_zero (ι : Type*) : affineDim ({0} : Set (ι → ℝ)) = 0 := by
  rw [affineDim_def, vectorSpan_singleton]; simp

private lemma one_sub_X_mul_ehrhartSeries_singleton_zero (ι : Type*) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (0 + 1) * ehrhartSeries ({0} : Set (ι → ℝ)) =
      ((1 : ℝ[X]) : PowerSeries ℝ) := by
  ext n; cases n with
  | zero =>
    rw [pow_one, sub_mul, one_mul, map_sub, coeff_ehrhartSeries, ehrCount_singleton_zero]; simp
  | succ m =>
    rw [pow_one, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_ehrhartSeries,
      coeff_ehrhartSeries, ehrCount_singleton_zero, ehrCount_singleton_zero]; simp

theorem hasEhrhartRationalSeries_singleton_zero (ι : Type*) :
    HasEhrhartRationalSeries ({0} : Set (ι → ℝ)) :=
  hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries (affineDim_singleton_zero ι)
    (by simp) (one_sub_X_mul_ehrhartSeries_singleton_zero ι)

theorem hStarPoly_singleton_zero (ι : Type*) : hStarPoly ({0} : Set (ι → ℝ)) = 1 :=
  hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries (affineDim_singleton_zero ι)
    (by simp) (one_sub_X_mul_ehrhartSeries_singleton_zero ι)

end SingletonZero

/-! ### Unimodular linear equivalence transport -/

section UnimodularLinear

/-- Predicate stating that a linear equivalence $L : \mathbb{R}^\iota \simeq_{\mathbb{R}}
\mathbb{R}^\kappa$ maps $\mathbb{Z}^\iota$ onto $\mathbb{Z}^\kappa$ in both directions. -/
def IsUnimodularLinearEquiv {ι κ : Type*} (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) : Prop :=
  IsUnimodularAffineEquiv L.toAffineEquiv

theorem isUnimodularLinearEquiv_def {ι κ : Type*} (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) :
    IsUnimodularLinearEquiv L ↔ IsUnimodularAffineEquiv L.toAffineEquiv := Iff.rfl

@[simp, grind =] theorem isUnimodularLinearEquiv_iff {ι κ : Type*}
    {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)} :
    IsUnimodularLinearEquiv L ↔
      (∀ z : ι → ℤ, ∃ w : κ → ℤ, L (intCast z) = intCast w) ∧
        (∀ w : κ → ℤ, ∃ z : ι → ℤ, L.symm (intCast w) = intCast z) := Iff.rfl

theorem IsUnimodularLinearEquiv.toAffineEquiv {ι κ : Type*} {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)}
    (hL : IsUnimodularLinearEquiv L) : IsUnimodularAffineEquiv L.toAffineEquiv := hL

theorem IsUnimodularLinearEquiv.refl (ι : Type*) :
    IsUnimodularLinearEquiv (LinearEquiv.refl ℝ (ι → ℝ)) :=
  ⟨fun z ↦ ⟨z, rfl⟩, fun w ↦ ⟨w, rfl⟩⟩

theorem IsUnimodularLinearEquiv.symm {ι κ : Type*} {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)}
    (hL : IsUnimodularLinearEquiv L) : IsUnimodularLinearEquiv L.symm := ⟨hL.2, hL.1⟩

theorem IsUnimodularLinearEquiv.trans {ι κ μ : Type*} {L₁ : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)}
    {L₂ : (κ → ℝ) ≃ₗ[ℝ] (μ → ℝ)} (hL₁ : IsUnimodularLinearEquiv L₁)
    (hL₂ : IsUnimodularLinearEquiv L₂) : IsUnimodularLinearEquiv (L₁.trans L₂) := by
  rw [isUnimodularLinearEquiv_iff] at hL₁ hL₂ ⊢
  refine ⟨fun z ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hL₁.1 z; obtain ⟨u, hu⟩ := hL₂.1 w; exact ⟨u, by simp [hw, hu]⟩
  · obtain ⟨w, hw⟩ := hL₂.2 u; obtain ⟨z, hz⟩ := hL₁.2 w; exact ⟨z, by simp [hw, hz]⟩

theorem IsUnimodularLinearEquiv.isIntegralPolytope_image {ι κ : Type*}
    {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)} (hL : IsUnimodularLinearEquiv L) {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) : IsIntegralPolytope (L '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  let f : (ι → ℤ) → (κ → ℤ) := fun z ↦ (hL.1 z).choose
  have hf : ∀ z : ι → ℤ, L (intCast z) = intCast (f z) := fun z ↦ (hL.1 z).choose_spec
  refine ⟨S.image f, ?_⟩
  change L.toLinearMap '' convexHull ℝ (intCast '' (S : Set (ι → ℤ))) = _
  rw [L.toLinearMap.image_convexHull]; congr 1; ext y
  simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, (hf z).symm.trans h⟩,
    fun ⟨z, hz, h⟩ ↦ ⟨z, hz, (hf z).trans h⟩⟩

private noncomputable def coordDualLinearMap {ι κ : Type*} [Fintype κ]
    (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := by
  classical
  exact
    { toFun := fun y i ↦ ∑ k : κ, f (Pi.single i 1) k * y k
      map_add' := fun y₁ y₂ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }

private lemma sum_mul_coordDualLinearMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (x : ι → ℝ) (y : κ → ℝ) :
    ∑ k : κ, f x k * y k = ∑ i : ι, x i * coordDualLinearMap f y i := by
  classical
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hfx : ∀ k : κ, f x k = ∑ i : ι, x i * f (Pi.single i 1) k := fun k ↦ by
    conv_lhs => rw [hx]
    simp [map_sum, map_smul]
  calc ∑ k : κ, f x k * y k
      = ∑ k : κ, ∑ i : ι, x i * (f (Pi.single i 1) k * y k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [hfx k, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i : ι, x i * ∑ k : κ, f (Pi.single i 1) k * y k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : ι, x i * coordDualLinearMap f y i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [coordDualLinearMap]

private lemma coordDualLinearMap_comp_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (y : κ → ℝ) :
    coordDualLinearMap L.symm.toLinearMap (coordDualLinearMap L.toLinearMap y) = y := by
  classical
  ext k₀
  let u := coordDualLinearMap L.symm.toLinearMap (coordDualLinearMap L.toLinearMap y)
  have h1 : ∀ z : κ → ℝ, ∑ k : κ, z k * u k = ∑ k : κ, z k * y k := fun z ↦ by
    calc ∑ k : κ, z k * u k
        = ∑ i : ι, L.symm z i * coordDualLinearMap L.toLinearMap y i :=
          (sum_mul_coordDualLinearMap L.symm.toLinearMap z _).symm
      _ = ∑ k : κ, L (L.symm z) k * y k :=
          (sum_mul_coordDualLinearMap L.toLinearMap (L.symm z) y).symm
      _ = ∑ k : κ, z k * y k := by simp
  simpa [Pi.single_apply, u] using h1 (Pi.single k₀ 1)

/-- The coordinate dual transpose $L^* : \mathbb{R}^\kappa \simeq_{\mathbb{R}} \mathbb{R}^\iota$
of a linear equivalence $L : \mathbb{R}^\iota \simeq_{\mathbb{R}} \mathbb{R}^\kappa$,
characterized by $\sum_{k \in \kappa} (Lx)_k y_k = \sum_{i \in \iota} x_i (L^* y)_i$. -/
noncomputable def coordDualEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) : (κ → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.ofLinearMap
    (coordDualLinearMap L.toLinearMap) (coordDualLinearMap L.symm.toLinearMap)
    (LinearMap.ext fun x ↦ coordDualLinearMap_comp_symm L.symm x)
    (LinearMap.ext fun y ↦ coordDualLinearMap_comp_symm L y)

@[simp] theorem coordDualEquiv_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (y : κ → ℝ) (i : ι) :
    coordDualEquiv L y i = ∑ k : κ, L (Pi.single i 1) k * y k := by
  change coordDualLinearMap L.toLinearMap y i = _
  simp only [coordDualLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  cases Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›
  rfl

theorem coordDualEquiv_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) : (coordDualEquiv L).symm = coordDualEquiv L.symm :=
  LinearEquiv.ext fun _ ↦ by rfl

theorem sum_mul_coordDualEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (x : ι → ℝ) (y : κ → ℝ) :
    ∑ k : κ, L x k * y k = ∑ i : ι, x i * coordDualEquiv L y i :=
  sum_mul_coordDualLinearMap L.toLinearMap x y

private lemma coordDualEquiv_maps_intCast {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (hL : ∀ z : ι → ℤ, ∃ w : κ → ℤ, L (intCast z) = intCast w)
    (u : κ → ℤ) : ∃ v : ι → ℤ, coordDualEquiv L (intCast u) = intCast v := by
  classical
  have hsingle : ∀ i : ι, intCast (Pi.single i (1 : ℤ)) = Pi.single i (1 : ℝ) := fun i ↦ by
    ext j; by_cases hji : j = i <;> simp [hji]
  let m : ι → κ → ℤ := fun i ↦ (hL (Pi.single i 1)).choose
  have hm : ∀ (i : ι) (k : κ), L (Pi.single i 1) k = (m i k : ℝ) := fun i k ↦ by
    rw [← hsingle i]; exact congrFun (hL (Pi.single i 1)).choose_spec k
  refine ⟨fun i ↦ ∑ k : κ, m i k * u k, funext fun i ↦ ?_⟩
  rw [coordDualEquiv_apply, intCast_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hm i k, intCast_apply, Int.cast_mul]

theorem IsUnimodularLinearEquiv.coordDualEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)} (hL : IsUnimodularLinearEquiv L) :
    IsUnimodularLinearEquiv (LatticePolytope.coordDualEquiv L) := by
  rw [isUnimodularLinearEquiv_iff] at hL ⊢
  exact ⟨coordDualEquiv_maps_intCast L hL.1,
    fun z ↦ coordDualEquiv_symm L ▸ coordDualEquiv_maps_intCast L.symm hL.2 z⟩

theorem polarDual_image_linearEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (P : Set (ι → ℝ)) :
    polarDual (L '' P) = (coordDualEquiv L).symm '' polarDual P := by
  ext y; simp only [mem_polarDual_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  simp_rw [sum_mul_coordDualEquiv L _ y]
  exact ⟨fun hy ↦ ⟨coordDualEquiv L y, hy, (coordDualEquiv L).symm_apply_apply y⟩,
    fun ⟨w, hw, hy⟩ x hx ↦ hy ▸ by simpa using hw x hx⟩

private lemma isReflexive_image_of_unimodular {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)} (hL : IsUnimodularLinearEquiv L) {P : Set (ι → ℝ)}
    (hP : IsReflexive P) : IsReflexive (L '' P) := by
  let h : (ι → ℝ) ≃ₜ (κ → ℝ) := L.toContinuousLinearEquiv.toHomeomorph
  have hint : (0 : κ → ℝ) ∈ interior (L '' P) := by
    rw [show (0 : κ → ℝ) = h 0 from (map_zero L).symm, show L '' P = h '' P from rfl,
      ← h.image_interior]
    exact ⟨0, hP.zero_mem_interior, rfl⟩
  refine ⟨hL.isIntegralPolytope_image hP.isIntegralPolytope, hint, ?_⟩
  rw [polarDual_image_linearEquiv]
  exact hL.coordDualEquiv.symm.isIntegralPolytope_image hP.isIntegralPolytope_polarDual

theorem IsUnimodularLinearEquiv.isReflexive_image {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)} (hL : IsUnimodularLinearEquiv L) {P : Set (ι → ℝ)} :
    IsReflexive (L '' P) ↔ IsReflexive P :=
  ⟨fun hLP ↦ (L.toEquiv.symm_image_image P) ▸ isReflexive_image_of_unimodular hL.symm hLP,
    isReflexive_image_of_unimodular hL⟩

theorem IsUnimodularLinearEquiv.ehrCount_image {ι κ : Type*} {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)}
    (hL : IsUnimodularLinearEquiv L) (P : Set (ι → ℝ)) (q : ℕ) :
    ehrCount (L '' P) q = ehrCount P q :=
  ehrCount_image_affineEquiv hL.toAffineEquiv P q

theorem IsUnimodularLinearEquiv.hasEhrhartRationalSeries_image {ι κ : Type*}
    {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)} (hL : IsUnimodularLinearEquiv L) {P : Set (ι → ℝ)} :
    HasEhrhartRationalSeries (L '' P) ↔ HasEhrhartRationalSeries P := by
  refine ⟨fun hLP ↦ ?_, fun hP ↦ hP.image_affineEquiv hL.toAffineEquiv⟩
  have h := hLP.image_affineEquiv hL.symm.toAffineEquiv
  rwa [show (L.symm.toAffineEquiv : (κ → ℝ) → (ι → ℝ)) '' (L '' P) = P from
    L.toEquiv.symm_image_image P] at h

theorem IsUnimodularLinearEquiv.hStarPoly_image {ι κ : Type*} {L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)}
    (hL : IsUnimodularLinearEquiv L) (P : Set (ι → ℝ)) :
    hStarPoly (L '' P) = hStarPoly P := by
  have hehr : ehrhartSeries (L '' P) = ehrhartSeries P :=
    PowerSeries.ext fun q ↦ by simp [coeff_ehrhartSeries, hL.ehrCount_image P q]
  have hdim : affineDim (L '' P) = affineDim P :=
    affineDim_image_affineEquiv L.toAffineEquiv P
  rw [hStarPoly_def, hStarPoly_def, hdim, hStarPolyAt_def, hStarPolyAt_def, hehr]

end UnimodularLinear

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The symmetric unit interval $[-1, 1] \subseteq (\mathrm{Fin}\,1 \to \mathbb{R})$. -/
def symmUnitInterval : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1}

theorem symmUnitInterval_def :
    symmUnitInterval = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =] lemma mem_symmUnitInterval_iff {x : Fin 1 → ℝ} :
    x ∈ symmUnitInterval ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

theorem isReflexive_symmUnitInterval : IsReflexive symmUnitInterval := by
  rw [isReflexive_iff_isReflexivePolytope]
  have heq : toEuclideanSet symmUnitInterval = AlgebraicGeometry.hypercubePolytope 1 := by
    ext y
    rw [toEuclideanSet_def, symmUnitInterval_def, AlgebraicGeometry.mem_hypercubePolytope_iff]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨?_, fun h ↦ ⟨WithLp.equiv 2 (Fin 1 → ℝ) y, h 0,
      (WithLp.equiv 2 (Fin 1 → ℝ)).symm_apply_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩ i; fin_cases i; exact hx
  rw [heq]; exact AlgebraicGeometry.isReflexivePolytope_hypercubePolytope le_rfl

/-- The asymmetric origin-interior lattice interval $I = [-1, 2] \subseteq
(\mathrm{Fin}\,1 \to \mathbb{R})$. -/
def asymInterval : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 2}

theorem asymInterval_def :
    asymInterval = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 2} := by rfl

@[simp, grind =] lemma mem_asymInterval_iff {x : Fin 1 → ℝ} :
    x ∈ asymInterval ↔ x 0 ∈ Set.Icc (-1 : ℝ) 2 := Iff.rfl

private lemma toEuclideanSet_asymInterval :
    toEuclideanSet asymInterval = AlgebraicGeometry.asymmetricIntervalPolytope := by
  ext y; rw [toEuclideanSet_def, asymInterval_def,
    AlgebraicGeometry.mem_asymmetricIntervalPolytope_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hx, rfl⟩ ↦ hx,
    fun hy ↦ ⟨WithLp.equiv 2 (Fin 1 → ℝ) y, hy, (WithLp.equiv 2 (Fin 1 → ℝ)).symm_apply_apply y⟩⟩

theorem isIntegralPolytope_asymInterval : IsIntegralPolytope asymInterval := by
  rw [isIntegralPolytope_iff_isLatticePolytope, toEuclideanSet_asymInterval]
  exact ⟨AlgebraicGeometry.asymmetricIntervalVertices,
    AlgebraicGeometry.asymmetricIntervalPolytope_def⟩

theorem zero_mem_interior_asymInterval : (0 : Fin 1 → ℝ) ∈ interior asymInterval := by
  have hint := AlgebraicGeometry.zero_mem_interior_asymmetricIntervalPolytope
  rw [← toEuclideanSet_asymInterval] at hint
  rwa [show (0 : EuclideanSpace ℝ (Fin 1)) = euclideanHomeomorph 1 0 from rfl,
    show toEuclideanSet asymInterval = euclideanHomeomorph 1 '' asymInterval from rfl,
    ← (euclideanHomeomorph 1).image_interior, (euclideanHomeomorph 1).injective.mem_set_image]
    at hint

theorem not_isReflexive_asymInterval : ¬ IsReflexive asymInterval := by
  rw [isReflexive_iff_isReflexivePolytope, toEuclideanSet_asymInterval]
  exact AlgebraicGeometry.not_isReflexivePolytope_asymmetricIntervalPolytope

end Witnesses

end LatticePolytope
