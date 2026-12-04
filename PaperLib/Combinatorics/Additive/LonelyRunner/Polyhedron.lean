module

public import PaperLib.Combinatorics.Additive.LonelyRunner.Basic
public import PaperLib.NumberTheory.GeometryOfNumbers.PlanarTransference
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Data.Fin.VecNotation

/-!
# Lonely Runner Polyhedra, Coordinate Slices, and Directional Width

Polyhedral formulation of the Lonely Runner Conjecture due to Beck, Hosten, and Schymura,
coordinate slices versus coordinate projections, and directional width calculus on `Fin d → ℝ`:

1. **Lonely runner polyhedron and coordinate slices**:
   `PaperLib.Combinatorics.lonelyRunnerPolyhedron` associates to `n : Fin k → ℕ` the closed convex
   polyhedron in `Fin k → ℝ` defined by the `k(k - 1)` inequalities
   `((n i : ℝ) - k * n j) / (k + 1) ≤ (n j : ℝ) * x i - (n i : ℝ) * x j ≤ (k * n i - n j) / (k + 1)`
   for `i < j`. Zero-padded coordinate extension `PaperLib.Combinatorics.lonelyRunnerZeroExtend`
   (with continuous linear map `PaperLib.Combinatorics.lonelyRunnerZeroExtendCLM`) and coordinate
   projection `PaperLib.Combinatorics.lonelyRunnerProj` (with
   `PaperLib.Combinatorics.lonelyRunnerProjCLM`) define the `m`-th coordinate slice
   `PaperLib.Combinatorics.lonelyRunnerCoordSlice`, which always embeds into the projection
   `PaperLib.Combinatorics.lonelyRunnerProj hm '' PaperLib.Combinatorics.lonelyRunnerPolyhedron n`
   (`PaperLib.Combinatorics.lonelyRunnerCoordSlice_subset_proj`).
2. **Polyhedrality, nonemptiness, and lattice-translate invariance**:
   `PaperLib.Combinatorics.isConvexPolyhedron_lonelyRunnerPolyhedron` and
   `PaperLib.Combinatorics.isConvexPolyhedron_lonelyRunnerCoordSlice` establish
   `TauCeti.IsConvexPolyhedron` (yielding convexity and closedness);
   `PaperLib.Combinatorics.neg_half_mem_lonelyRunnerPolyhedron` exhibits `fun _ ↦ -(1 / 2 : ℝ)` as
   a universal point for every `n : Fin k → ℕ`; and
   `PaperLib.Combinatorics.exists_int_mem_vadd_lonelyRunnerPolyhedron_iff` proves invariance of
   lattice-point existence under integer translates.
3. **Beck--Hosten--Schymura equivalence**:
   `PaperLib.Combinatorics.isLonelyRunner_iff_exists_int_mem_lonelyRunnerPolyhedron` proves via
   one-dimensional Helly's theorem on intervals that positive integer speeds `n : Fin k → ℕ`
   satisfy `PaperLib.Combinatorics.IsLonelyRunner` if and only if
   `PaperLib.Combinatorics.lonelyRunnerPolyhedron n` contains a lattice point, with slice lifting
   `PaperLib.Combinatorics.isLonelyRunner_of_exists_int_mem_lonelyRunnerCoordSlice`.
4. **Directional width and integer-point existence**: `PaperLib.Combinatorics.directionalWidth` on
   `Fin d → ℝ` satisfies basic bounded-direction calculus, identifies with `ZLattice.planarWidth`
   on `Fin 2 → ℝ` (`PaperLib.Combinatorics.directionalWidth_finTwo_eq_planarWidth`), guarantees
   lattice hyperplane intersection whenever width is `≥ 1` on compact convex sets (or `> 1` on
   bounded convex sets), and yields planar integer-point existence from horizontal section widths
   (`PaperLib.Combinatorics.exists_int_vec_mem_finTwo_of_directionalWidth`).

## Main definitions

- `PaperLib.Combinatorics.lonelyRunnerPolyhedron`: Beck--Hosten--Schymura lonely runner polyhedron.
- `PaperLib.Combinatorics.lonelyRunnerZeroExtend`,
  `PaperLib.Combinatorics.lonelyRunnerZeroExtendCLM`: zero-padded coordinate embedding `ℝ^m → ℝ^k`.
- `PaperLib.Combinatorics.lonelyRunnerProj`, `PaperLib.Combinatorics.lonelyRunnerProjCLM`:
  coordinate projection `ℝ^k → ℝ^m`.
- `PaperLib.Combinatorics.lonelyRunnerCoordSlice`: `m`-th coordinate slice of the polyhedron.
- `PaperLib.Combinatorics.directionalWidth`: directional width of a subset of `Fin d → ℝ`.

## Main results

- `PaperLib.Combinatorics.lonelyRunnerPolyhedron_def`,
  `PaperLib.Combinatorics.mem_lonelyRunnerPolyhedron_iff`,
  `PaperLib.Combinatorics.lonelyRunnerZeroExtend_def`,
  `PaperLib.Combinatorics.lonelyRunnerZeroExtend_apply`,
  `PaperLib.Combinatorics.continuous_lonelyRunnerZeroExtend`,
  `PaperLib.Combinatorics.lonelyRunnerZeroExtendCLM_def`,
  `PaperLib.Combinatorics.lonelyRunnerZeroExtendCLM_apply`,
  `PaperLib.Combinatorics.lonelyRunnerProj_def`, `PaperLib.Combinatorics.lonelyRunnerProj_apply`,
  `PaperLib.Combinatorics.continuous_lonelyRunnerProj`,
  `PaperLib.Combinatorics.lonelyRunnerProjCLM_def`,
  `PaperLib.Combinatorics.lonelyRunnerProjCLM_apply`,
  `PaperLib.Combinatorics.lonelyRunnerProj_zeroExtend`,
  `PaperLib.Combinatorics.lonelyRunnerCoordSlice_def`,
  `PaperLib.Combinatorics.mem_lonelyRunnerCoordSlice_iff`,
  `PaperLib.Combinatorics.lonelyRunnerCoordSlice_subset_proj`: polyhedron, embedding, projection,
  and coordinate-slice API.
- `PaperLib.Combinatorics.isConvexPolyhedron_lonelyRunnerPolyhedron`,
  `PaperLib.Combinatorics.convex_lonelyRunnerPolyhedron`,
  `PaperLib.Combinatorics.isClosed_lonelyRunnerPolyhedron`,
  `PaperLib.Combinatorics.isConvexPolyhedron_lonelyRunnerCoordSlice`,
  `PaperLib.Combinatorics.convex_lonelyRunnerCoordSlice`,
  `PaperLib.Combinatorics.isClosed_lonelyRunnerCoordSlice`,
  `PaperLib.Combinatorics.neg_half_mem_lonelyRunnerPolyhedron`,
  `PaperLib.Combinatorics.lonelyRunnerPolyhedron_nonempty`,
  `PaperLib.Combinatorics.exists_int_mem_vadd_lonelyRunnerPolyhedron_iff`: polyhedrality,
  nonemptiness, and lattice-translate invariance.
- `PaperLib.Combinatorics.isLonelyRunner_iff_exists_int_mem_lonelyRunnerPolyhedron`,
  `PaperLib.Combinatorics.isLonelyRunner_of_exists_int_mem_lonelyRunnerCoordSlice`:
  Beck--Hosten--Schymura lattice-point equivalence and coordinate-slice lifting.
- `PaperLib.Combinatorics.directionalWidth_def`, `PaperLib.Combinatorics.directionalWidth_empty`,
  `PaperLib.Combinatorics.directionalWidth_zero_right`,
  `PaperLib.Combinatorics.directionalWidth_singleton`,
  `PaperLib.Combinatorics.directionalWidth_neg`,
  `PaperLib.Combinatorics.directionalWidth_nonneg`,
  `PaperLib.Combinatorics.directionalWidth_nonneg_of_isCompact`,
  `PaperLib.Combinatorics.directionalWidth_vadd`,
  `PaperLib.Combinatorics.directionalWidth_vadd_of_isCompact`,
  `PaperLib.Combinatorics.directionalWidth_mono`,
  `PaperLib.Combinatorics.directionalWidth_mono_of_isCompact`,
  `PaperLib.Combinatorics.directionalWidth_smul_left`,
  `PaperLib.Combinatorics.directionalWidth_smul_set`,
  `PaperLib.Combinatorics.directionalWidth_finTwo_eq_planarWidth`,
  `PaperLib.Combinatorics.directionalWidth_single`,
  `PaperLib.Combinatorics.exists_int_mem_Icc_of_one_le_sub`,
  `PaperLib.Combinatorics.exists_int_mem_Ioo_of_one_lt_sub`,
  `PaperLib.Combinatorics.exists_mem_dotProduct_int_of_one_le_directionalWidth`,
  `PaperLib.Combinatorics.exists_mem_dotProduct_int_of_one_lt_directionalWidth`,
  `PaperLib.Combinatorics.exists_int_vec_mem_finTwo_of_directionalWidth`: directional width calculus
  and integer-point existence.

## References

- B. Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics, vol. 221, Springer,
  New York, 2003. DOI: `10.1007/978-1-4613-0019-9`.
- M. Beck and S. Robins, *Computing the Continuous Discretely*, Undergraduate Texts in
  Mathematics, Springer, New York, 2015. DOI: `10.1007/978-1-4939-2969-6`.
- M. Henze and R.-D. Malikiosis, *On the covering radius of lattice zonotopes and its relation to
  view-obstructions and the lonely runner conjecture*, Aequationes Math. 91 (2017), 331–352.
  DOI: `10.1007/s00010-016-0458-3`.
- J. Cslovjecsek, R. D. Malikiosis, M. Naszódi, and M. Schymura, *Computing the Covering Radius of
  a Polytope with an Application to Lonely Runners*, Combinatorica 42 (2022), 147–178.
  DOI: `10.1007/s00493-020-4633-8`.

## Tags

lonely runner conjecture, convex polyhedron, lattice points, directional width
-/

public section

open scoped Pointwise

namespace PaperLib.Combinatorics

/-! ### 1. Lonely runner polyhedra, coordinate extensions, projections, and slices -/

section PolyhedronDefs

/-- The Beck--Hosten--Schymura *lonely runner polyhedron* associated with `n : Fin k → ℕ`,
consisting of all `x : Fin k → ℝ` satisfying
`((n i : ℝ) - k * n j) / (k + 1) ≤ (n j : ℝ) * x i - (n i : ℝ) * x j ≤ (k * n i - n j) / (k + 1)`
for every pair `i < j` in `Fin k`. -/
def lonelyRunnerPolyhedron {k : ℕ} (n : Fin k → ℕ) : Set (Fin k → ℝ) :=
  {x : Fin k → ℝ | ∀ i j : Fin k, i < j →
    ((n i : ℝ) - k * n j) / (k + 1) ≤ (n j : ℝ) * x i - (n i : ℝ) * x j ∧
      (n j : ℝ) * x i - (n i : ℝ) * x j ≤ (k * (n i : ℝ) - n j) / (k + 1)}

/-- Definitional equality for `PaperLib.Combinatorics.lonelyRunnerPolyhedron`. -/
theorem lonelyRunnerPolyhedron_def {k : ℕ} (n : Fin k → ℕ) :
    lonelyRunnerPolyhedron n = {x : Fin k → ℝ | ∀ i j : Fin k, i < j →
      ((n i : ℝ) - k * n j) / (k + 1) ≤ (n j : ℝ) * x i - (n i : ℝ) * x j ∧
        (n j : ℝ) * x i - (n i : ℝ) * x j ≤ (k * (n i : ℝ) - n j) / (k + 1)} := by
  rfl

/-- Membership characterization for `PaperLib.Combinatorics.lonelyRunnerPolyhedron`. -/
theorem mem_lonelyRunnerPolyhedron_iff {k : ℕ} {n : Fin k → ℕ} {x : Fin k → ℝ} :
    x ∈ lonelyRunnerPolyhedron n ↔ ∀ i j : Fin k, i < j →
      ((n i : ℝ) - k * n j) / (k + 1) ≤ (n j : ℝ) * x i - (n i : ℝ) * x j ∧
        (n j : ℝ) * x i - (n i : ℝ) * x j ≤ (k * (n i : ℝ) - n j) / (k + 1) := by
  exact Iff.rfl

/-- Zero-padded coordinate embedding `ℝ^m → ℝ^k` (`m ≤ k`), appending `k - m` trailing zeros. -/
def lonelyRunnerZeroExtend {m k : ℕ} (_hm : m ≤ k) (x : Fin m → ℝ) : Fin k → ℝ :=
  fun (i : Fin k) ↦ if h : i.val < m then x ⟨i.val, h⟩ else 0

/-- Definitional equality for `PaperLib.Combinatorics.lonelyRunnerZeroExtend`. -/
theorem lonelyRunnerZeroExtend_def {m k : ℕ} (hm : m ≤ k) (x : Fin m → ℝ) :
    lonelyRunnerZeroExtend hm x =
      fun (i : Fin k) ↦ if h : i.val < m then x ⟨i.val, h⟩ else 0 := by
  rfl

/-- Coordinate evaluation of `PaperLib.Combinatorics.lonelyRunnerZeroExtend`. -/
@[simp, grind =]
theorem lonelyRunnerZeroExtend_apply {m k : ℕ} (hm : m ≤ k) (x : Fin m → ℝ) (i : Fin k) :
    lonelyRunnerZeroExtend hm x i = if h : i.val < m then x ⟨i.val, h⟩ else 0 := by
  rfl

/-- Continuity of `PaperLib.Combinatorics.lonelyRunnerZeroExtend`. -/
@[fun_prop]
theorem continuous_lonelyRunnerZeroExtend {m k : ℕ} (hm : m ≤ k) :
    Continuous (lonelyRunnerZeroExtend hm) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i.val < m
  · have heq : (fun x : Fin m → ℝ ↦ lonelyRunnerZeroExtend hm x i) = fun x ↦ x ⟨i.val, h⟩ := by
      ext x
      simp [h]
    rw [heq]
    exact continuous_apply (⟨i.val, h⟩ : Fin m)
  · have heq : (fun x : Fin m → ℝ ↦ lonelyRunnerZeroExtend hm x i) = fun _ ↦ 0 := by
      ext x
      simp [h]
    rw [heq]
    exact continuous_const

/-- Zero-padded coordinate embedding `ℝ^m →L[ℝ] ℝ^k` (`m ≤ k`) as a continuous linear map. -/
def lonelyRunnerZeroExtendCLM {m k : ℕ} (hm : m ≤ k) : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) where
  toFun := lonelyRunnerZeroExtend hm
  map_add' x y := by
    ext i
    simp only [lonelyRunnerZeroExtend_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    simp only [lonelyRunnerZeroExtend_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  cont := continuous_lonelyRunnerZeroExtend hm

/-- Definitional equality for the underlying function of `lonelyRunnerZeroExtendCLM`. -/
theorem lonelyRunnerZeroExtendCLM_def {m k : ℕ} (hm : m ≤ k) :
    (lonelyRunnerZeroExtendCLM hm : (Fin m → ℝ) → (Fin k → ℝ)) = lonelyRunnerZeroExtend hm := by
  rfl

/-- Function evaluation of `PaperLib.Combinatorics.lonelyRunnerZeroExtendCLM`. -/
@[simp, grind =]
theorem lonelyRunnerZeroExtendCLM_apply {m k : ℕ} (hm : m ≤ k) (x : Fin m → ℝ) :
    lonelyRunnerZeroExtendCLM hm x = lonelyRunnerZeroExtend hm x := by
  rfl

/-- Coordinate projection `ℝ^k → ℝ^m` (`m ≤ k`) onto the first `m` coordinates. -/
def lonelyRunnerProj {m k : ℕ} (hm : m ≤ k) (x : Fin k → ℝ) : Fin m → ℝ :=
  fun i ↦ x (Fin.castLE hm i)

/-- Definitional equality for `PaperLib.Combinatorics.lonelyRunnerProj`. -/
theorem lonelyRunnerProj_def {m k : ℕ} (hm : m ≤ k) (x : Fin k → ℝ) :
    lonelyRunnerProj hm x = fun i ↦ x (Fin.castLE hm i) := by
  rfl

/-- Coordinate evaluation of `PaperLib.Combinatorics.lonelyRunnerProj`. -/
@[simp, grind =]
theorem lonelyRunnerProj_apply {m k : ℕ} (hm : m ≤ k) (x : Fin k → ℝ) (i : Fin m) :
    lonelyRunnerProj hm x i = x (Fin.castLE hm i) := by
  rfl

/-- Continuity of `PaperLib.Combinatorics.lonelyRunnerProj`. -/
@[fun_prop]
theorem continuous_lonelyRunnerProj {m k : ℕ} (hm : m ≤ k) :
    Continuous (lonelyRunnerProj hm) := by
  exact continuous_pi fun i ↦ continuous_apply (Fin.castLE hm i)

/-- Coordinate projection `ℝ^k →L[ℝ] ℝ^m` (`m ≤ k`) as a continuous linear map. -/
def lonelyRunnerProjCLM {m k : ℕ} (hm : m ≤ k) : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) where
  toFun := lonelyRunnerProj hm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_lonelyRunnerProj hm

/-- Definitional equality for the underlying function of `lonelyRunnerProjCLM`. -/
theorem lonelyRunnerProjCLM_def {m k : ℕ} (hm : m ≤ k) :
    (lonelyRunnerProjCLM hm : (Fin k → ℝ) → (Fin m → ℝ)) = lonelyRunnerProj hm := by
  rfl

/-- Function evaluation of `PaperLib.Combinatorics.lonelyRunnerProjCLM`. -/
@[simp, grind =]
theorem lonelyRunnerProjCLM_apply {m k : ℕ} (hm : m ≤ k) (x : Fin k → ℝ) :
    lonelyRunnerProjCLM hm x = lonelyRunnerProj hm x := by
  rfl

/-- Projecting the zero-padded extension recovers the original vector. -/
@[simp, grind =]
theorem lonelyRunnerProj_zeroExtend {m k : ℕ} (hm : m ≤ k) (x : Fin m → ℝ) :
    lonelyRunnerProj hm (lonelyRunnerZeroExtend hm x) = x := by
  ext i
  simp [lonelyRunnerProj_apply, lonelyRunnerZeroExtend_apply, i.isLt]

/-- The `m`-th coordinate slice of `lonelyRunnerPolyhedron n`, consisting of vectors `x : Fin m → ℝ`
whose zero-padded extension belongs to `lonelyRunnerPolyhedron n`. -/
def lonelyRunnerCoordSlice {k : ℕ} (m : ℕ) (hm : m ≤ k) (n : Fin k → ℕ) : Set (Fin m → ℝ) :=
  (lonelyRunnerZeroExtend hm) ⁻¹' lonelyRunnerPolyhedron n

/-- Definitional equality for `PaperLib.Combinatorics.lonelyRunnerCoordSlice`. -/
theorem lonelyRunnerCoordSlice_def {k : ℕ} (m : ℕ) (hm : m ≤ k) (n : Fin k → ℕ) :
    lonelyRunnerCoordSlice m hm n = (lonelyRunnerZeroExtend hm) ⁻¹' lonelyRunnerPolyhedron n := by
  rfl

/-- Membership characterization for `PaperLib.Combinatorics.lonelyRunnerCoordSlice`. -/
@[simp, grind =]
theorem mem_lonelyRunnerCoordSlice_iff {k m : ℕ} {hm : m ≤ k} {n : Fin k → ℕ}
    {x : Fin m → ℝ} :
    x ∈ lonelyRunnerCoordSlice m hm n ↔ lonelyRunnerZeroExtend hm x ∈ lonelyRunnerPolyhedron n := by
  exact Iff.rfl

/-- The `m`-th coordinate slice is contained in the `m`-th coordinate projection of
`PaperLib.Combinatorics.lonelyRunnerPolyhedron n`. -/
theorem lonelyRunnerCoordSlice_subset_proj {k m : ℕ} (hm : m ≤ k) (n : Fin k → ℕ) :
    lonelyRunnerCoordSlice m hm n ⊆ lonelyRunnerProj hm '' lonelyRunnerPolyhedron n :=
  fun x hx ↦ ⟨lonelyRunnerZeroExtend hm x, mem_lonelyRunnerCoordSlice_iff.mp hx,
    lonelyRunnerProj_zeroExtend hm x⟩

end PolyhedronDefs

/-! ### 2. Polyhedrality, nonemptiness, and integer-translate invariance -/

section PolyhedronProperties

/-- `PaperLib.Combinatorics.lonelyRunnerPolyhedron n` is a closed convex polyhedron
(`TauCeti.IsConvexPolyhedron`) cut out by the `k(k - 1)` defining affine inequalities over
pairs `i < j`. -/
theorem isConvexPolyhedron_lonelyRunnerPolyhedron {k : ℕ} (n : Fin k → ℕ) :
    TauCeti.IsConvexPolyhedron (lonelyRunnerPolyhedron n) := by
  let coord (i : Fin k) : (Fin k → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).toContinuousAffineMap
  let pairForm (p : {p : Fin k × Fin k // p.1 < p.2}) : (Fin k → ℝ) →ᴬ[ℝ] ℝ :=
    (n p.1.2 : ℝ) • coord p.1.1 - (n p.1.1 : ℝ) • coord p.1.2
  let ineq :
      {p : Fin k × Fin k // p.1 < p.2} ⊕ {p : Fin k × Fin k // p.1 < p.2} →
        (Fin k → ℝ) →ᴬ[ℝ] ℝ :=
    Sum.elim
      (fun p ↦ ContinuousAffineMap.const ℝ (Fin k → ℝ)
        (((n p.1.1 : ℝ) - k * n p.1.2) / (k + 1)) - pairForm p)
      (fun p ↦ pairForm p - ContinuousAffineMap.const ℝ (Fin k → ℝ)
        ((k * (n p.1.1 : ℝ) - n p.1.2) / (k + 1)))
  convert TauCeti.isConvexPolyhedron_setOf_forall ineq using 1
  ext x
  simp only [mem_lonelyRunnerPolyhedron_iff, Set.mem_ofPred_eq, Sum.forall, ineq,
    Sum.elim_inl, Sum.elim_inr, ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_smul,
    ContinuousAffineMap.coe_const, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Function.const_apply, coord, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousLinearMap.proj_apply, pairForm, sub_nonpos, Subtype.forall, Prod.forall]
  exact ⟨fun h ↦ ⟨fun i j hij ↦ (h i j hij).1, fun i j hij ↦ (h i j hij).2⟩,
    fun ⟨h1, h2⟩ i j hij ↦ ⟨h1 i j hij, h2 i j hij⟩⟩

/-- `PaperLib.Combinatorics.lonelyRunnerPolyhedron n` is a convex subset of `Fin k → ℝ`. -/
theorem convex_lonelyRunnerPolyhedron {k : ℕ} (n : Fin k → ℕ) :
    Convex ℝ (lonelyRunnerPolyhedron n) :=
  (isConvexPolyhedron_lonelyRunnerPolyhedron n).convex

/-- `PaperLib.Combinatorics.lonelyRunnerPolyhedron n` is a closed subset of `Fin k → ℝ`. -/
theorem isClosed_lonelyRunnerPolyhedron {k : ℕ} (n : Fin k → ℕ) :
    IsClosed (lonelyRunnerPolyhedron n) :=
  (isConvexPolyhedron_lonelyRunnerPolyhedron n).isClosed

/-- Every coordinate slice `PaperLib.Combinatorics.lonelyRunnerCoordSlice m hm n` is a closed
convex polyhedron in `Fin m → ℝ`. -/
theorem isConvexPolyhedron_lonelyRunnerCoordSlice {k : ℕ} (m : ℕ) (hm : m ≤ k)
    (n : Fin k → ℕ) :
    TauCeti.IsConvexPolyhedron (lonelyRunnerCoordSlice m hm n) := by
  rw [lonelyRunnerCoordSlice_def]
  exact (isConvexPolyhedron_lonelyRunnerPolyhedron n).preimage
    (lonelyRunnerZeroExtendCLM hm).toContinuousAffineMap

/-- Every coordinate slice `PaperLib.Combinatorics.lonelyRunnerCoordSlice m hm n` is convex. -/
theorem convex_lonelyRunnerCoordSlice {k : ℕ} (m : ℕ) (hm : m ≤ k) (n : Fin k → ℕ) :
    Convex ℝ (lonelyRunnerCoordSlice m hm n) :=
  (isConvexPolyhedron_lonelyRunnerCoordSlice m hm n).convex

/-- Every coordinate slice `PaperLib.Combinatorics.lonelyRunnerCoordSlice m hm n` is closed. -/
theorem isClosed_lonelyRunnerCoordSlice {k : ℕ} (m : ℕ) (hm : m ≤ k) (n : Fin k → ℕ) :
    IsClosed (lonelyRunnerCoordSlice m hm n) :=
  (isConvexPolyhedron_lonelyRunnerCoordSlice m hm n).isClosed

/-- For every `n : Fin k → ℕ`, the half-integer vector `fun _ ↦ -(1 / 2 : ℝ)` belongs to
`PaperLib.Combinatorics.lonelyRunnerPolyhedron n`. -/
theorem neg_half_mem_lonelyRunnerPolyhedron {k : ℕ} (n : Fin k → ℕ) :
    (fun _ ↦ -(1 / 2 : ℝ)) ∈ lonelyRunnerPolyhedron n := by
  rw [mem_lonelyRunnerPolyhedron_iff]
  intro i j hij
  have hk2 : 2 ≤ k := by omega
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnonneg : 0 ≤ (((k : ℝ) - 1) * ((n i : ℝ) + n j)) / (2 * ((k : ℝ) + 1)) := by
    positivity
  have hmid : (n j : ℝ) * (-(1 / 2 : ℝ)) - (n i : ℝ) * (-(1 / 2 : ℝ)) =
      ((n i : ℝ) - n j) / 2 := by
    ring
  have hdiff1 : ((n i : ℝ) - n j) / 2 - ((n i : ℝ) - k * n j) / (k + 1) =
      (((k : ℝ) - 1) * ((n i : ℝ) + n j)) / (2 * ((k : ℝ) + 1)) := by
    field_simp [hk1_pos.ne']
    ring
  have hdiff2 : (k * (n i : ℝ) - n j) / (k + 1) - ((n i : ℝ) - n j) / 2 =
      (((k : ℝ) - 1) * ((n i : ℝ) + n j)) / (2 * ((k : ℝ) + 1)) := by
    field_simp [hk1_pos.ne']
    ring
  rw [hmid]
  exact ⟨sub_nonneg.mp (hdiff1 ▸ hnonneg), sub_nonneg.mp (hdiff2 ▸ hnonneg)⟩

/-- `PaperLib.Combinatorics.lonelyRunnerPolyhedron n` is nonempty for every `n : Fin k → ℕ`. -/
theorem lonelyRunnerPolyhedron_nonempty {k : ℕ} (n : Fin k → ℕ) :
    (lonelyRunnerPolyhedron n).Nonempty :=
  ⟨_, neg_half_mem_lonelyRunnerPolyhedron n⟩

/-- Existence of an integer lattice point in `v +ᵥ lonelyRunnerPolyhedron n` (`v : Fin k → ℤ`)
is equivalent to existence of an integer lattice point in `lonelyRunnerPolyhedron n`. -/
theorem exists_int_mem_vadd_lonelyRunnerPolyhedron_iff {k : ℕ} (n : Fin k → ℕ) (v : Fin k → ℤ) :
    (∃ z : Fin k → ℤ,
      (fun i ↦ (z i : ℝ)) ∈ (fun i ↦ (v i : ℝ)) +ᵥ lonelyRunnerPolyhedron n) ↔
      ∃ m : Fin k → ℤ, (fun i ↦ (m i : ℝ)) ∈ lonelyRunnerPolyhedron n := by
  constructor
  · rintro ⟨z, hz⟩
    rw [Set.mem_vadd_set] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    refine ⟨z - v, ?_⟩
    have hxeq : (fun i ↦ ((z - v) i : ℝ)) = x := by
      ext i
      have hi := congrFun hxz i
      simp only [vadd_eq_add, Pi.add_apply, Pi.sub_apply, Int.cast_sub] at hi ⊢
      linarith
    rwa [hxeq]
  · rintro ⟨m, hm⟩
    refine ⟨v + m, Set.mem_vadd_set.mpr ⟨fun i ↦ (m i : ℝ), hm, ?_⟩⟩
    ext i
    simp [vadd_eq_add]

end PolyhedronProperties

/-! ### 3. Beck--Hosten--Schymura lattice-point equivalence -/

section BHSEquiv

private lemma exists_mem_Icc_helly_iff {k : ℕ} (hk : 0 < k) {n : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) (m : Fin k → ℝ) :
    (∃ t : ℝ, ∀ i : Fin k,
      (m i + 1 / ((k : ℝ) + 1)) / (n i : ℝ) ≤ t ∧
        t ≤ (m i + (k : ℝ) / ((k : ℝ) + 1)) / (n i : ℝ)) ↔
      m ∈ lonelyRunnerPolyhedron n := by
  let a : Fin k → ℝ := fun i ↦ (m i + 1 / ((k : ℝ) + 1)) / (n i : ℝ)
  let b : Fin k → ℝ := fun i ↦ (m i + (k : ℝ) / ((k : ℝ) + 1)) / (n i : ℝ)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpair : ∀ i j : Fin k,
      a i ≤ b j ↔ (n j : ℝ) * m i - (n i : ℝ) * m j ≤ (k * (n i : ℝ) - n j) / (k + 1) := by
    intro i j
    have hni : (0 : ℝ) < n i := Nat.cast_pos.mpr (hn i)
    have hnj : (0 : ℝ) < n j := Nat.cast_pos.mpr (hn j)
    dsimp only [a, b]
    rw [div_le_div_iff₀ hni hnj]
    have hlhs :
        (m i + 1 / ((k : ℝ) + 1)) * (n j : ℝ) -
          (m j + (k : ℝ) / ((k : ℝ) + 1)) * (n i : ℝ) =
        ((n j : ℝ) * m i - (n i : ℝ) * m j) - (k * (n i : ℝ) - n j) / (k + 1) := by
      field_simp [hk1_pos.ne']
      ring
    constructor <;> intro h <;> linarith
  have hpair_rev : ∀ i j : Fin k,
      a j ≤ b i ↔ ((n i : ℝ) - k * n j) / (k + 1) ≤ (n j : ℝ) * m i - (n i : ℝ) * m j := by
    intro i j
    rw [hpair j i]
    have hneg : ((n i : ℝ) - k * n j) / (k + 1) = -((k * (n j : ℝ) - n i) / (k + 1)) := by
      ring
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨t, ht⟩
    rw [mem_lonelyRunnerPolyhedron_iff]
    intro i j _
    exact ⟨(hpair_rev i j).mp ((ht j).1.trans (ht i).2),
      (hpair i j).mp ((ht i).1.trans (ht j).2)⟩
  · intro hm
    rw [mem_lonelyRunnerPolyhedron_iff] at hm
    have hab : ∀ i j : Fin k, a i ≤ b j := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hpair i j).mpr (hm i j hij).2
      · have hni : (0 : ℝ) < n i := Nat.cast_pos.mpr (hn i)
        have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
        dsimp only [a, b]
        gcongr
      · exact (hpair_rev j i).mpr (hm j i hji).1
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hne a, fun i ↦ ?_⟩
    exact ⟨Finset.le_sup' a (Finset.mem_univ i),
      Finset.sup'_le hne a fun j _ ↦ hab j i⟩

/-- **Beck--Hosten--Schymura Equivalence**: for positive natural-number speeds `n : Fin k → ℕ`,
`IsLonelyRunner (fun i ↦ (n i : ℝ))` holds if and only if
`PaperLib.Combinatorics.lonelyRunnerPolyhedron n` contains an integer lattice point. -/
theorem isLonelyRunner_iff_exists_int_mem_lonelyRunnerPolyhedron {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) :
    IsLonelyRunner (fun i ↦ (n i : ℝ)) ↔
      ∃ m : Fin k → ℤ, (fun i ↦ (m i : ℝ)) ∈ lonelyRunnerPolyhedron n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun _ ↦ isLonelyRunner_zero _⟩
  · constructor
    · intro hLR
      obtain ⟨t, ht⟩ := isLonelyRunner_iff_exists_isSuitableTime.mp hLR
      rw [isSuitableTime_iff] at ht
      let m : Fin k → ℤ := fun i ↦ ⌊t * (n i : ℝ)⌋
      refine ⟨m, (exists_mem_Icc_helly_iff hk hn (fun i ↦ (m i : ℝ))).mp ⟨t, fun i ↦ ?_⟩⟩
      have hni : (0 : ℝ) < n i := Nat.cast_pos.mpr (hn i)
      have hfrac := ht.2 i
      have hdecomp : (m i : ℝ) + Int.fract (t * (n i : ℝ)) = t * (n i : ℝ) :=
        Int.floor_add_fract (t * (n i : ℝ))
      constructor
      · rw [div_le_iff₀ hni]
        linarith [hfrac.1]
      · rw [le_div_iff₀ hni]
        linarith [hfrac.2]
    · rintro ⟨m, hm⟩
      obtain ⟨t, ht⟩ := (exists_mem_Icc_helly_iff hk hn (fun i ↦ (m i : ℝ))).mpr hm
      rw [isLonelyRunner_iff]
      refine ⟨|t|, abs_nonneg t, fun i ↦ ?_⟩
      have hni : (0 : ℝ) < n i := Nat.cast_pos.mpr (hn i)
      have hl : (m i : ℝ) + 1 / ((k : ℝ) + 1) ≤ t * (n i : ℝ) :=
        (div_le_iff₀ hni).mp (ht i).1
      have hu : t * (n i : ℝ) ≤ (m i : ℝ) + (k : ℝ) / ((k : ℝ) + 1) :=
        (le_div_iff₀ hni).mp (ht i).2
      let r : ℝ := t * (n i : ℝ) - (m i : ℝ)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hr_ge : (1 : ℝ) / (k + 1) ≤ r := by dsimp only [r]; linarith
      have hr_le : r ≤ (k : ℝ) / (k + 1) := by dsimp only [r]; linarith
      have hr_lt1 : r < 1 := by
        have : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one hk1_pos).mpr (by linarith)
        linarith
      have hr_nonneg : 0 ≤ r := le_trans (by positivity) hr_ge
      have hfract_r : Int.fract r = r := Int.fract_eq_self.mpr ⟨hr_nonneg, hr_lt1⟩
      have hdist_r : (1 : ℝ) / (k + 1) ≤ Real.distInt r := by
        rw [inv_succ_le_distInt_iff, hfract_r]
        exact ⟨hr_ge, hr_le⟩
      have hdist_t : Real.distInt (t * (n i : ℝ)) = Real.distInt r := by
        rw [show t * (n i : ℝ) = r + (m i : ℝ) by dsimp only [r]; ring, Real.distInt_add_intCast]
      have hdist_abs : Real.distInt (|t| * (n i : ℝ)) = Real.distInt (t * (n i : ℝ)) := by
        rcases abs_choice t with hpos | hneg
        · rw [hpos]
        · rw [hneg, neg_mul, Real.distInt_neg]
      rw [hdist_abs, hdist_t]
      exact hdist_r

/-- Any integer lattice point in a coordinate slice
`PaperLib.Combinatorics.lonelyRunnerCoordSlice m hm n` lifts by zero-padding to
`PaperLib.Combinatorics.lonelyRunnerPolyhedron n`, establishing
`PaperLib.Combinatorics.IsLonelyRunner` for positive integer speeds `n`. -/
theorem isLonelyRunner_of_exists_int_mem_lonelyRunnerCoordSlice {k m : ℕ} (hm : m ≤ k)
    {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (h : ∃ p : Fin m → ℤ, (fun i ↦ (p i : ℝ)) ∈ lonelyRunnerCoordSlice m hm n) :
    IsLonelyRunner (fun i ↦ (n i : ℝ)) := by
  obtain ⟨p, hp⟩ := h
  refine (isLonelyRunner_iff_exists_int_mem_lonelyRunnerPolyhedron hn).mpr ?_
  let q : Fin k → ℤ := fun i ↦ if hlt : (i : ℕ) < m then p ⟨i, hlt⟩ else 0
  refine ⟨q, ?_⟩
  have hq : (fun i ↦ (q i : ℝ)) = lonelyRunnerZeroExtend hm (fun i ↦ (p i : ℝ)) := by
    ext i
    simp only [q, lonelyRunnerZeroExtend_apply]
    split_ifs <;> simp
  rw [hq]
  exact mem_lonelyRunnerCoordSlice_iff.mp hp

end BHSEquiv

/-! ### 4. Directional width and integer-point existence -/

section DirectionalWidth

private lemma continuous_dotProduct_left {d : ℕ} (a : Fin d → ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ a ⬝ᵥ x) := by
  have heq : (fun x : Fin d → ℝ ↦ a ⬝ᵥ x) = fun x ↦ ∑ i : Fin d, a i * x i := rfl
  rw [heq]
  fun_prop

private lemma bddAbove_dotProduct_image_of_isCompact {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : IsCompact S) (a : Fin d → ℝ) :
    BddAbove ((fun x ↦ a ⬝ᵥ x) '' S) :=
  (hS.image (continuous_dotProduct_left a)).bddAbove

private lemma bddBelow_dotProduct_image_of_isCompact {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : IsCompact S) (a : Fin d → ℝ) :
    BddBelow ((fun x ↦ a ⬝ᵥ x) '' S) :=
  (hS.image (continuous_dotProduct_left a)).bddBelow

/-- Directional width `w_S(a) = sSup ((a ⬝ᵥ ·) '' S) - sInf ((a ⬝ᵥ ·) '' S)` of a subset
`S : Set (Fin d → ℝ)` along `a : Fin d → ℝ`. -/
noncomputable def directionalWidth {d : ℕ} (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) : ℝ :=
  sSup ((fun x ↦ a ⬝ᵥ x) '' S) - sInf ((fun x ↦ a ⬝ᵥ x) '' S)

/-- Definitional equality for `PaperLib.Combinatorics.directionalWidth`. -/
theorem directionalWidth_def {d : ℕ} (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) :
    directionalWidth S a = sSup ((fun x ↦ a ⬝ᵥ x) '' S) - sInf ((fun x ↦ a ⬝ᵥ x) '' S) := by
  rfl

/-- The directional width of the empty set is `0`. -/
@[simp, grind =]
theorem directionalWidth_empty {d : ℕ} (a : Fin d → ℝ) :
    directionalWidth (∅ : Set (Fin d → ℝ)) a = 0 := by
  simp [directionalWidth_def]

/-- The directional width along the zero direction `0` is `0`. -/
@[simp, grind =]
theorem directionalWidth_zero_right {d : ℕ} (S : Set (Fin d → ℝ)) :
    directionalWidth S 0 = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg : ((fun x : Fin d → ℝ ↦ (0 : Fin d → ℝ) ⬝ᵥ x) '' S) = {0} := by
      ext y
      simp only [zero_dotProduct, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, hy.symm⟩⟩
    rw [directionalWidth_def, himg, csSup_singleton, csInf_singleton, sub_self]

/-- The directional width of a singleton set is `0`. -/
@[simp, grind =]
theorem directionalWidth_singleton {d : ℕ} (x a : Fin d → ℝ) :
    directionalWidth ({x} : Set (Fin d → ℝ)) a = 0 := by
  simp [directionalWidth_def]

private lemma neg_dotProduct_image {d : ℕ} (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) :
    ((fun x ↦ (-a) ⬝ᵥ x) '' S) = -((fun x ↦ a ⬝ᵥ x) '' S) := by
  ext y
  simp only [neg_dotProduct, Set.mem_image, Set.mem_neg]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩⟩

/-- Negating the direction vector leaves `PaperLib.Combinatorics.directionalWidth` unchanged. -/
@[simp, grind =]
theorem directionalWidth_neg {d : ℕ} (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) :
    directionalWidth S (-a) = directionalWidth S a := by
  rw [directionalWidth_def, directionalWidth_def, neg_dotProduct_image,
    Real.sSup_neg, Real.sInf_neg]
  ring

/-- Nonnegativity of `PaperLib.Combinatorics.directionalWidth` for subsets bounded along `a`. -/
theorem directionalWidth_nonneg {d : ℕ} {S : Set (Fin d → ℝ)} {a : Fin d → ℝ}
    (hba : BddAbove ((fun x ↦ a ⬝ᵥ x) '' S)) (hbb : BddBelow ((fun x ↦ a ⬝ᵥ x) '' S)) :
    0 ≤ directionalWidth S a := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [directionalWidth_def, sub_nonneg]
    exact (csInf_le hbb ⟨x, hx, rfl⟩).trans (le_csSup hba ⟨x, hx, rfl⟩)

/-- Nonnegativity of `PaperLib.Combinatorics.directionalWidth` for compact subsets. -/
theorem directionalWidth_nonneg_of_isCompact {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : IsCompact S) (a : Fin d → ℝ) :
    0 ≤ directionalWidth S a :=
  directionalWidth_nonneg (bddAbove_dotProduct_image_of_isCompact hS a)
    (bddBelow_dotProduct_image_of_isCompact hS a)

/-- Translation invariance of `PaperLib.Combinatorics.directionalWidth` for subsets bounded along
`a`. -/
theorem directionalWidth_vadd {d : ℕ} {S : Set (Fin d → ℝ)} {a : Fin d → ℝ}
    (hba : BddAbove ((fun x ↦ a ⬝ᵥ x) '' S)) (hbb : BddBelow ((fun x ↦ a ⬝ᵥ x) '' S))
    (v : Fin d → ℝ) :
    directionalWidth (v +ᵥ S) a = directionalWidth S a := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hba_v : BddAbove ((fun x ↦ a ⬝ᵥ x) '' (v +ᵥ S)) := by
      refine ⟨a ⬝ᵥ v + sSup ((fun x ↦ a ⬝ᵥ x) '' S), ?_⟩
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp only
      rw [vadd_eq_add, dotProduct_add]
      linarith [le_csSup hba ⟨x, hx, rfl⟩]
    have hbb_v : BddBelow ((fun x ↦ a ⬝ᵥ x) '' (v +ᵥ S)) := by
      refine ⟨a ⬝ᵥ v + sInf ((fun x ↦ a ⬝ᵥ x) '' S), ?_⟩
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp only
      rw [vadd_eq_add, dotProduct_add]
      linarith [csInf_le hbb ⟨x, hx, rfl⟩]
    have hsup : sSup ((fun x ↦ a ⬝ᵥ x) '' (v +ᵥ S)) =
        a ⬝ᵥ v + sSup ((fun x ↦ a ⬝ᵥ x) '' S) := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ((hne.vadd_set).image _) ?_
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        dsimp only
        rw [vadd_eq_add, dotProduct_add]
        linarith [le_csSup hba ⟨x, hx, rfl⟩]
      · have hle : sSup ((fun x ↦ a ⬝ᵥ x) '' S) ≤
            sSup ((fun x ↦ a ⬝ᵥ x) '' (v +ᵥ S)) - a ⬝ᵥ v := by
          refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          have hx_le := le_csSup hba_v ⟨v +ᵥ x, ⟨x, hx, rfl⟩, rfl⟩
          dsimp only at hx_le
          rw [vadd_eq_add, dotProduct_add] at hx_le
          linarith
        linarith
    have hinf : sInf ((fun x ↦ a ⬝ᵥ x) '' (v +ᵥ S)) =
        a ⬝ᵥ v + sInf ((fun x ↦ a ⬝ᵥ x) '' S) := by
      refine le_antisymm ?_ ?_
      · have hle : sInf ((fun x ↦ a ⬝ᵥ x) '' (v +ᵥ S)) - a ⬝ᵥ v ≤
            sInf ((fun x ↦ a ⬝ᵥ x) '' S) := by
          refine le_csInf (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          have hx_le := csInf_le hbb_v ⟨v +ᵥ x, ⟨x, hx, rfl⟩, rfl⟩
          dsimp only at hx_le
          rw [vadd_eq_add, dotProduct_add] at hx_le
          linarith
        linarith
      · refine le_csInf ((hne.vadd_set).image _) ?_
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        dsimp only
        rw [vadd_eq_add, dotProduct_add]
        linarith [csInf_le hbb ⟨x, hx, rfl⟩]
    rw [directionalWidth_def, directionalWidth_def, hsup, hinf]
    ring

/-- Translation invariance of `PaperLib.Combinatorics.directionalWidth` for compact subsets. -/
theorem directionalWidth_vadd_of_isCompact {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : IsCompact S) (v a : Fin d → ℝ) :
    directionalWidth (v +ᵥ S) a = directionalWidth S a :=
  directionalWidth_vadd (bddAbove_dotProduct_image_of_isCompact hS a)
    (bddBelow_dotProduct_image_of_isCompact hS a) v

/-- Inclusion monotonicity of `PaperLib.Combinatorics.directionalWidth` when the ambient set `T`
is bounded along `a`. -/
theorem directionalWidth_mono {d : ℕ} {S T : Set (Fin d → ℝ)} {a : Fin d → ℝ}
    (hST : S ⊆ T)
    (hba : BddAbove ((fun x ↦ a ⬝ᵥ x) '' T)) (hbb : BddBelow ((fun x ↦ a ⬝ᵥ x) '' T)) :
    directionalWidth S a ≤ directionalWidth T a := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [directionalWidth_empty]
    exact directionalWidth_nonneg hba hbb
  · have hsup := csSup_le_csSup hba (hne.image _) (Set.image_mono hST)
    have hinf := csInf_le_csInf hbb (hne.image _) (Set.image_mono hST)
    rw [directionalWidth_def, directionalWidth_def]
    linarith

/-- Inclusion monotonicity of `PaperLib.Combinatorics.directionalWidth` for subsets of a compact
set. -/
theorem directionalWidth_mono_of_isCompact {d : ℕ} {S T : Set (Fin d → ℝ)}
    (hST : S ⊆ T) (hT : IsCompact T) (a : Fin d → ℝ) :
    directionalWidth S a ≤ directionalWidth T a :=
  directionalWidth_mono hST (bddAbove_dotProduct_image_of_isCompact hT a)
    (bddBelow_dotProduct_image_of_isCompact hT a)

private lemma smul_dotProduct_image {d : ℕ} (S : Set (Fin d → ℝ)) (c : ℝ) (a : Fin d → ℝ) :
    ((fun x ↦ (c • a) ⬝ᵥ x) '' S) = c • ((fun x ↦ a ⬝ᵥ x) '' S) := by
  ext y
  simp only [Set.mem_image, Set.mem_smul_set, smul_dotProduct, smul_eq_mul]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨a ⬝ᵥ x, ⟨x, hx, rfl⟩, hxy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

/-- Scaling the direction vector by `c : ℝ` scales `PaperLib.Combinatorics.directionalWidth` by
`|c|`. -/
theorem directionalWidth_smul_left {d : ℕ} (S : Set (Fin d → ℝ)) (c : ℝ) (a : Fin d → ℝ) :
    directionalWidth S (c • a) = |c| * directionalWidth S a := by
  rw [directionalWidth_def, directionalWidth_def, smul_dotProduct_image]
  rcases le_total 0 c with hc | hc
  · rw [Real.sSup_smul_of_nonneg hc, Real.sInf_smul_of_nonneg hc, abs_of_nonneg hc]
    simp only [smul_eq_mul]
    ring
  · rw [Real.sSup_smul_of_nonpos hc, Real.sInf_smul_of_nonpos hc, abs_of_nonpos hc]
    simp only [smul_eq_mul]
    ring

/-- Scaling a subset `S` by `c : ℝ` scales `PaperLib.Combinatorics.directionalWidth` by `|c|`. -/
theorem directionalWidth_smul_set {d : ℕ} (c : ℝ) (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) :
    directionalWidth (c • S) a = |c| * directionalWidth S a := by
  have himg : (fun x ↦ a ⬝ᵥ x) '' (c • S) = (fun x ↦ (c • a) ⬝ᵥ x) '' S := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [dotProduct_smul, smul_dotProduct]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, by simp [dotProduct_smul, smul_dotProduct]⟩
  rw [directionalWidth_def, himg, ← directionalWidth_def, directionalWidth_smul_left]

/-- On `Fin 2 → ℝ`, `PaperLib.Combinatorics.directionalWidth` coincides with
`ZLattice.planarWidth`. -/
theorem directionalWidth_finTwo_eq_planarWidth (S : Set (Fin 2 → ℝ)) (a : Fin 2 → ℝ) :
    directionalWidth S a = ZLattice.planarWidth S a := by
  rw [directionalWidth_def, ZLattice.planarWidth_def]

/-- Directional width along the `i`-th standard basis vector `Pi.single i 1` equals the spread of
the `i`-th coordinate on `S`. -/
theorem directionalWidth_single {d : ℕ} (S : Set (Fin d → ℝ)) (i : Fin d) :
    directionalWidth S (Pi.single i 1) =
      sSup ((fun x : Fin d → ℝ ↦ x i) '' S) - sInf ((fun x : Fin d → ℝ ↦ x i) '' S) := by
  have hdot : (fun x : Fin d → ℝ ↦ (Pi.single i (1 : ℝ)) ⬝ᵥ x) = fun x ↦ x i := by
    ext x
    change ∑ j : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) j * x j = x i
    rw [Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  rw [directionalWidth_def, hdot]

/-- Any closed real interval `[u, v]` of length `v - u ≥ 1` contains an integer. -/
theorem exists_int_mem_Icc_of_one_le_sub {u v : ℝ} (h : 1 ≤ v - u) :
    ∃ z : ℤ, (z : ℝ) ∈ Set.Icc u v :=
  ⟨⌈u⌉, Int.le_ceil u, by linarith [Int.ceil_lt_add_one u]⟩

/-- Any open real interval `(u, v)` of length `v - u > 1` contains an integer. -/
theorem exists_int_mem_Ioo_of_one_lt_sub {u v : ℝ} (h : 1 < v - u) :
    ∃ z : ℤ, (z : ℝ) ∈ Set.Ioo u v :=
  ⟨⌊u⌋ + 1, by push_cast; linarith [Int.lt_floor_add_one u],
    by push_cast; linarith [Int.floor_le u]⟩

private lemma exists_mem_dotProduct_int_of_between {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS_conv : Convex ℝ S) {a : Fin d → ℝ} {x₁ x₂ : Fin d → ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    {z : ℤ} (hz₁ : a ⬝ᵥ x₁ ≤ (z : ℝ)) (hz₂ : (z : ℝ) ≤ a ⬝ᵥ x₂) :
    ∃ x ∈ S, a ⬝ᵥ x = (z : ℝ) := by
  rcases eq_or_lt_of_le (hz₁.trans hz₂) with heq | hlt
  · exact ⟨x₁, hx₁, le_antisymm hz₁ (heq ▸ hz₂)⟩
  · have hden : 0 < a ⬝ᵥ x₂ - a ⬝ᵥ x₁ := sub_pos.mpr hlt
    let t : ℝ := ((z : ℝ) - a ⬝ᵥ x₁) / (a ⬝ᵥ x₂ - a ⬝ᵥ x₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz₁) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨(1 - t) • x₁ + t • x₂, hS_conv hx₁ hx₂ (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have htd : t * (a ⬝ᵥ x₂ - a ⬝ᵥ x₁) = (z : ℝ) - a ⬝ᵥ x₁ := div_mul_cancel₀ _ hden.ne'
    linarith

/-- If `S : Set (Fin d → ℝ)` is nonempty, compact, and convex with `1 ≤ directionalWidth S a`,
then `S` contains a point `x` with integer pairing `a ⬝ᵥ x ∈ ℤ`. -/
theorem exists_mem_dotProduct_int_of_one_le_directionalWidth {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    {a : Fin d → ℝ} (hw : 1 ≤ directionalWidth S a) :
    ∃ x ∈ S, ∃ z : ℤ, a ⬝ᵥ x = (z : ℝ) := by
  obtain ⟨x_min, hx_min, hmin⟩ :=
    hS_cpt.exists_isMinOn hS_ne (continuous_dotProduct_left a).continuousOn
  obtain ⟨x_max, hx_max, hmax⟩ :=
    hS_cpt.exists_isMaxOn hS_ne (continuous_dotProduct_left a).continuousOn
  have hinf : sInf ((fun x ↦ a ⬝ᵥ x) '' S) = a ⬝ᵥ x_min :=
    le_antisymm (csInf_le (bddBelow_dotProduct_image_of_isCompact hS_cpt a) ⟨x_min, hx_min, rfl⟩)
      (le_csInf (hS_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
  have hsup : sSup ((fun x ↦ a ⬝ᵥ x) '' S) = a ⬝ᵥ x_max :=
    le_antisymm (csSup_le (hS_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))
      (le_csSup (bddAbove_dotProduct_image_of_isCompact hS_cpt a) ⟨x_max, hx_max, rfl⟩)
  rw [directionalWidth_def, hsup, hinf] at hw
  obtain ⟨z, hz⟩ := exists_int_mem_Icc_of_one_le_sub hw
  obtain ⟨x, hx, hxz⟩ := exists_mem_dotProduct_int_of_between hS_conv hx_min hx_max hz.1 hz.2
  exact ⟨x, hx, z, hxz⟩

/-- If `S : Set (Fin d → ℝ)` is nonempty, convex, and bounded along `a` with
`1 < directionalWidth S a`, then `S` contains a point `x` with integer pairing `a ⬝ᵥ x ∈ ℤ`. -/
theorem exists_mem_dotProduct_int_of_one_lt_directionalWidth {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty) {a : Fin d → ℝ}
    (hba : BddAbove ((fun x ↦ a ⬝ᵥ x) '' S)) (hbb : BddBelow ((fun x ↦ a ⬝ᵥ x) '' S))
    (hw : 1 < directionalWidth S a) :
    ∃ x ∈ S, ∃ z : ℤ, a ⬝ᵥ x = (z : ℝ) := by
  rw [directionalWidth_def] at hw
  obtain ⟨z, hz1, hz2⟩ := exists_int_mem_Ioo_of_one_lt_sub hw
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := (csInf_lt_iff hbb (hS_ne.image _)).mp hz1
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_gt⟩ := (lt_csSup_iff hba (hS_ne.image _)).mp hz2
  obtain ⟨x, hx, hxz⟩ := exists_mem_dotProduct_int_of_between hS_conv hx₁ hx₂ hx₁_lt.le hx₂_gt.le
  exact ⟨x, hx, z, hxz⟩

/-- If `S : Set (Fin 2 → ℝ)` is nonempty, compact, and convex with
`1 ≤ directionalWidth S (Pi.single 1 1)`, and every nonempty horizontal integer section
`{x ∈ S | x 1 = (y : ℝ)}` has width at least `1` along `Pi.single 0 1`, then `S` contains an
integer lattice point `Fin 2 → ℤ`. -/
theorem exists_int_vec_mem_finTwo_of_directionalWidth {S : Set (Fin 2 → ℝ)}
    (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    (hw2 : 1 ≤ directionalWidth S (Pi.single 1 1))
    (hw1 : ∀ y : ℤ, {x ∈ S | x 1 = (y : ℝ)}.Nonempty →
      1 ≤ directionalWidth {x ∈ S | x 1 = (y : ℝ)} (Pi.single 0 1)) :
    ∃ z : Fin 2 → ℤ, (fun i ↦ (z i : ℝ)) ∈ S := by
  obtain ⟨x₀, hx₀, y, hy₀⟩ :=
    exists_mem_dotProduct_int_of_one_le_directionalWidth hS_cpt hS_conv hS_ne hw2
  have hy₀' : x₀ 1 = (y : ℝ) := by
    simpa [dotProduct] using hy₀
  let Sy : Set (Fin 2 → ℝ) := {x ∈ S | x 1 = (y : ℝ)}
  have hSy_ne : Sy.Nonempty := ⟨x₀, hx₀, hy₀'⟩
  have hSy_eq : Sy = S ∩ {x : Fin 2 → ℝ | x 1 = (y : ℝ)} := rfl
  have hSy_cpt : IsCompact Sy :=
    hS_cpt.inter_right (isClosed_eq (continuous_apply 1) continuous_const)
  have hSy_conv : Convex ℝ Sy := by
    rw [hSy_eq]
    refine hS_conv.inter fun x hx x' hx' a b _ _ hab ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hx' ⊢
    rw [hx, hx']
    linear_combination (y : ℝ) * hab
  obtain ⟨x₁, hx₁, xInt, hx₁_int⟩ :=
    exists_mem_dotProduct_int_of_one_le_directionalWidth hSy_cpt hSy_conv hSy_ne (hw1 y hSy_ne)
  have hx₁_0 : x₁ 0 = (xInt : ℝ) := by
    simpa [dotProduct] using hx₁_int
  refine ⟨![xInt, y], ?_⟩
  have heq : (fun i : Fin 2 ↦ ((![xInt, y] i : ℤ) : ℝ)) = x₁ := by
    ext i
    fin_cases i
    · simp [hx₁_0]
    · simp [hx₁.2]
  rw [heq]
  exact hx₁.1

end DirectionalWidth

/-! ### 5. Concrete polyhedral witnesses -/

section Witnesses

private theorem zero_mem_lonelyRunnerPolyhedron_finTwo_two_one :
    (0 : Fin 2 → ℝ) ∈ lonelyRunnerPolyhedron ![2, 1] := by
  rw [mem_lonelyRunnerPolyhedron_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  norm_num

private theorem zero_mem_proj_notMem_coordSlice_witness :
    (0 : Fin 2 → ℝ) ∈ lonelyRunnerProj (by decide : 2 ≤ 4) ''
      lonelyRunnerPolyhedron ![10, 10, 4, 1] ∧
    (0 : Fin 2 → ℝ) ∉ lonelyRunnerCoordSlice 2 (by decide) ![10, 10, 4, 1] := by
  constructor
  · refine ⟨![0, 0, 0, -(1 / 4 : ℝ)], ?_, ?_⟩
    · rw [mem_lonelyRunnerPolyhedron_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
    · ext i
      fin_cases i <;> simp [lonelyRunnerProj_apply]
  · intro hmem
    have h03 := (mem_lonelyRunnerPolyhedron_iff.mp (mem_lonelyRunnerCoordSlice_iff.mp hmem))
      0 3 (by decide)
    simp [lonelyRunnerZeroExtend_apply] at h03
    norm_num at h03

private theorem not_exists_int_lift_finFour_witness :
    ∀ y : Fin 2 → ℤ, ![0, 0, (y 0 : ℝ), (y 1 : ℝ)] ∉ lonelyRunnerPolyhedron ![10, 10, 4, 1] := by
  intro y hy
  have h03 := (mem_lonelyRunnerPolyhedron_iff.mp hy) 0 3 (by decide)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_three] at h03
  norm_num at h03
  have hy1 : (-39 : ℤ) ≤ 50 * y 1 ∧ 50 * y 1 ≤ -6 := by
    exact_mod_cast (⟨by linarith [h03.2], by linarith [h03.1]⟩ :
      (-39 : ℝ) ≤ 50 * (y 1 : ℝ) ∧ 50 * (y 1 : ℝ) ≤ -6)
  omega

end Witnesses

end PaperLib.Combinatorics
