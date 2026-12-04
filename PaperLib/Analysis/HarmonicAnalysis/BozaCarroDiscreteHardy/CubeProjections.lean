/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.LatticeCubes
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform-Norm Polynomial Gram–Schmidt Projections on Discrete Cubes in `ℤ^n`

Foundational polynomial-projection infrastructure on `ℤ^n` (`Fin n → ℤ`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Gram–Schmidt polynomial projection (`PaperLib.BozaCarroDiscreteHardy.discreteCubePolyProj`)**:
  orthogonal
  projection onto lattice polynomials of total degree `≤ s` over `discreteCube a L` (`L ≥ 1`),
  explicit Gram–Schmidt orthonormal expansion (`discreteCubePolyProj_eqOn_sum_gramSchmidt`),
  annihilation of polynomial moments by `f - π_Q^{(s)} f`, and the uniform `ℓ¹(Q) → ℓ^∞(Q)` and
  `ℓ^q(Q) → ℓ^q(Q)` bounds (`exists_discreteCubePolyProj_norm_le`,
  `exists_discreteCubePolyProj_eLpNorm_le`), proved via a 1D compact-sphere Riemann-sum Markov
  inequality, dimensional induction, and `ℓ²` self-adjoint duality.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.toCubeL2`, `PaperLib.BozaCarroDiscreteHardy.toCubeL2Linear`,
  `PaperLib.BozaCarroDiscreteHardy.cubePolySubmodule`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCubePolyProj`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.discreteCubePolyProj_mem_polySubmodule`,
  `PaperLib.BozaCarroDiscreteHardy.sum_mul_sub_discreteCubePolyProj_eq_zero`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCubePolyProj_eqOn_sum_gramSchmidt`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteCubePolyProj_norm_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteCubePolyProj_eLpNorm_le`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Orthogonal Polynomial Projections on Discrete Cubes -/

section PolynomialProjections

/-- Restricting `f : (Fin n → ℤ) → ℂ` to `EuclideanSpace ℂ ↥Q`. -/
@[expose] def toCubeL2 {n : ℕ} (Q : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ) :
    EuclideanSpace ℂ ↥Q :=
  WithLp.toLp 2 (fun j : ↥Q ↦ f j.1)

/-- Coordinate evaluation of `toCubeL2 Q f` at a site `j ∈ Q`. -/
theorem toCubeL2_apply {n : ℕ} (Q : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ)
    (j : ↥Q) : (toCubeL2 Q f) j = f j.1 := rfl

/-- Restricting the zero lattice function gives `0`. -/
@[simp] theorem toCubeL2_zero {n : ℕ} (Q : Finset (Fin n → ℤ)) :
    toCubeL2 Q (0 : (Fin n → ℤ) → ℂ) = 0 := by ext j; rfl

/-- Restriction to `EuclideanSpace ℂ ↥Q` distributes over addition. -/
@[simp] theorem toCubeL2_add {n : ℕ} (Q : Finset (Fin n → ℤ)) (f g : (Fin n → ℤ) → ℂ) :
    toCubeL2 Q (f + g) = toCubeL2 Q f + toCubeL2 Q g := by ext j; rfl

/-- Restriction to `EuclideanSpace ℂ ↥Q` commutes with negation. -/
@[simp] theorem toCubeL2_neg {n : ℕ} (Q : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ) :
    toCubeL2 Q (-f) = -toCubeL2 Q f := by ext j; rfl

/-- Restriction to `EuclideanSpace ℂ ↥Q` distributes over subtraction. -/
@[simp] theorem toCubeL2_sub {n : ℕ} (Q : Finset (Fin n → ℤ)) (f g : (Fin n → ℤ) → ℂ) :
    toCubeL2 Q (f - g) = toCubeL2 Q f - toCubeL2 Q g := by ext j; rfl

/-- Restriction to `EuclideanSpace ℂ ↥Q` commutes with scalar multiplication. -/
@[simp] theorem toCubeL2_smul {n : ℕ} (Q : Finset (Fin n → ℤ)) (c : ℂ) (f : (Fin n → ℤ) → ℂ) :
    toCubeL2 Q (c • f) = c • toCubeL2 Q f := by ext j; rfl

private lemma norm_sq_toCubeL2 {n : ℕ} (Q : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ) :
    ‖toCubeL2 Q f‖ ^ 2 = ∑ j ∈ Q, ‖f j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort Q fun j ↦ ‖f j‖ ^ 2]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [toCubeL2]

private lemma norm_toCubeL2_le_sum {n : ℕ} (Q : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ) :
    ‖toCubeL2 Q f‖ ≤ ∑ j ∈ Q, ‖f j‖ := by
  have hsq : ‖toCubeL2 Q f‖ ^ 2 ≤ (∑ j ∈ Q, ‖f j‖) ^ 2 := by
    rw [norm_sq_toCubeL2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Linear map restricting lattice functions to `EuclideanSpace ℂ ↥Q`. -/
@[expose] noncomputable def toCubeL2Linear {n : ℕ} (Q : Finset (Fin n → ℤ)) :
    ((Fin n → ℤ) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ↥Q where
  toFun := toCubeL2 Q
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl

/-- Submodule of `EuclideanSpace ℂ ↥(discreteCube a L)` formed by restrictions of degree-`≤ s`
polynomials. -/
@[expose] noncomputable def cubePolySubmodule {n : ℕ} (a : Fin n → ℤ) (L s : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ ↥(discreteCube a L)) :=
  (polySubmodule n s).map (toCubeL2Linear (discreteCube a L))

/-- Definitional equation for `cubePolySubmodule`. -/
theorem cubePolySubmodule_def {n : ℕ} (a : Fin n → ℤ) (L s : ℕ) :
    cubePolySubmodule a L s = (polySubmodule n s).map (toCubeL2Linear (discreteCube a L)) := rfl

private noncomputable instance instHasOrthogonalProjectionCubePoly {n : ℕ} (a : Fin n → ℤ)
    (L s : ℕ) : (cubePolySubmodule a L s).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (cubePolySubmodule a L s)

/-- Orthogonal projection of `f : (Fin n → ℤ) → ℂ` onto degree-`≤ s` lattice polynomials on
`discreteCube a L`, lifted to a global polynomial in `polySubmodule n s`. -/
noncomputable def discreteCubePolyProj {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    (f : (Fin n → ℤ) → ℂ) : (Fin n → ℤ) → ℂ :=
  let v := (cubePolySubmodule a L s).starProjection (toCubeL2 (discreteCube a L) f)
  have hv : v ∈ cubePolySubmodule a L s := Submodule.starProjection_apply_mem _ _
  Classical.choose ((Submodule.mem_map).mp hv)

/-- `discreteCubePolyProj a L s f` belongs to `polySubmodule n s`. -/
theorem discreteCubePolyProj_mem_polySubmodule {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    (f : (Fin n → ℤ) → ℂ) : discreteCubePolyProj a L s f ∈ polySubmodule n s :=
  (Classical.choose_spec
    ((Submodule.mem_map).mp (Submodule.starProjection_apply_mem (cubePolySubmodule a L s)
      (toCubeL2 (discreteCube a L) f)))).1

/-- `discreteCubePolyProj a L s f` is a lattice polynomial of total degree at most `s`. -/
theorem isPolyOfDeg_discreteCubePolyProj {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    (f : (Fin n → ℤ) → ℂ) : IsPolyOfDeg s (discreteCubePolyProj a L s f) :=
  discreteCubePolyProj_mem_polySubmodule a L s f

/-- On `discreteCube a L`, `discreteCubePolyProj a L s f` agrees with the orthogonal projection. -/
theorem discreteCubePolyProj_eqOn {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    (f : (Fin n → ℤ) → ℂ) {j : Fin n → ℤ} (hj : j ∈ discreteCube a L) :
    discreteCubePolyProj a L s f j =
      ((cubePolySubmodule a L s).starProjection (toCubeL2 (discreteCube a L) f)) ⟨j, hj⟩ := by
  have hspec := (Classical.choose_spec
    ((Submodule.mem_map).mp (Submodule.starProjection_apply_mem (cubePolySubmodule a L s)
      (toCubeL2 (discreteCube a L) f)))).2
  exact congrArg (fun u : EuclideanSpace ℂ ↥(discreteCube a L) ↦ u ⟨j, hj⟩) hspec

/-- Polynomial moment cancellation on `discreteCube a L`: `f - π_Q^{(s)} f` annihilates every
lattice polynomial `P` of degree `≤ s` over `discreteCube a L`. -/
theorem sum_mul_sub_discreteCubePolyProj_eq_zero {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    (f : (Fin n → ℤ) → ℂ) {P : (Fin n → ℤ) → ℂ} (hP : IsPolyOfDeg s P) :
    ∑ j ∈ discreteCube a L, P j * (f j - discreteCubePolyProj a L s f j) = 0 := by
  have hmem : toCubeL2 (discreteCube a L) (fun j ↦ star (P j)) ∈ cubePolySubmodule a L s := by
    obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp hP
    refine Submodule.mem_map.mpr ⟨fun j ↦ ∑ β ∈ polyIdxFinset n s, star (c β) * multiPow j β,
      isPolyOfDeg_iff.mpr ⟨fun β ↦ star (c β), rfl⟩, ?_⟩
    ext ⟨j, hj⟩
    simp only [toCubeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, toCubeL2_apply, star_sum,
      star_mul']
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    simp [multiPow_def, star_prod, star_pow]
  have horth := Submodule.starProjection_inner_eq_zero (K := cubePolySubmodule a L s)
    (toCubeL2 (discreteCube a L) f) (toCubeL2 (discreteCube a L) (fun j ↦ star (P j))) hmem
  have horth' : ⟪toCubeL2 (discreteCube a L) (fun j ↦ star (P j)),
      toCubeL2 (discreteCube a L) f -
        (cubePolySubmodule a L s).starProjection (toCubeL2 (discreteCube a L) f)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  rw [PiLp.inner_apply] at horth'
  rw [← Finset.sum_coe_sort (discreteCube a L)
    fun j ↦ P j * (f j - discreteCubePolyProj a L s f j)]
  have heq :
      (∑ j : ↥(discreteCube a L),
          inner ℂ (toCubeL2 (discreteCube a L) (fun k ↦ star (P k)) j)
            ((toCubeL2 (discreteCube a L) f -
              (cubePolySubmodule a L s).starProjection (toCubeL2 (discreteCube a L) f)) j)) =
        ∑ j : ↥(discreteCube a L), P j.1 * (f j.1 - discreteCubePolyProj a L s f j.1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [toCubeL2_apply, PiLp.sub_apply, inner, star_star]
    rw [discreteCubePolyProj_eqOn a L s f j.2, Subtype.coe_eta]
    exact mul_comm _ _
  rw [← heq]
  exact horth'

/-- On `discreteCube a L`, `discreteCubePolyProj a L s` fixes any polynomial of degree `≤ s`. -/
theorem discreteCubePolyProj_eqOn_of_isPolyOfDeg {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    {P : (Fin n → ℤ) → ℂ} (hP : IsPolyOfDeg s P) {j : Fin n → ℤ} (hj : j ∈ discreteCube a L) :
    discreteCubePolyProj a L s P j = P j := by
  have hmem : toCubeL2 (discreteCube a L) P ∈ cubePolySubmodule a L s :=
    Submodule.mem_map.mpr ⟨P, hP, rfl⟩
  rw [discreteCubePolyProj_eqOn a L s P hj]
  have hfix := Submodule.starProjection_mem_subspace_eq_self ⟨toCubeL2 (discreteCube a L) P, hmem⟩
  exact congrArg (fun u : EuclideanSpace ℂ ↥(discreteCube a L) ↦ u ⟨j, hj⟩) hfix

/-- Gram–Schmidt orthonormal basis representation of `discreteCubePolyProj a L s`. -/
theorem discreteCubePolyProj_eqOn_sum_gramSchmidt {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    (f : (Fin n → ℤ) → ℂ) {j : Fin n → ℤ} (hj : j ∈ discreteCube a L) :
    let e := (polyIdxFinset n s).equivFin.symm
    let u : Fin (polyIdxFinset n s).card → EuclideanSpace ℂ ↥(discreteCube a L) :=
      fun idx ↦ toCubeL2 (discreteCube a L) (fun k ↦ multiPow k (e idx).1)
    let gs := fun idx ↦ InnerProductSpace.gramSchmidtNormed ℂ u idx
    discreteCubePolyProj a L s f j =
      ∑ idx : Fin (polyIdxFinset n s).card,
        ⟪gs idx, toCubeL2 (discreteCube a L) f⟫_ℂ * (gs idx) ⟨j, hj⟩ := by
  classical
  let Q := discreteCube a L
  let e := (polyIdxFinset n s).equivFin.symm
  let u : Fin (polyIdxFinset n s).card → EuclideanSpace ℂ ↥Q :=
    fun idx ↦ toCubeL2 Q (fun k ↦ multiPow k (e idx).1)
  let gs := fun idx ↦ InnerProductSpace.gramSchmidtNormed ℂ u idx
  have hspan : Submodule.span ℂ (Set.range gs) = cubePolySubmodule a L s := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt,
      cubePolySubmodule_def, polySubmodule_def, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨idx, rfl⟩
      exact ⟨fun k ↦ multiPow k (e idx).1, ⟨(e idx).1, (e idx).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      refine ⟨(polyIdxFinset n s).equivFin ⟨β, hβ⟩, ?_⟩
      simp [e, u, toCubeL2Linear, Q]
  let S : EuclideanSpace ℂ ↥Q := ∑ idx : Fin (polyIdxFinset n s).card,
    ⟪gs idx, toCubeL2 Q f⟫_ℂ • gs idx
  have hS_mem : S ∈ cubePolySubmodule a L s := by
    rw [← hspan]
    refine Submodule.sum_mem _ fun idx _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  have horth_gs : Orthonormal ℂ (fun idx : {idx | gs idx ≠ 0} ↦ gs idx.1) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal' u
  have hS_orth : ∀ w ∈ cubePolySubmodule a L s, ⟪toCubeL2 Q f - S, w⟫_ℂ = 0 := by
    rw [← hspan]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨idx₀, rfl⟩
      by_cases h0 : gs idx₀ = 0
      · simp [h0]
      rw [inner_sub_left]
      have hinner_S : ⟪S, gs idx₀⟫_ℂ = ⟪toCubeL2 Q f, gs idx₀⟫_ℂ := by
        dsimp only [S]
        rw [sum_inner, Finset.sum_eq_single idx₀]
        · rw [inner_smul_left, starRingEnd_apply]
          have hnorm : ‖gs idx₀‖ = 1 :=
            InnerProductSpace.gramSchmidtNormed_unit_length' h0
          rw [inner_self_eq_norm_sq_to_K, hnorm]
          simp [inner_conj_symm]
        · intro idx _ hne
          rw [inner_smul_left]
          by_cases hidx0 : gs idx = 0
          · simp [hidx0]
          · have hne' : (⟨idx, hidx0⟩ : {idx | gs idx ≠ 0}) ≠ ⟨idx₀, h0⟩ := by
              intro heq; exact hne (congrArg Subtype.val heq)
            have ho := horth_gs.2 hne'
            simp only at ho
            rw [ho, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ idx₀))
      rw [hinner_S, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hproj_eq := Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := cubePolySubmodule a L s) hS_mem hS_orth
  rw [discreteCubePolyProj_eqOn a L s f hj, hproj_eq]
  simp [S, Finset.sum_apply, smul_eq_mul, Q, e, u, gs]

/-! #### Uniform `ℓ¹ → ℓ^∞` and `ℓ^q → ℓ^q` Bounds -/

section UniformMarkovProjection

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, Polynomial.eval_add, ih]

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Polynomial.coeff_add, Finset.sum_insert hi, ih]

private lemma continuous_finset_sum_complex {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma riemann_sum_poly_sq_diff_le (s L : ℕ) (hL : 1 ≤ L) (c : Fin (s + 1) → ℂ)
    (hc : ∑ k : Fin (s + 1), ‖c k‖ ^ 2 = 1) :
    |((L : ℝ)⁻¹ * ∑ r ∈ Finset.range L, ‖∑ k : Fin (s + 1), c k * ((r : ℂ) / L) ^ k.1‖ ^ 2) -
        ∫ t in (0 : ℝ)..1, ‖∑ k : Fin (s + 1), c k * (t : ℂ) ^ k.1‖ ^ 2| ≤
      2 * ((s : ℝ) + 1) ^ 2 / L := by
  let q : ℝ → ℂ := fun t ↦ ∑ k : Fin (s + 1), c k * (t : ℂ) ^ k.1
  let g : ℝ → ℝ := fun t ↦ ‖q t‖ ^ 2
  have hc_sum_le : ∑ k : Fin (s + 1), ‖c k‖ ≤ √((s : ℝ) + 1) := by
    have hsq : (∑ k : Fin (s + 1), ‖c k‖) ^ 2 ≤ ((s : ℝ) + 1) * ∑ k : Fin (s + 1), ‖c k‖ ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (s + 1))))
        (f := fun k ↦ ‖c k‖)
      simpa [Nat.cast_add, Nat.cast_one] using hcs
    rw [hc, mul_one] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ‖q t‖ ≤ √((s : ℝ) + 1) := fun t ht ↦ by
    calc
      ‖q t‖ ≤ ∑ k : Fin (s + 1), ‖c k * (t : ℂ) ^ k.1‖ := norm_sum_le _ _
      _ = ∑ k : Fin (s + 1), ‖c k‖ * |t| ^ k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ k : Fin (s + 1), ‖c k‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ht1)
      _ ≤ √((s : ℝ) + 1) := hc_sum_le
  let q' : ℝ → ℂ := fun t ↦ ∑ k : Fin (s + 1), (k.1 : ℂ) * c k * (t : ℂ) ^ (k.1 - 1)
  have hderiv_q : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦ by
    have hterm : ∀ k : Fin (s + 1),
        HasDerivAt (fun x : ℝ ↦ c k * (x : ℂ) ^ k.1)
          ((k.1 : ℂ) * c k * (t : ℂ) ^ (k.1 - 1)) t := fun k ↦ by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp [hk0, hasDerivAt_const]
      · have hpow0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ k.1)
            (((k.1 : ℕ) : ℂ) * (t : ℂ) ^ (k.1 - 1) * 1) t := hpow0.pow k.1
        have hmul := hpow.const_mul (c k)
        convert hmul using 1
        ring
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    have hfun : (∑ k : Fin (s + 1), fun x : ℝ ↦ c k * (x : ℂ) ^ k.1) = q := by
      ext x; simp [q, Finset.sum_apply]
    rw [hfun] at hsum
    simpa [q', Finset.sum_apply] using hsum
  have hq'_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ‖q' t‖ ≤ (s : ℝ) * √((s : ℝ) + 1) := fun t ht ↦ by
    calc
      ‖q' t‖ ≤ ∑ k : Fin (s + 1), ‖(k.1 : ℂ) * c k * (t : ℂ) ^ (k.1 - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin (s + 1), (s : ℝ) * ‖c k‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast,
          Real.norm_eq_abs]
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have hks : (k.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.2
        calc
          (k.1 : ℝ) * ‖c k‖ * |t| ^ (k.1 - 1) ≤ (k.1 : ℝ) * ‖c k‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) ht1) (by positivity)
          _ ≤ (s : ℝ) * ‖c k‖ := by rw [mul_one]; gcongr
      _ = (s : ℝ) * ∑ k : Fin (s + 1), ‖c k‖ := by rw [← Finset.mul_sum]
      _ ≤ (s : ℝ) * √((s : ℝ) + 1) := mul_le_mul_of_nonneg_left hc_sum_le (Nat.cast_nonneg s)
  have hg_lip : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      |g a - g b| ≤ 2 * ((s : ℝ) + 1) ^ 2 * |a - b| := by
    intro a b ha hb
    have hq_diff : ‖q a - q b‖ ≤ (s : ℝ) * √((s : ℝ) + 1) * |a - b| := by
      have hcon : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
      have hmvt := hcon.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (hderiv_q x).hasDerivWithinAt)
        (fun x hx ↦ hq'_bdd x hx) hb ha
      simpa [Real.norm_eq_abs] using hmvt
    have hsum_q : ‖q a‖ + ‖q b‖ ≤ 2 * √((s : ℝ) + 1) := by
      linarith [hq_bdd a ha, hq_bdd b hb]
    have hdiff_sq : |‖q a‖ ^ 2 - ‖q b‖ ^ 2| = |‖q a‖ - ‖q b‖| * (‖q a‖ + ‖q b‖) := by
      rw [show ‖q a‖ ^ 2 - ‖q b‖ ^ 2 = (‖q a‖ - ‖q b‖) * (‖q a‖ + ‖q b‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      |g a - g b| = |‖q a‖ - ‖q b‖| * (‖q a‖ + ‖q b‖) := hdiff_sq
      _ ≤ ‖q a - q b‖ * (‖q a‖ + ‖q b‖) :=
        mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (q a) (q b)) (by positivity)
      _ ≤ ((s : ℝ) * √((s : ℝ) + 1) * |a - b|) * (2 * √((s : ℝ) + 1)) :=
        mul_le_mul hq_diff hsum_q (by positivity) (by positivity)
      _ = 2 * (s : ℝ) * (√((s : ℝ) + 1) ^ 2) * |a - b| := by ring
      _ = 2 * (s : ℝ) * ((s : ℝ) + 1) * |a - b| := by
        rw [Real.sq_sqrt (by positivity)]
      _ ≤ 2 * ((s : ℝ) + 1) ^ 2 * |a - b| := by
        have hle : (s : ℝ) ≤ (s : ℝ) + 1 := by linarith
        nlinarith [abs_nonneg (a - b)]
  have hg_cont : Continuous g := by
    have hqc : Continuous q := continuous_finset_sum_complex Finset.univ fun k _ ↦
      continuous_const.mul (Complex.continuous_ofReal.pow k.1)
    exact (continuous_norm.comp hqc).pow 2
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpart :
      (∫ t in (0 : ℝ)..1, g t) =
        ∑ r ∈ Finset.range L, ∫ t in ((r : ℝ) / L)..(((r + 1 : ℕ) : ℝ) / L), g t := by
    have hsplit : ∀ M : ℕ, M ≤ L →
        (∫ t in (0 : ℝ)..((M : ℝ) / L), g t) =
          ∑ r ∈ Finset.range M, ∫ t in ((r : ℝ) / L)..(((r + 1 : ℕ) : ℝ) / L), g t := by
      intro M _
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    simpa [div_self hLpos.ne'] using hsplit L le_rfl
  have hdiff_eq :
      (L : ℝ)⁻¹ * ∑ r ∈ Finset.range L, g ((r : ℝ) / L) - ∫ t in (0 : ℝ)..1, g t =
        ∑ r ∈ Finset.range L,
          (∫ t in ((r : ℝ) / L)..(((r + 1 : ℕ) : ℝ) / L), (g ((r : ℝ) / L) - g t)) := by
    rw [hpart, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlen : (((r + 1 : ℕ) : ℝ) / L) - ((r : ℝ) / L) = (L : ℝ)⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one]
      field_simp; ring
    have hc_int :
        (∫ _t in ((r : ℝ) / L)..(((r + 1 : ℕ) : ℝ) / L), g ((r : ℝ) / L)) =
          (L : ℝ)⁻¹ * g ((r : ℝ) / L) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [← hc_int, intervalIntegral.integral_sub intervalIntegrable_const
      (hg_cont.intervalIntegrable _ _)]
  have hmain :
      |(L : ℝ)⁻¹ * ∑ r ∈ Finset.range L, g ((r : ℝ) / L) - ∫ t in (0 : ℝ)..1, g t| ≤
        2 * ((s : ℝ) + 1) ^ 2 / L := by
    rw [hdiff_eq]
    calc
      |∑ r ∈ Finset.range L,
          ∫ t in ((r : ℝ) / L)..(((r + 1 : ℕ) : ℝ) / L), (g ((r : ℝ) / L) - g t)|
        ≤ ∑ r ∈ Finset.range L,
            |∫ t in ((r : ℝ) / L)..(((r + 1 : ℕ) : ℝ) / L), (g ((r : ℝ) / L) - g t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range L, 2 * ((s : ℝ) + 1) ^ 2 / (L : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have ha_le_b : (r : ℝ) / L ≤ ((r + 1 : ℕ) : ℝ) / L := by
          gcongr; exact_mod_cast Nat.le_succ r
        have hr0 : (0 : ℝ) ≤ (r : ℝ) / L := div_nonneg (Nat.cast_nonneg r) hLpos.le
        have hr1 : ((r + 1 : ℕ) : ℝ) / L ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr) hLpos.le
        have hterm_le : ∀ t ∈ Icc ((r : ℝ) / L) (((r + 1 : ℕ) : ℝ) / L),
            |g ((r : ℝ) / L) - g t| ≤ 2 * ((s : ℝ) + 1) ^ 2 / (L : ℝ) := fun t ht ↦ by
          have hdt : |(r : ℝ) / L - t| ≤ (L : ℝ)⁻¹ := by
            rw [abs_le]
            have hsub : ((r + 1 : ℕ) : ℝ) / L - (r : ℝ) / L = (L : ℝ)⁻¹ := by
              rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
            constructor <;> linarith [ht.1, ht.2]
          have hmem_r : (r : ℝ) / L ∈ Icc (0 : ℝ) 1 := ⟨hr0, (ha_le_b.trans hr1)⟩
          have hmem_t : t ∈ Icc (0 : ℝ) 1 := ⟨hr0.trans ht.1, ht.2.trans hr1⟩
          exact (hg_lip hmem_r hmem_t).trans
            ((mul_le_mul_of_nonneg_left hdt (by positivity)).trans_eq (by ring))
        have hint_abs := intervalIntegral.abs_integral_le_integral_abs
          (μ := volume) (f := fun t ↦ g ((r : ℝ) / L) - g t) ha_le_b
        have hmono := intervalIntegral.integral_mono_on (μ := volume) ha_le_b
          ((continuous_const.sub hg_cont).abs.intervalIntegrable _ _)
          intervalIntegrable_const hterm_le
        have hconst : (∫ _t in ((r : ℝ) / L)..(((r + 1 : ℕ) : ℝ) / L),
            2 * ((s : ℝ) + 1) ^ 2 / (L : ℝ)) = 2 * ((s : ℝ) + 1) ^ 2 / (L : ℝ) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hsub : ((r + 1 : ℕ) : ℝ) / L - (r : ℝ) / L = (L : ℝ)⁻¹ := by
            rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
          rw [hsub]; ring
        exact hint_abs.trans (hmono.trans_eq hconst)
      _ = 2 * ((s : ℝ) + 1) ^ 2 / L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
  simpa [g, q] using hmain

private lemma eq_zero_of_sphere_poly_eval_zero (s : ℕ) (c : EuclideanSpace ℂ (Fin (s + 1)))
    (S_pts : Finset ℝ) (hcard : s + 1 ≤ S_pts.card)
    (heval : ∀ t ∈ S_pts, (∑ k : Fin (s + 1), c k * (t : ℂ) ^ k.1) = 0) :
    c = 0 := by
  let q : Polynomial ℂ := ∑ k : Fin (s + 1), Polynomial.C (c k) * Polynomial.X ^ k.1
  have hq_deg : q.natDegree ≤ s := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (c k) k.1).trans (Nat.lt_succ_iff.mp k.2)
  have hq_zero : q = 0 := by
    by_contra hne
    let rootsC : Finset ℂ := S_pts.image (fun t : ℝ ↦ (t : ℂ))
    have hsub : rootsC ⊆ q.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)
      simp only [Polynomial.IsRoot, q, eval_finset_sum_poly]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact heval t ht
    have hrc : S_pts.card ≤ q.natDegree := by
      have hinj : rootsC.card = S_pts.card :=
        Finset.card_image_of_injective _ Complex.ofReal_injective
      rw [← hinj]
      exact (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q))
    omega
  ext k
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff k.1) hq_zero
  simp only [q, coeff_finset_sum_poly, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j _ hne
    have hne1 : k.1 ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
    simp [hne1]
  · intro hm; exact False.elim (hm (Finset.mem_univ k))

/-- Uniform 1D discrete polynomial Markov inequality on `{0, ..., L - 1}` for `L ≥ s + 1`. -/
theorem exists_discrete_poly_1d_markov (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), s + 1 ≤ L → ∀ (p : Polynomial ℂ), p.natDegree ≤ s →
      ∀ r : ℕ, r < L →
        ‖p.eval (r : ℂ)‖ ≤
          C * √((L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ‖p.eval (m : ℂ)‖ ^ 2) := by
  classical
  let S : Set (EuclideanSpace ℂ (Fin (s + 1))) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
  let F : EuclideanSpace ℂ (Fin (s + 1)) → ℝ := fun c ↦
    ∫ t in (0 : ℝ)..1, ‖∑ k : Fin (s + 1), c k * (t : ℂ) ^ k.1‖ ^ 2
  have hF_cont : Continuous F := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (c : EuclideanSpace ℂ (Fin (s + 1))) (t : ℝ) ↦
        ‖∑ k : Fin (s + 1), c k * (t : ℂ) ^ k.1‖ ^ 2) ?_ 0 1
    have hq : Continuous (fun p : EuclideanSpace ℂ (Fin (s + 1)) × ℝ ↦
        ∑ k : Fin (s + 1), p.1 k * (p.2 : ℂ) ^ k.1) :=
      continuous_finset_sum_complex Finset.univ fun k _ ↦
        ((PiLp.continuous_apply 2 _ k).comp continuous_fst).mul
          ((Complex.continuous_ofReal.comp continuous_snd).pow k.1)
    exact (continuous_norm.comp hq).pow 2
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hS_comp.exists_isMinOn hS_ne hF_cont.continuousOn
  let lam : ℝ := F c₀
  have hlam_pos : 0 < lam := by
    have hnonneg : ∀ t : ℝ, 0 ≤ ‖∑ k : Fin (s + 1), c₀ k * (t : ℂ) ^ k.1‖ ^ 2 := fun _ ↦ sq_nonneg _
    have hcont_t : Continuous (fun t : ℝ ↦ ‖∑ k : Fin (s + 1), c₀ k * (t : ℂ) ^ k.1‖ ^ 2) :=
      (continuous_norm.comp (continuous_finset_sum_complex Finset.univ fun k _ ↦
        continuous_const.mul (Complex.continuous_ofReal.pow k.1))).pow 2
    by_contra hle
    have hF0 : F c₀ = 0 :=
      le_antisymm (not_lt.mp hle) (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hnonneg t)
    have hzero_on := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun t ↦ hnonneg t) hcont_t.continuousOn.intervalIntegrable).mp hF0
    have hzero_Ioo : (fun t : ℝ ↦ ‖∑ k : Fin (s + 1), c₀ k * (t : ℂ) ^ k.1‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioc_self.trans Set.subset_union_left) hzero_on
    have h_eqOn := Measure.eqOn_of_ae_eq hzero_Ioo hcont_t.continuousOn continuousOn_const
      (by rw [isOpen_Ioo.interior_eq, closure_Ioo zero_ne_one]; exact Ioo_subset_Icc_self)
    let pts : Finset ℝ :=
      (Finset.range (s + 1)).image fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / ((s + 2 : ℕ) : ℝ)
    have hpts_card : s + 1 ≤ pts.card := by
      have hinj : Function.Injective (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / ((s + 2 : ℕ) : ℝ)) := by
        intro a b hab
        have hs2 : (0 : ℝ) < ((s + 2 : ℕ) : ℝ) := by positivity
        have h1 : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := by
          field_simp [hs2.ne'] at hab
          exact hab
        exact Nat.succ.inj (Nat.cast_injective h1)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hpts_zero : ∀ t ∈ pts, (∑ k : Fin (s + 1), c₀ k * (t : ℂ) ^ k.1) = 0 := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have ht_mem : ((k + 1 : ℕ) : ℝ) / ((s + 2 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_lt_one (by positivity)]
          exact_mod_cast (by omega : k + 1 < s + 2)
      have hz := h_eqOn ht_mem
      simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hz
      exact hz
    have hc₀_zero := eq_zero_of_sphere_poly_eval_zero s c₀ pts hpts_card hpts_zero
    have hnorm1 : ‖c₀‖ = 1 := by simpa [S] using hc₀_mem
    simp [hc₀_zero] at hnorm1
  let L₀ : ℕ := Nat.ceil (4 * ((s : ℝ) + 1) ^ 2 / lam) + s + 1
  let G : ℕ → EuclideanSpace ℂ (Fin (s + 1)) → ℝ := fun L c ↦
    (L : ℝ)⁻¹ * ∑ r ∈ Finset.range L, ‖∑ k : Fin (s + 1), c k * ((r : ℂ) / L) ^ k.1‖ ^ 2
  have hG_pos : ∀ L : ℕ, s + 1 ≤ L → ∃ μ > (0 : ℝ), ∀ c ∈ S, μ ≤ G L c := by
    intro L hL
    have hG_cont : Continuous (G L) := by
      refine continuous_const.mul (continuous_finset_sum_real _ fun r _ ↦ ?_)
      have hq : Continuous (fun c : EuclideanSpace ℂ (Fin (s + 1)) ↦
          ∑ k : Fin (s + 1), c k * ((r : ℂ) / L) ^ k.1) :=
        continuous_finset_sum_complex Finset.univ fun k _ ↦
          (PiLp.continuous_apply 2 _ k).mul continuous_const
      exact (continuous_norm.comp hq).pow 2
    obtain ⟨cL, hcL_mem, hcL_min⟩ := hS_comp.exists_isMinOn hS_ne hG_cont.continuousOn
    refine ⟨G L cL, ?_, fun c hc ↦ hcL_min hc⟩
    by_contra hle
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hG0 : G L cL = 0 := le_antisymm (not_lt.mp hle)
      (mul_nonneg (inv_nonneg.mpr hLpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsum0 : ∑ r ∈ Finset.range L, ‖∑ k : Fin (s + 1), cL k * ((r : ℂ) / L) ^ k.1‖ ^ 2 = 0 := by
      dsimp only [G] at hG0
      exact (mul_eq_zero.mp hG0).resolve_left (inv_ne_zero hLpos.ne')
    have hterm0 : ∀ r ∈ Finset.range L,
        (∑ k : Fin (s + 1), cL k * ((r : ℂ) / L) ^ k.1) = 0 := fun r hr ↦ by
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 r hr
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    let ptsL : Finset ℝ := (Finset.range L).image fun r : ℕ ↦ (r : ℝ) / L
    have hptsL_card : s + 1 ≤ ptsL.card := by
      have hinj : Function.Injective (fun r : ℕ ↦ (r : ℝ) / L) := fun a b hab ↦ by
        have h1 : (a : ℝ) = (b : ℝ) := by field_simp [hLpos.ne'] at hab; exact hab
        exact Nat.cast_injective h1
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact hL
    have hcL_zero := eq_zero_of_sphere_poly_eval_zero s cL ptsL hptsL_card fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
      simpa using hterm0 r hr
    have hnorm1 : ‖cL‖ = 1 := by simpa [S] using hcL_mem
    simp [hcL_zero] at hnorm1
  choose μfun hμfun_pos hμfun_le using hG_pos
  let I : Finset ℕ := Finset.Icc (s + 1) L₀
  have hI_ne : I.Nonempty := ⟨s + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let μ_small : ℝ := I.inf' hI_ne (fun L ↦ if h : s + 1 ≤ L then μfun L h else 1)
  have hμ_small_pos : 0 < μ_small := by
    rw [Finset.lt_inf'_iff]
    intro L hLI
    have hLs : s + 1 ≤ L := (Finset.mem_Icc.mp hLI).1
    simpa [hLs] using hμfun_pos L hLs
  let μ : ℝ := min (lam / 2) μ_small
  have hμ_pos : 0 < μ := lt_min (half_pos hlam_pos) hμ_small_pos
  have hμ_bound : ∀ L : ℕ, s + 1 ≤ L → ∀ c ∈ S, μ ≤ G L c := by
    intro L hL c hc
    by_cases hbig : L₀ < L
    · have hL1 : 1 ≤ L := by omega
      have hcsq : ∑ k : Fin (s + 1), ‖c k‖ ^ 2 = 1 := by
        have h1 : ‖c‖ = 1 := by simpa [S] using hc
        have hsq := EuclideanSpace.norm_sq_eq c
        rw [h1, one_pow] at hsq
        exact hsq.symm
      have hdiff := riemann_sum_poly_sq_diff_le s L hL1 c hcsq
      have hFc : lam ≤ F c := hc₀_min hc
      have hLge : (4 * ((s : ℝ) + 1) ^ 2 / lam) ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * ((s : ℝ) +
          1) ^ 2 / lam) ≤ L))
      have hrem : 2 * ((s : ℝ) + 1) ^ 2 / L ≤ lam / 2 := by
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
        rw [div_le_iff₀ hLpos]
        have hmul := (div_le_iff₀ hlam_pos).mp hLge
        linarith
      have hGc : lam / 2 ≤ G L c := by
        have h1 := (abs_le.mp hdiff).1
        linarith
      exact (min_le_left _ _).trans hGc
    · have hLI : L ∈ I := Finset.mem_Icc.mpr ⟨hL, Nat.le_of_not_gt hbig⟩
      have h1 : μ_small ≤ if h : s + 1 ≤ L then μfun L h else 1 :=
        Finset.inf'_le (fun M ↦ if h : s + 1 ≤ M then μfun M h else 1) hLI
      have h2 : μ_small ≤ μfun L hL := by simpa [hL] using h1
      exact (min_le_right _ _).trans (h2.trans (hμfun_le L hL c hc))
  refine ⟨√(((s : ℝ) + 1) / μ), by positivity, fun L hL p hp r hr ↦ ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let b : EuclideanSpace ℂ (Fin (s + 1)) :=
    WithLp.toLp 2 fun k : Fin (s + 1) ↦ p.coeff k.1 * (L : ℂ) ^ k.1
  have hpeval : ∀ m : ℕ, p.eval (m : ℂ) = ∑ k : Fin (s + 1), b k * ((m : ℂ) / L) ^ k.1 := fun m ↦ by
    rw [Polynomial.eval_eq_sum_range]
    have hsub : Finset.range (p.natDegree + 1) ⊆ Finset.range (s + 1) :=
      Finset.range_mono (by omega)
    rw [Finset.sum_subset hsub (fun k _ hk ↦ by
      rw [Finset.mem_range] at hk
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)])]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * (m : ℂ) ^ k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change p.coeff k.1 * (m : ℂ) ^ k.1 = (p.coeff k.1 * (L : ℂ) ^ k.1) * ((m : ℂ) / L) ^ k.1
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k.1 hLne)]
  by_cases hb0 : b = 0
  · have hr0 : p.eval (r : ℂ) = 0 := by rw [hpeval r]; simp [hb0]
    rw [hr0, norm_zero]
    positivity
  · have hbnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    let c : EuclideanSpace ℂ (Fin (s + 1)) := (‖b‖⁻¹ : ℂ) • b
    have hc_mem : c ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, c, norm_smul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbnorm]
      exact inv_mul_cancel₀ hbnorm.ne'
    have hGc := hμ_bound L hL c hc_mem
    have hGb : μ * ‖b‖ ^ 2 ≤ G L b := by
      have hscale : G L c = (‖b‖ ^ 2)⁻¹ * G L b := by
        dsimp only [G, c]
        have hsum_scale :
            ∑ m ∈ Finset.range L,
                ‖∑ k : Fin (s + 1), ((‖b‖⁻¹ : ℂ) • b) k * ((m : ℂ) / L) ^ k.1‖ ^ 2 =
              (‖b‖ ^ 2)⁻¹ *
                ∑ m ∈ Finset.range L, ‖∑ k : Fin (s + 1), b k * ((m : ℂ) / L) ^ k.1‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hfac : (∑ k : Fin (s + 1), ((‖b‖⁻¹ : ℂ) • b) k * ((m : ℂ) / L) ^ k.1) =
              (‖b‖⁻¹ : ℂ) * ∑ k : Fin (s + 1), b k * ((m : ℂ) / L) ^ k.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]
          rw [hfac, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbnorm,
            mul_pow, inv_pow]
        rw [hsum_scale]; ring
      rw [hscale] at hGc
      have h2pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos hbnorm
      have hmul := mul_le_mul_of_nonneg_right hGc h2pos.le
      calc
        μ * ‖b‖ ^ 2 ≤ (‖b‖ ^ 2)⁻¹ * G L b * ‖b‖ ^ 2 := hmul
        _ = G L b * ((‖b‖ ^ 2)⁻¹ * ‖b‖ ^ 2) := by ring
        _ = G L b := by rw [inv_mul_cancel₀ h2pos.ne', mul_one]
    have hb_norm_le : ‖b‖ ≤ √(G L b / μ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact (le_div_iff₀ hμ_pos).mpr (by linarith)
    have hpr_le : ‖p.eval (r : ℂ)‖ ≤ √((s : ℝ) + 1) * ‖b‖ := by
      rw [hpeval r]
      have h1 : ‖∑ k : Fin (s + 1), b k * ((r : ℂ) / L) ^ k.1‖ ≤ ∑ k : Fin (s + 1), ‖b k‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        have hrL : (r : ℝ) / L ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr.le) hLpos.le
        exact mul_le_of_le_one_right (norm_nonneg (b k)) (pow_le_one₀ (by positivity) hrL)
      have h2 : (∑ k : Fin (s + 1), ‖b k‖) ^ 2 ≤ ((s : ℝ) + 1) * ‖b‖ ^ 2 := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (s + 1))))
          (f := fun k ↦ ‖b k‖)
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Nat.cast_add, Nat.cast_one] using hcs
      have h3 : ∑ k : Fin (s + 1), ‖b k‖ ≤ √((s : ℝ) + 1) * ‖b‖ :=
        (Real.le_sqrt_of_sq_le h2).trans_eq
          ((Real.sqrt_mul (by positivity) _).trans (by rw [Real.sqrt_sq (norm_nonneg b)]))
      exact h1.trans h3
    have hG_eq : G L b = (L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ‖p.eval (m : ℂ)‖ ^ 2 := by
      dsimp only [G]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hpeval m]
    rw [hG_eq] at hb_norm_le
    calc
      ‖p.eval (r : ℂ)‖ ≤ √((s : ℝ) + 1) * ‖b‖ := hpr_le
      _ ≤ √((s : ℝ) + 1) * √(((L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ‖p.eval (m : ℂ)‖ ^ 2) / μ) :=
          mul_le_mul_of_nonneg_left hb_norm_le (Real.sqrt_nonneg _)
      _ = √(((s : ℝ) + 1) / μ) * √((L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ‖p.eval (m : ℂ)‖ ^ 2) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
          ring

private lemma poly_cons_eval {n s : ℕ} {P : (Fin (n + 1) → ℤ) →
    ℂ} (hP : P ∈ polySubmodule (n + 1) s)
    (j' : Fin n → ℤ) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ s ∧ ∀ r : ℤ, P (Fin.cons r j') = q.eval (r : ℂ) := by
  obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp hP
  let q : Polynomial ℂ := ∑ β ∈ polyIdxFinset (n + 1) s,
    Polynomial.C (c β * ∏ l : Fin n, (j' l : ℂ) ^ β l.succ) * Polynomial.X ^ β 0
  refine ⟨q, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun β hβ ↦ ?_), fun r ↦ ?_⟩
  · have hβ0 : β 0 ≤ s := (Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ 0)).trans (mem_polyIdxFinset.mp hβ)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hβ0
  · simp only [q, eval_finset_sum_poly]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [multiPow_def, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

private lemma poly_cons_tail {n s : ℕ} {P : (Fin (n + 1) → ℤ) →
    ℂ} (hP : P ∈ polySubmodule (n + 1) s)
    (r : ℤ) : (fun j' : Fin n → ℤ ↦ P (Fin.cons r j')) ∈ polySubmodule n s := by
  obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp hP
  have heq : (fun j' : Fin n → ℤ ↦
      ∑ β ∈ polyIdxFinset (n + 1) s, c β * multiPow (Fin.cons r j') β) =
      ∑ β ∈ polyIdxFinset (n + 1) s,
        (c β * (r : ℂ) ^ β 0) • fun j' : Fin n → ℤ ↦ multiPow j' (Fin.tail β) := by
    ext j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [multiPow_def, multiPow_def, Fin.prod_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ, Fin.tail, mul_assoc]
  rw [heq]
  refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ (multiPow_mem_polySubmodule ?_)
  have hβs : ∑ l : Fin (n + 1), β l ≤ s := mem_polyIdxFinset.mp hβ
  rw [Fin.sum_univ_succ] at hβs
  exact (Nat.le_add_left _ _).trans hβs

/-- Uniform multivariate discrete polynomial Markov inequality on `discreteCube 0 L` for
`L ≥ s + 1`. -/
theorem exists_discrete_poly_markov (n s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), s + 1 ≤ L → ∀ (P : (Fin n → ℤ) → ℂ),
      IsPolyOfDeg s P → ∀ j ∈ discreteCube (0 : Fin n → ℤ) L,
        ‖P j‖ ≤
          C * √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube (0 : Fin n → ℤ) L, ‖P i‖ ^ 2) := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, fun L _ P _ j _ ↦ ?_⟩
    have h0 : j = 0 := Subsingleton.elim j 0
    have hcube : discreteCube (0 : Fin 0 → ℤ) L = {0} := by
      ext k; simp [Subsingleton.elim k 0, mem_discreteCube]
    rw [h0, hcube, Finset.sum_singleton, pow_zero, Nat.cast_one, inv_one, one_mul, one_mul,
      Real.sqrt_sq (norm_nonneg _)]
  | succ n ih =>
    obtain ⟨C₁, hC₁, hmark1⟩ := exists_discrete_poly_1d_markov s
    obtain ⟨Cn, hCn, hmarkn⟩ := ih
    refine ⟨C₁ * Cn, mul_pos hC₁ hCn, fun L hL P hP j hj ↦ ?_⟩
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    let j0 : ℤ := j 0
    let j' : Fin n → ℤ := Fin.tail j
    have hj0_mem : ∃ r < L, j0 = (r : ℤ) := by
      have h0 := (mem_discreteCube.mp hj) 0
      simp only [Pi.zero_apply, zero_add] at h0
      refine ⟨j0.toNat, ?_, (Int.toNat_of_nonneg h0.1).symm⟩
      exact_mod_cast (by omega : (j0.toNat : ℤ) < L)
    obtain ⟨r₀, hr₀, hj0_eq⟩ := hj0_mem
    have hj'_mem : j' ∈ discreteCube (0 : Fin n → ℤ) L := by
      rw [mem_discreteCube]
      intro i
      simpa [j', Fin.tail] using (mem_discreteCube.mp hj) i.succ
    obtain ⟨q, hq_deg, hq_eval⟩ := poly_cons_eval hP j'
    have h1d := hmark1 L hL q hq_deg r₀ hr₀
    have hj_cons : Fin.cons (r₀ : ℤ) j' = j := by
      rw [← hj0_eq]
      exact Fin.cons_self_tail j
    rw [← hj_cons, hq_eval r₀]
    have hslice_le : ∀ m ∈ Finset.range L,
        ‖q.eval (m : ℂ)‖ ^ 2 ≤
          Cn ^ 2 * (((L ^ n : ℕ) : ℝ)⁻¹ *
            ∑ i' ∈ discreteCube (0 : Fin n → ℤ) L,
              ‖P (Fin.cons (m : ℤ) i')‖ ^ 2) := fun m _ ↦ by
      rw [show (m : ℂ) = ((m : ℤ) : ℂ) by simp, ← hq_eval (m : ℤ)]
      have hnd := hmarkn L hL (fun i' ↦ P (Fin.cons (m : ℤ) i'))
        (poly_cons_tail hP (m : ℤ)) j' hj'_mem
      calc
        ‖P (Fin.cons (m : ℤ) j')‖ ^ 2
          ≤ (Cn * √(((L ^ n : ℕ) : ℝ)⁻¹ *
              ∑ i' ∈ discreteCube (0 : Fin n → ℤ) L, ‖P (Fin.cons (m : ℤ) i')‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnd 2
        _ = Cn ^ 2 * (((L ^ n : ℕ) : ℝ)⁻¹ *
              ∑ i' ∈ discreteCube (0 : Fin n → ℤ) L, ‖P (Fin.cons (m : ℤ) i')‖ ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsum_cube :
        (∑ m ∈ Finset.range L, ∑ i' ∈ discreteCube (0 : Fin n → ℤ) L,
            ‖P (Fin.cons (m : ℤ) i')‖ ^ 2) =
          ∑ i ∈ discreteCube (0 : Fin (n + 1) → ℤ) L, ‖P i‖ ^ 2 := by
      let emb : (ℕ × (Fin n → ℤ)) ↪ (Fin (n + 1) → ℤ) :=
        ⟨fun p ↦ Fin.cons (p.1 : ℤ) p.2, fun p q hpq ↦ by
          have h0 : (p.1 : ℤ) = (q.1 : ℤ) := by
            simpa [Fin.cons_zero] using congrArg (fun v ↦ v 0) hpq
          have ht : p.2 = q.2 := by
            simpa [Fin.tail_cons] using congrArg Fin.tail hpq
          exact Prod.ext (Int.natCast_inj.mp h0) ht⟩
      have he_map :
          (Finset.range L ×ˢ discreteCube (0 : Fin n → ℤ) L).map emb =
            discreteCube (0 : Fin (n + 1) → ℤ) L := by
        ext v
        simp only [Finset.mem_map, Finset.mem_product, Finset.mem_range, mem_discreteCube,
          Pi.zero_apply, zero_add]
        constructor
        · rintro ⟨⟨m, i'⟩, ⟨hm, hi'⟩, rfl⟩ k
          refine Fin.cases ?_ (fun l ↦ hi' l) k
          change 0 ≤ (m : ℤ) ∧ (m : ℤ) < L
          exact ⟨Int.natCast_nonneg m, by exact_mod_cast hm⟩
        · intro hv
          refine ⟨((v 0).toNat, Fin.tail v), ⟨?_, fun l ↦ hv l.succ⟩, ?_⟩
          · have h0 := hv 0
            exact_mod_cast (by omega : ((v 0).toNat : ℤ) < L)
          · change Fin.cons (((v 0).toNat : ℤ)) (Fin.tail v) = v
            have h0 := hv 0
            rw [Int.toNat_of_nonneg h0.1]
            exact Fin.cons_self_tail v
      rw [← he_map, Finset.sum_map, Finset.sum_product]
      rfl
    have hbd_sq :
        (L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ‖q.eval (m : ℂ)‖ ^ 2 ≤
          Cn ^ 2 * (((L ^ (n + 1) : ℕ) : ℝ)⁻¹ *
            ∑ i ∈ discreteCube (0 : Fin (n + 1) → ℤ) L, ‖P i‖ ^ 2) := by
      calc
        (L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ‖q.eval (m : ℂ)‖ ^ 2
          ≤ (L : ℝ)⁻¹ * ∑ m ∈ Finset.range L,
              (Cn ^ 2 * (((L ^ n : ℕ) : ℝ)⁻¹ *
                ∑ i' ∈ discreteCube (0 : Fin n → ℤ) L, ‖P (Fin.cons (m : ℤ) i')‖ ^ 2)) := by
            gcongr with m hm
            exact hslice_le m hm
        _ = Cn ^ 2 * (((L : ℝ) * (L ^ n : ℕ))⁻¹ *
              ∑ m ∈ Finset.range L, ∑ i' ∈ discreteCube (0 : Fin n → ℤ) L,
                ‖P (Fin.cons (m : ℤ) i')‖ ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, mul_inv]
            ring
        _ = Cn ^ 2 * (((L ^ (n + 1) : ℕ) : ℝ)⁻¹ *
              ∑ i ∈ discreteCube (0 : Fin (n + 1) → ℤ) L, ‖P i‖ ^ 2) := by
            rw [hsum_cube, ← Nat.cast_mul, ← pow_succ']
    calc
      ‖q.eval (r₀ : ℂ)‖ ≤ C₁ * √((L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ‖q.eval (m : ℂ)‖ ^ 2) := h1d
      _ ≤ C₁ * √(Cn ^ 2 * (((L ^ (n + 1) : ℕ) : ℝ)⁻¹ *
            ∑ i ∈ discreteCube (0 : Fin (n + 1) → ℤ) L, ‖P i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbd_sq) hC₁.le
      _ = (C₁ * Cn) * √(((L ^ (n + 1) : ℕ) : ℝ)⁻¹ *
            ∑ i ∈ discreteCube (0 : Fin (n + 1) → ℤ) L, ‖P i‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg Cn), Real.sqrt_sq hCn.le, mul_assoc]

private lemma discreteCubePolyProj_translate_eq {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    (f : (Fin n → ℤ) → ℂ) {j : Fin n → ℤ} (hj : j ∈ discreteCube a L) :
    discreteCubePolyProj a L s f j =
      discreteCubePolyProj 0 L s (fun k ↦ f (k + a)) (j - a) := by
  have hj0 : j - a ∈ discreteCube (0 : Fin n → ℤ) L := by
    rw [mem_discreteCube] at hj ⊢
    intro i; have hi := hj i; simp only [Pi.sub_apply, Pi.zero_apply, zero_add]; omega
  let e : ↥(discreteCube (0 : Fin n → ℤ) L) ≃ ↥(discreteCube a L) :=
    { toFun := fun k ↦ ⟨k.1 + a, by
        rw [mem_discreteCube]; intro i
        have hi := (mem_discreteCube.mp k.2) i
        simp only [Pi.add_apply, Pi.zero_apply, zero_add] at hi ⊢; omega⟩
      invFun := fun k ↦ ⟨k.1 - a, by
        rw [mem_discreteCube]; intro i
        have hi := (mem_discreteCube.mp k.2) i
        simp only [Pi.sub_apply, Pi.zero_apply, zero_add]; omega⟩
      left_inv := fun k ↦ by ext i; simp
      right_inv := fun k ↦ by ext i; simp }
  let P₀ : (Fin n → ℤ) → ℂ := fun k ↦ discreteCubePolyProj 0 L s (fun y ↦ f (y + a)) (k - a)
  have hP₀_mem : toCubeL2 (discreteCube a L) P₀ ∈ cubePolySubmodule a L s := by
    refine Submodule.mem_map.mpr ⟨P₀, ?_, rfl⟩
    simpa [P₀, sub_eq_add_neg] using
      translate_mem_polySubmodule
        (discreteCubePolyProj_mem_polySubmodule 0 L s (fun y ↦ f (y + a))) (-a)
  have hP₀_orth : ∀ w ∈ cubePolySubmodule a L s,
      ⟪toCubeL2 (discreteCube a L) f - toCubeL2 (discreteCube a L) P₀, w⟫_ℂ = 0 := by
    intro w hw
    obtain ⟨W, hW, rfl⟩ := Submodule.mem_map.mp hw
    have hW0 : toCubeL2 (discreteCube (0 : Fin n → ℤ) L) (fun k ↦ W (k + a)) ∈
        cubePolySubmodule 0 L s :=
      Submodule.mem_map.mpr ⟨fun k ↦ W (k + a), translate_mem_polySubmodule hW a, rfl⟩
    have horth0 := Submodule.starProjection_inner_eq_zero (K := cubePolySubmodule 0 L s)
      (toCubeL2 (discreteCube 0 L) (fun y ↦ f (y + a))) _ hW0
    rw [← horth0, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_bij (fun k _ ↦ e.symm k) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun k _ ↦ ⟨e k, Finset.mem_univ _, by simp⟩) (fun k _ ↦ ?_)
    have hk_eq : (e.symm k).1 + a = k.1 := sub_add_cancel k.1 a
    have hdp := discreteCubePolyProj_eqOn 0 L s (fun y ↦ f (y + a)) (e.symm k).2
    rw [Subtype.coe_eta] at hdp
    simp only [toCubeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, toCubeL2_apply,
      inner, P₀, ← hdp]
    simp [e]
  have hproj := Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := cubePolySubmodule a L s) hP₀_mem hP₀_orth
  rw [discreteCubePolyProj_eqOn a L s f hj, hproj]
  rfl

/-- **Uniform `ℓ¹(Q) → ℓ^∞(Q)` Gram–Schmidt Polynomial Projection Theorem**:
for every dimension `n` and moment order `s`, there exists a constant `C > 0` depending only on
`n` and `s` such that for every cube `Q = discreteCube a L` (`L ≥ 1`), every sequence `f`, and
every `j ∈ Q`, `‖π_Q^{(s)} f(j)‖ ≤ C * (∑ i ∈ Q, ‖f i‖) / Q.card`. -/
theorem exists_discreteCubePolyProj_norm_le (n s : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Fin n → ℤ) (L : ℕ), 1 ≤ L →
      ∀ (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ), j ∈ discreteCube a L →
        ‖discreteCubePolyProj a L s f j‖ ≤
          C * (∑ i ∈ discreteCube a L, ‖f i‖) / ((discreteCube a L).card : ℝ) := by
  obtain ⟨Cm, hCm, hmark⟩ := exists_discrete_poly_markov n s
  refine ⟨max ((s : ℝ) ^ n + 1) (Cm ^ 2), by positivity, fun a L hL f j hj ↦ ?_⟩
  let Q := discreteCube a L
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by
    exact_mod_cast (discreteCube_nonempty a hL).card_pos
  rcases le_or_gt L s with hLs | hsL
  · have hcard_le : (Q.card : ℝ) ≤ (s : ℝ) ^ n := by
      simp only [Q, card_discreteCube]
      exact_mod_cast Nat.pow_le_pow_left hLs n
    have hpt_le : ‖discreteCubePolyProj a L s f j‖ ≤ ∑ i ∈ Q, ‖f i‖ := by
      rw [discreteCubePolyProj_eqOn a L s f hj]
      have hcoord : ‖((cubePolySubmodule a L s).starProjection (toCubeL2 Q f)) ⟨j, hj⟩‖ ≤
          ‖(cubePolySubmodule a L s).starProjection (toCubeL2 Q f)‖ :=
        PiLp.norm_apply_le ((cubePolySubmodule a L s).starProjection (toCubeL2 Q f)) ⟨j, hj⟩
      have hproj : ‖(cubePolySubmodule a L s).starProjection (toCubeL2 Q f)‖ ≤ ‖toCubeL2 Q f‖ :=
        (cubePolySubmodule a L s).norm_starProjection_apply_le (toCubeL2 Q f)
      exact hcoord.trans (hproj.trans (norm_toCubeL2_le_sum Q f))
    calc
      ‖discreteCubePolyProj a L s f j‖ ≤ (Q.card : ℝ) * ((∑ i ∈ Q, ‖f i‖) / (Q.card : ℝ)) := by
        rw [mul_div_cancel₀ _ hQ_pos.ne']; exact hpt_le
      _ ≤ ((s : ℝ) ^ n + 1) * ((∑ i ∈ Q, ‖f i‖) / (Q.card : ℝ)) := by
        gcongr
        linarith
      _ ≤ max ((s : ℝ) ^ n + 1) (Cm ^ 2) * (∑ i ∈ Q, ‖f i‖) / (Q.card : ℝ) := by
        rw [mul_div_assoc]
        gcongr
        exact le_max_left _ _
  · have hLs1 : s + 1 ≤ L := hsL
    rw [discreteCubePolyProj_translate_eq a L s f hj]
    let Q₀ := discreteCube (0 : Fin n → ℤ) L
    have hj0 : j - a ∈ Q₀ := by
      rw [mem_discreteCube]
      intro i; have hi := (mem_discreteCube.mp hj) i
      simp only [Pi.sub_apply, Pi.zero_apply, zero_add]; omega
    let e₀ : EuclideanSpace ℂ ↥Q₀ := PiLp.single 2 ⟨j - a, hj0⟩ (1 : ℂ)
    let P₀ : EuclideanSpace ℂ ↥Q₀ := (cubePolySubmodule 0 L s).starProjection e₀
    obtain ⟨Ppoly, hPpoly_mem, hPpoly_eq⟩ := Submodule.mem_map.mp
      (Submodule.starProjection_apply_mem (cubePolySubmodule 0 L s) e₀)
    have hP₀_sq_le : ∀ (i : Fin n → ℤ) (hi : i ∈ Q₀),
        ‖P₀ ⟨i, hi⟩‖ ^ 2 ≤ Cm ^ 2 * (Q₀.card : ℝ)⁻¹ * ‖P₀‖ ^ 2 := by
      intro i hi
      have hm := hmark L hLs1 Ppoly hPpoly_mem i hi
      have heq_i : Ppoly i = P₀ ⟨i, hi⟩ :=
        congrArg (fun u : EuclideanSpace ℂ ↥Q₀ ↦ u ⟨i, hi⟩) hPpoly_eq
      have hsum_eq : ∑ m ∈ Q₀, ‖Ppoly m‖ ^ 2 = ‖P₀‖ ^ 2 := by
        rw [← norm_sq_toCubeL2 Q₀ Ppoly, show toCubeL2 Q₀ Ppoly = P₀ from hPpoly_eq]
      rw [heq_i, hsum_eq] at hm
      rw [card_discreteCube]
      calc
        ‖P₀ ⟨i, hi⟩‖ ^ 2 ≤ (Cm * √(((L ^ n : ℕ) : ℝ)⁻¹ * ‖P₀‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hm 2
        _ = Cm ^ 2 * ((L ^ n : ℕ) : ℝ)⁻¹ * ‖P₀‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
    have hP₀_norm_sq : ‖P₀‖ ^ 2 ≤ Cm ^ 2 * (Q₀.card : ℝ)⁻¹ := by
      by_cases hP0 : P₀ = 0
      · rw [hP0, norm_zero, sq, mul_zero]; positivity
      have hP0_pos : 0 < ‖P₀‖ := norm_pos_iff.mpr hP0
      have hinner_eq : (⟪P₀, e₀⟫_ℂ).re = ‖P₀‖ ^ 2 := by
        have horth := Submodule.starProjection_inner_eq_zero (K := cubePolySubmodule 0 L s)
          e₀ P₀ (Submodule.starProjection_apply_mem _ _)
        rw [inner_sub_left, sub_eq_zero] at horth
        have h1 : ⟪P₀, e₀⟫_ℂ = ⟪P₀, P₀⟫_ℂ := by
          calc
            ⟪P₀, e₀⟫_ℂ = starRingEnd ℂ ⟪e₀, P₀⟫_ℂ := (inner_conj_symm P₀ e₀).symm
            _ = starRingEnd ℂ ⟪P₀, P₀⟫_ℂ := by rw [← horth]
            _ = ⟪P₀, P₀⟫_ℂ := inner_conj_symm P₀ P₀
        rw [h1, inner_self_eq_norm_sq_to_K]
        norm_cast
      have hre_le : (⟪P₀, e₀⟫_ℂ).re ≤ ‖P₀ ⟨j - a, hj0⟩‖ := by
        have hdot : ⟪P₀, e₀⟫_ℂ = starRingEnd ℂ (P₀ ⟨j - a, hj0⟩) := by
          rw [PiLp.inner_apply, Finset.sum_eq_single ⟨j - a, hj0⟩]
          · simp [e₀, inner]
          · intro x _ hx
            simp [e₀, hx, inner]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hdot, Complex.conj_re]
        exact Complex.re_le_norm _
      have h4 : ‖P₀‖ ^ 4 ≤ Cm ^ 2 * (Q₀.card : ℝ)⁻¹ * ‖P₀‖ ^ 2 := by
        calc
          ‖P₀‖ ^ 4 = (‖P₀‖ ^ 2) ^ 2 := by ring
          _ ≤ ‖P₀ ⟨j - a, hj0⟩‖ ^ 2 := by
            refine pow_le_pow_left₀ (sq_nonneg _) ?_ 2
            exact hinner_eq.symm.trans_le hre_le
          _ ≤ Cm ^ 2 * (Q₀.card : ℝ)⁻¹ * ‖P₀‖ ^ 2 := hP₀_sq_le (j - a) hj0
      have h2pos : 0 < ‖P₀‖ ^ 2 := sq_pos_of_pos hP0_pos
      exact le_of_mul_le_mul_right
        (by linarith : ‖P₀‖ ^ 2 * ‖P₀‖ ^ 2 ≤ (Cm ^ 2 * (Q₀.card : ℝ)⁻¹) * ‖P₀‖ ^ 2) h2pos
    have hP₀_entry_le : ∀ (i : Fin n → ℤ) (hi : i ∈ Q₀),
        ‖P₀ ⟨i, hi⟩‖ ≤ Cm ^ 2 * (Q₀.card : ℝ)⁻¹ := fun i hi ↦ by
      have hsq : ‖P₀ ⟨i, hi⟩‖ ^ 2 ≤ (Cm ^ 2 * (Q₀.card : ℝ)⁻¹) ^ 2 :=
        (hP₀_sq_le i hi).trans ((mul_le_mul_of_nonneg_left hP₀_norm_sq (by positivity)).trans_eq
          (by ring))
      exact le_of_sq_le_sq hsq (by positivity)
    let g : (Fin n → ℤ) → ℂ := fun k ↦ f (k + a)
    have heval_proj : discreteCubePolyProj 0 L s g (j - a) = ⟪P₀, toCubeL2 Q₀ g⟫_ℂ := by
      rw [discreteCubePolyProj_eqOn 0 L s g hj0]
      have h1 : ((cubePolySubmodule 0 L s).starProjection (toCubeL2 Q₀ g)) ⟨j - a, hj0⟩ =
          ⟪e₀, (cubePolySubmodule 0 L s).starProjection (toCubeL2 Q₀ g)⟫_ℂ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single ⟨j - a, hj0⟩]
        · simp [e₀, inner]
        · intro x _ hx; simp [e₀, hx, inner]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [h1]
      exact ((Submodule.starProjection_isSymmetric (cubePolySubmodule 0 L s)) e₀
        (toCubeL2 Q₀ g)).symm
    have hsum_trans : ∑ i ∈ Q₀, ‖g i‖ = ∑ i ∈ Q, ‖f i‖ := by
      refine Finset.sum_bij (fun i _ ↦ i + a) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun i hi ↦ ⟨i - a, ?_, sub_add_cancel i a⟩) (fun _ _ ↦ rfl)
      · rw [mem_discreteCube] at hi ⊢
        intro l; have hl :=
          hi l; simp only [Pi.zero_apply, zero_add] at hl; simp only [Pi.add_apply]; omega
      · rw [mem_discreteCube] at hi ⊢
        intro l; have hl := hi l; simp only [Pi.sub_apply, Pi.zero_apply, zero_add]; omega
    rw [heval_proj, PiLp.inner_apply]
    have hcard_eq : (Q₀.card : ℝ) = (Q.card : ℝ) := by simp [Q₀, Q]
    calc
      ‖∑ i : ↥Q₀, inner ℂ (P₀ i) (toCubeL2 Q₀ g i)‖
        ≤ ∑ i : ↥Q₀, ‖inner ℂ (P₀ i) (toCubeL2 Q₀ g i)‖ := norm_sum_le _ _
      _ = ∑ i : ↥Q₀, ‖P₀ i‖ * ‖g i.1‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [inner, toCubeL2_apply, mul_comm]
      _ ≤ ∑ i : ↥Q₀, (Cm ^ 2 * (Q₀.card : ℝ)⁻¹) * ‖g i.1‖ := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hP₀_entry_le i.1 i.2) (norm_nonneg _)
      _ = Cm ^ 2 * (Q₀.card : ℝ)⁻¹ * ∑ i ∈ Q₀, ‖g i‖ := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort Q₀ fun i ↦ ‖g i‖]
      _ = Cm ^ 2 * (∑ i ∈ Q, ‖f i‖) / (Q.card : ℝ) := by
          rw [hsum_trans, hcard_eq]; ring
      _ ≤ max ((s : ℝ) ^ n + 1) (Cm ^ 2) * (∑ i ∈ Q, ‖f i‖) / (Q.card : ℝ) := by
          gcongr
          exact le_max_right _ _

/-- Uniform `ℓ^q(Q) → ℓ^q(Q)` bound (`1 ≤ q ≤ ∞`) for `discreteCubePolyProj`. -/
theorem exists_discreteCubePolyProj_eLpNorm_le (n s : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (a : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      ∀ (f : (Fin n → ℤ) → ℂ),
        eLpNorm ((discreteCube a L : Set (Fin n → ℤ)).indicator (discreteCubePolyProj a L s f))
            q Measure.count ≤
          (C : ℝ≥0∞) * eLpNorm ((discreteCube a L : Set (Fin n →
            ℤ)).indicator f) q Measure.count := by
  obtain ⟨C, hC_pos, hC⟩ := exists_discreteCubePolyProj_norm_le n s
  let Cnn : ℝ≥0 := C.toNNReal
  refine ⟨Cnn, Real.toNNReal_pos.mpr hC_pos, fun a L hL q hq f ↦ ?_⟩
  let Q := discreteCube a L
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast (discreteCube_nonempty a hL).card_pos
  by_cases hq_top : q = ∞
  · subst hq_top
    rw [eLpNorm_exponent_top ((measurable_of_countable _).aestronglyMeasurable),
      eLpNormEssSup_eq_iSup (by simp),
      eLpNorm_exponent_top ((measurable_of_countable _).aestronglyMeasurable),
      eLpNormEssSup_eq_iSup (by simp)]
    refine iSup_le fun j ↦ ?_
    by_cases hj : j ∈ Q
    · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj)]
      have h1 := hC a L hL f j hj
      have hsum_en : ENNReal.ofReal (∑ i ∈ Q, ‖f i‖) ≤
          (Q.card : ℝ≥0∞) * ⨆ k : Fin n → ℤ, ‖(Q : Set (Fin n → ℤ)).indicator f k‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        calc
          ∑ i ∈ Q, ENNReal.ofReal ‖f i‖
            = ∑ i ∈ Q, ‖(Q : Set (Fin n → ℤ)).indicator f i‖ₑ :=
              Finset.sum_congr rfl fun i hi ↦ by
                rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi), ofReal_norm]
          _ ≤ ∑ _i ∈ Q, ⨆ k : Fin n → ℤ, ‖(Q : Set (Fin n → ℤ)).indicator f k‖ₑ :=
              Finset.sum_le_sum fun i _ ↦ le_iSup (fun k ↦ ‖(Q : Set (Fin n → ℤ)).indicator f k‖ₑ) i
          _ = (Q.card : ℝ≥0∞) * ⨆ k : Fin n → ℤ, ‖(Q : Set (Fin n → ℤ)).indicator f k‖ₑ := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc
        ‖discreteCubePolyProj a L s f j‖ₑ
          ≤ ENNReal.ofReal (C * (∑ i ∈ Q, ‖f i‖) / (Q.card : ℝ)) := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h1
        _ = (Cnn : ℝ≥0∞) * (ENNReal.ofReal (∑ i ∈ Q, ‖f i‖) / (Q.card : ℝ≥0∞)) := by
            rw [mul_div_assoc, ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_div_of_pos hQ_pos,
              ENNReal.ofReal_natCast]; rfl
        _ ≤ (Cnn : ℝ≥0∞) * ((Q.card : ℝ≥0∞) *
              (⨆ k : Fin n → ℤ, ‖(Q : Set (Fin n → ℤ)).indicator f k‖ₑ) / (Q.card : ℝ≥0∞)) := by
            gcongr
        _ = (Cnn : ℝ≥0∞) * ⨆ k : Fin n → ℤ, ‖(Q : Set (Fin n → ℤ)).indicator f k‖ₑ := by
            rw [mul_comm (Q.card : ℝ≥0∞), ENNReal.mul_div_cancel_right
              (by exact_mod_cast hQ_pos.ne') (ENNReal.natCast_ne_top _)]
    · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hj)]; simp
  · have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    have hq_real_ge1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    have hq_real_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_real_ge1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (measurable_of_countable _).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (measurable_of_countable _).aestronglyMeasurable]
    simp only [lintegral_count]
    have ht1 : (∑' j : Fin n → ℤ, ‖(Q : Set (Fin n →
      ℤ)).indicator (discreteCubePolyProj a L s f) j‖ₑ ^ q.toReal) =
        ∑ j ∈ Q, ‖discreteCubePolyProj a L s f j‖ₑ ^ q.toReal := by
      rw [tsum_eq_sum (s := Q) fun j hj ↦ by
        rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hj), eNorm_zero,
          ENNReal.zero_rpow_of_pos hq_real_pos]]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj)]
    have ht2 : (∑' j : Fin n → ℤ, ‖(Q : Set (Fin n → ℤ)).indicator f j‖ₑ ^ q.toReal) =
        ∑ j ∈ Q, ‖f j‖ₑ ^ q.toReal := by
      rw [tsum_eq_sum (s := Q) fun j hj ↦ by
        rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hj), eNorm_zero,
          ENNReal.zero_rpow_of_pos hq_real_pos]]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj)]
    rw [ht1, ht2]
    have hsum_real :
        (∑ j ∈ Q, ‖discreteCubePolyProj a L s f j‖ ^ q.toReal) ^ (1 / q.toReal) ≤
          C * (∑ i ∈ Q, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal) := by
      have h_avg : (∑ i ∈ Q, ‖f i‖) / (Q.card : ℝ) ≤
          ((Q.card : ℝ)⁻¹ * ∑ i ∈ Q, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal) := by
        rcases eq_or_lt_of_le hq_real_ge1 with hq1 | hqgt
        · simp [← hq1, div_eq_inv_mul]
        · have hconj := Real.HolderConjugate.conjExponent hqgt
          let q' : ℝ := q.toReal.conjExponent
          have hhol := Real.inner_le_Lp_mul_Lq Q (fun i ↦ ‖f i‖) (fun _ ↦ (1 : ℝ)) hconj
          simp only [abs_of_nonneg (norm_nonneg _), abs_one, mul_one,
            Finset.sum_const, nsmul_eq_mul] at hhol
          have hinv : 1 / q' = 1 - 1 / q.toReal := by
            have h1 := hconj.inv_add_inv_eq_one
            rw [← one_div, ← one_div] at h1
            linarith
          rw [div_eq_mul_inv, Real.mul_rpow (inv_nonneg.mpr hQ_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            Real.inv_rpow hQ_pos.le]
          calc
            (∑ i ∈ Q, ‖f i‖) * (Q.card : ℝ)⁻¹
              ≤ ((∑ i ∈ Q, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal) *
                  (Q.card : ℝ) ^ (1 / q')) * (Q.card : ℝ)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hQ_pos.le)
                simpa [q', Real.one_rpow] using hhol
            _ = (Q.card : ℝ) ^ (-(1 / q.toReal)) * (∑ i ∈ Q,
              ‖f i‖ ^ q.toReal) ^ (1 / q.toReal) := by
                rw [hinv, mul_right_comm, mul_assoc, ← Real.rpow_neg_one (Q.card : ℝ),
                  ← Real.rpow_add hQ_pos, show -1 + (1 - 1 / q.toReal) = -(1 / q.toReal) by ring,
                  mul_comm]
            _ = ((Q.card : ℝ) ^ (1 / q.toReal))⁻¹ * (∑ i ∈ Q,
              ‖f i‖ ^ q.toReal) ^ (1 / q.toReal) := by
                rw [Real.rpow_neg hQ_pos.le]
      have hterm_le : ∀ j ∈ Q, ‖discreteCubePolyProj a L s f j‖ ^ q.toReal ≤
          C ^ q.toReal * ((Q.card : ℝ)⁻¹ * ∑ i ∈ Q, ‖f i‖ ^ q.toReal) := fun j hj ↦ by
        have h1 : ‖discreteCubePolyProj a L s f j‖ ≤
            C * ((Q.card : ℝ)⁻¹ * ∑ i ∈ Q, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal) :=
          (hC a L hL f j hj).trans_eq (mul_div_assoc _ _ _) |>.trans
            (mul_le_mul_of_nonneg_left h_avg hC_pos.le)
        calc
          ‖discreteCubePolyProj a L s f j‖ ^ q.toReal
            ≤ (C * ((Q.card : ℝ)⁻¹ * ∑ i ∈ Q, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal)) ^ q.toReal :=
              Real.rpow_le_rpow (norm_nonneg _) h1 hq_real_pos.le
          _ = C ^ q.toReal * ((Q.card : ℝ)⁻¹ * ∑ i ∈ Q, ‖f i‖ ^ q.toReal) := by
              rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg (by positivity) _),
                ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_real_pos.ne', Real.rpow_one]
      calc
        (∑ j ∈ Q, ‖discreteCubePolyProj a L s f j‖ ^ q.toReal) ^ (1 / q.toReal)
          ≤ (∑ _j ∈ Q, C ^ q.toReal * ((Q.card : ℝ)⁻¹ * ∑ i ∈ Q,
            ‖f i‖ ^ q.toReal)) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.sum_le_sum hterm_le) (one_div_nonneg.mpr hq_real_pos.le)
        _ = (C ^ q.toReal * ∑ i ∈ Q, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            field_simp [hQ_pos.ne']
        _ = C * (∑ i ∈ Q, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hq_real_pos.ne', Real.rpow_one]
    have hconv1 :
        (∑ j ∈ Q, ‖discreteCubePolyProj a L s f j‖ₑ ^ q.toReal) ^ (1 / q.toReal) =
          ENNReal.ofReal ((∑ j ∈ Q,
            ‖discreteCubePolyProj a L s f j‖ ^ q.toReal) ^ (1 / q.toReal)) := by
      symm
      rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) (one_div_nonneg.mpr hq_real_pos.le),
        ENNReal.ofReal_sum_of_nonneg (s := Q) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_real_pos.le, ofReal_norm]
    have hconv2 :
        (∑ i ∈ Q, ‖f i‖ₑ ^ q.toReal) ^ (1 / q.toReal) =
          ENNReal.ofReal ((∑ i ∈ Q, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal)) := by
      symm
      rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) (one_div_nonneg.mpr hq_real_pos.le),
        ENNReal.ofReal_sum_of_nonneg (s := Q) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_real_pos.le, ofReal_norm]
    rw [hconv1, hconv2]
    refine (ENNReal.ofReal_le_ofReal hsum_real).trans_eq ?_
    rw [ENNReal.ofReal_mul hC_pos.le]
    rfl

end UniformMarkovProjection

end PolynomialProjections

end PaperLib.BozaCarroDiscreteHardy
