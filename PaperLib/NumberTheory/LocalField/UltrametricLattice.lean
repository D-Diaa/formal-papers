/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.UltrametricOrthogonal
public import TauCeti.LinearAlgebra.Dual.Lattice
public import TauCeti.NumberTheory.LocalField.NormedField

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ultrametric Dual Lattices, Lattice Determinants, and Successive Maxima

Foundations (Lean with standard axioms) for dot-product dual lattices in coordinate spaces `ι → K`,
ultrametric lattice determinants over unit-ball subrings, and non-Archimedean successive maxima
with respect to an ultrametric seminorm `N`:

- **Dot-product dual lattices**: `Submodule.dotDualLattice` of an `R`-submodule `Λ ⊆ ι → K`,
  identifying vectors whose dot product with every element of `Λ` lies in the image of `R`; linear
  equivalence with `TauCeti`'s `Submodule.dualLattice` via `dotProductEquiv`, full-lattice and
  double-dual closure (`Submodule.dotDualLattice_dotDualLattice`), and explicit dual basis matrix
  representation via `(B⁻¹)ᵀ` (`Submodule.dotDualLattice_span_eq_transpose_inv`).
- **Ultrametric lattice determinant**: unit-norm characterization of units and invertible matrices
  over unit-ball rings, the basis-independent determinant `Submodule.ultrametricLatticeDet`,
  positivity, and determinant inversion under duality
  (`Submodule.ultrametricLatticeDet_dotDualLattice`).
- **Successive maxima**: `Seminorm.padicSuccessiveMax` (and `Submodule.padicSuccessiveMax`)
  defined as the minimax over sorted `R`-bases, monotonicity
  (`Seminorm.antitone_padicSuccessiveMax`), basis upper bounds and first-maximum characterization,
  exact attainment on `N`-orthogonal bases via a determinant-pigeonhole argument, constructive
  realization via `Seminorm.orthogAlgorithm`, Hadamard determinant equality, and exact duality for
  the coordinate maximum norm.

## Main declarations

- `Matrix.dotProduct_col_transpose_inv`, `Matrix.det_transpose_inv`: column biorthogonality and
  determinant inversion for `(B⁻¹)ᵀ`.
- `Submodule.dotDualLattice`, `Submodule.mem_dotDualLattice`,
  `Submodule.mem_dotDualLattice_span_iff`, `Submodule.dotDualLattice_antitone`,
  `Submodule.dotDualLattice_eq_comap_dualLattice`, `Submodule.dotDualLatticeEquivDualLattice`,
  `Submodule.isLattice_dotDualLattice`, `Submodule.dotDualLattice_span_eq_transpose_inv`,
  `Submodule.dotDualLattice_dotDualLattice`: dot-product dual lattice API.
- `Submodule.isFractionRing_of_unitBall`, `Submodule.norm_unit_eq_one_of_unitBall`,
  `Submodule.norm_det_eq_one_of_isUnit_of_unitBall`, `Submodule.ultrametricLatticeDet`,
  `Submodule.ultrametricLatticeDet_eq_norm_det`, `Submodule.ultrametricLatticeDet_pos`,
  `Submodule.ultrametricLatticeDet_dotDualLattice`: unit-ball determinant invariance and duality.
- `Seminorm.padicSuccessiveMax`, `Submodule.padicSuccessiveMax`,
  `Seminorm.antitone_padicSuccessiveMax`, `Seminorm.padicSuccessiveMax_le_of_span`,
  `Seminorm.padicSuccessiveMax_zero_eq_of_span`,
  `Seminorm.padicSuccessiveMax_eq_of_isUltrametricOrthogonal`,
  `Seminorm.padicSuccessiveMax_orthogAlgorithm`,
  `Seminorm.ultrametricLatticeDet_eq_prod_padicSuccessiveMax`,
  `Seminorm.padicSuccessiveMax_dotDualLattice`: ultrametric successive maxima theory.
-/

public section

open scoped Matrix NNReal

namespace Matrix

/-- Biorthogonality of the columns of an invertible matrix `B` and the columns of `(B⁻¹)ᵀ`:
`(fun r ↦ B r i) ⬝ᵥ (fun r ↦ ((B⁻¹)ᵀ) r j) = if i = j then 1 else 0`. -/
theorem dotProduct_col_transpose_inv {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι K) (hB : IsUnit B.det) (i j : ι) :
    (fun r ↦ B r i) ⬝ᵥ (fun r ↦ ((B⁻¹)ᵀ) r j) = if i = j then 1 else 0 := by
  have hmul : (B⁻¹ * B) j i = (1 : Matrix ι ι K) j i := by rw [Matrix.nonsing_inv_mul B hB]
  rw [Matrix.mul_apply, Matrix.one_apply] at hmul
  simp only [dotProduct, Matrix.transpose_apply]
  simpa [mul_comm, eq_comm] using hmul

/-- Determinant inversion for the transpose inverse `(B⁻¹)ᵀ`. -/
theorem det_transpose_inv {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι K) : ((B⁻¹)ᵀ).det = B.det⁻¹ := by
  rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

end Matrix

namespace Submodule

section DotDualLattice

variable {R : Type*} (K : Type*) {ι : Type*} [Fintype ι] [CommRing R] [CommRing K] [Algebra R K]

/-- The dot-product dual lattice of an `R`-submodule `Λ ⊆ ι → K`:
`{y : ι → K | ∀ x ∈ Λ, y ⬝ᵥ x ∈ (1 : Submodule R K)}`. -/
def dotDualLattice (Λ : Submodule R (ι → K)) : Submodule R (ι → K) where
  carrier := {y : ι → K | ∀ x ∈ Λ, y ⬝ᵥ x ∈ (1 : Submodule R K)}
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by
    simpa [add_dotProduct] using (1 : Submodule R K).add_mem (hy₁ x hx) (hy₂ x hx)
  zero_mem' x _ := by simp
  smul_mem' r y hy x hx := by
    have hsmul : (r • y) ⬝ᵥ x = r • (y ⬝ᵥ x) := by
      simp only [dotProduct, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]
    rw [hsmul]
    exact (1 : Submodule R K).smul_mem r (hy x hx)

/-- Defining carrier equality for `Submodule.dotDualLattice`. -/
theorem dotDualLattice_def (Λ : Submodule R (ι → K)) :
    (Λ.dotDualLattice K : Set (ι → K)) =
      {y : ι → K | ∀ x ∈ Λ, y ⬝ᵥ x ∈ (1 : Submodule R K)} := by
  ext y
  rfl

/-- Membership in `Λ.dotDualLattice K` is integrality of the dot product with all `x ∈ Λ`. -/
@[simp]
theorem mem_dotDualLattice (Λ : Submodule R (ι → K)) (y : ι → K) :
    y ∈ Λ.dotDualLattice K ↔ ∀ x ∈ Λ, y ⬝ᵥ x ∈ (1 : Submodule R K) :=
  Iff.rfl

/-- Membership in `Λ.dotDualLattice K` expressed via `Set.range (algebraMap R K)`. -/
theorem mem_dotDualLattice_iff_range (Λ : Submodule R (ι → K)) (y : ι → K) :
    y ∈ Λ.dotDualLattice K ↔ ∀ x ∈ Λ, y ⬝ᵥ x ∈ Set.range (algebraMap R K) := by
  simp only [mem_dotDualLattice, Submodule.mem_one, Set.mem_range]

/-- A vector lies in the dot-product dual of an `R`-span iff its dot products with all generators
lie in the image of `R`. -/
theorem mem_dotDualLattice_span_iff (s : Set (ι → K)) (y : ι → K) :
    y ∈ (span R s).dotDualLattice K ↔ ∀ x ∈ s, y ⬝ᵥ x ∈ (1 : Submodule R K) := by
  refine ⟨fun hy x hx ↦ (mem_dotDualLattice K _ y).mp hy x (subset_span hx), fun h ↦ ?_⟩
  refine (mem_dotDualLattice K _ y).mpr fun x hx ↦ ?_
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    simpa [dotProduct_add] using (1 : Submodule R K).add_mem hx₁ hx₂
  | smul r x _ hx =>
    have hsmul : y ⬝ᵥ (r • x) = r • (y ⬝ᵥ x) := by
      simp only [dotProduct, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
    rw [hsmul]
    exact (1 : Submodule R K).smul_mem r hx

/-- Taking the dot-product dual lattice reverses inclusions. -/
theorem dotDualLattice_antitone : Antitone (dotDualLattice (R := R) (ι := ι) K) :=
  fun _ _ h _ hy x hx ↦ hy x (h hx)

/-- Bridge between `Submodule.dotDualLattice` and `TauCeti`'s `Submodule.dualLattice` along
`dotProductEquiv`. -/
theorem dotDualLattice_eq_comap_dualLattice [DecidableEq ι] (Λ : Submodule R (ι → K)) :
    Λ.dotDualLattice K =
      (Λ.dualLattice K).comap ((dotProductEquiv K ι).toLinearMap.restrictScalars R) := by
  ext y
  simp [mem_dotDualLattice, mem_dualLattice]

/-- Canonical `R`-linear equivalence between `Λ.dotDualLattice K` and `Λ.dualLattice K`. -/
noncomputable def dotDualLatticeEquivDualLattice [DecidableEq ι] (Λ : Submodule R (ι → K)) :
    Λ.dotDualLattice K ≃ₗ[R] Λ.dualLattice K where
  toFun y := ⟨dotProductEquiv K ι y.1,
    (mem_dualLattice Λ _).mpr fun x hx ↦ (mem_dotDualLattice K Λ y.1).mp y.2 x hx⟩
  invFun φ := ⟨(dotProductEquiv K ι).symm φ.1,
    (mem_dotDualLattice K Λ _).mpr fun x hx ↦ by
      have h := (mem_dualLattice Λ φ.1).mp φ.2 x hx
      have hev : (dotProductEquiv K ι).symm φ.1 ⬝ᵥ x = φ.1 x := by
        change dotProductEquiv K ι ((dotProductEquiv K ι).symm φ.1) x = φ.1 x
        rw [(dotProductEquiv K ι).apply_symm_apply]
      rwa [hev]⟩
  left_inv y := Subtype.ext ((dotProductEquiv K ι).symm_apply_apply y.1)
  right_inv φ := Subtype.ext ((dotProductEquiv K ι).apply_symm_apply φ.1)
  map_add' y₁ y₂ := Subtype.ext (map_add (dotProductEquiv K ι) y₁.1 y₂.1)
  map_smul' r y := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change (r • y.1) ⬝ᵥ x = r • (y.1 ⬝ᵥ x)
    simp only [dotProduct, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

/-- Forward evaluation formula for `Submodule.dotDualLatticeEquivDualLattice`. -/
@[simp]
theorem dotDualLatticeEquivDualLattice_apply [DecidableEq ι] (Λ : Submodule R (ι → K))
    (y : Λ.dotDualLattice K) :
    (dotDualLatticeEquivDualLattice K Λ y : Module.Dual K (ι → K)) =
      dotProductEquiv K ι y.1 := by
  rfl

/-- Inverse evaluation formula for `Submodule.dotDualLatticeEquivDualLattice`. -/
@[simp]
theorem dotDualLatticeEquivDualLattice_symm_apply [DecidableEq ι] (Λ : Submodule R (ι → K))
    (φ : Λ.dualLattice K) :
    ((dotDualLatticeEquivDualLattice K Λ).symm φ : ι → K) =
      (dotProductEquiv K ι).symm φ.1 := by
  rfl

end DotDualLattice

section DotDualLatticeField

variable {R : Type*} (K : Type*) {ι : Type*} [Fintype ι] [CommRing R] [Field K] [Algebra R K]

/-- Over a field `K`, the dot-product dual of the `R`-span of a `K`-basis `b` is the `R`-span
of the dot-product dual basis of `b`. -/
theorem dotDualLattice_span_basis [DecidableEq ι] (b : Module.Basis ι K (ι → K)) :
    (span R (Set.range b)).dotDualLattice K =
      span R (Set.range fun j ↦ (dotProductEquiv K ι).symm (b.dualBasis j)) := by
  have hmap : ((span R (Set.range b)).dualLattice K).comap
      ((dotProductEquiv K ι).toLinearMap.restrictScalars R) =
      (span R (Set.range b.dualBasis)).comap
        ((dotProductEquiv K ι).toLinearMap.restrictScalars R) := by
    rw [b.dualLattice_span]
  rw [dotDualLattice_eq_comap_dualLattice, hmap]
  ext y
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
  constructor
  · intro hy
    have hpre : ((dotProductEquiv K ι).symm.toLinearMap.restrictScalars R)
        (dotProductEquiv K ι y) ∈
        (span R (Set.range b.dualBasis)).map
          ((dotProductEquiv K ι).symm.toLinearMap.restrictScalars R) :=
      Submodule.mem_map_of_mem hy
    rw [Submodule.map_span, ← Set.range_comp] at hpre
    simpa [Function.comp_def] using hpre
  · intro hy
    have hy' : y ∈ (span R (Set.range b.dualBasis)).map
        ((dotProductEquiv K ι).symm.toLinearMap.restrictScalars R) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hy
    rcases Submodule.mem_map.mp hy' with ⟨φ, hφ, rfl⟩
    simpa using hφ

/-- **Dual basis matrix theorem**: if `B : Matrix ι ι K` is invertible (`IsUnit B.det`), then the
dot-product dual of the `R`-span of the columns of `B` is the `R`-span of the columns of
`(B⁻¹)ᵀ`. -/
theorem dotDualLattice_span_eq_transpose_inv [DecidableEq ι] (B : Matrix ι ι K)
    (hB : IsUnit B.det) :
    (span R (Set.range fun j i ↦ B i j)).dotDualLattice K =
      span R (Set.range fun j i ↦ ((B⁻¹)ᵀ) i j) := by
  let b : ι → (ι → K) := fun j i ↦ B i j
  let d : ι → (ι → K) := fun j i ↦ ((B⁻¹)ᵀ) i j
  refine le_antisymm ?_ ?_
  · intro y hy
    have hyb : ∀ j : ι, y ⬝ᵥ b j ∈ (1 : Submodule R K) :=
      fun j ↦ (mem_dotDualLattice_span_iff K _ y).mp hy (b j) ⟨j, rfl⟩
    choose r hr using fun j ↦ Submodule.mem_one.mp (hyb j)
    have hdecomp : y = ∑ j : ι, r j • d j := by
      ext i
      rw [Finset.sum_apply]
      have hsum : (∑ j : ι, (r j • d j) i) = ∑ j : ι, (y ⬝ᵥ b j) * B⁻¹ j i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, Algebra.smul_def, d, Matrix.transpose_apply, hr j]
      rw [hsum]
      symm
      calc
        (∑ j : ι, (y ⬝ᵥ b j) * B⁻¹ j i)
            = ∑ j : ι, ∑ k : ι, y k * (B k j * B⁻¹ j i) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [dotProduct, b, Finset.sum_mul, mul_assoc]
        _ = ∑ k : ι, y k * ∑ j : ι, B k j * B⁻¹ j i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ k : ι, y k * (B * B⁻¹) k i := rfl
        _ = ∑ k : ι, y k * (1 : Matrix ι ι K) k i := by rw [Matrix.mul_nonsing_inv B hB]
        _ = y i := by simp [Matrix.one_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (r j) (Submodule.subset_span ⟨j, rfl⟩)
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, mem_dotDualLattice_span_iff]
    rintro _ ⟨k, rfl⟩
    have hdot : d j ⬝ᵥ b k = if k = j then 1 else 0 := by
      rw [dotProduct_comm]
      exact Matrix.dotProduct_col_transpose_inv B hB k j
    rw [hdot]
    split_ifs
    · exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    · exact (1 : Submodule R K).zero_mem

/-- The dot-product dual of a free full lattice in `ι → K` is again a full lattice. -/
instance isLattice_dotDualLattice [IsFractionRing R K]
    (Λ : Submodule R (ι → K)) [Λ.IsFullLattice K] [Module.Free R Λ] :
    (Λ.dotDualLattice K).IsFullLattice K := by
  classical
  have : FaithfulSMul R K :=
    ⟨fun {r₁ r₂} h ↦ IsFractionRing.injective R K (by simpa [Algebra.smul_def] using h 1)⟩
  have : IsDomain R := IsDomain.of_faithfulSMul R K
  have hmap : (Λ.dualLattice K).map
      ((dotProductEquiv K ι).symm.toLinearMap.restrictScalars R) = Λ.dotDualLattice K := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      rw [dotDualLattice_eq_comap_dualLattice, Submodule.mem_comap]
      simpa using hφ
    · intro hy
      rw [dotDualLattice_eq_comap_dualLattice, Submodule.mem_comap] at hy
      exact ⟨dotProductEquiv K ι y, hy, by simp⟩
  rw [← hmap]
  exact Submodule.isFullLattice_map (Λ.dualLattice K)
    (dotProductEquiv K ι).symm.toLinearMap (dotProductEquiv K ι).symm.surjective

/-- Double dot-product duality for a free full lattice:
`(Λ.dotDualLattice K).dotDualLattice K = Λ`. -/
theorem dotDualLattice_dotDualLattice
    (Λ : Submodule R (ι → K)) [Λ.IsFullLattice K] [Module.Free R Λ] :
    (Λ.dotDualLattice K).dotDualLattice K = Λ := by
  classical
  let bR := Module.Free.chooseBasis R Λ
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  let eκ : Module.Free.ChooseBasisIndex R Λ ≃ ι :=
    (bR.extendOfIsFullLattice K).indexEquiv (Pi.basisFun K ι)
  let b : Module.Basis ι R Λ := bR.reindex eκ
  let e : Module.Basis ι K (ι → K) := b.extendOfIsFullLattice K
  have hΛ : Λ = span R (Set.range e) := (b.span_range_extendOfIsFullLattice (K := K)).symm
  let B : Matrix ι ι K := (Pi.basisFun K ι).toMatrix e
  have hBinv : B * e.toMatrix (Pi.basisFun K ι) = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K ι) e
  have hB : IsUnit B.det := Matrix.isUnit_det_of_right_inverse hBinv
  have hcol : (e : ι → (ι → K)) = fun j i ↦ B i j := by
    ext j i
    simp [B, Module.Basis.toMatrix_apply]
  rw [hΛ, hcol, dotDualLattice_span_eq_transpose_inv K B hB]
  let D : Matrix ι ι K := (B⁻¹)ᵀ
  have hD : IsUnit D.det := by
    rw [Matrix.det_transpose_inv]
    exact hB.inv
  rw [dotDualLattice_span_eq_transpose_inv K D hD]
  have hDinv : D⁻¹ = Bᵀ := Matrix.inv_eq_left_inv (by
    dsimp only [D]
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B hB, Matrix.transpose_one])
  have hDD : (D⁻¹)ᵀ = B := by rw [hDinv, Matrix.transpose_transpose]
  have hcolD : (fun j i ↦ ((D⁻¹)ᵀ) i j) = fun j i ↦ B i j := by rw [hDD]
  rw [hcolD]

end DotDualLatticeField

section UnitBallDet

/-- Any subring `R : Subring K` equal to the closed unit ball `{x : K | ‖x‖ ≤ 1}` has `K` as
its field of fractions. -/
theorem isFractionRing_of_unitBall {K : Type*} [NormedField K] {R : Subring K}
    (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1) : IsFractionRing R K where
  map_units r := by
    change IsUnit (r : K)
    exact isUnit_iff_ne_zero.mpr fun h ↦ nonZeroDivisors.ne_zero r.2 (Subtype.ext h)
  surj x := by
    by_cases hx : ‖x‖ ≤ 1
    · refine ⟨(⟨x, (hR x).mpr hx⟩, 1), ?_⟩
      change x * (1 : K) = x
      rw [mul_one]
    · have hx1 : 1 < ‖x‖ := lt_of_not_ge hx
      have hx_ne : x ≠ 0 := by
        intro h0
        subst h0
        norm_num at hx1
      have hinv : ‖x⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_iff₀.mpr (Or.inr hx1.le)
      refine ⟨(1, ⟨⟨x⁻¹, (hR x⁻¹).mpr hinv⟩, ?_⟩), ?_⟩
      · exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦
          inv_ne_zero hx_ne (congrArg Subtype.val h0)
      · change x * x⁻¹ = 1
        exact mul_inv_cancel₀ hx_ne
  exists_of_eq {r₁ r₂} h := ⟨1, by simpa using Subtype.ext h⟩

/-- Every unit `u : Rˣ` of a ring `R` mapping into the unit ball of a normed field `K` has norm
`1`. -/
theorem norm_unit_eq_one_of_unitBall {K R : Type*} [NormedField K] [CommRing R] [Algebra R K]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) (u : Rˣ) :
    ‖algebraMap R K (u : R)‖ = 1 := by
  have h1 : ‖algebraMap R K (u : R)‖ ≤ 1 := hR u
  have h2 : ‖algebraMap R K ((u⁻¹ : Rˣ) : R)‖ ≤ 1 := hR ((u⁻¹ : Rˣ) : R)
  have hmul : ‖algebraMap R K (u : R)‖ * ‖algebraMap R K ((u⁻¹ : Rˣ) : R)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (algebraMap R K (u : R)),
    norm_nonneg (algebraMap R K ((u⁻¹ : Rˣ) : R))]

/-- For a subring `R : Subring K` contained in the unit ball, every unit `u : Rˣ` has
`‖(u : K)‖ = 1`. -/
theorem norm_subringUnit_eq_one_of_unitBall {K : Type*} [NormedField K] {R : Subring K}
    (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (u : Rˣ) : ‖(u : K)‖ = 1 :=
  norm_unit_eq_one_of_unitBall (fun r ↦ hR r.1 r.2) u

/-- Any matrix `A` over a unit-ball ring `R` with `IsUnit A.det` satisfies
`‖(A.map (algebraMap R K)).det‖ = 1`. -/
theorem norm_det_eq_one_of_isUnit_of_unitBall {K R ι : Type*} [NormedField K] [CommRing R]
    [Algebra R K] [Fintype ι] [DecidableEq ι] (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    {A : Matrix ι ι R} (hA : IsUnit A.det) :
    ‖(A.map (algebraMap R K)).det‖ = 1 := by
  rcases hA with ⟨u, hu⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hu]
  exact norm_unit_eq_one_of_unitBall hR u

/-- Any square matrix over an ultrametric normed field with entries in the closed unit ball has
determinant of norm at most `1`. -/
theorem norm_det_le_one_of_mem_unitBall {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} {B : Matrix (Fin n) (Fin n) K} (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖B.det‖ ≤ 1 := by
  refine (Seminorm.norm_det_le_prod_col_norm B).trans ?_
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact hB i j

end UnitBallDet

section UltrametricLatticeDet

private noncomputable def basisOfSpan {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    {m : ℕ} (α : Fin m → V) (hα : LinearIndependent K α) :
    Module.Basis (Fin m) R (span R (Set.range α)) :=
  have hli : LinearIndependent R (fun j ↦ (⟨α j, subset_span ⟨j, rfl⟩⟩ :
      span R (Set.range α))) := by
    refine linearIndependent_iff'.mpr fun s c hc j hj ↦ ?_
    have hV : ∑ i ∈ s, algebraMap R K (c i) • α i = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
        algebraMap_smul] using h0
    have hK := linearIndependent_iff'.mp hα s (fun i ↦ algebraMap R K (c i)) hV j hj
    exact FaithfulSMul.algebraMap_injective R K (by simpa using hK)
  have hmem : ∀ y (hy : y ∈ span R (Set.range α)), (⟨y, hy⟩ : span R (Set.range α)) ∈
      span R (Set.range fun j ↦ (⟨α j, subset_span ⟨j, rfl⟩⟩ : span R (Set.range α))) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩
      exact subset_span ⟨j, rfl⟩
    | zero => exact zero_mem _
    | add z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
      change (⟨z₁ + z₂, add_mem hz₁ hz₂⟩ : span R (Set.range α)) ∈ _
      simpa using add_mem ih₁ ih₂
    | smul r z hz ih =>
      change (⟨r • z, smul_mem _ r hz⟩ : span R (Set.range α)) ∈ _
      simpa using smul_mem _ r ih
  Module.Basis.mk hli fun x _ ↦ hmem x.1 x.2

private lemma basisOfSpan_apply {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    {m : ℕ} (α : Fin m → V) (hα : LinearIndependent K α) (j : Fin m) :
    (basisOfSpan (R := R) (K := K) α hα j : V) = α j := by
  simp [basisOfSpan]

/-- The ultrametric determinant of an `R`-submodule `Λ ⊆ Fin n → K`, defined as the infimum of
`‖det B‖` over all `R`-bases `b : Module.Basis (Fin n) R Λ` expressed in the standard basis
`Pi.basisFun K (Fin n)`. Over a unit-ball ring `R`, all `R`-bases yield the same value. -/
noncomputable def ultrametricLatticeDet {K R : Type*} [NormedField K] [CommRing R] [Algebra R K]
    {n : ℕ} (Λ : Submodule R (Fin n → K)) : ℝ :=
  sInf {r : ℝ | ∃ b : Module.Basis (Fin n) R Λ,
    ‖((Pi.basisFun K (Fin n)).toMatrix (fun j ↦ (b j : Fin n → K))).det‖ = r}

/-- Defining formula for `Submodule.ultrametricLatticeDet`. -/
theorem ultrametricLatticeDet_def {K R : Type*} [NormedField K] [CommRing R] [Algebra R K]
    {n : ℕ} (Λ : Submodule R (Fin n → K)) :
    Λ.ultrametricLatticeDet =
      sInf {r : ℝ | ∃ b : Module.Basis (Fin n) R Λ,
        ‖((Pi.basisFun K (Fin n)).toMatrix (fun j ↦ (b j : Fin n → K))).det‖ = r} := by
  rfl

/-- `Submodule.ultrametricLatticeDet` is nonnegative. -/
theorem ultrametricLatticeDet_nonneg {K R : Type*} [NormedField K] [CommRing R] [Algebra R K]
    {n : ℕ} (Λ : Submodule R (Fin n → K)) : 0 ≤ Λ.ultrametricLatticeDet :=
  Real.sInf_nonneg fun _ ⟨_, hb⟩ ↦ hb ▸ norm_nonneg _

private lemma toMatrix_piBasisFun_eq_mul_changeOfBasis {K R : Type*} [NormedField K] [CommRing R]
    [Algebra R K] {n : ℕ} {Λ : Submodule R (Fin n → K)} (b₀ b : Module.Basis (Fin n) R Λ) :
    (Pi.basisFun K (Fin n)).toMatrix (fun j ↦ (b j : Fin n → K)) =
      (Pi.basisFun K (Fin n)).toMatrix (fun j ↦ (b₀ j : Fin n → K)) *
        (b₀.toMatrix b).map (algebraMap R K) := by
  ext i j
  rw [Module.Basis.toMatrix_apply, Matrix.mul_apply]
  have hj : (b j : Fin n → K) = ∑ k : Fin n, algebraMap R K (b₀.toMatrix b k j) •
      (b₀ k : Fin n → K) := by
    have hb := (b₀.sum_toMatrix_smul_self b j).symm
    have hval := congrArg Subtype.val hb
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, algebraMap_smul] using hval
  rw [hj]
  simp only [Pi.basisFun_repr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.toMatrix_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Basis independence of `ultrametricLatticeDet`**: over a ring `R` mapping into the closed
unit ball of `K`, `Λ.ultrametricLatticeDet` equals `‖det B‖` for ANY `R`-basis `b` of `Λ`. -/
theorem ultrametricLatticeDet_eq_norm_det {K R : Type*} [NormedField K] [CommRing R] [Algebra R K]
    {n : ℕ} (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) (Λ : Submodule R (Fin n → K))
    (b : Module.Basis (Fin n) R Λ) :
    Λ.ultrametricLatticeDet =
      ‖((Pi.basisFun K (Fin n)).toMatrix (fun j ↦ (b j : Fin n → K))).det‖ := by
  have heq : ∀ b' : Module.Basis (Fin n) R Λ,
      ‖((Pi.basisFun K (Fin n)).toMatrix (fun j ↦ (b' j : Fin n → K))).det‖ =
        ‖((Pi.basisFun K (Fin n)).toMatrix (fun j ↦ (b j : Fin n → K))).det‖ := by
    intro b'
    rw [toMatrix_piBasisFun_eq_mul_changeOfBasis b b', Matrix.det_mul, norm_mul]
    have hCinv : b.toMatrix b' * b'.toMatrix b = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip b b'
    have hCunit : IsUnit (b.toMatrix b').det := Matrix.isUnit_det_of_right_inverse hCinv
    rw [norm_det_eq_one_of_isUnit_of_unitBall hR hCunit, mul_one]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, fun _ ⟨_, hb'⟩ ↦ hb' ▸ norm_nonneg _⟩ ⟨b, rfl⟩
  · exact le_csInf ⟨_, ⟨b, rfl⟩⟩ fun _ ⟨b', hb'⟩ ↦ by rw [← hb', heq b']

/-- For any `K`-linearly independent `n`-tuple `α` spanning `Λ` over `R`, `Λ.ultrametricLatticeDet`
equals `‖det (toMatrix α)‖`. -/
theorem ultrametricLatticeDet_eq_norm_det_of_span {K R : Type*} [NormedField K] [CommRing R]
    [Algebra R K] [FaithfulSMul R K] {n : ℕ} (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    {Λ : Submodule R (Fin n → K)} (α : Fin n → (Fin n → K)) (hα : LinearIndependent K α)
    (hspan : span R (Set.range α) = Λ) :
    Λ.ultrametricLatticeDet = ‖((Pi.basisFun K (Fin n)).toMatrix α).det‖ := by
  subst hspan
  have h := ultrametricLatticeDet_eq_norm_det hR (span R (Set.range α))
    (basisOfSpan (R := R) (K := K) α hα)
  simpa only [basisOfSpan_apply] using h

private noncomputable def latticeFinBasis {K R : Type*} [Field K] [CommRing R] [Algebra R K]
    [IsFractionRing R K] {n : ℕ} (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K]
    [Module.Free R Λ] : Module.Basis (Fin n) R Λ :=
  let _ : Nontrivial R := RingHom.domain_nontrivial (algebraMap R K)
  let bR := Module.Free.chooseBasis R Λ
  let _ : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  have hfin : Module.finrank R Λ = n := by
    have h := Submodule.finrank_eq_finrank K Λ (Submodule.IsFullLattice.span_eq_top (A := K) (M :=
      Λ))
    simpa [Module.finrank_fin_fun] using h
  bR.reindex (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hfin]))

/-- Positivity of `Submodule.ultrametricLatticeDet` for a free full lattice over a unit-ball
ring `R`. -/
theorem ultrametricLatticeDet_pos {K R : Type*} [NormedField K] [CommRing R] [Algebra R K]
    [IsFractionRing R K] {n : ℕ} (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R Λ] :
    0 < Λ.ultrametricLatticeDet := by
  let b := latticeFinBasis Λ
  rw [ultrametricLatticeDet_eq_norm_det hR Λ b]
  let e : Module.Basis (Fin n) K (Fin n → K) := b.extendOfIsFullLattice K
  have hcol : (fun j ↦ (b j : Fin n → K)) = e := by
    ext j i
    simp [e, Module.Basis.extendOfIsFullLattice_apply]
  rw [hcol]
  have hinv : (Pi.basisFun K (Fin n)).toMatrix e * e.toMatrix (Pi.basisFun K (Fin n)) = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin n)) e
  exact norm_pos_iff.mpr (Matrix.isUnit_det_of_right_inverse hinv).ne_zero

/-- Determinant inversion under dot-product duality:
`(Λ.dotDualLattice K).ultrametricLatticeDet = (Λ.ultrametricLatticeDet)⁻¹`. -/
theorem ultrametricLatticeDet_dotDualLattice {K R : Type*} [NormedField K] [CommRing R]
    [Algebra R K] [IsFractionRing R K] {n : ℕ} (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R Λ] :
    (Λ.dotDualLattice K).ultrametricLatticeDet = (Λ.ultrametricLatticeDet)⁻¹ := by
  have : FaithfulSMul R K :=
    ⟨fun {r₁ r₂} h ↦ IsFractionRing.injective R K (by simpa [Algebra.smul_def] using h 1)⟩
  let b := latticeFinBasis Λ
  let e : Module.Basis (Fin n) K (Fin n → K) := b.extendOfIsFullLattice K
  have hΛ : Λ = span R (Set.range e) := (b.span_range_extendOfIsFullLattice (K := K)).symm
  let B : Matrix (Fin n) (Fin n) K := (Pi.basisFun K (Fin n)).toMatrix e
  have hBinv : B * e.toMatrix (Pi.basisFun K (Fin n)) = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin n)) e
  have hB : IsUnit B.det := Matrix.isUnit_det_of_right_inverse hBinv
  have hcol : (e : Fin n → (Fin n → K)) = fun j i ↦ B i j := by
    ext j i
    simp [B, Module.Basis.toMatrix_apply]
  have hdetΛ : Λ.ultrametricLatticeDet = ‖B.det‖ := by
    rw [ultrametricLatticeDet_eq_norm_det hR Λ b]
    have hmat : (Pi.basisFun K (Fin n)).toMatrix (fun j ↦ (b j : Fin n → K)) = B := by
      ext i j
      rw [Module.Basis.toMatrix_apply, ← Module.Basis.extendOfIsFullLattice_apply K b j]
      rfl
    rw [hmat]
  have hdual : Λ.dotDualLattice K = span R (Set.range fun j i ↦ ((B⁻¹)ᵀ) i j) := by
    rw [hΛ, hcol, dotDualLattice_span_eq_transpose_inv K B hB]
  let d : Fin n → (Fin n → K) := fun j i ↦ ((B⁻¹)ᵀ) i j
  have hd_li : LinearIndependent K d := linearIndependent_iff'.mpr fun s c hc k hk ↦ by
    have hdot := congrArg (fun x : Fin n → K ↦ (fun r ↦ B r k) ⬝ᵥ x) hc
    simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at hdot
    rw [Finset.sum_eq_single k] at hdot
    · dsimp only [d] at hdot
      rw [Matrix.dotProduct_col_transpose_inv B hB k k] at hdot
      simpa using hdot
    · intro x _ hxk
      dsimp only [d]
      rw [Matrix.dotProduct_col_transpose_inv B hB k x]
      simp [hxk.symm]
    · intro h
      exact absurd hk h
  have hdetDual : (Λ.dotDualLattice K).ultrametricLatticeDet = ‖((B⁻¹)ᵀ).det‖ := by
    rw [ultrametricLatticeDet_eq_norm_det_of_span hR d hd_li hdual.symm]
    have hmat : (Pi.basisFun K (Fin n)).toMatrix d = (B⁻¹)ᵀ := by
      ext i j
      simp [Module.Basis.toMatrix_apply, d]
    rw [hmat]
  rw [hdetDual, hdetΛ, Matrix.det_transpose_inv, norm_inv]

/-- Subring specialization of `Submodule.ultrametricLatticeDet_dotDualLattice` for any closed
unit-ball subring `R : Subring K`. -/
theorem ultrametricLatticeDet_dotDualLattice_of_unitBall {K : Type*} [NormedField K]
    {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1) {n : ℕ} (Λ : Submodule R (Fin n → K))
    [Λ.IsFullLattice K] [Module.Free R Λ] :
    (Λ.dotDualLattice K).ultrametricLatticeDet = (Λ.ultrametricLatticeDet)⁻¹ := by
  have : IsFractionRing R K := isFractionRing_of_unitBall hR
  exact ultrametricLatticeDet_dotDualLattice (fun r ↦ (hR r.1).mp r.2) Λ

end UltrametricLatticeDet

end Submodule

namespace Seminorm

section PadicHelpers

private noncomputable def finBasisOfFreeFinite {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] :
    Module.Basis (Fin (Module.finrank R M)) R M :=
  (Module.Free.chooseBasis R M).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex R M).symm)

private lemma span_subring_eq_of_range {K V R : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] (s : Set V) :
    (Submodule.span (algebraMap R K).range s : Set V) = (Submodule.span R s : Set V) := by
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
    | smul r y _ ih =>
      rcases r with ⟨_, ⟨r₀, rfl⟩⟩
      change algebraMap R K r₀ • y ∈ Submodule.span R s
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ r₀ ih
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
    | smul r y _ ih =>
      have hmem : algebraMap R K r ∈ (algebraMap R K).range := ⟨r, rfl⟩
      rw [← algebraMap_smul K r y]
      exact Submodule.smul_mem (Submodule.span (algebraMap R K).range s) ⟨_, hmem⟩ ih

private noncomputable def permIsometry {K : Type*} [NormedField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : (Fin n → K) ≃ₗᵢ[K] (Fin n → K) where
  toFun v i := v (σ.symm i)
  invFun v i := v (σ i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      exact norm_le_pi_norm v (σ.symm i)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa using norm_le_pi_norm (fun k ↦ v (σ.symm k)) (σ i)

private lemma permIsometry_dotProduct {K : Type*} [NormedField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x y : Fin n → K) :
    permIsometry (K := K) σ x ⬝ᵥ permIsometry (K := K) σ y = x ⬝ᵥ y := by
  simpa [permIsometry, dotProduct] using Equiv.sum_comp σ.symm (fun i ↦ x i * y i)

end PadicHelpers

section PadicSuccessiveMax

variable {K V R : Type*} [NormedField K] [AddCommGroup V] [Module K V] [CommRing R] [Module R V]

/-- The `i`-th ultrametric successive maximum `λ̃_i(Λ, N)` (0-indexed in `ℕ`) of an `R`-lattice
`Λ` relative to a seminorm `N`, defined as the infimum of `N (b i)` over all `R`-bases `b` of `Λ`
ordered by non-increasing `N`-norm (`0` for `i ≥ finrank R Λ`). -/
noncomputable def padicSuccessiveMax (N : Seminorm K V) (Λ : Submodule R V) (i : ℕ) : ℝ :=
  if hi : i < Module.finrank R Λ then
    sInf {r : ℝ | ∃ b : Module.Basis (Fin (Module.finrank R Λ)) R Λ,
      Antitone (fun j ↦ N (b j).1) ∧ N (b ⟨i, hi⟩).1 = r}
  else 0

/-- Defining formula for `Seminorm.padicSuccessiveMax`. -/
theorem padicSuccessiveMax_def (N : Seminorm K V) (Λ : Submodule R V) (i : ℕ) :
    N.padicSuccessiveMax Λ i =
      if hi : i < Module.finrank R Λ then
        sInf {r : ℝ | ∃ b : Module.Basis (Fin (Module.finrank R Λ)) R Λ,
          Antitone (fun j ↦ N (b j).1) ∧ N (b ⟨i, hi⟩).1 = r}
      else 0 := by
  rfl

/-- Unfolding `Seminorm.padicSuccessiveMax` inside `i < Module.finrank R Λ`. -/
theorem padicSuccessiveMax_of_lt (N : Seminorm K V) (Λ : Submodule R V)
    {i : ℕ} (hi : i < Module.finrank R Λ) :
    N.padicSuccessiveMax Λ i =
      sInf {r : ℝ | ∃ b : Module.Basis (Fin (Module.finrank R Λ)) R Λ,
        Antitone (fun j ↦ N (b j).1) ∧ N (b ⟨i, hi⟩).1 = r} := by
  rw [padicSuccessiveMax_def, dite_eq_left]

/-- `Seminorm.padicSuccessiveMax` vanishes for indices `i ≥ Module.finrank R Λ`. -/
theorem padicSuccessiveMax_of_ge (N : Seminorm K V) (Λ : Submodule R V)
    {i : ℕ} (hi : Module.finrank R Λ ≤ i) :
    N.padicSuccessiveMax Λ i = 0 := by
  rw [padicSuccessiveMax_def, dite_eq_right]
  exact fun h ↦ absurd h (not_lt_of_ge hi)

/-- `Seminorm.padicSuccessiveMax` is always nonnegative. -/
theorem padicSuccessiveMax_nonneg (N : Seminorm K V) (Λ : Submodule R V) (i : ℕ) :
    0 ≤ N.padicSuccessiveMax Λ i := by
  by_cases hi : i < Module.finrank R Λ
  · rw [padicSuccessiveMax_of_lt N Λ hi]
    exact Real.sInf_nonneg fun _ ⟨_, _, hb⟩ ↦ hb ▸ apply_nonneg _ _
  · rw [padicSuccessiveMax_of_ge N Λ (not_lt.mp hi)]

private lemma exists_antitone_basis (N : Seminorm K V) (Λ : Submodule R V)
    [Module.Free R Λ] [Module.Finite R Λ] :
    ∃ b : Module.Basis (Fin (Module.finrank R Λ)) R Λ, Antitone (fun j ↦ N (b j).1) := by
  by_cases hR : Nontrivial R
  · have : Nontrivial R := hR
    let b₀ := finBasisOfFreeFinite (R := R) (M := Λ)
    let σ : Equiv.Perm (Fin (Module.finrank R Λ)) := Tuple.sortDesc (fun j ↦ N (b₀ j).1)
    refine ⟨b₀.reindex σ.symm, fun j₁ j₂ hj ↦ ?_⟩
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact Tuple.antitone_sortDesc (fun j ↦ N (b₀ j).1) hj
  · rw [not_nontrivial_iff_subsingleton] at hR
    have hfin : Module.finrank R Λ = 1 := Module.finrank_subsingleton
    let v : Fin 1 → Λ := fun _ ↦ 0
    let b₀ : Module.Basis (Fin 1) R Λ :=
      Module.Basis.mk (v := v) (linearIndependent_iff'.mpr fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
        fun x _ ↦ by
          have : Subsingleton Λ := Module.subsingleton R Λ
          rw [Subsingleton.elim x 0]
          exact zero_mem _
    refine ⟨b₀.reindex (finCongr hfin.symm), fun _ _ _ ↦ ?_⟩
    have : Subsingleton Λ := Module.subsingleton R Λ
    exact le_of_eq (congrArg (fun x : Λ ↦ N x.1) (Subsingleton.elim _ _))

/-- Monotonicity of successive maxima: `i ≤ j → λ̃_j(Λ, N) ≤ λ̃_i(Λ, N)`. -/
theorem antitone_padicSuccessiveMax (N : Seminorm K V) (Λ : Submodule R V)
    [Module.Free R Λ] [Module.Finite R Λ] :
    Antitone (N.padicSuccessiveMax Λ) := by
  intro i j hij
  by_cases hj : j < Module.finrank R Λ
  · have hi : i < Module.finrank R Λ := lt_of_le_of_lt hij hj
    rw [padicSuccessiveMax_of_lt N Λ hi, padicSuccessiveMax_of_lt N Λ hj]
    obtain ⟨b₀, hb₀⟩ := exists_antitone_basis N Λ
    refine le_csInf ⟨N (b₀ ⟨i, hi⟩).1, b₀, hb₀, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    have hbdd : BddBelow {r : ℝ | ∃ b : Module.Basis (Fin (Module.finrank R Λ)) R Λ,
        Antitone (fun k ↦ N (b k).1) ∧ N (b ⟨j, hj⟩).1 = r} :=
      ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ apply_nonneg _ _⟩
    exact (csInf_le hbdd ⟨b, hb, rfl⟩).trans (hb (Fin.mk_le_mk.mpr hij))
  · rw [padicSuccessiveMax_of_ge N Λ (not_lt.mp hj)]
    exact padicSuccessiveMax_nonneg N Λ i

/-- Any `R`-basis `b` of `Λ` with non-increasing `N`-norms bounds `padicSuccessiveMax N Λ i` from
above. -/
theorem padicSuccessiveMax_le_of_basis (N : Seminorm K V) (Λ : Submodule R V)
    (b : Module.Basis (Fin (Module.finrank R Λ)) R Λ) (hb : Antitone (fun j ↦ N (b j).1))
    {i : ℕ} (hi : i < Module.finrank R Λ) :
    N.padicSuccessiveMax Λ i ≤ N (b ⟨i, hi⟩).1 := by
  rw [padicSuccessiveMax_of_lt N Λ hi]
  exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ apply_nonneg _ _⟩ ⟨b, hb, rfl⟩

private lemma exists_perm_ge_le {m : ℕ} (i : ℕ) (hi : i < m) (σ : Equiv.Perm (Fin m)) :
    ∃ j : Fin m, i ≤ (j : ℕ) ∧ (σ j : ℕ) ≤ i := by
  by_contra hno
  push Not at hno
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ i ≤ (j : ℕ)
  let T : Finset (Fin m) := Finset.univ.filter fun r ↦ (r : ℕ) ≤ i
  have himg : S.image σ ⊆ Tᶜ := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact Finset.mem_compl.mpr (by simpa [T] using hno j (Finset.mem_filter.mp hj).2)
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ σ.injective] at hcard
  have hS : S.card = m - i := by
    rw [show S = Finset.Ici ⟨i, hi⟩ from by ext j; simp [S, Fin.le_def], Fin.card_Ici]
  have hT : T.card = i + 1 := by
    rw [show T = Finset.Iic ⟨i, hi⟩ from by ext r; simp [T, Fin.le_def], Fin.card_Iic]
  have hTc : Tᶜ.card = m - (i + 1) := by rw [Finset.card_compl, Fintype.card_fin, hT]
  omega

/-- Monotonicity of `padicSuccessiveMax` in the seminorm `N`. -/
theorem padicSuccessiveMax_le_of_le {N₁ N₂ : Seminorm K V} (hle : ∀ v : V, N₁ v ≤ N₂ v)
    (Λ : Submodule R V) [Module.Free R Λ] [Module.Finite R Λ] (i : ℕ) :
    N₁.padicSuccessiveMax Λ i ≤ N₂.padicSuccessiveMax Λ i := by
  classical
  by_cases hi : i < Module.finrank R Λ
  · rw [padicSuccessiveMax_of_lt N₁ Λ hi, padicSuccessiveMax_of_lt N₂ Λ hi]
    obtain ⟨b₀, hb₀⟩ := exists_antitone_basis N₂ Λ
    refine le_csInf ⟨N₂ (b₀ ⟨i, hi⟩).1, b₀, hb₀, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    let σ : Equiv.Perm (Fin (Module.finrank R Λ)) := Tuple.sortDesc (fun j ↦ N₁ (b j).1)
    let b' : Module.Basis (Fin (Module.finrank R Λ)) R Λ := b.reindex σ.symm
    have hb' : Antitone (fun j ↦ N₁ (b' j).1) := fun j₁ j₂ hj ↦ by
      simp only [b', Module.Basis.reindex_apply, Equiv.symm_symm]
      exact Tuple.antitone_sortDesc (fun j ↦ N₁ (b j).1) hj
    have hle' : N₁.padicSuccessiveMax Λ i ≤ N₁ (b' ⟨i, hi⟩).1 :=
      padicSuccessiveMax_le_of_basis N₁ Λ b' hb' hi
    rw [padicSuccessiveMax_of_lt N₁ Λ hi] at hle'
    refine hle'.trans ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk_ge, hσk_le⟩ := exists_perm_ge_le i hi σ.symm
    let j := σ.symm k
    have hj_le : (j : ℕ) ≤ i := hσk_le
    have hσj_ge : i ≤ (σ j : ℕ) := by simpa [j] using hk_ge
    have h2 : N₁ (b' ⟨i, hi⟩).1 ≤ N₁ (b (σ j)).1 := by
      simpa [b', Module.Basis.reindex_apply] using hb' (Fin.le_def.mpr hj_le)
    have h3 : N₁ (b (σ j)).1 ≤ N₂ (b (σ j)).1 := hle (b (σ j)).1
    have h4 : N₂ (b (σ j)).1 ≤ N₂ (b ⟨i, hi⟩).1 := hb (Fin.mk_le_mk.mpr hσj_ge)
    linarith
  · rw [padicSuccessiveMax_of_ge N₁ Λ (not_lt.mp hi),
      padicSuccessiveMax_of_ge N₂ Λ (not_lt.mp hi)]

/-- Scalar homogeneity of `padicSuccessiveMax` by nonnegative real scalars `c : ℝ≥0`. -/
theorem padicSuccessiveMax_smul (c : ℝ≥0) (N : Seminorm K V) (Λ : Submodule R V) (i : ℕ) :
    (c • N).padicSuccessiveMax Λ i = c * N.padicSuccessiveMax Λ i := by
  by_cases hi : i < Module.finrank R Λ
  · rw [padicSuccessiveMax_of_lt (c • N) Λ hi, padicSuccessiveMax_of_lt N Λ hi]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [zero_smul, zero_apply, NNReal.coe_zero, zero_mul]
      by_cases hne : Nonempty (Module.Basis (Fin (Module.finrank R Λ)) R Λ)
      · rcases hne with ⟨b⟩
        have hset : {r : ℝ | ∃ _ : Module.Basis (Fin (Module.finrank R Λ)) R Λ,
            Antitone (fun _ : Fin (Module.finrank R Λ) ↦ (0 : ℝ)) ∧ (0 : ℝ) = r} = {0} :=
          Set.ext fun r ↦ ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨b, fun _ _ _ ↦ le_rfl, h.symm⟩⟩
        rw [hset, csInf_singleton]
      · have hempty : {r : ℝ | ∃ _ : Module.Basis (Fin (Module.finrank R Λ)) R Λ,
            Antitone (fun _ : Fin (Module.finrank R Λ) ↦ (0 : ℝ)) ∧ (0 : ℝ) = r} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨b, _, _⟩ ↦ hne ⟨b⟩
        rw [hempty, Real.sInf_empty]
    · have hc : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
      rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc.le]
      congr 1
      ext r
      simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', smul_eq_mul, Set.mem_ofPred_eq,
        smul_apply, NNReal.smul_def]
      constructor
      · rintro ⟨b, hb, hb_eq⟩
        refine ⟨b, fun j₁ j₂ hj ↦ (mul_le_mul_iff_right₀ hc).mp (hb hj), ?_⟩
        rw [← hb_eq, inv_mul_cancel_left₀ hc.ne']
      · rintro ⟨b, hb, hb_eq⟩
        refine ⟨b, fun j₁ j₂ hj ↦ mul_le_mul_of_nonneg_left (hb hj) hc.le, ?_⟩
        rw [hb_eq, mul_inv_cancel_left₀ hc.ne']
  · rw [padicSuccessiveMax_of_ge (c • N) Λ (not_lt.mp hi),
      padicSuccessiveMax_of_ge N Λ (not_lt.mp hi), mul_zero]

variable [Algebra R K]

/-- The `R`-finrank of the `R`-span of a `K`-linearly independent `m`-tuple equals `m`. -/
theorem finrank_span_of_linearIndependent [IsScalarTower R K V] [FaithfulSMul R K] {m : ℕ}
    (α : Fin m → V) (hα : LinearIndependent K α) :
    Module.finrank R (Submodule.span R (Set.range α)) = m := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R K)
  simpa using Module.finrank_eq_card_basis (Submodule.basisOfSpan (R := R) (K := K) α hα)

/-- **Generating basis upper bound**: if `Λ` is spanned over `R` by a `K`-linearly independent
family `α : Fin m → V` ordered by non-increasing `N`-norms, then `N.padicSuccessiveMax Λ i ≤
N (α ⟨i, hi⟩)` for every `i < m`. -/
theorem padicSuccessiveMax_le_of_span [IsScalarTower R K V] [FaithfulSMul R K]
    (N : Seminorm K V) {Λ : Submodule R V} {m : ℕ} (α : Fin m → V)
    (hα_li : LinearIndependent K α) (hα_span : Submodule.span R (Set.range α) = Λ)
    (hα_anti : Antitone (N ∘ α)) {i : ℕ} (hi : i < m) :
    N.padicSuccessiveMax Λ i ≤ N (α ⟨i, hi⟩) := by
  subst hα_span
  have hfin : Module.finrank R (Submodule.span R (Set.range α)) = m :=
    finrank_span_of_linearIndependent (R := R) α hα_li
  let b : Module.Basis (Fin (Module.finrank R (Submodule.span R (Set.range α)))) R
      (Submodule.span R (Set.range α)) :=
    (Submodule.basisOfSpan (R := R) (K := K) α hα_li).reindex (finCongr hfin.symm)
  have hb_anti : Antitone (fun j ↦ N (b j).1) := fun j₁ j₂ hj₁₂ ↦ by
    simp only [b, Module.Basis.reindex_apply, Submodule.basisOfSpan_apply]
    exact hα_anti (Fin.mk_le_mk.mpr (by simpa [finCongr_apply] using Fin.mk_le_mk.mp hj₁₂))
  have hle := padicSuccessiveMax_le_of_basis N (Submodule.span R (Set.range α)) b hb_anti
    (hfin.symm ▸ hi)
  simpa [b, Module.Basis.reindex_apply, finCongr_apply, Submodule.basisOfSpan_apply] using hle

/-- Every vector in `Submodule.span R (Set.range α)` has `N`-norm bounded by `max_j N (α j)` when
`N` is ultrametric and `R` acts inside the unit ball of `K`. -/
theorem norm_le_max_of_mem_span [IsScalarTower R K V] {N : Seminorm K V}
    (hN_ultra : IsNonarchimedean N) (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    {m : ℕ} (α : Fin m → V) (hm : 0 < m) (hα_anti : Antitone (N ∘ α)) {x : V}
    (hx : x ∈ Submodule.span R (Set.range α)) :
    N x ≤ N (α ⟨0, hm⟩) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩
    exact hα_anti (Nat.zero_le _)
  | zero => simp [apply_nonneg]
  | add y₁ y₂ _ _ ih₁ ih₂ => exact (hN_ultra y₁ y₂).trans (max_le ih₁ ih₂)
  | smul r y _ ih =>
    rw [← algebraMap_smul K r y, map_smul_eq_mul]
    calc
      ‖algebraMap R K r‖ * N y ≤ 1 * N y := mul_le_mul_of_nonneg_right (hR r) (apply_nonneg _ _)
      _ = N y := one_mul _
      _ ≤ N (α ⟨0, hm⟩) := ih

/-- Every vector in a lattice `Λ` has `N`-norm bounded by the first successive maximum
`N.padicSuccessiveMax Λ 0`. -/
theorem norm_le_padicSuccessiveMax_zero [IsScalarTower R K V] {N : Seminorm K V}
    (hN_ultra : IsNonarchimedean N) (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    (Λ : Submodule R V) [Module.Free R Λ] [Module.Finite R Λ] (hpos : 0 < Module.finrank R Λ)
    {x : V} (hx : x ∈ Λ) :
    N x ≤ N.padicSuccessiveMax Λ 0 := by
  rw [padicSuccessiveMax_of_lt N Λ hpos]
  obtain ⟨b₀, hb₀⟩ := exists_antitone_basis N Λ
  refine le_csInf ⟨N (b₀ ⟨0, hpos⟩).1, b₀, hb₀, rfl⟩ ?_
  rintro _ ⟨b, hb, rfl⟩
  have hmem : x ∈ Submodule.span R (Set.range fun j ↦ (b j : V)) := by
    have hsp : (⟨x, hx⟩ : Λ) ∈ Submodule.span R (Set.range b) := b.mem_span ⟨x, hx⟩
    have hmap := Submodule.mem_map_of_mem (f := Λ.subtype) hsp
    rwa [Submodule.map_span, ← Set.range_comp] at hmap
  exact norm_le_max_of_mem_span hN_ultra hR (fun j ↦ (b j : V)) hpos hb hmem

/-- **First successive maximum characterization**: for any sorted generating `K`-linearly
independent family `α` of `Λ`, `N.padicSuccessiveMax Λ 0 = N (α ⟨0, hm⟩)`. -/
theorem padicSuccessiveMax_zero_eq_of_span [IsScalarTower R K V] [FaithfulSMul R K]
    {N : Seminorm K V} (hN_ultra : IsNonarchimedean N) (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    {Λ : Submodule R V} {m : ℕ} (α : Fin m → V) (hm : 0 < m)
    (hα_li : LinearIndependent K α) (hα_span : Submodule.span R (Set.range α) = Λ)
    (hα_anti : Antitone (N ∘ α)) :
    N.padicSuccessiveMax Λ 0 = N (α ⟨0, hm⟩) := by
  refine le_antisymm (padicSuccessiveMax_le_of_span N α hα_li hα_span hα_anti hm) ?_
  subst hα_span
  have hfin : Module.finrank R (Submodule.span R (Set.range α)) = m :=
    finrank_span_of_linearIndependent (R := R) α hα_li
  let b := Submodule.basisOfSpan (R := R) (K := K) α hα_li
  have : Module.Free R (Submodule.span R (Set.range α)) := Module.Free.of_basis b
  have : Module.Finite R (Submodule.span R (Set.range α)) := Module.Finite.of_basis b
  exact norm_le_padicSuccessiveMax_zero hN_ultra hR _ (hfin.symm ▸ hm)
    (Submodule.subset_span ⟨⟨0, hm⟩, rfl⟩)

private lemma det_lt_one_of_lt_one_block [IsUltrametricDist K] {m : ℕ} (i : ℕ) (hi : i < m)
    {C : Matrix (Fin m) (Fin m) K} (hle : ∀ r j, ‖C r j‖ ≤ 1)
    (hlt : ∀ r j : Fin m, (r : ℕ) ≤ i → i ≤ (j : ℕ) → ‖C r j‖ < 1) :
    ‖C.det‖ < 1 := by
  rw [Matrix.det_apply]
  have hsum : ‖∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ j : Fin m, C (σ j) j‖ ≤
      ((Finset.univ.sup (α := ℝ≥0) fun σ : Equiv.Perm (Fin m) ↦
        ‖Equiv.Perm.sign σ • ∏ j : Fin m, C (σ j) j‖.toNNReal) : ℝ) := by
    have h := isNonarchimedean_sum_le (N := normSeminorm K K)
      (fun x y ↦ IsUltrametricDist.norm_add_le_max x y) Finset.univ
      (fun σ : Equiv.Perm (Fin m) ↦ Equiv.Perm.sign σ • ∏ j : Fin m, C (σ j) j)
    simpa [coe_normSeminorm] using h
  refine hsum.trans_lt ?_
  rw [← Real.coe_toNNReal 1 zero_le_one, NNReal.coe_lt_coe, Finset.sup_lt_iff]
  · intro σ _
    rw [Real.toNNReal_lt_toNNReal_iff zero_lt_one]
    have hsign : ‖Equiv.Perm.sign σ • ∏ j : Fin m, C (σ j) j‖ = ‖∏ j : Fin m, C (σ j) j‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, norm_prod]
    obtain ⟨j₀, hj₀_ge, hσj₀_le⟩ := exists_perm_ge_le i hi σ
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖C (σ j) j‖) (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, ‖C (σ j) j‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hle (σ j) j
    calc
      ‖C (σ j₀) j₀‖ * ∏ j ∈ Finset.univ.erase j₀, ‖C (σ j) j‖
          ≤ ‖C (σ j₀) j₀‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ = ‖C (σ j₀) j₀‖ := mul_one _
      _ < 1 := hlt (σ j₀) j₀ hσj₀_le hj₀_ge
  · simp

/-- **Exact evaluation on an `N`-orthogonal `R`-basis**: if `b : Module.Basis (Fin m) R Λ` is
`N`-orthogonal and sorted by non-increasing `N`-norm, then
`N.padicSuccessiveMax Λ i = N (b ⟨i, hi⟩).1` for every `i < m`. -/
theorem padicSuccessiveMax_eq_of_isUltrametricOrthogonal_basis [IsUltrametricDist K]
    [IsScalarTower R K V] (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) {N : Seminorm K V}
    {Λ : Submodule R V} {m : ℕ} (b : Module.Basis (Fin m) R Λ)
    (hb_orth : N.IsUltrametricOrthogonal (fun j ↦ (b j).1))
    (hb_anti : Antitone (fun j ↦ N (b j).1)) {i : ℕ} (hi : i < m) :
    N.padicSuccessiveMax Λ i = N (b ⟨i, hi⟩).1 := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R K)
  have hfin : Module.finrank R Λ = m := by simpa using Module.finrank_eq_card_basis b
  let b' : Module.Basis (Fin (Module.finrank R Λ)) R Λ := b.reindex (finCongr hfin.symm)
  have hb'_anti : Antitone (fun j ↦ N (b' j).1) := fun j₁ j₂ hj ↦ by
    simp only [b', Module.Basis.reindex_apply]
    exact hb_anti (Fin.mk_le_mk.mpr (by simpa [finCongr_apply] using Fin.mk_le_mk.mp hj))
  have hle : N.padicSuccessiveMax Λ i ≤ N (b ⟨i, hi⟩).1 := by
    have h := padicSuccessiveMax_le_of_basis N Λ b' hb'_anti (hfin.symm ▸ hi)
    simpa [b', Module.Basis.reindex_apply, finCongr_apply] using h
  refine le_antisymm hle ?_
  rw [padicSuccessiveMax_of_lt N Λ (hfin.symm ▸ hi)]
  refine le_csInf ⟨N (b ⟨i, hi⟩).1, b', hb'_anti,
    by simp [b', Module.Basis.reindex_apply, finCongr_apply]⟩ ?_
  rintro _ ⟨v, hv_anti, rfl⟩
  by_contra hlt
  push Not at hlt
  let v₀ : Module.Basis (Fin m) R Λ := v.reindex (finCongr hfin)
  let C : Matrix (Fin m) (Fin m) R := b.toMatrix v₀
  let CK : Matrix (Fin m) (Fin m) K := C.map (algebraMap R K)
  have hCinv : C * v₀.toMatrix b = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b v₀
  have hCK_det : ‖CK.det‖ = 1 :=
    Submodule.norm_det_eq_one_of_isUnit_of_unitBall hR (Matrix.isUnit_det_of_right_inverse hCinv)
  have hle_one : ∀ r j, ‖CK r j‖ ≤ 1 := fun r j ↦ hR (C r j)
  have hlt_block : ∀ r j : Fin m, (r : ℕ) ≤ i → i ≤ (j : ℕ) → ‖CK r j‖ < 1 := by
    intro r j hr hj
    have hvj : (v₀ j : V) = ∑ k : Fin m, CK k j • (b k : V) := by
      have hrep := (b.sum_toMatrix_smul_self v₀ j).symm
      have hval := congrArg Subtype.val hrep
      simpa only [C, CK, Submodule.coe_sum, Submodule.coe_smul_of_tower, algebraMap_smul,
        Matrix.map_apply] using hval
    have horth := hb_orth.norm_smul_le_univ (fun k ↦ CK k j) r
    rw [← hvj, map_smul_eq_mul] at horth
    have hvj_le : N (v₀ j).1 ≤ N (v ⟨i, hfin.symm ▸ hi⟩).1 := by
      simp only [v₀, Module.Basis.reindex_apply]
      exact hv_anti (Fin.mk_le_mk.mpr (by simpa [finCongr_apply] using hj))
    have hbr_ge : N (b ⟨i, hi⟩).1 ≤ N (b r).1 := hb_anti (Fin.mk_le_mk.mpr hr)
    have hbr_pos : 0 < N (b r).1 :=
      lt_of_le_of_lt (apply_nonneg _ _) (lt_of_lt_of_le hlt hbr_ge)
    have hmul_lt : ‖CK r j‖ * N (b r).1 < 1 * N (b r).1 := by
      rw [one_mul]
      exact lt_of_le_of_lt (horth.trans hvj_le) (lt_of_lt_of_le hlt hbr_ge)
    exact (mul_lt_mul_iff_left₀ hbr_pos).mp hmul_lt
  have hlt_det := det_lt_one_of_lt_one_block i hi hle_one hlt_block
  linarith

/-- **Exact evaluation on an `N`-orthogonal `R`-spanning family**: if `α : Fin m → V` is
`K`-linearly independent, `N`-orthogonal, ordered by non-increasing `N`-norms, and spans `Λ` over
`R`, then `N.padicSuccessiveMax Λ i = N (α ⟨i, hi⟩)` for every `i < m`. -/
theorem padicSuccessiveMax_eq_of_isUltrametricOrthogonal [IsUltrametricDist K]
    [IsScalarTower R K V] [FaithfulSMul R K] (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    {N : Seminorm K V} {Λ : Submodule R V} {m : ℕ} (α : Fin m → V)
    (hα_li : LinearIndependent K α) (hα_span : Submodule.span R (Set.range α) = Λ)
    (hα_orth : N.IsUltrametricOrthogonal α) (hα_anti : Antitone (N ∘ α)) {i : ℕ} (hi : i < m) :
    N.padicSuccessiveMax Λ i = N (α ⟨i, hi⟩) := by
  subst hα_span
  let b := Submodule.basisOfSpan (R := R) (K := K) α hα_li
  have hb_orth : N.IsUltrametricOrthogonal (fun j ↦ (b j).1) := by
    simpa [b, Submodule.basisOfSpan_apply] using hα_orth
  have hb_anti : Antitone (fun j ↦ N (b j).1) := fun j₁ j₂ hj ↦ by
    simpa [b, Submodule.basisOfSpan_apply] using hα_anti hj
  have h := padicSuccessiveMax_eq_of_isUltrametricOrthogonal_basis hR b hb_orth hb_anti hi
  simpa [b, Submodule.basisOfSpan_apply] using h

/-- **Constructive orthogonalization attains all successive maxima** (for any closed unit-ball
subring `R : Subring K`): running `N.orthogAlgorithm e α` on a `K`-linearly independent family `α`
produces an ordered `N`-orthogonal `R`-basis `β` of `Λ = span R (range α)` with
`N.padicSuccessiveMax Λ i = N (β ⟨i, hi⟩)` for every `i < m`. -/
theorem padicSuccessiveMax_orthogAlgorithm [IsUltrametricDist K]
    {N : Seminorm K V} (hN_pos : PaperLib.Seminorm.IsPosDef N) (hN_ultra : IsNonarchimedean N)
    {R₀ : Subring K} (hR₀ : ∀ x : K, x ∈ R₀ ↔ ‖x‖ ≤ 1)
    {n m : ℕ} (e : Module.Basis (Fin n) K V) (he : N.IsUltrametricOrthogonal e)
    (α : Fin m → V) (hα : LinearIndependent K α) :
    let β := (N.orthogAlgorithm e α).1
    let Λ := Submodule.span R₀ (Set.range α)
    Submodule.span R₀ (Set.range β) = Λ ∧ LinearIndependent K β ∧ N.IsUltrametricOrthogonal β ∧
      Antitone (N ∘ β) ∧ ∀ i (hi : i < m), N.padicSuccessiveMax Λ i = N (β ⟨i, hi⟩) := by
  have hcorr := N.orthogAlgorithm_correct hN_pos hN_ultra hR₀ e he α hα
  refine ⟨hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2.1, fun i hi ↦ ?_⟩
  exact padicSuccessiveMax_eq_of_isUltrametricOrthogonal (fun r ↦ (hR₀ r.1).mp r.2)
    (N.orthogAlgorithm e α).1 hcorr.2.1 hcorr.1 hcorr.2.2.1 hcorr.2.2.2.1 hi

/-- **Existence of an `N`-orthogonal `R`-basis attaining all successive maxima** over any unit-ball
ring `R` with `[IsScalarTower R K V] [FaithfulSMul R K]`. -/
theorem exists_isUltrametricOrthogonal_basis_eq_padicSuccessiveMax [IsUltrametricDist K]
    [IsScalarTower R K V] [FaithfulSMul R K] {N : Seminorm K V}
    (hN_pos : PaperLib.Seminorm.IsPosDef N)
    (hN_ultra : IsNonarchimedean N) (hR : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ ‖x‖ ≤ 1)
    {n m : ℕ} (e : Module.Basis (Fin n) K V) (he : N.IsUltrametricOrthogonal e)
    (α : Fin m → V) (hα : LinearIndependent K α) :
    let Λ : Submodule R V := Submodule.span R (Set.range α)
    ∃ β : Fin m → V, Submodule.span R (Set.range β) = Λ ∧ LinearIndependent K β ∧
      N.IsUltrametricOrthogonal β ∧ Antitone (N ∘ β) ∧
      ∀ i (hi : i < m), N.padicSuccessiveMax Λ i = N (β ⟨i, hi⟩) := by
  let R₀ : Subring K := (algebraMap R K).range
  have hR₀ : ∀ x : K, x ∈ R₀ ↔ ‖x‖ ≤ 1 := hR
  have hcorr := N.orthogAlgorithm_correct hN_pos hN_ultra hR₀ e he α hα
  let β := (N.orthogAlgorithm e α).1
  have hspan : Submodule.span R (Set.range β) = Submodule.span R (Set.range α) := by
    ext x
    rw [← SetLike.mem_coe, ← span_subring_eq_of_range (R := R) (K := K), hcorr.1,
      span_subring_eq_of_range (R := R) (K := K), SetLike.mem_coe]
  refine ⟨β, hspan, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2.1, fun i hi ↦ ?_⟩
  exact padicSuccessiveMax_eq_of_isUltrametricOrthogonal
    (fun r ↦ (hR (algebraMap R K r)).mp ⟨r, rfl⟩) β hcorr.2.1 hspan
    hcorr.2.2.1 hcorr.2.2.2.1 hi

/-- **Rank-1 successive maximum**: for any nonzero vector `v : V`, the rank-1 lattice
`Submodule.span R {v}` has `N.padicSuccessiveMax (Submodule.span R {v}) 0 = N v`. -/
theorem padicSuccessiveMax_span_singleton [IsUltrametricDist K] [IsScalarTower R K V]
    [FaithfulSMul R K] (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) (N : Seminorm K V)
    {v : V} (hv : v ≠ 0) :
    N.padicSuccessiveMax (Submodule.span R {v}) 0 = N v := by
  let α : Fin 1 → V := fun _ ↦ v
  have hspan : Submodule.span R (Set.range α) = Submodule.span R {v} := by simp [α]
  have hli : LinearIndependent K α := linearIndependent_iff'.mpr fun s c hc i hi ↦ by
    have hc0 : ∑ j ∈ s, c j = 0 :=
      (smul_eq_zero.mp (by simpa [Finset.sum_smul, α] using hc)).resolve_right hv
    have hs : s = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Fin.eq_zero i ▸ hi, fun j _ ↦ Fin.eq_zero j⟩
    subst hs
    simpa [Fin.eq_zero i] using hc0
  have horth : N.IsUltrametricOrthogonal α := fun s c ↦ by
    by_cases hs : (0 : Fin 1) ∈ s
    · have hseq : s = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hs, fun j _ ↦ Fin.eq_zero j⟩
      subst hseq
      simp [α, apply_nonneg]
    · have hsempty : s = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ hs (Fin.eq_zero j ▸ hj)
      subst hsempty
      simp
  exact padicSuccessiveMax_eq_of_isUltrametricOrthogonal hR α hli hspan
    horth (fun _ _ _ ↦ le_rfl) Nat.zero_lt_one

/-- **Coordinate-space orthogonalization**: every full `R`-lattice `Λ ⊆ Fin n → K` admits an
`M`-orthogonal `R`-basis `β` ordered by non-increasing maximum norms `‖β 0‖ ≥ ⋯ ≥ ‖β (n - 1)‖`
such that `padicSuccessiveMax (normSeminorm K (Fin n → K)) Λ i = ‖β ⟨i, hi⟩‖`. -/
theorem exists_isUltrametricOrthogonal_basis_eq_padicSuccessiveMax_pi [IsUltrametricDist K]
    [IsFractionRing R K] (hR : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ ‖x‖ ≤ 1)
    {n : ℕ} (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R Λ] :
    ∃ β : Fin n → (Fin n → K), Submodule.span R (Set.range β) = Λ ∧
      LinearIndependent K β ∧
      (normSeminorm K (Fin n → K)).IsUltrametricOrthogonal β ∧
      Antitone (fun j ↦ ‖β j‖) ∧
      ∀ i (hi : i < n),
        (normSeminorm K (Fin n → K)).padicSuccessiveMax Λ i = ‖β ⟨i, hi⟩‖ := by
  have : FaithfulSMul R K :=
    ⟨fun {r₁ r₂} h ↦ IsFractionRing.injective R K (by simpa [Algebra.smul_def] using h 1)⟩
  let b := Submodule.latticeFinBasis Λ
  let e := b.extendOfIsFullLattice K
  have hΛ : Λ = Submodule.span R (Set.range e) :=
    (b.span_range_extendOfIsFullLattice (K := K)).symm
  obtain ⟨β, hspan, hli, horth, hanti, hval⟩ :=
    exists_isUltrametricOrthogonal_basis_eq_padicSuccessiveMax
      (PaperLib.Seminorm.isPosDef_normSeminorm K (Fin n → K))
      (Seminorm.isNonarchimedean_normSeminorm_pi (Fin n))
      hR (Pi.basisFun K (Fin n)) (Seminorm.isUltrametricOrthogonal_piBasisFun (Fin n))
      e e.linearIndependent
  refine ⟨β, hspan.trans hΛ.symm, hli, horth, hanti, fun i hi ↦ ?_⟩
  simpa [hΛ] using hval i hi

/-- Positivity of `padicSuccessiveMax` for a full lattice in `Fin n → K` with `i < n`. -/
theorem padicSuccessiveMax_pos_pi [IsUltrametricDist K] [IsFractionRing R K]
    (hR : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ ‖x‖ ≤ 1)
    {n : ℕ} (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R Λ]
    {i : ℕ} (hi : i < n) :
    0 < (normSeminorm K (Fin n → K)).padicSuccessiveMax Λ i := by
  obtain ⟨β, _, hli, _, _, hval⟩ :=
    exists_isUltrametricOrthogonal_basis_eq_padicSuccessiveMax_pi hR Λ
  rw [hval i hi]
  exact norm_pos_iff.mpr (hli.ne_zero ⟨i, hi⟩)

private lemma exists_lowerTriangular_orthog_pi [IsUltrametricDist K] [IsFractionRing R K]
    (hR : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ ‖x‖ ≤ 1)
    {n : ℕ} (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R Λ] :
    ∃ (β : Fin n → (Fin n → K)) (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) K),
      Submodule.span R (Set.range β) = Λ ∧
      LinearIndependent K β ∧
      (normSeminorm K (Fin n → K)).IsUltrametricOrthogonal β ∧
      Antitone (fun j ↦ ‖β j‖) ∧
      (Pi.basisFun K (Fin n)).toMatrix β = A.submatrix σ.symm id ∧
      (∀ i j : Fin n, i < j → A i j = 0) ∧
      (∀ j : Fin n, A j j ≠ 0) ∧
      (∀ i j : Fin n, ‖A i j‖ ≤ ‖A j j‖) ∧
      (∀ j : Fin n, ‖A j j‖ = ‖β j‖) := by
  let b := Submodule.latticeFinBasis Λ
  let e := b.extendOfIsFullLattice K
  have hΛ : Λ = Submodule.span R (Set.range e) :=
    (b.span_range_extendOfIsFullLattice (K := K)).symm
  let R₀ : Subring K := (algebraMap R K).range
  have hR₀ : ∀ x : K, x ∈ R₀ ↔ ‖x‖ ≤ 1 := hR
  let N := normSeminorm K (Fin n → K)
  have hcorr := N.orthogAlgorithm_correct (PaperLib.Seminorm.isPosDef_normSeminorm K (Fin n → K))
    (Seminorm.isNonarchimedean_normSeminorm_pi (Fin n)) hR₀ (Pi.basisFun K (Fin n))
    (Seminorm.isUltrametricOrthogonal_piBasisFun (Fin n)) e e.linearIndependent
  let β := (N.orthogAlgorithm (Pi.basisFun K (Fin n)) e).1
  let σ := (N.orthogAlgorithm (Pi.basisFun K (Fin n)) e).2
  have hspan : Submodule.span R (Set.range β) = Λ := by
    rw [hΛ]
    ext x
    rw [← SetLike.mem_coe, ← span_subring_eq_of_range (R := R) (K := K), hcorr.1,
      span_subring_eq_of_range (R := R) (K := K), SetLike.mem_coe]
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ β j (σ i)
  have hlow : ∀ i j : Fin n, i < j → A i j = 0 := fun i j hij ↦ by
    obtain ⟨_, h1, _⟩ := hcorr.2.2.2.2 j
    simpa [A, Pi.basisFun_repr] using h1 i hij
  have hdiag_ne : ∀ j : Fin n, A j j ≠ 0 := fun j ↦ by
    obtain ⟨hj, _, hne, _, _⟩ := hcorr.2.2.2.2 j
    simpa [A, Pi.basisFun_repr] using hne
  have hdom : ∀ i j : Fin n, ‖A i j‖ ≤ ‖A j j‖ := fun i j ↦ by
    obtain ⟨hj, _, _, hdom', _⟩ := hcorr.2.2.2.2 j
    have hnorm1 : ∀ k, ‖Pi.basisFun K (Fin n) k‖ = 1 := fun k ↦ by
      rw [Pi.basisFun_apply, Pi.norm_single, norm_one]
    have h := hdom' i
    simp only [N, coe_normSeminorm, Pi.basisFun_repr, norm_smul, hnorm1, mul_one] at h
    exact h
  have hdiag_norm : ∀ j : Fin n, ‖A j j‖ = ‖β j‖ := fun j ↦ by
    obtain ⟨hj, _, _, _, hdiag⟩ := hcorr.2.2.2.2 j
    have hnorm1 : ‖Pi.basisFun K (Fin n) (σ j)‖ = 1 := by
      rw [Pi.basisFun_apply, Pi.norm_single, norm_one]
    have hdiag' : ‖β j‖ = ‖β j (σ j) • Pi.basisFun K (Fin n) (σ j)‖ := by
      simpa [N, coe_normSeminorm, Pi.basisFun_repr] using hdiag
    rw [hdiag', norm_smul, hnorm1, mul_one]
    rfl
  have hB_eq : (Pi.basisFun K (Fin n)).toMatrix β = A.submatrix σ.symm id := by
    ext i j
    simp [Module.Basis.toMatrix_apply, Pi.basisFun_repr, A]
  exact ⟨β, σ, A, hspan, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2.1, hB_eq, hlow, hdiag_ne, hdom,
    hdiag_norm⟩

private lemma det_lowerTriangular {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hlow : ∀ i j : Fin n, i < j → A i j = 0) :
    A.det = ∏ j : Fin n, A j j := by
  rw [Matrix.det_apply]
  have hterm : ∀ τ : Equiv.Perm (Fin n), τ ≠ 1 →
      Equiv.Perm.sign τ • ∏ j : Fin n, A (τ j) j = 0 := by
    intro τ hτ
    have hlt : ∃ j : Fin n, τ j < j := by
      by_contra h
      push Not at h
      have hsum : (∑ j : Fin n, ((τ j : Fin n) : ℕ)) = ∑ j : Fin n, ((j : Fin n) : ℕ) :=
        Equiv.sum_comp τ (fun j : Fin n ↦ ((j : Fin n) : ℕ))
      have heq : ∀ j ∈ (Finset.univ : Finset (Fin n)), ((j : Fin n) : ℕ) = ((τ j : Fin n) : ℕ) :=
        (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ Fin.le_def.mp (h j))).mp hsum.symm
      exact hτ (Equiv.Perm.ext fun j ↦ Fin.ext (heq j (Finset.mem_univ j)).symm)
    obtain ⟨j, hj⟩ := hlt
    rw [Finset.prod_eq_zero (f := fun x ↦ A (τ x) x) (Finset.mem_univ j) (hlow (τ j) j hj),
      smul_zero]
  rw [Finset.sum_eq_single 1 (fun τ _ hτ ↦ hterm τ hτ) (fun h ↦ absurd (Finset.mem_univ 1) h)]
  simp

/-- **Ultrametric Hadamard equality**: for any free full lattice `Λ ⊆ Fin n → K` over a unit-ball
ring `R`, `Λ.ultrametricLatticeDet = ∏ i : Fin n, (normSeminorm K (Fin n → K)).padicSuccessiveMax
Λ i`. -/
theorem ultrametricLatticeDet_eq_prod_padicSuccessiveMax [IsUltrametricDist K]
    [IsFractionRing R K] (hR : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ ‖x‖ ≤ 1)
    {n : ℕ} (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R Λ] :
    Λ.ultrametricLatticeDet =
      ∏ i : Fin n, (normSeminorm K (Fin n → K)).padicSuccessiveMax Λ i := by
  have : FaithfulSMul R K :=
    ⟨fun {r₁ r₂} h ↦ IsFractionRing.injective R K (by simpa [Algebra.smul_def] using h 1)⟩
  have hR_le : ∀ r : R, ‖algebraMap R K r‖ ≤ 1 := fun r ↦ (hR (algebraMap R K r)).mp ⟨r, rfl⟩
  obtain ⟨β, σ, A, hspan, hli, horth, hanti, hB_eq, hlow, _, _, hdiag_norm⟩ :=
    exists_lowerTriangular_orthog_pi hR Λ
  have hdetA : A.det = ∏ j : Fin n, A j j := det_lowerTriangular A hlow
  have hsign : ‖(Equiv.Perm.sign σ.symm : K)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with hs | hs <;> simp [hs]
  have hdetΛ : Λ.ultrametricLatticeDet = ‖A.det‖ := by
    rw [Submodule.ultrametricLatticeDet_eq_norm_det_of_span hR_le β hli hspan, hB_eq,
      Matrix.det_permute, norm_mul, hsign, one_mul]
  rw [hdetΛ, hdetA, norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hdiag_norm j]
  exact (padicSuccessiveMax_eq_of_isUltrametricOrthogonal hR_le β hli hspan horth hanti j.2).symm

/-- **Exact duality of ultrametric successive maxima**: for the maximum norm `M` on `Fin n → K`
and any free full lattice `Λ ⊆ Fin n → K` over a unit-ball ring `R`,
`padicSuccessiveMax M (Λ.dotDualLattice K) i = (padicSuccessiveMax M Λ (n - 1 - i))⁻¹` for all
`i < n`. -/
theorem padicSuccessiveMax_dotDualLattice [IsUltrametricDist K] [IsFractionRing R K]
    (hR : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ ‖x‖ ≤ 1)
    {n : ℕ} (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R Λ]
    {i : ℕ} (hi : i < n) :
    (normSeminorm K (Fin n → K)).padicSuccessiveMax (Λ.dotDualLattice K) i =
      ((normSeminorm K (Fin n → K)).padicSuccessiveMax Λ (n - 1 - i))⁻¹ := by
  have : FaithfulSMul R K :=
    ⟨fun {r₁ r₂} h ↦ IsFractionRing.injective R K (by simpa [Algebra.smul_def] using h 1)⟩
  have hR_le : ∀ r : R, ‖algebraMap R K r‖ ≤ 1 := fun r ↦ (hR (algebraMap R K r)).mp ⟨r, rfl⟩
  obtain ⟨β, σ, A, hspan, hli, horth, hanti, hB_eq, hlow, hdiag_ne, hdom, hdiag_norm⟩ :=
    exists_lowerTriangular_orthog_pi hR Λ
  have hdualA := Seminorm.dual_upperTriangular_of_lowerTriangular A hlow hdiag_ne hdom
  have hA_det : A.det ≠ 0 := by
    rw [det_lowerTriangular A hlow]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdiag_ne j
  let P := permIsometry (K := K) σ
  have hPβ : ∀ j : Fin n, P (fun r ↦ A r j) = β j := fun j ↦ by
    ext r
    simpa [P, permIsometry, Module.Basis.toMatrix_apply, Pi.basisFun_repr] using
      (congrFun (congrFun hB_eq r) j).symm
  let d₀ : Fin n → (Fin n → K) := fun j r ↦ ((A⁻¹)ᵀ) r j
  let d : Fin n → (Fin n → K) := fun j ↦ P (d₀ j.rev)
  have hdualA_span : (Submodule.span R (Set.range fun j r ↦ A r j)).dotDualLattice K =
      Submodule.span R (Set.range d₀) :=
    Submodule.dotDualLattice_span_eq_transpose_inv K A (isUnit_iff_ne_zero.mpr hA_det)
  have hd_span : Submodule.span R (Set.range d) = Λ.dotDualLattice K := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, ← hspan, Submodule.mem_dotDualLattice_span_iff]
      rintro _ ⟨k, rfl⟩
      have hdot : d j ⬝ᵥ β k = (fun r ↦ A r k) ⬝ᵥ d₀ j.rev := by
        rw [← hPβ k, show d j = P (d₀ j.rev) from rfl, permIsometry_dotProduct, dotProduct_comm]
      rw [hdot, Matrix.dotProduct_col_transpose_inv A (isUnit_iff_ne_zero.mpr hA_det) k j.rev]
      split_ifs
      · exact Submodule.mem_one.mpr ⟨1, map_one _⟩
      · exact (1 : Submodule R K).zero_mem
    · intro y hy
      have hy' : P.symm y ∈ (Submodule.span R (Set.range fun j r ↦ A r j)).dotDualLattice K := by
        rw [Submodule.mem_dotDualLattice_span_iff]
        rintro _ ⟨j, rfl⟩
        have hβj : P (fun r ↦ A r j) ∈ Λ := by
          rw [hPβ j, ← hspan]
          exact Submodule.subset_span ⟨j, rfl⟩
        have heq : P.symm y ⬝ᵥ (fun r ↦ A r j) = y ⬝ᵥ P (fun r ↦ A r j) := by
          rw [← permIsometry_dotProduct σ (P.symm y) (fun r ↦ A r j), P.apply_symm_apply]
        rw [heq]
        exact (Submodule.mem_dotDualLattice K Λ y).mp hy _ hβj
      rw [hdualA_span] at hy'
      rcases (Submodule.mem_span_range_iff_exists_fun R).mp hy' with ⟨c, hc⟩
      have hy_eq : y = ∑ j : Fin n, c j.rev • d j := by
        rw [← P.apply_symm_apply y, ← hc, map_sum]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
        rw [← algebraMap_smul K (c j), map_smul, algebraMap_smul]
        simp [d, Fin.revPerm]
      rw [hy_eq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (c j.rev) (Submodule.subset_span ⟨j, rfl⟩)
  have hd_orth : (normSeminorm K (Fin n → K)).IsUltrametricOrthogonal d := by
    intro s c
    have horth₀ := hdualA.2.2.2.1.comp_equiv Fin.revPerm s c
    have hsum : (∑ j ∈ s, c j • d j) = P (∑ j ∈ s, c j • d₀ j.rev) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [d]
    have hsum₀ : (∑ j ∈ s, c j • d₀ j.rev) =
        ∑ j ∈ s, c j • ((fun k r ↦ ((A⁻¹)ᵀ) r k) ∘ Fin.revPerm) j := rfl
    simp only [coe_normSeminorm] at horth₀ ⊢
    rw [hsum, P.norm_map, hsum₀, horth₀]
    congr 1
    refine Finset.sup_congr rfl fun j _ ↦ ?_
    rw [norm_smul, norm_smul, show d j = P (d₀ j.rev) from rfl, P.norm_map]
    rfl
  have hd_norm : ∀ j : Fin n, ‖d j‖ = ‖β j.rev‖⁻¹ := fun j ↦ by
    rw [show d j = P (d₀ j.rev) from rfl, P.norm_map, hdualA.2.2.2.2 j.rev, hdiag_norm]
  have hd_anti : Antitone (fun j ↦ (normSeminorm K (Fin n → K)) (d j)) := by
    intro j₁ j₂ hj₁₂
    simp only [coe_normSeminorm, hd_norm]
    exact inv_anti₀ (norm_pos_iff.mpr (hli.ne_zero j₁.rev)) (hanti (Fin.rev_le_rev.mpr hj₁₂))
  have hd_li : LinearIndependent K d :=
    hd_orth.linearIndependent (PaperLib.Seminorm.isPosDef_normSeminorm K (Fin n → K))
      (fun j h0 ↦ by
        have h := hd_norm j
        rw [h0, norm_zero] at h
        exact inv_ne_zero (norm_ne_zero_iff.mpr (hli.ne_zero j.rev)) h.symm)
  have hleft := padicSuccessiveMax_eq_of_isUltrametricOrthogonal hR_le d hd_li hd_span hd_orth
    hd_anti hi
  have hrev_lt : n - 1 - i < n := by omega
  have hright := padicSuccessiveMax_eq_of_isUltrametricOrthogonal hR_le β hli hspan horth hanti
    hrev_lt
  rw [hleft, hright]
  have hidx : (⟨i, hi⟩ : Fin n).rev = ⟨n - 1 - i, hrev_lt⟩ := Fin.ext (by simp [Fin.rev]; omega)
  simpa [coe_normSeminorm, hidx] using hd_norm ⟨i, hi⟩

/-- Product form of ultrametric successive-maxima duality:
`padicSuccessiveMax M Λ i * padicSuccessiveMax M (Λ.dotDualLattice K) (n - 1 - i) = 1`. -/
theorem padicSuccessiveMax_mul_dotDualLattice_eq_one [IsUltrametricDist K] [IsFractionRing R K]
    (hR : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ ‖x‖ ≤ 1)
    {n : ℕ} (Λ : Submodule R (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R Λ]
    {i : ℕ} (hi : i < n) :
    (normSeminorm K (Fin n → K)).padicSuccessiveMax Λ i *
      (normSeminorm K (Fin n → K)).padicSuccessiveMax (Λ.dotDualLattice K) (n - 1 - i) = 1 := by
  have hrev : n - 1 - i < n := by omega
  have h := padicSuccessiveMax_dotDualLattice hR Λ hrev
  have hsub : n - 1 - (n - 1 - i) = i := by omega
  rw [hsub] at h
  rw [h, mul_inv_cancel₀ (padicSuccessiveMax_pos_pi hR Λ hi).ne']

/-- Subring specialization of `Seminorm.padicSuccessiveMax_dotDualLattice` for any closed
unit-ball subring `R : Subring K`. -/
theorem padicSuccessiveMax_dotDualLattice_of_unitBall [IsUltrametricDist K]
    {R₀ : Subring K} (hR₀ : ∀ x : K, x ∈ R₀ ↔ ‖x‖ ≤ 1) {n : ℕ}
    (Λ : Submodule R₀ (Fin n → K)) [Λ.IsFullLattice K] [Module.Free R₀ Λ]
    {i : ℕ} (hi : i < n) :
    (normSeminorm K (Fin n → K)).padicSuccessiveMax (Λ.dotDualLattice K) i =
      ((normSeminorm K (Fin n → K)).padicSuccessiveMax Λ (n - 1 - i))⁻¹ := by
  have : IsFractionRing R₀ K := Submodule.isFractionRing_of_unitBall hR₀
  have hR' : ∀ x : K, x ∈ Set.range (algebraMap (↥R₀) K) ↔ ‖x‖ ≤ 1 := fun x ↦
    ⟨fun ⟨r, hr⟩ ↦ hr ▸ (hR₀ r.1).mp r.2, fun hx ↦ ⟨⟨x, (hR₀ x).mpr hx⟩, rfl⟩⟩
  exact padicSuccessiveMax_dotDualLattice hR' Λ hi

end PadicSuccessiveMax

section LocalField

open ValuativeRel

/-- Over a non-Archimedean local field `K` equipped with `TauCeti.normalizedNormedField K`,
membership in `𝒪[K]` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_integer_iff_norm_le_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    let _ := TauCeti.normalizedNormedField K
    x ∈ 𝒪[K] ↔ ‖x‖ ≤ 1 := by
  let _ := TauCeti.normalizedNormedField K
  change x ∈ 𝒪[K] ↔ (TauCeti.normalizedAbsoluteValue K x : ℝ) ≤ 1
  rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
  exact_mod_cast Iff.rfl

/-- Over a non-Archimedean local field `K` equipped with `TauCeti.normalizedNormedField K`,
membership in `Set.range (algebraMap 𝒪[K] K)` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_range_algebraMap_integer_iff_norm_le_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    let _ := TauCeti.normalizedNormedField K
    x ∈ Set.range (algebraMap 𝒪[K] K) ↔ ‖x‖ ≤ 1 := by
  let _ := TauCeti.normalizedNormedField K
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (mem_integer_iff_norm_le_one K r.1).mp r.2,
    fun hx ↦ ⟨⟨x, (mem_integer_iff_norm_le_one K x).mpr hx⟩, rfl⟩⟩

/-- Determinant inversion under dot-product duality for an `𝒪[K]`-lattice in `Fin n → K` over a
non-Archimedean local field `K`. -/
theorem ultrametricLatticeDet_dotDualLattice_localField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    (Λ : Submodule 𝒪[K] (Fin n → K)) [Λ.IsFullLattice K] :
    let _ := TauCeti.normalizedNormedField K
    (Λ.dotDualLattice K).ultrametricLatticeDet = (Λ.ultrametricLatticeDet)⁻¹ := by
  let _ := TauCeti.normalizedNormedField K
  have : IsFractionRing 𝒪[K] K :=
    Submodule.isFractionRing_of_unitBall (mem_integer_iff_norm_le_one K)
  have : Module.Free 𝒪[K] Λ := Submodule.IsLattice.free K Λ
  exact Submodule.ultrametricLatticeDet_dotDualLattice
    (fun r ↦ (mem_integer_iff_norm_le_one K r.1).mp r.2) Λ

/-- Exact duality of successive maxima for an `𝒪[K]`-lattice in `Fin n → K` over a
non-Archimedean local field `K`. -/
theorem padicSuccessiveMax_dotDualLattice_localField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    (Λ : Submodule 𝒪[K] (Fin n → K)) [Λ.IsFullLattice K] {i : ℕ} (hi : i < n) :
    let _ := TauCeti.normalizedNormedField K
    (normSeminorm K (Fin n → K)).padicSuccessiveMax (Λ.dotDualLattice K) i =
      ((normSeminorm K (Fin n → K)).padicSuccessiveMax Λ (n - 1 - i))⁻¹ := by
  let _ := TauCeti.normalizedNormedField K
  have : IsUltrametricDist K := TauCeti.normalizedNormedField_isUltrametricDist K
  have : IsFractionRing 𝒪[K] K :=
    Submodule.isFractionRing_of_unitBall (mem_integer_iff_norm_le_one K)
  have : Module.Free 𝒪[K] Λ := Submodule.IsLattice.free K Λ
  exact padicSuccessiveMax_dotDualLattice
    (mem_range_algebraMap_integer_iff_norm_le_one K) Λ hi

end LocalField

end Seminorm

namespace Submodule

/-- Dot-projection alias for `Seminorm.padicSuccessiveMax`: `Λ.padicSuccessiveMax N i =
N.padicSuccessiveMax Λ i`. -/
noncomputable def padicSuccessiveMax {K V R : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    [CommRing R] [Module R V] (Λ : Submodule R V) (N : Seminorm K V) (i : ℕ) : ℝ :=
  N.padicSuccessiveMax Λ i

/-- Defining identity for `Submodule.padicSuccessiveMax`. -/
theorem padicSuccessiveMax_def {K V R : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    [CommRing R] [Module R V] (Λ : Submodule R V) (N : Seminorm K V) (i : ℕ) :
    Λ.padicSuccessiveMax N i = N.padicSuccessiveMax Λ i := by
  rfl

/-- `simp` reduction from `Submodule.padicSuccessiveMax` to `Seminorm.padicSuccessiveMax`. -/
@[simp]
theorem padicSuccessiveMax_eq {K V R : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    [CommRing R] [Module R V] (Λ : Submodule R V) (N : Seminorm K V) (i : ℕ) :
    Λ.padicSuccessiveMax N i = N.padicSuccessiveMax Λ i := by
  rfl

end Submodule
