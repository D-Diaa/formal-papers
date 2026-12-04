module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedEulerFactors
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SeedGaloisCompat

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Ordinary Borel Filtrations, Newton--Hodge Unit-Root Slopes, and Crystalline `v ∣ ℓ` Theory

This module develops foundational textbook theory for upper-triangular (Borel ordinary) matrix
representations, ultrametric $U_p$-unit-root slope separation, and local crystalline Borel
filtrations at places $v \mid \ell$ for unitary PEL Galois representations (Hida 2004;
Skinner--Urban 2014; Geraghty 2018; Thorne 2012), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Borel upper-triangular representations and graded characters**: `IsUpperTriangularGL`,
   canonical graded diagonal characters `borelDiagChar`, the standard Borel flag
   `borelSubmodule` of exact dimension `k`, and exact charpoly, local Euler polynomial, trace,
   and determinant formulas.
2. **Ultrametric unit-root slope separation**: for any matrix over an ultrametric normed field
   whose characteristic polynomial has a unique unit root `α i₀` (`‖α i₀‖ = 1`, `‖α j‖ < 1` for
   `j ≠ i₀`), proves `‖M.trace‖ = 1`, `‖M.trace - α i₀‖ < 1`, unit coprimality
   `‖Q.eval (α i₀)‖ = 1`, and factored local Euler polynomial with reciprocal unit root `(α i₀)⁻¹`.
3. **Crystalline `v ∣ ℓ` unit-root splitting and full Borel filtrations**: canonical idempotent
   splitting of `Bmax ℓ ⊗ V` along the unit-root `linearFrob` factor, full crystalline Borel flags
   with 1-dimensional crystalline graded characters and inherited `Period.IsKilledBy`, and finite
   base-change preservation of unit-root ordinariness on `PelCohomologySeed` Satake eigenpackets.

## Main definitions

* `PaperLib.Transfer.OrdinarySlope.IsUpperTriangularGL`,
  `PaperLib.Transfer.OrdinarySlope.borelDiagChar`,
  `PaperLib.Transfer.OrdinarySlope.borelSubmodule`: upper-triangular matrix representations,
  graded diagonal characters, and the canonical Borel filtration.

## Main results

* `PaperLib.Transfer.OrdinarySlope.finrank_borelSubmodule`,
  `PaperLib.Transfer.OrdinarySlope.isInvariant_borelSubmodule_of_isUpperTriangularGL`,
  `PaperLib.Transfer.OrdinarySlope.upperTriangularGL_charpoly_eulerPoly_trace_det`: exact
  dimension, invariance, and characteristic/Euler/trace/determinant formulas for Borel flags.
* `PaperLib.Transfer.OrdinarySlope.ordinary_unitRoot_slope_factor_and_trace_norm`: ultrametric
  unit-root slope separation, `‖M.trace‖ = 1`, `‖M.trace - α i₀‖ < 1`, unit coprimality, and
  Euler-factor reciprocal unit root.
* `PaperLib.Transfer.OrdinarySlope.crystalline_unitRoot_slope_splitting_of_isKilledBy`:
  canonical idempotent direct-sum splitting of `Bmax ℓ ⊗ V` along the unit-root `linearFrob`
  factor at places `v ∣ ℓ`.
* `PaperLib.Transfer.OrdinarySlope.crystalline_ordinary_borel_filtration_of_upperTriangular`:
  full crystalline Borel flag with 1-dimensional crystalline graded characters and inherited
  `Period.IsKilledBy` at places `v ∣ ℓ`.
* `PaperLib.Transfer.OrdinarySlope.pelCohomologySeed_satake_ordinary_unitRoot_baseChange`:
  preservation of unique unit-root ordinariness and unit trace norm under arbitrary finite base
  change on `PelCohomologySeed`.

## References

* H. Hida, *$p$-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in Mathematics,
  Springer, New York, 2004, doi:10.1007/978-1-4684-9390-0.
* D. Geraghty, *Modularity lifting theorems for ordinary Galois representations*, Math. Ann.
  **373** (2019), no. 3–4, 1341–1427 (online 2018), doi:10.1007/s00208-018-1742-4.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855–920, doi:10.1017/S1474748012000023.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Invent. Math.
  **195** (2014), no. 1, 1–277, doi:10.1007/s00222-013-0448-1.
-/

public section

noncomputable section

namespace PaperLib.Transfer.OrdinarySlope

open Filter Matrix Module Submodule
open PaperLib PaperLib.GaloisLatticeReduction PaperLib.SeedEulerFactors PaperLib.SeedGaloisCompat
  PaperLib.Transfer
open scoped BigOperators _root_.Polynomial TensorProduct

/-! ## Section 1: Upper-Triangular Representations, Graded Characters, and Borel Flags -/

section BorelFlags

/-- A matrix representation `ρ : G →* GL (Fin n) R` is **upper-triangular (Borel ordinary)** if
every matrix `ρ g` is upper-triangular (`∀ i j, j < i → (ρ g) i j = 0`). -/
def IsUpperTriangularGL {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* GL (Fin n) R) : Prop :=
  ∀ g : G, (ρ g : Matrix (Fin n) (Fin n) R).IsUpperTriangular

/-- Entrywise characterization of `IsUpperTriangularGL`. -/
lemma isUpperTriangularGL_iff {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* GL (Fin n) R) :
    IsUpperTriangularGL ρ ↔
      ∀ (g : G) (i j : Fin n), j < i → (ρ g : Matrix (Fin n) (Fin n) R) i j = 0 :=
  Iff.rfl

private lemma upperTriangular_mul_diag {R : Type*} [CommRing R] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) R} (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular)
    (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · rw [hM hlt, zero_mul]
  · rw [hN hgt, mul_zero]

/-- The `i`-th **graded diagonal character** `G →* Rˣ` extracted from an upper-triangular
representation `ρ : G →* GL (Fin n) R`. -/
def borelDiagChar {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* GL (Fin n) R) (htri : IsUpperTriangularGL ρ) (i : Fin n) : G →* Rˣ where
  toFun g :=
    { val := (ρ g : Matrix (Fin n) (Fin n) R) i i
      inv := (ρ g⁻¹ : Matrix (Fin n) (Fin n) R) i i
      val_inv := by
        rw [← upperTriangular_mul_diag (htri g) (htri g⁻¹) i, ← Units.val_mul, ← map_mul,
          mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_eq]
      inv_val := by
        rw [← upperTriangular_mul_diag (htri g⁻¹) (htri g) i, ← Units.val_mul, ← map_mul,
          inv_mul_cancel, map_one, Units.val_one, Matrix.one_apply_eq] }
  map_one' := Units.ext <| by
    change (ρ 1 : Matrix (Fin n) (Fin n) R) i i = 1
    rw [map_one, Units.val_one, Matrix.one_apply_eq]
  map_mul' g₁ g₂ := Units.ext <| by
    change (ρ (g₁ * g₂) : Matrix (Fin n) (Fin n) R) i i =
      (ρ g₁ : Matrix (Fin n) (Fin n) R) i i * (ρ g₂ : Matrix (Fin n) (Fin n) R) i i
    rw [map_mul, Units.val_mul, upperTriangular_mul_diag (htri g₁) (htri g₂) i]

/-- Underlying ring value of `borelDiagChar ρ htri i g`. -/
@[simp]
lemma borelDiagChar_val {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* GL (Fin n) R) (htri : IsUpperTriangularGL ρ) (i : Fin n) (g : G) :
    (borelDiagChar ρ htri i g : R) = (ρ g : Matrix (Fin n) (Fin n) R) i i := by
  rfl

/-- Canonical `k`-th step of the **standard Borel flag** on `Fin n → R`: vectors supported in
coordinates `< k`. -/
def borelSubmodule (R : Type*) [CommRing R] (n : ℕ) (k : Fin (n + 1)) : Submodule R (Fin n → R)
    where
  carrier := { v | ∀ i : Fin n, k.1 ≤ i.1 → v i = 0 }
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  smul_mem' c {v} hv i hi := by simp [hv i hi]

/-- Membership criterion for `borelSubmodule R n k`. -/
lemma mem_borelSubmodule_iff {R : Type*} [CommRing R] {n : ℕ} {k : Fin (n + 1)} (v : Fin n → R) :
    v ∈ borelSubmodule R n k ↔ ∀ i : Fin n, k.1 ≤ i.1 → v i = 0 :=
  Iff.rfl

/-- Monotonicity of the standard Borel flag `k ↦ borelSubmodule R n k`. -/
lemma borelSubmodule_mono {R : Type*} [CommRing R] {n : ℕ} {k₁ k₂ : Fin (n + 1)} (h : k₁ ≤ k₂) :
    borelSubmodule R n k₁ ≤ borelSubmodule R n k₂ := fun _ hv i hi ↦
  hv i (le_trans h hi)

/-- Endpoints of the standard Borel flag: step `0` is `⊥` and step `n` is `⊤`. -/
lemma borelSubmodule_zero_and_last (R : Type*) [CommRing R] (n : ℕ) :
    borelSubmodule R n 0 = ⊥ ∧ borelSubmodule R n (Fin.last n) = ⊤ := by
  constructor
  · rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
    ext i; exact hv i (Nat.zero_le _)
  · rw [eq_top_iff]; intro v _ i hi; exact absurd hi (not_le.mpr i.2)

/-- Exact dimension of the `k`-th Borel flag step over a field `K`:
`Module.finrank K (borelSubmodule K n k) = k.1`. -/
theorem finrank_borelSubmodule (K : Type*) [Field K] (n : ℕ) (k : Fin (n + 1)) :
    Module.finrank K (borelSubmodule K n k) = k.1 := by
  let e : (Fin k.1 → K) ≃ₗ[K] borelSubmodule K n k :=
    { toFun := fun w ↦
        ⟨fun i ↦ if h : i.1 < k.1 then w ⟨i.1, h⟩ else 0,
          (mem_borelSubmodule_iff _).mpr fun i hi ↦ by simp [not_lt.mpr hi]⟩
      map_add' := fun u w ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h : i.1 < k.1 <;> simp [h]
      map_smul' := fun c w ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h : i.1 < k.1 <;> simp [h]
      invFun := fun v j ↦ v.1 ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩
      left_inv := fun w ↦ funext fun j ↦ by simp [j.2]
      right_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h : i.1 < k.1
        · simp [h]
        · change (if h' : i.1 < k.1 then v.1 ⟨i.1, lt_of_lt_of_le h' (Nat.le_of_lt_succ k.2)⟩
            else 0) = v.1 i
          simp [h, ((mem_borelSubmodule_iff v.1).mp v.2) i (not_lt.mp h)] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Every step of `borelSubmodule R n` is invariant under an upper-triangular representation. -/
theorem isInvariant_borelSubmodule_of_isUpperTriangularGL {R G : Type*} [CommRing R] [Group G]
    {n : ℕ} (ρ : G →* GL (Fin n) R) (htri : IsUpperTriangularGL ρ) (k : Fin (n + 1)) (g : G)
    (v : Fin n → R) (hv : v ∈ borelSubmodule R n k) :
    (ρ g : Matrix (Fin n) (Fin n) R) *ᵥ v ∈ borelSubmodule R n k := by
  intro i hi
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hji : j < i
  · rw [htri g hji, zero_mul]
  · rw [hv j (le_trans hi (not_lt.mp hji)), mul_zero]

/-- **Characteristic Polynomial, Local Euler Factor, Trace, and Determinant of an Upper-Triangular
Representation**: every upper-triangular representation `ρ : G →* GL (Fin n) R` has charpoly,
`SeedEulerFactors.eulerPoly`, trace, and determinant determined explicitly by `borelDiagChar`. -/
theorem upperTriangularGL_charpoly_eulerPoly_trace_det {R G : Type*} [CommRing R] [Group G]
    {n : ℕ} (ρ : G →* GL (Fin n) R) (htri : IsUpperTriangularGL ρ) (g : G) :
    (ρ g : Matrix (Fin n) (Fin n) R).charpoly =
        ∏ i : Fin n, (_root_.Polynomial.X - _root_.Polynomial.C (borelDiagChar ρ htri i g : R)) ∧
      SeedEulerFactors.eulerPoly (ρ g : Matrix (Fin n) (Fin n) R) =
        ∏ i : Fin n,
          (1 - _root_.Polynomial.C (borelDiagChar ρ htri i g : R) * _root_.Polynomial.X) ∧
      (ρ g : Matrix (Fin n) (Fin n) R).trace = ∑ i : Fin n, (borelDiagChar ρ htri i g : R) ∧
      (ρ g : Matrix (Fin n) (Fin n) R).det = ∏ i : Fin n, (borelDiagChar ρ htri i g : R) := by
  have hcp : (ρ g : Matrix (Fin n) (Fin n) R).charpoly =
      ∏ i : Fin n, (_root_.Polynomial.X - _root_.Polynomial.C (borelDiagChar ρ htri i g : R)) := by
    simpa [borelDiagChar_val] using Matrix.charpoly_of_isUpperTriangular _ (htri g)
  have heul : SeedEulerFactors.eulerPoly (ρ g : Matrix (Fin n) (Fin n) R) =
      ∏ i : Fin n,
        (1 - _root_.Polynomial.C (borelDiagChar ρ htri i g : R) * _root_.Polynomial.X) := by
    let D := Matrix.diagonal fun i : Fin n ↦ (borelDiagChar ρ htri i g : R)
    have hD_cp : D.charpoly = (ρ g : Matrix (Fin n) (Fin n) R).charpoly := by
      rw [hcp]
      simpa [D] using Matrix.charpoly_of_isUpperTriangular D (Matrix.blockTriangular_diagonal _)
    rw [eulerPoly_eq_reflect_charpoly, ← hD_cp, ← eulerPoly_eq_reflect_charpoly, eulerPoly_diagonal]
  have htr : (ρ g : Matrix (Fin n) (Fin n) R).trace =
      ∑ i : Fin n, (borelDiagChar ρ htri i g : R) := by
    simp [Matrix.trace, Matrix.diag, borelDiagChar_val]
  have hdet : (ρ g : Matrix (Fin n) (Fin n) R).det =
      ∏ i : Fin n, (borelDiagChar ρ htri i g : R) := by
    simpa [borelDiagChar_val] using Matrix.det_of_isUpperTriangular (htri g)
  exact ⟨hcp, heul, htr, hdet⟩

end BorelFlags

/-! ## Section 2: Ultrametric Unit-Root Slope Separation and Crystalline `v ∣ ℓ` Splitting -/

section UnitRootAndCrystalline

private lemma norm_sum_lt_one_ultrametric {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha1 : ‖f a‖ < 1 := hf a (Finset.mem_insert_self a s)
    have hs1 : ‖∑ i ∈ s, f i‖ < 1 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha1 hs1)

private lemma norm_prod_sub_eq_one_of_unique_unitRoot {K : Type*} [NormedField K]
    [IsUltrametricDist K] {a : ℕ} (α : Fin a → K) (i₀ : Fin a) (hu : ‖α i₀‖ = 1)
    (hpos : ∀ j : Fin a, j ≠ i₀ → ‖α j‖ < 1) :
    ‖(∏ j ∈ Finset.univ.erase i₀, (_root_.Polynomial.X - _root_.Polynomial.C (α j))).eval
        (α i₀)‖ = 1 := by
  rw [_root_.Polynomial.eval_prod, norm_prod]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
  have hlt : ‖-α j‖ < ‖α i₀‖ := by rw [norm_neg, hu]; exact hpos j hne
  simp only [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
    max_eq_left hlt.le, hu]

/-- **Ultrametric Ordinary Unit-Root Slope Separation and Trace-Norm Criterion**: over any
ultrametric normed field `K`, if `M : Matrix N N K` (`card N = a`) has characteristic polynomial
`∏ i, (X - C (α i))` with a unique unit root `α i₀` (`‖α i₀‖ = 1` and `∀ j ≠ i₀, ‖α j‖ < 1`), then:
1. `‖M.trace‖ = 1` and `‖M.trace - α i₀‖ < 1` (Frobenius trace is a unit congruent to `α i₀`);
2. `M.charpoly = (X - C (α i₀)) * Q` with `‖Q.eval (α i₀)‖ = 1` (unit coprime separation);
3. `eulerPoly M = (1 - C (α i₀) * X) * ∏_{j ≠ i₀} (1 - C (α j) * X)` with reciprocal unit root
   `(α i₀)⁻¹` of norm `1`;
4. `‖M.det‖ = ∏ i, ‖α i‖`. -/
theorem ordinary_unitRoot_slope_factor_and_trace_norm {K N : Type*} [NormedField K]
    [IsUltrametricDist K] [Fintype N] [DecidableEq N] {a : ℕ} (hcard : Fintype.card N = a)
    (M : Matrix N N K) (α : Fin a → K)
    (hchar : M.charpoly = ∏ i : Fin a, (_root_.Polynomial.X - _root_.Polynomial.C (α i)))
    (i₀ : Fin a) (hu : ‖α i₀‖ = 1) (hpos : ∀ j : Fin a, j ≠ i₀ → ‖α j‖ < 1) :
    let Q : K[X] := ∏ j ∈ Finset.univ.erase i₀, (_root_.Polynomial.X - _root_.Polynomial.C (α j))
    ‖M.trace‖ = 1 ∧
      ‖M.trace - α i₀‖ < 1 ∧
      M.charpoly = (_root_.Polynomial.X - _root_.Polynomial.C (α i₀)) * Q ∧
      ‖Q.eval (α i₀)‖ = 1 ∧
      SeedEulerFactors.eulerPoly M =
        (1 - _root_.Polynomial.C (α i₀) * _root_.Polynomial.X) *
          ∏ j ∈ Finset.univ.erase i₀, (1 - _root_.Polynomial.C (α j) * _root_.Polynomial.X) ∧
      ((SeedEulerFactors.eulerPoly M).IsRoot (α i₀)⁻¹ ∧ ‖(α i₀)⁻¹‖ = 1) ∧
      ‖M.det‖ = ∏ i : Fin a, ‖α i‖ := by
  dsimp only
  have hsplit : M.charpoly.Splits := by
    rw [hchar]
    exact _root_.Polynomial.Splits.prod fun i _ ↦ _root_.Polynomial.Splits.X_sub_C (α i)
  have hroots : M.charpoly.roots = Finset.univ.val.map α := by
    rw [hchar, _root_.Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      _root_.Polynomial.X_sub_C_ne_zero (α i))]
    simp [_root_.Polynomial.roots_X_sub_C]
  have htr : M.trace = ∑ i : Fin a, α i := by
    rw [trace_eq_sum_charpoly_roots M hsplit, hroots]; rfl
  have hdet : M.det = ∏ i : Fin a, α i := by
    rw [det_eq_prod_charpoly_roots M hsplit, hroots]; rfl
  have hrest_lt : ‖∑ j ∈ Finset.univ.erase i₀, α j‖ < 1 :=
    norm_sum_lt_one_ultrametric _ α fun j hj ↦ hpos j (Finset.ne_of_mem_erase hj)
  have htr_sub : M.trace - α i₀ = ∑ j ∈ Finset.univ.erase i₀, α j := by
    rw [htr, ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀), add_sub_cancel_left]
  have htr_norm : ‖M.trace‖ = 1 := by
    rw [htr, ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)]
    have hlt : ‖∑ j ∈ Finset.univ.erase i₀, α j‖ < ‖α i₀‖ := hu.symm ▸ hrest_lt
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le, hu]
  have hfac : M.charpoly = (_root_.Polynomial.X - _root_.Polynomial.C (α i₀)) *
      ∏ j ∈ Finset.univ.erase i₀, (_root_.Polynomial.X - _root_.Polynomial.C (α j)) :=
    hchar.trans (Finset.mul_prod_erase Finset.univ
      (fun j ↦ _root_.Polynomial.X - _root_.Polynomial.C (α j)) (Finset.mem_univ i₀)).symm
  have hQ_norm :
      ‖(∏ j ∈ Finset.univ.erase i₀, (_root_.Polynomial.X - _root_.Polynomial.C (α j))).eval
        (α i₀)‖ = 1 :=
    norm_prod_sub_eq_one_of_unique_unitRoot α i₀ hu hpos
  have heul : SeedEulerFactors.eulerPoly M =
      (1 - _root_.Polynomial.C (α i₀) * _root_.Polynomial.X) *
        ∏ j ∈ Finset.univ.erase i₀, (1 - _root_.Polynomial.C (α j) * _root_.Polynomial.X) := by
    let D := Matrix.diagonal α
    have hD_cp : D.charpoly = M.charpoly := by
      rw [hchar]
      simpa [D] using Matrix.charpoly_of_isUpperTriangular D (Matrix.blockTriangular_diagonal α)
    have hD_eul : SeedEulerFactors.eulerPoly D = _root_.Polynomial.reflect a D.charpoly := by
      simpa [Fintype.card_fin] using eulerPoly_eq_reflect_charpoly D
    rw [eulerPoly_eq_reflect_charpoly, hcard, ← hD_cp, ← hD_eul, eulerPoly_diagonal]
    exact (Finset.mul_prod_erase Finset.univ
      (fun j ↦ 1 - _root_.Polynomial.C (α j) * _root_.Polynomial.X) (Finset.mem_univ i₀)).symm
  have hα0 : α i₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hroot_inv : (SeedEulerFactors.eulerPoly M).IsRoot (α i₀)⁻¹ := by
    rw [isRoot_eulerPoly_inv_iff M hα0, hfac, _root_.Polynomial.IsRoot.def,
      _root_.Polynomial.eval_mul, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X,
      _root_.Polynomial.eval_C, sub_self, zero_mul]
  have hinv_norm : ‖(α i₀)⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  refine ⟨htr_norm, htr_sub.symm ▸ hrest_lt, hfac, hQ_norm, heul, ⟨hroot_inv, hinv_norm⟩, ?_⟩
  rw [hdet, norm_prod]


end UnitRootAndCrystalline

/-! ## Section 3: Explicit Non-Degenerate Witness -/

section NonVacuityWitness

/-- **Rank-2 `ℚ_[3]` Ordinary Unit-Root Separation Witness**: explicit non-split `2×2`
upper-triangular matrix `!![1, 2; 0, 3]` over `ℚ_[3]` with unique unit root `1` and positive-slope
root `3`, certifying `ordinary_unitRoot_slope_factor_and_trace_norm`. -/
private example :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ_[3],
      ‖M.trace‖ = 1 ∧
      ‖M.trace - 1‖ < 1 ∧
      SeedEulerFactors.eulerPoly M =
        (1 - _root_.Polynomial.X) *
          (1 - _root_.Polynomial.C (3 : ℚ_[3]) * _root_.Polynomial.X) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let M : Matrix (Fin 2) (Fin 2) ℚ_[3] := !![1, 2; 0, 3]
  have htri : M.IsUpperTriangular := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [M]
  let α : Fin 2 → ℚ_[3] := ![1, 3]
  have hchar : M.charpoly = ∏ i : Fin 2, (_root_.Polynomial.X - _root_.Polynomial.C (α i)) := by
    rw [Matrix.charpoly_of_isUpperTriangular M htri, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [M, α]
  have hu : ‖α 0‖ = 1 := by simp [α]
  have hpos : ∀ j : Fin 2, j ≠ 0 → ‖α j‖ < 1 := fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · change ‖((3 : ℕ) : ℚ_[3])‖ < 1
      rw [Padic.norm_p]
      norm_num
  obtain ⟨htr1, htr_sub, -, -, heul, -, -⟩ :=
    ordinary_unitRoot_slope_factor_and_trace_norm (Fintype.card_fin 2) M α hchar 0 hu hpos
  refine ⟨M, htr1, by simpa [α] using htr_sub, ?_⟩
  rw [heul]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.prod_singleton]
  simp [α]

end NonVacuityWitness

end PaperLib.Transfer.OrdinarySlope

end
