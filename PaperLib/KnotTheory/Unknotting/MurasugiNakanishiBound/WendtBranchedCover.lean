module

public import PaperLib.KnotTheory.Unknotting.MurasugiNakanishiBound.NakanishiAlexanderBound
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.FittingIdeal.SmithNormalForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.SeifertMatrix.Alexander

/-!
# Wendt's Branched Double Cover Invariant-Factor and Mod-`p` Unknotting Bounds

Formalizes the integral and modulo-`p` first homology of the branched double cover
`H₁(Σ₂(V); ℤ)` and `H₁(Σ₂(V); ZMod p)`, `S`-equivalence invariance and Wendt's minimal-generator
bound `μ_ℤ(H₁(Σ₂(X); ℤ)) ≤ u_S(X)`, the modulo-`p` and modulo-`2` rank lower bounds (with a
modulo-`3` witness on `3₁ # 3₁`), and the Smith normal form invariant-factor bound when
`det(V + Vᵀ) ≠ 0` under standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.branchedDoubleCoverHomology`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.branchedDoubleCoverMinGenCount`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.branchedDoubleCoverModPrimeHomology`: integral and
  modulo-`p` first homology of the branched double cover and its minimal generator count.

## Main results (in `PaperLib.KnotTheory.ConcordanceUnknotLegend`)

- `branchedDoubleCoverMinGenCount_le_seifertUnknottingNumber`: Wendt's integral branched
  double-cover unknotting bound `μ_ℤ(H₁(Σ₂(X); ℤ)) ≤ u_S(X)`.
- `finrank_branchedDoubleCoverModTwoHomology_le`: Wendt's `ZMod 2` rank lower bound.
- `card_dvd_smithNormalFormCoeffs_le_seifertUnknottingNumber`: Smith normal form invariant-factor
  lower bound.

## References

- H. Wendt, *Die Gordische Auflösung von Knoten*, Math. Z. **42** (1937), 680–696.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer, 1997, Chapter 9.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open Matrix LaurentPolynomial TauCeti TauCeti.KnotTheory
open IntegralSquareMatrix (SEquivalent)
open Submodule (mkQ_surjective mkQ_apply quotEquivOfEq)

/-! ### 1. Branched Double-Cover Integral Homology and Wendt's Bound -/

/-- First integral homology `H₁(Σ₂(V); ℤ)` of the branched double cover presented by `V + Vᵀ`. -/
abbrev branchedDoubleCoverHomology {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) : Type _ :=
  (ι → ℤ) ⧸ LinearMap.range (V + Vᵀ).mulVecLin

/-- Minimal number of generators of `branchedDoubleCoverHomology V` over `ℤ`. -/
noncomputable def branchedDoubleCoverMinGenCount {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) : ℕ∞ :=
  moduleMinGenCount ℤ (branchedDoubleCoverHomology V)

/-- Defining formula for `branchedDoubleCoverMinGenCount`. -/
theorem branchedDoubleCoverMinGenCount_def {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    branchedDoubleCoverMinGenCount V = moduleMinGenCount ℤ (branchedDoubleCoverHomology V) := (rfl)

/-- If the branched double-cover homology is subsingleton, its minimal generator count is `0`. -/
@[simp] theorem branchedDoubleCoverMinGenCount_of_subsingleton {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℤ) [Subsingleton (branchedDoubleCoverHomology V)] :
    branchedDoubleCoverMinGenCount V = 0 := by
  rw [branchedDoubleCoverMinGenCount_def, moduleMinGenCount_of_subsingleton]

/-- S-equivalent Seifert matrices have isomorphic branched double-cover homologies. -/
theorem SEquivalent.branchedDoubleCoverHomology_equiv {X Y : IntegralSquareMatrix}
    (h : SEquivalent X Y) :
    Nonempty (branchedDoubleCoverHomology X.2 ≃ₗ[ℤ] branchedDoubleCoverHomology Y.2) := by
  have hr : ∀ Z : IntegralSquareMatrix, LinearMap.range ((alexanderMatrix Z.2).map
      (eval₂ (RingHom.id ℤ) (-1 : ℤˣ))).mulVecLin = LinearMap.range (Z.2 + Z.2ᵀ).mulVecLin := by
    intro Z; rw [show (alexanderMatrix Z.2).map (eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) = -(Z.2 + Z.2ᵀ)
      by rw [map_eval₂_alexanderMatrix]; ext; simp; ring]
    ext v; simp only [LinearMap.mem_range, mulVecLin_apply, neg_mulVec]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [mulVec_neg, hx]⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by rw [mulVec_neg, neg_neg, hx]⟩⟩
  let ⟨e⟩ := coker_eval₂_alexanderMatrix_equiv_of_sEquivalent (RingHom.id ℤ) (-1 : ℤˣ) h
  exact ⟨((quotEquivOfEq _ _ (hr X)).symm.trans e).trans (quotEquivOfEq _ _ (hr Y))⟩

/-- S-equivalent Seifert matrices have equal branched double-cover generator counts. -/
theorem SEquivalent.branchedDoubleCoverMinGenCount_eq {X Y : IntegralSquareMatrix}
    (h : SEquivalent X Y) :
    branchedDoubleCoverMinGenCount X.2 = branchedDoubleCoverMinGenCount Y.2 :=
  let ⟨e⟩ := SEquivalent.branchedDoubleCoverHomology_equiv h; moduleMinGenCount_eq_of_linearEquiv e

/-- **Wendt's branched double-cover bound**: `branchedDoubleCoverMinGenCount X.2 ≤ u_S(X)`. -/
theorem branchedDoubleCoverMinGenCount_le_seifertUnknottingNumber (X : IntegralSquareMatrix) :
    branchedDoubleCoverMinGenCount X.2 ≤ seifertUnknottingNumber X :=
  le_seifertUnknottingNumber_of_enat_step branchedDoubleCoverMinGenCount
    SEquivalent.branchedDoubleCoverMinGenCount_eq
    (fun V u ε ↦ moduleMinGenCount_coker_le_add_one_of_sub_mem_span _ _ (fun i ↦ 2 * ε * u i)
      fun x ↦ Submodule.mem_span_singleton.mpr ⟨∑ j, u j * x j, funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mulVec, dotProduct, Matrix.add_apply,
          Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Finset.sum_mul,
          ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩)
    (by have := coker_fin_zero_subsingleton ((0 : Matrix (Fin 0) (Fin 0) ℤ) + 0ᵀ)
        exact moduleMinGenCount_of_subsingleton) X

/-! ### 2. Modulo-`p` Homology and Smith Normal Form Invariant-Factor Bounds -/

/-- Modulo-`p` branched double-cover homology `H₁(Σ₂(V); ZMod p)`. -/
abbrev branchedDoubleCoverModPrimeHomology {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (p : ℕ) :
    Type _ := (ι → ZMod p) ⧸ LinearMap.range ((V + Vᵀ).map (Int.castRingHom (ZMod p))).mulVecLin

/-- Modulo-`p` rank lower bound: `finrank (ZMod p) (H₁(Σ₂(V); ZMod p)) ≤ μ(V)`. -/
theorem finrank_branchedDoubleCoverModPrimeHomology_le {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] : (Module.finrank (ZMod p)
      (branchedDoubleCoverModPrimeHomology V p) : ℕ∞) ≤ branchedDoubleCoverMinGenCount V := by
  rw [branchedDoubleCoverMinGenCount_def, moduleMinGenCount_def]
  refine le_sInf fun k ⟨m, φ, hkm, hφ⟩ ↦ ?_; subst hkm
  let R_p := LinearMap.range ((V + Vᵀ).map (Int.castRingHom (ZMod p))).mulVecLin
  let toZMod : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod p) := ⟨⟨fun x i ↦ (x i : ZMod p),
    fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _⟩, fun _ _ ↦ funext fun _ ↦ by simp [zsmul_eq_mul]⟩
  let π := Submodule.liftQ (LinearMap.range (V + Vᵀ).mulVecLin)
    (((R_p.mkQ).restrictScalars ℤ).comp toZMod) fun _ ⟨y, hy⟩ ↦ by
    rw [← hy, mulVecLin_apply, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨toZMod y, funext fun _ ↦ by
      simp [toZMod, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, mul_comm]⟩
  let Φ : (Fin m → ZMod p) →ₗ[ZMod p] branchedDoubleCoverModPrimeHomology V p :=
    ⟨⟨fun v ↦ ∑ j : Fin m, v j • π (φ (Pi.single j 1)), fun _ _ ↦ by
      simp [add_smul, Finset.sum_add_distrib]⟩, fun _ _ ↦ by simp [mul_smul, Finset.smul_sum]⟩
  refine Nat.cast_le.mpr ((LinearMap.finrank_le_finrank_of_surjective (f := Φ) fun y ↦ ?_
    ).trans_eq (Module.finrank_fin_fun (ZMod p)))
  obtain ⟨v, rfl⟩ := mkQ_surjective _ y; choose w hw using fun i ↦ ZMod.intCast_surjective (v i)
  obtain ⟨u, hu⟩ := hφ (Submodule.mkQ _ w); refine ⟨fun j ↦ (u j : ZMod p), ?_⟩
  simp_rw [Φ, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_smul_eq_zsmul (ZMod p), ← map_zsmul,
    ← map_sum, show ∑ j : Fin m, u j • Pi.single j (1 : ℤ) = u by
      ext; simp [Finset.sum_apply, Pi.single_apply], hu]; exact congrArg R_p.mkQ (funext hw)

/-- **Wendt's `ZMod 2` rank bound**: `finrank (ZMod 2) (H₁(Σ₂(V); ZMod 2)) ≤ u_S(⟨n, V⟩)`. -/
theorem finrank_branchedDoubleCoverModTwoHomology_le {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    (Module.finrank (ZMod 2) (branchedDoubleCoverModPrimeHomology V 2) : ℕ∞) ≤
      seifertUnknottingNumber ⟨n, V⟩ :=
  (@finrank_branchedDoubleCoverModPrimeHomology_le n V 2 ⟨Nat.prime_two⟩).trans
    (branchedDoubleCoverMinGenCount_le_seifertUnknottingNumber ⟨n, V⟩)

/-- Modulo-`3` branched double-cover witness on `3₁ # 3₁`: `finrank (ZMod 3) ≥ 2`. -/
theorem finrank_branchedDoubleCoverModPrimeHomology_trefoilSumFin_ge_two : 2 ≤ Module.finrank
    (ZMod 3) (branchedDoubleCoverModPrimeHomology trefoilSumFinMatrix 3) := by
  let R₃ := LinearMap.range ((trefoilSumFinMatrix + trefoilSumFinMatrixᵀ).map
    (Int.castRingHom (ZMod 3))).mulVecLin
  let ψ : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) := ⟨⟨fun v ↦ ![v 0 - v 1, v 2 - v 3],
    fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
  have hker : R₃ ≤ LinearMap.ker ψ := fun _ ⟨x, hx⟩ ↦ by
    have hfin : ∀ a : Fin 4, (finSumFinEquiv (m := 2) (n := 2)).symm a =
        if h : (a : ℕ) < 2 then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a - 2, by omega⟩ := fun a ↦ by
      fin_cases a <;> decide
    have hmat_z : trefoilSumFinMatrix + trefoilSumFinMatrixᵀ =
        !![-2, 1, 0, 0; 1, -2, 0, 0; 0, 0, -2, 1; 0, 0, 1, -2] := by
      ext i j
      rw [Matrix.add_apply, Matrix.transpose_apply, trefoilSumFinMatrix_def,
        trefoilSumSeifertMatrix_def]
      fin_cases i <;> fin_cases j <;> simp [hfin, trefoilSeifertMatrix_apply]
    have hmat : (trefoilSumFinMatrix + trefoilSumFinMatrixᵀ).map (Int.castRingHom (ZMod 3)) =
        !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1] := by
      rw [hmat_z]; decide
    rw [LinearMap.mem_ker, ← hx, mulVecLin_apply, hmat]
    ext i; fin_cases i <;> simp [ψ, dotProduct, Fin.sum_univ_four]
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := Submodule.liftQ R₃ ψ hker) fun y ↦
    ⟨R₃.mkQ ![y 0, 0, y 1, 0], by ext i; fin_cases i <;> simp [ψ]⟩

/-- If `A.det ≠ 0` over `ℤ`, the range of `A.mulVecLin` has full finrank. -/
theorem finrank_range_mulVecLin_eq_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) :
    Module.finrank ℤ (LinearMap.range A.mulVecLin) = Module.finrank ℤ (Fin n → ℤ) := by
  refine (LinearEquiv.ofInjective A.mulVecLin fun x y hxy ↦ sub_eq_zero.mp
    ((smul_eq_zero.mp ?_).resolve_left hdet)).symm.finrank_eq
  have := congrArg (A.adjugate *ᵥ ·)
    (by rw [mulVec_sub, sub_eq_zero]; exact hxy : A *ᵥ (x - y) = 0)
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this

/-- Smith normal form invariant-factor bound on `u_S(⟨n, V⟩)` when `(V + Vᵀ).det ≠ 0`. -/
theorem card_dvd_smithNormalFormCoeffs_le_seifertUnknottingNumber {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℤ) (hdet : (V + Vᵀ).det ≠ 0) (p : ℕ) (hp : Nat.Prime p) :
    ((Finset.univ.filter fun i : Fin n ↦ (p : ℤ) ∣ (LinearMap.range (V + Vᵀ).mulVecLin
      ).smithNormalFormCoeffs (Pi.basisFun ℤ (Fin n)) (finrank_range_mulVecLin_eq_of_det_ne_zero
      hdet) i).card : ℕ∞) ≤ seifertUnknottingNumber ⟨n, V⟩ := by
  let N := LinearMap.range (V + Vᵀ).mulVecLin
  let hrk := finrank_range_mulVecLin_eq_of_det_ne_zero hdet
  let d := N.smithNormalFormCoeffs (Pi.basisFun ℤ (Fin n)) hrk
  let S := Finset.univ.filter fun i : Fin n ↦ (p : ℤ) ∣ d i
  refine le_trans ?_ (branchedDoubleCoverMinGenCount_le_seifertUnknottingNumber ⟨n, V⟩)
  rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos; · change (S.card : ℕ∞) ≤ _; rw [hc0]; simp
  refine (show (S.card : ℕ∞) = ((S.card - 1 : ℕ) : ℕ∞) + 1 by exact_mod_cast
    (Nat.sub_add_cancel hcpos).symm) ▸ (ENat.add_one_le_iff (by simp)).mpr
      (lt_moduleMinGenCount_of_fittingIdeal_ne_top ?_)
  rw [fittingIdeal_eq_minorsIdeal_ker (mkQ_surjective _) (S.card - 1), Submodule.ker_mkQ,
    Module.finrank_fin_fun, Submodule.minorsIdeal_eq_span_smithNormalForm_products N (Pi.basisFun
    ℤ (Fin n)) hrk (n - (S.card - 1))]; intro htop
  have h1' := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin n ↦ (p : ℤ) ∣
    d i; rw [Finset.card_univ, Fintype.card_fin] at h1'; change S.card + _ = n at h1'
  have hsub : Ideal.span (Set.range fun e : Fin (n - (S.card - 1)) ↪ Fin n ↦ ∏ i, d (e i)) ≤
      Ideal.span {(p : ℤ)} := Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun e ↦
    Ideal.mem_span_singleton.mpr <| by
      obtain ⟨j, hjim, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := Finset.univ.filter fun i : Fin n ↦ ¬ (p : ℤ) ∣ d i) (t := Finset.univ.image e) (by
          rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
          omega)
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hjim
      exact dvd_trans (by simpa using hjnot) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one
    (Ideal.mem_span_singleton.mp (hsub (htop ▸ Submodule.mem_top))))

/-- Modulo-`3` branched double-cover witness on the square knot `3₁ # (-3₁)`:
`2 ≤ finrank (ZMod 3) H₁(Σ₂(trefoilSquareMatrix); ZMod 3)`. -/
theorem finrank_branchedDoubleCoverModPrimeHomology_trefoilSquare_three :
    2 ≤ Module.finrank (ZMod 3) (branchedDoubleCoverModPrimeHomology trefoilSquareMatrix 3) := by
  let R₃ := LinearMap.range
    ((trefoilSquareMatrix + trefoilSquareMatrixᵀ).map (Int.castRingHom (ZMod 3))).mulVecLin
  let ψ : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
    ⟨⟨fun v ↦ ![v 0 - v 1, v 2 - v 3],
      fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
  have hker : R₃ ≤ LinearMap.ker ψ := fun _ ⟨x, hx⟩ ↦ by
    have hmat_z : trefoilSquareMatrix + trefoilSquareMatrixᵀ =
        !![-2, 1, 0, 0; 1, -2, 0, 0; 0, 0, 2, -1; 0, 0, -1, 2] := by
      rw [trefoilSquareMatrix_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide
    have hmat : (trefoilSquareMatrix + trefoilSquareMatrixᵀ).map (Int.castRingHom (ZMod 3)) =
        !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 2, 2; 0, 0, 2, 2] := by
      rw [hmat_z]; decide
    rw [LinearMap.mem_ker, ← hx, mulVecLin_apply, hmat]
    ext i; fin_cases i <;> simp [ψ, dotProduct, Fin.sum_univ_four]
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := Submodule.liftQ R₃ ψ hker) fun y ↦
    ⟨R₃.mkQ ![y 0, 0, y 1, 0], by ext i; fin_cases i <;> simp [ψ]⟩

/-- Integral branched double-cover lower bound on the square knot:
`2 ≤ branchedDoubleCoverMinGenCount trefoilSquareMatrix`. -/
theorem branchedDoubleCoverMinGenCount_trefoilSquare_ge_two :
    (2 : ℕ∞) ≤ branchedDoubleCoverMinGenCount trefoilSquareMatrix := by
  have h2 : (2 : ℕ∞) ≤
      (Module.finrank (ZMod 3) (branchedDoubleCoverModPrimeHomology trefoilSquareMatrix 3) : ℕ∞) :=
    Nat.cast_le.mpr finrank_branchedDoubleCoverModPrimeHomology_trefoilSquare_three
  exact h2.trans
    (@finrank_branchedDoubleCoverModPrimeHomology_le 4 trefoilSquareMatrix 3 ⟨by decide⟩)

end PaperLib.KnotTheory.ConcordanceUnknotLegend
