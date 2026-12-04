module

public import PaperLib.KnotTheory.SeifertMatrix.FittingIdeal
public import PaperLib.KnotTheory.Unknotting.MurasugiNakanishiBound.AlexanderModuleCokernel
public import PaperLib.KnotTheory.Unknotting.MurasugiNakanishiBound.GordianCrossingDistance
public import TauCeti.RingTheory.FittingIdeal.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.RingTheory.FittingIdeal.Generators
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# Nakanishi's Alexander-Module and Fitting Ideal Unknotting Lower Bounds

Proves Nakanishi's rank-1 unknotting lower bound `m(X) ≤ u_S(X)`, the Fitting ideal corollary
`alexanderFittingIdeal X.2 k ≠ ⊤ → k + 1 ≤ u_S(X)`, and separating examples for `3₁ # 3₁`
(reusing canonical `trefoilSumFinMatrix`) and the square knot `3₁ # (-3₁)` (`σ_ω = 0` everywhere
while `2 ≤ m ≤ u_S`) on top of `AlexanderModuleCokernel`, `GordianCrossingDistance`, and
`SeifertMatrix.FittingIdeal` under standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.trefoilSquareMatrix`: `4 × 4` Seifert matrix
  for the square knot `3₁ # (-3₁)`.

## Main results (in `PaperLib.KnotTheory.ConcordanceUnknotLegend`)

- `alexanderMinGenCount_le_seifertUnknottingNumber`: Nakanishi's minimal-generator lower bound
  `m(X) ≤ u_S(X)`.
- `fittingIdeal_alexanderModule_ne_top_le_seifertUnknottingNumber`: Fitting ideal unknotting lower
  bound.
- `nakanishi_trefoilSum_and_squareKnot`: signature-vanishing yet `u_S ≥ 2` separation on
  `trefoilSumFinMatrix` (`3₁ # 3₁`) and `trefoilSquareMatrix` (`3₁ # (-3₁)`).

## References

- Y. Nakanishi, *A note on unknotting number*, Math. Sem. Notes Kobe Univ. **9** (1981), 99–108.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer, 1997, Chapter 6.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open Matrix LaurentPolynomial TauCeti TauCeti.KnotTheory
open IntegralSquareMatrix (SEquivalent)
open Submodule (mkQ_surjective)

/-! ### 1. Nakanishi's Unknotting Bound and Fitting Ideal Corollary -/

/-- One Seifert crossing change increases `alexanderMinGenCount` by at most `1`. -/
theorem alexanderMinGenCount_le_add_one_of_vecMulVec {m : ℕ} (V : Matrix (Fin m) (Fin m) ℤ)
    (u : Fin m → ℤ) (ε : ℤ) :
    alexanderMinGenCount (V + ε • vecMulVec u u) ≤ alexanderMinGenCount V + 1 := by
  rw [alexanderMinGenCount_def, alexanderMinGenCount_def]
  exact moduleMinGenCount_coker_le_add_one_of_sub_mem_span _ _ (fun i ↦ (T 1 - 1) * C (ε * u i))
    fun x ↦ Submodule.mem_span_singleton.mpr ⟨∑ j : Fin m, C (u j) * x j, funext fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mulVec, dotProduct,
        alexanderMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_mul, map_add]; ring⟩

/-- Any `S`-equivalence invariant `ℕ∞`-valued function growing by at most `1` under rank-`1`
updates and vanishing on `0 × 0` bounds `seifertUnknottingNumber` from below. -/
theorem le_seifertUnknottingNumber_of_enat_step (g : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) ℤ → ℕ∞)
    (hg_eq : ∀ {X Y : IntegralSquareMatrix}, SEquivalent X Y → g X.2 = g Y.2) (hg_step : ∀ {m : ℕ}
      (V : Matrix (Fin m) (Fin m) ℤ) (u : Fin m → ℤ) (ε : ℤ), g (V + ε • vecMulVec u u) ≤ g V + 1)
    (hg0 : g (0 : Matrix (Fin 0) (Fin 0) ℤ) = 0) (X : IntegralSquareMatrix) :
    g X.2 ≤ seifertUnknottingNumber X :=
  le_seifertUnknottingNumber_of_step (fun A ↦ g A.2) hg_eq (fun {U V} hadj ↦ by
    rcases (isSeifertCrossingChange_iff U V).mp hadj with
      ⟨_, _, m, V₁, _, vec, ε, _, hUV₁, hVV₂, rfl⟩
    rw [hg_eq hUV₁, hg_eq hVV₂]
    simpa [add_assoc] using hg_step (V₁ + ε • vecMulVec vec vec) vec (-ε)) hg0 X

/-- **Nakanishi bound**: `alexanderMinGenCount X.2 ≤ seifertUnknottingNumber X`. -/
theorem alexanderMinGenCount_le_seifertUnknottingNumber (X : IntegralSquareMatrix) :
    alexanderMinGenCount X.2 ≤ seifertUnknottingNumber X :=
  le_seifertUnknottingNumber_of_enat_step alexanderMinGenCount SEquivalent.alexanderMinGenCount_eq
    alexanderMinGenCount_le_add_one_of_vecMulVec (by
      rw [alexanderMinGenCount_def]
      exact @moduleMinGenCount_of_subsingleton _ _ _ _ _
        (coker_fin_zero_subsingleton (alexanderMatrix (0 : Matrix (Fin 0) (Fin 0) ℤ)))) X

/-- A proper `k`-th Fitting ideal forces `moduleMinGenCount R M > k`. -/
theorem lt_moduleMinGenCount_of_fittingIdeal_ne_top {R : Type*} [CommRing R]
    [StrongRankCondition R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] {k : ℕ}
    (hk : fittingIdeal R M k ≠ ⊤) : (k : ℕ∞) < moduleMinGenCount R M := by
  by_contra hle; push Not at hle; obtain ⟨φ, hφ⟩ := exists_surjective_of_moduleMinGenCount_le hle
  exact hk (fittingIdeal_eq_top_of_surjective (R := R) (M := M) hφ (k := k)
    (by rw [Module.finrank_fin_fun]))

/-- **Nakanishi--Fitting ideal corollary**:
`alexanderFittingIdeal X.2 k ≠ ⊤` gives `k + 1 ≤ u_S(X)`. -/
theorem fittingIdeal_alexanderModule_ne_top_le_seifertUnknottingNumber
    {X : IntegralSquareMatrix} {k : ℕ} (hk : alexanderFittingIdeal X.2 k ≠ ⊤) :
    ((k + 1 : ℕ) : ℕ∞) ≤ seifertUnknottingNumber X := by
  rw [alexanderFittingIdeal_def] at hk
  have hlt := lt_moduleMinGenCount_of_fittingIdeal_ne_top hk
  rw [← alexanderMinGenCount_def] at hlt
  exact ((ENat.add_one_le_iff (by simp)).mpr hlt).trans
    (alexanderMinGenCount_le_seifertUnknottingNumber X)

/-! ### 2. Connected-Sum and Square-Knot Separating Witnesses (`3₁ # 3₁` and `3₁ # (-3₁)`) -/

/-- Seifert matrix of the square knot `3₁ # (-3₁)` (`4 × 4`), with `σ_ω = 0` yet `u = 2`. -/
def trefoilSquareMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  (fromBlocks trefoilSeifertMatrix 0 0 (-trefoilSeifertMatrix)).submatrix
    (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm

private lemma finSum2_symm_eq (a : Fin 4) : (finSumFinEquiv (m := 2) (n := 2)).symm a = if h :
    (a : ℕ) < 2 then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a - 2, by omega⟩ := by fin_cases a <;> decide

/-- Explicit `4 × 4` matrix entries of `trefoilSquareMatrix`. -/
theorem trefoilSquareMatrix_eq : trefoilSquareMatrix =
    !![-1, 1, 0, 0; 0, -1, 0, 0; 0, 0, 1, -1; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trefoilSquareMatrix, finSum2_symm_eq, trefoilSeifertMatrix_apply]

private noncomputable abbrev evMod3 := eval₂ (Int.castRingHom (ZMod 3)) (-1 : (ZMod 3)ˣ)

private lemma modThree_neg_one_alexander_fitting_ne_top (V : Matrix (Fin 4) (Fin 4) ℤ)
    (hrow : ∀ j : Fin 4, ((alexanderMatrix V).map evMod3) 0 j = ((alexanderMatrix V).map evMod3)
      1 j ∧ ((alexanderMatrix V).map evMod3) 2 j = ((alexanderMatrix V).map evMod3) 3 j) :
    alexanderFittingIdeal V 1 ≠ ⊤ := by
  rw [alexanderFittingIdeal_eq_span_det_submatrix, Fintype.card_fin,
    show (4 - 1 : ℕ) = 3 by rfl]
  intro htop; have hsub : Ideal.span (Set.range fun rc : (Fin 3 → Fin 4) × (Fin 3 → Fin 4) ↦
      ((alexanderMatrix V).submatrix rc.1 rc.2).det) ≤ RingHom.ker evMod3 :=
    Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun ⟨r, c⟩ ↦ RingHom.mem_ker.mpr <| by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map]
      obtain ⟨a, b, hab, hpair⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin 3 ↦ (⟨(r k).1 / 2, by omega⟩ : Fin 2)) (by decide)
      have := Fin.mk.inj hpair; refine det_zero_of_row_eq hab (funext fun j ↦ ?_)
      simp only [submatrix_apply]; rcases (by omega : r a = r b ∨ (r a = 0 ∧ r b = 1) ∨
        (r a = 1 ∧ r b = 0) ∨ (r a = 2 ∧ r b = 3) ∨ (r a = 3 ∧ r b = 2)) with h | ⟨ha, hb⟩ |
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [h]; (rw [ha, hb]; exact (hrow _).1);
        (rw [ha, hb]; exact (hrow _).1.symm); (rw [ha, hb]; exact (hrow _).2);
        (rw [ha, hb]; exact (hrow _).2.symm)]
  exact absurd (RingHom.mem_ker.mp (hsub (htop ▸ Submodule.mem_top))) (by rw [map_one]; decide)

/-- **Nakanishi separation (`3₁ # 3₁` and `3₁ # (-3₁)`)**: `2 ≤ u_S` while `σ_ω(3₁#-3₁) = 0`. -/
theorem nakanishi_trefoilSum_and_squareKnot :
    IntegralSquareMatrix.IsKnotSeifertMatrix ⟨4, trefoilSumFinMatrix⟩ ∧
    IntegralSquareMatrix.IsKnotSeifertMatrix ⟨4, trefoilSquareMatrix⟩ ∧
    (∀ ω : ℂ, tristramLevineSignature (trefoilSquareMatrix.map ((↑) : ℤ → ℝ)) ω = 0) ∧
    (2 : ℕ∞) ≤ alexanderMinGenCount trefoilSumFinMatrix ∧
    (2 : ℕ∞) ≤ alexanderMinGenCount trefoilSquareMatrix ∧
    (2 : ℕ∞) ≤ seifertUnknottingNumber ⟨4, trefoilSumFinMatrix⟩ ∧
    (2 : ℕ∞) ≤ seifertUnknottingNumber ⟨4, trefoilSquareMatrix⟩ := by
  have hsum_knot : IntegralSquareMatrix.IsKnotSeifertMatrix ⟨4, trefoilSumFinMatrix⟩ := by
    rw [IntegralSquareMatrix.isKnotSeifertMatrix_iff, isKnotSeifertMatrix_iff]
    exact det_sub_transpose_trefoilSumFinMatrix
  have hsq_knot : IntegralSquareMatrix.IsKnotSeifertMatrix ⟨4, trefoilSquareMatrix⟩ := by
    rw [IntegralSquareMatrix.isKnotSeifertMatrix_iff, trefoilSquareMatrix]
    exact (isKnotSeifertMatrix_trefoilSeifertMatrix.fromBlocks_zero
      isKnotSeifertMatrix_trefoilSeifertMatrix.neg).submatrix_equiv
        (finSumFinEquiv (m := 2) (n := 2)).symm
  have hfit1 : alexanderFittingIdeal trefoilSumFinMatrix 1 ≠ ⊤ :=
    alexanderFittingIdeal_trefoilSumFinMatrix_one_ne_top
  have hfit2 : alexanderFittingIdeal trefoilSquareMatrix 1 ≠ ⊤ :=
    modThree_neg_one_alexander_fitting_ne_top _ fun j ↦ by
      rw [map_eval₂_alexanderMatrix, trefoilSquareMatrix_eq]; fin_cases j <;> decide
  refine ⟨hsum_knot, hsq_knot, fun ω ↦ ?_,
    by rw [alexanderMinGenCount_def]
       exact (ENat.add_one_le_iff (by simp)).mpr
         (lt_moduleMinGenCount_of_fittingIdeal_ne_top
           (alexanderFittingIdeal_def trefoilSumFinMatrix 1 ▸ hfit1)),
    by rw [alexanderMinGenCount_def]
       exact (ENat.add_one_le_iff (by simp)).mpr
         (lt_moduleMinGenCount_of_fittingIdeal_ne_top
           (alexanderFittingIdeal_def trefoilSquareMatrix 1 ▸ hfit2)),
    fittingIdeal_alexanderModule_ne_top_le_seifertUnknottingNumber hfit1,
    fittingIdeal_alexanderModule_ne_top_le_seifertUnknottingNumber hfit2⟩
  rw [trefoilSquareMatrix, ← submatrix_map, fromBlocks_map, Matrix.map_zero _
    Int.cast_zero, Matrix.map_neg _ Int.cast_neg, tristramLevineSignature_submatrix_equiv_self
    (finSumFinEquiv (m := 2) (n := 2)), tristramLevineSignature_fromBlocks_zero,
    tristramLevineSignature_neg]; omega

end PaperLib.KnotTheory.ConcordanceUnknotLegend
