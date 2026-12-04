module

public import PaperLib.NumberTheory.Langlands.CasselmanShalikaWhittaker.MacdonaldSphericalHecke
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.JacquetWhittakerGL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Defs
import PaperLib.RepresentationTheory.Padic.CasselmanShalika.FundamentalHeckeCosets
import PaperLib.RepresentationTheory.Padic.CasselmanShalika.SchurDualCauchy
import PaperLib.RepresentationTheory.Padic.CasselmanShalika.UnramifiedWhittakerFormula
import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Casselman–Shalika Whittaker–Satake Formula and $\mathrm{GL}_2$ Chebyshev Specialization

This module establishes the Casselman–Shalika unramified Whittaker–Satake formula for
$\mathrm{GL}_n$ over non-Archimedean local fields and general commutative rings, proved under
standard Lean axioms.

## Main declarations

* `schurLaurent`, `schurLaurent_eq_laurentSchurEval`,
  `csPositiveRootFactor_mul_satakeEval_sphericalSchurOp`,
  `glSatakeChar_fundamentalHecke_eq_satakeEval`: shifted Schur Laurent polynomials, dual-Pieri
  Laurent Schur bridge, and spherical Hecke Satake eigenvalue compatibility.
* `csPositiveRootLaurent`, `demazureLusztigOp_csPositiveRootLaurent_iff`,
  `csPositiveRootLaurent_demazureLusztig_perm_invariant`,
  `csPositiveRootFactor_demazureLusztig_intertwiner`: Casselman–Shalika positive-root factor
  Laurent intertwiner and $S_n$-invariance converse.
* `casselmanShalikaWeylSum`, `casselmanShalikaWeylSum_gindikinKarpelevich_den`,
  `casselmanShalikaWeylSum_eq_csPositiveRootFactor_mul_schurLaurent`: Casselman–Shalika Weyl sum
  over $S_n$ with Gindikin–Karpelevich denominators and `csPositiveRootFactor * schurLaurent`.
* `IsUnramifiedWhittakerEigenfun`, `unramifiedWhittakerEigenfun_dualPieri`,
  `unramifiedWhittakerEigenfun_eq_schurLaurent`,
  `whittakerOfFunctional_isUnramifiedWhittakerEigenfun`,
  `existsUnique_unramifiedWhittakerEigenfun`: genuine Hecke-algebra eigenfunction problem on
  `rightKInvariantSubmodule F n` and dual-Pieri uniqueness.
* `casselmanShalikaWhittaker`, `casselmanShalikaWhittaker_gl2_eq_jacquet`,
  `casselmanShalika_glnWhittaker_schurFormula`: canonical unramified Whittaker eigenfunction $W_z$
  on $\mathrm{GL}_n(F)$, identification with the $\mathrm{GL}_2$ Jacquet integral, and the main
  Casselman–Shalika Whittaker–Satake theorem.
* `diagramSchurPoly_two_row_eval_chebyshevS`, `diagramSchurPoly_two_row_eval_chebyshevU`,
  `padicConductorOneAddChar`, `gl2CasselmanShalika_chebyshev_witness`: $\mathrm{GL}_2$ Chebyshev
  specialization and concrete conductor-1 witness over $\mathbb{Q}_p$.
-/

public section

namespace NumberTheory.CasselmanHasseKrasner

open PaperLib

open HeckeAlgebra HeckeAlgebra.AffineGL HeckeAlgebra.FiniteGL
open AddMonoidAlgebra (single)
open ValuativeRel TauCeti.BraidGroup

/-! ### 1. Schur Laurent Polynomials, Satake Bridges, and Demazure–Lusztig Symmetry -/

section CasselmanShalikaFormula

private def shiftMin {n : ℕ} (lam : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (-lam i).toNat

private lemma shiftMin_spec {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) :
    0 ≤ lam i + (shiftMin lam : ℤ) := by
  have hle : (-lam i).toNat ≤ shiftMin lam :=
    Finset.le_sup (f := fun j : Fin n ↦ (-lam j).toNat) (Finset.mem_univ i)
  have h1 : -lam i ≤ ((-lam i).toNat : ℤ) := Int.self_le_toNat (-lam i); omega

private lemma ofRowLensFin_congr {n : ℕ} {f g : Fin n → ℕ} (hf : Antitone f) (hg : Antitone g)
    (h : f = g) : YoungDiagram.ofRowLensFin f hf = YoungDiagram.ofRowLensFin g hg := by
  subst h; rfl

private def shiftedDiag {n : ℕ} (lam : Fin n → ℤ) (hlam : Antitone lam) (c : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin n ↦ (lam i + (c : ℤ)).toNat)
    (fun _ _ h ↦ Int.toNat_le_toNat (Int.add_le_add_right (hlam h) c))

/-- Shifted Schur Laurent polynomial $s_\lambda(z) = (\prod_i z_i)^{-c} s_{\lambda + c}(z)$ for
dominant `lam : Fin n → ℤ` (and `0` if `¬ Antitone lam`). -/
noncomputable def schurLaurent {R : Type*} [CommRing R] {n : ℕ}
    (z : Fin n → Rˣ) (lam : Fin n → ℤ) : R :=
  @dite _ (Antitone lam) (Classical.propDecidable _)
    (fun h ↦
      let c := Finset.univ.sup fun i : Fin n ↦ (-lam i).toNat
      ((∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ c) *
        MvPolynomial.eval (fun i ↦ (z i : R))
          (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin
            (fun i : Fin n ↦ (lam i + (c : ℤ)).toNat)
            (fun _ _ hij ↦ Int.toNat_le_toNat (Int.add_le_add_right (h hij) c)))))
    (fun _ ↦ 0)

/-- Definitional formula for `schurLaurent`. -/
theorem schurLaurent_def {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ) (lam : Fin n → ℤ) :
    schurLaurent z lam = @dite _ (Antitone lam) (Classical.propDecidable _)
      (fun h ↦
        let c := Finset.univ.sup fun i : Fin n ↦ (-lam i).toNat
        ((∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ c) *
          MvPolynomial.eval (fun i ↦ (z i : R))
            (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin
              (fun i : Fin n ↦ (lam i + (c : ℤ)).toNat)
              (fun _ _ hij ↦ Int.toNat_le_toNat (Int.add_le_add_right (h hij) c)))))
      (fun _ ↦ 0) := by rfl

/-- `schurLaurent` vanishes for non-antitone weights. -/
theorem schurLaurent_eq_zero_of_not_antitone {R : Type*} [CommRing R] {n : ℕ}
    (z : Fin n → Rˣ) {lam : Fin n → ℤ} (hlam : ¬ Antitone lam) : schurLaurent z lam = 0 := by
  classical
  rw [schurLaurent_def, dite_eq_right_of_eq_false (eq_false hlam)]

private lemma diagramSchurPoly_shift_const (R : Type*) [CommRing R] {n : ℕ} (D : YoungDiagram)
    (hD : D.colLen 0 ≤ n) (d : ℕ) :
    TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin (fun i : Fin n ↦ D.rowLen i + d)
      (fun _ _ h ↦ Nat.add_le_add_right (D.rowLen_anti _ _ h) d)) =
      (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R)) ^ d *
        TauCeti.diagramSchurPoly n R D := by
  let D' := YoungDiagram.ofRowLensFin (fun i : Fin n ↦ D.rowLen i + d)
    (fun _ _ h ↦ Nat.add_le_add_right (D.rowLen_anti _ _ h) d)
  have hD' : D'.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hrow (j : Fin n) : D'.rowLen j = D.rowLen j + d := YoungDiagram.rowLen_ofRowLensFin _ _ j
  have hbeta : (fun j : Fin n ↦ D'.betaNumber n j) = fun j : Fin n ↦ D.betaNumber n j + d :=
    funext fun j ↦ by simp only [YoungDiagram.betaNumber_def, hrow j]; omega
  have hZ : TauCeti.diagramSchurPoly n ℤ D' *
        TauCeti.alternant (Fin n) ℤ (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) ^ d *
          TauCeti.diagramSchurPoly n ℤ D) *
        TauCeti.alternant (Fin n) ℤ (fun j : Fin n ↦ n - 1 - (j : ℕ)) := by
    rw [TauCeti.diagramSchurPoly_mul_alternant n D' hD', hbeta, TauCeti.alternant_add_const,
      ← TauCeti.diagramSchurPoly_mul_alternant n D hD]; ring
  have hZeq := mul_right_cancel₀
    (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase n)) hZ
  simpa [TauCeti.map_diagramSchurPoly] using congrArg (MvPolynomial.map (Int.castRingHom R)) hZeq

/-- Shift-invariance of `schurLaurent` for ANY valid determinant power shift `c : ℕ`. -/
theorem schurLaurent_eq_mul_det_zpow {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ)
    {lam : Fin n → ℤ} (hlam : Antitone lam) (c : ℕ) (hc : ∀ i : Fin n, 0 ≤ lam i + (c : ℤ)) :
    schurLaurent z lam = ((∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ c) *
      MvPolynomial.eval (fun i ↦ (z i : R))
        (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin
          (fun i : Fin n ↦ (lam i + (c : ℤ)).toNat)
          (fun _ _ hij ↦ Int.toNat_le_toNat (Int.add_le_add_right (hlam hij) c)))) := by
  classical
  have hstep {a b : ℕ} (ha : ∀ i, 0 ≤ lam i + (a : ℤ)) (hb : ∀ i, 0 ≤ lam i + (b : ℤ))
      (hab : a ≤ b) :
      ((∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ a) * MvPolynomial.eval (fun i ↦ (z i : R))
          (TauCeti.diagramSchurPoly n R (shiftedDiag lam hlam a)) =
        ((∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ b) * MvPolynomial.eval (fun i ↦ (z i : R))
          (TauCeti.diagramSchurPoly n R (shiftedDiag lam hlam b)) := by
    have hdiag : shiftedDiag lam hlam b = YoungDiagram.ofRowLensFin
        (fun i : Fin n ↦ (shiftedDiag lam hlam a).rowLen i + (b - a))
        (fun _ _ h ↦ Nat.add_le_add_right
          ((shiftedDiag lam hlam a).rowLen_anti _ _ h) (b - a)) := by
      refine ofRowLensFin_congr _ _ (funext fun i ↦ ?_)
      have h2 : (shiftedDiag lam hlam a).rowLen i = (lam i + (a : ℤ)).toNat :=
        YoungDiagram.rowLen_ofRowLensFin _ _ i
      have ha' := Int.toNat_of_nonneg (ha i); have hb' := Int.toNat_of_nonneg (hb i); omega
    rw [hdiag, diagramSchurPoly_shift_const R (shiftedDiag lam hlam a)
        (YoungDiagram.colLen_zero_ofRowLensFin_le _ _) (b - a),
      MvPolynomial.eval_mul, MvPolynomial.eval_pow, map_prod]
    simp only [MvPolynomial.eval_X, ← mul_assoc]
    rw [show (∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ b * (∏ i : Fin n, (z i : R)) ^ (b - a) =
        (∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ a from by
      conv_lhs => lhs; rw [show b = a + (b - a) by omega, pow_add]
      rw [mul_assoc, ← mul_pow, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one fun i _ ↦ Units.inv_mul (z i), one_pow, mul_one]]
  rw [schurLaurent_def, dite_eq_left_of_eq_true (eq_true hlam)]
  change ((∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ shiftMin lam) *
      MvPolynomial.eval (fun i ↦ (z i : R))
        (TauCeti.diagramSchurPoly n R (shiftedDiag lam hlam (shiftMin lam))) =
    ((∏ i : Fin n, (((z i)⁻¹ : Rˣ) : R)) ^ c) *
      MvPolynomial.eval (fun i ↦ (z i : R)) (TauCeti.diagramSchurPoly n R (shiftedDiag lam hlam c))
  rcases le_total (shiftMin lam) c with hle | hle
  · exact hstep (shiftMin_spec lam) hc hle
  · exact (hstep hc (shiftMin_spec lam) hle).symm

/-- On a Young diagram `D` with `D.colLen 0 ≤ n`, `schurLaurent` equals `diagramSchurPoly`. -/
theorem schurLaurent_diag {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ)
    {D : YoungDiagram} (hD : D.colLen 0 ≤ n) :
    schurLaurent z (fun i : Fin n ↦ (D.rowLen i : ℤ)) =
      MvPolynomial.eval (fun i ↦ (z i : R)) (TauCeti.diagramSchurPoly n R D) := by
  have hanti : Antitone (fun i : Fin n ↦ (D.rowLen i : ℤ)) :=
    fun _ _ h ↦ Int.ofNat_le.mpr (D.rowLen_anti _ _ h)
  have hdiag : YoungDiagram.ofRowLensFin (fun i : Fin n ↦ ((D.rowLen i : ℤ) + (0 : ℕ)).toNat)
      (fun _ _ hij ↦ Int.toNat_le_toNat (Int.add_le_add_right (hanti hij) 0)) = D :=
    (ofRowLensFin_congr _ (fun _ _ h ↦ D.rowLen_anti _ _ h) (funext fun i ↦ by simp)).trans
      (YoungDiagram.ofRowLensFin_rowLen D hD)
  rw [schurLaurent_eq_mul_det_zpow z hanti 0 (fun _ ↦ by simp), pow_zero, one_mul, hdiag]

/-- Exact bridge between `schurLaurent` and `CasselmanShalika.laurentSchurEval` on every
`lam : HeckeCosetModule.DominantCoweight n`. -/
theorem schurLaurent_eq_laurentSchurEval {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ)
    (lam : HeckeCosetModule.DominantCoweight n) :
    schurLaurent z (Multiplicative.toAdd lam.val) = CasselmanShalika.laurentSchurEval z lam := by
  let c : ℤ := CasselmanShalika.minEntry lam
  let m : ℕ := (-c).toNat
  have hmc : -(m : ℤ) ≤ c := by have := Int.self_le_toNat (-c); omega
  have hmc_nonneg : ∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i + (m : ℤ) := fun i ↦ by
    have := CasselmanShalika.minEntry_le lam i; omega
  have hshift := CasselmanShalika.laurentSchurEval_eq_of_le z lam (-(m : ℤ)) hmc
  let f : Fin n → ℕ := fun i ↦ (Multiplicative.toAdd lam.val i + (m : ℤ)).toNat
  have hf : Antitone f := fun _ _ hij ↦
    Int.toNat_le_toNat (Int.add_le_add_right (lam.antitone hij) m)
  have hdiag : YoungDiagram.ofRowLensFin f hf =
      (CasselmanShalika.nonnegShift lam (-(m : ℤ)) hmc).toYoungDiagram := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    by_cases hi : i < n
    · let j : Fin n := ⟨i, hi⟩
      rw [show i = (j : ℕ) from rfl, YoungDiagram.rowLen_ofRowLensFin f hf j,
        CasselmanShalika.DominantNonnegWeight.rowLen_toYoungDiagram _ j]
      exact Nat.cast_injective (R := ℤ) (by
        dsimp only [f]
        rw [Int.toNat_of_nonneg (hmc_nonneg j), CasselmanShalika.nonnegShift_val_cast,
          sub_neg_eq_add])
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf (not_lt.mp hi),
        CasselmanShalika.DominantNonnegWeight.rowLen_toYoungDiagram_of_le _ (not_lt.mp hi)]
  rw [schurLaurent_eq_mul_det_zpow z lam.antitone m hmc_nonneg, hshift,
    CasselmanShalika.nonnegSchurEval_def, CasselmanShalika.nonnegSchurPoly_def,
    show YoungDiagram.ofRowLensFin
        (fun i : Fin n ↦ (Multiplicative.toAdd lam.val i + (m : ℤ)).toNat)
        (fun _ _ hij ↦ Int.toNat_le_toNat (Int.add_le_add_right (lam.antitone hij) m)) =
      YoungDiagram.ofRowLensFin f hf from rfl, hdiag]
  congr 1; rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg]

/-- Shifting weights by a constant `k : ℤ` multiplies `schurLaurent` by `∏ i, z i ^ k`. -/
theorem schurLaurent_add_const {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ)
    (lam : Fin n → ℤ) (k : ℤ) :
    schurLaurent z (fun i ↦ lam i + k) =
      (∏ i : Fin n, ((z i ^ k : Rˣ) : R)) * schurLaurent z lam := by
  have hiff : Antitone (fun i ↦ lam i + k) ↔ Antitone lam :=
    ⟨fun h a b hab ↦ by have := h hab; dsimp only at this; omega,
     fun h a b hab ↦ Int.add_le_add_right (h hab) k⟩
  by_cases h : Antitone lam
  · let c : HeckeCosetModule.DominantCoweight n := ⟨Multiplicative.ofAdd lam, h⟩
    have heq : (fun i ↦ lam i + k) =
        Multiplicative.toAdd (CasselmanShalika.shiftDominant c k).val := by
      ext i; simp [c, CasselmanShalika.toAdd_shiftDominant]
    rw [heq, schurLaurent_eq_laurentSchurEval, CasselmanShalika.laurentSchurEval_shift,
      ← schurLaurent_eq_laurentSchurEval z c]; rfl
  · rw [schurLaurent_eq_zero_of_not_antitone z (fun h' ↦ h (hiff.mp h')),
      schurLaurent_eq_zero_of_not_antitone z h, mul_zero]

/-- `csPositiveRootFactor * satakeEval` on `sphericalSchurOp q hu D` agrees with
`csPositiveRootFactor * schurLaurent` on row-length weights. -/
theorem csPositiveRootFactor_mul_satakeEval_sphericalSchurOp {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (z : Fin n → Rˣ)
    {D : YoungDiagram} (hD : D.colLen 0 ≤ n) :
    csPositiveRootFactor q z * satakeEval (q⁻¹) n hu z (sphericalSchurOp q hu D) =
      csPositiveRootFactor q z * schurLaurent z (fun i : Fin n ↦ (D.rowLen i : ℤ)) := by
  rw [satakeEval_sphericalSchurOp, schurLaurent_diag z hD]

/-- Compatibility of `CasselmanShalika.glSatakeChar` on `fundamentalHeckeElem F ϖ r` with
`satakeEval` on `sphericalSchurOp` and `macdonaldSphericalFunction` at `(1^r)`. -/
theorem glSatakeChar_fundamentalHecke_eq_satakeEval {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n r : ℕ} (hr : r ≤ n) {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (z : Fin n → ℂˣ) :
    let qSqrt : ℂˣ := Units.mk0 (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos)))
    let hu : IsUnit (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n) := by
      rw [show qSqrt ^ 2 = Units.mk0 (Nat.card 𝓀[F] : ℂ)
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne') from Units.ext
          (by simp [qSqrt, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)])]
      exact isUnit_iff_ne_zero.mpr (poincarePolyUniv_inv_natCard_residueField_ne_zero F n)
    let col := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)
    CasselmanShalika.glSatakeChar F z (CasselmanShalika.fundamentalHeckeElem F ϖ r) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r))) *
        satakeEval ((qSqrt ^ 2)⁻¹) n hu z (sphericalSchurOp (qSqrt ^ 2) hu col) ∧
      ((QAnalogue.qBinom (Nat.card 𝓀[F]) n r : ℕ) : ℂ) *
          macdonaldSphericalFunction qSqrt hu z col =
        CasselmanShalika.glSatakeChar F z (CasselmanShalika.fundamentalHeckeElem F ϖ r) := by
  intro qSqrt hu col
  have hsort : (TauCeti.Nat.Partition.ones r).parts.sort (· ≥ ·) = List.replicate r 1 :=
    List.eq_replicate_iff.mpr
      ⟨by rw [Multiset.length_sort, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate],
       fun _ ha ↦ ((Multiset.mem_replicate).mp (by
         simpa [TauCeti.Nat.Partition.ones_parts] using (Multiset.mem_sort _).mp ha)).2⟩
  have hget (k : ℕ) : col.rowLen k = (List.replicate r 1).getD k 0 := by
    rw [← YoungDiagram.getD_rowLens,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts (TauCeti.Nat.Partition.ones r), hsort]
  have hcol_row : col.rowLen 0 ≤ 1 := by rw [hget 0]; cases r <;> simp
  have hschur : TauCeti.diagramSchurPoly n ℂ col = MvPolynomial.esymm (Fin n) ℂ r := by
    rw [TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one hcol_row, YoungDiagram.card_ofPartition]
  refine ⟨by rw [CasselmanShalika.satakeChar_fundamentalHecke z hr hϖ,
      satakeEval_sphericalSchurOp, hschur], ?_⟩
  have hdiag : TauCeti.diagGL (fun i : Fin n ↦ ϖ ^ (col.rowLen i : ℤ)) =
      Matrix.GeneralLinearGroup.cartanDiag ϖ (CasselmanShalika.fundamentalCoweight n r).val := by
    rw [diagGL_zpow_eq_cartanDiag]; congr 1
    apply Multiplicative.toAdd.injective; ext i
    rw [toAdd_ofAdd, hget i, CasselmanShalika.toAdd_fundamentalCoweight]
    by_cases hi : (i : ℕ) < r <;> simp [hi]
  have hqbin_pos : 0 < QAnalogue.qBinom (Nat.card 𝓀[F]) n r := by
    rw [← sum_pow_invCount_eq_qBinom]
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hr)
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS.2⟩, pow_pos Nat.card_pos _⟩
  have havg := localFieldSphericalAvg_singleCol_eq_macdonaldSphericalFunction hr hϖ z
  dsimp only at havg
  rw [← havg, localFieldSphericalAvg_eq_glSatakeChar, hdiag,
    card_smulOrbit_fundamentalHecke_eq_qBinom hr hϖ, ← CasselmanShalika.fundamentalHeckeElem_def,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hqbin_pos.ne'), one_mul]

/-- Laurent polynomial version of `csPositiveRootFactor`:
$\Delta_q^+ = \prod_{0 \le i < j < n} (1 - q^{-1} X^{e_i - e_j})$. -/
noncomputable def csPositiveRootLaurent (R : Type*) [CommRing R] {n : ℕ} (q : Rˣ) :
    AddMonoidAlgebra R (Fin n → ℤ) :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (1 - ((q⁻¹ : Rˣ) : R) • single (Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)) (1 : R))

/-- Definitional formula for `csPositiveRootLaurent`. -/
theorem csPositiveRootLaurent_def (R : Type*) [CommRing R] {n : ℕ} (q : Rˣ) :
    csPositiveRootLaurent R q =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - ((q⁻¹ : Rˣ) : R) • single (Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)) (1 : R)) :=
  by rfl

/-- Evaluating `csPositiveRootLaurent R q` at `z : Fin n → Rˣ` yields `csPositiveRootFactor q z`. -/
@[simp, grind =]
theorem laurentEval_csPositiveRootLaurent {R : Type*} [CommRing R] {n : ℕ} (q : Rˣ)
    (z : Fin n → Rˣ) :
    laurentEval z (csPositiveRootLaurent R q) = csPositiveRootFactor q z := by
  rw [csPositiveRootLaurent_def, csPositiveRootFactor_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_prod]; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  simp only [map_sub, map_one, map_smul, smul_eq_mul, laurentEval_single_one, evalWeight_def]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.prod_eq_one fun r hr ↦ by
      have h1 := Finset.mem_erase.mp hr; have h2 := Finset.mem_erase.mp h1.2
      simp [Pi.single_eq_of_ne h2.1, Pi.single_eq_of_ne h1.1],
    mul_one]
  simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, mul_assoc]

private lemma prod_one_sub_smul_single_mul_eq_zero {R ι : Type*} [CommRing R] {n : ℕ}
    (s : Finset ι) (α : ι → Fin n → ℤ) (hα : ∀ p ∈ s, α p ≠ 0) (c : R)
    {x : AddMonoidAlgebra R (Fin n → ℤ)}
    (hx : (∏ p ∈ s, (1 - c • single (α p) (1 : R))) * x = 0) : x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, mul_assoc] at hx
    exact ih (fun q hq ↦ hα q (Finset.mem_insert_of_mem hq))
      (mul_left_cancel_one_sub_smul_single (hα p (Finset.mem_insert_self p s)) c
        (by rw [hx, mul_zero]))

private lemma csPositiveRootLaurent_transposition_split {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (i : Fin (n - 1)) :
    let s := transposition i
    let p₀ : Fin n × Fin n := (strand i, strandSucc i)
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    let f (p : Fin n × Fin n) : AddMonoidAlgebra R (Fin n → ℤ) :=
      1 - ((q⁻¹ : Rˣ) : R) • single (Pi.single p.1 (1 : ℤ) - Pi.single p.2 (1 : ℤ)) (1 : R)
    csPositiveRootLaurent R q =
        (1 - ((q⁻¹ : Rˣ) : R) • single (simpleRoot i) (1 : R)) * ∏ p ∈ S.erase p₀, f p ∧
      permActLaurent R s (csPositiveRootLaurent R q) =
        (1 - ((q⁻¹ : Rˣ) : R) • single (-simpleRoot i) (1 : R)) * ∏ p ∈ S.erase p₀, f p := by
  classical
  intro s p₀ S f
  have hprod_eq : csPositiveRootLaurent R q = ∏ p ∈ S, f p := by
    rw [csPositiveRootLaurent_def, Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [← Finset.prod_filter]; congr 1; ext; simp
  have hp₀ : p₀ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.lt_def.mpr (by rw [val_strand, val_strandSucc]; omega)⟩
  have hsplit : csPositiveRootLaurent R q = f p₀ * ∏ p ∈ S.erase p₀, f p := by
    rw [hprod_eq, ← Finset.mul_prod_erase S f hp₀]
  have hf₀ : f p₀ = 1 - ((q⁻¹ : Rˣ) : R) • single (simpleRoot i) (1 : R) := by
    rw [simpleRoot_def]
  refine ⟨hf₀ ▸ hsplit, ?_⟩
  have hs_idem (a : Fin n) : s (s a) = a := by
    rw [← Equiv.Perm.mul_apply]; simp [s, transposition_mul_self]
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (transposition_mul_self i)
  have hact_f (p : Fin n × Fin n) : permActLaurent R s (f p) = f (s p.1, s p.2) := by
    simp only [f, map_sub, map_one, map_smul, permActLaurent_single]
    congr 3; ext k; rw [permActWeight_apply, hsinv, Pi.sub_apply, Pi.sub_apply]
    simp only [Pi.single_apply, show ∀ a, (s k = a ↔ k = s a) from fun a ↦
      ⟨fun h ↦ h ▸ (hs_idem k).symm, fun h ↦ h ▸ hs_idem a⟩]
  have hmap : ∀ p ∈ S.erase p₀, (s p.1, s p.2) ∈ S.erase p₀ := fun p hp ↦ by
    obtain ⟨hp_ne, hp_f⟩ := Finset.mem_erase.mp hp; have hp_lt := (Finset.mem_filter.mp hp_f).2
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · have h1 : p.1 = strandSucc i := by
        simpa [s, p₀, transposition_eq_swap] using congrArg s (congrArg Prod.fst h)
      have h2 : p.2 = strand i := by
        simpa [s, p₀, transposition_eq_swap] using congrArg s (congrArg Prod.snd h)
      exact absurd (h1 ▸ h2 ▸ hp_lt)
        (not_lt.mpr (Fin.le_def.mpr (by rw [val_strand, val_strandSucc]; omega)))
    · by_contra hge
      obtain ⟨h1, h2⟩ := eq_strand_of_transposition_lt hp_lt
        (lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hp_lt.ne (s.injective heq).symm)
      exact hp_ne (Prod.ext h1 h2)
  have hcompl : (∏ p ∈ S.erase p₀, permActLaurent R s (f p)) = ∏ p ∈ S.erase p₀, f p := by
    simp_rw [hact_f]
    exact Finset.prod_bij (fun p _ ↦ (s p.1, s p.2)) hmap
      (fun _ _ _ _ h ↦ Prod.ext (s.injective (congrArg Prod.fst h))
        (s.injective (congrArg Prod.snd h)))
      (fun p hp ↦ ⟨(s p.1, s p.2), hmap p hp, by ext <;> simp [hs_idem]⟩) (fun _ _ ↦ rfl)
  rw [hsplit, map_mul, map_prod, hcompl, hf₀]; simp [s, map_sub, map_one]

/-- **Casselman–Shalika Demazure–Lusztig equivalence**: over any commutative ring `R`,
$\mathcal{T}_i(\Delta_q^+ f) = -q^{-1} X^{-\alpha_i} \Delta_q^+ f$ iff $s_i(f) = f$. -/
theorem demazureLusztigOp_csPositiveRootLaurent_iff {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (i : Fin (n - 1)) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    demazureLusztigOp (q⁻¹) i (csPositiveRootLaurent R q * f) =
        -((q⁻¹ : Rˣ) : R) • (single (-simpleRoot i) (1 : R) * (csPositiveRootLaurent R q * f)) ↔
      permActLaurent R (transposition i) f = f := by
  let Δ : AddMonoidAlgebra R (Fin n → ℤ) := csPositiveRootLaurent R q
  let t : R := ((q⁻¹ : Rˣ) : R)
  let u : AddMonoidAlgebra R (Fin n → ℤ) := single (simpleRoot i) (1 : R)
  let uinv : AddMonoidAlgebra R (Fin n → ℤ) := single (-simpleRoot i) (1 : R)
  have huinv : u * uinv = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  obtain ⟨hΔ1, hΔ2⟩ := csPositiveRootLaurent_transposition_split (R := R) q i
  have hcross : (1 - t • u) * permActLaurent R (transposition i) Δ = (1 - t • uinv) * Δ := by
    dsimp only [Δ]; rw [hΔ2, hΔ1]; ring
  have hkey : (1 - u) * (demazureLusztigOp (q⁻¹) i (Δ * f) -
      (-(t • (uinv * (Δ * f))))) =
      (1 - t • uinv) * Δ * (permActLaurent R (transposition i) f - f) := by
    have hdl := one_sub_simpleRoot_mul_demazureLusztigOp (R := R) (q⁻¹) i (Δ * f)
    change (1 - u) * demazureLusztigOp (q⁻¹) i (Δ * f) =
      (t - 1) • (Δ * f) + (1 - t • u) * permActLaurent R (transposition i) (Δ * f) at hdl
    conv_rhs at hdl => rw [map_mul, ← mul_assoc, hcross]
    have hrhs1 : (1 - u) * (-(t • (uinv * (Δ * f)))) = -(t • ((uinv - 1) * (Δ * f))) := by
      calc (1 - u) * (-(t • (uinv * (Δ * f))))
          = -(t • (((1 - u) * uinv) * (Δ * f))) := by
            simp only [mul_neg, mul_smul_comm, mul_assoc]
        _ = -(t • ((uinv - 1) * (Δ * f))) := by rw [sub_mul, one_mul, huinv]
    rw [mul_sub, hdl, hrhs1, sub_neg_eq_add]
    simp only [Algebra.smul_def, map_sub, map_one, mul_sub, sub_mul, one_mul]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz : Δ * (1 - t • uinv) * (permActLaurent R (transposition i) f - f) = 0 := by
      rw [mul_comm Δ (1 - t • uinv), ← hkey, h, neg_smul, sub_self, mul_zero]
    rw [mul_assoc] at hz
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    let α : Fin n × Fin n → Fin n → ℤ := fun p ↦ Pi.single p.1 (1 : ℤ) - Pi.single p.2 (1 : ℤ)
    have hΔ_eq : Δ = ∏ p ∈ S, (1 - t • single (α p) (1 : R)) := by
      rw [show Δ = csPositiveRootLaurent R q from rfl, csPositiveRootLaurent_def,
        Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun a _ ↦ by rw [← Finset.prod_filter]; congr 1; ext; simp
    rw [hΔ_eq] at hz
    have hnz : ∀ p ∈ S, α p ≠ 0 := fun p hp h0 ↦ by
      have hc := congrFun h0 p.1
      simp [α, Pi.single_eq_of_ne (Finset.mem_filter.mp hp).2.ne] at hc
    have hz1 := prod_one_sub_smul_single_mul_eq_zero S α hnz t hz
    exact sub_eq_zero.mp (mul_left_cancel_one_sub_smul_single
      (neg_ne_zero.mpr (simpleRoot_ne_zero i)) t (by rw [hz1, mul_zero]))
  · have hz : (1 - (1 : R) • u) *
        (demazureLusztigOp (q⁻¹) i (Δ * f) - -(t • (uinv * (Δ * f)))) = 0 := by
      rw [one_smul, hkey, h, sub_self, mul_zero]
    have heq := sub_eq_zero.mp
      (mul_left_cancel_one_sub_smul_single (simpleRoot_ne_zero i) (1 : R) (by rw [hz, mul_zero]))
    simpa only [neg_smul] using heq

/-- $S_n$-invariance converse via Casselman–Shalika Demazure–Lusztig intertwiner:
if $\mathcal{T}_i(\Delta_q^+ f) = -q^{-1} X^{-\alpha_i} \Delta_q^+ f$ for all simple `i`, then
`laurentEval (permActParam w z) f = laurentEval z f` for all `z` and `w`. -/
theorem csPositiveRootLaurent_demazureLusztig_perm_invariant {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) {f : AddMonoidAlgebra R (Fin n → ℤ)}
    (hf : ∀ i : Fin (n - 1),
      demazureLusztigOp (q⁻¹) i (csPositiveRootLaurent R q * f) =
        -((q⁻¹ : Rˣ) : R) •
          (single (-simpleRoot i) (1 : R) * (csPositiveRootLaurent R q * f)))
    (z : Fin n → Rˣ) (w : Equiv.Perm (Fin n)) :
    laurentEval (permActParam w z) f = laurentEval z f := by
  have hsymm : ∀ i : Fin (n - 1), demazureLusztigOp (q⁻¹) i f = ((q⁻¹ : Rˣ) : R) • f :=
    fun i ↦ (demazureLusztigOp_eq_smul_iff (q⁻¹) i f).mpr
      ((demazureLusztigOp_csPositiveRootLaurent_iff q i f).mp (hf i))
  exact symmetricLaurent_satakeEval_perm_invariant q hsymm z w

/-- Pointwise field intertwiner for `csPositiveRootFactor q z * laurentEval z f`, combining
`demazureLusztigOp_satakeEval_intertwiner` and `csPositiveRootFactor_transposition_relation`. -/
theorem csPositiveRootFactor_demazureLusztig_intertwiner {K : Type*} [Field K] {n : ℕ} (q : Kˣ)
    (i : Fin (n - 1)) {z : Fin n → Kˣ} (hz : evalWeight z (simpleRoot i) ≠ 1)
    (f : AddMonoidAlgebra K (Fin n → ℤ)) :
    laurentEval z (demazureLusztigOp (q⁻¹) i (csPositiveRootLaurent K q * f)) =
      ((1 - ((q⁻¹ : Kˣ) : K) * (z (strandSucc i) : K) * (((z (strand i))⁻¹ : Kˣ) : K)) /
          (1 - evalWeight z (simpleRoot i))) *
        csPositiveRootFactor q z * laurentEval (permActParam (transposition i) z) f +
        ((((q⁻¹ : Kˣ) : K) - 1) / (1 - evalWeight z (simpleRoot i))) *
          csPositiveRootFactor q z * laurentEval z f := by
  rw [demazureLusztigOp_satakeEval_intertwiner q i hz, map_mul, map_mul,
    laurentEval_csPositiveRootLaurent, laurentEval_csPositiveRootLaurent,
    gindikinKarpelevichFactor_def]
  have hrel := csPositiveRootFactor_transposition_relation q z i
  have hden : 1 - evalWeight z (simpleRoot i) ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [evalWeight_simpleRoot] at hden ⊢
  field_simp [hden]
  linear_combination (laurentEval (permActParam (transposition i) z) f) * hrel

/-- Casselman–Shalika Weyl group sum over `Equiv.Perm (Fin n)` with Gindikin–Karpelevich
denominators $1 - (w \cdot z)_j / (w \cdot z)_i$. -/
noncomputable def casselmanShalikaWeylSum {K : Type*} [Field K] {n : ℕ}
    (q : Kˣ) (z : Fin n → Kˣ) (lam : Fin n → ℤ) : K :=
  csPositiveRootFactor q z *
    ∑ w : Equiv.Perm (Fin n), evalWeight (permActParam w z) lam /
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - ((permActParam w z j : Kˣ) : K) * (((permActParam w z i)⁻¹ : Kˣ) : K))

/-- Definitional formula for `casselmanShalikaWeylSum`. -/
theorem casselmanShalikaWeylSum_def {K : Type*} [Field K] {n : ℕ}
    (q : Kˣ) (z : Fin n → Kˣ) (lam : Fin n → ℤ) :
    casselmanShalikaWeylSum q z lam = csPositiveRootFactor q z *
      ∑ w : Equiv.Perm (Fin n), evalWeight (permActParam w z) lam /
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - ((permActParam w z j : Kˣ) : K) * (((permActParam w z i)⁻¹ : Kˣ) : K)) := by rfl

/-- Relates each denominator factor in `casselmanShalikaWeylSum` to `gindikinKarpelevichFactor`. -/
theorem casselmanShalikaWeylSum_gindikinKarpelevich_den {K : Type*} [Field K] {n : ℕ}
    (q : Kˣ) (x : Fin n → Kˣ) {i j : Fin n} (hij : i < j)
    (hx : (x j : K) * (((x i)⁻¹ : Kˣ) : K) ≠ 1) :
    gindikinKarpelevichFactor q (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ)) x *
        (1 - (x j : K) * (((x i)⁻¹ : Kˣ) : K)) =
      1 - ((q⁻¹ : Kˣ) : K) * (x j : K) * (((x i)⁻¹ : Kˣ) : K) := by
  have hev : evalWeight x (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ)) =
      (x j : K) * (((x i)⁻¹ : Kˣ) : K) := by
    have hs : evalWeight x (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ)) =
        ∏ r : Fin n, if r = j then (x j : K) else if r = i then (((x i)⁻¹ : Kˣ) : K) else 1 := by
      rw [evalWeight_def]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hrj : r = j <;> [subst hrj; by_cases hri : r = i <;> [subst hri; skip]] <;>
        simp_all [hij.ne, hij.ne']
    rw [hs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ i⟩)]
    simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne]
    rw [Finset.prod_eq_one (fun r hr ↦ by
      have h1 := Finset.mem_erase.mp hr; have h2 := Finset.mem_erase.mp h1.2
      simp [h1.1, h2.1]), mul_one]
  rw [gindikinKarpelevichFactor_def, hev]; field_simp [sub_ne_zero.mpr hx.symm]

/-- **Weyl-sum Casselman–Shalika identity**: for regular `z` (`∀ i ≠ j, (z i : K) ≠ (z j : K)`)
and dominant `lam`,
`casselmanShalikaWeylSum q z lam = csPositiveRootFactor q z * schurLaurent z lam`. -/
theorem casselmanShalikaWeylSum_eq_csPositiveRootFactor_mul_schurLaurent {K : Type*} [Field K]
    {n : ℕ} (q : Kˣ) {z : Fin n → Kˣ} (hreg : ∀ i j : Fin n, i ≠ j → (z i : K) ≠ (z j : K))
    {lam : Fin n → ℤ} (hlam : Antitone lam) :
    casselmanShalikaWeylSum q z lam = csPositiveRootFactor q z * schurLaurent z lam := by
  have hinj : Function.Injective z := fun i j h ↦ by
    by_contra hne; exact hreg i j hne (congrArg Units.val h)
  let c : HeckeCosetModule.DominantCoweight n := ⟨Multiplicative.ofAdd lam, hlam⟩
  have hws := CasselmanShalika.laurentSchurEval_eq_weylSum hinj c
  rw [← schurLaurent_eq_laurentSchurEval z c] at hws
  dsimp only [c] at hws; rw [toAdd_ofAdd] at hws
  rw [casselmanShalikaWeylSum_def, hws]; congr 1
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Equiv.inv_apply, evalWeight_def, permActParam_apply, inv_inv, div_eq_mul_inv, mul_comm]
  congr 1; simp only [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show Finset.Ioi i = Finset.univ.filter (i < ·) from by ext; simp]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

end CasselmanShalikaFormula

/-! ### 2. Hecke-Algebra Whittaker Eigenfunctions and $\mathrm{GL}_2$ Jacquet Integral -/

section WhittakerEigenfunctions

/-- Genuine Hecke-algebra unramified Whittaker eigenfunction predicate: `W` is an unramified
Whittaker function for `ψ` that is a simultaneous eigenvector for the spherical Hecke operators
`centralInvHeckeElem F ϖ` and `fundamentalHeckeElem F ϖ r` (`r ≤ n`) with eigenvalues given by
the Satake character `CasselmanShalika.glSatakeChar F z`. -/
def IsUnramifiedWhittakerEigenfun (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (ψ : AddChar F ℂˣ) (ϖ : Fˣ) (z : Fin n → ℂˣ)
    (W : GL (Fin n) F → ℂ) : Prop :=
  IsUnramifiedWhittakerFun F n ψ W ∧
    ∀ hK : W ∈ CasselmanShalika.rightKInvariantSubmodule F n,
      CasselmanShalika.heckeAction (CasselmanShalika.centralInvHeckeElem F ϖ) ⟨W, hK⟩ =
        CasselmanShalika.glSatakeChar F z (CasselmanShalika.centralInvHeckeElem F ϖ) • ⟨W, hK⟩ ∧
      ∀ r : ℕ, r ≤ n →
        CasselmanShalika.heckeAction (CasselmanShalika.fundamentalHeckeElem F ϖ r) ⟨W, hK⟩ =
          CasselmanShalika.glSatakeChar F z (CasselmanShalika.fundamentalHeckeElem F ϖ r) •
            ⟨W, hK⟩

/-- Definitional equality for `IsUnramifiedWhittakerEigenfun`. -/
theorem isUnramifiedWhittakerEigenfun_def (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (ψ : AddChar F ℂˣ) (ϖ : Fˣ)
    (z : Fin n → ℂˣ) (W : GL (Fin n) F → ℂ) :
    IsUnramifiedWhittakerEigenfun F n ψ ϖ z W =
      (IsUnramifiedWhittakerFun F n ψ W ∧
        ∀ hK : W ∈ CasselmanShalika.rightKInvariantSubmodule F n,
          CasselmanShalika.heckeAction (CasselmanShalika.centralInvHeckeElem F ϖ) ⟨W, hK⟩ =
            CasselmanShalika.glSatakeChar F z (CasselmanShalika.centralInvHeckeElem F ϖ) •
              ⟨W, hK⟩ ∧
          ∀ r : ℕ, r ≤ n →
            CasselmanShalika.heckeAction (CasselmanShalika.fundamentalHeckeElem F ϖ r) ⟨W, hK⟩ =
              CasselmanShalika.glSatakeChar F z (CasselmanShalika.fundamentalHeckeElem F ϖ r) •
                ⟨W, hK⟩) := by rfl

/-- Characterization of `IsUnramifiedWhittakerEigenfun`. -/
@[simp, grind =]
theorem isUnramifiedWhittakerEigenfun_iff (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (ψ : AddChar F ℂˣ) (ϖ : Fˣ)
    (z : Fin n → ℂˣ) (W : GL (Fin n) F → ℂ) :
    IsUnramifiedWhittakerEigenfun F n ψ ϖ z W ↔
      IsUnramifiedWhittakerFun F n ψ W ∧
        ∀ hK : W ∈ CasselmanShalika.rightKInvariantSubmodule F n,
          CasselmanShalika.heckeAction (CasselmanShalika.centralInvHeckeElem F ϖ) ⟨W, hK⟩ =
            CasselmanShalika.glSatakeChar F z (CasselmanShalika.centralInvHeckeElem F ϖ) •
              ⟨W, hK⟩ ∧
          ∀ r : ℕ, r ≤ n →
            CasselmanShalika.heckeAction (CasselmanShalika.fundamentalHeckeElem F ϖ r) ⟨W, hK⟩ =
              CasselmanShalika.glSatakeChar F z (CasselmanShalika.fundamentalHeckeElem F ϖ r) •
                ⟨W, hK⟩ := Iff.rfl

/-- Dual Pieri recurrence derived from the Hecke-eigenfunction equations of
`IsUnramifiedWhittakerEigenfun`. -/
theorem unramifiedWhittakerEigenfun_dualPieri {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {z : Fin n → ℂˣ} {W : GL (Fin n) F → ℂ} (hW : IsUnramifiedWhittakerEigenfun F n ψ ϖ z W)
    (lam : HeckeCosetModule.DominantCoweight n) {r : ℕ} (hr : r ≤ n) :
    let f (μ : HeckeCosetModule.DominantCoweight n) : ℂ :=
      (((CasselmanShalika.modularHalfChar F n μ.val)⁻¹ : ℂˣ) : ℂ) *
        W (Matrix.GeneralLinearGroup.cartanDiag ϖ μ.val)
    MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) * f lam =
      ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
          (fun S ↦ Antitone (Multiplicative.toAdd
            (CasselmanShalika.addIndicatorCoweight lam.val S)))).attach,
        f ⟨CasselmanShalika.addIndicatorCoweight lam.val S.1, (Finset.mem_filter.mp S.2).2⟩ := by
  intro f
  let sq : ℂ := (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r))
  apply mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr Nat.card_pos)).ne') : sq ≠ 0)
  have hK := hW.1.mem_rightKInvariantSubmodule
  have hrec := congrArg (fun x : CasselmanShalika.rightKInvariantSubmodule F n ↦
      x.1 (Matrix.GeneralLinearGroup.cartanDiag ϖ lam.val)) ((hW.2 hK).2 r hr)
  have hW_sph := isUnramifiedWhittakerFun_iff_isSphericalWhittaker.mp hW.1
  rw [CasselmanShalika.heckeAction_fundamentalHecke_cartanDiag hr hϖ hψ.isUnramifiedAddChar hW_sph
      lam, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    CasselmanShalika.satakeChar_fundamentalHecke z hr hϖ] at hrec
  have hmul := congrArg ((((CasselmanShalika.modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) * ·) hrec
  rw [show (((CasselmanShalika.modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) *
      (sq * MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) *
        W (Matrix.GeneralLinearGroup.cartanDiag ϖ lam.val)) =
      sq * (MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) * f lam) by
    dsimp only [f]; ring] at hmul
  rw [← hmul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hScard : S.1.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
  have hcancel := CasselmanShalika.card_pow_mul_modularHalfChar_indicatorCoweight F S.1
  rw [hScard] at hcancel
  have hmod : (((CasselmanShalika.modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) =
      (CasselmanShalika.modularHalfChar F n (CasselmanShalika.indicatorCoweight S.1) : ℂ) *
        (((CasselmanShalika.modularHalfChar F n
          (CasselmanShalika.addIndicatorCoweight lam.val S.1))⁻¹ : ℂˣ) : ℂ) := by
    rw [CasselmanShalika.addIndicatorCoweight_eq_mul, map_mul, mul_inv, Units.val_mul,
      mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [← hcancel]; dsimp only [f]; rw [hmod]; ring

/-- Central shift equivariance derived from the `centralInvHeckeElem` eigenfunction relation. -/
theorem unramifiedWhittakerEigenfun_central_shift {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) {z : Fin n → ℂˣ}
    {W : GL (Fin n) F → ℂ} (hW : IsUnramifiedWhittakerEigenfun F n ψ ϖ z W)
    (k : ℤ) (g : GL (Fin n) F) :
    W (TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ k) * g) =
      (∏ i : Fin n, ((z i ^ k : ℂˣ) : ℂ)) * W g := by
  have hK := hW.1.mem_rightKInvariantSubmodule
  have hinv_step (x : GL (Fin n) F) :
      W (TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (-1 : ℤ)) * x) =
        (∏ i : Fin n, (((z i)⁻¹ : ℂˣ) : ℂ)) * W x := by
    have hrec := congrArg (fun y : CasselmanShalika.rightKInvariantSubmodule F n ↦ y.1 x)
      (hW.2 hK).1
    rw [CasselmanShalika.heckeAction_centralInvHecke_apply,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      CasselmanShalika.satakeChar_centralInvHecke z hϖ, ← diagGL_zpow_eq_cartanDiag,
      TauCeti.diagGL_const, ← (TauCeti.scalar_mem_center (ϖ ^ (-1 : ℤ))).comm x,
      ← TauCeti.diagGL_const] at hrec
    exact hrec
  have hpos_step (x : GL (Fin n) F) :
      W (TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (1 : ℤ)) * x) = (∏ i : Fin n, (z i : ℂ)) * W x := by
    have hx := hinv_step (TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (1 : ℤ)) * x)
    rw [← mul_assoc, ← map_mul,
      show (fun _ : Fin n ↦ ϖ ^ (-1 : ℤ)) * (fun _ : Fin n ↦ ϖ ^ (1 : ℤ)) = 1 from
        funext fun _ ↦ by simp, map_one, one_mul] at hx
    apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Units.ne_zero _ :
      (∏ i : Fin n, (((z i)⁻¹ : ℂˣ) : ℂ)) ≠ 0)
    rw [← hx, ← mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ ↦ Units.inv_mul (z i), one_mul]
  induction k using Int.induction_on generalizing g with
  | zero => simp
  | succ m ih =>
    have hpow : TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ ((m : ℤ) + 1)) =
        TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (1 : ℤ)) *
          TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (m : ℤ)) := by
      rw [← map_mul]; congr 1; ext i; simp [zpow_add, mul_comm]
    rw [hpow, mul_assoc, hpos_step, ih, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (· * W g) (Finset.prod_congr rfl fun i _ ↦ by
      rw [zpow_add, zpow_one, Units.val_mul, mul_comm])
  | pred m ih =>
    have hpow : TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (-(m : ℤ) - 1)) =
        TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (-1 : ℤ)) *
          TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (-(m : ℤ))) := by
      rw [← map_mul]; congr 1; ext i; simp [sub_eq_add_neg, zpow_add, mul_comm]
    rw [hpow, mul_assoc, hinv_step, ih, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (· * W g) (Finset.prod_congr rfl fun i _ ↦ by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, mul_comm])

/-- **Casselman–Shalika Uniqueness Theorem**: every `W` satisfying `IsUnramifiedWhittakerEigenfun`
is uniquely determined on dominant torus points by `W 1` and `schurLaurent`. -/
theorem unramifiedWhittakerEigenfun_eq_schurLaurent {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {z : Fin n → ℂˣ} {W : GL (Fin n) F → ℂ} (hW : IsUnramifiedWhittakerEigenfun F n ψ ϖ z W)
    {lam : Fin n → ℤ} (hlam : Antitone lam) :
    W (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) =
      (Real.sqrt (JacquetShalika.glBorelModularChar F (fun i : Fin n ↦ ϖ ^ lam i) : ℝ) : ℂ) *
        schurLaurent z lam * W 1 := by
  let f (μ : HeckeCosetModule.DominantCoweight n) : ℂ :=
    (((CasselmanShalika.modularHalfChar F n μ.val)⁻¹ : ℂˣ) : ℂ) *
      W (Matrix.GeneralLinearGroup.cartanDiag ϖ μ.val)
  let g (μ : HeckeCosetModule.DominantCoweight n) : ℂ :=
    f μ + (1 - W 1) * CasselmanShalika.laurentSchurEval z μ
  have hg1 : g ⟨1, fun _ _ _ ↦ le_rfl⟩ = 1 := by
    simp [g, f, Matrix.GeneralLinearGroup.cartanDiag_one, CasselmanShalika.laurentSchurEval_one]
  have hgpieri : ∀ (μ : HeckeCosetModule.DominantCoweight n) (r : ℕ), 1 ≤ r → r ≤ n →
      MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) * g μ =
        ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
            (fun S ↦ Antitone (Multiplicative.toAdd
              (CasselmanShalika.addIndicatorCoweight μ.val S)))).attach,
          g ⟨CasselmanShalika.addIndicatorCoweight μ.val S.1, (Finset.mem_filter.mp S.2).2⟩ :=
    fun μ r _ hr ↦ by
      dsimp only [g]
      rw [mul_add, unramifiedWhittakerEigenfun_dualPieri hψ hϖ hW μ hr, ← mul_assoc,
        mul_comm _ (1 - W 1), mul_assoc, CasselmanShalika.esymm_mul_laurentSchurEval z μ r,
        Finset.mul_sum, ← Finset.sum_add_distrib]
  let c : HeckeCosetModule.DominantCoweight n := ⟨Multiplicative.ofAdd lam, hlam⟩
  have hglam := CasselmanShalika.eq_laurentSchurEval_of_dualPieri z g hg1 hgpieri c
  dsimp only [g] at hglam
  have hflam : f c = W 1 * CasselmanShalika.laurentSchurEval z c := by linear_combination hglam
  have hmul := congrArg ((CasselmanShalika.modularHalfChar F n c.val : ℂ) * ·) hflam
  rw [show (CasselmanShalika.modularHalfChar F n c.val : ℂ) * f c =
      W (Matrix.GeneralLinearGroup.cartanDiag ϖ c.val) by
    dsimp only [f]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]]
    at hmul
  rw [diagGL_zpow_eq_cartanDiag, show Multiplicative.ofAdd lam = c.val from rfl, hmul,
    ← sqrt_glBorelModularChar_diagUnit_zpow_eq_modularHalfChar hϖ,
    ← schurLaurent_eq_laurentSchurEval z c]
  dsimp only [c]; simp only [toAdd_ofAdd]; ring

/-- Global equality of two normalized unramified Whittaker eigenfunctions on all of
`GL (Fin n) F` whenever they agree at `1`. -/
theorem unramifiedWhittakerEigenfun_eq_of_one_eq {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {z : Fin n → ℂˣ} {W₁ W₂ : GL (Fin n) F → ℂ}
    (hW₁ : IsUnramifiedWhittakerEigenfun F n ψ ϖ z W₁)
    (hW₂ : IsUnramifiedWhittakerEigenfun F n ψ ϖ z W₂) (h1 : W₁ 1 = W₂ 1) :
    W₁ = W₂ := by
  ext g
  obtain ⟨u, μ, k, hk, rfl⟩ := CasselmanShalika.exists_iwasawa_unipotent_cartanDiag F hϖ g
  let u' : AutomorphicForm.maxUnipotentSubgroup F n :=
    ⟨u.1, by rw [CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]; exact u.2⟩
  have hw1 := (isUnramifiedWhittakerFun_iff F n ψ W₁).mp hW₁.1
  have hw2 := (isUnramifiedWhittakerFun_iff F n ψ W₂).mp hW₂.1
  rw [hw1.2 _ k hk, hw2.2 _ k hk, hw1.1 u', hw2.1 u']
  congr 1
  rw [← show TauCeti.diagGL (fun i ↦ ϖ ^ Multiplicative.toAdd μ i) =
      Matrix.GeneralLinearGroup.cartanDiag ϖ μ from
    diagGL_zpow_eq_cartanDiag ϖ (Multiplicative.toAdd μ)]
  by_cases hdom : Antitone (Multiplicative.toAdd μ)
  · rw [unramifiedWhittakerEigenfun_eq_schurLaurent hψ hϖ hW₁ hdom,
      unramifiedWhittakerEigenfun_eq_schurLaurent hψ hϖ hW₂ hdom, h1]
  · rw [unramifiedWhittaker_eq_zero_of_not_antitone hψ hϖ hW₁.1 hdom,
      unramifiedWhittaker_eq_zero_of_not_antitone hψ hϖ hW₂.1 hdom]

/-- Every Whittaker matrix coefficient `CasselmanShalika.whittakerOfFunctional Λ` for a
`ψ`-Whittaker functional `Λ` on `I(χ_z)` satisfies `IsUnramifiedWhittakerEigenfun`. -/
theorem whittakerOfFunctional_isUnramifiedWhittakerEigenfun {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (ϖ : Fˣ) {z : Fin n → ℂˣ}
    {Λ : CasselmanShalika.unramifiedPrincipalSeriesSubmodule F n z →ₗ[ℂ] ℂ}
    (hΛ : CasselmanShalika.IsWhittakerFunctional ((Units.coeHom ℂ).compAddChar ψ) z Λ) :
    IsUnramifiedWhittakerEigenfun F n ψ ϖ z (CasselmanShalika.whittakerOfFunctional Λ) := by
  refine ⟨isUnramifiedWhittakerFun_iff_isSphericalWhittaker.mpr
    (CasselmanShalika.isSphericalWhittaker_whittakerOfFunctional hΛ), fun hK ↦ ⟨?_, fun r _ ↦ ?_⟩⟩
  · simpa using CasselmanShalika.heckeAction_whittakerOfFunctional Λ
      (CasselmanShalika.centralInvHeckeElem F ϖ)
  · simpa using CasselmanShalika.heckeAction_whittakerOfFunctional Λ
      (CasselmanShalika.fundamentalHeckeElem F ϖ r)

/-- **Existence and uniqueness** of the unramified Whittaker eigenfunction normalized by
`W 1 = csPositiveRootFactor q z`, proved via `CasselmanShalika.unramifiedWhittaker`. -/
theorem existsUnique_unramifiedWhittakerEigenfun {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    (z : Fin n → ℂˣ) :
    let q : ℂˣ := Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    ∃! W : GL (Fin n) F → ℂ, IsUnramifiedWhittakerEigenfun F n ψ ϖ z W ∧
      W 1 = csPositiveRootFactor q z := by
  intro q
  let c : ℂ := csPositiveRootFactor q z
  let ψC : AddChar F ℂ := (Units.coeHom ℂ).compAddChar ψ
  have hψC : CasselmanShalika.IsUnramifiedAddChar F ψC := hψ.isUnramifiedAddChar
  have hψC_int : ∀ x ∈ 𝒪[F], ψC x = 1 :=
    (CasselmanShalika.isUnramifiedAddChar_iff.mp hψC).1
  let W₀ : CasselmanShalika.rightKInvariantSubmodule F n :=
    c • ⟨CasselmanShalika.unramifiedWhittaker F ϖ ψC z,
      CasselmanShalika.unramifiedWhittaker_mem_rightKInvariant hϖ hψC z⟩
  have hW₀_fun : IsUnramifiedWhittakerFun F n ψ W₀.1 := by
    have hs := (CasselmanShalika.isSphericalWhittaker_iff.mp
      (CasselmanShalika.isSphericalWhittaker_unramifiedWhittaker hϖ hψC_int z))
    rw [isUnramifiedWhittakerFun_iff_isSphericalWhittaker,
      CasselmanShalika.isSphericalWhittaker_iff]
    refine ⟨fun u g ↦ ?_, fun g k hk ↦ ?_⟩
    · change c * CasselmanShalika.unramifiedWhittaker F ϖ ψC z ((u : GL (Fin n) F) * g) =
        CasselmanShalika.genericUnipotentChar n ψC u *
          (c * CasselmanShalika.unramifiedWhittaker F ϖ ψC z g)
      rw [hs.1 u g]; ring
    · change c * CasselmanShalika.unramifiedWhittaker F ϖ ψC z (g * k) =
        c * CasselmanShalika.unramifiedWhittaker F ϖ ψC z g
      rw [hs.2 g k hk]
  have hW₀_eig : IsUnramifiedWhittakerEigenfun F n ψ ϖ z W₀.1 := by
    refine ⟨hW₀_fun, fun hK ↦ ?_⟩
    rw [show (⟨W₀.1, hK⟩ : CasselmanShalika.rightKInvariantSubmodule F n) = W₀ from
      Subtype.ext rfl]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · change CasselmanShalika.heckeAction (CasselmanShalika.centralInvHeckeElem F ϖ) (c • _) = _
      rw [map_smul, CasselmanShalika.heckeAction_centralInvHecke_unramifiedWhittaker hϖ hψC z,
        smul_comm]
    · change CasselmanShalika.heckeAction (CasselmanShalika.fundamentalHeckeElem F ϖ r) (c • _) = _
      rw [map_smul, CasselmanShalika.heckeAction_fundamentalHecke_unramifiedWhittaker hr hϖ hψC z,
        smul_comm]
  have hW₀_one : W₀.1 1 = c := by
    change c * CasselmanShalika.unramifiedWhittaker F ϖ ψC z 1 = c
    rw [CasselmanShalika.unramifiedWhittaker_one hϖ hψC_int z, mul_one]
  refine ⟨W₀.1, ⟨hW₀_eig, hW₀_one⟩, fun W ⟨hW, hW1⟩ ↦ ?_⟩
  exact unramifiedWhittakerEigenfun_eq_of_one_eq hψ hϖ hW hW₀_eig (hW1.trans hW₀_one.symm)

/-- Canonical **Casselman–Shalika unramified Whittaker function** $W_z$ on $\mathrm{GL}_n(F)$,
characterized uniquely as the Hecke eigenfunction satisfying `IsUnramifiedWhittakerEigenfun` and
normalized by $W_z(I_n) = \Delta_q^+(z)$. -/
noncomputable def casselmanShalikaWhittaker (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (ψ : AddChar F ℂˣ) (ϖ : Fˣ)
    (z : Fin n → ℂˣ) (g : GL (Fin n) F) : ℂ :=
  @dite _ (IsConductorOneAddChar F ψ ∧ TauCeti.IsUniformizer (K := F) ϖ)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_unramifiedWhittakerEigenfun h.1 h.2 z).exists g)
    (fun _ ↦ 0)

/-- Definitional formula for `casselmanShalikaWhittaker`. -/
theorem casselmanShalikaWhittaker_def (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (ψ : AddChar F ℂˣ) (ϖ : Fˣ)
    (z : Fin n → ℂˣ) (g : GL (Fin n) F) :
    casselmanShalikaWhittaker F n ψ ϖ z g =
      @dite _ (IsConductorOneAddChar F ψ ∧ TauCeti.IsUniformizer (K := F) ϖ)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_unramifiedWhittakerEigenfun h.1 h.2 z).exists g)
        (fun _ ↦ 0) := by rfl

/-- `casselmanShalikaWhittaker` satisfies `IsUnramifiedWhittakerEigenfun`. -/
theorem casselmanShalikaWhittaker_isUnramifiedWhittakerEigenfun {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {ψ : AddChar F ℂˣ} (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (z : Fin n → ℂˣ) :
    IsUnramifiedWhittakerEigenfun F n ψ ϖ z (casselmanShalikaWhittaker F n ψ ϖ z) := by
  classical
  have hfun : casselmanShalikaWhittaker F n ψ ϖ z =
      Classical.choose (existsUnique_unramifiedWhittakerEigenfun hψ hϖ z).exists := by
    ext g; rw [casselmanShalikaWhittaker_def, dite_eq_left_of_eq_true (eq_true ⟨hψ, hϖ⟩)]
  rw [hfun]
  exact (Classical.choose_spec (existsUnique_unramifiedWhittakerEigenfun hψ hϖ z).exists).1

/-- Value of `casselmanShalikaWhittaker` at the identity $I_n$. -/
theorem casselmanShalikaWhittaker_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    (z : Fin n → ℂˣ) :
    casselmanShalikaWhittaker F n ψ ϖ z 1 =
      csPositiveRootFactor
        (Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) z := by
  classical
  rw [casselmanShalikaWhittaker_def, dite_eq_left_of_eq_true (eq_true ⟨hψ, hϖ⟩)]
  exact (Classical.choose_spec (existsUnique_unramifiedWhittakerEigenfun hψ hϖ z).exists).2

/-- Evaluation of `casselmanShalikaWhittaker` on $u \cdot \mathrm{diag}(\varpi^\lambda) \cdot k$
for dominant `lam`. -/
theorem casselmanShalikaWhittaker_apply_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    (z : Fin n → ℂˣ) (u : AutomorphicForm.maxUnipotentSubgroup F n) {lam : Fin n → ℤ}
    (hlam : Antitone lam) {k : GL (Fin n) F}
    (hk : k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) :
    casselmanShalikaWhittaker F n ψ ϖ z (u.1 * TauCeti.diagGL (fun i ↦ ϖ ^ lam i) * k) =
      ((AutomorphicForm.genericUnipotentChar n ψ u : ℂˣ) : ℂ) *
        (Real.sqrt (JacquetShalika.glBorelModularChar F (fun i ↦ ϖ ^ lam i) : ℝ) : ℂ) *
        csPositiveRootFactor
          (Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) z *
        schurLaurent z lam := by
  have heig := casselmanShalikaWhittaker_isUnramifiedWhittakerEigenfun hψ hϖ z
  have hfun := (isUnramifiedWhittakerFun_iff F n ψ _).mp heig.1
  rw [hfun.2 _ k hk, hfun.1 u,
    unramifiedWhittakerEigenfun_eq_schurLaurent hψ hϖ heig hlam,
    casselmanShalikaWhittaker_one n hψ hϖ z]; ring

/-- Evaluation of `casselmanShalikaWhittaker` on dominant torus points. -/
theorem casselmanShalikaWhittaker_diag {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    (z : Fin n → ℂˣ) {lam : Fin n → ℤ} (hlam : Antitone lam) :
    casselmanShalikaWhittaker F n ψ ϖ z (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) =
      (Real.sqrt (JacquetShalika.glBorelModularChar F (fun i ↦ ϖ ^ lam i) : ℝ) : ℂ) *
        csPositiveRootFactor
          (Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) z *
        schurLaurent z lam := by
  simpa using casselmanShalikaWhittaker_apply_mul hψ hϖ z 1 hlam (one_mem _)

/-- `casselmanShalikaWhittaker` vanishes on non-dominant torus points. -/
theorem casselmanShalikaWhittaker_diag_not_antitone {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (z : Fin n → ℂˣ)
    {lam : Fin n → ℤ} (hlam : ¬ Antitone lam) :
    casselmanShalikaWhittaker F n ψ ϖ z (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) = 0 := by
  classical
  by_cases hψ : IsConductorOneAddChar F ψ
  · exact unramifiedWhittaker_eq_zero_of_not_antitone hψ hϖ
      (casselmanShalikaWhittaker_isUnramifiedWhittakerEigenfun hψ hϖ z).1 hlam
  · rw [casselmanShalikaWhittaker_def,
      dite_eq_right_of_eq_false (eq_false fun h ↦ hψ h.1)]

/-- Identification of `casselmanShalikaWhittaker` for $\mathrm{GL}_2(F)$ with the genuine
analytic Jacquet integral `CasselmanShalika.whittakerOfFunctional (jacquetFunctional ...)`. -/
theorem casselmanShalikaWhittaker_gl2_eq_jacquet {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    (z : Fin 2 → ℂˣ) (g : GL (Fin 2) F) :
    casselmanShalikaWhittaker F 2 ψ ϖ z g =
      CasselmanShalika.whittakerOfFunctional
        (CasselmanShalika.jacquetFunctional F ϖ ((Units.coeHom ℂ).compAddChar ψ) z) g := by
  let q : ℂˣ := Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let Λ := CasselmanShalika.jacquetFunctional F ϖ ((Units.coeHom ℂ).compAddChar ψ) z
  let WJ := CasselmanShalika.whittakerOfFunctional Λ
  have hΛ : CasselmanShalika.IsWhittakerFunctional ((Units.coeHom ℂ).compAddChar ψ) z Λ :=
    CasselmanShalika.isWhittakerFunctional_jacquetFunctional hϖ hψ.isUnramifiedAddChar z
  have hWJ_eig := whittakerOfFunctional_isUnramifiedWhittakerEigenfun ϖ hΛ
  have hWJ_one : WJ 1 = csPositiveRootFactor q z := by
    rw [show WJ 1 = Λ (CasselmanShalika.sphericalVector F 2 z) by
      simp [WJ, CasselmanShalika.whittakerOfFunctional_apply],
      CasselmanShalika.jacquetFunctional_sphericalVector hϖ hψ.isUnramifiedAddChar z,
      csPositiveRootFactor_def, Fin.prod_univ_two,
      show Finset.Ioi (0 : Fin 2) = {1} from by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ from by decide]
    simp [q, mul_assoc]
  exact congrFun ((existsUnique_unramifiedWhittakerEigenfun hψ hϖ z).unique
    ⟨casselmanShalikaWhittaker_isUnramifiedWhittakerEigenfun hψ hϖ z,
      casselmanShalikaWhittaker_one 2 hψ hϖ z⟩
    ⟨hWJ_eig, hWJ_one⟩) g

/-- **Casselman–Shalika Unramified Whittaker–Satake Formula for $\mathrm{GL}_n(F)$**:
combines existence and uniqueness of the Hecke eigenfunction, non-dominant vanishing,
Schur evaluation, regular Weyl-sum identity, $\mathrm{GL}_2$ Jacquet-integral equality, and
non-vacuity. -/
theorem casselmanShalika_glnWhittaker_schurFormula {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    (z : Fin n → ℂˣ) :
    let q : ℂˣ := Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (IsUnramifiedWhittakerEigenfun F n ψ ϖ z (casselmanShalikaWhittaker F n ψ ϖ z) ∧
      ∃! W : GL (Fin n) F → ℂ, IsUnramifiedWhittakerEigenfun F n ψ ϖ z W ∧
        W 1 = csPositiveRootFactor q z) ∧
      (∀ (W : GL (Fin n) F → ℂ), IsUnramifiedWhittakerFun F n ψ W →
        ∀ lam : Fin n → ℤ, ¬ Antitone lam →
          W (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) = 0) ∧
      (∀ (W : GL (Fin n) F → ℂ), IsUnramifiedWhittakerEigenfun F n ψ ϖ z W →
        ∀ lam : Fin n → ℤ, Antitone lam →
          W (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) =
            (Real.sqrt (JacquetShalika.glBorelModularChar F (fun i ↦ ϖ ^ lam i) : ℝ) : ℂ) *
              schurLaurent z lam * W 1) ∧
      (∀ lam : Fin n → ℤ, Antitone lam →
        casselmanShalikaWhittaker F n ψ ϖ z (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) =
          (Real.sqrt (JacquetShalika.glBorelModularChar F (fun i ↦ ϖ ^ lam i) : ℝ) : ℂ) *
            csPositiveRootFactor q z * schurLaurent z lam) ∧
      (∀ lam : Fin n → ℤ, ¬ Antitone lam →
        casselmanShalikaWhittaker F n ψ ϖ z (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) = 0) ∧
      ((∀ i j : Fin n, i ≠ j → (z i : ℂ) ≠ (z j : ℂ)) →
        ∀ lam : Fin n → ℤ, Antitone lam →
          casselmanShalikaWhittaker F n ψ ϖ z (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) =
            (Real.sqrt (JacquetShalika.glBorelModularChar F (fun i ↦ ϖ ^ lam i) : ℝ) : ℂ) *
              casselmanShalikaWeylSum q z lam) ∧
      (∀ (z₂ : Fin 2 → ℂˣ) (g : GL (Fin 2) F),
        casselmanShalikaWhittaker F 2 ψ ϖ z₂ g = CasselmanShalika.whittakerOfFunctional
          (CasselmanShalika.jacquetFunctional F ϖ ((Units.coeHom ℂ).compAddChar ψ) z₂) g) ∧
      (IsUnramifiedWhittakerFun F n ψ (unipotentCompactWhittaker F n ψ) ∧
        unipotentCompactWhittaker F n ψ 1 = 1) := by
  intro q
  refine ⟨⟨casselmanShalikaWhittaker_isUnramifiedWhittakerEigenfun hψ hϖ z,
      existsUnique_unramifiedWhittakerEigenfun hψ hϖ z⟩,
    fun _ hW _ hlam ↦ unramifiedWhittaker_eq_zero_of_not_antitone hψ hϖ hW hlam,
    fun _ hW _ hlam ↦ unramifiedWhittakerEigenfun_eq_schurLaurent hψ hϖ hW hlam,
    fun _ hlam ↦ casselmanShalikaWhittaker_diag hψ hϖ z hlam,
    fun _ hlam ↦ casselmanShalikaWhittaker_diag_not_antitone hϖ z hlam,
    fun hreg _ hlam ↦ by
      rw [casselmanShalikaWhittaker_diag hψ hϖ z hlam,
        casselmanShalikaWeylSum_eq_csPositiveRootFactor_mul_schurLaurent q hreg hlam, mul_assoc],
    fun z₂ g ↦ casselmanShalikaWhittaker_gl2_eq_jacquet hψ hϖ z₂ g,
    ⟨unipotentCompactWhittaker_isUnramifiedWhittakerFun hψ, unipotentCompactWhittaker_one n hψ⟩⟩

end WhittakerEigenfunctions

/-! ### 3. $\mathrm{GL}_2$ Chebyshev Specialization and $p$-adic Witness over $\mathbb{Q}_p$ -/

section GL2ChebyshevWitness

private def twoRowDiag (k : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![k, 0] (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)

private lemma diagramSchurPoly_two_row_mul (m : ℕ) :
    TauCeti.diagramSchurPoly 2 ℤ (twoRowDiag m) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) - MvPolynomial.X 1) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (m + 1) - MvPolynomial.X 1 ^ (m + 1) := by
  have h0 : (twoRowDiag m).rowLen 0 = m := (YoungDiagram.rowLen_ofRowLensFin _ _ 0).trans rfl
  have h1 : (twoRowDiag m).rowLen 1 = 0 := (YoungDiagram.rowLen_ofRowLensFin _ _ 1).trans rfl
  have ha : TauCeti.alternant (Fin 2) ℤ (fun j : Fin 2 ↦ (twoRowDiag m).betaNumber 2 j) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (m + 1) - MvPolynomial.X 1 ^ (m + 1) := by
    rw [TauCeti.alternant_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, YoungDiagram.betaNumber_def, Fin.val_zero, Fin.val_one, h0, h1]
    ring
  have hs : TauCeti.alternant (Fin 2) ℤ (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ)) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) - MvPolynomial.X 1 := by
    rw [TauCeti.alternant_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]; norm_num
  have hm := TauCeti.diagramSchurPoly_mul_alternant 2 (twoRowDiag m) (R := ℤ)
    (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
  rwa [ha, hs] at hm

private lemma x0_sub_x1_ne_zero :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h ↦ by
  have he := congrArg (MvPolynomial.eval ![1, 0]) h; simp at he

private lemma diagramSchurPoly_two_row_recurrence (k : ℕ) :
    TauCeti.diagramSchurPoly 2 ℤ (twoRowDiag (k + 2)) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * TauCeti.diagramSchurPoly 2 ℤ (twoRowDiag (k + 1)) -
        (MvPolynomial.X 0 * MvPolynomial.X 1) * TauCeti.diagramSchurPoly 2 ℤ (twoRowDiag k) := by
  refine mul_right_cancel₀ x0_sub_x1_ne_zero ?_
  rw [diagramSchurPoly_two_row_mul (k + 2), sub_mul, mul_assoc,
    diagramSchurPoly_two_row_mul (k + 1), mul_assoc, diagramSchurPoly_two_row_mul k]; ring

/-- Over any commutative ring `R`, `diagramSchurPoly 2 R` on row `(k, 0)` evaluated at `![z₀, z₁]`
with `z₀ * z₁ = 1` equals `(Polynomial.Chebyshev.S R k).eval (z₀ + z₁)`. -/
theorem diagramSchurPoly_two_row_eval_chebyshevS {R : Type*} [CommRing R] {z₀ z₁ : R}
    (hprod : z₀ * z₁ = 1) (k : ℕ) (hanti : Antitone (![k, 0] : Fin 2 → ℕ)) :
    MvPolynomial.eval ![z₀, z₁]
        (TauCeti.diagramSchurPoly 2 R (YoungDiagram.ofRowLensFin ![k, 0] hanti)) =
      (Polynomial.Chebyshev.S R k).eval (z₀ + z₁) := by
  have heq_diag (m : ℕ) (hm : Antitone (![m, 0] : Fin 2 → ℕ)) :
      YoungDiagram.ofRowLensFin ![m, 0] hm = twoRowDiag m := rfl
  rw [heq_diag]; clear hanti
  induction k using Nat.twoStepInduction with
  | zero =>
    have h0 : twoRowDiag 0 = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
      by_cases hi : i < 2
      · lift i to Fin 2 using hi
        have hrow : (twoRowDiag 0).rowLen i = (![0, 0] : Fin 2 → ℕ) i :=
          YoungDiagram.rowLen_ofRowLensFin _ _ i
        fin_cases i <;> simp [hrow]
      · rw [YoungDiagram.rowLen_bot]
        exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi))
    simp [h0, TauCeti.diagramSchurPoly_bot, Polynomial.Chebyshev.S_zero]
  | one =>
    have h1 : TauCeti.diagramSchurPoly 2 ℤ (twoRowDiag 1) =
        MvPolynomial.X 0 + MvPolynomial.X 1 :=
      mul_right_cancel₀ x0_sub_x1_ne_zero ((diagramSchurPoly_two_row_mul 1).trans (by ring))
    have hmap := congrArg (MvPolynomial.eval ![z₀, z₁])
      (congrArg (MvPolynomial.map (Int.castRingHom R)) h1)
    rw [TauCeti.map_diagramSchurPoly] at hmap; simpa [Polynomial.Chebyshev.S_one] using hmap
  | more m ih0 ih1 =>
    have hrec := congrArg (MvPolynomial.eval ![z₀, z₁])
      (congrArg (MvPolynomial.map (Int.castRingHom R)) (diagramSchurPoly_two_row_recurrence m))
    rw [TauCeti.map_diagramSchurPoly, map_sub, map_mul, map_mul, map_add, map_mul,
      TauCeti.map_diagramSchurPoly, TauCeti.map_diagramSchurPoly] at hrec
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_add,
      MvPolynomial.map_X, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hprod,
      one_mul] at hrec
    rw [hrec, ih0, ih1]
    simp [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega, Polynomial.Chebyshev.S_add_two]

/-- Over any commutative ring `R` with `2 * x = z₀ + z₁` and `z₀ * z₁ = 1`, `diagramSchurPoly 2 R`
on `(k, 0)` evaluated at `![z₀, z₁]` equals `(Polynomial.Chebyshev.U R k).eval x`. -/
theorem diagramSchurPoly_two_row_eval_chebyshevU {R : Type*} [CommRing R] {z₀ z₁ x : R}
    (hprod : z₀ * z₁ = 1) (hsum : 2 * x = z₀ + z₁) (k : ℕ)
    (hanti : Antitone (![k, 0] : Fin 2 → ℕ)) :
    MvPolynomial.eval ![z₀, z₁]
        (TauCeti.diagramSchurPoly 2 R (YoungDiagram.ofRowLensFin ![k, 0] hanti)) =
      (Polynomial.Chebyshev.U R k).eval x := by
  rw [diagramSchurPoly_two_row_eval_chebyshevS hprod k hanti,
    ← Polynomial.Chebyshev.S_comp_two_mul_X, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, hsum]

private noncomputable def padicScaleExp {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) : ℕ :=
  (-x.valuation).toNat

private lemma padic_norm_scale_le_one {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (k : ℕ)
    (hk : -x.valuation ≤ (k : ℤ)) : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [norm_mul, show ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-(k : ℤ)) by simp,
      Padic.norm_eq_zpow_neg_valuation hx, ← zpow_add₀ hp0]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)

private noncomputable def padicExpArg {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) : ℝ :=
  (((Padic.lift ((p : ℚ_[p]) ^ padicScaleExp x * x)
      (padic_norm_scale_le_one x (padicScaleExp x) (by simp [padicScaleExp]))).appr
    (padicScaleExp x) : ℝ) / (p : ℝ) ^ padicScaleExp x)

private lemma padic_appr_norm_sub_le {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) (k : ℕ) :
    ‖u - (u.appr k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k u)
  rw [hr, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one r)

private lemma padic_appr_sub_div_mem_int {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (k : ℕ)
    (u : ℤ_[p]) (hu : (u : ℚ_[p]) = (p : ℚ_[p]) ^ k * x) :
    ∃ d : ℤ, (u.appr k : ℝ) / (p : ℝ) ^ k - padicExpArg x = (d : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let m := padicScaleExp x; let N := max k m
  let v : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ m * x)
    (padic_norm_scale_le_one x m (by simp [padicScaleExp, m]))
  have huv : (p : ℤ_[p]) ^ (N - k) * u = (p : ℤ_[p]) ^ (N - m) * v := by
    apply PadicInt.ext; simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, hu, v,
      PadicInt.coe_lift, ← mul_assoc, ← pow_add, show N - k + k = N by omega,
      show N - m + m = N by omega]
  let a : ℤ := (p ^ (N - k) * u.appr k : ℕ); let b : ℤ := (p ^ (N - m) * v.appr m : ℕ)
  have hnorm : ‖((a - b : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    rw [← PadicInt.norm_intCast_eq_padic_norm, show ((a - b : ℤ) : ℤ_[p]) =
      (p : ℤ_[p]) ^ (N - m) * (v - (v.appr m : ℤ_[p])) +
        -((p : ℤ_[p]) ^ (N - k) * (u - (u.appr k : ℤ_[p]))) by
          simp only [a, b]; push_cast; rw [mul_sub, mul_sub, huv]; ring]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, PadicInt.norm_p_pow]
      refine (mul_le_mul_of_nonneg_left (padic_appr_norm_sub_le v m) (by positivity)).trans ?_
      rw [← zpow_add₀ hp0]; exact le_of_eq (congrArg _ (by omega))
    · rw [norm_neg, norm_mul, PadicInt.norm_p_pow]
      refine (mul_le_mul_of_nonneg_left (padic_appr_norm_sub_le u k) (by positivity)).trans ?_
      rw [← zpow_add₀ hp0]; exact le_of_eq (congrArg _ (by omega))
  obtain ⟨d, hd⟩ := (Padic.norm_int_le_pow_iff_dvd (a - b) N).mp hnorm
  refine ⟨d, ?_⟩
  have hdR : ((a : ℝ) - (b : ℝ)) = (p : ℝ) ^ N * (d : ℝ) := by exact_mod_cast hd
  have hpow (r u₀ : ℕ) (hr : r ≤ N) :
      (u₀ : ℝ) / (p : ℝ) ^ r = ((p ^ (N - r) * u₀ : ℕ) : ℝ) / (p : ℝ) ^ N := by
    push_cast
    rw [← show (p : ℝ) ^ (N - r) * (p : ℝ) ^ r = (p : ℝ) ^ N by
      rw [← pow_add, Nat.sub_add_cancel hr]]
    field_simp [hp0]
  have h1 : (u.appr k : ℝ) / (p : ℝ) ^ k = (a : ℝ) / (p : ℝ) ^ N := by
    simpa [a] using hpow k (u.appr k) (le_max_left k m)
  have h2 : padicExpArg x = (b : ℝ) / (p : ℝ) ^ N := by
    simpa [b, padicExpArg, m, v] using hpow m (v.appr m) (le_max_right k m)
  rw [h1, h2, ← sub_div, hdR]; field_simp [hp0]

private lemma padicExpArg_zero {p : ℕ} [Fact p.Prime] : padicExpArg (0 : ℚ_[p]) = 0 := by
  let v := Padic.lift ((p : ℚ_[p]) ^ padicScaleExp (0 : ℚ_[p]) * 0)
    (padic_norm_scale_le_one 0 (padicScaleExp 0) (by simp [padicScaleExp]))
  have hz : v.appr (padicScaleExp (0 : ℚ_[p])) = 0 :=
    Nat.lt_one_iff.mp (lt_of_lt_of_eq (PadicInt.appr_lt v _) (by simp [padicScaleExp]))
  dsimp only [padicExpArg]; change (v.appr _ : ℝ) / _ = 0; rw [hz]; simp

private lemma padicExpArg_add_sub {p : ℕ} [Fact p.Prime] (x y : ℚ_[p]) :
    ∃ m : ℤ, padicExpArg (x + y) - (padicExpArg x + padicExpArg y) = (m : ℝ) := by
  let N := max (padicScaleExp x) (max (padicScaleExp y) (padicScaleExp (x + y)))
  have hxN : -x.valuation ≤ (N : ℤ) :=
    (Int.self_le_toNat _).trans (Int.ofNat_le.mpr (le_max_left _ _))
  have hyN : -y.valuation ≤ (N : ℤ) :=
    (Int.self_le_toNat _).trans (Int.ofNat_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
  let ux := Padic.lift ((p : ℚ_[p]) ^ N * x) (padic_norm_scale_le_one x N hxN)
  let uy := Padic.lift ((p : ℚ_[p]) ^ N * y) (padic_norm_scale_le_one y N hyN)
  let d : ℤ := ((ux + uy).appr N : ℤ) - ((ux.appr N : ℤ) + (uy.appr N : ℤ))
  have hnorm : ‖(d : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    rw [← PadicInt.norm_intCast_eq_padic_norm, show (d : ℤ_[p]) = (ux - (ux.appr N : ℤ_[p])) +
      ((uy - (uy.appr N : ℤ_[p])) + (((ux + uy).appr N : ℤ_[p]) - (ux + uy))) by
        simp only [d]; push_cast; ring]
    refine (PadicInt.nonarchimedean _ _).trans (max_le (padic_appr_norm_sub_le ux N) ?_)
    refine (PadicInt.nonarchimedean _ _).trans (max_le (padic_appr_norm_sub_le uy N) ?_)
    rw [norm_sub_rev]; exact padic_appr_norm_sub_le (ux + uy) N
  obtain ⟨d0, hd0⟩ := (Padic.norm_int_le_pow_iff_dvd d N).mp hnorm
  obtain ⟨dx, hdx⟩ := padic_appr_sub_div_mem_int x N ux (by simp [ux, PadicInt.coe_lift])
  obtain ⟨dy, hdy⟩ := padic_appr_sub_div_mem_int y N uy (by simp [uy, PadicInt.coe_lift])
  obtain ⟨dxy, hdxy⟩ := padic_appr_sub_div_mem_int (x + y) N (ux + uy)
    (by simp [ux, uy, PadicInt.coe_lift, mul_add])
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hd0R : ((ux + uy).appr N : ℝ) / (p : ℝ) ^ N -
      ((ux.appr N : ℝ) / (p : ℝ) ^ N + (uy.appr N : ℝ) / (p : ℝ) ^ N) = (d0 : ℝ) := by
    have h : (d : ℝ) = (p : ℝ) ^ N * (d0 : ℝ) := by exact_mod_cast hd0
    simp only [d, Int.cast_sub, Int.cast_add, Int.cast_natCast] at h
    rw [← add_div, ← sub_div, h]; field_simp [hp0]
  refine ⟨d0 - dxy + dx + dy, ?_⟩; push_cast; linarith

/-- Explicit conductor-1 additive character $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$
constructed via $p$-adic truncated approximations `PadicInt.appr`. -/
noncomputable def padicConductorOneAddChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂˣ where
  toFun x := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * padicExpArg x))
    (Complex.exp_ne_zero _)
  map_zero_eq_one' := by apply Units.ext; simp [padicExpArg_zero]
  map_add_eq_mul' x y := by
    apply Units.ext; simp only [Units.val_mul, Units.val_mk0, ← Complex.exp_add]
    obtain ⟨m, hm⟩ := padicExpArg_add_sub x y
    rw [show 2 * Real.pi * Complex.I * padicExpArg (x + y) =
        (2 * Real.pi * Complex.I * padicExpArg x + 2 * Real.pi * Complex.I * padicExpArg y) +
          (m : ℂ) * (2 * Real.pi * Complex.I) by
      have hmC : (padicExpArg (x + y) : ℂ) - (padicExpArg x + padicExpArg y) = (m : ℂ) := by
        exact_mod_cast hm
      rw [← hmC]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Evaluation formula for `padicConductorOneAddChar` via a scaled $p$-adic integer
approximation. -/
theorem padicConductorOneAddChar_apply_div_pow (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (k : ℕ)
    (u : ℤ_[p]) (hu : (u : ℚ_[p]) = (p : ℚ_[p]) ^ k * x) :
    (padicConductorOneAddChar p x : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((u.appr k : ℝ) / (p : ℝ) ^ k)) := by
  obtain ⟨d, hd⟩ := padic_appr_sub_div_mem_int x k u hu
  have hargC : (((u.appr k : ℝ) : ℂ) / ((p : ℝ) : ℂ) ^ k) =
      (padicExpArg x : ℂ) + (d : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div, show (u.appr k : ℝ) / (p : ℝ) ^ k =
      padicExpArg x + (d : ℝ) by linarith]; push_cast; rfl
  change Complex.exp (2 * Real.pi * Complex.I * (padicExpArg x : ℂ)) = _
  rw [hargC, mul_add, Complex.exp_add,
    show 2 * Real.pi * Complex.I * (d : ℂ) = (d : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `padicConductorOneAddChar p` satisfies `IsConductorOneAddChar ℚ_[p]`. -/
theorem padicConductorOneAddChar_isConductorOne (p : ℕ) [Fact p.Prime] :
    IsConductorOneAddChar ℚ_[p] (padicConductorOneAddChar p) := by
  rw [isConductorOneAddChar_iff]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨fun x hx ↦ ?_, ⟨Units.mk0 (p : ℚ_[p])⁻¹ (inv_ne_zero hp0), ?_, ?_⟩⟩
  · rw [Padic.integerRing_eq_subring, PadicInt.mem_subring_iff] at hx
    have hlt := PadicInt.appr_lt (Padic.lift x hx) 0; rw [pow_zero] at hlt
    have h0 : (Padic.lift x hx).appr 0 = 0 := by omega
    apply Units.ext
    rw [padicConductorOneAddChar_apply_div_pow p x 0 (Padic.lift x hx)
      (by simp [PadicInt.coe_lift]), h0]; simp
  · have hϖ := TauCeti.Padic.isUniformizer_natCast_self (p := p)
    rw [TauCeti.isUniformizer_def] at hϖ
    have hval : TauCeti.normalizedValuation ℚ_[p] (Units.mk0 (p : ℚ_[p])⁻¹ (inv_ne_zero hp0)) =
        (TauCeti.normalizedValuation ℚ_[p] (Units.mk0 (p : ℚ_[p]) hp0))⁻¹ := by
      rw [← map_inv]; congr 1; ext; simp
    rw [hval, hϖ, toAdd_inv, toAdd_ofAdd]
  · intro heq; have heqC := congrArg Units.val heq
    have hu1 : ((1 : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹ := by simp [hp0]
    have happr : (1 : ℤ_[p]).appr 1 = 1 := by
      have hlt' : ((1 : ℤ_[p]).appr 1 : ℤ) < p := by
        exact_mod_cast (by simpa using PadicInt.appr_lt (1 : ℤ_[p]) 1 : (1 : ℤ_[p]).appr 1 < p)
      have hdv : (p ^ 1 : ℤ) ∣ ((1 : ℤ) - ((1 : ℤ_[p]).appr 1 : ℤ)) := by
        rw [← Padic.norm_int_le_pow_iff_dvd _ 1, ← PadicInt.norm_intCast_eq_padic_norm]
        simpa [pow_one] using padic_appr_norm_sub_le (1 : ℤ_[p]) 1
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have h0le : (0 : ℤ) ≤ ((1 : ℤ_[p]).appr 1 : ℤ) := Int.natCast_nonneg _
      rcases hdv with ⟨k, hk⟩; simp only [pow_one] at hk
      have hk0 : k = 0 := by
        have : k < 1 := by nlinarith
        have : -1 < k := by nlinarith
        omega
      rw [hk0, mul_zero] at hk; exact_mod_cast (by omega : ((1 : ℤ_[p]).appr 1 : ℤ) = 1)
    rw [Units.val_mk0, Units.val_one, padicConductorOneAddChar_apply_div_pow p _ 1 1 hu1,
      happr, Nat.cast_one, pow_one, Complex.exp_eq_one_iff] at heqC
    obtain ⟨m, hm⟩ := heqC
    have hm' : ((1 / (p : ℝ) : ℝ) : ℂ) = (m : ℂ) := mul_right_cancel₀
      (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0)
      (by simpa [mul_comm, mul_assoc, mul_left_comm] using hm)
    have hmR : (1 : ℝ) / (p : ℝ) = (m : ℝ) := by exact_mod_cast hm'
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have h0m : (0 : ℤ) < m := by exact_mod_cast (hmR ▸ (by positivity : (0 : ℝ) < 1 / (p : ℝ)))
    have hm1 : m < 1 := by exact_mod_cast (hmR ▸ ((div_lt_one (by linarith)).mpr (by linarith)))
    omega

private lemma gl2_whittaker_chebyshev_eval (p : ℕ) [Fact p.Prime] (k : ℕ) (z : Fin 2 → ℂˣ)
    (hprod : (z 0 : ℂ) * (z 1 : ℂ) = 1) :
    let ϖ : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    casselmanShalikaWhittaker ℚ_[p] 2 (padicConductorOneAddChar p) ϖ z
        (TauCeti.diagGL ![ϖ ^ (k : ℤ), 1]) =
      (Real.sqrt ((p : ℝ) ^ (-(k : ℤ))) : ℂ) *
        (1 - ((p : ℂ)⁻¹) * (z 0 : ℂ) * (((z 1)⁻¹ : ℂˣ) : ℂ)) *
        (Polynomial.Chebyshev.U ℂ k).eval (((z 0 : ℂ) + (z 1 : ℂ)) / 2) := by
  intro ϖ
  have hψ := padicConductorOneAddChar_isConductorOne p
  have hϖ := TauCeti.Padic.isUniformizer_natCast_self (p := p)
  have hanti : Antitone (![(k : ℤ), 0] : Fin 2 → ℤ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hantiN : Antitone (![k, 0] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have heq_diag : (fun i : Fin 2 ↦ ϖ ^ (![(k : ℤ), 0] i)) = ![ϖ ^ (k : ℤ), 1] := by
    ext i; fin_cases i <;> simp
  have heq_mod : (JacquetShalika.glBorelModularChar ℚ_[p]
        (fun i : Fin 2 ↦ ϖ ^ (![(k : ℤ), 0] i)) : ℝ) = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [glBorelModularChar_diagUnit_zpow hϖ, Padic.natCard_residueField, borelHalfWeight_eq_sum_rho,
      Fin.sum_univ_two]; norm_num
  have heq_cs : csPositiveRootFactor (Units.mk0 (Nat.card 𝓀[ℚ_[p]] : ℂ)
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) z =
      1 - ((p : ℂ)⁻¹) * (z 0 : ℂ) * (((z 1)⁻¹ : ℂˣ) : ℂ) := by
    rw [csPositiveRootFactor_def, Fin.prod_univ_two,
      show Finset.Ioi (0 : Fin 2) = {1} from by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ from by decide]; simp [Padic.natCard_residueField]
  have heq_schur : schurLaurent z ![(k : ℤ), 0] =
      (Polynomial.Chebyshev.U ℂ k).eval (((z 0 : ℂ) + (z 1 : ℂ)) / 2) := by
    have hs : (![(k : ℤ), 0] : Fin 2 → ℤ) =
        fun i : Fin 2 ↦ ((YoungDiagram.ofRowLensFin ![k, 0] hantiN).rowLen i : ℤ) := by
      ext i; have hi := YoungDiagram.rowLen_ofRowLensFin ![k, 0] hantiN i; fin_cases i <;> simp [hi]
    have hz_eq : (![(z 0 : ℂ), (z 1 : ℂ)] : Fin 2 → ℂ) = fun i ↦ (z i : ℂ) := by
      ext i; fin_cases i <;> rfl
    rw [hs, schurLaurent_diag z (YoungDiagram.colLen_zero_ofRowLensFin_le _ _), ← hz_eq]
    exact diagramSchurPoly_two_row_eval_chebyshevU (R := ℂ)
      (x := ((z 0 : ℂ) + (z 1 : ℂ)) / 2) hprod (by ring) k hantiN
  rw [← heq_diag, casselmanShalikaWhittaker_diag hψ hϖ z hanti, heq_mod, heq_cs, heq_schur]

/-- **$\mathrm{GL}_2$ Casselman–Shalika Chebyshev Witness** over $\mathbb{Q}_p$ (and at $p = 3$,
$k = 2$, $z = (2, 1/2)$ giving $U_2(5/4) = 21/4$ and $W_z(\mathrm{diag}(9, 1)) = -7/12$),
including the Jacquet-integral bridge, vanishing on non-dominant `![0, 1]`, and non-vacuity. -/
theorem gl2CasselmanShalika_chebyshev_witness (p : ℕ) [Fact p.Prime] :
    let ϖ : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p])
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let ψ := padicConductorOneAddChar p
    (∀ (k : ℕ) (z : Fin 2 → ℂˣ), (z 0 : ℂ) * (z 1 : ℂ) = 1 →
      casselmanShalikaWhittaker ℚ_[p] 2 ψ ϖ z (TauCeti.diagGL ![ϖ ^ (k : ℤ), 1]) =
        (Real.sqrt ((p : ℝ) ^ (-(k : ℤ))) : ℂ) *
          (1 - ((p : ℂ)⁻¹) * (z 0 : ℂ) * (((z 1)⁻¹ : ℂˣ) : ℂ)) *
          (Polynomial.Chebyshev.U ℂ k).eval (((z 0 : ℂ) + (z 1 : ℂ)) / 2)) ∧
    (∀ (z : Fin 2 → ℂˣ) (g : GL (Fin 2) ℚ_[p]),
      casselmanShalikaWhittaker ℚ_[p] 2 ψ ϖ z g = CasselmanShalika.whittakerOfFunctional
        (CasselmanShalika.jacquetFunctional ℚ_[p] ϖ ((Units.coeHom ℂ).compAddChar ψ) z) g) ∧
    (∀ z : Fin 2 → ℂˣ,
      casselmanShalikaWhittaker ℚ_[p] 2 ψ ϖ z (TauCeti.diagGL ![1, ϖ]) = 0) ∧
    (let ϖ₃ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
     let z₃ : Fin 2 → ℂˣ := ![Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (2⁻¹ : ℂ) (by norm_num)]
     (Polynomial.Chebyshev.U ℂ 2).eval ((5 : ℂ) / 4) = 21 / 4 ∧
     casselmanShalikaWhittaker ℚ_[3] 2 (padicConductorOneAddChar 3) ϖ₃ z₃
       (TauCeti.diagGL ![ϖ₃ ^ (2 : ℤ), 1]) = (-7 : ℂ) / 12) ∧
    (IsConductorOneAddChar ℚ_[p] ψ ∧
      IsUnramifiedWhittakerFun ℚ_[p] 2 ψ (unipotentCompactWhittaker ℚ_[p] 2 ψ) ∧
      unipotentCompactWhittaker ℚ_[p] 2 ψ 1 = 1) := by
  intro ϖ ψ; have hψ := padicConductorOneAddChar_isConductorOne p
  have hϖ := TauCeti.Padic.isUniformizer_natCast_self (p := p)
  refine ⟨fun k z hz ↦ gl2_whittaker_chebyshev_eval p k z hz,
    fun z g ↦ casselmanShalikaWhittaker_gl2_eq_jacquet hψ hϖ z g, fun z ↦ ?_, ?_,
    ⟨hψ, unipotentCompactWhittaker_isUnramifiedWhittakerFun hψ,
      unipotentCompactWhittaker_one 2 hψ⟩⟩
  · have hna : ¬ Antitone (![(0 : ℤ), 1] : Fin 2 → ℤ) := fun h ↦ by
      have := h (show (0 : Fin 2) ≤ 1 by decide); simp at this
    rw [← show (fun i : Fin 2 ↦ ϖ ^ (![(0 : ℤ), 1] i)) = ![1, ϖ] from by
      ext i; fin_cases i <;> simp]
    exact casselmanShalikaWhittaker_diag_not_antitone hϖ z hna
  · dsimp
    have hU2 : (Polynomial.Chebyshev.U ℂ 2).eval ((5 : ℂ) / 4) = 21 / 4 := by
      rw [Polynomial.Chebyshev.U_two]; norm_num
    refine ⟨hU2, ?_⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let z₃ : Fin 2 → ℂˣ := ![Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (2⁻¹ : ℂ) (by norm_num)]
    have hsq : Real.sqrt ((3 : ℝ) ^ (-2 : ℤ)) = 1 / 3 := by
      rw [show (3 : ℝ) ^ (-2 : ℤ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3' : casselmanShalikaWhittaker ℚ_[3] 2 (padicConductorOneAddChar 3)
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) z₃
        (TauCeti.diagGL ![Units.mk0 (3 : ℚ_[3]) (by norm_num) ^ (2 : ℤ), 1]) =
        ((1 / 3 : ℝ) : ℂ) * (1 - 3⁻¹ * 2 * 2) * (Polynomial.Chebyshev.U ℂ 2).eval (5 / 4) := by
      simpa [z₃, hsq, show ((2 : ℂ) + (2⁻¹ : ℂ)) / 2 = 5 / 4 by norm_num] using
        gl2_whittaker_chebyshev_eval 3 2 z₃ (by simp [z₃])
    rw [h3', hU2]; norm_num

end GL2ChebyshevWitness

end NumberTheory.CasselmanHasseKrasner
