/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import PaperLib.Dynamics.Anosov.BowenShadowingExpansive.LinearShadowingExpansive
public import PaperLib.Dynamics.Anosov.BowenSpecificationPeriodic.PeriodicSpecification
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.AddCircle.Real
import PaperLib.Dynamics.Hyperbolic.Splitting
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Dynamics.CatMap
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Hyperbolic Toral Automorphisms, Periodic Counts, and Pesin's Entropy Formula

This module develops continuous toral automorphisms `toralAut` on the unit torus
`Fin d → AddCircle (1 : ℝ)`, proves the exact periodic-point count
`|Fix(f_A^n)| = |det(A^n - I)|`, establishes two-sided expansivity, two-sided shadowing,
topological mixing, and periodic specification whenever `A` admits a hyperbolic linear splitting,
and deduces the arbitrary-dimensional Pesin–Bowen entropy formula
`h_top(f_A) = ∑_{|μ| > 1} log |μ|`, all proved under standard Lean axioms inside
`PaperLib.Dynamics.Anosov.HyperbolicToralEntropy`.

## Main definitions

* `toralAut`: continuous toral automorphism on `Fin d → AddCircle (1 : ℝ)` induced by an integer
  matrix `A` with `|A.det| = 1`.

## Main results

* `toralAut_apply`, `toralAut_add`, `toralAut_zero`, `toralAut_sub`, `toralAut_semiconj`,
  `toralAut_iterate_apply`, and `toralAut_eq_hyperbolicToralHomeomorph`: algebraic properties,
  linear semiconjugacy, iterates, and identification in dimension two.
* `hyperbolicToralAut_periodicCard_absDetMinusI` and `hyperbolicToralAut_det_one_sub_pow_ne_zero`:
  exact periodic fixed-point count `(A ^ n - 1).det.natAbs` and nonvanishing of `det (A ^ n - 1)`.
* `hyperbolicToralAut_isTwoSidedExpansive`, `hyperbolicToralAut_hasTwoSidedShadowing`,
  `hyperbolicToralAut_isTopologicallyMixing`, and `hyperbolicToralAut_hasPeriodicSpecification`:
  dynamical properties of hyperbolic toral automorphisms.
* `hyperbolicToralAut_coverEntropy_eq_sum_log_unstableEigenvalues`: arbitrary-dimensional
  Pesin–Bowen entropy formula for hyperbolic toral automorphisms.

## Implementation notes

The toral automorphism `toralAut` is constructed directly on the canonical carrier
`Fin d → AddCircle (1 : ℝ)` and bridged to `hyperbolicToralHomeomorph` and `TauCeti.catMap`.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  **154** (1971), 377–397, `doi:10.1090/s0002-9947-1971-0282372-0`.
* Ya. B. Pesin, *Characteristic Lyapunov exponents and smooth ergodic theory*, Russian Math.
  Surveys **32** (1977), no. 4, 55–114, `doi:10.1070/rm1977v032n04abeh001639`.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications **54**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511809187`.

## Tags

hyperbolic toral automorphism, periodic points, Pesin entropy formula, topological entropy
-/

public section

namespace PaperLib.Dynamics.Anosov.HyperbolicToralEntropy

open Filter Function Metric Set Topology
open PaperLib.Dynamics.Anosov.LinearShadowingExpansive
open PaperLib.Dynamics.Anosov.PeriodicSpecification
open scoped ENNReal Topology

/-! ### Part 4: Hyperbolic Toral Automorphisms, Periodic Counts, and Pesin Formula -/

section HyperbolicToralAutomorphisms

private lemma isUnit_det_of_abs_det_eq_one {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) : IsUnit A.det :=
  Int.isUnit_iff.mpr ((abs_eq zero_le_one).mp hA)

private lemma zsmul_matrix_mul {d : ℕ} (B C : _root_.Matrix (Fin d) (Fin d) ℤ)
    (x : Fin d → AddCircle (1 : ℝ)) (i : Fin d) :
    (∑ j : Fin d, B i j • (∑ k : Fin d, C j k • x k)) =
      ∑ k : Fin d, (B * C) i k • x k := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [_root_.Matrix.mul_apply, ← Finset.sum_smul]

private lemma zsmul_matrix_one {d : ℕ} (x : Fin d → AddCircle (1 : ℝ)) (i : Fin d) :
    (∑ j : Fin d, (1 : _root_.Matrix (Fin d) (Fin d) ℤ) i j • x j) = x i := by
  simp [_root_.Matrix.one_apply]

/-- Continuous toral automorphism on `Fin d → AddCircle (1 : ℝ)` induced by an integer matrix `A`
with `|A.det| = 1`. -/
noncomputable def toralAut {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) :
    (Fin d → AddCircle (1 : ℝ)) ≃ₜ (Fin d → AddCircle (1 : ℝ)) where
  toFun x i := ∑ j : Fin d, A i j • x j
  invFun x i := ∑ j : Fin d, (A⁻¹) i j • x j
  left_inv x := by
    ext i; dsimp only; rw [zsmul_matrix_mul,
      _root_.Matrix.nonsing_inv_mul _ (isUnit_det_of_abs_det_eq_one hA), zsmul_matrix_one]
  right_inv x := by
    ext i; dsimp only; rw [zsmul_matrix_mul,
      _root_.Matrix.mul_nonsing_inv _ (isUnit_det_of_abs_det_eq_one hA), zsmul_matrix_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma toralAut_apply_aux {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (x : Fin d → AddCircle (1 : ℝ)) (i : Fin d) :
    toralAut hA x i = ∑ j : Fin d, A i j • x j := rfl

/-- Coordinatewise evaluation of `toralAut`. -/
@[simp]
lemma toralAut_apply {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (x : Fin d → AddCircle (1 : ℝ)) (i : Fin d) :
    toralAut hA x i = ∑ j : Fin d, A i j • x j := toralAut_apply_aux hA x i

/-- Additivity of `toralAut`. -/
@[simp]
lemma toralAut_add {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (x y : Fin d → AddCircle (1 : ℝ)) :
    toralAut hA (x + y) = toralAut hA x + toralAut hA y := by
  ext i; simp only [toralAut_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- `toralAut` preserves zero. -/
@[simp]
lemma toralAut_zero {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    toralAut hA 0 = 0 := by
  ext i; simp

/-- `toralAut` preserves subtraction. -/
@[simp]
lemma toralAut_sub {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (x y : Fin d → AddCircle (1 : ℝ)) :
    toralAut hA (x - y) = toralAut hA x - toralAut hA y := by
  ext i; simp only [toralAut_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

private lemma coe_mulVec_intCast {d : ℕ} (M : _root_.Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℝ) (i : Fin d) :
    ((((M.map (Int.cast : ℤ → ℝ)).mulVec v) i : ℝ) : AddCircle (1 : ℝ)) =
      ∑ j : Fin d, M i j • (v j : AddCircle (1 : ℝ)) := by
  simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply]
  rw [QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]

/-- Linear semiconjugacy of `toralAut` with the real matrix action on `Fin d → ℝ`. -/
lemma toralAut_semiconj {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (v : Fin d → ℝ) :
    (fun i ↦ (((A.map (Int.cast : ℤ → ℝ)).mulVec v) i : AddCircle (1 : ℝ))) =
      toralAut hA (fun i ↦ (v i : AddCircle (1 : ℝ))) := by
  ext i; exact coe_mulVec_intCast A v i

/-- Coordinatewise formula for iterates of `toralAut`. -/
lemma toralAut_iterate_apply {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (n : ℕ) (x : Fin d → AddCircle (1 : ℝ)) (i : Fin d) :
    ((⇑(toralAut hA))^[n] x) i = ∑ j : Fin d, (A ^ n) i j • x j := by
  induction n generalizing x i with
  | zero => rw [Function.iterate_zero_apply, pow_zero, zsmul_matrix_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', toralAut_apply]
    simp_rw [ih]; rw [zsmul_matrix_mul, pow_succ']

private lemma toralAut_zpow_add_semiconj {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (k : ℤ) (x y : Fin d → AddCircle (1 : ℝ)) :
    (toralAut hA ^ k) (x + y) = (toralAut hA ^ k) x + (toralAut hA ^ k) y := by
  have hsymm : ∀ u v : Fin d → AddCircle (1 : ℝ),
      (toralAut hA).symm (u + v) = (toralAut hA).symm u + (toralAut hA).symm v := fun u v ↦ by
    apply (toralAut hA).injective
    rw [toralAut_add, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]
  induction k using Int.induction_on generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ih, toralAut_add]; rfl
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    change (toralAut hA ^ (-(m : ℤ))) ((toralAut hA).symm (x + y)) = _
    rw [hsymm, ih]; rfl

private lemma toralAut_zpow_sub_semiconj {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (k : ℤ) (x y : Fin d → AddCircle (1 : ℝ)) :
    (toralAut hA ^ k) (x - y) = (toralAut hA ^ k) x - (toralAut hA ^ k) y := by
  have hsum := toralAut_zpow_add_semiconj hA k (x - y) y
  rw [sub_add_cancel] at hsum
  exact eq_sub_of_add_eq hsum.symm

/-- Identification of `toralAut` with `hyperbolicToralHomeomorph` in dimension `2`. -/
lemma toralAut_eq_hyperbolicToralHomeomorph {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (hA : |(hyperbolicToralMatrix a b c d).det| = 1) :
    toralAut hA = hyperbolicToralHomeomorph hdet := by
  refine Homeomorph.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
  rw [← toralAut_semiconj,
    ← hyperbolicToralHomeomorph_semiconj hdet v]
  ext i
  rw [hyperbolicToralCLE_apply]
  fin_cases i <;> simp [hyperbolicToralMatrix_def,
    _root_.Matrix.mulVec, dotProduct]

/-- For any integer matrix `A` with `|A.det| = 1` and any `n` such that `(A ^ n - 1).det ≠ 0`,
the fixed-point set of `(toralAut hA)^[n]` is finite with cardinality `(A ^ n - 1).det.natAbs`. -/
theorem hyperbolicToralAut_periodicCard_absDetMinusI
    {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    {n : ℕ} (hdet : (A ^ n - 1).det ≠ 0) :
    (Function.fixedPoints ((⇑(toralAut hA))^[n])).Finite ∧
      (Function.fixedPoints ((⇑(toralAut hA))^[n])).ncard = (A ^ n - 1).det.natAbs := by
  classical
  let B : _root_.Matrix (Fin d) (Fin d) ℤ := A ^ n - 1
  let Bℝ : _root_.Matrix (Fin d) (Fin d) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hB_det_R : Bℝ.det = (B.det : ℝ) := by
    have hm := ((Int.castRingHom ℝ).map_det B).symm
    rw [RingHom.mapMatrix_apply] at hm
    exact hm
  have hB_unit_R : IsUnit Bℝ.det := isUnit_iff_ne_zero.mpr (by rw [hB_det_R]; exact_mod_cast hdet)
  have hB_inj : Function.Injective B.mulVecLin := fun v₁ v₂ h ↦ by
    have h0 : B.mulVec (v₁ - v₂) = 0 := by
      rw [_root_.Matrix.mulVec_sub, ← _root_.Matrix.mulVecLin_apply,
        ← _root_.Matrix.mulVecLin_apply, h, sub_self]
    by_contra hne
    exact hdet ((_root_.Matrix.exists_mulVec_eq_zero_iff).mp ⟨v₁ - v₂, sub_ne_zero.mpr hne, h0⟩)
  let N : Submodule ℤ (Fin d → ℤ) := LinearMap.range B.mulVecLin
  let π : (Fin d → ℝ) → (Fin d → AddCircle (1 : ℝ)) := fun v i ↦ (v i : AddCircle (1 : ℝ))
  have hπ_diff : ∀ v : Fin d → ℝ,
      ((⇑(toralAut hA))^[n]) (π v) - π v = π (Bℝ.mulVec v) := fun v ↦ by
    ext i
    rw [Pi.sub_apply, toralAut_iterate_apply, ← coe_mulVec_intCast (A ^ n) v i]
    have hb : Bℝ.mulVec v i = ((A ^ n).map (Int.cast : ℤ → ℝ)).mulVec v i - v i := by
      simp [Bℝ, B, _root_.Matrix.map_sub, _root_.Matrix.sub_mulVec]
    dsimp only [π]; rw [hb, QuotientAddGroup.mk_sub]
  let φ : (Fin d → ℤ) → Function.fixedPoints ((⇑(toralAut hA))^[n]) := fun m ↦
    ⟨π (Bℝ⁻¹.mulVec (fun i ↦ (m i : ℝ))), by
      rw [Function.mem_fixedPoints, Function.IsFixedPt, ← sub_eq_zero, hπ_diff,
        _root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_nonsing_inv _ hB_unit_R,
        _root_.Matrix.one_mulVec]
      ext i; exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨m i, by simp⟩⟩
  have hφ_surj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
    obtain ⟨v, hv⟩ := TauCeti.UnitAddTorus.surjective_coe x
    have hfix : π (Bℝ.mulVec v) = π 0 := by
      rw [← hπ_diff v, show π v = x from hv, show π 0 = 0 from by ext _; simp [π]]
      exact sub_eq_zero.mpr hx
    obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp hfix
    refine ⟨-m, Subtype.ext ?_⟩
    have hBv : Bℝ.mulVec v = fun i ↦ ((-m) i : ℝ) := by
      ext i; have hi := congrFun hm i
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Int.cast_neg] at hi ⊢
      linarith
    dsimp only [φ]
    rw [← hv, ← hBv, _root_.Matrix.mulVec_mulVec,
      _root_.Matrix.nonsing_inv_mul _ hB_unit_R, _root_.Matrix.one_mulVec]
  have hφ_ker : ∀ m₁ m₂ : Fin d → ℤ, φ m₁ = φ m₂ ↔ m₁ - m₂ ∈ N := fun m₁ m₂ ↦ by
    dsimp only [φ]
    rw [Subtype.ext_iff, Subtype.coe_mk, Subtype.coe_mk, TauCeti.UnitAddTorus.coe_eq_coe_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hsub : Bℝ⁻¹.mulVec (fun i ↦ ((m₁ i - m₂ i : ℤ) : ℝ)) = fun i ↦ (-k i : ℝ) := by
        ext i; have hi := congrFun hk i
        simp only [Pi.add_apply, _root_.Matrix.mulVec, dotProduct, Int.cast_sub, mul_sub,
          Finset.sum_sub_distrib] at hi ⊢
        linarith
      have hmul : (fun i ↦ ((m₁ i - m₂ i : ℤ) : ℝ)) = Bℝ.mulVec (fun i ↦ (-k i : ℝ)) := by
        calc (fun i ↦ ((m₁ i - m₂ i : ℤ) : ℝ))
            = (Bℝ * Bℝ⁻¹).mulVec (fun i ↦ ((m₁ i - m₂ i : ℤ) : ℝ)) := by
                rw [_root_.Matrix.mul_nonsing_inv _ hB_unit_R, _root_.Matrix.one_mulVec]
          _ = Bℝ.mulVec (Bℝ⁻¹.mulVec (fun i ↦ ((m₁ i - m₂ i : ℤ) : ℝ))) :=
                (_root_.Matrix.mulVec_mulVec _ _ _).symm
          _ = Bℝ.mulVec (fun i ↦ (-k i : ℝ)) := by rw [hsub]
      refine ⟨-k, ?_⟩
      ext i; have hi := congrFun hmul i
      simp only [_root_.Matrix.mulVec, dotProduct, Bℝ, _root_.Matrix.map_apply,
        _root_.Matrix.mulVecLin_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
      exact Int.cast_injective (α := ℝ) (by push_cast at hi ⊢; rw [← hi])
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      have hmul : (fun i ↦ ((m₂ i - m₁ i : ℤ) : ℝ)) = Bℝ.mulVec (fun i ↦ (-k i : ℝ)) := by
        ext i; have hi := congrFun hk i
        simp only [_root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec, dotProduct,
          Pi.sub_apply] at hi
        simp only [_root_.Matrix.mulVec, dotProduct, Bℝ, _root_.Matrix.map_apply]
        have : ((m₂ i - m₁ i : ℤ) : ℝ) = (-(∑ j, B i j * k j) : ℤ) := by
          exact_mod_cast (show m₂ i - m₁ i = -(∑ j, B i j * k j) by omega)
        push_cast at this ⊢; simp only [mul_neg, Finset.sum_neg_distrib]; exact this
      have hinv : Bℝ⁻¹.mulVec (fun i ↦ ((m₂ i - m₁ i : ℤ) : ℝ)) = fun i ↦ (-k i : ℝ) := by
        rw [hmul, _root_.Matrix.mulVec_mulVec, _root_.Matrix.nonsing_inv_mul _ hB_unit_R,
          _root_.Matrix.one_mulVec]
      ext i; have hi := congrFun hinv i
      simp only [_root_.Matrix.mulVec, dotProduct, Pi.add_apply, Pi.neg_apply, Int.cast_sub,
        Int.cast_neg, mul_sub, Finset.sum_sub_distrib] at hi ⊢
      linarith
  let e : ((Fin d → ℤ) ⧸ N) ≃ Function.fixedPoints ((⇑(toralAut hA))^[n]) :=
    Equiv.ofBijective
      (Quotient.lift φ fun m₁ m₂ hrel ↦ (hφ_ker m₁ m₂).mpr ((Submodule.quotientRel_def N).mp hrel))
      ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun m₁ m₂ h ↦
        Quotient.sound ((Submodule.quotientRel_def N).mpr ((hφ_ker m₁ m₂).mp h))) hq,
       fun y ↦ let ⟨m, hm⟩ := hφ_surj y; ⟨Quotient.mk _ m, hm⟩⟩
  let b := Pi.basisFun ℤ (Fin d)
  let bN := b.map (LinearEquiv.ofInjective B.mulVecLin hB_inj)
  have hdet_eq : b.det (Subtype.val ∘ ⇑bN) = B.det := by
    rw [Module.Basis.det_apply]; congr 1; ext i j
    rw [Module.Basis.toMatrix_apply, Function.comp_apply, Module.Basis.map_apply,
      LinearEquiv.ofInjective_apply, _root_.Matrix.mulVecLin_apply, Pi.basisFun_apply,
      _root_.Matrix.mulVec_single, Pi.basisFun_repr]
    simp [_root_.Matrix.col_apply]
  have hcard_fix : Nat.card (Function.fixedPoints ((⇑(toralAut hA))^[n])) = B.det.natAbs := by
    rw [← Nat.card_congr e, ← Submodule.natAbs_det_basis_change b N bN, hdet_eq]
  have hfin : (Function.fixedPoints ((⇑(toralAut hA))^[n])).Finite :=
    Set.finite_coe_iff.mp
      (Nat.finite_of_card_ne_zero (by rw [hcard_fix]; exact Int.natAbs_ne_zero.mpr hdet))
  refine ⟨hfin, ?_⟩
  rw [← Nat.card_coe_set_eq, hcard_fix]

private lemma cle_toHomeomorph_zpow_zero {d : ℕ}
    (e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : ℤ) : (e.toHomeomorph ^ k) 0 = 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ih]; exact e.map_zero
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    change (e.toHomeomorph ^ (-(m : ℤ))) (e.symm 0) = 0
    rw [e.symm.map_zero, ih]

private lemma hyperbolicSplittingOp_zpow_bounded_eq_zero {d : ℕ}
    (H : HyperbolicSplittingOp (Fin d → ℝ))
    {v : Fin d → ℝ} {R : ℝ} (hb : ∀ k : ℤ, ‖(H.toEquiv.toHomeomorph ^ k) v‖ ≤ R) : v = 0 := by
  have hexp := hyperbolicOp_expansive_constant H
    (c := max R 1) (by positivity)
  refine hexp.2 (x := v) (y := 0) fun k ↦ ?_
  rw [cle_toHomeomorph_zpow_zero, dist_zero_right]
  exact (hb k).trans (le_max_left R 1)

private lemma hyperbolicSplittingOp_mulVec_zpow {d : ℕ}
    {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (H : HyperbolicSplittingOp (Fin d → ℝ))
    (hH : ∀ v : Fin d → ℝ, H.toEquiv v = (A.map (Int.cast : ℤ → ℝ)).mulVec v) :
    (∀ (n : ℕ) (v : Fin d → ℝ),
      (H.toEquiv.toHomeomorph ^ (n : ℤ)) v = ((A ^ n).map (Int.cast : ℤ → ℝ)).mulVec v) ∧
      (∀ (n : ℕ) (v : Fin d → ℝ),
        (H.toEquiv.toHomeomorph ^ (-(n : ℤ))) v =
          (((A⁻¹ ^ n)).map (Int.cast : ℤ → ℝ)).mulVec v) := by
  let castR := Int.castRingHom ℝ
  have hcast : ∀ M : _root_.Matrix (Fin d) (Fin d) ℤ,
      M.map (Int.cast : ℤ → ℝ) = castR.mapMatrix M := fun _ ↦ rfl
  have hpos : ∀ (n : ℕ) (v : Fin d → ℝ),
      (H.toEquiv.toHomeomorph ^ (n : ℤ)) v = ((A ^ n).map (Int.cast : ℤ → ℝ)).mulVec v :=
        fun n v ↦ by
    induction n with
    | zero => simp [hcast]
    | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ih]
      change H.toEquiv (((A ^ n).map (Int.cast : ℤ → ℝ)).mulVec v) = _
      rw [hH, _root_.Matrix.mulVec_mulVec, hcast, hcast, hcast, ← map_mul, pow_succ']
  have hsymm : ∀ v : Fin d → ℝ,
      H.toEquiv.symm v = ((A⁻¹).map (Int.cast : ℤ → ℝ)).mulVec v := fun v ↦ by
    apply H.toEquiv.injective
    rw [H.toEquiv.apply_symm_apply, hH, _root_.Matrix.mulVec_mulVec, hcast, hcast, ← map_mul,
      _root_.Matrix.mul_nonsing_inv _ (isUnit_det_of_abs_det_eq_one hA), map_one,
      _root_.Matrix.one_mulVec]
  have hneg : ∀ (n : ℕ) (v : Fin d → ℝ),
      (H.toEquiv.toHomeomorph ^ (-(n : ℤ))) v =
        (((A⁻¹ ^ n)).map (Int.cast : ℤ → ℝ)).mulVec v := fun n v ↦ by
    induction n with
    | zero => simp [hcast]
    | succ n ih =>
      rw [Nat.cast_succ, neg_add, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one,
        Homeomorph.mul_apply, ih]
      change H.toEquiv.symm (((A⁻¹ ^ n).map (Int.cast : ℤ → ℝ)).mulVec v) = _
      rw [hsymm, _root_.Matrix.mulVec_mulVec, hcast, hcast, hcast, ← map_mul, pow_succ']
  exact ⟨hpos, hneg⟩

/-- If an invertible integer matrix `A` (`|A.det| = 1`) admits a `HyperbolicSplittingOp` on
`Fin d → ℝ`, then `det (A ^ n - 1) ≠ 0` and `det (1 - A ^ n) ≠ 0` for all `n ≥ 1`. -/
theorem hyperbolicToralAut_det_one_sub_pow_ne_zero {d : ℕ}
    {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (H : HyperbolicSplittingOp (Fin d → ℝ))
    (hH : ∀ v : Fin d → ℝ, H.toEquiv v = (A.map (Int.cast : ℤ → ℝ)).mulVec v)
    {n : ℕ} (hn : 1 ≤ n) :
    (A ^ n - 1).det ≠ 0 ∧ (1 - A ^ n).det ≠ 0 := by
  have hpow := (hyperbolicSplittingOp_mulVec_zpow hA H hH).1
  have h1 : (A ^ n - 1).det ≠ 0 := by
    intro hdet0
    have hdet_R : ((A ^ n - 1).map (Int.cast : ℤ → ℝ)).det = 0 := by
      have hm := ((Int.castRingHom ℝ).map_det (A ^ n - 1)).symm
      rw [RingHom.mapMatrix_apply] at hm
      change ((A ^ n - 1).map ⇑(Int.castRingHom ℝ)).det = 0
      rw [hm, hdet0, RingHom.map_zero]
    obtain ⟨w, hw_ne, hw0⟩ := (_root_.Matrix.exists_mulVec_eq_zero_iff).mpr hdet_R
    have hfix : (H.toEquiv.toHomeomorph ^ (n : ℤ)) w = w := by
      rw [hpow n w]
      have hsub : (A ^ n - 1).map (Int.cast : ℤ → ℝ) =
          (A ^ n).map (Int.cast : ℤ → ℝ) - 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hsub, _root_.Matrix.sub_mulVec, _root_.Matrix.one_mulVec, sub_eq_zero] at hw0
      exact hw0
    have hper : Function.IsPeriodicPt (⇑H.toEquiv.toHomeomorph) n w := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Dynamics.homeomorph_zpow_natCast_eq_iterate]
      exact hfix
    let S : Finset ℝ := (Finset.range n).image fun r : ℕ ↦ ‖(H.toEquiv.toHomeomorph ^ (r : ℤ)) w‖
    have hS_ne : S.Nonempty := ⟨‖w‖, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, by simp⟩⟩
    have hb : ∀ k : ℤ, ‖(H.toEquiv.toHomeomorph ^ k) w‖ ≤ S.max' hS_ne := fun k ↦ by
      have hmod := Dynamics.homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hn hper k
      have hmod_lt : (k % (n : ℤ)).toNat < n := by
        have hpos : (0 : ℤ) < n := Nat.cast_pos.mpr hn
        have hlt := Int.emod_lt_of_pos k hpos
        omega
      rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate] at hmod
      rw [hmod]
      exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hmod_lt, rfl⟩)
    exact hw_ne (hyperbolicSplittingOp_zpow_bounded_eq_zero H hb)
  have h2 : (1 - A ^ n).det ≠ 0 := by
    rw [show (1 - A ^ n) = -(A ^ n - 1) from (neg_sub _ _).symm, _root_.Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) h1
  exact ⟨h1, h2⟩

private lemma exists_small_lift_unitAddCircle (x : AddCircle (1 : ℝ)) (hx : ‖x‖ < 1 / 2) :
    ∃! r : ℝ, (r : AddCircle (1 : ℝ)) = x ∧ |r| < 1 / 2 := by
  obtain ⟨r, hr, hr_norm⟩ := QuotientAddGroup.norm_lt_iff.mp hx
  rw [Real.norm_eq_abs] at hr_norm
  refine ⟨r, ⟨hr, hr_norm⟩, fun r' ⟨hr', hr'_norm⟩ ↦ ?_⟩
  have hdiff : ((r' - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.mk_sub, hr', hr, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hdiff
  simp only [zsmul_eq_mul, mul_one] at hm
  have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast (by
    rw [hm]; exact (abs_sub r' r).trans_lt (by linarith) : |(m : ℝ)| < 1))
  rw [hm0, Int.cast_zero] at hm; linarith

private lemma int_vec_norm_lt_one_eq_zero {d : ℕ} (m : Fin d → ℤ)
    (hm : ‖fun i : Fin d ↦ (m i : ℝ)‖ < 1) : m = 0 := by
  ext i
  have hlt : |(m i : ℝ)| < 1 :=
    (Real.norm_eq_abs _).symm.trans_lt ((norm_le_pi_norm _ i).trans_lt hm)
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)

/-- Every toral automorphism admitting a `HyperbolicSplittingOp` on `Fin d → ℝ` is two-sided
expansive. -/
theorem hyperbolicToralAut_isTwoSidedExpansive {d : ℕ}
    {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (H : HyperbolicSplittingOp (Fin d → ℝ))
    (hH : ∀ v : Fin d → ℝ, H.toEquiv v = (A.map (Int.cast : ℤ → ℝ)).mulVec v) :
    Dynamics.IsTwoSidedExpansive (toralAut hA) := by
  let L : ℝ := ‖(H.toEquiv : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖
  let c : ℝ := 1 / (4 * (1 + L))
  have hc_pos : 0 < c := by positivity
  have hc_quarter : c ≤ 1 / 4 := by
    dsimp only [c]; have hL : 0 ≤ L := norm_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine ⟨c, hc_pos, fun {x y} hdist ↦ ?_⟩
  let z : Fin d → AddCircle (1 : ℝ) := x - y
  have hz_norm : ∀ k : ℤ, ‖(toralAut hA ^ k) z‖ ≤ c := fun k ↦ by
    have hk := hdist k; rwa [dist_eq_norm, ← toralAut_zpow_sub_semiconj hA k x y] at hk
  have hz_lt_half : ∀ (k : ℤ) (i : Fin d), ‖((toralAut hA ^ k) z) i‖ < 1 / 2 := fun k i ↦
    (norm_le_pi_norm _ i).trans_lt ((hz_norm k).trans_lt (hc_quarter.trans_lt (by norm_num)))
  choose u hu_coe hu_abs using fun k i ↦ (exists_small_lift_unitAddCircle _ (hz_lt_half k i)).exists
  have hu_norm : ∀ k : ℤ, ‖u k‖ ≤ c := fun k ↦ by
    rcases isEmpty_or_nonempty (Fin d) with _ | _
    · have : u k = 0 := Subsingleton.elim _ _; rw [this, norm_zero]; exact hc_pos.le
    · rw [pi_norm_le_iff_of_nonneg hc_pos.le]
      intro i
      have hnorm : ‖(u k i : AddCircle (1 : ℝ))‖ = |u k i| :=
        (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by linarith [hu_abs k i])
      rw [Real.norm_eq_abs, ← hnorm, hu_coe k i]
      exact (norm_le_pi_norm _ i).trans (hz_norm k)
  have hu_orbit : ∀ k : ℤ, H.toEquiv (u k) = u (k + 1) := fun k ↦ by
    have hproj : (fun i ↦ ((H.toEquiv (u k) - u (k + 1)) i : AddCircle (1 : ℝ))) = 0 := by
      ext i
      rw [Pi.sub_apply, QuotientAddGroup.mk_sub, hH, coe_mulVec_intCast, ← toralAut_apply hA]
      have h2 : (fun j ↦ (u k j : AddCircle (1 : ℝ))) = (toralAut hA ^ k) z := funext (hu_coe k)
      have h3 : toralAut hA ((toralAut hA ^ k) z) = (toralAut hA ^ (k + 1)) z := by
        rw [add_comm k 1, zpow_add, zpow_one]; rfl
      rw [h2, h3, hu_coe (k + 1) i, sub_self]; rfl
    obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp hproj.symm
    have hm_norm : ‖fun i : Fin d ↦ (m i : ℝ)‖ < 1 := by
      have hm_eq : (fun i ↦ (m i : ℝ)) = H.toEquiv (u k) - u (k + 1) := by
        ext i; have hi := congrFun hm i; simp only [Pi.add_apply] at hi; linarith
      rw [hm_eq]
      have hL1 : 1 + L ≠ 0 := by positivity
      calc ‖H.toEquiv (u k) - u (k + 1)‖
          ≤ ‖H.toEquiv (u k)‖ + ‖u (k + 1)‖ := norm_sub_le _ _
        _ ≤ L * ‖u k‖ + ‖u (k + 1)‖ := by
            gcongr; exact (H.toEquiv : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).le_opNorm (u k)
        _ ≤ L * c + c := by
            gcongr
            · exact hu_norm k
            · exact hu_norm (k + 1)
        _ = 1 / 4 := by dsimp only [c]; field_simp [hL1]; ring
        _ < 1 := by norm_num
    rw [int_vec_norm_lt_one_eq_zero m hm_norm] at hm
    ext i; have hi := congrFun hm i
    simp only [Pi.zero_apply, Pi.add_apply, Int.cast_zero, add_zero] at hi
    exact sub_eq_zero.mp hi
  have hu_zpow : ∀ k : ℤ, u k = (H.toEquiv.toHomeomorph ^ k) (u 0) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      conv_rhs => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply]
      rw [← ih]; exact (hu_orbit (m : ℤ)).symm
    | pred m ih =>
      have hstep := hu_orbit (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring, ih] at hstep
      conv_rhs =>
        rw [sub_eq_add_neg, show (-(m : ℤ) + (-1 : ℤ)) = (-1 : ℤ) + -(m : ℤ) by ring,
          zpow_add, zpow_neg_one, Homeomorph.mul_apply]
      rw [← hstep]
      exact (H.toEquiv.symm_apply_apply _).symm
  have hu0 : u 0 = 0 := hyperbolicSplittingOp_zpow_bounded_eq_zero H fun k ↦ (hu_zpow k ▸ hu_norm k)
  have hz0 : z = 0 := by
    ext i
    rw [show z i = (toralAut hA ^ (0 : ℤ)) z i from rfl, ← hu_coe 0 i, hu0]; rfl
  exact sub_eq_zero.mp hz0

/-- Every toral automorphism admitting a `HyperbolicSplittingOp` on `Fin d → ℝ` has two-sided
shadowing. -/
theorem hyperbolicToralAut_hasTwoSidedShadowing {d : ℕ}
    {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (H : HyperbolicSplittingOp (Fin d → ℝ))
    (hH : ∀ v : Fin d → ℝ, H.toEquiv v = (A.map (Int.cast : ℤ → ℝ)).mulVec v) :
    Dynamics.HasTwoSidedShadowing (toralAut hA) := by
  intro ε hε
  let δ : ℝ := min (1 / 4) (ε / (2 * H.shadowingConst))
  have hS_pos : 0 < H.shadowingConst := H.shadowingConst_pos
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  have hjump_lift : ∀ k : ℤ, ∃ e : Fin d → ℝ,
      (fun i ↦ (e i : AddCircle (1 : ℝ))) = ξ (k + 1) - toralAut hA (ξ k) ∧ ‖e‖ ≤ δ := fun k ↦ by
    have hk := hξ.2 k
    rw [dist_eq_norm, norm_sub_rev] at hk
    choose e he_coe he_norm using
      fun i : Fin d ↦ QuotientAddGroup.norm_lt_iff.mp ((norm_le_pi_norm _ i).trans_lt hk)
    refine ⟨e, funext he_coe, ?_⟩
    rcases isEmpty_or_nonempty (Fin d) with _ | _
    · have : e = 0 := Subsingleton.elim _ _; rw [this, norm_zero]; exact hδ_pos.le
    · rw [pi_norm_le_iff_of_nonneg hδ_pos.le]; intro i; exact (he_norm i).le
  choose e he_coe he_norm using hjump_lift
  obtain ⟨v₀, hv₀⟩ := TauCeti.UnitAddTorus.surjective_coe (ξ 0)
  let liftPos : ℕ → (Fin d → ℝ) := Nat.rec v₀ fun n prev ↦ H.toEquiv prev + e (n : ℤ)
  let liftNeg : ℕ → (Fin d → ℝ) :=
    Nat.rec v₀ fun n prev ↦ H.toEquiv.symm (prev - e (-(n + 1 : ℤ)))
  have hpos_proj : ∀ m : ℕ, (fun i : Fin d ↦ (QuotientAddGroup.mk (liftPos m i) :
      AddCircle (1 : ℝ))) = ξ (m : ℤ) := by
    intro m
    induction m with
    | zero =>
      change (fun i : Fin d ↦ (v₀ i : AddCircle (1 : ℝ))) = ξ 0
      exact hv₀
    | succ m ih =>
      change (fun i : Fin d ↦ (QuotientAddGroup.mk ((H.toEquiv (liftPos m) + e (m : ℤ)) i) :
        AddCircle (1 : ℝ))) = _
      ext i
      rw [Pi.add_apply, QuotientAddGroup.mk_add, hH, congrFun (toralAut_semiconj hA (liftPos m)) i,
        ih, congrFun (he_coe (m : ℤ)) i, Pi.sub_apply, add_sub_cancel, Nat.cast_succ]
  have hneg_proj : ∀ m : ℕ, (fun i : Fin d ↦ (QuotientAddGroup.mk (liftNeg m i) :
      AddCircle (1 : ℝ))) = ξ (-(m : ℤ)) := by
    intro m
    induction m with
    | zero =>
      change (fun i : Fin d ↦ (v₀ i : AddCircle (1 : ℝ))) = ξ 0
      exact hv₀
    | succ m ih =>
      have happly : H.toEquiv (liftNeg (m + 1)) = liftNeg m - e (-((m + 1 : ℕ) : ℤ)) := by
        change H.toEquiv (H.toEquiv.symm (liftNeg m - e (-(m + 1 : ℤ)))) = _
        rw [H.toEquiv.apply_symm_apply]; simp [Nat.cast_succ]
      apply (toralAut hA).injective
      ext i
      have he_i := congrFun (he_coe (-((m + 1 : ℕ) : ℤ))) i
      rw [show (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) by omega] at he_i
      rw [← congrFun (toralAut_semiconj hA (liftNeg (m + 1))) i, ← hH, happly, Pi.sub_apply,
        QuotientAddGroup.mk_sub, congrFun ih i, he_i, Pi.sub_apply, sub_sub_cancel, Nat.cast_succ]
  let ξ_lin : ℤ → (Fin d → ℝ) := fun k ↦ if 0 ≤ k then liftPos k.toNat else liftNeg (-k).toNat
  have hξ_lin_proj : ∀ k : ℤ, (fun i ↦ (ξ_lin k i : AddCircle (1 : ℝ))) = ξ k := fun k ↦ by
    dsimp only [ξ_lin]
    split_ifs with hk
    · simpa only [Int.toNat_of_nonneg hk] using hpos_proj k.toNat
    · have hk' : -((-k).toNat : ℤ) = k := by omega
      simpa only [hk'] using hneg_proj (-k).toNat
  have hξ_lin_pseudo :
      IsDeltaPseudoOrbit H.toEquiv δ ξ_lin := by
    refine isDeltaPseudoOrbit_iff.mpr fun k ↦ ?_
    have heq : H.toEquiv (ξ_lin k) - ξ_lin (k + 1) = -e k := by
      by_cases hk : 0 ≤ k
      · have hk1 : 0 ≤ k + 1 := by omega
        have hstep : ξ_lin (k + 1) = H.toEquiv (ξ_lin k) + e k := by
          dsimp only [ξ_lin]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk h), show (k + 1).toNat = k.toNat + 1 by omega]
          change H.toEquiv (liftPos k.toNat) + e (k.toNat : ℤ) = _
          rw [Int.toNat_of_nonneg hk]
        rw [hstep]; abel
      · by_cases hk1 : 0 ≤ k + 1
        · have hk_eq : k = -1 := by omega
          subst hk_eq
          have hstep : ξ_lin (-1) = H.toEquiv.symm (ξ_lin 0 - e (-1)) := by
            simp [ξ_lin, liftNeg, liftPos]
          rw [show (-1 : ℤ) + 1 = 0 by norm_num, hstep, H.toEquiv.apply_symm_apply]; abel
        · have hstep : ξ_lin k = H.toEquiv.symm (ξ_lin (k + 1) - e k) := by
            simp only [ξ_lin, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
              show (-k).toNat = (-(k + 1)).toNat + 1 by omega]
            change H.toEquiv.symm (liftNeg (-(k + 1)).toNat -
              e (-((-(k + 1)).toNat + 1 : ℤ))) = _
            rw [show -((-(k + 1)).toNat + 1 : ℤ) = k by omega]
          rw [hstep, H.toEquiv.apply_symm_apply]; abel
    rw [dist_eq_norm, heq, norm_neg]; exact he_norm k
  obtain ⟨x_lin, hx_true, _, hx_dist, _⟩ :=
    bowenShadowing_linear_uniqueOrbit H hδ_pos.le hξ_lin_pseudo
  refine ⟨fun i ↦ (x_lin 0 i : AddCircle (1 : ℝ)), hε, fun k ↦ ?_⟩
  have hproj_orbit : (toralAut hA ^ k) (fun i ↦ (x_lin 0 i : AddCircle (1 : ℝ))) =
      fun i ↦ (x_lin k i : AddCircle (1 : ℝ)) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have hm_step := (isTrueOrbit_iff.mp hx_true) (m : ℤ)
      conv_lhs => rw [add_comm (m : ℤ) 1]
      rw [zpow_add, zpow_one, Homeomorph.mul_apply, ih, ← toralAut_semiconj, ← hH, hm_step]
    | pred m ih =>
      have hm_step := (isTrueOrbit_iff.mp hx_true) (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at hm_step
      conv_lhs => rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1)]
      rw [zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih]
      apply (toralAut hA).injective
      change toralAut hA ((toralAut hA).symm _) = _
      rw [Homeomorph.apply_symm_apply, ← toralAut_semiconj, ← hH, hm_step]
  rw [hproj_orbit, ← hξ_lin_proj k, dist_eq_norm]
  have hquot : ‖(fun i ↦ (x_lin k i : AddCircle (1 : ℝ))) -
      (fun i ↦ (ξ_lin k i : AddCircle (1 : ℝ)))‖ ≤ ‖x_lin k - ξ_lin k‖ := by
    rcases isEmpty_or_nonempty (Fin d) with _ | _
    · have : (fun i : Fin d ↦ (x_lin k i : AddCircle (1 : ℝ))) -
          (fun i ↦ (ξ_lin k i : AddCircle (1 : ℝ))) = 0 := Subsingleton.elim _ _
      rw [this, norm_zero]; exact norm_nonneg _
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      rw [Pi.sub_apply, ← QuotientAddGroup.mk_sub]
      exact (QuotientAddGroup.norm_mk_le_norm (m := x_lin k i - ξ_lin k i)).trans
        (norm_le_pi_norm (x_lin k - ξ_lin k) i)
  calc ‖(fun i ↦ (x_lin k i : AddCircle (1 : ℝ))) - (fun i ↦ (ξ_lin k i : AddCircle (1 : ℝ)))‖
      ≤ ‖x_lin k - ξ_lin k‖ := hquot
    _ ≤ H.shadowingConst * δ := hx_dist k
    _ ≤ H.shadowingConst * (ε / (2 * H.shadowingConst)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hS_pos.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma mFourier_toralAut_iterate {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (n : ℕ) (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k ((⇑(toralAut hA))^[n] x) =
      UnitAddTorus.mFourier ((A ^ n).transpose.mulVec k) x := by
  change (∏ i : Fin d, fourier (k i) (((⇑(toralAut hA))^[n] x) i)) =
    ∏ j : Fin d, fourier (((A ^ n).transpose.mulVec k) j) (x j)
  have hrow : ∀ (i : Fin d), fourier (k i) (((⇑(toralAut hA))^[n] x) i) =
      ∏ j : Fin d, fourier (k i * (A ^ n) i j) (x j) := fun i ↦ by
    rw [toralAut_iterate_apply]
    have hprod : ∀ (s : Finset (Fin d)) (f : Fin d → AddCircle (1 : ℝ)),
        fourier (k i) (∑ j ∈ s, f j) = ∏ j ∈ s, fourier (k i) (f j) := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [fourier_apply]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
        simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [hprod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [fourier_apply, smul_smul]
  simp_rw [hrow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcol : ∀ (s : Finset (Fin d)),
      (∏ i ∈ s, fourier (k i * (A ^ n) i j) (x j)) =
        fourier (∑ i ∈ s, (A ^ n).transpose j i * k i) (x j) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [fourier_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, fourier_add, ← ih,
        _root_.Matrix.transpose_apply, mul_comm (k a)]
  simpa only [_root_.Matrix.mulVec, dotProduct] using hcol Finset.univ

/-- Every toral automorphism admitting a `HyperbolicSplittingOp` on `Fin d → ℝ` is topologically
mixing. -/
theorem hyperbolicToralAut_isTopologicallyMixing {d : ℕ}
    {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (H : HyperbolicSplittingOp (Fin d → ℝ))
    (hH : ∀ v : Fin d → ℝ, H.toEquiv v = (A.map (Int.cast : ℤ → ℝ)).mulVec v) :
    Dynamics.IsTopologicallyMixing (⇑(toralAut hA)) := by
  have hdet_ne : ∀ r : ℕ, 1 ≤ r → (A ^ r - 1).det ≠ 0 := fun r hr ↦
    (hyperbolicToralAut_det_one_sub_pow_ne_zero hA H hH hr).1
  have hinj_T : Function.Injective A.transpose.mulVec := fun v₁ v₂ h ↦ by
    have h0 : A.transpose.mulVec (v₁ - v₂) = 0 := by rw [_root_.Matrix.mulVec_sub, h, sub_self]
    by_contra hne
    have hdet0 := (_root_.Matrix.exists_mulVec_eq_zero_iff).mp ⟨v₁ - v₂, sub_ne_zero.mpr hne, h0⟩
    rw [_root_.Matrix.det_transpose] at hdet0
    simp [hdet0] at hA
  let f : UnitAddTorus (Fin d) ≃ₜ UnitAddTorus (Fin d) := toralAut hA
  change Dynamics.IsTopologicallyMixing (⇑f)
  have hmix_span : ∀ p ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))),
      ∀ q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))),
      Filter.Tendsto (fun n : ℕ ↦ ∫ x : UnitAddTorus (Fin d), p (f^[n] x) * q x)
        Filter.atTop (𝓝 ((∫ x : UnitAddTorus (Fin d), p x) *
          (∫ x : UnitAddTorus (Fin d), q x))) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨k, rfl⟩ := hx
      intro q hq
      induction hq using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨m, rfl⟩ := hy
        have hbase : ∀ n : ℕ,
            (∫ z : UnitAddTorus (Fin d),
              UnitAddTorus.mFourier k (f^[n] z) * UnitAddTorus.mFourier m z) =
              if (A ^ n).transpose.mulVec k + m = 0 then 1 else 0 := fun n ↦ by
          have hfun : (fun z : UnitAddTorus (Fin d) ↦
              UnitAddTorus.mFourier k (f^[n] z) * UnitAddTorus.mFourier m z) =
              UnitAddTorus.mFourier ((A ^ n).transpose.mulVec k + m) := by
            ext z; rw [mFourier_toralAut_iterate hA n k z, ← UnitAddTorus.mFourier_add]
          rw [hfun, TauCeti.UnitAddTorus.integral_mFourier]
        simp_rw [hbase, TauCeti.UnitAddTorus.integral_mFourier]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, _root_.Matrix.mulVec_zero, zero_add, one_mul, tendsto_const_nhds]
        · have huniq : ∀ n₁ n₂ : ℕ, n₁ < n₂ →
              (A ^ n₁).transpose.mulVec k + m = 0 →
              (A ^ n₂).transpose.mulVec k + m = 0 → False := fun n₁ n₂ hlt h1 h2 ↦ by
            have heq : (A ^ n₂).transpose.mulVec k = (A ^ n₁).transpose.mulVec k :=
              eq_of_sub_eq_zero (by rw [← add_sub_add_right_eq_sub _ _ m, h2, h1, sub_self])
            have hpow_inj : ∀ s : ℕ, Function.Injective (A.transpose ^ s).mulVec := fun s ↦ by
              induction s with
              | zero =>
                intro u v huv; simpa only [pow_zero, _root_.Matrix.one_mulVec] using huv
              | succ s ih =>
                rw [pow_succ]; intro u v huv
                rw [← _root_.Matrix.mulVec_mulVec, ← _root_.Matrix.mulVec_mulVec] at huv
                exact hinj_T (ih huv)
            rw [show n₂ = (n₂ - n₁) + n₁ by omega, pow_add, _root_.Matrix.transpose_mul,
              _root_.Matrix.transpose_pow, _root_.Matrix.transpose_pow,
              ← _root_.Matrix.mulVec_mulVec] at heq
            have hfix : (A ^ (n₂ - n₁)).transpose.mulVec k = k := by
              rw [_root_.Matrix.transpose_pow]; exact hpow_inj n₁ heq
            have hsub0 : ((A ^ (n₂ - n₁) - 1).transpose).mulVec k = 0 := by
              rw [_root_.Matrix.transpose_sub, _root_.Matrix.transpose_one,
                _root_.Matrix.sub_mulVec, _root_.Matrix.one_mulVec, hfix, sub_self]
            have hdet0 := (_root_.Matrix.exists_mulVec_eq_zero_iff).mp ⟨k, hk0, hsub0⟩
            rw [_root_.Matrix.det_transpose] at hdet0
            exact hdet_ne (n₂ - n₁) (by omega) hdet0
          have hev : ∀ᶠ n in Filter.atTop,
              (if (A ^ n).transpose.mulVec k + m = 0 then (1 : ℂ) else 0) = 0 := by
            by_cases hex : ∃ n₀ : ℕ, (A ^ n₀).transpose.mulVec k + m = 0
            · obtain ⟨n₀, hn₀⟩ := hex
              exact Filter.eventually_atTop.mpr
                ⟨n₀ + 1, fun n hn ↦
                  ite_eq_right_iff.mpr fun h ↦ absurd (huniq n₀ n (by omega) hn₀ h) id⟩
            · push Not at hex
              exact Filter.Eventually.of_forall
                fun n ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex n)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), zero_mul]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      | zero => simp only [ContinuousMap.zero_apply, mul_zero, MeasureTheory.integral_zero,
          tendsto_const_nhds]
      | add a b _ _ iha ihb =>
        have hcongr : ∀ n : ℕ,
            (∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier k (f^[n] z) * (a z + b z)) =
              (∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier k (f^[n] z) * a z) +
                (∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier k (f^[n] z) * b z) := fun n ↦ by
          simp_rw [mul_add]
          exact MeasureTheory.integral_add
            ((((UnitAddTorus.mFourier k).continuous.comp (f.continuous.iterate n)).mul
              a.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((((UnitAddTorus.mFourier k).continuous.comp (f.continuous.iterate n)).mul
              b.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        simp only [ContinuousMap.add_apply]; simp_rw [hcongr]
        rw [MeasureTheory.integral_add
          (a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          mul_add]
        exact iha.add ihb
      | smul c a _ iha =>
        have hcongr : ∀ n : ℕ,
            (∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier k (f^[n] z) * (c * a z)) =
              c * ∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier k (f^[n] z) * a z := fun n ↦ by
          simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, MeasureTheory.integral_const_mul]
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        simp_rw [hcongr, MeasureTheory.integral_const_mul]
        rw [mul_left_comm]; exact tendsto_const_nhds.mul iha
    | zero => intro _ _; simp only [ContinuousMap.zero_apply, zero_mul, MeasureTheory.integral_zero,
        tendsto_const_nhds]
    | add a b _ _ iha ihb =>
      intro q hq
      have hcongr : ∀ n : ℕ,
          (∫ z : UnitAddTorus (Fin d), (a (f^[n] z) + b (f^[n] z)) * q z) =
            (∫ z : UnitAddTorus (Fin d), a (f^[n] z) * q z) +
              (∫ z : UnitAddTorus (Fin d), b (f^[n] z) * q z) := fun n ↦ by
        simp_rw [add_mul]
        exact MeasureTheory.integral_add
          (((a.continuous.comp
            (f.continuous.iterate n)).mul q.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (((b.continuous.comp
            (f.continuous.iterate n)).mul q.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      simp only [ContinuousMap.add_apply]; simp_rw [hcongr]
      rw [MeasureTheory.integral_add
        (a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        add_mul]
      exact (iha q hq).add (ihb q hq)
    | smul c a _ iha =>
      intro q hq
      have hcongr : ∀ n : ℕ, (∫ z : UnitAddTorus (Fin d), (c * a (f^[n] z)) * q z) =
          c * ∫ z : UnitAddTorus (Fin d), a (f^[n] z) * q z := fun n ↦ by
        simp_rw [mul_assoc, MeasureTheory.integral_const_mul]
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      simp_rw [hcongr, MeasureTheory.integral_const_mul, mul_assoc]
      exact tendsto_const_nhds.mul (iha q hq)
  have hmix_cont : ∀ p q : C(UnitAddTorus (Fin d), ℂ),
      Filter.Tendsto (fun n : ℕ ↦ ∫ x : UnitAddTorus (Fin d), p (f^[n] x) * q x)
        Filter.atTop (𝓝 ((∫ x : UnitAddTorus (Fin d), p x) *
          (∫ x : UnitAddTorus (Fin d), q x))) := by
    intro p q
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := ‖p‖ + ‖q‖ + 1
    have hM_pos : 0 < M := by positivity
    let η : ℝ := min 1 (ε / (6 * M))
    have hη_pos : 0 < η := lt_min one_pos (div_pos hε (by positivity))
    have hη_le : η * M ≤ ε / 6 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq (by field_simp)
    have hmem : ∀ φ : C(UnitAddTorus (Fin d), ℂ),
        φ ∈ closure ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) :
          Submodule ℂ _) : Set C(UnitAddTorus (Fin d), ℂ)) := fun _ ↦ by
      rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]; trivial
    obtain ⟨p₀, hp₀, hp_dist⟩ := Metric.mem_closure_iff.mp (hmem p) η hη_pos
    obtain ⟨q₀, hq₀, hq_dist⟩ := Metric.mem_closure_iff.mp (hmem q) η hη_pos
    have hp_norm : ∀ x, ‖p x - p₀ x‖ ≤ η := fun x ↦
      ((p - p₀).norm_coe_le_norm x).trans (by rw [dist_eq_norm] at hp_dist; exact hp_dist.le)
    have hq_norm : ∀ x, ‖q x - q₀ x‖ ≤ η := fun x ↦
      ((q - q₀).norm_coe_le_norm x).trans (by rw [dist_eq_norm] at hq_dist; exact hq_dist.le)
    have hp₀_le : ∀ x, ‖p₀ x‖ ≤ ‖p‖ + 1 := fun x ↦
      calc ‖p₀ x‖ = ‖p x + (p₀ x - p x)‖ := by congr 1; ring_nf
        _ ≤ ‖p x‖ + ‖p₀ x - p x‖ := norm_add_le _ _
        _ = ‖p x‖ + ‖p x - p₀ x‖ := by rw [norm_sub_rev]
        _ ≤ ‖p‖ + η := add_le_add (p.norm_coe_le_norm x) (hp_norm x)
        _ ≤ ‖p‖ + 1 := by gcongr; exact min_le_left _ _
    have hq₀_le : ∀ x, ‖q₀ x‖ ≤ ‖q‖ + 1 := fun x ↦
      calc ‖q₀ x‖ = ‖q x + (q₀ x - q x)‖ := by congr 1; ring_nf
        _ ≤ ‖q x‖ + ‖q₀ x - q x‖ := norm_add_le _ _
        _ = ‖q x‖ + ‖q x - q₀ x‖ := by rw [norm_sub_rev]
        _ ≤ ‖q‖ + η := add_le_add (q.norm_coe_le_norm x) (hq_norm x)
        _ ≤ ‖q‖ + 1 := by gcongr; exact min_le_left _ _
    have hint_le : ∀ {φ : UnitAddTorus (Fin d) → ℂ} {C : ℝ}, Continuous φ →
        (∀ x, ‖φ x‖ ≤ C) → ‖∫ x : UnitAddTorus (Fin d), φ x‖ ≤ C := fun {φ C} _ hC ↦
      (MeasureTheory.norm_integral_le_integral_norm φ).trans <|
        (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (MeasureTheory.integrable_const C) (Filter.Eventually.of_forall hC)).trans_eq
          (by simp [MeasureTheory.probReal_univ])
    refine (Metric.tendsto_nhds.mp (hmix_span p₀ hp₀ q₀ hq₀) (ε / 3)
      (by positivity)).mono fun n hn ↦ ?_
    have hterm1 : ‖(∫ x : UnitAddTorus (Fin d), p (f^[n] x) * q x) -
        ∫ x : UnitAddTorus (Fin d), p₀ (f^[n] x) * q₀ x‖ ≤ ε / 6 := by
      have hint1 : MeasureTheory.Integrable
          (fun x : UnitAddTorus (Fin d) ↦ p (f^[n] x) * q x) :=
        ((p.continuous.comp (f.continuous.iterate n)).mul
          q.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : MeasureTheory.Integrable
          (fun x : UnitAddTorus (Fin d) ↦ p₀ (f^[n] x) * q₀ x) :=
        ((p₀.continuous.comp (f.continuous.iterate n)).mul
          q₀.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← MeasureTheory.integral_sub hint1 hint2]
      refine hint_le (((p.continuous.comp (f.continuous.iterate n)).mul q.continuous).sub
          ((p₀.continuous.comp (f.continuous.iterate n)).mul q₀.continuous)) fun x ↦ ?_
      rw [show p (f^[n] x) * q x - p₀ (f^[n] x) * q₀ x =
          (p (f^[n] x) - p₀ (f^[n] x)) * q x + p₀ (f^[n] x) * (q x - q₀ x) by ring]
      calc ‖(p (f^[n] x) - p₀ (f^[n] x)) * q x + p₀ (f^[n] x) * (q x - q₀ x)‖
          ≤ ‖p (f^[n] x) - p₀ (f^[n] x)‖ * ‖q x‖ + ‖p₀ (f^[n] x)‖ * ‖q x - q₀ x‖ :=
              (norm_add_le _ _).trans (by simp only [norm_mul, le_rfl])
        _ ≤ η * ‖q‖ + (‖p‖ + 1) * η :=
            add_le_add (mul_le_mul (hp_norm _) (q.norm_coe_le_norm x) (norm_nonneg _) hη_pos.le)
              (mul_le_mul (hp₀_le _) (hq_norm x) (norm_nonneg _) (by positivity))
        _ = η * M := by dsimp only [M]; ring
        _ ≤ ε / 6 := hη_le
    have hterm3 : ‖(∫ x : UnitAddTorus (Fin d), p₀ x) * (∫ x : UnitAddTorus (Fin d), q₀ x) -
        (∫ x : UnitAddTorus (Fin d), p x) * (∫ x : UnitAddTorus (Fin d), q x)‖ ≤ ε / 6 := by
      have hp_diff : ‖(∫ x : UnitAddTorus (Fin d), p₀ x) -
          ∫ x : UnitAddTorus (Fin d), p x‖ ≤ η := by
        rw [← MeasureTheory.integral_sub
          (p₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        exact hint_le (p₀.continuous.sub p.continuous) fun x ↦ by rw [norm_sub_rev]; exact hp_norm x
      have hq_diff : ‖(∫ x : UnitAddTorus (Fin d), q₀ x) -
          ∫ x : UnitAddTorus (Fin d), q x‖ ≤ η := by
        rw [← MeasureTheory.integral_sub
          (q₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        exact hint_le (q₀.continuous.sub q.continuous) fun x ↦ by rw [norm_sub_rev]; exact hq_norm x
      rw [show (∫ x : UnitAddTorus (Fin d), p₀ x) * (∫ x : UnitAddTorus (Fin d), q₀ x) -
          (∫ x : UnitAddTorus (Fin d), p x) * (∫ x : UnitAddTorus (Fin d), q x) =
          ((∫ x : UnitAddTorus (Fin d), p₀ x) - ∫ x : UnitAddTorus (Fin d), p x) *
            (∫ x : UnitAddTorus (Fin d), q₀ x) +
          (∫ x : UnitAddTorus (Fin d), p x) *
            ((∫ x : UnitAddTorus (Fin d), q₀ x) - ∫ x : UnitAddTorus (Fin d), q x) by ring]
      calc ‖((∫ x : UnitAddTorus (Fin d), p₀ x) - ∫ x : UnitAddTorus (Fin d), p x) *
              (∫ x : UnitAddTorus (Fin d), q₀ x) +
            (∫ x : UnitAddTorus (Fin d), p x) *
              ((∫ x : UnitAddTorus (Fin d), q₀ x) - ∫ x : UnitAddTorus (Fin d), q x)‖
          ≤ ‖(∫ x : UnitAddTorus (Fin d), p₀ x) - ∫ x : UnitAddTorus (Fin d), p x‖ *
              ‖∫ x : UnitAddTorus (Fin d), q₀ x‖ +
              ‖∫ x : UnitAddTorus (Fin d), p x‖ *
              ‖(∫ x : UnitAddTorus (Fin d), q₀ x) - ∫ x : UnitAddTorus (Fin d), q x‖ :=
              (norm_add_le _ _).trans (by simp only [norm_mul, le_rfl])
        _ ≤ η * (‖q‖ + 1) + ‖p‖ * η :=
            add_le_add (mul_le_mul hp_diff (hint_le q₀.continuous hq₀_le) (norm_nonneg _) hη_pos.le)
              (mul_le_mul (hint_le p.continuous p.norm_coe_le_norm) hq_diff (norm_nonneg _)
                (norm_nonneg _))
        _ = η * M := by dsimp only [M]; ring
        _ ≤ ε / 6 := hη_le
    rw [dist_eq_norm] at hn ⊢
    let t1 := (∫ x : UnitAddTorus (Fin d), p (f^[n] x) * q x) -
        ∫ x : UnitAddTorus (Fin d), p₀ (f^[n] x) * q₀ x
    let t2 := (∫ x : UnitAddTorus (Fin d), p₀ (f^[n] x) * q₀ x) -
        (∫ x : UnitAddTorus (Fin d), p₀ x) * (∫ x : UnitAddTorus (Fin d), q₀ x)
    let t3 := (∫ x : UnitAddTorus (Fin d), p₀ x) * (∫ x : UnitAddTorus (Fin d), q₀ x) -
        (∫ x : UnitAddTorus (Fin d), p x) * (∫ x : UnitAddTorus (Fin d), q x)
    have hsplit : (∫ x : UnitAddTorus (Fin d), p (f^[n] x) * q x) -
        (∫ x : UnitAddTorus (Fin d), p x) * (∫ x : UnitAddTorus (Fin d), q x) =
        t1 + (t2 + t3) := by dsimp only [t1, t2, t3]; ring
    rw [hsplit]
    have h1 : ‖t1‖ ≤ ε / 6 := hterm1
    have h2 : ‖t2‖ < ε / 3 := hn
    have h3 : ‖t3‖ ≤ ε / 6 := hterm3
    linarith [norm_add_le t1 (t2 + t3), norm_add_le t2 t3, h1, h2, h3]
  rw [Dynamics.isTopologicallyMixing_iff]
  intro U V hU ⟨u₀, hu₀⟩ hV ⟨v₀, hv₀⟩
  obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  obtain ⟨r₂, hr₂, hballV⟩ := Metric.isOpen_iff.mp hV v₀ hv₀
  let φ : C(UnitAddTorus (Fin d), ℝ) := ⟨fun x ↦ max 0 (r₁ - dist x u₀), by fun_prop⟩
  let ψ : C(UnitAddTorus (Fin d), ℝ) := ⟨fun x ↦ max 0 (r₂ - dist x v₀), by fun_prop⟩
  have hφ_pos : 0 < ∫ x : UnitAddTorus (Fin d), φ x :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := u₀)
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ le_max_left _ _)
      (by change max 0 (r₁ - dist u₀ u₀) ≠ 0; rw [dist_self, sub_zero]
          exact (lt_max_of_lt_right hr₁).ne')
  have hψ_pos : 0 < ∫ x : UnitAddTorus (Fin d), ψ x :=
    ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := v₀)
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ le_max_left _ _)
      (by change max 0 (r₂ - dist v₀ v₀) ≠ 0; rw [dist_self, sub_zero]
          exact (lt_max_of_lt_right hr₂).ne')
  let φℂ : C(UnitAddTorus (Fin d), ℂ) := ⟨fun x ↦ (φ x : ℂ), by fun_prop⟩
  let ψℂ : C(UnitAddTorus (Fin d), ℂ) := ⟨fun x ↦ (ψ x : ℂ), by fun_prop⟩
  have htend_re : Filter.Tendsto
      (fun n : ℕ ↦ ∫ x : UnitAddTorus (Fin d), ψ (f^[n] x) * φ x) Filter.atTop
      (𝓝 ((∫ x : UnitAddTorus (Fin d), ψ x) * (∫ x : UnitAddTorus (Fin d), φ x))) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp (hmix_cont ψℂ φℂ)
    have hofReal : ∀ r : UnitAddTorus (Fin d) → ℝ, Continuous r →
        (∫ x : UnitAddTorus (Fin d), (r x : ℂ)) = ((∫ x : UnitAddTorus (Fin d), r x : ℝ) : ℂ) :=
      fun r hr ↦ by
      have hc := Complex.ofRealCLM.integral_comp_comm (μ := MeasureTheory.volume)
        (hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      simpa only [Complex.ofRealCLM_apply] using hc
    have hlhs : ∀ n : ℕ, (∫ x : UnitAddTorus (Fin d), ψℂ (f^[n] x) * φℂ x).re =
        ∫ x : UnitAddTorus (Fin d), ψ (f^[n] x) * φ x := fun n ↦ by
      have heq : (fun x : UnitAddTorus (Fin d) ↦ ψℂ (f^[n] x) * φℂ x) =
          fun x : UnitAddTorus (Fin d) ↦ ((ψ (f^[n] x) * φ x : ℝ) : ℂ) := by
        ext x; simp [ψℂ, φℂ]
      rw [heq, hofReal (fun x ↦ ψ (f^[n] x) * φ x) (by fun_prop), Complex.ofReal_re]
    have hrhs : ((∫ x : UnitAddTorus (Fin d), ψℂ x) * (∫ x : UnitAddTorus (Fin d), φℂ x)).re =
        (∫ x : UnitAddTorus (Fin d), ψ x) * (∫ x : UnitAddTorus (Fin d), φ x) := by
      have h1 : (∫ x : UnitAddTorus (Fin d), ψℂ x) =
          ((∫ x : UnitAddTorus (Fin d), ψ x : ℝ) : ℂ) := hofReal _ ψ.continuous
      have h2 : (∫ x : UnitAddTorus (Fin d), φℂ x) =
          ((∫ x : UnitAddTorus (Fin d), φ x : ℝ) : ℂ) := hofReal _ φ.continuous
      rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
    simpa only [Function.comp_def, hlhs, hrhs] using hre
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend_re.eventually (lt_mem_nhds (mul_pos hψ_pos hφ_pos)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpos_int := hN n hn
  by_contra hempty
  have hzero : ∫ x : UnitAddTorus (Fin d), ψ (f^[n] x) * φ x = 0 := by
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxU : dist x u₀ < r₁
    · have hfxV : f^[n] x ∉ V := fun hmem ↦ hempty ⟨f^[n] x, ⟨x, hballU hxU, rfl⟩, hmem⟩
      have hpsi : ψ (f^[n] x) = 0 :=
        max_eq_left (sub_nonpos.mpr (not_lt.mp fun hlt ↦ hfxV (hballV (Metric.mem_ball.mpr hlt))))
      simp [hpsi]
    · have hphi : φ x = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp hxU))
      simp [hphi]
  linarith

/-- Every toral automorphism admitting a `HyperbolicSplittingOp` on `Fin d → ℝ` has periodic
specification. -/
theorem hyperbolicToralAut_hasPeriodicSpecification {d : ℕ}
    {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (H : HyperbolicSplittingOp (Fin d → ℝ))
    (hH : ∀ v : Fin d → ℝ, H.toEquiv v = (A.map (Int.cast : ℤ → ℝ)).mulVec v) :
    HasPeriodicSpecification (⇑(toralAut hA)) :=
  hasPeriodicSpecification_of_isTopologicalAnosov_isTopologicallyMixing
    ⟨hyperbolicToralAut_isTwoSidedExpansive hA H hH,
      hyperbolicToralAut_hasTwoSidedShadowing hA H hH⟩
    (hyperbolicToralAut_isTopologicallyMixing hA H hH)

private lemma multiset_norm_prod {s : Multiset ℂ} : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_log_prod {s : Multiset ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hprod0 : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 ↦ hs0 0 h0 rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Real.log_mul ha hprod0, ih hs0]

private lemma tendsto_log_norm_pow_sub_one {μ : ℂ} (hμ : ‖μ‖ ≠ 1) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ‖μ ^ n - 1‖ / (n : ℝ)) Filter.atTop
      (𝓝 (if 1 < ‖μ‖ then Real.log ‖μ‖ else 0)) := by
  rcases lt_or_gt_of_ne hμ with hlt | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le))]
    have hpow : Filter.Tendsto (fun n : ℕ ↦ μ ^ n - 1) Filter.atTop (𝓝 (0 - 1)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).sub tendsto_const_nhds
    have hnorm : Filter.Tendsto (fun n : ℕ ↦ ‖μ ^ n - 1‖) Filter.atTop (𝓝 1) := by
      simpa only [zero_sub, norm_neg, norm_one] using hpow.norm
    have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log ‖μ ^ n - 1‖) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
      hlog.mul tendsto_one_div_atTop_nhds_zero_nat
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]
    have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt; linarith
    have hinv_lt : ‖μ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    have hpow : Filter.Tendsto (fun n : ℕ ↦ 1 - (μ⁻¹) ^ n) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hinv_lt)
    have hnorm : Filter.Tendsto (fun n : ℕ ↦ ‖1 - (μ⁻¹) ^ n‖) Filter.atTop (𝓝 1) := by
      simpa only [sub_zero, norm_one] using hpow.norm
    have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log ‖1 - (μ⁻¹) ^ n‖) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ Real.log ‖μ‖ + Real.log ‖1 - (μ⁻¹) ^ n‖ * (1 / (n : ℝ)))
        Filter.atTop (𝓝 (Real.log ‖μ‖)) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (hlog.mul tendsto_one_div_atTop_nhds_zero_nat)
    refine htend.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    have hμn0 : ‖μ‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hμ0)
    have h1_ne : ‖1 - (μ⁻¹) ^ n‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ by
      have hnrm := congrArg norm (sub_eq_zero.mp h).symm
      rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)] at hnrm
      linarith
    have hfac : μ ^ n - 1 = μ ^ n * (1 - (μ⁻¹) ^ n) := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hμ0, one_pow]
    rw [hfac, norm_mul, norm_pow, Real.log_mul hμn0 h1_ne, Real.log_pow, add_div,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), mul_one_div]

private lemma multiset_tendsto_log_norm_pow_sub_one (s : Multiset ℂ)
    (hs : ∀ μ ∈ s, ‖μ‖ ≠ 1) :
    Filter.Tendsto (fun n : ℕ ↦ (s.map (fun μ ↦ Real.log ‖μ ^ n - 1‖ / (n : ℝ))).sum)
      Filter.atTop (𝓝 ((s.filter (fun μ ↦ 1 < ‖μ‖)).map (fun μ ↦ Real.log ‖μ‖)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hadd := (tendsto_log_norm_pow_sub_one (hs a (Multiset.mem_cons_self _ _))).add
      (ih fun μ hμ ↦ hs μ (Multiset.mem_cons_of_mem hμ))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    by_cases hgt : 1 < ‖a‖
    · rw [Multiset.filter_cons_of_pos s hgt, Multiset.map_cons, Multiset.sum_cons]
      simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hgt h] using hadd
    · rw [Multiset.filter_cons_of_neg s hgt]
      simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, zero_add] using hadd

/-- **Pesin / Bowen Entropy Formula for Hyperbolic Toral Automorphisms**: if `A` (`|A.det| = 1`)
admits a `HyperbolicSplittingOp` on `Fin d → ℝ`, then there exists a multiset `Λ` of complex
eigenvalues avoiding the unit circle and satisfying `det (t • I - A) = ∏_{μ ∈ Λ} (t - μ)`,
`det (A ^ n - I) = ∏_{μ ∈ Λ} (μ ^ n - 1)`, and
`coverEntropy (toralAut hA) univ = ∑_{μ ∈ Λ, ‖μ‖ > 1} log ‖μ‖`. -/
theorem hyperbolicToralAut_coverEntropy_eq_sum_log_unstableEigenvalues {d : ℕ}
    {A : _root_.Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (H : HyperbolicSplittingOp (Fin d → ℝ))
    (hH : ∀ v : Fin d → ℝ, H.toEquiv v = (A.map (Int.cast : ℤ → ℝ)).mulVec v) :
    ∃ Λ : Multiset ℂ,
      (∀ t : ℂ, (t • (1 : _root_.Matrix (Fin d) (Fin d) ℂ) - A.map Int.cast).det =
        (Λ.map (fun μ ↦ t - μ)).prod) ∧
      (∀ n : ℕ, ((A.map (Int.cast : ℤ → ℂ)) ^ n - 1).det =
        (Λ.map (fun μ ↦ μ ^ n - 1)).prod) ∧
      (∀ μ ∈ Λ, ‖μ‖ ≠ 1) ∧
      Dynamics.coverEntropy (⇑(toralAut hA)) Set.univ =
        ↑(ENNReal.ofReal ((Λ.filter (fun μ ↦ 1 < ‖μ‖)).map (fun μ ↦ Real.log ‖μ‖)).sum) := by
  let castC := Int.castRingHom ℂ
  let M : _root_.Matrix (Fin d) (Fin d) ℂ := A.map (Int.cast : ℤ → ℂ)
  have hcast : ∀ N : _root_.Matrix (Fin d) (Fin d) ℤ,
      N.map (Int.cast : ℤ → ℂ) = castC.mapMatrix N := fun _ ↦ rfl
  let Λ : Multiset ℂ := M.charpoly.roots
  have hchar_t : ∀ t : ℂ,
      (t • (1 : _root_.Matrix (Fin d) (Fin d) ℂ) - M).det = (Λ.map (fun μ ↦ t - μ)).prod :=
        fun t ↦ by
    have h := _root_.Matrix.det_aeval_eq_prod_roots_charpoly M (Polynomial.C t - Polynomial.X)
    simpa only [Λ, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X] using h
  have hchar_n : ∀ n : ℕ, (M ^ n - 1).det = (Λ.map (fun μ ↦ μ ^ n - 1)).prod := fun n ↦ by
    have h := _root_.Matrix.det_aeval_eq_prod_roots_charpoly M (Polynomial.X ^ n - 1)
    simpa only [Λ, map_sub, Polynomial.aeval_X_pow, map_one, Polynomial.eval_sub,
      Polynomial.eval_X_pow, Polynomial.eval_one] using h
  have hno_unit : ∀ μ ∈ Λ, ‖μ‖ ≠ 1 := fun μ hμ hnorm ↦ by
    have hdet0 : (μ • (1 : _root_.Matrix (Fin d) (Fin d) ℂ) - M).det = 0 := by
      rw [hchar_t μ]; exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨μ, hμ, sub_self μ⟩)
    obtain ⟨v, hv_ne, hv0⟩ := (_root_.Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
    have hMv : M.mulVec v = μ • v := by
      rw [_root_.Matrix.sub_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec,
        sub_eq_zero] at hv0
      exact hv0.symm
    have hM_pow : ∀ (n : ℕ), (M ^ n).mulVec v = (μ ^ n) • v := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← _root_.Matrix.mulVec_mulVec, hMv, _root_.Matrix.mulVec_smul, ih,
          smul_smul, pow_succ']
    have hμ0 : μ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
    have hMinv : (A⁻¹.map (Int.cast : ℤ → ℂ)).mulVec v = μ⁻¹ • v := by
      have hm_inv2 : (A⁻¹.map (Int.cast : ℤ → ℂ)) * M = 1 := by
        rw [hcast A⁻¹, show M = castC.mapMatrix A from rfl, ← map_mul,
          _root_.Matrix.nonsing_inv_mul _ (isUnit_det_of_abs_det_eq_one hA), map_one]
      calc (A⁻¹.map (Int.cast : ℤ → ℂ)).mulVec v
          = (A⁻¹.map (Int.cast : ℤ → ℂ)).mulVec (μ⁻¹ • (M.mulVec v)) := by
              rw [hMv, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
        _ = μ⁻¹ • (((A⁻¹.map (Int.cast : ℤ → ℂ)) * M).mulVec v) := by
              rw [_root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_mulVec]
        _ = μ⁻¹ • v := by rw [hm_inv2, _root_.Matrix.one_mulVec]
    have hMinv_pow : ∀ (n : ℕ), ((A⁻¹ ^ n).map (Int.cast : ℤ → ℂ)).mulVec v = ((μ⁻¹) ^ n) • v :=
      fun n ↦ by
        induction n with
        | zero => simp [hcast]
        | succ n ih =>
          rw [pow_succ, hcast, map_mul, ← hcast, ← hcast, ← _root_.Matrix.mulVec_mulVec, hMinv,
            _root_.Matrix.mulVec_smul, ih, smul_smul, pow_succ']
    have hpow := hyperbolicSplittingOp_mulVec_zpow hA H hH
    have hcomp_bd : ∀ (L : ℂ →+ ℝ), (∀ z : ℂ, |L z| ≤ ‖z‖) →
        (∀ (m : ℤ) (z : ℂ), L ((m : ℂ) * z) = (m : ℝ) * L z) →
        ∀ k : ℤ, ‖(H.toEquiv.toHomeomorph ^ k) (fun i ↦ L (v i))‖ ≤ ‖v‖ := fun L hL_le hL_mul k ↦ by
      have hL_sum : ∀ (s : Finset (Fin d)) (g : Fin d → ℂ), L (∑ j ∈ s, g j) = ∑ j ∈ s, L (g j) :=
        fun s g ↦ map_sum L g s
      have hcoord : ∀ i : Fin d,
          ((H.toEquiv.toHomeomorph ^ k) (fun j ↦ L (v j))) i = L ((μ ^ k) * v i) := by
        rcases Int.natAbs_eq k with hk | hk <;> rw [hk]
        · intro i; rw [hpow.1 k.natAbs (fun j ↦ L (v j))]
          have hc := congrFun (hM_pow k.natAbs) i
          have hMp : M ^ k.natAbs = (A ^ k.natAbs).map (Int.cast : ℤ → ℂ) := by
            rw [show M = castC.mapMatrix A from rfl, ← map_pow]; rfl
          rw [hMp] at hc
          simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply, Pi.smul_apply,
            smul_eq_mul, zpow_natCast] at hc ⊢
          rw [← hc, hL_sum]; refine Finset.sum_congr rfl fun j _ ↦ (hL_mul _ _).symm
        · intro i; rw [hpow.2 k.natAbs (fun j ↦ L (v j))]
          have hc := congrFun (hMinv_pow k.natAbs) i
          simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply, Pi.smul_apply,
            smul_eq_mul, zpow_neg, zpow_natCast, inv_pow] at hc ⊢
          rw [← hc, hL_sum]; refine Finset.sum_congr rfl fun j _ ↦ (hL_mul _ _).symm
      rcases isEmpty_or_nonempty (Fin d) with _ | _
      · exact absurd (Subsingleton.elim v 0) hv_ne
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i; rw [hcoord i, Real.norm_eq_abs]
        calc |L ((μ ^ k) * v i)| ≤ ‖(μ ^ k) * v i‖ := hL_le _
          _ = ‖μ ^ k‖ * ‖v i‖ := norm_mul _ _
          _ = 1 * ‖v i‖ := by rw [norm_zpow, hnorm, one_zpow]
          _ ≤ ‖v‖ := by rw [one_mul]; exact norm_le_pi_norm v i
    have hre0 := hyperbolicSplittingOp_zpow_bounded_eq_zero H
      (hcomp_bd Complex.reAddGroupHom Complex.abs_re_le_norm fun m z ↦ by simp)
    have him0 := hyperbolicSplittingOp_zpow_bounded_eq_zero H
      (hcomp_bd Complex.imAddGroupHom Complex.abs_im_le_norm fun m z ↦ by simp)
    apply hv_ne; ext i
    exact Complex.ext (by simpa using congrFun hre0 i) (by simpa using congrFun him0 i)
  have hbowen := bowenSpecification_periodicGrowth_eq_topEnt
    (hyperbolicToralAut_isTwoSidedExpansive hA H hH)
    (hyperbolicToralAut_hasPeriodicSpecification hA H hH)
  have htend_det : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (((A ^ n - 1).det.natAbs : ℝ)) / (n : ℝ)) Filter.atTop
      (𝓝 ((Λ.filter (fun μ ↦ 1 < ‖μ‖)).map (fun μ ↦ Real.log ‖μ‖)).sum) := by
    have hcongr : (fun n : ℕ ↦ Real.log (((A ^ n - 1).det.natAbs : ℝ)) / (n : ℝ)) =ᶠ[Filter.atTop]
        (fun n : ℕ ↦ (Λ.map (fun μ ↦ Real.log ‖μ ^ n - 1‖ / (n : ℝ))).sum) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        dsimp only
        have hdet_ne := (hyperbolicToralAut_det_one_sub_pow_ne_zero hA H hH hn).1
        have hnat : ((A ^ n - 1).det.natAbs : ℝ) = ‖((A ^ n - 1).det : ℂ)‖ := by
          rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hmap_det : ((A ^ n - 1).det : ℂ) = (M ^ n - 1).det := by
          have hm := ((Int.castRingHom ℂ).map_det (A ^ n - 1)).symm
          rw [map_sub, map_pow, map_one, RingHom.mapMatrix_apply] at hm
          exact hm.symm
        rw [hnat, hmap_det, hchar_n n, multiset_norm_prod]
        have hne0 : ∀ x ∈ (Λ.map (fun μ ↦ μ ^ n - 1)).map norm, x ≠ 0 := fun x hx ↦ by
          rw [Multiset.map_map] at hx
          obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
          intro h0; dsimp only [Function.comp_def] at h0; rw [norm_eq_zero] at h0
          have hprod0 : (Λ.map (fun ν ↦ ν ^ n - 1)).prod = 0 :=
            Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨μ, hμ, h0⟩)
          rw [← hchar_n n, ← hmap_det] at hprod0
          exact hdet_ne (Int.cast_eq_zero.mp hprod0)
        rw [multiset_log_prod hne0, Multiset.map_map, Multiset.map_map]
        have hsum_div : ∀ (s : Multiset ℂ) (g : ℂ → ℝ),
            (s.map g).sum / (n : ℝ) = (s.map fun x ↦ g x / (n : ℝ)).sum := fun s g ↦ by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih => simp [add_div, ih]
        exact hsum_div Λ _⟩
    exact (multiset_tendsto_log_norm_pow_sub_one Λ hno_unit).congr' hcongr.symm
  have htend_fix_det : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (((A ^ n - 1).det.natAbs : ℝ)) / (n : ℝ)) Filter.atTop
      (𝓝 (Dynamics.coverEntropy (⇑(toralAut hA)) Set.univ).toReal) :=
    hbowen.2.2.2.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [(hyperbolicToralAut_periodicCard_absDetMinusI hA
        (hyperbolicToralAut_det_one_sub_pow_ne_zero hA H hH hn).1).2]⟩)
  have htoReal := tendsto_nhds_unique htend_fix_det htend_det
  have hS_nn : 0 ≤ ((Λ.filter (fun μ ↦ 1 < ‖μ‖)).map (fun μ ↦ Real.log ‖μ‖)).sum := by
    rw [← htoReal]; exact EReal.toReal_nonneg (Dynamics.coverEntropy_nonneg _ Set.univ_nonempty)
  have hcoe : Dynamics.coverEntropy (⇑(toralAut hA)) Set.univ =
      ((Dynamics.coverEntropy (⇑(toralAut hA)) Set.univ).toReal : EReal) :=
    (EReal.coe_toReal hbowen.2.2.1.ne
      (lt_of_lt_of_le EReal.bot_lt_zero
        (Dynamics.coverEntropy_nonneg _ Set.univ_nonempty)).ne').symm
  refine ⟨Λ, hchar_t, hchar_n, hno_unit, ?_⟩
  rw [hcoe, htoReal, EReal.coe_ennreal_ofReal, max_eq_left hS_nn]

end HyperbolicToralAutomorphisms

/-! ### Part 5: Arnold's Cat Map and Negative Sharpness Witnesses -/

section ArnoldCatAndSharpness

/-- **Arnold's Cat Map Witness**: the hyperbolic toral automorphism `TauCeti.catMap`
(`!![2, 1; 1, 1]`) on `Fin 2 → AddCircle (1 : ℝ)` coincides with `hyperbolicToralHomeomorph` and
`toralAut`, is topological Anosov, topologically mixing, satisfies periodic specification, has
periodic counts `(TauCeti.catMap ^ n - 1).det.natAbs`, and has exact positive topological entropy
`log (((1 + √5) / 2) ^ 2)`. -/
private theorem arnoldCatMap_logGoldenSqEntropy_witness :
    let A := TauCeti.catMap
    let f := hyperbolicToralHomeomorph
      (a := 2) (b := 1) (c := 1) (d := 1) (by decide)
    A = hyperbolicToralMatrix 2 1 1 1 ∧
      (∀ hA : |A.det| = 1, toralAut hA = f) ∧
      Dynamics.IsTopologicalAnosov f ∧
      Dynamics.IsTopologicallyMixing (⇑f) ∧
      HasPeriodicSpecification (⇑f) ∧
      (∀ n : ℕ, 1 ≤ n →
        (Function.fixedPoints ((⇑f)^[n])).ncard = (A ^ n - 1).det.natAbs) ∧
      Dynamics.coverEntropy (⇑f) Set.univ =
        ENNReal.log (ENNReal.ofReal (((1 + Real.sqrt 5) / 2) ^ 2)) ∧
      0 < Dynamics.coverEntropy (⇑f) Set.univ := by
  let A := TauCeti.catMap
  have hA_mat : A = hyperbolicToralMatrix 2 1 1 1 := by
    dsimp only [A]
    rw [TauCeti.catMap_def, hyperbolicToralMatrix_def]
  have hA : |A.det| = 1 := by dsimp only [A]; rw [TauCeti.det_catMap]; decide
  have hf_eq : toralAut hA = hyperbolicToralHomeomorph
      (a := 2) (b := 1) (c := 1) (d := 1) (by decide) := by
    refine Homeomorph.ext fun x ↦ ?_
    obtain ⟨v, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
    rw [← toralAut_semiconj,
      ← hyperbolicToralHomeomorph_semiconj (by decide) v]
    ext i
    rw [hyperbolicToralCLE_apply]
    fin_cases i <;> simp [A, TauCeti.catMap_def, _root_.Matrix.mulVec, dotProduct]
  have hf_eq_all : ∀ h : |A.det| = 1, toralAut h =
      hyperbolicToralHomeomorph
        (a := 2) (b := 1) (c := 1) (d := 1) (by decide) := fun h ↦ by
    rw [Subsingleton.elim h hA]; exact hf_eq
  let H := arnoldCatSplittingOp
  have hH : ∀ v : Fin 2 → ℝ, H.toEquiv v = (A.map (Int.cast : ℤ → ℝ)).mulVec v := fun v ↦ by
    dsimp only [H]
    rw [arnoldCatSplittingOp_toEquiv,
      hyperbolicToralCLE_apply]
    ext i; fin_cases i <;>
      simp [A, TauCeti.catMap_def, _root_.Matrix.mulVec, dotProduct]
  have hcard : ∀ n : ℕ, 1 ≤ n →
      (Function.fixedPoints ((⇑(toralAut hA))^[n])).ncard = (A ^ n - 1).det.natAbs := fun n hn ↦ by
    have hdet1 : (1 - A ^ n).det ≠ 0 := (TauCeti.det_one_sub_catMap_pow_neg (by omega)).ne
    have hdet_ne : (A ^ n - 1).det ≠ 0 := by
      rw [show 1 - A ^ n = -(A ^ n - 1) from (neg_sub _ _).symm, _root_.Matrix.det_neg] at hdet1
      exact right_ne_zero_of_mul hdet1
    exact (hyperbolicToralAut_periodicCard_absDetMinusI hA hdet_ne).2
  obtain ⟨Λ, hchar_t, _, _, hent⟩ :=
    hyperbolicToralAut_coverEntropy_eq_sum_log_unstableEigenvalues hA H hH
  let lam₁ : ℝ := (3 + Real.sqrt 5) / 2
  let lam₂ : ℝ := (3 - Real.sqrt 5) / 2
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt2 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_lt3 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlam1_gt : 1 < lam₁ := by dsimp only [lam₁]; linarith
  have hlam2_pos : 0 < lam₂ := by dsimp only [lam₂]; linarith
  have hlam2_lt : lam₂ < 1 := by dsimp only [lam₂]; linarith
  have hgolden_sq : ((1 + Real.sqrt 5) / 2) ^ 2 = lam₁ := by dsimp only [lam₁]; nlinarith [hsq5]
  have hpoly_eq : ∀ t : ℂ, (t - (lam₁ : ℂ)) * (t - (lam₂ : ℂ)) =
      (Λ.map (fun μ ↦ t - μ)).prod := fun t ↦ by
    rw [← hchar_t t]
    have hM2 : (t • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) - A.map Int.cast).det =
        t ^ 2 - 3 * t + 1 := by
      rw [_root_.Matrix.det_fin_two]
      simp [A, TauCeti.catMap_def]; ring
    rw [hM2]
    have hsum : (lam₁ : ℂ) + (lam₂ : ℂ) = 3 := by
      exact_mod_cast show lam₁ + lam₂ = 3 by dsimp only [lam₁, lam₂]; ring
    have hprod : (lam₁ : ℂ) * (lam₂ : ℂ) = 1 := by
      exact_mod_cast show lam₁ * lam₂ = 1 by dsimp only [lam₁, lam₂]; nlinarith [hsq5]
    calc (t - (lam₁ : ℂ)) * (t - (lam₂ : ℂ))
        = t ^ 2 - ((lam₁ : ℂ) + (lam₂ : ℂ)) * t + (lam₁ : ℂ) * (lam₂ : ℂ) := by ring
      _ = t ^ 2 - 3 * t + 1 := by rw [hsum, hprod]
  have hΛ_eq : Λ = {(lam₁ : ℂ), (lam₂ : ℂ)} := by
    have hCpoly : (Polynomial.X - Polynomial.C (lam₁ : ℂ)) *
        (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
        (Λ.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod := by
      apply Polynomial.funext; intro t
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
      exact hpoly_eq t
    have hroots := congrArg Polynomial.roots hCpoly
    rw [Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hroots
    have hprod_roots : ∀ s : Multiset ℂ,
        (s.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod.roots = s := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have hne_s : (Polynomial.X - Polynomial.C a) *
            (s.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod ≠ 0 :=
          mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Multiset.prod_ne_zero fun hmem ↦ by
            obtain ⟨μ, _, h0⟩ := Multiset.mem_map.mp hmem; exact Polynomial.X_sub_C_ne_zero μ h0)
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hne_s,
          Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]
    rw [hprod_roots Λ] at hroots
    simpa [Multiset.singleton_add] using hroots.symm
  have hsum_log : ((Λ.filter (fun μ ↦ 1 < ‖μ‖)).map (fun μ ↦ Real.log ‖μ‖)).sum =
      Real.log (((1 + Real.sqrt 5) / 2) ^ 2) := by
    rw [hΛ_eq]
    have hn1 : 1 < ‖(lam₁ : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hlam1_gt
    have hn2 : ¬ 1 < ‖(lam₂ : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlam2_pos.le]; exact not_lt.mpr hlam2_lt.le
    rw [show ({(lam₁ : ℂ), (lam₂ : ℂ)} : Multiset ℂ) = (lam₁ : ℂ) ::ₘ {(lam₂ : ℂ)} from rfl,
      Multiset.filter_cons_of_pos {(lam₂ : ℂ)} hn1, Multiset.filter_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn2), Multiset.map_cons, Multiset.empty_eq_zero,
      Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ lam₁), hgolden_sq]
  have hent_eq : Dynamics.coverEntropy (⇑(toralAut hA)) Set.univ =
      ENNReal.log (ENNReal.ofReal (((1 + Real.sqrt 5) / 2) ^ 2)) := by
    rw [hent, hsum_log, ENNReal.log_ofReal_of_pos (by rw [hgolden_sq]; positivity),
      EReal.coe_ennreal_ofReal,
      max_eq_left (Real.log_nonneg (by rw [hgolden_sq]; exact hlam1_gt.le))]
  have hent_pos : 0 < Dynamics.coverEntropy (⇑(toralAut hA)) Set.univ := by
    rw [hent_eq, ENNReal.log_ofReal_of_pos (by rw [hgolden_sq]; positivity)]
    exact_mod_cast Real.log_pos (by rw [hgolden_sq]; exact hlam1_gt)
  refine ⟨hA_mat, hf_eq_all, ?_⟩
  rw [← hf_eq]
  exact ⟨⟨hyperbolicToralAut_isTwoSidedExpansive hA H hH,
      hyperbolicToralAut_hasTwoSidedShadowing hA H hH⟩,
    hyperbolicToralAut_isTopologicallyMixing hA H hH,
    hyperbolicToralAut_hasPeriodicSpecification hA H hH, hcard, hent_eq, hent_pos⟩

/-- Negative sharpness witness: the identity homeomorphism on the 2-torus is not two-sided
expansive. -/
private theorem not_isTwoSidedExpansive_toralId_witness :
    ¬ Dynamics.IsTwoSidedExpansive (Homeomorph.refl (Fin 2 → AddCircle (1 : ℝ))) :=
  Dynamics.not_isTwoSidedExpansive_refl (M := Fin 2 → AddCircle (1 : ℝ))

/-- Negative sharpness witness: the identity map on the 2-torus does not satisfy periodic
specification. -/
private theorem not_hasPeriodicSpecification_toralId_witness :
    ¬ HasPeriodicSpecification (⇑(Homeomorph.refl (Fin 2 → AddCircle (1 : ℝ)))) := fun h ↦
  Dynamics.not_hasSpecification_id (X := Fin 2 → AddCircle (1 : ℝ)) h.hasSpecification

end ArnoldCatAndSharpness

end PaperLib.Dynamics.Anosov.HyperbolicToralEntropy
