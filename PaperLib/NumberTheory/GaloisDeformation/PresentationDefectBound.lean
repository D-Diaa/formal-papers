module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polarized Archimedean Invariants, Greenberg-Wiles Duality, and Presentation Defect Bounds

Classical linear-algebraic, cohomological, and power-series presentation foundations for
polarized global Galois deformation rings over totally real number fields, following
A. Wiles (1995), Annals of Mathematics (2) 141, Proposition 1.6, G. Boeckle (1999), Journal
fuer die reine und angewandte Mathematik 509, and L. Clozel, M. Harris, and R. Taylor (2008),
Publications Mathematiques de l'IHES 108, Corollary 2.2.12 and Proposition 2.3.5.

## Main declarations

- Polarized archimedean adjoint invariants: oddArchInvolution, skewAdjointSubmod,
  symmAdjointSubmod, polarizedAdjointSubmod, polarizedEquivSkewOfSymm,
  polarizedEquivSymmOfSkew, isCompl_skew_symmAdjoint, finrank_skewAdjointSubmod,
  finrank_symmAdjointSubmod, oddArchTotalFinrank_eq, evenArchTotalFinrank_eq.
- Local Tate orthogonality and Greenberg-Wiles Poitou-Tate duality: tateOrthogonal,
  IsPerfectLocalTate, finrank_add_tateOrthogonal, finrank_inf_sub_orth_inf,
  GlobalSelmerComplex, globalSelmerSubmod, dualSelmerSubmod, IsPoitouTateExact,
  greenberg_wiles_duality.
- T-framing fibers, power-series hull presentations, and Taylor-Wiles dimension balance:
  scalarDiagMap, scalarDiagSubmod, finrank_tFramingQuotient, cht_presentation_balance_gen,
  cht_presentation_balance_odd, cht_crystalline_selmer_zero, cht_tw_krull_dim_match,
  hullRelationIdeal, hullQuotMk, hullQuotLift, hullAugmentAlgHom.
- Ground realizations and sharpness obstructions: canonicalBalancedSelmer,
  modThreeQuadSelmer, modFiveProperSelmer, quadModThreeRels, evenPolarization_defect_neg,
  evenPolarization_patching_lt, dualInvariant_strict_drop, obstructedDualSelmer.
-/

@[expose] public section

open scoped BigOperators

namespace NumberTheory.GaloisDeformation.PresentationDefectBound

universe u v w

/-! ### 1. Polarized Archimedean Adjoint Invariants and Totally Real Sums -/

/-- Over any field of characteristic zero, the scalar two is invertible and nonzero. -/
theorem two_ne_zero_of_charZero {k : Type u} [Field k] [CharZero k] : (2 : k) ≠ 0 := two_ne_zero
/-- Over the prime residue field modulo an odd prime l at least three, two is nonzero. -/
theorem two_ne_zero_zmod_of_three_le {l : ℕ} [Fact l.Prime] (hl : 3 ≤ l) : (2 : ZMod l) ≠ 0 := by
  intro h2
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 l).mp (by simpa))
  omega
/-- Twice the binomial coefficient n choose two plus n equals n squared for every n. -/
theorem two_mul_choose_two_add (n : ℕ) : 2 * Nat.choose n 2 + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [show Nat.choose (m + 1) 2 = Nat.choose m 2 + m by
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]]
    calc 2 * (Nat.choose m 2 + m) + (m + 1) = (2 * Nat.choose m 2 + m) + 2 * m + 1 := by ring
      _ = m ^ 2 + 2 * m + 1 := by rw [ih]
      _ = (m + 1) ^ 2 := by ring
private theorem choose_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Nat.choose n 2 :=
  Nat.choose_pos hn
private theorem eq_zero_of_eq_neg_self {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {x : k} (hx : x = -x) : x = 0 := by
  have hsum : (2 : k) * x = 0 := by
    rw [two_mul]
    nth_rw 2 [hx]
    exact add_neg_cancel x
  exact (mul_eq_zero.mp hsum).resolve_left h2
/-- Negative-transpose involution on n by n matrices over k modeling odd complex conjugation. -/
def oddArchInvolution (n : ℕ) (k : Type u) [Ring k] :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun X := -X.transpose
  map_add' X Y := by rw [Matrix.transpose_add, neg_add]
  map_smul' r X := by rw [Matrix.transpose_smul, RingHom.id_apply, smul_neg]
/-- Explicit matrix evaluation of the negative-transpose archimedean involution. -/
@[scoped simp]
theorem oddArchInvolution_apply (n : ℕ) (k : Type u) [Ring k] (X : Matrix (Fin n) (Fin n) k) :
    oddArchInvolution n k X = -X.transpose := rfl
/-- Applying the negative-transpose archimedean involution twice yields the original matrix. -/
theorem oddArchInvolution_involutive (n : ℕ) (k : Type u) [Ring k] :
    Function.Involutive (oddArchInvolution n k) := fun X ↦ by
  rw [oddArchInvolution_apply, oddArchInvolution_apply, Matrix.transpose_neg, neg_neg,
    Matrix.transpose_transpose]
/-- The negative-transpose archimedean involution preserves the matrix Lie commutator bracket. -/
theorem oddArchInvolution_lieBracket {n : ℕ} {k : Type u} [CommRing k]
    (X Y : Matrix (Fin n) (Fin n) k) :
    oddArchInvolution n k (X * Y - Y * X) =
      oddArchInvolution n k X * oddArchInvolution n k Y -
        oddArchInvolution n k Y * oddArchInvolution n k X := by
  rw [oddArchInvolution_apply, oddArchInvolution_apply, oddArchInvolution_apply,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_mul_neg,
    neg_mul_neg, neg_sub]
/-- Skew-symmetric n by n matrices over k, forming odd-polarized archimedean invariants. -/
def skewAdjointSubmod (n : ℕ) (k : Type u) [Ring k] :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {X : Matrix (Fin n) (Fin n) k | X.transpose = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose = -(X + Y)
    rw [Matrix.transpose_add, hX, hY, neg_add]
  zero_mem' := by
    change (0 : Matrix (Fin n) (Fin n) k).transpose = -0
    rw [Matrix.transpose_zero, neg_zero]
  smul_mem' r {X} hX := by
    change (r • X).transpose = -(r • X)
    rw [Matrix.transpose_smul, hX, smul_neg]
/-- Membership in the skew-symmetric adjoint submodule means transpose equals negation. -/
@[scoped simp]
theorem mem_skewAdjointSubmod {n : ℕ} {k : Type u} [Ring k] {X : Matrix (Fin n) (Fin n) k} :
    X ∈ skewAdjointSubmod n k ↔ X.transpose = -X := Iff.rfl
/-- A matrix lies in the skew-symmetric submodule iff fixed by the odd archimedean involution. -/
theorem mem_skewAdjoint_iff_fixed {n : ℕ} {k : Type u} [Ring k] (X : Matrix (Fin n) (Fin n) k) :
    X ∈ skewAdjointSubmod n k ↔ oddArchInvolution n k X = X := by
  rw [mem_skewAdjointSubmod, oddArchInvolution_apply]
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ neg_eq_iff_eq_neg.mp h⟩
/-- Symmetric n by n matrices over k, forming even-polarized archimedean invariants. -/
def symmAdjointSubmod (n : ℕ) (k : Type u) [Ring k] :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {X : Matrix (Fin n) (Fin n) k | X.transpose = X}
  add_mem' {X Y} hX hY := (Matrix.transpose_add X Y).trans (congrArg₂ (· + ·) hX hY)
  zero_mem' := Matrix.transpose_zero
  smul_mem' r {X} hX := (Matrix.transpose_smul r X).trans (congrArg (r • ·) hX)
/-- Membership in the symmetric adjoint submodule means invariance under matrix transpose. -/
@[scoped simp]
theorem mem_symmAdjointSubmod {n : ℕ} {k : Type u} [Ring k] {X : Matrix (Fin n) (Fin n) k} :
    X ∈ symmAdjointSubmod n k ↔ X.transpose = X := Iff.rfl
/-- Twisted polarized adjoint invariants fixed under X maps to minus J times X transpose J inv. -/
def polarizedAdjointSubmod {n : ℕ} {k : Type u} [CommRing k]
    (J : Matrix.GeneralLinearGroup (Fin n) k) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {X : Matrix (Fin n) (Fin n) k | -(J.val * X.transpose * J⁻¹.val) = X}
  add_mem' {X Y} hX hY := by
    change -(J.val * (X + Y).transpose * J⁻¹.val) = X + Y
    rw [Matrix.transpose_add, mul_add, add_mul, neg_add, hX, hY]
  zero_mem' := by
    change -(J.val * (0 : Matrix (Fin n) (Fin n) k).transpose * J⁻¹.val) = 0
    simp
  smul_mem' r {X} hX := by
    change -(J.val * (r • X).transpose * J⁻¹.val) = r • X
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, hX]
/-- Membership criterion for the J-twisted polarized adjoint invariant submodule. -/
@[scoped simp]
theorem mem_polarizedAdjointSubmod {n : ℕ} {k : Type u} [CommRing k]
    {J : Matrix.GeneralLinearGroup (Fin n) k} {X : Matrix (Fin n) (Fin n) k} :
    X ∈ polarizedAdjointSubmod J ↔ -(J.val * X.transpose * J⁻¹.val) = X := Iff.rfl
private theorem gl_mul_inv {n : ℕ} {k : Type u} [CommRing k]
    (J : Matrix.GeneralLinearGroup (Fin n) k) :
    J.val * J⁻¹.val = 1 ∧ J⁻¹.val * J.val = 1 :=
  ⟨by rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
    by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
/-- Symmetric invertible J identifies J-polarized invariants with skew-symmetric matrices. -/
def polarizedEquivSkewOfSymm {n : ℕ} {k : Type u} [CommRing k]
    (J : Matrix.GeneralLinearGroup (Fin n) k) (hJ : J.val.transpose = J.val) :
    polarizedAdjointSubmod J ≃ₗ[k] skewAdjointSubmod n k where
  toFun X := ⟨X.1 * J.val, by
    rw [mem_skewAdjointSubmod, Matrix.transpose_mul, hJ]
    calc J.val * X.1.transpose = J.val * X.1.transpose * (J⁻¹.val * J.val) := by
          rw [(gl_mul_inv J).2, Matrix.mul_one]
      _ = (-(-(J.val * X.1.transpose * J⁻¹.val))) * J.val := by
          rw [neg_neg]
          simp only [Matrix.mul_assoc]
      _ = -(X.1 * J.val) := by rw [X.2, neg_mul]⟩
  invFun Y := ⟨Y.1 * J⁻¹.val, by
    have h1 : (J⁻¹.val).transpose * J.val = 1 := by
      rw [← hJ, ← Matrix.transpose_mul, (gl_mul_inv J).1, Matrix.transpose_one]
    have hJinvT : (J⁻¹.val).transpose = J⁻¹.val := by
      rw [← Matrix.mul_one (J⁻¹.val).transpose, ← (gl_mul_inv J).1, ← Matrix.mul_assoc, h1,
        Matrix.one_mul]
    rw [mem_polarizedAdjointSubmod, Matrix.transpose_mul, hJinvT]
    calc -(J.val * (J⁻¹.val * Y.1.transpose) * J⁻¹.val)
        = -((J.val * J⁻¹.val) * Y.1.transpose * J⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = Y.1 * J⁻¹.val := by rw [(gl_mul_inv J).1, Matrix.one_mul, Y.2, neg_mul, neg_neg]⟩
  map_add' X Y := Subtype.ext (add_mul X.1 Y.1 J.val)
  map_smul' r X := Subtype.ext (Matrix.smul_mul r X.1 J.val)
  left_inv X := Subtype.ext <| by
    change X.1 * J.val * J⁻¹.val = X.1
    rw [Matrix.mul_assoc, (gl_mul_inv J).1, Matrix.mul_one]
  right_inv Y := Subtype.ext <| by
    change Y.1 * J⁻¹.val * J.val = Y.1
    rw [Matrix.mul_assoc, (gl_mul_inv J).2, Matrix.mul_one]
/-- Inverse of polarizedEquivSkewOfSymm recovers Y after right multiplication by J. -/
theorem polarizedEquivSkew_symm_mul {n : ℕ} {k : Type u} [CommRing k]
    (J : Matrix.GeneralLinearGroup (Fin n) k) (hJ : J.val.transpose = J.val)
    (Y : skewAdjointSubmod n k) :
    ((polarizedEquivSkewOfSymm J hJ).symm Y).1 * J.val = Y.1 :=
  congrArg Subtype.val ((polarizedEquivSkewOfSymm J hJ).apply_symm_apply Y)
/-- Skew-symmetric invertible J identifies J-polarized invariants with symmetric matrices. -/
def polarizedEquivSymmOfSkew {n : ℕ} {k : Type u} [CommRing k]
    (J : Matrix.GeneralLinearGroup (Fin n) k) (hJ : J.val.transpose = -J.val) :
    polarizedAdjointSubmod J ≃ₗ[k] symmAdjointSubmod n k where
  toFun X := ⟨X.1 * J.val, by
    rw [mem_symmAdjointSubmod, Matrix.transpose_mul, hJ, neg_mul]
    calc -(J.val * X.1.transpose) = -(J.val * X.1.transpose * (J⁻¹.val * J.val)) := by
          rw [(gl_mul_inv J).2, Matrix.mul_one]
      _ = (-(J.val * X.1.transpose * J⁻¹.val)) * J.val := by simp only [Matrix.mul_assoc, neg_mul]
      _ = X.1 * J.val := by rw [X.2]⟩
  invFun Y := ⟨Y.1 * J⁻¹.val, by
    have h1 : (J.val * J⁻¹.val).transpose = 1 := by rw [(gl_mul_inv J).1, Matrix.transpose_one]
    rw [Matrix.transpose_mul, hJ, mul_neg] at h1
    have hJinvT : (J⁻¹.val).transpose = -J⁻¹.val := by
      rw [← Matrix.mul_one (J⁻¹.val).transpose, ← (gl_mul_inv J).1, ← Matrix.mul_assoc,
        neg_eq_iff_eq_neg.mp h1, neg_one_mul]
    rw [mem_polarizedAdjointSubmod, Matrix.transpose_mul, hJinvT, neg_mul]
    calc -(J.val * -(J⁻¹.val * Y.1.transpose) * J⁻¹.val)
        = (J.val * J⁻¹.val) * Y.1.transpose * J⁻¹.val := by
            simp only [Matrix.mul_assoc, mul_neg, neg_mul, neg_neg]
      _ = Y.1 * J⁻¹.val := by rw [(gl_mul_inv J).1, Matrix.one_mul, Y.2]⟩
  map_add' X Y := Subtype.ext (add_mul X.1 Y.1 J.val)
  map_smul' r X := Subtype.ext (Matrix.smul_mul r X.1 J.val)
  left_inv X := Subtype.ext <| by
    change X.1 * J.val * J⁻¹.val = X.1
    rw [Matrix.mul_assoc, (gl_mul_inv J).1, Matrix.mul_one]
  right_inv Y := Subtype.ext <| by
    change Y.1 * J⁻¹.val * J.val = Y.1
    rw [Matrix.mul_assoc, (gl_mul_inv J).2, Matrix.mul_one]
/-- Inverse of polarizedEquivSymmOfSkew recovers Y after right multiplication by J. -/
theorem polarizedEquivSymm_symm_mul {n : ℕ} {k : Type u} [CommRing k]
    (J : Matrix.GeneralLinearGroup (Fin n) k) (hJ : J.val.transpose = -J.val)
    (Y : symmAdjointSubmod n k) :
    ((polarizedEquivSymmOfSkew J hJ).symm Y).1 * J.val = Y.1 :=
  congrArg Subtype.val ((polarizedEquivSymmOfSkew J hJ).apply_symm_apply Y)
/-- When two is invertible in k, skew-symmetric and symmetric matrices are complementary. -/
theorem isCompl_skew_symmAdjoint {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    IsCompl (skewAdjointSubmod n k) (symmAdjointSubmod n k) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext X
    simp only [Submodule.mem_inf, mem_skewAdjointSubmod, mem_symmAdjointSubmod, Submodule.mem_bot]
    exact ⟨fun ⟨hsk, hsy⟩ ↦ Matrix.ext fun i j ↦
      eq_zero_of_eq_neg_self h2 (congrFun (congrFun (hsy.symm.trans hsk) i) j),
      fun h0 ↦ h0.symm ▸ ⟨(skewAdjointSubmod n k).zero_mem, (symmAdjointSubmod n k).zero_mem⟩⟩
  · ext X
    simp only [Submodule.mem_top, iff_true]
    let c : k := (2 : k)⁻¹
    have hskew : c • (X - X.transpose) ∈ skewAdjointSubmod n k := by
      change (c • (X - X.transpose)).transpose = -(c • (X - X.transpose))
      rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
        ← smul_neg, neg_sub]
    have hsymm : c • (X + X.transpose) ∈ symmAdjointSubmod n k := by
      change (c • (X + X.transpose)).transpose = c • (X + X.transpose)
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    have hsum : c • (X - X.transpose) + c • (X + X.transpose) = X := Matrix.ext fun i j ↦ by
      calc (2 : k)⁻¹ * (X i j - X j i) + (2 : k)⁻¹ * (X i j + X j i)
          = ((2 : k)⁻¹ * 2) * X i j := by ring
        _ = X i j := by rw [inv_mul_cancel₀ h2, one_mul]
    exact hsum ▸ Submodule.add_mem_sup hskew hsymm
/-- Skew-symmetric and symmetric matrix submodules span the full matrix algebra when 2 != 0. -/
theorem sup_skew_symmAdjoint_eq_top {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    skewAdjointSubmod n k ⊔ symmAdjointSubmod n k = ⊤ :=
  (isCompl_skew_symmAdjoint h2 n).sup_eq_top
/-- Index pairs (i, j) in Fin n times Fin n with i strictly less than j above the diagonal. -/
def StrictUpperIdx (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }
/-- Finite enumeration instance for strictly upper-triangular matrix coordinate pairs. -/
scoped instance instFintypeStrictUpperIdx (n : ℕ) : Fintype (StrictUpperIdx n) :=
  Subtype.fintype (fun p : Fin n × Fin n ↦ p.1 < p.2)
/-- Decidable equality instance on strictly upper-triangular matrix coordinate pairs. -/
scoped instance instDecEqStrictUpperIdx (n : ℕ) : DecidableEq (StrictUpperIdx n) :=
  inferInstanceAs (DecidableEq { p : Fin n × Fin n // p.1 < p.2 })
/-- There are exactly n choose two strictly upper-triangular coordinate pairs in Fin n. -/
theorem card_strictUpperIdx (n : ℕ) : Fintype.card (StrictUpperIdx n) = Nat.choose n 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 = p.2)
  have hcardU : Fintype.card (StrictUpperIdx n) = U.card := (Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
      invFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_coe U)
  have hUL : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hULD : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun p hp hD ↦ by
    rcases Finset.mem_union.mp hp with hU | hL
    · exact (ne_of_lt (Finset.mem_filter.mp hU).2) (Finset.mem_filter.mp hD).2
    · exact (ne_of_gt (Finset.mem_filter.mp hL).2) (Finset.mem_filter.mp hD).2
  have hcov : (U ∪ L) ∪ D = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, U, L, D]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have hL_eq : L.card = U.card := by
    have himg : U.image Prod.swap = L := by
      ext p
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U, L]
      exact ⟨fun ⟨q, hq, hswap⟩ ↦ hswap ▸ hq, fun hp ↦ ⟨p.swap, hp, Prod.swap_swap p⟩⟩
    rw [← himg, Finset.card_image_of_injective U Prod.swap_injective]
  have hD_eq : D.card = n := by
    have himg : (Finset.univ : Finset (Fin n)).image (fun i ↦ (i, i)) = D := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, D]
      exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi], fun hp ↦ ⟨p.1, Prod.ext rfl hp⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
      Finset.card_univ, Fintype.card_fin]
  have huniv : ((U ∪ L) ∪ D).card = n ^ 2 := by
    rw [hcov, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [Finset.card_union_of_disjoint hULD, Finset.card_union_of_disjoint hUL,
    hL_eq, hD_eq] at huniv
  have hchoose := two_mul_choose_two_add n
  rw [hcardU]
  omega
/-- Linear isomorphism restricting skew-symmetric matrices to strictly upper entries. -/
def skewAdjointUpperEquiv {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    skewAdjointSubmod n k ≃ₗ[k] (StrictUpperIdx n → k) where
  toFun X p := X.1 p.1.1 p.1.2
  invFun f := ⟨Matrix.of fun i j ↦
      if hlt : i < j then f ⟨(i, j), hlt⟩ else if hgt : j < i then -f ⟨(j, i), hgt⟩ else 0, by
    rw [mem_skewAdjointSubmod]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases hji : j < i
    · simp [hji, lt_asymm hji]
    · by_cases hij : i < j
      · simp [hji, hij]
      · simp [hji, hij]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    by_cases hij : i < j
    · simp [hij]
    · by_cases hji : j < i
      · simp only [hij, ↓reduceDIte, hji]
        have hskew : X.1 j i = -X.1 i j := congrFun (congrFun (mem_skewAdjointSubmod.mp X.2) i) j
        rw [hskew, neg_neg]
      · simp only [hij, ↓reduceDIte, hji]
        rcases le_antisymm (not_lt.mp hji) (not_lt.mp hij) with rfl
        have hdiag : X.1 i i = -X.1 i i := congrFun (congrFun (mem_skewAdjointSubmod.mp X.2) i) i
        exact (eq_zero_of_eq_neg_self h2 hdiag).symm
  right_inv f := funext fun p ↦ by
    have hp : p.1.1 < p.1.2 := p.2
    change (if hlt : p.1.1 < p.1.2 then f ⟨(p.1.1, p.1.2), hlt⟩
      else if hgt : p.1.2 < p.1.1 then -f ⟨(p.1.2, p.1.1), hgt⟩ else 0) = f p
    simp only [hp, ↓reduceDIte]
    exact congrArg f (Subtype.ext (Prod.eta p.1))
/-- Diagonal entries of any matrix reconstructed via skewAdjointUpperEquiv vanish identically. -/
theorem skewAdjointUpper_diag_zero {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ)
    (f : StrictUpperIdx n → k) (i : Fin n) :
    ((skewAdjointUpperEquiv h2 n).symm f).1 i i = 0 :=
  eq_zero_of_eq_neg_self h2
    (congrFun (congrFun (mem_skewAdjointSubmod.mp ((skewAdjointUpperEquiv h2 n).symm f).2) i) i)
/-- Exact k-dimension of the odd-polarized archimedean invariant space is n choose two. -/
theorem finrank_skewAdjointSubmod {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    Module.finrank k (skewAdjointSubmod n k) = Nat.choose n 2 := by
  rw [(skewAdjointUpperEquiv h2 n).finrank_eq, Module.finrank_pi, card_strictUpperIdx]
/-- Guarded closed-form n*(n-1)/2 and positivity for skew-symmetric invariants at n >= 2. -/
theorem finrank_skewAdjoint_mul_div {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < Module.finrank k (skewAdjointSubmod n k) ∧
      Even (n * (n - 1)) ∧ Module.finrank k (skewAdjointSubmod n k) = n * (n - 1) / 2 := by
  rw [finrank_skewAdjointSubmod h2 n]
  exact ⟨choose_two_pos_of_two_le hn, Nat.even_mul_pred_self n, Nat.choose_two_right n⟩
/-- Exact k-dimension of the symmetric adjoint submodule equals n choose two plus n. -/
theorem finrank_symmAdjointSubmod {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    Module.finrank k (symmAdjointSubmod n k) = Nat.choose n 2 + n := by
  have hc := isCompl_skew_symmAdjoint h2 n
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (skewAdjointSubmod n k) (symmAdjointSubmod n k)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq,
    finrank_skewAdjointSubmod h2 n] at hsum
  have hch := two_mul_choose_two_add n
  omega
/-- Closed-form formula n*(n+1)/2 for the even-polarized symmetric invariant space dimension. -/
theorem finrank_symmAdjoint_div_two {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    Module.finrank k (symmAdjointSubmod n k) = n * (n + 1) / 2 := by
  rw [finrank_symmAdjointSubmod h2 n]
  have hch := two_mul_choose_two_add n
  have hmul : 2 * (Nat.choose n 2 + n) = n * (n + 1) := by
    calc 2 * (Nat.choose n 2 + n) = (2 * Nat.choose n 2 + n) + n := by ring
      _ = n ^ 2 + n := by rw [hch]
      _ = n * (n + 1) := by ring
  omega
/-- Symmetric pairing matrix J in GL_n(k) gives J-polarized invariants of dimension C(n,2). -/
theorem finrank_polarized_of_symm {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) k) (hJ : J.val.transpose = J.val) :
    Module.finrank k (polarizedAdjointSubmod J) = Nat.choose n 2 := by
  rw [(polarizedEquivSkewOfSymm J hJ).finrank_eq, finrank_skewAdjointSubmod h2 n]
/-- For any skew-symmetric J in GL_n(k), J-polarized invariants have dimension n*(n+1)/2. -/
theorem finrank_polarized_of_skew {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) k) (hJ : J.val.transpose = -J.val) :
    Module.finrank k (polarizedAdjointSubmod J) = n * (n + 1) / 2 := by
  rw [(polarizedEquivSymmOfSkew J hJ).finrank_eq, finrank_symmAdjoint_div_two h2 n]
/-- A totally real number field F has exactly [F : Q] infinite places, all of which are real. -/
theorem card_infinitePlace_totallyReal (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    Fintype.card (NumberField.InfinitePlace F) = Module.finrank ℚ F := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
    ← NumberField.IsTotallyReal.finrank]
/-- Sum of odd-polarized local archimedean H^0 dimensions across all infinite places of F. -/
noncomputable def oddArchTotalFinrank (F : Type w) [Field F] [NumberField F] (n : ℕ)
    (k : Type u) [Field k] : ℕ :=
  ∑ _v : NumberField.InfinitePlace F, Module.finrank k (skewAdjointSubmod n k)
/-- Summed over a totally real field F, odd archimedean H^0 dimensions equal [F : Q] * C(n,2). -/
theorem oddArchTotalFinrank_eq (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    oddArchTotalFinrank F n k = Module.finrank ℚ F * Nat.choose n 2 := by
  unfold oddArchTotalFinrank
  rw [Finset.sum_const, Finset.card_univ, card_infinitePlace_totallyReal F,
    smul_eq_mul, finrank_skewAdjointSubmod h2 n]
/-- Sum of even-polarized local archimedean H^0 dimensions across all infinite places of F. -/
noncomputable def evenArchTotalFinrank (F : Type w) [Field F] [NumberField F] (n : ℕ)
    (k : Type u) [Field k] : ℕ :=
  ∑ _v : NumberField.InfinitePlace F, Module.finrank k (symmAdjointSubmod n k)
/-- Summed over a totally real field F, even archimedean H^0 dimensions equal [F:Q]*(C(n,2)+n). -/
theorem evenArchTotalFinrank_eq (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    evenArchTotalFinrank F n k = Module.finrank ℚ F * (Nat.choose n 2 + n) := by
  unfold evenArchTotalFinrank
  rw [Finset.sum_const, Finset.card_univ, card_infinitePlace_totallyReal F,
    smul_eq_mul, finrank_symmAdjointSubmod h2 n]

/-! ### 2. Local Tate Orthogonal Complements and Greenberg-Wiles Duality -/

section LocalTate
variable {k : Type u} [Field k] {H HStar : Type v}
  [AddCommGroup H] [Module k H] [AddCommGroup HStar] [Module k HStar]

/-- Orthogonal Selmer subspace in HStar annihilating a primal subspace L under pairing B. -/
def tateOrthogonal (B : H →ₗ[k] HStar →ₗ[k] k) (L : Submodule k H) : Submodule k HStar where
  carrier := {y : HStar | ∀ x ∈ L, B x y = 0}
  add_mem' {y₁ y₂} h₁ h₂ x hx := by rw [map_add, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _hx := map_zero (B x)
  smul_mem' r {y} hy x hx := by rw [map_smul, hy x hx, smul_zero]
/-- Membership in the Tate orthogonal Selmer condition means vanishing pairing against all L. -/
@[scoped simp]
theorem mem_tateOrthogonal {B : H →ₗ[k] HStar →ₗ[k] k} {L : Submodule k H} {y : HStar} :
    y ∈ tateOrthogonal B L ↔ ∀ x ∈ L, B x y = 0 := Iff.rfl
/-- Perfectness of a local Tate bilinear pairing B, meaning its transpose into Dual k H is bij. -/
def IsPerfectLocalTate (B : H →ₗ[k] HStar →ₗ[k] k) : Prop := Function.Bijective B.flip
/-- Under a perfect local Tate pairing, the orthogonal of the full local space is trivial. -/
theorem tateOrthogonal_top {B : H →ₗ[k] HStar →ₗ[k] k} (hB : IsPerfectLocalTate B) :
    tateOrthogonal B ⊤ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  apply hB.1
  ext x
  change B x y = B x 0
  rw [map_zero]
  exact hy x Submodule.mem_top
/-- The Tate orthogonal of the trivial subspace is always the entire dual local cohomology. -/
@[scoped simp]
theorem tateOrthogonal_bot (B : H →ₗ[k] HStar →ₗ[k] k) : tateOrthogonal B ⊥ = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y x hx
  rw [(Submodule.mem_bot k).mp hx, map_zero, LinearMap.zero_apply]
/-- Orthogonal complement of a sum of two local subspaces is the intersection of orthogonals. -/
theorem tateOrthogonal_sup (B : H →ₗ[k] HStar →ₗ[k] k) (L₁ L₂ : Submodule k H) :
    tateOrthogonal B (L₁ ⊔ L₂) = tateOrthogonal B L₁ ⊓ tateOrthogonal B L₂ := by
  ext y
  simp only [mem_tateOrthogonal, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun x hx ↦ h x (Submodule.mem_sup_left hx),
    fun x hx ↦ h x (Submodule.mem_sup_right hx)⟩, fun ⟨h₁, h₂⟩ x hx ↦ ?_⟩
  rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [map_add, LinearMap.add_apply, h₁ x₁ hx₁, h₂ x₂ hx₂, add_zero]
/-- Linear equivalence identifying the Tate orthogonal subspace with the dual annihilator of L. -/
noncomputable def tateOrthogonalEquivAnnih {B : H →ₗ[k] HStar →ₗ[k] k}
    (hB : IsPerfectLocalTate B) (L : Submodule k H) :
    tateOrthogonal B L ≃ₗ[k] L.dualAnnihilator :=
  let e : HStar ≃ₗ[k] Module.Dual k H := LinearEquiv.ofBijective B.flip hB
  { toFun := fun y ↦ ⟨e y.1, (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦ y.2 x hx⟩
    invFun := fun f ↦ ⟨e.symm f.1, fun x hx ↦ by
      calc B x (e.symm f.1) = f.1 x := congrArg (· x) (e.apply_symm_apply f.1)
        _ = 0 := (Submodule.mem_dualAnnihilator _).mp f.2 x hx⟩
    map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add e y₁.1 y₂.1)
    map_smul' := fun r y ↦ Subtype.ext (map_smul e r y.1)
    left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
    right_inv := fun f ↦ Subtype.ext (e.apply_symm_apply f.1) }
/-- Pairing with the inverse of tateOrthogonalEquivAnnih evaluates the dual annihilator form. -/
theorem tateOrthogonalEquiv_symm_pair {B : H →ₗ[k] HStar →ₗ[k] k}
    (hB : IsPerfectLocalTate B) (L : Submodule k H) (f : L.dualAnnihilator) (x : H) :
    B x ((tateOrthogonalEquivAnnih hB L).symm f).1 = f.1 x :=
  congrArg (· x) ((LinearEquiv.ofBijective B.flip hB).apply_symm_apply f.1)
/-- Under a perfect local Tate pairing, dim L + dim L^perp equals dim H. -/
theorem finrank_add_tateOrthogonal [FiniteDimensional k H] {B : H →ₗ[k] HStar →ₗ[k] k}
    (hB : IsPerfectLocalTate B) (L : Submodule k H) :
    Module.finrank k L + Module.finrank k (tateOrthogonal B L) = Module.finrank k H := by
  rw [(tateOrthogonalEquivAnnih hB L).finrank_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq L
/-- Under a perfect local Tate pairing on finite-dimensional H, dim HStar equals dim H. -/
theorem finrank_eq_of_perfectTate [FiniteDimensional k H] {B : H →ₗ[k] HStar →ₗ[k] k}
    (hB : IsPerfectLocalTate B) : Module.finrank k HStar = Module.finrank k H :=
  ((LinearEquiv.ofBijective B.flip hB).finrank_eq).trans
    (Module.Free.chooseBasis k H).toDualEquiv.finrank_eq.symm
/-- Lagrangian intersection balance: dim(I ⊓ L) - dim(I^perp ⊓ L^perp) = dim I + dim L - dim H. -/
theorem finrank_inf_sub_orth_inf [FiniteDimensional k H] {B : H →ₗ[k] HStar →ₗ[k] k}
    (hB : IsPerfectLocalTate B) (I L : Submodule k H) :
    (Module.finrank k ↥(I ⊓ L) : ℤ) -
        (Module.finrank k ↥(tateOrthogonal B I ⊓ tateOrthogonal B L) : ℤ) =
      (Module.finrank k I : ℤ) + (Module.finrank k L : ℤ) - (Module.finrank k H : ℤ) := by
  rw [← tateOrthogonal_sup B I L]
  have horth := finrank_add_tateOrthogonal hB (I ⊔ L)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq I L
  omega
end LocalTate

/-- Canonical matrix trace bilinear form (X, Y) maps to tr(X * Y) on n by n matrices over k. -/
def matrixTracePairing (n : ℕ) (k : Type u) [CommRing k] :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k →ₗ[k] k where
  toFun X :=
    { toFun := fun Y ↦ Matrix.trace (X * Y)
      map_add' := fun Y₁ Y₂ ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun r Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  map_add' X₁ X₂ := LinearMap.ext fun Y ↦ by
    change Matrix.trace ((X₁ + X₂) * Y) = Matrix.trace (X₁ * Y) + Matrix.trace (X₂ * Y)
    rw [add_mul, Matrix.trace_add]
  map_smul' r X := LinearMap.ext fun Y ↦ by
    change Matrix.trace ((r • X) * Y) = r • Matrix.trace (X * Y)
    rw [Matrix.smul_mul, Matrix.trace_smul]
/-- The matrix trace bilinear form on n by n matrices over a field k is a perfect pairing. -/
theorem isPerfect_matrixTracePairing (n : ℕ) (k : Type u) [Field k] :
    IsPerfectLocalTate (matrixTracePairing n k) := by
  have hinj : Function.Injective (matrixTracePairing n k).flip := fun Y₁ Y₂ hEq ↦ by
    have h0 : (matrixTracePairing n k).flip (Y₁ - Y₂) = 0 := by rw [map_sub, hEq, sub_self]
    refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
    have heval : Matrix.trace (Matrix.single j i (1 : k) * (Y₁ - Y₂)) = 0 :=
      congrArg (· (Matrix.single j i 1)) h0
    rw [Matrix.trace, Finset.sum_eq_single j (fun b _ hbj ↦ by
      simp [Matrix.diag_apply, Matrix.mul_apply, hbj.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at heval
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, true_and] at heval
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at heval
    simpa using heval
  have hfin := (Module.Free.chooseBasis k (Matrix (Fin n) (Fin n) k)).toDualEquiv.finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
/-- Summed local Tate pairing across a finite set S of places on pi-indexed local H^1 spaces. -/
def sumLocalTatePairing {k : Type u} [Field k] {V : Type v} (S : Finset V)
    {H1Loc H1DualLoc : V → Type u}
    [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)]
    [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
    (B : ∀ v : V, H1Loc v →ₗ[k] H1DualLoc v →ₗ[k] k) :
    ((v : S) → H1Loc v.1) →ₗ[k] ((v : S) → H1DualLoc v.1) →ₗ[k] k where
  toFun x :=
    { toFun := fun y ↦ ∑ v : S, B v.1 (x v) (y v)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change (∑ v : S, B v.1 ((x₁ + x₂) v) (y v)) =
      (∑ v : S, B v.1 (x₁ v) (y v)) + ∑ v : S, B v.1 (x₂ v) (y v)
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' r x := LinearMap.ext fun y ↦ by
    change (∑ v : S, B v.1 ((r • x) v) (y v)) = r * ∑ v : S, B v.1 (x v) (y v)
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
/-- Componentwise direct product of local Selmer subspaces across places v in S. -/
def piLocalSelmerSubmod {k : Type u} [Field k] {V : Type v} (S : Finset V)
    {H1Loc : V → Type u} [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)]
    (L : ∀ v : V, Submodule k (H1Loc v)) : Submodule k ((v : S) → H1Loc v.1) :=
  Submodule.pi Set.univ (fun v : S ↦ L v.1)
/-- If each local pairing B v on S is perfect, their finite sum on pi-spaces is perfect. -/
theorem isPerfect_sumLocalTate {k : Type u} [Field k] {V : Type v}
    (S : Finset V) {H1Loc H1DualLoc : V → Type u}
    [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
    [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
    [∀ v, FiniteDimensional k (H1DualLoc v)]
    {B : ∀ v : V, H1Loc v →ₗ[k] H1DualLoc v →ₗ[k] k} (hB : ∀ v ∈ S, IsPerfectLocalTate (B v)) :
    IsPerfectLocalTate (sumLocalTatePairing S B) := by
  classical
  have hinj : Function.Injective (sumLocalTatePairing S B).flip := fun y₁ y₂ hEq ↦ by
    have h0 : (sumLocalTatePairing S B).flip (y₁ - y₂) = 0 := by rw [map_sub, hEq, sub_self]
    refine sub_eq_zero.mp (funext fun v ↦ (hB v.1 v.2).1 (LinearMap.ext fun x₀ ↦ ?_))
    change B v.1 x₀ ((y₁ - y₂) v) = B v.1 x₀ 0
    rw [map_zero]
    let xVec : (w : S) → H1Loc w.1 := Pi.single v x₀
    have heval : ∑ w : S, B w.1 (xVec w) ((y₁ - y₂) w) = 0 := congrArg (· xVec) h0
    rw [Finset.sum_eq_single v (fun w _ hne ↦ by simp [xVec, Pi.single_eq_of_ne hne])
      (fun hv ↦ absurd (Finset.mem_univ v) hv)] at heval
    simpa [xVec] using heval
  have hdim1 : Module.finrank k ((v : S) → H1DualLoc v.1) =
      Module.finrank k ((v : S) → H1Loc v.1) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun v _ ↦ finrank_eq_of_perfectTate (hB v.1 v.2)
  have hdim2 := (Module.Free.chooseBasis k ((v : S) → H1Loc v.1)).toDualEquiv.finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim1.trans hdim2)).mp hinj⟩
/-- Orthogonal complement of piLocalSelmerSubmod under sumLocalTatePairing is pi L^perp. -/
theorem tateOrthogonal_piLocalSelmer {k : Type u} [Field k] {V : Type v}
    (S : Finset V) {H1Loc H1DualLoc : V → Type u}
    [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)]
    [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
    (B : ∀ v : V, H1Loc v →ₗ[k] H1DualLoc v →ₗ[k] k) (L : ∀ v : V, Submodule k (H1Loc v)) :
    tateOrthogonal (sumLocalTatePairing S B) (piLocalSelmerSubmod S L) =
      piLocalSelmerSubmod S (fun v ↦ tateOrthogonal (B v) (L v)) := by
  classical
  ext y
  simp only [mem_tateOrthogonal, piLocalSelmerSubmod, Submodule.mem_pi, Set.mem_univ,
    forall_true_left]
  refine ⟨fun hy v x hx ↦ ?_, fun hy x hx ↦ Finset.sum_eq_zero fun v _ ↦ hy v (x v) (hx v)⟩
  let xVec : (w : S) → H1Loc w.1 := Pi.single v x
  have hxmem : ∀ w : S, xVec w ∈ L w.1 := fun w ↦ by
    by_cases hw : w = v
    · subst hw
      simpa [xVec] using hx
    · simp [xVec, Pi.single_eq_of_ne hw]
  have hsum : ∑ w : S, B w.1 (xVec w) (y w) = 0 := hy xVec hxmem
  rw [Finset.sum_eq_single v (fun w _ hne ↦ by simp [xVec, Pi.single_eq_of_ne hne])
    (fun hv ↦ absurd (Finset.mem_univ v) hv)] at hsum
  simpa [xVec] using hsum
/-- Pure-data Poitou-Tate global and local cohomology complex for Selmer duality over S. -/
structure GlobalSelmerComplex (k : Type u) [Field k] (V : Type v)
    (S : Finset V) (H0Glob H1Glob H2Glob H0Dual H1Dual : Type u)
    [AddCommGroup H0Glob] [Module k H0Glob] [AddCommGroup H1Glob] [Module k H1Glob]
    [AddCommGroup H2Glob] [Module k H2Glob] [AddCommGroup H0Dual] [Module k H0Dual]
    [AddCommGroup H1Dual] [Module k H1Dual] (H0Loc H1Loc H2Loc H1DualLoc : V → Type u)
    [∀ v, AddCommGroup (H0Loc v)] [∀ v, Module k (H0Loc v)]
    [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)]
    [∀ v, AddCommGroup (H2Loc v)] [∀ v, Module k (H2Loc v)]
    [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
    (W : Type w) [Fintype W] (H0Arch : W → Type u)
    [∀ w, AddCommGroup (H0Arch w)] [∀ w, Module k (H0Arch w)] where
  /-- Global-to-local restriction map on primal first Galois cohomology across S. -/
  loc1 : H1Glob →ₗ[k] ((v : S) → H1Loc v.1)
  /-- Global-to-local restriction map on dual-twisted first Galois cohomology across S. -/
  loc2 : H1Dual →ₗ[k] ((v : S) → H1DualLoc v.1)
  /-- Global-to-local restriction map on primal second Galois cohomology across S. -/
  locH2 : H2Glob →ₗ[k] ((v : S) → H2Loc v.1)
  /-- Poitou-Tate terminal map from local second cohomology onto Dual k H0Dual. -/
  dualH0Map : ((v : S) → H2Loc v.1) →ₗ[k] Module.Dual k H0Dual
  /-- Global Poitou-Tate arithmetic duality isomorphism between ker(loc2) and ker(locH2). -/
  shaEquiv : LinearMap.ker loc2 ≃ₗ[k] LinearMap.ker locH2
  /-- Local Tate cup-product bilinear pairings at non-archimedean places. -/
  tatePair : ∀ v : V, H1Loc v →ₗ[k] H1DualLoc v →ₗ[k] k
  /-- Local primal Selmer subspaces L_v inside H^1(Gamma_{F_v}, M). -/
  locCond : ∀ v : V, Submodule k (H1Loc v)

section SelmerDuality
variable {k : Type u} [Field k] {V : Type v} {S : Finset V}
  {H0Glob H1Glob H2Glob H0Dual H1Dual : Type u}
  [AddCommGroup H0Glob] [Module k H0Glob] [AddCommGroup H1Glob] [Module k H1Glob]
  [AddCommGroup H2Glob] [Module k H2Glob] [AddCommGroup H0Dual] [Module k H0Dual]
  [AddCommGroup H1Dual] [Module k H1Dual] {H0Loc H1Loc H2Loc H1DualLoc : V → Type u}
  [∀ v, AddCommGroup (H0Loc v)] [∀ v, Module k (H0Loc v)]
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)]
  [∀ v, AddCommGroup (H2Loc v)] [∀ v, Module k (H2Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]

/-- Global primal Selmer submodule cut out inside H1Glob by local subspaces L_v at S. -/
def globalSelmerSubmod {W : Type w} [Fintype W] {H0Arch : W → Type u}
    [∀ w, AddCommGroup (H0Arch w)] [∀ w, Module k (H0Arch w)]
    (C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc W H0Arch) : Submodule k H1Glob :=
  (piLocalSelmerSubmod S C.locCond).comap C.loc1
/-- Global dual Selmer submodule cut out inside H1Dual by orthogonal complements L_v^perp. -/
def dualSelmerSubmod {W : Type w} [Fintype W] {H0Arch : W → Type u}
    [∀ w, AddCommGroup (H0Arch w)] [∀ w, Module k (H0Arch w)]
    (C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc W H0Arch) : Submodule k H1Dual :=
  (piLocalSelmerSubmod S (fun v ↦ tateOrthogonal (C.tatePair v) (C.locCond v))).comap C.loc2
/-- Poitou-Tate exactness and Tate global-local Euler characteristic law on a Selmer complex. -/
def IsPoitouTateExact {W : Type w} [Fintype W] {H0Arch : W → Type u}
    [∀ w, AddCommGroup (H0Arch w)] [∀ w, Module k (H0Arch w)]
    (C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc W H0Arch) : Prop :=
  (∀ v ∈ S, IsPerfectLocalTate (C.tatePair v)) ∧
    LinearMap.range C.loc2 =
      tateOrthogonal (sumLocalTatePairing S C.tatePair) (LinearMap.range C.loc1) ∧
    (LinearMap.ker C.dualH0Map = LinearMap.range C.locH2 ∧ Function.Surjective C.dualH0Map) ∧
    ((Module.finrank k H0Glob : ℤ) - (Module.finrank k H1Glob : ℤ) +
        (Module.finrank k H2Glob : ℤ) =
      ∑ w : W, (Module.finrank k (H0Arch w) : ℤ) -
        ∑ v ∈ S, ((Module.finrank k (H1Loc v) : ℤ) -
          (Module.finrank k (H0Loc v) : ℤ) - (Module.finrank k (H2Loc v) : ℤ)))
private theorem finrank_comap_eq_ker_add_inf
    {A B : Type*} [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B] (f : A →ₗ[k] B) (L : Submodule k B) :
    Module.finrank k ↥(L.comap f) =
      Module.finrank k ↥(LinearMap.ker f) + Module.finrank k ↥(LinearMap.range f ⊓ L) := by
  let g : ↥(L.comap f) →ₗ[k] ↥(LinearMap.range f ⊓ L) :=
    { toFun := fun x ↦ ⟨f x.1, ⟨⟨x.1, rfl⟩, x.2⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul f r x.1) }
  have hkerEquiv : LinearMap.ker g ≃ₗ[k] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, by
        rw [Submodule.mem_comap, LinearMap.mem_ker.mp y.2]
        exact L.zero_mem⟩, Subtype.ext y.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have htop : LinearMap.range g = ⊤ :=
    LinearMap.range_eq_top.mpr fun ⟨_, ⟨a, rfl⟩, haL⟩ ↦ ⟨⟨a, haL⟩, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [htop, finrank_top, hkerEquiv.finrank_eq] at hrn
  omega
private theorem finrank_pi_finset_int {M : V → Type*} [∀ v, AddCommGroup (M v)]
    [∀ v, Module k (M v)] [∀ v, FiniteDimensional k (M v)] :
    (Module.finrank k ((v : S) → M v.1) : ℤ) = ∑ v ∈ S, (Module.finrank k (M v) : ℤ) := by
  rw [Module.finrank_pi_fintype, Nat.cast_sum, Finset.univ_eq_attach,
    ← Finset.sum_attach S (fun v ↦ (Module.finrank k (M v) : ℤ))]
/-- Greenberg-Wiles Euler-Poitou-Tate Duality Formula (Wiles 1995 Prop. 1.6) in Z. -/
theorem greenberg_wiles_duality [FiniteDimensional k H1Glob]
    [FiniteDimensional k H2Glob] [FiniteDimensional k H0Dual] [FiniteDimensional k H1Dual]
    [∀ v, FiniteDimensional k (H1Loc v)] [∀ v, FiniteDimensional k (H2Loc v)]
    [∀ v, FiniteDimensional k (H1DualLoc v)]
    {W : Type w} [Fintype W] {H0Arch : W → Type u} [∀ w, AddCommGroup (H0Arch w)]
    [∀ w, Module k (H0Arch w)]
    {C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc W H0Arch} (hPT : IsPoitouTateExact C) :
    (Module.finrank k (globalSelmerSubmod C) : ℤ) -
        (Module.finrank k (dualSelmerSubmod C) : ℤ) =
      (Module.finrank k H0Glob : ℤ) - (Module.finrank k H0Dual : ℤ) +
        ∑ v ∈ S, ((Module.finrank k (C.locCond v) : ℤ) - (Module.finrank k (H0Loc v) : ℤ)) -
        ∑ w : W, (Module.finrank k (H0Arch w) : ℤ) := by
  rcases hPT with ⟨hPerf, hMid, ⟨hKerH2, hSurjH0⟩, hEP⟩
  have hSel1 := finrank_comap_eq_ker_add_inf C.loc1 (piLocalSelmerSubmod S C.locCond)
  have hSel2 := finrank_comap_eq_ker_add_inf C.loc2
    (piLocalSelmerSubmod S (fun v ↦ tateOrthogonal (C.tatePair v) (C.locCond v)))
  rw [← tateOrthogonal_piLocalSelmer S C.tatePair C.locCond, hMid] at hSel2
  have hLag := finrank_inf_sub_orth_inf (isPerfect_sumLocalTate S hPerf) (LinearMap.range C.loc1)
    (piLocalSelmerSubmod S C.locCond)
  have hRN1 := LinearMap.finrank_range_add_finrank_ker C.loc1
  have hRN2 := LinearMap.finrank_range_add_finrank_ker C.locH2
  have hRN_tail := LinearMap.finrank_range_add_finrank_ker C.dualH0Map
  rw [LinearMap.range_eq_top.mpr hSurjH0, finrank_top, hKerH2,
    ← (Module.Free.chooseBasis k H0Dual).toDualEquiv.finrank_eq] at hRN_tail
  have hSha := C.shaEquiv.finrank_eq
  let eL : ↥(piLocalSelmerSubmod S C.locCond) ≃ₗ[k] ((v : S) → ↥(C.locCond v.1)) :=
    { toFun := fun x v ↦ ⟨x.1 v, x.2 v trivial⟩
      invFun := fun y ↦ ⟨fun v ↦ (y v).1, fun v _ ↦ (y v).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hPiL := (congrArg Nat.cast eL.finrank_eq).trans
    (finrank_pi_finset_int (k := k) (S := S) (M := fun v ↦ ↥(C.locCond v)))
  have hPiH1 := finrank_pi_finset_int (k := k) (S := S) (M := H1Loc)
  have hPiH2 := finrank_pi_finset_int (k := k) (S := S) (M := H2Loc)
  have hSumSplit := Finset.sum_sub_distrib (s := S)
    (fun v ↦ (Module.finrank k (C.locCond v) : ℤ)) (fun v ↦ (Module.finrank k (H0Loc v) : ℤ))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hEP
  unfold globalSelmerSubmod dualSelmerSubmod
  rw [← tateOrthogonal_piLocalSelmer S C.tatePair C.locCond]
  omega
end SelmerDuality

/-! ### 3. T-Framing Quotient Fibers, Hull Presentations, and CHT Balance -/

/-- Diagonal scalar matrix embedding k into T-indexed n by n matrices over k. -/
def scalarDiagMap {V : Type v} (T : Finset V) (n : ℕ) (k : Type u) [CommRing k] :
    k →ₗ[k] (T → Matrix (Fin n) (Fin n) k) where
  toFun c _v := Matrix.diagonal (fun _ : Fin n ↦ c)
  map_add' c₁ c₂ := funext fun _ ↦ (Matrix.diagonal_add (fun _ ↦ c₁) (fun _ ↦ c₂)).symm
  map_smul' r c := funext fun _ ↦ Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
/-- For nonempty T and matrix rank n >= 1, the diagonal scalar matrix embedding is injective. -/
theorem scalarDiagMap_injective {V : Type v} {T : Finset V} {n : ℕ} {k : Type u}
    [CommRing k] (hT : T.Nonempty) (hn : 1 ≤ n) :
    Function.Injective (scalarDiagMap T n k) := by
  rcases hT with ⟨v₀, hv₀⟩
  exact fun _ _ hEq ↦ by
    simpa [scalarDiagMap] using congrFun (congrFun (congrFun hEq ⟨v₀, hv₀⟩) ⟨0, hn⟩) ⟨0, hn⟩
/-- Submodule of diagonal scalar matrices inside T-indexed n by n framing matrices. -/
def scalarDiagSubmod {V : Type v} (T : Finset V) (n : ℕ) (k : Type u) [CommRing k] :
    Submodule k (T → Matrix (Fin n) (Fin n) k) :=
  LinearMap.range (scalarDiagMap T n k)
/-- When T is nonempty and n >= 1, the diagonal scalar submodule has k-dimension one. -/
theorem finrank_scalarDiagSubmod {V : Type v} {T : Finset V} {n : ℕ} {k : Type u}
    [Field k] (hT : T.Nonempty) (hn : 1 ≤ n) :
    Module.finrank k (scalarDiagSubmod T n k) = 1 := by
  unfold scalarDiagSubmod
  rw [LinearMap.finrank_range_of_inj (scalarDiagMap_injective hT hn), Module.finrank_self]
/-- Exact k-dimension |T| * n^2 - 1 of the T-framing tangent quotient fiber modulo scalars. -/
theorem finrank_tFramingQuotient {V : Type v} {T : Finset V} {n : ℕ} {k : Type u}
    [Field k] (hT : T.Nonempty) (hn : 1 ≤ n) :
    1 ≤ T.card * n ^ 2 ∧
      Module.finrank k ((T → Matrix (Fin n) (Fin n) k) ⧸ scalarDiagSubmod T n k) =
        T.card * n ^ 2 - 1 := by
  have hn2 : 1 ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hn hn
  have hbound : 1 ≤ T.card * n ^ 2 := Nat.mul_le_mul (Finset.Nonempty.card_pos hT) hn2
  have hquot := Submodule.finrank_quotient_add_finrank (scalarDiagSubmod T n k)
  rw [finrank_scalarDiagSubmod hT hn, Module.finrank_pi_fintype] at hquot
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hquot
  exact ⟨hbound, by omega⟩

section PresentationBalance
variable {k : Type u} [Field k] {V : Type v} {S T : Finset V}
  {H0Glob H1Glob H2Glob H0Dual H1Dual : Type u}
  [AddCommGroup H0Glob] [Module k H0Glob] [AddCommGroup H1Glob] [Module k H1Glob]
  [AddCommGroup H2Glob] [Module k H2Glob] [AddCommGroup H0Dual] [Module k H0Dual]
  [AddCommGroup H1Dual] [Module k H1Dual] {H0Loc H1Loc H2Loc H1DualLoc : V → Type u}
  [∀ v, AddCommGroup (H0Loc v)] [∀ v, Module k (H0Loc v)]
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)]
  [∀ v, AddCommGroup (H2Loc v)] [∀ v, Module k (H2Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]

/-- Total T-framed tangent generator dimension combining primal Selmer and T-framing fiber. -/
noncomputable def tFramedGenCount {W : Type w} [Fintype W] {H0Arch : W → Type u}
    [∀ w, AddCommGroup (H0Arch w)] [∀ w, Module k (H0Arch w)]
    (C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc W H0Arch) (T : Finset V) (n : ℕ) : ℕ :=
  Module.finrank k (globalSelmerSubmod C) +
    Module.finrank k ((T → Matrix (Fin n) (Fin n) k) ⧸ scalarDiagSubmod T n k)
/-- Global obstruction relation dimension given by the dual Selmer group rank over k. -/
noncomputable def dualSelmerRelCount {W : Type w} [Fintype W] {H0Arch : W → Type u}
    [∀ w, AddCommGroup (H0Arch w)] [∀ w, Module k (H0Arch w)]
    (C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc W H0Arch) : ℕ :=
  Module.finrank k (dualSelmerSubmod C)

section FiniteDimBalance
variable [DecidableEq V] [FiniteDimensional k H1Glob] [FiniteDimensional k H2Glob]
  [FiniteDimensional k H0Dual] [FiniteDimensional k H1Dual]
  [∀ v, FiniteDimensional k (H1Loc v)] [∀ v, FiniteDimensional k (H2Loc v)]
  [∀ v, FiniteDimensional k (H1DualLoc v)]

/-- General CHT Corollary 2.2.12 T-framed generator-relation balance splitting T and S \ T. -/
theorem cht_presentation_balance_gen {W : Type w} [Fintype W] {H0Arch : W → Type u}
    [∀ w, AddCommGroup (H0Arch w)] [∀ w, Module k (H0Arch w)]
    {C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc W H0Arch}
    (hPT : IsPoitouTateExact C) (hTS : T ⊆ S) (hT : T.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    (tFramedGenCount C T n : ℤ) - (dualSelmerRelCount C : ℤ) =
      (T.card * n ^ 2 : ℤ) - 1 + (Module.finrank k H0Glob : ℤ) - (Module.finrank k H0Dual : ℤ) +
        ∑ v ∈ T, ((Module.finrank k (C.locCond v) : ℤ) - (Module.finrank k (H0Loc v) : ℤ)) +
        ∑ v ∈ S \ T, ((Module.finrank k (C.locCond v) : ℤ) - (Module.finrank k (H0Loc v) : ℤ)) -
        ∑ w : W, (Module.finrank k (H0Arch w) : ℤ) := by
  have hGW := greenberg_wiles_duality hPT
  obtain ⟨hbound, htf⟩ := finrank_tFramingQuotient (k := k) hT hn
  have hsplit := (Finset.sum_sdiff hTS (f := fun v ↦
    (Module.finrank k (C.locCond v) : ℤ) - (Module.finrank k (H0Loc v) : ℤ))).symm
  unfold tFramedGenCount dualSelmerRelCount
  rw [htf, Nat.cast_add, Nat.cast_sub hbound]
  push_cast
  linarith
private theorem oddArchSum_int_eq (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (h2 : (2 : k) ≠ 0) (n : ℕ) :
    ∑ _w : NumberField.InfinitePlace F, (Module.finrank k ↥(skewAdjointSubmod n k) : ℤ) =
      (Module.finrank ℚ F * Nat.choose n 2 : ℤ) := by
  rw [← Nat.cast_sum]
  exact_mod_cast oddArchTotalFinrank_eq F h2 n
/-- CHT Corollary 2.2.12 odd-polarized presentation defect formula |T|n^2 - 1 - [F:Q]*C(n,2). -/
theorem cht_presentation_balance_odd (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (h2 : (2 : k) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc (NumberField.InfinitePlace F)
      (fun _ ↦ ↥(skewAdjointSubmod n k))}
    (hPT : IsPoitouTateExact C) (hTS : T ⊆ S) (hT : T.Nonempty)
    (hH0 : Module.finrank k H0Glob = 0) (hH0D : Module.finrank k H0Dual = 0)
    (hBalT : ∀ v ∈ T, Module.finrank k (C.locCond v) = Module.finrank k (H0Loc v))
    (hBalComp : ∀ v ∈ S \ T, Module.finrank k (C.locCond v) = Module.finrank k (H0Loc v)) :
    (tFramedGenCount C T n : ℤ) - (dualSelmerRelCount C : ℤ) =
      (T.card * n ^ 2 : ℤ) - 1 - (Module.finrank ℚ F * Nat.choose n 2 : ℤ) := by
  rw [cht_presentation_balance_gen hPT hTS hT hn, hH0, hH0D,
    Finset.sum_eq_zero fun v hv ↦ by rw [hBalT v hv, sub_self],
    Finset.sum_eq_zero fun v hv ↦ by rw [hBalComp v hv, sub_self], oddArchSum_int_eq F h2 n]
  ring
/-- Crystalline l-adic local excess [F:Q]*C(n,2) cancels odd archimedean invariants exactly. -/
theorem cht_crystalline_selmer_zero (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (h2 : (2 : k) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc (NumberField.InfinitePlace F)
      (fun _ ↦ ↥(skewAdjointSubmod n k))}
    (hPT : IsPoitouTateExact C) (hTS : T ⊆ S) (hT : T.Nonempty)
    (hH0 : Module.finrank k H0Glob = 0) (hH0D : Module.finrank k H0Dual = 0)
    (hCrisT : ∑ v ∈ T, ((Module.finrank k (C.locCond v) : ℤ) -
      (Module.finrank k (H0Loc v) : ℤ)) = (Module.finrank ℚ F * Nat.choose n 2 : ℤ))
    (hBalComp : ∀ v ∈ S \ T, Module.finrank k (C.locCond v) = Module.finrank k (H0Loc v)) :
    Module.finrank k (globalSelmerSubmod C) = Module.finrank k (dualSelmerSubmod C) ∧
      (tFramedGenCount C T n : ℤ) - (dualSelmerRelCount C : ℤ) = (T.card * n ^ 2 : ℤ) - 1 := by
  have hsumC : ∑ v ∈ S \ T, ((Module.finrank k (C.locCond v) : ℤ) -
      (Module.finrank k (H0Loc v) : ℤ)) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by rw [hBalComp v hv, sub_self]
  have harch := oddArchSum_int_eq F h2 n
  have hbal := cht_presentation_balance_gen hPT hTS hT hn
  rw [hH0, hH0D, hCrisT, hsumC, harch] at hbal
  have hGW := greenberg_wiles_duality hPT
  have hsplit := (Finset.sum_sdiff hTS (f := fun v ↦
    (Module.finrank k (C.locCond v) : ℤ) - (Module.finrank k (H0Loc v) : ℤ))).symm
  rw [hH0, hH0D, harch] at hGW
  rw [hCrisT, hsumC] at hsplit
  have hdiff : (Module.finrank k (globalSelmerSubmod C) : ℤ) -
      (Module.finrank k (dualSelmerSubmod C) : ℤ) = 0 := by linarith
  exact ⟨by omega, by linarith⟩
/-- Nonvanishing global dual invariants H^0(Gamma_F, ad r(1)) != 0 strictly drop g - r. -/
theorem dualInvariant_strict_drop (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (h2 : (2 : k) ≠ 0) [Nontrivial H0Dual] {n : ℕ} (hn : 1 ≤ n)
    {C : GlobalSelmerComplex k V S H0Glob H1Glob H2Glob H0Dual H1Dual
      H0Loc H1Loc H2Loc H1DualLoc (NumberField.InfinitePlace F)
      (fun _ ↦ ↥(skewAdjointSubmod n k))}
    (hPT : IsPoitouTateExact C) (hTS : T ⊆ S) (hT : T.Nonempty)
    (hH0 : Module.finrank k H0Glob = 0)
    (hBalT : ∀ v ∈ T, Module.finrank k (C.locCond v) = Module.finrank k (H0Loc v))
    (hBalComp : ∀ v ∈ S \ T, Module.finrank k (C.locCond v) = Module.finrank k (H0Loc v)) :
    (tFramedGenCount C T n : ℤ) - (dualSelmerRelCount C : ℤ) <
      (T.card * n ^ 2 : ℤ) - 1 - (Module.finrank ℚ F * Nat.choose n 2 : ℤ) := by
  have hgen := cht_presentation_balance_gen hPT hTS hT hn
  have hpos : 0 < Module.finrank k H0Dual := Module.finrank_pos
  rw [hH0, Finset.sum_eq_zero fun v hv ↦ by rw [hBalT v hv, sub_self],
    Finset.sum_eq_zero fun v hv ↦ by rw [hBalComp v hv, sub_self],
    oddArchSum_int_eq F h2 n] at hgen
  omega
end FiniteDimBalance
end PresentationBalance

/-- Krull dimension 1 + |T|*n^2 + [F:Q]*C(n,2) of the completed crystalline local ring R^loc. -/
noncomputable def locCrystallineKrullDim (F : Type w) [Field F] [NumberField F] {V : Type*}
    (T : Finset V) (n : ℕ) : ℤ :=
  1 + (T.card * n ^ 2 : ℤ) + (Module.finrank ℚ F * Nat.choose n 2 : ℤ)
/-- Krull dimension 1 + (|T|*n^2 - 1) + q of the Taylor-Wiles framing and diamond ring S_infty. -/
def twFramingKrullDim {V : Type*} (T : Finset V) (n q : ℕ) : ℤ :=
  1 + ((T.card * n ^ 2 : ℤ) - 1) + (q : ℤ)
/-- Relative generator-relation balance q - r - 1 - [F:Q]*C(n,2) over R^loc with q TW primes. -/
noncomputable def twRelativeGenBalance (F : Type w) [Field F] [NumberField F] (n q r : ℕ) : ℤ :=
  (q : ℤ) - (r : ℤ) - 1 - (Module.finrank ℚ F * Nat.choose n 2 : ℤ)
/-- CHT Proposition 2.3.5 Taylor-Wiles Krull dimension match canceling 1 and [F:Q]*C(n,2). -/
theorem cht_tw_krull_dim_match (F : Type w) [Field F] [NumberField F] {V : Type*}
    (T : Finset V) (n q : ℕ) :
    locCrystallineKrullDim F T n + twRelativeGenBalance F n q 0 = twFramingKrullDim T n q ∧
      locCrystallineKrullDim F T n +
          ((T.card * n ^ 2 : ℤ) - 1 - (Module.finrank ℚ F * Nat.choose n 2 : ℤ)) =
        2 * (T.card * n ^ 2 : ℤ) := by
  unfold locCrystallineKrullDim twRelativeGenBalance twFramingKrullDim
  exact ⟨by ring, by ring⟩
/-- Defining relation ideal inside MvPowerSeries (Fin g) Rloc generated by r relation series. -/
noncomputable def hullRelationIdeal {Rloc : Type u} [CommRing Rloc] {g r : ℕ}
    (J : Fin r → MvPowerSeries (Fin g) Rloc) : Ideal (MvPowerSeries (Fin g) Rloc) :=
  Ideal.span (Set.range J)
/-- Canonical surjective Rloc-algebra map onto the presented hull Rloc[[X_1..X_g]]/(J). -/
noncomputable def hullQuotMk {Rloc : Type u} [CommRing Rloc] {g r : ℕ}
    (J : Fin r → MvPowerSeries (Fin g) Rloc) :
    MvPowerSeries (Fin g) Rloc →ₐ[Rloc] (MvPowerSeries (Fin g) Rloc ⧸ hullRelationIdeal J) :=
  Ideal.Quotient.mkₐ Rloc (hullRelationIdeal J)
/-- The canonical hull quotient map is surjective and annihilates every relation J i. -/
theorem hullQuotMk_surj_and_kills {Rloc : Type u} [CommRing Rloc] {g r : ℕ}
    (J : Fin r → MvPowerSeries (Fin g) Rloc) :
    Function.Surjective (hullQuotMk J) ∧ ∀ i : Fin r, hullQuotMk J (J i) = 0 := by
  refine ⟨Ideal.Quotient.mk_surjective, fun i ↦ ?_⟩
  change Ideal.Quotient.mk (hullRelationIdeal J) (J i) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
/-- Universal property factoring any Rloc-algebra map killing J through the presented quotient. -/
noncomputable def hullQuotLift {Rloc : Type u} [CommRing Rloc] {B : Type v} [CommRing B]
    [Algebra Rloc B] {g r : ℕ} (J : Fin r → MvPowerSeries (Fin g) Rloc)
    (φ : MvPowerSeries (Fin g) Rloc →ₐ[Rloc] B) (hJ : ∀ i : Fin r, φ (J i) = 0) :
    (MvPowerSeries (Fin g) Rloc ⧸ hullRelationIdeal J) →ₐ[Rloc] B :=
  Ideal.Quotient.liftₐ (hullRelationIdeal J) φ (fun _ hf ↦
    (Ideal.span_le.mpr (fun _ ⟨i, hi⟩ ↦ hi ▸ hJ i) :
      hullRelationIdeal J ≤ RingHom.ker φ.toRingHom) hf)
/-- Composing hullQuotLift with the canonical projection hullQuotMk recovers φ. -/
theorem hullQuotLift_comp_mk {Rloc : Type u} [CommRing Rloc] {B : Type v} [CommRing B]
    [Algebra Rloc B] {g r : ℕ} (J : Fin r → MvPowerSeries (Fin g) Rloc)
    (φ : MvPowerSeries (Fin g) Rloc →ₐ[Rloc] B) (hJ : ∀ i : Fin r, φ (J i) = 0) :
    (hullQuotLift J φ hJ).comp (hullQuotMk J) = φ := AlgHom.ext fun _ ↦ rfl
/-- Augmentation Rloc-algebra retraction on the presented hull when relations lack constants. -/
noncomputable def hullAugmentAlgHom {Rloc : Type u} [CommRing Rloc] {g r : ℕ}
    (J : Fin r → MvPowerSeries (Fin g) Rloc)
    (h0 : ∀ i : Fin r, MvPowerSeries.constantCoeff (J i) = 0) :
    (MvPowerSeries (Fin g) Rloc ⧸ hullRelationIdeal J) →ₐ[Rloc] Rloc :=
  hullQuotLift J
    { toRingHom := MvPowerSeries.constantCoeff
      commutes' := fun c ↦ MvPowerSeries.constantCoeff_C c } h0
/-- Constant-term-free relations induce a split faithful embedding of Rloc into the hull. -/
theorem hullAugment_splits_inj {Rloc : Type u} [CommRing Rloc] {g r : ℕ}
    (J : Fin r → MvPowerSeries (Fin g) Rloc)
    (h0 : ∀ i : Fin r, MvPowerSeries.constantCoeff (J i) = 0) :
    (∀ c : Rloc, hullAugmentAlgHom J h0
        (algebraMap Rloc (MvPowerSeries (Fin g) Rloc ⧸ hullRelationIdeal J) c) = c) ∧
      Function.Injective
        (algebraMap Rloc (MvPowerSeries (Fin g) Rloc ⧸ hullRelationIdeal J)) := by
  have hsplit : ∀ c : Rloc, hullAugmentAlgHom J h0 (algebraMap Rloc _ c) = c :=
    fun c ↦ (hullAugmentAlgHom J h0).commutes c
  exact ⟨hsplit, fun c₁ c₂ hEq ↦
    (hsplit c₁).symm.trans ((congrArg (hullAugmentAlgHom J h0) hEq).trans (hsplit c₂))⟩

/-! ### 4. Ground Realizations and Sharpness Counterexamples -/

/-- The rational number two is not a square in Q, proved via 3-adic coprimality reduction. -/
theorem not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨q, hq⟩
  have h1 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hq2 : q ^ 2 = 2 := by rw [sq, ← hq]
    rw [← Rat.num_div_den q, div_pow] at hq2
    exact (div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz))).mp hq2
  have h2 : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hmod : ((q.num : ZMod 3) ^ 2) = 2 * ((q.den : ℤ) : ZMod 3) ^ 2 := by
    simpa using congrArg (Int.cast : ℤ → ZMod 3) h2
  have hboth : ∀ a b : ZMod 3, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hn0, hd0⟩ := hboth _ _ hmod
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
    (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num 3).mp hn0))
    (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (q.den : ℤ) 3).mp hd0)) q.reduced
/-- Scoped Fact instance registering nonsquareness of 2 in Q for QuadraticAlgebra Q 2 0. -/
scoped instance instFactNotIsSquareTwo : Fact (¬ IsSquare (2 : ℚ)) := ⟨not_isSquare_two_rat⟩
private theorem finrank_quadSqrtTwo : Module.finrank ℚ (QuadraticAlgebra ℚ 2 0) = 2 := by
  rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (2 : ℚ) 0), Fintype.card_fin]
/-- Scoped NumberField instance on the real quadratic extension Q(sqrt 2). -/
scoped instance instNumberFieldQuadTwo : NumberField (QuadraticAlgebra ℚ 2 0) where
  to_charZero := ⟨fun a b hab ↦
    Nat.cast_injective (R := ℚ) (by simpa using congrArg QuadraticAlgebra.re hab)⟩
  to_finiteDimensional := Module.Finite.of_basis (QuadraticAlgebra.basis (2 : ℚ) 0)
/-- Scoped IsTotallyReal instance proving every complex embedding of Q(sqrt 2) lands in R. -/
scoped instance instIsTotallyRealQuadTwo :
    NumberField.IsTotallyReal (QuadraticAlgebra ℚ 2 0) where
  isReal v := by
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    ext z
    rw [RingHom.star_apply, RCLike.star_def]
    set c := v.embedding (QuadraticAlgebra.omega : QuadraticAlgebra ℚ 2 0)
    have hw2 : c ^ 2 = 2 := by
      rw [← map_pow, QuadraticAlgebra.omega_pow_two_eq_add]
      simp [Algebra.smul_def, map_ofNat]
    have him : c.im = 0 := by
      have hre : c.re * c.re - c.im * c.im = 2 := by
        simpa [sq, Complex.mul_re] using congrArg Complex.re hw2
      have him2 : c.re * c.im + c.im * c.re = 0 := by
        simpa [sq, Complex.mul_im] using congrArg Complex.im hw2
      rcases mul_eq_zero.mp (show 2 * c.re * c.im = 0 by linarith) with h2re | hc_im
      · nlinarith [sq_nonneg c.im, show c.re = 0 by linarith]
      · exact hc_im
    have hconj_q : ∀ q : ℚ, (starRingEnd ℂ) (q : ℂ) = (q : ℂ) :=
      fun q ↦ Complex.conj_eq_iff_im.mpr (Complex.ratCast_im q)
    have hz : z = (z.re : QuadraticAlgebra ℚ 2 0) +
        (z.im : QuadraticAlgebra ℚ 2 0) * QuadraticAlgebra.omega := by
      ext
      · simp
      · simp
    rw [hz, map_add, map_mul, map_ratCast, map_ratCast, map_add, map_mul,
      Complex.conj_eq_iff_im.mpr him, hconj_q, hconj_q]
/-- Scoped Fact instance witnessing primality of 3 for ZMod 3 ground realizations. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Scoped Fact instance witnessing primality of 5 for ZMod 5 ground realizations. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Over Q(sqrt 2) at rank n = 2 and k = ZMod 3, odd archimedean H^0 dimensions sum to 2. -/
theorem oddArch_quadSqrtTwo_modThree :
    oddArchTotalFinrank (QuadraticAlgebra ℚ 2 0) 2 (ZMod 3) = 2 := by
  rw [oddArchTotalFinrank_eq (QuadraticAlgebra ℚ 2 0)
    (two_ne_zero_zmod_of_three_le (by decide : 3 ≤ 3)) 2, finrank_quadSqrtTwo]
  decide
/-- Over Q(sqrt 2) at rank n = 3 and k = ZMod 5, odd archimedean H^0 dimensions sum to 6. -/
theorem oddArch_quadSqrtTwo_modFive :
    oddArchTotalFinrank (QuadraticAlgebra ℚ 2 0) 3 (ZMod 5) = 6 := by
  rw [oddArchTotalFinrank_eq (QuadraticAlgebra ℚ 2 0)
    (two_ne_zero_zmod_of_three_le (by decide : 3 ≤ 5)) 3, finrank_quadSqrtTwo]
  decide
/-- Non-identity symmetric involution diag(1, -1) in GL_2(ZMod 3) realizing odd polarization. -/
def diagSignGL2Mod3 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  val := Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else -1)
  inv := Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else -1)
  val_inv := by decide
  inv_val := by decide
/-- Polarized adjoint invariants for symmetric diag(1, -1) in GL_2(ZMod 3) have dimension 1. -/
theorem finrank_polarized_diagSign :
    diagSignGL2Mod3.val.transpose = diagSignGL2Mod3.val ∧
      Module.finrank (ZMod 3) (polarizedAdjointSubmod diagSignGL2Mod3) = 1 := by
  have hsymm : diagSignGL2Mod3.val.transpose = diagSignGL2Mod3.val := by decide
  refine ⟨hsymm, ?_⟩
  rw [finrank_polarized_of_symm (two_ne_zero_zmod_of_three_le (by decide : 3 ≤ 3))
    diagSignGL2Mod3 hsymm]
  decide
/-- Standard alternating symplectic matrix [[0, 1], [-1, 0]] in GL_2(ZMod 3) for even polarity. -/
def symplecticGL2Mod3 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  val := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  val_inv := by decide
  inv_val := by decide
/-- Polarized adjoint invariants for skew-symmetric symplecticGL2Mod3 jump to dimension 3. -/
theorem finrank_polarized_symplectic :
    symplecticGL2Mod3.val.transpose = -symplecticGL2Mod3.val ∧
      Module.finrank (ZMod 3) (polarizedAdjointSubmod symplecticGL2Mod3) = 3 := by
  have hskew : symplecticGL2Mod3.val.transpose = -symplecticGL2Mod3.val := by decide
  exact ⟨hskew, finrank_polarized_of_skew (two_ne_zero_zmod_of_three_le (by decide : 3 ≤ 3))
    symplecticGL2Mod3 hskew⟩
/-- Standard nondegenerate dot-product bilinear pairing on Fin 2 -> k for ground Tate spaces. -/
def dotPairFin2 (k : Type u) [CommRing k] : (Fin 2 → k) →ₗ[k] (Fin 2 → k) →ₗ[k] k where
  toFun x := x 0 • LinearMap.proj 0 + x 1 • LinearMap.proj 1
  map_add' x y := LinearMap.ext fun z ↦ by
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
    ring
  map_smul' r x := LinearMap.ext fun z ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    ring
/-- Over any field k, the standard dot-product pairing on Fin 2 -> k is a perfect Tate pairing. -/
theorem isPerfect_dotPairFin2 (k : Type u) [Field k] : IsPerfectLocalTate (dotPairFin2 k) := by
  have hinj : Function.Injective (dotPairFin2 k).flip := fun y₁ y₂ hEq ↦ by
    ext i
    fin_cases i
    · simpa [dotPairFin2] using congrArg (· ![1, 0]) hEq
    · simpa [dotPairFin2] using congrArg (· ![0, 1]) hEq
  have hfin := (Module.Free.chooseBasis k (Fin 2 → k)).toDualEquiv.finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
/-- First-coordinate line ker(proj 1) inside Fin 2 -> k for ground local Selmer spaces. -/
def firstCoordLine (k : Type u) [CommRing k] : Submodule k (Fin 2 → k) :=
  LinearMap.ker (LinearMap.proj (R := k) (1 : Fin 2))
/-- The first-coordinate line inside Fin 2 -> k has exact k-dimension one. -/
theorem finrank_firstCoordLine (k : Type u) [Field k] :
    Module.finrank k (firstCoordLine k) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) (1 : Fin 2))
  rw [LinearMap.range_eq_top.mpr (fun c ↦ ⟨![0, c], rfl⟩), finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at hrn
  unfold firstCoordLine
  omega
/-- First-coordinate local embedding sending x in Fin m -> k to (x v, 0) at each place v. -/
def embedFirstLoc (k : Type u) [CommRing k] (m : ℕ) :
    (Fin m → k) →ₗ[k] ((_v : (Finset.univ : Finset (Fin m))) → Fin 2 → k) :=
  LinearMap.pi fun v ↦ (LinearMap.single k (fun _ : Fin 2 ↦ k) 0).comp (LinearMap.proj v.1)
/-- Second-coordinate local embedding sending (y, _) to (0, y v) at each place v in Fin m. -/
def embedSecondLoc (k : Type u) [CommRing k] (m d : ℕ) :
    ((Fin m → k) × (Fin d → k)) →ₗ[k]
      ((_v : (Finset.univ : Finset (Fin m))) → Fin 2 → k) :=
  LinearMap.pi fun v ↦ (LinearMap.single k (fun _ : Fin 2 ↦ k) 1).comp
    ((LinearMap.proj v.1).comp (LinearMap.fst k (Fin m → k) (Fin d → k)))
/-- Poitou-Tate middle Lagrangian exactness between embedFirstLoc and embedSecondLoc. -/
theorem range_embedSecondLoc_eq_orth {k : Type u} [Field k] (m d : ℕ) :
    LinearMap.range (embedSecondLoc k m d) =
      tateOrthogonal (sumLocalTatePairing Finset.univ (fun _ : Fin m ↦ dotPairFin2 k))
        (LinearMap.range (embedFirstLoc k m)) := by
  ext w
  simp only [LinearMap.mem_range, mem_tateOrthogonal]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨y, rfl⟩ _ ⟨x, rfl⟩
    change ∑ v : (Finset.univ : Finset (Fin m)),
      dotPairFin2 k (embedFirstLoc k m x v) (embedSecondLoc k m d y v) = 0
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [dotPairFin2, embedFirstLoc, embedSecondLoc]
  · have hw0 : ∀ v : (Finset.univ : Finset (Fin m)), w v 0 = 0 := fun v ↦ by
      let e_v : Fin m → k := Pi.single v.1 1
      have h := hw (embedFirstLoc k m e_v) ⟨e_v, rfl⟩
      change ∑ u : (Finset.univ : Finset (Fin m)),
        dotPairFin2 k (embedFirstLoc k m e_v u) (w u) = 0 at h
      rw [Finset.sum_eq_single v (fun u _ hne ↦ by
        have hne_val : u.1 ≠ v.1 := fun hval ↦ hne (Subtype.ext hval)
        simp [dotPairFin2, embedFirstLoc, e_v, Pi.single_eq_of_ne hne_val])
        (fun hv ↦ absurd (Finset.mem_univ v) hv)] at h
      simpa [dotPairFin2, embedFirstLoc, e_v] using h
    refine ⟨(fun v ↦ w ⟨v, Finset.mem_univ v⟩ 1, 0), funext fun v ↦ funext fun i ↦ ?_⟩
    fin_cases i
    · simpa [embedSecondLoc] using (hw0 v).symm
    · simp [embedSecondLoc]
/-- Canonical balanced Poitou-Tate Selmer complex over F, k, Fin m, and matrix rank n. -/
noncomputable def canonicalBalancedSelmer (F : Type w) [Field F] [NumberField F]
    (k : Type u) [Field k] (m n : ℕ) :
    GlobalSelmerComplex k (Fin m) Finset.univ
      ↥(⊥ : Submodule k (Fin 2 → k)) (Fin m → k)
      ((Fin m → k) × (Fin (oddArchTotalFinrank F n k) → k))
      ↥(⊥ : Submodule k (Fin 2 → k))
      ((Fin m → k) × (Fin (oddArchTotalFinrank F n k) → k))
      (fun _ ↦ k) (fun _ ↦ Fin 2 → k) (fun _ ↦ k) (fun _ ↦ Fin 2 → k)
      (NumberField.InfinitePlace F) (fun _ ↦ ↥(skewAdjointSubmod n k)) where
  loc1 := embedFirstLoc k m
  loc2 := embedSecondLoc k m (oddArchTotalFinrank F n k)
  locH2 := LinearMap.pi fun v ↦ (LinearMap.proj v.1).comp (LinearMap.fst k _ _)
  dualH0Map :=
    { toFun := fun _ ↦ (LinearMap.proj 0).comp (Submodule.subtype _)
      map_add' := fun _ _ ↦ LinearMap.ext fun x ↦ by simp [(Submodule.mem_bot k).mp x.2]
      map_smul' := fun _ _ ↦ LinearMap.ext fun x ↦ by simp [(Submodule.mem_bot k).mp x.2] }
  shaEquiv :=
    { toFun := fun y ↦ ⟨(0, -y.1.2), rfl⟩
      invFun := fun z ↦ ⟨(0, -z.1.2), funext fun _ ↦ by simp [embedSecondLoc]⟩
      map_add' := fun x y ↦ Subtype.ext (Prod.ext (zero_add 0).symm (neg_add x.1.2 y.1.2))
      map_smul' := fun r x ↦ Subtype.ext (Prod.ext (smul_zero r).symm (smul_neg r x.1.2).symm)
      left_inv := fun y ↦ Subtype.ext <| Prod.ext
        (funext fun v ↦ (by simpa [embedSecondLoc] using
          (congrFun (congrFun y.2 ⟨v, Finset.mem_univ v⟩) 1).symm : 0 = y.1.1 v))
        (neg_neg y.1.2)
      right_inv := fun z ↦ Subtype.ext <| Prod.ext
        (funext fun v ↦ (congrFun z.2 ⟨v, Finset.mem_univ v⟩).symm) (neg_neg z.1.2) }
  tatePair _ := dotPairFin2 k
  locCond _ := firstCoordLine k
/-- General exactness theorem proving canonicalBalancedSelmer satisfies IsPoitouTateExact. -/
theorem isPoitouTate_canonicalSelmer (F : Type w) [Field F] [NumberField F]
    {k : Type u} [Field k] (m n : ℕ) :
    IsPoitouTateExact (canonicalBalancedSelmer F k m n) := by
  refine ⟨fun _ _ ↦ isPerfect_dotPairFin2 k,
    range_embedSecondLoc_eq_orth m (oddArchTotalFinrank F n k), ⟨?_, ?_⟩, ?_⟩
  · ext u
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    have hku : (canonicalBalancedSelmer F k m n).dualH0Map u = 0 := LinearMap.ext fun x ↦ by
      have hx0 : x = (0 : ↥(⊥ : Submodule k (Fin 2 → k))) :=
        Subtype.ext ((Submodule.mem_bot k).mp x.2)
      rw [hx0, map_zero, LinearMap.zero_apply]
    exact ⟨fun _ ↦ ⟨(fun v ↦ u ⟨v, Finset.mem_univ v⟩, 0), rfl⟩, fun _ ↦ hku⟩
  · intro f
    refine ⟨0, LinearMap.ext fun x ↦ ?_⟩
    have hx0 : x = (0 : ↥(⊥ : Submodule k (Fin 2 → k))) :=
      Subtype.ext ((Submodule.mem_bot k).mp x.2)
    rw [map_zero, LinearMap.zero_apply, hx0, map_zero]
  · rw [finrank_bot, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, ← Nat.cast_sum]
    have hloc : ∑ _v ∈ (Finset.univ : Finset (Fin m)),
        ((Module.finrank k (Fin 2 → k) : ℤ) - (Module.finrank k k : ℤ) -
          (Module.finrank k k : ℤ)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_self]
        norm_num
    rw [hloc]
    dsimp only [oddArchTotalFinrank]
    omega
/-- First closed ground Selmer complex over ZMod 3, Q(sqrt 2), rank 2, and |S| = |T| = 2. -/
noncomputable def modThreeQuadSelmer :
    GlobalSelmerComplex (ZMod 3) (Fin 2) Finset.univ
      ↥(⊥ : Submodule (ZMod 3) (Fin 2 → ZMod 3)) (Fin 2 → ZMod 3)
      ((Fin 2 → ZMod 3) ×
        (Fin (oddArchTotalFinrank (QuadraticAlgebra ℚ 2 0) 2 (ZMod 3)) → ZMod 3))
      ↥(⊥ : Submodule (ZMod 3) (Fin 2 → ZMod 3))
      ((Fin 2 → ZMod 3) ×
        (Fin (oddArchTotalFinrank (QuadraticAlgebra ℚ 2 0) 2 (ZMod 3)) → ZMod 3))
      (fun _ ↦ ZMod 3) (fun _ ↦ Fin 2 → ZMod 3) (fun _ ↦ ZMod 3) (fun _ ↦ Fin 2 → ZMod 3)
      (NumberField.InfinitePlace (QuadraticAlgebra ℚ 2 0))
      (fun _ ↦ ↥(skewAdjointSubmod 2 (ZMod 3))) :=
  canonicalBalancedSelmer (QuadraticAlgebra ℚ 2 0) (ZMod 3) 2 2
/-- Exactness verification confirming modThreeQuadSelmer satisfies IsPoitouTateExact. -/
theorem isPoitouTate_modThreeQuad : IsPoitouTateExact modThreeQuadSelmer :=
  isPoitouTate_canonicalSelmer (QuadraticAlgebra ℚ 2 0) 2 2
/-- Ground evaluation confirming modThreeQuadSelmer has CHT balance 2*2^2 - 1 - 2*1 = 5. -/
theorem modThreeQuad_balance_eq :
    (tFramedGenCount modThreeQuadSelmer Finset.univ 2 : ℤ) -
      (dualSelmerRelCount modThreeQuadSelmer : ℤ) = 5 := by
  have hbal := cht_presentation_balance_odd (QuadraticAlgebra ℚ 2 0)
    (two_ne_zero_zmod_of_three_le (by decide : 3 ≤ 3)) (by decide : 1 ≤ 2)
    (C := modThreeQuadSelmer) (T := Finset.univ)
    isPoitouTate_modThreeQuad (Finset.Subset.refl _) ⟨0, Finset.mem_univ 0⟩
    (finrank_bot (ZMod 3) (Fin 2 → ZMod 3)) (finrank_bot (ZMod 3) (Fin 2 → ZMod 3))
    (fun _ _ ↦ (finrank_firstCoordLine (ZMod 3)).trans (Module.finrank_self _).symm)
    (fun _ _ ↦ (finrank_firstCoordLine (ZMod 3)).trans (Module.finrank_self _).symm)
  rw [hbal, finrank_quadSqrtTwo, Finset.card_univ, Fintype.card_fin]
  decide
/-- Proper two-element framing subset {0, 1} inside Fin 3 for modFiveProperSelmer. -/
def twoPlaceSubsetFin3 : Finset (Fin 3) := {0, 1}
/-- Second closed ground Selmer complex over ZMod 5, base Q, rank 3, and proper T subset S. -/
noncomputable def modFiveProperSelmer :
    GlobalSelmerComplex (ZMod 5) (Fin 3) Finset.univ
      ↥(⊥ : Submodule (ZMod 5) (Fin 2 → ZMod 5)) (Fin 3 → ZMod 5)
      ((Fin 3 → ZMod 5) × (Fin (oddArchTotalFinrank ℚ 3 (ZMod 5)) → ZMod 5))
      ↥(⊥ : Submodule (ZMod 5) (Fin 2 → ZMod 5))
      ((Fin 3 → ZMod 5) × (Fin (oddArchTotalFinrank ℚ 3 (ZMod 5)) → ZMod 5))
      (fun _ ↦ ZMod 5) (fun _ ↦ Fin 2 → ZMod 5) (fun _ ↦ ZMod 5) (fun _ ↦ Fin 2 → ZMod 5)
      (NumberField.InfinitePlace ℚ) (fun _ ↦ ↥(skewAdjointSubmod 3 (ZMod 5))) :=
  canonicalBalancedSelmer ℚ (ZMod 5) 3 3
/-- Exactness verification confirming modFiveProperSelmer satisfies IsPoitouTateExact. -/
theorem isPoitouTate_modFiveProper : IsPoitouTateExact modFiveProperSelmer :=
  isPoitouTate_canonicalSelmer ℚ 3 3
/-- Ground balance for modFiveProperSelmer on T = {0, 1} subset Fin 3 at rank 3 equals 14. -/
theorem modFiveProper_balance_eq :
    twoPlaceSubsetFin3 ⊂ Finset.univ ∧
      (tFramedGenCount modFiveProperSelmer twoPlaceSubsetFin3 3 : ℤ) -
        (dualSelmerRelCount modFiveProperSelmer : ℤ) = 14 := by
  have hssub : twoPlaceSubsetFin3 ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun hEq ↦ by
      have hmem : (2 : Fin 3) ∈ twoPlaceSubsetFin3 := hEq ▸ Finset.mem_univ 2
      revert hmem
      decide⟩
  have hbal := cht_presentation_balance_odd ℚ
    (two_ne_zero_zmod_of_three_le (by decide : 3 ≤ 5)) (by decide : 1 ≤ 3)
    (C := modFiveProperSelmer) (T := twoPlaceSubsetFin3)
    isPoitouTate_modFiveProper (Finset.subset_univ _) ⟨0, by decide⟩
    (finrank_bot (ZMod 5) (Fin 2 → ZMod 5)) (finrank_bot (ZMod 5) (Fin 2 → ZMod 5))
    (fun _ _ ↦ (finrank_firstCoordLine (ZMod 5)).trans (Module.finrank_self _).symm)
    (fun _ _ ↦ (finrank_firstCoordLine (ZMod 5)).trans (Module.finrank_self _).symm)
  rw [hbal, Module.finrank_self, show twoPlaceSubsetFin3.card = 2 by decide]
  exact ⟨hssub, by decide⟩
/-- Concrete constant-term-free quadratic relation pair inside MvPowerSeries (Fin 3) (ZMod 3). -/
noncomputable def quadModThreeRels : Fin 2 → MvPowerSeries (Fin 3) (ZMod 3) :=
  ![MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 * MvPowerSeries.X 2,
    MvPowerSeries.X 1 ^ 2 - MvPowerSeries.X 0 * MvPowerSeries.X 2]
/-- Ground verification that ZMod 3 embeds faithfully into the presented power-series hull. -/
theorem quadModThreeRels_augment_inj :
    Function.Injective
      (algebraMap (ZMod 3)
        (MvPowerSeries (Fin 3) (ZMod 3) ⧸ hullRelationIdeal quadModThreeRels)) := by
  refine (hullAugment_splits_inj quadModThreeRels ?_).2
  intro i
  fin_cases i
  · simp [quadModThreeRels]
  · simp [quadModThreeRels]
/-- Even polarization defect: crystalline excess minus even archimedean sum is -[F:Q]*n < 0. -/
theorem evenPolarization_defect_neg (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (Module.finrank ℚ F * Nat.choose n 2 : ℤ) - (evenArchTotalFinrank F n k : ℤ) =
        -(Module.finrank ℚ F * n : ℤ) ∧
      (Module.finrank ℚ F * Nat.choose n 2 : ℤ) - (evenArchTotalFinrank F n k : ℤ) < 0 := by
  have hEq : (Module.finrank ℚ F * Nat.choose n 2 : ℤ) - (evenArchTotalFinrank F n k : ℤ) =
      -(Module.finrank ℚ F * n : ℤ) := by
    rw [evenArchTotalFinrank_eq F h2 n]
    push_cast
    ring
  have hprod : 0 < Module.finrank ℚ F * n := Nat.mul_pos Module.finrank_pos hn
  rw [hEq]
  exact ⟨rfl, by omega⟩
/-- Under even polarization, patched ring dimension falls strictly below dim S_infty. -/
theorem evenPolarization_patching_lt (F : Type w) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {V : Type*} (T : Finset V) {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    locCrystallineKrullDim F T n + ((q : ℤ) - 1 - (evenArchTotalFinrank F n k : ℤ)) <
      twFramingKrullDim T n q := by
  obtain ⟨hdef, hneg⟩ := evenPolarization_defect_neg F h2 hn
  unfold locCrystallineKrullDim twFramingKrullDim
  linarith
/-- Third closed ground Selmer complex with nonvanishing H0Dual = Fin 2 -> ZMod 3 (dim 2). -/
noncomputable def obstructedDualSelmer :
    GlobalSelmerComplex (ZMod 3) (Fin 2) Finset.univ
      ↥(⊥ : Submodule (ZMod 3) (Fin 2 → ZMod 3)) (Fin 2 → ZMod 3)
      ((Fin 2 → ZMod 3) × (Fin 4 → ZMod 3))
      (Fin 2 → ZMod 3) ((Fin 2 → ZMod 3) × (Fin 4 → ZMod 3))
      (fun _ ↦ ↥(firstCoordLine (ZMod 3))) (fun _ ↦ Fin 2 → ZMod 3)
      (fun _ ↦ Fin 2 → ZMod 3) (fun _ ↦ Fin 2 → ZMod 3)
      (NumberField.InfinitePlace (QuadraticAlgebra ℚ 2 0))
      (fun _ ↦ ↥(skewAdjointSubmod 2 (ZMod 3))) where
  loc1 := embedFirstLoc (ZMod 3) 2
  loc2 := embedSecondLoc (ZMod 3) 2 4
  locH2 := (LinearMap.pi fun v : (Finset.univ : Finset (Fin 2)) ↦
    if v.1 = 0 then LinearMap.id else 0).comp (LinearMap.fst _ _ _)
  dualH0Map := (dotPairFin2 (ZMod 3)).comp (LinearMap.proj ⟨1, Finset.mem_univ 1⟩)
  shaEquiv :=
    { toFun := fun y ↦ ⟨(0, -y.1.2), funext fun v ↦ by
        by_cases hv : v.1 = 0
        · simp [hv]
        · simp [hv]⟩
      invFun := fun z ↦ ⟨(0, -z.1.2), funext fun _ ↦ by simp [embedSecondLoc]⟩
      map_add' := fun x y ↦ Subtype.ext (Prod.ext (by simp) (neg_add x.1.2 y.1.2))
      map_smul' := fun r x ↦ Subtype.ext (Prod.ext (by simp) (smul_neg r x.1.2).symm)
      left_inv := fun y ↦ Subtype.ext <| Prod.ext
        (funext fun v ↦ by simpa [embedSecondLoc] using
          (congrFun (congrFun y.2 ⟨v, Finset.mem_univ v⟩) 1).symm)
        (neg_neg y.1.2)
      right_inv := fun z ↦ Subtype.ext <| Prod.ext
        (funext fun i ↦ (congrFun (congrFun z.2 ⟨0, Finset.mem_univ 0⟩) i).symm)
        (neg_neg z.1.2) }
  tatePair _ := dotPairFin2 (ZMod 3)
  locCond _ := firstCoordLine (ZMod 3)
/-- Exactness verification confirming obstructedDualSelmer satisfies IsPoitouTateExact. -/
theorem isPoitouTate_obstructedDual : IsPoitouTateExact obstructedDualSelmer := by
  have hperf := isPerfect_dotPairFin2 (ZMod 3)
  have hflip_eq : (dotPairFin2 (ZMod 3)).flip = dotPairFin2 (ZMod 3) :=
    LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
      change b 0 * a 0 + b 1 * a 1 = a 0 * b 0 + a 1 * b 1
      ring
  refine ⟨fun _ _ ↦ hperf, range_embedSecondLoc_eq_orth 2 4, ⟨?_, ?_⟩, ?_⟩
  · ext u
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun hu ↦ ?_, fun ⟨_, hz⟩ ↦ hz ▸ by simp [obstructedDualSelmer]⟩
    have hu1 : u ⟨1, Finset.mem_univ 1⟩ = 0 := hperf.1 <| by
      rw [hflip_eq, map_zero]
      exact hu
    refine ⟨(u ⟨0, Finset.mem_univ 0⟩, 0), funext fun ⟨v0, _⟩ ↦ ?_⟩
    fin_cases v0
    · rfl
    · simpa [obstructedDualSelmer] using hu1.symm
  · intro f
    obtain ⟨w₁, hw₁⟩ := hperf.2 f
    rw [hflip_eq] at hw₁
    exact ⟨fun v ↦ if v.1 = 1 then w₁ else 0, hw₁⟩
  · have harch : ∑ _w : NumberField.InfinitePlace (QuadraticAlgebra ℚ 2 0),
        (Module.finrank (ZMod 3) ↥(skewAdjointSubmod 2 (ZMod 3)) : ℤ) = 2 := by
      rw [← Nat.cast_sum]
      exact_mod_cast oddArch_quadSqrtTwo_modThree
    rw [harch, finrank_bot, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Fin.sum_univ_two, Module.finrank_pi,
      Fintype.card_fin, finrank_firstCoordLine]
    norm_num
/-- Ground sharpness check: obstructedDualSelmer drops g - r to 3, strictly below 5. -/
theorem obstructedDual_balance_lt :
    (tFramedGenCount obstructedDualSelmer Finset.univ 2 : ℤ) -
        (dualSelmerRelCount obstructedDualSelmer : ℤ) = 3 ∧
      (tFramedGenCount obstructedDualSelmer Finset.univ 2 : ℤ) -
        (dualSelmerRelCount obstructedDualSelmer : ℤ) <
          (tFramedGenCount modThreeQuadSelmer Finset.univ 2 : ℤ) -
            (dualSelmerRelCount modThreeQuadSelmer : ℤ) := by
  have hgen := cht_presentation_balance_gen (C := obstructedDualSelmer) (T := Finset.univ)
    isPoitouTate_obstructedDual (Finset.Subset.refl _) ⟨0, Finset.mem_univ 0⟩ (by decide : 1 ≤ 2)
  have harch : ∑ _w : NumberField.InfinitePlace (QuadraticAlgebra ℚ 2 0),
      (Module.finrank (ZMod 3) ↥(skewAdjointSubmod 2 (ZMod 3)) : ℤ) = 2 := by
    rw [← Nat.cast_sum]
    exact_mod_cast oddArch_quadSqrtTwo_modThree
  rw [finrank_bot, Module.finrank_pi, Fintype.card_fin, harch,
    Finset.sum_eq_zero fun _ _ ↦ sub_self _, Finset.sdiff_self, Finset.sum_empty,
    Finset.card_univ, Fintype.card_fin] at hgen
  norm_num at hgen
  rw [hgen, modThreeQuad_balance_eq]
  exact ⟨rfl, by decide⟩

end NumberTheory.GaloisDeformation.PresentationDefectBound
