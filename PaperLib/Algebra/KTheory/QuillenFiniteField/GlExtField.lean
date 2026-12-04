/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlBrauerTrace
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomChern
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTransfer
public import PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-`r` Finite Field Extensions, Frobenius Diagonalization, and Monomial Brauer Lifts

For any finite field `F` of cardinality `q = Fintype.card F` and any `r ≥ 1`, this module
constructs the degree-`r` extension `FiniteExtField F r` (`𝔽_{q^r}`) inside `AlgebraicClosure F`
together with the explicit linear-algebraic machinery shared by both the odd-prime (`r = ord_ℓ(q)`)
and dyadic `q ≡ 3 (mod 4)` (`r = 2`) regimes of Quillen (1972):

1. **Extension Field `FiniteExtField F r ⊆ AlgebraicClosure F`**:
   - Defined as the fixed subfield `{x : AlgebraicClosure F | x ^ (q ^ r) = x}` of the `r`-th
     power of the `q`-Frobenius endomorphism.
   - `card_finiteExtField`: exact cardinality `Fintype.card (FiniteExtField F r) = q ^ r`.
   - `finrank_finiteExtField`: `Module.finrank F (FiniteExtField F r) = r`.
   - `extPrimElem`, `extPowerBasis`: primitive generator `α` of `(FiniteExtField F r)ˣ` and the
     explicit `F`-power basis `j ↦ α ^ j` (`j : Fin r`).
2. **Matrix Embedding & Frobenius Vandermonde Diagonalization**:
   - `extMulMat`, `extBlockHom : (FiniteExtField F r)ˣ →* GL (Fin r) F`: regular representation
     in the power basis `extPowerBasis`.
   - `extFrobMat : GL (Fin r) F`: matrix of the `q`-Frobenius `x ↦ x ^ q`, of order dividing `r`,
     conjugating `extBlockHom u` to `extBlockHom (u ^ q)`.
   - `extDiagMat : GL (Fin r) (AlgebraicClosure F)`: Vandermonde matrix `(α ^ (q ^ t)) ^ j`,
     simultaneously diagonalizing `extMulMat x` into `diag(x ^ (q ^ t))` and conjugating
     `extFrobMat` into a cyclic shift permutation matrix.
3. **Block Embedding `GL_m(𝔽_{q^r}) ↪ GL_N(𝔽_q)` and Irreducibility**:
   - `glExtToGlF`: block-entry embedding `GL (Fin m) (FiniteExtField F r) →* GL (Fin N) F` for
     `m * r ≤ N`, together with `glExtDiagMat` turning monomial matrices over `𝔽_{q^r}` into
     exact monomial matrices over `AlgebraicClosure F`.
   - `extBlockHom_irred_of_adamsOrder`: any `ζ ∈ (FiniteExtField F r)ˣ` of prime order `ℓ` with
     `r = adamsMulOrder q ℓ` acts irreducibly and fixed-point-freely on `Fin r → F`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–7.
-/

public noncomputable section

open scoped BigOperators Polynomial

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. The Degree-`r` Extension `FiniteExtField F r ⊆ AlgebraicClosure F` -/

section FiniteExtFieldDef

variable (F : Type) [Field F] [Fintype F]

/-- Prime power decomposition `Fintype.card F = p ^ d` for a finite field `F`. -/
private lemma card_finiteField_eq_ringChar_pow :
    ∃ d : ℕ, 1 ≤ d ∧ Fintype.card F = (ringChar F) ^ d := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  obtain ⟨n, hn⟩ := FiniteField.card F (ringChar F)
  exact ⟨n.val, n.pos, by simpa [Nat.card_eq_fintype_card] using hn.2⟩

/-- The `q`-Frobenius ring endomorphism `x ↦ x ^ q` on `AlgebraicClosure F` (`q = |F|`). -/
def algClosFrob : AlgebraicClosure F →+* AlgebraicClosure F := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP (AlgebraicClosure F) (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective (ringChar F)
  exact (frobenius (AlgebraicClosure F) (ringChar F)) ^
    (Classical.choose (card_finiteField_eq_ringChar_pow F))

theorem algClosFrob_apply (x : AlgebraicClosure F) :
    algClosFrob F x = x ^ Fintype.card F := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP (AlgebraicClosure F) (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective (ringChar F)
  unfold algClosFrob
  set d := Classical.choose (card_finiteField_eq_ringChar_pow F)
  have hd : Fintype.card F = (ringChar F) ^ d :=
    (Classical.choose_spec (card_finiteField_eq_ringChar_pow F)).2
  rw [hd]
  have hiter : ∀ k : ℕ, ((frobenius (AlgebraicClosure F) (ringChar F)) ^ k) x =
      x ^ ((ringChar F) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change frobenius (AlgebraicClosure F) (ringChar F)
        (((frobenius (AlgebraicClosure F) (ringChar F)) ^ k) x) = _
      rw [frobenius_def, ih, ← pow_mul, ← pow_succ]
  exact hiter d

theorem algClosFrob_pow_apply (r : ℕ) (x : AlgebraicClosure F) :
    ((algClosFrob F) ^ r) x = x ^ (Fintype.card F ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    change algClosFrob F (((algClosFrob F) ^ r) x) = _
    rw [algClosFrob_apply, ih, ← pow_mul, ← pow_succ]

/-- The degree-`r` finite extension subfield `𝔽_{q^r} = {x ∈ AlgebraicClosure F | x^(q^r) = x}`. -/
def FiniteExtSubfield (r : ℕ) : Subfield (AlgebraicClosure F) where
  carrier := {x : AlgebraicClosure F | x ^ (Fintype.card F ^ r) = x}
  zero_mem' := by
    change (0 : AlgebraicClosure F) ^ (Fintype.card F ^ r) = 0
    exact zero_pow (pow_ne_zero r Fintype.card_ne_zero)
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    change (a + b) ^ (Fintype.card F ^ r) = a + b
    rw [← algClosFrob_pow_apply, map_add, algClosFrob_pow_apply, algClosFrob_pow_apply, ha, hb]
  neg_mem' {a} ha := by
    change (-a) ^ (Fintype.card F ^ r) = -a
    rw [← algClosFrob_pow_apply, map_neg, algClosFrob_pow_apply, ha]
  mul_mem' {a b} ha hb := by
    change (a * b) ^ (Fintype.card F ^ r) = a * b
    rw [mul_pow, ha, hb]
  inv_mem' {a} ha := by
    change a⁻¹ ^ (Fintype.card F ^ r) = a⁻¹
    rw [inv_pow, ha]

/-- Type of elements of the degree-`r` finite extension `𝔽_{q^r}` inside `AlgebraicClosure F`. -/
abbrev FiniteExtField (r : ℕ) : Type := FiniteExtSubfield F r

theorem finiteExtField_pow_card (r : ℕ) (x : FiniteExtField F r) :
    x ^ (Fintype.card F ^ r) = x := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact x.2

/-- Base field embedding `F →+* FiniteExtField F r`. -/
def finiteExtBaseMap (r : ℕ) : F →+* FiniteExtField F r where
  toFun a := ⟨algebraMap F (AlgebraicClosure F) a, by
    change (algebraMap F (AlgebraicClosure F) a) ^ (Fintype.card F ^ r) =
      algebraMap F (AlgebraicClosure F) a
    rw [← map_pow, FiniteField.pow_card_pow r a]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

/-- Canonical `Algebra F (FiniteExtField F r)` structure induced by `finiteExtBaseMap`. -/
instance instAlgebraFiniteExtField (r : ℕ) : Algebra F (FiniteExtField F r) :=
  (finiteExtBaseMap F r).toAlgebra

@[simp]
theorem coe_algebraMap_finiteExtField (r : ℕ) (a : F) :
    ((algebraMap F (FiniteExtField F r) a : FiniteExtField F r) : AlgebraicClosure F) =
      algebraMap F (AlgebraicClosure F) a := by rfl

private lemma finiteExt_poly_sep_card (r : ℕ) (hr : 1 ≤ r) :
    let P : Polynomial (AlgebraicClosure F) :=
      Polynomial.X ^ (Fintype.card F ^ r) - Polynomial.X
    P.roots.Nodup ∧ P.roots.card = Fintype.card F ^ r ∧
      ∀ x : AlgebraicClosure F, x ∈ P.roots ↔ x ∈ FiniteExtSubfield F r := by
  intro P
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqr2 : 2 ≤ Fintype.card F ^ r :=
    le_trans hq2 (Nat.le_self_pow (by omega) _)
  have hdeg : P.natDegree = Fintype.card F ^ r := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  have hne0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hchar : ((Fintype.card F ^ r : ℕ) : AlgebraicClosure F) = 0 := by
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    have : CharP (AlgebraicClosure F) (ringChar F) :=
      charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective (ringChar F)
    obtain ⟨d, hd1, hcard⟩ := card_finiteField_eq_ringChar_pow F
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) (ringChar F), hcard, ← pow_mul]
    exact dvd_pow_self (ringChar F) (Nat.mul_ne_zero (by omega) (by omega))
  have hderiv : Polynomial.derivative P = -1 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hchar, Polynomial.C_0, zero_mul, zero_sub]
  have hsep : Polynomial.Separable P := by
    rw [Polynomial.Separable, hderiv]
    exact ⟨0, -1, by ring⟩
  refine ⟨Polynomial.nodup_roots hsep, ?_, fun x ↦ ?_⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  · rw [Polynomial.mem_roots hne0, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rfl

/-- `FiniteExtField F r` is finite for every `r ≥ 1`, with cardinality `q ^ r`. -/
theorem finite_finiteExtField (r : ℕ) (hr : 1 ≤ r) : Finite (FiniteExtField F r) := by
  classical
  obtain ⟨_, _, hmem⟩ := finiteExt_poly_sep_card F r hr
  let P : Polynomial (AlgebraicClosure F) :=
    Polynomial.X ^ (Fintype.card F ^ r) - Polynomial.X
  have hfin : (FiniteExtSubfield F r : Set (AlgebraicClosure F)).Finite := by
    refine (P.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
    exact Multiset.mem_toFinset.mpr ((hmem x).mpr hx)
  exact hfin.to_subtype

/-- Explicit `Fintype` instance on `FiniteExtField F r` (built from the roots of `X^(q^r) - X`). -/
@[implicit_reducible]
def fintypeFiniteExtField (r : ℕ) (hr : 1 ≤ r) : Fintype (FiniteExtField F r) :=
  @Fintype.ofFinite (FiniteExtField F r) (finite_finiteExtField F r hr)

theorem natCard_finiteExtField (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (FiniteExtField F r) = Fintype.card F ^ r := by
  classical
  let _ := fintypeFiniteExtField F r hr
  obtain ⟨hnodup, hcard, hmem⟩ := finiteExt_poly_sep_card F r hr
  let P : Polynomial (AlgebraicClosure F) :=
    Polynomial.X ^ (Fintype.card F ^ r) - Polynomial.X
  let e : FiniteExtField F r ≃ {x : AlgebraicClosure F // x ∈ P.roots.toFinset} :=
    { toFun := fun x ↦ ⟨x.1, Multiset.mem_toFinset.mpr ((hmem x.1).mpr x.2)⟩
      invFun := fun x ↦ ⟨x.1, (hmem x.1).mp (Multiset.mem_toFinset.mp x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup hnodup, hcard]

theorem finrank_finiteExtField (r : ℕ) (hr : 1 ≤ r) :
    Module.finrank F (FiniteExtField F r) = r := by
  let _ := fintypeFiniteExtField F r hr
  have h1 : Fintype.card F ^ Module.finrank F (FiniteExtField F r) =
      Fintype.card (FiniteExtField F r) := by
    have hcard := Module.card_eq_pow_finrank (K := F) (V := FiniteExtField F r)
    simpa [Nat.card_eq_fintype_card] using hcard.symm
  have h2 : Fintype.card (FiniteExtField F r) = Fintype.card F ^ r := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_finiteExtField F r hr
  exact Nat.pow_right_injective Fintype.one_lt_card (h1.trans h2)

/-- A chosen primitive generator of the cyclic multiplicative group `(FiniteExtField F r)ˣ`. -/
def extPrimElem (r : ℕ) (hr : 1 ≤ r) : (FiniteExtField F r)ˣ :=
  let _ := fintypeFiniteExtField F r hr
  Classical.choose (IsCyclic.exists_generator (α := (FiniteExtField F r)ˣ))

theorem orderOf_extPrimElem (r : ℕ) (hr : 1 ≤ r) :
    orderOf (extPrimElem F r hr) = Fintype.card F ^ r - 1 := by
  classical
  let _ := fintypeFiniteExtField F r hr
  have hgen : ∀ x : (FiniteExtField F r)ˣ, x ∈ Subgroup.zpowers (extPrimElem F r hr) :=
    Classical.choose_spec (IsCyclic.exists_generator (α := (FiniteExtField F r)ˣ))
  have hord := orderOf_eq_card_of_forall_mem_zpowers hgen
  rw [hord, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
    natCard_finiteExtField F r hr]

theorem extPrimElem_adjoin_eq_top (r : ℕ) (hr : 1 ≤ r) :
    Algebra.adjoin F ({(extPrimElem F r hr : FiniteExtField F r)} :
      Set (FiniteExtField F r)) = ⊤ := by
  let _ := fintypeFiniteExtField F r hr
  have hgen : ∀ x : (FiniteExtField F r)ˣ, x ∈ Subgroup.zpowers (extPrimElem F r hr) :=
    Classical.choose_spec (IsCyclic.exists_generator (α := (FiniteExtField F r)ˣ))
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · subst hx; exact Subalgebra.zero_mem _
  · let u : (FiniteExtField F r)ˣ := Units.mk0 x hx
    obtain ⟨k, hk⟩ := hgen u
    have hord_pos : 0 < orderOf (extPrimElem F r hr) := by
      rw [orderOf_extPrimElem F r hr]
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have : 2 ≤ Fintype.card F ^ r := le_trans hq2 (Nat.le_self_pow (by omega) _)
      omega
    have hnn : 0 ≤ k % (orderOf (extPrimElem F r hr) : ℤ) :=
      Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord_pos.ne')
    have hpow : (extPrimElem F r hr) ^ (k % (orderOf (extPrimElem F r hr) : ℤ)).toNat = u := by
      have h1 := zpow_mod_orderOf (extPrimElem F r hr) k
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, h1]
      exact hk
    have hx_eq : ((extPrimElem F r hr : FiniteExtField F r)) ^
        (k % (orderOf (extPrimElem F r hr) : ℤ)).toNat = x := by
      have := congrArg Units.val hpow
      simpa [Units.val_pow_eq_pow_val, u] using this
    rw [← hx_eq]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _

/-- The `F`-power basis `j ↦ (extPrimElem F r hr) ^ j` (`j : Fin r`) of `FiniteExtField F r`. -/
def extPowerBasis (r : ℕ) (hr : 1 ≤ r) : Module.Basis (Fin r) F (FiniteExtField F r) := by
  let _ := fintypeFiniteExtField F r hr
  have : Module.Finite F (FiniteExtField F r) := Module.Finite.of_finite
  have hint : IsIntegral F (extPrimElem F r hr : FiniteExtField F r) :=
    Algebra.IsIntegral.isIntegral _
  let pb : PowerBasis F (IntermediateField.adjoin F
      ({(extPrimElem F r hr : FiniteExtField F r)} : Set (FiniteExtField F r))) :=
    IntermediateField.adjoin.powerBasis hint
  have htop : IntermediateField.adjoin F ({(extPrimElem F r hr : FiniteExtField F r)} :
      Set (FiniteExtField F r)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h1 : x ∈ Algebra.adjoin F ({(extPrimElem F r hr : FiniteExtField F r)} :
        Set (FiniteExtField F r)) := by rw [extPrimElem_adjoin_eq_top F r hr]; trivial
    exact IntermediateField.algebra_adjoin_le_adjoin F _ h1
  let eAlg : IntermediateField.adjoin F ({(extPrimElem F r hr : FiniteExtField F r)} :
      Set (FiniteExtField F r)) ≃ₐ[F] FiniteExtField F r :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have hdim : pb.dim = r := by
    have h1 : Module.finrank F (IntermediateField.adjoin F
        ({(extPrimElem F r hr : FiniteExtField F r)} : Set (FiniteExtField F r))) = pb.dim :=
      pb.finrank
    have h2 : Module.finrank F (IntermediateField.adjoin F
        ({(extPrimElem F r hr : FiniteExtField F r)} : Set (FiniteExtField F r))) =
        Module.finrank F (FiniteExtField F r) :=
      eAlg.toLinearEquiv.finrank_eq
    rw [finrank_finiteExtField F r hr] at h2
    exact h1.symm.trans h2
  exact (pb.basis.map eAlg.toLinearEquiv).reindex (finCongr hdim)

@[simp]
theorem extPowerBasis_apply (r : ℕ) (hr : 1 ≤ r) (j : Fin r) :
    extPowerBasis F r hr j = (extPrimElem F r hr : FiniteExtField F r) ^ j.val := by
  let _ := fintypeFiniteExtField F r hr
  have : Module.Finite F (FiniteExtField F r) := Module.Finite.of_finite
  unfold extPowerBasis
  simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, PowerBasis.coe_basis,
    finCongr_symm, finCongr_apply, Fin.val_cast]
  change ((⟨(extPrimElem F r hr : FiniteExtField F r),
    IntermediateField.mem_adjoin_simple_self F _⟩ :
      IntermediateField.adjoin F ({(extPrimElem F r hr : FiniteExtField F r)} :
        Set (FiniteExtField F r))) ^ j.val : FiniteExtField F r) = _
  simp

end FiniteExtFieldDef

/-! ### 2. Regular Matrix Embedding, Frobenius Matrix, and Vandermonde Diagonalization -/

section ExtMatrixAndDiag

variable (F : Type) [Field F] [Fintype F]

/-- Left-multiplication matrix of `x ∈ FiniteExtField F r` in the power basis `extPowerBasis`. -/
def extMulMat (r : ℕ) (hr : 1 ≤ r) :
    FiniteExtField F r →ₐ[F] Matrix (Fin r) (Fin r) F :=
  (LinearMap.toMatrixAlgEquiv (extPowerBasis F r hr)).toAlgHom.comp
    (Algebra.lmul F (FiniteExtField F r))

/-- Group embedding `𝔽_{q^r}ˣ →* GL_r(F)` via left multiplication in `extPowerBasis`. -/
def extBlockHom (r : ℕ) (hr : 1 ≤ r) :
    (FiniteExtField F r)ˣ →* Matrix.GeneralLinearGroup (Fin r) F :=
  Units.map (extMulMat F r hr).toMonoidHom

theorem extBlockHom_val (r : ℕ) (hr : 1 ≤ r) (u : (FiniteExtField F r)ˣ) :
    (extBlockHom F r hr u).1 = extMulMat F r hr u.1 := by rfl

theorem extMulMat_injective (r : ℕ) (hr : 1 ≤ r) :
    Function.Injective (extMulMat F r hr) := fun a b hab ↦ by
  have hlin : Algebra.lmul F (FiniteExtField F r) a = Algebra.lmul F (FiniteExtField F r) b :=
    (LinearMap.toMatrixAlgEquiv (extPowerBasis F r hr)).injective hab
  have h1 := LinearMap.congr_fun hlin 1
  change a * 1 = b * 1 at h1
  rwa [mul_one, mul_one] at h1

theorem extBlockHom_injective (r : ℕ) (hr : 1 ≤ r) :
    Function.Injective (extBlockHom F r hr) := by
  intro u v huv
  have hmat : extMulMat F r hr u.1 = extMulMat F r hr v.1 := congrArg Units.val huv
  have hlin : Algebra.lmul F (FiniteExtField F r) u.1 =
      Algebra.lmul F (FiniteExtField F r) v.1 :=
    (LinearMap.toMatrixAlgEquiv (extPowerBasis F r hr)).injective hmat
  have h1 := LinearMap.congr_fun hlin 1
  change u.1 * 1 = v.1 * 1 at h1
  rw [mul_one, mul_one] at h1
  exact Units.ext h1

/-- The `q`-Frobenius `F`-algebra automorphism `x ↦ x ^ q` of `FiniteExtField F r` (`1 ≤ r`). -/
def extFrobEquiv (r : ℕ) (hr : 1 ≤ r) : FiniteExtField F r ≃ₐ[F] FiniteExtField F r :=
  let φ : FiniteExtField F r →ₐ[F] FiniteExtField F r :=
    { toFun := fun x ↦ ⟨algClosFrob F x.1, by
        change (algClosFrob F x.1) ^ (Fintype.card F ^ r) = algClosFrob F x.1
        rw [← map_pow, x.2]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.1 b.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1)
      commutes' := fun a ↦ Subtype.ext (by
        change algClosFrob F (algebraMap F (AlgebraicClosure F) a) =
          algebraMap F (AlgebraicClosure F) a
        rw [algClosFrob_apply, ← map_pow, FiniteField.pow_card a]) }
  AlgEquiv.ofBijective φ ⟨φ.injective, fun y ↦ by
    refine ⟨y ^ (Fintype.card F ^ (r - 1)), Subtype.ext ?_⟩
    change algClosFrob F ((y ^ (Fintype.card F ^ (r - 1)) : FiniteExtField F r) :
      AlgebraicClosure F) = y.1
    rw [SubmonoidClass.coe_pow, algClosFrob_apply, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hr]
    exact y.2⟩

theorem extFrobEquiv_apply (r : ℕ) (hr : 1 ≤ r) (x : FiniteExtField F r) :
    extFrobEquiv F r hr x = x ^ Fintype.card F :=
  Subtype.ext (by
    change algClosFrob F x.1 = (x ^ Fintype.card F).1
    rw [algClosFrob_apply, SubmonoidClass.coe_pow])

/-- Matrix of the `q`-Frobenius automorphism in `GL_r(F)` with respect to `extPowerBasis`. -/
def extFrobMat (r : ℕ) (hr : 1 ≤ r) : Matrix.GeneralLinearGroup (Fin r) F :=
  let eLin := (extFrobEquiv F r hr).toLinearEquiv
  let eMat := LinearMap.toMatrixAlgEquiv (extPowerBasis F r hr)
  { val := eMat eLin.toLinearMap
    inv := eMat eLin.symm.toLinearMap
    val_inv := by
      rw [← map_mul]; change eMat (eLin.toLinearMap.comp eLin.symm.toLinearMap) = 1
      have h : eLin.toLinearMap.comp eLin.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ eLin.apply_symm_apply x
      rw [h]; exact map_one eMat
    inv_val := by
      rw [← map_mul]; change eMat (eLin.symm.toLinearMap.comp eLin.toLinearMap) = 1
      have h : eLin.symm.toLinearMap.comp eLin.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ eLin.symm_apply_apply x
      rw [h]; exact map_one eMat }

theorem extFrobMat_pow (r : ℕ) (hr : 1 ≤ r) : (extFrobMat F r hr) ^ r = 1 := by
  apply Units.ext
  let eMat := LinearMap.toMatrixAlgEquiv (extPowerBasis F r hr)
  have hpow : ∀ k : ℕ, ((extFrobMat F r hr) ^ k).1 =
      eMat ((extFrobEquiv F r hr).toLinearEquiv.toLinearMap ^ k) := by
    intro k
    induction k with
    | zero => exact (map_one eMat).symm
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ih, pow_succ, map_mul]; rfl
  rw [hpow r, Units.val_one, ← map_one eMat]
  congr 1
  ext x
  have hiter : ∀ k : ℕ, ((extFrobEquiv F r hr).toLinearEquiv.toLinearMap ^ k) x =
      x ^ (Fintype.card F ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change extFrobEquiv F r hr (x ^ (Fintype.card F ^ k)) = x ^ (Fintype.card F ^ (k + 1))
      rw [extFrobEquiv_apply, ← pow_mul, ← pow_succ]
  rw [hiter r, finiteExtField_pow_card F r x]; rfl

theorem extFrobMat_conj_extBlockHom (r : ℕ) (hr : 1 ≤ r) (u : (FiniteExtField F r)ˣ) :
    extFrobMat F r hr * extBlockHom F r hr u * (extFrobMat F r hr)⁻¹ =
      extBlockHom F r hr (u ^ Fintype.card F) := by
  apply Units.ext
  let eMat := LinearMap.toMatrixAlgEquiv (extPowerBasis F r hr)
  change eMat _ * eMat _ * eMat _ = eMat _
  rw [← map_mul, ← map_mul]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  simp only [mul_apply_eq_comp]
  change extFrobEquiv F r hr (u.1 * (extFrobEquiv F r hr).symm x) =
    (u ^ Fintype.card F).1 * x
  rw [map_mul, AlgEquiv.apply_symm_apply, extFrobEquiv_apply, Units.val_pow_eq_pow_val]

/-- The `r` Frobenius conjugates `t ↦ α ^ (q ^ t)` of the primitive generator `α` in
`AlgebraicClosure F`. -/
def extPrimConj (r : ℕ) (hr : 1 ≤ r) (t : Fin r) : AlgebraicClosure F :=
  ((extPrimElem F r hr : FiniteExtField F r) : AlgebraicClosure F) ^ (Fintype.card F ^ t.val)

@[simp]
theorem extPrimConj_eq (r : ℕ) (hr : 1 ≤ r) (t : Fin r) :
    extPrimConj F r hr t =
      ((extPrimElem F r hr : FiniteExtField F r) : AlgebraicClosure F) ^
        (Fintype.card F ^ t.val) := by rfl

theorem extPrimConj_injective (r : ℕ) (hr : 1 ≤ r) :
    Function.Injective (extPrimConj F r hr) := by
  intro t₁ t₂ hEq
  have hle_eq : ∀ a b : Fin r, a.val ≤ b.val → extPrimConj F r hr a = extPrimConj F r hr b →
      a = b := fun a b hle hab ↦ by
    by_contra hne
    have hlt : a.val < b.val := lt_of_le_of_ne hle fun h ↦ hne (Fin.ext h)
    -- Apply `(algClosFrob F) ^ (r - a.val)` to map `q^a ↦ q^r` and `q^b ↦ q^(r + (b - a))`!
    have hpow : extPrimElem F r hr ^ (Fintype.card F ^ (b.val - a.val)) = extPrimElem F r hr := by
      apply Units.ext; apply Subtype.ext
      have h1 := congrArg ((algClosFrob F) ^ (r - a.val)) hab
      simp only [extPrimConj, algClosFrob_pow_apply, ← pow_mul, ← pow_add] at h1
      have ha_eq : a.val + (r - a.val) = r := by omega
      have hb_eq : b.val + (r - a.val) = r + (b.val - a.val) := by omega
      rw [ha_eq, hb_eq, pow_add, pow_mul] at h1
      have hfix : ((extPrimElem F r hr : FiniteExtField F r) : AlgebraicClosure F) ^
          (Fintype.card F ^ r) = ((extPrimElem F r hr : FiniteExtField F r) : AlgebraicClosure F) :=
        (extPrimElem F r hr).1.2
      rw [hfix] at h1
      rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
      exact h1.symm
    have hpow1 : extPrimElem F r hr ^ (Fintype.card F ^ (b.val - a.val) - 1) = 1 := by
      have hge1 : 1 ≤ Fintype.card F ^ (b.val - a.val) :=
        Nat.one_le_pow _ _ Fintype.card_pos
      apply mul_left_cancel (a := extPrimElem F r hr)
      rw [← pow_succ', Nat.sub_add_cancel hge1, mul_one, hpow]
    have hdvd : Fintype.card F ^ r - 1 ∣ Fintype.card F ^ (b.val - a.val) - 1 := by
      rw [← orderOf_extPrimElem F r hr]
      exact orderOf_dvd_of_pow_eq_one hpow1
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hpos : 0 < Fintype.card F ^ (b.val - a.val) - 1 := by
      have : 2 ≤ Fintype.card F ^ (b.val - a.val) :=
        le_trans hq2 (Nat.le_self_pow (by omega) _)
      omega
    have hlt_pow : Fintype.card F ^ (b.val - a.val) < Fintype.card F ^ r :=
      Nat.pow_lt_pow_right hq2 (by omega)
    have hle_div := Nat.le_of_dvd hpos hdvd
    omega
  rcases le_total t₁.val t₂.val with hle | hle
  · exact hle_eq t₁ t₂ hle hEq
  · exact (hle_eq t₂ t₁ hle hEq.symm).symm

/-- Explicit invertible Vandermonde matrix `U_{t, j} = (α ^ (q ^ t)) ^ j` in
`GL_r(AlgebraicClosure F)` simultaneously diagonalizing `FiniteExtField F r` and turning
Frobenius into a cyclic shift. -/
def extDiagMat (r : ℕ) (hr : 1 ≤ r) :
    Matrix.GeneralLinearGroup (Fin r) (AlgebraicClosure F) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.vandermonde (extPrimConj F r hr)) (by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact extPrimConj_injective F r hr)

theorem extDiagMat_val (r : ℕ) (hr : 1 ≤ r) (t j : Fin r) :
    (extDiagMat F r hr).1 t j = extPrimConj F r hr t ^ j.val := by rfl

/-- **Frobenius Vandermonde Diagonalization**:
`U * (extMulMat x).map ι = diagonal (t ↦ x ^ (q ^ t)) * U`. -/
theorem extDiagMat_mul_extMulMat (r : ℕ) (hr : 1 ≤ r) (x : FiniteExtField F r) :
    (extDiagMat F r hr).1 * (extMulMat F r hr x).map (algebraMap F (AlgebraicClosure F)) =
      Matrix.diagonal (fun t : Fin r ↦ (x : AlgebraicClosure F) ^ (Fintype.card F ^ t.val)) *
        (extDiagMat F r hr).1 := by
  let b := extPowerBasis F r hr
  let ι := algebraMap F (AlgebraicClosure F)
  ext t j
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  have hrep : x * b j = ∑ i : Fin r, extMulMat F r hr x i j • b i := by
    have h1 := (b.sum_repr (x * b j)).symm
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    change (b.repr (x * b j)) i =
      LinearMap.toMatrix b b (Algebra.lmul F (FiniteExtField F r) x) i j
    rw [LinearMap.toMatrix_apply]
    rfl
  have hcoe : ((x * b j : FiniteExtField F r) : AlgebraicClosure F) =
      ∑ i : Fin r, ι (extMulMat F r hr x i j) * (b i : AlgebraicClosure F) := by
    have h := congrArg (FiniteExtSubfield F r).subtype hrep
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Algebra.smul_def]
    rfl
  have hfrob := congrArg ((algClosFrob F) ^ t.val) hcoe
  rw [algClosFrob_pow_apply, map_sum] at hfrob
  have hrhs : ∑ i : Fin r, ((algClosFrob F) ^ t.val)
        (ι (extMulMat F r hr x i j) * (b i : AlgebraicClosure F)) =
      ∑ i : Fin r, (extDiagMat F r hr).1 t i * ι (extMulMat F r hr x i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, algClosFrob_pow_apply, algClosFrob_pow_apply, ← map_pow,
      FiniteField.pow_card_pow t.val _, mul_comm]
    congr 1
    rw [extDiagMat_val, extPrimConj, extPowerBasis_apply, SubmonoidClass.coe_pow,
      ← pow_mul, ← pow_mul, mul_comm]
  rw [hrhs] at hfrob
  have hlhs : ((x * b j : FiniteExtField F r) : AlgebraicClosure F) ^ (Fintype.card F ^ t.val) =
      (x : AlgebraicClosure F) ^ (Fintype.card F ^ t.val) * (extDiagMat F r hr).1 t j := by
    rw [MulMemClass.coe_mul, mul_pow]
    congr 1
    rw [extDiagMat_val, extPrimConj, extPowerBasis_apply, SubmonoidClass.coe_pow,
      ← pow_mul, ← pow_mul, mul_comm]
  exact hfrob.symm.trans hlhs

/-- Cyclic shift permutation `t ↦ (t + 1) mod r` on `Fin r`. -/
def extCyclePerm (r : ℕ) (hr : 1 ≤ r) : Equiv.Perm (Fin r) where
  toFun t := ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  invFun t := ⟨(t.val + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩
  left_inv t := Fin.ext (by
    dsimp only
    have ht := t.isLt
    by_cases h : t.val + 1 < r
    · rw [Nat.mod_eq_of_lt h, show t.val + 1 + (r - 1) = t.val + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have hEq : t.val + 1 = r := by omega
      rw [hEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
  right_inv t := Fin.ext (by
    dsimp only
    have ht := t.isLt
    by_cases h : t.val = 0
    · have hm : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h, zero_add, hm, Nat.sub_add_cancel hr, Nat.mod_self]
    · have h1 : t.val + (r - 1) = (t.val - 1) + r := by omega
      have hm : (t.val - 1) % r = t.val - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.add_mod_right, hm, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht])

/-- **Frobenius Matrix Conjugates to Cyclic Shift**:
`U * (extFrobMat).map ι = monomialMatrix (extCyclePerm r hr)⁻¹ (fun _ ↦ 1) * U`. -/
theorem extDiagMat_mul_extFrobMat (r : ℕ) (hr : 1 ≤ r) :
    (extDiagMat F r hr).1 * (extFrobMat F r hr).1.map (algebraMap F (AlgebraicClosure F)) =
      monomialMatrix (extCyclePerm r hr)⁻¹ (fun _ ↦ (1 : AlgebraicClosure F)) *
        (extDiagMat F r hr).1 := by
  let b := extPowerBasis F r hr
  let ι := algebraMap F (AlgebraicClosure F)
  ext t j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hrep : extFrobEquiv F r hr (b j) = ∑ i : Fin r, (extFrobMat F r hr).1 i j • b i := by
    have h1 := (b.sum_repr (extFrobEquiv F r hr (b j))).symm
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    change (b.repr (extFrobEquiv F r hr (b j))) i =
      LinearMap.toMatrix b b (extFrobEquiv F r hr).toLinearEquiv.toLinearMap i j
    rw [LinearMap.toMatrix_apply]
    rfl
  have hcoe : ((extFrobEquiv F r hr (b j) : FiniteExtField F r) : AlgebraicClosure F) =
      ∑ i : Fin r, ι ((extFrobMat F r hr).1 i j) * (b i : AlgebraicClosure F) := by
    have h := congrArg (FiniteExtSubfield F r).subtype hrep
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Algebra.smul_def]
    rfl
  have hfrob := congrArg ((algClosFrob F) ^ t.val) hcoe
  rw [algClosFrob_pow_apply, map_sum] at hfrob
  have hlhs_sum : ∑ i : Fin r, ((algClosFrob F) ^ t.val)
        (ι ((extFrobMat F r hr).1 i j) * (b i : AlgebraicClosure F)) =
      ∑ i : Fin r, (extDiagMat F r hr).1 t i * ι ((extFrobMat F r hr).1 i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, algClosFrob_pow_apply, algClosFrob_pow_apply, ← map_pow,
      FiniteField.pow_card_pow t.val _, mul_comm]
    congr 1
    rw [extDiagMat_val, extPrimConj, extPowerBasis_apply, SubmonoidClass.coe_pow,
      ← pow_mul, ← pow_mul, mul_comm]
  rw [hlhs_sum] at hfrob
  have hmon_rhs : ∑ i : Fin r,
        monomialMatrix (extCyclePerm r hr)⁻¹ (fun _ ↦ (1 : AlgebraicClosure F)) t i *
          (extDiagMat F r hr).1 i j =
      (extDiagMat F r hr).1 (extCyclePerm r hr t) j := by
    rw [Finset.sum_eq_single (extCyclePerm r hr t)]
    · rw [monomialMatrix_apply]
      have hinv : (extCyclePerm r hr)⁻¹ (extCyclePerm r hr t) = t :=
        (extCyclePerm r hr).symm_apply_apply t
      rw [hinv, ite_eq_left rfl, one_mul]
    · intro k _ hk
      have hne : t ≠ (extCyclePerm r hr)⁻¹ k := fun h ↦
        hk (by rw [h]; exact ((extCyclePerm r hr).apply_symm_apply k).symm)
      rw [monomialMatrix_apply, ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.map_apply]
  rw [hmon_rhs, ← hfrob, extFrobEquiv_apply, SubmonoidClass.coe_pow, ← pow_mul, ← pow_succ']
  rw [extDiagMat_val, extPrimConj, extPowerBasis_apply, SubmonoidClass.coe_pow,
    ← pow_mul, ← pow_mul, mul_comm j.val, pow_mul, pow_mul]
  congr 1
  change ((extPrimElem F r hr : FiniteExtField F r) : AlgebraicClosure F) ^
      (Fintype.card F ^ (t.val + 1)) =
    ((extPrimElem F r hr : FiniteExtField F r) : AlgebraicClosure F) ^
      (Fintype.card F ^ ((t.val + 1) % r))
  by_cases hlt : t.val + 1 < r
  · rw [Nat.mod_eq_of_lt hlt]
  · have hEq : t.val + 1 = r := by have := t.isLt; omega
    rw [hEq, Nat.mod_self, pow_zero, pow_one]
    exact (extPrimElem F r hr).1.2

end ExtMatrixAndDiag

/-! ### 3. Block Embedding `GL_m(𝔽_{q^r}) ↪ GL_N(𝔽_q)` and Irreducibility -/

section GlExtBlockEmbedding

variable (F : Type) [Field F] [Fintype F]

/-- Canonical splitting equivalence `Fin m × Fin r ⊕ Fin (N - m * r) ≃ Fin N` for `m * r ≤ N`. -/
def extBlockSplitEquiv (r m N : ℕ) (hN : m * r ≤ N) :
    (Fin m × Fin r) ⊕ Fin (N - m * r) ≃ Fin N :=
  ((finProdFinEquiv (m := m) (n := r)).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hN)))

@[simp]
theorem extBlockSplitEquiv_inl_val (r m N : ℕ) (hN : m * r ≤ N) (p : Fin m × Fin r) :
    (extBlockSplitEquiv r m N hN (Sum.inl p)).val = p.1.val * r + p.2.val := by
  simp [extBlockSplitEquiv, finProdFinEquiv, finSumFinEquiv]; ring

@[simp]
theorem extBlockSplitEquiv_inr_val (r m N : ℕ) (hN : m * r ≤ N) (t : Fin (N - m * r)) :
    (extBlockSplitEquiv r m N hN (Sum.inr t)).val = m * r + t.val := by
  simp [extBlockSplitEquiv, finSumFinEquiv]

/-- Block-matrix ring homomorphism `Matrix (Fin m) (Fin m) 𝔽_{q^r} →+* Matrix (Fin N) (Fin N) F`
sending `A` to the block matrix `(extMulMat (A i j))` in the top-left `m * r × m * r` block and
`I_{N - m * r}` in the bottom-right tail. -/
def glExtMatToGlF (r : ℕ) (hr : 1 ≤ r) (m N : ℕ) (hN : m * r ≤ N)
    (A : Matrix (Fin m) (Fin m) (FiniteExtField F r)) :
    Matrix (Fin N) (Fin N) F :=
  Matrix.reindex (extBlockSplitEquiv r m N hN) (extBlockSplitEquiv r m N hN)
    (Matrix.fromBlocks
      (Matrix.of fun (p q : Fin m × Fin r) ↦ extMulMat F r hr (A p.1 q.1) p.2 q.2)
      0 0 (1 : Matrix (Fin (N - m * r)) (Fin (N - m * r)) F))

private lemma glExtMatToGlF_one (r : ℕ) (hr : 1 ≤ r) (m N : ℕ) (hN : m * r ≤ N) :
    glExtMatToGlF F r hr m N hN 1 = 1 := by
  unfold glExtMatToGlF
  have h1 : (Matrix.of fun (p q : Fin m × Fin r) ↦
        extMulMat F r hr ((1 : Matrix _ _ _) p.1 q.1) p.2 q.2) =
      (1 : Matrix (Fin m × Fin r) (Fin m × Fin r) F) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, map_one, Matrix.one_apply, Prod.mk.injEq, true_and]
    · simp only [Matrix.one_apply_ne hij, map_zero, Matrix.zero_apply, Matrix.one_apply,
        Prod.mk.injEq, hij, false_and, ↓reduceIte]
  rw [h1, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private lemma glExtMatToGlF_mul (r : ℕ) (hr : 1 ≤ r) (m N : ℕ) (hN : m * r ≤ N)
    (A B : Matrix (Fin m) (Fin m) (FiniteExtField F r)) :
    glExtMatToGlF F r hr m N hN (A * B) =
      glExtMatToGlF F r hr m N hN A * glExtMatToGlF F r hr m N hN B := by
  unfold glExtMatToGlF
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ (extBlockSplitEquiv r m N hN).symm _,
    Matrix.fromBlocks_multiply]
  congr 1
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  congr 1
  ext ⟨i, s⟩ ⟨j, t⟩
  rw [Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, map_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.of_apply]
  rw [map_mul, Matrix.mul_apply]

/-- **Group Embedding `GL_m(𝔽_{q^r}) →* GL_N(F)`** for `m * r ≤ N`. -/
def glExtToGlF (r : ℕ) (hr : 1 ≤ r) (m N : ℕ) (hN : m * r ≤ N) :
    Matrix.GeneralLinearGroup (Fin m) (FiniteExtField F r) →*
      Matrix.GeneralLinearGroup (Fin N) F where
  toFun A :=
    { val := glExtMatToGlF F r hr m N hN A.1
      inv := glExtMatToGlF F r hr m N hN A⁻¹.1
      val_inv := by
        rw [← glExtMatToGlF_mul, show A.1 * A⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel A),
          glExtMatToGlF_one]
      inv_val := by
        rw [← glExtMatToGlF_mul, show A⁻¹.1 * A.1 = 1 from congrArg Units.val (inv_mul_cancel A),
          glExtMatToGlF_one] }
  map_one' := Units.ext (glExtMatToGlF_one F r hr m N hN)
  map_mul' A B := Units.ext (glExtMatToGlF_mul F r hr m N hN A.1 B.1)

@[simp]
theorem glExtToGlF_val (r : ℕ) (hr : 1 ≤ r) (m N : ℕ) (hN : m * r ≤ N)
    (A : Matrix.GeneralLinearGroup (Fin m) (FiniteExtField F r)) :
    (glExtToGlF F r hr m N hN A).1 =
      Matrix.reindex (extBlockSplitEquiv r m N hN) (extBlockSplitEquiv r m N hN)
        (Matrix.fromBlocks
          (Matrix.of fun (p q : Fin m × Fin r) ↦ extMulMat F r hr (A.1 p.1 q.1) p.2 q.2)
          0 0 (1 : Matrix (Fin (N - m * r)) (Fin (N - m * r)) F)) := by
  rfl

theorem glExtToGlF_injective (r : ℕ) (hr : 1 ≤ r) (m N : ℕ) (hN : m * r ≤ N) :
    Function.Injective (glExtToGlF F r hr m N hN) := by
  intro A B hAB
  apply Units.ext; ext i j
  have hval := congrArg Units.val hAB
  have hblk : ∀ s t : Fin r, extMulMat F r hr (A.1 i j) s t = extMulMat F r hr (B.1 i j) s t :=
    fun s t ↦ by
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) F ↦
      M (extBlockSplitEquiv r m N hN (Sum.inl (i, s)))
        (extBlockSplitEquiv r m N hN (Sum.inl (j, t)))) hval
    simpa [glExtToGlF, glExtMatToGlF, Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.of_apply] using h
  have hmat : extMulMat F r hr (A.1 i j) = extMulMat F r hr (B.1 i j) := Matrix.ext hblk
  have hlin : Algebra.lmul F (FiniteExtField F r) (A.1 i j) =
      Algebra.lmul F (FiniteExtField F r) (B.1 i j) :=
    (LinearMap.toMatrixAlgEquiv (extPowerBasis F r hr)).injective hmat
  have h1 := LinearMap.congr_fun hlin 1
  change A.1 i j * 1 = B.1 i j * 1 at h1
  simpa using h1

/-- Block-diagonal Vandermonde diagonalizer `S ∈ GL_N(AlgebraicClosure F)` (`m` copies of
`extDiagMat` on the top-left `m * r` block and `I_{N - m * r}` on the tail). -/
def glExtDiagMat (r : ℕ) (hr : 1 ≤ r) (m N : ℕ) (hN : m * r ≤ N) :
    Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F) :=
  let U := extDiagMat F r hr
  let e := extBlockSplitEquiv r m N hN
  let fwd : Matrix (Fin m × Fin r) (Fin m × Fin r) (AlgebraicClosure F) :=
    fun p q ↦ if p.1 = q.1 then U.1 p.2 q.2 else 0
  let bwd : Matrix (Fin m × Fin r) (Fin m × Fin r) (AlgebraicClosure F) :=
    fun p q ↦ if p.1 = q.1 then U⁻¹.1 p.2 q.2 else 0
  have hfb : fwd * bwd = 1 := by
    ext ⟨i, s⟩ ⟨j, t⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp only [fwd, bwd, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
        have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) (AlgebraicClosure F) ↦ M s t)
          (congrArg Units.val (mul_inv_cancel U))
        rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] at h1
        exact h1
      · simp [fwd, bwd, hij]
    · intro k _ hki; exact Finset.sum_eq_zero fun _ _ ↦ by simp [fwd, hki.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hbf : bwd * fwd = 1 := by
    ext ⟨i, s⟩ ⟨j, t⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp only [fwd, bwd, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
        have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) (AlgebraicClosure F) ↦ M s t)
          (congrArg Units.val (inv_mul_cancel U))
        rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] at h1
        exact h1
      · simp [fwd, bwd, hij]
    · intro k _ hki; exact Finset.sum_eq_zero fun _ _ ↦ by simp [bwd, hki.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  { val := Matrix.reindex e e (Matrix.fromBlocks fwd 0 0 1)
    inv := Matrix.reindex e e (Matrix.fromBlocks bwd 0 0 1)
    val_inv := by
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, hfb,
        Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    inv_val := by
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, hbf,
        Matrix.fromBlocks_one, Matrix.submatrix_one_equiv] }

/-- Induced permutation on `Fin N` acting as `(i, t) ↦ (σ i, t)` on the top-left `m * r` block
and trivially on the remaining `N - m * r` tail coordinates. -/
def extBlockPerm (r m N : ℕ) (hN : m * r ≤ N) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin N) :=
  (extBlockSplitEquiv r m N hN).permCongr
    ((σ.prodCongr (Equiv.refl (Fin r))).sumCongr (Equiv.refl (Fin (N - m * r))))

@[simp]
theorem extBlockPerm_one (r m N : ℕ) (hN : m * r ≤ N) :
    extBlockPerm r m N hN 1 = 1 := by
  ext k
  simp [extBlockPerm]

/-- Frobenius-expanded weight function on `Fin N`: assigns `(w i) ^ (q ^ t)` to `(i, t)` and `1`
to every tail coordinate. -/
def extBlockWeights (r m N : ℕ) (hN : m * r ≤ N) (w : Fin m → FiniteExtField F r)
    (k : Fin N) : AlgebraicClosure F :=
  match (extBlockSplitEquiv r m N hN).symm k with
  | Sum.inl p => (w p.1 : AlgebraicClosure F) ^ (Fintype.card F ^ p.2.val)
  | Sum.inr _ => 1

@[simp]
theorem extBlockWeights_apply (r m N : ℕ) (hN : m * r ≤ N) (w : Fin m → FiniteExtField F r)
    (k : Fin N) :
    extBlockWeights F r m N hN w k =
      match (extBlockSplitEquiv r m N hN).symm k with
      | Sum.inl p => (w p.1 : AlgebraicClosure F) ^ (Fintype.card F ^ p.2.val)
      | Sum.inr _ => 1 := by
  rfl

/-- **Monomial Diagonalization of `glExtToGlF` Over `AlgebraicClosure F`**:
for every monomial matrix `A = monomialMatrix σ w ∈ GL_m(𝔽_{q^r})`, conjugating
`glExtToGlF A` over `AlgebraicClosure F` by `glExtDiagMat` produces the exact `N × N` monomial
matrix `monomialMatrix (extBlockPerm r m N hN σ) (extBlockWeights F r m N hN w)`! -/
theorem glExtDiagMat_conj_monomial (r : ℕ) (hr : 1 ≤ r) (m N : ℕ) (hN : m * r ≤ N)
    (A : Matrix.GeneralLinearGroup (Fin m) (FiniteExtField F r))
    (σ : Equiv.Perm (Fin m)) (w : Fin m → FiniteExtField F r)
    (hA : A.1 = monomialMatrix σ w) :
    let S := glExtDiagMat F r hr m N hN
    S.1 * ((glExtToGlF F r hr m N hN A).1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1 =
      monomialMatrix (extBlockPerm r m N hN σ) (extBlockWeights F r m N hN w) := by
  intro S
  have hmul : S.1 * ((glExtToGlF F r hr m N hN A).1.map (algebraMap F (AlgebraicClosure F))) =
      monomialMatrix (extBlockPerm r m N hN σ) (extBlockWeights F r m N hN w) * S.1 := by
    let e := extBlockSplitEquiv r m N hN
    let U := extDiagMat F r hr
    let ι := algebraMap F (AlgebraicClosure F)
    apply (Matrix.reindex e.symm e.symm).injective
    ext a b
    -- Express both sides in the split coordinates `a b : (Fin m × Fin r) ⊕ Fin (N - m * r)`:
    let M_U : Matrix ((Fin m × Fin r) ⊕ Fin (N - m * r)) ((Fin m × Fin r) ⊕ Fin (N - m * r))
        (AlgebraicClosure F) :=
      Matrix.fromBlocks
        (Matrix.of fun p q : Fin m × Fin r ↦ if p.1 = q.1 then U.1 p.2 q.2 else 0) 0 0 1
    let M_A : Matrix ((Fin m × Fin r) ⊕ Fin (N - m * r)) ((Fin m × Fin r) ⊕ Fin (N - m * r))
        (AlgebraicClosure F) :=
      Matrix.fromBlocks
        (Matrix.of fun p q : Fin m × Fin r ↦ ((extMulMat F r hr (A.1 p.1 q.1)).map ι) p.2 q.2)
        0 0 1
    let M_mon : Matrix ((Fin m × Fin r) ⊕ Fin (N - m * r)) ((Fin m × Fin r) ⊕ Fin (N - m * r))
        (AlgebraicClosure F) :=
      Matrix.fromBlocks
        (Matrix.of fun p q : Fin m × Fin r ↦
          if p = (σ q.1, q.2) then (w q.1 : AlgebraicClosure F) ^ (Fintype.card F ^ q.2.val)
          else 0) 0 0 1
    have hmap_gl : ((glExtToGlF F r hr m N hN A).1.map ι) = Matrix.reindex e e M_A := by
      ext x y
      change ι (glExtMatToGlF F r hr m N hN A.1 x y) = _
      unfold glExtMatToGlF
      simp only [M_A, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases e.symm x <;> cases e.symm y <;> simp [Matrix.fromBlocks, Matrix.one_apply, ι]
    have hL : Matrix.reindex e.symm e.symm
        (S.1 * ((glExtToGlF F r hr m N hN A).1.map ι)) a b = (M_U * M_A) a b := by
      rw [hmap_gl]
      have hS : S.1 = Matrix.reindex e e M_U := rfl
      rw [hS, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv _ _ _ e.symm _, Matrix.submatrix_submatrix]
      simp only [Equiv.symm_symm, Function.comp_def, Equiv.symm_apply_apply]
      rfl
    have hmon_split : monomialMatrix (extBlockPerm r m N hN σ) (extBlockWeights F r m N hN w) =
        Matrix.reindex e e M_mon := by
      ext x y
      rw [monomialMatrix_apply]
      simp only [M_mon, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hperm : extBlockPerm r m N hN σ y =
          e (((σ.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)) (e.symm y)) := rfl
      have heq_iff : x = extBlockPerm r m N hN σ y ↔
          e.symm x = ((σ.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)) (e.symm y) := by
        rw [hperm]
        exact ⟨fun h ↦ by rw [h, e.symm_apply_apply], fun h ↦ by rw [← e.apply_symm_apply x, h]⟩
      by_cases hxy : x = extBlockPerm r m N hN σ y
      · rw [ite_eq_left hxy]
        have hxy' := heq_iff.mp hxy
        unfold extBlockWeights
        cases hx : e.symm x with
        | inl px =>
          cases hy : e.symm y with
          | inl py =>
            rcases px with ⟨px1, px2⟩; rcases py with ⟨py1, py2⟩
            rw [hx, hy] at hxy'
            simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
              Sum.inl.injEq] at hxy'
            change (px1, px2) = (σ py1, py2) at hxy'
            change (w py1 : AlgebraicClosure F) ^ (Fintype.card F ^ py2.val) =
              if (px1, px2) = (σ py1, py2) then
                (w py1 : AlgebraicClosure F) ^ (Fintype.card F ^ py2.val) else 0
            rw [ite_eq_left hxy']
          | inr ty => rw [hx, hy] at hxy'; simp at hxy'
        | inr tx =>
          cases hy : e.symm y with
          | inl py => rw [hx, hy] at hxy'; simp at hxy'
          | inr ty =>
            rw [hx, hy] at hxy'
            simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Sum.inr.injEq] at hxy'
            simp [Matrix.fromBlocks, hxy']
      · rw [ite_eq_right hxy]
        have hxy' := mt heq_iff.mpr hxy
        cases hx : e.symm x with
        | inl px =>
          cases hy : e.symm y with
          | inl py =>
            rcases px with ⟨px1, px2⟩; rcases py with ⟨py1, py2⟩
            rw [hx, hy] at hxy'
            simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
              Sum.inl.injEq] at hxy'
            change ¬ (px1, px2) = (σ py1, py2) at hxy'
            change (0 : AlgebraicClosure F) =
              if (px1, px2) = (σ py1, py2) then
                (w py1 : AlgebraicClosure F) ^ (Fintype.card F ^ py2.val) else 0
            rw [ite_eq_right hxy']
          | inr ty => simp [Matrix.fromBlocks]
        | inr tx =>
          cases hy : e.symm y with
          | inl py => simp [Matrix.fromBlocks]
          | inr ty =>
            rw [hx, hy] at hxy'
            simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Sum.inr.injEq] at hxy'
            simp [Matrix.fromBlocks, hxy']
    have hR : Matrix.reindex e.symm e.symm
        (monomialMatrix (extBlockPerm r m N hN σ) (extBlockWeights F r m N hN w) * S.1) a b =
        (M_mon * M_U) a b := by
      rw [hmon_split]
      have hS : S.1 = Matrix.reindex e e M_U := rfl
      rw [hS, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv _ _ _ e.symm _, Matrix.submatrix_submatrix]
      simp only [Equiv.symm_symm, Function.comp_def, Equiv.symm_apply_apply]
      rfl
    rw [hL, hR]
    dsimp only [M_U, M_A, M_mon]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    cases a with
    | inr ta => cases b with | inl pb => rfl | inr tb => rfl
    | inl pa =>
      cases b with
      | inr tb => rfl
      | inl pb =>
        rcases pa with ⟨pa1, pa2⟩; rcases pb with ⟨pb1, pb2⟩
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.of_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single pa1, Finset.sum_eq_single pb1]
        · rw [hA, monomialMatrix_apply]
          by_cases hσ : pa1 = σ pb1
          · subst hσ
            simp only [↓reduceIte, Prod.mk.injEq, true_and]
            have hdiag := congrArg (fun M : Matrix (Fin r) (Fin r) (AlgebraicClosure F) ↦
                M pa2 pb2) (extDiagMat_mul_extMulMat F r hr (w pb1))
            rw [Matrix.mul_apply, Matrix.diagonal_mul] at hdiag
            refine hdiag.trans ?_
            rw [Finset.sum_eq_single pa2]
            · simp [U]
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [↓reduceIte, hσ, map_zero, Matrix.map_zero, Matrix.zero_apply, mul_zero,
              Finset.sum_const_zero]
            symm
            exact Finset.sum_eq_zero fun x _ ↦ by simp [hσ]
        · intro k _ hkb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hkb]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hka; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hka]
        · intro h; exact absurd (Finset.mem_univ _) h
  calc S.1 * ((glExtToGlF F r hr m N hN A).1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1
      = (monomialMatrix (extBlockPerm r m N hN σ) (extBlockWeights F r m N hN w) * S.1) * S⁻¹.1 :=
        by rw [hmul]
    _ = monomialMatrix (extBlockPerm r m N hN σ) (extBlockWeights F r m N hN w) *
          (S.1 * S⁻¹.1) := by rw [Matrix.mul_assoc]
    _ = monomialMatrix (extBlockPerm r m N hN σ) (extBlockWeights F r m N hN w) := by
        rw [show S.1 * S⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel S), Matrix.mul_one]

/-- **Irreducibility & Fixed-Point-Freeness on `F^r` from Multiplicative Order**:
if `ζ ∈ (FiniteExtField F r)ˣ` has prime order `ℓ ∤ q` and `r = adamsMulOrder q ℓ hndvd`, then
`extBlockHom F r hr ζ` has no nonzero fixed vectors on `Fin r → F` and no proper nonzero
invariant `F`-subspaces. -/
theorem extBlockHom_irred_of_adamsOrder {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hndvd : ¬ ℓ ∣ Fintype.card F)
    (ζ : (FiniteExtField F (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd))ˣ)
    (hord : orderOf ζ = ℓ) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    let hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
    (∀ v : Fin r → F, (extBlockHom F r hr ζ).1.mulVec v = v → v = 0) ∧
    (∀ U : Submodule F (Fin r → F),
      (∀ v ∈ U, (extBlockHom F r hr ζ).1.mulVec v ∈ U) → (∃ v ∈ U, v ≠ 0) → U = ⊤) := by
  intro r hr
  classical
  let _ := fintypeFiniteExtField F r hr
  have : Module.Finite F (FiniteExtField F r) := Module.Finite.of_finite
  let b := extPowerBasis F r hr
  -- First show `F[ζ] = FiniteExtField F r`:
  have hζ_ne1 : (ζ : FiniteExtField F r) ≠ 1 := fun h1 ↦ by
    have hu : ζ = 1 := Units.ext h1
    rw [hu, orderOf_one] at hord
    exact hℓ.out.ne_one hord.symm
  have hsub_top : Algebra.adjoin F ({(ζ : FiniteExtField F r)} : Set (FiniteExtField F r)) = ⊤ := by
    let S := Algebra.adjoin F ({(ζ : FiniteExtField F r)} : Set (FiniteExtField F r))
    have : Fintype S := Fintype.ofFinite S
    have : IsDomain S := inferInstance
    let _ : Field S := (Finite.isField_of_domain S).toField
    set d := Module.finrank F S
    have hd_pos : 1 ≤ d := by
      have : 0 < Module.finrank F S := Module.finrank_pos
      omega
    have hcardS : Fintype.card S = Fintype.card F ^ d := by
      have h := Module.card_eq_pow_finrank (K := F) (V := S)
      simpa [Nat.card_eq_fintype_card] using h
    let ζS : Sˣ := Units.mk0 ⟨ζ.1, Algebra.subset_adjoin (Set.mem_singleton _)⟩
      (fun h0 ↦ ζ.ne_zero (congrArg Subtype.val h0))
    have hordS : orderOf ζS = ℓ := by
      have hmap : (Units.map S.val.toMonoidHom) ζS = ζ := Units.ext rfl
      have hinj : Function.Injective (Units.map S.val.toMonoidHom) := fun u v h ↦
        Units.ext (Subtype.ext (congrArg Units.val h))
      rw [← hord, ← hmap]
      exact (orderOf_injective _ hinj ζS).symm
    have hdvd_card : ℓ ∣ Fintype.card F ^ d - 1 := by
      rw [← hordS, ← hcardS, ← Fintype.card_units]
      exact orderOf_dvd_card
    have hr_dvd_d : r ∣ d := by
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hz : ((AdamsOrder.adamsOrder (Fintype.card F) d : ℕ) :
          ZMod ℓ) = 0 := by
        have hnat : AdamsOrder.adamsOrder (Fintype.card F) d =
            Fintype.card F ^ d - 1 := by
          have := (AdamsOrder.one_le_adamsOrder hq2 hd_pos).2.2; omega
        rw [hnat]
        exact (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd_card
      exact (LangFrobeniusCohomology.adamsOrder_zmod_eq_zero_iff hq2 hd_pos hndvd).mp hz
    have hd_le_r : d ≤ r := by
      rw [← finrank_finiteExtField F r hr]
      exact Submodule.finrank_le (S.toSubmodule)
    have hd_eq_r : Module.finrank F S.toSubmodule = Module.finrank F (FiniteExtField F r) := by
      rw [finrank_finiteExtField F r hr]
      change d = r
      have hle := Nat.le_of_dvd hd_pos hr_dvd_d; omega
    exact Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq hd_eq_r)
  -- Relate `mulVec` to multiplication by `ζ` via `b.equivFun`:
  have hmv : ∀ v : Fin r → F,
      b.equivFun.symm ((extBlockHom F r hr ζ).1.mulVec v) = ζ.1 * b.equivFun.symm v := fun v ↦ by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext i
    rw [Matrix.mulVec_apply]
    have hsum : b.equivFun.symm v = ∑ j : Fin r, v j • b j := by
      rw [Module.Basis.equivFun_symm_apply]
    rw [hsum, Finset.mul_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    change LinearMap.toMatrix b b (Algebra.lmul F (FiniteExtField F r) ζ.1) i j =
      b.equivFun (ζ.1 * b j) i
    rw [LinearMap.toMatrix_apply]
    rfl
  refine ⟨fun v hv ↦ ?_, fun U hU_inv ⟨v₀, hv₀U, hv₀_ne⟩ ↦ ?_⟩
  · have hmul : ζ.1 * b.equivFun.symm v = b.equivFun.symm v := by rw [← hmv v, hv]
    have hsub : (ζ.1 - 1) * b.equivFun.symm v = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
    have h0 : b.equivFun.symm v = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hζ_ne1)
    exact b.equivFun.symm.injective (h0.trans (map_zero _).symm)
  · -- Pull `U` across `b.equivFun.symm` to a nonzero `ζ`-invariant `F`-subspace `W ≤ K`:
    let W : Submodule F (FiniteExtField F r) := U.map b.equivFun.symm.toLinearMap
    have hW_ζ : ∀ w ∈ W, ζ.1 * w ∈ W := by
      rintro _ ⟨v, hvU, rfl⟩
      exact ⟨(extBlockHom F r hr ζ).1.mulVec v, hU_inv v hvU, hmv v⟩
    let w₀ : FiniteExtField F r := b.equivFun.symm v₀
    have hw₀W : w₀ ∈ W := ⟨v₀, hv₀U, rfl⟩
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hv₀_ne (b.equivFun.symm.injective (h0.trans (map_zero _).symm))
    -- The set `{x ∈ K | ∀ w ∈ W, x * w ∈ W}` is an `F`-subalgebra containing `ζ`, hence `⊤`!
    have hW_mul : ∀ x ∈ Algebra.adjoin F ({(ζ : FiniteExtField F r)} :
        Set (FiniteExtField F r)), ∀ w ∈ W, x * w ∈ W := by
      intro x hx
      refine Algebra.adjoin_induction (p := fun y _ ↦ ∀ w ∈ W, y * w ∈ W) ?_ ?_ ?_ ?_ hx
      · intro y hy w hw; rw [Set.mem_singleton_iff.mp hy]; exact hW_ζ w hw
      · intro c w hw; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact W.smul_mem c hw
      · intro a b _ _ ha hb w hw; rw [add_mul]; exact W.add_mem (ha w hw) (hb w hw)
      · intro a b _ _ ha hb w hw; rw [mul_assoc]; exact ha (b * w) (hb w hw)
    rw [eq_top_iff]
    intro v _
    have hv_W : b.equivFun.symm v ∈ W := by
      have hmem_top : b.equivFun.symm v * w₀⁻¹ ∈
          Algebra.adjoin F ({(ζ : FiniteExtField F r)} : Set (FiniteExtField F r)) := by
        rw [hsub_top]; trivial
      have h1 := hW_mul (b.equivFun.symm v * w₀⁻¹) hmem_top w₀ hw₀W
      rwa [mul_assoc, inv_mul_cancel₀ hw₀_ne, mul_one] at h1
    rcases hv_W with ⟨u, huU, huv⟩
    have : u = v := b.equivFun.symm.injective huv
    rwa [← this]

end GlExtBlockEmbedding

end PaperLib.Algebra.KTheory.QuillenFiniteField
