module

public import PaperLib.NumberTheory.GaloisDeformation.UltrafilterPatch
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.Localization.Reduced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Generic-Fiber Smoothness of Patched Unitary Deformation Rings and Adjoint Selmer Vanishing
Formalizes L. Clozel, M. Harris, and R. Taylor (2008), *Publ. Math. IHÉS* 108, Lemma 2.3.3, and
J. Thorne (2012), *J. Inst. Math. Jussieu* 11, Theorem 6.8: generic-fiber formal smoothness of
patched unitary deformation rings and Bloch–Kato adjoint Selmer vanishing. -/

@[expose] public section

open scoped NumberTheory.GaloisDeformation.UltrafilterPatch

namespace NumberTheory.GaloisDeformation.GenericSmoothRt3

/-- A rank-`d` unitary similitude triple `(J, Φ, μ)` over `L`. -/
structure PolarizedFrobenius (L : Type*) [CommRing L] (d : ℕ) where
  /-- Invertible pairing matrix `J ∈ GL_d(L)` defining the conjugate-self-dual involution. -/
  pairing : Matrix.GeneralLinearGroup (Fin d) L
  /-- Invertible group or Frobenius matrix `Φ ∈ GL_d(L)` acting by conjugation. -/
  operator : Matrix.GeneralLinearGroup (Fin d) L
  /-- Similitude multiplier unit `μ ∈ Lˣ`. -/
  multiplier : Lˣ

/-- Predicate asserting symmetry of `P.pairing` and unitary similitude `Φ J Φᵀ = μ • J`. -/
def IsUnitaryPolarized {L : Type*} [CommRing L] {d : ℕ} (P : PolarizedFrobenius L d) : Prop :=
  P.pairing.val.transpose = P.pairing.val ∧
    P.operator.val * P.pairing.val * P.operator.val.transpose = (P.multiplier : L) • P.pairing.val

/-- The polarized conjugate-self-dual adjoint involution `θ_J(X) = - J Xᵀ J⁻¹` on `M_d(L)`. -/
def polarizedInvolution (L : Type*) [CommRing L] {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) L)
    : Matrix (Fin d) (Fin d) L →ₗ[L] Matrix (Fin d) (Fin d) L where
  toFun X := -J.val * X.transpose * J.inv
  map_add' X Y := (congrArg (-J.val * · * J.inv) (Matrix.transpose_add X Y)).trans
    ((congrArg (· * J.inv) (Matrix.mul_add (-J.val) X.transpose Y.transpose)).trans
      (Matrix.add_mul _ _ J.inv))
  map_smul' c X := (congrArg (-J.val * · * J.inv) (Matrix.transpose_smul c X)).trans
    ((congrArg (· * J.inv) (Matrix.mul_smul (-J.val) c X.transpose)).trans
      (Matrix.smul_mul c (-J.val * X.transpose) J.inv))

private theorem inv_transpose_eq_smul {L : Type*} [CommRing L] {d : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin d) L) {u : L} (hJ : J.val.transpose = u • J.val)
    (hu : u ^ 2 = 1) : J.inv.transpose = u • J.inv := by
  have htr : J.val.transpose * J.inv.transpose = 1 := by
    rw [← Matrix.transpose_mul, J.inv_val, Matrix.transpose_one]
  have hleft : (u • J.inv) * J.val.transpose = 1 := by
    rw [hJ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hu, one_smul, J.inv_val]
  calc J.inv.transpose = ((u • J.inv) * J.val.transpose) * J.inv.transpose := by
          rw [hleft, Matrix.one_mul]
    _ = u • J.inv := by rw [Matrix.mul_assoc, htr, Matrix.mul_one]

/-- When `Jᵀ = u • J` with `u ^ 2 = 1`, `polarizedInvolution L J` is involutive. -/
theorem polarizedInvolution_involutive {L : Type*} [CommRing L] {d : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin d) L) {u : L} (hJ : J.val.transpose = u • J.val)
    (hu : u ^ 2 = 1) (X : Matrix (Fin d) (Fin d) L) :
    polarizedInvolution L J (polarizedInvolution L J X) = X := by
  change -J.val * (-J.val * X.transpose * J.inv).transpose * J.inv = X
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
    hJ, inv_transpose_eq_smul J hJ hu]
  ext i j
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← pow_two, hu, one_smul]
  have hmat : J.val * (J.inv * (X * J.val)) * J.inv = (J.val * J.inv) * X * (J.val * J.inv) := by
    simp only [Matrix.mul_assoc]
  rw [hmat, J.val_inv, Matrix.one_mul, Matrix.mul_one]

/-- The `+1`-eigenspace `𝔞𝔡⁺(L) = {X ∈ M_d(L) | θ_J(X) = X}` of skew-`J`-adjoint matrices. -/
def polarizedPlus (L : Type*) [CommRing L] {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) L) :
    Submodule L (Matrix (Fin d) (Fin d) L) :=
  LinearMap.ker (polarizedInvolution L J - LinearMap.id)

/-- The `-1`-eigenspace `𝔞𝔡⁻(L) = {X ∈ M_d(L) | θ_J(X) = -X}` of `J`-symmetric matrices. -/
def polarizedMinus (L : Type*) [CommRing L] {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) L) :
    Submodule L (Matrix (Fin d) (Fin d) L) :=
  LinearMap.ker (polarizedInvolution L J + LinearMap.id)

/-- Membership in `polarizedPlus L J` is equivalent to `polarizedInvolution L J X = X`. -/
@[scoped simp] theorem mem_polarizedPlus_iff {L : Type*} [CommRing L] {d : ℕ} {J :
    Matrix.GeneralLinearGroup (Fin d) L} {X : Matrix (Fin d) (Fin d) L} : X ∈ polarizedPlus L J ↔
    polarizedInvolution L J X = X := by
  rw [polarizedPlus, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Membership in `polarizedMinus L J` is equivalent to `polarizedInvolution L J X = -X`. -/
@[scoped simp] theorem mem_polarizedMinus_iff {L : Type*} [CommRing L] {d : ℕ} {J :
    Matrix.GeneralLinearGroup (Fin d) L} {X : Matrix (Fin d) (Fin d) L} : X ∈ polarizedMinus L J ↔
    polarizedInvolution L J X = -X := by
  rw [polarizedMinus, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- Matrix conjugation `Ad(Φ)(X) = Φ X Φ⁻¹` on `M_d(L)` as an `L`-linear endomorphism. -/
def adjointConj (L : Type*) [CommRing L] {d : ℕ} (Φ : Matrix.GeneralLinearGroup (Fin d) L) : Matrix
    (Fin d) (Fin d) L →ₗ[L] Matrix (Fin d) (Fin d) L where
  toFun X := Φ.val * X * Φ.inv
  map_add' X Y := (congrArg (· * Φ.inv) (Matrix.mul_add Φ.val X Y)).trans (Matrix.add_mul _ _ Φ.inv)
  map_smul' c X := (congrArg (· * Φ.inv) (Matrix.mul_smul Φ.val c X)).trans
    (Matrix.smul_mul c (Φ.val * X) Φ.inv)

/-- Unitary similitude equivariance: conjugation by `P.operator` commutes with `θ_J`. -/
theorem adjointConj_commutes_involution {L : Type*} [CommRing L] {d : ℕ} {P : PolarizedFrobenius L
    d} (hP : IsUnitaryPolarized P) : (adjointConj L P.operator).comp (polarizedInvolution L
    P.pairing) = (polarizedInvolution L P.pairing).comp (adjointConj L P.operator) := by
  let Jm := P.pairing.val
  let Ji := P.pairing.inv
  let Pm := P.operator.val
  let Pi := P.operator.inv
  have hrel1 : Jm * Pm.transpose * Ji = P.multiplier.val • Pi := by
    calc Jm * Pm.transpose * Ji = Pi * (Pm * Jm * Pm.transpose) * Ji := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.operator.inv_val, Matrix.one_mul]
      _ = P.multiplier.val • Pi := by
            rw [hP.2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, P.pairing.val_inv,
              Matrix.mul_one]
  have hprod : (Jm * Pi.transpose * Ji) * (Jm * Pm.transpose * Ji) = 1 := by
    calc _ = Jm * Pi.transpose * (Ji * Jm) * Pm.transpose * Ji := by simp only [Matrix.mul_assoc]
      _ = Jm * (Pm * Pi).transpose * Ji := by
            rw [P.pairing.inv_val, Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc Jm]
      _ = 1 := by rw [P.operator.val_inv, Matrix.transpose_one, Matrix.mul_one, P.pairing.val_inv]
  have hright : (Jm * Pm.transpose * Ji) * (P.multiplier.inv • Pm) = 1 := by
    rw [hrel1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, P.multiplier.val_inv, one_smul,
      P.operator.inv_val]
  have hrel2 : Jm * Pi.transpose * Ji = P.multiplier.inv • Pm := by
    rw [← Matrix.mul_one (Jm * Pi.transpose * Ji), ← hright, ← Matrix.mul_assoc, hprod,
      Matrix.one_mul]
  refine LinearMap.ext fun X ↦ ?_
  change Pm * (-Jm * X.transpose * Ji) * Pi = -Jm * (Pm * X * Pi).transpose * Ji
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc Pm * (-Jm * X.transpose * Ji) * Pi
      = -((P.multiplier.inv * P.multiplier.val) • ((Pm * (Jm * X.transpose * Ji)) * Pi)) := by
          simp only [P.multiplier.inv_val, one_smul, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc]
    _ = -(((P.multiplier.inv • Pm) * (Jm * X.transpose * Ji)) * (P.multiplier.val • Pi)) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = -(Jm * Pi.transpose * (Ji * Jm) * X.transpose * (Ji * Jm) * Pm.transpose * Ji) := by
          rw [← hrel1, ← hrel2]
          simp only [Matrix.mul_assoc]
    _ = -Jm * (Pi.transpose * (X.transpose * Pm.transpose)) * Ji := by
          simp only [Ji, Jm, P.pairing.inv_val, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc]
/-- Induced `L`-linear Frobenius or group endomorphism on the polarized Lie algebra `𝔞𝔡⁺(L)`. -/
def polarizedEnd {L : Type*} [CommRing L] {d : ℕ} {P : PolarizedFrobenius L d} (hP :
    IsUnitaryPolarized P) : polarizedPlus L P.pairing →ₗ[L] polarizedPlus L P.pairing where
  toFun X := ⟨adjointConj L P.operator X.1, mem_polarizedPlus_iff.mpr
    ((LinearMap.congr_fun (adjointConj_commutes_involution hP) X.1).symm.trans
      (congrArg (adjointConj L P.operator) (mem_polarizedPlus_iff.mp X.2)))⟩
  map_add' X Y := Subtype.ext (map_add (adjointConj L P.operator) X.1 Y.1)
  map_smul' c X := Subtype.ext (map_smul (adjointConj L P.operator) c X.1)

/-- Complementary eigenspace decomposition `M_d(L) = 𝔞𝔡⁺(L) ⊕ 𝔞𝔡⁻(L)` when `char(L) = 0`. -/
theorem isCompl_polarizedPlus_minus (L : Type*) [Field L] [CharZero L] {d : ℕ} (J :
    Matrix.GeneralLinearGroup (Fin d) L) {u : L} (hJ : J.val.transpose = u • J.val) (hu : u ^ 2 =
    1) : IsCompl (polarizedPlus L J) (polarizedMinus L J) ∧ FiniteDimensional L (Matrix (Fin d)
    (Fin d) L) ∧ Module.finrank L (polarizedPlus L J) + Module.finrank L (polarizedMinus L J) = d ^
    2 := by
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  have hdisj : Disjoint (polarizedPlus L J) (polarizedMinus L J) :=
    Submodule.disjoint_def.mpr fun X hplus hminus ↦ by
    have hsum : (2 : L) • X = 0 := by
      calc (2 : L) • X = polarizedInvolution L J X + X := by
              nth_rw 1 [two_smul, ← mem_polarizedPlus_iff.mp hplus]
        _ = 0 := by rw [mem_polarizedMinus_iff.mp hminus, neg_add_cancel]
    exact (smul_eq_zero.mp hsum).resolve_left h2
  have hcodisj : Codisjoint (polarizedPlus L J) (polarizedMinus L J) :=
    codisjoint_iff_le_sup.mpr fun X _ ↦ by
    let Xp : Matrix (Fin d) (Fin d) L := (2 : L)⁻¹ • (X + polarizedInvolution L J X)
    let Xm : Matrix (Fin d) (Fin d) L := (2 : L)⁻¹ • (X - polarizedInvolution L J X)
    have hp : Xp ∈ polarizedPlus L J := by
      rw [mem_polarizedPlus_iff, map_smul, map_add, polarizedInvolution_involutive J hJ hu X,
        add_comm]
    have hm : Xm ∈ polarizedMinus L J := by
      rw [mem_polarizedMinus_iff, map_smul, map_sub, polarizedInvolution_involutive J hJ hu X,
        ← smul_neg, neg_sub]
    have hdec : X = Xp + Xm := by
      dsimp only [Xp, Xm]
      rw [← smul_add, add_add_sub_cancel, ← two_smul L X, smul_smul, inv_mul_cancel₀ h2, one_smul]
    exact hdec ▸ Submodule.add_mem_sup hp hm
  have hcompl : IsCompl (polarizedPlus L J) (polarizedMinus L J) := ⟨hdisj, hcodisj⟩
  have hdim : Module.finrank L (polarizedPlus L J) + Module.finrank L (polarizedMinus L J) =
      d ^ 2 := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq (polarizedPlus L J) (polarizedMinus L J),
      hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq]
  exact ⟨hcompl, inferInstance, hdim⟩

private theorem mat2_eq {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R} (h00 : A 0 0 = B 0 0) (h01 : A
    0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)
private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
private theorem mat3_eq {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R} (h00 : A 0 0 = B 0 0) (h01 : A
    0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B
    1 2) (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B :=
  Matrix.ext (fin3_all (fin3_all h00 h01 h02) (fin3_all h10 h11 h12) (fin3_all h20 h21 h22))
private def skewBasisThree (L : Type*) [CommRing L] (v : Fin 3 → L) : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of ![![0, v 0, v 1], ![-v 0, 0, v 2], ![-v 1, -v 2, 0]]
private theorem skewBasisThree_transpose (L : Type*) [CommRing L] (v : Fin 3 → L) : (skewBasisThree
    L v).transpose = -skewBasisThree L v :=
  mat3_eq (by simp [skewBasisThree]) (by simp [skewBasisThree]) (by simp [skewBasisThree])
    (by simp [skewBasisThree]) (by simp [skewBasisThree]) (by simp [skewBasisThree])
    (by simp [skewBasisThree]) (by simp [skewBasisThree]) (by simp [skewBasisThree])

/-- For symmetric `J ∈ GL_3(L)` in characteristic zero, `dim 𝔞𝔡⁺ = 3` and `dim 𝔞𝔡⁻ = 6`. -/
theorem finrank_polarizedPlus_three (L : Type*) [Field L] [CharZero L] (J :
    Matrix.GeneralLinearGroup (Fin 3) L) (hJ : J.val.transpose = J.val) : FiniteDimensional L
    (polarizedPlus L J) ∧ Module.finrank L (polarizedPlus L J) = 3 ∧ Module.finrank L
    (polarizedMinus L J) = 6 := by
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  have hJ1 : J.val.transpose = (1 : L) • J.val := by rw [one_smul, hJ]
  have hs_add (u w : Fin 3 → L) : skewBasisThree L (u + w) =
      skewBasisThree L u + skewBasisThree L w :=
    mat3_eq (by simp [skewBasisThree]) (by simp [skewBasisThree]) (by simp [skewBasisThree])
      (by simp [skewBasisThree, add_comm]) (by simp [skewBasisThree]) (by simp [skewBasisThree])
      (by simp [skewBasisThree, add_comm]) (by simp [skewBasisThree, add_comm])
      (by simp [skewBasisThree])
  have hs_smul (c : L) (u : Fin 3 → L) : skewBasisThree L (c • u) = c • skewBasisThree L u :=
    mat3_eq (by simp [skewBasisThree]) (by simp [skewBasisThree]) (by simp [skewBasisThree])
      (by simp [skewBasisThree]) (by simp [skewBasisThree]) (by simp [skewBasisThree])
      (by simp [skewBasisThree]) (by simp [skewBasisThree]) (by simp [skewBasisThree])
  let toPlus : (Fin 3 → L) →ₗ[L] polarizedPlus L J :=
    { toFun := fun v ↦ ⟨J.val * skewBasisThree L v, by
        rw [mem_polarizedPlus_iff]
        change -J.val * (J.val * skewBasisThree L v).transpose * J.inv = J.val * skewBasisThree L v
        rw [Matrix.transpose_mul, skewBasisThree_transpose, hJ]
        calc -J.val * (-skewBasisThree L v * J.val) * J.inv
            = J.val * skewBasisThree L v * (J.val * J.inv) := by
                simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
          _ = J.val * skewBasisThree L v := by rw [J.val_inv, Matrix.mul_one]⟩
      map_add' := fun u w ↦ Subtype.ext (by
        change J.val * skewBasisThree L (u + w) = J.val * skewBasisThree L u +
          J.val * skewBasisThree L w
        rw [hs_add, Matrix.mul_add])
      map_smul' := fun c u ↦ Subtype.ext (by
        change J.val * skewBasisThree L (c • u) = c • (J.val * skewBasisThree L u)
        rw [hs_smul, Matrix.mul_smul]) }
  let fromPlus : polarizedPlus L J → Fin 3 → L := fun X ↦
    ![(J.inv * X.1) 0 1, (J.inv * X.1) 0 2, (J.inv * X.1) 1 2]
  have hleft : Function.LeftInverse fromPlus toPlus := fun v ↦ by
    have hYJ : J.inv * (J.val * skewBasisThree L v) = skewBasisThree L v := by
      rw [← Matrix.mul_assoc, J.inv_val, Matrix.one_mul]
    exact funext (fin3_all (congrFun (congrFun hYJ 0) 1) (congrFun (congrFun hYJ 0) 2)
      (congrFun (congrFun hYJ 1) 2))
  have hright : Function.RightInverse fromPlus toPlus := fun ⟨X, hXmem⟩ ↦ Subtype.ext <| by
    have hX : -J.val * X.transpose * J.inv = X := mem_polarizedPlus_iff.mp hXmem
    let Y : Matrix (Fin 3) (Fin 3) L := J.inv * X
    have hJiT : J.inv.transpose = J.inv := by
      simpa [one_smul] using inv_transpose_eq_smul J hJ1 (by norm_num)
    have h2eq : Y = -X.transpose * J.inv := by
      calc Y = J.inv * (-J.val * X.transpose * J.inv) := congrArg (J.inv * ·) hX.symm
        _ = -(J.inv * J.val) * X.transpose * J.inv := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -X.transpose * J.inv := by rw [J.inv_val, Matrix.neg_mul, Matrix.one_mul]
    have hYt : Y.transpose = -Y := by
      change (J.inv * X).transpose = -Y
      rw [Matrix.transpose_mul, hJiT, h2eq, Matrix.neg_mul, neg_neg]
    have hdiag (i : Fin 3) : Y i i = 0 := by
      have hii : -Y i i = Y i i := (congrFun (congrFun hYt i) i).symm
      have hsum : (2 : L) * Y i i = -Y i i + Y i i := by nth_rw 1 [two_mul, ← hii]
      rw [neg_add_cancel] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left h2
    have hYeq : skewBasisThree L (fromPlus ⟨X, hXmem⟩) = Y :=
      mat3_eq (hdiag 0).symm rfl rfl (congrFun (congrFun hYt 0) 1).symm (hdiag 1).symm rfl
        (congrFun (congrFun hYt 0) 2).symm (congrFun (congrFun hYt 1) 2).symm (hdiag 2).symm
    change J.val * skewBasisThree L (fromPlus ⟨X, hXmem⟩) = X
    rw [hYeq, ← Matrix.mul_assoc, J.val_inv, Matrix.one_mul]
  let e := LinearEquiv.ofBijective toPlus ⟨hleft.injective, hright.surjective⟩
  have hplus3 : Module.finrank L (polarizedPlus L J) = 3 := by
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  have hsum9 := (isCompl_polarizedPlus_minus L J hJ1 (by norm_num)).2.2
  rw [hplus3] at hsum9
  exact ⟨inferInstance, hplus3, by omega⟩

/-- The `L`-submodule `Z¹(G, W)` of inhomogeneous `1`-cocycles for `α : G →* Module.End L W`. -/
def adjointCocycles {L G W : Type*} [CommRing L] [Monoid G] [AddCommGroup W] [Module L W] (α : G →*
    Module.End L W) : Submodule L (G → W) where
  carrier := {c | ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + α g₁ (c g₂)}
  zero_mem' g₁ _ := (add_zero (0 : W)).symm.trans (congrArg ((0 : W) + ·) (map_zero (α g₁)).symm)
  add_mem' {c₁ c₂} hc₁ hc₂ g₁ g₂ := (congrArg₂ (· + ·) (hc₁ g₁ g₂) (hc₂ g₁ g₂)).trans
    ((add_add_add_comm (c₁ g₁) (α g₁ (c₁ g₂)) (c₂ g₁) (α g₁ (c₂ g₂))).trans
      (congrArg ((c₁ + c₂) g₁ + ·) (map_add (α g₁) (c₁ g₂) (c₂ g₂)).symm))
  smul_mem' r {c} hc g₁ g₂ := (congrArg (r • ·) (hc g₁ g₂)).trans ((smul_add r (c g₁)
    (α g₁ (c g₂))).trans (congrArg (r • c g₁ + ·) (map_smul (α g₁) r (c g₂)).symm))
/-- The `1`-coboundary `L`-linear map `W →ₗ[L] Z¹(G, W)` sending `w` to `g ↦ α(g) w - w`. -/
def coboundaryMap {L G W : Type*} [CommRing L] [Monoid G] [AddCommGroup W] [Module L W] (α : G →*
    Module.End L W) : W →ₗ[L] adjointCocycles α where
  toFun w := ⟨fun g ↦ α g w - w, fun g₁ g₂ ↦
    (congrArg (· - w) (LinearMap.congr_fun (map_mul α g₁ g₂) w)).trans
      ((sub_add_sub_cancel (α g₁ (α g₂ w)) (α g₁ w) w).symm.trans
        ((add_comm _ (α g₁ w - w)).trans (congrArg (α g₁ w - w + ·)
          (map_sub (α g₁) (α g₂ w) w).symm)))⟩
  map_add' w₁ w₂ := Subtype.ext (funext fun g ↦
    (congrArg (· - (w₁ + w₂)) (map_add (α g) w₁ w₂)).trans
      (add_sub_add_comm (α g w₁) (α g w₂) w₁ w₂))
  map_smul' r w := Subtype.ext (funext fun g ↦
    (congrArg (· - r • w) (map_smul (α g) r w)).trans (smul_sub r (α g w) w).symm)
/-- The `1`-coboundary submodule `B¹(G, W) ≤ Z¹(G, W)`. -/
def adjointCoboundaries {L G W : Type*} [CommRing L] [Monoid G] [AddCommGroup W] [Module L W] (α :
    G →* Module.End L W) : Submodule L (adjointCocycles α) :=
  LinearMap.range (coboundaryMap α)
/-- Every `coboundaryMap α w` belongs to `adjointCoboundaries α`. -/
@[scoped simp] theorem coboundaryMap_mem_coboundaries {L G W : Type*} [CommRing L] [Monoid G]
    [AddCommGroup W] [Module L W] (α : G →* Module.End L W) (w : W) : coboundaryMap α w ∈
    adjointCoboundaries α :=
  ⟨w, rfl⟩
/-- Contravariant restriction of `1`-cocycles along a monoid homomorphism `ι : H →* G`. -/
def restrictCocycles {L G H W : Type*} [CommRing L] [Monoid G] [Monoid H] [AddCommGroup W] [Module
    L W] (α : G →* Module.End L W) (ι : H →* G) : adjointCocycles α →ₗ[L] adjointCocycles (α.comp
    ι) where
  toFun z := ⟨fun h ↦ z.1 (ι h), fun h₁ h₂ ↦
    (congrArg z.1 (map_mul ι h₁ h₂)).trans (z.2 (ι h₁) (ι h₂))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Induced `L`-linear restriction map on first cohomology `Z¹ / B¹` along `ι : H →* G`. -/
def restrictCohomology {L G H W : Type*} [CommRing L] [Monoid G] [Monoid H] [AddCommGroup W]
    [Module L W] (α : G →* Module.End L W) (ι : H →* G) : (adjointCocycles α ⧸ adjointCoboundaries
    α) →ₗ[L] (adjointCocycles (α.comp ι) ⧸ adjointCoboundaries (α.comp ι)) :=
  Submodule.mapQ (adjointCoboundaries α) (adjointCoboundaries (α.comp ι))
    (restrictCocycles α ι) fun _ ⟨w, hw⟩ ↦ ⟨w, hw ▸ Subtype.ext (funext fun _ ↦ rfl)⟩
/-- Action of `restrictCohomology` on a quotient cohomology class. -/
@[scoped simp] theorem restrictCohomology_mk {L G H W : Type*} [CommRing L] [Monoid G] [Monoid H]
    [AddCommGroup W] [Module L W] (α : G →* Module.End L W) (ι : H →* G) (z : adjointCocycles α) :
    restrictCohomology α ι (Submodule.Quotient.mk z) = Submodule.Quotient.mk (restrictCocycles α ι
    z) := rfl
/-- Polarized Bloch–Kato Selmer submodule `H¹_f(G, W) ≤ Z¹(G, W) ⧸ B¹(G, W)`. -/
def polarizedSelmer {L G W S : Type*} [CommRing L] [Monoid G] [AddCommGroup W] [Module L W] (α : G
    →* Module.End L W) {Gv : S → Type*} [∀ v, Monoid (Gv v)] (ι : ∀ v, Gv v →* G) (locCond : ∀ v,
    Submodule L (adjointCocycles (α.comp (ι v)) ⧸ adjointCoboundaries (α.comp (ι v)))) : Submodule
    L (adjointCocycles α ⧸ adjointCoboundaries α) where
  carrier := {ξ | ∀ v, restrictCohomology α (ι v) ξ ∈ locCond v}
  zero_mem' v := (map_zero (restrictCohomology α (ι v))).symm ▸ (locCond v).zero_mem
  add_mem' h₁ h₂ v := (map_add (restrictCohomology α (ι v)) _ _).symm ▸
    (locCond v).add_mem (h₁ v) (h₂ v)
  smul_mem' c _ h v := (map_smul (restrictCohomology α (ι v)) c _).symm ▸
    (locCond v).smul_mem c (h v)
/-- Membership criterion for `polarizedSelmer`. -/
@[scoped simp] theorem mem_polarizedSelmer_iff {L G W S : Type*} [CommRing L] [Monoid G]
    [AddCommGroup W] [Module L W] (α : G →* Module.End L W) {Gv : S → Type*} [∀ v, Monoid (Gv v)]
    (ι : ∀ v, Gv v →* G) (locCond : ∀ v, Submodule L (adjointCocycles (α.comp (ι v)) ⧸
    adjointCoboundaries (α.comp (ι v)))) {ξ : adjointCocycles α ⧸ adjointCoboundaries α} : ξ ∈
    polarizedSelmer α ι locCond ↔ ∀ v, restrictCohomology α (ι v) ξ ∈ locCond v :=
  Iff.rfl
/-- Frobenius monoid action `Multiplicative ℕ →* Module.End L (polarizedPlus L P.pairing)`. -/
def frobeniusRep {L : Type*} [CommRing L] {d : ℕ} {P : PolarizedFrobenius L d} (hP :
    IsUnitaryPolarized P) : Multiplicative ℕ →* Module.End L (polarizedPlus L P.pairing) :=
  powersHom (Module.End L (polarizedPlus L P.pairing)) (polarizedEnd hP)
/-- Evaluation of `frobeniusRep hP` at the canonical Frobenius generator `ofAdd 1`. -/
@[scoped simp] theorem frobeniusRep_ofAdd_one {L : Type*} [CommRing L] {d : ℕ} {P :
    PolarizedFrobenius L d} (hP : IsUnitaryPolarized P) : frobeniusRep hP (Multiplicative.ofAdd 1)
    = polarizedEnd hP := by
  simp [frobeniusRep]
private theorem nonempty_trivialSelmerEquiv (L W S : Type*) [CommRing L] [AddCommGroup W] [Module
    L W] : Nonempty (W ≃ₗ[L] polarizedSelmer (1 : Multiplicative ℕ →* Module.End L W) (fun _ : S ↦
    (1 : Multiplicative ℕ →* Multiplicative ℕ)) (fun _ ↦ ⊥)) := by
  let α : Multiplicative ℕ →* Module.End L W := 1
  let ι : S → Multiplicative ℕ →* Multiplicative ℕ := fun _ ↦ 1
  let locCond : ∀ v : S, Submodule L
      (adjointCocycles (α.comp (ι v)) ⧸ adjointCoboundaries (α.comp (ι v))) := fun _ ↦ ⊥
  have hcob : adjointCoboundaries α = ⊥ := by
    rw [adjointCoboundaries, eq_bot_iff]
    rintro _ ⟨w, rfl⟩
    exact Subtype.ext (funext fun g ↦ by simp [coboundaryMap, α])
  let toZ1 : W →ₗ[L] adjointCocycles α :=
    { toFun := fun w ↦ ⟨fun g ↦ ((Multiplicative.toAdd g : ℕ) : L) • w,
        fun g₁ g₂ : Multiplicative ℕ ↦ by
          change ((Multiplicative.toAdd (g₁ * g₂) : ℕ) : L) • w =
            ((Multiplicative.toAdd g₁ : ℕ) : L) • w + ((Multiplicative.toAdd g₂ : ℕ) : L) • w
          rw [toAdd_mul, Nat.cast_add, add_smul]⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (funext fun _ ↦ smul_add _ w₁ w₂)
      map_smul' := fun c w ↦ Subtype.ext (funext fun _ ↦ smul_comm _ c w) }
  let fromZ1 : adjointCocycles α →ₗ[L] W :=
    { toFun := fun z ↦ z.1 (Multiplicative.ofAdd 1), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hleft : Function.LeftInverse fromZ1 toZ1 := fun w ↦ by
    change ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℕ)) : ℕ) : L) • w = w
    rw [toAdd_ofAdd, Nat.cast_one, one_smul]
  have hz1_zero : ∀ z : adjointCocycles α, z.1 1 = 0 := fun z ↦ by simpa [α] using z.2 1 1
  have hright : Function.RightInverse fromZ1 toZ1 := fun z ↦ Subtype.ext <| funext fun g ↦ by
    let k : ℕ := Multiplicative.toAdd g
    change ((k : L) • z.1 (Multiplicative.ofAdd 1)) = z.1 (Multiplicative.ofAdd k)
    induction k with
    | zero => simpa using (hz1_zero z).symm
    | succ m ih =>
      have hcoc := ofAdd_add m 1 ▸ z.2 (Multiplicative.ofAdd m) (Multiplicative.ofAdd 1)
      rw [hcoc, ← ih, Nat.cast_succ, add_smul, one_smul]
      simp [α]
  let eZ1 := LinearEquiv.ofBijective toZ1 ⟨hleft.injective, hright.surjective⟩
  have htop : polarizedSelmer α ι locCond = ⊤ := eq_top_iff.mpr fun ξ _ ↦
    (mem_polarizedSelmer_iff α ι locCond).mpr fun v ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
      have hres0 : restrictCocycles α (ι v) z = 0 := Subtype.ext (funext fun _ ↦ hz1_zero z)
      rw [restrictCohomology_mk, hres0, Submodule.Quotient.mk_zero]
      exact Submodule.zero_mem _
  exact ⟨(eZ1.trans (Submodule.quotEquivOfEqBot _ hcob).symm).trans (LinearEquiv.ofTop _ htop).symm⟩

/-- Euler–Poincaré Taylor–Wiles balance: `ker loc = ⊥` and `q = δ + g` force `g = finrank H₂`. -/
theorem eulerPoincare_patching_deficit {L H₁ Qloc H₂ : Type*} [Field L] [AddCommGroup H₁] [Module L
    H₁] [FiniteDimensional L H₁] [AddCommGroup Qloc] [Module L Qloc] [FiniteDimensional L Qloc]
    [AddCommGroup H₂] [Module L H₂] (loc : H₁ →ₗ[L] Qloc) (obs : Qloc →ₗ[L] H₂) (hexact :
    LinearMap.range loc = LinearMap.ker obs) (hsurj : Function.Surjective obs) {g q δ : ℕ} (hg : q
    = δ + g) (htw : q + Module.finrank L H₁ = δ + Module.finrank L Qloc) (hsel : LinearMap.ker loc
    = ⊥) : FiniteDimensional L H₂ ∧ Function.Injective loc ∧ Module.finrank L Qloc = Module.finrank
    L H₁ + Module.finrank L H₂ ∧ g = Module.finrank L H₂ := by
  have hrn1 := LinearMap.finrank_range_add_finrank_ker loc
  rw [hsel, finrank_bot, add_zero] at hrn1
  have hrn2 := LinearMap.finrank_range_add_finrank_ker obs
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hexact, hrn1] at hrn2
  exact ⟨Module.Finite.of_surjective obs hsurj, LinearMap.ker_eq_bot.mp hsel, by linarith,
    by omega⟩

/-- In characteristic zero, every finite reduced `L`-algebra `T` is étale over `L`. -/
theorem etale_of_finite_reduced (L T : Type*) [Field L] [CharZero L] [CommRing T] [Algebra L T]
    [Module.Finite L T] [IsReduced T] : Algebra.Etale L T ∧ Algebra.FormallyEtale L T := by
  have _ : IsArtinianRing T := IsArtinianRing.of_finite L T
  have hFP : Algebra.FinitePresentation L T :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let ePi : T ≃ₐ[L] (∀ m : MaximalSpectrum T, T ⧸ m.asIdeal) :=
    (IsArtinianRing.equivPi T).restrictScalars L
  have _ : Algebra.FormallyEtale L (∀ m : MaximalSpectrum T, T ⧸ m.asIdeal) := by
    rw [Algebra.FormallyEtale.pi_iff]
    intro m
    let _ : Field (T ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    have _ : Module.Finite L (T ⧸ m.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ L m.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have _ : Algebra.IsAlgebraic L (T ⧸ m.asIdeal) :=
      (Algebra.IsIntegral.of_finite L (T ⧸ m.asIdeal)).isAlgebraic
    exact Algebra.FormallyEtale.of_isSeparable L (T ⧸ m.asIdeal)
  have hFE : Algebra.FormallyEtale L T := Algebra.FormallyEtale.of_equiv ePi.symm
  exact ⟨{ formallyEtale := hFE, finitePresentation := hFP }, hFE⟩

/-- Under `eRT : R ≃ₐ[L] T` with `T` finite reduced and `char(L) = 0`, `R` is étale and Artinian. -/
theorem etale_defRing_of_heckeEquiv {L R T : Type*} [Field L] [CharZero L] [CommRing R] [Algebra L
    R] [CommRing T] [Algebra L T] [Module.Finite L T] [IsReduced T] (eRT : R ≃ₐ[L] T) :
    Algebra.Etale L R ∧ IsReduced R ∧ IsArtinianRing R := by
  have _ : Algebra.Etale L T := (etale_of_finite_reduced L T).1
  have _ : Module.Finite L R := Module.Finite.equiv eRT.symm.toLinearEquiv
  exact ⟨Algebra.Etale.of_equiv eRT.symm, isReduced_of_injective eRT.toRingHom eRT.injective,
    IsArtinianRing.of_finite L R⟩

/-- Every prime stalk `Localization.AtPrime p` of `R ≃ₐ[L] T` (`T` finite reduced) is a field. -/
theorem maximalIdeal_atPrime_eq_bot {L R T : Type*} [Field L] [CommRing R] [Algebra L R] [CommRing
    T] [Algebra L T] [Module.Finite L T] [IsReduced T] (eRT : R ≃ₐ[L] T) (p : Ideal R) [p.IsPrime]
    : IsLocalRing.maximalIdeal (Localization.AtPrime p) = ⊥ ∧ IsField (Localization.AtPrime p) ∧
    Subsingleton (IsLocalRing.CotangentSpace (Localization.AtPrime p)) := by
  have _ : IsReduced R := isReduced_of_injective eRT.toRingHom eRT.injective
  have _ : Module.Finite L R := Module.Finite.equiv eRT.symm.toLinearEquiv
  have _ : IsArtinianRing R := IsArtinianRing.of_finite L R
  have hNoethLoc : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  have hdimLoc : ringKrullDim (Localization.AtPrime p) ≤ (0 : ℕ) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
    exact (Ideal.height_le_ringKrullDim_of_ne_top ‹p.IsPrime›.ne_top).trans
      (Ring.krullDimLE_iff.mp inferInstance)
  have _ : IsArtinianRing (Localization.AtPrime p) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
      ⟨hNoethLoc, Ring.krullDimLE_iff.mpr hdimLoc⟩
  have _ : IsReduced (Localization.AtPrime p) :=
    IsLocalization.isReduced p.primeCompl (Localization.AtPrime p)
  obtain ⟨n, hn⟩ : IsNilpotent (IsLocalRing.maximalIdeal (Localization.AtPrime p)) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal (Localization.AtPrime p) ▸
      IsArtinianRing.isNilpotent_jacobson (Localization.AtPrime p)
  have hbot : IsLocalRing.maximalIdeal (Localization.AtPrime p) = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
    have hmem := Ideal.pow_mem_pow hz n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact IsNilpotent.eq_zero ⟨n, hmem⟩
  have hfield := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot
  exact ⟨hbot, hfield, IsLocalRing.subsingleton_cotangentSpace_iff.mpr hfield⟩

/-- For formally unramified `R` over `L` and `x : R →ₐ[L] L`, `ker x` is idempotent. -/
theorem ker_idempotent_of_unramified {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    [Algebra.FormallyUnramified L R] (x : R →ₐ[L] L) : IsIdempotentElem (RingHom.ker x.toRingHom) ∧
    Subsingleton (RingHom.ker x.toRingHom).Cotangent := by
  let p : Ideal R := RingHom.ker x.toRingHom
  let B := R ⧸ (p ^ 2)
  let I : Ideal B := p.cotangentIdeal
  let f₁ : R →ₐ[L] B := Ideal.Quotient.mkₐ L (p ^ 2)
  let f₂ : R →ₐ[L] B := (Algebra.ofId L B).comp x
  have hcomp : (Ideal.Quotient.mkₐ L I).comp f₁ = (Ideal.Quotient.mkₐ L I).comp f₂ := by
    ext r
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : r - algebraMap L R (x r) ∈ p := by
      change x (r - algebraMap L R (x r)) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    change Ideal.Quotient.mk (p ^ 2) r - Ideal.Quotient.mk (p ^ 2) (algebraMap L R (x r)) ∈ I
    exact (map_sub (Ideal.Quotient.mk (p ^ 2)) r _) ▸ Submodule.mem_map_of_mem hmem
  have hf12 : f₁ = f₂ := Algebra.FormallyUnramified.comp_injective I p.cotangentIdeal_square hcomp
  have hp_le : p ≤ p ^ 2 := fun r hr ↦ by
    have h0 : f₁ r = 0 := by simp [hf12, f₂, show x r = 0 from hr]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hidem : IsIdempotentElem p := by
    rw [IsIdempotentElem, ← pow_two]
    exact le_antisymm (Ideal.pow_le_self (by norm_num)) hp_le
  exact ⟨hidem, p.cotangent_subsingleton_iff.mpr hidem⟩

/-- Cotangent space `(ker x) / (ker x)²` vanishes at any `L`-point under `R ≃ₐ[L] T`. -/
theorem cotangent_vanishing_of_heckeEquiv {L R T : Type*} [Field L] [CharZero L] [CommRing R]
    [Algebra L R] [CommRing T] [Algebra L T] [Module.Finite L T] [IsReduced T] (eRT : R ≃ₐ[L] T) (x
    : R →ₐ[L] L) : Subsingleton (RingHom.ker x.toRingHom).Cotangent ∧ FiniteDimensional L
    (RingHom.ker x.toRingHom).Cotangent ∧ Module.finrank L (RingHom.ker x.toRingHom).Cotangent = 0
    := by
  have _ : Algebra.FormallyEtale L R := (etale_defRing_of_heckeEquiv eRT).1.formallyEtale
  have hsub : Subsingleton (RingHom.ker x.toRingHom).Cotangent :=
    (ker_idempotent_of_unramified x).2
  exact ⟨hsub, inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- Predicate asserting that `f : R →ₐ[L] DualNumber L` lifts `x : R →ₐ[L] L` modulo `ε`. -/
def IsDualLift {L R : Type*} [CommRing L] [CommRing R] [Algebra L R] (x : R →ₐ[L] L) (f : R →ₐ[L]
    DualNumber L) : Prop :=
  (TrivSqZeroExt.fstHom L L L).comp f = x

/-- Centering `r - algebraMap L R (x r)` lands in `RingHom.ker x.toRingHom`. -/
theorem sub_algMap_mem_ker {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (r : R) : r - algebraMap L R (x r) ∈ RingHom.ker x.toRingHom := by
  change x (r - algebraMap L R (x r)) = 0
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

/-- Centered `L`-linear derivation `R →ₗ[L] L` associated to a cotangent functional `φ`. -/
def dualLiftDeriv {L R : Type*} [CommRing L] [CommRing R] [Algebra L R] (x : R →ₐ[L] L)
    (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) : R →ₗ[L] L :=
  φ.comp ((RingHom.ker x.toRingHom).toCotangent.restrictScalars L |>.comp
    ((LinearMap.id - (Algebra.linearMap L R).comp x.toLinearMap).codRestrict
      ((RingHom.ker x.toRingHom).restrictScalars L) (sub_algMap_mem_ker x)))

private theorem dualLiftDeriv_algMap {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) (c : L) :
    dualLiftDeriv x φ (algebraMap L R c) = 0 := by
  change φ ((RingHom.ker x.toRingHom).toCotangent
    ⟨algebraMap L R c - algebraMap L R (x (algebraMap L R c)), _⟩) = 0
  have h0 : (⟨algebraMap L R c - algebraMap L R (x (algebraMap L R c)),
      sub_algMap_mem_ker x (algebraMap L R c)⟩ : RingHom.ker x.toRingHom) = 0 := Subtype.ext (by
    change algebraMap L R c - algebraMap L R (x (algebraMap L R c)) = 0
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
  rw [h0, map_zero, map_zero]
/-- Scalar compatibility of `TrivSqZeroExt.inl (x ·) + TrivSqZeroExt.inr (dualLiftDeriv x φ ·)`. -/
theorem dualLiftMap_commutes {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) (c : L) :
    (TrivSqZeroExt.inl (x (algebraMap L R c)) +
      TrivSqZeroExt.inr (dualLiftDeriv x φ (algebraMap L R c)) : DualNumber L) =
      algebraMap L (DualNumber L) c := by
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, dualLiftDeriv_algMap,
    TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.algebraMap_eq_inl]
/-- Unitality of `TrivSqZeroExt.inl (x ·) + TrivSqZeroExt.inr (dualLiftDeriv x φ ·)`. -/
theorem dualLiftMap_one {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) :
    (TrivSqZeroExt.inl (x 1) + TrivSqZeroExt.inr (dualLiftDeriv x φ 1) : DualNumber L) = 1 := by
  simpa only [map_one] using dualLiftMap_commutes x φ 1
/-- Zero preservation for `TrivSqZeroExt.inl (x ·) + TrivSqZeroExt.inr (dualLiftDeriv x φ ·)`. -/
theorem dualLiftMap_zero {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) :
    (TrivSqZeroExt.inl (x 0) + TrivSqZeroExt.inr (dualLiftDeriv x φ 0) : DualNumber L) = 0 := by
  simp [map_zero]
/-- Additivity of `TrivSqZeroExt.inl (x ·) + TrivSqZeroExt.inr (dualLiftDeriv x φ ·)`. -/
theorem dualLiftMap_add {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) (r₁ r₂ : R) :
    (TrivSqZeroExt.inl (x (r₁ + r₂)) + TrivSqZeroExt.inr (dualLiftDeriv x φ (r₁ + r₂)) :
      DualNumber L) = (TrivSqZeroExt.inl (x r₁) + TrivSqZeroExt.inr (dualLiftDeriv x φ r₁)) +
        (TrivSqZeroExt.inl (x r₂) + TrivSqZeroExt.inr (dualLiftDeriv x φ r₂)) :=
  TrivSqZeroExt.ext (by simp [map_add]) (by simp [map_add])
/-- Multiplicativity of `TrivSqZeroExt.inl (x ·) + TrivSqZeroExt.inr (dualLiftDeriv x φ ·)`. -/
theorem dualLiftMap_mul {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) (r₁ r₂ : R) :
    (TrivSqZeroExt.inl (x (r₁ * r₂)) + TrivSqZeroExt.inr (dualLiftDeriv x φ (r₁ * r₂)) :
      DualNumber L) = (TrivSqZeroExt.inl (x r₁) + TrivSqZeroExt.inr (dualLiftDeriv x φ r₁)) *
        (TrivSqZeroExt.inl (x r₂) + TrivSqZeroExt.inr (dualLiftDeriv x φ r₂)) := by
  let p : Ideal R := RingHom.ker x.toRingHom
  let toCotL : p →ₗ[L] p.Cotangent := p.toCotangent.restrictScalars L
  let proj : R →ₗ[L] p := (LinearMap.id - (Algebra.linearMap L R).comp x.toLinearMap).codRestrict
    (p.restrictScalars L) (sub_algMap_mem_ker x)
  have hker : proj (r₁ * r₂) - (x r₁ • proj r₂ + x r₂ • proj r₁) ∈ LinearMap.ker toCotL := by
    rw [LinearMap.mem_ker]
    change p.toCotangent _ = 0
    rw [Ideal.toCotangent_eq_zero]
    have heq : ((proj (r₁ * r₂) - (x r₁ • proj r₂ + x r₂ • proj r₁) : p) : R) =
        (r₁ - algebraMap L R (x r₁)) * (r₂ - algebraMap L R (x r₂)) := by
      change (r₁ * r₂ - algebraMap L R (x (r₁ * r₂))) -
        (x r₁ • (r₂ - algebraMap L R (x r₂)) + x r₂ • (r₁ - algebraMap L R (x r₁))) = _
      simp only [map_mul, Algebra.smul_def]
      ring
    exact heq ▸ pow_two p ▸ Ideal.mul_mem_mul (sub_algMap_mem_ker x r₁) (sub_algMap_mem_ker x r₂)
  have hcot : toCotL (proj (r₁ * r₂)) = x r₁ • toCotL (proj r₂) + x r₂ • toCotL (proj r₁) := by
    rwa [← map_smul toCotL, ← map_smul toCotL, ← map_add toCotL, ← sub_eq_zero, ← map_sub toCotL]
  have hδm : dualLiftDeriv x φ (r₁ * r₂) =
      x r₁ * dualLiftDeriv x φ r₂ + dualLiftDeriv x φ r₁ * x r₂ := by
    change φ (toCotL (proj (r₁ * r₂))) = x r₁ * φ (toCotL (proj r₂)) + φ (toCotL (proj r₁)) * x r₂
    rw [hcot, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (φ _)]
  exact TrivSqZeroExt.ext (by simp [map_mul]) (by simp [hδm])
/-- Infinitesimal `L[ε]`-lift of `x : R →ₐ[L] L` induced by `φ ∈ Hom_L(p / p², L)`. -/
def dualLiftMap {L R : Type*} [CommRing L] [CommRing R] [Algebra L R] (x : R →ₐ[L] L) (φ :
    Module.Dual L (RingHom.ker x.toRingHom).Cotangent) : R →ₐ[L] DualNumber L where
  toFun r := TrivSqZeroExt.inl (x r) + TrivSqZeroExt.inr (dualLiftDeriv x φ r)
  map_one' := dualLiftMap_one x φ
  map_mul' := dualLiftMap_mul x φ
  map_zero' := dualLiftMap_zero x φ
  map_add' := dualLiftMap_add x φ
  commutes' := dualLiftMap_commutes x φ
/-- Every `dualLiftMap x φ` is an infinitesimal `L[ε]`-lift of `x`. -/
theorem isDualLift_dualLiftMap {L R : Type*} [CommRing L] [CommRing R] [Algebra L R] (x : R →ₐ[L]
    L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) : IsDualLift x (dualLiftMap x φ) :=
  AlgHom.ext fun _ ↦ by simp [dualLiftMap]
/-- Raw second-coordinate `L`-linear functional `ker x →ₗ[L] L` of `f : R →ₐ[L] DualNumber L`. -/
def cotangentRaw {L R : Type*} [CommRing L] [CommRing R] [Algebra L R] (x : R →ₐ[L] L)
    (f : R →ₐ[L] DualNumber L) : RingHom.ker x.toRingHom →ₗ[L] L where
  toFun u := (f u.1).snd
  map_add' u₁ u₂ := congrArg TrivSqZeroExt.snd (map_add f u₁.1 u₂.1)
  map_smul' c u := congrArg TrivSqZeroExt.snd (f.toLinearMap.map_smul c u.1)
/-- For an infinitesimal lift `f` of `x`, `cotangentRaw x f` vanishes on `(ker x)²`. -/
theorem cotangentRaw_vanish_mul {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (f : R →ₐ[L] DualNumber L) (hf : IsDualLift x f)
    (u v : RingHom.ker x.toRingHom) : cotangentRaw x f (u * v) = 0 := by
  change (f (u.1 * v.1)).snd = 0
  have hu : (f u.1).fst = 0 := (AlgHom.congr_fun hf u.1).trans u.2
  have hv : (f v.1).fst = 0 := (AlgHom.congr_fun hf v.1).trans v.2
  rw [map_mul, TrivSqZeroExt.snd_mul, hu, hv, zero_smul, MulOpposite.op_zero, zero_smul, add_zero]
/-- Zariski tangent functional extracted from an infinitesimal lift `f : R →ₐ[L] DualNumber L`. -/
def cotangentFunctional {L R : Type*} [CommRing L] [CommRing R] [Algebra L R] (x : R →ₐ[L] L) (f :
    R →ₐ[L] DualNumber L) (hf : IsDualLift x f) : Module.Dual L (RingHom.ker x.toRingHom).Cotangent
    :=
  Ideal.Cotangent.lift (cotangentRaw x f) (cotangentRaw_vanish_mul x f hf)
/-- Action of `cotangentFunctional` on a cotangent class `p.toCotangent u`. -/
@[scoped simp] theorem cotangentFunctional_toCotangent {L R : Type*} [CommRing L] [CommRing R]
    [Algebra L R] (x : R →ₐ[L] L) (f : R →ₐ[L] DualNumber L) (hf : IsDualLift x f) (u : RingHom.ker
    x.toRingHom) : cotangentFunctional x f hf ((RingHom.ker x.toRingHom).toCotangent u) = (f
    u.1).snd := rfl
/-- Reconstructing an `L[ε]`-lift of `x` from its `cotangentFunctional` is the left identity. -/
theorem dualLiftEquiv_left {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (f : {f : R →ₐ[L] DualNumber L // IsDualLift x f}) :
    (⟨dualLiftMap x (cotangentFunctional x f.1 f.2),
      isDualLift_dualLiftMap x (cotangentFunctional x f.1 f.2)⟩ :
      {f : R →ₐ[L] DualNumber L // IsDualLift x f}) = f := Subtype.ext <| by
  ext r
  · simpa [dualLiftMap] using (AlgHom.congr_fun f.2 r).symm
  · dsimp only [dualLiftMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    change (f.1 (r - algebraMap L R (x r))).snd = (f.1 r).snd
    simp [map_sub, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl]
/-- Extracting `cotangentFunctional` from `dualLiftMap x φ` recovers `φ`. -/
theorem dualLiftEquiv_right {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) :
    cotangentFunctional x (dualLiftMap x φ) (isDualLift_dualLiftMap x φ) = φ :=
  LinearMap.ext fun z ↦ by
    obtain ⟨⟨r, hr⟩, rfl⟩ := (RingHom.ker x.toRingHom).toCotangent_surjective z
    rw [cotangentFunctional_toCotangent]
    have hu_eq : (⟨r - algebraMap L R (x r), sub_algMap_mem_ker x r⟩ :
        RingHom.ker x.toRingHom) = ⟨r, hr⟩ := Subtype.ext (by simp [show x r = 0 from hr])
    dsimp only [dualLiftMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    exact congrArg φ (congrArg _ hu_eq)
/-- Canonical bijection between `L[ε]`-lifts of `x : R →ₐ[L] L` and `Hom_L(p / p², L)`. -/
def dualLiftEquiv {L R : Type*} [CommRing L] [CommRing R] [Algebra L R] (x : R →ₐ[L] L) : {f : R
    →ₐ[L] DualNumber L // IsDualLift x f} ≃ Module.Dual L (RingHom.ker x.toRingHom).Cotangent where
  toFun f := cotangentFunctional x f.1 f.2
  invFun φ := ⟨dualLiftMap x φ, isDualLift_dualLiftMap x φ⟩
  left_inv := dualLiftEquiv_left x
  right_inv := dualLiftEquiv_right x
/-- Underlying homomorphism of `(dualLiftEquiv x).symm φ`. -/
@[scoped simp] theorem dualLiftEquiv_symm_coe {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]
    (x : R →ₐ[L] L) (φ : Module.Dual L (RingHom.ker x.toRingHom).Cotangent) : ((dualLiftEquiv
    x).symm φ : R →ₐ[L] DualNumber L) = dualLiftMap x φ := rfl
/-- Thorne Thm. 6.8 / CHT Lem. 2.3.3: `R ≃ₐ[L] T` forces `polarizedSelmer α ι locCond = ⊥`. -/
theorem selmer_eq_bot_of_heckeEquiv {L R T G W S : Type*} [Field L] [CharZero L] [CommRing R]
    [Algebra L R] [CommRing T] [Algebra L T] [Module.Finite L T] [IsReduced T] [Monoid G]
    [AddCommGroup W] [Module L W] (α : G →* Module.End L W) {Gv : S → Type*} [∀ v, Monoid (Gv v)]
    (ι : ∀ v, Gv v →* G) (locCond : ∀ v, Submodule L (adjointCocycles (α.comp (ι v)) ⧸
    adjointCoboundaries (α.comp (ι v)))) (eRT : R ≃ₐ[L] T) (x : R →ₐ[L] L) (eSel : Module.Dual L
    (RingHom.ker x.toRingHom).Cotangent ≃ₗ[L] polarizedSelmer α ι locCond) : polarizedSelmer α ι
    locCond = ⊥ ∧ Subsingleton (polarizedSelmer α ι locCond) ∧ FiniteDimensional L (polarizedSelmer
    α ι locCond) ∧ Module.finrank L (polarizedSelmer α ι locCond) = 0 := by
  have _ : Subsingleton (RingHom.ker x.toRingHom).Cotangent :=
    (cotangent_vanishing_of_heckeEquiv eRT x).1
  have _ : Subsingleton (Module.Dual L (RingHom.ker x.toRingHom).Cotangent) :=
    ⟨fun φ₁ φ₂ ↦ LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  have hsubSel : Subsingleton (polarizedSelmer α ι locCond) := eSel.symm.injective.subsingleton
  have hbot : polarizedSelmer α ι locCond = ⊥ := eq_bot_iff.mpr fun ξ hξ ↦
    congrArg Subtype.val (Subsingleton.elim (⟨ξ, hξ⟩ : polarizedSelmer α ι locCond) 0)
  exact ⟨hbot, hsubSel, inferInstance, Module.finrank_zero_of_subsingleton⟩
/-- Infinitesimal rigidity: every `L[ε]`-lift at an `R ≃ₐ[L] T` point is scalar base change. -/
theorem dualLift_unique_of_heckeEquiv {L R T : Type*} [Field L] [CharZero L] [CommRing R] [Algebra
    L R] [CommRing T] [Algebra L T] [Module.Finite L T] [IsReduced T] (eRT : R ≃ₐ[L] T) (x : R
    →ₐ[L] L) {f : R →ₐ[L] DualNumber L} (hf : IsDualLift x f) : f = (TrivSqZeroExt.inlAlgHom L L
    L).comp x := by
  have _ : Subsingleton (RingHom.ker x.toRingHom).Cotangent :=
    (cotangent_vanishing_of_heckeEquiv eRT x).1
  have _ : Subsingleton (Module.Dual L (RingHom.ker x.toRingHom).Cotangent) :=
    ⟨fun φ₁ φ₂ ↦ LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  have htriv : IsDualLift x ((TrivSqZeroExt.inlAlgHom L L L).comp x) := AlgHom.ext fun _ ↦ rfl
  exact congrArg Subtype.val ((dualLiftEquiv x).injective
    (Subsingleton.elim (dualLiftEquiv x ⟨f, hf⟩)
      (dualLiftEquiv x ⟨(TrivSqZeroExt.inlAlgHom L L L).comp x, htriv⟩)))
/-- A generic-fiber Taylor–Wiles–Kisin patched quotient quadruple over `L`. -/
structure PatchedQuotient (L Rinf R T : Type*) [CommRing L] [CommRing Rinf] [CommRing R] [CommRing
    T] [Algebra L Rinf] [Algebra L R] [Algebra L T] (g : ℕ) where
  /-- The `g` patching parameters `(y₁, …, y_g)` inside `Rinf`. -/
  patchVars : Fin g → Rinf
  /-- Specialization homomorphism `π : Rinf →ₐ[L] R` modulo the patching parameters. -/
  quotientHom : Rinf →ₐ[L] R
  /-- Generic-fiber modularity isomorphism `R ≃ₐ[L] T`. -/
  heckeEquiv : R ≃ₐ[L] T
  /-- Automorphic regular crystalline `L`-valued point `x_T : T →ₐ[L] L`. -/
  automorphicPoint : T →ₐ[L] L
/-- Induced `L`-valued automorphic point `x = x_T ∘ heckeEquiv` on `R`. -/
def patchedBasePoint {L Rinf R T : Type*} [CommRing L] [CommRing Rinf] [CommRing R] [CommRing T]
    [Algebra L Rinf] [Algebra L R] [Algebra L T] {g : ℕ} (C : PatchedQuotient L Rinf R T g) : R
    →ₐ[L] L :=
  C.automorphicPoint.comp C.heckeEquiv.toAlgHom
/-- Lifted `L`-valued automorphic point `x̃ = x ∘ π` on `Rinf`. -/
def patchedLiftedPoint {L Rinf R T : Type*} [CommRing L] [CommRing Rinf] [CommRing R] [CommRing T]
    [Algebra L Rinf] [Algebra L R] [Algebra L T] {g : ℕ} (C : PatchedQuotient L Rinf R T g) : Rinf
    →ₐ[L] L :=
  (patchedBasePoint C).comp C.quotientHom
/-- Evaluation formula for `patchedLiftedPoint`. -/
@[scoped simp] theorem patchedLiftedPoint_apply {L Rinf R T : Type*} [CommRing L] [CommRing Rinf]
    [CommRing R] [CommRing T] [Algebra L Rinf] [Algebra L R] [Algebra L T] {g : ℕ} (C :
    PatchedQuotient L Rinf R T g) (z : Rinf) : patchedLiftedPoint C z = C.automorphicPoint
    (C.heckeEquiv (C.quotientHom z)) := rfl
/-- Predicate asserting surjectivity of `C.quotientHom` with kernel generated by `C.patchVars`. -/
def IsExactPatch {L Rinf R T : Type*} [CommRing L] [CommRing Rinf] [CommRing R] [CommRing T]
    [Algebra L Rinf] [Algebra L R] [Algebra L T] {g : ℕ} (C : PatchedQuotient L Rinf R T g) : Prop
    :=
  Function.Surjective C.quotientHom ∧
    Ideal.span (Set.range C.patchVars) = RingHom.ker C.quotientHom.toRingHom
/-- CHT Lemma 2.3.3 cotangent bound: `IsExactPatch C` bounds lifted cotangent `finrank` by `g`. -/
theorem liftedCotangent_le_patchCount {L Rinf R T : Type*} [Field L] [CharZero L] [CommRing Rinf]
    [CommRing R] [CommRing T] [Algebra L Rinf] [Algebra L R] [Algebra L T] [Module.Finite L T]
    [IsReduced T] {g : ℕ} (C : PatchedQuotient L Rinf R T g) (hC : IsExactPatch C) :
    FiniteDimensional L (RingHom.ker (patchedLiftedPoint C).toRingHom).Cotangent ∧ Module.finrank L
    (RingHom.ker (patchedLiftedPoint C).toRingHom).Cotangent ≤ g := by
  let pBase : Ideal R := RingHom.ker (patchedBasePoint C).toRingHom
  let pTilde : Ideal Rinf := RingHom.ker (patchedLiftedPoint C).toRingHom
  have hspan_le : Ideal.span (Set.range C.patchVars) ≤ pTilde := fun u hu ↦ by
    have hqu : C.quotientHom u = 0 := RingHom.mem_ker.mp (hC.2 ▸ hu)
    change patchedBasePoint C (C.quotientHom u) = 0
    rw [hqu, map_zero]
  let v : Fin g → pTilde.Cotangent := fun i ↦
    pTilde.toCotangent ⟨C.patchVars i, hspan_le (Ideal.subset_span ⟨i, rfl⟩)⟩
  have _ : Algebra.FormallyEtale L R := (etale_defRing_of_heckeEquiv C.heckeEquiv).1.formallyEtale
  have hmap_p : Ideal.map C.quotientHom.toRingHom pTilde = pBase :=
    le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hz ↦ hz) fun r hr ↦ by
      obtain ⟨z, rfl⟩ := hC.1 r
      exact Ideal.mem_map_of_mem C.quotientHom.toRingHom hr
  have hmap_sq : Ideal.map C.quotientHom.toRingHom (pTilde ^ 2) = pBase := by
    rw [Ideal.map_pow, hmap_p, pow_two]
    exact (ker_idempotent_of_unramified (patchedBasePoint C)).1.eq
  have hspan_mem (u : Rinf) (hu_span : u ∈ Ideal.span (Set.range C.patchVars)) :
      ∀ hu : u ∈ pTilde, pTilde.toCotangent ⟨u, hu⟩ ∈ Submodule.span Rinf (Set.range v) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_span
    · rintro y ⟨i, rfl⟩ _
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact fun _ ↦ (map_zero pTilde.toCotangent).symm ▸ Submodule.zero_mem _
    · exact fun a b ha hb iha ihb _ ↦
        (map_add pTilde.toCotangent ⟨a, hspan_le ha⟩ ⟨b, hspan_le hb⟩).symm ▸
          Submodule.add_mem _ (iha (hspan_le ha)) (ihb (hspan_le hb))
    · exact fun r a ha iha _ ↦ (map_smul pTilde.toCotangent r ⟨a, hspan_le ha⟩).symm ▸
        Submodule.smul_mem _ r (iha (hspan_le ha))
  have hspan_Rinf : ∀ z : pTilde, pTilde.toCotangent z ∈ Submodule.span Rinf (Set.range v) := by
    rintro ⟨z, hz⟩
    have hqz : C.quotientHom z ∈ Ideal.map C.quotientHom.toRingHom (pTilde ^ 2) := by rwa [hmap_sq]
    rcases (Ideal.mem_map_iff_of_surjective C.quotientHom.toRingHom hC.1).mp hqz with
      ⟨w, hw_sq, hw_eq⟩
    have hdiff_ker : z - w ∈ Ideal.span (Set.range C.patchVars) := by
      rw [hC.2, RingHom.mem_ker, map_sub]
      change C.quotientHom z - C.quotientHom.toRingHom w = 0
      rw [hw_eq, sub_self]
    have hdiff_p : z - w ∈ pTilde := pTilde.sub_mem hz (Ideal.pow_le_self two_ne_zero hw_sq)
    have hcot_eq : pTilde.toCotangent ⟨z, hz⟩ = pTilde.toCotangent ⟨z - w, hdiff_p⟩ := by
      rw [Ideal.toCotangent_eq]
      change z - (z - w) ∈ pTilde ^ 2
      rwa [(by ring : z - (z - w) = w)]
    exact hcot_eq ▸ hspan_mem (z - w) hdiff_ker hdiff_p
  have hspan_L : Submodule.span L (Set.range v) = ⊤ := eq_top_iff.mpr fun u _ ↦ by
    obtain ⟨z, rfl⟩ := pTilde.toCotangent_surjective u
    refine Submodule.span_induction (fun w hw ↦ Submodule.subset_span hw) (Submodule.zero_mem _)
      (fun _ _ _ _ hw₁ hw₂ ↦ Submodule.add_mem _ hw₁ hw₂) (fun r w _ hw ↦ ?_) (hspan_Rinf z)
    have hdecomp : r = (r - algebraMap L Rinf (patchedLiftedPoint C r)) +
        algebraMap L Rinf (patchedLiftedPoint C r) := by ring
    rw [hdecomp, add_smul, Ideal.Cotangent.smul_eq_zero_of_mem (sub_algMap_mem_ker _ r) w,
      zero_add, IsScalarTower.algebraMap_smul Rinf (patchedLiftedPoint C r) w]
    exact Submodule.smul_mem _ (patchedLiftedPoint C r) hw
  have hfd : FiniteDimensional L pTilde.Cotangent :=
    Module.Finite.of_fg_top (hspan_L ▸ Submodule.fg_span (Set.finite_range v))
  have hsurj_comb : Function.Surjective (Fintype.linearCombination L v) :=
    LinearMap.range_eq_top.mp ((Fintype.range_linearCombination L v).trans hspan_L)
  exact ⟨hfd, (LinearMap.finrank_le_finrank_of_surjective hsurj_comb).trans_eq
    (Module.finrank_fin_fun L)⟩
/-- Surjective `ψ : MvPolynomial (Fin g) L →ₐ[L] Rinf` with `g ≤ ringKrullDim Rinf` is bijective. -/
noncomputable def patchedChartEquiv {L Rinf : Type*} [Field L] [CommRing Rinf] [Algebra L Rinf] {g
    : ℕ} (ψ : MvPolynomial (Fin g) L →ₐ[L] Rinf) (hsurj : Function.Surjective ψ) (hdim : (g :
    WithBot ℕ∞) ≤ ringKrullDim Rinf) : MvPolynomial (Fin g) L ≃ₐ[L] Rinf :=
  AlgEquiv.ofBijective ψ ⟨RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial
    ψ.toRingHom hsurj (Eq.subst (motive := (· ≤ ringKrullDim Rinf))
      (congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) (Nat.card_fin g)).symm hdim), hsurj⟩
/-- Forward evaluation of `patchedChartEquiv`. -/
@[scoped simp] theorem patchedChartEquiv_apply {L Rinf : Type*} [Field L] [CommRing Rinf] [Algebra
    L Rinf] {g : ℕ} (ψ : MvPolynomial (Fin g) L →ₐ[L] Rinf) (hsurj : Function.Surjective ψ) (hdim :
    (g : WithBot ℕ∞) ≤ ringKrullDim Rinf) (f : MvPolynomial (Fin g) L) : patchedChartEquiv ψ hsurj
    hdim f = ψ f := rfl
/-- Generic-fiber formal smoothness and exact Krull dimension `g` of `Rinf` over `L`. -/
theorem patchedChart_smooth_and_krullDim {L Rinf : Type*} [Field L] [CommRing Rinf] [Algebra L
    Rinf] {g : ℕ} (ψ : MvPolynomial (Fin g) L →ₐ[L] Rinf) (hsurj : Function.Surjective ψ) (hdim :
    (g : WithBot ℕ∞) ≤ ringKrullDim Rinf) : Algebra.IsStandardSmoothOfRelativeDimension g L Rinf ∧
    Algebra.FormallySmooth L Rinf ∧ ringKrullDim Rinf = g := by
  let e := patchedChartEquiv ψ hsurj hdim
  have hk : ringKrullDim Rinf = g := by
    rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin]
  exact ⟨Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv g e,
    Algebra.FormallySmooth.of_equiv e, hk⟩
/-- The kernel of any `L`-valued point `x : A →ₐ[L] L` over a field `L` is a maximal ideal. -/
theorem ker_point_isMaximal {L A : Type*} [Field L] [CommRing A] [Algebra L A] (x : A →ₐ[L] L) :
    (RingHom.ker x.toRingHom).IsMaximal := by
  have hsurj : Function.Surjective x.toRingHom := fun c ↦ ⟨algebraMap L A c, by
      change x (algebraMap L A c) = c
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]⟩
  exact Ideal.Quotient.maximal_of_isField _
    ((RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField L))
/-- Scoped primality instance for the kernel of any `L`-valued algebra point over a field `L`. -/
scoped instance instIsPrimeKerAlgHom {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (x : A →ₐ[L] L) : (RingHom.ker x.toRingHom).IsPrime :=
  (ker_point_isMaximal x).isPrime
/-- Stalk formal smoothness and exact Krull dimension `g` at `ker (patchedLiftedPoint C)`. -/
theorem patchedStalk_smooth_and_krullDim {L Rinf R T : Type*} [Field L]
    [CommRing Rinf] [CommRing R] [CommRing T] [Algebra L Rinf] [Algebra L R] [Algebra L T] {g : ℕ}
    (C : PatchedQuotient L Rinf R T g) (ψ : MvPolynomial (Fin g) L →ₐ[L] Rinf)
    (hsurj : Function.Surjective ψ) (hdim : (g : WithBot ℕ∞) ≤ ringKrullDim Rinf) :
    Algebra.FormallySmooth L (Localization.AtPrime (RingHom.ker (patchedLiftedPoint C).toRingHom)) ∧
      ringKrullDim (Localization.AtPrime (RingHom.ker (patchedLiftedPoint C).toRingHom)) = g := by
  let pTilde : Ideal Rinf := RingHom.ker (patchedLiftedPoint C).toRingHom
  have _ : pTilde.IsMaximal := ker_point_isMaximal (patchedLiftedPoint C)
  let e := patchedChartEquiv ψ hsurj hdim
  have _ : Algebra.FormallySmooth L Rinf := Algebra.FormallySmooth.of_equiv e
  have _ : Algebra.FormallySmooth Rinf (Localization.AtPrime pTilde) :=
    Algebra.FormallySmooth.of_isLocalization pTilde.primeCompl
  let qMax : Ideal (MvPolynomial (Fin g) L) := pTilde.comap e.toRingEquiv.toRingHom
  have _ : qMax.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective e.toRingEquiv.toRingHom e.surjective
  have hmap_q : qMax.map e.toRingEquiv = pTilde :=
    Ideal.map_comap_of_surjective e.toRingEquiv e.surjective pTilde
  have hht : pTilde.height = g := by
    rw [← hmap_q, e.toRingEquiv.height_map qMax, MvPolynomial.height_eq_natCard_of_isMaximal qMax]
    simp
  refine ⟨Algebra.FormallySmooth.comp L Rinf (Localization.AtPrime pTilde), ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height pTilde (Localization.AtPrime pTilde), hht]
  rfl

/-- Linear-jet functional extracting degree-`1` coefficients on `UltrafilterPatch.powerAugIdeal`. -/
noncomputable def powerJetMap (L : Type*) [CommRing L] (g : ℕ) :
    UltrafilterPatch.powerAugIdeal g L →ₗ[L] (Fin g → L) where
  toFun f i := MvPowerSeries.coeff (Finsupp.single i 1) f.1
  map_add' f₁ f₂ := funext fun i ↦ map_add (MvPowerSeries.coeff (Finsupp.single i 1)) f₁.1 f₂.1
  map_smul' c f := funext fun i ↦ map_smul (MvPowerSeries.coeff (Finsupp.single i 1)) c f.1

/-- Vanishing of `powerJetMap L g` on products in `(UltrafilterPatch.powerAugIdeal g L)²`. -/
theorem powerJetMap_mul_eq_zero (L : Type*) [CommRing L] (g : ℕ)
    (u v : UltrafilterPatch.powerAugIdeal g L) : powerJetMap L g (u * v) = 0 := by
  ext i
  change MvPowerSeries.coeff (Finsupp.single i 1) (u.1 * v.1) = 0
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases hp1 : p.1 = 0
  · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff,
      (UltrafilterPatch.mem_powerAugIdeal_iff u.1).mp u.2, zero_mul]
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hp1
    have hjpos : 0 < p.1 j := Nat.pos_of_ne_zero hj
    have hp2 : p.2 = 0 := by
      ext k
      change p.2 k = 0
      have hsumj := DFunLike.congr_fun hp j
      have hsumk := DFunLike.congr_fun hp k
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hsumj hsumk
      by_cases hji : i = j
      · subst hji
        simp only [ite_true] at hsumj
        by_cases hjk : i = k
        · subst hjk
          simp only [ite_true] at hsumk
          omega
        · simp only [hjk, ite_false] at hsumk
          omega
      · simp only [hji, ite_false] at hsumj
        omega
    rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff,
      (UltrafilterPatch.mem_powerAugIdeal_iff v.1).mp v.2, mul_zero]
/-- Induced `L`-linear jet map on `(UltrafilterPatch.powerAugIdeal g L).Cotangent`. -/
noncomputable def powerCotangentJet (L : Type*) [CommRing L] (g : ℕ) :
    (UltrafilterPatch.powerAugIdeal g L).Cotangent →ₗ[L] (Fin g → L) :=
  Ideal.Cotangent.lift (powerJetMap L g) (powerJetMap_mul_eq_zero L g)
/-- Bijectivity of `powerCotangentJet L g` onto `Fin g → L`. -/
theorem powerCotangentJet_bijective (L : Type*) [CommRing L] (g : ℕ) :
    Function.Bijective (powerCotangentJet L g) := by
  classical
  let I := UltrafilterPatch.powerAugIdeal g L
  let sec : (Fin g → L) → I.Cotangent := fun v ↦ I.toCotangent
    ⟨∑ i : Fin g, MvPowerSeries.C (v i) * MvPowerSeries.X i,
      Submodule.sum_mem I fun i _ ↦ I.mul_mem_left _ (UltrafilterPatch.var_mem_powerAugIdeal g L i)⟩
  have hright : Function.RightInverse sec (powerCotangentJet L g) := fun v ↦ by
    ext j
    change MvPowerSeries.coeff (Finsupp.single j 1)
      (∑ i : Fin g, MvPowerSeries.C (v i) * MvPowerSeries.X i) = v j
    rw [map_sum, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun heq ↦ by
        have hji := DFunLike.congr_fun heq i
        simp [hij.symm] at hji
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), mul_zero]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz ↦ ?_), hright.surjective⟩
  obtain ⟨⟨f, hf_mem⟩, rfl⟩ := I.toCotangent_surjective z
  have hf0 : MvPowerSeries.coeff 0 f = 0 := by
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff, ← UltrafilterPatch.mem_powerAugIdeal_iff]
  rw [Submodule.mem_bot, Ideal.toCotangent_eq_zero]
  change f ∈ I ^ 2
  have hf1 : ∀ i : Fin g, MvPowerSeries.coeff (Finsupp.single i 1) f = 0 := congrFun hz
  let q : Fin g → MvPowerSeries (Fin g) L := fun k n ↦
    if (n + Finsupp.single k 1).support.min = (k : WithTop (Fin g)) then
      MvPowerSeries.coeff (n + Finsupp.single k 1) f else 0
  have hq_mem (k : Fin g) : q k ∈ I := by
    rw [UltrafilterPatch.mem_powerAugIdeal_iff, ← MvPowerSeries.coeff_zero_eq_constantCoeff]
    change q k 0 = 0
    simp [q, hf1 k]
  have hf_eq : f = ∑ k : Fin g, MvPowerSeries.X k * q k := by
    ext m
    rw [map_sum]
    by_cases hm0 : m = 0
    · subst hm0
      rw [hf0]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      change MvPowerSeries.constantCoeff (MvPowerSeries.X k * q k) = 0
      rw [map_mul, MvPowerSeries.constantCoeff_X, zero_mul]
    · obtain ⟨k₀, hk₀⟩ := Finset.min_of_nonempty (Finsupp.support_nonempty_iff.mpr hm0)
      have hmk₀ : 1 ≤ m k₀ :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_of_min hk₀))
      rw [Finset.sum_eq_single k₀]
      · rw [MvPowerSeries.X_def k₀, MvPowerSeries.coeff_monomial_mul]
        have hle : Finsupp.single k₀ 1 ≤ m := fun j ↦ by
          by_cases hjk : j = k₀
          · simpa [hjk] using hmk₀
          · simp [Ne.symm hjk]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle), one_mul]
        change MvPowerSeries.coeff m f = q k₀ (m - Finsupp.single k₀ 1)
        simp only [q, tsub_add_cancel_of_le hle, hk₀, ite_true]
      · intro k _ hk_ne
        rw [MvPowerSeries.X_def k, MvPowerSeries.coeff_monomial_mul]
        split_ifs with hle
        · rw [one_mul]
          change q k (m - Finsupp.single k 1) = 0
          have hne_coe : (k₀ : WithTop (Fin g)) ≠ (k : WithTop (Fin g)) :=
            fun h ↦ hk_ne (WithTop.coe_inj.mp h).symm
          simp only [q, tsub_add_cancel_of_le hle, hk₀, hne_coe, ite_false]
        · rfl
      · exact fun hk ↦ False.elim (hk (Finset.mem_univ k₀))
  rw [hf_eq, pow_two]
  exact Submodule.sum_mem _ fun k _ ↦
    Ideal.mul_mem_mul (UltrafilterPatch.var_mem_powerAugIdeal g L k) (hq_mem k)
/-- Canonical linear isomorphism `(UltrafilterPatch.powerAugIdeal g L).Cotangent ≃ₗ[L] (Fin g → L)`.
-/
noncomputable def powerJetEquiv (L : Type*) [CommRing L] (g : ℕ) :
    (UltrafilterPatch.powerAugIdeal g L).Cotangent ≃ₗ[L] (Fin g → L) :=
  LinearEquiv.ofBijective (powerCotangentJet L g) (powerCotangentJet_bijective L g)
/-- Action of `powerCotangentJet` on a cotangent class. -/
@[scoped simp] theorem powerCotangentJet_toCotangent (L : Type*) [CommRing L] (g : ℕ)
    (f : UltrafilterPatch.powerAugIdeal g L) :
    powerCotangentJet L g ((UltrafilterPatch.powerAugIdeal g L).toCotangent f) =
      powerJetMap L g f := rfl
/-- Underlying linear evaluation of `powerJetEquiv`. -/
@[scoped simp] theorem powerJetEquiv_apply (L : Type*) [CommRing L] (g : ℕ)
    (z : (UltrafilterPatch.powerAugIdeal g L).Cotangent) :
    powerJetEquiv L g z = powerCotangentJet L g z := rfl
/-- Over any field `L`, `(UltrafilterPatch.powerAugIdeal g L).Cotangent` has `L`-dimension `g`. -/
theorem finrank_powerAugIdeal_cotangent (L : Type*) [Field L] (g : ℕ) :
    FiniteDimensional L (UltrafilterPatch.powerAugIdeal g L).Cotangent ∧
      Module.finrank L (UltrafilterPatch.powerAugIdeal g L).Cotangent = g := by
  let e := powerJetEquiv L g
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_fin_fun]⟩
/-- Univariate `PowerSeries L` over a field `L` has a `1`-dimensional augmentation cotangent. -/
theorem finrank_powerSeries_cotangent (L : Type*) [Field L] :
    FiniteDimensional L (RingHom.ker (PowerSeries.constantCoeff (R := L))).Cotangent ∧
      Module.finrank L (RingHom.ker (PowerSeries.constantCoeff (R := L))).Cotangent = 1 := by
  let m : Ideal (PowerSeries L) := RingHom.ker (PowerSeries.constantCoeff (R := L))
  have hmemX : PowerSeries.X ∈ m := PowerSeries.constantCoeff_X
  let lin : m →ₗ[L] L :=
    { toFun := fun f ↦ PowerSeries.coeff 1 f.1
      map_add' := fun f₁ f₂ ↦ map_add (PowerSeries.coeff 1) f₁.1 f₂.1
      map_smul' := fun c f ↦ map_smul (PowerSeries.coeff 1) c f.1 }
  let jet : m.Cotangent →ₗ[L] L := Ideal.Cotangent.lift lin fun u v ↦ by
    change PowerSeries.coeff 1 (u.1 * v.1) = 0
    rw [PowerSeries.coeff_one_mul, show PowerSeries.constantCoeff u.1 = 0 from u.2,
      show PowerSeries.constantCoeff v.1 = 0 from v.2, mul_zero, mul_zero, add_zero]
  have hbij : Function.Bijective jet := ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz ↦ by
      obtain ⟨⟨f, hf0⟩, rfl⟩ := m.toCotangent_surjective z
      rw [Submodule.mem_bot, Ideal.toCotangent_eq_zero]
      change f ∈ m ^ 2
      rcases PowerSeries.X_dvd_iff.mpr hf0 with ⟨q, hfq⟩
      have hq0 : q ∈ m := by
        change PowerSeries.constantCoeff q = 0
        rwa [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_succ_X_mul, ← hfq]
      rw [hfq, pow_two]
      exact Ideal.mul_mem_mul hmemX hq0),
    fun c ↦ ⟨m.toCotangent ⟨PowerSeries.C c * PowerSeries.X, m.mul_mem_left _ hmemX⟩,
      by change PowerSeries.coeff 1 (PowerSeries.C c * PowerSeries.X) = c
         simp⟩⟩
  let e : m.Cotangent ≃ₗ[L] L := LinearEquiv.ofBijective jet hbij
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_self]⟩

/-- Determinant invertibility for the anti-diagonal rank-`3` pairing matrix over `ℚ`. -/
theorem isUnit_antidiagJ :
    IsUnit (Matrix.of ![![0, 0, (1 : ℚ)], ![0, 1, 0], ![1, 0, 0]]).det := by
  norm_num [Matrix.det_fin_three]
/-- Determinant invertibility for the anti-diagonal rank-`3` Frobenius matrix over `ℚ`. -/
theorem isUnit_antidiagPhi :
    IsUnit (Matrix.of ![![(4 : ℚ), 4, -2], ![0, 2, -2], ![0, 0, 1]]).det := by
  norm_num [Matrix.det_fin_three]
/-- Closed non-diagonal rank-`3` unitary Frobenius producer over `ℚ` with multiplier `4 ∈ ℚˣ`. -/
noncomputable def antidiagThree : PolarizedFrobenius ℚ 3 where
  pairing := Matrix.nonsingInvUnit (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]])
    isUnit_antidiagJ
  operator := Matrix.nonsingInvUnit (Matrix.of ![![4, 4, -2], ![0, 2, -2], ![0, 0, 1]])
    isUnit_antidiagPhi
  multiplier := Units.mk0 4 (OfNat.ofNat_ne_zero 4)

/-- Companion ground theorem certifying unitary polarization and entries for `antidiagThree`. -/
theorem isUnitaryPolarized_antidiagThree : antidiagThree.pairing.val 0 2 = 1 ∧
    antidiagThree.operator.val 0 1 = 4 ∧ (antidiagThree.multiplier : ℚ) = 4 ∧ IsUnitaryPolarized
    antidiagThree := by
  refine ⟨rfl, rfl, rfl, mat3_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl, Matrix.ext ?_⟩
  dsimp only [antidiagThree, Matrix.nonsingInvUnit, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Units.val_mk0]
  simp only [Fin.sum_univ_three]
  exact fin3_all (fin3_all (by norm_num) (by norm_num) (by norm_num))
    (fin3_all (by norm_num) (by norm_num) (by norm_num))
    (fin3_all (by norm_num) (by norm_num) (by norm_num))

/-- Determinant invertibility for the swapped-plane rank-`3` pairing matrix over `ℚ`. -/
theorem isUnit_swappedJ :
    IsUnit (Matrix.of ![![0, (1 : ℚ), 0], ![1, 0, 0], ![0, 0, 1]]).det := by
  norm_num [Matrix.det_fin_three]
/-- Determinant invertibility for the swapped-plane rank-`3` Frobenius matrix over `ℚ`. -/
theorem isUnit_swappedPhi :
    IsUnit (Matrix.of ![![(9 : ℚ), -2, 6], ![0, 1, 0], ![0, -2, 3]]).det := by
  norm_num [Matrix.det_fin_three]
/-- Second non-diagonal rank-`3` unitary Frobenius producer over `ℚ` with multiplier `9`. -/
noncomputable def swappedThree : PolarizedFrobenius ℚ 3 where
  pairing := Matrix.nonsingInvUnit (Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]) isUnit_swappedJ
  operator := Matrix.nonsingInvUnit (Matrix.of ![![9, -2, 6], ![0, 1, 0], ![0, -2, 3]])
    isUnit_swappedPhi
  multiplier := Units.mk0 9 (OfNat.ofNat_ne_zero 9)

/-- Certifies `swappedThree` is unitary polarized and fieldwise distinct from `antidiagThree`. -/
theorem isUnitaryPolarized_swappedThree : swappedThree.pairing ≠ antidiagThree.pairing ∧
    swappedThree.operator ≠ antidiagThree.operator ∧ swappedThree.multiplier ≠
    antidiagThree.multiplier ∧ IsUnitaryPolarized swappedThree := by
  refine ⟨fun hp ↦ ?_, fun ho ↦ ?_, fun hm ↦ ?_, mat3_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  · norm_num [swappedThree, antidiagThree, Matrix.nonsingInvUnit] at hp
    exact absurd (congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) ℚ ↦ M.val 0 1) hp)
      (by norm_num [swappedThree, antidiagThree, Matrix.nonsingInvUnit])
  · exact absurd (congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) ℚ ↦ M.val 0 0) ho)
      (by norm_num [swappedThree, antidiagThree, Matrix.nonsingInvUnit])
  · exact absurd (congrArg (fun u : ℚˣ ↦ (u : ℚ)) hm) (by norm_num [swappedThree, antidiagThree])
  · apply Matrix.ext
    dsimp only [swappedThree, Matrix.nonsingInvUnit, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Units.val_mk0]
    simp only [Fin.sum_univ_three]
    exact fin3_all (fin3_all (by norm_num) (by norm_num) (by norm_num))
      (fin3_all (by norm_num) (by norm_num) (by norm_num))
      (fin3_all (by norm_num) (by norm_num) (by norm_num))

/-- Determinant invertibility for the rank-`2` Pythagorean pairing matrix over `ℚ`. -/
theorem isUnit_pythagJ : IsUnit (Matrix.of ![![(1 : ℚ), 2], ![2, 5]]).det := by
  norm_num [Matrix.det_fin_two]
/-- Determinant invertibility for the rank-`2` Pythagorean Frobenius matrix over `ℚ`. -/
theorem isUnit_pythagPhi : IsUnit (Matrix.of ![![(11 : ℚ), -4], ![20, -5]]).det := by
  norm_num [Matrix.det_fin_two]
/-- Closed non-diagonal rank-`2` Pythagorean unitary Frobenius producer over `ℚ`. -/
noncomputable def pythagoreanTwo : PolarizedFrobenius ℚ 2 where
  pairing := Matrix.nonsingInvUnit (Matrix.of ![![1, 2], ![2, 5]]) isUnit_pythagJ
  operator := Matrix.nonsingInvUnit (Matrix.of ![![11, -4], ![20, -5]]) isUnit_pythagPhi
  multiplier := Units.mk0 25 (OfNat.ofNat_ne_zero 25)

/-- Companion ground theorem certifying unitary polarization and entries for `pythagoreanTwo`. -/
theorem isUnitaryPolarized_pythagoreanTwo : pythagoreanTwo.pairing.val 0 1 = 2 ∧
    pythagoreanTwo.operator.val 1 0 = 20 ∧ (pythagoreanTwo.multiplier : ℚ) = 25 ∧
    IsUnitaryPolarized pythagoreanTwo := by
  refine ⟨rfl, rfl, rfl, mat2_eq rfl rfl rfl rfl, Matrix.ext ?_⟩
  dsimp only [pythagoreanTwo, Matrix.nonsingInvUnit, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Units.val_mk0]
  simp only [Fin.sum_univ_two]
  exact Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Closed `3`-parameter patched quotient producer onto `ℚ × ℚ ≃ₐ[ℚ] (Fin 2 → ℚ)`. -/
noncomputable def rankThreePatch : PatchedQuotient ℚ (MvPolynomial (Fin 3) ℚ) (ℚ × ℚ) (Fin 2 → ℚ) 3
    where
  patchVars := ![MvPolynomial.X 0 ^ 2 - 1, MvPolynomial.X 1 - MvPolynomial.C 2,
      MvPolynomial.X 2 - MvPolynomial.C 3]
  quotientHom := (MvPolynomial.aeval ![1, 2, 3]).prod (MvPolynomial.aeval ![-1, 2, 3])
  heckeEquiv :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun v ↦ (v 0, v 1), left_inv := fun ⟨_, _⟩ ↦ rfl,
      right_inv := fun _ ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩),
      map_mul' := fun _ _ ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩),
      map_add' := fun _ _ ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩),
      commutes' := fun _ ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩) }
  automorphicPoint := Pi.evalAlgHom ℚ (fun _ : Fin 2 ↦ ℚ) 0

/-- Certifies exactness, Krull dimension `3`, and point evaluations for `rankThreePatch`. -/
theorem isExactPatch_rankThree : ringKrullDim (MvPolynomial (Fin 3) ℚ) = 3 ∧ patchedBasePoint
    rankThreePatch (5, 7) = 5 ∧ patchedLiftedPoint rankThreePatch (MvPolynomial.X 0 +
    MvPolynomial.X 1) = 3 ∧ IsExactPatch rankThreePatch := by
  refine ⟨?_, rfl, by norm_num [patchedLiftedPoint_apply, rankThreePatch], ?_,
    le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  · rintro ⟨a, b⟩
    refine ⟨MvPolynomial.C ((a + b) / 2) + MvPolynomial.C ((a - b) / 2) * MvPolynomial.X 0,
      Prod.ext ?_ ?_⟩
    · simp [rankThreePatch]
      ring
    · simp [rankThreePatch]
      ring
  · rintro f ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    fin_cases i
    · exact Prod.ext (by norm_num [rankThreePatch]) (by norm_num [rankThreePatch])
    · exact Prod.ext (by norm_num [rankThreePatch]) (by norm_num [rankThreePatch])
    · exact Prod.ext (by norm_num [rankThreePatch]) (by norm_num [rankThreePatch])
  · let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span (Set.range rankThreePatch.patchVars)
    have hy0 : MvPolynomial.X (0 : Fin 3) ^ 2 - 1 ∈ I := Ideal.subset_span ⟨0, rfl⟩
    have hy1 : MvPolynomial.X (1 : Fin 3) - MvPolynomial.C 2 ∈ I := Ideal.subset_span ⟨1, rfl⟩
    have hy2 : MvPolynomial.X (2 : Fin 3) - MvPolynomial.C 3 ∈ I := Ideal.subset_span ⟨2, rfl⟩
    let qHom := rankThreePatch.quotientHom
    let rep (p : ℚ × ℚ) : MvPolynomial (Fin 3) ℚ :=
      MvPolynomial.C p.1 * MvPolynomial.C (1 / 2) * (1 + MvPolynomial.X 0) +
        MvPolynomial.C p.2 * MvPolynomial.C (1 / 2) * (1 - MvPolynomial.X 0)
    have hhalf : MvPolynomial.C (1 / 2 : ℚ) + MvPolynomial.C (1 / 2 : ℚ) =
        (1 : MvPolynomial (Fin 3) ℚ) := by
      rw [← map_add, ← MvPolynomial.C_1]
      norm_num
    have hmod : ∀ f : MvPolynomial (Fin 3) ℚ, f - rep (qHom f) ∈ I := fun f ↦ by
      refine MvPolynomial.induction_on (motive := fun f ↦ f - rep (qHom f) ∈ I) f
        (fun a ↦ ?_) (fun g h hg hh ↦ ?_) (fun g i hg ↦ ?_)
      · have hqa : qHom (MvPolynomial.C a) = (a, a) :=
          Prod.ext (by simp [qHom, rankThreePatch]) (by simp [qHom, rankThreePatch])
        have hrepC : rep (a, a) = MvPolynomial.C a := by
          dsimp only [rep]
          have hring : MvPolynomial.C a * MvPolynomial.C (1 / 2) *
              (1 + MvPolynomial.X (0 : Fin 3)) +
              MvPolynomial.C a * MvPolynomial.C (1 / 2) * (1 - MvPolynomial.X 0) =
              MvPolynomial.C a * (MvPolynomial.C (1 / 2) + MvPolynomial.C (1 / 2)) := by ring
          rw [hring, hhalf, mul_one]
        rw [hqa, hrepC, sub_self]
        exact I.zero_mem
      · have hadd : (g + h) - rep (qHom (g + h)) = (g - rep (qHom g)) + (h - rep (qHom h)) := by
          simp only [rep, map_add, Prod.fst_add, Prod.snd_add]
          ring
        exact hadd ▸ I.add_mem hg hh
      · have hdiag (v : ℚ) : rep (qHom g * (v, v)) = rep (qHom g) * MvPolynomial.C v := by
          simp only [rep, Prod.fst_mul, Prod.snd_mul, map_mul]
          ring
        have hstep : rep (qHom g) * MvPolynomial.X i - rep (qHom (g * MvPolynomial.X i)) ∈ I := by
          rw [map_mul]
          fin_cases i
          · simp only [Fin.zero_eta]
            have hx : qHom (MvPolynomial.X 0) = (1, -1) :=
              Prod.ext (by simp [qHom, rankThreePatch]) (by simp [qHom, rankThreePatch])
            have hid : rep (qHom g) * MvPolynomial.X 0 - rep (qHom g * (1, -1)) =
                (MvPolynomial.C (qHom g).1 * MvPolynomial.C (1 / 2) -
                  MvPolynomial.C (qHom g).2 * MvPolynomial.C (1 / 2)) *
                  (MvPolynomial.X 0 ^ 2 - 1) := by
              simp only [rep, Prod.fst_mul, Prod.snd_mul, mul_one, mul_neg, map_neg]
              ring
            exact hx ▸ hid ▸ I.mul_mem_left _ hy0
          · simp only [Fin.mk_one]
            have hx : qHom (MvPolynomial.X 1) = (2, 2) :=
              Prod.ext (by simp [qHom, rankThreePatch]) (by simp [qHom, rankThreePatch])
            rw [hx, hdiag 2, ← mul_sub]
            exact I.mul_mem_left _ hy1
          · simp only [Fin.reduceFinMk]
            have hx : qHom (MvPolynomial.X 2) = (3, 3) :=
              Prod.ext (by simp [qHom, rankThreePatch]) (by simp [qHom, rankThreePatch])
            rw [hx, hdiag 3, ← mul_sub]
            exact I.mul_mem_left _ hy2
        have hdecomp : g * MvPolynomial.X i - rep (qHom (g * MvPolynomial.X i)) =
            (g - rep (qHom g)) * MvPolynomial.X i +
              (rep (qHom g) * MvPolynomial.X i - rep (qHom (g * MvPolynomial.X i))) := by ring
        exact hdecomp ▸ I.add_mem (I.mul_mem_right _ hg) hstep
    intro f hf
    have hqf : qHom f = 0 := hf
    have hrep0 : rep 0 = 0 := by simp [rep]
    have hm := hmod f
    rwa [hqf, hrep0, sub_zero] at hm

/-- Closed `2`-parameter patched quotient producer specializing `ℚ[X₀, X₁]` at `(3, 2)`. -/
noncomputable def rankTwoPatch : PatchedQuotient ℚ (MvPolynomial (Fin 2) ℚ) ℚ ℚ 2 where
  patchVars := ![MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 7,
      MvPolynomial.X 1 - MvPolynomial.C 2]
  quotientHom := MvPolynomial.aeval ![3, 2]
  heckeEquiv := AlgEquiv.refl
  automorphicPoint := AlgHom.id ℚ ℚ

/-- Certifies exactness, Krull dimension `2`, and point evaluations for `rankTwoPatch`. -/
theorem isExactPatch_rankTwo : ringKrullDim (MvPolynomial (Fin 2) ℚ) = 2 ∧ patchedBasePoint
    rankTwoPatch 11 = 11 ∧ patchedLiftedPoint rankTwoPatch (MvPolynomial.X 0 + MvPolynomial.X 1) =
    5 ∧ IsExactPatch rankTwoPatch := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span (Set.range rankTwoPatch.patchVars)
  refine ⟨by simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite], rfl,
    by norm_num [patchedLiftedPoint_apply, rankTwoPatch],
    fun a ↦ ⟨MvPolynomial.C a, by simp [rankTwoPatch]⟩, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · rintro f ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    fin_cases i
    · norm_num [rankTwoPatch]
    · norm_num [rankTwoPatch]
  · have hy0 : MvPolynomial.X (0 : Fin 2) + MvPolynomial.C 2 * MvPolynomial.X 1 -
        MvPolynomial.C 7 ∈ I := Ideal.subset_span ⟨0, rfl⟩
    have hy1 : MvPolynomial.X (1 : Fin 2) - MvPolynomial.C 2 ∈ I := Ideal.subset_span ⟨1, rfl⟩
    have hx0 : MvPolynomial.X (0 : Fin 2) - MvPolynomial.C 3 ∈ I := by
      have hlin : MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (3 : ℚ) =
          (MvPolynomial.X 0 + MvPolynomial.C (2 : ℚ) * MvPolynomial.X 1 - MvPolynomial.C (7 : ℚ)) -
            MvPolynomial.C (2 : ℚ) * (MvPolynomial.X 1 - MvPolynomial.C (2 : ℚ)) := by
        simp only [map_ofNat]
        ring
      exact hlin ▸ I.sub_mem hy0 (I.mul_mem_left _ hy1)
    let qHom := rankTwoPatch.quotientHom
    have hmod : ∀ f : MvPolynomial (Fin 2) ℚ, f - MvPolynomial.C (qHom f) ∈ I := fun f ↦ by
      refine MvPolynomial.induction_on (motive := fun f ↦ f - MvPolynomial.C (qHom f) ∈ I) f
        (fun a ↦ by simp [qHom, rankTwoPatch]) (fun g h hg hh ↦ ?_) (fun g i hg ↦ ?_)
      · have hadd : (g + h) - MvPolynomial.C (qHom (g + h)) =
            (g - MvPolynomial.C (qHom g)) + (h - MvPolynomial.C (qHom h)) := by
          rw [map_add, map_add]
          ring
        exact hadd ▸ I.add_mem hg hh
      · have hstep : MvPolynomial.C (qHom g) *
            (MvPolynomial.X i - MvPolynomial.C (qHom (MvPolynomial.X i))) ∈ I := by
          fin_cases i
          · simp only [Fin.zero_eta]
            exact (show qHom (MvPolynomial.X 0) = 3 by simp [qHom, rankTwoPatch]) ▸
              I.mul_mem_left _ hx0
          · simp only [Fin.mk_one]
            exact (show qHom (MvPolynomial.X 1) = 2 by simp [qHom, rankTwoPatch]) ▸
              I.mul_mem_left _ hy1
        have hdec : g * MvPolynomial.X i - MvPolynomial.C (qHom (g * MvPolynomial.X i)) =
            (g - MvPolynomial.C (qHom g)) * MvPolynomial.X i + MvPolynomial.C (qHom g) *
              (MvPolynomial.X i - MvPolynomial.C (qHom (MvPolynomial.X i))) := by
          rw [map_mul, map_mul]
          ring
        exact hdec ▸ I.add_mem (I.mul_mem_right _ hg) hstep
    intro f hf
    have hqf : qHom f = 0 := hf
    have hm := hmod f
    rwa [hqf, map_zero, sub_zero] at hm

/-- Sharpness 1: non-reduced `DualNumber ℚ` has `1`-dimensional cotangent and is not étale. -/
theorem sharpness_nonreduced_dualNumber : ¬ IsReduced (DualNumber ℚ) ∧ FiniteDimensional ℚ
    (RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom).Cotangent ∧ Module.finrank ℚ (RingHom.ker
    (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom).Cotangent = 1 ∧ ¬ Algebra.FormallyEtale ℚ (DualNumber
    ℚ) := by
  have hnotRed : ¬ IsReduced (DualNumber ℚ) := fun _ ↦ one_ne_zero (congrArg TrivSqZeroExt.snd
      (IsNilpotent.eq_zero ⟨2, DualNumber.eps_pow_two (R := ℚ)⟩))
  let x : DualNumber ℚ →ₐ[ℚ] ℚ := TrivSqZeroExt.fstHom ℚ ℚ ℚ
  let p : Ideal (DualNumber ℚ) := RingHom.ker x.toRingHom
  let sndLin : p →ₗ[ℚ] ℚ :=
    { toFun := fun u ↦ u.1.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let cotIsoMap : p.Cotangent →ₗ[ℚ] ℚ := Ideal.Cotangent.lift sndLin fun u v ↦ by
    change (u.1 * v.1).snd = 0
    rw [TrivSqZeroExt.snd_mul, show u.1.fst = 0 from u.2, show v.1.fst = 0 from v.2,
      zero_smul, MulOpposite.op_zero, zero_smul, add_zero]
  have hbij : Function.Bijective cotIsoMap := ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz ↦ by
      obtain ⟨⟨u, hu0⟩, rfl⟩ := p.toCotangent_surjective z
      rw [Submodule.mem_bot, Ideal.toCotangent_eq_zero]
      change u ∈ p ^ 2
      have hu : u = 0 := TrivSqZeroExt.ext (show u.fst = (0 : DualNumber ℚ).fst from hu0)
        (show u.snd = (0 : DualNumber ℚ).snd from hz)
      rw [hu]
      exact Ideal.zero_mem _), fun c ↦ ⟨p.toCotangent ⟨TrivSqZeroExt.inr c, rfl⟩, rfl⟩⟩
  let e : p.Cotangent ≃ₗ[ℚ] ℚ := LinearEquiv.ofBijective cotIsoMap hbij
  have hdim1 : Module.finrank ℚ p.Cotangent = 1 := by rw [e.finrank_eq, Module.finrank_self]
  refine ⟨hnotRed, Module.Finite.equiv e.symm, hdim1, fun _ ↦ ?_⟩
  have _ : Subsingleton p.Cotangent := (ker_idempotent_of_unramified x).2
  have hdim0 : Module.finrank ℚ p.Cotangent = 0 := Module.finrank_zero_of_subsingleton
  omega
/-- Sharpness 2: unpolarized `M₃(ℚ)` has dimension `9` vs `3`-dimensional `polarizedPlus`. -/
theorem sharpness_unpolarized_glThree : FiniteDimensional ℚ (Matrix (Fin 3) (Fin 3) ℚ) ∧
    Module.finrank ℚ (polarizedPlus ℚ antidiagThree.pairing) = 3 ∧ Module.finrank ℚ (polarizedMinus
    ℚ antidiagThree.pairing) = 6 ∧ Module.finrank ℚ (Matrix (Fin 3) (Fin 3) ℚ) = 9 := by
  have h36 := finrank_polarizedPlus_three ℚ antidiagThree.pairing
    isUnitaryPolarized_antidiagThree.2.2.2.1
  have h9 : Module.finrank ℚ (Matrix (Fin 3) (Fin 3) ℚ) = 9 := by norm_num [Module.finrank_matrix]
  exact ⟨inferInstance, h36.2.1, h36.2.2, h9⟩
/-- Sharpness 3: `3`-dimensional `polarizedSelmer` obstructs formal étaleness of `R`. -/
theorem sharpness_positive_selmer_obstructs :
    FiniteDimensional ℚ (polarizedSelmer
      (1 : Multiplicative ℕ →* Module.End ℚ (polarizedPlus ℚ antidiagThree.pairing))
      (fun _ : Fin 2 ↦ (1 : Multiplicative ℕ →* Multiplicative ℕ)) (fun _ ↦ ⊥)) ∧
    Module.finrank ℚ (polarizedSelmer
      (1 : Multiplicative ℕ →* Module.End ℚ (polarizedPlus ℚ antidiagThree.pairing))
      (fun _ : Fin 2 ↦ (1 : Multiplicative ℕ →* Multiplicative ℕ)) (fun _ ↦ ⊥)) = 3 ∧
    (∀ (R : Type) [CommRing R] [Algebra ℚ R] (x : R →ₐ[ℚ] ℚ),
      Nonempty (Module.Dual ℚ (RingHom.ker x.toRingHom).Cotangent ≃ₗ[ℚ] polarizedSelmer
        (1 : Multiplicative ℕ →* Module.End ℚ (polarizedPlus ℚ antidiagThree.pairing))
        (fun _ : Fin 2 ↦ (1 : Multiplicative ℕ →* Multiplicative ℕ)) (fun _ ↦ ⊥)) →
      ¬ Algebra.FormallyEtale ℚ R) := by
  have hW3 := finrank_polarizedPlus_three ℚ antidiagThree.pairing
    isUnitaryPolarized_antidiagThree.2.2.2.1
  have _ : FiniteDimensional ℚ (polarizedPlus ℚ antidiagThree.pairing) := hW3.1
  obtain ⟨eAll⟩ := nonempty_trivialSelmerEquiv ℚ (polarizedPlus ℚ antidiagThree.pairing) (Fin 2)
  let S3 := polarizedSelmer
    (1 : Multiplicative ℕ →* Module.End ℚ (polarizedPlus ℚ antidiagThree.pairing))
    (fun _ : Fin 2 ↦ (1 : Multiplicative ℕ →* Multiplicative ℕ)) (fun _ ↦ ⊥)
  have hdimSel : Module.finrank ℚ S3 = 3 := by rw [← eAll.finrank_eq, hW3.2.1]
  refine ⟨Module.Finite.equiv eAll, hdimSel, fun R _ _ x ⟨eDual⟩ _ ↦ ?_⟩
  have _ : Subsingleton (RingHom.ker x.toRingHom).Cotangent := (ker_idempotent_of_unramified x).2
  have _ : Subsingleton (Module.Dual ℚ (RingHom.ker x.toRingHom).Cotangent) :=
    ⟨fun φ₁ φ₂ ↦ LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  have _ : Subsingleton S3 := eDual.symm.injective.subsingleton
  have hdim0 : Module.finrank ℚ S3 = 0 := Module.finrank_zero_of_subsingleton
  omega
/-- Sharpness 4: killing `2 < 3` parameters leaves Krull dimension `1` and non-finiteness. -/
theorem sharpness_underdetermined_patch :
    ringKrullDim (MvPolynomial (Fin 3) ℚ ⧸ (Ideal.span
      {MvPolynomial.X (1 : Fin 3) - MvPolynomial.C (2 : ℚ),
        MvPolynomial.X 2 - MvPolynomial.C 3} : Ideal (MvPolynomial (Fin 3) ℚ))) = 1 ∧
    ¬ Module.Finite ℚ (MvPolynomial (Fin 3) ℚ ⧸ (Ideal.span
      {MvPolynomial.X (1 : Fin 3) - MvPolynomial.C (2 : ℚ),
        MvPolynomial.X 2 - MvPolynomial.C 3} : Ideal (MvPolynomial (Fin 3) ℚ))) := by
  let J : Ideal (MvPolynomial (Fin 3) ℚ) :=
    Ideal.span {MvPolynomial.X (1 : Fin 3) - MvPolynomial.C 2, MvPolynomial.X 2 - MvPolynomial.C 3}
  let toPoly : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.C 2, Polynomial.C 3]
  have hJ_le : J ≤ RingHom.ker toPoly.toRingHom := Ideal.span_le.mpr fun f hf ↦ by
    rcases Set.mem_insert_iff.mp hf with rfl | h2
    · simp [RingHom.mem_ker, toPoly]
    · simp [Set.mem_singleton_iff.mp h2, RingHom.mem_ker, toPoly]
  let desc : (MvPolynomial (Fin 3) ℚ ⧸ J) →ₐ[ℚ] Polynomial ℚ :=
    Ideal.Quotient.liftₐ J toPoly (fun _ hf ↦ hJ_le hf)
  let evalX0 : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 3))
  let liftPoly : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ ⧸ J :=
    (Ideal.Quotient.mkₐ ℚ J).comp evalX0
  have hleft_hom : desc.comp liftPoly = AlgHom.id ℚ (Polynomial ℚ) := Polynomial.algHom_ext <| by
    change desc (Ideal.Quotient.mk J (evalX0 Polynomial.X)) = Polynomial.X
    rw [Polynomial.aeval_X]
    exact MvPolynomial.aeval_X _ 0
  have hright_hom : liftPoly.comp desc = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ ⧸ J) := by
    apply Ideal.Quotient.algHom_ext ℚ
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change Ideal.Quotient.mk J (evalX0 (toPoly (MvPolynomial.X i))) =
      Ideal.Quotient.mk J (MvPolynomial.X i)
    fin_cases i
    · simp [Fin.zero_eta, toPoly, evalX0]
    · symm
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      simpa [Fin.mk_one, toPoly, evalX0] using Ideal.subset_span (Set.mem_insert _ _)
    · symm
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      simpa [Fin.reduceFinMk, toPoly, evalX0] using
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let e : (MvPolynomial (Fin 3) ℚ ⧸ J) ≃ₐ[ℚ] Polynomial ℚ := AlgEquiv.ofBijective desc
    ⟨(show Function.LeftInverse liftPoly desc from AlgHom.congr_fun hright_hom).injective,
      (show Function.RightInverse liftPoly desc from AlgHom.congr_fun hleft_hom).surjective⟩
  have hdim1 : ringKrullDim (MvPolynomial (Fin 3) ℚ ⧸ J) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add]
  refine ⟨hdim1, fun _ ↦ ?_⟩
  have _ : IsArtinianRing (MvPolynomial (Fin 3) ℚ ⧸ J) := IsArtinianRing.of_finite ℚ _
  have hle0 : ringKrullDim (MvPolynomial (Fin 3) ℚ ⧸ J) ≤ (0 : ℕ) :=
    Ring.krullDimLE_iff.mp inferInstance
  rw [hdim1] at hle0
  norm_num at hle0

/-- Cross-module Taylor–Wiles–Thorne synthesis: patched `S_∞`-module support injection, exact
cotangent dimension `q` on `UltrafilterPatch.powerAugIdeal`, and adjoint Selmer vanishing. -/
theorem patchedSupport_and_selmer_synthesis {L Rinf R T G W S : Type*} [Field L] [CharZero L]
    [CommRing Rinf] [CommRing R] [Algebra L R] [CommRing T] [Algebra L T] [Module.Finite L T]
    [IsReduced T] [Monoid G] [AddCommGroup W] [Module L W] {q r : ℕ} (hr : 1 ≤ r)
    (ι : MvPowerSeries (Fin q) L →+* Rinf)
    (ρ : Rinf →+* Module.End (MvPowerSeries (Fin q) L) (Fin r → MvPowerSeries (Fin q) L))
    (hfac : ∀ (s : MvPowerSeries (Fin q) L) (m : Fin r → MvPowerSeries (Fin q) L),
      ρ (ι s) m = s • m)
    (α : G →* Module.End L W) {Gv : S → Type*} [∀ v, Monoid (Gv v)] (res : ∀ v, Gv v →* G)
    (locCond : ∀ v, Submodule L (adjointCocycles (α.comp (res v)) ⧸
      adjointCoboundaries (α.comp (res v)))) (eRT : R ≃ₐ[L] T) (x : R →ₐ[L] L)
    (eSel : Module.Dual L (RingHom.ker x.toRingHom).Cotangent ≃ₗ[L] polarizedSelmer α res locCond) :
    Function.Injective ((Ideal.Quotient.mk (RingHom.ker ρ)).comp ι) ∧
      Module.finrank L (UltrafilterPatch.powerAugIdeal q L).Cotangent = q ∧
      polarizedSelmer α res locCond = ⊥ ∧ Module.finrank L (polarizedSelmer α res locCond) = 0 := by
  have hSel := selmer_eq_bot_of_heckeEquiv α res locCond eRT x eSel
  exact ⟨UltrafilterPatch.injective_quotient_factor hr ι ρ hfac,
    (finrank_powerAugIdeal_cotangent L q).2, hSel.1, hSel.2.2.2⟩

/-- Closed ground synthesis uniting mod-`9` patching with rank-`3` unitary smoothness. -/
theorem ground_mod9_and_unitaryThree_synthesis :
    UltrafilterPatch.IsCommutingPatch UltrafilterPatch.patchedMod9 ∧
      UltrafilterPatch.IsAdmissibleDiamond (UltrafilterPatch.ultraSelect
        UltrafilterPatch.cofiniteUltra (UltrafilterPatch.spikeDiamondSeq 0)) ∧
      IsUnitaryPolarized antidiagThree ∧ IsExactPatch rankThreePatch := by
  have hspike := (UltrafilterPatch.sharpness_principal_ultrafilter_transient 0
    UltrafilterPatch.isNonprincipal_cofiniteUltra).1
  exact ⟨UltrafilterPatch.isCommutingPatch_mod9,
    hspike.symm ▸ UltrafilterPatch.isAdmissibleDiamond_mod9,
    isUnitaryPolarized_antidiagThree.2.2.2, isExactPatch_rankThree.2.2.2⟩

end NumberTheory.GaloisDeformation.GenericSmoothRt3
