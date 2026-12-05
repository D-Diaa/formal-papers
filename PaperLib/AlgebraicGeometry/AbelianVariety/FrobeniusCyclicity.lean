module

public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTateConsequences
public import PaperLib.AlgebraicGeometry.AbelianVariety.MazurConsequences
public import PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Frobenius Cyclicity of Abelian Varieties and Integral Lattice Endomorphisms

Under standard Lean axioms, algebraic theory of cyclicity for rational point groups of abelian
varieties and cokernels
`M ⧸ LinearMap.range (1 - F)` of endomorphisms `F` of finite free `ℤ`-lattices:
1. **Radical quotients** (`Nat.radicalQuot`, `Int.radicalQuot`) on
   `UniqueFactorizationMonoid.radical` with prime-divisibility characterizations.
2. **Lattice cokernel cardinality and base-change divisibility**: `det (1 - F) = F.charpoly.eval 1`,
   exact cokernel cardinality `(F.charpoly.eval 1).natAbs`, and divisibility along `m ∣ n`.
3. **Giangreco–Maidana cyclicity criterion**: `Polynomial.IsLatticeLCyclic`,
   `Polynomial.IsLatticeCyclic`, arithmetic gcd characterizations, and concrete witnesses.
4. **Abelian-variety cyclicity**: `AbelianVariety.IsCyclic`, `IsLCyclic`, `IsIsogenyClassCyclic`,
   `IsIsogenyClassLCyclic`, local-to-global, isomorphism invariance, base-change, and witnesses.

## Main declarations

- Radical quotients (`Nat`, `Int`): `Nat.radicalQuot`, `Nat.radicalQuot_mul_radical`,
  `Nat.prime_dvd_radicalQuot_iff`, `Int.radicalQuot`, `Int.radicalQuot_mul_radical`,
  `Int.prime_dvd_radicalQuot_iff`, `Int.prime_dvd_gcd_radicalQuot_iff`.
- Lattice cokernels & base-change divisibility: `det_one_sub_eq_charpoly_eval_one`,
  `finite_quotient_range_one_sub`, `natCard_quotient_range_one_sub_eq`,
  `frobeniusBaseChangePoly_eval_one_dvd`, `frobeniusBaseChangePoly_eval_one_dvd_of_dvd`.
- Giangreco–Maidana cyclicity criteria (`Polynomial`): `Polynomial.IsLatticeLCyclic`,
  `Polynomial.IsLatticeCyclic`, `Polynomial.isLatticeCyclic_iff_forall_prime_isLatticeLCyclic`,
  `Polynomial.isLatticeLCyclic_iff_not_sq_dvd_and_dvd_derivative`,
  `Polynomial.isLatticeLCyclic_iff_not_dvd_gcd_radicalQuot_derivative`,
  `Polynomial.isLatticeCyclic_iff_gcd_eq_one`, `Polynomial.isLatticeCyclic_X_sq_add_two`,
  `Polynomial.not_isLatticeLCyclic_two_X_sq_sub_two_X_add_five`,
  `Polynomial.isLatticeLCyclic_two_X_sq_sub_three_X_add_six`.
- Scheme-theoretic abelian-variety cyclicity (`TauCeti.AlgebraicGeometry.AbelianVariety`):
  `IsCyclic`, `IsLCyclic`, `IsIsogenyClassCyclic`, `IsIsogenyClassLCyclic`,
  `isCyclic_iff_forall_prime_isLCyclic`,
  `isIsogenyClassCyclic_iff_forall_prime_isIsogenyClassLCyclic`, `IsCyclic.of_baseChange`,
  `IsLCyclic.of_baseChange`, `isCyclic_of_dim_eq_zero`, `isCyclic_trivial`,
  `exists_f2_elliptic_isCyclic_and_prod_not_isLCyclic_three`.
-/

public section


open PaperLib
/-! ### Part 1: Radical quotients on `ℕ` and `ℤ` -/

namespace Nat
/-- The radical quotient `n / radical n` of a natural number `n`. -/
noncomputable def radicalQuot (n : ℕ) : ℕ := n / UniqueFactorizationMonoid.radical n

/-- Definitional unfolding of `Nat.radicalQuot`. -/
theorem radicalQuot_def (n : ℕ) : n.radicalQuot = n / UniqueFactorizationMonoid.radical n := by
  rw [radicalQuot]

/-- The radical quotient of `0` is `0`. -/
@[simp, grind =]
theorem radicalQuot_zero : (0 : ℕ).radicalQuot = 0 := by rw [radicalQuot_def, Nat.zero_div]

/-- The radical quotient of `1` is `1`. -/
@[simp, grind =]
theorem radicalQuot_one : (1 : ℕ).radicalQuot = 1 := by
  rw [radicalQuot_def, Nat.radical_eq_one_iff.mpr le_rfl, Nat.div_one]

/-- Multiplying `n.radicalQuot` by `UniqueFactorizationMonoid.radical n` recovers `n`. -/
@[simp]
theorem radicalQuot_mul_radical (n : ℕ) :
    n.radicalQuot * UniqueFactorizationMonoid.radical n = n := by
  rw [radicalQuot_def]; exact Nat.div_mul_cancel UniqueFactorizationMonoid.radical_dvd_self

/-- The radical quotient of `n` divides `n`. -/
theorem radicalQuot_dvd_self (n : ℕ) : n.radicalQuot ∣ n :=
  ⟨UniqueFactorizationMonoid.radical n, (radicalQuot_mul_radical n).symm⟩

/-- A prime `p : ℕ` divides `n.radicalQuot` if and only if `p ^ 2 ∣ n` (including `n = 0`). -/
theorem prime_dvd_radicalQuot_iff {p n : ℕ} (hp : p.Prime) : p ∣ n.radicalQuot ↔ p ^ 2 ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hrad : UniqueFactorizationMonoid.radical n = ∏ q ∈ n.primeFactors, q :=
    Nat.radical_eq_prod_primeFactors
  constructor
  · intro hpq
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpq (radicalQuot_dvd_self n), hn0⟩
    have hmul := mul_dvd_mul hpq (hrad ▸ Finset.dvd_prod_of_mem (fun q ↦ q) hmem)
    rwa [← sq, radicalQuot_mul_radical] at hmul
  · intro hp2
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by decide)) hp2, hn0⟩
    let R' : ℕ := ∏ q ∈ n.primeFactors.erase p, q
    have hsplit : UniqueFactorizationMonoid.radical n = p * R' := by
      rw [hrad, ← Finset.mul_prod_erase _ _ hmem]
    have hnot : ¬ p ∣ R' :=
      Finset.prod_induction id (fun x ↦ ¬ p ∣ x) (fun _ _ ha hb h ↦ (hp.dvd_mul.mp h).elim ha hb)
        hp.not_dvd_one fun q hq hpq ↦ Finset.ne_of_mem_erase hq
          ((Nat.prime_dvd_prime_iff_eq hp
            (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)).1).mp hpq).symm
    have hmul : p * p ∣ p * (n.radicalQuot * R') := by
      rw [← mul_assoc, mul_comm p n.radicalQuot, mul_assoc, ← hsplit, radicalQuot_mul_radical, ← sq]
      exact hp2
    exact (hp.dvd_mul.mp ((mul_dvd_mul_iff_left hp.ne_zero).mp hmul)).resolve_right hnot
end Nat

namespace Int
/-- The radical quotient `n / radical n` of an integer `n`. -/
noncomputable def radicalQuot (n : ℤ) : ℤ := n / UniqueFactorizationMonoid.radical n

/-- Definitional unfolding of `Int.radicalQuot`. -/
theorem radicalQuot_def (n : ℤ) : n.radicalQuot = n / UniqueFactorizationMonoid.radical n := by
  rw [radicalQuot]

/-- Multiplying `n.radicalQuot` by `UniqueFactorizationMonoid.radical n` recovers `n`. -/
@[simp]
theorem radicalQuot_mul_radical (n : ℤ) :
    n.radicalQuot * UniqueFactorizationMonoid.radical n = n := by
  rw [radicalQuot_def]; exact Int.ediv_mul_cancel UniqueFactorizationMonoid.radical_dvd_self

/-- The radical quotient of `n` divides `n`. -/
theorem radicalQuot_dvd_self (n : ℤ) : n.radicalQuot ∣ n :=
  ⟨UniqueFactorizationMonoid.radical n, (radicalQuot_mul_radical n).symm⟩

/-- The radical quotient of `0` is `0`. -/
@[simp, grind =]
theorem radicalQuot_zero : (0 : ℤ).radicalQuot = 0 := by rw [radicalQuot_def, Int.zero_ediv]

/-- The radical quotient of `1` is `1`. -/
@[simp, grind =]
theorem radicalQuot_one : (1 : ℤ).radicalQuot = 1 := by
  rw [radicalQuot_def, Int.radical_eq_one_iff.mpr (by decide), Int.ediv_one]

/-- The radical quotient is an odd function on `ℤ`. -/
@[simp, grind =]
theorem radicalQuot_neg (n : ℤ) : (-n).radicalQuot = -n.radicalQuot := by
  have hr : UniqueFactorizationMonoid.radical (-n) = UniqueFactorizationMonoid.radical n := by
    rw [← Int.radical_natAbs_eq_radical, ← Int.radical_natAbs_eq_radical, Int.natAbs_neg]
  apply mul_right_cancel₀ (Int.radical_pos n).ne'
  rw [← hr, radicalQuot_mul_radical, hr, neg_mul, radicalQuot_mul_radical]

/-- Casting from `ℕ` commutes with `radicalQuot`. -/
@[simp, norm_cast]
theorem radicalQuot_natCast (n : ℕ) : (n : ℤ).radicalQuot = (n.radicalQuot : ℤ) := by
  apply mul_right_cancel₀ (Int.radical_pos (n : ℤ)).ne'
  rw [radicalQuot_mul_radical, Int.radical_natCast, ← Nat.cast_mul, Nat.radicalQuot_mul_radical]

/-- Taking `Int.natAbs` commutes with `radicalQuot`. -/
@[simp]
theorem natAbs_radicalQuot (n : ℤ) : n.radicalQuot.natAbs = n.natAbs.radicalQuot := by
  apply mul_right_cancel₀ (Nat.radical_pos n.natAbs).ne'
  have h := congrArg Int.natAbs (radicalQuot_mul_radical n)
  rw [Int.natAbs_mul, ← Int.radical_natAbs_eq_radical, Int.natAbs_natCast] at h
  rw [h, Nat.radicalQuot_mul_radical]

/-- A prime `p : ℕ` divides `n.radicalQuot` in `ℤ` if and only if `(p : ℤ) ^ 2 ∣ n`. -/
theorem prime_dvd_radicalQuot_iff {p : ℕ} {n : ℤ} (hp : p.Prime) :
    (p : ℤ) ∣ n.radicalQuot ↔ (p : ℤ) ^ 2 ∣ n := by
  rw [Int.natCast_dvd, natAbs_radicalQuot, Nat.prime_dvd_radicalQuot_iff hp, ← Int.natCast_dvd,
    Nat.cast_pow]

/-- A prime `p : ℕ` divides `Int.gcd n.radicalQuot m` iff `(p : ℤ) ^ 2 ∣ n` and `(p : ℤ) ∣ m`. -/
theorem prime_dvd_gcd_radicalQuot_iff {p : ℕ} {n m : ℤ} (hp : p.Prime) :
    (p : ℤ) ∣ Int.gcd n.radicalQuot m ↔ (p : ℤ) ^ 2 ∣ n ∧ (p : ℤ) ∣ m := by
  rw [Int.natCast_dvd_natCast, Int.gcd, Nat.dvd_gcd_iff, ← Int.natCast_dvd, ← Int.natCast_dvd,
    prime_dvd_radicalQuot_iff hp]
end Int

/-! ### Part 2: Lattice cokernel cardinality and Frobenius base-change divisibility -/

namespace TauCeti.AlgebraicGeometry.AbelianVariety
section LatticeCokernel
open _root_.Polynomial
open PaperLib.AlgebraicGeometry.AbelianVariety

/-- For any endomorphism `F` of a finite free module `M` over a commutative ring `R`,
`LinearMap.det (1 - F) = F.charpoly.eval 1`. -/
theorem det_one_sub_eq_charpoly_eval_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] (F : Module.End R M) :
    LinearMap.det (1 - F) = F.charpoly.eval 1 := by rw [F.eval_charpoly 1, map_one]

private lemma injective_one_sub_of_charpoly_eval_one_ne_zero {M : Type*}
    [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : Module.End ℤ M) (h1 : F.charpoly.eval 1 ≠ 0) :
    Function.Injective ((1 : Module.End ℤ M) - F) := by
  classical
  let b := Module.finBasis ℤ M; let A := LinearMap.toMatrix b b ((1 : Module.End ℤ M) - F)
  have hdet : A.det ≠ 0 := by
    rw [LinearMap.det_toMatrix b, det_one_sub_eq_charpoly_eval_one]; exact h1
  intro x y hxy
  have h0 : A.mulVec (b.repr (x - y)) = 0 := by
    rw [LinearMap.toMatrix_mulVec_repr, map_sub, hxy, sub_self, map_zero]; rfl
  have h1' := congrArg A.adjugate.mulVec h0
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1'
  have h2 : b.repr (x - y) = 0 := by
    ext i; exact (mul_eq_zero.mp (congrFun h1' i)).resolve_left hdet
  exact sub_eq_zero.mp (b.repr.injective (by rw [h2, map_zero]))

/-- For any endomorphism `F` of a finite free `ℤ`-module `M` with `F.charpoly.eval 1 ≠ 0`, the
cokernel `M ⧸ LinearMap.range (1 - F)` is finite. -/
theorem finite_quotient_range_one_sub {M : Type*}
    [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : Module.End ℤ M) (h1 : F.charpoly.eval 1 ≠ 0) :
    Finite (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) := by
  have hmod : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _; subst hmod
  exact Submodule.finiteQuotientOfFreeOfRankEq (LinearMap.range ((1 : Module.End ℤ M) - F))
    (LinearMap.finrank_range_of_inj (injective_one_sub_of_charpoly_eval_one_ne_zero F h1))

/-- For any endomorphism `F` of a finite free `ℤ`-module `M` with `F.charpoly.eval 1 ≠ 0`, the
cokernel `M ⧸ LinearMap.range (1 - F)` has cardinality `(F.charpoly.eval 1).natAbs`. -/
theorem natCard_quotient_range_one_sub_eq {M : Type*}
    [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : Module.End ℤ M) (h1 : F.charpoly.eval 1 ≠ 0) :
    Nat.card (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) = (F.charpoly.eval 1).natAbs := by
  classical
  have hmod : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _; subst hmod
  let b := Module.finBasis ℤ M
  have hidx : (LinearMap.range ((1 : Module.End ℤ M) - F)).toAddSubgroup.index =
      Nat.card (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) :=
    (LinearMap.range ((1 : Module.End ℤ M) - F)).toAddSubgroup.index_eq_card
  rw [← hidx, LinearMap.index_range_eq_natAbs_det_toMatrix b b ((1 : Module.End ℤ M) - F),
    LinearMap.det_toMatrix b, det_one_sub_eq_charpoly_eval_one]

/-- Pure polynomial divisibility under Frobenius base change: for every monic `f : R[X]` over a
commutative ring `R` and every `n : ℕ`, `f.eval 1 ∣ (frobeniusBaseChangePoly f n).eval 1`. -/
theorem frobeniusBaseChangePoly_eval_one_dvd {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (n : ℕ) : f.eval 1 ∣ (frobeniusBaseChangePoly f n).eval 1 := by
  let A : Matrix (Fin f.natDegree) (Fin f.natDegree) R := Matrix.companion f.natDegree f
  have hchar : A.charpoly = f :=
    Matrix.charpoly_companion_of_coeff hf.coeff_natDegree degree_le_natDegree
  have h1 : f.eval 1 = (1 - A).det := by
    rw [← congrArg (eval 1) hchar, Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.diagonal_one]
  have hn : (frobeniusBaseChangePoly f n).eval 1 = (1 - A ^ n).det := by
    rw [frobeniusBaseChangePoly_of_monic hf n, Matrix.eval_charpoly, Matrix.scalar_apply,
      Matrix.diagonal_one]
  have hfac := (Commute.one_left A).mul_geom_sum₂ n
  simp only [one_pow, one_mul] at hfac
  rw [h1, hn, ← hfac, Matrix.det_mul]; exact dvd_mul_right _ _

/-- Divisibility along extension degrees: for monic `f : R[X]` over an integral domain `R` and
`m ∣ n`, `(frobeniusBaseChangePoly f m).eval 1 ∣ (frobeniusBaseChangePoly f n).eval 1`. -/
theorem frobeniusBaseChangePoly_eval_one_dvd_of_dvd {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (hf : f.Monic) {m n : ℕ} (hmn : m ∣ n) :
    (frobeniusBaseChangePoly f m).eval 1 ∣ (frobeniusBaseChangePoly f n).eval 1 := by
  obtain ⟨k, rfl⟩ := hmn
  rw [← frobeniusBaseChangePoly_frobeniusBaseChangePoly hf m k]
  exact frobeniusBaseChangePoly_eval_one_dvd (frobeniusBaseChangePoly_monic hf m) k

end LatticeCokernel
end TauCeti.AlgebraicGeometry.AbelianVariety

/-! ### Part 3: Giangreco–Maidana cyclicity criterion for integral lattice endomorphisms -/

namespace Polynomial

open TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TensorProduct

/-- A polynomial `f : ℤ[X]` is **lattice `ℓ`-cyclic** if for every finite free `ℤ`-module `M` and
endomorphism `F : Module.End ℤ M` with `F.charpoly = f`, `M ⧸ range (1 - F)` is `ℓ`-cyclic. -/
def IsLatticeLCyclic (ℓ : ℕ) (f : ℤ[X]) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : Module.End ℤ M), F.charpoly = f →
    IsAddLCyclic ℓ (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F))

/-- Definitional characterization of `Polynomial.IsLatticeLCyclic`. -/
@[simp, grind =]
theorem isLatticeLCyclic_iff (ℓ : ℕ) (f : ℤ[X]) :
    f.IsLatticeLCyclic ℓ ↔
      ∀ (M : Type) [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
        (F : Module.End ℤ M), F.charpoly = f →
        IsAddLCyclic ℓ (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) := Iff.rfl

/-- A polynomial `f : ℤ[X]` is **lattice cyclic** if for every finite free `ℤ`-module `M` and
endomorphism `F : Module.End ℤ M` with `F.charpoly = f`, `M ⧸ range (1 - F)` is cyclic. -/
def IsLatticeCyclic (f : ℤ[X]) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : Module.End ℤ M), F.charpoly = f →
    IsAddCyclic (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F))

/-- Definitional characterization of `Polynomial.IsLatticeCyclic`. -/
@[simp, grind =]
theorem isLatticeCyclic_iff (f : ℤ[X]) :
    f.IsLatticeCyclic ↔
      ∀ (M : Type) [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
        (F : Module.End ℤ M), F.charpoly = f →
        IsAddCyclic (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) := Iff.rfl

private noncomputable def cokernelEquivOfLinearEquiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℤ M₁] [AddCommGroup M₂] [Module ℤ M₂]
    (e : M₁ ≃ₗ[ℤ] M₂) (F : Module.End ℤ M₁) :
    (M₁ ⧸ LinearMap.range ((1 : Module.End ℤ M₁) - F)) ≃+
      (M₂ ⧸ LinearMap.range ((1 : Module.End ℤ M₂) - e.conj F)) := by
  let S₁ := (LinearMap.range ((1 : Module.End ℤ M₁) - F)).toAddSubgroup
  let S₂ := (LinearMap.range ((1 : Module.End ℤ M₂) - e.conj F)).toAddSubgroup
  have h1 : S₁ ≤ ((QuotientAddGroup.mk' S₂).comp e.toAddEquiv.toAddMonoidHom).ker := by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]; exact ⟨e x, by simp [LinearEquiv.conj_apply]⟩
  have h2 : S₂ ≤ ((QuotientAddGroup.mk' S₁).comp e.symm.toAddEquiv.toAddMonoidHom).ker := by
    rintro _ ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]; exact ⟨e.symm y, by simp [LinearEquiv.conj_apply]⟩
  let φ := QuotientAddGroup.lift S₁ ((QuotientAddGroup.mk' S₂).comp e.toAddEquiv.toAddMonoidHom) h1
  let ψ := QuotientAddGroup.lift S₂
    ((QuotientAddGroup.mk' S₁).comp e.symm.toAddEquiv.toAddMonoidHom) h2
  exact { toFun := φ, invFun := ψ, map_add' := map_add φ
          left_inv := fun q ↦ QuotientAddGroup.induction_on q fun x ↦ by
            change QuotientAddGroup.mk (e.symm (e x)) = QuotientAddGroup.mk x
            rw [e.symm_apply_apply]
          right_inv := fun q ↦ QuotientAddGroup.induction_on q fun y ↦ by
            change QuotientAddGroup.mk (e (e.symm y)) = QuotientAddGroup.mk y
            rw [e.apply_symm_apply] }

/-- Universe-polymorphic application of `Polynomial.IsLatticeLCyclic`. -/
theorem IsLatticeLCyclic.apply {ℓ : ℕ} {f : ℤ[X]} (hf : f.IsLatticeLCyclic ℓ)
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : Module.End ℤ M) (hF : F.charpoly = f) :
    IsAddLCyclic ℓ (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) := by
  let e : M ≃ₗ[ℤ] (Fin (Module.finrank ℤ M) → ℤ) := (Module.finBasis ℤ M).equivFun
  exact (AddEquiv.isAddLCyclic_iff (cokernelEquivOfLinearEquiv e F)).mpr
    (hf (Fin (Module.finrank ℤ M) → ℤ) (e.conj F) (by rw [e.charpoly_conj, hF]))

/-- Universe-polymorphic application of `Polynomial.IsLatticeCyclic`. -/
theorem IsLatticeCyclic.apply {f : ℤ[X]} (hf : f.IsLatticeCyclic)
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : Module.End ℤ M) (hF : F.charpoly = f) :
    IsAddCyclic (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) := by
  let e : M ≃ₗ[ℤ] (Fin (Module.finrank ℤ M) → ℤ) := (Module.finBasis ℤ M).equivFun
  exact (cokernelEquivOfLinearEquiv e F).isAddCyclic.mpr
    (hf (Fin (Module.finrank ℤ M) → ℤ) (e.conj F) (by rw [e.charpoly_conj, hF]))

/-- Local-to-global equivalence for lattice cyclicity when `f.eval 1 ≠ 0`. -/
theorem isLatticeCyclic_iff_forall_prime_isLatticeLCyclic {f : ℤ[X]} (hf1 : f.eval 1 ≠ 0) :
    f.IsLatticeCyclic ↔ ∀ ℓ : ℕ, ℓ.Prime → f.IsLatticeLCyclic ℓ := by
  refine ⟨fun h ℓ _ M _ _ _ _ F hF ↦ IsAddCyclic.isAddLCyclic (h M F hF) ℓ,
    fun hall M _ _ _ _ F hF ↦ ?_⟩
  have : Finite (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) :=
    finite_quotient_range_one_sub F (hF ▸ hf1)
  exact (isAddCyclic_iff_forall_isAddLCyclic _).mpr fun p hp ↦ hall p hp M F hF

section GiangrecoMaidanaHelpers

private lemma X_sub_one_pow_finrank_ker_dvd_charpoly {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : Module.End K V) :
    (X - 1 : K[X]) ^ Module.finrank K (LinearMap.ker ((1 : Module.End K V) - T)) ∣ T.charpoly := by
  classical
  let U := LinearMap.ker ((1 : Module.End K V) - T); obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let b := ((Module.finBasis K U).prod (Module.finBasis K W)).map
    (Submodule.prodEquivOfIsCompl U W hUW)
  have hTj : ∀ j : Fin (Module.finrank K U), T (b (Sum.inl j)) = b (Sum.inl j) := fun j ↦ by
    have hm : ((Module.finBasis K U) j : V) ∈ U := ((Module.finBasis K U) j).2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hm
    rw [show b (Sum.inl j) = ((Module.finBasis K U) j : V) by simp [b, Module.Basis.prod_apply],
      ← hm]
  let M := LinearMap.toMatrix b b T
  have h11 : Matrix.toBlocks₁₁ M = 1 := by
    ext i j; change LinearMap.toMatrix b b T (Sum.inl i) (Sum.inl j) = (1 : Matrix _ _ K) i j
    rw [LinearMap.toMatrix_apply, hTj j, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
    simp [eq_comm]
  have h21 : Matrix.toBlocks₂₁ M = 0 := by
    ext i j; change LinearMap.toMatrix b b T (Sum.inr i) (Sum.inl j) = 0
    rw [LinearMap.toMatrix_apply, hTj j, b.repr_self, Finsupp.single_eq_of_ne (by simp)]
  have hM : M = Matrix.fromBlocks 1 (Matrix.toBlocks₁₂ M) 0 (Matrix.toBlocks₂₂ M) := by
    rw [← h11, ← h21, Matrix.fromBlocks_toBlocks]
  refine ⟨(Matrix.toBlocks₂₂ M).charpoly, ?_⟩
  rw [← LinearMap.charpoly_toMatrix T b]; change M.charpoly = _; conv_lhs => rw [hM]
  rw [Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one, Fintype.card_fin]

private lemma isAddLCyclic_cokernel_of_not_dvd_derivative {M : Type*}
    [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : Module.End ℤ M) (h1 : F.charpoly.eval 1 ≠ 0) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hndvd : ¬ (ℓ : ℤ) ∣ F.charpoly.derivative.eval 1) :
    IsAddLCyclic ℓ (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) := by
  classical
  have hmod : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _; subst hmod
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Finite (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) :=
    finite_quotient_range_one_sub F h1
  rw [isAddLCyclic_iff_card_ker_nsmul_le _ hℓ]
  let d := Module.finrank ℤ M; let b := Module.finBasis ℤ M; let π := Int.castRingHom (ZMod ℓ)
  let Abar := (LinearMap.toMatrix b b F).map π
  let Fbar : Module.End (ZMod ℓ) (Fin d → ZMod ℓ) := Matrix.toLin' Abar
  have hr_le : Module.finrank (ZMod ℓ) (LinearMap.ker ((1 : Module.End _ _) - Fbar)) ≤ 1 := by
    by_contra hgt
    have hFc : Fbar.charpoly = F.charpoly.map π := by
      rw [Matrix.charpoly_toLin', Matrix.charpoly_map, LinearMap.charpoly_toMatrix F b]
    obtain ⟨Q, hQ⟩ : (X - 1 : (ZMod ℓ)[X]) ^ 2 ∣ F.charpoly.map π :=
      hFc ▸ dvd_trans (pow_dvd_pow (X - 1) (by omega)) (X_sub_one_pow_finrank_ker_dvd_charpoly Fbar)
    have hder0 : (F.charpoly.map π).derivative.eval 1 = 0 := by
      rw [hQ, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_one]; simp
    rw [Polynomial.derivative_map, ← map_one π, Polynomial.eval_map_apply] at hder0
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hder0)
  let red : M →ₗ[ℤ] (Fin d → ZMod ℓ) :=
    { toFun := fun v i ↦ (b.repr v i : ZMod ℓ)
      map_add' := fun u v ↦ _root_.funext fun i ↦ by
        change ((b.repr (u + v) i : ℤ) : ZMod ℓ) = (b.repr u i : ZMod ℓ) + (b.repr v i : ZMod ℓ)
        rw [map_add, Finsupp.add_apply, Int.cast_add]
      map_smul' := fun c v ↦ _root_.funext fun i ↦ by
        change ((b.repr (c • v) i : ℤ) : ZMod ℓ) = c • (b.repr v i : ZMod ℓ)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul] }
  have hred_one_sub : ∀ v : M, red (((1 : Module.End ℤ M) - F) v) =
      ((1 : Module.End (ZMod ℓ) (Fin d → ZMod ℓ)) - Fbar) (red v) := fun v ↦ by
    have hred_F : red (F v) = Fbar (red v) := _root_.funext fun i ↦ by
      change ((b.repr (F v) i : ℤ) : ZMod ℓ) = Abar.mulVec (red v) i
      rw [← congrFun (LinearMap.toMatrix_mulVec_repr b b F v) i]
      simp [Matrix.mulVec, dotProduct, Abar, π, red]
    rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, hred_F,
      LinearMap.sub_apply, one_apply_eq_self]
  have hlift : ∀ x : AddSubgroup.torsionBy (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) (ℓ : ℤ),
      ∃ n : M, ((1 : Module.End ℤ M) - F) n = ℓ • Quotient.out x.1 := fun x ↦ by
    have hq : Submodule.Quotient.mk (p := LinearMap.range ((1 : Module.End ℤ M) - F))
        (ℓ • Quotient.out x.1) = 0 := by
      change (LinearMap.range ((1 : Module.End ℤ M) - F)).mkQ (ℓ • Quotient.out x.1) = 0
      rw [map_nsmul, Submodule.mkQ_apply,
        show Submodule.Quotient.mk (Quotient.out x.1) = x.1 from Quotient.out_eq x.1,
        AddSubgroup.torsionBy.nsmul_iff.mp x.2]
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  let ψ : AddSubgroup.torsionBy (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) (ℓ : ℤ) →
      LinearMap.ker ((1 : Module.End (ZMod ℓ) _) - Fbar) := fun x ↦
    ⟨red (hlift x).choose, by
      rw [LinearMap.mem_ker, ← hred_one_sub, (hlift x).choose_spec, map_nsmul]; ext i; simp⟩
  have hψ_inj : Function.Injective ψ := fun x₁ x₂ h ↦ by
    let n₁ := (hlift x₁).choose; let n₂ := (hlift x₂).choose
    have hred_eq : red (n₁ - n₂) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
    have hdvd : ∀ i : Fin d, (ℓ : ℤ) ∣ b.repr (n₁ - n₂) i := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (congrFun hred_eq i)
    let u : M := b.equivFun.symm fun i ↦ b.repr (n₁ - n₂) i / (ℓ : ℤ)
    have hnu : n₁ - n₂ = ℓ • u := b.equivFun.injective <| _root_.funext fun i ↦ by
      rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, LinearEquiv.apply_symm_apply]
      exact (Int.mul_ediv_cancel' (hdvd i)).symm
    have hsmul : ℓ • (Quotient.out x₁.1 - Quotient.out x₂.1) =
        ℓ • (((1 : Module.End ℤ M) - F) u) := by
      rw [smul_sub, ← (hlift x₁).choose_spec, ← (hlift x₂).choose_spec, ← map_sub, hnu, map_nsmul]
    have h0 : (ℓ : ℤ) • (Quotient.out x₁.1 - Quotient.out x₂.1 - ((1 : Module.End ℤ M) - F) u) =
        0 := by rw [smul_sub, natCast_zsmul, natCast_zsmul, hsmul, sub_self]
    have hdiff := sub_eq_zero.mp <|
      (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    apply Subtype.ext; rw [← Quotient.out_eq x₁.1, ← Quotient.out_eq x₂.1]
    exact (Submodule.Quotient.eq _).mpr ⟨u, hdiff.symm⟩
  have hcard_ker : Nat.card (LinearMap.ker ((1 : Module.End (ZMod ℓ) _) - Fbar)) ≤ ℓ := by
    let eK := (Module.finBasis (ZMod ℓ)
      (LinearMap.ker ((1 : Module.End (ZMod ℓ) _) - Fbar))).equivFun
    rw [Nat.card_congr eK.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_right hℓ.pos hr_le).trans_eq (pow_one ℓ)
  exact (Nat.card_le_card_of_injective ψ hψ_inj).trans hcard_ker

private lemma charpoly_lmul_adjoinRoot {f : ℤ[X]} (hf : f.Monic)
    [Module.Free ℤ (AdjoinRoot f)] [Module.Finite ℤ (AdjoinRoot f)] :
    (Algebra.lmul ℤ (AdjoinRoot f) (AdjoinRoot.root f)).charpoly = f := by
  let b := AdjoinRoot.powerBasisAux' hf
  have hb : ∀ i : Fin f.natDegree, b i = AdjoinRoot.root f ^ i.1 :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow
  let F : Module.End ℤ (AdjoinRoot f) := Algebra.lmul ℤ (AdjoinRoot f) (AdjoinRoot.root f)
  have hmat : LinearMap.toMatrix b b F = Matrix.companion f.natDegree f := by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.companion_apply]
    change (b.repr (AdjoinRoot.root f * b j)) i = _; rw [hb j, ← pow_succ']
    by_cases hj : j.1 + 1 < f.natDegree
    · rw [ite_eq_left hj, ← hb ⟨j.1 + 1, hj⟩, b.repr_self, Finsupp.single_apply]
      simp [Fin.ext_iff, eq_comm]
    · rw [ite_eq_right hj, show j.1 + 1 = f.natDegree by omega]
      have hf_exp : f = X ^ f.natDegree + ∑ k : Fin f.natDegree, C (f.coeff k.1) * X ^ k.1 := by
        refine AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ ?_
        rw [coeff_add, coeff_X_pow, Matrix.coeff_sum_fin_C_mul_X_pow]
        rcases lt_trichotomy m f.natDegree with hm | rfl | hm
        · rw [ite_eq_right hm.ne, zero_add, dite_eq_left hm]
        · rw [ite_eq_left rfl, dite_eq_right (Nat.lt_irrefl _), add_zero, hf.coeff_natDegree]
        · rw [ite_eq_right hm.ne', zero_add, dite_eq_right (Nat.not_lt.mpr hm.le),
            coeff_eq_zero_of_natDegree_lt hm]
      have hzero : aeval (AdjoinRoot.root f)
          (X ^ f.natDegree + ∑ k : Fin f.natDegree, C (f.coeff k.1) * X ^ k.1) = 0 := by
        rw [← hf_exp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      have hsum_aeval : ∑ k : Fin f.natDegree,
          aeval (AdjoinRoot.root f) (C (f.coeff k.1) * X ^ k.1) =
          ∑ k : Fin f.natDegree, f.coeff k.1 • b k := Finset.sum_congr rfl fun k _ ↦ by
        rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, hb k]
      rw [map_add, map_pow, aeval_X, map_sum, hsum_aeval] at hzero
      have hsum : AdjoinRoot.root f ^ f.natDegree =
          ∑ k : Fin f.natDegree, (-f.coeff k.1) • b k := by
        rw [eq_neg_of_add_eq_zero_left hzero, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (neg_smul _ _).symm
      rw [hsum, map_sum]
      change Finsupp.applyAddHom i (∑ k : Fin f.natDegree, b.repr ((-f.coeff k.1) • b k)) = _
      rw [map_sum, Finset.sum_eq_single i]
      · rw [Finsupp.applyAddHom_apply, map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro k _ hki
        rw [Finsupp.applyAddHom_apply, map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (Ne.symm hki), smul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [← LinearMap.charpoly_toMatrix F b, hmat]
  exact Matrix.charpoly_companion_of_coeff hf.coeff_natDegree degree_le_natDegree

private lemma charpoly_eq_of_smul_inverse {M N : Type*}
    [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (FM : Module.End ℤ M) (FN : Module.End ℤ N) (ι : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] M) {c : ℤ}
    (hc : c ≠ 0) (hιg : ∀ y, ι (g y) = c • y) (hgι : ∀ x, g (ι x) = c • x)
    (hcomm : ∀ x, ι (FM x) = FN (ι x)) : FM.charpoly = FN.charpoly := by
  have hM : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have hN : ‹Module ℤ N› = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  subst hM hN; have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  let ιQ := LinearMap.baseChange ℚ ι; let gQ := (c : ℚ)⁻¹ • LinearMap.baseChange ℚ g
  have hleft : gQ.comp ιQ = LinearMap.id := by
    apply LinearMap.restrictScalars_injective ℤ; apply TensorProduct.ext'; intro q x
    change (c : ℚ)⁻¹ • (q ⊗ₜ[ℤ] g (ι x)) = q ⊗ₜ[ℤ] x
    rw [hgι x, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, zsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hcQ, one_mul]
  have hright : ιQ.comp gQ = LinearMap.id := by
    apply LinearMap.restrictScalars_injective ℤ; apply TensorProduct.ext'; intro q y
    change ιQ ((c : ℚ)⁻¹ • (q ⊗ₜ[ℤ] g y)) = q ⊗ₜ[ℤ] y; rw [map_smul]
    change (c : ℚ)⁻¹ • (q ⊗ₜ[ℤ] ι (g y)) = q ⊗ₜ[ℤ] y
    rw [hιg y, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, zsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hcQ, one_mul]
  let e : (ℚ ⊗[ℤ] M) ≃ₗ[ℚ] (ℚ ⊗[ℤ] N) := LinearEquiv.ofLinearMap ιQ gQ hright hleft
  have hconj : e.conj (FM.baseChange ℚ) = FN.baseChange ℚ := by
    apply LinearMap.restrictScalars_injective ℤ; apply TensorProduct.ext'; intro q y
    have hcomm_g : FM (g y) = g (FN y) := by
      have h1 : g (ι (FM (g y))) = g (FN (ι (g y))) := by rw [hcomm]
      rw [hgι, hιg, map_zsmul, map_zsmul] at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [smul_sub, h1, sub_self])).resolve_left hc)
    rw [LinearEquiv.conj_apply]
    change ιQ ((FM.baseChange ℚ) ((c : ℚ)⁻¹ • (q ⊗ₜ[ℤ] g y))) = q ⊗ₜ[ℤ] FN y
    rw [map_smul, map_smul]; change (c : ℚ)⁻¹ • (q ⊗ₜ[ℤ] ι (FM (g y))) = q ⊗ₜ[ℤ] FN y
    rw [hcomm_g, hιg, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcQ, one_mul]
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← LinearMap.charpoly_baseChange FM ℚ, ← LinearMap.charpoly_baseChange FN ℚ,
    ← hconj, e.charpoly_conj]

private lemma mk_adjoinRoot_mem_span_iff {f : ℤ[X]} {ℓ : ℕ} (hℓ_dvd : (ℓ : ℤ) ∣ f.eval 1)
    (P : ℤ[X]) :
    AdjoinRoot.mk f P ∈ Ideal.span {(ℓ : AdjoinRoot f), AdjoinRoot.root f - 1} ↔
      (ℓ : ℤ) ∣ P.eval 1 := by
  let I : Ideal (AdjoinRoot f) := Ideal.span {(ℓ : AdjoinRoot f), AdjoinRoot.root f - 1}
  constructor
  · intro hP
    have hf_ev : Polynomial.eval₂ (Int.castRingHom (ZMod ℓ)) (1 : ZMod ℓ) f = 0 := by
      rw [Polynomial.eval₂_eq_eval_map, ← map_one (Int.castRingHom (ZMod ℓ)),
        Polynomial.eval_map_apply]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hℓ_dvd
    let ev₁ := AdjoinRoot.lift (Int.castRingHom (ZMod ℓ)) (1 : ZMod ℓ) hf_ev
    have hI_ker : I ≤ RingHom.ker ev₁ := Ideal.span_le.mpr <| by
      rintro y (rfl | rfl)
      · simp [ev₁]
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, AdjoinRoot.lift_root, sub_self]
    have h0 : ev₁ (AdjoinRoot.mk f P) = 0 := hI_ker hP
    rw [AdjoinRoot.lift_mk, Polynomial.eval₂_eq_eval_map,
      ← map_one (Int.castRingHom (ZMod ℓ)), Polynomial.eval_map_apply] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp h0
  · intro ⟨k, hk⟩
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr
      (show (P - C (P.eval 1)).IsRoot 1 by simp [Polynomial.IsRoot])
    have hPeq : P = C ((ℓ : ℤ) * k) + (X - 1) * Q := by rw [← hk, ← map_one C, ← hQ, add_sub_cancel]
    rw [hPeq, map_add, AdjoinRoot.mk_C, map_mul, map_natCast, map_mul, map_sub,
      AdjoinRoot.mk_X, map_one]
    exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _)))
      (I.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma not_isLatticeLCyclic_of_sq_dvd_and_dvd_derivative {f : ℤ[X]} (hf : f.Monic)
    (hf1 : f.eval 1 ≠ 0) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hsq : (ℓ : ℤ) ^ 2 ∣ f.eval 1) (hder : (ℓ : ℤ) ∣ f.derivative.eval 1) :
    ¬ f.IsLatticeLCyclic ℓ := by
  intro hcyc
  have hℓZ_ne : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ_dvd_f1 : (ℓ : ℤ) ∣ f.eval 1 := dvd_trans (dvd_pow_self _ (by decide)) hsq
  let L := AdjoinRoot f
  have : Module.Free ℤ L := hf.free_adjoinRoot; have : Module.Finite ℤ L := hf.finite_adjoinRoot
  let I : Ideal L := Ideal.span {(ℓ : L), AdjoinRoot.root f - 1}
  let N : AddSubgroup L := I.toAddSubgroup; let Nsub : Submodule ℤ L := I.restrictScalars ℤ
  have : Module.Finite ℤ Nsub := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Nsub)
  have eNN : N ≃ₗ[ℤ] Nsub :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ Subtype.ext (by change (r • x).1 = r • x.1; simp) }
  have : Module.Finite ℤ N := Module.Finite.equiv eNN.symm
  have : Module.IsTorsionFree ℤ N := Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hr ↦
    (smul_eq_zero.mp (congrArg Subtype.val hr)).imp id Subtype.ext
  have : Module.Free ℤ N := Module.free_of_finite_type_torsion_free'
  let FL : Module.End ℤ L := Algebra.lmul ℤ L (AdjoinRoot.root f)
  let FN : Module.End ℤ N := AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ ⟨AdjoinRoot.root f * x.1, I.mul_mem_left (AdjoinRoot.root f) x.2⟩
      map_zero' := Subtype.ext (mul_zero _), map_add' := fun x y ↦ Subtype.ext (mul_add _ x.1 y.1) }
  have hsmul_N : ∀ x : L, (ℓ : ℤ) • x ∈ N := fun x ↦ by
    change (ℓ : ℤ) • x ∈ I; rw [zsmul_eq_mul, Int.cast_natCast]
    exact I.mul_mem_right x (Ideal.subset_span (Set.mem_insert _ _))
  let g : L →ₗ[ℤ] N := AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ ⟨(ℓ : ℤ) • x, hsmul_N x⟩
      map_zero' := Subtype.ext (smul_zero _), map_add' := fun x y ↦ Subtype.ext (smul_add _ x y) }
  have hFN_char : FN.charpoly = f := by
    rw [charpoly_eq_of_smul_inverse FN FL N.subtype.toIntLinearMap g hℓZ_ne (fun _ ↦ rfl)
      (fun _ ↦ Subtype.ext rfl) (fun _ ↦ rfl), charpoly_lmul_adjoinRoot hf]
  have hmk_mem := mk_adjoinRoot_mem_span_iff hℓ_dvd_f1
  let J : AddSubgroup ℤ[X] :=
    { carrier := {P : ℤ[X] | (ℓ : ℤ) ∣ P.eval 1}, zero_mem' := by simp
      add_mem' := fun {P Q} hP hQ ↦ by
        change (ℓ : ℤ) ∣ (P + Q).eval 1; rw [eval_add]; exact dvd_add hP hQ
      neg_mem' := fun {P} hP ↦ by
        change (ℓ : ℤ) ∣ (-P).eval 1; rw [eval_neg]; exact dvd_neg.mpr hP }
  let Φ : J →+ ZMod ℓ × ZMod ℓ :=
    { toFun := fun P ↦ (((P.1.eval 1 / (ℓ : ℤ) : ℤ) : ZMod ℓ),
        ((P.1.derivative.eval 1 : ℤ) : ZMod ℓ))
      map_zero' := by simp
      map_add' := fun P Q ↦ Prod.ext
        (by change (((P.1 + Q.1).eval 1 / (ℓ : ℤ) : ℤ) : ZMod ℓ) = _
            rw [eval_add, Int.add_ediv_of_dvd_left P.2, Int.cast_add]; rfl)
        (by change (((P.1 + Q.1).derivative.eval 1 : ℤ) : ZMod ℓ) = _
            rw [derivative_add, eval_add, Int.cast_add]; rfl) }
  let qJ : J →+ N :=
    { toFun := fun P ↦ ⟨AdjoinRoot.mk f P.1, (hmk_mem P.1).mpr P.2⟩
      map_zero' := Subtype.ext (map_zero _), map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
  have hqJ_surj : Function.Surjective qJ := fun x ↦ by
    obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective x.1
    exact ⟨⟨P, (hmk_mem P).mp (hP.symm ▸ x.2)⟩, Subtype.ext hP⟩
  have hker_le : qJ.ker ≤ Φ.ker := fun P hP ↦ by
    obtain ⟨Q, hQ⟩ := AdjoinRoot.mk_eq_zero.mp (congrArg Subtype.val hP)
    rw [AddMonoidHom.mem_ker]; refine Prod.ext ?_ ?_
    · change ((P.1.eval 1 / (ℓ : ℤ) : ℤ) : ZMod ℓ) = 0; obtain ⟨c, hc⟩ := hsq
      rw [hQ, eval_mul, hc, sq, mul_assoc, mul_assoc, Int.mul_ediv_cancel_left _ hℓZ_ne,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    · change ((P.1.derivative.eval 1 : ℤ) : ZMod ℓ) = 0
      rw [hQ, derivative_mul, eval_add, eval_mul, eval_mul, Int.cast_add, Int.cast_mul,
        Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hder,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hℓ_dvd_f1, zero_mul, zero_mul, add_zero]
  let eJN := QuotientAddGroup.quotientKerEquivOfSurjective qJ hqJ_surj
  let Ψ : N →+ ZMod ℓ × ZMod ℓ :=
    (QuotientAddGroup.lift qJ.ker Φ hker_le).comp eJN.symm.toAddMonoidHom
  have hΨ_mk : ∀ (P : ℤ[X]) (hP : (ℓ : ℤ) ∣ P.eval 1),
      Ψ ⟨AdjoinRoot.mk f P, (hmk_mem P).mpr hP⟩ =
        (((P.eval 1 / (ℓ : ℤ) : ℤ) : ZMod ℓ), ((P.derivative.eval 1 : ℤ) : ZMod ℓ)) := fun P hP ↦ by
    have h1 : eJN.symm ⟨AdjoinRoot.mk f P, (hmk_mem P).mpr hP⟩ =
        QuotientAddGroup.mk (⟨P, hP⟩ : J) := eJN.injective (by rw [eJN.apply_symm_apply]; rfl)
    change QuotientAddGroup.lift qJ.ker Φ hker_le (eJN.symm _) = _; rw [h1]; rfl
  have hΨ_vanish : (LinearMap.range ((1 : Module.End ℤ N) - FN)).toAddSubgroup ≤ Ψ.ker := by
    rintro _ ⟨x, rfl⟩; obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective x.1
    have hP_dvd : (ℓ : ℤ) ∣ P.eval 1 := (hmk_mem P).mp (hP.symm ▸ x.2)
    have hR_dvd : (ℓ : ℤ) ∣ ((1 - X) * P).eval 1 := by simp
    have h1Fx : ((1 : Module.End ℤ N) - FN) x =
        ⟨AdjoinRoot.mk f ((1 - X) * P), (hmk_mem _).mpr hR_dvd⟩ := Subtype.ext <| by
      change x.1 - AdjoinRoot.root f * x.1 = AdjoinRoot.mk f ((1 - X) * P)
      rw [← hP, map_mul, map_sub, map_one, AdjoinRoot.mk_X, sub_mul, one_mul]
    rw [AddMonoidHom.mem_ker, h1Fx, hΨ_mk _ hR_dvd]; refine Prod.ext (by simp) ?_
    change ((((1 - X) * P).derivative.eval 1 : ℤ) : ZMod ℓ) = 0
    have hderR : ((1 - X) * P).derivative.eval 1 = -P.eval 1 := by
      simp [derivative_mul, derivative_sub]
    rw [hderR, Int.cast_neg, (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hP_dvd, neg_zero]
  let Ψbar : (N ⧸ LinearMap.range ((1 : Module.End ℤ N) - FN)) →+ ZMod ℓ × ZMod ℓ :=
    QuotientAddGroup.lift (LinearMap.range ((1 : Module.End ℤ N) - FN)).toAddSubgroup Ψ hΨ_vanish
  have hΨbar_surj : Function.Surjective Ψbar := by
    rintro ⟨a, b⟩; have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let a' : ℤ := (a.val : ℤ); let b' : ℤ := (b.val : ℤ)
    let P : ℤ[X] := C (a' * (ℓ : ℤ)) + C b' * (X - 1)
    have hP_dvd : (ℓ : ℤ) ∣ P.eval 1 := by simp [P]
    refine ⟨Submodule.Quotient.mk ⟨AdjoinRoot.mk f P, (hmk_mem P).mpr hP_dvd⟩, ?_⟩
    change Ψ ⟨AdjoinRoot.mk f P, (hmk_mem P).mpr hP_dvd⟩ = (a, b); rw [hΨ_mk P hP_dvd]
    refine Prod.ext ?_ ?_
    · rw [show P.eval 1 = a' * (ℓ : ℤ) by simp [P], Int.mul_ediv_cancel _ hℓZ_ne]; simp [a']
    · rw [show P.derivative.eval 1 = b' by simp [P, derivative_add, derivative_mul, derivative_sub]]
      simp [b']
  have : Finite (N ⧸ LinearMap.range ((1 : Module.End ℤ N) - FN)) :=
    finite_quotient_range_one_sub FN (by rw [hFN_char]; exact hf1)
  exact not_isAddLCyclic_prod_zmod hℓ hℓ.ne_zero hℓ.ne_zero dvd_rfl dvd_rfl
    ((hcyc N FN hFN_char).of_surjective hℓ Ψbar hΨbar_surj)

end GiangrecoMaidanaHelpers

/-- **Giangreco–Maidana cyclicity criterion (prime-power divisibility form):** for monic
`f : ℤ[X]` with `f.eval 1 ≠ 0` and prime `ℓ : ℕ`, `f.IsLatticeLCyclic ℓ` holds iff it is not the
case that both `(ℓ : ℤ) ^ 2 ∣ f.eval 1` and `(ℓ : ℤ) ∣ f.derivative.eval 1`. -/
theorem isLatticeLCyclic_iff_not_sq_dvd_and_dvd_derivative {f : ℤ[X]} (hf : f.Monic)
    (hf1 : f.eval 1 ≠ 0) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    f.IsLatticeLCyclic ℓ ↔ ¬ ((ℓ : ℤ) ^ 2 ∣ f.eval 1 ∧ (ℓ : ℤ) ∣ f.derivative.eval 1) := by
  refine ⟨fun hcyc hboth ↦
    not_isLatticeLCyclic_of_sq_dvd_and_dvd_derivative hf hf1 hℓ hboth.1 hboth.2 hcyc,
    fun hnot M _ _ _ _ F hF ↦ ?_⟩
  have hF1 : F.charpoly.eval 1 ≠ 0 := hF ▸ hf1
  have : Finite (M ⧸ LinearMap.range ((1 : Module.End ℤ M) - F)) :=
    finite_quotient_range_one_sub F hF1
  rcases not_and_or.mp hnot with hnsq | hnder
  · apply isAddLCyclic_of_not_sq_dvd_card hℓ; rw [natCard_quotient_range_one_sub_eq F hF1, hF]
    exact fun hdvd ↦ hnsq (by rw [← Nat.cast_pow, Int.natCast_dvd]; exact hdvd)
  · exact isAddLCyclic_cokernel_of_not_dvd_derivative F hF1 hℓ (hF ▸ hnder)

/-- **Giangreco–Maidana cyclicity criterion (radical-quotient gcd form):** for monic `f : ℤ[X]`
with `f.eval 1 ≠ 0` and prime `ℓ : ℕ`, `f.IsLatticeLCyclic ℓ` holds iff `(ℓ : ℤ)` does not divide
`Int.gcd (f.eval 1).radicalQuot (f.derivative.eval 1)`. -/
theorem isLatticeLCyclic_iff_not_dvd_gcd_radicalQuot_derivative {f : ℤ[X]} (hf : f.Monic)
    (hf1 : f.eval 1 ≠ 0) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    f.IsLatticeLCyclic ℓ ↔
      ¬ ((ℓ : ℤ) ∣ Int.gcd (f.eval 1).radicalQuot (f.derivative.eval 1)) := by
  rw [isLatticeLCyclic_iff_not_sq_dvd_and_dvd_derivative hf hf1 hℓ,
    Int.prime_dvd_gcd_radicalQuot_iff hℓ]

/-- **Global Giangreco–Maidana cyclicity criterion:** for monic `f : ℤ[X]` with `f.eval 1 ≠ 0`,
`f.IsLatticeCyclic` holds iff `Int.gcd (f.eval 1).radicalQuot (f.derivative.eval 1) = 1`. -/
theorem isLatticeCyclic_iff_gcd_eq_one {f : ℤ[X]} (hf : f.Monic) (hf1 : f.eval 1 ≠ 0) :
    f.IsLatticeCyclic ↔ Int.gcd (f.eval 1).radicalQuot (f.derivative.eval 1) = 1 := by
  rw [isLatticeCyclic_iff_forall_prime_isLatticeLCyclic hf1]
  refine ⟨fun hall ↦ ?_, fun h1 ℓ hℓ ↦ ?_⟩
  · by_contra hne1; have hp := Nat.minFac_prime hne1
    exact ((isLatticeLCyclic_iff_not_dvd_gcd_radicalQuot_derivative hf hf1 hp).mp (hall _ hp))
      (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _))
  · rw [isLatticeLCyclic_iff_not_dvd_gcd_radicalQuot_derivative hf hf1 hℓ, h1, Nat.cast_one]
    exact fun hdvd ↦ hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

private lemma monic_X_sq_sub_C_mul_X_add_C (a b : ℤ) : (X ^ 2 - C a * X + C b).Monic := by
  have h1 : (C a * X).degree < (X ^ 2 : ℤ[X]).degree :=
    lt_of_le_of_lt (degree_C_mul_X_le a) (by simp)
  have h2 : (C b).degree < (X ^ 2 - C a * X : ℤ[X]).degree := by
    rw [degree_sub_eq_left_of_degree_lt h1]; exact lt_of_le_of_lt degree_C_le (by simp)
  exact ((monic_X_pow 2).sub_of_left h1).add_of_left h2

/-- Concrete positive witness: `X ^ 2 + 2 ∈ ℤ[X]` is lattice cyclic (`f(1) = 3` is squarefree). -/
theorem isLatticeCyclic_X_sq_add_two : IsLatticeCyclic (X ^ 2 + C (2 : ℤ)) := by
  have hmon : (X ^ 2 + C (2 : ℤ)).Monic :=
    (monic_X_pow 2).add_of_left (lt_of_le_of_lt degree_C_le (by simp))
  have hf1 : (X ^ 2 + C (2 : ℤ)).eval 1 ≠ 0 := by norm_num
  have h3 : (X ^ 2 + C (2 : ℤ)).eval 1 = 3 := by norm_num
  rw [isLatticeCyclic_iff_forall_prime_isLatticeLCyclic hf1]
  intro ℓ hℓ; rw [isLatticeLCyclic_iff_not_sq_dvd_and_dvd_derivative hmon hf1 hℓ]
  rintro ⟨hsq, _⟩; rw [h3, ← Nat.cast_pow, Int.natCast_dvd] at hsq
  have hle : ℓ ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hsq; nlinarith [hℓ.two_le]

/-- Concrete negative witness: `X ^ 2 - 2X + 5 ∈ ℤ[X]` is not lattice `2`-cyclic. -/
theorem not_isLatticeLCyclic_two_X_sq_sub_two_X_add_five :
    ¬ IsLatticeLCyclic 2 (X ^ 2 - C (2 : ℤ) * X + C (5 : ℤ)) := by
  let f : ℤ[X] := X ^ 2 - C (2 : ℤ) * X + C (5 : ℤ)
  rw [isLatticeLCyclic_iff_not_sq_dvd_and_dvd_derivative (monic_X_sq_sub_C_mul_X_add_C 2 5)
    (by norm_num [f]) Nat.prime_two, not_not]
  refine ⟨by norm_num [f], ?_⟩
  rw [show f.derivative.eval 1 = 0 by simp [f, derivative_add, derivative_sub, derivative_mul]]
  exact dvd_zero _

/-- Sharpness witness: `X ^ 2 - 3X + 6 ∈ ℤ[X]` has `2² ∣ f(1) = 4` yet `2 ∤ f'(1) = -1`, so it
is lattice `2`-cyclic. -/
theorem isLatticeLCyclic_two_X_sq_sub_three_X_add_six :
    IsLatticeLCyclic 2 (X ^ 2 - C (3 : ℤ) * X + C (6 : ℤ)) := by
  let f : ℤ[X] := X ^ 2 - C (3 : ℤ) * X + C (6 : ℤ)
  rw [isLatticeLCyclic_iff_not_sq_dvd_and_dvd_derivative (monic_X_sq_sub_C_mul_X_add_C 3 6)
    (by norm_num [f]) Nat.prime_two]
  rintro ⟨_, hder⟩
  have hval : f.derivative.eval 1 = -1 := by
    simp only [f, derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_C,
      derivative_X, mul_one, zero_mul, zero_add, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C]; norm_num
  rw [hval] at hder; omega

end Polynomial

/-! ### Part 4: Cyclicity predicates for `TauCeti.AlgebraicGeometry.AbelianVariety` -/

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open _root_.CategoryTheory
open PaperLib.AlgebraicGeometry.AbelianVariety

universe u

section AbelianVarietyCyclicity
variable {K : Type u} [Field K]

/-- An abelian variety `A` over `K` is **cyclic** if `RationalPoints A` is cyclic. -/
def IsCyclic (A : AbelianVariety K) : Prop := IsAddCyclic (RationalPoints A)

/-- Definitional characterization of `AbelianVariety.IsCyclic`. -/
@[simp, grind =]
theorem isCyclic_iff (A : AbelianVariety K) : A.IsCyclic ↔ IsAddCyclic (RationalPoints A) := Iff.rfl

/-- An abelian variety `A` over `K` is **`ℓ`-cyclic** if `RationalPoints A` is `ℓ`-cyclic. -/
def IsLCyclic (ℓ : ℕ) (A : AbelianVariety K) : Prop := IsAddLCyclic ℓ (RationalPoints A)

/-- Definitional characterization of `AbelianVariety.IsLCyclic`. -/
@[simp, grind =]
theorem isLCyclic_iff (ℓ : ℕ) (A : AbelianVariety K) :
    A.IsLCyclic ℓ ↔ IsAddLCyclic ℓ (RationalPoints A) := Iff.rfl

/-- An abelian variety `A` has **cyclic isogeny class** if every `B` isogenous to `A` is cyclic. -/
def IsIsogenyClassCyclic (A : AbelianVariety K) : Prop :=
  ∀ B : AbelianVariety K, AreIsogenous A B → B.IsCyclic

/-- Definitional characterization of `AbelianVariety.IsIsogenyClassCyclic`. -/
@[simp, grind =]
theorem isIsogenyClassCyclic_iff (A : AbelianVariety K) :
    A.IsIsogenyClassCyclic ↔ ∀ B : AbelianVariety K, AreIsogenous A B → B.IsCyclic := Iff.rfl

/-- An abelian variety `A` has **`ℓ`-cyclic isogeny class** if every `B` isogenous from `A` is
`ℓ`-cyclic. -/
def IsIsogenyClassLCyclic (ℓ : ℕ) (A : AbelianVariety K) : Prop :=
  ∀ B : AbelianVariety K, AreIsogenous A B → B.IsLCyclic ℓ

/-- Definitional characterization of `AbelianVariety.IsIsogenyClassLCyclic`. -/
@[simp, grind =]
theorem isIsogenyClassLCyclic_iff (ℓ : ℕ) (A : AbelianVariety K) :
    A.IsIsogenyClassLCyclic ℓ ↔ ∀ B : AbelianVariety K, AreIsogenous A B → B.IsLCyclic ℓ := Iff.rfl

/-- Every cyclic abelian variety is `ℓ`-cyclic for every `ℓ : ℕ`. -/
theorem IsCyclic.isLCyclic {A : AbelianVariety K} (hA : A.IsCyclic) (ℓ : ℕ) : A.IsLCyclic ℓ :=
  IsAddCyclic.isAddLCyclic hA ℓ

/-- If the isogeny class of `A` is cyclic, then `A` itself is cyclic. -/
theorem IsIsogenyClassCyclic.isCyclic {A : AbelianVariety K} (hA : A.IsIsogenyClassCyclic) :
    A.IsCyclic := hA A (areIsogenous_refl A)

/-- If the isogeny class of `A` is `ℓ`-cyclic, then `A` itself is `ℓ`-cyclic. -/
theorem IsIsogenyClassLCyclic.isLCyclic {ℓ : ℕ} {A : AbelianVariety K}
    (hA : A.IsIsogenyClassLCyclic ℓ) : A.IsLCyclic ℓ := hA A (areIsogenous_refl A)

/-- If the isogeny class of `A` is cyclic, then it is `ℓ`-cyclic for every `ℓ : ℕ`. -/
theorem IsIsogenyClassCyclic.isIsogenyClassLCyclic {A : AbelianVariety K}
    (hA : A.IsIsogenyClassCyclic) (ℓ : ℕ) : A.IsIsogenyClassLCyclic ℓ :=
  fun B hAB ↦ (hA B hAB).isLCyclic ℓ

/-- Local-to-global cyclicity when `RationalPoints A` is finite. -/
theorem isCyclic_iff_forall_prime_isLCyclic (A : AbelianVariety K) [Finite (RationalPoints A)] :
    A.IsCyclic ↔ ∀ ℓ : ℕ, ℓ.Prime → A.IsLCyclic ℓ :=
  isAddCyclic_iff_forall_isAddLCyclic (RationalPoints A)

/-- Local-to-global isogeny-class cyclicity when every `B` isogenous to `A` has finite points. -/
theorem isIsogenyClassCyclic_iff_forall_prime_isIsogenyClassLCyclic (A : AbelianVariety K)
    (hfin : ∀ B : AbelianVariety K, AreIsogenous A B → Finite (RationalPoints B)) :
    A.IsIsogenyClassCyclic ↔ ∀ ℓ : ℕ, ℓ.Prime → A.IsIsogenyClassLCyclic ℓ :=
  ⟨fun h ℓ _ ↦ h.isIsogenyClassLCyclic ℓ, fun hall B hAB ↦ by
    have : Finite (RationalPoints B) := hfin B hAB
    exact (isCyclic_iff_forall_prime_isLCyclic B).mpr fun ℓ hℓ ↦ hall ℓ hℓ B hAB⟩

/-- Cyclicity is invariant under isomorphisms of abelian varieties. -/
theorem isCyclic_congr {A B : AbelianVariety K} (e : A ≅ B) : A.IsCyclic ↔ B.IsCyclic :=
  (RationalPoints.ofIso e).isAddCyclic

/-- `ℓ`-cyclicity is invariant under isomorphisms of abelian varieties. -/
theorem isLCyclic_congr {ℓ : ℕ} {A B : AbelianVariety K} (e : A ≅ B) :
    A.IsLCyclic ℓ ↔ B.IsLCyclic ℓ := AddEquiv.isAddLCyclic_iff (RationalPoints.ofIso e)

/-- Isogeny-class cyclicity is invariant under isomorphisms of abelian varieties. -/
theorem isIsogenyClassCyclic_congr {A B : AbelianVariety K} (e : A ≅ B) :
    A.IsIsogenyClassCyclic ↔ B.IsIsogenyClassCyclic :=
  ⟨fun h C hBC ↦ h C ((AreIsogenous.of_iso e).trans hBC),
   fun h C hAC ↦ h C ((AreIsogenous.of_iso e.symm).trans hAC)⟩

/-- Isogeny-class `ℓ`-cyclicity is invariant under isomorphisms of abelian varieties. -/
theorem isIsogenyClassLCyclic_congr {ℓ : ℕ} {A B : AbelianVariety K} (e : A ≅ B) :
    A.IsIsogenyClassLCyclic ℓ ↔ B.IsIsogenyClassLCyclic ℓ :=
  ⟨fun h C hBC ↦ h C ((AreIsogenous.of_iso e).trans hBC),
   fun h C hAC ↦ h C ((AreIsogenous.of_iso e.symm).trans hAC)⟩

/-- **Base-change permanence for cyclicity:** if `A.baseChange L` is cyclic, then `A` is cyclic. -/
theorem IsCyclic.of_baseChange {A : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
    (h : (A.baseChange L).IsCyclic) : A.IsCyclic :=
  @isAddCyclic_of_injective _ _ _ _ h (RationalPoints.baseChangeMap A L)
    (RationalPoints.baseChangeMap_injective A L)

/-- **Base-change permanence for `ℓ`-cyclicity:** if `A.baseChange L` is `ℓ`-cyclic, so is `A`. -/
theorem IsLCyclic.of_baseChange {ℓ : ℕ} {A : AbelianVariety K} {L : Type u}
    [Field L] [Algebra K L] (h : (A.baseChange L).IsLCyclic ℓ) : A.IsLCyclic ℓ :=
  h.of_injective (RationalPoints.baseChangeMap A L) (RationalPoints.baseChangeMap_injective A L)

/-- Every `0`-dimensional abelian variety over `K` is cyclic. -/
theorem isCyclic_of_dim_eq_zero {A : AbelianVariety K} (h : A.dim = 0) : A.IsCyclic := by
  have : IsIso A.toOver.hom := (isIso_toOver_hom_iff A).mpr h
  have : Subsingleton (RationalPoints A) :=
    ⟨fun x y ↦ PointGroup.ext <| Over.OverMorphism.ext <|
      (cancel_mono A.toOver.hom).mp (x.toPoint.w.trans y.toPoint.w.symm)⟩
  rw [isCyclic_iff]; exact inferInstance
end AbelianVarietyCyclicity

/-- The trivial abelian variety `trivial K` is cyclic. -/
theorem isCyclic_trivial (K : Type u) [Field K] : (trivial K).IsCyclic :=
  isCyclic_of_dim_eq_zero (dim_trivial K)

/-- The trivial abelian variety `trivial K` is `ℓ`-cyclic for every `ℓ : ℕ`. -/
theorem isLCyclic_trivial (K : Type u) [Field K] (ℓ : ℕ) : (trivial K).IsLCyclic ℓ :=
  (isCyclic_trivial K).isLCyclic ℓ

/-- The isogeny class of `trivial K` is cyclic. -/
theorem isIsogenyClassCyclic_trivial (K : Type u) [Field K] : (trivial K).IsIsogenyClassCyclic :=
  fun _ hB ↦ isCyclic_of_dim_eq_zero ((AreIsogenous.dim_eq hB).symm.trans (dim_trivial K))

/-- Concrete `[Nontrivial]` positive and negative witnesses over `ZMod 2`: `Y² + Y = X³` yields a
cyclic `1`-dimensional abelian variety `E` with `3` points, while `E × E` has `9` points killed
by `3` and is neither `3`-cyclic, nor cyclic, nor has cyclic isogeny class. -/
theorem exists_f2_elliptic_isCyclic_and_prod_not_isLCyclic_three :
    let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
    ∃ hW : W.IsElliptic,
      let E := @WeierstrassCurve.toAbelianVariety (ZMod 2) _ W hW
      E.IsCyclic ∧ ¬ (E.prod E).IsLCyclic 3 ∧ ¬ (E.prod E).IsCyclic ∧
        ¬ (E.prod E).IsIsogenyClassCyclic := by
  let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
  have hW : W.IsElliptic := by rw [WeierstrassCurve.isElliptic_iff]; decide
  refine ⟨hW, ?_⟩; let E := @WeierstrassCurve.toAbelianVariety (ZMod 2) _ W hW
  have haff : Nat.card {p : ZMod 2 × ZMod 2 // W.toAffine.Equation p.1 p.2} = 2 := by
    let e : {p : ZMod 2 × ZMod 2 // W.toAffine.Equation p.1 p.2} ≃ Bool :=
      { toFun := fun p ↦ decide (p.1.2 = 1)
        invFun := fun b ↦ ⟨(0, if b then 1 else 0), by
          rw [WeierstrassCurve.Affine.equation_iff]; cases b <;> decide⟩
        left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext <| by
          dsimp only; rw [WeierstrassCurve.Affine.equation_iff] at h
          fin_cases x <;> fin_cases y <;>
            simp only [W, Fin.zero_eta, Fin.isValue, Fin.mk_one] at h ⊢ <;>
            first | rfl | exact absurd h (by decide)
        right_inv := fun b ↦ by cases b <;> decide }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  have hcardE : Nat.card (RationalPoints E) = 3 := by
    rw [Nat.card_congr (@toAbelianVarietyRationalPointsAddEquiv (ZMod 2) _ _ W hW).toEquiv]
    let e : W.toAffine.Point ≃
        Option {p : ZMod 2 × ZMod 2 // W.toAffine.Equation p.1 p.2} :=
      { toFun := fun | .zero => none | .some (x := x) (y := y) h => some ⟨(x, y), h.1⟩
        invFun := fun
          | none => .zero
          | some ⟨(x, y), h⟩ => .some (x := x) (y := y) ((W.toAffine.nonsingular_iff x y).mpr
              ⟨h, Or.inr (by
                change y ≠ -y - (0 : ZMod 2) * x - 1; intro heq; rw [zero_mul, sub_zero] at heq
                have h2 := congrArg (· + y) heq
                rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul,
                  sub_eq_add_neg, add_right_comm, neg_add_cancel, zero_add] at h2
                exact one_ne_zero (neg_eq_zero.mp h2.symm))⟩)
        left_inv := fun P ↦ by cases P <;> rfl
        right_inv := fun | none => rfl | some ⟨⟨_, _⟩, _⟩ => rfl }
    have : Fintype {p : ZMod 2 × ZMod 2 // W.toAffine.Equation p.1 p.2} := Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card, haff]
  have hcycE : E.IsCyclic := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact isAddCyclic_of_prime_card (p := 3) hcardE
  have hnot3 : ¬ (E.prod E).IsLCyclic 3 := fun h3 ↦ by
    have : Finite (RationalPoints E) := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype (RationalPoints E) := Fintype.ofFinite _
    have hle := (isAddLCyclic_iff_card_ker_nsmul_le _ Nat.prime_three).mp
      ((AddEquiv.isAddLCyclic_iff (rationalPointsProdAddEquiv E E)).mp h3)
    have htop : AddSubgroup.torsionBy (RationalPoints E × RationalPoints E) ((3 : ℕ) : ℤ) = ⊤ := by
      ext ⟨x, y⟩; simp only [AddSubgroup.mem_top, iff_true]; rw [AddSubgroup.torsionBy.nsmul_iff]
      have hF : Fintype.card (RationalPoints E) = 3 := by rw [← Nat.card_eq_fintype_card, hcardE]
      exact Prod.ext (hF ▸ card_nsmul_eq_zero) (hF ▸ card_nsmul_eq_zero)
    have hcard9 : Nat.card (AddSubgroup.torsionBy (RationalPoints E × RationalPoints E)
        ((3 : ℕ) : ℤ)) = 9 := by rw [htop, AddSubgroup.card_top, Nat.card_prod, hcardE]
    omega
  have hnotC : ¬ (E.prod E).IsCyclic := fun h ↦ hnot3 (h.isLCyclic 3)
  exact ⟨hcycE, hnot3, hnotC, fun h ↦ hnotC h.isCyclic⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
