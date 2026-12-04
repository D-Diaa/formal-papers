module

public import PaperLib.Analysis.Polynomial.Stable.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Bivariate Linear Extensions and the Univariate Borcea–Brändén Symbol Theorem

This module formalizes canonical bivariate coefficient extensions of linear maps on bounded-degree
polynomial spaces `Polynomial.degreeLE ℂ m`, the Borcea–Brändén algebraic symbol
`G_T(z, w) = T̃((z + w)^m)`, iterated polar-derivative duality on `(z + w)^m`, the complete complex
analytic proof of the univariate Borcea–Brändén symbol theorem via strict lower-half-plane
degree-`m` approximants and Hurwitz's theorem, the closed-form symbol identity for
constant-coefficient differential operators, and sharpness counterexamples under standard Lean
axioms.

## Main declarations

* `PaperLib.Polynomial.X_pow_mem_degreeLE`,
  `PaperLib.MvPolynomial.X_zero_pow_mul_X_one_pow_mem_restrictDegree`,
  `PaperLib.MvPolynomial.le_of_X_zero_pow_mul_X_one_pow_mem_restrictDegree`,
  `PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree`: bounded-degree submodule membership lemmas
  for univariate monomials, bivariate monomials, and binomial powers `(X 0 + X 1) ^ d`.
* `PaperLib.Polynomial.bivariateCoeffLift`, `PaperLib.Polynomial.bivariateExtend`,
  `PaperLib.Polynomial.borceaBrandenSymbol`: the bivariate coefficient lift `T̃`, its restricted
  endomorphism `T̄` on `MvPolynomial.restrictDegree (Fin 2) ℂ m`, and the Borcea–Brändén algebraic
  symbol `G_T(z, w) = T̃((z + w)^m)`.
* `PaperLib.Polynomial.iterPolarDeriv_C_add_X_pow`,
  `PaperLib.Polynomial.iterPolarDeriv_slice_borceaBrandenSymbol`: iterated polar-derivative
  evaluation on `(C z + X) ^ m` and on univariate slices of `G_T`.
* `PaperLib.Polynomial.isUpperHalfPlaneStableOrZero_of_borceaBrandenSymbol`,
  `PaperLib.Polynomial.isUpperHalfPlaneStable_or_eq_zero_of_borceaBrandenSymbol`,
  `PaperLib.Polynomial.isUpperHalfPlaneStable_or_eq_zero_of_bivariateExtend`: the univariate
  Borcea–Brändén symbol theorem (`PaperLib.Polynomial.IsUpperHalfPlaneStableOrZero` preservation
  and stability-or-zero dichotomy).
* `PaperLib.Polynomial.sumIterateDerivativeEnd`,
  `PaperLib.Polynomial.borceaBrandenSymbol_sum_iterate_derivative`,
  `PaperLib.Polynomial.exists_bivariateExtend_stable_and_apply_eq_zero`,
  `PaperLib.Polynomial.exists_bivariateExtend_pow_lt_stable_not_preserves`: closed-form symbol of
  constant-coefficient differential operators and sharpness witnesses for the zero-polynomial
  clause and matching symbol exponent `m`.

## References

* J. Borcea and P. Brändén, *The Lee-Yang and Pólya-Schur programs. I. Linear operators preserving
  stability*, Invent. Math. **177** (2009), no. 3, 541–569, `doi:10.1007/s00222-009-0189-3`.
* J. Borcea and P. Brändén, *The Lee-Yang and Pólya-Schur programs. II. Theory of stable
  polynomials and applications*, Comm. Pure Appl. Math. **62** (2009), no. 12, 1595–1631,
  `doi:10.1002/cpa.20295`.
* J. Borcea and P. Brändén, *Pólya–Schur master theorems for circular domains and their
  boundaries*, Ann. of Math. (2) **170** (2009), no. 1, 465–492, `doi:10.4007/annals.2009.170.465`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  ISBN 9780198534938.
* S. Lang, *Real and Functional Analysis*, Springer, 1993, `doi:10.1007/978-1-4612-0897-6`.
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- For `k ≤ m`, the monomial `X ^ k : R[X]` belongs to `Polynomial.degreeLE R m`. -/
theorem X_pow_mem_degreeLE {R : Type*} [Semiring R] {m k : ℕ} (hk : k ≤ m) :
    (X ^ k : R[X]) ∈ _root_.Polynomial.degreeLE R m :=
  mem_degreeLE.mpr ((degree_X_pow_le k).trans (WithBot.coe_le_coe.mpr hk))

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-- For `k ≤ m` and `l ≤ m`, the bivariate monomial `X 0 ^ k * X 1 ^ l` belongs to
`MvPolynomial.restrictDegree (Fin 2) R m`. -/
theorem X_zero_pow_mul_X_one_pow_mem_restrictDegree {R : Type*} [CommSemiring R] {m k l : ℕ}
    (hk : k ≤ m) (hl : l ≤ m) :
    (X 0 ^ k * X 1 ^ l : MvPolynomial (Fin 2) R) ∈ restrictDegree (Fin 2) R m := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, mem_restrictDegree]
  intro s hs i
  have hs_eq : s = Finsupp.single (0 : Fin 2) k + Finsupp.single 1 l :=
    Finset.mem_singleton.mp (support_monomial_subset hs)
  subst hs_eq
  fin_cases i
  · simpa using hk
  · simpa using hl

/-- Over a nontrivial commutative semiring `R`, if `X 0 ^ k * X 1 ^ l` belongs to
`MvPolynomial.restrictDegree (Fin 2) R m`, then `k ≤ m` and `l ≤ m`. -/
theorem le_of_X_zero_pow_mul_X_one_pow_mem_restrictDegree {R : Type*} [CommSemiring R]
    [Nontrivial R] {m k l : ℕ}
    (hkl : (X 0 ^ k * X 1 ^ l : MvPolynomial (Fin 2) R) ∈ restrictDegree (Fin 2) R m) :
    k ≤ m ∧ l ≤ m := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    mem_restrictDegree] at hkl
  set d : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 l
  have hmem : d ∈ (monomial d (1 : R)).support := by
    rw [mem_support_iff, coeff_monomial]
    simp
  exact ⟨by simpa [d] using hkl d hmem 0, by simpa [d] using hkl d hmem 1⟩

/-- For `d ≤ m`, the binomial power `(X 0 + X 1) ^ d` belongs to
`MvPolynomial.restrictDegree (Fin 2) R m`. -/
theorem add_X_pow_mem_restrictDegree {R : Type*} [CommSemiring R] (m d : ℕ) (hd : d ≤ m) :
    ((X 0 + X 1) ^ d : MvPolynomial (Fin 2) R) ∈ restrictDegree (Fin 2) R m := by
  rw [add_pow]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hkm : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [← nsmul_eq_mul']
  exact nsmul_mem
    (X_zero_pow_mul_X_one_pow_mem_restrictDegree (hkm.trans hd) ((Nat.sub_le d k).trans hd)) _

end PaperLib.MvPolynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

section BivariateExtensionAndSymbol

private lemma X_zero_pow_mul_X_one_pow_eq_monomial (k l : ℕ) :
    (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k, l]) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]
  apply congrArg (fun d ↦ MvPolynomial.monomial d (1 : ℂ))
  ext i
  fin_cases i <;> simp

/-- The canonical bivariate coefficient extension `T̃` of a `ℂ`-linear map
`T : Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]`, sending `F ∈ MvPolynomial.restrictDegree (Fin 2) ℂ m`
to the bivariate polynomial obtained by applying `T` to each `X 0 ^ k` (`0 ≤ k ≤ m`) while keeping
`X 1 ^ l` (`0 ≤ l ≤ m`) fixed. -/
noncomputable def bivariateCoeffLift (m : ℕ) :
    (_root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]) →ₗ[ℂ]
      (MvPolynomial.restrictDegree (Fin 2) ℂ m →ₗ[ℂ] MvPolynomial (Fin 2) ℂ) where
  toFun T :=
    { toFun F :=
        ∑ k ∈ (Finset.range (m + 1)).attach,
          ∑ l ∈ Finset.range (m + 1),
            MvPolynomial.C
              (MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm ![k.1, l]) F.1) *
              (_root_.Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
                (T ⟨X ^ k.1,
                  X_pow_mem_degreeLE (Nat.le_of_lt_succ (Finset.mem_range.mp k.2))⟩) *
                MvPolynomial.X 1 ^ l)
      map_add' F G := by
        simp only [Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' c F := by
        simp only [SetLike.val_smul, LinearMap.map_smul, smul_eq_mul, map_mul, RingHom.id_apply]
        simp_rw [MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring }
  map_add' T₁ T₂ := by
    ext F : 1
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul, mul_add,
      Finset.sum_add_distrib]
  map_smul' c T := by
    ext F : 1
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, map_smul,
      MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Unfolding formula for `PaperLib.Polynomial.bivariateCoeffLift`. -/
theorem bivariateCoeffLift_def (m : ℕ) (T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X])
    (F : MvPolynomial.restrictDegree (Fin 2) ℂ m) :
    bivariateCoeffLift m T F =
      ∑ k ∈ (Finset.range (m + 1)).attach,
        ∑ l ∈ Finset.range (m + 1),
          MvPolynomial.C
            (MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm ![k.1, l]) F.1) *
            (_root_.Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
              (T ⟨X ^ k.1,
                X_pow_mem_degreeLE (Nat.le_of_lt_succ (Finset.mem_range.mp k.2))⟩) *
              MvPolynomial.X 1 ^ l) := by
  simp only [bivariateCoeffLift, LinearMap.coe_mk, AddHom.coe_mk]

/-- Monomial action of `PaperLib.Polynomial.bivariateCoeffLift`: on `X 0 ^ k * X 1 ^ l` in
`MvPolynomial.restrictDegree (Fin 2) ℂ m`, `bivariateCoeffLift m T` evaluates to
`Polynomial.aeval (MvPolynomial.X 0) (T ⟨X ^ k, ...⟩) * MvPolynomial.X 1 ^ l`. -/
@[simp, grind =]
theorem bivariateCoeffLift_X_pow_mul_X_pow (m : ℕ)
    (T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]) (k l : ℕ)
    (hkl : (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l : MvPolynomial (Fin 2) ℂ) ∈
      MvPolynomial.restrictDegree (Fin 2) ℂ m) :
    bivariateCoeffLift m T ⟨MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l, hkl⟩ =
      _root_.Polynomial.aeval (MvPolynomial.X 0)
        (T ⟨X ^ k, X_pow_mem_degreeLE
          (PaperLib.MvPolynomial.le_of_X_zero_pow_mul_X_one_pow_mem_restrictDegree hkl).1⟩) *
        MvPolynomial.X 1 ^ l := by
  rcases PaperLib.MvPolynomial.le_of_X_zero_pow_mul_X_one_pow_mem_restrictDegree hkl with ⟨hk, hl⟩
  rw [bivariateCoeffLift_def]
  simp only [MvPolynomial.lcoeff_apply, X_zero_pow_mul_X_one_pow_eq_monomial,
    MvPolynomial.coeff_monomial]
  have heq_iff : ∀ k' l' : ℕ,
      Finsupp.equivFunOnFinite.symm ![k, l] = Finsupp.equivFunOnFinite.symm ![k', l'] ↔
        k = k' ∧ l = l' := fun k' l' ↦ by
    rw [Equiv.apply_eq_iff_eq]
    exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  simp_rw [heq_iff]
  have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hl_mem : l ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
  rw [Finset.sum_eq_single ⟨k, hk_mem⟩]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      simp [Ne.symm hl']
    · intro hl_not
      exact False.elim (hl_not hl_mem)
  · rintro ⟨k', hk'⟩ _ hk_ne
    have hkne : k ≠ k' := fun h ↦ hk_ne (Subtype.ext h.symm)
    simp [hkne]
  · intro hk_not
    exact False.elim (hk_not (Finset.mem_attach _ ⟨k, hk_mem⟩))

private lemma eq_sum_fin_coeff_smul {m : ℕ} {q : ℂ[X]}
    (hq : q ∈ _root_.Polynomial.degreeLE ℂ m) :
    q = ∑ j : Fin (m + 1), q.coeff j • (X ^ (j : ℕ) : ℂ[X]) := by
  ext n
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hn : n ≤ m
  · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hn⟩]
    · simp
    · rintro ⟨j, hj⟩ _ hne
      have hnj : n ≠ j := fun h ↦ hne (Fin.ext h.symm)
      simp [hnj]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · have hq0 : q.coeff n = 0 :=
      coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt (mem_degreeLE.mp hq) (WithBot.coe_lt_coe.mpr (Nat.lt_of_not_ge hn)))
    rw [hq0, eq_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := j.2
    have hnj : n ≠ (j : ℕ) := by omega
    simp [hnj]

private lemma degreeLE_eq_sum_fin_coeff_smul {m : ℕ} (f : _root_.Polynomial.degreeLE ℂ m) :
    f = ∑ j : Fin (m + 1),
      (f : ℂ[X]).coeff j • ⟨X ^ (j : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ j.2)⟩ := by
  ext1
  simpa [Submodule.coe_sum] using eq_sum_fin_coeff_smul f.2

/-- For any endomorphism `T` of `Polynomial.degreeLE ℂ m`, `bivariateCoeffLift m` of
`(Polynomial.degreeLE ℂ m).subtype.comp T` maps `MvPolynomial.restrictDegree (Fin 2) ℂ m` into
itself. -/
theorem bivariateCoeffLift_mem_restrictDegree (m : ℕ)
    (T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ m))
    (F : MvPolynomial.restrictDegree (Fin 2) ℂ m) :
    bivariateCoeffLift m ((_root_.Polynomial.degreeLE ℂ m).subtype.comp T) F ∈
      MvPolynomial.restrictDegree (Fin 2) ℂ m := by
  rw [bivariateCoeffLift_def]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l hl ↦ ?_
  have hlm : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  set g : _root_.Polynomial.degreeLE ℂ m :=
    T ⟨X ^ k.1, X_pow_mem_degreeLE (Nat.le_of_lt_succ (Finset.mem_range.mp k.2))⟩
  have hg_sum : (g : ℂ[X]) = ∑ j : Fin (m + 1), (g : ℂ[X]).coeff j • (X ^ (j : ℕ) : ℂ[X]) :=
    eq_sum_fin_coeff_smul g.2
  change MvPolynomial.C _ * (_root_.Polynomial.aeval (MvPolynomial.X 0) (g : ℂ[X]) *
    MvPolynomial.X 1 ^ l) ∈ MvPolynomial.restrictDegree (Fin 2) ℂ m
  rw [← MvPolynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [hg_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [map_smul, map_pow, aeval_X, smul_mul_assoc]
  exact Submodule.smul_mem _ _
    (PaperLib.MvPolynomial.X_zero_pow_mul_X_one_pow_mem_restrictDegree
      (Nat.le_of_lt_succ j.2) hlm)

/-- Restricted bivariate linear extension `T̄` of a linear endomorphism
`T : Module.End ℂ (Polynomial.degreeLE ℂ m)`, bundled as a `ℂ`-linear map into
`Module.End ℂ (MvPolynomial.restrictDegree (Fin 2) ℂ m)`. -/
noncomputable def bivariateExtend (m : ℕ) :
    Module.End ℂ (_root_.Polynomial.degreeLE ℂ m) →ₗ[ℂ]
      Module.End ℂ (MvPolynomial.restrictDegree (Fin 2) ℂ m) where
  toFun T :=
    LinearMap.codRestrict (MvPolynomial.restrictDegree (Fin 2) ℂ m)
      (bivariateCoeffLift m ((_root_.Polynomial.degreeLE ℂ m).subtype.comp T))
      (bivariateCoeffLift_mem_restrictDegree m T)
  map_add' T₁ T₂ := by ext F; simp [LinearMap.comp_add]
  map_smul' c T := by ext F; simp [LinearMap.comp_smul]

/-- Unfolding equation for `PaperLib.Polynomial.bivariateExtend` on `T` and `F`. -/
theorem bivariateExtend_def (m : ℕ) (T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ m))
    (F : MvPolynomial.restrictDegree (Fin 2) ℂ m) :
    bivariateExtend m T F =
      ⟨bivariateCoeffLift m ((_root_.Polynomial.degreeLE ℂ m).subtype.comp T) F,
        bivariateCoeffLift_mem_restrictDegree m T F⟩ := by
  ext1
  simp only [bivariateExtend, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.codRestrict_apply]

/-- Coercing `bivariateExtend m T F` to `MvPolynomial (Fin 2) ℂ` agrees with
`bivariateCoeffLift m ((Polynomial.degreeLE ℂ m).subtype.comp T) F`. -/
@[simp, grind =]
theorem coe_bivariateExtend_apply (m : ℕ) (T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ m))
    (F : MvPolynomial.restrictDegree (Fin 2) ℂ m) :
    (bivariateExtend m T F : MvPolynomial (Fin 2) ℂ) =
      bivariateCoeffLift m ((_root_.Polynomial.degreeLE ℂ m).subtype.comp T) F :=
  congrArg Subtype.val (bivariateExtend_def m T F)

/-- Action of `PaperLib.Polynomial.bivariateExtend` on a bounded-degree monomial
`X 0 ^ k * X 1 ^ l`. -/
@[grind =]
theorem coe_bivariateExtend_X_pow_mul_X_pow (m : ℕ)
    (T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ m)) (k l : ℕ)
    (hkl : (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l : MvPolynomial (Fin 2) ℂ) ∈
      MvPolynomial.restrictDegree (Fin 2) ℂ m) :
    ((bivariateExtend m T ⟨MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l, hkl⟩ :
        MvPolynomial.restrictDegree (Fin 2) ℂ m) : MvPolynomial (Fin 2) ℂ) =
      _root_.Polynomial.aeval (MvPolynomial.X 0)
        (T ⟨X ^ k, X_pow_mem_degreeLE
          (PaperLib.MvPolynomial.le_of_X_zero_pow_mul_X_one_pow_mem_restrictDegree hkl).1⟩ :
          ℂ[X]) *
        MvPolynomial.X 1 ^ l := by
  simp

/-- The **Borcea–Brändén algebraic symbol** `G_T(z, w) = T̃((z + w)^m)` of a `ℂ`-linear map
`T : Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]`. -/
noncomputable def borceaBrandenSymbol (m : ℕ) (T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]) :
    MvPolynomial (Fin 2) ℂ :=
  bivariateCoeffLift m T
    ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ m,
      PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree m m le_rfl⟩

/-- Unfolding equation for `PaperLib.Polynomial.borceaBrandenSymbol`. -/
theorem borceaBrandenSymbol_def (m : ℕ) (T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]) :
    borceaBrandenSymbol m T =
      bivariateCoeffLift m T
        ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ m,
          PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree m m le_rfl⟩ := by
  simp only [borceaBrandenSymbol]

/-- Explicit binomial expansion of `PaperLib.Polynomial.borceaBrandenSymbol` indexed over
`(Finset.range (m + 1)).attach`. -/
theorem borceaBrandenSymbol_eq_sum (m : ℕ) (T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]) :
    borceaBrandenSymbol m T =
      ∑ k ∈ (Finset.range (m + 1)).attach,
        MvPolynomial.C (m.choose k.1 : ℂ) *
          _root_.Polynomial.aeval (MvPolynomial.X 0)
            (T ⟨X ^ k.1,
              X_pow_mem_degreeLE (Nat.le_of_lt_succ (Finset.mem_range.mp k.2))⟩) *
          MvPolynomial.X 1 ^ (m - k.1) := by
  have hpow :
      (⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ m,
          PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree m m le_rfl⟩ :
          MvPolynomial.restrictDegree (Fin 2) ℂ m) =
        ∑ k ∈ (Finset.range (m + 1)).attach,
          (m.choose k.1 : ℂ) •
            ⟨MvPolynomial.X 0 ^ k.1 * MvPolynomial.X 1 ^ (m - k.1),
              PaperLib.MvPolynomial.X_zero_pow_mul_X_one_pow_mem_restrictDegree
                (Nat.le_of_lt_succ (Finset.mem_range.mp k.2)) (Nat.sub_le m k.1)⟩ := by
    ext1
    dsimp only
    rw [Submodule.coe_sum, add_pow, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [MvPolynomial.smul_eq_C_mul, mul_comm]
  rw [borceaBrandenSymbol_def, hpow, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, bivariateCoeffLift_X_pow_mul_X_pow, MvPolynomial.smul_eq_C_mul, mul_assoc]

/-- Explicit binomial expansion of `PaperLib.Polynomial.borceaBrandenSymbol` indexed over
`Fin (m + 1)`. -/
theorem borceaBrandenSymbol_eq_sum_fin (m : ℕ) (T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]) :
    borceaBrandenSymbol m T =
      ∑ k : Fin (m + 1),
        MvPolynomial.C (m.choose k : ℂ) *
          _root_.Polynomial.aeval (MvPolynomial.X 0)
            (T ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩) *
          MvPolynomial.X 1 ^ (m - (k : ℕ)) := by
  rw [borceaBrandenSymbol_eq_sum]
  refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_range.mp k.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ h ↦ Subtype.ext (Fin.ext_iff.mp h))
    (fun j _ ↦ ⟨⟨j.1, Finset.mem_range.mpr j.2⟩, Finset.mem_attach _ _, rfl⟩) fun _ _ ↦ rfl

/-- Evaluating `bivariateExtend m T` on `(X 0 + X 1) ^ m` agrees with `borceaBrandenSymbol` of
`(Polynomial.degreeLE ℂ m).subtype.comp T`. -/
theorem coe_bivariateExtend_add_pow (m : ℕ) (T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ m)) :
    (bivariateExtend m T
        ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ m,
          PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree m m le_rfl⟩ :
        MvPolynomial (Fin 2) ℂ) =
      borceaBrandenSymbol m ((_root_.Polynomial.degreeLE ℂ m).subtype.comp T) := by
  rw [coe_bivariateExtend_apply, borceaBrandenSymbol_def]

end BivariateExtensionAndSymbol

section IteratedPolarBinomial

/-- Applying `PaperLib.Polynomial.iterPolarDeriv rs` to the binomial power `(C z + X) ^ rs.length`
produces the constant polynomial `C (rs.length.factorial * ∏ r ∈ rs, (z - r))`. -/
theorem iterPolarDeriv_C_add_X_pow (rs : List ℂ) (z : ℂ) :
    iterPolarDeriv rs ((C z + X) ^ rs.length) =
      C ((rs.length.factorial : ℂ) * (rs.map fun r ↦ z - r).prod) := by
  induction rs with
  | nil => simp
  | cons r tail ih =>
    rw [iterPolarDeriv_cons_apply, List.length_cons]
    set m := tail.length
    have hstep :
        polarDeriv (m + 1) (-r) ((C z + X) ^ (m + 1)) =
          (((m + 1 : ℕ) : ℂ) * (z - r)) • ((C z + X) ^ m) := by
      rw [polarDeriv_apply, derivative_pow, derivative_add, derivative_C, derivative_X, zero_add,
        mul_one, pow_succ, Nat.add_sub_cancel, smul_eq_C_mul, C_mul, C_sub, C_neg, C_eq_natCast]
      ring
    rw [hstep, map_smul, ih, smul_eq_C_mul, ← C_mul]
    apply congrArg C
    rw [Nat.factorial_succ, List.map_cons, List.prod_cons]
    push_cast
    ring

private lemma aeval_C_eq_C_eval (z₀ : ℂ) (q : ℂ[X]) :
    _root_.Polynomial.aeval (C z₀ : ℂ[X]) q = C (q.eval z₀) := by
  induction q using _root_.Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp [C_mul, C_pow]

private lemma aeval_slice_borceaBrandenSymbol (m : ℕ)
    (T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]) (z₀ : ℂ) :
    MvPolynomial.aeval ![C z₀, X] (borceaBrandenSymbol m T) =
      ∑ k : Fin (m + 1),
        ((m.choose k : ℂ) *
            (T ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩).eval z₀) •
          (X ^ (m - (k : ℕ)) : ℂ[X]) := by
  rw [borceaBrandenSymbol_eq_sum_fin, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval ![C z₀, X]
  have haeval :
      φ (_root_.Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
          (T ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩)) =
        C ((T ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩).eval z₀) := by
    rw [← _root_.Polynomial.aeval_algHom_apply φ]
    have hφ0 : φ (MvPolynomial.X (0 : Fin 2)) = C z₀ := by simp [φ]
    rw [hφ0, aeval_C_eq_C_eval]
  change φ _ = _
  rw [map_mul, map_mul, haeval, show φ (MvPolynomial.C (m.choose k : ℂ)) = C (m.choose k : ℂ) by
    simp [φ], show φ (MvPolynomial.X 1 ^ (m - (k : ℕ))) = X ^ (m - (k : ℕ)) by
    simp [φ]]
  rw [smul_eq_C_mul, C_mul, mul_assoc]

/-- **Iterated Polar-Derivative Duality on Univariate Slices of `G_T`**: if `p : ℂ[X]` in
`Polynomial.degreeLE ℂ m` factors as `C c * ∏_{j=1}^m (X - C r_j)` (`c ≠ 0`, `rs.length = m`),
then applying `iterPolarDeriv rs` to the slice `w ↦ G_T(z₀, w)` yields the constant polynomial
`C ((m! / c) * (T p).eval z₀)`. -/
theorem iterPolarDeriv_slice_borceaBrandenSymbol {m : ℕ}
    (T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]) {rs : List ℂ} (hlen : rs.length = m)
    {c : ℂ} (hc : c ≠ 0) {p : ℂ[X]} (hp_mem : p ∈ _root_.Polynomial.degreeLE ℂ m)
    (hp_eq : p = C c * (rs.map fun r ↦ X - C r).prod) (z₀ : ℂ) :
    iterPolarDeriv rs (MvPolynomial.aeval ![C z₀, X] (borceaBrandenSymbol m T)) =
      C (((m.factorial : ℂ) / c) * (T ⟨p, hp_mem⟩).eval z₀) := by
  set q₀ : ℂ[X] := MvPolynomial.aeval ![C z₀, X] (borceaBrandenSymbol m T)
  have hq₀_deg : q₀.natDegree ≤ rs.length := by
    rw [hlen, show q₀ = _ from aeval_slice_borceaBrandenSymbol m T z₀]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le m k)
  rw [iterPolarDeriv_eq_C_coeff_zero hq₀_deg]
  congr 1
  set a : Fin (m + 1) → ℂ := fun k ↦
    (m.choose k : ℂ) * (iterPolarDeriv rs (X ^ (m - (k : ℕ)))).coeff 0
  have hpoly_eq :
      (∑ k : Fin (m + 1), a k • ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩ :
          _root_.Polynomial.degreeLE ℂ m) =
        ((m.factorial : ℂ) / c) • ⟨p, hp_mem⟩ := by
    ext1
    apply _root_.Polynomial.funext
    intro z
    rw [Submodule.coe_sum, SetLike.val_smul, eval_finsetSum, eval_smul, smul_eq_mul]
    have hbinom :
        (C z + X : ℂ[X]) ^ m =
          ∑ k : Fin (m + 1), ((m.choose k : ℂ) * z ^ (k : ℕ)) • (X ^ (m - (k : ℕ)) : ℂ[X]) := by
      rw [add_pow, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_C_mul, C_mul, ← C_pow, ← C_eq_natCast]
      ring
    have hiter := congrArg (fun f : ℂ[X] ↦ (iterPolarDeriv rs f).coeff 0) hbinom
    have hrhs :
        (iterPolarDeriv rs ((C z + X) ^ m)).coeff 0 =
          ((m.factorial : ℂ) / c) * p.eval z := by
      rw [← hlen, iterPolarDeriv_C_add_X_pow, coeff_C_zero, hlen, hp_eq, eval_mul, eval_C,
        eval_list_prod, List.map_map]
      have hmap_eq : (List.map (eval z ∘ fun r ↦ X - C r) rs) = rs.map fun r ↦ z - r := by
        refine List.map_congr_left fun r _ ↦ ?_
        simp
      rw [hmap_eq]
      field_simp [hc]
    rw [← hrhs, hiter, map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [SetLike.val_smul, eval_smul, eval_pow, eval_X, smul_eq_mul, map_smul,
      AddMonoidAlgebra.coeff_smul_apply, a]
    ring
  have hT_eq := congrArg (fun f : _root_.Polynomial.degreeLE ℂ m ↦ (T f).eval z₀) hpoly_eq
  rw [map_sum, eval_finsetSum, map_smul, eval_smul, smul_eq_mul] at hT_eq
  rw [show q₀ = _ from aeval_slice_borceaBrandenSymbol m T z₀, map_sum, finsetSum_coeff, ← hT_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, eval_smul, smul_eq_mul, a]
  ring

end IteratedPolarBinomial

section BorceaBrandenTheorem

private lemma eq_zero_of_borceaBrandenSymbol_eq_zero {m : ℕ}
    {T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]} (hG : borceaBrandenSymbol m T = 0) :
    T = 0 := by
  have hbasis : ∀ j : Fin (m + 1),
      T ⟨X ^ (j : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ j.2)⟩ = 0 := fun j ↦ by
    apply _root_.Polynomial.funext
    intro z
    rw [eval_zero]
    have hslice : MvPolynomial.aeval ![C z, X] (borceaBrandenSymbol m T) = 0 := by
      rw [hG, map_zero]
    rw [aeval_slice_borceaBrandenSymbol] at hslice
    have hc0 := congrArg (fun q : ℂ[X] ↦ q.coeff (m - (j : ℕ))) hslice
    rw [finsetSum_coeff, coeff_zero] at hc0
    rw [Finset.sum_eq_single j] at hc0
    · rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow_self, smul_eq_mul, mul_one,
        mul_eq_zero] at hc0
      have hchoose : (m.choose j : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ j.2)).ne'
      exact hc0.resolve_left hchoose
    · intro k _ hkj
      have hsub_ne : m - (j : ℕ) ≠ m - (k : ℕ) := by
        have h1 : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.2
        have h2 : (k : ℕ) ≤ m := Nat.le_of_lt_succ k.2
        intro hsub
        exact hkj (Fin.ext (by omega))
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow]
      simp [hsub_ne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j))
  ext f : 1
  rw [LinearMap.zero_apply, degreeLE_eq_sum_fin_coeff_smul f, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, hbasis j, smul_zero]

private lemma isUpperHalfPlaneStable_of_strict_roots {m : ℕ}
    {T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]}
    (hG : PaperLib.MvPolynomial.IsUpperHalfPlaneStable (borceaBrandenSymbol m T))
    {p : _root_.Polynomial.degreeLE ℂ m} (hp0 : (p : ℂ[X]) ≠ 0) (hdeg : (p : ℂ[X]).natDegree = m)
    (hroots : ∀ r ∈ (p : ℂ[X]).roots, r.im < 0) :
    IsUpperHalfPlaneStable (T p) := by
  intro z₀ hz₀
  have hsp : (p : ℂ[X]).Splits := IsAlgClosed.splits (p : ℂ[X])
  set rs : List ℂ := (p : ℂ[X]).roots.toList
  set c : ℂ := (p : ℂ[X]).leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hlen : rs.length = m := by
    rw [Multiset.length_toList, ← hsp.natDegree_eq_card_roots, hdeg]
  have hp_eq : (p : ℂ[X]) = C c * (rs.map fun r ↦ X - C r).prod := by
    have hprod : (rs.map fun r ↦ X - C r).prod = ((p : ℂ[X]).roots.map (X - C ·)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [hprod]
    exact hsp.eq_prod_roots
  have hrs : ∀ r ∈ rs, r.im < 0 := fun r hr ↦ hroots r (Multiset.mem_toList.mp hr)
  set q₀ : ℂ[X] := MvPolynomial.aeval ![C z₀, X] (borceaBrandenSymbol m T)
  have hq₀_stable : IsUpperHalfPlaneStable q₀ := hG.aeval_fin_two_left hz₀
  have hq₀_deg : q₀.natDegree ≤ rs.length := by
    rw [hlen, show q₀ = _ from aeval_slice_borceaBrandenSymbol m T z₀]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le m k)
  have hiter_stable : IsUpperHalfPlaneStable (iterPolarDeriv rs q₀) :=
    hq₀_stable.iterPolarDeriv hrs hq₀_deg
  rw [iterPolarDeriv_slice_borceaBrandenSymbol T hlen hc p.2 hp_eq z₀,
    isUpperHalfPlaneStable_C_iff] at hiter_stable
  exact right_ne_zero_of_mul hiter_stable

private noncomputable def shiftEps (n : ℕ) : ℂ :=
  Complex.ofReal (((n : ℝ) + 1)⁻¹) * Complex.I

private lemma shiftEps_im (n : ℕ) : (shiftEps n).im = ((n : ℝ) + 1)⁻¹ := by
  dsimp [shiftEps]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma shiftEps_im_pos (n : ℕ) : 0 < (shiftEps n).im := by
  rw [shiftEps_im]
  positivity

private lemma shiftEps_ne_zero (n : ℕ) : shiftEps n ≠ 0 := by
  intro h
  have him := shiftEps_im_pos n
  simp [h] at him

private lemma tendsto_shiftEps : Filter.Tendsto shiftEps Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have hcomp : Filter.Tendsto (fun n : ℕ ↦ Complex.ofReal (((n : ℝ) + 1)⁻¹))
      Filter.atTop (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hmul := hcomp.mul_const Complex.I
  rw [zero_mul] at hmul
  exact hmul

private noncomputable def perturbFamily (m : ℕ) (q : ℂ[X]) (w : ℂ) : ℂ[X] :=
  (1 - C w * X) ^ (m - q.natDegree) * q.comp (X + C w)

private lemma perturbFamily_zero (m : ℕ) (q : ℂ[X]) : perturbFamily m q 0 = q := by
  simp [perturbFamily]

private lemma perturbFamily_shiftEps_spec {m : ℕ} {q : ℂ[X]}
    (hq : IsUpperHalfPlaneStable q) (hd : q.natDegree ≤ m) (n : ℕ) :
    let qn := perturbFamily m q (shiftEps n)
    qn ≠ 0 ∧ qn.natDegree = m ∧ qn ∈ _root_.Polynomial.degreeLE ℂ m ∧
      ∀ r ∈ qn.roots, r.im < 0 := by
  dsimp only
  set w := shiftEps n
  have hw_ne : w ≠ 0 := shiftEps_ne_zero n
  have hq0 : q ≠ 0 := hq.ne_zero
  have hlin_deg : (1 - C w * X : ℂ[X]).natDegree = 1 := by
    have h1 : (1 - C w * X : ℂ[X]) = C (-w) * X + C 1 := by simp [sub_eq_add_neg, add_comm]
    rw [h1, natDegree_add_C, natDegree_mul_X (by simp [hw_ne]), natDegree_C, zero_add]
  have hlin_ne : (1 - C w * X : ℂ[X]) ≠ 0 := fun h0 ↦ by simp [h0] at hlin_deg
  have hpow_ne : (1 - C w * X : ℂ[X]) ^ (m - q.natDegree) ≠ 0 := pow_ne_zero _ hlin_ne
  have hpow_deg : ((1 - C w * X : ℂ[X]) ^ (m - q.natDegree)).natDegree = m - q.natDegree := by
    rw [natDegree_pow, hlin_deg, mul_one]
  have hcomp_ne : q.comp (X + C w) ≠ 0 := fun h0 ↦ hq0 <| _root_.Polynomial.funext fun z ↦ by
    have hev := congrArg (eval (z - w)) h0
    simpa [eval_comp] using hev
  have hcomp_deg : (q.comp (X + C w)).natDegree = q.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hqn_ne : perturbFamily m q w ≠ 0 := mul_ne_zero hpow_ne hcomp_ne
  have hqn_deg : (perturbFamily m q w).natDegree = m := by
    rw [perturbFamily, natDegree_mul hpow_ne hcomp_ne, hpow_deg, hcomp_deg, Nat.sub_add_cancel hd]
  have hqn_mem : perturbFamily m q w ∈ _root_.Polynomial.degreeLE ℂ m :=
    mem_degreeLE.mpr (degree_le_natDegree.trans (by simp [hqn_deg]))
  refine ⟨hqn_ne, hqn_deg, hqn_mem, fun r hr ↦ ?_⟩
  have hev : (perturbFamily m q w).eval r = 0 := (mem_roots hqn_ne).mp hr
  rw [perturbFamily, eval_mul, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_comp,
    eval_add, eval_X, eval_C, mul_eq_zero] at hev
  rcases hev with hpow0 | hqr0
  · have h1 : 1 - w * r = 0 := eq_zero_of_pow_eq_zero hpow0
    have hwr : w * r = 1 := (sub_eq_zero.mp h1).symm
    have hr_eq : r = -Complex.ofReal ((n : ℝ) + 1) * Complex.I := by
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hw_inv : (-Complex.ofReal ((n : ℝ) + 1) * Complex.I) * w = 1 := by
        dsimp only [w, shiftEps]
        calc
          (-Complex.ofReal ((n : ℝ) + 1) * Complex.I) *
              (Complex.ofReal (((n : ℝ) + 1)⁻¹) * Complex.I)
              = -(Complex.ofReal ((n : ℝ) + 1) * Complex.ofReal (((n : ℝ) + 1)⁻¹)) *
                  (Complex.I * Complex.I) := by ring
          _ = 1 := by
            rw [Complex.I_mul_I, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one]
            ring
      calc
        r = ((-Complex.ofReal ((n : ℝ) + 1) * Complex.I) * w) * r := by rw [hw_inv, one_mul]
        _ = (-Complex.ofReal ((n : ℝ) + 1) * Complex.I) * (w * r) := by ring
        _ = -Complex.ofReal ((n : ℝ) + 1) * Complex.I := by rw [hwr, mul_one]
    have hr_im : r.im = -((n : ℝ) + 1) := by
      rw [hr_eq, neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hr_im]
    linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  · have him_le : (r + w).im ≤ 0 := hq.im_le_zero_of_eval_eq_zero hqr0
    rw [Complex.add_im] at him_le
    linarith [shiftEps_im_pos n]

private lemma continuous_sum_apply {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun w ↦ ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_coeff_mul_of_continuous {P₁ P₂ : ℂ → ℂ[X]}
    (h₁ : ∀ k, Continuous fun w ↦ (P₁ w).coeff k)
    (h₂ : ∀ k, Continuous fun w ↦ (P₂ w).coeff k) :
    ∀ k, Continuous fun w ↦ (P₁ w * P₂ w).coeff k := fun k ↦ by
  simp_rw [_root_.Polynomial.coeff_mul]
  exact continuous_sum_apply _ fun ij _ ↦ (h₁ ij.1).mul (h₂ ij.2)

private lemma continuous_coeff_pow_of_continuous {P : ℂ → ℂ[X]}
    (hP : ∀ k, Continuous fun w ↦ (P w).coeff k) (d : ℕ) :
    ∀ k, Continuous fun w ↦ ((P w) ^ d).coeff k := by
  induction d with
  | zero => intro k; simp only [pow_zero]; exact continuous_const
  | succ r ih => intro k; simp_rw [pow_succ]; exact continuous_coeff_mul_of_continuous ih hP k

private lemma continuous_coeff_perturbFamily (m : ℕ) (q : ℂ[X]) (k : ℕ) :
    Continuous fun w : ℂ ↦ (perturbFamily m q w).coeff k := by
  have hC : ∀ j, Continuous fun w : ℂ ↦ (C w : ℂ[X]).coeff j := fun j ↦ by
    simp_rw [coeff_C]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  have h1 : ∀ j, Continuous fun w : ℂ ↦ (1 - C w * X : ℂ[X]).coeff j := fun j ↦ by
    simp_rw [coeff_sub]
    exact continuous_const.sub
      (continuous_coeff_mul_of_continuous hC (fun _ ↦ continuous_const) j)
  have h2 : ∀ j, Continuous fun w : ℂ ↦ (X + C w : ℂ[X]).coeff j := fun j ↦ by
    simp_rw [coeff_add]
    exact continuous_const.add (hC j)
  have hcomp : ∀ j, Continuous fun w : ℂ ↦ (q.comp (X + C w)).coeff j := by
    induction q using _root_.Polynomial.induction_on' with
    | add f g hf hg =>
      intro j
      simp_rw [add_comp, coeff_add]
      exact (hf j).add (hg j)
    | monomial i a =>
      intro j
      simp_rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
      exact continuous_coeff_mul_of_continuous (fun _ ↦ continuous_const)
        (continuous_coeff_pow_of_continuous h2 i) j
  exact continuous_coeff_mul_of_continuous
    (continuous_coeff_pow_of_continuous h1 (m - q.natDegree)) hcomp k

private lemma tendstoUniformlyOn_sum_coeff_mul {ι : Type*} (s : Finset ι)
    (c : ℕ → ι → ℂ) (c₀ : ι → ℂ) (h : ι → ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hc : ∀ i ∈ s, Filter.Tendsto (fun n ↦ c n i) Filter.atTop (nhds (c₀ i)))
    (hh : ∀ i ∈ s, Continuous (h i)) :
    TendstoUniformlyOn (fun n z ↦ ∑ i ∈ s, c n i * h i z)
      (fun z ↦ ∑ i ∈ s, c₀ i * h i z) Filter.atTop K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds.tendstoUniformlyOn_const K
  | insert a t hat ih =>
    have ha_single :
        TendstoUniformlyOn (fun n z ↦ c n a * h a z) (fun z ↦ c₀ a * h a z) Filter.atTop K := by
      obtain ⟨M, hM⟩ :=
        hK.bddAbove_image ((hh a (Finset.mem_insert_self a t)).norm.continuousOn)
      set B : ℝ := max M 1
      have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
      have hB_bound : ∀ z ∈ K, ‖h a z‖ ≤ B := fun z hz ↦
        (hM (Set.mem_image_of_mem _ hz)).trans (le_max_left M 1)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hc_a := Metric.tendsto_nhds.mp (hc a (Finset.mem_insert_self a t)) (ε / B)
        (div_pos hε hB_pos)
      filter_upwards [hc_a] with n hn z hz
      rw [dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm, dist_comm]
      calc
        dist (c n a) (c₀ a) * ‖h a z‖ ≤ dist (c n a) (c₀ a) * B :=
          mul_le_mul_of_nonneg_left (hB_bound z hz) dist_nonneg
        _ < (ε / B) * B := mul_lt_mul_of_pos_right hn hB_pos
        _ = ε := div_mul_cancel₀ ε hB_pos.ne'
    have ht_ih := ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hat]
    exact ha_single.add ht_ih

private lemma eq_zero_of_eval_eq_zero_upperHalfPlane {g : ℂ[X]}
    (hg : ∀ z : ℂ, 0 < z.im → g.eval z = 0) : g = 0 := by
  by_contra hg0
  let f : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ) * Complex.I
  have hf_im : ∀ k : ℕ, (f k).im = (k : ℝ) + 1 := fun k ↦ by simp [f]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have him : (a : ℝ) + 1 = (b : ℝ) + 1 := by rw [← hf_im a, ← hf_im b, hab]
    exact Nat.cast_injective (R := ℝ) (by linarith)
  have hsub : (Finset.range (g.natDegree + 1)).image f ⊆ g.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def]
    exact hg (f k) (by rw [hf_im]; positivity)
  have hcard1 : ((Finset.range (g.natDegree + 1)).image f).card = g.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hcard2 : ((Finset.range (g.natDegree + 1)).image f).card ≤ g.natDegree :=
    (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le g.roots).trans g.card_roots')
  omega

/-- **Univariate Borcea–Brändén Symbol Theorem (Stability-or-Zero Dichotomy)**: if the algebraic
symbol `borceaBrandenSymbol m T` of `T : Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]` is upper-half-plane
stable and `p : Polynomial.degreeLE ℂ m` is upper-half-plane stable, then either `T p` is
upper-half-plane stable or `T p = 0`. -/
theorem isUpperHalfPlaneStable_or_eq_zero_of_borceaBrandenSymbol {m : ℕ}
    {T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]}
    (hG : PaperLib.MvPolynomial.IsUpperHalfPlaneStable (borceaBrandenSymbol m T))
    {p : _root_.Polynomial.degreeLE ℂ m} (hp : IsUpperHalfPlaneStable (p : ℂ[X])) :
    IsUpperHalfPlaneStable (T p) ∨ T p = 0 := by
  have hd : (p : ℂ[X]).natDegree ≤ m := natDegree_le_of_degree_le (mem_degreeLE.mp p.2)
  let pSeq : ℕ → _root_.Polynomial.degreeLE ℂ m := fun n ↦
    ⟨perturbFamily m (p : ℂ[X]) (shiftEps n), (perturbFamily_shiftEps_spec hp hd n).2.2.1⟩
  have hpSeq_stable : ∀ n : ℕ, IsUpperHalfPlaneStable (T (pSeq n)) := fun n ↦ by
    rcases perturbFamily_shiftEps_spec hp hd n with ⟨hne, hdeg, -, hroots⟩
    exact isUpperHalfPlaneStable_of_strict_roots hG hne hdeg hroots
  set Ω : Set ℂ := {z : ℂ | 0 < z.im}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hΩ_conn : IsPreconnected Ω := by
    have hΩ_eq : Ω = (fun xy : ℝ × ℝ ↦ (xy.1 : ℂ) + (xy.2 : ℂ) * Complex.I) ''
        (Set.univ ×ˢ Set.Ioi 0) := by
      ext z
      refine ⟨fun hz ↦ ⟨⟨z.re, z.im⟩, ⟨trivial, hz⟩, Complex.re_add_im z⟩, ?_⟩
      rintro ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
      change 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im
      simpa using hy
    rw [hΩ_eq]
    exact (isPreconnected_univ.prod isPreconnected_Ioi).image _ (by fun_prop)
  let F : ℕ → ℂ → ℂ := fun n z ↦ (T (pSeq n)).eval z
  let g : ℂ → ℂ := fun z ↦ (T p).eval z
  have hF_diff : ∀ᶠ n in Filter.atTop, DifferentiableOn ℂ (F n) Ω :=
    Filter.Eventually.of_forall fun n ↦ (T (pSeq n)).differentiableOn
  have hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ_open]
    intro K _ hKc
    have hexpand : ∀ (q : _root_.Polynomial.degreeLE ℂ m) (z : ℂ),
        (T q).eval z =
          ∑ k : Fin (m + 1),
            ((q : ℂ[X]).coeff k) *
              (T ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩).eval z :=
      fun q z ↦ by
        conv_lhs => rw [degreeLE_eq_sum_fin_coeff_smul q, map_sum, eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [T.map_smul, eval_smul, smul_eq_mul]
    have hcoeff_tendsto : ∀ k : Fin (m + 1),
        Filter.Tendsto (fun n ↦ (pSeq n : ℂ[X]).coeff k) Filter.atTop
          (nhds ((p : ℂ[X]).coeff k)) := fun k ↦ by
      have hlim := ((continuous_coeff_perturbFamily m (p : ℂ[X]) k).tendsto 0).comp
        tendsto_shiftEps
      rw [perturbFamily_zero] at hlim
      exact hlim
    have hunif := tendstoUniformlyOn_sum_coeff_mul (Finset.univ : Finset (Fin (m + 1)))
      (fun n k ↦ (pSeq n : ℂ[X]).coeff k) (fun k ↦ (p : ℂ[X]).coeff k)
      (fun k z ↦ (T ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩).eval z) hKc
      (fun k _ ↦ hcoeff_tendsto k) (fun k _ ↦ (T _).continuous)
    have hF_eq : F = fun n z ↦ ∑ k : Fin (m + 1),
        ((pSeq n : ℂ[X]).coeff k) *
          (T ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩).eval z := by
      ext n z; exact hexpand (pSeq n) z
    have hg_eq : g = fun z ↦ ∑ k : Fin (m + 1),
        ((p : ℂ[X]).coeff k) *
          (T ⟨X ^ (k : ℕ), X_pow_mem_degreeLE (Nat.le_of_lt_succ k.2)⟩).eval z := by
      ext z; exact hexpand p z
    rwa [← hF_eq, ← hg_eq] at hunif
  have hne_freq : ∃ᶠ n in Filter.atTop, ∀ z ∈ Ω, F n z ≠ 0 :=
    (Filter.Eventually.of_forall fun n z hz ↦ hpSeq_stable n z hz).frequently
  rcases TauCeti.hurwitz hΩ_open hΩ_conn hF_diff hconv hne_freq with hnowhere | hzero
  · exact Or.inl fun z hz ↦ hnowhere z hz
  · exact Or.inr (eq_zero_of_eval_eq_zero_upperHalfPlane fun z hz ↦ hzero z hz)

/-- **Univariate Borcea–Brändén Symbol Theorem**: if the algebraic symbol `borceaBrandenSymbol m T`
of `T : Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]` is upper-half-plane stable or zero, then `T` maps every
`p : Polynomial.degreeLE ℂ m` that is upper-half-plane stable or zero to a polynomial that is
upper-half-plane stable or zero. -/
theorem isUpperHalfPlaneStableOrZero_of_borceaBrandenSymbol {m : ℕ}
    {T : _root_.Polynomial.degreeLE ℂ m →ₗ[ℂ] ℂ[X]}
    (hG : PaperLib.MvPolynomial.IsUpperHalfPlaneStableOrZero (borceaBrandenSymbol m T))
    {p : _root_.Polynomial.degreeLE ℂ m} (hp : IsUpperHalfPlaneStableOrZero (p : ℂ[X])) :
    IsUpperHalfPlaneStableOrZero (T p) := by
  rcases hp with hp0 | hp_st
  · rw [show p = 0 from Subtype.ext hp0, map_zero]
    exact isUpperHalfPlaneStableOrZero_zero
  · rcases hG with hG0 | hG_st
    · rw [eq_zero_of_borceaBrandenSymbol_eq_zero hG0, LinearMap.zero_apply]
      exact isUpperHalfPlaneStableOrZero_zero
    · rcases isUpperHalfPlaneStable_or_eq_zero_of_borceaBrandenSymbol hG_st hp_st with hst | h0
      · exact Or.inr hst
      · exact Or.inl h0

/-- Endomorphism specialization of the univariate Borcea–Brändén symbol theorem via
`PaperLib.Polynomial.bivariateExtend`: if `bivariateExtend m T` sends `(X 0 + X 1) ^ m` to an
upper-half-plane stable polynomial, then for every upper-half-plane stable
`p : Polynomial.degreeLE ℂ m`, either `(T p : ℂ[X])` is upper-half-plane stable or `T p = 0`. -/
theorem isUpperHalfPlaneStable_or_eq_zero_of_bivariateExtend {m : ℕ}
    {T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ m)}
    (hG : PaperLib.MvPolynomial.IsUpperHalfPlaneStable
      ((bivariateExtend m T
          ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ m,
            PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree m m le_rfl⟩ :
          MvPolynomial.restrictDegree (Fin 2) ℂ m) :
        MvPolynomial (Fin 2) ℂ))
    {p : _root_.Polynomial.degreeLE ℂ m} (hp : IsUpperHalfPlaneStable (p : ℂ[X])) :
    IsUpperHalfPlaneStable ((T p : _root_.Polynomial.degreeLE ℂ m) : ℂ[X]) ∨ T p = 0 := by
  rw [coe_bivariateExtend_add_pow] at hG
  rcases isUpperHalfPlaneStable_or_eq_zero_of_borceaBrandenSymbol hG hp with hst | h0
  · exact Or.inl hst
  · exact Or.inr (Subtype.ext h0)

end BorceaBrandenTheorem

section DiffOpSymbolAndSharpness

/-- Iterated differentiation preserves `Polynomial.degreeLE ℂ m`. -/
theorem iterate_derivative_mem_degreeLE {m : ℕ} (j : ℕ) {q : ℂ[X]}
    (hq : q ∈ _root_.Polynomial.degreeLE ℂ m) :
    _root_.Polynomial.derivative^[j] q ∈ _root_.Polynomial.degreeLE ℂ m := by
  induction j generalizing q with
  | zero => exact hq
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (mem_degreeLE.mpr (degree_derivative_le.trans (mem_degreeLE.mp hq)))

/-- Constant-coefficient differential operator `q ↦ ∑_{j=0}^m α_j q^{(j)}` bundled as a `ℂ`-linear
endomorphism of `Polynomial.degreeLE ℂ m`. -/
noncomputable def sumIterateDerivativeEnd (m : ℕ) (α : Fin (m + 1) → ℂ) :
    Module.End ℂ (_root_.Polynomial.degreeLE ℂ m) where
  toFun q :=
    ⟨∑ j : Fin (m + 1), C (α j) * _root_.Polynomial.derivative^[(j : ℕ)] (q : ℂ[X]),
      Submodule.sum_mem _ fun j _ ↦ by
        rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (iterate_derivative_mem_degreeLE (j : ℕ) q.2)⟩
  map_add' q₁ q₂ := by
    ext1
    simp only [Submodule.coe_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlin : _root_.Polynomial.derivative^[(j : ℕ)] ((q₁ : ℂ[X]) + (q₂ : ℂ[X])) =
        _root_.Polynomial.derivative^[(j : ℕ)] (q₁ : ℂ[X]) +
          _root_.Polynomial.derivative^[(j : ℕ)] (q₂ : ℂ[X]) := by
      rw [← pow_apply_eq_iterate (_root_.Polynomial.derivative : Module.End ℂ ℂ[X]),
        ← pow_apply_eq_iterate (_root_.Polynomial.derivative : Module.End ℂ ℂ[X]),
        ← pow_apply_eq_iterate (_root_.Polynomial.derivative : Module.End ℂ ℂ[X]), map_add]
    rw [hlin, mul_add]
  map_smul' c q := by
    ext1
    simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul : _root_.Polynomial.derivative^[(j : ℕ)] (C c * (q : ℂ[X])) =
        C c * _root_.Polynomial.derivative^[(j : ℕ)] (q : ℂ[X]) := by
      rw [← smul_eq_C_mul, ← smul_eq_C_mul,
        ← pow_apply_eq_iterate (_root_.Polynomial.derivative : Module.End ℂ ℂ[X]),
        ← pow_apply_eq_iterate (_root_.Polynomial.derivative : Module.End ℂ ℂ[X]), map_smul]
    rw [hsmul]
    ring

/-- Unfolding equation for `PaperLib.Polynomial.sumIterateDerivativeEnd` on `q`. -/
theorem sumIterateDerivativeEnd_def (m : ℕ) (α : Fin (m + 1) → ℂ)
    (q : _root_.Polynomial.degreeLE ℂ m) :
    sumIterateDerivativeEnd m α q =
      ⟨∑ j : Fin (m + 1), C (α j) * _root_.Polynomial.derivative^[(j : ℕ)] (q : ℂ[X]),
        Submodule.sum_mem _ fun j _ ↦ by
          rw [← smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (iterate_derivative_mem_degreeLE (j : ℕ) q.2)⟩ := by
  ext1
  simp only [sumIterateDerivativeEnd, LinearMap.coe_mk, AddHom.coe_mk]

/-- Pointwise evaluation of `PaperLib.Polynomial.sumIterateDerivativeEnd m α` in `ℂ[X]`. -/
@[simp, grind =]
theorem coe_sumIterateDerivativeEnd_apply (m : ℕ) (α : Fin (m + 1) → ℂ)
    (q : _root_.Polynomial.degreeLE ℂ m) :
    (sumIterateDerivativeEnd m α q : ℂ[X]) =
      ∑ j : Fin (m + 1), C (α j) * _root_.Polynomial.derivative^[(j : ℕ)] (q : ℂ[X]) :=
  congrArg Subtype.val (sumIterateDerivativeEnd_def m α q)

private lemma sum_choose_mul_descFactorial_X_pow (m j : ℕ) (hj : j ≤ m) :
    (∑ k ∈ Finset.range (m + 1),
        MvPolynomial.C ((m.choose k * Nat.descFactorial k j : ℕ) : ℂ) *
          (MvPolynomial.X (0 : Fin 2) ^ (k - j) * MvPolynomial.X 1 ^ (m - k))) =
      MvPolynomial.C (Nat.descFactorial m j : ℂ) *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (m - j) := by
  have hsplit : m + 1 = j + (m - j + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hfirst :
      (∑ k ∈ Finset.range j,
          MvPolynomial.C ((m.choose k * Nat.descFactorial k j : ℕ) : ℂ) *
            (MvPolynomial.X (0 : Fin 2) ^ (k - j) * MvPolynomial.X 1 ^ (m - k))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), mul_zero, Nat.cast_zero,
      map_zero, zero_mul]
  rw [hfirst, zero_add, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcomb : m.choose (j + r) * Nat.descFactorial (j + r) j =
      Nat.descFactorial m j * (m - j).choose r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose (j + r) j,
      Nat.descFactorial_eq_factorial_mul_choose m j]
    have hcm := Nat.choose_mul (n := m) (k := j + r) (s := j) (Nat.le_add_right j r)
    rw [Nat.add_sub_cancel_left] at hcm
    calc
      m.choose (j + r) * (j.factorial * (j + r).choose j)
          = j.factorial * (m.choose (j + r) * (j + r).choose j) := by ring
      _ = j.factorial * (m.choose j * (m - j).choose r) := by rw [hcm]
      _ = (j.factorial * m.choose j) * (m - j).choose r := by ring
  have hsub1 : j + r - j = r := Nat.add_sub_cancel_left j r
  have hsub2 : m - (j + r) = m - j - r := by omega
  rw [hcomb, hsub1, hsub2, Nat.cast_mul, map_mul, ← MvPolynomial.C_eq_natCast]
  ring

/-- **Symbol of Constant-Coefficient Differential Operators**: for any weights
`α : Fin (m + 1) → ℂ`, the Borcea–Brändén symbol of
`T = sumIterateDerivativeEnd m α` (`q ↦ ∑_{j=0}^m α_j q^{(j)}`) equals `(T(z^m))(z + w)`. -/
theorem borceaBrandenSymbol_sum_iterate_derivative (m : ℕ) (α : Fin (m + 1) → ℂ) :
    borceaBrandenSymbol m
        ((_root_.Polynomial.degreeLE ℂ m).subtype.comp (sumIterateDerivativeEnd m α)) =
      _root_.Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1)
        (sumIterateDerivativeEnd m α ⟨X ^ m, X_pow_mem_degreeLE le_rfl⟩ : ℂ[X]) := by
  rw [borceaBrandenSymbol_eq_sum_fin, coe_sumIterateDerivativeEnd_apply, map_sum]
  simp_rw [LinearMap.comp_apply, Submodule.coe_subtype, coe_sumIterateDerivativeEnd_apply,
    iterate_derivative_X_pow_eq_C_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.2
  simp only [map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_pow, aeval_X]
  have hrew :
      (∑ x : Fin (m + 1),
          MvPolynomial.C (m.choose x : ℂ) *
            (MvPolynomial.C (α j) *
              (MvPolynomial.C (Nat.descFactorial (x : ℕ) (j : ℕ) : ℂ) *
                MvPolynomial.X (0 : Fin 2) ^ ((x : ℕ) - (j : ℕ)))) *
            MvPolynomial.X 1 ^ (m - (x : ℕ))) =
        MvPolynomial.C (α j) *
          ∑ k ∈ Finset.range (m + 1),
            MvPolynomial.C ((m.choose k * Nat.descFactorial k (j : ℕ) : ℕ) : ℂ) *
              (MvPolynomial.X (0 : Fin 2) ^ (k - (j : ℕ)) * MvPolynomial.X 1 ^ (m - k)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      MvPolynomial.C (m.choose k : ℂ) *
        (MvPolynomial.C (α j) *
          (MvPolynomial.C (Nat.descFactorial k (j : ℕ) : ℂ) *
            MvPolynomial.X (0 : Fin 2) ^ (k - (j : ℕ)))) *
        MvPolynomial.X 1 ^ (m - k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, map_mul]
    ring
  rw [hrew, sum_choose_mul_descFactorial_X_pow m (j : ℕ) hj]

/-- Closed-form polynomial expansion of
`PaperLib.Polynomial.borceaBrandenSymbol_sum_iterate_derivative`:
`G_T(z, w) = ∑_{j=0}^m α_j (m! / (m - j)!) (z + w)^{m - j}`. -/
theorem borceaBrandenSymbol_sum_iterate_derivative_eq_sum (m : ℕ) (α : Fin (m + 1) → ℂ) :
    borceaBrandenSymbol m
        ((_root_.Polynomial.degreeLE ℂ m).subtype.comp (sumIterateDerivativeEnd m α)) =
      ∑ j : Fin (m + 1),
        MvPolynomial.C (α j * (Nat.descFactorial m (j : ℕ) : ℂ)) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) ^ (m - (j : ℕ)) := by
  rw [borceaBrandenSymbol_sum_iterate_derivative, coe_sumIterateDerivativeEnd_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← C_mul, map_mul, aeval_C,
    MvPolynomial.algebraMap_eq, map_pow, aeval_X]

/-- **Sharpness of the Zero-Polynomial Clause (`m = 1`)**: there exist a `ℂ`-linear endomorphism
`T` on `Polynomial.degreeLE ℂ 1` (`T(a + b X) = a + b`) and an upper-half-plane stable degree-`1`
polynomial `p = X - 1` such that `bivariateExtend 1 T` sends `X 0 + X 1` to `1 + X 1`
(upper-half-plane stable of total degree `1`), while `T p = 0` is not upper-half-plane stable. -/
theorem exists_bivariateExtend_stable_and_apply_eq_zero :
    ∃ (T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ 1))
      (p : _root_.Polynomial.degreeLE ℂ 1),
      PaperLib.MvPolynomial.IsUpperHalfPlaneStable
        ((bivariateExtend 1 T
            ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ 1,
              PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree 1 1 le_rfl⟩ :
            MvPolynomial.restrictDegree (Fin 2) ℂ 1) :
          MvPolynomial (Fin 2) ℂ) ∧
        ((bivariateExtend 1 T
            ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ 1,
              PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree 1 1 le_rfl⟩ :
            MvPolynomial.restrictDegree (Fin 2) ℂ 1) :
            MvPolynomial (Fin 2) ℂ).totalDegree = 1 ∧
        IsUpperHalfPlaneStable (p : ℂ[X]) ∧
        (p : ℂ[X]).natDegree = 1 ∧
        T p = 0 ∧
        ¬ IsUpperHalfPlaneStable ((T p : _root_.Polynomial.degreeLE ℂ 1) : ℂ[X]) := by
  let T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ 1) :=
    LinearMap.codRestrict (_root_.Polynomial.degreeLE ℂ 1)
      ((Algebra.linearMap ℂ ℂ[X]).comp
        ((_root_.Polynomial.leval (1 : ℂ)).comp (_root_.Polynomial.degreeLE ℂ 1).subtype))
      fun q ↦ mem_degreeLE.mpr (degree_C_le.trans (by simp))
  have hp_mem : (X - 1 : ℂ[X]) ∈ _root_.Polynomial.degreeLE ℂ 1 := by
    rw [mem_degreeLE, show (1 : ℂ[X]) = C 1 from C_1.symm, degree_X_sub_C]
  let p : _root_.Polynomial.degreeLE ℂ 1 := ⟨X - 1, hp_mem⟩
  have hsym :
      ((bivariateExtend 1 T
          ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ 1,
            PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree 1 1 le_rfl⟩ :
          MvPolynomial.restrictDegree (Fin 2) ℂ 1) :
          MvPolynomial (Fin 2) ℂ) = 1 + MvPolynomial.X 1 := by
    rw [coe_bivariateExtend_add_pow, borceaBrandenSymbol_eq_sum_fin, Fin.sum_univ_two]
    simp [T, Algebra.linearMap_apply, algebraMap_eq, add_comm]
  refine ⟨T, p, ?_, ?_, isUpperHalfPlaneStable_X_sub_one, ?_,
    by ext1; simp [T, p, Algebra.linearMap_apply, algebraMap_eq], ?_⟩
  · rw [hsym]
    intro z hz hev
    rw [map_add, map_one, MvPolynomial.eval_X] at hev
    have him := congrArg Complex.im hev
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.zero_im] at him
    exact (hz 1).ne' him
  · rw [hsym]
    refine le_antisymm ((MvPolynomial.totalDegree_add _ _).trans (by simp)) ?_
    have hmem : Finsupp.single (1 : Fin 2) 1 ∈
        (1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).support := by
      rw [MvPolynomial.mem_support_iff]
      have hc : (MvPolynomial.lcoeff ℂ (Finsupp.single (1 : Fin 2) 1))
          (1 + MvPolynomial.X 1) = 1 := by rw [map_add]; simp [MvPolynomial.coeff_one, eq_comm]
      rw [MvPolynomial.lcoeff_apply] at hc
      exact hc ▸ one_ne_zero
    simpa using MvPolynomial.le_totalDegree hmem
  · rw [show (p : ℂ[X]) = X - C 1 by simp [p], natDegree_X_sub_C]
  · rw [show ((T p : _root_.Polynomial.degreeLE ℂ 1) : ℂ[X]) = 0 by
      simp [T, p, Algebra.linearMap_apply, algebraMap_eq]]
    exact not_isUpperHalfPlaneStable_zero

/-- **Sharpness of Matching the Symbol Exponent (`m = 2, d = 1`)**: there exist a `ℂ`-linear
endomorphism `T` on `Polynomial.degreeLE ℂ 2` (`T(1) = 1`, `T(X) = X`, `T(X^2) = X^2 + 1`) and an
upper-half-plane stable degree-`2` polynomial `p = X ^ 2` such that `bivariateExtend 2 T` sends
`(X 0 + X 1) ^ 1` to `X 0 + X 1` (upper-half-plane stable), yet `T p = X ^ 2 + 1` is nonzero and
not upper-half-plane stable. -/
theorem exists_bivariateExtend_pow_lt_stable_not_preserves :
    ∃ (T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ 2))
      (p : _root_.Polynomial.degreeLE ℂ 2),
      PaperLib.MvPolynomial.IsUpperHalfPlaneStable
        ((bivariateExtend 2 T
            ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ 1,
              PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree 2 1 (by decide)⟩ :
            MvPolynomial.restrictDegree (Fin 2) ℂ 2) :
          MvPolynomial (Fin 2) ℂ) ∧
        IsUpperHalfPlaneStable (p : ℂ[X]) ∧
        (p : ℂ[X]).natDegree = 2 ∧
        T p ≠ 0 ∧
        ¬ IsUpperHalfPlaneStable ((T p : _root_.Polynomial.degreeLE ℂ 2) : ℂ[X]) := by
  let T : Module.End ℂ (_root_.Polynomial.degreeLE ℂ 2) :=
    LinearMap.id +
      LinearMap.codRestrict (_root_.Polynomial.degreeLE ℂ 2)
        ((Algebra.linearMap ℂ ℂ[X]).comp
          ((_root_.Polynomial.lcoeff ℂ 2).comp (_root_.Polynomial.degreeLE ℂ 2).subtype))
        fun q ↦ mem_degreeLE.mpr (degree_C_le.trans (by simp))
  let p : _root_.Polynomial.degreeLE ℂ 2 := ⟨X ^ 2, X_pow_mem_degreeLE le_rfl⟩
  have hTp_eq : ((T p : _root_.Polynomial.degreeLE ℂ 2) : ℂ[X]) = X ^ 2 + 1 := by
    simp [T, p, Algebra.linearMap_apply, algebraMap_eq]
  refine ⟨T, p, ?_, isUpperHalfPlaneStable_X.pow 2, natDegree_X_pow 2, ?_, ?_⟩
  · have h10 := PaperLib.MvPolynomial.X_zero_pow_mul_X_one_pow_mem_restrictDegree
      (R := ℂ) (m := 2) (k := 1) (l := 0) (by decide) (by decide)
    have h01 := PaperLib.MvPolynomial.X_zero_pow_mul_X_one_pow_mem_restrictDegree
      (R := ℂ) (m := 2) (k := 0) (l := 1) (by decide) (by decide)
    have hsplit :
        (⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ 1,
            PaperLib.MvPolynomial.add_X_pow_mem_restrictDegree 2 1 (by decide)⟩ :
            MvPolynomial.restrictDegree (Fin 2) ℂ 2) =
          ⟨MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0, h10⟩ +
            ⟨MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1, h01⟩ := by ext1; simp
    rw [hsplit, map_add, Submodule.coe_add, coe_bivariateExtend_apply, coe_bivariateExtend_apply,
      bivariateCoeffLift_X_pow_mul_X_pow, bivariateCoeffLift_X_pow_mul_X_pow]
    have hTX : ((T ⟨X ^ 1, X_pow_mem_degreeLE (by decide)⟩ :
        _root_.Polynomial.degreeLE ℂ 2) : ℂ[X]) = X := by
      simp [T, Algebra.linearMap_apply, algebraMap_eq, coeff_X]
    have hT1 : ((T ⟨X ^ 0, X_pow_mem_degreeLE (by decide)⟩ :
        _root_.Polynomial.degreeLE ℂ 2) : ℂ[X]) = 1 := by
      simp [T, Algebra.linearMap_apply, algebraMap_eq, coeff_one]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    rw [hTX, hT1]
    simpa using PaperLib.MvPolynomial.isUpperHalfPlaneStable_X_zero_add_X_one
  · intro h0
    have hc0 := congrArg (fun q : ℂ[X] ↦ q.coeff 0) (hTp_eq.symm.trans (congrArg Subtype.val h0))
    simp at hc0
  · rw [hTp_eq]
    exact fun hst ↦ hst Complex.I (by simp) (by simp)

end DiffOpSymbolAndSharpness

end PaperLib.Polynomial
