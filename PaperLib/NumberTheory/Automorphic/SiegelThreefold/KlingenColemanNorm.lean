/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Padics.Measure.RootTranslation
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.OneAddXPow
import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom

/-!
# Multiplicative Coleman Norm Operator and Norm-Compatible Cyclotomic Units

Over a complete Noetherian local ring $\mathcal{O}$ with $(\ell : \mathcal{O}) \in
\mathfrak{m}_{\mathcal{O}}$, this helper module constructs the levelwise twisted-circulant norm
`cycNormLevelNorm` on $\mathcal{O}[\mathbb{Z}/\ell^{n+1}] \to^* \mathcal{O}[\mathbb{Z}/\ell^n]$,
lifts it through `TauCeti.Iwasawa.iwasawaCoordinateEquiv` to the multiplicative Coleman norm
operator $\mathcal{N}_{\mathrm{col}} : \mathcal{O}\llbracket T \rrbracket \to^*
\mathcal{O}\llbracket T \rrbracket$, proves the exact product identity
$(\mathcal{N}_{\mathrm{col}} f)((1+T)^\ell - 1) = \prod_{\zeta^\ell = 1} f(\zeta(1+T) - 1)$
via Vandermonde eigenvalue factorization, establishes norm invariance of smoothed cyclotomic units
$\eta_c(T) = \sum_{j=0}^{c-1} (1 + T)^j$, and proves uniqueness of the Coleman interpolating series
for norm-compatible finite-level towers (R. Coleman, *Division values in local fields*, Invent.
Math. **53** (1979), 91–116).
-/

public section

open IsLocalRing PowerSeries
open scoped BigOperators Matrix Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Finite-Level Twisted-Circulant Norm and Multiplicative Coleman Norm Operator -/

section ColemanNormBase

/-- Additive injection `ℤ / ℓⁿℤ →+ ℤ / ℓⁿ⁺¹ℤ` given by multiplication by `ℓ`. -/
def cycNormMulEllAddHom (ℓ n : ℕ) : ZMod (ℓ ^ n) →+ ZMod (ℓ ^ (n + 1)) where
  toFun a := ((ℓ * a.val : ℕ) : ZMod (ℓ ^ (n + 1)))
  map_zero' := by simp
  map_add' a b := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · cases n <;> simp
    · have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ0⟩
      have _ : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hℓ0⟩
      have hdiv : (a + b).val + ℓ ^ n * ((a.val + b.val) / ℓ ^ n) = a.val + b.val := by
        rw [ZMod.val_add]
        exact Nat.mod_add_div (a.val + b.val) (ℓ ^ n)
      have hmul : ℓ * (a + b).val + ℓ ^ (n + 1) * ((a.val + b.val) / ℓ ^ n) =
          ℓ * a.val + ℓ * b.val := by
        have h1 := congrArg (ℓ * ·) hdiv
        rw [mul_add, mul_add, ← mul_assoc, ← pow_succ'] at h1
        exact h1
      have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (ℓ ^ (n + 1)))) hmul
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
      simpa only [Nat.cast_mul] using hcast

@[simp]
theorem cycNorm_mulEllAddHom_natCast (ℓ n k : ℕ) [Fact ℓ.Prime] :
    cycNormMulEllAddHom ℓ n (k : ZMod (ℓ ^ n)) = ((ℓ * k : ℕ) : ZMod (ℓ ^ (n + 1))) := by
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ0⟩
  change ((ℓ * (k : ZMod (ℓ ^ n)).val : ℕ) : ZMod (ℓ ^ (n + 1))) = _
  rw [ZMod.val_natCast]
  have hdiv : ℓ * (k % ℓ ^ n) + ℓ ^ (n + 1) * (k / ℓ ^ n) = ℓ * k := by
    have h1 := congrArg (ℓ * ·) (Nat.mod_add_div k (ℓ ^ n))
    rw [mul_add, ← mul_assoc, ← pow_succ'] at h1
    exact h1
  have hcast := congrArg (fun m : ℕ ↦ (m : ZMod (ℓ ^ (n + 1)))) hdiv
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
  simpa only [Nat.cast_mul] using hcast

/-- Multiplicative Frobenius inclusion `ℤ / ℓⁿℤ →* ℤ / ℓⁿ⁺¹ℤ`, `[a] ↦ [ℓ a]`. -/
def cycNormMulEllMonoidHom (ℓ n : ℕ) :
    Multiplicative (ZMod (ℓ ^ n)) →* Multiplicative (ZMod (ℓ ^ (n + 1))) :=
  AddMonoidHom.toMultiplicative (cycNormMulEllAddHom ℓ n)

/-- Levelwise Frobenius algebra map `O[ℤ/ℓⁿ] →ₐ[O] O[ℤ/ℓⁿ⁺¹]` corresponding to
`T ↦ (1 + T)^ℓ - 1`. -/
noncomputable def cycNormLevelFrobEmb (ℓ : ℕ) (O : Type*) [CommRing O] (n : ℕ) :
    MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ n))) →ₐ[O]
      MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ (n + 1)))) :=
  MonoidAlgebra.mapDomainAlgHom O O (cycNormMulEllMonoidHom ℓ n)

@[simp]
theorem cycNorm_levelFrobEmb_single {ℓ : ℕ} {O : Type*} [CommRing O] (n : ℕ)
    (g : Multiplicative (ZMod (ℓ ^ n))) (a : O) :
    cycNormLevelFrobEmb ℓ O n (MonoidAlgebra.single g a) =
      MonoidAlgebra.single (cycNormMulEllMonoidHom ℓ n g) a := by
  simp [cycNormLevelFrobEmb]

end ColemanNormBase

section ColemanNormLevels

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

private lemma cycNorm_coeff_finset_sum {ι R M : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha, MonoidAlgebra.coeff_add]

private lemma cycNorm_addShift_bijective (j : Fin ℓ) :
    Function.Bijective
      (fun r : Fin ℓ ↦ (⟨(r.1 + j.1) % ℓ, Nat.mod_lt _ (Fact.out : ℓ.Prime).pos⟩ : Fin ℓ)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, rfl⟩
  have hmod : (a.1 : ZMod ℓ) + (j.1 : ZMod ℓ) = (b.1 : ZMod ℓ) + (j.1 : ZMod ℓ) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']; exact congrArg Fin.val hab
  have h2 := (ZMod.natCast_eq_natCast_iff' a.1 b.1 ℓ).mp (add_right_cancel hmod)
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
  exact Fin.ext h2

private lemma cycNorm_comp_one_add_X_pow_sub_one_injective :
    Function.Injective (fun Q : ℂ[X] ↦ Q.comp ((1 + Polynomial.X : ℂ[X]) ^ ℓ - 1)) := by
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  let g : ℂ[X] := (1 + Polynomial.X : ℂ[X]) ^ ℓ - 1
  have hdeg : 0 < g.natDegree := by
    have hpow : ((1 + Polynomial.X : ℂ[X]) ^ ℓ).natDegree = ℓ := by
      rw [show (1 + Polynomial.X : ℂ[X]) = Polynomial.X + Polynomial.C 1 by rw [map_one, add_comm],
        (Polynomial.monic_X_add_C (1 : ℂ)).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hlt : (1 : ℂ[X]).natDegree < ((1 + Polynomial.X : ℂ[X]) ^ ℓ).natDegree := by
      rw [Polynomial.natDegree_one, hpow]; exact hℓpos
    dsimp only [g]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hpow]; exact hℓpos
  intro P Q hPQ
  dsimp only at hPQ
  by_contra hne
  have hsub : (P - Q).comp g = 0 := by rw [Polynomial.sub_comp, hPQ, sub_self]
  by_cases h0 : (P - Q).natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.C_comp] at hsub
    exact sub_ne_zero.mpr hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hsub])
  · have hpos : 0 < ((P - Q).comp g).natDegree := by
      rw [Polynomial.natDegree_comp]; exact Nat.mul_pos (Nat.pos_of_ne_zero h0) hdeg
    rw [hsub, Polynomial.natDegree_zero] at hpos; exact Nat.lt_irrefl 0 hpos

/-- Compatibility of `cycNormLevelFrobEmb` with `TauCeti.Iwasawa.levelTransition`. -/
theorem cycNorm_levelTransition_comp_levelFrobEmb {O : Type*} [CommRing O] {m n : ℕ} (h : m ≤ n) :
    (TauCeti.Iwasawa.levelTransition ℓ O (Nat.add_le_add_right h 1)).comp
      (cycNormLevelFrobEmb ℓ O n) =
      (cycNormLevelFrobEmb ℓ O m).comp (TauCeti.Iwasawa.levelTransition ℓ O h) := by
  ext g a
  simp only [AlgHom.comp_apply, cycNorm_levelFrobEmb_single, TauCeti.Iwasawa.levelTransition_single]
  refine congrArg (fun z ↦ (MonoidAlgebra.single z (1 : O)).coeff a) ?_
  let b : ZMod (ℓ ^ n) := Multiplicative.toAdd g
  have hgb : b = ((b.val : ℕ) : ZMod (ℓ ^ n)) := (ZMod.natCast_zmod_val b).symm
  apply Multiplicative.toAdd.injective
  simp only [TauCeti.FiniteQuotientTower.padicTower_t_apply, cycNormMulEllMonoidHom,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
  change (ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right h 1)) (ZMod (ℓ ^ (m + 1))))
      (cycNormMulEllAddHom ℓ n b) =
    cycNormMulEllAddHom ℓ m ((ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m))) b)
  conv_lhs => rw [hgb, cycNorm_mulEllAddHom_natCast, map_natCast]
  conv_rhs => rw [hgb, map_natCast, cycNorm_mulEllAddHom_natCast]

/-- On `O⟦X⟧`, substituting `X ↦ (1 + X)^ℓ - 1` followed by `levelCoordinate (n + 1)` equals
`cycNormLevelFrobEmb n` composed with `levelCoordinate n`. -/
theorem cycNorm_levelCoordinate_subst_frobenius {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O) (n : ℕ) (f : O⟦X⟧) :
    TauCeti.Iwasawa.levelCoordinate hp (n + 1) (PowerSeries.subst ((1 + X : O⟦X⟧) ^ ℓ - 1) f) =
      cycNormLevelFrobEmb ℓ O n (TauCeti.Iwasawa.levelCoordinate hp n f) := by
  have hs : HasSubst ((1 + X : O⟦X⟧) ^ ℓ - 1) := HasSubst.of_constantCoeff_zero' (by simp)
  have hphi : ((TauCeti.Iwasawa.levelCoordinate hp (n + 1)).comp (PowerSeries.substAlgHom hs)) X =
      ((cycNormLevelFrobEmb ℓ O n).comp (TauCeti.Iwasawa.levelCoordinate hp n)) X := by
    simp only [AlgHom.comp_apply, PowerSeries.substAlgHom_X, map_sub, map_one,
      TauCeti.Iwasawa.levelCoordinate_one_add_X_pow, TauCeti.Iwasawa.levelCoordinate_X,
      cycNorm_levelFrobEmb_single]
    congr 2
    apply Multiplicative.toAdd.injective
    change ((ℓ : ℕ) : ZMod (ℓ ^ (n + 1))) = cycNormMulEllAddHom ℓ n 1
    rw [← Nat.cast_one (R := ZMod (ℓ ^ n)), cycNorm_mulEllAddHom_natCast, mul_one]
  have h1 : (TauCeti.Iwasawa.levelCoordinate hp (n + 1)).comp (PowerSeries.substAlgHom hs) =
      (cycNormLevelFrobEmb ℓ O n).comp (TauCeti.Iwasawa.levelCoordinate hp n) := by
    have H := TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one (Fact.out : ℓ.Prime) hp n
    refine H.algHom_ext ?_ hphi
    rw [AlgHom.comp_apply]
    have hcoe : (((1 + Polynomial.X : O[X]) ^ ℓ ^ n - 1 : O[X]) : O⟦X⟧) =
        (1 + X : O⟦X⟧) ^ ℓ ^ n - 1 := by simp
    rw [hcoe, map_sub, map_pow, map_add, map_one, PowerSeries.substAlgHom_X, add_sub_cancel,
      ← pow_mul, ← pow_succ']
    exact (TauCeti.Iwasawa.levelCoordinate_eq_zero_iff hp (n + 1) _).mpr dvd_rfl
  simpa only [AlgHom.comp_apply, ← PowerSeries.coe_substAlgHom hs] using DFunLike.congr_fun h1 f

/-- Coordinate extraction `O[ℤ/pⁿ⁺¹] →ₗ[O] O[ℤ/pⁿ]` along the `r`-th coset `[r] + pℤ/pⁿ⁺¹`. -/
noncomputable def cycNormLevelCoeff (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] (n : ℕ)
    (r : Fin p) :
    MonoidAlgebra O (Multiplicative (ZMod (p ^ (n + 1)))) →ₗ[O]
      MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) :=
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  { toFun := fun x ↦
      ∑ y : ZMod (p ^ n),
        MonoidAlgebra.single (Multiplicative.ofAdd y)
          (x.coeff (Multiplicative.ofAdd (((r : ℕ) + p * y.val : ℕ) : ZMod (p ^ (n + 1)))))
    map_add' := fun x₁ x₂ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_add]
    map_smul' := fun c x ↦ by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        simp [MonoidAlgebra.coeff_smul, MonoidAlgebra.smul_single] }

private theorem cycNorm_zmod_decomp {n : ℕ} (z : ZMod (ℓ ^ (n + 1))) :
    ∃! p : Fin ℓ × ZMod (ℓ ^ n),
      (((p.1 : ℕ) + ℓ * p.2.val : ℕ) : ZMod (ℓ ^ (n + 1))) = z := by
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hℓ0 : ℓ ≠ 0 := hℓpos.ne'
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ0⟩
  have _ : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hℓ0⟩
  have hlt : z.val / ℓ < ℓ ^ n := by
    rw [Nat.div_lt_iff_lt_mul hℓpos, mul_comm, ← pow_succ']
    exact ZMod.val_lt z
  refine ⟨(⟨z.val % ℓ, Nat.mod_lt z.val hℓpos⟩, ((z.val / ℓ : ℕ) : ZMod (ℓ ^ n))), ?_, ?_⟩
  · simp only [ZMod.val_natCast_of_lt hlt]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  · rintro ⟨r, y⟩ hry
    have hlt_ry : (r : ℕ) + ℓ * y.val < ℓ ^ (n + 1) := by
      have hy : y.val < ℓ ^ n := ZMod.val_lt y
      calc (r : ℕ) + ℓ * y.val < ℓ + ℓ * y.val := Nat.add_lt_add_right r.isLt _
        _ = ℓ * (y.val + 1) := by ring
        _ ≤ ℓ * ℓ ^ n := Nat.mul_le_mul_left ℓ hy
        _ = ℓ ^ (n + 1) := (pow_succ' ℓ n).symm
    have hval : (r : ℕ) + ℓ * y.val = z.val := by
      have h1 := congrArg ZMod.val hry
      rwa [ZMod.val_natCast_of_lt hlt_ry] at h1
    apply Prod.ext
    · apply Fin.ext
      change (r : ℕ) = z.val % ℓ
      have hmod : ((r : ℕ) + ℓ * y.val) % ℓ = (r : ℕ) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      rw [← hval, hmod]
    · apply ZMod.val_injective
      change y.val = (((z.val / ℓ : ℕ) : ZMod (ℓ ^ n))).val
      rw [ZMod.val_natCast_of_lt hlt, ← hval, Nat.add_mul_div_left _ _ hℓpos,
        Nat.div_eq_of_lt r.isLt, zero_add]

omit hℓ in
private lemma cycNorm_mulEll_mul_nat {n : ℕ} (y : ZMod (ℓ ^ n)) (r : Fin ℓ) :
    cycNormMulEllMonoidHom ℓ n (Multiplicative.ofAdd y) *
        Multiplicative.ofAdd ((r : ℕ) : ZMod (ℓ ^ (n + 1))) =
      Multiplicative.ofAdd (((r : ℕ) + ℓ * y.val : ℕ) : ZMod (ℓ ^ (n + 1))) := by
  apply Multiplicative.toAdd.injective
  change cycNormMulEllAddHom ℓ n y + ((r : ℕ) : ZMod (ℓ ^ (n + 1))) =
    (((r : ℕ) + ℓ * y.val : ℕ) : ZMod (ℓ ^ (n + 1)))
  simp only [cycNormMulEllAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_add]; ring

/-- Every element `x ∈ O[ℤ/ℓⁿ⁺¹]` decomposes uniquely as
`x = ∑ r : Fin ℓ, cycNormLevelFrobEmb (cycNormLevelCoeff r x) * [r]`. -/
theorem cycNorm_level_decomp {O : Type*} [CommRing O] (n : ℕ)
    (x : MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ (n + 1))))) :
    x = ∑ r : Fin ℓ,
      cycNormLevelFrobEmb ℓ O n (cycNormLevelCoeff ℓ O n r x) *
        MonoidAlgebra.single (Multiplicative.ofAdd ((r : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 := by
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓpos.ne'⟩
  have _ : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hℓpos.ne'⟩
  ext g
  let z : ZMod (ℓ ^ (n + 1)) := Multiplicative.toAdd g
  have hgz : g = Multiplicative.ofAdd z := rfl
  rw [hgz, cycNorm_coeff_finset_sum]
  have hterm : ∀ r : Fin ℓ,
      (cycNormLevelFrobEmb ℓ O n (cycNormLevelCoeff ℓ O n r x) *
        MonoidAlgebra.single (Multiplicative.ofAdd ((r : ℕ) : ZMod (ℓ ^ (n + 1)))) 1).coeff
          (Multiplicative.ofAdd z) =
        ∑ y : ZMod (ℓ ^ n),
          if (((r : ℕ) + ℓ * y.val : ℕ) : ZMod (ℓ ^ (n + 1))) = z then
            x.coeff (Multiplicative.ofAdd (((r : ℕ) + ℓ * y.val : ℕ) : ZMod (ℓ ^ (n + 1))))
          else 0 := fun r ↦ by
    simp only [cycNormLevelCoeff, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      cycNorm_levelFrobEmb_single, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one,
      cycNorm_coeff_finset_sum, cycNorm_mulEll_mul_nat, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Multiplicative.ofAdd.injective.eq_iff]
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  obtain ⟨⟨r₀, y₀⟩, hr₀, huniq⟩ := cycNorm_zmod_decomp (ℓ := ℓ) z
  rw [Finset.sum_eq_single (r₀, y₀) (fun p _ hne ↦ ite_eq_right fun hp ↦ hne (huniq p hp))
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left hr₀, hr₀]

/-- Uniqueness of coordinates in the basis `{[r] : r : Fin ℓ}` over `O[ℤ/ℓⁿ]`. -/
theorem cycNorm_levelCoeff_sum_frob {O : Type*} [CommRing O] (n : ℕ)
    (c : Fin ℓ → MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ n)))) (r : Fin ℓ) :
    cycNormLevelCoeff ℓ O n r
      (∑ j : Fin ℓ, cycNormLevelFrobEmb ℓ O n (c j) *
        MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) 1) = c r := by
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓpos.ne'⟩
  have _ : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hℓpos.ne'⟩
  ext g
  let y : ZMod (ℓ ^ n) := Multiplicative.toAdd g
  have hgy : g = Multiplicative.ofAdd y := rfl
  rw [hgy]
  simp only [cycNormLevelCoeff, LinearMap.coe_mk, AddHom.coe_mk, cycNorm_coeff_finset_sum,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Multiplicative.ofAdd.injective.eq_iff]
  rw [Finset.sum_eq_single y (fun y' _ hne ↦ ite_eq_right hne)
    (fun h ↦ absurd (Finset.mem_univ y) h), ite_eq_left rfl]
  have hcoeff : ∀ j : Fin ℓ,
      (cycNormLevelFrobEmb ℓ O n (c j) *
        MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) 1).coeff
        (Multiplicative.ofAdd (((r : ℕ) + ℓ * y.val : ℕ) : ZMod (ℓ ^ (n + 1)))) =
      if j = r then (c r).coeff (Multiplicative.ofAdd y) else 0 := fun j ↦ by
    have hcj : c j = ∑ y' : ZMod (ℓ ^ n),
        MonoidAlgebra.single (Multiplicative.ofAdd y') ((c j).coeff (Multiplicative.ofAdd y')) := by
      ext g'
      let y' : ZMod (ℓ ^ n) := Multiplicative.toAdd g'
      change (c j).coeff (Multiplicative.ofAdd y') =
        (∑ a : ZMod (ℓ ^ n), MonoidAlgebra.single (Multiplicative.ofAdd a)
          ((c j).coeff (Multiplicative.ofAdd a))).coeff (Multiplicative.ofAdd y')
      simp only [cycNorm_coeff_finset_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Multiplicative.ofAdd.injective.eq_iff]
      rw [Finset.sum_eq_single y' (fun a _ ha ↦ ite_eq_right ha)
        (fun h ↦ absurd (Finset.mem_univ y') h), ite_eq_left rfl]
    conv_lhs => rw [hcj]
    simp only [map_sum, cycNorm_levelFrobEmb_single, Finset.sum_mul,
      MonoidAlgebra.single_mul_single, mul_one, cycNorm_coeff_finset_sum, cycNorm_mulEll_mul_nat,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Multiplicative.ofAdd.injective.eq_iff]
    by_cases hjr : j = r
    · subst hjr
      rw [ite_eq_left rfl, Finset.sum_eq_single y (fun y' _ hne ↦ ite_eq_right fun heq ↦ hne <|
        congrArg Prod.snd <| (cycNorm_zmod_decomp (ℓ := ℓ)
          (((j : ℕ) + ℓ * y.val : ℕ) : ZMod (ℓ ^ (n + 1)))).unique (y₁ := (j, y')) heq
            (y₂ := (j, y)) rfl) (fun h ↦ absurd (Finset.mem_univ y) h), ite_eq_left rfl]
    · rw [ite_eq_right hjr]
      exact Finset.sum_eq_zero fun y' _ ↦ ite_eq_right fun heq ↦ hjr <|
        congrArg Prod.fst <| (cycNorm_zmod_decomp (ℓ := ℓ)
          (((r : ℕ) + ℓ * y.val : ℕ) : ZMod (ℓ ^ (n + 1)))).unique (y₁ := (j, y')) heq
            (y₂ := (r, y)) rfl
  simp_rw [hcoeff]; simp

/-- The explicit `p × p` twisted-circulant matrix representing left multiplication by
`x ∈ O[ℤ/pⁿ⁺¹]` on the free `O[ℤ/pⁿ]`-basis `{[0], [1], …, [p - 1]}`. -/
noncomputable def cycNormLevelMatrix (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] (n : ℕ)
    (x : MonoidAlgebra O (Multiplicative (ZMod (p ^ (n + 1))))) :
    Matrix (Fin p) (Fin p) (MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) :=
  Matrix.of fun i j ↦
    cycNormLevelCoeff p O n i
      (x * MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (p ^ (n + 1)))) 1)

/-- Action identity: `x * [j] = ∑ i, φ_n(M_{i, j}(x)) * [i]`. -/
theorem cycNorm_levelMatrix_action {O : Type*} [CommRing O] (n : ℕ)
    (x : MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ (n + 1))))) (j : Fin ℓ) :
    x * MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 =
      ∑ i : Fin ℓ,
        cycNormLevelFrobEmb ℓ O n (cycNormLevelMatrix ℓ O n x i j) *
          MonoidAlgebra.single (Multiplicative.ofAdd ((i : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 :=
  cycNorm_level_decomp n _

/-- `cycNormLevelMatrix` sends `1` to the identity matrix. -/
theorem cycNorm_levelMatrix_one {O : Type*} [CommRing O] (n : ℕ) :
    cycNormLevelMatrix ℓ O n (1 : MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ (n + 1))))) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  have h1 : MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) (1 : O) =
      ∑ k : Fin ℓ, cycNormLevelFrobEmb ℓ O n (if k = j then 1 else 0) *
        MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  change cycNormLevelCoeff ℓ O n i (1 * _) = _
  rw [one_mul, h1, cycNorm_levelCoeff_sum_frob]; simp [Matrix.one_apply]

/-- `cycNormLevelMatrix` is multiplicative: `M(x * y) = M(x) * M(y)`. -/
theorem cycNorm_levelMatrix_mul {O : Type*} [CommRing O] (n : ℕ)
    (x y : MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ (n + 1))))) :
    cycNormLevelMatrix ℓ O n (x * y) =
      cycNormLevelMatrix ℓ O n x * cycNormLevelMatrix ℓ O n y := by
  refine Matrix.ext fun i j ↦ ?_
  have hxy : x * y * MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 =
      ∑ r : Fin ℓ,
        cycNormLevelFrobEmb ℓ O n ((cycNormLevelMatrix ℓ O n x *
          cycNormLevelMatrix ℓ O n y) r j) *
          MonoidAlgebra.single (Multiplicative.ofAdd ((r : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 := by
    calc x * y * MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) 1
        = x * (y * MonoidAlgebra.single
            (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) 1) := by rw [mul_assoc]
      _ = x * ∑ k : Fin ℓ, cycNormLevelFrobEmb ℓ O n (cycNormLevelMatrix ℓ O n y k j) *
            MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 := by
          rw [cycNorm_levelMatrix_action n y j]
      _ = ∑ k : Fin ℓ, cycNormLevelFrobEmb ℓ O n (cycNormLevelMatrix ℓ O n y k j) *
            (x * MonoidAlgebra.single
              (Multiplicative.ofAdd ((k : ℕ) : ZMod (ℓ ^ (n + 1)))) 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin ℓ, cycNormLevelFrobEmb ℓ O n (cycNormLevelMatrix ℓ O n y k j) *
            ∑ r : Fin ℓ, cycNormLevelFrobEmb ℓ O n (cycNormLevelMatrix ℓ O n x r k) *
              MonoidAlgebra.single (Multiplicative.ofAdd ((r : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [cycNorm_levelMatrix_action n x k]
      _ = ∑ r : Fin ℓ,
            cycNormLevelFrobEmb ℓ O n ((cycNormLevelMatrix ℓ O n x *
              cycNormLevelMatrix ℓ O n y) r j) *
              MonoidAlgebra.single (Multiplicative.ofAdd ((r : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  change cycNormLevelCoeff ℓ O n i _ = _; rw [hxy, cycNorm_levelCoeff_sum_frob]

/-- `cycNormLevelMatrix` commutes entrywise with `TauCeti.Iwasawa.levelTransition`. -/
theorem cycNorm_levelMatrix_map_levelTransition {O : Type*} [CommRing O] {m n : ℕ} (h : m ≤ n)
    (x : MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ (n + 1))))) :
    (cycNormLevelMatrix ℓ O n x).map (TauCeti.Iwasawa.levelTransition ℓ O h) =
      cycNormLevelMatrix ℓ O m
        (TauCeti.Iwasawa.levelTransition ℓ O (Nat.add_le_add_right h 1) x) := by
  refine Matrix.ext fun i j ↦ ?_
  have hact := congrArg (TauCeti.Iwasawa.levelTransition ℓ O (Nat.add_le_add_right h 1))
    (cycNorm_levelMatrix_action n x j)
  rw [map_mul, TauCeti.Iwasawa.levelTransition_single_ofAdd_natCast, map_sum] at hact
  have hrhs :
      (∑ k : Fin ℓ,
        TauCeti.Iwasawa.levelTransition ℓ O (Nat.add_le_add_right h 1)
          (cycNormLevelFrobEmb ℓ O n (cycNormLevelMatrix ℓ O n x k j) *
            MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod (ℓ ^ (n + 1)))) 1)) =
      ∑ k : Fin ℓ,
        cycNormLevelFrobEmb ℓ O m
          (TauCeti.Iwasawa.levelTransition ℓ O h (cycNormLevelMatrix ℓ O n x k j)) *
          MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod (ℓ ^ (m + 1)))) 1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, TauCeti.Iwasawa.levelTransition_single_ofAdd_natCast]
    have hcomp := DFunLike.congr_fun (cycNorm_levelTransition_comp_levelFrobEmb (ℓ := ℓ) (O := O) h)
      (cycNormLevelMatrix ℓ O n x k j)
    simpa only [AlgHom.comp_apply] using congrArg (· * _) hcomp
  rw [hrhs] at hact
  change TauCeti.Iwasawa.levelTransition ℓ O h (cycNormLevelMatrix ℓ O n x i j) =
    cycNormLevelCoeff ℓ O m i _
  rw [hact, cycNorm_levelCoeff_sum_frob]

/-- **Levelwise multiplicative Coleman norm** `N_n : O[ℤ/pⁿ⁺¹] →* O[ℤ/pⁿ]`, defined as the
determinant of the `p × p` twisted-circulant multiplication matrix over `O[ℤ/pⁿ]`. -/
noncomputable def cycNormLevelNorm (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] (n : ℕ) :
    MonoidAlgebra O (Multiplicative (ZMod (p ^ (n + 1)))) →*
      MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) where
  toFun x := (cycNormLevelMatrix p O n x).det
  map_one' := by rw [cycNorm_levelMatrix_one, Matrix.det_one]
  map_mul' x y := by rw [cycNorm_levelMatrix_mul, Matrix.det_mul]

/-- Compatibility of `cycNormLevelNorm` with `TauCeti.Iwasawa.levelTransition`. -/
theorem cycNorm_levelTransition_levelNorm {O : Type*} [CommRing O] {m n : ℕ} (h : m ≤ n)
    (x : MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ (n + 1))))) :
    TauCeti.Iwasawa.levelTransition ℓ O h (cycNormLevelNorm ℓ O n x) =
      cycNormLevelNorm ℓ O m
        (TauCeti.Iwasawa.levelTransition ℓ O (Nat.add_le_add_right h 1) x) := by
  change (TauCeti.Iwasawa.levelTransition ℓ O h).toRingHom (cycNormLevelMatrix ℓ O n x).det = _
  rw [RingHom.map_det]
  exact congrArg Matrix.det (cycNorm_levelMatrix_map_levelTransition h x)

/-- On the Frobenius subalgebra `φ_n(O[ℤ/ℓⁿ])`, `cycNormLevelNorm` raises elements to the `ℓ`-th
power: `N_n(φ_n(y)) = y^ℓ`. -/
theorem cycNorm_levelNorm_levelFrobEmb {O : Type*} [CommRing O] (n : ℕ)
    (y : MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ n)))) :
    cycNormLevelNorm ℓ O n (cycNormLevelFrobEmb ℓ O n y) = y ^ ℓ := by
  have hmat : cycNormLevelMatrix ℓ O n (cycNormLevelFrobEmb ℓ O n y) =
      Matrix.diagonal (fun _ : Fin ℓ ↦ y) := by
    refine Matrix.ext fun i j ↦ ?_
    have hmul : cycNormLevelFrobEmb ℓ O n y *
        MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 =
        ∑ k : Fin ℓ, cycNormLevelFrobEmb ℓ O n (if k = j then y else 0) *
          MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 := by
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
    change cycNormLevelCoeff ℓ O n i _ = _
    rw [hmul, cycNorm_levelCoeff_sum_frob, Matrix.diagonal_apply]
  change (cycNormLevelMatrix ℓ O n (cycNormLevelFrobEmb ℓ O n y)).det = _
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- On the generator `[1]` of `O[ℤ/ℓⁿ⁺¹]`, `N_n([1]) = (-1)^(ℓ - 1) · [1]` in `O[ℤ/ℓⁿ]`. -/
theorem cycNorm_levelNorm_single_one {O : Type*} [CommRing O] (n : ℕ) :
    cycNormLevelNorm ℓ O n
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (ℓ ^ (n + 1)))) 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (ℓ ^ n))) ((-1 : O) ^ (ℓ - 1)) := by
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel hℓpos).symm⟩
  set g1 : MonoidAlgebra O (Multiplicative (ZMod ((m + 1) ^ n))) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod ((m + 1) ^ n))) 1
  let σ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1)
  have hσ_val : ∀ j : Fin (m + 1),
      (σ j : ℕ) = if j.1 + 1 = m + 1 then 0 else j.1 + 1 := fun j ↦ by
    dsimp only [σ]
    by_cases hj : j = Fin.last m
    · subst hj; simp
    · have hne : j.1 + 1 ≠ m + 1 := fun h ↦ hj (Fin.ext (by simp [Fin.last]; omega))
      rw [ite_eq_right hne, coe_finRotate_of_ne_last hj]
  have hM : cycNormLevelMatrix (m + 1) O n
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod ((m + 1) ^ (n + 1)))) 1) =
      Matrix.of fun i j ↦ if i = σ j then (if j.1 + 1 = m + 1 then g1 else 1) else 0 := by
    refine Matrix.ext fun i j ↦ ?_
    have hmul : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod ((m + 1) ^ (n + 1)))) (1 : O) *
        MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod ((m + 1) ^ (n + 1)))) 1 =
        ∑ k : Fin (m + 1),
          cycNormLevelFrobEmb (m + 1) O n
            (if k = σ j then (if j.1 + 1 = m + 1 then g1 else 1) else 0) *
            MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod ((m + 1) ^ (n + 1)))) 1 := by
      rw [Finset.sum_eq_single (σ j) (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, MonoidAlgebra.single_mul_single,
        mul_one]
      by_cases hj : j.1 + 1 = m + 1
      · rw [ite_eq_left hj, hσ_val j, ite_eq_left hj, Nat.cast_zero, cycNorm_levelFrobEmb_single,
          MonoidAlgebra.single_mul_single, mul_one]
        congr 1
        apply Multiplicative.toAdd.injective
        change (1 : ZMod ((m + 1) ^ (n + 1))) + (j.1 : ZMod ((m + 1) ^ (n + 1))) =
          cycNormMulEllAddHom (m + 1) n 1 + 0
        rw [add_zero, ← Nat.cast_one (R := ZMod ((m + 1) ^ n)), cycNorm_mulEllAddHom_natCast,
          mul_one, ← Nat.cast_one (R := ZMod ((m + 1) ^ (n + 1))), ← Nat.cast_add]
        exact congrArg (fun t : ℕ ↦ (t : ZMod ((m + 1) ^ (n + 1)))) (by omega)
      · rw [ite_eq_right hj, _root_.map_one (cycNormLevelFrobEmb (m + 1) O n), one_mul,
          hσ_val j, ite_eq_right hj]
        congr 1
        apply Multiplicative.toAdd.injective
        change (1 : ZMod ((m + 1) ^ (n + 1))) + (j.1 : ZMod ((m + 1) ^ (n + 1))) =
          ((j.1 + 1 : ℕ) : ZMod ((m + 1) ^ (n + 1)))
        push_cast; ring
    change cycNormLevelCoeff (m + 1) O n i _ = _
    rw [hmul, cycNorm_levelCoeff_sum_frob]
    rfl
  have hdet : (cycNormLevelMatrix (m + 1) O n
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod ((m + 1) ^ (n + 1)))) 1)).det =
      (Equiv.Perm.sign σ : ℤ) • g1 := by
    rw [hM, Matrix.det_apply, Finset.sum_eq_single σ]
    · congr 1
      rw [Finset.prod_eq_single (Fin.last m)]
      · simp [Fin.last]
      · intro j _ hj
        have hne : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro τ _ hne
      have hex : ∃ j : Fin (m + 1), τ j ≠ σ j := by
        by_contra hall
        push Not at hall
        exact hne (Equiv.ext hall)
      obtain ⟨j, hj⟩ := hex
      have h0 : (∏ i : Fin (m + 1),
          (Matrix.of fun a b ↦ if a = σ b then (if b.1 + 1 = m + 1 then g1 else 1) else 0)
            (τ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [h0, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (cycNormLevelMatrix (m + 1) O n _).det = _
  rw [hdet, show Equiv.Perm.sign σ = (-1 : ℤˣ) ^ m by simp [σ]]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, g1, Nat.add_sub_cancel]
  rw [← Int.cast_smul_eq_zsmul O, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **Multiplicative Coleman norm operator** `N_coleman : O⟦X⟧ →* O⟦X⟧` over any complete
Noetherian local ring `O` with `(ℓ : O) ∈ 𝔪_O`, defined as the unique inverse-limit lift of the
compatible levelwise norms `cycNormLevelNorm ℓ O n`. -/
noncomputable def cycNormColemanNorm {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O) : O⟦X⟧ →* O⟦X⟧ where
  toFun f :=
    (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm
      ⟨fun n ↦ cycNormLevelNorm ℓ O n (TauCeti.Iwasawa.levelCoordinate hp (n + 1) f),
        TauCeti.Iwasawa.mem_levelLimit.mpr fun m n h ↦ by
          rw [cycNorm_levelTransition_levelNorm h,
            TauCeti.Iwasawa.levelTransition_levelCoordinate hp (Nat.add_le_add_right h 1)]⟩
  map_one' := (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).injective (by ext n; simp)
  map_mul' f g := (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).injective (by ext n; simp)

/-- Defining finite-level characterization of `cycNormColemanNorm`. -/
@[simp]
theorem cycNorm_levelCoordinate_colemanNorm {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O)
    (n : ℕ) (f : O⟦X⟧) :
    TauCeti.Iwasawa.levelCoordinate hp n (cycNormColemanNorm hp f) =
      cycNormLevelNorm ℓ O n (TauCeti.Iwasawa.levelCoordinate hp (n + 1) f) :=
  TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm hp _ n

/-- On constants `C a`, `N_coleman (C a) = C (a ^ ℓ)`. -/
theorem cycNorm_colemanNorm_C {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O) (a : O) :
    cycNormColemanNorm hp (PowerSeries.C a) = PowerSeries.C (a ^ ℓ) := by
  apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
  ext n g
  have hC : TauCeti.Iwasawa.levelCoordinate hp (n + 1) (PowerSeries.C a) =
      cycNormLevelFrobEmb ℓ O n (TauCeti.Iwasawa.levelCoordinate hp n (PowerSeries.C a)) := by
    simp [TauCeti.Iwasawa.levelCoordinate_C]
  simp only [TauCeti.Iwasawa.iwasawaCoordinate_apply, cycNorm_levelCoordinate_colemanNorm, hC,
    cycNorm_levelNorm_levelFrobEmb, TauCeti.Iwasawa.levelCoordinate_C, MonoidAlgebra.single_pow,
    one_pow]

/-- On `1 + X`, `N_coleman (1 + X) = C ((-1)^(ℓ - 1)) * (1 + X)`. -/
theorem cycNorm_colemanNorm_one_add_X {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O) :
    cycNormColemanNorm hp (1 + X : O⟦X⟧) = PowerSeries.C ((-1 : O) ^ (ℓ - 1)) * (1 + X) := by
  apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp; ext n g
  have h1 : TauCeti.Iwasawa.levelCoordinate hp (n + 1) (1 + X : O⟦X⟧) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (ℓ ^ (n + 1)))) 1 := by
    simpa only [pow_one, Nat.cast_one] using
      TauCeti.Iwasawa.levelCoordinate_one_add_X_pow hp (n + 1) 1
  have h2 : TauCeti.Iwasawa.levelCoordinate hp n (PowerSeries.C ((-1 : O) ^ (ℓ - 1)) * (1 + X)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (ℓ ^ n))) ((-1 : O) ^ (ℓ - 1)) := by
    have h1n : TauCeti.Iwasawa.levelCoordinate hp n (1 + X : O⟦X⟧) =
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (ℓ ^ n))) 1 := by
      simpa only [pow_one, Nat.cast_one] using TauCeti.Iwasawa.levelCoordinate_one_add_X_pow hp n 1
    rw [map_mul, TauCeti.Iwasawa.levelCoordinate_C, h1n, MonoidAlgebra.single_mul_single, one_mul,
      mul_one]
  simp only [TauCeti.Iwasawa.iwasawaCoordinate_apply, cycNorm_levelCoordinate_colemanNorm, h1, h2,
    cycNorm_levelNorm_single_one]

/-- For every odd prime `ℓ ≠ 2`, `N_coleman (1 + X) = 1 + X`. -/
theorem cycNorm_colemanNorm_one_add_X_of_odd {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O)
    (hodd : ℓ ≠ 2) :
    cycNormColemanNorm hp (1 + X : O⟦X⟧) = 1 + X := by
  have heven : Even (ℓ - 1) := by
    rcases (Fact.out : ℓ.Prime).odd_of_ne_two hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  rw [cycNorm_colemanNorm_one_add_X, heven.neg_one_pow, map_one, one_mul]

/-- On the Frobenius image `f((1 + X)^ℓ - 1)`, `N_coleman (f((1 + X)^ℓ - 1)) = f ^ ℓ`. -/
theorem cycNorm_colemanNorm_subst_frobenius_self {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O)
    (f : O⟦X⟧) :
    cycNormColemanNorm hp (PowerSeries.subst ((1 + X : O⟦X⟧) ^ ℓ - 1) f) = f ^ ℓ := by
  apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
  ext n g
  simp only [TauCeti.Iwasawa.iwasawaCoordinate_apply, cycNorm_levelCoordinate_colemanNorm,
    cycNorm_levelCoordinate_subst_frobenius, cycNorm_levelNorm_levelFrobEmb, map_pow]

/-! #### Polynomial Coleman Norm, Vandermonde Product Identity, and Cyclotomic Units -/

/-- The `r`-th Frobenius decomposition component of a polynomial `P ∈ R[X]` in the variable
`1 + X`, satisfying `P(X) = ∑ r, P_r((1 + X)^ℓ - 1) * (1 + X)^r`. -/
noncomputable def cycNormPolyPart (ℓ : ℕ) {R : Type*} [CommRing R] (P : R[X]) (r : Fin ℓ) :
    R[X] :=
  let Q := P.comp (Polynomial.X - 1)
  (∑ m ∈ Finset.range (Q.natDegree / ℓ + 1),
    Polynomial.C (Q.coeff (m * ℓ + r.1)) * Polynomial.X ^ m).comp (Polynomial.X + 1)

theorem cycNorm_polyPart_decomp {R : Type*} [CommRing R] (P : R[X]) :
    P = ∑ r : Fin ℓ,
      (cycNormPolyPart ℓ P r).comp ((1 + Polynomial.X) ^ ℓ - 1) *
        (1 + Polynomial.X) ^ (r : ℕ) := by
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  set Q : R[X] := P.comp (Polynomial.X - 1)
  have hQ : Q = ∑ r : Fin ℓ,
      (∑ m ∈ Finset.range (Q.natDegree / ℓ + 1),
        Polynomial.C (Q.coeff (m * ℓ + r.1)) * Polynomial.X ^ (m * ℓ)) *
        Polynomial.X ^ (r : ℕ) := by
    ext d
    change Q.coeff d = Polynomial.lcoeff R d _
    rw [map_sum]
    have hterm : ∀ r : Fin ℓ,
        Polynomial.lcoeff R d
          ((∑ m ∈ Finset.range (Q.natDegree / ℓ + 1),
            Polynomial.C (Q.coeff (m * ℓ + r.1)) * Polynomial.X ^ (m * ℓ)) *
            Polynomial.X ^ (r : ℕ)) =
        if d % ℓ = r.1 then Q.coeff d else 0 := by
      intro r
      rw [Finset.sum_mul, map_sum]
      have hinner : ∀ m ∈ Finset.range (Q.natDegree / ℓ + 1),
          Polynomial.lcoeff R d
            (Polynomial.C (Q.coeff (m * ℓ + r.1)) * Polynomial.X ^ (m * ℓ) *
              Polynomial.X ^ (r : ℕ)) =
          if d = m * ℓ + r.1 then Q.coeff d else 0 := fun m _ ↦ by
        change (Polynomial.C (Q.coeff (m * ℓ + r.1)) * Polynomial.X ^ (m * ℓ) *
          Polynomial.X ^ (r : ℕ)).coeff d = _
        rw [mul_assoc, ← pow_add, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · rw [h]
        · rfl
      rw [Finset.sum_congr rfl hinner]
      by_cases hmod : d % ℓ = r.1
      · rw [ite_eq_left hmod]
        by_cases hle : d / ℓ < Q.natDegree / ℓ + 1
        · rw [Finset.sum_eq_single (d / ℓ)]
          · have hdiv : d = d / ℓ * ℓ + r.1 := by
              rw [← hmod, mul_comm]; exact (Nat.div_add_mod d ℓ).symm
            rw [ite_eq_left hdiv]
          · intro m _ hne
            refine ite_eq_right fun heq ↦ hne ?_
            have h1 := congrArg (· / ℓ) heq.symm
            rw [mul_comm m ℓ, Nat.mul_add_div hℓpos, Nat.div_eq_of_lt r.isLt, add_zero] at h1
            exact h1
          · intro hmem; exact absurd (Finset.mem_range.mpr hle) hmem
        · rw [Finset.sum_eq_zero]
          · have hgt : Q.natDegree < d := by
              have := Nat.le_of_not_lt hle; have := Nat.div_add_mod Q.natDegree ℓ
              have := Nat.mod_lt Q.natDegree hℓpos; have := Nat.div_add_mod d ℓ; nlinarith
            exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
          · intro m hm
            refine ite_eq_right fun heq ↦ hle ?_
            have h1 := congrArg (· / ℓ) heq.symm
            rw [mul_comm m ℓ, Nat.mul_add_div hℓpos, Nat.div_eq_of_lt r.isLt, add_zero] at h1
            exact h1 ▸ Finset.mem_range.mp hm
      · rw [ite_eq_right hmod]
        refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun heq ↦ hmod ?_
        have h1 := congrArg (· % ℓ) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt] at h1; exact h1
    simp_rw [hterm]
    rw [Finset.sum_eq_single ⟨d % ℓ, Nat.mod_lt d hℓpos⟩ (fun r _ hne ↦ ite_eq_right fun h ↦
      hne (Fin.ext h.symm)) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hP : Q.comp (1 + Polynomial.X) = P := by
    simp only [Q, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, add_sub_cancel_left, Polynomial.comp_X]
  conv_lhs => rw [← hP, hQ]
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  congr 1
  simp only [cycNormPolyPart, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    sub_add_cancel]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [← pow_mul, mul_comm ℓ m]

/-- Explicit `ℓ × ℓ` twisted-circulant polynomial matrix associated to `P ∈ R[X]`. -/
noncomputable def cycNormPolyMatrix (ℓ : ℕ) {R : Type*} [CommRing R] (P : R[X]) :
    Matrix (Fin ℓ) (Fin ℓ) R[X] :=
  Matrix.of fun i j ↦
    if h : j.1 ≤ i.1 then
      cycNormPolyPart ℓ P ⟨i.1 - j.1, by omega⟩
    else
      (1 + Polynomial.X) * cycNormPolyPart ℓ P ⟨i.1 + ℓ - j.1, by omega⟩

/-- Polynomial Coleman norm `N_poly(P) := det(cycNormPolyMatrix ℓ P) ∈ R[X]`. -/
noncomputable def cycNormPolyNorm (ℓ : ℕ) {R : Type*} [CommRing R] (P : R[X]) : R[X] :=
  (cycNormPolyMatrix ℓ P).det

/-- Base-change naturality of `cycNormPolyNorm` along any ring homomorphism `φ : R →+* S`. -/
theorem cycNorm_polyNorm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : R[X]) :
    (cycNormPolyNorm ℓ P).map φ = cycNormPolyNorm ℓ (P.map φ) := by
  have hpart : ∀ r : Fin ℓ, (cycNormPolyPart ℓ P r).map φ = cycNormPolyPart ℓ (P.map φ) r := by
    intro r
    have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
    set Q := P.comp (Polynomial.X - 1)
    set Q' := (P.map φ).comp (Polynomial.X - 1)
    have hQ' : Q' = Q.map φ := by simp [Q, Q', Polynomial.map_comp]
    simp only [cycNormPolyPart, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow]
    congr 1
    have hdeg_le : Q'.natDegree ≤ Q.natDegree := hQ' ▸ Polynomial.natDegree_map_le
    have hle : Q'.natDegree / ℓ + 1 ≤ Q.natDegree / ℓ + 1 :=
      Nat.add_le_add_right (Nat.div_le_div_right hdeg_le) 1
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      change Polynomial.C (φ (Q.coeff (m * ℓ + r.1))) * Polynomial.X ^ m =
        Polynomial.C (Q'.coeff (m * ℓ + r.1)) * Polynomial.X ^ m
      rw [hQ', Polynomial.coeff_map]
    · intro m hm hm'
      rw [Finset.mem_range] at hm hm'
      have hgt : Q'.natDegree < m * ℓ + r.1 := by
        have h1 := Nat.div_add_mod Q'.natDegree ℓ
        have h2 := Nat.mod_lt Q'.natDegree hℓpos
        nlinarith
      have hcoeff0 : Q'.coeff (m * ℓ + r.1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [hQ', Polynomial.coeff_map] at hcoeff0
      change Polynomial.C (φ (Q.coeff (m * ℓ + r.1))) * Polynomial.X ^ m = 0
      rw [hcoeff0, map_zero, zero_mul]
  change (Polynomial.mapRingHom φ) (cycNormPolyMatrix ℓ P).det = _
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  change (cycNormPolyMatrix ℓ P i j).map φ = cycNormPolyMatrix ℓ (P.map φ) i j
  simp only [cycNormPolyMatrix, Matrix.of_apply]
  split_ifs with h
  · exact hpart _
  · rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, hpart]

/-- **Vandermonde eigenvalue factorization** for the polynomial Coleman norm: over any integral
domain `A` extending `R` with a primitive `ℓ`-th root of unity `ζ ∈ A`,
`(N_poly P)((1 + X)^ℓ - 1) = ∏_{k < ℓ} P(ζ^k (1 + X) - 1)` in `A[X]`. -/
theorem cycNorm_polyNorm_comp_frobenius {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] {ζ : A} (hζ : IsPrimitiveRoot ζ ℓ) (P : R[X]) :
    (cycNormPolyNorm ℓ P).eval₂ (Polynomial.C.comp (algebraMap R A))
        ((1 + Polynomial.X : A[X]) ^ ℓ - 1) =
      ∏ k : Fin ℓ,
        P.eval₂ (Polynomial.C.comp (algebraMap R A))
          (Polynomial.C (ζ ^ (k : ℕ)) * (1 + Polynomial.X) - 1) := by
  let ev : R[X] →+* A[X] :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap R A))
      ((1 + Polynomial.X : A[X]) ^ ℓ - 1)
  let v : Fin ℓ → A[X] := fun k ↦ Polynomial.C (ζ ^ (k : ℕ)) * (1 + Polynomial.X)
  let V : Matrix (Fin ℓ) (Fin ℓ) A[X] := Matrix.vandermonde v
  let D : Fin ℓ → A[X] := fun k ↦ P.eval₂ (Polynomial.C.comp (algebraMap R A)) (v k - 1)
  have hmul : V * ev.mapMatrix (cycNormPolyMatrix ℓ P) = Matrix.diagonal D * V := by
    refine Matrix.ext fun k j ↦ ?_
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, Matrix.vandermonde_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    have hP_decomp := cycNorm_polyPart_decomp (ℓ := ℓ) P
    have hvk_pow : (v k) ^ ℓ = (1 + Polynomial.X : A[X]) ^ ℓ := by
      dsimp only [v]
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (k : ℕ) ℓ, pow_mul, hζ.pow_eq_one, one_pow,
        map_one, one_mul]
    have hev_k : D k = ∑ r : Fin ℓ, ev (cycNormPolyPart ℓ P r) * (v k) ^ (r : ℕ) := by
      let evk : R[X] →+* A[X] :=
        Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap R A)) (v k - 1)
      change evk P = _
      conv_lhs => rw [hP_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (Polynomial.eval₂ (Polynomial.C.comp (algebraMap R A)) (v k - 1)
        ((cycNormPolyPart ℓ P r).comp ((1 + Polynomial.X) ^ ℓ - 1) *
          (1 + Polynomial.X) ^ (r : ℕ))) = _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
        Polynomial.eval₂_X, add_sub_cancel, Polynomial.eval₂_comp]
      congr 1
      change (cycNormPolyPart ℓ P r).eval₂ (Polynomial.C.comp (algebraMap R A))
        (((1 + Polynomial.X : R[X]) ^ ℓ - 1).eval₂ (Polynomial.C.comp (algebraMap R A)) (v k - 1)) =
        _
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
        Polynomial.eval₂_X, add_sub_cancel, hvk_pow]
      rfl
    rw [hev_k, Finset.sum_mul]
    let f : Fin ℓ → Fin ℓ := fun r ↦ ⟨(r.1 + j.1) % ℓ, Nat.mod_lt _ (Fact.out : ℓ.Prime).pos⟩
    have hf_bij : Function.Bijective f := cycNorm_addShift_bijective j
    rw [← Equiv.sum_comp (Equiv.ofBijective f hf_bij)]
    symm
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set i : Fin ℓ := Equiv.ofBijective f hf_bij r
    have hi_val : i.1 = (r.1 + j.1) % ℓ := rfl
    by_cases hlt : r.1 + j.1 < ℓ
    · have hi : i.1 = r.1 + j.1 := hi_val.trans (Nat.mod_eq_of_lt hlt)
      have hji : j.1 ≤ i.1 := by omega
      have hsub : (⟨i.1 - j.1, by omega⟩ : Fin ℓ) = r := Fin.ext (by dsimp only; omega)
      have hMij : cycNormPolyMatrix ℓ P i j = cycNormPolyPart ℓ P r := by
        simp only [cycNormPolyMatrix, Matrix.of_apply, dite_eq_left hji, hsub]
      rw [hMij, hi, pow_add]
      ring
    · have hi : i.1 = r.1 + j.1 - ℓ := by
        have hlt2 : r.1 + j.1 - ℓ < ℓ := by omega
        have hsum : r.1 + j.1 = (r.1 + j.1 - ℓ) + ℓ := by omega
        rw [hi_val]
        conv_lhs => rw [hsum]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have hij : ¬ j.1 ≤ i.1 := by omega
      have hsub : (⟨i.1 + ℓ - j.1, by omega⟩ : Fin ℓ) = r := Fin.ext (by dsimp only; omega)
      have hMij : cycNormPolyMatrix ℓ P i j = (1 + Polynomial.X) * cycNormPolyPart ℓ P r := by
        simp only [cycNormPolyMatrix, Matrix.of_apply, dite_eq_right hij, hsub]
      have hev1 : ev (1 + Polynomial.X) = (v k) ^ ℓ := by
        change Polynomial.eval₂ (Polynomial.C.comp (algebraMap R A))
          ((1 + Polynomial.X : A[X]) ^ ℓ - 1) (1 + Polynomial.X) = (v k) ^ ℓ
        rw [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, add_sub_cancel, hvk_pow]
      rw [hMij, map_mul, hev1]
      have hpow : (v k) ^ r.1 * (v k) ^ j.1 = (v k) ^ i.1 * (v k) ^ ℓ := by
        rw [← pow_add, ← pow_add, hi, Nat.sub_add_cancel (by omega)]
      calc ev (cycNormPolyPart ℓ P r) * (v k) ^ r.1 * (v k) ^ j.1
          = ev (cycNormPolyPart ℓ P r) * ((v k) ^ r.1 * (v k) ^ j.1) := by ring
        _ = ev (cycNormPolyPart ℓ P r) * ((v k) ^ i.1 * (v k) ^ ℓ) := by rw [hpow]
        _ = (v k) ^ i.1 * ((v k) ^ ℓ * ev (cycNormPolyPart ℓ P r)) := by ring
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det] at hdet
  have hV_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    have h1X : (1 + Polynomial.X : A[X]) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : A[X] ↦ p.coeff 0) h0; simp at hc
    exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt))
      (Polynomial.C_injective (mul_right_cancel₀ h1X hab)))
  refine mul_left_cancel₀ hV_ne ?_
  change V.det * ev (cycNormPolyMatrix ℓ P).det = V.det * ∏ k, D k; rw [hdet, mul_comm]

/-- On polynomials `P ∈ O[X]`, `cycNormColemanNorm hp (P : O⟦X⟧)` equals
`(cycNormPolyNorm ℓ P : O⟦X⟧)`. -/
theorem cycNorm_colemanNorm_coe_poly {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O) (P : O[X]) :
    cycNormColemanNorm hp (P : O⟦X⟧) = (cycNormPolyNorm ℓ P : O⟦X⟧) := by
  apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
  ext n g
  simp only [TauCeti.Iwasawa.iwasawaCoordinate_apply, cycNorm_levelCoordinate_colemanNorm]
  let lvlPoly : O[X] →+* MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ n))) :=
    (TauCeti.Iwasawa.levelCoordinate hp n).toRingHom.comp
      (Polynomial.coeToPowerSeries.ringHom (R := O))
  suffices hmat : cycNormLevelMatrix ℓ O n
      (TauCeti.Iwasawa.levelCoordinate hp (n + 1) (P : O⟦X⟧)) =
      lvlPoly.mapMatrix (cycNormPolyMatrix ℓ P) by
    change ((cycNormLevelMatrix ℓ O n _).det).coeff g = _
    rw [hmat, ← RingHom.map_det]
    rfl
  refine Matrix.ext fun i j ↦ ?_
  have hP := cycNorm_polyPart_decomp (ℓ := ℓ) P
  have heval_P : TauCeti.Iwasawa.levelCoordinate hp (n + 1) (P : O⟦X⟧) =
      ∑ r : Fin ℓ,
        cycNormLevelFrobEmb ℓ O n
          (TauCeti.Iwasawa.levelCoordinate hp n (cycNormPolyPart ℓ P r : O⟦X⟧)) *
          MonoidAlgebra.single (Multiplicative.ofAdd ((r : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 := by
    let φ : O[X] →+* MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ (n + 1)))) :=
      (TauCeti.Iwasawa.levelCoordinate hp (n + 1)).toRingHom.comp
        (Polynomial.coeToPowerSeries.ringHom (R := O))
    change φ P = _
    conv_lhs => rw [hP]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change TauCeti.Iwasawa.levelCoordinate hp (n + 1)
      (((cycNormPolyPart ℓ P r).comp ((1 + Polynomial.X) ^ ℓ - 1) *
        (1 + Polynomial.X) ^ (r : ℕ) : O[X]) : O⟦X⟧) = _
    rw [Polynomial.coe_mul, map_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X, TauCeti.Iwasawa.levelCoordinate_one_add_X_pow]
    congr 1
    have hcomp : (((cycNormPolyPart ℓ P r).comp ((1 + Polynomial.X) ^ ℓ - 1) : O[X]) : O⟦X⟧) =
        PowerSeries.subst ((1 + X : O⟦X⟧) ^ ℓ - 1) (cycNormPolyPart ℓ P r : O⟦X⟧) := by
      have hs : HasSubst ((1 + X : O⟦X⟧) ^ ℓ - 1) := HasSubst.of_constantCoeff_zero' (by simp)
      rw [subst_coe hs, Polynomial.aeval_eq_sum_range, Polynomial.comp,
        Polynomial.eval₂_eq_sum_range]
      change Polynomial.coeToPowerSeries.ringHom _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def, PowerSeries.algebraMap_eq]
    rw [hcomp, cycNorm_levelCoordinate_subst_frobenius]
  have hmul_j : TauCeti.Iwasawa.levelCoordinate hp (n + 1) (P : O⟦X⟧) *
      MonoidAlgebra.single (Multiplicative.ofAdd ((j : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 =
      ∑ k : Fin ℓ,
        cycNormLevelFrobEmb ℓ O n (lvlPoly (cycNormPolyMatrix ℓ P k j)) *
          MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod (ℓ ^ (n + 1)))) 1 := by
    rw [heval_P, Finset.sum_mul]
    let f : Fin ℓ → Fin ℓ := fun r ↦ ⟨(r.1 + j.1) % ℓ, Nat.mod_lt _ (Fact.out : ℓ.Prime).pos⟩
    have hf_bij : Function.Bijective f := cycNorm_addShift_bijective j
    conv_rhs => rw [← Equiv.sum_comp (Equiv.ofBijective f hf_bij)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set k : Fin ℓ := Equiv.ofBijective f hf_bij r
    have hk_val : k.1 = (r.1 + j.1) % ℓ := rfl
    rw [mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
    by_cases hlt : r.1 + j.1 < ℓ
    · have hk : k.1 = r.1 + j.1 := hk_val.trans (Nat.mod_eq_of_lt hlt)
      have hjk : j.1 ≤ k.1 := by omega
      have hsub : (⟨k.1 - j.1, by omega⟩ : Fin ℓ) = r := Fin.ext (by dsimp only; omega)
      have hMkj : cycNormPolyMatrix ℓ P k j = cycNormPolyPart ℓ P r := by
        simp only [cycNormPolyMatrix, Matrix.of_apply, dite_eq_left hjk, hsub]
      rw [hMkj]
      congr 2
      apply Multiplicative.toAdd.injective
      change ((r.1 : ZMod (ℓ ^ (n + 1))) + (j.1 : ZMod (ℓ ^ (n + 1)))) =
        (k.1 : ZMod (ℓ ^ (n + 1)))
      rw [← Nat.cast_add, hk]
    · have hk : k.1 = r.1 + j.1 - ℓ := by
        have hlt2 : r.1 + j.1 - ℓ < ℓ := by omega
        have hsum : r.1 + j.1 = (r.1 + j.1 - ℓ) + ℓ := by omega
        rw [hk_val]
        conv_lhs => rw [hsum]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have hjk : ¬ j.1 ≤ k.1 := by omega
      have hsub : (⟨k.1 + ℓ - j.1, by omega⟩ : Fin ℓ) = r := Fin.ext (by dsimp only; omega)
      have hMkj : cycNormPolyMatrix ℓ P k j = (1 + Polynomial.X) * cycNormPolyPart ℓ P r := by
        simp only [cycNormPolyMatrix, Matrix.of_apply, dite_eq_right hjk, hsub]
      have h1X : lvlPoly (1 + Polynomial.X) =
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (ℓ ^ n))) 1 := by
        change TauCeti.Iwasawa.levelCoordinate hp n (((1 + Polynomial.X : O[X]) : O⟦X⟧)) = _
        rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
        have := TauCeti.Iwasawa.levelCoordinate_one_add_X_pow hp n 1
        simpa only [pow_one, Nat.cast_one] using this
      rw [hMkj, map_mul, map_mul, h1X, cycNorm_levelFrobEmb_single,
        mul_comm (MonoidAlgebra.single _ 1), mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
      congr 2
      apply Multiplicative.toAdd.injective
      change ((r.1 : ZMod (ℓ ^ (n + 1))) + (j.1 : ZMod (ℓ ^ (n + 1)))) =
        cycNormMulEllAddHom ℓ n 1 + (k.1 : ZMod (ℓ ^ (n + 1)))
      rw [← Nat.cast_one (R := ZMod (ℓ ^ n)), cycNorm_mulEllAddHom_natCast, mul_one,
        ← Nat.cast_add, ← Nat.cast_add, hk, Nat.add_sub_cancel' (by omega)]
  change cycNormLevelCoeff ℓ O n i _ = lvlPoly (cycNormPolyMatrix ℓ P i j)
  rw [hmul_j, cycNorm_levelCoeff_sum_frob]

private theorem cycNorm_dvd_finset_prod_sub {R ι : Type*} [CommRing R] (s : Finset ι)
    {d : R} {a b : ι → R} (h : ∀ i ∈ s, d ∣ a i - b i) :
    d ∣ (∏ i ∈ s, a i) - ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have hrew : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma cycNorm_geom_dvd {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    a - 1 ∣ a ^ k - 1 :=
  ⟨∑ j ∈ Finset.range k, a ^ j, by rw [mul_comm, geom_sum_mul]⟩

private theorem cycNorm_isHausdorff_span_ell_padicComplexInt :
    IsHausdorff (Ideal.span {(ℓ : 𝓞_ℂ_[ℓ])}) 𝓞_ℂ_[ℓ] := by
  refine ⟨fun x hx ↦ ?_⟩
  apply Subtype.ext
  change (x : ℂ_[ℓ]) = 0
  by_contra hx0
  have hpos : 0 < ‖(x : ℂ_[ℓ])‖ := norm_pos_iff.mpr hx0
  have hnorm_le : ∀ n : ℕ, ‖(x : ℂ_[ℓ])‖ ≤ ((ℓ : ℝ)⁻¹) ^ n := fun n ↦ by
    have hmem : x ∈ Ideal.span {(ℓ : 𝓞_ℂ_[ℓ]) ^ n} := by
      rw [← Ideal.span_singleton_pow]
      simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx n
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
    have hy_le : ‖(y : ℂ_[ℓ])‖ ≤ 1 := by
      have hv : (PadicComplex.valued ℓ).v (y : ℂ_[ℓ]) ≤ 1 := y.2
      rw [← NNReal.coe_le_coe, PadicComplex.valuation_coe] at hv
      simpa using hv
    have hx_coe : (x : ℂ_[ℓ]) = (ℓ : ℂ_[ℓ]) ^ n * (y : ℂ_[ℓ]) := by
      simpa using congrArg Subtype.val hy
    rw [hx_coe, norm_mul, norm_pow, PadicComplex.norm_p]
    exact mul_le_of_le_one_right (by positivity) hy_le
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((ℓ : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt))
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
  linarith [hnorm_le n]

/-- **Exact Coleman Norm Product Identity on `ℤ_[ℓ]⟦X⟧`**: for any primitive `ℓ`-th root of unity
`ζ ∈ 𝓞_ℂ_[ℓ]` and every power series `f ∈ ℤ_[ℓ]⟦X⟧`,
`(N_coleman f)((1 + X)^ℓ - 1) = ∏_{k : Fin ℓ} f(ζ^k (1 + X) - 1)` in `𝓞_ℂ_[ℓ]⟦X⟧`. -/
theorem cycNorm_colemanNorm_subst_frobenius {ζ : 𝓞_ℂ_[ℓ]} (hζ : IsPrimitiveRoot ζ ℓ)
    (f : ℤ_[ℓ]⟦X⟧) :
    let hp : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
    PowerSeries.subst ((1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ - 1)
        (PowerSeries.map (PadicComplex.integralCoefficientMap ℓ) (cycNormColemanNorm hp f)) =
      ∏ k : Fin ℓ, TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k f := by
  intro hp
  let ι := PadicComplex.integralCoefficientMap ℓ
  let _ : Algebra ℤ_[ℓ] 𝓞_ℂ_[ℓ] := ι.toAlgebra
  let _ : IsHausdorff (Ideal.span {(ℓ : 𝓞_ℂ_[ℓ])}) 𝓞_ℂ_[ℓ] :=
    cycNorm_isHausdorff_span_ell_padicComplexInt
  have hs_O : HasSubst ((1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ - 1) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  set Δ : 𝓞_ℂ_[ℓ]⟦X⟧ :=
    PowerSeries.subst ((1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ - 1)
        (PowerSeries.map ι (cycNormColemanNorm hp f)) -
      ∏ k : Fin ℓ, TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k f
  suffices hΔ : Δ = 0 from sub_eq_zero.mp hΔ
  have hmem_iInf : Δ ∈ ⨅ n : ℕ, Ideal.span {(1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ ^ n - 1} := by
    refine Ideal.mem_iInf.mpr fun n ↦ ?_
    have hsucc : Δ ∈ Ideal.span {(1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ ^ (n + 1) - 1} := by
      have _ : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (Fact.out : ℓ.Prime).ne_zero⟩
      let x := TauCeti.Iwasawa.levelCoordinate hp (n + 1) f
      let P : ℤ_[ℓ][X] := ∑ z : ZMod (ℓ ^ (n + 1)),
        Polynomial.C (x.coeff (Multiplicative.ofAdd z)) * (1 + Polynomial.X) ^ z.val
      have hP_lvl : TauCeti.Iwasawa.levelCoordinate hp (n + 1) (P : ℤ_[ℓ]⟦X⟧) = x := by
        let φ : ℤ_[ℓ][X] →+* MonoidAlgebra ℤ_[ℓ] (Multiplicative (ZMod (ℓ ^ (n + 1)))) :=
          (TauCeti.Iwasawa.levelCoordinate hp (n + 1)).toRingHom.comp
            (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[ℓ]))
        change φ P = x
        rw [map_sum]
        have hterm : ∀ z : ZMod (ℓ ^ (n + 1)),
            φ (Polynomial.C (x.coeff (Multiplicative.ofAdd z)) * (1 + Polynomial.X) ^ z.val) =
            MonoidAlgebra.single (Multiplicative.ofAdd z) (x.coeff (Multiplicative.ofAdd z)) :=
          fun z ↦ by
            change TauCeti.Iwasawa.levelCoordinate hp (n + 1)
              (((Polynomial.C (x.coeff (Multiplicative.ofAdd z)) *
                (1 + Polynomial.X) ^ z.val : ℤ_[ℓ][X]) : ℤ_[ℓ]⟦X⟧)) = _
            rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add,
              Polynomial.coe_one, Polynomial.coe_X, map_mul, TauCeti.Iwasawa.levelCoordinate_C,
              TauCeti.Iwasawa.levelCoordinate_one_add_X_pow, MonoidAlgebra.single_mul_single,
              one_mul, mul_one, ZMod.natCast_zmod_val]
        simp_rw [hterm]
        refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ ?_)
        let z : ZMod (ℓ ^ (n + 1)) := Multiplicative.toAdd g
        change (∑ z' : ZMod (ℓ ^ (n + 1)),
          MonoidAlgebra.single (Multiplicative.ofAdd z') (x.coeff (Multiplicative.ofAdd z'))).coeff
            (Multiplicative.ofAdd z) = x.coeff (Multiplicative.ofAdd z)
        simp only [cycNorm_coeff_finset_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          Multiplicative.ofAdd.injective.eq_iff]
        rw [Finset.sum_eq_single z (fun z' _ hne ↦ ite_eq_right hne)
          (fun h ↦ absurd (Finset.mem_univ z) h), ite_eq_left rfl]
      have hdiv_fP : (1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ ^ (n + 1) - 1 ∣ f - (P : ℤ_[ℓ]⟦X⟧) := by
        rw [← TauCeti.Iwasawa.levelCoordinate_eq_zero_iff hp (n + 1), map_sub, hP_lvl, sub_self]
      have hdiv_NfP : (1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ ^ n - 1 ∣
          cycNormColemanNorm hp f - cycNormColemanNorm hp (P : ℤ_[ℓ]⟦X⟧) := by
        rw [← TauCeti.Iwasawa.levelCoordinate_eq_zero_iff hp n, map_sub,
          cycNorm_levelCoordinate_colemanNorm, cycNorm_levelCoordinate_colemanNorm,
          hP_lvl, sub_self]
      have hdiv_lhs : (1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ ^ (n + 1) - 1 ∣
          PowerSeries.subst ((1 + X) ^ ℓ - 1) (PowerSeries.map ι (cycNormColemanNorm hp f)) -
            PowerSeries.subst ((1 + X) ^ ℓ - 1)
              (PowerSeries.map ι (cycNormColemanNorm hp (P : ℤ_[ℓ]⟦X⟧))) := by
        obtain ⟨q, hq⟩ := hdiv_NfP
        refine ⟨PowerSeries.subst ((1 + X) ^ ℓ - 1) (PowerSeries.map ι q), ?_⟩
        simp only [← PowerSeries.coe_substAlgHom hs_O]
        rw [← map_sub, ← map_sub, hq, map_mul, map_mul, map_sub, map_pow, map_add, map_one, map_X,
          map_sub, map_pow, map_add, map_one, PowerSeries.substAlgHom_X, add_sub_cancel, ← pow_mul,
          ← pow_succ']
      have hdiv_rhs : (1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ ^ (n + 1) - 1 ∣
          (∏ k : Fin ℓ, TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k f) -
            ∏ k : Fin ℓ,
              TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k (P : ℤ_[ℓ]⟦X⟧) := by
        refine cycNorm_dvd_finset_prod_sub Finset.univ fun k _ ↦ ?_
        obtain ⟨q, hq⟩ := hdiv_fP
        refine ⟨TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k q, ?_⟩
        rw [← map_sub, hq, map_mul, map_sub, map_one,
          TauCeti.IwasawaAveraging.rootTranslation_one_add_X_pow, mul_pow, ← map_pow,
          pow_succ' ℓ n, ← pow_mul, ← mul_assoc, mul_comm (k : ℕ) ℓ, mul_assoc, pow_mul,
          hζ.pow_eq_one, one_pow, map_one, one_mul, ← pow_succ']
      have hpoly_eq :
          PowerSeries.subst ((1 + X) ^ ℓ - 1)
              (PowerSeries.map ι (cycNormColemanNorm hp (P : ℤ_[ℓ]⟦X⟧))) =
            ∏ k : Fin ℓ,
              TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k (P : ℤ_[ℓ]⟦X⟧) := by
        rw [cycNorm_colemanNorm_coe_poly hp P]
        have hV := cycNorm_polyNorm_comp_frobenius (ℓ := ℓ) (R := ℤ_[ℓ]) (A := 𝓞_ℂ_[ℓ]) hζ P
        have hV_ps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := 𝓞_ℂ_[ℓ])) hV
        simp only [map_prod, Polynomial.coeToPowerSeries.ringHom_apply] at hV_ps
        have hev_coe : ∀ (Q : ℤ_[ℓ][X]) (u : 𝓞_ℂ_[ℓ][X]),
            ((Q.eval₂ (Polynomial.C.comp (algebraMap ℤ_[ℓ] 𝓞_ℂ_[ℓ])) u : 𝓞_ℂ_[ℓ][X]) :
              𝓞_ℂ_[ℓ]⟦X⟧) = Q.eval₂ (PowerSeries.C.comp ι) (u : 𝓞_ℂ_[ℓ]⟦X⟧) := fun Q u ↦ by
          change Polynomial.coeToPowerSeries.ringHom _ = _
          rw [Polynomial.hom_eval₂]
          congr 1
          ext a
          simp [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
        have hlhs : PowerSeries.subst ((1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ - 1)
            (PowerSeries.map ι (cycNormPolyNorm ℓ P : ℤ_[ℓ]⟦X⟧)) =
            (((cycNormPolyNorm ℓ P).eval₂ (Polynomial.C.comp (algebraMap ℤ_[ℓ] 𝓞_ℂ_[ℓ]))
              ((1 + Polynomial.X : 𝓞_ℂ_[ℓ][X]) ^ ℓ - 1) : 𝓞_ℂ_[ℓ][X]) : 𝓞_ℂ_[ℓ]⟦X⟧) := by
          rw [hev_coe, ← Polynomial.polynomial_map_coe, subst_coe hs_O,
            Polynomial.aeval_def, Polynomial.eval₂_map]
          simp [PowerSeries.algebraMap_eq]
        have hrhs : ∀ k : Fin ℓ,
            TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k (P : ℤ_[ℓ]⟦X⟧) =
            ((P.eval₂ (Polynomial.C.comp (algebraMap ℤ_[ℓ] 𝓞_ℂ_[ℓ]))
              (Polynomial.C (ζ ^ (k : ℕ)) * (1 + Polynomial.X) - 1) : 𝓞_ℂ_[ℓ][X]) :
              𝓞_ℂ_[ℓ]⟦X⟧) := fun k ↦ by
          rw [hev_coe, TauCeti.IwasawaAveraging.rootTranslation_coe]
          simp [ι]
        rw [hlhs, hV_ps]
        exact Finset.prod_congr rfl fun k _ ↦ (hrhs k).symm
      rw [Ideal.mem_span_singleton]
      have hΔ_rew : Δ =
          (PowerSeries.subst ((1 + X) ^ ℓ - 1) (PowerSeries.map ι (cycNormColemanNorm hp f)) -
            PowerSeries.subst ((1 + X) ^ ℓ - 1)
              (PowerSeries.map ι (cycNormColemanNorm hp (P : ℤ_[ℓ]⟦X⟧)))) -
          ((∏ k : Fin ℓ, TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k f) -
            ∏ k : Fin ℓ,
              TauCeti.IwasawaAveraging.rootTranslation ℓ ζ hζ.pow_eq_one k (P : ℤ_[ℓ]⟦X⟧)) := by
        dsimp only [Δ]; rw [hpoly_eq]; ring
      rw [hΔ_rew]
      exact dvd_sub hdiv_lhs hdiv_rhs
    have hdvd_n : (1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ ^ n - 1 ∣ (1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ ^ (n + 1) - 1 := by
      rw [pow_succ ℓ n, pow_mul]
      exact cycNorm_geom_dvd ((1 + X : 𝓞_ℂ_[ℓ]⟦X⟧) ^ ℓ ^ n) ℓ
    exact Ideal.mem_span_singleton.mpr (hdvd_n.trans (Ideal.mem_span_singleton.mp hsucc))
  rwa [PowerSeries.iInf_span_one_add_X_pow_sub_one_eq_bot (I := Ideal.span {(ℓ : 𝓞_ℂ_[ℓ])})
    (Ideal.mem_span_singleton_self _), Ideal.mem_bot] at hmem_iInf

private theorem cycNorm_prod_zeta_mul_sub_one {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} (hζ : IsPrimitiveRoot ζ ℓ) (hodd : ℓ ≠ 2) (Y : A[X]) :
    ∏ k : Fin ℓ, (Polynomial.C (ζ ^ (k : ℕ)) * Y - 1) = Y ^ ℓ - 1 := by
  classical
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hdeg_Xℓ : (Polynomial.X ^ ℓ - 1 : A[X]).natDegree = ℓ := by
    rw [← Polynomial.C_1 (R := A)]; exact Polynomial.natDegree_X_pow_sub_C (n := ℓ) (a := (1 : A))
  have hroot_prod : ∏ k : Fin ℓ, (Polynomial.X - Polynomial.C (ζ ^ (k : ℕ))) =
      Polynomial.X ^ ℓ - 1 := by
    have hinj : Set.InjOn (fun k : Fin ℓ ↦ ζ ^ (k : ℕ))
        ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)) :=
      fun a _ b _ hab ↦ Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hab)
    have hcard_im : (Finset.univ.image fun k : Fin ℓ ↦ ζ ^ (k : ℕ)).card = ℓ := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : (Finset.univ.image fun k : Fin ℓ ↦ ζ ^ (k : ℕ)).val ≤
        (Polynomial.X ^ ℓ - 1 : A[X]).roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz; rw [Finset.mem_val, Finset.mem_image] at hz; obtain ⟨k, _, rfl⟩ := hz
      rw [← Polynomial.C_1 (R := A),
        Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hℓpos (1 : A)), Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        ← pow_mul, mul_comm (k : ℕ) ℓ, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    have hcard : (Polynomial.X ^ ℓ - 1 : A[X]).roots.card = ℓ :=
      le_antisymm ((Polynomial.card_roots' _).trans_eq hdeg_Xℓ)
        (calc ℓ = (Finset.univ.image fun k : Fin ℓ ↦ ζ ^ (k : ℕ)).val.card := hcard_im.symm
          _ ≤ (Polynomial.X ^ ℓ - 1 : A[X]).roots.card := Multiset.card_le_card hsub)
    have hmon : (Polynomial.X ^ ℓ - 1 : A[X]).Monic := by
      rw [← Polynomial.C_1 (R := A)]; exact Polynomial.monic_X_pow_sub_C (1 : A) hℓpos.ne'
    have hroots_eq : (Polynomial.X ^ ℓ - 1 : A[X]).roots =
        (Finset.univ.image fun k : Fin ℓ ↦ ζ ^ (k : ℕ)).val :=
      (Multiset.eq_of_le_of_card_le hsub (by rw [hcard, Finset.card_val, hcard_im])).symm
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
      (by rw [hcard, hdeg_Xℓ])
    rw [hroots_eq] at hprod
    change ∏ z ∈ Finset.univ.image (fun k : Fin ℓ ↦ ζ ^ (k : ℕ)), (Polynomial.X - Polynomial.C z) =
      _ at hprod
    rwa [Finset.prod_image hinj] at hprod
  have hprod_Y : ∏ k : Fin ℓ, (Y - Polynomial.C (ζ ^ (k : ℕ))) = Y ^ ℓ - 1 := by
    have hc := congrArg (fun p : A[X] ↦ p.comp Y) hroot_prod
    simpa [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.one_comp] using hc
  have hζ_prod : (∏ k : Fin ℓ, ζ ^ (k : ℕ)) = 1 := by
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ k : Fin ℓ, (k : ℕ) = ℓ * (ℓ - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) ℓ, Finset.sum_range_id]
    have hdvd : ℓ ∣ ∑ k : Fin ℓ, (k : ℕ) := by
      rw [hsum]; rcases (Fact.out : ℓ.Prime).odd_of_ne_two hodd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h2 : ℓ * (ℓ - 1) = 2 * (ℓ * m) := by rw [hm]; simp only [Nat.add_sub_cancel]; ring
      rw [h2, Nat.mul_div_right _ (by norm_num)]
    obtain ⟨q, hq⟩ := hdvd; rw [hq, pow_mul, hζ.pow_eq_one, one_pow]
  let invF : Fin ℓ → Fin ℓ := fun k ↦ ⟨(ℓ - k.1) % ℓ, Nat.mod_lt _ hℓpos⟩
  have hinv_bij : Function.Bijective invF := by
    refine (Fintype.bijective_iff_injective_and_card invF).mpr ⟨fun a b hab ↦ ?_, rfl⟩
    have h1 : (ℓ - a.1) % ℓ = (ℓ - b.1) % ℓ := congrArg Fin.val hab
    apply Fin.ext
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · omega
    · rw [ha, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [hb, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hfactor : ∀ k : Fin ℓ,
      Polynomial.C (ζ ^ (k : ℕ)) * Y - 1 =
        Polynomial.C (ζ ^ (k : ℕ)) * (Y - Polynomial.C (ζ ^ (invF k : ℕ))) := fun k ↦ by
    rw [mul_sub, ← map_mul, ← pow_add]
    have hpow1 : ζ ^ ((k : ℕ) + (invF k : ℕ)) = 1 := by
      by_cases hk : k.1 = 0
      · have hinv0 : (invF k : ℕ) = 0 := by
          change (ℓ - k.1) % ℓ = 0; rw [hk, Nat.sub_zero, Nat.mod_self]
        rw [hk, hinv0, add_zero, pow_zero]
      · have hinvk : (invF k : ℕ) = ℓ - k.1 := by
          change (ℓ - k.1) % ℓ = ℓ - k.1; exact Nat.mod_eq_of_lt (by omega)
        rw [hinvk, Nat.add_sub_of_le (le_of_lt k.isLt), hζ.pow_eq_one]
    rw [hpow1, map_one]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, ← map_prod, hζ_prod, map_one, one_mul,
    Fintype.prod_bijective invF hinv_bij _ (fun k : Fin ℓ ↦ Y - Polynomial.C (ζ ^ (k : ℕ)))
      (fun _ ↦ rfl)]
  exact hprod_Y

/-- **Polynomial Coleman norm invariance of `(1 + X)^a - 1`** over `ℤ`: for odd `ℓ` and `ℓ ∤ a`,
`N_poly((1 + X)^a - 1) = (1 + X)^a - 1` in `ℤ[X]`. -/
theorem cycNorm_polyNorm_one_add_X_pow_sub_one_int (hodd : ℓ ≠ 2) {a : ℕ} (ha : ¬ ℓ ∣ a) :
    cycNormPolyNorm ℓ ((1 + Polynomial.X : ℤ[X]) ^ a - 1) = (1 + Polynomial.X) ^ a - 1 := by
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hcop : a.Coprime ℓ := ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr ha).symm
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ℓ)) ℓ :=
    Complex.isPrimitiveRoot_exp ℓ hℓpos.ne'
  have hV := cycNorm_polyNorm_comp_frobenius (ℓ := ℓ) (R := ℤ) (A := ℂ) hζ
    ((1 + Polynomial.X : ℤ[X]) ^ a - 1)
  have hrhs :
      (∏ k : Fin ℓ, ((1 + Polynomial.X : ℤ[X]) ^ a - 1).eval₂
          (Polynomial.C.comp (algebraMap ℤ ℂ))
          (Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / ℓ) ^ (k : ℕ)) *
            (1 + Polynomial.X) - 1)) =
      ((1 + Polynomial.X : ℂ[X]) ^ a - 1).comp ((1 + Polynomial.X : ℂ[X]) ^ ℓ - 1) := by
    let mulA : Fin ℓ → Fin ℓ := fun k ↦ ⟨(a * k.1) % ℓ, Nat.mod_lt _ hℓpos⟩
    have hmulA_bij : Function.Bijective mulA := by
      refine (Fintype.bijective_iff_injective_and_card mulA).mpr ⟨fun x y hxy ↦ ?_, rfl⟩
      have h1 : (a * x.1) % ℓ = (a * y.1) % ℓ := congrArg Fin.val hxy
      have hmod : ((a : ZMod ℓ) * (x.1 : ZMod ℓ)) = (a : ZMod ℓ) * (y.1 : ZMod ℓ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
        exact h1
      have ha_unit : IsUnit (a : ZMod ℓ) := (ZMod.isUnit_iff_coprime a ℓ).mpr hcop
      have h2 := (ZMod.natCast_eq_natCast_iff' x.1 y.1 ℓ).mp (ha_unit.mul_left_cancel hmod)
      rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h2
      exact Fin.ext h2
    have hterm : ∀ k : Fin ℓ,
        ((1 + Polynomial.X : ℤ[X]) ^ a - 1).eval₂ (Polynomial.C.comp (algebraMap ℤ ℂ))
          (Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / ℓ) ^ (k : ℕ)) *
            (1 + Polynomial.X) - 1) =
        Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / ℓ) ^ (mulA k : ℕ)) *
          (1 + Polynomial.X : ℂ[X]) ^ a - 1 := fun k ↦ by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_one, Polynomial.eval₂_X, add_sub_cancel, mul_pow, ← map_pow, ← pow_mul]
      congr 2
      have hdiv : a * k.1 = ℓ * ((a * k.1) / ℓ) + (mulA k : ℕ) := (Nat.div_add_mod (a * k.1) ℓ).symm
      rw [mul_comm k.1 a, hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    simp_rw [hterm]
    rw [Fintype.prod_bijective mulA hmulA_bij _
      (fun k : Fin ℓ ↦ Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / ℓ) ^ (k : ℕ)) *
        (1 + Polynomial.X : ℂ[X]) ^ a - 1) (fun _ ↦ rfl),
      cycNorm_prod_zeta_mul_sub_one hζ hodd ((1 + Polynomial.X : ℂ[X]) ^ a)]
    simp [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp,
      Polynomial.X_comp, ← pow_mul, mul_comm a ℓ]
  rw [hrhs] at hV
  have hlhs : (cycNormPolyNorm ℓ ((1 + Polynomial.X : ℤ[X]) ^ a - 1)).eval₂
      (Polynomial.C.comp (algebraMap ℤ ℂ)) ((1 + Polynomial.X : ℂ[X]) ^ ℓ - 1) =
      ((cycNormPolyNorm ℓ ((1 + Polynomial.X : ℤ[X]) ^ a - 1)).map (Int.castRingHom ℂ)).comp
        ((1 + Polynomial.X : ℂ[X]) ^ ℓ - 1) := by
    rw [Polynomial.comp, Polynomial.eval₂_map]
    rfl
  rw [hlhs] at hV
  have hC_eq : (cycNormPolyNorm ℓ ((1 + Polynomial.X : ℤ[X]) ^ a - 1)).map (Int.castRingHom ℂ) =
      ((1 + Polynomial.X : ℤ[X]) ^ a - 1).map (Int.castRingHom ℂ) :=
    cycNorm_comp_one_add_X_pow_sub_one_injective (by
      simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_X] using hV)
  exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hC_eq

/-- **Coleman norm invariance of `(1 + X)^a - 1`** over any complete Noetherian local ring `O`
with `(ℓ : O) ∈ 𝔪_O` (`ℓ` odd, `ℓ ∤ a`): `N_coleman((1 + X)^a - 1) = (1 + X)^a - 1`. -/
theorem cycNorm_colemanNorm_one_add_X_pow_sub_one {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O)
    (hodd : ℓ ≠ 2) {a : ℕ} (ha : ¬ ℓ ∣ a) :
    cycNormColemanNorm hp ((1 + X : O⟦X⟧) ^ a - 1) = (1 + X : O⟦X⟧) ^ a - 1 := by
  have hpoly : cycNormPolyNorm ℓ ((1 + Polynomial.X : O[X]) ^ a - 1) =
      (1 + Polynomial.X : O[X]) ^ a - 1 := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom O))
      (cycNorm_polyNorm_one_add_X_pow_sub_one_int (ℓ := ℓ) hodd ha)
    rw [cycNorm_polyNorm_map] at hmap
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X] using hmap
  rw [← show (((1 + Polynomial.X : O[X]) ^ a - 1 : O[X]) : O⟦X⟧) = (1 + X : O⟦X⟧) ^ a - 1 by simp,
    cycNorm_colemanNorm_coe_poly hp, hpoly]

/-- **Smoothed cyclotomic unit power series** `η_c(T) = ∑_{j=0}^{c-1} (1 + T)^j ∈ O⟦T⟧`,
satisfying `T · η_c(T) = (1 + T)^c - 1`. -/
noncomputable def cycNormSmoothedUnit (O : Type*) [CommRing O] (c : ℕ) : O⟦X⟧ :=
  ∑ j ∈ Finset.range c, (1 + X : O⟦X⟧) ^ j

/-- Clearing identity `X * cycNormSmoothedUnit O c = (1 + X)^c - 1`. -/
theorem cycNorm_X_mul_smoothedUnit (O : Type*) [CommRing O] (c : ℕ) :
    (X : O⟦X⟧) * cycNormSmoothedUnit O c = (1 + X : O⟦X⟧) ^ c - 1 := by
  have h := geom_sum_mul (1 + X : O⟦X⟧) c; rw [add_sub_cancel_left] at h
  rw [mul_comm, cycNormSmoothedUnit, h]

/-- Constant coefficient of `cycNormSmoothedUnit O c` is `c`. -/
@[simp]
theorem cycNorm_constantCoeff_smoothedUnit (O : Type*) [CommRing O] (c : ℕ) :
    constantCoeff (cycNormSmoothedUnit O c) = (c : O) := by simp [cycNormSmoothedUnit]

/-- Invertibility of `cycNormSmoothedUnit O c` whenever `(c : O)` is a unit. -/
theorem cycNorm_isUnit_smoothedUnit {O : Type*} [CommRing O] {c : ℕ} (hc : IsUnit (c : O)) :
    IsUnit (cycNormSmoothedUnit O c) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hc)

/-- **Coleman norm compatibility of smoothed cyclotomic units**: for odd `ℓ` and `ℓ ∤ c`,
`N_coleman (η_c) = η_c` over any complete Noetherian local ring `O` with `(ℓ : O) ∈ 𝔪_O`. -/
theorem cycNorm_colemanNorm_smoothedUnit {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O)
    (hodd : ℓ ≠ 2) {c : ℕ} (hc : ¬ ℓ ∣ c) :
    cycNormColemanNorm hp (cycNormSmoothedUnit O c) = cycNormSmoothedUnit O c := by
  let P_c : ℤ[X] := ∑ j ∈ Finset.range c, (1 + Polynomial.X) ^ j
  have hPc_int : cycNormPolyNorm ℓ P_c = P_c := by
    have hmul : Polynomial.X * P_c = (1 + Polynomial.X : ℤ[X]) ^ c - 1 := by
      have h := geom_sum_mul (1 + Polynomial.X : ℤ[X]) c; rw [add_sub_cancel_left] at h
      rw [mul_comm, h]
    have hζ := Complex.isPrimitiveRoot_exp ℓ (Fact.out : ℓ.Prime).pos.ne'
    have hVX := cycNorm_polyNorm_comp_frobenius (ℓ := ℓ) (R := ℤ) (A := ℂ) hζ Polynomial.X
    have hVP := cycNorm_polyNorm_comp_frobenius (ℓ := ℓ) (R := ℤ) (A := ℂ) hζ P_c
    have hVXP := cycNorm_polyNorm_comp_frobenius (ℓ := ℓ) (R := ℤ) (A := ℂ) hζ (Polynomial.X * P_c)
    have hprod_eq :
        ((cycNormPolyNorm ℓ Polynomial.X * cycNormPolyNorm ℓ P_c).map (Int.castRingHom ℂ)).comp
          ((1 + Polynomial.X : ℂ[X]) ^ ℓ - 1) =
        ((cycNormPolyNorm ℓ (Polynomial.X * P_c)).map (Int.castRingHom ℂ)).comp
          ((1 + Polynomial.X : ℂ[X]) ^ ℓ - 1) := by
      rw [Polynomial.map_mul, Polynomial.mul_comp]
      have h1 : ∀ Q : ℤ[X],
          (Q.map (Int.castRingHom ℂ)).comp ((1 + Polynomial.X : ℂ[X]) ^ ℓ - 1) =
            Q.eval₂ (Polynomial.C.comp (algebraMap ℤ ℂ)) ((1 + Polynomial.X : ℂ[X]) ^ ℓ - 1) :=
        fun Q ↦ by rw [Polynomial.comp, Polynomial.eval₂_map]; rfl
      rw [h1, h1, h1, hVX, hVP, hVXP, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [Polynomial.eval₂_mul]
    have hmul_poly : cycNormPolyNorm ℓ Polynomial.X * cycNormPolyNorm ℓ P_c =
        cycNormPolyNorm ℓ (Polynomial.X * P_c) :=
      Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
        (cycNorm_comp_one_add_X_pow_sub_one_injective hprod_eq)
    have hNX : cycNormPolyNorm ℓ (Polynomial.X : ℤ[X]) = Polynomial.X := by
      simpa using cycNorm_polyNorm_one_add_X_pow_sub_one_int (ℓ := ℓ) hodd
        (a := 1) (Fact.out : ℓ.Prime).not_dvd_one
    rw [hNX, hmul, cycNorm_polyNorm_one_add_X_pow_sub_one_int hodd hc, ← hmul] at hmul_poly
    exact mul_left_cancel₀ Polynomial.X_ne_zero hmul_poly
  have hmap := congrArg (Polynomial.map (Int.castRingHom O)) hPc_int
  rw [cycNorm_polyNorm_map] at hmap
  have hcoe : ((P_c.map (Int.castRingHom O) : O[X]) : O⟦X⟧) = cycNormSmoothedUnit O c := by
    rw [Polynomial.polynomial_map_coe]
    change (PowerSeries.map (Int.castRingHom O)) (Polynomial.coeToPowerSeries.ringHom P_c) = _
    simp only [P_c, cycNormSmoothedUnit, map_sum, map_pow, map_add, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, map_X]
  rw [← hcoe, cycNorm_colemanNorm_coe_poly hp, hmap]

/-- Predicate characterizing a **norm-compatible finite-level cyclotomic tower**
`u : ∀ n, O[ℤ/ℓⁿ]`: compatible under both level transitions and Coleman norms. -/
def CycNormIsNormCompatibleTower {O : Type*} [CommRing O]
    (u : ∀ n : ℕ, MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ n)))) : Prop :=
  (∀ ⦃m n : ℕ⦄ (h : m ≤ n), TauCeti.Iwasawa.levelTransition ℓ O h (u n) = u m) ∧
    (∀ n : ℕ, cycNormLevelNorm ℓ O n (u (n + 1)) = u n)

/-- **Existence and uniqueness of the Coleman interpolating series** for any norm-compatible tower
`u : ∀ n, O[ℤ/ℓⁿ]`: there exists a unique `f ∈ O⟦X⟧` matching `u` at every level, and it is a
fixed point `N_coleman f = f`. -/
theorem cycNorm_existsUnique_colemanSeries {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O)
    {u : ∀ n : ℕ, MonoidAlgebra O (Multiplicative (ZMod (ℓ ^ n)))}
    (hu : CycNormIsNormCompatibleTower u) :
    ∃! f : O⟦X⟧, (∀ n : ℕ, TauCeti.Iwasawa.levelCoordinate hp n f = u n) ∧
      cycNormColemanNorm hp f = f := by
  let f : O⟦X⟧ :=
    (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm ⟨u, TauCeti.Iwasawa.mem_levelLimit.mpr hu.1⟩
  have hf_lvl : ∀ n : ℕ, TauCeti.Iwasawa.levelCoordinate hp n f = u n := fun n ↦
    TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm hp
      ⟨u, TauCeti.Iwasawa.mem_levelLimit.mpr hu.1⟩ n
  have hf_norm : cycNormColemanNorm hp f = f := by
    apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp; ext n g
    simp only [TauCeti.Iwasawa.iwasawaCoordinate_apply, cycNorm_levelCoordinate_colemanNorm,
      hf_lvl, hu.2]
  refine ⟨f, ⟨hf_lvl, hf_norm⟩, fun g ⟨hg_lvl, _⟩ ↦
    TauCeti.Iwasawa.iwasawaCoordinate_injective hp (by ext n x; simp [hg_lvl, hf_lvl])⟩

end ColemanNormLevels

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
