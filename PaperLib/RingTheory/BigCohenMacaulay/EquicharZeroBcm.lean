module

public import PaperLib.RingTheory.BigCohenMacaulay.CoordAlg
public import PaperLib.RingTheory.BigCohenMacaulay.EquicharZeroDescent
public import PaperLib.RingTheory.BigCohenMacaulay.FrobeniusBcm

import PaperLib.RingTheory.BigCohenMacaulay.EquicharZeroEncode
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.LocalRing.Monogenic
import PaperLib.RingTheory.BigCohenMacaulay.LocalReduction

/-!
# Balanced Big Cohen–Macaulay Algebras in Equal Characteristic 0

This module proves `EquicharZeroBcm.exists_balancedBigCohenMacaulay_algebra` for every complete
Noetherian local integral domain `(R, 𝔪)` whose residue field has characteristic `0`.

## Proof strategy

If `(1 : ColimMod R x R) ∈ Ideal.ofList x • ⊤` for a list system of parameters `x` of `R`,
`ModificationExtract` yields a finite witness `w : ModWitness R x R`. By equal-characteristic
Cohen normalization (`CohenDomain`), `R` is a module-finite domain extension of
`A = k⟦X₀, …, X_{d-1}⟧` with `X i ↦ x[i]`. Choosing an `A`-linearly independent rank-`r`
basis `u` of `R ⊗_A Frac(A)` with common denominator `c ∈ A \ {0}`, we encode `R`'s structure
constants `(c, o, μ)`, monic integrality polynomials over `A` for the finitely many coefficients of
`w`, and all polynomial identities of `w` as formal power series equations over
`ℤ[X₀, …, X_{d-1}]` with `c ≠ 0`.

Applying `EquicharZeroDescent.exists_finiteField_mvPowerSeries_eval_eq_zero` produces a finite
field `k_p` of prime characteristic `p` and solutions in `A_p = k_p⟦X₀, …, X_{d-1}⟧` with
`c_p ≠ 0`. Reconstructing the finite `A_p`-subalgebra inside
`CoordAlg (Frac A_p) r c_p o_p μ_p` and quotienting by a prime lying over `(0) ⊆ A_p` gives a
complete Noetherian local domain `B_p` of characteristic `p` admitting a `ModWitness`,
contradicting `FrobeniusBcm.not_exists_modWitness`.
-/

@[expose] public section

universe u

namespace BigCohenMacaulay

namespace EquicharZeroBcm

open IsLocalRing AlgebraModification RingTheory.Sequence

section MainTheorem

private noncomputable def ratHomOfCharZeroResidue (R : Type u) [CommRing R] [IsLocalRing R]
    [CharZero (ResidueField R)] : ℚ →+* R := by
  classical
  have hunit_nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R) := fun n hn ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact Nat.cast_ne_zero.mpr hn
  let invDen (q : ℚ) : R := ((hunit_nat q.den q.den_nz).unit⁻¹ : Rˣ)
  have hmul_den : ∀ q : ℚ, ((q.num : R) * invDen q) * (q.den : R) = (q.num : R) := fun q ↦ by
    dsimp only [invDen]
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  exact
    { toFun := fun q ↦ (q.num : R) * invDen q
      map_one' := by simp [invDen]
      map_zero' := by simp
      map_mul' q₁ q₂ := by
        have hu : IsUnit ((q₁.den : R) * q₂.den * (q₁ * q₂).den) :=
          ((hunit_nat _ q₁.den_nz).mul (hunit_nat _ q₂.den_nz)).mul
            (hunit_nat _ (q₁ * q₂).den_nz)
        apply hu.mul_right_cancel
        have hint : ((q₁ * q₂).num : ℤ) * q₁.den * q₂.den =
            q₁.num * q₂.num * (q₁ * q₂).den := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          have h1 := Rat.mul_den_eq_num (q := q₁)
          have h2 := Rat.mul_den_eq_num (q := q₂)
          have h3 := Rat.mul_den_eq_num (q := q₁ * q₂)
          calc ((q₁ * q₂).num : ℚ) * q₁.den * q₂.den
              = ((q₁ * q₂ : ℚ) * (q₁ * q₂).den) * q₁.den * q₂.den := by rw [h3]
            _ = (q₁ * q₁.den) * (q₂ * q₂.den) * (q₁ * q₂).den := by ring
            _ = (q₁.num : ℚ) * q₂.num * (q₁ * q₂).den := by rw [h1, h2]
        have hcast := congrArg (Int.cast (R := R)) hint
        push_cast at hcast
        calc ((q₁ * q₂).num : R) * invDen (q₁ * q₂) *
              ((q₁.den : R) * q₂.den * (q₁ * q₂).den)
            = (((q₁ * q₂).num : R) * invDen (q₁ * q₂) * (q₁ * q₂).den) *
                (q₁.den : R) * q₂.den := by ring
          _ = ((q₁ * q₂).num : R) * (q₁.den : R) * q₂.den := by rw [hmul_den]
          _ = (q₁.num : R) * q₂.num * (q₁ * q₂).den := hcast
          _ = ((q₁.num : R) * invDen q₁ * (q₁.den : R)) *
                ((q₂.num : R) * invDen q₂ * (q₂.den : R)) * (q₁ * q₂).den := by
              rw [hmul_den, hmul_den]
          _ = (q₁.num : R) * invDen q₁ * ((q₂.num : R) * invDen q₂) *
                ((q₁.den : R) * q₂.den * (q₁ * q₂).den) := by ring
      map_add' q₁ q₂ := by
        have hu : IsUnit ((q₁.den : R) * q₂.den * (q₁ + q₂).den) :=
          ((hunit_nat _ q₁.den_nz).mul (hunit_nat _ q₂.den_nz)).mul
            (hunit_nat _ (q₁ + q₂).den_nz)
        apply hu.mul_right_cancel
        have hint : ((q₁ + q₂).num : ℤ) * q₁.den * q₂.den =
            (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          have h1 := Rat.mul_den_eq_num (q := q₁)
          have h2 := Rat.mul_den_eq_num (q := q₂)
          have h3 := Rat.mul_den_eq_num (q := q₁ + q₂)
          calc ((q₁ + q₂).num : ℚ) * q₁.den * q₂.den
              = ((q₁ + q₂ : ℚ) * (q₁ + q₂).den) * q₁.den * q₂.den := by rw [h3]
            _ = (q₁ * q₁.den * q₂.den + q₂ * q₂.den * q₁.den) *
                  (q₁ + q₂).den := by ring
            _ = (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by rw [h1, h2]
        have hcast := congrArg (Int.cast (R := R)) hint
        push_cast at hcast
        calc ((q₁ + q₂).num : R) * invDen (q₁ + q₂) *
              ((q₁.den : R) * q₂.den * (q₁ + q₂).den)
            = (((q₁ + q₂).num : R) * invDen (q₁ + q₂) * (q₁ + q₂).den) *
                (q₁.den : R) * q₂.den := by ring
          _ = ((q₁ + q₂).num : R) * (q₁.den : R) * q₂.den := by rw [hmul_den]
          _ = (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := hcast
          _ = (((q₁.num : R) * invDen q₁ * (q₁.den : R)) * q₂.den +
                ((q₂.num : R) * invDen q₂ * (q₂.den : R)) * q₁.den) *
                  (q₁ + q₂).den := by
              rw [hmul_den, hmul_den]
          _ = ((q₁.num : R) * invDen q₁ + (q₂.num : R) * invDen q₂) *
                ((q₁.den : R) * q₂.den * (q₁ + q₂).den) := by ring }

private theorem charP_false_of_desc {R : Type u} [CommRing R] [DecidableEq R]
    (x : List R) (w : ModWitness R x R)
    (r q : ℕ) (hr_pos : 0 < r) (deg : Fin q → ℕ) (z : Fin q → R)
    (kp : Type u) [Field kp] (p : ℕ) [hp_prime : Fact p.Prime] [hcharP_kp : CharP kp p]
    (yVp : DescVar r q deg → MvPowerSeries (Fin x.length) kp)
    (hyp_P : ∀ P ∈ descEqList x w r q deg z, MvPolynomial.eval₂ (evPS kp) yVp P = 0)
    (hyp_nz : yVp .cVar ≠ 0) : False := by
  classical
  let d : ℕ := x.length
  let A_p : Type u := MvPowerSeries (Fin d) kp
  let K_p : Type u := FractionRing A_p
  let toKp : A_p →+* K_p := algebraMap A_p K_p
  let c_p : A_p := yVp .cVar
  let o_p : Fin r → A_p := fun l ↦ yVp (.oVar l)
  let μ_p : Fin r → Fin r → Fin r → A_p := fun i j l ↦ yVp (.muVar i j l)
  have hc_p_ne : c_p ≠ 0 := hyp_nz
  have hKp_spec : CoordAlgSpec K_p r (toKp c_p) (fun l ↦ toKp (o_p l))
      (fun i j l ↦ toKp (μ_p i j l)) :=
    { r_pos := hr_pos
      c_ne_zero := fun h0 ↦
        hc_p_ne (IsFractionRing.injective A_p K_p (h0.trans (map_zero _).symm))
      comm := fun i j l ↦ by
        have hmem : μV i j l - μV j i l ∈ descEqList x w r q deg z :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
              (List.mem_map.mpr
                ⟨(i, j, l), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))))))))))
        have hev := hyp_P _ hmem
        simp only [μV_def, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, sub_eq_zero] at hev
        exact congrArg toKp hev
      assoc := fun i j k' m ↦ by
        have hmem : (∑ l : Fin r, μV i j l * μV l k' m) -
            (∑ l : Fin r, μV j k' l * μV i l m) ∈ descEqList x w r q deg z :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
              (List.mem_map.mpr
                ⟨(i, j, k', m), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))))))))))
        have hev := hyp_P _ hmem
        simp only [μV_def, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, sub_eq_zero] at hev
        have h := congrArg toKp hev
        simpa only [map_sum, map_mul] using h
      unit_left := fun j l ↦ by
        have hmem : (∑ i : Fin r, oV i * μV i j l) - (if j = l then cV ^ 2 else 0) ∈
            descEqList x w r q deg z :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr
              ⟨(j, l), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))))))))
        have hev := hyp_P _ hmem
        simp only [oV_def, μV_def, cV_def, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
          MvPolynomial.eval₂_mul, apply_ite (MvPolynomial.eval₂ (evPS kp) yVp),
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_zero, MvPolynomial.eval₂_X,
          sub_eq_zero] at hev
        have h := congrArg toKp hev
        simpa only [map_sum, map_mul, apply_ite toKp, map_pow, map_zero] using h }
  let _ := coordAlgCommRing hKp_spec
  let _ := coordAlgAlgebra hKp_spec
  let E_p := CoordAlg K_p r (toKp c_p) (fun l ↦ toKp (o_p l)) (fun i j l ↦ toKp (μ_p i j l))
  let _ : Algebra A_p E_p := ((algebraMap K_p E_p).comp toKp).toAlgebra
  have _ : IsScalarTower A_p K_p E_p := IsScalarTower.of_algebraMap_eq' rfl
  have hE_p_nt : Nontrivial E_p := coordAlg_nontrivial hKp_spec
  have hinj_KE : Function.Injective (algebraMap K_p E_p) := RingHom.injective _
  have hinj_AE : Function.Injective (algebraMap A_p E_p) :=
    hinj_KE.comp (IsFractionRing.injective A_p K_p)
  let rep_p : Fin q → E_p := fun m ↦ ⟨fun l ↦ toKp (yVp (.zVar m l)) / toKp c_p⟩
  have hrep_p_int : ∀ m : Fin q, IsIntegral A_p (rep_p m) := by
    intro m
    let P_m : Polynomial A_p :=
      Polynomial.X ^ (deg m) +
        ∑ e : Fin (deg m), Polynomial.C (yVp (.pVar m e)) * Polynomial.X ^ e.val
    have hP_m_monic : P_m.Monic := by
      refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e _ ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast e.isLt)
    refine ⟨P_m, hP_m_monic, ?_⟩
    ext l
    rw [coordAlg_zero_toFun]
    have h_powStar_eval : ∀ (e : ℕ) (l' : Fin r),
        MvPolynomial.eval₂ (evPS kp) yVp (powStar oV μV (zV m) e l') =
          powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) e l' := by
      intro e
      induction e with
      | zero => intro l'; simp [powStar_zero, oV_def, o_p]
      | succ e ih =>
        intro l'
        rw [powStar_succ, powStar_succ, mulStar_apply, mulStar_apply]
        simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, ih]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp [zV_def, μV_def, μ_p]
    have hmem :
        powStar oV μV (zV m) (deg m) l +
          ∑ e : Fin (deg m), pV m e * cV ^ (2 * (deg m - e.val)) *
            powStar oV μV (zV m) e.val l ∈ descEqList x w r q deg z :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr
          ⟨(m, l), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))))))
    have hev := hyp_P _ hmem
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, h_powStar_eval, pV_def, cV_def, MvPolynomial.eval₂_X] at hev
    have hK_eq := congrArg toKp hev
    rw [map_zero, map_add, map_sum] at hK_eq
    have hpow_lift : ∀ n' : ℕ,
        (rep_p m ^ n').toFun l =
          toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) n' l) /
            (toKp c_p) ^ (2 * n' + 1) := by
      intro n'
      change ((⟨fun j ↦ toKp (yVp (.zVar m j)) / toKp c_p⟩ : E_p) ^ n').toFun l = _
      rw [coordAlg_pow_div]
      congr 1
      clear hK_eq hmem hev
      induction n' generalizing l with
      | zero => simp [powStar_zero]
      | succ k'' ih =>
        simp only [powStar_succ, mulStar_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ih a]
    have haeval_toFun : (Polynomial.eval₂ (algebraMap A_p E_p) (rep_p m) P_m).toFun l =
        ((rep_p m ^ deg m).toFun l +
          (∑ e : Fin (deg m),
            algebraMap A_p E_p (yVp (.pVar m e)) * (rep_p m) ^ e.val).toFun l) := by
      have hevP : Polynomial.eval₂ (algebraMap A_p E_p) (rep_p m) P_m = rep_p m ^ deg m +
          ∑ e : Fin (deg m), algebraMap A_p E_p (yVp (.pVar m e)) * rep_p m ^ e.val := by
        change (Polynomial.eval₂RingHom (algebraMap A_p E_p) (rep_p m)) P_m = _
        dsimp only [P_m]
        simp only [map_add, map_pow, map_sum, map_mul, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [hevP, coordAlg_add_toFun]
    have hfin_sum : (∑ e : Fin (deg m),
        algebraMap A_p E_p (yVp (.pVar m e)) * (rep_p m) ^ e.val).toFun l =
        ∑ e : Fin (deg m), toKp (yVp (.pVar m e)) * ((rep_p m) ^ e.val).toFun l := by
      clear hK_eq
      induction (Finset.univ : Finset (Fin (deg m))) using Finset.induction_on with
      | empty => simp [coordAlg_zero_toFun]
      | @insert e s he ih =>
        rw [Finset.sum_insert he, Finset.sum_insert he, coordAlg_add_toFun, ih]
        congr 1
        have hsm : algebraMap A_p E_p (yVp (.pVar m e)) * (rep_p m) ^ e.val =
            toKp (yVp (.pVar m e)) • ((rep_p m) ^ e.val) := by
          rw [IsScalarTower.algebraMap_eq A_p K_p E_p, RingHom.comp_apply, Algebra.smul_def]
        rw [hsm, coordAlg_smul_toFun]
    rw [haeval_toFun, hpow_lift (deg m), hfin_sum]
    have hcKp := hKp_spec.c_ne_zero
    have hdiv_eq :
        toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) (deg m) l) /
            (toKp c_p) ^ (2 * deg m + 1) +
          ∑ e : Fin (deg m),
            toKp (yVp (.pVar m e)) *
              (toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) e.val l) /
                (toKp c_p) ^ (2 * e.val + 1)) =
        (toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) (deg m) l) +
          ∑ e : Fin (deg m),
            toKp (yVp (.pVar m e)) * toKp c_p ^ (2 * (deg m - e.val)) *
              toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) e.val l)) /
          (toKp c_p) ^ (2 * deg m + 1) := by
      simp only [div_eq_mul_inv, Finset.sum_mul, add_mul]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hexp : 2 * deg m + 1 = 2 * (deg m - e.val) + (2 * e.val + 1) := by omega
      rw [hexp, pow_add, pow_add, pow_one]
      field_simp
      ring
    have hsum_cast : (∑ e : Fin (deg m),
        toKp (yVp (.pVar m e)) * ((rep_p m) ^ e.val).toFun l) =
        ∑ e : Fin (deg m),
          toKp (yVp (.pVar m e)) *
            (toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) e.val l) /
              (toKp c_p) ^ (2 * e.val + 1)) :=
      Finset.sum_congr rfl fun e _ ↦ by rw [hpow_lift e.val]
    rw [hsum_cast, hdiv_eq]
    simp only [map_mul, map_pow] at hK_eq
    rw [hK_eq, zero_div]
  let M_p := Algebra.adjoin A_p (Set.range rep_p)
  have hM_fin : Module.Finite A_p M_p :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range rep_p) fun _ ⟨m, hm⟩ ↦
      hm ▸ hrep_p_int m
  have hM_int : Algebra.IsIntegral A_p M_p := Algebra.IsIntegral.of_finite A_p M_p
  have hinj_AM : Function.Injective (algebraMap A_p M_p) := fun a₁ a₂ h ↦
    hinj_AE (congrArg Subtype.val h)
  obtain ⟨Q, hQ_prime, hQ_comap⟩ :=
    _root_.DirectSummand.exists_prime_comap_bot_of_injective (R := A_p) (S := M_p) hinj_AM
  let B_p : Type u := M_p ⧸ Q
  have hB_domain : IsDomain B_p := Ideal.Quotient.isDomain Q
  have hB_fin : Module.Finite A_p B_p :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A_p Q).toLinearMap
      Ideal.Quotient.mk_surjective
  have hB_int : Algebra.IsIntegral A_p B_p := Algebra.IsIntegral.of_finite A_p B_p
  have hA_noeth : IsNoetherianRing A_p := inferInstance
  have hB_noeth : IsNoetherianRing B_p := IsNoetherianRing.of_finite A_p B_p
  have hinj_AB : Function.Injective (algebraMap A_p B_p) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha_bot : a ∈ Q.comap (algebraMap A_p M_p) :=
      Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    rwa [hQ_comap, Ideal.mem_bot] at ha_bot
  have hchar_B : CharP B_p p := by
    let ψ : kp →+* B_p := (algebraMap A_p B_p).comp MvPowerSeries.C
    have hinj_ψ : Function.Injective ψ := hinj_AB.comp MvPowerSeries.C_injective
    refine CharP.mk fun n' ↦ ?_
    change (n' : B_p) = 0 ↔ p ∣ n'
    rw [← map_natCast ψ, ← map_zero ψ, hinj_ψ.eq_iff, CharP.cast_eq_zero_iff kp p n']
  have hA_complete : IsAdicComplete (maximalIdeal A_p) A_p := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X kp (Fin d)]
    infer_instance
  have hA_hens : HenselianRing A_p (maximalIdeal A_p) := IsAdicComplete.henselianRing _ _
  let J_B : Ideal B_p := (maximalIdeal A_p).map (algebraMap A_p B_p)
  have hB_hens : HenselianRing B_p J_B :=
    Ideal.henselianRing_map_of_isIntegral (maximalIdeal A_p)
  have hB_local : IsLocalRing B_p := by
    have hArt : IsArtinianRing (B_p ⧸ J_B) := by
      let _ := Ideal.Quotient.field (maximalIdeal A_p)
      have : Module.Finite (A_p ⧸ maximalIdeal A_p) (B_p ⧸ J_B) :=
        .of_restrictScalars_finite A_p _ _
      exact IsArtinianRing.of_finite (A_p ⧸ maximalIdeal A_p) (B_p ⧸ J_B)
    exact TauCeti.HenselianRing.isLocalRing_of_forall_isIdempotentElem J_B fun e he ↦
      IsIdempotentElem.iff_eq_zero_or_one.mp he
  have hJ_le : J_B ≤ maximalIdeal B_p :=
    Ideal.map_le_iff_le_comap.mpr
      (Ideal.comap_eq_maximalIdeal_of_isIntegral (maximalIdeal B_p)).ge
  have hJ_rad : J_B.radical = maximalIdeal B_p := by
    obtain ⟨N₁, hN₁⟩ :=
      TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map (R := A_p) (S := B_p)
    refine le_antisymm ((maximalIdeal.isMaximal B_p).isPrime.radical_le_iff.mpr hJ_le) ?_
    intro b hb
    exact ⟨N₁, hN₁ (Ideal.pow_mem_pow hb N₁)⟩
  have hcomp_mA_B : IsAdicComplete (maximalIdeal A_p) B_p :=
    IsAdicComplete.of_finite (maximalIdeal A_p) B_p
  have hcomp_JB : IsAdicComplete J_B B_p :=
    (IsAdicComplete.map_algebraMap_iff (maximalIdeal A_p) B_p).mpr hcomp_mA_B
  have hB_complete : IsAdicComplete (maximalIdeal B_p) B_p := by
    obtain ⟨N₁, hN₁⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ_rad.ge
      (IsNoetherian.noetherian (maximalIdeal B_p))
    have hpow : maximalIdeal B_p ^ max N₁ 1 ≤ J_B :=
      (Ideal.pow_le_pow_right (le_max_left N₁ 1)).trans hN₁
    have hk : max N₁ 1 ≠ 0 :=
      Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₁ 1))
    exact (BartijnStrooker.isAdicComplete_iff_of_le_of_pow_le (R := B_p) hk hJ_le hpow).mp
      hcomp_JB
  let x_A : Fin x.length → A_p := fun i ↦ MvPowerSeries.X ⟨i.val, i.isLt⟩
  let x_B : List B_p := List.ofFn fun i : Fin x.length ↦ algebraMap A_p B_p (x_A i)
  have hlen_xB : x_B.length = d := List.length_ofFn
  have hdim_A : ringKrullDim A_p = (d : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPowerSeries_fin, ringKrullDim_eq_zero_of_isField (Field.toIsField _),
      zero_add]
  have hdim_B : ringKrullDim B_p = (d : WithBot ℕ∞) := by
    have _ : FaithfulSMul A_p B_p :=
      (faithfulSMul_iff_algebraMap_injective A_p B_p).mpr hinj_AB
    rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A_p) (S := B_p), hdim_A]
  have hofList_xB : Ideal.ofList x_B = J_B := by
    have hspan_X : Ideal.span (Set.range (MvPowerSeries.X : Fin d → A_p)) = maximalIdeal A_p :=
      (MvPowerSeries.maximalIdeal_eq_span_range_X kp (Fin d)).symm
    dsimp only [J_B]
    rw [← hspan_X, Ideal.map_span, ← Set.range_comp, Ideal.ofList]
    congr 1
    ext b
    simp only [x_B, x_A, Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, i.isLt⟩, hi⟩,
      fun ⟨y, hy⟩ ↦ ⟨⟨y.val, y.isLt⟩, hy⟩⟩
  have hx_B : IsListSystemOfParameters B_p x_B := by
    rw [IsLocalRing.isListSystemOfParameters_iff_ofList]
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [hofList_xB, hJ_rad]
    · rw [hlen_xB, hdim_B]
  let f_A : R → Fin r → MvPowerSeries (Fin x.length) kp := fun r' l ↦
    if r' = 0 then 0 else
    match lookupCoeff q z r' with
    | some m => yVp (.zVar m l)
    | none => 0
  have hf_A0 : f_A 0 = 0 := by ext l; simp [f_A]
  let rep_M : R → M_p := fun r' ↦
    if r' = 0 then 0 else
    match lookupCoeff q z r' with
    | some m => ⟨rep_p m, Algebra.subset_adjoin ⟨m, rfl⟩⟩
    | none => 0
  let rep_E : R → E_p := fun r' ↦ ⟨fun l ↦ toKp (f_A r' l) / toKp c_p⟩
  have hrep_M_E : ∀ r', M_p.val.toRingHom (rep_M r') = rep_E r' := by
    intro r'
    by_cases hr0 : r' = 0
    · subst hr0; ext l; simp [rep_M, rep_E, hf_A0, coordAlg_zero_toFun]
    · cases hlook : lookupCoeff q z r' with
      | none =>
        simp only [rep_M, rep_E, f_A, hr0, ↓reduceIte, hlook]
        ext l
        simp [coordAlg_zero_toFun]
      | some m =>
        simp only [rep_M, rep_E, f_A, hr0, ↓reduceIte, hlook]
        ext l
        simp [rep_p]
  have hev_coeffV : ∀ r' l,
      MvPolynomial.eval₂ (evPS kp) yVp (coeffV d r q deg z r' l) = f_A r' l := fun r' l ↦
    eval_coeffV_eq d r q deg z yVp r' l
  let qB : M_p →+* B_p := Ideal.Quotient.mk Q
  have hstep_E : ∀ (t : Fin w.len) (α) (hα : α ∈ suppStep w t),
      (MvPolynomial.C (algebraMap A_p E_p (x_A (w.idx t))) *
        mapPolyCoeff rep_E (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (algebraMap A_p E_p (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
            mapPolyCoeff rep_E (w.stepR t j)).coeff α =
      (∑ s : Fin t.val,
        mapPolyCoeff rep_E (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff rep_E (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (algebraMap A_p E_p (x_A
                ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩)).coeff α := by
    intro t α hα
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
    ext l
    rw [coordAlg_zero_toFun]
    have hmem : stepEqPoly x w r q deg z t α l ∈ descEqList x w r q deg z :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
          List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr hα,
            List.mem_ofFn.mpr ⟨l, rfl⟩⟩⟩))))
    have hev := hyp_P _ hmem
    have hbr := stepEq_coordAlg_bridge w toKp hKp_spec x_A f_A hf_A0 t α l
    rw [eval_stepEqPoly x w r q deg z yVp f_A t α l (hev_coeffV _ l)
      (fun j ↦ hev_coeffV _ l) (fun s p₁ ↦ hev_coeffV _ l)
      (fun s p₁ l' ↦ hev_coeffV _ l') (fun s β l' ↦ hev_coeffV _ l')] at hev
    have h0 := congrArg toKp hev
    rw [hbr, map_zero] at h0
    dsimp only at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 3 hKp_spec.c_ne_zero)
  have hstep_full_E : ∀ t : Fin w.len,
      MvPolynomial.C (algebraMap A_p E_p (x_A (w.idx t))) *
        mapPolyCoeff rep_E (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (algebraMap A_p E_p (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
            mapPolyCoeff rep_E (w.stepR t j) =
      ∑ s : Fin t.val,
        mapPolyCoeff rep_E (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff rep_E (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (algebraMap A_p E_p (x_A
                ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩) := fun t ↦
    stepEq_of_coeff_supp w rep_E (by ext l; simp [rep_E, hf_A0, coordAlg_zero_toFun])
      (fun k'' ↦ algebraMap A_p E_p (x_A k'')) t (hstep_E t)
  have hsol_E : ∀ α ∈ suppSol w,
      ((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E_p) -
        ∑ k'' : Fin x.length,
          MvPolynomial.C (algebraMap A_p E_p (x_A k'')) *
            mapPolyCoeff rep_E (w.solQ k'')).coeff α =
      (∑ t : Fin w.len,
        mapPolyCoeff rep_E (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff rep_E (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (algebraMap A_p E_p
                (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)).coeff α := by
    intro α hα
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
    ext l
    rw [coordAlg_zero_toFun]
    have hmem : solEqPoly x w r q deg z α l ∈ descEqList x w r q deg z :=
      List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr hα, List.mem_ofFn.mpr ⟨l, rfl⟩⟩))
    have hev := hyp_P _ hmem
    have hbr := solEq_coordAlg_bridge w toKp hKp_spec x_A f_A hf_A0 α l
    have hev_eval := eval_solEqPoly x w r q deg z yVp f_A α l
      (fun k'' ↦ hev_coeffV _ l) (fun t p₁ ↦ hev_coeffV _ l)
      (fun t p₁ l' ↦ hev_coeffV _ l') (fun t β l' ↦ hev_coeffV _ l')
    have h0 : toKp ((if α = 0 then c_p ^ 2 * o_p l else 0) -
        (∑ k' : Fin x.length, c_p ^ 2 * x_A k' * f_A ((w.solQ k').coeff α) l) -
        (∑ t : Fin w.len, ∑ p ∈ Finset.antidiagonal α,
          ((mulStar μ_p (f_A ((w.solK t).coeff p.1))
            (fun l' ↦ ∑ β ∈ (w.stepA t).support,
              if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
                  (le_of_lt t.isLt)) β = p.2 then
                f_A ((w.stepA t).coeff β) l'
              else 0) l) -
          (∑ j : Fin (w.idx t).val,
            if p.2 = Finsupp.single
                (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
              c_p ^ 2 * x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
                f_A ((w.solK t).coeff p.1) l
            else 0)))) = 0 := by
      have h' : _ = (0 : MvPowerSeries (Fin x.length) kp) := hev_eval.symm.trans hev
      have h'' := congrArg toKp h'
      rwa [map_zero] at h''
    rw [hbr] at h0
    dsimp only at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 3 hKp_spec.c_ne_zero)
  have hsol_full_E := solEq_of_coeff_supp w rep_E
    (by ext l; simp [rep_E, hf_A0, coordAlg_zero_toFun])
    (fun k'' ↦ algebraMap A_p E_p (x_A k'')) hsol_E
  obtain ⟨w_B⟩ := buildModWitnessOfQuot w (algebraMap A_p M_p) (algebraMap A_p B_p)
    (algebraMap A_p E_p) M_p.val.toRingHom Subtype.val_injective (fun _ ↦ rfl)
    qB (fun _ ↦ rfl) x_A rep_M rep_E hrep_M_E hstep_full_E hsol_full_E
  exact (FrobeniusBcm.not_exists_modWitness B_p p hx_B).false w_B

/-- Every finite modification witness `ModWitness R x R` over a complete Noetherian local domain
`(R, 𝔪)` whose residue field has characteristic `0` yields a contradiction for every list system
of parameters `x : List R`. -/
theorem not_exists_modWitness (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)]
    {x : List R} (hx : IsListSystemOfParameters R x) :
    IsEmpty (ModWitness R x R) := by
  classical
  refine ⟨fun w ↦ ?_⟩
  by_cases hx_nil : x = []
  · subst hx_nil
    have hreg : IsWeaklyRegular R ([] : List R) := by
      rw [isWeaklyRegular_iff_Fin]
      intro k
      exact Fin.elim0 k
    have h1 := w.one_mem_of_isWeaklyRegular hreg
    rw [mem_ofList_smul_top_iff] at h1
    obtain ⟨r, hr⟩ := h1
    simp at hr
  · let k : Type u := ResidueField R
    let d : ℕ := x.length
    let x' : Fin d → R := fun i ↦ x[i]
    have hx' : IsSystemOfParameters R x' := by
      rw [IsLocalRing.isSystemOfParameters_iff_radical_and_le]
      have heq_span : Ideal.span (Set.range x') = Ideal.ofList x := by
        rw [Ideal.ofList]
        congr 1
        ext a
        simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem, x', d]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩,
          fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
      refine ⟨?_, ?_⟩
      · rw [heq_span]
        exact hx.radical_ofList_eq_maximalIdeal
      · exact le_of_eq hx.length_eq_ringKrullDim
    let _ : Algebra ℚ R := (ratHomOfCharZeroResidue R).toAlgebra
    obtain ⟨sec, φ, _, hφ_C, hφ_X, hinj_φ, hfin_φ⟩ :=
      exists_injective_moduleFinite_mvPowerSeries_of_isSystemOfParameters
        (R := R) (K := ℚ) hx'
    let A : Type u := MvPowerSeries (Fin d) k
    let _ : Algebra A R := φ.toAlgebra
    have hfin_AR : Module.Finite A R := hfin_φ
    obtain ⟨r, u, c, hc0, hu_indep, hspan_c⟩ :=
      FrobeniusBcm.exists_denom_clear (A := A) (R := R) hinj_φ
    let F_sub := Submodule.span A (Set.range u)
    let bF : Module.Basis (Fin r) A F_sub := Module.Basis.span hu_indep
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr_zero : r = 0 := by omega
      subst hr_zero
      have hc1 : c • (1 : R) = 0 := by
        have hmem := hspan_c (1 : R)
        have hsub : Submodule.span A (Set.range u) = ⊥ := by
          rw [Set.range_eq_empty, Submodule.span_empty]
        rw [hsub, Submodule.mem_bot] at hmem
        exact hmem
      rw [Algebra.smul_def, mul_one] at hc1
      exact hc0 (hinj_φ (hc1.trans (map_zero _).symm))
    let coords (y : R) (l : Fin r) : A := bF.repr ⟨c • y, hspan_c y⟩ l
    have hcoords_spec (y : R) :
        c • y = ∑ l : Fin r, (coords y l) • u l := by
      have h1 : (⟨c • y, hspan_c y⟩ : F_sub) = ∑ l : Fin r, (coords y l) • bF l :=
        (bF.sum_repr _).symm
      have hval := congrArg Subtype.val h1
      simpa [F_sub, bF, coords] using hval
    have hcoords_inj {a b : Fin r → A} (h : ∑ l, a l • u l = ∑ l, b l • u l) :
        ∀ l, a l = b l := by
      have h0 : ∑ l : Fin r, (a l - b l) • u l = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
      have hl := linearIndependent_iff'.mp hu_indep Finset.univ (fun l ↦ a l - b l) h0
      intro l
      exact sub_eq_zero.mp (hl l (Finset.mem_univ l))
    have hcoords_zero : coords 0 = 0 := by
      refine funext fun l ↦ hcoords_inj ?_ l
      rw [← hcoords_spec 0, smul_zero]
      simp
    let o : Fin r → A := coords 1
    let μ : Fin r → Fin r → Fin r → A := fun i j ↦ coords (u i * u j)
    have hμ_comm : ∀ i j l, μ i j l = μ j i l := fun i j l ↦ by
      simp only [μ, mul_comm (u i) (u j)]
    have hμ_assoc : ∀ i j k' m,
        ∑ l, μ i j l * μ l k' m = ∑ l, μ j k' l * μ i l m := by
      intro i j k' m
      apply hcoords_inj _ m
      have hL : (∑ l, (∑ t, μ i j t * μ t k' l) • u l) =
          c • (c • ((u i * u j) * u k')) := by
        calc (∑ l, (∑ t, μ i j t * μ t k' l) • u l)
            = ∑ t, (μ i j t) • (∑ l, μ t k' l • u l) := by
              simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
              exact Finset.sum_comm
          _ = ∑ t, (μ i j t) • (c • (u t * u k')) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [← hcoords_spec (u t * u k')]
          _ = c • ((∑ t, μ i j t • u t) * u k') := by
              rw [Finset.sum_mul]
              simp only [Algebra.smul_mul_assoc, Finset.smul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [smul_comm]
          _ = c • ((c • (u i * u j)) * u k') := by rw [← hcoords_spec (u i * u j)]
          _ = c • (c • ((u i * u j) * u k')) := by rw [Algebra.smul_mul_assoc]
      have hR : (∑ l, (∑ t, μ j k' t * μ i t l) • u l) =
          c • (c • (u i * (u j * u k'))) := by
        calc (∑ l, (∑ t, μ j k' t * μ i t l) • u l)
            = ∑ t, (μ j k' t) • (∑ l, μ i t l • u l) := by
              simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
              exact Finset.sum_comm
          _ = ∑ t, (μ j k' t) • (c • (u i * u t)) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [← hcoords_spec (u i * u t)]
          _ = c • (u i * (∑ t, μ j k' t • u t)) := by
              rw [Finset.mul_sum]
              simp only [Algebra.mul_smul_comm, Finset.smul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [smul_comm]
          _ = c • (u i * (c • (u j * u k'))) := by rw [← hcoords_spec (u j * u k')]
          _ = c • (c • (u i * (u j * u k'))) := by rw [Algebra.mul_smul_comm]
      rw [hL, hR, mul_assoc]
    have hμ_unit : ∀ j l, ∑ i, o i * μ i j l = if j = l then c ^ 2 else 0 := by
      intro j l
      apply hcoords_inj _ l
      have hL : (∑ l', (∑ i, o i * μ i j l') • u l') = c • (c • u j) := by
        calc (∑ l', (∑ i, o i * μ i j l') • u l')
            = ∑ i, o i • (∑ l', μ i j l' • u l') := by
              simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
              exact Finset.sum_comm
          _ = ∑ i, o i • (c • (u i * u j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← hcoords_spec (u i * u j)]
          _ = c • ((∑ i, o i • u i) * u j) := by
              rw [Finset.sum_mul]
              simp only [Algebra.smul_mul_assoc, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_comm]
          _ = c • ((c • (1 : R)) * u j) := by rw [← hcoords_spec 1]
          _ = c • (c • u j) := by rw [Algebra.smul_mul_assoc, one_mul]
      have hR : (∑ l', (if j = l' then c ^ 2 else 0) • u l') = c • (c • u j) := by
        rw [Finset.sum_eq_single j]
        · simp [sq, mul_smul]
        · intro l' _ hjl
          simp [hjl.symm]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hL, hR]
    let Z : Finset R :=
      (Finset.univ.biUnion fun t : Fin w.len ↦ (w.stepA t).support.image (w.stepA t).coeff) ∪
      (Finset.univ.biUnion fun t : Fin w.len ↦
        Finset.univ.biUnion fun j : Fin (w.idx t).val ↦
          (w.stepR t j).support.image (w.stepR t j).coeff) ∪
      (Finset.univ.biUnion fun t : Fin w.len ↦
        Finset.univ.biUnion fun s : Fin t.val ↦
          (w.stepH t s).support.image (w.stepH t s).coeff) ∪
      (Finset.univ.biUnion fun k' : Fin x.length ↦
        (w.solQ k').support.image (w.solQ k').coeff) ∪
      (Finset.univ.biUnion fun t : Fin w.len ↦
        (w.solK t).support.image (w.solK t).coeff)
    let q : ℕ := Z.card
    let z : Fin q → R := fun m ↦ (Z.equivFin.symm m).1
    have hz_mem_Z : ∀ {r' : R}, r' ∈ Z → ∃ m : Fin q, z m = r' := fun {r'} hr' ↦
      ⟨Z.equivFin ⟨r', hr'⟩, by simp [z]⟩
    have hz_surj_stepA : ∀ (t : Fin w.len) (α),
        (w.stepA t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepA t).coeff α := by
      intro t α
      by_cases hα : α ∈ (w.stepA t).support
      · right
        refine hz_mem_Z (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
        exact Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_univ _, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
      · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
    have hz_surj_stepR : ∀ (t : Fin w.len) (j : Fin (w.idx t).val) (α),
        (w.stepR t j).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepR t j).coeff α := by
      intro t j α
      by_cases hα : α ∈ (w.stepR t j).support
      · right
        refine hz_mem_Z (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩⟩
      · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
    have hz_surj_stepH : ∀ (t : Fin w.len) (s : Fin t.val) (α),
        (w.stepH t s).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepH t s).coeff α := by
      intro t s α
      by_cases hα : α ∈ (w.stepH t s).support
      · right
        refine hz_mem_Z (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ ?_)))
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩⟩
      · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
    have hz_surj_solQ : ∀ (k' : Fin x.length) (α),
        (w.solQ k').coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solQ k').coeff α := by
      intro k' α
      by_cases hα : α ∈ (w.solQ k').support
      · right
        refine hz_mem_Z (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.mpr
          ⟨k', Finset.mem_univ _, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
      · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
    have hz_surj_solK : ∀ (t : Fin w.len) (α),
        (w.solK t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solK t).coeff α := by
      intro t α
      by_cases hα : α ∈ (w.solK t).support
      · right
        refine hz_mem_Z (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_univ _, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
      · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
    have hint_AR : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
    choose Pz hPz_monic hPz_eval using fun m : Fin q ↦ hint_AR.isIntegral (z m)
    let deg : Fin q → ℕ := fun m ↦ (Pz m).natDegree
    let pCoeff : (m : Fin q) → Fin (deg m) → A := fun m e ↦ (Pz m).coeff e.val
    let K := FractionRing A
    let toK : A →+* K := algebraMap A K
    have hK_spec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l))
        (fun i j l ↦ toK (μ i j l)) :=
      { r_pos := hr_pos
        c_ne_zero := fun h0 ↦ hc0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
        comm := fun i j l ↦ congrArg toK (hμ_comm i j l)
        assoc := fun i j k' m ↦ by
          have h := congrArg toK (hμ_assoc i j k' m)
          simpa only [map_sum, map_mul] using h
        unit_left := fun j l ↦ by
          have h := congrArg toK (hμ_unit j l)
          simpa only [map_sum, map_mul, apply_ite toK, map_pow, map_zero] using h }
    let _ := coordAlgCommRing hK_spec
    let _ := coordAlgAlgebra hK_spec
    let repR : R →+* CoordAlg K r (toK c) (fun l ↦ toK (o l))
        (fun i j l ↦ toK (μ i j l)) :=
      { toFun := fun y ↦ ⟨fun l ↦ toK (coords y l) / toK c⟩
        map_one' := by
          ext l
          simp [coordAlg_one_toFun, o]
        map_mul' y₁ y₂ := by
          ext l
          rw [coordAlg_mul_toFun]
          have hc_eq : c ^ 2 * coords (y₁ * y₂) l =
              ∑ i : Fin r, ∑ j : Fin r, coords y₁ i * coords y₂ j * μ i j l := by
            apply hcoords_inj _ l
            have hL : ∑ l', (c ^ 2 * coords (y₁ * y₂) l') • u l' =
                c • (c • (c • (y₁ * y₂))) := by
              simp only [sq, mul_smul, ← Finset.smul_sum, ← hcoords_spec]
            have hR :
                ∑ l', (∑ i, ∑ j, coords y₁ i * coords y₂ j * μ i j l') • u l' =
                c • ((c • y₁) * (c • y₂)) := by
              calc ∑ l', (∑ i, ∑ j, coords y₁ i * coords y₂ j * μ i j l') • u l'
                  = ∑ i, ∑ j,
                      (coords y₁ i * coords y₂ j) • (∑ l', μ i j l' • u l') := by
                    simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
                _ = ∑ i, ∑ j, (coords y₁ i * coords y₂ j) • (c • (u i * u j)) := by
                    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [← hcoords_spec (u i * u j)]
                _ = c • ((∑ i, coords y₁ i • u i) * (∑ j, coords y₂ j • u j)) := by
                    rw [Finset.sum_mul]
                    simp only [Finset.mul_sum, Algebra.smul_mul_assoc,
                      Algebra.mul_smul_comm, Finset.smul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [mul_smul, smul_comm (coords y₂ j) c, smul_comm (coords y₁ i) c]
                    congr 1
                    rw [smul_comm]
                _ = c • ((c • y₁) * (c • y₂)) := by
                    rw [← hcoords_spec y₁, ← hcoords_spec y₂]
            rw [hL, hR, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          have hK_eq := congrArg toK hc_eq
          simp only [map_mul, map_pow, map_sum] at hK_eq
          have hKc : toK c ≠ 0 := hK_spec.c_ne_zero
          calc toK (coords (y₁ * y₂) l) / toK c
              = (toK c ^ 2 * toK (coords (y₁ * y₂) l)) / (toK c) ^ 3 := by field_simp
            _ = (∑ i, ∑ j, toK (coords y₁ i) * toK (coords y₂ j) * toK (μ i j l)) /
                  (toK c) ^ 3 := by rw [hK_eq]
            _ = (toK c)⁻¹ * ∑ i, ∑ j,
                  (toK (coords y₁ i) / toK c) * (toK (coords y₂ j) / toK c) *
                    toK (μ i j l) := by
                  simp only [Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  field_simp
        map_zero' := by
          ext l
          simp [coordAlg_zero_toFun, hcoords_zero]
        map_add' y₁ y₂ := by
          ext l
          have hadd_coords : coords (y₁ + y₂) l = coords y₁ l + coords y₂ l := by
            apply hcoords_inj _ l
            simp only [← hcoords_spec, add_smul, Finset.sum_add_distrib, smul_add]
          change toK (coords (y₁ + y₂) l) / toK c =
            toK (coords y₁ l) / toK c + toK (coords y₂ l) / toK c
          rw [hadd_coords, map_add, add_div] }
    have hrepR_alg : ∀ a : A, repR (algebraMap A R a) = algebraMap K _ (toK a) := by
      intro a
      ext l
      have ha_coords : coords (algebraMap A R a) l = a * o l := by
        apply hcoords_inj _ l
        have hL : ∑ l', coords (algebraMap A R a) l' • u l' = c • (a • (1 : R)) := by
          rw [← hcoords_spec]
          simp only [Algebra.smul_def, mul_one]
        have hR : ∑ l', (a * o l') • u l' = a • (c • (1 : R)) := by
          simp only [mul_smul, ← Finset.smul_sum, o, ← hcoords_spec (1 : R)]
        rw [hL, hR, smul_comm]
      change toK (coords (algebraMap A R a) l) / toK c =
        toK a * (toK (o l) / toK c)
      rw [ha_coords, map_mul]
      ring
    have hrepR_X : ∀ k'' : Fin x.length,
        algebraMap K (CoordAlg K r (toK c) (fun l ↦ toK (o l))
            (fun i j l ↦ toK (μ i j l))) (toK (MvPowerSeries.X ⟨k''.val, k''.isLt⟩)) =
          repR x[k''] := by
      intro k''
      have hx_eq : x[k''] = algebraMap A R (MvPowerSeries.X ⟨k''.val, k''.isLt⟩) :=
        (hφ_X ⟨k''.val, k''.isLt⟩).symm
      rw [hx_eq, hrepR_alg]
    let eqList := descEqList x w r q deg z
    let eV : DescVar r q deg ≃ Fin (Fintype.card (DescVar r q deg)) := Fintype.equivFin _
    let n : ℕ := Fintype.card (DescVar r q deg)
    let F_eqs : Fin eqList.length → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ) :=
      fun i ↦ MvPolynomial.rename eV eqList[i]
    let yV : DescVar r q deg → A := fun
      | .cVar => c
      | .oVar l => o l
      | .muVar i j l => μ i j l
      | .zVar m l => coords (z m) l
      | .pVar m e => pCoeff m e
    let y_A : Fin n → A := fun i ↦ yV (eV.symm i)
    have hPz_int : ∀ (m : Fin q) (l : Fin r),
        toK (powStar o μ (coords (z m)) (deg m) l +
          ∑ e : Fin (deg m), pCoeff m e * c ^ (2 * (deg m - e.val)) *
            powStar o μ (coords (z m)) e.val l) = 0 := fun m l ↦
      eval_int_coordAlg_eq_zero hK_spec (hPz_monic m) (hPz_eval m) repR hrepR_alg rfl l
    have hev_list := eval_descEqList_eq_zero x w r q deg z c o μ hK_spec coords hcoords_zero
      hμ_comm hμ_assoc hμ_unit hz_surj_stepA hz_surj_stepR hz_surj_stepH hz_surj_solQ
      hz_surj_solK pCoeff hPz_int repR (fun _ ↦ rfl) hrepR_X
    have hy_sol : ∀ i : Fin eqList.length,
        MvPolynomial.eval₂ (evPS k) y_A (F_eqs i) = 0 := by
      intro i
      dsimp only [F_eqs]
      rw [MvPolynomial.eval₂_rename]
      have hy_fun : (y_A ∘ eV) = yV := by
        funext v
        exact congrArg yV (eV.symm_apply_apply v)
      rw [hy_fun]
      exact hev_list eqList[i] (List.getElem_mem i.isLt)
    have hynz : y_A (eV .cVar) ≠ 0 := by simpa [y_A, yV] using hc0
    have hdesc :=
      EquicharZeroDescent.exists_finiteField_mvPowerSeries_eval_eq_zero
        (k := k) (d := d) (m := eqList.length) (n := n) (eV .cVar) F_eqs y_A hy_sol hynz
    rcases hdesc with ⟨kp, hkp_field, p, hp_prime, hcharP_kp, yp, hyp_sol, hyp_nz⟩
    let yVp : DescVar r q deg → MvPowerSeries (Fin d) kp := fun v ↦ yp (eV v)
    have hyp_P : ∀ P ∈ eqList, MvPolynomial.eval₂ (evPS kp) yVp P = 0 := by
      intro P hP
      obtain ⟨i, hi_eq⟩ := List.mem_iff_getElem.mp hP
      have hlt : i < eqList.length := hi_eq.1
      have hsol_i := hyp_sol ⟨i, hlt⟩
      dsimp only [F_eqs] at hsol_i
      rw [MvPolynomial.eval₂_rename] at hsol_i
      change MvPolynomial.eval₂ (evPS kp) yVp eqList[i] = 0 at hsol_i
      rw [hi_eq.2] at hsol_i
      exact hsol_i
    exact charP_false_of_desc x w r q hr_pos deg z kp p yVp hyp_P hyp_nz

/-- **Existence of Balanced Big Cohen–Macaulay Algebras (equal characteristic `0`)**:
every complete Noetherian local integral domain `(R, 𝔪)` whose residue field has
characteristic `0` admits a commutative balanced big Cohen–Macaulay `R`-algebra `B` in the
same universe. -/
theorem exists_balancedBigCohenMacaulay_algebra (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
    [CharZero (ResidueField R)] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Module.IsBalancedBigCohenMacaulay R B := by
  obtain ⟨x, hx⟩ := IsLocalRing.exists_isListSystemOfParameters R
  let _ : Algebra R (ColimMod R x R) := colimModAlgebra R x R
  have hweak : IsWeaklyRegular (ColimMod R x R) x := isWeaklyRegular_colimMod R x R
  have hnot1 : (1 : ColimMod R x R) ∉ (Ideal.ofList x • (⊤ : Submodule R (ColimMod R x R))) :=
    fun h1 ↦ by
      obtain ⟨w⟩ := exists_modWitness_of_one_mem_colimMod (R := R) (x := x) (B₀ := R) h1
      exact (not_exists_modWitness R hx).false w
  have hne_top : (Ideal.ofList x • (⊤ : Submodule R (ColimMod R x R))) ≠ ⊤ := fun htop ↦
    hnot1 (by rw [htop]; trivial)
  have hreg : IsRegular (ColimMod R x R) x :=
    (RingTheory.Sequence.isRegular_iff _ _).mpr ⟨hweak, hne_top.symm⟩
  have hbcm : Module.IsBigCohenMacaulay R (ColimMod R x R) x := ⟨hx, hreg⟩
  exact ⟨AdicCompletion ((maximalIdeal R).map (algebraMap R (ColimMod R x R))) (ColimMod R x R),
    inferInstance, inferInstance,
    BartijnStrooker.adicCompletion_isBalancedBigCohenMacaulay hbcm⟩

end MainTheorem

end EquicharZeroBcm

end BigCohenMacaulay
