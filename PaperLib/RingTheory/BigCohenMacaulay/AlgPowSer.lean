module

public import PaperLib.RingTheory.Henselian.Multivariable
public import PaperLib.RingTheory.MvPowerSeries.Derivation
public import PaperLib.RingTheory.MvPowerSeries.InverseFunction
public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Algebraic Power Series over a Field

For a field `k` and `d : ℕ`, `AlgPowSer k d` is the `MvPolynomial (Fin d) k`-subalgebra of
`MvPowerSeries (Fin d) k` consisting of formal power series that are algebraic over
`MvPolynomial (Fin d) k`.
-/

@[expose] public section

namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial

section Defs

private noncomputable def polyFracToPSFrac (k : Type*) [Field k] (d : ℕ) :
    FractionRing (MvPolynomial (Fin d) k) →+* FractionRing (MvPowerSeries (Fin d) k) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPowerSeries (Fin d) k)
      (FractionRing (MvPowerSeries (Fin d) k))).comp MvPolynomial.coeToMvPowerSeries.ringHom)
    ((IsFractionRing.injective (MvPowerSeries (Fin d) k) _).comp
      (MvPolynomial.coe_injective (R := k) (σ := Fin d)))

private lemma polyFracToPSFrac_comp (k : Type*) [Field k] (d : ℕ) :
    (polyFracToPSFrac k d).comp (algebraMap (MvPolynomial (Fin d) k) _) =
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k))).comp
        MvPolynomial.coeToMvPowerSeries.ringHom :=
  RingHom.ext fun a ↦ by
  change polyFracToPSFrac k d (algebraMap (MvPolynomial (Fin d) k) _ a) =
    algebraMap (MvPowerSeries (Fin d) k) _ ((a : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k)
  rw [polyFracToPSFrac, IsFractionRing.lift_algebraMap]
  rfl

private lemma isIntegral_frac_of_isAlgebraic {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin d) k} (hf : IsAlgebraic (MvPolynomial (Fin d) k) f) :
    let alg : Algebra (FractionRing (MvPolynomial (Fin d) k))
      (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
    @IsIntegral (FractionRing (MvPolynomial (Fin d) k)) (FractionRing (MvPowerSeries (Fin d) k))
      _ _ alg
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)) f) := by
  intro alg
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨P, hP0, hPf⟩ := hf
  have hlK : algebraMap A K P.leadingCoeff ≠ 0 := by
    intro h0
    apply Polynomial.leadingCoeff_ne_zero.mpr hP0
    exact IsFractionRing.injective A K (h0.trans (map_zero _).symm)
  let c : K := (algebraMap A K P.leadingCoeff)⁻¹
  let Q : K[X] := Polynomial.C c * P.map (algebraMap A K)
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : Q.natDegree = (P.map (algebraMap A K)).natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hlK)
    rw [hdeg, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A K)]
    change c * algebraMap A K (P.coeff P.natDegree) = 1
    exact inv_mul_cancel₀ hlK
  refine ⟨Q, hQ_monic, ?_⟩
  change Polynomial.eval₂ (polyFracToPSFrac k d) (algebraMap B L f) Q = 0
  have hcomm : (polyFracToPSFrac k d).comp (algebraMap A K) =
      (algebraMap B L).comp (algebraMap A B) := polyFracToPSFrac_comp k d
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hcomm,
    ← Polynomial.hom_eval₂ P (algebraMap A B) (algebraMap B L) f]
  have hpf0 : Polynomial.eval₂ (algebraMap A B) f P = 0 := hPf
  rw [hpf0, map_zero, mul_zero]

private lemma isAlgebraic_of_isIntegral_frac {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin d) k}
    (hf : ∃ Q : (FractionRing (MvPolynomial (Fin d) k))[X], Q.Monic ∧
      Polynomial.eval₂ (polyFracToPSFrac k d)
        (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)) f) Q = 0) :
    IsAlgebraic (MvPolynomial (Fin d) k) f := by
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hf
  have hsurj : ∀ i : Q.support, ∃ (num : A) (den : A⁰),
      Q.coeff i.1 = algebraMap A K num * (algebraMap A K den)⁻¹ := fun i ↦ by
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj A⁰ (Q.coeff i.1)
    have hdne : algebraMap A K (den : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    exact ⟨num, den, by rw [← div_eq_mul_inv, (eq_div_iff hdne).mpr hnd]⟩
  choose num den hnd using hsurj
  let D_sub : A⁰ := ∏ i : Q.support, den i
  let P : A[X] := ∑ i : Q.support,
    Polynomial.monomial i.1 (num i * (∏ j ∈ Finset.univ.erase i, (den j : A)))
  have hPQ : algebraMap A K (D_sub : A) • Q = P.map (algebraMap A K) := by
    ext n
    rw [← Polynomial.C_mul', Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hn : n ∈ Q.support
    · let i₀ : Q.support := ⟨n, hn⟩
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
      · simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ↓reduceIte, map_mul, map_prod,
          i₀]
        dsimp only [D_sub]
        rw [show (D_sub : A) = ∏ j : Q.support, (den j : A) from
            map_prod (Submonoid.subtype A⁰) den Finset.univ, map_prod,
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ algebraMap A K (den j : A))
          (Finset.mem_univ ⟨n, hn⟩), hnd ⟨n, hn⟩]
        have hdne : algebraMap A K (den ⟨n, hn⟩ : A) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den ⟨n, hn⟩).2
        field_simp [hdne]
      · intro j _ hji
        rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
        exact fun h ↦ False.elim (hji (Subtype.ext h))
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
    · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero]
      intro j _
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      exact fun h ↦ False.elim (hn (h ▸ j.2))
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, smul_eq_zero] at hPQ
    have hd_ne : algebraMap A K (D_sub : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D_sub.2
    exact hQ_monic.ne_zero (hPQ.resolve_left hd_ne)
  refine ⟨P, hP0, ?_⟩
  apply IsFractionRing.injective B L
  rw [map_zero, Polynomial.aeval_def]
  have hcomm : (algebraMap B L).comp (algebraMap A B) =
      (polyFracToPSFrac k d).comp (algebraMap A K) := (polyFracToPSFrac_comp k d).symm
  rw [Polynomial.hom_eval₂ P (algebraMap A B) (algebraMap B L) f, hcomm,
    ← Polynomial.eval₂_map, ← hPQ, Polynomial.eval₂_smul, hQ_eval, mul_zero]

theorem algPowSer_mul_mem {k : Type*} [Field k] {d : ℕ} {f g : MvPowerSeries (Fin d) k}
    (hf : IsAlgebraic (MvPolynomial (Fin d) k) f)
    (hg : IsAlgebraic (MvPolynomial (Fin d) k) g) :
    IsAlgebraic (MvPolynomial (Fin d) k) (f * g) := by
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) k))
    (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
  have hmul := (isIntegral_frac_of_isAlgebraic hf).mul (isIntegral_frac_of_isAlgebraic hg)
  rw [← map_mul] at hmul
  exact isAlgebraic_of_isIntegral_frac hmul

theorem algPowSer_add_mem {k : Type*} [Field k] {d : ℕ} {f g : MvPowerSeries (Fin d) k}
    (hf : IsAlgebraic (MvPolynomial (Fin d) k) f)
    (hg : IsAlgebraic (MvPolynomial (Fin d) k) g) :
    IsAlgebraic (MvPolynomial (Fin d) k) (f + g) := by
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) k))
    (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
  have hadd := (isIntegral_frac_of_isAlgebraic hf).add (isIntegral_frac_of_isAlgebraic hg)
  rw [← map_add] at hadd
  exact isAlgebraic_of_isIntegral_frac hadd

/-- The subalgebra of `MvPowerSeries (Fin d) k` consisting of power series algebraic over
`MvPolynomial (Fin d) k`. -/
noncomputable def AlgPowSer (k : Type*) [Field k] (d : ℕ) :
    Subalgebra (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) where
  carrier := {f | IsAlgebraic (MvPolynomial (Fin d) k) f}
  mul_mem' hf hg := algPowSer_mul_mem hf hg
  add_mem' hf hg := algPowSer_add_mem hf hg
  algebraMap_mem' p := isAlgebraic_algebraMap p

variable {k : Type*} [Field k] {d : ℕ}

theorem mem_algPowSer_iff (f : MvPowerSeries (Fin d) k) :
    f ∈ AlgPowSer k d ↔ IsAlgebraic (MvPolynomial (Fin d) k) f :=
  Iff.rfl

private lemma exists_coeff_zero_ne_zero_of_aeval_eq_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {x : L} (hx0 : x ≠ 0) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree ≤ n → P ≠ 0 → Polynomial.aeval x P = 0 →
      ∃ Q : K[X], Q.coeff 0 ≠ 0 ∧ Polynomial.aeval x Q = 0
  | 0, P, hdeg, hP0, hPx => by
    refine ⟨P, ?_, hPx⟩
    intro h0
    apply hP0
    ext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [h0]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi)]
  | n + 1, P, hdeg, hP0, hPx => by
    by_cases hc0 : P.coeff 0 = 0
    · have hPX : Polynomial.X * P.divX = P := by
        have h := Polynomial.X_mul_divX_add P
        rw [hc0, map_zero, add_zero] at h
        exact h
      have hdiv0 : P.divX ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hPX
        exact hP0 hPX.symm
      have hdeg_div : P.divX.natDegree + 1 = P.natDegree := by
        conv_rhs => rw [← hPX, mul_comm, Polynomial.natDegree_mul_X hdiv0]
      have hax : Polynomial.aeval x P.divX = 0 := by
        have hmul : Polynomial.aeval x (Polynomial.X * P.divX) = 0 := by rw [hPX, hPx]
        rw [map_mul, Polynomial.aeval_X] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left hx0
      exact exists_coeff_zero_ne_zero_of_aeval_eq_zero hx0 n P.divX (by omega) hdiv0 hax
    · exact ⟨P, hc0, hPx⟩

private lemma isIntegral_inv_of_isIntegral_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx0 : x ≠ 0) (hx : IsIntegral K x) :
    x⁻¹ ∈ integralClosure K L := by
  have hx_keep : IsIntegral K x := hx
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨Q, hQ0, hQx⟩ :=
    exists_coeff_zero_ne_zero_of_aeval_eq_zero hx0 P.natDegree P le_rfl hP.ne_zero hPx
  let R : K[X] := Q.divX
  have hQR : Polynomial.C (Q.coeff 0) + Polynomial.X * R = Q := by
    rw [add_comm]
    exact Polynomial.X_mul_divX_add Q
  have hRx : algebraMap K L (Q.coeff 0) + x * Polynomial.aeval x R = 0 := by
    have := congrArg (Polynomial.aeval x) hQR
    simp only [hQx, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
    exact this
  have hq0 : algebraMap K L (Q.coeff 0) ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective K L).ne hQ0
  have h1 : algebraMap K L (Q.coeff 0) * x⁻¹ + Polynomial.aeval x R = 0 := by
    have hmul := congrArg (fun t ↦ x⁻¹ * t) hRx
    simp only [mul_zero] at hmul
    rw [mul_add, mul_comm (x⁻¹) (algebraMap K L (Q.coeff 0)), ← mul_assoc,
      inv_mul_cancel₀ hx0, one_mul] at hmul
    exact hmul
  have hinv : x⁻¹ = algebraMap K L (-(Q.coeff 0)⁻¹) * Polynomial.aeval x R := by
    rw [map_neg, map_inv₀, neg_mul]
    have h2 : algebraMap K L (Q.coeff 0) * x⁻¹ = -Polynomial.aeval x R :=
      eq_neg_of_add_eq_zero_left h1
    calc x⁻¹ = (algebraMap K L (Q.coeff 0))⁻¹ * (algebraMap K L (Q.coeff 0) * x⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
      _ = -((algebraMap K L (Q.coeff 0))⁻¹ * Polynomial.aeval x R) := by
          rw [h2, mul_neg]
  rw [hinv, mem_integralClosure_iff]
  refine IsIntegral.mul isIntegral_algebraMap ?_
  have hx_pow : ∀ m : ℕ, IsIntegral K (x ^ m) := fun m ↦ by
    induction m with
    | zero => simpa using isIntegral_one
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul hx_keep
  rw [Polynomial.aeval_eq_sum_range]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact IsIntegral.mul isIntegral_algebraMap (hx_pow i)

theorem mem_algPowSer_of_isAlgebraic_root {b : MvPowerSeries (Fin d) k}
    {P : (AlgPowSer k d)[X]} (hP : P ≠ 0)
    (hb : Polynomial.eval₂ (AlgPowSer k d).val.toRingHom b P = 0) :
    b ∈ AlgPowSer k d := by
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  let _ : Algebra K L := (polyFracToPSFrac k d).toAlgebra
  let I : Subalgebra K L := integralClosure K L
  let toI : AlgPowSer k d →+* I :=
    RingHom.codRestrict ((algebraMap B L).comp (AlgPowSer k d).val.toRingHom) I
      fun x ↦ isIntegral_frac_of_isAlgebraic (show x.1 ∈ AlgPowSer k d from x.2)
  have hinj_toI : Function.Injective toI := fun x y hxy ↦
    Subtype.coe_injective <| IsFractionRing.injective B L (congrArg Subtype.val hxy)
  let PI : I[X] := P.map toI
  have hPI0 : PI ≠ 0 := (Polynomial.map_ne_zero_iff hinj_toI).mpr hP
  have hPI_eval : Polynomial.aeval (algebraMap B L b) PI = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap I L).comp toI = (algebraMap B L).comp (AlgPowSer k d).val.toRingHom :=
      rfl
    rw [hcomp, ← Polynomial.hom_eval₂ P (AlgPowSer k d).val.toRingHom (algebraMap B L) b, hb,
      map_zero]
  have hc0 : (PI.leadingCoeff : L) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective I L).ne (Polynomial.leadingCoeff_ne_zero.mpr hPI0)
  have hcinv : (PI.leadingCoeff : L)⁻¹ ∈ I :=
    isIntegral_inv_of_isIntegral_field hc0 PI.leadingCoeff.2
  let cinv : I := ⟨(PI.leadingCoeff : L)⁻¹, hcinv⟩
  let QI : I[X] := Polynomial.C cinv * PI
  have hQI_monic : QI.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hcinv0 : cinv ≠ 0 := fun h ↦
      inv_ne_zero hc0 (congrArg Subtype.val h)
    rw [Polynomial.natDegree_C_mul hcinv0, Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff]
    apply Subtype.ext
    change (PI.leadingCoeff : L)⁻¹ * (PI.leadingCoeff : L) = 1
    exact inv_mul_cancel₀ hc0
  have hint_I : IsIntegral I (algebraMap B L b) := ⟨QI, hQI_monic, by
    rw [← Polynomial.aeval_def, map_mul, hPI_eval, mul_zero]⟩
  have htrans : IsIntegral K (algebraMap B L b) := by
    have _ : Algebra.IsIntegral K I := ⟨fun x ↦ by
      obtain ⟨Q, hQm, hQe⟩ := x.2
      refine ⟨Q, hQm, ?_⟩
      apply Subtype.ext
      have hhom := Polynomial.hom_eval₂ Q (algebraMap K I) I.val.toRingHom x
      have hcomp : I.val.toRingHom.comp (algebraMap K I) = algebraMap K L := rfl
      rw [hcomp] at hhom
      exact hhom.trans hQe⟩
    exact isIntegral_trans (R := K) (A := I) (algebraMap B L b) hint_I
  exact isAlgebraic_of_isIntegral_frac htrans

theorem inv_mem_algPowSer_unit (u : (MvPowerSeries (Fin d) k)ˣ)
    (hu : (u : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d) :
    ((u⁻¹ : (MvPowerSeries (Fin d) k)ˣ) : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d := by
  let P : (AlgPowSer k d)[X] :=
    Polynomial.C ⟨(u : MvPowerSeries (Fin d) k), hu⟩ * Polynomial.X - 1
  refine mem_algPowSer_of_isAlgebraic_root (P := P) ?_ ?_
  · intro hP0
    have h1 := congrArg (fun q : (AlgPowSer k d)[X] ↦ q.coeff 0) hP0
    simp [P] at h1
  · simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Subalgebra.coe_val]
    rw [u.mul_inv, sub_self]

theorem inv_mem_algPowSer {f : MvPowerSeries (Fin d) k} (hf : f ∈ AlgPowSer k d)
    (h0 : constantCoeff f ≠ 0) :
    (((isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)).unit⁻¹ :
      (MvPowerSeries (Fin d) k)ˣ) : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d :=
  inv_mem_algPowSer_unit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)).unit hf

end Defs

section LocalAndHenselian

/-- Constant-coefficient ring homomorphism on `AlgPowSer k d`. -/
noncomputable def algConst (k : Type*) [Field k] (d : ℕ) : AlgPowSer k d →+* k :=
  (MvPowerSeries.constantCoeff (σ := Fin d) (R := k)).comp (AlgPowSer k d).val.toRingHom

variable {k : Type*} [Field k] {d : ℕ}

theorem algConst_surjective : Function.Surjective (algConst k d) := fun c ↦
  ⟨⟨MvPowerSeries.C c, by
    rw [mem_algPowSer_iff]
    refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.C c), Polynomial.X_sub_C_ne_zero _, ?_⟩
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [sub_eq_zero]
    change MvPowerSeries.C c =
      algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) (MvPolynomial.C c)
    change algebraMap k (MvPowerSeries (Fin d) k) c =
      algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)
        (algebraMap k (MvPolynomial (Fin d) k) c)
    exact IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) c⟩,
    by simp [algConst]⟩

theorem isUnit_algPowSer_iff (f : AlgPowSer k d) :
    IsUnit f ↔ algConst k d f ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : algConst k d ((u : AlgPowSer k d) * (u⁻¹ : (AlgPowSer k d)ˣ)) = 1 := by
      rw [Units.mul_inv, map_one]
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    let hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    let v : AlgPowSer k d :=
      ⟨(hu.unit⁻¹ : (MvPowerSeries (Fin d) k)ˣ), inv_mem_algPowSer_unit hu.unit f.2⟩
    refine isUnit_iff_exists_inv.mpr ⟨v, Subtype.ext hu.unit.mul_inv⟩

noncomputable instance instIsLocalRingAlgPowSer : IsLocalRing (AlgPowSer k d) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ by
    rw [isUnit_algPowSer_iff, isUnit_algPowSer_iff, map_sub, map_one]
    by_cases h0 : algConst k d f = 0
    · right; simp [h0]
    · left; exact h0

theorem maximalIdeal_algPowSer_eq :
    maximalIdeal (AlgPowSer k d) = RingHom.ker (algConst k d) := by
  ext f
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_algPowSer_iff, not_ne_iff, RingHom.mem_ker]

theorem algPowSer_mem_maximalIdeal_iff (f : AlgPowSer k d) :
    f ∈ maximalIdeal (AlgPowSer k d) ↔ constantCoeff (f : MvPowerSeries (Fin d) k) = 0 := by
  rw [maximalIdeal_algPowSer_eq, RingHom.mem_ker]
  rfl

private lemma isHenselian_mvPowerSeries (P : (MvPowerSeries (Fin d) k)[X]) (hP : P.Monic)
    (a₀ : MvPowerSeries (Fin d) k)
    (ha₀ : P.eval a₀ ∈ maximalIdeal (MvPowerSeries (Fin d) k))
    (hd : IsUnit (P.derivative.eval a₀)) :
    ∃ a : MvPowerSeries (Fin d) k,
      P.IsRoot a ∧ a - a₀ ∈ maximalIdeal (MvPowerSeries (Fin d) k) := by
  let I := Ideal.span (Set.range (MvPowerSeries.X (R := k) (σ := Fin d)))
  have hI : I = maximalIdeal (MvPowerSeries (Fin d) k) :=
    (MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)).symm
  have _ : IsAdicComplete I (MvPowerSeries (Fin d) k) := inferInstance
  have hhens : HenselianRing (MvPowerSeries (Fin d) k) I := IsAdicComplete.henselianRing _ _
  have ha₀' : P.eval a₀ ∈ I := hI ▸ ha₀
  have hd' : IsUnit (Ideal.Quotient.mk I (P.derivative.eval a₀)) :=
    hd.map (Ideal.Quotient.mk I)
  obtain ⟨a, ha₁, ha₂⟩ := hhens.is_henselian P hP a₀ ha₀' hd'
  exact ⟨a, ha₁, hI ▸ ha₂⟩

noncomputable instance instHenselianLocalRingAlgPowSer :
    HenselianLocalRing (AlgPowSer k d) where
  is_henselian P hP a₀ ha₀ hd := by
    let B := MvPowerSeries (Fin d) k
    let valHom : AlgPowSer k d →+* B := (AlgPowSer k d).val.toRingHom
    let P_B : B[X] := P.map valHom
    have hP_B : P_B.Monic := hP.map valHom
    have hev : P_B.eval (a₀ : B) = valHom (P.eval a₀) := by
      simpa [P_B, Polynomial.eval_map, valHom] using
        (Polynomial.hom_eval₂ P (RingHom.id _) valHom a₀).symm
    have hdev : P_B.derivative.eval (a₀ : B) = valHom (P.derivative.eval a₀) := by
      simpa [P_B, Polynomial.derivative_map, Polynomial.eval_map, valHom] using
        (Polynomial.hom_eval₂ P.derivative (RingHom.id _) valHom a₀).symm
    have ha₀_B : P_B.eval (a₀ : B) ∈ maximalIdeal B := by
      rw [hev, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot, Ideal.mem_bot]
      exact (algPowSer_mem_maximalIdeal_iff _).mp ha₀
    have hd_B : IsUnit (P_B.derivative.eval (a₀ : B)) := by
      rw [hdev]
      exact hd.map valHom
    obtain ⟨b, hb_root, hb_mem⟩ := isHenselian_mvPowerSeries P_B hP_B (a₀ : B) ha₀_B hd_B
    have hb_alg : b ∈ AlgPowSer k d :=
      mem_algPowSer_of_isAlgebraic_root hP.ne_zero
        (by simpa [P_B, Polynomial.eval_map, valHom] using hb_root)
    refine ⟨⟨b, hb_alg⟩, ?_, ?_⟩
    · apply Subtype.ext
      have hev_b : valHom (P.eval ⟨b, hb_alg⟩) = P_B.eval b := by
        simpa [P_B, Polynomial.eval_map, valHom] using
          Polynomial.hom_eval₂ P (RingHom.id _) valHom ⟨b, hb_alg⟩
      exact hev_b.trans hb_root
    · rw [algPowSer_mem_maximalIdeal_iff]
      simpa using MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hb_mem

end LocalAndHenselian

section ShiftAndEvZero

variable (k : Type*) [Field k] (d : ℕ)

/-- The `i`-th coordinate variable in `AlgPowSer k d`. -/
noncomputable def algX (i : Fin d) : AlgPowSer k d :=
  ⟨X i, by
    rw [← MvPolynomial.coe_X]
    exact (AlgPowSer k d).algebraMap_mem (MvPolynomial.X i)⟩

@[simp]
theorem coe_algX (i : Fin d) : ((algX k d i : AlgPowSer k d) : MvPowerSeries (Fin d) k) = X i :=
  rfl

private lemma mvPowerSeries_X_ne_zero (i : Fin d) : (X i : MvPowerSeries (Fin d) k) ≠ 0 := by
  intro h0
  have h1 := congrArg (coeff (Finsupp.single i 1)) h0
  simp at h1

/-- Inclusion `MvPowerSeries (Fin d) k →+* MvPowerSeries (Fin (d + 1)) k` shifting variables
`X i ↦ X i.succ`. -/
noncomputable def shiftPS : MvPowerSeries (Fin d) k →+* MvPowerSeries (Fin (d + 1)) k :=
  (finSuccEquiv k d).symm.toRingHom.comp PowerSeries.C

@[simp]
theorem shiftPS_X (i : Fin d) : shiftPS k d (X i) = X i.succ := by
  simp [shiftPS, AlgEquiv.symm_apply_eq]

@[simp]
theorem shiftPS_C (a : k) : shiftPS k d (C a) = C a := by
  simp [shiftPS, AlgEquiv.symm_apply_eq]

@[simp]
theorem finSuccEquiv_shiftPS (f : MvPowerSeries (Fin d) k) :
    finSuccEquiv k d (shiftPS k d f) = PowerSeries.C f := by
  simp [shiftPS]

private lemma shiftPS_coe_mvPolynomial (p : MvPolynomial (Fin d) k) :
    shiftPS k d (p : MvPowerSeries (Fin d) k) =
      ((MvPolynomial.rename Fin.succ p : MvPolynomial (Fin (d + 1)) k) :
        MvPowerSeries (Fin (d + 1)) k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.coe_C, shiftPS_C]
  | add p q hp hq => simp [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, shiftPS_X]

theorem shiftPS_mem_algPowSer {f : MvPowerSeries (Fin d) k} (hf : f ∈ AlgPowSer k d) :
    shiftPS k d f ∈ AlgPowSer k (d + 1) := by
  obtain ⟨P, hP0, hPf⟩ := hf
  let ren : MvPolynomial (Fin d) k →+* MvPolynomial (Fin (d + 1)) k :=
    (MvPolynomial.rename Fin.succ).toRingHom
  refine ⟨P.map ren, (Polynomial.map_ne_zero_iff
    (MvPolynomial.rename_injective (Fin.succ : Fin d → Fin (d + 1))
      (Fin.succ_injective d))).mpr hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : ((algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)).comp ren) =
      (shiftPS k d).comp (algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)) := by
    apply RingHom.ext
    intro p
    exact (shiftPS_coe_mvPolynomial k d p).symm
  rw [hcomp, ← Polynomial.hom_eval₂ P _ (shiftPS k d) f]
  have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)) f
      P = 0 := hPf
  rw [hf0, map_zero]

/-- Shift inclusion `AlgPowSer k d →+* AlgPowSer k (d + 1)` sending `algX i` to `algX i.succ`. -/
noncomputable def algShift : AlgPowSer k d →+* AlgPowSer k (d + 1) :=
  RingHom.codRestrict ((shiftPS k d).comp (AlgPowSer k d).val.toRingHom) (AlgPowSer k (d + 1))
    fun f ↦ shiftPS_mem_algPowSer k d f.2

@[simp]
theorem coe_algShift (f : AlgPowSer k d) :
    ((algShift k d f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      shiftPS k d (f : MvPowerSeries (Fin d) k) :=
  rfl

@[simp]
theorem algShift_algX (i : Fin d) : algShift k d (algX k d i) = algX k (d + 1) i.succ :=
  Subtype.ext (shiftPS_X k d i)

/-- Setting `X 0 = 0` on `MvPowerSeries (Fin (d + 1)) k`. -/
noncomputable def evZeroPS : MvPowerSeries (Fin (d + 1)) k →+* MvPowerSeries (Fin d) k :=
  PowerSeries.constantCoeff.comp (finSuccEquiv k d).toRingHom

@[simp]
theorem evZeroPS_X_zero : evZeroPS k d (X 0) = 0 := by
  simp [evZeroPS]

@[simp]
theorem evZeroPS_X_succ (i : Fin d) : evZeroPS k d (X i.succ) = X i := by
  simp [evZeroPS]

@[simp]
theorem evZeroPS_C (a : k) : evZeroPS k d (C a) = C a := by
  simp [evZeroPS]

@[simp]
theorem evZeroPS_shiftPS (f : MvPowerSeries (Fin d) k) :
    evZeroPS k d (shiftPS k d f) = f := by
  simp [evZeroPS, shiftPS]

private noncomputable def evZeroPoly :
    MvPolynomial (Fin (d + 1)) k →+* MvPolynomial (Fin d) k :=
  (MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin d) k) MvPolynomial.X)).toRingHom

private lemma evZeroPS_coe_mvPolynomial (p : MvPolynomial (Fin (d + 1)) k) :
    evZeroPS k d (p : MvPowerSeries (Fin (d + 1)) k) =
      ((evZeroPoly k d p : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evZeroPoly, MvPolynomial.coe_C, evZeroPS_C]
  | add p q hp hq => simp [evZeroPoly, MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j hp =>
    cases j using Fin.cases with
    | zero => simp [evZeroPoly, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, evZeroPS_X_zero]
    | succ i =>
      simp [evZeroPoly, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, evZeroPS_X_succ]

private lemma exists_factor_X_zero_of_evZeroPoly_eq_zero {p : MvPolynomial (Fin (d + 1)) k}
    (hp : evZeroPoly k d p = 0) :
    ∃ q : MvPolynomial (Fin (d + 1)) k, p = MvPolynomial.X 0 * q := by
  let φ := MvPolynomial.finSuccEquiv k d
  have hconst : (φ p).coeff 0 = 0 := by
    have hcoeff : ∀ (r : MvPolynomial (Fin (d + 1)) k),
        evZeroPoly k d r = (φ r).coeff 0 := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp [evZeroPoly, φ, MvPolynomial.finSuccEquiv_apply]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a j ha =>
        cases j using Fin.cases with
        | zero => simp [evZeroPoly, φ, MvPolynomial.finSuccEquiv_X_zero]
        | succ i =>
          rw [map_mul, map_mul, MvPolynomial.finSuccEquiv_X_succ, Polynomial.coeff_mul_C, ← ha]
          simp [evZeroPoly]
    rw [← hcoeff p, hp]
  have hX : Polynomial.X * (φ p).divX = φ p := by
    have h := Polynomial.X_mul_divX_add (φ p)
    rw [hconst, map_zero, add_zero] at h
    exact h
  refine ⟨φ.symm (φ p).divX, ?_⟩
  apply φ.injective
  rw [map_mul, φ.apply_symm_apply]
  have hX0 : φ (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  rw [hX0, hX]

private lemma evZeroPS_mem_algPowSer_aux :
    ∀ n : ℕ, ∀ {f : MvPowerSeries (Fin (d + 1)) k}, ∀ P : (MvPolynomial (Fin (d + 1)) k)[X],
      P ≠ 0 → Polynomial.aeval f P = 0 →
      (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree ≤ n →
      evZeroPS k d f ∈ AlgPowSer k d
  | n, f, P, hP0, hPf, hdeg => by
    by_cases hmap : P.map (evZeroPoly k d) = 0
    · cases n with
      | zero =>
        exfalso
        have hlc0 : evZeroPoly k d P.leadingCoeff = 0 := by
          have := congrArg (fun q : (MvPolynomial (Fin d) k)[X] ↦ q.coeff P.natDegree) hmap
          simpa [Polynomial.coeff_map] using this
        obtain ⟨q, hq⟩ := exists_factor_X_zero_of_evZeroPoly_eq_zero k d hlc0
        have hq0 : q ≠ 0 := fun h ↦ by
          apply Polynomial.leadingCoeff_ne_zero.mpr hP0
          rw [hq, h, mul_zero]
        let q' := MvPolynomial.finSuccEquiv k d q
        have hq'0 : q' ≠ 0 := (MvPolynomial.finSuccEquiv k d).map_ne_zero_iff.mpr hq0
        have hdeg1 : (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree =
            q'.natDegree + 1 := by
          rw [hq, map_mul, MvPolynomial.finSuccEquiv_X_zero, mul_comm]
          exact Polynomial.natDegree_mul_X hq'0
        omega
      | succ m =>
        have hfac : ∀ j, ∃ q : MvPolynomial (Fin (d + 1)) k,
            P.coeff j = MvPolynomial.X 0 * q := fun j ↦ by
          apply exists_factor_X_zero_of_evZeroPoly_eq_zero k d
          have := congrArg (fun q : (MvPolynomial (Fin d) k)[X] ↦ q.coeff j) hmap
          simpa [Polynomial.coeff_map] using this
        choose q hq using hfac
        let Q : (MvPolynomial (Fin (d + 1)) k)[X] :=
          ∑ j ∈ P.support, Polynomial.monomial j (q j)
        have hPQ : Polynomial.C (MvPolynomial.X 0) * Q = P := by
          ext j
          rw [Polynomial.coeff_C_mul]
          by_cases hj : j ∈ P.support
          · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
            · simp [hq j]
            · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
            · intro hmem; exact (hmem hj).elim
          · rw [Polynomial.notMem_support_iff.mp hj]
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
            · rw [mul_zero]
            · intro i hi
              simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
              split_ifs with hij
              · exact (hj (hij ▸ hi)).elim
              · rfl
        have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by rw [← hPQ, h, mul_zero])
        have hQf : Polynomial.aeval f Q = 0 := by
          have hmul : Polynomial.aeval f (Polynomial.C (MvPolynomial.X 0) * Q) = 0 := by
            rw [hPQ, hPf]
          rw [map_mul, Polynomial.aeval_C] at hmul
          have hX0f : (algebraMap (MvPolynomial (Fin (d + 1)) k)
              (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) ≠ 0 := by
            rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k)
                (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) = MvPowerSeries.X 0 from
              MvPolynomial.coe_X 0]
            exact mvPowerSeries_X_ne_zero k (d + 1) 0
          exact (mul_eq_zero.mp hmul).resolve_left hX0f
        have hdeg_Q : (MvPolynomial.finSuccEquiv k d Q.leadingCoeff).natDegree ≤ m := by
          have hPQ_deg : P.natDegree = Q.natDegree := by
            rw [← hPQ, Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero 0)]
          have hlc_eq : P.leadingCoeff = MvPolynomial.X 0 * Q.leadingCoeff := by
            rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hPQ_deg, ← hPQ,
              Polynomial.coeff_C_mul]
          have hQl0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
          let q' := MvPolynomial.finSuccEquiv k d Q.leadingCoeff
          have hq'0 : q' ≠ 0 := (MvPolynomial.finSuccEquiv k d).map_ne_zero_iff.mpr hQl0
          have hdeg1 : (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree =
              q'.natDegree + 1 := by
            rw [hlc_eq, map_mul, MvPolynomial.finSuccEquiv_X_zero, mul_comm]
            exact Polynomial.natDegree_mul_X hq'0
          have hq1 : q'.natDegree + 1 ≤ m + 1 := by
            rw [← hdeg1]
            exact hdeg
          exact Nat.le_of_succ_le_succ hq1
        exact evZeroPS_mem_algPowSer_aux m Q hQ0 hQf hdeg_Q
    · refine ⟨P.map (evZeroPoly k d), hmap, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : ((algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)).comp
          (evZeroPoly k d)) = (evZeroPS k d).comp
          (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k)) := by
        apply RingHom.ext
        intro p
        exact (evZeroPS_coe_mvPolynomial k d p).symm
      rw [hcomp, ← Polynomial.hom_eval₂ P _ (evZeroPS k d) f]
      have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k)
          (MvPowerSeries (Fin (d + 1)) k)) f P = 0 := hPf
      rw [hf0, map_zero]

theorem evZeroPS_mem_algPowSer {f : MvPowerSeries (Fin (d + 1)) k}
    (hf : f ∈ AlgPowSer k (d + 1)) :
    evZeroPS k d f ∈ AlgPowSer k d := by
  obtain ⟨P, hP0, hPf⟩ := hf
  exact evZeroPS_mem_algPowSer_aux k d _ P hP0 hPf le_rfl

/-- Evaluation at `X 0 = 0` as a ring homomorphism `AlgPowSer k (d + 1) →+* AlgPowSer k d`. -/
noncomputable def algEvZero : AlgPowSer k (d + 1) →+* AlgPowSer k d :=
  RingHom.codRestrict ((evZeroPS k d).comp (AlgPowSer k (d + 1)).val.toRingHom) (AlgPowSer k d)
    fun f ↦ evZeroPS_mem_algPowSer k d f.2

@[simp]
theorem coe_algEvZero (f : AlgPowSer k (d + 1)) :
    ((algEvZero k d f : AlgPowSer k d) : MvPowerSeries (Fin d) k) =
      evZeroPS k d (f : MvPowerSeries (Fin (d + 1)) k) :=
  rfl

@[simp]
theorem algEvZero_algShift (f : AlgPowSer k d) :
    algEvZero k d (algShift k d f) = f :=
  Subtype.ext (evZeroPS_shiftPS k d (f : MvPowerSeries (Fin d) k))

theorem algEvZero_algX_zero : algEvZero k d (algX k (d + 1) 0) = 0 :=
  Subtype.ext (evZeroPS_X_zero k d)

theorem algEvZero_algX_succ (i : Fin d) :
    algEvZero k d (algX k (d + 1) i.succ) = algX k d i :=
  Subtype.ext (evZeroPS_X_succ k d i)

end ShiftAndEvZero

section Shear

variable (k : Type*) [Field k] (d : ℕ)

/-- Coordinate shear family `X 0 ↦ X 0`, `X i.succ ↦ X i.succ + c i * X 0`. -/
noncomputable def shearFamily (c : Fin d → k) :
    Fin (d + 1) → MvPowerSeries (Fin (d + 1)) k :=
  Fin.cases (X 0) (fun i ↦ X i.succ + C (c i) * X 0)

theorem constantCoeff_shearFamily (c : Fin d → k) (j : Fin (d + 1)) :
    constantCoeff (shearFamily k d c j) = 0 := by
  cases j using Fin.cases <;> simp [shearFamily]

theorem hasSubst_shearFamily (c : Fin d → k) : HasSubst (shearFamily k d c) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_shearFamily k d c)

private lemma subst_shearFamily_comp (c : Fin d → k) :
    (fun s ↦ subst (shearFamily k d c) (shearFamily k d (-c) s)) = X := by
  funext j
  cases j using Fin.cases with
  | zero => simp [shearFamily, subst_X (hasSubst_shearFamily k d c)]
  | succ i =>
    simp only [shearFamily, Fin.cases_succ, Pi.neg_apply]
    rw [subst_add (hasSubst_shearFamily k d c), subst_X (hasSubst_shearFamily k d c),
      subst_mul (hasSubst_shearFamily k d c), subst_X (hasSubst_shearFamily k d c),
      subst_C]
    simp only [shearFamily, Fin.cases_succ, Fin.cases_zero, map_neg]
    ring

/-- Coordinate shear `k`-algebra automorphism of `MvPowerSeries (Fin (d + 1)) k`. -/
noncomputable def shearPS (c : Fin d → k) :
    MvPowerSeries (Fin (d + 1)) k ≃ₐ[k] MvPowerSeries (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom
    (substAlgHom (hasSubst_shearFamily k d c))
    (substAlgHom (hasSubst_shearFamily k d (-c)))
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_shearFamily k d (-c)) (hasSubst_shearFamily k d c),
        subst_shearFamily_comp k d c, subst_self, id_eq])
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_shearFamily k d c) (hasSubst_shearFamily k d (-c))]
      have hcomp := subst_shearFamily_comp k d (-c)
      simp only [neg_neg] at hcomp
      rw [hcomp, subst_self, id_eq])

@[simp]
theorem shearPS_apply (c : Fin d → k) (f : MvPowerSeries (Fin (d + 1)) k) :
    shearPS k d c f = subst (shearFamily k d c) f := by
  change (substAlgHom (hasSubst_shearFamily k d c)) f = _
  rw [substAlgHom_apply]

@[simp]
theorem shearPS_symm_apply (c : Fin d → k) (f : MvPowerSeries (Fin (d + 1)) k) :
    (shearPS k d c).symm f = subst (shearFamily k d (-c)) f := by
  change (substAlgHom (hasSubst_shearFamily k d (-c))) f = _
  rw [substAlgHom_apply]

private noncomputable def shearPoly (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun i ↦ MvPolynomial.X i.succ + MvPolynomial.C (c i) * MvPolynomial.X 0))

private noncomputable def shearPolyEquiv (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom (shearPoly k d c) (shearPoly k d (-c))
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPoly]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPoly,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPoly]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPoly,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)

theorem shearPS_mem_algPowSer {c : Fin d → k} {f : MvPowerSeries (Fin (d + 1)) k}
    (hf : f ∈ AlgPowSer k (d + 1)) :
    shearPS k d c f ∈ AlgPowSer k (d + 1) := by
  obtain ⟨P, hP0, hPf⟩ := hf
  refine ⟨P.map (shearPolyEquiv k d c).toRingEquiv.toRingHom,
    (Polynomial.map_ne_zero_iff (shearPolyEquiv k d c).injective).mpr hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : ((algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)).comp (shearPolyEquiv k d c).toRingEquiv.toRingHom) =
      (shearPS k d c).toRingEquiv.toRingHom.comp
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k)) := by
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq]
      change (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          ((shearPolyEquiv k d c) ((algebraMap k (MvPolynomial (Fin (d + 1)) k)) a)) =
        (shearPS k d c) ((algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          ((algebraMap k (MvPolynomial (Fin (d + 1)) k)) a))
      rw [(shearPolyEquiv k d c).commutes a,
        ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (d + 1)) k)
          (MvPowerSeries (Fin (d + 1)) k),
        AlgEquiv.commutes (shearPS k d c) a]
    | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]
    | mul_X a j ha =>
      simp only [map_mul]
      rw [ha]
      congr 1
      change (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          (shearPoly k d c (MvPolynomial.X j)) =
        (shearPS k d c)
          ((algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X j))
      simp only [shearPoly, MvPolynomial.aeval_X, shearPS_apply]
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cases_zero, show (algebraMap (MvPolynomial (Fin (d + 1)) k)
            (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) = X 0 from MvPolynomial.coe_X 0,
          subst_X (hasSubst_shearFamily k d c)]
        rfl
      | succ i =>
        rw [Fin.cases_succ, map_add, map_mul]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X i.succ) = X i.succ from MvPolynomial.coe_X i.succ]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.C (c i)) = C (c i) from MvPolynomial.coe_C (c i)]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X 0) = X 0 from MvPolynomial.coe_X 0]
        rw [subst_X (hasSubst_shearFamily k d c)]
        rfl
  rw [hcomp]
  have hhom := Polynomial.hom_eval₂ P
    (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
    (shearPS k d c).toRingEquiv.toRingHom f
  have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)) f P = 0 := hPf
  rw [hf0, map_zero] at hhom
  exact hhom.symm

/-- Coordinate shear `k`-algebra automorphism of `AlgPowSer k (d + 1)`. -/
noncomputable def algShear (c : Fin d → k) :
    AlgPowSer k (d + 1) ≃ₐ[k] AlgPowSer k (d + 1) :=
  AlgEquiv.ofBijective
    { toFun := fun f ↦ ⟨shearPS k d c f.1, shearPS_mem_algPowSer k d f.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext ((shearPS k d c).commutes r) }
    ⟨fun x y hxy ↦ Subtype.ext ((shearPS k d c).injective (congrArg Subtype.val hxy)),
      fun y ↦ ⟨⟨(shearPS k d c).symm y.1, by
        simpa [shearPS_symm_apply] using shearPS_mem_algPowSer k d (c := -c) y.2⟩,
        Subtype.ext ((shearPS k d c).apply_symm_apply y.1)⟩⟩

@[simp]
theorem coe_algShear (c : Fin d → k) (f : AlgPowSer k (d + 1)) :
    ((algShear k d c f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      shearPS k d c (f : MvPowerSeries (Fin (d + 1)) k) :=
  rfl

private lemma exists_mvPolynomial_eval_ne_zero [Infinite k] :
    ∀ n : ℕ, ∀ Q : MvPolynomial (Fin n) k, Q ≠ 0 →
      ∃ c : Fin n → k, MvPolynomial.eval c Q ≠ 0
  | 0, Q, hQ => ⟨Fin.elim0, fun h0 ↦ hQ <| by
    have heval : MvPolynomial.eval Fin.elim0 Q = Q.coeff 0 := by
      clear hQ h0
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [map_add, ha, hb]; rfl
      | mul_X a j _ => exact Fin.elim0 j
    have hcoeff0 : Q.coeff 0 = 0 := heval.symm.trans h0
    ext α
    have hα : α = 0 := Subsingleton.elim α 0
    simpa [hα] using hcoeff0⟩
  | n + 1, Q, hQ => by
    let P : (MvPolynomial (Fin n) k)[X] := MvPolynomial.finSuccEquiv k n Q
    have hP0 : P ≠ 0 := (MvPolynomial.finSuccEquiv k n).map_ne_zero_iff.mpr hQ
    obtain ⟨c', hc'⟩ := exists_mvPolynomial_eval_ne_zero n P.leadingCoeff
      (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    let P1 : k[X] := P.map (MvPolynomial.eval c' : MvPolynomial (Fin n) k →+* k)
    have hP1 : P1 ≠ 0 := fun h0 ↦ by
      apply hc'
      have := congrArg (fun q : k[X] ↦ q.coeff P.natDegree) h0
      simpa [P1] using this
    obtain ⟨c0, hc0⟩ := (Polynomial.eventually_eval_ne_zero_cofinite hP1).exists
    refine ⟨Fin.cons c0 c', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons c0 c') Q = P1.eval c0 := by
      clear hQ hP0 hc' hP1 hc0
      induction Q using MvPolynomial.induction_on with
      | C a =>
        simp [P, P1, MvPolynomial.finSuccEquiv_apply]
      | add a b ha hb => simp [P, P1, map_add, ha, hb]
      | mul_X a j ha =>
        cases j using Fin.cases with
        | zero => simp [P, P1, MvPolynomial.finSuccEquiv_X_zero, ha]
        | succ i => simp [P, P1, MvPolynomial.finSuccEquiv_X_succ, ha]
    rw [hev]
    exact hc0

theorem exists_shear_constantCoeff_finSuccEquiv_ne_zero [Infinite k]
    {f : MvPowerSeries (Fin (d + 1)) k} (hf : f ≠ 0) :
    ∃ (c : Fin d → k) (m : ℕ),
      constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) ≠ 0 := by
  have hcoeff : ∃ α : Fin (d + 1) →₀ ℕ, coeff α f ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hf (MvPowerSeries.ext h0)
  obtain ⟨α, hα⟩ := hcoeff
  let m : ℕ := α.sum (fun _ n ↦ n)
  let evalX0 : MvPowerSeries (Fin (d + 1)) k →+* PowerSeries k :=
    (PowerSeries.map (constantCoeff (σ := Fin d) (R := k))).comp
      (MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom
  have hevalX0_coeff : ∀ (m' : ℕ) (g : MvPowerSeries (Fin (d + 1)) k),
      PowerSeries.coeff m' (evalX0 g) = coeff (Finsupp.single 0 m') g := by
    intro m' g
    have hcons : Finsupp.cons m' (0 : Fin d →₀ ℕ) = Finsupp.single 0 m' := by
      ext j; cases j using Fin.cases <;> simp
    simp [evalX0, ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv, hcons]
  have hevalX0_X0 : evalX0 (X 0) = PowerSeries.X := by
    simp [evalX0]
  have hevalX0_Xs : ∀ i : Fin d, evalX0 (X i.succ) = 0 := by
    intro i; simp [evalX0]
  have hevalX0_C : ∀ r : k, evalX0 (C r) = PowerSeries.C r := by
    intro r; simp [evalX0]
  have hprod : ∀ (c : Fin d → k) (β : Fin (d + 1) →₀ ℕ),
      evalX0 (β.prod fun s n ↦ (shearFamily k d c s) ^ n) =
        PowerSeries.C (∏ i : Fin d, (c i) ^ (β i.succ)) *
          PowerSeries.X ^ (∑ s : Fin (d + 1), β s) := by
    intro c β
    rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      map_prod, Fin.prod_univ_succ]
    simp only [shearFamily, Fin.cases_zero, Fin.cases_succ, map_pow, hevalX0_X0,
      map_add, map_mul, hevalX0_Xs, hevalX0_C, zero_add]
    have hpow : (∏ x : Fin d, (PowerSeries.C (c x) * PowerSeries.X) ^ β x.succ) =
        PowerSeries.C (∏ x : Fin d, (c x) ^ β x.succ) *
          PowerSeries.X ^ (∑ x : Fin d, β x.succ) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
    rw [hpow, Fin.sum_univ_succ, pow_add]
    ring
  let B_m : Finset (Fin (d + 1) →₀ ℕ) :=
    (Finset.univ : Finset (Fin (d + 1) → Fin (m + 1))).image
      (fun g ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g i : ℕ)))
  let S_m : Finset (Fin (d + 1) →₀ ℕ) := B_m.filter (fun β ↦ ∑ s : Fin (d + 1), β s = m)
  have hmem_Sm : ∀ β : Fin (d + 1) →₀ ℕ,
      β ∈ S_m ↔ ∑ s : Fin (d + 1), β s = m := fun β ↦ by
    simp only [S_m, B_m, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun hsum ↦ ⟨⟨fun i ↦ ⟨β i, Nat.lt_succ_of_le <| by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)⟩, ?_⟩,
      hsum⟩⟩
    ext i; rfl
  let Q : MvPolynomial (Fin d) k :=
    ∑ β ∈ S_m, MvPolynomial.C (coeff β f) * ∏ i : Fin d, (MvPolynomial.X i) ^ (β i.succ)
  have hQ_eval : ∀ c : Fin d → k,
      MvPolynomial.eval c Q =
        constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) := by
    intro c
    have hcons : Finsupp.cons m (0 : Fin d →₀ ℕ) = Finsupp.single 0 m := by
      ext j; cases j using Fin.cases <;> simp
    have h1 : constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) =
        coeff (Finsupp.single 0 m) (subst (shearFamily k d c) f) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv, hcons, shearPS_apply]
    rw [h1, coeff_subst (hasSubst_shearFamily k d c)]
    have hterm : ∀ β : Fin (d + 1) →₀ ℕ,
        coeff β f • coeff (Finsupp.single 0 m) (β.prod fun s n ↦ (shearFamily k d c s) ^ n) =
          if β ∈ S_m then coeff β f * ∏ i : Fin d, (c i) ^ (β i.succ) else 0 := fun β ↦ by
      rw [← hevalX0_coeff m, hprod c β, smul_eq_mul, PowerSeries.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hmem_Sm β).mpr h1.symm) h2
      · exact absurd ((hmem_Sm β).mp h2).symm h1
      · simp
    simp_rw [hterm]
    rw [finsum_eq_sum_of_support_subset (s := S_m) _ (fun β hβ ↦ by
      by_contra hnot
      have h0 : (if β ∈ S_m then coeff β f * ∏ i : Fin d, (c i) ^ (β i.succ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      exact (Function.mem_support.mp hβ) h0)]
    rw [Finset.sum_congr rfl fun β hβ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hβ h]
    simp [Q]
  have hQ0 : Q ≠ 0 := by
    intro h0
    let eα : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ α i.succ)
    have hcoeff_eα : Q.coeff eα = coeff α f := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
      · simp only [MvPolynomial.coeff_C_mul]
        have hprodX : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ α i.succ) =
            MvPolynomial.monomial eα (1 : k) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset eα
            (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          rfl
        simp [hprodX]
      · intro β hβ hβα
        simp only [MvPolynomial.coeff_C_mul]
        let eβ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ β i.succ)
        have hprodX : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ β i.succ) =
            MvPolynomial.monomial eβ (1 : k) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset eβ
            (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          rfl
        rw [hprodX, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hβα
          have hsucc : ∀ i : Fin d, β i.succ = α i.succ := fun i ↦ by
            have := congrArg (fun g : Fin d →₀ ℕ ↦ g i) heq
            simpa [eβ, eα] using this
          have hsumβ := (hmem_Sm β).mp hβ
          have hsumα : ∑ s : Fin (d + 1), α s = m := by
            dsimp [m]
            exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
          rw [Fin.sum_univ_succ] at hsumβ hsumα
          have h0eq : β 0 = α 0 := by
            have hsum_succ : ∑ i : Fin d, β i.succ = ∑ i : Fin d, α i.succ :=
              Finset.sum_congr rfl fun i _ ↦ hsucc i
            omega
          ext j
          cases j using Fin.cases with
          | zero => exact h0eq
          | succ i => exact hsucc i
        · simp
      · intro hnot
        exfalso
        apply hnot
        rw [hmem_Sm]
        dsimp [m]
        exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
    have hzero := congrArg (fun q : MvPolynomial (Fin d) k ↦ q.coeff eα) h0
    simp only [hcoeff_eα, AddMonoidAlgebra.coeff_zero] at hzero
    exact hα hzero
  obtain ⟨c, hc⟩ := exists_mvPolynomial_eval_ne_zero k d Q hQ0
  refine ⟨c, m, ?_⟩
  rw [← hQ_eval c]
  exact hc

end Shear

section IdealAndPower

variable (k : Type*) [Field k]

theorem maximalIdeal_algPowSer_eq_span_X :
    ∀ d : ℕ, maximalIdeal (AlgPowSer k d) = Ideal.span (Set.range (algX k d))
  | 0 => by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i)
    intro f hf
    rw [algPowSer_mem_maximalIdeal_iff] at hf
    have hf0 : f = 0 := Subtype.ext <| MvPowerSeries.ext fun e ↦ by
      have he : e = 0 := Subsingleton.elim e 0
      simpa [he] using hf
    simp [hf0]
  | d + 1 => by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro f hf
      have hf_mem : f ∈ maximalIdeal (AlgPowSer k (d + 1)) := hf
      have hev_mem : algEvZero k d f ∈ maximalIdeal (AlgPowSer k d) := by
        rw [algPowSer_mem_maximalIdeal_iff] at hf_mem ⊢
        have hev_def : ((algEvZero k d f : AlgPowSer k d) : MvPowerSeries (Fin d) k) =
            PowerSeries.constantCoeff (finSuccEquiv k d (f : MvPowerSeries (Fin (d + 1)) k)) :=
          rfl
        rw [hev_def, ← coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv,
          Finsupp.cons_zero_zero, coeff_zero_eq_constantCoeff_apply]
        exact hf_mem
      have hspan_d := maximalIdeal_algPowSer_eq_span_X d
      have hev_span : algEvZero k d f ∈ Ideal.span (Set.range (algX k d)) := hspan_d ▸ hev_mem
      have hshift_span : algShift k d (algEvZero k d f) ∈
          Ideal.span (Set.range (algX k (d + 1))) := by
        have hle : Ideal.map (algShift k d) (Ideal.span (Set.range (algX k d))) ≤
            Ideal.span (Set.range (algX k (d + 1))) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact Ideal.subset_span ⟨i.succ, (algShift_algX k d i).symm⟩
        exact hle (Ideal.mem_map_of_mem _ hev_span)
      let g : AlgPowSer k (d + 1) := f - algShift k d (algEvZero k d f)
      let shiftg := PowerSeries.mk fun p ↦
        PowerSeries.coeff (p + 1) (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k))
      have eqg := PowerSeries.eq_X_mul_shift_add_const
        (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k))
      have hconst0 : PowerSeries.constantCoeff
          (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k)) = 0 := by
        change evZeroPS k d (g : MvPowerSeries (Fin (d + 1)) k) = 0
        simp [g]
      rw [hconst0, map_zero, add_zero] at eqg
      let q_B : MvPowerSeries (Fin (d + 1)) k := (finSuccEquiv k d).symm shiftg
      have hgq : (g : MvPowerSeries (Fin (d + 1)) k) = X 0 * q_B := by
        apply (finSuccEquiv k d).injective
        rw [eqg, map_mul, finSuccEquiv_X_zero, (finSuccEquiv k d).apply_symm_apply]
      let P : (AlgPowSer k (d + 1))[X] :=
        Polynomial.C (algX k (d + 1) 0) * Polynomial.X - Polynomial.C g
      have hP0 : P ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
          Polynomial.coeff_zero] at this
        have hX0 : ((algX k (d + 1) 0 : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
            0 := by
          simpa using congrArg Subtype.val this
        exact mvPowerSeries_X_ne_zero k (d + 1) 0 hX0
      have hq_alg : q_B ∈ AlgPowSer k (d + 1) :=
        mem_algPowSer_of_isAlgebraic_root hP0 (by
          simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
            coe_algX, ← hgq, sub_self])
      have hg_eq : g = algX k (d + 1) 0 * ⟨q_B, hq_alg⟩ := Subtype.ext hgq
      have hg_span : g ∈ Ideal.span (Set.range (algX k (d + 1))) := by
        rw [hg_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
      have hf_eq : f = algShift k d (algEvZero k d f) + g := by simp [g]
      rw [hf_eq]
      exact Ideal.add_mem _ hshift_span hg_span
    · rintro _ ⟨i, rfl⟩
      change algX k (d + 1) i ∈ maximalIdeal (AlgPowSer k (d + 1))
      rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_algPowSer_iff, not_not]
      simp [algConst]

private lemma sup_ideal_pow_succ {R : Type*} [CommRing R] (L J : Ideal R) (M : ℕ) :
    (L ⊔ J) ^ (M + 1) = L * (L ⊔ J) ^ M ⊔ J ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    refine le_antisymm ?_ ?_
    · calc (L ⊔ J) ^ (m + 1 + 1) = (L ⊔ J) * (L ⊔ J) ^ (m + 1) := pow_succ' _ _
        _ = (L ⊔ J) * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) := by rw [ih]
        _ = L * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) ⊔
              J * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) := Ideal.sup_mul _ _ _
        _ = L * (L ⊔ J) ^ (m + 1) ⊔
              (J * (L * (L ⊔ J) ^ m) ⊔ J * J ^ (m + 1)) := by
            conv_lhs => lhs; rw [← ih]
            conv_lhs => rhs; rw [Ideal.mul_sup]
        _ ≤ L * (L ⊔ J) ^ (m + 1) ⊔ J ^ (m + 1 + 1) := by
            refine sup_le le_sup_left (sup_le (le_sup_of_le_left ?_) ?_)
            · calc J * (L * (L ⊔ J) ^ m) = L * (J * (L ⊔ J) ^ m) := by ring
                _ ≤ L * ((L ⊔ J) * (L ⊔ J) ^ m) :=
                    Ideal.mul_mono_right (Ideal.mul_mono_left le_sup_right)
                _ = L * (L ⊔ J) ^ (m + 1) := by rw [← pow_succ']
            · rw [← pow_succ']
              exact le_sup_right
    · refine sup_le ?_ ?_
      · exact (Ideal.mul_mono_left le_sup_left).trans_eq (pow_succ' _ _).symm
      · exact Ideal.pow_right_mono le_sup_right _

theorem mem_maximalIdeal_pow_iff_mvPowerSeries :
    ∀ (d M : ℕ) (f : AlgPowSer k d),
      f ∈ maximalIdeal (AlgPowSer k d) ^ M ↔
        (f : MvPowerSeries (Fin d) k) ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ M
  | d, 0, f => by simp
  | 0, M + 1, f => by
    constructor
    · intro hf
      have hle : Ideal.map (AlgPowSer k 0).val.toRingHom (maximalIdeal (AlgPowSer k 0)) ≤
          maximalIdeal (MvPowerSeries (Fin 0) k) := by
        rw [maximalIdeal_algPowSer_eq_span_X k 0, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, _⟩, _⟩
        exact Fin.elim0 i
      have hpow := Ideal.pow_right_mono hle (M + 1)
      rw [← Ideal.map_pow] at hpow
      exact hpow (Ideal.mem_map_of_mem _ hf)
    · intro hf
      have hf_max : (f : MvPowerSeries (Fin 0) k) ∈ maximalIdeal (MvPowerSeries (Fin 0) k) :=
        Ideal.pow_le_self (Nat.succ_ne_zero M) hf
      rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot, Ideal.mem_bot]
        at hf_max
      have hf0 : f = 0 := Subtype.ext <| MvPowerSeries.ext fun e ↦ by
        have he : e = 0 := Subsingleton.elim e 0
        simpa [he] using hf_max
      simp [hf0]
  | d + 1, M + 1, f => by
    let B := MvPowerSeries (Fin (d + 1)) k
    let Bd := MvPowerSeries (Fin d) k
    constructor
    · intro hf
      have hle : Ideal.map (AlgPowSer k (d + 1)).val.toRingHom
          (maximalIdeal (AlgPowSer k (d + 1))) ≤ maximalIdeal B := by
        rw [maximalIdeal_algPowSer_eq_span_X k (d + 1), Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        change (X i : B) ∈ maximalIdeal B
        exact MvPowerSeries.X_mem_maximalIdeal k i
      have hpow := Ideal.pow_right_mono hle (M + 1)
      rw [← Ideal.map_pow] at hpow
      exact hpow (Ideal.mem_map_of_mem _ hf)
    · intro hf
      let L : Ideal B := Ideal.span {(X 0 : B)}
      let J : Ideal B := Ideal.map (shiftPS k d) (maximalIdeal Bd)
      have hmaxB : maximalIdeal B = L ⊔ J := by
        rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin (d + 1))]
        refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_le.mpr ?_) ?_)
        · rintro _ ⟨j, rfl⟩
          cases j using Fin.cases with
          | zero => exact Ideal.mem_sup_left (Ideal.subset_span rfl)
          | succ i =>
            rw [← shiftPS_X k d i]
            exact Ideal.mem_sup_right (Ideal.mem_map_of_mem (shiftPS k d)
              (MvPowerSeries.X_mem_maximalIdeal k i))
        · rintro _ rfl
          exact Ideal.subset_span ⟨0, rfl⟩
        · change Ideal.map (shiftPS k d) (maximalIdeal Bd) ≤
            Ideal.span (Set.range (X : Fin (d + 1) → B))
          rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d), Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [shiftPS_X]
          exact Ideal.subset_span ⟨i.succ, rfl⟩
      have hpow_B : (f : B) ∈ L * (maximalIdeal B) ^ M ⊔ J ^ (M + 1) := by
        rw [hmaxB, ← sup_ideal_pow_succ L J M, ← hmaxB]
        exact hf
      rw [Submodule.mem_sup] at hpow_B
      obtain ⟨lx, hlx, hj, hhj, hsum⟩ := hpow_B
      have hev_lx : evZeroPS k d lx = 0 := by
        have hle : Ideal.map (evZeroPS k d) L = ⊥ := by
          rw [Ideal.map_span, Ideal.span_eq_bot]
          rintro _ ⟨_, rfl, rfl⟩
          exact evZeroPS_X_zero k d
        have hmul_le : L * (maximalIdeal B) ^ M ≤ L := Ideal.mul_le_left
        have hmem_L : evZeroPS k d lx ∈ Ideal.map (evZeroPS k d) L :=
          Ideal.mem_map_of_mem _ (hmul_le hlx)
        rw [hle, Ideal.mem_bot] at hmem_L
        exact hmem_L
      have hev_hj : evZeroPS k d hj ∈ maximalIdeal Bd ^ (M + 1) := by
        have hle : Ideal.map (evZeroPS k d) J ≤ maximalIdeal Bd := by
          rw [Ideal.map_map]
          have hcomp : (evZeroPS k d).comp (shiftPS k d) = RingHom.id Bd := by
            ext1 x; exact evZeroPS_shiftPS k d x
          simp [hcomp]
        have hpow := Ideal.pow_right_mono hle (M + 1)
        rw [← Ideal.map_pow] at hpow
        exact hpow (Ideal.mem_map_of_mem _ hhj)
      have hev_f : evZeroPS k d (f : B) ∈ maximalIdeal Bd ^ (M + 1) := by
        rw [← hsum, map_add, hev_lx, zero_add]
        exact hev_hj
      have hev_alg : algEvZero k d f ∈ maximalIdeal (AlgPowSer k d) ^ (M + 1) :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries d (M + 1) (algEvZero k d f)).mpr hev_f
      have hshift_alg : algShift k d (algEvZero k d f) ∈
          maximalIdeal (AlgPowSer k (d + 1)) ^ (M + 1) := by
        have hle : Ideal.map (algShift k d) (maximalIdeal (AlgPowSer k d)) ≤
            maximalIdeal (AlgPowSer k (d + 1)) := by
          rw [maximalIdeal_algPowSer_eq_span_X k d, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [algShift_algX, maximalIdeal_algPowSer_eq_span_X k (d + 1)]
          exact Ideal.subset_span ⟨i.succ, rfl⟩
        have hpow := Ideal.pow_right_mono hle (M + 1)
        rw [← Ideal.map_pow] at hpow
        exact hpow (Ideal.mem_map_of_mem _ hev_alg)
      have hsub_hj : hj - shiftPS k d (evZeroPS k d hj) ∈ L * (maximalIdeal B) ^ M := by
        rw [← Ideal.map_pow] at hhj
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hhj
        · rintro _ ⟨j, hj_mem, rfl⟩
          rw [evZeroPS_shiftPS, sub_self]
          exact Ideal.zero_mem _
        · rw [map_zero, map_zero, sub_zero]
          exact Ideal.zero_mem _
        · intro a b _ _ ha hb
          rw [map_add, map_add, add_sub_add_comm]
          exact Ideal.add_mem _ ha hb
        · intro b y hy_mem hy
          simp only [smul_eq_mul]
          have hdecomp : b * y - shiftPS k d (evZeroPS k d (b * y)) =
              (b - shiftPS k d (evZeroPS k d b)) * y +
                shiftPS k d (evZeroPS k d b) * (y - shiftPS k d (evZeroPS k d y)) := by
            rw [map_mul, map_mul]; ring
          rw [hdecomp]
          refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hy)
          have hker : evZeroPS k d (b - shiftPS k d (evZeroPS k d b)) = 0 := by simp
          have hconst0 : PowerSeries.constantCoeff
              (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b))) = 0 := hker
          have eqb := PowerSeries.eq_X_mul_shift_add_const
            (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b)))
          rw [hconst0, map_zero, add_zero] at eqb
          have hb_X : b - shiftPS k d (evZeroPS k d b) ∈ L := by
            refine Ideal.mem_span_singleton.mpr ⟨(finSuccEquiv k d).symm
              (PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1)
                (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b)))), ?_⟩
            apply (finSuccEquiv k d).injective
            conv_lhs => rw [eqb]
            rw [map_mul, finSuccEquiv_X_zero, (finSuccEquiv k d).apply_symm_apply]
          have hy_pow : y ∈ (maximalIdeal B) ^ M := by
            have hle : J ^ (M + 1) ≤ (maximalIdeal B) ^ M :=
              (Ideal.pow_right_mono (by rw [hmaxB]; exact le_sup_right) (M + 1)).trans
                (Ideal.pow_le_pow_right (Nat.le_succ M))
            rw [← Ideal.map_pow] at hle
            exact hle hy_mem
          exact Ideal.mul_mem_mul hb_X hy_pow
      let g : AlgPowSer k (d + 1) := f - algShift k d (algEvZero k d f)
      have hg_in_LM : (g : B) ∈ L * (maximalIdeal B) ^ M := by
        have heq : (g : B) = lx + (hj - shiftPS k d (evZeroPS k d hj)) := by
          have hgval : (g : B) = (f : B) - shiftPS k d (evZeroPS k d (f : B)) := rfl
          rw [hgval, ← hsum, map_add, hev_lx, zero_add]
          ring
        rw [heq]
        exact Ideal.add_mem _ hlx hsub_hj
      have hLM_mul : ∀ z ∈ L * (maximalIdeal B) ^ M,
          ∃ q₀ ∈ (maximalIdeal B) ^ M, z = X 0 * q₀ := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
          exact ⟨r * b, Ideal.mul_mem_left _ r hb, by ring⟩
        · rintro x y ⟨qx, hqx, rfl⟩ ⟨qy, hqy, rfl⟩
          exact ⟨qx + qy, Ideal.add_mem _ hqx hqy, by ring⟩
      obtain ⟨q₀, hq₀_mem, hgq₀⟩ := hLM_mul (g : B) hg_in_LM
      let P : (AlgPowSer k (d + 1))[X] :=
        Polynomial.C (algX k (d + 1) 0) * Polynomial.X - Polynomial.C g
      have hP0 : P ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
          Polynomial.coeff_zero] at this
        have hX0 : ((algX k (d + 1) 0 : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
            0 := by
          simpa using congrArg Subtype.val this
        exact mvPowerSeries_X_ne_zero k (d + 1) 0 hX0
      have hq₀_alg : q₀ ∈ AlgPowSer k (d + 1) :=
        mem_algPowSer_of_isAlgebraic_root hP0 (by
          simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
            coe_algX, ← hgq₀, sub_self])
      have hq₀_alg_mem : ⟨q₀, hq₀_alg⟩ ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ M :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries (d + 1) M ⟨q₀, hq₀_alg⟩).mpr hq₀_mem
      have hg_alg_mem : g ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ (M + 1) := by
        have hg_eq : g = algX k (d + 1) 0 * ⟨q₀, hq₀_alg⟩ := Subtype.ext hgq₀
        have hX0_mem : algX k (d + 1) 0 ∈ maximalIdeal (AlgPowSer k (d + 1)) := by
          rw [maximalIdeal_algPowSer_eq_span_X k (d + 1)]
          exact Ideal.subset_span ⟨0, rfl⟩
        rw [hg_eq, pow_succ']
        exact Ideal.mul_mem_mul hX0_mem hq₀_alg_mem
      have hf_eq : f = algShift k d (algEvZero k d f) + g := by simp [g]
      rw [hf_eq]
      exact Ideal.add_mem _ hshift_alg hg_alg_mem

end IdealAndPower

end BigCohenMacaulay
