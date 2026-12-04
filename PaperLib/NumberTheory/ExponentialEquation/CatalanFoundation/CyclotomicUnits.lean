module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.FieldTheory.Galois.Abelian.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.Units.Dirichlet

/-!
# Maximal Real Cyclotomic Subfield Units and Power Quotients

Field invariants, unit group decomposition $E_K = \mu_p \cdot E_{K^+}$, and $M$-th power
unit-quotient cardinalities stated directly on Mathlib's canonical maximal real subfield
`NumberField.maximalRealSubfield (CyclotomicField p ℚ)` and Mathlib's `powMonoidHom`, proved
unconditionally from `Mathlib` and `TauCeti` under standard Lean axioms.

## Main declarations

- `CatalanFoundation.isAbelianGalois_maximalRealSubfield_cyclotomic`
- `CatalanFoundation.finrank_maximalRealSubfield_cyclotomic`
- `CatalanFoundation.rank_units_maximalRealSubfield_cyclotomic`
- `CatalanFoundation.torsionOrder_maximalRealSubfield_cyclotomic`
- `CatalanFoundation.units_cyclotomic_eq_mul_maximalReal`
- `CatalanFoundation.card_units_modPow_maximalReal`
- `CatalanFoundation.maximalRealSubfield_cyclotomic_five_invariants`
-/

public section

namespace CatalanFoundation

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.Units
open UniqueFactorizationMonoid IsCyclotomicExtension.Rat
open scoped ComplexConjugate nonZeroDivisors NumberField Pointwise

/-! ### 1. Field, Rank, Torsion, and Unit Factorization on `NumberField.maximalRealSubfield` -/

section MaximalRealBasics

private noncomputable abbrev conjGal (p : ℕ) [Fact p.Prime] : Gal(CyclotomicField p ℚ / ℚ) :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  (galEquivZMod p (CyclotomicField p ℚ)).symm (-1)

private noncomputable abbrev fixedRealField (p : ℕ) [Fact p.Prime] :
    IntermediateField ℚ (CyclotomicField p ℚ) :=
  IntermediateField.fixedField (Subgroup.zpowers (conjGal p))

private lemma toSubfield_fixedRealField_eq {p : ℕ} [Fact p.Prime] :
    (fixedRealField p).toSubfield = maximalRealSubfield (CyclotomicField p ℚ) := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one
    p (CyclotomicField p ℚ)

private noncomputable def fixedRealEquivMaximalReal (p : ℕ) [Fact p.Prime] :
    fixedRealField p ≃ₐ[ℚ] maximalRealSubfield (CyclotomicField p ℚ) :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.subfieldCongr (toSubfield_fixedRealField_eq (p := p)))
    fun q ↦ Subtype.ext (by
      change ((algebraMap ℚ (fixedRealField p) q : fixedRealField p) : CyclotomicField p ℚ) =
        ((algebraMap ℚ (maximalRealSubfield (CyclotomicField p ℚ)) q :
          maximalRealSubfield (CyclotomicField p ℚ)) : CyclotomicField p ℚ)
      simp)

variable {p : ℕ} [hp : Fact p.Prime]

private lemma orderOf_conjGal (hp3 : 3 ≤ p) : orderOf (conjGal p) = 2 := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hord : orderOf (conjGal p) = orderOf (-1 : (ZMod p)ˣ) := by
    rw [conjGal, MulEquiv.orderOf_eq]
  rw [hord]
  have hsq : (-1 : (ZMod p)ˣ) ^ 2 = 1 := by simp
  have hne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have hval := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at hval
    have h2 : (2 : ZMod p) = 0 := by linear_combination -hval
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  exact orderOf_eq_prime hsq hne

/-- The maximal real subfield `NumberField.maximalRealSubfield (CyclotomicField p ℚ)` is an
abelian Galois extension of $\mathbb{Q}$. -/
theorem isAbelianGalois_maximalRealSubfield_cyclotomic :
    IsAbelianGalois ℚ (maximalRealSubfield (CyclotomicField p ℚ)) := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  have hF : IsAbelianGalois ℚ (fixedRealField p) :=
    IsAbelianGalois.tower_bot ℚ (fixedRealField p) K
  let e := fixedRealEquivMaximalReal p
  have : IsGalois ℚ (fixedRealField p) := hF.toIsGalois
  have : Normal ℚ (maximalRealSubfield K) := Normal.of_algEquiv e
  refine { toIsGalois := {}, is_comm := ⟨fun σ τ ↦ ?_⟩ }
  let φ := AlgEquiv.autCongr e
  apply φ.symm.injective
  rw [map_mul, map_mul]
  exact hF.is_comm.1 (φ.symm σ) (φ.symm τ)

/-- For an odd prime $p \ge 3$, $[\mathbb{Q}(\zeta_p)^+ : \mathbb{Q}] = (p - 1) / 2$. -/
theorem finrank_maximalRealSubfield_cyclotomic (hp3 : 3 ≤ p) :
    Module.finrank ℚ (maximalRealSubfield (CyclotomicField p ℚ)) = (p - 1) / 2 := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have hover : Module.finrank (fixedRealField p) K = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_conjGal hp3]
  have hmul := Module.finrank_mul_finrank ℚ (fixedRealField p) K
  have hK : Module.finrank ℚ K = p - 1 := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
      Nat.totient_prime hp.out]
  rw [hover, hK] at hmul
  rw [← (fixedRealEquivMaximalReal p).toLinearEquiv.finrank_eq]
  omega

/-- For an odd prime $p \ge 3$, the Dirichlet unit rank of $\mathbb{Q}(\zeta_p)^+$ is
$(p - 3) / 2$. -/
theorem rank_units_maximalRealSubfield_cyclotomic (hp3 : 3 ≤ p) :
    NumberField.Units.rank (maximalRealSubfield (CyclotomicField p ℚ)) = (p - 3) / 2 := by
  have htot :
      Fintype.card (InfinitePlace (maximalRealSubfield (CyclotomicField p ℚ))) = (p - 1) / 2 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank,
      finrank_maximalRealSubfield_cyclotomic hp3]
  rw [NumberField.Units.rank, htot]
  rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩
  omega

private lemma torsion_eq_one_or_neg_one_of_isTotallyReal {L : Type*} [Field L] [NumberField L]
    [IsTotallyReal L] (u : NumberField.Units.torsion L) :
    (u : (𝓞 L)ˣ) = 1 ∨ (u : (𝓞 L)ˣ) = -1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion u.1).mp u.2)
  let φ : L →+* ℂ := Classical.arbitrary (L →+* ℂ)
  set z : ℂ := φ ((u.1 : 𝓞 L) : L)
  have hz_real : star z = z := by
    have h := RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal φ) ((u.1 : 𝓞 L) : L)
    simpa [z, Complex.star_def] using h
  have hz_pow : z ^ n = 1 := by
    have h := congrArg (fun x : (𝓞 L)ˣ ↦ φ ((x : 𝓞 L) : L)) hpow
    simpa [z, map_pow] using h
  have hz_norm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz_pow hn.ne'
  have hz_im : z.im = 0 := Complex.conj_eq_iff_im.mp hz_real
  have hz_sq : z ^ 2 = 1 := by
    have hre : |z.re| = 1 := by
      have h1 : ‖z‖ = |z.re| := by
        rw [Complex.norm_def, Complex.normSq_apply, hz_im, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs]
      linarith
    have hre2 : z.re * z.re = 1 := by
      have : z.re ^ 2 = 1 := by rw [← sq_abs, hre, one_pow]
      simpa [sq] using this
    apply Complex.ext
    · simp [sq, hz_im, hre2]
    · simp [sq, hz_im]
  have hu2 : (u.1 : (𝓞 L)ˣ) ^ 2 = 1 := by
    apply Units.ext
    apply NumberField.RingOfIntegers.coe_injective
    apply φ.injective
    simpa [z, map_pow] using hz_sq
  have hmul : ((u.1 : 𝓞 L) - 1) * ((u.1 : 𝓞 L) + 1) = 0 := by
    have h0 : ((u.1 : 𝓞 L) : 𝓞 L) ^ 2 = 1 := congrArg Units.val hu2
    calc ((u.1 : 𝓞 L) - 1) * ((u.1 : 𝓞 L) + 1) = (u.1 : 𝓞 L) ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h0
  rcases mul_eq_zero.mp hmul with h1 | h2
  · left; exact Units.ext (sub_eq_zero.mp h1)
  · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2)

omit hp in
/-- The roots of unity in `NumberField.maximalRealSubfield (CyclotomicField p ℚ)` have order $2$
($\{\pm 1\}$). -/
theorem torsionOrder_maximalRealSubfield_cyclotomic :
    NumberField.Units.torsionOrder (maximalRealSubfield (CyclotomicField p ℚ)) = 2 := by
  let Kp := maximalRealSubfield (CyclotomicField p ℚ)
  classical
  have _ : Fintype (NumberField.Units.torsion Kp) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  have hneg_mem : (-1 : (𝓞 Kp)ˣ) ∈ NumberField.Units.torsion Kp :=
    (CommGroup.mem_torsion (-1 : (𝓞 Kp)ˣ)).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩)
  refine Finset.card_eq_two.mpr ⟨1, ⟨-1, hneg_mem⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun x : NumberField.Units.torsion Kp ↦ ((x : (𝓞 Kp)ˣ) : 𝓞 Kp)) h
    have h2 : (1 : 𝓞 Kp) = -1 := h1
    have h3 : (2 : 𝓞 Kp) = 0 := by linear_combination h2
    exact (by norm_num : (2 : 𝓞 Kp) ≠ 0) h3
  · ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases torsion_eq_one_or_neg_one_of_isTotallyReal u with hu | hu
    · left; exact Subtype.ext hu
    · right; exact Subtype.ext hu

/-- **Unit group factorization $E_K = \mu_p \cdot E_{K^+}$**: for an odd prime $p \ge 3$, every
unit of $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$ is the product of a power of $\zeta_p$ and a unit of
$\mathcal{O}_{\mathbb{Q}(\zeta_p)^+}$. -/
theorem units_cyclotomic_eq_mul_maximalReal (hp3 : 3 ≤ p) (u : (𝓞 (CyclotomicField p ℚ))ˣ) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    ∃ (a : ℕ) (w : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ),
      (u : 𝓞 (CyclotomicField p ℚ)) =
        (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger ^ a *
          NumberField.RingOfIntegers.mapRingHom
            (maximalRealSubfield (CyclotomicField p ℚ)).subtype
            (w : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  set τ : Gal(K/ℚ) := conjGal p
  set hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  set ζ : 𝓞 K := hζ.toInteger
  let τO : 𝓞 K ≃+* 𝓞 K := MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) τ
  let u' : (𝓞 K)ˣ := Units.map τO.toRingHom.toMonoidHom u
  set v : (𝓞 K)ˣ := u * u'⁻¹
  have hv_tors : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.mem_torsion]
    intro w
    let φ := w.embedding
    rw [← NumberField.InfinitePlace.norm_embedding_eq w]
    change ‖φ ((v : 𝓞 K) : K)‖ = 1
    have hval : ((v : 𝓞 K) : K) = ((u : 𝓞 K) : K) * (τ ((u : 𝓞 K) : K))⁻¹ := by
      have hmul : ((v : 𝓞 K) : K) * τ ((u : 𝓞 K) : K) = ((u : 𝓞 K) : K) := by
        have h1 : (v : 𝓞 K) * τO (u : 𝓞 K) = (u : 𝓞 K) := by
          change ((u * u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
        have h2 := congrArg (algebraMap (𝓞 K) K) h1
        rw [map_mul] at h2
        exact h2
      have hne : τ ((u : 𝓞 K) : K) ≠ 0 := by
        have hu0 : ((u : 𝓞 K) : K) ≠ 0 :=
          NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
        exact (map_ne_zero_iff τ τ.injective).mpr hu0
      exact (eq_mul_inv_iff_mul_eq₀ hne).mpr hmul
    rw [hval, map_mul, map_inv₀]
    have hconj : φ (τ ((u : 𝓞 K) : K)) = starRingEnd ℂ (φ ((u : 𝓞 K) : K)) :=
      TauCeti.IsCyclotomicExtension.Rat.complexEmbedding_galEquivZMod_symm_neg_one_apply p φ _
    rw [hconj, norm_mul, norm_inv, Complex.norm_conj]
    have hne : ‖φ ((u : 𝓞 K) : K)‖ ≠ 0 := norm_ne_zero_iff.mpr
      ((map_ne_zero_iff φ φ.injective).mpr
        (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero))
    exact mul_inv_cancel₀ hne
  set P : Ideal (𝓞 K) := Ideal.span {ζ - 1}
  have hPprime : Prime (ζ - 1) := hζ.zeta_sub_one_prime'
  have hP_isPrime : P.IsPrime := (Ideal.span_singleton_prime hPprime.ne_zero).mpr hPprime
  have hP_isMax : P.IsMaximal :=
    hP_isPrime.isMaximal (mt Ideal.span_singleton_eq_bot.mp hPprime.ne_zero)
  have hval_neg_one : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
    rw [Units.val_neg, Units.val_one]
    have hlt : (-1 : ZMod p).val < p := ZMod.val_lt _
    have hne : (-1 : ZMod p).val ≠ 0 := fun h0 ↦
      (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) ((ZMod.val_eq_zero _).mp h0)
    have h1 : (1 : ZMod p).val = 1 := by
      have : Fact (1 < p) := ⟨by omega⟩
      exact ZMod.val_one p
    have hadd : ((-1 : ZMod p).val + 1) % p = 0 := by
      rw [← h1, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    omega
  have hτ_mod : ∀ x : 𝓞 K, τO x - x ∈ P := by
    intro x
    have hmem : x ∈ Algebra.adjoin ℤ ({ζ} : Set (𝓞 K)) := by
      have htop := hζ.integralPowerBasis.adjoin_gen_eq_top
      rw [hζ.integralPowerBasis_gen] at htop
      rw [htop]
      trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ rfl
      have hτζ : τO ζ = ζ ^ (p - 1) := by
        have h1 := galEquivZMod_smul_of_pow_eq p K τ hζ.toInteger_isPrimitiveRoot.pow_eq_one
        have hgal : galEquivZMod p K τ = -1 := MulEquiv.apply_symm_apply _ _
        change τO ζ = ζ ^ ((galEquivZMod p K τ : ZMod p).val) at h1
        rw [h1, hgal, hval_neg_one]
      rw [hτζ]
      have hsub : ζ ^ (p - 1) - ζ = (ζ - 1) * (∑ i ∈ Finset.range (p - 1), ζ ^ i - 1) := by
        have hgeom : (ζ - 1) * ∑ i ∈ Finset.range (p - 1), ζ ^ i = ζ ^ (p - 1) - 1 := by
          rw [mul_comm]; exact geom_sum_mul ζ (p - 1)
        linear_combination -hgeom
      rw [hsub]
      exact Ideal.mul_mem_right _ P (Ideal.subset_span (Set.mem_singleton _))
    · intro r
      rw [eq_intCast, map_intCast, sub_self]
      exact P.zero_mem
    · intro a b _ _ ha hb
      rw [map_add, show τO a + τO b - (a + b) = (τO a - a) + (τO b - b) by ring]
      exact P.add_mem ha hb
    · intro a b _ _ ha hb
      rw [map_mul, show τO a * τO b - a * b = (τO a - a) * τO b + a * (τO b - b) by ring]
      exact P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_left _ hb)
  have hv_mod : (v : 𝓞 K) - 1 ∈ P := by
    have hmul : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) = (u : 𝓞 K) - τO (u : 𝓞 K) := by
      have hv' : (v : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K) := by
        change ((u * u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K)
        rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
      have hu' : (u' : 𝓞 K) = τO (u : 𝓞 K) := rfl
      linear_combination hv' - hu'
    have hmem : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) ∈ P := by
      rw [hmul, ← neg_sub]
      exact P.neg_mem (hτ_mod (u : 𝓞 K))
    have hmem' : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) * ((u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ P :=
      P.mul_mem_right _ hmem
    rwa [mul_assoc, Units.mul_inv, mul_one] at hmem'
  have hv_fin : IsOfFinOrder v := (CommGroup.mem_torsion v).mp hv_tors
  set m := orderOf v
  have hm_pos : 0 < m := orderOf_pos_iff.mpr hv_fin
  have hm_pow : v ^ m = 1 := pow_orderOf_eq_one v
  set e := m.factorization p
  set d := m / p ^ e
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ e * d = m := Nat.mul_div_cancel' hpe_dvd
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, mul_zero] at hm_eq
    omega
  have hp_ndvd_d : ¬ p ∣ d := by
    intro hdvd
    have hpe1 : p ^ (e + 1) ∣ m := by
      rw [← hm_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ e) hdvd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp.out hm_pos.ne').mp hpe1
    omega
  have hd_eq_one : d = 1 := by
    by_contra hd_ne
    set w : (𝓞 K)ˣ := v ^ (p ^ e)
    have hw_ne : (w : 𝓞 K) ≠ 1 := by
      intro h1
      have hw1 : w = 1 := Units.ext h1
      have hdvd : m ∣ p ^ e := orderOf_dvd_of_pow_eq_one hw1
      have hle : m ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.out.pos e) hdvd
      have hlt : p ^ e < p ^ e * d := lt_mul_of_one_lt_right (pow_pos hp.out.pos e) (by omega)
      omega
    have hw_pow : (w : 𝓞 K) ^ d = 1 := by
      have : w ^ d = 1 := by rw [← pow_mul, hm_eq, hm_pow]
      exact congrArg Units.val this
    have hsum0 : ∑ i ∈ Finset.range d, (w : 𝓞 K) ^ i = 0 := by
      have hgeom : ((w : 𝓞 K) - 1) * ∑ i ∈ Finset.range d, (w : 𝓞 K) ^ i = 0 := by
        rw [mul_comm, geom_sum_mul, hw_pow, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)
    have hw_mod : (w : 𝓞 K) - 1 ∈ P := by
      have hv_q : Ideal.Quotient.mk P (v : 𝓞 K) = 1 := by
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hv_mod
      have hw_q : Ideal.Quotient.mk P (w : 𝓞 K) = 1 := by
        change Ideal.Quotient.mk P ((v : 𝓞 K) ^ (p ^ e)) = 1
        rw [map_pow, hv_q, one_pow]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hw_q, map_one, sub_self]
    have hd_mem : (d : 𝓞 K) ∈ P := by
      have hq : Ideal.Quotient.mk P (d : 𝓞 K) = 0 := by
        have hw_q : Ideal.Quotient.mk P (w : 𝓞 K) = 1 := by
          rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P), ← map_sub,
            Ideal.Quotient.eq_zero_iff_mem]
          exact hw_mod
        have h0 := congrArg (Ideal.Quotient.mk P) hsum0
        rw [map_sum, map_zero] at h0
        simp_rw [map_pow, hw_q, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one] at h0
        simpa using h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
    have hp_mem : (p : 𝓞 K) ∈ P := by
      obtain ⟨u0, hu0⟩ := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ
      have hpow_mem : (ζ - 1) ^ (p - 1) ∈ P :=
        P.pow_mem_of_mem (Ideal.subset_span (Set.mem_singleton _)) (p - 1) (by omega)
      have hmul_mem : (ζ - 1) ^ (p - 1) * (u0 : 𝓞 K) ∈ P := P.mul_mem_right _ hpow_mem
      rwa [hu0] at hmul_mem
    have hcop : IsCoprime (p : ℤ) (d : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hp_ndvd_d)
    obtain ⟨r, s, hrs⟩ := hcop
    have h1_mem : (1 : 𝓞 K) ∈ P := by
      have hcast := congrArg (Int.cast (R := 𝓞 K)) hrs
      push_cast at hcast
      rw [← hcast]
      exact P.add_mem (P.mul_mem_left _ hp_mem) (P.mul_mem_left _ hd_mem)
    exact hP_isMax.ne_top ((Ideal.eq_top_iff_one P).mpr h1_mem)
  have he_le : e ≤ 1 := by
    by_contra he2
    push Not at he2
    set z : K := (((v ^ (p ^ (e - 2)) : (𝓞 K)ˣ) : 𝓞 K) : K)
    have hz_ord : orderOf (v ^ (p ^ (e - 2))) = p ^ 2 := by
      rw [orderOf_pow' v (pow_ne_zero _ hp.out.ne_zero),
        show orderOf v = p ^ e by change m = p ^ e; rw [← hm_eq, hd_eq_one, mul_one]]
      have hle : e - 2 ≤ e := by omega
      rw [Nat.gcd_eq_right (Nat.pow_dvd_pow p hle), Nat.pow_div hle hp.out.pos,
        show e - (e - 2) = 2 by omega]
    have hz_prim : IsPrimitiveRoot z (p ^ 2) := by
      rw [IsPrimitiveRoot.iff_orderOf]
      have hord_eq : orderOf z = orderOf (v ^ (p ^ (e - 2))) := by
        rw [orderOf_eq_orderOf_iff]
        intro n
        constructor <;> intro h
        · exact Units.ext (NumberField.RingOfIntegers.coe_injective (by simpa [z] using h))
        · simpa [z, map_pow] using congrArg (fun x : (𝓞 K)ˣ ↦ ((x : 𝓞 K) : K)) h
      rw [hord_eq, hz_ord]
    have hmin : minpoly ℚ z = Polynomial.cyclotomic (p ^ 2) ℚ :=
      (hz_prim.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.out.pos 2))).symm
    have hdeg_le : (minpoly ℚ z).natDegree ≤ Module.finrank ℚ K := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) z)
      have h2 := Submodule.finrank_le (IntermediateField.adjoin ℚ {z}).toSubmodule
      rw [← h1]
      exact h2
    have hdeg_eq : (minpoly ℚ z).natDegree = p * (p - 1) := by
      rw [hmin, Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp.out (by decide),
        pow_one, mul_comm]
    have hK_rank : Module.finrank ℚ K = p - 1 := by
      rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
        Nat.totient_prime hp.out]
    have hgt : p - 1 < p * (p - 1) := lt_mul_of_one_lt_left (by omega) hp.out.one_lt
    omega
  have hv_pow_p : ((v : 𝓞 K) : K) ^ p = 1 := by
    have hm_dvd : m ∣ p := by
      rw [← hm_eq, hd_eq_one, mul_one]
      match e, he_le with
      | 0, _ => simp
      | 1, _ => simp
    obtain ⟨t, ht⟩ := hm_dvd
    have h1 : v ^ p = 1 := by
      calc v ^ p = v ^ (m * t) := congrArg (v ^ ·) ht
        _ = (v ^ m) ^ t := pow_mul v m t
        _ = 1 := by rw [hm_pow, one_pow]
    simpa [map_pow] using congrArg (fun x : (𝓞 K)ˣ ↦ ((x : 𝓞 K) : K)) h1
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hv_pow_p
  set b : ℕ := ((p + 1) / 2) * k
  have h2b_eq : 2 * b = p * k + k := by
    rcases hp.out.odd_of_ne_two (by omega) with ⟨t, ht⟩
    have hhalf : 2 * ((p + 1) / 2) = p + 1 := by omega
    calc 2 * b = (2 * ((p + 1) / 2)) * k := by ring
      _ = (p + 1) * k := by rw [hhalf]
      _ = p * k + k := by ring
  have hζ_ne0 : IsCyclotomicExtension.zeta p ℚ K ≠ 0 := hζ.ne_zero hp.out.ne_zero
  have hζ_unit : IsUnit ζ := by
    have hpow : ζ ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
    exact isUnit_iff_exists_inv.mpr
      ⟨ζ ^ (p - 1), by rw [← pow_succ', Nat.sub_add_cancel hp.out.pos, hpow]⟩
  set ζu : (𝓞 K)ˣ := hζ_unit.unit
  set wK : (𝓞 K)ˣ := ζu⁻¹ ^ b * u
  have hτ_wK : τ ((wK : 𝓞 K) : K) = ((wK : 𝓞 K) : K) := by
    have hζ_coe : (ζ : K) = IsCyclotomicExtension.zeta p ℚ K := rfl
    have hζ_inv : ((ζu⁻¹ : (𝓞 K)ˣ) : K) = (IsCyclotomicExtension.zeta p ℚ K)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have h1 : ((ζu⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ζ = 1 := Units.inv_mul ζu
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      rw [map_mul, map_one] at h2
      simpa only [hζ_coe] using h2
    have hτ_ζ : τ (IsCyclotomicExtension.zeta p ℚ K) =
        (IsCyclotomicExtension.zeta p ℚ K)⁻¹ := by
      have h1 := galEquivZMod_apply_of_pow_eq p K τ hζ.pow_eq_one
      rw [show galEquivZMod p K τ = -1 from MulEquiv.apply_symm_apply _ _, hval_neg_one] at h1
      rw [h1]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hζ.pow_eq_one]
    have hτ_u : τ ((u : 𝓞 K) : K) =
        (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k * ((u : 𝓞 K) : K) := by
      have hmul : ((v : 𝓞 K) : K) * τ ((u : 𝓞 K) : K) = ((u : 𝓞 K) : K) := by
        have h1 : (v : 𝓞 K) * τO (u : 𝓞 K) = (u : 𝓞 K) := by
          change ((u * u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
        have h2 := congrArg (algebraMap (𝓞 K) K) h1
        rw [map_mul] at h2
        exact h2
      rw [← hk] at hmul
      have hmul2 := congrArg ((IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k * ·) hmul
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ_ne0, one_pow, one_mul] at hmul2
      exact hmul2
    have hpow_2b : (IsCyclotomicExtension.zeta p ℚ K) ^ (2 * b) =
        (IsCyclotomicExtension.zeta p ℚ K) ^ k := by
      rw [h2b_eq, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hval_wK : ((wK : 𝓞 K) : K) =
        (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ b * ((u : 𝓞 K) : K) := by
      change (algebraMap (𝓞 K) K) (((ζu⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ b * (u : 𝓞 K)) = _
      rw [map_mul, map_pow]
      exact congrArg (· ^ b * ((u : 𝓞 K) : K)) hζ_inv
    rw [hval_wK, map_mul, map_pow, map_inv₀, hτ_ζ, inv_inv, hτ_u, ← mul_assoc]
    congr 1
    apply mul_right_cancel₀ (pow_ne_zero b hζ_ne0)
    calc (IsCyclotomicExtension.zeta p ℚ K) ^ b * (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k *
          (IsCyclotomicExtension.zeta p ℚ K) ^ b
        = (IsCyclotomicExtension.zeta p ℚ K) ^ (2 * b) *
            (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k := by rw [two_mul, pow_add]; ring
      _ = (IsCyclotomicExtension.zeta p ℚ K) ^ k *
            (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k := by rw [hpow_2b]
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ_ne0, one_pow]
      _ = (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ b *
            (IsCyclotomicExtension.zeta p ℚ K) ^ b := by
          rw [← mul_pow, inv_mul_cancel₀ hζ_ne0, one_pow]
  have hwK_mem : ((wK : 𝓞 K) : K) ∈ maximalRealSubfield K :=
    (TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff
      (n := p) ((wK : 𝓞 K) : K)).mp hτ_wK
  have hwK_inv_mem : ((wK⁻¹ : (𝓞 K)ˣ) : K) ∈ maximalRealSubfield K := by
    have hinv_eq : ((wK⁻¹ : (𝓞 K)ˣ) : K) = (((wK : 𝓞 K) : K))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have h := congrArg (algebraMap (𝓞 K) K) (Units.inv_mul wK)
      simpa only [map_mul, map_one] using h
    rw [hinv_eq]
    exact inv_mem hwK_mem
  let wO : 𝓞 (maximalRealSubfield K) :=
    ⟨⟨((wK : 𝓞 K) : K), hwK_mem⟩,
      (isIntegral_algHom_iff ((maximalRealSubfield K).subtype.toIntAlgHom)
        Subtype.val_injective).mp (wK : 𝓞 K).2⟩
  let wO_inv : 𝓞 (maximalRealSubfield K) :=
    ⟨⟨((wK⁻¹ : (𝓞 K)ˣ) : K), hwK_inv_mem⟩,
      (isIntegral_algHom_iff ((maximalRealSubfield K).subtype.toIntAlgHom)
        Subtype.val_injective).mp (wK⁻¹ : (𝓞 K)ˣ).1.2⟩
  let w : (𝓞 (maximalRealSubfield K))ˣ :=
    { val := wO
      inv := wO_inv
      val_inv := by
        apply NumberField.RingOfIntegers.coe_injective
        apply Subtype.ext
        change ((wK : 𝓞 K) : K) * ((wK⁻¹ : (𝓞 K)ˣ) : K) = 1
        have h := congrArg (algebraMap (𝓞 K) K) (Units.mul_inv wK)
        simpa only [map_mul, map_one] using h
      inv_val := by
        apply NumberField.RingOfIntegers.coe_injective
        apply Subtype.ext
        change ((wK⁻¹ : (𝓞 K)ˣ) : K) * ((wK : 𝓞 K) : K) = 1
        have h := congrArg (algebraMap (𝓞 K) K) (Units.inv_mul wK)
        simpa only [map_mul, map_one] using h }
  refine ⟨b, w, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  have h1 : (ζu : 𝓞 K) ^ b * ((ζu⁻¹ ^ b * u : (𝓞 K)ˣ) : 𝓞 K) = (u : 𝓞 K) := by
    rw [Units.val_mul, ← mul_assoc, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow,
      one_mul]
  have h2 := congrArg (algebraMap (𝓞 K) K) h1
  rw [map_mul, map_pow] at h2
  exact h2.symm

end MaximalRealBasics

/-! ### 2. $M$-th Power Quotients of Maximal Real Cyclotomic Units -/

section PowerQuotients

private lemma torsion_pow_odd_eq_self {p : ℕ} {M : ℕ} (hModd : Odd M)
    (t : NumberField.Units.torsion (maximalRealSubfield (CyclotomicField p ℚ))) : t ^ M = t := by
  have hcard : Nat.card (NumberField.Units.torsion (maximalRealSubfield (CyclotomicField p ℚ))) =
      2 := torsionOrder_maximalRealSubfield_cyclotomic
  have hsq : t ^ 2 = 1 := by
    have hord := orderOf_dvd_natCard t
    rw [hcard] at hord
    exact orderOf_dvd_iff_pow_eq_one.mp hord
  rcases hModd with ⟨k, rfl⟩
  rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]

private noncomputable def modPowQuotRealUnitsEquiv {p : ℕ} {M : ℕ}
    (hModd : Odd M) :
    ((𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ ⧸
        (powMonoidHom (α := (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) M).range) ≃*
      Multiplicative (Fin (NumberField.Units.rank (maximalRealSubfield (CyclotomicField p ℚ))) →
        ZMod M) := by
  let Kp := maximalRealSubfield (CyclotomicField p ℚ)
  let r := NumberField.Units.rank Kp
  let eDir := NumberField.unitsMulEquivTorsionProdMultiplicative Kp
  let toZMod : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ZMod M) :=
    AddMonoidHom.toMultiplicative
      { toFun := fun f j ↦ (f j : ZMod M)
        map_zero' := by ext j; simp
        map_add' := fun f g ↦ by ext j; simp }
  let ψ : (𝓞 Kp)ˣ →* Multiplicative (Fin r → ZMod M) :=
    toZMod.comp ((MonoidHom.snd _ _).comp eDir.toMonoidHom)
  have hψ_surj : Function.Surjective ψ := by
    intro y
    let v : Fin r → ℤ := fun j ↦ ((Multiplicative.toAdd y j).val : ℤ)
    refine ⟨eDir.symm (1, Multiplicative.ofAdd v), ?_⟩
    have h1 : ψ (eDir.symm (1, Multiplicative.ofAdd v)) = toZMod (Multiplicative.ofAdd v) := by
      simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      rfl
    rw [h1]
    apply Multiplicative.toAdd.injective
    ext j
    have hMpos : 0 < M := hModd.pos
    have : NeZero M := ⟨hMpos.ne'⟩
    change ((v j : ℤ) : ZMod M) = Multiplicative.toAdd y j
    simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hψ_ker : ψ.ker = (powMonoidHom (α := (𝓞 Kp)ˣ) M).range := by
    ext u
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro hu
      let pair := eDir u
      have hv_zero : ∀ j : Fin r, (Multiplicative.toAdd pair.2 j : ZMod M) = 0 := fun j ↦
        congrFun (congrArg Multiplicative.toAdd hu) j
      have hdvd : ∀ j : Fin r, (M : ℤ) ∣ Multiplicative.toAdd pair.2 j := fun j ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (hv_zero j)
      let w : Fin r → ℤ := fun j ↦ (hdvd j).choose
      refine ⟨eDir.symm (pair.1, Multiplicative.ofAdd w), ?_⟩
      apply eDir.injective
      rw [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, Prod.pow_mk,
        torsion_pow_odd_eq_self hModd pair.1]
      refine Prod.ext rfl (Multiplicative.toAdd.injective (funext fun j ↦ ?_))
      simp only [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul, w]
      exact (hdvd j).choose_spec.symm
    · rintro ⟨v, rfl⟩
      rw [powMonoidHom_apply, map_pow]
      apply Multiplicative.toAdd.injective
      ext j
      simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
  exact (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)

/-- For an odd prime $p \ge 3$ and odd $M$, the real unit quotient satisfies
$|(\mathcal{O}_{K^+}^\times) / (\mathcal{O}_{K^+}^\times)^M| = M^{(p - 1)/2 - 1}$. -/
theorem card_units_modPow_maximalReal {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {M : ℕ} (hModd : Odd M) :
    Nat.card ((𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ ⧸
      (powMonoidHom (α := (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) M).range) =
      M ^ ((p - 1) / 2 - 1) := by
  have : NeZero M := ⟨hModd.pos.ne'⟩
  rw [Nat.card_congr (modPowQuotRealUnitsEquiv (p := p) hModd).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_of_bijective Multiplicative.toAdd.bijective, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, rank_units_maximalRealSubfield_cyclotomic hp3]
  congr 1
  omega

end PowerQuotients

/-! ### 3. Non-Degenerate Witness at $p = 5$ -/

section Witnesses

/-- Concrete non-degenerate invariants of `NumberField.maximalRealSubfield (CyclotomicField 5 ℚ)`:
degree $2$, unit rank $1$, torsion order $2$, and $|E^+ / (E^+)^3| = 3$. -/
theorem maximalRealSubfield_cyclotomic_five_invariants :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Module.finrank ℚ (maximalRealSubfield (CyclotomicField 5 ℚ)) = 2 ∧
    NumberField.Units.rank (maximalRealSubfield (CyclotomicField 5 ℚ)) = 1 ∧
    NumberField.Units.torsionOrder (maximalRealSubfield (CyclotomicField 5 ℚ)) = 2 ∧
    Nat.card ((𝓞 (maximalRealSubfield (CyclotomicField 5 ℚ)))ˣ ⧸
      (powMonoidHom (α := (𝓞 (maximalRealSubfield (CyclotomicField 5 ℚ)))ˣ) 3).range) = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨finrank_maximalRealSubfield_cyclotomic (p := 5) (by decide),
    rank_units_maximalRealSubfield_cyclotomic (p := 5) (by decide),
    torsionOrder_maximalRealSubfield_cyclotomic (p := 5),
    by simpa using card_units_modPow_maximalReal (p := 5) (by decide) (M := 3) (by decide)⟩

end Witnesses

end CatalanFoundation
