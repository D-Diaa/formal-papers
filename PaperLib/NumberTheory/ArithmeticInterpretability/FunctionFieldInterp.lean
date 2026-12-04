module

public import PaperLib.NumberTheory.ArithmeticInterpretability.DomainInterp
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity
import PaperLib.NumberTheory.ArithmeticInterpretability.FunctionFieldUnits

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Noetherian.Basic

/-!
# First-Order Interpretability of $\mathbb{Z}$ in Positive-Characteristic Function-Field Orders

This module completes the positive-characteristic branch of the
Aschenbrenner–Khélif–Naziazeno–Scanlon theorem: for every prime $p$ and every commutative integral
domain $S$ that is finite over $\mathbb{F}_p[t]$ via an injective homomorphism
$\mathbb{F}_p[t] \hookrightarrow S$, the ring of integers $\mathbb{Z}$ is interpretable with
parameters in $S$ in `FirstOrder.Language.ring`.

## Main declarations

- `FirstOrder.Ring.interpretable_int_of_finite_over_poly_zmod`
-/

@[expose] public section

namespace FirstOrder.Ring

open FirstOrder FirstOrder.Language Polynomial IsDedekindDomain

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Characteristic-$p$ valuation and congruence lemmas -/

private lemma eq_one_of_pow_eq_one_withZero {x : WithZero (Multiplicative ℤ)} {d : ℕ}
    (hd : 0 < d) (hx : x ^ d = 1) : x = 1 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hd)] at hx
    exact zero_ne_one hx
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx0
  have hexp : WithZero.exp ((d : ℤ) * Multiplicative.toAdd m) = WithZero.exp (0 : ℤ) := by
    rw [← hm] at hx
    change WithZero.exp (Multiplicative.toAdd m) ^ d = WithZero.exp (0 : ℤ) at hx
    rwa [← WithZero.exp_nsmul, nsmul_eq_mul] at hx
  have hmul : (d : ℤ) * Multiplicative.toAdd m = 0 := WithZero.exp_injective hexp
  have hm0 : Multiplicative.toAdd m = 0 := (mul_eq_zero.mp hmul).resolve_left (by omega)
  rw [← hm]
  change WithZero.exp (Multiplicative.toAdd m) = WithZero.exp (0 : ℤ)
  rw [hm0]

private lemma pow_le_pow_iff_of_lt_one_withZero {x : WithZero (Multiplicative ℤ)}
    (hx0 : 0 < x) (hx1 : x < 1) {a b : ℕ} :
    x ^ a ≤ x ^ b ↔ b ≤ a := by
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx0.ne'
  have hm_neg : Multiplicative.toAdd m < 0 := by
    have hlt : WithZero.exp (Multiplicative.toAdd m) < WithZero.exp (0 : ℤ) := by
      change (m : WithZero (Multiplicative ℤ)) < 1
      rwa [hm]
    exact WithZero.exp_lt_exp.mp hlt
  have hpow : ∀ k : ℕ, x ^ k = WithZero.exp ((k : ℤ) * Multiplicative.toAdd m) := fun k ↦ by
    rw [← hm]
    change WithZero.exp (Multiplicative.toAdd m) ^ k = _
    rw [← WithZero.exp_nsmul, nsmul_eq_mul]
  rw [hpow a, hpow b, WithZero.exp_le_exp]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private lemma mul_lt_self_of_pos_of_lt_one_withZero {x : WithZero (Multiplicative ℤ)}
    (hx0 : 0 < x) (hx1 : x < 1) : x * x < x := by
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx0.ne'
  have hm_neg : Multiplicative.toAdd m < 0 := by
    have hlt : WithZero.exp (Multiplicative.toAdd m) < WithZero.exp (0 : ℤ) := by
      change (m : WithZero (Multiplicative ℤ)) < 1
      rwa [hm]
    exact WithZero.exp_lt_exp.mp hlt
  rw [← hm]
  change WithZero.exp (Multiplicative.toAdd m) * WithZero.exp (Multiplicative.toAdd m) <
    WithZero.exp (Multiplicative.toAdd m)
  rw [← WithZero.exp_add, WithZero.exp_lt_exp]
  omega

private lemma val_natCast_le_one {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (n : ℕ) : v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (by rw [map_one]))

private lemma val_natCast_eq_one_of_not_dvd {L : Type*} [Field L] (p : ℕ) [Fact p.Prime]
    [CharP L p] (v : Valuation L (WithZero (Multiplicative ℤ))) {s : ℕ} (hs : ¬ p ∣ s) :
    v (s : L) = 1 := by
  have hsz : (s : ZMod p) ≠ 0 := fun h0 ↦ hs ((ZMod.natCast_eq_zero_iff s p).mp h0)
  have hfermat_z : (s : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hsz
  let f : ZMod p →+* L := ZMod.castHom (dvd_refl p) L
  have hfermat_L : (s : L) ^ (p - 1) = 1 := by
    have h := congrArg f hfermat_z
    simpa [map_pow, map_natCast, map_one] using h
  have hv_pow : v (s : L) ^ (p - 1) = 1 := by
    rw [← map_pow, hfermat_L, map_one]
  exact eq_one_of_pow_eq_one_withZero (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hv_pow

private lemma one_add_pow_decomp {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {δ : L} (hδ : v δ ≤ 1) (r : ℕ) :
    ∃ R : L, (1 + δ) ^ r = 1 + (r : L) * δ + δ ^ 2 * R ∧ v R ≤ 1 := by
  induction r with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ r ih =>
    rcases ih with ⟨R, hR_eq, hR_val⟩
    refine ⟨(r : L) + R + δ * R, ?_, ?_⟩
    · rw [pow_succ, hR_eq, Nat.cast_succ]; ring
    · refine (v.map_add _ _).trans (max_le ?_ ?_)
      · exact (v.map_add _ _).trans (max_le (val_natCast_le_one v r) hR_val)
      · rw [map_mul]
        calc v δ * v R ≤ 1 * 1 := mul_le_mul' hδ hR_val
          _ = 1 := one_mul 1

private lemma val_pow_sub_one_charP {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {η : L}
    (hη0 : 0 < v (η - 1)) (hη1 : v (η - 1) < 1) {n : ℕ} (hn : 0 < n) :
    v (η ^ n - 1) = v (η - 1) ^ (p ^ n.factorization p) := by
  let k := n.factorization p
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  let s := n / p ^ k
  have hmul : p ^ k * s = n := Nat.mul_div_cancel' hpk_dvd
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs0, mul_zero] at hmul
    omega
  have hp_not_dvd_s : ¬ p ∣ s := by
    intro hdvd
    have hsucc : p ^ (k + 1) ∣ n := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [pow_succ, mul_assoc, ← ht, hmul]
    have hle : k + 1 ≤ n.factorization p :=
      ((Fact.out : p.Prime).pow_dvd_iff_le_factorization hn.ne').mp hsucc
    omega
  let ζ : L := η ^ (p ^ k)
  let δ : L := ζ - 1
  have hδ_eq : δ = (η - 1) ^ (p ^ k) := by
    dsimp only [δ, ζ]
    rw [sub_pow_char_pow, one_pow]
  have hvδ_eq : v δ = v (η - 1) ^ (p ^ k) := by rw [hδ_eq, map_pow]
  have hvδ_pos : 0 < v δ := by rw [hvδ_eq]; exact pow_pos hη0 _
  have hvδ_lt1 : v δ < 1 := by
    rw [hvδ_eq]
    exact pow_lt_one₀ zero_le hη1 (pow_pos (Fact.out : p.Prime).pos k).ne'
  obtain ⟨R, hR_eq, hR_val⟩ := one_add_pow_decomp v hvδ_lt1.le s
  have hζs : η ^ n - 1 = (s : L) * δ + δ ^ 2 * R := by
    have h1 : η ^ n = (1 + δ) ^ s := by
      rw [← hmul, pow_mul]
      change ζ ^ s = (1 + (ζ - 1)) ^ s
      rw [add_sub_cancel]
    rw [h1, hR_eq]
    ring
  have hvs : v (s : L) = 1 := val_natCast_eq_one_of_not_dvd p v hp_not_dvd_s
  have hlt : v (δ ^ 2 * R) < v ((s : L) * δ) := by
    rw [map_mul, map_mul, hvs, one_mul, map_pow, sq]
    calc v δ * v δ * v R ≤ v δ * v δ * 1 := mul_le_mul' le_rfl hR_val
      _ = v δ * v δ := mul_one _
      _ < v δ := mul_lt_self_of_pos_of_lt_one_withZero hvδ_pos hvδ_lt1
  rw [hζs, v.map_add_eq_of_lt_left hlt, map_mul, hvs, one_mul, hvδ_eq]

private lemma val_pow_sub_one_lt_one_of_card_sub_one_dvd {R L : Type*} [CommRing R]
    [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
    (w : HeightOneSpectrum R) {x : L} (hx : w.valuation L x = 1) {M : ℕ}
    (hM : (Nat.card (R ⧸ w.asIdeal) - 1) ∣ M) :
    w.valuation L (x ^ M - 1) < 1 := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  let E := R ⧸ w.asIdeal
  let _ : Field E := Ideal.Quotient.field w.asIdeal
  obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx.le
  have hd_not : (d : R) ∉ w.asIdeal := d.2
  have hn_not : n ∉ w.asIdeal := by
    intro hn_mem
    have hlt : w.valuation L (algebraMap R L n) < 1 :=
      (w.valuation_lt_one_iff_mem n).mpr hn_mem
    have hd1 : w.valuation L (algebraMap R L (d : R)) = 1 :=
      (w.valuation_eq_one_iff_notMem).mpr hd_not
    rw [← hnd, map_mul, hx, hd1, mul_one] at hlt
    exact lt_irrefl 1 hlt
  have hmk_pow : ∀ r : R, r ∉ w.asIdeal → Ideal.Quotient.mk w.asIdeal (r ^ M) = 1 := by
    intro r hr
    have hne : Ideal.Quotient.mk w.asIdeal r ≠ 0 :=
      fun h0 ↦ hr (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let u : Eˣ := Units.mk0 (Ideal.Quotient.mk w.asIdeal r) hne
    rcases hM with ⟨k, rfl⟩
    have hu_pow : u ^ (Nat.card E - 1) = 1 := by
      rw [← Nat.card_units]
      exact pow_card_eq_one'
    have h1 : u ^ ((Nat.card E - 1) * k) = 1 := by
      rw [pow_mul, hu_pow, one_pow]
    have hval : ((u ^ ((Nat.card E - 1) * k) : Eˣ) : E) = 1 := by
      rw [h1]; rfl
    simpa [u, map_pow] using hval
  have hdiff_mem : n ^ M - (d : R) ^ M ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_pow n hn_not, hmk_pow d hd_not, sub_self]
  have heq : (x ^ M - 1) * algebraMap R L ((d : R) ^ M) =
      algebraMap R L (n ^ M - (d : R) ^ M) := by
    rw [sub_mul, one_mul, map_sub, map_pow, map_pow, ← mul_pow, hnd]
  have hdM_val : w.valuation L (algebraMap R L ((d : R) ^ M)) = 1 := by
    rw [map_pow, map_pow, (w.valuation_eq_one_iff_notMem).mpr hd_not, one_pow]
  have hlt : w.valuation L ((x ^ M - 1) * algebraMap R L ((d : R) ^ M)) < 1 := by
    rw [heq, w.valuation_lt_one_iff_mem]
    exact hdiff_mem
  rwa [map_mul, hdM_val, mul_one] at hlt

private lemma exists_heightOneSpectrum_polyClosure (p : ℕ) [Fact p.Prime]
    {L : Type*} [Field L]
    [Algebra (FractionRing (Polynomial (ZMod p))) L]
    [Algebra (Polynomial (ZMod p)) L]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) L] :
    Nonempty (HeightOneSpectrum (integralClosure (Polynomial (ZMod p)) L)) := by
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let OL := integralClosure A L
  let xO : OL := algebraMap A OL Polynomial.X
  have hnot_unit : ¬ IsUnit xO := by
    rintro ⟨u, hu⟩
    have hmul : algebraMap F L (polyVar p) * ((u⁻¹ : OLˣ) : L) = 1 := by
      have h1 : (xO : L) * ((u⁻¹ : OLˣ) : L) = 1 := by
        have hO : xO * ((u⁻¹ : OLˣ) : OL) = 1 := by rw [← hu]; exact u.mul_inv
        simpa using congrArg (fun z : OL ↦ (z : L)) hO
      rwa [show (xO : L) = algebraMap F L (polyVar p) from by
        change algebraMap A L Polynomial.X = _
        rw [IsScalarTower.algebraMap_apply A F L]; rfl] at h1
    have hinv_eq : ((u⁻¹ : OLˣ) : L) = algebraMap F L (polyVar p)⁻¹ := by
      have hne : algebraMap F L (polyVar p) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F L).injective).mpr (polyVar_ne_zero p)
      apply mul_left_cancel₀ hne
      rw [hmul, ← map_mul, mul_inv_cancel₀ (polyVar_ne_zero p), map_one]
    have hint_L : IsIntegral A (algebraMap F L (polyVar p)⁻¹) := hinv_eq ▸ (u⁻¹ : OLˣ).1.2
    have hint_F : IsIntegral A (polyVar p)⁻¹ := by
      rcases hint_L with ⟨P, hP_monic, hP_eval⟩
      refine ⟨P, hP_monic, ?_⟩
      apply (algebraMap F L).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have hcomp : (algebraMap F L).comp (algebraMap A F) = algebraMap A L :=
        (IsScalarTower.algebraMap_eq A F L).symm
      rw [hcomp]
      exact hP_eval
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_F
    have hXq : Polynomial.X * q = 1 := by
      apply IsFractionRing.injective A F
      rw [map_mul, map_one, hq]
      exact mul_inv_cancel₀ (polyVar_ne_zero p)
    exact Polynomial.not_isUnit_X (isUnit_iff_exists_inv.mpr ⟨q, hXq⟩)
  have hne_top : Ideal.span {xO} ≠ (⊤ : Ideal OL) := by
    intro htop
    exact hnot_unit (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨𝔓, h𝔓_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {xO}) hne_top
  have hxO_ne : xO ≠ 0 := by
    intro h0
    have hL : algebraMap F L (polyVar p) = 0 := by
      have := congrArg Subtype.val h0
      change algebraMap A L Polynomial.X = 0 at this
      rwa [IsScalarTower.algebraMap_apply A F L] at this
    exact polyVar_ne_zero p ((algebraMap F L).injective (hL.trans (map_zero _).symm))
  have hne_bot : 𝔓 ≠ ⊥ := fun hbot ↦
    hxO_ne (Ideal.mem_bot.mp (hbot ▸ hle (Ideal.subset_span rfl)))
  exact ⟨⟨𝔓, h𝔓_max.isPrime, hne_bot⟩⟩

private lemma card_quot_sub_one_pos {R : Type*} [CommRing R] [IsDedekindDomain R]
    (w : HeightOneSpectrum R) [Finite (R ⧸ w.asIdeal)] :
    0 < Nat.card (R ⧸ w.asIdeal) - 1 := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (R ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  rw [← Nat.card_units]
  exact Nat.card_pos

private lemma zpow_sub_one_dvd_iff_of_charP (p : ℕ) [Fact p.Prime]
    {B L Oinf : Type*} [CommRing B] [Field L] [CharP L p]
    [CommRing Oinf] [IsDedekindDomain Oinf] [Algebra Oinf L] [IsFractionRing Oinf L]
    (embB : B →+* L) (hemb_inj : Function.Injective embB)
    (η : Bˣ)
    (w₁ w₁' : HeightOneSpectrum Oinf)
    (vP : Valuation L (WithZero (Multiplicative ℤ)))
    (S_other : Finset (HeightOneSpectrum Oinf))
    (hη_val_gt : 1 < w₁.valuation L (embB (η : B)))
    (hη_w1'_lt : w₁'.valuation L (embB (η : B)) < 1)
    (hη_P_pos : 0 < vP (embB (η : B) - 1))
    (hη_P_lt : vP (embB (η : B) - 1) < 1)
    (hη_other : ∀ w ∈ S_other,
      0 < w.valuation L (embB (η : B) - 1) ∧ w.valuation L (embB (η : B) - 1) < 1)
    (hy_P : ∀ y : B, vP (embB y) ≤ 1)
    (hy_out : ∀ y : B, ∀ w : HeightOneSpectrum Oinf,
      w ≠ w₁ → w ≠ w₁' → w ∉ S_other → w.valuation L (embB y) ≤ 1)
    (hzero : ∀ y : B, (∀ w : HeightOneSpectrum Oinf, w.valuation L (embB y) ≤ 1) →
      w₁.valuation L (embB y) < 1 → embB y = 0) :
    Function.Injective (fun n : ℤ ↦ ((η ^ n : Bˣ) : B)) ∧
    ∀ m n : ℤ, (((η ^ m : Bˣ) : B) - 1) ∣ (((η ^ n : Bˣ) : B) - 1) ↔ m ∣ n := by
  have hinj : Function.Injective (fun n : ℤ ↦ ((η ^ n : Bˣ) : B)) := by
    intro n₁ n₂ h
    have hv : w₁.valuation L (embB ((η ^ n₁ : Bˣ) : B)) =
        w₁.valuation L (embB ((η ^ n₂ : Bˣ) : B)) :=
      congrArg (fun z : B ↦ w₁.valuation L (embB z)) h
    have hpowL : ∀ n : ℤ, w₁.valuation L (embB ((η ^ n : Bˣ) : B)) =
        (w₁.valuation L (embB (η : B))) ^ n := fun n ↦ by
      cases n with
      | ofNat k =>
        change w₁.valuation L (embB ((η ^ (k : ℤ) : Bˣ) : B)) =
          (w₁.valuation L (embB (η : B))) ^ (k : ℤ)
        rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, map_pow]
      | negSucc k =>
        rw [zpow_negSucc, zpow_negSucc]
        have hmul : embB (((η ^ (k + 1))⁻¹ : Bˣ) : B) * embB ((η : B) ^ (k + 1)) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_mul, Units.inv_mul, map_one]
        have hv_mul : w₁.valuation L (embB (((η ^ (k + 1))⁻¹ : Bˣ) : B)) *
            (w₁.valuation L (embB (η : B))) ^ (k + 1) = 1 := by
          rw [← map_pow, ← map_pow, ← map_mul, hmul, map_one]
        exact eq_inv_of_mul_eq_one_left hv_mul
    rw [hpowL n₁, hpowL n₂] at hv
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (lt_trans zero_lt_one hη_val_gt).ne'
    have hm_pos : 0 < Multiplicative.toAdd m := by
      have hlt : WithZero.exp (0 : ℤ) < WithZero.exp (Multiplicative.toAdd m) := by
        change (1 : WithZero (Multiplicative ℤ)) < m; rwa [hm]
      exact WithZero.exp_lt_exp.mp hlt
    rw [← hm] at hv
    have hexp : ∀ n : ℤ, (WithZero.exp (Multiplicative.toAdd m)) ^ n =
        WithZero.exp (n * Multiplicative.toAdd m) := fun n ↦ by
      rw [← WithZero.exp_zsmul, zsmul_eq_mul, Int.cast_id]
    change (WithZero.exp (Multiplicative.toAdd m)) ^ n₁ =
      (WithZero.exp (Multiplicative.toAdd m)) ^ n₂ at hv
    rw [hexp n₁, hexp n₂] at hv
    have heq := WithZero.exp_injective hv
    nlinarith
  have hdvd_neg : ∀ k : ℤ,
      (((η ^ (-k) : Bˣ) : B) - 1) ∣ (((η ^ k : Bˣ) : B) - 1) := fun k ↦ by
    refine ⟨-(((η ^ k : Bˣ) : B)), ?_⟩
    have hmul : (((η ^ (-k) : Bˣ) : B)) * (((η ^ k : Bˣ) : B)) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    linear_combination hmul
  have hdvd_of_dvd : ∀ m n : ℤ, m ∣ n →
      (((η ^ m : Bˣ) : B) - 1) ∣ (((η ^ n : Bˣ) : B) - 1) := by
    rintro m n ⟨k, rfl⟩
    have hnat : ∀ d : ℕ, (((η ^ m : Bˣ) : B) - 1) ∣ (((η ^ (m * (d : ℤ)) : Bˣ) : B) - 1) := by
      intro d
      refine ⟨∑ i ∈ Finset.range d, (((η ^ m : Bˣ) : B)) ^ i, ?_⟩
      have hpow : (((η ^ (m * (d : ℤ)) : Bˣ) : B)) = (((η ^ m : Bˣ) : B)) ^ d := by
        rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [hpow, mul_comm, geom_sum_mul]
    let d : ℕ := k.natAbs
    rcases Int.natAbs_eq k with hk | hk
    · rw [hk]; exact hnat d
    · have h1 := hnat d
      have hneg : m * k = -(m * (d : ℤ)) := by rw [hk]; ring
      rw [hneg]
      exact h1.trans (by simpa [neg_neg] using hdvd_neg (-(m * (d : ℤ))))
  refine ⟨hinj, fun m n ↦ ⟨fun hdiv ↦ ?_, hdvd_of_dvd m n⟩⟩
  by_cases hm0 : m = 0
  · rw [hm0, zpow_zero, Units.val_one, sub_self, zero_dvd_iff, sub_eq_zero] at hdiv
    have hn0 : n = 0 := hinj (by simpa using hdiv)
    rw [hm0, hn0]
  · let m₀ : ℕ := m.natAbs
    have hm₀_pos : 0 < m₀ := Int.natAbs_pos.mpr hm0
    have hm₀_dvd_m : (m₀ : ℤ) ∣ m := Int.natAbs_dvd.mpr dvd_rfl
    have hm_dvd_m₀ : m ∣ (m₀ : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    have hdiv_m₀ : (((η ^ (m₀ : ℤ) : Bˣ) : B) - 1) ∣ (((η ^ n : Bˣ) : B) - 1) :=
      (hdvd_of_dvd (m₀ : ℤ) m hm₀_dvd_m).trans hdiv
    let q : ℤ := n / (m₀ : ℤ)
    let r : ℤ := n % (m₀ : ℤ)
    have hqr : (m₀ : ℤ) * q + r = n := Int.mul_ediv_add_emod n (m₀ : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
    have hrm : r < (m₀ : ℤ) := Int.emod_lt_of_pos n (by omega)
    have hdiv_q : (((η ^ (m₀ : ℤ) : Bˣ) : B) - 1) ∣ (((η ^ ((m₀ : ℤ) * q) : Bˣ) : B) - 1) :=
      hdvd_of_dvd (m₀ : ℤ) ((m₀ : ℤ) * q) (dvd_mul_right _ _)
    have hdiv_r : (((η ^ (m₀ : ℤ) : Bˣ) : B) - 1) ∣ (((η ^ r : Bˣ) : B) - 1) := by
      have hdecomp : (((η ^ n : Bˣ) : B) - 1) =
          (((η ^ r : Bˣ) : B)) * (((η ^ ((m₀ : ℤ) * q) : Bˣ) : B) - 1) +
            (((η ^ r : Bˣ) : B) - 1) := by
        have hmul : (((η ^ r : Bˣ) : B)) * (((η ^ ((m₀ : ℤ) * q) : Bˣ) : B)) =
            (((η ^ n : Bˣ) : B)) := by
          rw [← Units.val_mul, ← zpow_add, add_comm, hqr]
        linear_combination -hmul
      rw [hdecomp] at hdiv_m₀
      exact (dvd_add_right (dvd_mul_of_dvd_right hdiv_q _)).mp hdiv_m₀
    have hr_zero : r = 0 := by
      by_contra hr_ne
      let r₀ : ℕ := r.toNat
      have hr₀_eq : (r₀ : ℤ) = r := Int.toNat_of_nonneg hr0
      have hr₀_pos : 0 < r₀ := by omega
      have hr₀_lt : r₀ < m₀ := by omega
      rcases hdiv_r with ⟨yB, hyB⟩
      let y : L := embB yB
      have hy_eq : (embB (η : B) ^ m₀ - 1) * y = embB (η : B) ^ r₀ - 1 := by
        have hL := congrArg embB hyB
        have hcast : ∀ k : ℕ, embB ((η ^ (k : ℤ) : Bˣ) : B) = embB (η : B) ^ k := fun k ↦ by
          rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
        rw [← hr₀_eq, map_sub, map_one, map_mul, map_sub, map_one, hcast r₀, hcast m₀] at hL
        exact hL.symm
      have hy_ne : y ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hy_eq
        have h1 : embB ((η ^ (r₀ : ℤ) : Bˣ) : B) = embB ((η ^ (0 : ℤ) : Bˣ) : B) := by
          rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, zpow_zero, Units.val_one, map_one]
          exact sub_eq_zero.mp hy_eq.symm
        have hr0' : (r₀ : ℤ) = 0 := hinj (hemb_inj h1)
        omega
      -- Step A: Compare `p`-adic factorizations at `vP`
      have hfac_le : p ^ m₀.factorization p ≤ p ^ r₀.factorization p := by
        have hle_P : vP (embB (η : B) ^ r₀ - 1) ≤ vP (embB (η : B) ^ m₀ - 1) := by
          rw [← hy_eq, map_mul]
          calc vP (embB (η : B) ^ m₀ - 1) * vP y
              ≤ vP (embB (η : B) ^ m₀ - 1) * 1 := mul_le_mul' le_rfl (hy_P yB)
            _ = vP (embB (η : B) ^ m₀ - 1) := mul_one _
        rw [val_pow_sub_one_charP p vP hη_P_pos hη_P_lt hr₀_pos,
          val_pow_sub_one_charP p vP hη_P_pos hη_P_lt hm₀_pos] at hle_P
        exact (pow_le_pow_iff_of_lt_one_withZero hη_P_pos hη_P_lt).mp hle_P
      -- Step B: `w₁.valuation L y < 1`
      have hval_w1_pow : ∀ k : ℕ, 0 < k →
          w₁.valuation L (embB (η : B) ^ k - 1) = w₁.valuation L (embB (η : B)) ^ k :=
        fun k hk ↦ by
          have hlt : w₁.valuation L (-1 : L) < w₁.valuation L (embB (η : B) ^ k) := by
            rw [Valuation.map_neg, map_one, map_pow]
            exact one_lt_pow₀ hη_val_gt hk.ne'
          rw [sub_eq_add_neg, (w₁.valuation L).map_add_eq_of_lt_left hlt, map_pow]
      have hy_w1_lt : w₁.valuation L y < 1 := by
        have hlt : w₁.valuation L (embB (η : B) ^ r₀ - 1) <
            w₁.valuation L (embB (η : B) ^ m₀ - 1) := by
          rw [hval_w1_pow r₀ hr₀_pos, hval_w1_pow m₀ hm₀_pos]
          exact pow_lt_pow_right₀ hη_val_gt hr₀_lt
        rw [← hy_eq, map_mul] at hlt
        by_contra hge
        push Not at hge
        have hge' : w₁.valuation L (embB (η : B) ^ m₀ - 1) ≤
            w₁.valuation L (embB (η : B) ^ m₀ - 1) * w₁.valuation L y := by
          calc w₁.valuation L (embB (η : B) ^ m₀ - 1)
              = w₁.valuation L (embB (η : B) ^ m₀ - 1) * 1 := (mul_one _).symm
            _ ≤ w₁.valuation L (embB (η : B) ^ m₀ - 1) * w₁.valuation L y :=
              mul_le_mul' le_rfl hge
        exact not_lt_of_ge hge' hlt
      -- Step C: `w.valuation L y ≤ 1` for every `w : HeightOneSpectrum Oinf`
      have hy_all : ∀ w : HeightOneSpectrum Oinf, w.valuation L y ≤ 1 := by
        intro w
        by_cases h1 : w = w₁
        · rw [h1]; exact hy_w1_lt.le
        · by_cases h1' : w = w₁'
          · rw [h1']
            have hval_w1'_pow : ∀ k : ℕ, 0 < k →
                w₁'.valuation L (embB (η : B) ^ k - 1) = 1 := fun k hk ↦ by
              have hlt : w₁'.valuation L (embB (η : B) ^ k) < w₁'.valuation L (-1 : L) := by
                rw [Valuation.map_neg, map_one, map_pow]
                exact pow_lt_one₀ zero_le hη_w1'_lt hk.ne'
              rw [sub_eq_add_neg, (w₁'.valuation L).map_add_eq_of_lt_right hlt,
                Valuation.map_neg, map_one]
            have hprod : w₁'.valuation L (embB (η : B) ^ m₀ - 1) * w₁'.valuation L y =
                w₁'.valuation L (embB (η : B) ^ r₀ - 1) := by
              rw [← map_mul, hy_eq]
            rw [hval_w1'_pow m₀ hm₀_pos, hval_w1'_pow r₀ hr₀_pos, one_mul] at hprod
            rw [hprod]
          · by_cases hw_other : w ∈ S_other
            · obtain ⟨hw0, hw1⟩ := hη_other w hw_other
              have hle_w : w.valuation L (embB (η : B) ^ r₀ - 1) ≤
                  w.valuation L (embB (η : B) ^ m₀ - 1) := by
                rw [val_pow_sub_one_charP p (w.valuation L) hw0 hw1 hr₀_pos,
                  val_pow_sub_one_charP p (w.valuation L) hw0 hw1 hm₀_pos]
                exact (pow_le_pow_iff_of_lt_one_withZero hw0 hw1).mpr hfac_le
              have hm_pos : 0 < w.valuation L (embB (η : B) ^ m₀ - 1) := by
                rw [val_pow_sub_one_charP p (w.valuation L) hw0 hw1 hm₀_pos]
                exact pow_pos hw0 _
              rw [← hy_eq, map_mul] at hle_w
              by_contra hgt
              push Not at hgt
              obtain ⟨am, ham⟩ := WithZero.ne_zero_iff_exists.mp hm_pos.ne'
              obtain ⟨ay, hay⟩ := WithZero.ne_zero_iff_exists.mp (lt_trans zero_lt_one hgt).ne'
              have hay_pos : 0 < Multiplicative.toAdd ay := by
                have hlt' : WithZero.exp (0 : ℤ) < WithZero.exp (Multiplicative.toAdd ay) := by
                  change (1 : WithZero (Multiplicative ℤ)) < ay; rwa [hay]
                exact WithZero.exp_lt_exp.mp hlt'
              rw [← ham, ← hay] at hle_w
              change WithZero.exp (Multiplicative.toAdd am) *
                  WithZero.exp (Multiplicative.toAdd ay) ≤
                WithZero.exp (Multiplicative.toAdd am) at hle_w
              rw [← WithZero.exp_add, WithZero.exp_le_exp] at hle_w
              omega
            · exact hy_out yB w h1 h1' hw_other
      exact hy_ne (hzero yB hy_all hy_w1_lt)
    have hm₀_dvd_n : (m₀ : ℤ) ∣ n := ⟨q, by rw [← hqr, hr_zero, add_zero]⟩
    exact hm_dvd_m₀.trans hm₀_dvd_n

/-! ### Interpretability of $\mathbb{Z}$ in `integralClosure (Polynomial (ZMod p)) K` -/

private theorem interpretable_int_integralClosure_polyZMod (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K] :
    Interpretable Language.ring ℤ Language.ring (integralClosure (Polynomial (ZMod p)) K) := by
  classical
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Ainf := infPolySubring p
  let D := integralClosure A K
  let Dinf := integralClosure Ainf K
  have : IsFractionRing Ainf F := infPolySubring_isFractionRing p
  have : IsDedekindDomain Dinf :=
    isDedekindDomain_integralClosure_of_ringEquiv_polyZMod p F (infPolyEquiv p)
  have : IsFractionRing Dinf K :=
    isFractionRing_integralClosure_of_ringEquiv_polyZMod p F (infPolyEquiv p)
  obtain ⟨v₁, a, b, ha_ne, hb_ne, hirr, hv₁_u, hv₁_lt, hram⟩ := exists_quad_coeffs p K
  have : Fact (Irreducible (quadPoly (a : K) (b : K))) := ⟨hirr⟩
  let L := AdjoinRoot (quadPoly (a : K) (b : K))
  let B : Subalgebra D L := quadSubring (K := K) a b
  let θB : B := ⟨AdjoinRoot.root (quadPoly (a : K) (b : K)), quadSubring_root_mem a b⟩
  let σ := quadInvolution (a : K) (b : K)
  have : FiniteDimensional K L := quadExt_finiteDimensional (a : K) (b : K)
  have : FiniteDimensional F L := Module.Finite.trans K L
  let OL := integralClosure A L
  let Oinf := integralClosure Ainf L
  have : IsDedekindDomain OL :=
    isDedekindDomain_integralClosure_of_ringEquiv_polyZMod p F (RingEquiv.refl A)
  have : IsFractionRing OL L :=
    isFractionRing_integralClosure_of_ringEquiv_polyZMod p F (RingEquiv.refl A)
  have : IsDedekindDomain Oinf :=
    isDedekindDomain_integralClosure_of_ringEquiv_polyZMod p F (infPolyEquiv p)
  have : IsFractionRing Oinf L :=
    isFractionRing_integralClosure_of_ringEquiv_polyZMod p F (infPolyEquiv p)
  have hAL_inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective A F)
  have : CharP L p := charP_of_injective_ringHom hAL_inj p
  obtain ⟨w₁, w₁', hw₁_ne, hw₁_u, hw₁'_u, hw₁'_val, hram_eq, hinert_eq, hfix⟩ :=
    exists_split_inf_places_of_quad_coeffs p a b ha_ne hb_ne v₁ hv₁_u hv₁_lt hram
  obtain ⟨ε₁, q_tors, hq_pos, hε₁_gt, hε₁_norm, hdom_all⟩ :=
    exists_fundamental_normOne_unit p a b w₁ w₁' hw₁_ne hw₁_u hw₁'_u hw₁'_val hram_eq hinert_eq hfix
  obtain ⟨𝔓⟩ := exists_heightOneSpectrum_polyClosure p (L := L)
  have hfin_P : Finite (OL ⧸ 𝔓.asIdeal) :=
    finite_quotient_of_ne_bot_of_ringEquiv_polyZMod p F (RingEquiv.refl A) 𝔓.asIdeal 𝔓.ne_bot
  have huInfO_ne : algebraMap Ainf Oinf (infPolyUInf p) ≠ 0 := by
    intro h0
    have hL : algebraMap F L (polyVar p)⁻¹ = 0 := by
      have h1 := congrArg Subtype.val h0
      change algebraMap Ainf L (infPolyUInf p) = 0 at h1
      rw [IsScalarTower.algebraMap_apply Ainf F L] at h1
      change algebraMap F L (infPolyUInf p : F) = 0 at h1
      rwa [infPolyUInf_val] at h1
    exact inv_ne_zero (polyVar_ne_zero p) ((algebraMap F L).injective (hL.trans (map_zero _).symm))
  have hSinf_fin : {w : HeightOneSpectrum Oinf |
      algebraMap Ainf Oinf (infPolyUInf p) ∈ w.asIdeal}.Finite :=
    finite_heightOneSpectrum_containing huInfO_ne
  let SinfL : Finset (HeightOneSpectrum Oinf) := hSinf_fin.toFinset
  let S_other : Finset (HeightOneSpectrum Oinf) := (SinfL.erase w₁).erase w₁'
  let M : ℕ := q_tors * (Nat.card (OL ⧸ 𝔓.asIdeal) - 1) *
    ∏ w ∈ S_other, (Nat.card (Oinf ⧸ w.asIdeal) - 1)
  have hM_pos : 0 < M := by
    refine Nat.mul_pos (Nat.mul_pos hq_pos (card_quot_sub_one_pos 𝔓)) ?_
    refine Finset.prod_pos fun w _ ↦ ?_
    have : Finite (Oinf ⧸ w.asIdeal) :=
      finite_quotient_of_ne_bot_of_ringEquiv_polyZMod p F (infPolyEquiv p) w.asIdeal w.ne_bot
    exact card_quot_sub_one_pos w
  let η : Bˣ := ε₁ ^ M
  have hη_val_gt : 1 < w₁.valuation L ((η : B) : L) := by
    have hpow : ((η : B) : L) = ((ε₁ : B) : L) ^ M := by simp [η]
    rw [hpow, map_pow]
    exact one_lt_pow₀ hε₁_gt hM_pos.ne'
  have hη_norm : ((η : B) : L) * σ ((η : B) : L) = 1 := by
    have hpow : ((η : B) : L) = ((ε₁ : B) : L) ^ M := by simp [η]
    rw [hpow, map_pow, ← mul_pow, hε₁_norm, one_pow]
  have hη_w1'_lt : w₁'.valuation L ((η : B) : L) < 1 := by
    rw [hw₁'_val]
    have hprod : w₁.valuation L ((η : B) : L) * w₁.valuation L (σ ((η : B) : L)) = 1 := by
      rw [← Valuation.map_mul, hη_norm, map_one]
    by_contra hge
    push Not at hge
    have hgt : (1 : WithZero (Multiplicative ℤ)) <
        w₁.valuation L ((η : B) : L) * w₁.valuation L (σ ((η : B) : L)) := by
      calc (1 : WithZero (Multiplicative ℤ)) < w₁.valuation L ((η : B) : L) := hη_val_gt
        _ = w₁.valuation L ((η : B) : L) * 1 := (mul_one _).symm
        _ ≤ w₁.valuation L ((η : B) : L) * w₁.valuation L (σ ((η : B) : L)) :=
          mul_le_mul' le_rfl hge
    rw [hprod] at hgt
    exact lt_irrefl 1 hgt
  have hη_ne_one : ((η : B) : L) ≠ 1 := fun h1 ↦ by
    rw [h1, map_one] at hη_val_gt
    exact lt_irrefl 1 hη_val_gt
  have hε₁_P : 𝔓.valuation L ((ε₁ : B) : L) = 1 := by
    have h1 : 𝔓.valuation L ((ε₁ : B) : L) ≤ 1 := by
      have hmem : ((ε₁ : B) : L) ∈ OL := quadSubring_le_integralClosure p a b (ε₁ : B)
      exact 𝔓.valuation_le_one ⟨_, hmem⟩
    have h2 : 𝔓.valuation L (((ε₁⁻¹ : Bˣ) : B) : L) ≤ 1 := by
      have hmem : (((ε₁⁻¹ : Bˣ) : B) : L) ∈ OL :=
        quadSubring_le_integralClosure p a b ((ε₁⁻¹ : Bˣ) : B)
      exact 𝔓.valuation_le_one ⟨_, hmem⟩
    have hprod : 𝔓.valuation L ((ε₁ : B) : L) * 𝔓.valuation L (((ε₁⁻¹ : Bˣ) : B) : L) = 1 := by
      rw [← Valuation.map_mul]
      have hmul : ((ε₁ : B) : L) * (((ε₁⁻¹ : Bˣ) : B) : L) = 1 := by
        let εB : Bˣ := ε₁
        have hB : (εB : B) * ((εB⁻¹ : Bˣ) : B) = 1 := εB.mul_inv
        exact congrArg (fun z : B ↦ (z : L)) hB
      rw [hmul, map_one]
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have hprod_lt : 𝔓.valuation L ((ε₁ : B) : L) *
        𝔓.valuation L (((ε₁⁻¹ : Bˣ) : B) : L) < 1 := by
      calc 𝔓.valuation L ((ε₁ : B) : L) * 𝔓.valuation L (((ε₁⁻¹ : Bˣ) : B) : L)
          ≤ 𝔓.valuation L ((ε₁ : B) : L) * 1 := mul_le_mul' le_rfl h2
        _ = 𝔓.valuation L ((ε₁ : B) : L) := mul_one _
        _ < 1 := hlt
    rw [hprod] at hprod_lt
    exact lt_irrefl 1 hprod_lt
  have hη_P_lt : 𝔓.valuation L (((η : B) : L) - 1) < 1 := by
    have hpow : ((η : B) : L) = ((ε₁ : B) : L) ^ M := by simp [η]
    rw [hpow]
    refine val_pow_sub_one_lt_one_of_card_sub_one_dvd 𝔓 hε₁_P ?_
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hη_P_pos : 0 < 𝔓.valuation L (((η : B) : L) - 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hη_ne_one))
  have hη_other : ∀ w ∈ S_other,
      0 < w.valuation L (((η : B) : L) - 1) ∧ w.valuation L (((η : B) : L) - 1) < 1 := by
    intro w hw
    have hw_ne1' : w ≠ w₁' := (Finset.mem_erase.mp hw).1
    have hw_er1 : w ∈ SinfL.erase w₁ := (Finset.mem_erase.mp hw).2
    have hw_ne1 : w ≠ w₁ := (Finset.mem_erase.mp hw_er1).1
    have hw_u : algebraMap Ainf Oinf (infPolyUInf p) ∈ w.asIdeal :=
      hSinf_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hw_er1)
    have hε₁_w : w.valuation L ((ε₁ : B) : L) = 1 := by
      have hsq : w.valuation L ((ε₁ : B) : L) ^ 2 = 1 := by
        have hfix_ε := hfix w hw_u hw_ne1 hw_ne1' ((ε₁ : B) : L)
        rw [sq]
        calc w.valuation L ((ε₁ : B) : L) * w.valuation L ((ε₁ : B) : L)
            = w.valuation L ((ε₁ : B) : L) * w.valuation L (σ ((ε₁ : B) : L)) := by rw [hfix_ε]
          _ = w.valuation L (((ε₁ : B) : L) * σ ((ε₁ : B) : L)) := (Valuation.map_mul _ _ _).symm
          _ = 1 := by rw [hε₁_norm, map_one]
      exact eq_one_of_pow_eq_one_withZero (by omega) hsq
    refine ⟨zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hη_ne_one)), ?_⟩
    have hpow : ((η : B) : L) = ((ε₁ : B) : L) ^ M := by simp [η]
    rw [hpow]
    refine val_pow_sub_one_lt_one_of_card_sub_one_dvd w hε₁_w ?_
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hw) _
  -- Verify hypotheses of `interpretable_int_of_quadNormOneGroup`
  have hθ : θB ^ 2 + algebraMap D B a * θB + algebraMap D B b = 0 := by
    apply Subtype.ext
    have h := root_sq_eq (a : K) (b : K)
    change (θB : L) ^ 2 + algebraMap D L a * (θB : L) + algebraMap D L b = 0
    rw [IsScalarTower.algebraMap_apply D K L, IsScalarTower.algebraMap_apply D K L]
    exact h
  have hbasis := quadSubring_basis_bijective (D := D) (K := K) Subtype.val_injective a b
  have hdom := hdom_all M (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨hinj, hdvd⟩ := zpow_sub_one_dvd_iff_of_charP p (B := B) (L := L) (Oinf := Oinf)
    B.val.toRingHom Subtype.val_injective η w₁ w₁' (𝔓.valuation L) S_other
    hη_val_gt hη_w1'_lt hη_P_pos hη_P_lt hη_other
    (fun y ↦ 𝔓.valuation_le_one ⟨(y : L), quadSubring_le_integralClosure p a b y⟩)
    (fun y w h1 h1' hnot ↦ valuation_le_one_of_mem_polyClosure_of_notMem_uInf p inferInstance
      inferInstance w
      (fun hu ↦ hnot (Finset.mem_erase.mpr ⟨h1', Finset.mem_erase.mpr
        ⟨h1, hSinf_fin.mem_toFinset.mpr hu⟩⟩))
      (quadSubring_le_integralClosure p a b y))
    (fun y hall hlt ↦ by
      obtain ⟨yOinf, hyOinf⟩ :=
        HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Oinf) (K := L) (y : L) hall
      have hyOinf' : (y : L) ∈ Oinf := hyOinf ▸ yOinf.2
      exact eq_zero_of_mem_both_closures_of_valuation_lt_one p inferInstance inferInstance w₁
        (quadSubring_le_integralClosure p a b y) hyOinf' hlt)
  exact interpretable_int_of_quadNormOneGroup hθ hbasis hdom hinj hdvd

/-! ### Transfer from `integralClosure (Polynomial (ZMod p)) (FractionRing S)` to `S` -/

/-- Positive-characteristic AKNS interpretability theorem: for every prime `p` and every
commutative integral domain `S` that is finite over `Polynomial (ZMod p)` via an injective
homomorphism, the ring of integers $\mathbb{Z}$ is interpretable with parameters in `S`. -/
theorem interpretable_int_of_finite_over_poly_zmod (p : ℕ) [Fact p.Prime]
    (S : Type) [CommRing S] [IsDomain S] [Algebra (Polynomial (ZMod p)) S]
    (hinj : Function.Injective (algebraMap (Polynomial (ZMod p)) S))
    (hfin : Module.Finite (Polynomial (ZMod p)) S) :
    Interpretable Language.ring ℤ Language.ring S := by
  classical
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let K := FractionRing S
  have hAK_inj : Function.Injective ((algebraMap S K).comp (algebraMap A S)) :=
    (IsFractionRing.injective S K).comp hinj
  let φFK : F →+* K := IsFractionRing.lift hAK_inj
  let _ : Algebra F K := φFK.toAlgebra
  have htower_AFK : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap A K a = φFK (algebraMap A F a)
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A S K]
  let Ainf := infPolySubring p
  let _ : Algebra Ainf K := (φFK.comp Ainf.subtype).toAlgebra
  have htower_AinfFK : IsScalarTower Ainf F K := IsScalarTower.of_algebraMap_eq' rfl
  -- `K` is finite-dimensional over `F`
  have hfin_FK : FiniteDimensional F K := by
    have : Module.IsTorsionFree A S := Module.IsTorsionFree.of_smul_eq_zero fun a s h ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun ha ↦ hinj (ha.trans (map_zero _).symm)) id
    obtain ⟨T, hT⟩ := hfin.fg_top
    have hmem_span_S : ∀ s : S,
        algebraMap S K s ∈ Submodule.span F ((T.image (algebraMap S K)) : Set K) := by
      intro s
      have hs : s ∈ Submodule.span A (T : Set S) := hT.symm ▸ Submodule.mem_top
      induction hs using Submodule.span_induction with
      | mem t ht =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht))
      | zero => simp
      | add s₁ s₂ _ _ h₁ h₂ => simpa [map_add] using Submodule.add_mem _ h₁ h₂
      | smul a s _ hs =>
        have hsm : algebraMap S K (a • s) = (algebraMap A F a) • algebraMap S K s := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply A S K, IsScalarTower.algebraMap_apply A F K]
        rw [hsm]
        exact Submodule.smul_mem _ _ hs
    refine Module.Finite.of_fg_top ⟨T.image (algebraMap S K), top_unique fun x _ ↦ ?_⟩
    obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
    have ht_int : IsIntegral A t := Algebra.IsIntegral.isIntegral t
    let P : Polynomial A := minpoly A t
    have hP_eval : Polynomial.aeval t P = 0 := minpoly.aeval A t
    have hP_ne0 : P ≠ 0 := minpoly.ne_zero ht_int
    have hP_c0_ne : P.coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hQ_eval : t * Polynomial.aeval t Q = 0 := by
        have h := congrArg (Polynomial.aeval t) hQ
        simp only [hP_eval, map_mul, Polynomial.aeval_X] at h
        exact h.symm
      have hQt : Polynomial.aeval t Q = 0 := (mul_eq_zero.mp hQ_eval).resolve_left ht0
      have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hQ, h0, mul_zero])
      have hle : P.degree ≤ Q.degree := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hQ_ne0 hQt
      have hdeg_lt : Q.degree < P.degree := by
        rw [hQ, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hQ_ne0]
        exact_mod_cast (show Q.natDegree < 1 + Q.natDegree by omega)
      exact not_lt_of_ge hle hdeg_lt
    let u : S := -Polynomial.aeval t P.divX
    have htu : t * u = algebraMap A S (P.coeff 0) := by
      have hsplit : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
        ext n
        cases n with
        | zero => simp
        | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]
      have hev := congrArg (Polynomial.aeval t) hsplit
      rw [hP_eval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
      dsimp only [u]
      linear_combination hev
    have hc0F_ne : algebraMap A F (P.coeff 0) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr hP_c0_ne
    have hdiv_eq : algebraMap S K s / algebraMap S K t =
        (algebraMap A F (P.coeff 0))⁻¹ • algebraMap S K (s * u) := by
      have htK_ne : algebraMap S K t ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr ht0
      have hc0K_ne : algebraMap F K (algebraMap A F (P.coeff 0)) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F K).injective).mpr hc0F_ne
      rw [Algebra.smul_def, map_inv₀, map_mul]
      apply mul_right_cancel₀ htK_ne
      rw [div_mul_cancel₀ _ htK_ne]
      have htuK : algebraMap S K t * algebraMap S K u =
          algebraMap F K (algebraMap A F (P.coeff 0)) := by
        rw [← map_mul, htu, ← IsScalarTower.algebraMap_apply A S K,
          IsScalarTower.algebraMap_apply A F K]
      calc algebraMap S K s
          = (algebraMap F K (algebraMap A F (P.coeff 0)))⁻¹ *
              (algebraMap S K s * (algebraMap S K t * algebraMap S K u)) := by
            rw [htuK]; field_simp [hc0K_ne]
        _ = (algebraMap F K (algebraMap A F (P.coeff 0)))⁻¹ *
              (algebraMap S K s * algebraMap S K u) * algebraMap S K t := by ring
    rw [hdiv_eq]
    exact Submodule.smul_mem _ _ (hmem_span_S (s * u))
  -- Interpret `ℤ` in `D = integralClosure A K`
  let D := integralClosure A K
  have hZD : Interpretable Language.ring ℤ Language.ring D :=
    interpretable_int_integralClosure_polyZMod p (K := K)
  -- Embed `S ↪ D` and clear denominators of a finite `A`-generating set of `D`
  have hS_int : ∀ s : S, algebraMap S K s ∈ D := fun s ↦ by
    have hs : IsIntegral A s := Algebra.IsIntegral.isIntegral s
    exact hs.map (IsScalarTower.toAlgHom A S K)
  let ιSD : S →+* D :=
    { toFun := fun s ↦ ⟨algebraMap S K s, hS_int s⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun s₁ s₂ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun s₁ s₂ ↦ Subtype.ext (map_add _ _ _) }
  let _ : Algebra S D := ιSD.toAlgebra
  have hSD_inj : Function.Injective (algebraMap S D) := fun s₁ s₂ h ↦
    IsFractionRing.injective S K (congrArg Subtype.val h)
  have hS_noeth : IsNoetherianRing S := by
    have : IsNoetherian A S := isNoetherian_of_isNoetherianRing_of_finite A S
    exact isNoetherianRing_iff.mpr (isNoetherian_of_tower A this)
  have hD_fin : Module.Finite A D :=
    moduleFinite_integralClosure_of_ringEquiv_polyZMod p F (RingEquiv.refl A)
  obtain ⟨G, hG⟩ := hD_fin.fg_top
  have hden : ∀ g : D, ∃ num den : S, den ≠ 0 ∧
      algebraMap S K den * (g : K) = algebraMap S K num := by
    intro g
    obtain ⟨num, den, hden_mem, hdiv⟩ := IsFractionRing.div_surjective (A := S) (g : K)
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden_mem
    have hdenK : algebraMap S K den ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr hden0
    refine ⟨num, den, hden0, ?_⟩
    rw [← hdiv, mul_div_cancel₀ _ hdenK]
  let numG : D → S := fun g ↦ Classical.choose (hden g)
  let denG : D → S := fun g ↦ Classical.choose (Classical.choose_spec (hden g))
  have hdenG_spec : ∀ g : D, denG g ≠ 0 ∧
      algebraMap S K (denG g) * (g : K) = algebraMap S K (numG g) :=
    fun g ↦ Classical.choose_spec (Classical.choose_spec (hden g))
  let c : S := ∏ g ∈ G, denG g
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ (hdenG_spec g).1
  have hclear : ∀ d : D, ∃ s : S, algebraMap S D s = algebraMap S D c * d := by
    intro d
    have hd : d ∈ Submodule.span A (G : Set D) := hG.symm ▸ Submodule.mem_top
    induction hd using Submodule.span_induction with
    | mem g hg =>
      refine ⟨(∏ h ∈ G.erase g, denG h) * numG g, Subtype.ext ?_⟩
      change algebraMap S K ((∏ h ∈ G.erase g, denG h) * numG g) = algebraMap S K c * (g : K)
      rw [map_mul, ← (hdenG_spec g).2, ← mul_assoc, ← map_mul,
        mul_comm (∏ h ∈ G.erase g, denG h), Finset.mul_prod_erase G denG hg]
    | zero => exact ⟨0, by simp⟩
    | add d₁ d₂ _ _ h₁ h₂ =>
      rcases h₁ with ⟨s₁, hs₁⟩
      rcases h₂ with ⟨s₂, hs₂⟩
      exact ⟨s₁ + s₂, by rw [map_add, hs₁, hs₂, mul_add]⟩
    | smul a d _ hd =>
      rcases hd with ⟨s, hs⟩
      refine ⟨algebraMap A S a * s, Subtype.ext ?_⟩
      have hsK : algebraMap S K s = algebraMap S K c * (d : K) := congrArg Subtype.val hs
      change algebraMap S K (algebraMap A S a * s) = algebraMap S K c * (a • (d : K))
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A S K, hsK]
      ring
  exact hZD.trans (interpretable_overring_of_mul_subset hSD_inj hc_ne hclear)

end FirstOrder.Ring
