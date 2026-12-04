module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ModularPolynomialVelu

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Kronecker's Congruence and Full Vélu Factorization of `Φ_p(X, Y)`

For every rational prime `p`, this module establishes two classical properties of the modular
polynomial `modularPolynomial p hp : (ℤ[X])[X]`:

1. **Kronecker's congruence** (`modularPolynomial_mod_prime`):
   `(modularPolynomial p hp).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =`
   `(X - C (X ^ p)) * (X ^ p - C X)`.
   The proof reduces the formal cyclotomic `q`-expansion factorization over `𝓞(CycloField p)`
   modulo a maximal ideal lying above `(p)` (where `ζ_p ≡ 1`) and applies the characteristic-`p`
   Frobenius identity `g ^ p = expand p g` on integer-coefficient Laurent series.
2. **Complete Vélu factorization** (`prod_X_sub_veluCurve_j_eq_modularPolynomial`):
   for any field `K` admitting a complex embedding `ι : K →+* ℂ`, any elliptic curve `W / K`,
   and any `p + 1` distinct order-`p` subgroups `H : α → AddSubgroup (W⁄K).toAffine.Point`,
   `∏ a : α, (X - C (Affine.veluCurve W.toAffine (H a)).j) =`
   `(modularPolynomial p hp).map (Polynomial.aeval W.j).toRingHom`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley (2013), Theorem 11.18.
* S. Lang, *Elliptic Functions*, 2nd ed., GTM **112**, Springer (1987), Ch. 5, §2.
-/

public section

noncomputable section

open Complex Filter Matrix Polynomial Topology UpperHalfPlane WeierstrassCurve
open TauCeti TauCeti.ModularForm
open scoped LaurentSeries MatrixGroups NumberField PowerSeries Real

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 1: Characteristic-`p` Frobenius on Integer-Coefficient Laurent Series -/

section LaurentFrobenius

private theorem pow_coeff_eq_of_coeff_eq_le {k : Type*} [CommRing k]
    {g₁ g₂ : PowerSeries k} {N : ℕ} (h : ∀ i ≤ N, g₁.coeff i = g₂.coeff i) :
    ∀ e : ℕ, ∀ m ≤ N, (g₁ ^ e).coeff m = (g₂ ^ e).coeff m := by
  intro e
  induction e with
  | zero => intro m _; simp
  | succ e ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hadd : pq.1 + pq.2 = m := by simpa using hpq
    rw [ih pq.1 (by omega), h pq.2 (by omega)]

private theorem intCast_pow_prime_eq {k : Type*} [CommRing k] {p : ℕ} (hp : p.Prime) [CharP k p]
    (a : ℤ) : ((a : k) ^ p) = (a : k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (a : k) = ZMod.castHom (dvd_refl p) k (a : ZMod p) := by simp
  rw [hcast, ← map_pow, ZMod.pow_card]

private theorem finset_sum_pow_prime {k : Type*} [CommRing k] {p : ℕ} (hp : p.Prime) [CharP k p]
    {ι : Type*} (s : Finset ι) (f : ι → k) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

private theorem powerSeries_map_int_pow_prime {k : Type*} [CommRing k] {p : ℕ} (hp : p.Prime)
    [CharP k p] (f : PowerSeries ℤ) :
    (PowerSeries.map (Int.castRingHom k) f) ^ p =
      PowerSeries.expand p hp.ne_zero (PowerSeries.map (Int.castRingHom k) f) := by
  have : Fact p.Prime := ⟨hp⟩
  set fk : PowerSeries k := PowerSeries.map (Int.castRingHom k) f
  ext N
  let q : k[X] := fk.trunc (N + 1)
  have hq_coeff : ∀ i ≤ N, fk.coeff i = (q : PowerSeries k).coeff i := fun i hi ↦ by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [show i < N + 1 by omega]
  rw [pow_coeff_eq_of_coeff_eq_le hq_coeff p N le_rfl]
  have hq_pow : ((q : PowerSeries k) ^ p).coeff N = (q ^ p).coeff N := by
    rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [hq_pow]
  have hq_sum : q = ∑ i ∈ Finset.range (N + 1), C (fk.coeff i) * X ^ i := by
    ext n
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n < N + 1
    · rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
        Finset.sum_eq_single n (fun i _ hne ↦ by simp [Ne.symm hne])
          (fun h ↦ absurd (Finset.mem_range.mpr hn) h)]
      simp
    · rw [PowerSeries.coeff_trunc, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i < N + 1 := Finset.mem_range.mp hi
      simp [show n ≠ i by omega]
  have hqp : q ^ p = ∑ i ∈ Finset.range (N + 1), C (fk.coeff i) * X ^ (p * i) := by
    conv_lhs => rw [hq_sum]
    rw [finset_sum_pow_prime hp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm i p]
    congr 2
    change ((f.coeff i : ℤ) : k) ^ p = ((f.coeff i : ℤ) : k)
    exact intCast_pow_prime_eq hp (f.coeff i)
  rw [hqp, Polynomial.finsetSum_coeff, PowerSeries.coeff_expand]
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    have hm_lt : m < N + 1 := by
      have hp1 : 1 ≤ p := hp.one_le
      nlinarith
    rw [Finset.sum_eq_single m
      (fun i _ hne ↦ by
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr]
        intro heq; exact absurd (Nat.eq_of_mul_eq_mul_left hp.pos (heq.symm.trans hm)) hne)
      (fun h ↦ absurd (Finset.mem_range.mpr hm_lt) h)]
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hm,
      Nat.mul_div_cancel_left m hp.pos]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr]
    intro heq
    exact absurd ⟨i, heq⟩ hdvd

/-- **Frobenius on integer-coefficient Laurent series**: in characteristic `p`, raising the
reduction of `g ∈ ℤ⸨X⸩` to the `p`-th power expands its variable `X ↦ X ^ p`. -/
theorem hahnSeries_map_int_pow_prime {k : Type*} [CommRing k] {p : ℕ} (hp : p.Prime) [CharP k p]
    (g : ℤ⸨X⸩) :
    (HahnSeries.mapRingHom (Int.castRingHom k) g) ^ p =
      LaurentSeries.expand k ⟨p, hp.pos⟩ (HahnSeries.mapRingHom (Int.castRingHom k) g) := by
  by_cases hg : g = 0
  · subst hg; simp [zero_pow hp.ne_zero]
  set m : ℤ := g.order
  let f : PowerSeries ℤ := PowerSeries.mk fun n ↦ g.coeff (m + n)
  have hg_eq : g = HahnSeries.single m (1 : ℤ) * (f : ℤ⸨X⸩) := by
    ext n
    rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
    split_ifs with hlt
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    · simp only [f, PowerSeries.coeff_mk]
      congr 1; omega
  have hmap_single : HahnSeries.mapRingHom (Int.castRingHom k) (HahnSeries.single m (1 : ℤ)) =
      HahnSeries.single m (1 : k) := by
    ext n
    rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    split_ifs <;> simp
  have hmap_coe : HahnSeries.mapRingHom (Int.castRingHom k) (f : ℤ⸨X⸩) =
      ((PowerSeries.map (Int.castRingHom k) f : PowerSeries k) : k⸨X⸩) := by
    ext n
    rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe]
    split_ifs with hlt
    · simp
    · simp [PowerSeries.coeff_map]
  let dp : ℕ+ := ⟨p, hp.pos⟩
  have hexp_s : (HahnSeries.single m (1 : k)) ^ p =
      LaurentSeries.expand k dp (HahnSeries.single m (1 : k)) := by
    rw [HahnSeries.single_pow, one_pow]
    ext n
    by_cases hd : (dp : ℤ) ∣ n
    · obtain ⟨r, rfl⟩ := hd
      rw [LaurentSeries.coeff_expand_mul, HahnSeries.coeff_single, HahnSeries.coeff_single]
      have hmul : (dp : ℤ) * r = p • m ↔ r = m := by
        simp only [dp, PNat.mk_coe, nsmul_eq_mul]
        exact ⟨fun h ↦ mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) h,
          fun h ↦ congrArg _ h⟩
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hmul.mp h1) h2
      · exact absurd (hmul.mpr h2) h1
      · rfl
    · rw [LaurentSeries.coeff_expand_of_not_dvd dp _ hd, HahnSeries.coeff_single]
      split_ifs with hEq
      · exact absurd ⟨m, hEq.trans (by simp [dp])⟩ hd
      · rfl
  rw [hg_eq, map_mul, map_mul, mul_pow, hmap_single, hexp_s, hmap_coe, ← map_pow,
    powerSeries_map_int_pow_prime hp f]
  change LaurentSeries.expand k dp (HahnSeries.single m (1 : k)) *
      ((PowerSeries.expand p hp.ne_zero (PowerSeries.map (Int.castRingHom k) f) : PowerSeries k) :
        k⸨X⸩) =
    LaurentSeries.expand k dp (HahnSeries.single m (1 : k)) *
      LaurentSeries.expand k dp ((PowerSeries.map (Int.castRingHom k) f : PowerSeries k) : k⸨X⸩)
  rw [LaurentSeries.expand_coe]
  rfl

private theorem expand_mul_pnat {R : Type*} [CommRing R] (d₁ d₂ : ℕ+) (f : R⸨X⸩) :
    LaurentSeries.expand R (d₁ * d₂) f =
      LaurentSeries.expand R d₁ (LaurentSeries.expand R d₂ f) := by
  ext n
  by_cases h1 : (d₁ : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := h1
    rw [LaurentSeries.coeff_expand_mul]
    by_cases h2 : (d₂ : ℤ) ∣ m
    · obtain ⟨k, rfl⟩ := h2
      rw [LaurentSeries.coeff_expand_mul, ← mul_assoc]
      have hd : ((d₁ * d₂ : ℕ+) : ℤ) = (d₁ : ℤ) * (d₂ : ℤ) := by simp
      rw [← hd, LaurentSeries.coeff_expand_mul]
    · rw [LaurentSeries.coeff_expand_of_not_dvd d₂ _ h2,
        LaurentSeries.coeff_expand_of_not_dvd (d₁ * d₂)]
      rintro ⟨k, hk⟩
      have hd : ((d₁ * d₂ : ℕ+) : ℤ) = (d₁ : ℤ) * (d₂ : ℤ) := by simp
      rw [hd, mul_assoc] at hk
      exact h2 ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr d₁.ne_zero) hk⟩
  · rw [LaurentSeries.coeff_expand_of_not_dvd d₁ _ h1,
      LaurentSeries.coeff_expand_of_not_dvd (d₁ * d₂)]
    rintro ⟨k, hk⟩
    have hd : ((d₁ * d₂ : ℕ+) : ℤ) = (d₁ : ℤ) * (d₂ : ℤ) := by simp
    rw [hd, mul_assoc] at hk
    exact h1 ⟨(d₂ : ℤ) * k, hk⟩

end LaurentFrobenius

/-! ### Section 2: Kronecker's Congruence `Φ_p(X, Y) ≡ (Y - X^p)(Y^p - X) (mod p)` -/

section KroneckerCongruence

private theorem coeff_X_mul_eq' {R : Type*} [Semiring R] (p : R[X]) (k : ℕ) :
    (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  cases k <;> simp

private theorem meromorphicAt_coeff_prod' {h : ℝ} {ι : Type*} (s : Finset ι) (a : ι → ℍ → ℂ)
    (ha : ∀ i ∈ s, MeromorphicAt (cuspFunction h (a i)) 0) (k : ℕ) :
    MeromorphicAt (cuspFunction h fun τ : ℍ ↦ (∏ i ∈ s, (X - C (a i τ))).coeff k) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion h
          (fun τ : ℍ ↦ (∏ i ∈ s, (X - C (a i τ))).coeff k) =
        (∏ i ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a i)))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    by_cases hk : k = 0
    · subst hk; exact ⟨by simp, by simp⟩
    · have h0 : (1 : ℂ[X]).coeff k = 0 := by simp [Polynomial.coeff_one, hk]
      have h0' : (1 : (ℂ⸨X⸩)[X]).coeff k = 0 := by simp [Polynomial.coeff_one, hk]
      exact ⟨by simp [h0], by simp [h0, h0']⟩
  | insert i s hi ih =>
    have ha_i : MeromorphicAt (cuspFunction h (a i)) 0 := ha i (Finset.mem_insert_self i s)
    have ha_s : ∀ j ∈ s, MeromorphicAt (cuspFunction h (a j)) 0 :=
      fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hcoeff_eq (τ : ℍ) :
        (∏ j ∈ insert i s, (X - C (a j τ))).coeff k =
          (if k = 0 then 0 else (∏ j ∈ s, (X - C (a j τ))).coeff (k - 1)) -
            a i τ * (∏ j ∈ s, (X - C (a j τ))).coeff k := by
      rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, coeff_X_mul_eq',
        Polynomial.coeff_C_mul]
    have hcoeff_L :
        (∏ j ∈ insert i s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a j)))).coeff k =
          (if k = 0 then 0
            else (∏ j ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a j)))).coeff
              (k - 1)) -
            TauCeti.UpperHalfPlane.laurentQExpansion h (a i) *
              (∏ j ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a j)))).coeff k := by
      rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, coeff_X_mul_eq',
        Polynomial.coeff_C_mul]
    simp_rw [hcoeff_eq]
    rw [hcoeff_L]
    obtain ⟨hm_k, hl_k⟩ := ih ha_s k
    have hprod_m : MeromorphicAt (cuspFunction h fun τ ↦
        a i τ * (∏ j ∈ s, (X - C (a j τ))).coeff k) 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul ha_i hm_k
    have hprod_l : TauCeti.UpperHalfPlane.laurentQExpansion h
        (fun τ ↦ a i τ * (∏ j ∈ s, (X - C (a j τ))).coeff k) =
        TauCeti.UpperHalfPlane.laurentQExpansion h (a i) *
          (∏ j ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a j)))).coeff k :=
      (TauCeti.UpperHalfPlane.laurentQExpansion_mul ha_i hm_k).trans (by rw [hl_k])
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte]
      have hm0 : MeromorphicAt (cuspFunction h fun _ : ℍ ↦ (0 : ℂ)) 0 :=
        TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 0
      refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hm0 hprod_m, ?_⟩
      refine (TauCeti.UpperHalfPlane.laurentQExpansion_sub hm0 hprod_m).trans ?_
      rw [show (fun _ : ℍ ↦ (0 : ℂ)) = 0 from rfl, TauCeti.UpperHalfPlane.laurentQExpansion_zero,
        hprod_l]
    · simp only [hk, ↓reduceIte]
      obtain ⟨hm_prev, hl_prev⟩ := ih ha_s (k - 1)
      refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hm_prev hprod_m, ?_⟩
      exact (TauCeti.UpperHalfPlane.laurentQExpansion_sub hm_prev hprod_m).trans
        (by rw [hl_prev, hprod_l])

private theorem meromorphicAt_cuspFunction_aeval_j (Q : ℤ[X]) :
    MeromorphicAt (cuspFunction 1 fun τ : ℍ ↦ aeval (j τ) Q) 0 := by
  have hj_mer : MeromorphicAt (cuspFunction 1 j) 0 := by
    have h1 := TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq one_pos 1 j
    simp only [pow_one] at h1
    have heq : cuspFunction 1 j =ᶠ[𝓝[≠] 0]
        fun q ↦ q⁻¹ * cuspFunction 1 (fun τ ↦ Function.Periodic.qParam 1 τ * j τ) q := by
      filter_upwards [h1, self_mem_nhdsWithin] with q hq1 hq0
      rw [hq1, inv_mul_cancel_left₀ hq0]
    exact (analyticAt_id.meromorphicAt.inv.mul
      analyticAt_cuspFunction_qParam_mul_j.meromorphicAt).congr heq.symm
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    have heq : (fun τ : ℍ ↦ aeval (j τ) (P₁ + P₂)) =
        fun τ : ℍ ↦ aeval (j τ) P₁ + aeval (j τ) P₂ := funext fun τ ↦ map_add _ _ _
    rw [heq]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add h₁ h₂
  | monomial n c =>
    have heq : (fun τ : ℍ ↦ aeval (j τ) (Polynomial.monomial n c)) =
        fun τ : ℍ ↦ (c : ℂ) * j τ ^ n := funext fun τ ↦ by simp [Polynomial.aeval_monomial]
    rw [heq]
    have hpow : ∀ m : ℕ, MeromorphicAt (cuspFunction 1 fun τ : ℍ ↦ j τ ^ m) 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (fun τ : ℍ ↦ j τ ^ (m + 1)) = fun τ : ℍ ↦ j τ ^ m * j τ :=
          funext fun τ ↦ pow_succ (j τ) m
        rw [hstep]
        exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul ih hj_mer
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (c : ℂ)) (hpow n)

private theorem injective_eval₂_of_neg_orderTop {k₀ : Type*} [Field k₀] {p : ℕ} (hp : p.Prime)
    [CharP k₀ p] {J' : k₀⸨X⸩} {s : ℕ} (hs : 0 < s)
    (hord : J'.orderTop = (-(s : ℤ) : ℤ)) (hlead : J'.coeff (-(s : ℤ)) = 1) :
    Function.Injective
      (Polynomial.eval₂RingHom (HahnSeries.C.comp (ZMod.castHom (dvd_refl p) k₀)) J') := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  set d := P.natDegree
  have hP_eval :
      Polynomial.eval₂RingHom (HahnSeries.C.comp (ZMod.castHom (dvd_refl p) k₀)) J' P =
        ∑ m ∈ Finset.range (d + 1),
          HahnSeries.C (ZMod.castHom (dvd_refl p) k₀ (P.coeff m)) * J' ^ m := by
    change Polynomial.eval₂ (HahnSeries.C.comp (ZMod.castHom (dvd_refl p) k₀)) J' P = _
    rw [Polynomial.eval₂_eq_sum_range]
    rfl
  have hpow_ord : ∀ m : ℕ, ((-(m * s : ℕ) : ℤ) : WithTop ℤ) ≤ (J' ^ m).orderTop := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hsum : ((-((m + 1) * s : ℕ) : ℤ) : WithTop ℤ) =
          ((-(m * s : ℕ) : ℤ) : WithTop ℤ) + ((-(s : ℤ) : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add]; congr 1; push_cast; ring
      rw [hsum]
      exact (add_le_add ih hord.ge).trans HahnSeries.orderTop_add_le_mul
  have hpow_lead : ∀ m : ℕ, (J' ^ m).coeff (-(m * s : ℕ) : ℤ) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, HahnSeries.coeff_mul]
      have hsingle : ∀ q ∈ Finset.antidiagonal (J' ^ m).isPWO_support J'.isPWO_support
          (-((m + 1) * s : ℕ) : ℤ), q = ((-(m * s : ℕ) : ℤ), -(s : ℤ)) := by
        intro q hq
        obtain ⟨hq1, hq2, hq_add⟩ := Finset.mem_antidiagonal.mp hq
        have h1 : (-(m * s : ℕ) : ℤ) ≤ q.1 :=
          WithTop.coe_le_coe.mp ((hpow_ord m).trans (HahnSeries.orderTop_le_of_coeff_ne_zero hq1))
        have h2 : -(s : ℤ) ≤ q.2 :=
          WithTop.coe_le_coe.mp (hord.ge.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hq2))
        have heq : (-(m * s : ℕ) : ℤ) + -(s : ℤ) = -((m + 1) * s : ℕ) := by push_cast; ring
        exact Prod.ext (by omega) (by omega)
      have hmem : ((-(m * s : ℕ) : ℤ), -(s : ℤ)) ∈
          Finset.antidiagonal (J' ^ m).isPWO_support J'.isPWO_support
            (-((m + 1) * s : ℕ) : ℤ) := by
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by push_cast; ring⟩
        · rw [HahnSeries.mem_support, ih]; exact one_ne_zero
        · rw [HahnSeries.mem_support, hlead]; exact one_ne_zero
      rw [Finset.sum_eq_single ((-(m * s : ℕ) : ℤ), -(s : ℤ))
        (fun q hq hne ↦ absurd (hsingle q hq) hne) (fun h ↦ absurd hmem h), ih, hlead, mul_one]
  have hcoeff := congrArg (fun f : k₀⸨X⸩ ↦ f.coeff (-(d * s : ℕ) : ℤ)) hP
  rw [hP_eval, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff
  have hterm : ∀ m ∈ Finset.range (d + 1),
      (HahnSeries.C (ZMod.castHom (dvd_refl p) k₀ (P.coeff m)) * J' ^ m).coeff
          (-(d * s : ℕ) : ℤ) =
        if m = d then ZMod.castHom (dvd_refl p) k₀ (P.coeff d) else 0 := by
    intro m hm
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    split_ifs with hmd
    · subst hmd; rw [hpow_lead, mul_one]
    · have hm_lt : m < d := by have := Finset.mem_range.mp hm; omega
      have hlt : ((-(d * s : ℕ) : ℤ) : WithTop ℤ) < (J' ^ m).orderTop := by
        refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) (hpow_ord m)
        have hms : m * s < d * s := Nat.mul_lt_mul_of_pos_right hm_lt hs
        omega
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (d + 1)) d,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h)] at hcoeff
  have : Fact p.Prime := ⟨hp⟩
  have hlc0 : P.leadingCoeff = 0 :=
    (ZMod.castHom (dvd_refl p) k₀).injective (by rw [map_zero]; exact hcoeff)
  exact hP0 (Polynomial.leadingCoeff_eq_zero.mp hlc0)

private theorem modularPolynomial_qExpansion_complex {p : ℕ} (hp : p.Prime) :
    let dp : ℕ+ := ⟨p, hp.pos⟩
    let JC : ℂ⸨X⸩ := TauCeti.UpperHalfPlane.laurentQExpansion 1 j
    (modularPolynomial p hp).map
        (Polynomial.eval₂RingHom (HahnSeries.C.comp (Int.castRingHom ℂ))
          (LaurentSeries.expand ℂ dp JC)) =
      (X - C (LaurentSeries.expand ℂ (dp * dp) JC)) *
        ∏ b : Fin p, (X - C (laurentRescale (expZetaUnit p ^ (b : ℕ)) JC)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let dp : ℕ+ := ⟨p, hp.pos⟩
  let d2 : ℕ+ := dp * dp
  let JC : ℂ⸨X⸩ := TauCeti.UpperHalfPlane.laurentQExpansion 1 j
  let PC : (ℂ⸨X⸩)[X] :=
    (X - C (LaurentSeries.expand ℂ d2 JC)) *
      ∏ b : Fin p, (X - C (laurentRescale (expZetaUnit p ^ (b : ℕ)) JC))
  ext k
  rw [Polynomial.coeff_map]
  set Q := (modularPolynomial p hp).coeff k
  have hfun : (fun τ : ℍ ↦ aeval (j τ) Q) =
      fun τ : ℍ ↦ (cyclicIsogenyPolynomial p j τ).coeff k := by
    funext τ
    have h := congrArg (fun P : ℂ[X] ↦ P.coeff k) (map_aeval_j_modularPolynomial hp τ)
    simpa [Polynomial.coeff_map, Q] using h
  have hper : Function.Periodic ((fun τ : ℍ ↦ aeval (j τ) Q) ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      have hj1 : j ((1 : ℝ) +ᵥ τ) = j τ := by
        rw [← modular_T_smul]; exact j_smul_SL2Z ModularGroup.T τ
      rw [hj1]
  have hmer1 : MeromorphicAt (cuspFunction 1 fun τ : ℍ ↦ aeval (j τ) Q) 0 :=
    meromorphicAt_cuspFunction_aeval_j Q
  have hLHS : TauCeti.UpperHalfPlane.laurentQExpansion (p : ℝ) (fun τ : ℍ ↦ aeval (j τ) Q) =
      Polynomial.eval₂RingHom (HahnSeries.C.comp (Int.castRingHom ℂ))
        (LaurentSeries.expand ℂ dp JC) Q := by
    have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul (h := 1) hper hmer1 dp
    simp only [mul_one] at hexp
    change TauCeti.UpperHalfPlane.laurentQExpansion (p : ℝ) _ = _ at hexp
    rw [hexp, Polynomial.laurentQExpansion_aeval_j]
    change (LaurentSeries.expand ℂ dp).toRingHom
        (Polynomial.eval₂ (HahnSeries.C.comp (Int.castRingHom ℂ)) JC Q) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    ext n; simp
  have hRHS : TauCeti.UpperHalfPlane.laurentQExpansion (p : ℝ)
      (fun τ : ℍ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) = PC.coeff k := by
    let idx : Finset (Option (Fin p)) := Finset.univ
    let a : Option (Fin p) → ℍ → ℂ :=
      Option.elim' (fun τ ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (scaleRep p) • τ))
        (fun b τ ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (shiftRep p b) • τ))
    have hceq : (fun τ : ℍ ↦ (cyclicIsogenyPolynomial p j τ).coeff k) =
        fun τ : ℍ ↦ (∏ i ∈ idx, (X - C (a i τ))).coeff k := by
      funext τ; dsimp only [idx]; rw [cyclicIsogenyPolynomial_prime_eq hp, Fintype.prod_option]
      rfl
    have hPCeq : PC = ∏ i ∈ idx,
        (X - C (TauCeti.UpperHalfPlane.laurentQExpansion (p : ℝ) (a i))) := by
      dsimp only [idx, PC]; rw [Fintype.prod_option]
      congr 1
      · congr 2; exact laurentQExpansion_j_scale.2.symm
      · refine Finset.prod_congr rfl fun b _ ↦ ?_
        congr 2; exact (laurentQExpansion_j_shift b).2.symm
    have ha_mer : ∀ i ∈ idx, MeromorphicAt (cuspFunction (p : ℝ) (a i)) 0 := by
      rintro (none | b) _
      · exact laurentQExpansion_j_scale.1
      · exact (laurentQExpansion_j_shift b).1
    rw [hceq, hPCeq]
    exact (meromorphicAt_coeff_prod' idx a ha_mer k).2
  rw [← hLHS, hfun, hRHS]

/-- **Kronecker's Congruence**: for every rational prime `p`, reducing the classical modular
polynomial `Φ_p(X, Y) ∈ ℤ[X][Y]` modulo `p` yields `(Y - X ^ p) * (Y ^ p - X)`. -/
theorem modularPolynomial_mod_prime {p : ℕ} (hp : p.Prime) :
    (modularPolynomial p hp).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (X - C (X ^ p)) * (X ^ p - C X) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  -- Step 1: Embed `𝓞(CycloField p) →+* ℂ` sending `ζ ↦ exp(2πi/p)`.
  let K := CycloField p
  let ζK : K := IsCyclotomicExtension.zeta p ℚ K
  have hζK : IsPrimitiveRoot ζK p := IsCyclotomicExtension.zeta_spec p ℚ K
  have hExp : IsPrimitiveRoot (expZetaUnit p : ℂ) p := by
    rw [coe_expZetaUnit]; exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  have hlift_hy :
      Polynomial.aeval (expZetaUnit p : ℂ) (minpoly ℚ (hζK.powerBasis ℚ).gen) = 0 := by
    rw [hζK.powerBasis_gen ℚ, ← hζK.minpoly_eq_cyclotomic_of_irreducible hirr,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hExp.isRoot_cyclotomic hp.pos
  let ιK : K →ₐ[ℚ] ℂ := (hζK.powerBasis ℚ).lift (expZetaUnit p : ℂ) hlift_hy
  have hιK_ζ : ιK ζK = (expZetaUnit p : ℂ) := by
    dsimp only [ιK]
    simpa [hζK.powerBasis_gen ℚ] using (hζK.powerBasis ℚ).lift_gen (expZetaUnit p : ℂ) hlift_hy
  let ζO : 𝓞 K := ⟨ζK, hζK.isIntegral hp.pos⟩
  have hζO_u : IsUnit ζO := isUnit_iff_exists_inv.mpr ⟨ζO ^ (p - 1), by
    apply Subtype.ext
    change ζK * ζK ^ (p - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel hp.pos, hζK.pow_eq_one]⟩
  let uO : (𝓞 K)ˣ := hζO_u.unit
  let ιO : 𝓞 K →+* ℂ := ιK.toRingHom.comp (algebraMap (𝓞 K) K)
  have hιO_inj : Function.Injective ιO :=
    ιK.toRingHom.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have hιO_uO : Units.map ιO.toMonoidHom uO = expZetaUnit p := Units.ext hιK_ζ
  -- Step 2: Lift the complex `q`-expansion identity to `𝓞 K`.
  let dp : ℕ+ := ⟨p, hp.pos⟩
  let d2 : ℕ+ := dp * dp
  let JO : (𝓞 K)⸨X⸩ := HahnSeries.mapRingHom (Int.castRingHom (𝓞 K)) jIntLaurentSeries
  let JC : ℂ⸨X⸩ := TauCeti.UpperHalfPlane.laurentQExpansion 1 j
  let PO : ((𝓞 K)⸨X⸩)[X] :=
    (X - C (LaurentSeries.expand (𝓞 K) d2 JO)) *
      ∏ b : Fin p, (X - C (laurentRescale (uO ^ (b : ℕ)) JO))
  have hmap_JO : HahnSeries.mapRingHom ιO JO = JC := by
    dsimp only [JC]; rw [← mapRingHom_jIntLaurentSeries]; ext n; simp [JO]
  have hΦ_eq_PO : (modularPolynomial p hp).map
      (Polynomial.eval₂RingHom (HahnSeries.C.comp (Int.castRingHom (𝓞 K)))
        (LaurentSeries.expand (𝓞 K) dp JO)) = PO := by
    apply Polynomial.map_injective (HahnSeries.mapRingHom ιO)
      (HahnSeries.mapRingHom_injective hιO_inj)
    have hPO_map : PO.map (HahnSeries.mapRingHom ιO) =
        (X - C (LaurentSeries.expand ℂ d2 JC)) *
          ∏ b : Fin p, (X - C (laurentRescale (expZetaUnit p ^ (b : ℕ)) JC)) := by
      dsimp only [PO]
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_prod, mapRingHom_expand, hmap_JO]
      congr 1
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mapRingHom_laurentRescale,
        hmap_JO, map_pow, hιO_uO]
    rw [hPO_map, Polynomial.map_map, ← modularPolynomial_qExpansion_complex hp]
    congr 1
    apply Polynomial.ringHom_ext
    · intro n; ext m; simp
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_X, mapRingHom_expand, hmap_JO]
  -- Step 3: Reduce modulo a maximal ideal `𝔪` of `𝓞 K` lying over `(p)`.
  have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by simpa)).irreducible
  obtain ⟨𝔪, h𝔪_max, h𝔪_over⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := ℤ) (S := 𝓞 K) (Ideal.span {(p : ℤ)})
      (fun x hx ↦ by
        rw [RingHom.mem_ker] at hx
        have hx0 : x = 0 := Int.cast_injective (hx.trans (Int.cast_zero (R := 𝓞 K)).symm)
        exact hx0.symm ▸ Ideal.zero_mem _)
  let k₀ := 𝓞 K ⧸ 𝔪
  let π₀ : 𝓞 K →+* k₀ := Ideal.Quotient.mk 𝔪
  let _ : Field k₀ := Ideal.Quotient.field 𝔪
  have hp_zero : (p : k₀) = 0 := by
    have hp_mem : ((p : ℤ) : 𝓞 K) ∈ 𝔪 := by
      have h1 : (p : ℤ) ∈ Ideal.under ℤ 𝔪 := h𝔪_over.symm ▸ Ideal.subset_span rfl
      exact h1
    rw [← Int.cast_natCast, ← map_intCast π₀]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp_mem
  have : CharP k₀ p := ⟨fun n ↦ by
    constructor
    · intro hn
      by_contra hndvd
      have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hndvd
      have h1 : (1 : k₀) = 0 := by
        have hbez : (Nat.gcdA p n : ℤ) * (p : ℤ) + (Nat.gcdB p n : ℤ) * (n : ℤ) = 1 := by
          have := Nat.gcd_eq_gcd_ab p n
          rw [hcop.gcd_eq_one, Nat.cast_one] at this
          linarith
        have hc := congrArg (Int.cast : ℤ → k₀) hbez
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, hp_zero, hn,
          mul_zero, add_zero] at hc
        exact hc.symm
      exact one_ne_zero h1
    · rintro ⟨m, rfl⟩; rw [Nat.cast_mul, hp_zero, zero_mul]⟩
  have hπ₀_ζ : π₀ ζO = 1 := by
    have hpow : (π₀ ζO - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← map_pow]
      have h1 : ζO ^ p = 1 := Subtype.ext (by change ζK ^ p = 1; exact hζK.pow_eq_one)
      rw [h1, map_one, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
  have hπ₀_uO : Units.map π₀.toMonoidHom uO = 1 := Units.ext hπ₀_ζ
  -- Step 4: Map `hΦ_eq_PO` along `HahnSeries.mapRingHom π₀` and simplify both sides.
  let Jk₀ : k₀⸨X⸩ := HahnSeries.mapRingHom (Int.castRingHom k₀) jIntLaurentSeries
  let J' : k₀⸨X⸩ := LaurentSeries.expand k₀ dp Jk₀
  have hmap_JO_k₀ : HahnSeries.mapRingHom π₀ JO = Jk₀ := by
    ext n; simp [JO, Jk₀]
  have hJ'_pow : J' ^ p = LaurentSeries.expand k₀ d2 Jk₀ := by
    have h1 : J' = HahnSeries.mapRingHom (Int.castRingHom k₀)
        (LaurentSeries.expand ℤ dp jIntLaurentSeries) := by
      simp [J', Jk₀, mapRingHom_expand]
    rw [h1, hahnSeries_map_int_pow_prime hp, ← h1]
    exact (expand_mul_pnat dp dp Jk₀).symm
  have hJk₀_pow : Jk₀ ^ p = J' := hahnSeries_map_int_pow_prime hp jIntLaurentSeries
  have : CharP (k₀⸨X⸩) p := ⟨fun n ↦ by
    constructor
    · intro hn
      have h0 := congrArg (fun f : k₀⸨X⸩ ↦ f.coeff 0) hn
      rw [show (n : k₀⸨X⸩) = HahnSeries.C (n : k₀) from (map_natCast HahnSeries.C n).symm,
        HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0
      exact (CharP.cast_eq_zero_iff k₀ p n).mp h0
    · intro hdvd
      rw [show (n : k₀⸨X⸩) = HahnSeries.C (n : k₀) from (map_natCast HahnSeries.C n).symm,
        (CharP.cast_eq_zero_iff k₀ p n).mpr hdvd, map_zero]⟩
  have hPO_red : PO.map (HahnSeries.mapRingHom π₀) =
      (X - C (J' ^ p)) * (X ^ p - C J') := by
    dsimp only [PO]
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, mapRingHom_expand, hmap_JO_k₀, ← hJ'_pow]
    congr 1
    have hres1 : laurentRescale (1 : k₀ˣ) Jk₀ = Jk₀ := by
      ext n; simp [coeff_laurentRescale]
    have hterm : ∀ b : Fin p,
        (X - C (laurentRescale (uO ^ (b : ℕ)) JO)).map (HahnSeries.mapRingHom π₀) =
          X - C Jk₀ := fun b ↦ by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mapRingHom_laurentRescale,
        hmap_JO_k₀, map_pow, hπ₀_uO, one_pow, hres1]
    rw [Finset.prod_congr rfl (fun b _ ↦ hterm b), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, sub_pow_char, ← map_pow, hJk₀_pow]
  let ev : (ZMod p)[X] →+* k₀⸨X⸩ :=
    Polynomial.eval₂RingHom (HahnSeries.C.comp (ZMod.castHom (dvd_refl p) k₀)) J'
  have hLHS_red : ((modularPolynomial p hp).map
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))).map ev =
        PO.map (HahnSeries.mapRingHom π₀) := by
    rw [← hΦ_eq_PO, Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply Polynomial.ringHom_ext
    · intro n; ext m; simp [ev]
    · simp [ev, mapRingHom_expand, hmap_JO_k₀, J']
  have hRHS_red : ((X - C (X ^ p) : ((ZMod p)[X])[X]) * (X ^ p - C X)).map ev =
      (X - C (J' ^ p)) * (X ^ p - C J') := by
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    simp [ev]
  -- Step 5: Cancel the injective evaluation homomorphism `ev`.
  have hJk₀_ord : Jk₀.orderTop = (-1 : ℤ) := by
    refine le_antisymm ?_ ?_
    · exact HahnSeries.orderTop_le_of_coeff_ne_zero (g := -1) (by
        simp [Jk₀, coeff_neg_one_jIntLaurentSeries])
    · rw [HahnSeries.le_orderTop_iff_forall]
      intro n hn
      have hlt : (n : WithTop ℤ) < jIntLaurentSeries.orderTop := by
        rwa [orderTop_jIntLaurentSeries]
      simp [Jk₀, HahnSeries.coeff_eq_zero_of_lt_orderTop hlt]
  have hJ'_ord : J'.orderTop = (-(p : ℤ) : ℤ) := by
    dsimp only [J']
    rw [LaurentSeries.orderTop_expand, hJk₀_ord, ← WithTop.coe_nsmul]
    congr 1; simp [dp]
  have hJ'_lead : J'.coeff (-(p : ℤ)) = 1 := by
    have hmul : -(p : ℤ) = (dp : ℤ) * (-1) := by simp [dp]
    rw [hmul]
    dsimp only [J']
    rw [LaurentSeries.coeff_expand_mul]
    simp [Jk₀, coeff_neg_one_jIntLaurentSeries]
  have hev_inj : Function.Injective ev := injective_eval₂_of_neg_orderTop hp hp.pos hJ'_ord hJ'_lead
  exact Polynomial.map_injective ev hev_inj (hLHS_red.trans (hPO_red.trans hRHS_red.symm))

end KroneckerCongruence

/-! ### Section 3: Complete Vélu Factorization of `Φ_p(j(W), Y)` -/

section VeluFactorization

private lemma mem_lattice_periodPair_iff' (z : ℍ) (w : ℂ) :
    w ∈ z.periodPair.lattice ↔ ∃ m n : ℤ, w = m * (z : ℂ) + n := by
  rw [PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, eq_comm]

private lemma cast_baseChange_zero' {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) :
    cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) h)
        (0 : (W₁⁄ℂ).toAffine.Point) = 0 := by
  subst h; rfl

private lemma cast_baseChange_some' {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) {x y : ℂ}
    (hns : (W₁⁄ℂ).toAffine.Nonsingular x y) :
    cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) h)
        (Affine.Point.some x y hns) = Affine.Point.some x y (h ▸ hns) := by
  subst h; rfl

private lemma cast_equivBaseChangeSelf' {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂)
    (R : W₁.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) h
        (Affine.Point.equivBaseChangeSelf W₁.toAffine R) =
      Affine.Point.equivBaseChangeSelf W₂.toAffine
        (cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) R) := by
  subst h; rfl

private lemma cast_point_zero_C' {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) :
    cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) (0 : W₁.toAffine.Point) =
      0 := by
  subst h; rfl

private lemma cast_point_some_C' {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) {x y : ℂ}
    (hns : W₁.toAffine.Nonsingular x y) :
    cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
        (Affine.Point.some x y hns) = Affine.Point.some x y (h ▸ hns) := by
  subst h; rfl

private lemma subgroupMapAlong_injective {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F) (f : F →+* K) :
    Function.Injective (subgroupMapAlong W f) := by
  intro H₁ H₂ hEq
  ext Q
  obtain ⟨P, rfl⟩ := (Affine.Point.equivBaseChangeSelf W.toAffine).surjective Q
  have h1 := mem_subgroupMapAlong_iff W f H₁ P
  have h2 := mem_subgroupMapAlong_iff W f H₂ P
  rw [hEq] at h1
  exact h1.symm.trans h2

/-- The explicit `p + 1` cyclic subgroups of order `p` on `E_z(ℂ)` indexed by `Option (Fin p)`:
`none ↦ ⟨1/p⟩` and `some b ↦ ⟨(z + b)/p⟩`. -/
private def complexOrderPSubgroup (p : ℕ) (z : ℍ) :
    Option (Fin p) → AddSubgroup (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point
  | none => AddSubgroup.zmultiples
      (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
        (z.periodPair.weierstrassPoint (1 / (p : ℂ))))
  | some b => AddSubgroup.zmultiples
      (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
        (z.periodPair.weierstrassPoint (((z : ℂ) + (b : ℕ)) / (p : ℂ))))

private lemma complexOrderPSubgroup_injective {p : ℕ} (hp : p.Prime) (z : ℍ) :
    Function.Injective (complexOrderPSubgroup p z) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlin (m₁ n₁ m₂ n₂ : ℤ) (h : ((m₁ : ℂ) * (z : ℂ) + n₁) / (p : ℂ) -
      ((m₂ : ℂ) * (z : ℂ) + n₂) / (p : ℂ) ∈ z.periodPair.lattice) :
      (p : ℤ) ∣ m₁ - m₂ ∧ (p : ℤ) ∣ n₁ - n₂ := by
    obtain ⟨u, v, huv⟩ := (mem_lattice_periodPair_iff' z _).mp h
    have hmul := congrArg (· * (p : ℂ)) huv
    field_simp [hpC] at hmul
    have h0 : ((m₁ - m₂ - u * (p : ℤ) : ℤ) : ℂ) * (z : ℂ) +
        ((n₁ - n₂ - v * (p : ℤ) : ℤ) : ℂ) = 0 := by
      push_cast; linear_combination hmul
    obtain ⟨hm, hn⟩ := UpperHalfPlane.intCast_mul_add_intCast_eq_zero_iff.mp h0
    exact ⟨⟨u, by linarith⟩, ⟨v, by linarith⟩⟩
  have hmem_zmult (u v : ℂ) :
      Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
        (z.periodPair.weierstrassPoint u) ∈
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
        z.periodPair.weierstrassCurve.toAffine (z.periodPair.weierstrassPoint v)) →
      ∃ k : ℤ, (k : ℂ) * v - u ∈ z.periodPair.lattice := by
    rintro ⟨k, hk⟩
    change k • Affine.Point.equivBaseChangeSelf _ (z.periodPair.weierstrassPoint v) =
      Affine.Point.equivBaseChangeSelf _ (z.periodPair.weierstrassPoint u) at hk
    have hpt : k • z.periodPair.weierstrassPoint v = z.periodPair.weierstrassPoint u :=
      (Affine.Point.equivBaseChangeSelf _).injective (by rw [map_zsmul]; exact hk)
    refine ⟨k, z.periodPair.weierstrassPoint_eq_zero_iff.mp ?_⟩
    rw [← z.periodPair.weierstrassPointHom_apply, map_sub,
      show (k : ℂ) * v = k • v by simp [zsmul_eq_mul], map_zsmul,
      z.periodPair.weierstrassPointHom_apply, z.periodPair.weierstrassPointHom_apply, hpt, sub_self]
  intro i₁ i₂ hEq
  rcases i₁ with _ | b₁ <;> rcases i₂ with _ | b₂
  · rfl
  · exfalso
    have hmem : Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
        (z.periodPair.weierstrassPoint (((z : ℂ) + (b₂ : ℕ)) / (p : ℂ))) ∈
        complexOrderPSubgroup p z none :=
      hEq.symm ▸ AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := hmem_zmult _ _ hmem
    have hk' : ((0 : ℤ) * (z : ℂ) + (k : ℤ)) / (p : ℂ) -
        ((1 : ℤ) * (z : ℂ) + (b₂ : ℤ)) / (p : ℂ) ∈ z.periodPair.lattice := by
      convert hk using 1; push_cast; ring
    have hdvd := (hlin 0 k 1 (b₂ : ℤ) hk').1
    have h1 : (p : ℤ) ∣ 1 := by simpa using hdvd
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
  · exfalso
    have hmem : Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
        (z.periodPair.weierstrassPoint (((z : ℂ) + (b₁ : ℕ)) / (p : ℂ))) ∈
        complexOrderPSubgroup p z none :=
      hEq ▸ AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := hmem_zmult _ _ hmem
    have hk' : ((0 : ℤ) * (z : ℂ) + (k : ℤ)) / (p : ℂ) -
        ((1 : ℤ) * (z : ℂ) + (b₁ : ℤ)) / (p : ℂ) ∈ z.periodPair.lattice := by
      convert hk using 1; push_cast; ring
    have hdvd := (hlin 0 k 1 (b₁ : ℤ) hk').1
    have h1 : (p : ℤ) ∣ 1 := by simpa using hdvd
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
  · congr 1
    have hmem : Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
        (z.periodPair.weierstrassPoint (((z : ℂ) + (b₁ : ℕ)) / (p : ℂ))) ∈
        complexOrderPSubgroup p z (some b₂) :=
      hEq ▸ AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := hmem_zmult _ _ hmem
    have hk' : ((k : ℤ) * (z : ℂ) + (k * (b₂ : ℤ) : ℤ)) / (p : ℂ) -
        ((1 : ℤ) * (z : ℂ) + (b₁ : ℤ)) / (p : ℂ) ∈ z.periodPair.lattice := by
      convert hk using 1; push_cast; ring
    obtain ⟨hdk, hdb⟩ := hlin k (k * (b₂ : ℤ)) 1 (b₁ : ℤ) hk'
    have hmod : (p : ℤ) ∣ (b₂ : ℤ) - (b₁ : ℤ) := by
      have h1 : (p : ℤ) ∣ (k - 1) * (b₂ : ℤ) := dvd_mul_of_dvd_left hdk _
      have h2 : (b₂ : ℤ) - (b₁ : ℤ) = (k * (b₂ : ℤ) - (b₁ : ℤ)) - (k - 1) * (b₂ : ℤ) := by ring
      rw [h2]; exact dvd_sub hdb h1
    have hZ : ((b₂ : ℕ) : ZMod p) = ((b₁ : ℕ) : ZMod p) := by
      rw [← sub_eq_zero]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((b₂ : ℤ) - (b₁ : ℤ)) p).mpr hmod
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast_of_lt b₂.isLt, ZMod.val_natCast_of_lt b₁.isLt] at hval
    exact Fin.ext hval.symm

private lemma finite_complexOrderPSubgroup {p : ℕ} (hp : p.Prime) (z : ℍ) (i : Option (Fin p)) :
    Finite (complexOrderPSubgroup p z i) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hord_zmult (u : ℂ) (hp_mem : (p : ℂ) * u ∈ z.periodPair.lattice)
      (h1_not : u ∉ z.periodPair.lattice) :
      Finite (AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
        z.periodPair.weierstrassCurve.toAffine (z.periodPair.weierstrassPoint u))) := by
    set Q := Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
      (z.periodPair.weierstrassPoint u)
    have hQ_ne : Q ≠ 0 := fun h0 ↦ h1_not <| z.periodPair.weierstrassPoint_eq_zero_iff.mp <|
      (Affine.Point.equivBaseChangeSelf _).injective (by simpa [Q] using h0)
    have hQ_kill : p • Q = 0 := by
      rw [← map_nsmul]
      convert map_zero (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine)
      rw [z.periodPair.nsmul_weierstrassPoint_eq_zero_iff]
      simpa [nsmul_eq_mul] using hp_mem
    have hord : addOrderOf Q = p := by
      rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ_kill) with h1 | hEq
      · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero Q) hQ_ne
      · exact hEq
    exact Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hord]; exact hp.ne_zero)
  rcases i with _ | b
  · exact hord_zmult (1 / (p : ℂ))
      ((mem_lattice_periodPair_iff' z _).mpr ⟨0, 1, by simp [mul_inv_cancel₀ hpC]⟩)
      (fun hmem ↦ by
        obtain ⟨m, n, hmn⟩ := (mem_lattice_periodPair_iff' z _).mp hmem
        have hmul := congrArg (· * (p : ℂ)) hmn
        field_simp [hpC] at hmul
        have h0 : ((m * (p : ℤ) : ℤ) : ℂ) * (z : ℂ) + ((n * (p : ℤ) - 1 : ℤ) : ℂ) = 0 := by
          push_cast; linear_combination -hmul
        have hn := (UpperHalfPlane.intCast_mul_add_intCast_eq_zero_iff.mp h0).2
        have h1 : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
        exact hp.not_dvd_one (Int.ofNat_dvd.mp h1))
  · exact hord_zmult (((z : ℂ) + (b : ℕ)) / (p : ℂ))
      ((mem_lattice_periodPair_iff' z _).mpr ⟨1, (b : ℤ), by push_cast; field_simp [hpC]⟩)
      (fun hmem ↦ by
        obtain ⟨m, n, hmn⟩ := (mem_lattice_periodPair_iff' z _).mp hmem
        have hmul := congrArg (· * (p : ℂ)) hmn
        field_simp [hpC] at hmul
        have h0 : ((m * (p : ℤ) - 1 : ℤ) : ℂ) * (z : ℂ) +
            ((n * (p : ℤ) - (b : ℤ) : ℤ) : ℂ) = 0 := by
          push_cast; linear_combination -hmul
        have hm := (UpperHalfPlane.intCast_mul_add_intCast_eq_zero_iff.mp h0).1
        have h1 : (p : ℤ) ∣ 1 := ⟨m, by linarith⟩
        exact hp.not_dvd_one (Int.ofNat_dvd.mp h1))

private lemma veluCurve_j_complexOrderPSubgroup {p : ℕ} (hp : p.Prime) (z : ℍ)
    (i : Option (Fin p)) [Finite (complexOrderPSubgroup p z i)] :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (Affine.veluCurve z.periodPair.weierstrassCurve.toAffine
        (complexOrderPSubgroup p z i)).j =
      Option.elim'
        (j (FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (scaleRep p) • z))
        (fun b ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (shiftRep p b) • z)) i := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases i with _ | b
  · let γ : SL(2, ℤ) := ModularGroup.S
    let c : ℂˣ := Units.mk0 (z : ℂ) z.ne_zero
    have hlatS : z.periodPair.lattice = (c • (γ • z).periodPair).lattice := by
      have hS := UpperHalfPlane.lattice_periodPair_smul γ z
      have hunit : Units.mk0 (UpperHalfPlane.denom γ z) (UpperHalfPlane.denom_ne_zero γ z) = c :=
        Units.ext (by simp [γ, UpperHalfPlane.denom, ModularGroup.S, c])
      rw [hunit] at hS
      rw [PeriodPair.lattice_smul_eq_of_lattice_eq c hS, smul_inv_smul]
    let V : VariableChange ℂ := ⟨c, 0, 0, 0⟩
    have hV : V • (γ • z).periodPair.weierstrassCurve = z.periodPair.weierstrassCurve :=
      (PeriodPair.weierstrassCurve_eq_smul_of_lattice_eq hlatS).symm
    have hcompat : ∀ P : ((γ • z).periodPair.weierstrassCurve⁄ℂ).toAffine.Point,
        cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV)
          (((γ • z).periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ V).symm P) ∈
            complexOrderPSubgroup p z none ↔
          P ∈ heckeKernelSubgroup p (γ • z) := by
      intro P
      set P' :=
        (Affine.Point.equivBaseChangeSelf (γ • z).periodPair.weierstrassCurve.toAffine).symm P
      have hP : P = Affine.Point.equivBaseChangeSelf _ P' :=
        ((Affine.Point.equivBaseChangeSelf _).apply_symm_apply P).symm
      have hmap : cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV)
            (((γ • z).periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ V).symm P) =
          Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
            ((PeriodPair.pointAddEquivOfLatticeEq hlatS).symm P') := by
        rw [hP]
        cases P' with
        | zero =>
          rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero,
            cast_baseChange_zero' hV]
        | some x y hxy =>
          rw [Affine.Point.equivBaseChangeSelf_some,
            WeierstrassCurve.pointEquivVariableChange_symm_some, cast_baseChange_some' hV]
          have hVbc : V.baseChange ℂ = V := VariableChange.map_id V
          set x₁ := (c : ℂ)⁻¹ ^ 2 * x
          set y₁ := (c : ℂ)⁻¹ ^ 3 * y
          have hns1 : z.periodPair.weierstrassCurve.toAffine.Nonsingular x₁ y₁ := by
            have h1 : (V • (γ • z).periodPair.weierstrassCurve).toAffine.Nonsingular x₁ y₁ := by
              have := (Affine.variableChange_nonsingular (V • (γ • z).periodPair.weierstrassCurve)
                V⁻¹ x y).mpr (by simpa [inv_smul_smul] using hxy)
              simpa [V, VariableChange.inv_def, x₁, y₁] using this
            rwa [← hV]
          have hsymm : (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm (.some x y hxy) =
              .some x₁ y₁ hns1 := by
            rw [AddEquiv.symm_apply_eq]
            exact (PeriodPair.pointAddEquivOfLatticeEq_some hlatS hns1 hxy
              (by dsimp only [x₁]; field_simp [c.ne_zero])
              (by dsimp only [y₁]; field_simp [c.ne_zero])).symm
          rw [hsymm, Affine.Point.equivBaseChangeSelf_some, Affine.Point.some.injEq]
          simp [hVbc, V, VariableChange.inv_def, x₁, y₁]
      have hgen_img : (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm
          ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (p : ℂ))) =
          -(z.periodPair.weierstrassPoint (1 / (p : ℂ))) := by
        rw [PeriodPair.pointAddEquivOfLatticeEq_symm_weierstrassPoint]
        have hSz : ((γ • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
          simpa [γ, neg_div, one_div] using
            congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul z)
        have harg : (c : ℂ) * (((γ • z : ℍ) : ℂ) / (p : ℂ)) = -(1 / (p : ℂ)) := by
          rw [hSz]; change (z : ℂ) * (-(z : ℂ)⁻¹ / (p : ℂ)) = -(1 / (p : ℂ))
          field_simp [z.ne_zero, hpC]
        rw [harg, ← z.periodPair.weierstrassPointHom_apply, map_neg,
          z.periodPair.weierstrassPointHom_apply]
      rw [hmap, hP, heckeKernelSubgroup_eq]
      constructor
      · intro hmem
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
        have h1 : n • z.periodPair.weierstrassPoint (1 / (p : ℂ)) =
            (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm P' :=
          (Affine.Point.equivBaseChangeSelf _).injective (by rw [map_zsmul]; exact hn)
        have h2 : (-n) • ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (p : ℂ))) =
            P' := (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm.injective
              (by rw [map_zsmul, hgen_img, smul_neg, neg_zsmul, neg_neg, h1])
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by rw [← map_zsmul, h2]⟩
      · intro hmem
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
        have h1 : n • ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (p : ℂ))) = P' :=
          (Affine.Point.equivBaseChangeSelf _).injective (by rw [map_zsmul]; exact hn)
        have h2 : (-n) • z.periodPair.weierstrassPoint (1 / (p : ℂ)) =
            (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm P' := by
          rw [← h1, map_zsmul, hgen_img, smul_neg, neg_zsmul]
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by rw [← map_zsmul, h2]⟩
    have : Finite (heckeKernelSubgroup p (γ • z)) :=
      Finite.of_equiv (Fin p) (heckeKernelEquiv p (γ • z))
    calc (Affine.veluCurve z.periodPair.weierstrassCurve.toAffine
            (complexOrderPSubgroup p z none)).j
        = (Affine.veluCurve (γ • z).periodPair.weierstrassCurve.toAffine
            (heckeKernelSubgroup p (γ • z))).j :=
          veluCurve_j_eq_of_variableChange V hV _ _ hcompat
      _ = (heckeDivEll p (γ • z)).periodPair.weierstrassCurve.j :=
          j_congr (veluCurve_periodPair_eq p (γ • z))
      _ = j (heckeDivEll p (γ • z)) := UpperHalfPlane.weierstrassCurve_j_periodPair _
      _ = j (ModularGroup.S •
            (FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (scaleRep p) • z)) := by
          congr 1; apply UpperHalfPlane.ext
          have hSz : ((γ • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
            simpa [γ, neg_div, one_div] using
              congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul z)
          have hS2 : ((ModularGroup.S •
              (FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (scaleRep p) • z) : ℍ) : ℂ) =
              -(((FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (scaleRep p) • z : ℍ) : ℂ))⁻¹ := by
            simpa [neg_div, one_div] using congrArg UpperHalfPlane.coe
              (UpperHalfPlane.modular_S_smul _)
          rw [coe_heckeDivEll, hSz, hS2, coe_toGLReal_scaleRep_smul]
          field_simp [hpC, z.ne_zero]
      _ = j (FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (scaleRep p) • z) :=
          j_smul_SL2Z ModularGroup.S _
  · let γ : SL(2, ℤ) := ModularGroup.T ^ (b : ℤ)
    have hγ_coe : ((γ • z : ℍ) : ℂ) = (z : ℂ) + (b : ℕ) := by
      have hpow : ∀ n : ℕ, ((ModularGroup.T ^ n • z : ℍ) : ℂ) = (z : ℂ) + (n : ℕ) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_smul, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, ih]
          push_cast; ring
      simpa [γ] using hpow b.1
    have hlatT : (γ • z).periodPair.lattice = z.periodPair.lattice := by
      ext w
      rw [mem_lattice_periodPair_iff', mem_lattice_periodPair_iff', hγ_coe]
      constructor
      · rintro ⟨m, n, rfl⟩; exact ⟨m, m * (b : ℤ) + n, by push_cast; ring⟩
      · rintro ⟨m, n, rfl⟩; exact ⟨m, n - m * (b : ℤ), by push_cast; ring⟩
    have hV' : (γ • z).periodPair.weierstrassCurve = z.periodPair.weierstrassCurve :=
      PeriodPair.weierstrassCurve_eq_of_lattice_eq hlatT
    have hV : (1 : VariableChange ℂ) • (γ • z).periodPair.weierstrassCurve =
        z.periodPair.weierstrassCurve := by rw [one_smul]; exact hV'
    have hcompat : ∀ P : ((γ • z).periodPair.weierstrassCurve⁄ℂ).toAffine.Point,
        cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV)
          (((γ • z).periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ 1).symm P) ∈
            complexOrderPSubgroup p z (some b) ↔
          P ∈ heckeKernelSubgroup p (γ • z) := by
      intro P
      have hP_cast : cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV)
          (((γ • z).periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ 1).symm P) =
          cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV') P := by
        cases P with
        | zero =>
          rw [← Affine.Point.zero_def, map_zero, cast_baseChange_zero' hV,
            cast_baseChange_zero' hV']
        | some x y hxy =>
          rw [WeierstrassCurve.pointEquivVariableChange_symm_some, cast_baseChange_some' hV,
            cast_baseChange_some' hV', Affine.Point.some.injEq]
          have h1bc : (1 : VariableChange ℂ).baseChange ℂ = 1 := VariableChange.map_id 1
          rw [h1bc, inv_one]; simp [VariableChange.one_def]
      rw [hP_cast]
      have hpt_eq : cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hV')
          ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (p : ℂ))) =
          z.periodPair.weierstrassPoint (((z : ℂ) + (b : ℕ)) / (p : ℂ)) := by
        have hlat1 : (γ • z).periodPair.lattice = ((1 : ℂˣ) • z.periodPair).lattice := by
          simpa using hlatT
        have h := PeriodPair.pointAddEquivOfLatticeEq_weierstrassPoint hlat1
          (((z : ℂ) + (b : ℕ)) / (p : ℂ))
        rw [Units.val_one, one_mul] at h
        conv_lhs at h => rw [← hγ_coe]
        rw [← h]
        generalize (γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (p : ℂ)) = R
        cases R with
        | zero => rw [← Affine.Point.zero_def, cast_point_zero_C' hV', map_zero]
        | some rx ry hr =>
          rw [cast_point_some_C' hV']
          exact (PeriodPair.pointAddEquivOfLatticeEq_some hlat1 hr (hV' ▸ hr)
            (by simp) (by simp)).symm
      let eC : ((γ • z).periodPair.weierstrassCurve⁄ℂ).toAffine.Point ≃+
          (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point :=
        AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV'
      have hgen_eC : eC (Affine.Point.equivBaseChangeSelf _
            ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (p : ℂ)))) =
          Affine.Point.equivBaseChangeSelf _
            (z.periodPair.weierstrassPoint (((z : ℂ) + (b : ℕ)) / (p : ℂ))) := by
        rw [← hpt_eq]
        exact cast_equivBaseChangeSelf' hV' _
      rw [heckeKernelSubgroup_eq]
      change eC P ∈ AddSubgroup.zmultiples _ ↔ P ∈ AddSubgroup.zmultiples _
      rw [← hgen_eC]
      constructor
      · intro hmem
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, eC.injective (by rw [map_zsmul]; exact hn)⟩
      · intro hmem
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by rw [← map_zsmul, hn]⟩
    have : Finite (heckeKernelSubgroup p (γ • z)) :=
      Finite.of_equiv (Fin p) (heckeKernelEquiv p (γ • z))
    calc (Affine.veluCurve z.periodPair.weierstrassCurve.toAffine
            (complexOrderPSubgroup p z (some b))).j
        = (Affine.veluCurve (γ • z).periodPair.weierstrassCurve.toAffine
            (heckeKernelSubgroup p (γ • z))).j :=
          veluCurve_j_eq_of_variableChange 1 hV _ _ hcompat
      _ = (heckeDivEll p (γ • z)).periodPair.weierstrassCurve.j :=
          j_congr (veluCurve_periodPair_eq p (γ • z))
      _ = j (heckeDivEll p (γ • z)) := UpperHalfPlane.weierstrassCurve_j_periodPair _
      _ = j (FixedDetMatrices.toGLReal (NeZero.ne (p : ℤ)) (shiftRep p b) • z) := by
          congr 1; apply UpperHalfPlane.ext
          rw [coe_heckeDivEll, hγ_coe, coe_toGLReal_shiftRep_smul]

private lemma complexOrderPSubgroup_surjective {p : ℕ} (hp : p.Prime) (z : ℍ)
    (H : AddSubgroup (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point) [Finite H]
    (hcard : Nat.card H = p) :
    ∃ i : Option (Fin p), complexOrderPSubgroup p z i = H := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨⟨Q₀, hQ₀_mem⟩, hQ₀_ne⟩ : ∃ Q : H, Q ≠ 0 := by
    by_contra hall; push Not at hall
    have : Unique H := ⟨⟨0⟩, hall⟩
    have h1 : Nat.card H = 1 := Nat.card_unique
    have hlt : 1 < p := hp.one_lt
    omega
  have hQ₀_ne' : Q₀ ≠ 0 := fun h0 ↦ hQ₀_ne (Subtype.ext h0)
  have hQ₀_kill : p • Q₀ = 0 := by
    have := card_nsmul_eq_zero' (G := H) (x := ⟨Q₀, hQ₀_mem⟩)
    rw [hcard] at this; exact congrArg Subtype.val this
  have hH_gen : H = AddSubgroup.zmultiples Q₀ := by
    have hle : AddSubgroup.zmultiples Q₀ ≤ H := AddSubgroup.zmultiples_le.mpr hQ₀_mem
    have hord : addOrderOf Q₀ = p := by
      rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ₀_kill) with h1 | hEq
      · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero Q₀) hQ₀_ne'
      · exact hEq
    exact (AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard, Nat.card_zmultiples, hord])).symm
  set P₀ := (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine).symm Q₀
  have hP₀_eq : Q₀ = Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine P₀ :=
    ((Affine.Point.equivBaseChangeSelf _).apply_symm_apply Q₀).symm
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ hQ₀_ne' (by rw [hP₀_eq, h0, map_zero])
  have hP₀_kill : p • P₀ = 0 := (Affine.Point.equivBaseChangeSelf _).injective
    (by rw [map_nsmul, map_zero, ← hP₀_eq, hQ₀_kill])
  obtain ⟨l, hl⟩ := z.periodPair.exists_weierstrassPoint_div_eq_of_nsmul_eq_zero p hP₀_kill
  obtain ⟨a, b, hab⟩ := (mem_lattice_periodPair_iff' z l.1).mp l.2
  have hgen_of_mul {G : Type} [AddCommGroup G] (x y : G) (hy : p • y = 0)
      (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) (hxy : m • y = x) :
      AddSubgroup.zmultiples x = AddSubgroup.zmultiples y := by
    obtain ⟨u, v, huv⟩ :=
      ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hm).symm
    refine le_antisymm (AddSubgroup.zmultiples_le.mpr (hxy ▸ AddSubgroup.zsmul_mem_zmultiples y m))
      (AddSubgroup.zmultiples_le.mpr ?_)
    have hy_eq : u • x = y := by
      rw [← hxy, ← mul_zsmul, show u * m = 1 - v * (p : ℤ) by linarith, sub_zsmul, one_zsmul,
        mul_zsmul, natCast_zsmul, hy, zsmul_zero, neg_zero, add_zero]
    exact hy_eq ▸ AddSubgroup.zsmul_mem_zmultiples x u
  by_cases ha : (p : ℤ) ∣ a
  · refine ⟨none, ?_⟩
    obtain ⟨k, rfl⟩ := ha
    have hP₀_b : P₀ = z.periodPair.weierstrassPoint ((b : ℂ) / (p : ℂ)) := by
      rw [← hl, hab]
      have hdiff : ((p * k : ℤ) * (z : ℂ) + (b : ℂ)) / (p : ℂ) - (b : ℂ) / (p : ℂ) ∈
          z.periodPair.lattice :=
        (mem_lattice_periodPair_iff' z _).mpr ⟨k, 0, by push_cast; field_simp [hpC]; ring⟩
      have hsub := z.periodPair.weierstrassPoint_eq_zero_iff.mpr hdiff
      rw [← z.periodPair.weierstrassPointHom_apply, map_sub, z.periodPair.weierstrassPointHom_apply,
        z.periodPair.weierstrassPointHom_apply] at hsub
      exact sub_eq_zero.mp hsub
    have hb_ndvd : ¬ (p : ℤ) ∣ b := by
      rintro ⟨m, rfl⟩; apply hP₀_ne
      rw [hP₀_b, z.periodPair.weierstrassPoint_eq_zero_iff]
      exact (mem_lattice_periodPair_iff' z _).mpr ⟨0, m, by push_cast; field_simp [hpC]; ring⟩
    have hP₀_mul : b • z.periodPair.weierstrassPoint (1 / (p : ℂ)) = P₀ := by
      rw [hP₀_b, ← z.periodPair.weierstrassPointHom_apply, ← map_zsmul,
        z.periodPair.weierstrassPointHom_apply]
      congr 1; rw [zsmul_eq_mul, mul_one_div]
    have h1_kill : p • z.periodPair.weierstrassPoint (1 / (p : ℂ)) = 0 := by
      rw [z.periodPair.nsmul_weierstrassPoint_eq_zero_iff]
      exact (mem_lattice_periodPair_iff' z _).mpr ⟨0, 1, by simp [nsmul_eq_mul]⟩
    rw [hH_gen, hP₀_eq]
    exact (hgen_of_mul _ _ (by rw [← map_nsmul, h1_kill, map_zero]) b hb_ndvd
      (by rw [← map_zsmul, hP₀_mul])).symm
  · have haZ : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    let rZ : ZMod p := (a : ZMod p)⁻¹ * (b : ZMod p)
    let r : Fin p := ⟨rZ.val, rZ.val_lt⟩
    refine ⟨some r, ?_⟩
    have har : (p : ℤ) ∣ a * (r : ℤ) - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_mul, r, Int.cast_natCast, ZMod.natCast_zmod_val, rZ]
      rw [← mul_assoc, mul_inv_cancel₀ haZ, one_mul, sub_self]
    have hmul_P₀ : a • z.periodPair.weierstrassPoint (((z : ℂ) + (r : ℕ)) / (p : ℂ)) = P₀ := by
      rw [← hl, hab, ← z.periodPair.weierstrassPointHom_apply, ← map_zsmul,
        z.periodPair.weierstrassPointHom_apply]
      obtain ⟨q, hq⟩ := har
      have hdiff : (a : ℤ) • (((z : ℂ) + (r : ℕ)) / (p : ℂ)) -
          ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (p : ℂ) ∈ z.periodPair.lattice := by
        refine (mem_lattice_periodPair_iff' z _).mpr ⟨0, q, ?_⟩
        have hqC : (a : ℂ) * ((r : ℕ) : ℂ) - (b : ℂ) = (p : ℂ) * (q : ℂ) := by exact_mod_cast hq
        simp only [zsmul_eq_mul, Int.cast_zero, zero_mul, zero_add]
        field_simp [hpC]; linear_combination hqC
      have hsub := z.periodPair.weierstrassPoint_eq_zero_iff.mpr hdiff
      rw [← z.periodPair.weierstrassPointHom_apply, map_sub, z.periodPair.weierstrassPointHom_apply,
        z.periodPair.weierstrassPointHom_apply] at hsub
      exact sub_eq_zero.mp hsub
    have hkill_zr : p • z.periodPair.weierstrassPoint (((z : ℂ) + (r : ℕ)) / (p : ℂ)) = 0 := by
      rw [z.periodPair.nsmul_weierstrassPoint_eq_zero_iff]
      exact (mem_lattice_periodPair_iff' z _).mpr ⟨1, (r : ℤ),
        by simp [nsmul_eq_mul, mul_div_cancel₀ _ hpC]⟩
    rw [hH_gen, hP₀_eq]
    exact (hgen_of_mul _ _ (by rw [← map_nsmul, hkill_zr, map_zero]) a ha
      (by rw [← map_zsmul, hmul_P₀])).symm

/-- **Complete Vélu factorization of the modular polynomial**: for any field `K` admitting a
complex embedding `ι : K →+* ℂ`, any elliptic curve `W / K`, and any `p + 1` distinct order-`p`
subgroups `H : α → AddSubgroup (W⁄K).toAffine.Point`, the monic polynomial whose roots are the
Vélu quotient `j`-invariants equals `Φ_p(j(W), Y)`. -/
theorem prod_X_sub_veluCurve_j_eq_modularPolynomial {K : Type*} [Field K] [DecidableEq K]
    (ι : K →+* ℂ) {p : ℕ} (hp : p.Prime)
    (W : WeierstrassCurve K) [W.IsElliptic]
    {α : Type*} [Fintype α] (H : α → AddSubgroup (W⁄K).toAffine.Point)
    [∀ a, Finite (H a)] (hH_inj : Function.Injective H)
    (hH_card : ∀ a, Nat.card (H a) = p) (hcard : Fintype.card α = p + 1) :
    ∏ a : α, (X - C (Affine.veluCurve W.toAffine (H a)).j) =
      (modularPolynomial p hp).map (Polynomial.aeval (R := ℤ) W.j).toRingHom := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Polynomial.map_injective ι ι.injective
  have hcomp : ι.comp (Polynomial.aeval (R := ℤ) W.j).toRingHom =
      (Polynomial.aeval (R := ℤ) (W.map ι).j).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro n; simp
    · simp [WeierstrassCurve.map_j]
  rw [Polynomial.map_map, hcomp, Polynomial.map_prod]
  -- Pull back `W.map ι` to `z.periodPair.weierstrassCurve` via a variable change `V₀`.
  obtain ⟨z, V₀, hV₀⟩ := (W.map ι).exists_variableChange_smul_weierstrassCurve_periodPair_eq
  let e₀ := z.periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ V₀
  let eC₀ : ((V₀ • z.periodPair.weierstrassCurve)⁄ℂ).toAffine.Point ≃+
      ((W.map ι)⁄ℂ).toAffine.Point :=
    AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV₀
  let pull : AddSubgroup ((W.map ι)⁄ℂ).toAffine.Point →
      AddSubgroup (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point :=
    fun H' ↦ H'.comap (eC₀.toAddMonoidHom.comp e₀.symm.toAddMonoidHom)
  have hpull_inj : Function.Injective pull := by
    intro H₁ H₂ hEq
    ext Q
    have h := congrArg (fun G : AddSubgroup _ ↦ e₀ (eC₀.symm Q) ∈ G) hEq
    simpa [pull] using h
  have hpull_equiv (H' : AddSubgroup ((W.map ι)⁄ℂ).toAffine.Point) : pull H' ≃+ H' :=
    AddEquiv.ofBijective
      ({ toFun := fun P ↦ ⟨eC₀ (e₀.symm P.1), P.2⟩
         map_zero' := Subtype.ext (by simp)
         map_add' := fun _ _ ↦ Subtype.ext (by simp) } : pull H' →+ H')
      ⟨fun _ _ h ↦ Subtype.ext (e₀.symm.injective (eC₀.injective (congrArg Subtype.val h))),
        fun Q ↦ ⟨⟨e₀ (eC₀.symm Q.1), by simp [pull]⟩, Subtype.ext (by simp)⟩⟩
  let f : α → AddSubgroup (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point :=
    fun a ↦ pull (subgroupMapAlong W ι (H a))
  have hf_inj : Function.Injective f :=
    (hpull_inj.comp (subgroupMapAlong_injective W ι)).comp hH_inj
  -- Build a bijection `α ≃ Option (Fin p)` matching `f a = complexOrderPSubgroup p z (eqv a)`.
  have hmatch : ∀ a : α, ∃ i : Option (Fin p), complexOrderPSubgroup p z i = f a := fun a ↦ by
    have : Finite (subgroupMapAlong W ι (H a)) :=
      Finite.of_equiv (H a) (subgroupMapAlongEquiv W ι (H a)).toEquiv
    have : Finite (f a) := Finite.of_equiv _ (hpull_equiv _).symm.toEquiv
    have hca : Nat.card (f a) = p :=
      (Nat.card_congr (hpull_equiv _).toEquiv).trans
        ((natCard_subgroupMapAlong W ι (H a)).trans (hH_card a))
    exact complexOrderPSubgroup_surjective hp z (f a) hca
  let idx : α → Option (Fin p) := fun a ↦ (hmatch a).choose
  have hidx_spec : ∀ a : α, complexOrderPSubgroup p z (idx a) = f a :=
    fun a ↦ (hmatch a).choose_spec
  have hidx_inj : Function.Injective idx := fun a₁ a₂ h ↦ hf_inj <| by
    rw [← hidx_spec a₁, ← hidx_spec a₂, h]
  have hidx_bij : Function.Bijective idx :=
    (Fintype.bijective_iff_injective_and_card idx).mpr
      ⟨hidx_inj, by rw [hcard, Fintype.card_option, Fintype.card_fin]⟩
  let eqv : α ≃ Option (Fin p) := Equiv.ofBijective idx hidx_bij
  have hW_j : (W.map ι).j = j z := by
    calc (W.map ι).j = (V₀ • z.periodPair.weierstrassCurve).j := j_congr hV₀.symm
      _ = z.periodPair.weierstrassCurve.j := WeierstrassCurve.variableChange_j _ V₀
      _ = j z := UpperHalfPlane.weierstrassCurve_j_periodPair z
  have hLHS : ∏ a : α, (X - C (Affine.veluCurve W.toAffine (H a)).j).map ι =
      ∏ i : Option (Fin p),
        letI : Finite (complexOrderPSubgroup p z i) := finite_complexOrderPSubgroup hp z i
        (X - C (Affine.veluCurve z.periodPair.weierstrassCurve.toAffine
          (complexOrderPSubgroup p z i)).j) := by
    refine Fintype.prod_equiv eqv _ _ fun a ↦ ?_
    have : Finite (subgroupMapAlong W ι (H a)) :=
      Finite.of_equiv (H a) (subgroupMapAlongEquiv W ι (H a)).toEquiv
    have : Finite (f a) := Finite.of_equiv _ (hpull_equiv _).symm.toEquiv
    have : Finite (complexOrderPSubgroup p z (eqv a)) := finite_complexOrderPSubgroup hp z (eqv a)
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    rw [veluCurve_j_map_of_ringHom W ι (H a),
      veluCurve_j_eq_of_variableChange V₀ hV₀ (f a) (subgroupMapAlong W ι (H a)) (fun _ ↦ Iff.rfl)]
    have heq : f a = complexOrderPSubgroup p z (eqv a) := (hidx_spec a).symm
    have hcongr : ∀ {G₁ G₂ : AddSubgroup (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point}
        [Finite G₁] [Finite G₂], G₁ = G₂ →
        (Affine.veluCurve z.periodPair.weierstrassCurve.toAffine G₁).j =
          (Affine.veluCurve z.periodPair.weierstrassCurve.toAffine G₂).j := by
      intro G₁ G₂ _ _ h; subst h; rfl
    exact hcongr heq
  rw [hLHS, hW_j, map_aeval_j_modularPolynomial hp z, cyclicIsogenyPolynomial_prime_eq hp,
    Fintype.prod_option]
  congr 1
  · have : Finite (complexOrderPSubgroup p z none) := finite_complexOrderPSubgroup hp z none
    congr 2; exact veluCurve_j_complexOrderPSubgroup hp z none
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    have : Finite (complexOrderPSubgroup p z (some b)) := finite_complexOrderPSubgroup hp z (some b)
    congr 2; exact veluCurve_j_complexOrderPSubgroup hp z (some b)

end VeluFactorization

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
