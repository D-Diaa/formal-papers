module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.Henselian.Factorization

import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Henselian Monic Divisor Lifting over Prime-Power Residue Rings

Modulo-$p$ polynomial reduction, Henselianity of `(ZMod (p ^ k), (p))`, coprime monic
factorization lifting from `(ZMod p)[X]` to `(ZMod (p ^ k))[X]`, and the degree-, divisibility-,
and coprimality-preserving bijection on monic divisors of `X ^ n - 1` when `Nat.Coprime n p`.

## Main declarations

* `ModularCyclic.zmodModPHom`, `ModularCyclic.zmodPolyModP`, `ModularCyclic.zmodModPHom_surjective`,
  `ModularCyclic.zmodPolyModP_surjective`: canonical reduction modulo `p` on `ZMod (p ^ k)` and
  `(ZMod (p ^ k))[X]`.
* `ModularCyclic.henselianRing_zmodPrimePow_span_p`, `ModularCyclic.zmodPrimePowQuotPEquiv`,
  `ModularCyclic.isCoprime_zmodPrimePow_iff`,
   `ModularCyclic.existsUnique_monic_factor_lift_zmodPrimePow`:
  Henselianity of `(ZMod (p ^ k), (p))` and unique lifting of coprime monic factorizations.
* `ModularCyclic.existsUnique_monic_dvd_X_pow_sub_one_lift`,
  `ModularCyclic.monicDivisorXPowSubOneEquiv`,
  `ModularCyclic.dvd_iff_zmodPolyModP_dvd`, `ModularCyclic.natDegree_monicDivisorXPowSubOneEquiv`:
  unique lifting and bijection of monic divisors of `X ^ n - 1` when `Nat.Coprime n p`.
-/

@[expose] public section

open Finset Polynomial

namespace ModularCyclic

/-! ### Canonical modulo-`p` polynomial reduction -/

section ModPReduction

/-- Canonical ring homomorphism `ZMod (p ^ k) →+* ZMod p` for `k ≠ 0`. -/
def zmodModPHom (p k : ℕ) [NeZero k] : ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (NeZero.ne k)) (ZMod p)

/-- Defining equation for `ModularCyclic.zmodModPHom`. -/
theorem zmodModPHom_def (p k : ℕ) [NeZero k] :
    zmodModPHom p k = ZMod.castHom (dvd_pow_self p (NeZero.ne k)) (ZMod p) := rfl

/-- Reduction modulo `p` sends `(x : ZMod (p ^ k))` to `ZMod.cast x`. -/
@[simp, grind =]
theorem zmodModPHom_apply (p k : ℕ) [NeZero k] (x : ZMod (p ^ k)) :
    zmodModPHom p k x = ZMod.cast x := rfl

/-- `zmodModPHom p k` is surjective. -/
theorem zmodModPHom_surjective (p k : ℕ) [NeZero k] :
    Function.Surjective (zmodModPHom p k) :=
  ZMod.castHom_surjective (dvd_pow_self p (NeZero.ne k))

/-- Coefficientwise modulo-`p` reduction `(ZMod (p ^ k))[X] →+* (ZMod p)[X]` for `k ≠ 0`. -/
noncomputable def zmodPolyModP (p k : ℕ) [NeZero k] : (ZMod (p ^ k))[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (zmodModPHom p k)

/-- Defining equation for `ModularCyclic.zmodPolyModP`. -/
theorem zmodPolyModP_def (p k : ℕ) [NeZero k] :
    zmodPolyModP p k = Polynomial.mapRingHom (zmodModPHom p k) := rfl

/-- Coefficientwise reduction maps `C a` to `C (zmodModPHom p k a)`. -/
@[simp, grind =]
theorem zmodPolyModP_C (p k : ℕ) [NeZero k] (a : ZMod (p ^ k)) :
    zmodPolyModP p k (C a) = C (zmodModPHom p k a) := by
  simp [zmodPolyModP]

/-- Coefficientwise reduction maps `X` to `X`. -/
@[simp, grind =]
theorem zmodPolyModP_X (p k : ℕ) [NeZero k] :
    zmodPolyModP p k X = X := by
  simp [zmodPolyModP]

/-- Coefficients of `zmodPolyModP p k f` are reductions of coefficients of `f`. -/
@[simp, grind =]
theorem coeff_zmodPolyModP (p k : ℕ) [NeZero k] (f : (ZMod (p ^ k))[X]) (i : ℕ) :
    (zmodPolyModP p k f).coeff i = zmodModPHom p k (f.coeff i) := by
  simp [zmodPolyModP]

/-- `zmodPolyModP p k` is surjective. -/
theorem zmodPolyModP_surjective (p k : ℕ) [NeZero k] :
    Function.Surjective (zmodPolyModP p k) :=
  Polynomial.map_surjective (zmodModPHom p k) (zmodModPHom_surjective p k)

/-- `zmodPolyModP p k` preserves monicity. -/
theorem monic_zmodPolyModP {p k : ℕ} [NeZero k] {g : (ZMod (p ^ k))[X]} (hg : g.Monic) :
    (zmodPolyModP p k g).Monic :=
  hg.map (zmodModPHom p k)

/-- For prime `p`, `zmodPolyModP p k` preserves `natDegree` on monic polynomials. -/
@[simp]
theorem natDegree_zmodPolyModP_of_monic {p k : ℕ} [Fact p.Prime] [NeZero k]
    {g : (ZMod (p ^ k))[X]} (hg : g.Monic) :
    (zmodPolyModP p k g).natDegree = g.natDegree :=
  hg.natDegree_map (zmodModPHom p k)

end ModPReduction

/-! ### Henselian divisor lifting over `ZMod (p ^ k)` -/

section HenselianZMod

private theorem ker_zmodModPHom_aux (p k : ℕ) [NeZero p] [NeZero k] :
    RingHom.ker (zmodModPHom p k) = Ideal.span {(p : ZMod (p ^ k))} := by
  ext x
  rw [RingHom.mem_ker, zmodModPHom_apply, Ideal.mem_span_singleton]
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (NeZero.ne p)⟩
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [ZMod.cast_natCast (dvd_pow_self p (NeZero.ne k)), ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [hq, Nat.cast_mul]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨m', rfl⟩ := ZMod.natCast_zmod_surjective y
    have hsub : (((m : ℤ) - (p : ℤ) * m' : ℤ) : ZMod (p ^ k)) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, hy,
        sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
    have hp1 : (p : ℤ) ∣ (p ^ k : ℕ) := by
      exact_mod_cast dvd_pow_self p (NeZero.ne k)
    have hpm : (m : ℤ) = (p : ℤ) * m' + (p ^ k : ℕ) * t := by
      have : (m : ℤ) - (p : ℤ) * m' = (p ^ k : ℕ) * t := ht
      linarith
    have hdvd : (p : ℤ) ∣ m := by
      rw [hpm]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hp1 t)
    exact_mod_cast hdvd

/-- The ring `ZMod (p ^ k)` is Henselian along `(p)` for any `p` and `k`. -/
theorem henselianRing_zmodPrimePow_span_p (p k : ℕ) :
    HenselianRing (ZMod (p ^ k)) (Ideal.span {(p : ZMod (p ^ k))}) := by
  refine Ideal.henselianRing_of_le (I := (⊥ : Ideal (ZMod (p ^ k))).radical) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  refine ⟨k, ?_⟩
  rw [Ideal.mem_bot, ← Nat.cast_pow, ZMod.natCast_self]

/-- Kernel of `ModularCyclic.zmodModPHom p k` is `Ideal.span {(p : ZMod (p ^ k))}`. -/
theorem ker_zmodModPHom (p k : ℕ) [NeZero p] [NeZero k] :
    RingHom.ker (zmodModPHom p k) = Ideal.span {(p : ZMod (p ^ k))} :=
  ker_zmodModPHom_aux p k

/-- Canonical ring isomorphism `(ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) ≃+* ZMod p`
for `p` prime and `k ≠ 0`. -/
noncomputable def zmodPrimePowQuotPEquiv (p k : ℕ) [Fact p.Prime] [NeZero k] :
    (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_zmodModPHom p k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (zmodModPHom_surjective p k))

/-- `zmodPrimePowQuotPEquiv p k` sends `Ideal.Quotient.mk _ a` to `zmodModPHom p k a`. -/
@[simp, grind =]
theorem zmodPrimePowQuotPEquiv_mk (p k : ℕ) [Fact p.Prime] [NeZero k] (a : ZMod (p ^ k)) :
    zmodPrimePowQuotPEquiv p k (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ k))}) a) =
      zmodModPHom p k a :=
  RingHom.quotientKerEquivOfSurjective_apply_mk (zmodModPHom_surjective p k) a

/-- `zmodPrimePowQuotPEquiv p k` composed with `Ideal.Quotient.mk` equals `zmodModPHom p k`. -/
theorem zmodPrimePowQuotPEquiv_comp_mk (p k : ℕ) [Fact p.Prime] [NeZero k] :
    (zmodPrimePowQuotPEquiv p k : _ →+* _).comp
        (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ k))})) =
      zmodModPHom p k :=
  RingHom.ext fun a ↦ zmodPrimePowQuotPEquiv_mk p k a

private lemma zmodPrimePowQuotPEquiv_map_mk {p k : ℕ} [Fact p.Prime] [NeZero k]
    (f : (ZMod (p ^ k))[X]) :
    (Polynomial.mapEquiv (zmodPrimePowQuotPEquiv p k))
        (f.map (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ k))}))) =
      zmodPolyModP p k f := by
  change (f.map (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ k))}))).map
    (zmodPrimePowQuotPEquiv p k : _ →+* _) = zmodPolyModP p k f
  rw [Polynomial.map_map, zmodPrimePowQuotPEquiv_comp_mk]
  rfl

/-- Monic polynomials over `ZMod (p ^ k)` (`p` prime, `k ≠ 0`) are coprime if and only if their
modulo-`p` reductions are coprime in `(ZMod p)[X]`. -/
theorem isCoprime_zmodPrimePow_iff {p k : ℕ} [Fact p.Prime] [NeZero k]
    {g h : (ZMod (p ^ k))[X]} (hg : g.Monic) :
    IsCoprime g h ↔ IsCoprime (zmodPolyModP p k g) (zmodPolyModP p k h) := by
  refine ⟨fun hgh ↦ hgh.map (zmodPolyModP p k), fun hgh ↦ ?_⟩
  have := henselianRing_zmodPrimePow_span_p p k
  have hjac : Ideal.span {(p : ZMod (p ^ k))} ≤ Ring.jacobson (ZMod (p ^ k)) :=
    HenselianRing.jac
  refine Polynomial.isCoprime_of_isCoprime_map hjac hg ?_
  let e : ((ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))})[X]) ≃+* (ZMod p)[X] :=
    Polynomial.mapEquiv (zmodPrimePowQuotPEquiv p k)
  rw [← zmodPrimePowQuotPEquiv_map_mk g, ← zmodPrimePowQuotPEquiv_map_mk h] at hgh
  have hgh' := hgh.map e.symm.toRingHom
  change IsCoprime (e.symm (e _)) (e.symm (e _)) at hgh'
  rwa [e.symm_apply_apply, e.symm_apply_apply] at hgh'

/-- Unique lifting of coprime monic factorizations from `(ZMod p)[X]` to `(ZMod (p ^ k))[X]`
for `p` prime and `k ≠ 0`. -/
theorem existsUnique_monic_factor_lift_zmodPrimePow {p k : ℕ} [Fact p.Prime] [NeZero k]
    {F : (ZMod (p ^ k))[X]} (hF : F.Monic) {g₀ h₀ : (ZMod p)[X]}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hcop : IsCoprime g₀ h₀)
    (hF₀ : zmodPolyModP p k F = g₀ * h₀) :
    ∃! gh : (ZMod (p ^ k))[X] × (ZMod (p ^ k))[X],
      gh.1.Monic ∧ gh.2.Monic ∧ F = gh.1 * gh.2 ∧
        zmodPolyModP p k gh.1 = g₀ ∧ zmodPolyModP p k gh.2 = h₀ := by
  let I : Ideal (ZMod (p ^ k)) := Ideal.span {(p : ZMod (p ^ k))}
  let e : ((ZMod (p ^ k) ⧸ I)[X]) ≃+* (ZMod p)[X] :=
    Polynomial.mapEquiv (zmodPrimePowQuotPEquiv p k)
  let g₀' : (ZMod (p ^ k) ⧸ I)[X] := e.symm g₀
  let h₀' : (ZMod (p ^ k) ⧸ I)[X] := e.symm h₀
  have hg₀' : g₀'.Monic := hg₀.map _
  have hh₀' : h₀'.Monic := hh₀.map _
  have hcop' : IsCoprime g₀' h₀' := hcop.map e.symm.toRingHom
  have hF₀' : F.map (Ideal.Quotient.mk I) = g₀' * h₀' := by
    apply e.injective
    rw [zmodPrimePowQuotPEquiv_map_mk, map_mul, e.apply_symm_apply, e.apply_symm_apply, hF₀]
  have := henselianRing_zmodPrimePow_span_p p k
  obtain ⟨⟨g, h⟩, ⟨hg, hh, hgh, hgmap, hhmap⟩, huniq⟩ :=
    I.existsUnique_monic_mul_eq hF hg₀' hh₀' hcop' hF₀'
  refine ⟨(g, h), ⟨hg, hh, hgh.symm, ?_, ?_⟩, ?_⟩
  · rw [← zmodPrimePowQuotPEquiv_map_mk g, hgmap]; exact e.apply_symm_apply g₀
  · rw [← zmodPrimePowQuotPEquiv_map_mk h, hhmap]; exact e.apply_symm_apply h₀
  · rintro ⟨g', h'⟩ ⟨hg', hh', hgh', hgmap', hhmap'⟩
    refine huniq (g', h') ⟨hg', hh', hgh'.symm, ?_, ?_⟩
    · apply e.injective; rw [zmodPrimePowQuotPEquiv_map_mk, e.apply_symm_apply, hgmap']
    · apply e.injective; rw [zmodPrimePowQuotPEquiv_map_mk, e.apply_symm_apply, hhmap']

private lemma monic_X_pow_sub_one_ring {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)

/-- Modulo-`p` reduction maps `X ^ n - 1` to `X ^ n - 1`. -/
@[simp]
theorem zmodPolyModP_X_pow_sub_one (p k n : ℕ) [NeZero k] :
    zmodPolyModP p k (X ^ n - 1) = X ^ n - 1 := by
  simp only [map_sub, map_pow, zmodPolyModP_X, map_one]

/-- Over `ZMod p` (`p` prime) with `Nat.Coprime n p`, `X ^ n - 1` is separable. -/
theorem separable_X_pow_sub_one_zmodP {p n : ℕ} [Fact p.Prime] (hnp : Nat.Coprime n p) :
    (X ^ n - 1 : (ZMod p)[X]).Separable := by
  refine Polynomial.X_pow_sub_one_separable_iff.mpr ?_
  intro h0
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h0
  exact Nat.Prime.not_dvd_one Fact.out (hnp.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)

/-- When `p` is prime and `Nat.Coprime n p`, every monic divisor `g₀ ∣ X ^ n - 1` over `ZMod p`
lifts uniquely to a monic divisor `g ∣ X ^ n - 1` over `ZMod (p ^ k)`. -/
theorem existsUnique_monic_dvd_X_pow_sub_one_lift {p k n : ℕ} [Fact p.Prime] [NeZero k]
    [NeZero n] (hnp : Nat.Coprime n p) (g₀ : (ZMod p)[X]) (hg₀ : g₀.Monic)
    (hg₀d : g₀ ∣ X ^ n - 1) :
    ∃! g : (ZMod (p ^ k))[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ zmodPolyModP p k g = g₀ := by
  have hsep : (X ^ n - 1 : (ZMod p)[X]).Separable := separable_X_pow_sub_one_zmodP hnp
  obtain ⟨h₀, hh₀_eq⟩ := hg₀d
  have hmon_Xn : (X ^ n - 1 : (ZMod p)[X]).Monic := monic_X_pow_sub_one_ring n
  have hh₀ : h₀.Monic := hg₀.of_mul_monic_left (hh₀_eq ▸ hmon_Xn)
  have hcop : IsCoprime g₀ h₀ := (hh₀_eq ▸ hsep).isCoprime
  have hFmon : (X ^ n - 1 : (ZMod (p ^ k))[X]).Monic := monic_X_pow_sub_one_ring n
  have hFmap : zmodPolyModP p k (X ^ n - 1) = g₀ * h₀ := by
    rw [zmodPolyModP_X_pow_sub_one, hh₀_eq]
  obtain ⟨⟨g, h⟩, ⟨hg, hh, hgh, hgmap, hhmap⟩, huniq⟩ :=
    existsUnique_monic_factor_lift_zmodPrimePow hFmon hg₀ hh₀ hcop hFmap
  refine ⟨g, ⟨hg, ⟨h, hgh⟩, hgmap⟩, ?_⟩
  rintro g' ⟨hg', ⟨h', hgh'⟩, hg'map⟩
  have hh' : h'.Monic := hg'.of_mul_monic_left (hgh' ▸ hFmon)
  have hh'map : zmodPolyModP p k h' = h₀ := by
    have hmul : g₀ * zmodPolyModP p k h' = g₀ * h₀ := by
      calc g₀ * zmodPolyModP p k h'
          = zmodPolyModP p k g' * zmodPolyModP p k h' := by rw [hg'map]
        _ = zmodPolyModP p k (X ^ n - 1) := by rw [← map_mul, ← hgh']
        _ = g₀ * h₀ := hFmap
    exact mul_left_cancel₀ hg₀.ne_zero hmul
  exact congrArg Prod.fst (huniq (g', h') ⟨hg', hh', hgh', hg'map, hh'map⟩)

/-- Degree-, divisibility-, and coprimality-preserving bijection between monic divisors of
`X ^ n - 1` over `ZMod (p ^ k)` and over `ZMod p` when `p` is prime, `k ≠ 0`, `n ≠ 0`, and
`Nat.Coprime n p`. -/
noncomputable def monicDivisorXPowSubOneEquiv (p k n : ℕ) [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) :
    { g : (ZMod (p ^ k))[X] // g.Monic ∧ g ∣ X ^ n - 1 } ≃
      { g₀ : (ZMod p)[X] // g₀.Monic ∧ g₀ ∣ X ^ n - 1 } where
  toFun g := ⟨zmodPolyModP p k g.1, monic_zmodPolyModP g.2.1, by
    rw [← zmodPolyModP_X_pow_sub_one p k n]
    exact map_dvd (zmodPolyModP p k) g.2.2⟩
  invFun g₀ :=
    ⟨Classical.choose
        (existsUnique_monic_dvd_X_pow_sub_one_lift (p := p) (k := k) (n := n) hnp
          g₀.1 g₀.2.1 g₀.2.2).exists,
      (Classical.choose_spec
        (existsUnique_monic_dvd_X_pow_sub_one_lift (p := p) (k := k) (n := n) hnp
          g₀.1 g₀.2.1 g₀.2.2).exists).1,
      (Classical.choose_spec
        (existsUnique_monic_dvd_X_pow_sub_one_lift (p := p) (k := k) (n := n) hnp
          g₀.1 g₀.2.1 g₀.2.2).exists).2.1⟩
  left_inv g := by
    apply Subtype.ext
    have hu := existsUnique_monic_dvd_X_pow_sub_one_lift (p := p) (k := k) (n := n) hnp
      (zmodPolyModP p k g.1) (monic_zmodPolyModP g.2.1) (by
        rw [← zmodPolyModP_X_pow_sub_one p k n]
        exact map_dvd (zmodPolyModP p k) g.2.2)
    have h1 := Classical.choose_spec hu.exists
    exact hu.unique h1 ⟨g.2.1, g.2.2, rfl⟩
  right_inv g₀ := by
    apply Subtype.ext
    exact (Classical.choose_spec
      (existsUnique_monic_dvd_X_pow_sub_one_lift (p := p) (k := k) (n := n) hnp
        g₀.1 g₀.2.1 g₀.2.2).exists).2.2

/-- Forward evaluation of `monicDivisorXPowSubOneEquiv`. -/
@[simp, grind =]
theorem monicDivisorXPowSubOneEquiv_apply (p k n : ℕ) [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) (g : { g : (ZMod (p ^ k))[X] // g.Monic ∧ g ∣ X ^ n - 1 }) :
    (monicDivisorXPowSubOneEquiv p k n hnp g : (ZMod p)[X]) = zmodPolyModP p k g.1 := rfl

/-- Reduction of the inverse lift under `monicDivisorXPowSubOneEquiv` equals `g₀`. -/
@[simp, grind =]
theorem zmodPolyModP_monicDivisorXPowSubOneEquiv_symm (p k n : ℕ) [Fact p.Prime] [NeZero k]
    [NeZero n] (hnp : Nat.Coprime n p)
    (g₀ : { g₀ : (ZMod p)[X] // g₀.Monic ∧ g₀ ∣ X ^ n - 1 }) :
    zmodPolyModP p k ((monicDivisorXPowSubOneEquiv p k n hnp).symm g₀ : (ZMod (p ^ k))[X]) =
      g₀.1 :=
  congrArg Subtype.val ((monicDivisorXPowSubOneEquiv p k n hnp).apply_symm_apply g₀)

/-- `monicDivisorXPowSubOneEquiv` maps `1` to `1`. -/
@[simp]
theorem monicDivisorXPowSubOneEquiv_one (p k n : ℕ) [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) :
    monicDivisorXPowSubOneEquiv p k n hnp ⟨1, monic_one, one_dvd _⟩ =
      ⟨1, monic_one, one_dvd _⟩ := by
  ext1; simp

/-- `(monicDivisorXPowSubOneEquiv p k n hnp).symm` maps `1` to `1`. -/
@[simp]
theorem monicDivisorXPowSubOneEquiv_symm_one (p k n : ℕ) [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) :
    ((monicDivisorXPowSubOneEquiv p k n hnp).symm ⟨1, monic_one, one_dvd _⟩ : (ZMod (p ^ k))[X]) =
      1 :=
  congrArg Subtype.val ((monicDivisorXPowSubOneEquiv p k n hnp).symm_apply_eq.mpr
    (monicDivisorXPowSubOneEquiv_one p k n hnp).symm)

/-- `monicDivisorXPowSubOneEquiv` maps `X ^ n - 1` to `X ^ n - 1`. -/
@[simp]
theorem monicDivisorXPowSubOneEquiv_X_pow_sub_one (p k n : ℕ) [Fact p.Prime] [NeZero k]
    [NeZero n] (hnp : Nat.Coprime n p) :
    monicDivisorXPowSubOneEquiv p k n hnp
        ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod (p ^ k)) (NeZero.ne n),
          dvd_rfl⟩ =
      ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod p) (NeZero.ne n),
        dvd_rfl⟩ := by
  ext1; simp [zmodPolyModP_X_pow_sub_one]

/-- `(monicDivisorXPowSubOneEquiv p k n hnp).symm` maps `X ^ n - 1` to `X ^ n - 1`. -/
@[simp]
theorem monicDivisorXPowSubOneEquiv_symm_X_pow_sub_one (p k n : ℕ) [Fact p.Prime] [NeZero k]
    [NeZero n] (hnp : Nat.Coprime n p) :
    ((monicDivisorXPowSubOneEquiv p k n hnp).symm
      ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod p) (NeZero.ne n),
        dvd_rfl⟩ : (ZMod (p ^ k))[X]) = X ^ n - 1 :=
  congrArg Subtype.val ((monicDivisorXPowSubOneEquiv p k n hnp).symm_apply_eq.mpr
    (monicDivisorXPowSubOneEquiv_X_pow_sub_one p k n hnp).symm)

/-- Divisibility of monic divisors of `X ^ n - 1` over `ZMod (p ^ k)` is equivalent to
divisibility of their modulo-`p` reductions. -/
theorem dvd_iff_zmodPolyModP_dvd {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) {g₁ g₂ : (ZMod (p ^ k))[X]}
    (hg₁m : g₁.Monic) (hg₁d : g₁ ∣ X ^ n - 1)
    (hg₂m : g₂.Monic) (hg₂d : g₂ ∣ X ^ n - 1) :
    g₁ ∣ g₂ ↔ zmodPolyModP p k g₁ ∣ zmodPolyModP p k g₂ := by
  refine ⟨fun h ↦ map_dvd (zmodPolyModP p k) h, fun h0 ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := h0
  have hsep : (X ^ n - 1 : (ZMod p)[X]).Separable := separable_X_pow_sub_one_zmodP hnp
  have hg₂0_dvd : zmodPolyModP p k g₂ ∣ X ^ n - 1 := by
    rw [← zmodPolyModP_X_pow_sub_one p k n]
    exact map_dvd (zmodPolyModP p k) hg₂d
  have hsep₂ : (zmodPolyModP p k g₂).Separable := hsep.of_dvd hg₂0_dvd
  have hq₀m : q₀.Monic := (monic_zmodPolyModP hg₁m).of_mul_monic_left
    (hq₀ ▸ monic_zmodPolyModP hg₂m)
  have hcop : IsCoprime (zmodPolyModP p k g₁) q₀ := (hq₀ ▸ hsep₂).isCoprime
  obtain ⟨⟨g₁', q⟩, ⟨hg₁'m, hqm, hg₂eq, hg₁'map, -⟩, -⟩ :=
    existsUnique_monic_factor_lift_zmodPrimePow hg₂m (monic_zmodPolyModP hg₁m) hq₀m hcop hq₀
  have hg₁_eq : g₁' = g₁ := by
    have hu := existsUnique_monic_dvd_X_pow_sub_one_lift (p := p) (k := k) (n := n) hnp
      (zmodPolyModP p k g₁) (monic_zmodPolyModP hg₁m) (by
        rw [← zmodPolyModP_X_pow_sub_one p k n]
        exact map_dvd (zmodPolyModP p k) hg₁d)
    exact hu.unique ⟨hg₁'m, (dvd_mul_right g₁' q).trans (hg₂eq ▸ hg₂d), hg₁'map⟩
      ⟨hg₁m, hg₁d, rfl⟩
  rw [← hg₁_eq, hg₂eq]
  exact dvd_mul_right g₁' q

/-- `monicDivisorXPowSubOneEquiv` preserves `natDegree`. -/
theorem natDegree_monicDivisorXPowSubOneEquiv {p k n : ℕ} [Fact p.Prime] [NeZero k] [NeZero n]
    (hnp : Nat.Coprime n p) (g : { g : (ZMod (p ^ k))[X] // g.Monic ∧ g ∣ X ^ n - 1 }) :
    (monicDivisorXPowSubOneEquiv p k n hnp g : (ZMod p)[X]).natDegree = g.1.natDegree :=
  natDegree_zmodPolyModP_of_monic g.2.1

/-- `(monicDivisorXPowSubOneEquiv p k n hnp).symm` preserves `natDegree`. -/
@[simp]
theorem natDegree_monicDivisorXPowSubOneEquiv_symm {p k n : ℕ} [Fact p.Prime] [NeZero k]
    [NeZero n] (hnp : Nat.Coprime n p) (g₀ : { g₀ : (ZMod p)[X] // g₀.Monic ∧ g₀ ∣ X ^ n - 1 }) :
    ((monicDivisorXPowSubOneEquiv p k n hnp).symm g₀ : (ZMod (p ^ k))[X]).natDegree =
      g₀.1.natDegree := by
  have hm := ((monicDivisorXPowSubOneEquiv p k n hnp).symm g₀).2.1
  rw [← natDegree_zmodPolyModP_of_monic hm, zmodPolyModP_monicDivisorXPowSubOneEquiv_symm]

/-- Coprimality of monic divisors of `X ^ n - 1` is preserved by `monicDivisorXPowSubOneEquiv`. -/
theorem isCoprime_monicDivisorXPowSubOneEquiv_iff {p k n : ℕ} [Fact p.Prime] [NeZero k]
    [NeZero n] (hnp : Nat.Coprime n p)
    (g₁ g₂ : { g : (ZMod (p ^ k))[X] // g.Monic ∧ g ∣ X ^ n - 1 }) :
    IsCoprime g₁.1 g₂.1 ↔
      IsCoprime (monicDivisorXPowSubOneEquiv p k n hnp g₁ : (ZMod p)[X])
        (monicDivisorXPowSubOneEquiv p k n hnp g₂ : (ZMod p)[X]) :=
  isCoprime_zmodPrimePow_iff g₁.2.1

end HenselianZMod

end ModularCyclic
