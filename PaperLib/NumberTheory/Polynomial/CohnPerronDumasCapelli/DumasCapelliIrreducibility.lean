/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.Mul
public import TauCeti.NumberTheory.Padics.LogGauge

import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.Kummer.Capelli
import TauCeti.NumberTheory.NewtonPolygon.Irreducible

/-!
# Dumas's `p`-adic Newton Polygon Criterion, Vahlen–Capelli, Perron, and Osada Irreducibility

This module develops classical and `p`-adic irreducibility criteria for univariate polynomials,
built on canonical `Mathlib` and `TauCeti` carriers under standard Lean axioms. For odd-degree and
odd-prime-power binomials, see `Mathlib.FieldTheory.KummerExtension`
(`irreducible_X_pow_sub_C_iff_forall_prime_of_odd` and
`irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two`).

## Main definitions

* `PaperLib.NumberTheory.Polynomial.intPadicAddValuation`: the induced `p`-adic additive valuation
  `ℤ → WithTop ℝ` obtained by restricting `TauCeti.padicRealValuation p` along
  `Int.castRingHom ℚ_[p]`.

## Main results

* `PaperLib.NumberTheory.Polynomial.padicRealValuation_of_ne_zero`,
  `PaperLib.NumberTheory.Polynomial.padicRealValuation_natCast`,
  `PaperLib.NumberTheory.Polynomial.padicRealValuation_intCast`, and
  `PaperLib.NumberTheory.Polynomial.padicRealValuation_ratCast`: evaluation bridges for
  `TauCeti.padicRealValuation p` on nonzero `p`-adic, natural, integer, and rational arguments.
* `PaperLib.NumberTheory.Polynomial.intPadicAddValuation_apply`,
  `PaperLib.NumberTheory.Polynomial.intPadicAddValuation_of_ne_zero`,
  `PaperLib.NumberTheory.Polynomial.intPadicAddValuation_natCast`,
  `PaperLib.NumberTheory.Polynomial.intPadicAddValuation_p`,
  `PaperLib.NumberTheory.Polynomial.intPadicAddValuation_eq_top_iff`, and
  `PaperLib.NumberTheory.Polynomial.intPadicAddValuation_nonneg`: semantic API for
  `PaperLib.NumberTheory.Polynomial.intPadicAddValuation`.
* `PaperLib.NumberTheory.Polynomial.dumas_padicNewtonPolygon_mul`: Dumas's `p`-adic Minkowski-sum
  theorem for Newton polygons and additivity of Newton slope multisets with respect to
  `TauCeti.padicRealValuation p`.
* `PaperLib.NumberTheory.Polynomial.dumas_newtonPolygon_minkowskiSum_irreducible`: Dumas's `p`-adic
  Newton polygon irreducibility theorem in `ℚ_[p][X]` for a single primitive segment of slope
  `-m / n` with `Nat.Coprime m n`.
* `PaperLib.NumberTheory.Polynomial.dumas_irreducible_rat`,
  `PaperLib.NumberTheory.Polynomial.dumas_irreducible_int`, and
  `PaperLib.NumberTheory.Polynomial.eisenstein_irreducible_of_dumas`: rational, integral, and
  classical Eisenstein specializations.
* `PaperLib.NumberTheory.Polynomial.capelli_twoPow_irreducible_iff`,
  `PaperLib.NumberTheory.Polynomial.sophieGermain_binomial_factorization`,
  `PaperLib.NumberTheory.Polynomial.not_irreducible_X_pow_four_add_four`,
  `PaperLib.NumberTheory.Polynomial.irreducible_X_pow_four_add_two_rat`, and
  `PaperLib.NumberTheory.Polynomial.irreducible_X_pow_six_sub_two_rat`: two-power specialization of
  the Vahlen–Capelli criterion (`TauCeti.X_pow_sub_C_irreducible_iff_forall_prime`), Sophie
  Germain's factorization and `4 ∣ n` sharpness counterexample, and concrete rational binomials.
* `PaperLib.NumberTheory.Polynomial.perron_dominantCoeff_irreducible` and
  `PaperLib.NumberTheory.Polynomial.perron_dominantCoeff_irreducible_rat`: Perron's (1907)
  dominant-next-coefficient irreducibility criterion in `ℤ[X]` and `ℚ[X]`.
* `PaperLib.NumberTheory.Polynomial.osada_primeConstant_irreducible` and
  `PaperLib.NumberTheory.Polynomial.osada_primeConstant_irreducible_rat`: Osada's (1987)
  prime-constant-term irreducibility criterion in `ℤ[X]` and `ℚ[X]`.

## References

* G. Dumas, *Sur quelques cas d'irréductibilité des polynômes à coefficients rationnels*,
  J. Math. Pures Appl. (6) 2 (1906), 191–258.
* O. Perron, *Neue Kriterien für die Irreduzibilität algebraischer Gleichungen*,
  J. Reine Angew. Math. 132 (1907), 288–307.
* H. Osada, *The Galois groups of the polynomials `X ^ n + a X ^ l + b`*,
  J. Number Theory 25 (1987), no. 2, 230–238.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. IV & Ch. VI,
  Theorem 9.1, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J. Neukirch, *Algebraic number theory*][Neukirch1992] (1999), Grundlehren 322, Springer-Verlag,
  Berlin, Ch. II, Section 6, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), GTM 138,
  Springer-Verlag, Berlin, Ch. 3, doi:10.1007/978-3-662-02945-9.

## Tags

polynomial irreducibility, Newton polygon, Dumas criterion, Vahlen-Capelli criterion, Perron
criterion, Osada criterion, p-adic valuation
-/

public section

namespace PaperLib.NumberTheory.Polynomial

open _root_.Polynomial

private theorem cubic_int_monic_degree_coeffs (a b c : ℤ) :
    let f : ℤ[X] := X ^ 3 + C a * X ^ 2 + C b * X + C c
    f.Monic ∧ f.natDegree = 3 ∧ f.coeff 0 = c ∧ f.coeff 1 = b ∧ f.coeff 2 = a := by
  intro f
  have hdeg : f.natDegree = 3 := by
    simp only [f]
    compute_degree!
  have hmonic : f.Monic := by
    simp only [f]
    monicity!
  refine ⟨hmonic, hdeg, ?_, ?_, ?_⟩ <;>
    (simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num)

private theorem padicValInt_eq_of_dvd_not_dvd {p : ℕ} [Fact p.Prime] {n : ℤ} {k : ℕ}
    (hn : n ≠ 0) (hdvd : (p : ℤ) ^ k ∣ n) (hndvd : ¬ (p : ℤ) ^ (k + 1) ∣ n) :
    padicValInt p n = k := by
  have hge : k ≤ padicValInt p n := ((padicValInt_dvd_iff k n).mp hdvd).resolve_left hn
  have hlt : ¬ k + 1 ≤ padicValInt p n := fun h ↦
    hndvd ((padicValInt_dvd_iff (k + 1) n).mpr (Or.inr h))
  omega

/-! ### Bridges for `TauCeti.padicRealValuation` and integer restriction -/

section PadicValuation

/-- For nonzero `x : ℚ_[p]`, `TauCeti.padicRealValuation p x` equals
`((x.valuation : ℝ) : WithTop ℝ)`. -/
theorem padicRealValuation_of_ne_zero (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    TauCeti.padicRealValuation p x = ((x.valuation : ℝ) : WithTop ℝ) := by
  rw [TauCeti.padicRealValuation_eq_map, Padic.addValuation.apply hx, WithTop.map_coe]

/-- On nonzero natural numbers `n`, `TauCeti.padicRealValuation p (n : ℚ_[p])` equals
`padicValNat p n`. -/
theorem padicRealValuation_natCast (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    TauCeti.padicRealValuation p (n : ℚ_[p]) = ((padicValNat p n : ℝ) : WithTop ℝ) := by
  have hn' : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [padicRealValuation_of_ne_zero p hn', Padic.valuation_natCast, Int.cast_natCast,
    ← Nat.padicValNat_def]

/-- On nonzero integers `n`, `TauCeti.padicRealValuation p (n : ℚ_[p])` equals
`padicValInt p n`. -/
theorem padicRealValuation_intCast (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    TauCeti.padicRealValuation p (n : ℚ_[p]) = ((padicValInt p n : ℝ) : WithTop ℝ) := by
  have hn' : (n : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [padicRealValuation_of_ne_zero p hn', Padic.valuation_intCast, Int.cast_natCast]

/-- On nonzero rationals `q`, `TauCeti.padicRealValuation p (q : ℚ_[p])` equals
`padicValRat p q`. -/
theorem padicRealValuation_ratCast (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    TauCeti.padicRealValuation p (q : ℚ_[p]) = ((padicValRat p q : ℝ) : WithTop ℝ) := by
  have hq' : (q : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hq
  rw [padicRealValuation_of_ne_zero p hq', Padic.valuation_ratCast]

/-- The integer `p`-adic additive valuation `ℤ → WithTop ℝ`, obtained by restricting
`TauCeti.padicRealValuation p` along `Int.castRingHom ℚ_[p]`. -/
noncomputable def intPadicAddValuation (p : ℕ) [Fact p.Prime] : AddValuation ℤ (WithTop ℝ) :=
  (TauCeti.padicRealValuation p).comap (Int.castRingHom ℚ_[p])

/-- Evaluation of `intPadicAddValuation p` on `n : ℤ`. -/
theorem intPadicAddValuation_apply (p : ℕ) [Fact p.Prime] (n : ℤ) :
    intPadicAddValuation p n = TauCeti.padicRealValuation p (n : ℚ_[p]) := by
  dsimp [intPadicAddValuation]
  rfl

/-- On nonzero integers `n`, `intPadicAddValuation p n` equals `padicValInt p n`. -/
theorem intPadicAddValuation_of_ne_zero (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    intPadicAddValuation p n = ((padicValInt p n : ℝ) : WithTop ℝ) := by
  rw [intPadicAddValuation_apply, padicRealValuation_intCast p hn]

/-- On nonzero natural numbers `n`, `intPadicAddValuation p n` equals `padicValNat p n`. -/
theorem intPadicAddValuation_natCast (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    intPadicAddValuation p n = ((padicValNat p n : ℝ) : WithTop ℝ) := by
  rw [intPadicAddValuation_apply, Int.cast_natCast, padicRealValuation_natCast p hn]

/-- Under `intPadicAddValuation p`, the prime `p` has valuation `1`. -/
@[simp]
theorem intPadicAddValuation_p (p : ℕ) [Fact p.Prime] :
    intPadicAddValuation p p = 1 := by
  rw [intPadicAddValuation_apply, Int.cast_natCast, TauCeti.padicRealValuation_p]

/-- An integer has valuation `⊤` under `intPadicAddValuation p` if and only if it is `0`. -/
@[simp]
theorem intPadicAddValuation_eq_top_iff (p : ℕ) [Fact p.Prime] {n : ℤ} :
    intPadicAddValuation p n = ⊤ ↔ n = 0 := by
  rw [intPadicAddValuation_apply, (TauCeti.padicRealValuation p).top_iff, Int.cast_eq_zero]

/-- The integer `p`-adic additive valuation is always nonnegative. -/
theorem intPadicAddValuation_nonneg (p : ℕ) [Fact p.Prime] (n : ℤ) :
    0 ≤ intPadicAddValuation p n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [intPadicAddValuation_of_ne_zero p hn, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact Nat.cast_nonneg _

end PadicValuation

/-! ### Dumas's Newton Polygon Theorem & Generalized Eisenstein Irreducibility -/

section Dumas

/-- **Dumas's product theorem** for `p`-adic Newton polygons: for nonzero `f, g : ℚ_[p][X]`,
the `p`-adic Newton polygon of `f * g` is the Minkowski sum of those of `f` and `g`, and the
multiset of finite slopes of `f * g` is the multiset sum of the slopes of `f` and `g`. -/
theorem dumas_padicNewtonPolygon_mul (p : ℕ) [Fact p.Prime] {f g : ℚ_[p][X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).newtonPolygon (TauCeti.padicRealValuation p) =
        TauCeti.minkowskiSum (f.newtonPolygon (TauCeti.padicRealValuation p))
          (g.newtonPolygon (TauCeti.padicRealValuation p)) ∧
      (f * g).newtonSlopes (TauCeti.padicRealValuation p) =
        f.newtonSlopes (TauCeti.padicRealValuation p) +
          g.newtonSlopes (TauCeti.padicRealValuation p) := by
  have hv : ∀ x : ℚ_[p], TauCeti.padicRealValuation p x = ⊤ → x = 0 :=
    fun _ hx ↦ (TauCeti.padicRealValuation p).top_iff.mp hx
  have hf_ne := newtonPolygon_ne_top_of_ne_zero (v := TauCeti.padicRealValuation p) hv hf
  have hg_ne := newtonPolygon_ne_top_of_ne_zero (v := TauCeti.padicRealValuation p) hv hg
  exact ⟨newtonPolygon_mul f g (TauCeti.padicRealValuation p),
    newtonSlopes_mul f g (TauCeti.padicRealValuation p) hf_ne hg_ne⟩

/-- **Dumas's `p`-adic Newton polygon irreducibility theorem.**
Suppose `f : ℚ_[p][X]` has degree `n ≥ 1`, `m ≥ 1` with `Nat.Coprime m n`,
`TauCeti.padicRealValuation p (f.coeff 0) = m`,
`TauCeti.padicRealValuation p f.leadingCoeff = 0`, and
`TauCeti.padicRealValuation p (f.coeff i) ≥ m * (n - i) / n` for all `0 < i < n`.
Then the finite Newton slopes of `f` form `n` copies of `-m / n` and `f` is irreducible
in `ℚ_[p][X]`. -/
theorem dumas_newtonPolygon_minkowskiSum_irreducible (p : ℕ) [Fact p.Prime] {f : ℚ_[p][X]}
    {m : ℕ} (hn : 1 ≤ f.natDegree) (hm : 1 ≤ m) (hcop : Nat.Coprime m f.natDegree)
    (h0 : TauCeti.padicRealValuation p (f.coeff 0) = ((m : ℝ) : WithTop ℝ))
    (hlead : TauCeti.padicRealValuation p f.leadingCoeff = 0)
    (hinner : ∀ i : ℕ, 0 < i → i < f.natDegree →
      (((m : ℝ) * (f.natDegree - i : ℕ) / (f.natDegree : ℝ)) : WithTop ℝ) ≤
        TauCeti.padicRealValuation p (f.coeff i)) :
    f.newtonSlopes (TauCeti.padicRealValuation p) =
        Multiset.replicate f.natDegree (-((m : ℝ) / (f.natDegree : ℝ))) ∧
      Irreducible f := by
  -- Step 1: Establish nonzero endpoint heights and spanning range `[0, natDegree]`.
  let v := TauCeti.padicRealValuation p
  have hv : ∀ x : ℚ_[p], v x = ⊤ → x = 0 := fun _ hx ↦ v.top_iff.mp hx
  have hc0 : f.coeff 0 ≠ 0 := fun h ↦ by
    have : (⊤ : WithTop ℝ) = ((m : ℝ) : WithTop ℝ) := by
      simp only [h, AddValuation.map_zero] at h0
      exact h0
    exact WithTop.top_ne_coe this
  have htrail_deg : f.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hc0
  have htr : v f.trailingCoeff ≠ ⊤ := by
    rw [trailingCoeff, htrail_deg, h0]
    exact WithTop.coe_ne_top
  have hld : v f.leadingCoeff ≠ ⊤ := by
    rw [hlead]
    exact WithTop.zero_ne_top
  have htrail_untop : (v f.trailingCoeff).untop₀ = (m : ℝ) := by
    rw [trailingCoeff, htrail_deg, h0, WithTop.untop₀_coe]
  have hnr : (f.natDegree : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < f.natDegree).ne'
  -- Step 2: Show every finite Newton slope equals `-m / natDegree` via the purity criterion.
  have hslopes : f.newtonSlopes v =
      Multiset.replicate f.natDegree (-((m : ℝ) / (f.natDegree : ℝ))) := by
    refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
    · rw [card_newtonSlopes f v hv, htrail_deg, Nat.sub_zero]
    · refine (forall_mem_newtonSlopes_eq_iff htr hld).mpr ⟨?_, fun k ↦ ?_⟩
      · rw [hlead, htrail_untop, htrail_deg, WithTop.untop₀_zero, Nat.cast_zero, sub_zero]
        field_simp
        ring
      · rw [htrail_untop, htrail_deg, Nat.cast_zero, sub_zero]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [h0]
          simp
        · rcases lt_trichotomy k f.natDegree with hkn | rfl | hkn
          · refine le_trans ?_ (hinner k hk hkn)
            rw [WithTop.coe_le_coe, Nat.cast_sub hkn.le]
            field_simp
            ring_nf
            rfl
          · rw [← leadingCoeff, hlead, ← WithTop.coe_zero, WithTop.coe_le_coe]
            field_simp
            simp
          · rw [coeff_eq_zero_of_natDegree_lt hkn, v.map_zero]
            exact le_top
  -- Step 3: Conclude irreducibility from coprimality of `-m` and `f.natDegree`.
  refine ⟨hslopes, ?_⟩
  have hcop_int : (-(m : ℤ)).natAbs.Coprime f.natDegree := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact hcop
  refine irreducible_of_forall_mem_newtonSlopes_eq_div
    (v := v) (fun _ hx ↦ TauCeti.exists_int_padicRealValuation hx) hc0 (by omega)
    (a := -(m : ℤ)) hcop_int ?_
  intro s hs
  rw [hslopes, Multiset.mem_replicate] at hs
  rw [hs.2, Int.cast_neg, Int.cast_natCast, neg_div]

/-- **Dumas's criterion over `ℚ`**: if `f : ℚ[X]` satisfies the Dumas `p`-adic valuation
hypotheses for a prime `p` and `1 ≤ m` coprime to `f.natDegree`, then `f` is irreducible
in `ℚ[X]`. -/
theorem dumas_irreducible_rat (p : ℕ) [Fact p.Prime] {f : ℚ[X]} {m : ℕ}
    (hn : 1 ≤ f.natDegree) (hm : 1 ≤ m) (hcop : Nat.Coprime m f.natDegree)
    (h0 : padicValRat p (f.coeff 0) = (m : ℤ)) (hlead : padicValRat p f.leadingCoeff = 0)
    (hinner : ∀ i : ℕ, 0 < i → i < f.natDegree →
      f.coeff i = 0 ∨
        (m : ℤ) * (f.natDegree - i : ℕ) ≤ (f.natDegree : ℤ) * padicValRat p (f.coeff i)) :
    Irreducible f := by
  let φ : ℚ →+* ℚ_[p] := algebraMap ℚ ℚ_[p]
  have hinj : Function.Injective φ := φ.injective
  have hf_ne : f ≠ 0 := fun hf0 ↦ by simp [hf0] at hn
  have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ by
    rw [hc, padicValRat.zero] at h0
    omega
  have hfl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  have hdeg : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hlead_map : (f.map φ).leadingCoeff = φ f.leadingCoeff :=
    leadingCoeff_map_of_injective hinj f
  have hirr_map : Irreducible (f.map φ) := by
    refine (dumas_newtonPolygon_minkowskiSum_irreducible p (f := f.map φ) (m := m)
      (hdeg ▸ hn) hm (hdeg ▸ hcop) ?_ ?_ ?_).2
    · rw [coeff_map]
      change TauCeti.padicRealValuation p ((f.coeff 0 : ℚ) : ℚ_[p]) = ((m : ℝ) : WithTop ℝ)
      rw [padicRealValuation_ratCast p hc0, h0, Int.cast_natCast]
    · rw [hlead_map]
      change TauCeti.padicRealValuation p ((f.leadingCoeff : ℚ) : ℚ_[p]) = 0
      rw [padicRealValuation_ratCast p hfl, hlead, Int.cast_zero, WithTop.coe_zero]
    · intro i hi0 hi_lt
      rw [hdeg] at hi_lt
      rw [hdeg, coeff_map]
      rcases hinner i hi0 hi_lt with hci | hci
      · rw [hci, map_zero, AddValuation.map_zero]
        exact le_top
      · have hci_ne : f.coeff i ≠ 0 := fun hzero ↦ by
          rw [hzero, padicValRat.zero, mul_zero] at hci
          have : 1 ≤ f.natDegree - i := Nat.sub_pos_of_lt hi_lt
          nlinarith
        change (((m : ℝ) * (f.natDegree - i : ℕ) / (f.natDegree : ℝ)) : WithTop ℝ) ≤
          TauCeti.padicRealValuation p ((f.coeff i : ℚ) : ℚ_[p])
        rw [padicRealValuation_ratCast p hci_ne, WithTop.coe_le_coe]
        have hn_pos : (0 : ℝ) < (f.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hn_pos]
        have hci_real : (m : ℝ) * ((f.natDegree - i : ℕ) : ℝ) ≤
            (padicValRat p (f.coeff i) : ℝ) * (f.natDegree : ℝ) := by
          have := Int.cast_le (R := ℝ).mpr hci
          push_cast at this
          linarith
        exact hci_real
  exact ((isPrimitive_iff_ne_zero f).mpr hf_ne).irreducible_of_irreducible_map_of_injective
    hinj hirr_map

/-- **Dumas's criterion for primitive polynomials in `ℤ[X]`**: if `f : ℤ[X]` is primitive
of degree `n ≥ 1`, `m ≥ 1` is coprime to `n`, `padicValInt p (f.coeff 0) = m`,
`¬ (p : ℤ) ∣ f.leadingCoeff`, and every intermediate coefficient `f.coeff i` (`0 < i < n`)
is either `0` or satisfies `m * (n - i) ≤ n * padicValInt p (f.coeff i)`, then `f` is
irreducible in `ℤ[X]`. -/
theorem dumas_irreducible_int (p : ℕ) [Fact p.Prime] {f : ℤ[X]} {m : ℕ}
    (hf : f.IsPrimitive) (hn : 1 ≤ f.natDegree) (hm : 1 ≤ m) (hcop : Nat.Coprime m f.natDegree)
    (h0 : padicValInt p (f.coeff 0) = m) (hlead : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hinner : ∀ i : ℕ, 0 < i → i < f.natDegree →
      f.coeff i = 0 ∨ m * (f.natDegree - i) ≤ f.natDegree * padicValInt p (f.coeff i)) :
    Irreducible f := by
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf]
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  have hlead_map : (f.map (Int.castRingHom ℚ)).leadingCoeff = (f.leadingCoeff : ℚ) :=
    leadingCoeff_map_of_injective hinj f
  refine dumas_irreducible_rat p (hdeg ▸ hn) hm (hdeg ▸ hcop) ?_ ?_ ?_
  · rw [coeff_map, Int.coe_castRingHom, padicValRat.of_int, h0]
  · rw [hlead_map, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hlead, Nat.cast_zero]
  · intro i hi0 hi_lt
    rw [hdeg] at hi_lt
    rw [hdeg, coeff_map, Int.coe_castRingHom]
    rcases hinner i hi0 hi_lt with hci | hci
    · left
      simp [hci]
    · right
      rw [padicValRat.of_int]
      exact_mod_cast hci

/-- **Eisenstein's irreducibility criterion** deduced as the `m = 1` specialization of
`dumas_irreducible_int`. -/
theorem eisenstein_irreducible_of_dumas (p : ℕ) [Fact p.Prime] {f : ℤ[X]}
    (hf : f.IsPrimitive) (hn : 1 ≤ f.natDegree) (hlead : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hcoeff : ∀ i : ℕ, i < f.natDegree → (p : ℤ) ∣ f.coeff i)
    (h0 : ¬ (p : ℤ) ^ 2 ∣ f.coeff 0) :
    Irreducible f := by
  have hc0_ne : f.coeff 0 ≠ 0 := fun hz ↦ h0 (hz ▸ dvd_zero _)
  have hc0_dvd : (p : ℤ) ^ 1 ∣ f.coeff 0 := by
    rw [pow_one]
    exact hcoeff 0 (by omega)
  have hc0_val : padicValInt p (f.coeff 0) = 1 :=
    padicValInt_eq_of_dvd_not_dvd hc0_ne hc0_dvd h0
  refine dumas_irreducible_int p hf hn le_rfl (Nat.coprime_one_left _) hc0_val hlead ?_
  intro i _ hi_lt
  by_cases hci : f.coeff i = 0
  · exact Or.inl hci
  · right
    have hi_dvd : (p : ℤ) ^ 1 ∣ f.coeff i := by
      rw [pow_one]
      exact hcoeff i hi_lt
    have hge_i : 1 ≤ padicValInt p (f.coeff i) :=
      ((padicValInt_dvd_iff 1 (f.coeff i)).mp hi_dvd).resolve_left hci
    have h1 : f.natDegree - i ≤ f.natDegree := Nat.sub_le _ _
    have h2 : f.natDegree ≤ f.natDegree * padicValInt p (f.coeff i) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

private theorem dumas_nonEisenstein_cubic :
    Irreducible (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]) ∧
      (2 : ℤ) ^ 2 ∣ (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).coeff 0 ∧
      ∀ q : ℕ, q.Prime →
        ¬ (¬ (q : ℤ) ∣ (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).leadingCoeff ∧
          (∀ i < (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).natDegree,
            (q : ℤ) ∣ (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).coeff i) ∧
          ¬ (q : ℤ) ^ 2 ∣ (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).coeff 0) := by
  let f : ℤ[X] := X ^ 3 + 6 * X ^ 2 + 4
  have hf_eq : f = X ^ 3 + C (6 : ℤ) * X ^ 2 + C (0 : ℤ) * X + C (4 : ℤ) := by
    simp [f, map_ofNat]
  obtain ⟨hmonic, hdeg, h0, h1, h2⟩ := cubic_int_monic_degree_coeffs 6 0 4
  rw [← hf_eq] at hmonic hdeg h0 h1 h2
  have hf_irr : Irreducible f := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv4 : padicValInt 2 4 = 2 :=
      padicValInt_eq_of_dvd_not_dvd (by decide) (by decide) (by decide)
    have hv6 : padicValInt 2 6 = 1 :=
      padicValInt_eq_of_dvd_not_dvd (by decide) (by decide) (by decide)
    refine dumas_irreducible_int 2 (m := 2) hmonic.isPrimitive (by omega) (by decide)
      (by rw [hdeg]; decide) (by rw [h0, hv4])
      (by rw [hmonic.leadingCoeff]; decide) ?_
    intro i hi0 hi_lt
    rw [hdeg] at hi_lt
    have hi12 : i = 1 ∨ i = 2 := by omega
    rcases hi12 with rfl | rfl
    · exact Or.inl h1
    · right
      rw [hdeg, h2, hv6]
      norm_num
  refine ⟨hf_irr, by rw [h0]; decide, fun q hq ⟨_, hq_coeff, hq_nsq⟩ ↦ ?_⟩
  have hq4 : (q : ℤ) ∣ 4 := by
    have := hq_coeff 0 (by rw [hdeg]; decide)
    rwa [h0] at this
  have hq_eq2 : q = 2 := by
    have hq_nat : q ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq_nat)
  subst hq_eq2
  exact hq_nsq (by rw [h0]; decide)

-- Separation check: `X ^ 3 + 6 * X ^ 2 + 4` is irreducible over `ℤ` via Dumas (`p = 2, m = 2`),
-- whereas Eisenstein's criterion fails at every prime `q`.
example :
    Irreducible (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]) ∧
      (2 : ℤ) ^ 2 ∣ (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).coeff 0 ∧
      ∀ q : ℕ, q.Prime →
        ¬ (¬ (q : ℤ) ∣ (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).leadingCoeff ∧
          (∀ i < (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).natDegree,
            (q : ℤ) ∣ (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).coeff i) ∧
          ¬ (q : ℤ) ^ 2 ∣ (X ^ 3 + 6 * X ^ 2 + 4 : ℤ[X]).coeff 0) :=
  dumas_nonEisenstein_cubic

end Dumas

/-! ### Vahlen–Capelli Binomial Irreducibility Criterion -/

section VahlenCapelli

/-- **Capelli's theorem for powers of two** (`k ≥ 2`): `X ^ (2 ^ k) - C a` is irreducible over `K`
iff `a` is neither a square nor of the form `-4 * b ^ 4` in `K`. -/
theorem capelli_twoPow_irreducible_iff {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) {a : K} :
    Irreducible (X ^ 2 ^ k - C a) ↔
      (∀ b : K, b ^ 2 ≠ a) ∧ ∀ b : K, -4 * b ^ 4 ≠ a := by
  have hk0 : (2 ^ k : ℕ) ≠ 0 := by positivity
  rw [TauCeti.X_pow_sub_C_irreducible_iff_forall_prime hk0]
  have h4 : 4 ∣ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ k := pow_dvd_pow 2 hk
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 2 Nat.prime_two (dvd_pow_self 2 (by omega)), h2 h4⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun p hp hpk ↦ ?_, fun _ ↦ h2⟩⟩
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpk)
  subst hp2
  exact h1

/-- **Sophie Germain factorization identity**: `X ^ 4 + C (4 * b ^ 4)` splits into two quadratic
factors over any commutative ring. -/
theorem sophieGermain_binomial_factorization {R : Type*} [CommRing R] (b : R) :
    X ^ 4 + C (4 * b ^ 4) =
      (X ^ 2 + C (2 * b) * X + C (2 * b ^ 2)) *
        (X ^ 2 - C (2 * b) * X + C (2 * b ^ 2)) := by
  simp only [map_mul, map_pow, map_ofNat]
  linear_combination pow_four_add_four_mul_pow_four' (a := (X : R[X])) (b := C b)

/-- Sharpness of the `4 ∣ n` hypothesis in the Vahlen–Capelli theorem: `X ^ 4 + 4` is reducible
over `ℚ`, despite `-4` not being a square in `ℚ`. -/
theorem not_irreducible_X_pow_four_add_four :
    ¬ Irreducible (X ^ 4 + 4 : ℚ[X]) := by
  have hfac : (X ^ 4 + 4 : ℚ[X]) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    have h := sophieGermain_binomial_factorization (1 : ℚ)
    simp only [one_pow, mul_one, map_ofNat] at h
    exact h
  intro hirr
  rw [hfac] at hirr
  have hu1 : ¬ IsUnit (X ^ 2 + C (2 : ℚ) * X + C 2) := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    have hdeg : (X ^ 2 + C (2 : ℚ) * X + C 2).natDegree = 2 := by compute_degree!
    omega
  have hu2 : ¬ IsUnit (X ^ 2 - C (2 : ℚ) * X + C 2) := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    have hdeg : (X ^ 2 - C (2 : ℚ) * X + C 2).natDegree = 2 := by compute_degree!
    omega
  exact (hirr.isUnit_or_isUnit rfl).elim hu1 hu2

private theorem rat_pow_ne_two {k : ℕ} (hk : 2 ≤ k) (b : ℚ) : b ^ k ≠ 2 := by
  intro hb
  have hb0 : b ≠ 0 := fun h0 ↦ by
    have hk0 : k ≠ 0 := by omega
    simp [h0, hk0] at hb
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval := congrArg (padicValRat 2) hb
  rw [padicValRat.pow, show padicValRat 2 2 = 1 from padicValRat.self (by norm_num)] at hval
  have hk_int : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hdvd : (k : ℤ) ∣ 1 := ⟨padicValRat 2 b, hval.symm⟩
  have := Int.le_of_dvd (by norm_num) hdvd
  omega

/-- Concrete Vahlen–Capelli theorem over `ℚ`: `X ^ 4 + 2` is irreducible in `ℚ[X]`. -/
theorem irreducible_X_pow_four_add_two_rat :
    Irreducible (X ^ 4 + 2 : ℚ[X]) := by
  have heq : (X ^ 4 + 2 : ℚ[X]) = X ^ 4 - C (-2 : ℚ) := by
    simp [sub_eq_add_neg, map_ofNat]
  rw [heq, TauCeti.X_pow_sub_C_irreducible_iff_forall_prime (by norm_num : (4 : ℕ) ≠ 0)]
  refine ⟨fun p hp hp4 b hb ↦ ?_, fun _ b hb ↦ ?_⟩
  · have hp4' : p ∣ 2 ^ 2 := by
      rwa [show (4 : ℕ) = 2 ^ 2 by norm_num] at hp4
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp4')
    subst hp2
    nlinarith [sq_nonneg b]
  · have hb4 : 2 * b ^ 4 = 1 := by linarith
    have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hb4
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval := congrArg (padicValRat 2) hb4
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 4 hb0),
      show padicValRat 2 2 = 1 from padicValRat.self (by norm_num),
      padicValRat.pow, padicValRat.one] at hval
    omega

/-- Concrete Vahlen–Capelli theorem over `ℚ`: `X ^ 6 - 2` is irreducible in `ℚ[X]`. -/
theorem irreducible_X_pow_six_sub_two_rat :
    Irreducible (X ^ 6 - 2 : ℚ[X]) := by
  have heq : (X ^ 6 - 2 : ℚ[X]) = X ^ 6 - C (2 : ℚ) := by
    simp [map_ofNat]
  rw [heq, TauCeti.X_pow_sub_C_irreducible_iff_forall_prime (by norm_num : (6 : ℕ) ≠ 0)]
  refine ⟨fun p hp hp6 b ↦ ?_, fun h4 ↦ absurd h4 (by decide)⟩
  exact rat_pow_ne_two hp.two_le b

end VahlenCapelli

/-! ### Perron's (1907) and Osada's (1987) Dominant-Coefficient Criteria -/

section PerronOsada

private theorem norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private theorem abs_eq_one_of_mul_eq_one {a b : ℤ} (h : a * b = 1) : |a| = 1 ∧ |b| = 1 := by
  have hab : a.natAbs * b.natAbs = 1 := by
    have := congrArg Int.natAbs h
    rwa [Int.natAbs_mul] at this
  have ha1 : a.natAbs = 1 := Nat.dvd_one.mp ⟨b.natAbs, hab.symm⟩
  have hb1 : b.natAbs = 1 := Nat.dvd_one.mp ⟨a.natAbs, (mul_comm a.natAbs b.natAbs ▸ hab).symm⟩
  exact ⟨by rw [Int.abs_eq_natAbs, ha1]; rfl, by rw [Int.abs_eq_natAbs, hb1]; rfl⟩

private theorem one_le_natDegree_of_not_isUnit_of_abs_leadingCoeff {g : ℤ[X]}
    (hg : ¬ IsUnit g) (hlead : |g.leadingCoeff| = 1) : 1 ≤ g.natDegree := by
  by_contra! hlt
  have hg0 : g.natDegree = 0 := by omega
  apply hg
  rw [eq_C_of_natDegree_eq_zero hg0]
  refine isUnit_C.mpr ?_
  have : g.coeff 0 = g.leadingCoeff := by rw [leadingCoeff, hg0]
  rw [this]
  exact Int.isUnit_iff_abs_eq.mpr hlead

private theorem int_nontrivial_factors_props {f g h : ℤ[X]} (hf : f.Monic)
    (hmul : f = g * h) (hg_nu : ¬ IsUnit g) (hh_nu : ¬ IsUnit h) :
    |g.leadingCoeff| = 1 ∧ |h.leadingCoeff| = 1 ∧ 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree := by
  have hlead_mul : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hmul, hf.leadingCoeff]
  obtain ⟨hg_lead, hh_lead⟩ := abs_eq_one_of_mul_eq_one hlead_mul
  exact ⟨hg_lead, hh_lead,
    one_le_natDegree_of_not_isUnit_of_abs_leadingCoeff hg_nu hg_lead,
    one_le_natDegree_of_not_isUnit_of_abs_leadingCoeff hh_nu hh_lead⟩

private theorem multiset_prod_lt_one_of_lt_one (s : Multiset ℝ) (hs : s ≠ 0)
    (h0 : ∀ r ∈ s, 0 ≤ r) (h1 : ∀ r ∈ s, r < 1) : s.prod < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht
      rw [Multiset.prod_cons, Multiset.prod_zero, mul_one]
      exact h1 a (Multiset.mem_cons_self a 0)
    · have ha0 : 0 ≤ a := h0 a (Multiset.mem_cons_self a t)
      have ha1 : a < 1 := h1 a (Multiset.mem_cons_self a t)
      have ht0 : 0 ≤ t.prod :=
        Multiset.prod_nonneg fun r hr ↦ h0 r (Multiset.mem_cons_of_mem hr)
      have ht1 : t.prod < 1 := ih ht (fun r hr ↦ h0 r (Multiset.mem_cons_of_mem hr))
        (fun r hr ↦ h1 r (Multiset.mem_cons_of_mem hr))
      rw [Multiset.prod_cons]
      nlinarith

private theorem one_lt_multiset_prod_of_one_lt (s : Multiset ℝ) (hs : s ≠ 0)
    (h1 : ∀ r ∈ s, 1 < r) : 1 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht
      rw [Multiset.prod_cons, Multiset.prod_zero, mul_one]
      exact h1 a (Multiset.mem_cons_self a 0)
    · have ha1 : 1 < a := h1 a (Multiset.mem_cons_self a t)
      have ht1 : 1 < t.prod := ih ht fun r hr ↦ h1 r (Multiset.mem_cons_of_mem hr)
      rw [Multiset.prod_cons]
      nlinarith

private theorem complex_map_coeff_zero_norm_eq_prod_roots {g : ℤ[X]}
    (hg_lead : |g.leadingCoeff| = 1) :
    ‖(g.map (Int.castRingHom ℂ)).coeff 0‖ =
      ((g.map (Int.castRingHom ℂ)).roots.map norm).prod := by
  let G : ℂ[X] := g.map (Int.castRingHom ℂ)
  have hG_splits : G.Splits := IsAlgClosed.splits G
  have hG_lead : G.leadingCoeff = ((g.leadingCoeff : ℤ) : ℂ) :=
    leadingCoeff_map_of_injective Int.cast_injective g
  rw [hG_splits.coeff_zero_eq_leadingCoeff_mul_prod_roots, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, hG_lead, Complex.norm_intCast,
    show (|g.leadingCoeff| : ℝ) = 1 by exact_mod_cast hg_lead, one_mul, norm_multiset_prod]

private theorem exists_root_norm_ge_one_of_int_factor {g : ℤ[X]} (hg_deg : 1 ≤ g.natDegree)
    (hg_lead : |g.leadingCoeff| = 1) (hg0 : g.coeff 0 ≠ 0) :
    ∃ z ∈ (g.map (Int.castRingHom ℂ)).roots, 1 ≤ ‖z‖ := by
  let G : ℂ[X] := g.map (Int.castRingHom ℂ)
  have hG_splits : G.Splits := IsAlgClosed.splits G
  have hG_deg : G.natDegree = g.natDegree := natDegree_map_eq_of_injective Int.cast_injective g
  have hG_card : G.roots.card = G.natDegree := hG_splits.natDegree_eq_card_roots.symm
  have hG_roots_ne : G.roots ≠ 0 := by
    intro hzero
    rw [hzero, Multiset.card_zero] at hG_card
    omega
  have hc0_norm : 1 ≤ ‖G.coeff 0‖ := by
    rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    have : (1 : ℤ) ≤ |g.coeff 0| := Int.one_le_abs hg0
    exact_mod_cast this
  have hprod_ge : 1 ≤ (G.roots.map norm).prod := by
    rw [← complex_map_coeff_zero_norm_eq_prod_roots hg_lead]
    exact hc0_norm
  by_contra! hlt
  have hlt' : (G.roots.map norm).prod < 1 := by
    refine multiset_prod_lt_one_of_lt_one _ (mt Multiset.map_eq_zero.mp hG_roots_ne) ?_ ?_
    · intro r hr
      rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
      exact norm_nonneg z
    · intro r hr
      rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
      exact hlt z hz
  linarith

private theorem perron_quotient_roots_lt_one {f : ℤ[X]} (hf : f.Monic) (hn : 2 ≤ f.natDegree)
    (hdom : 1 + ∑ i ∈ Finset.range (f.natDegree - 1), |f.coeff i| < |f.coeff (f.natDegree - 1)|)
    {α : ℂ} (hα_norm : 1 ≤ ‖α‖)
    {q : ℂ[X]} (hq : f.map (Int.castRingHom ℂ) = (X - C α) * q) :
    ∀ β ∈ q.roots, ‖β‖ < 1 := by
  -- Step 1: Extract degree and coefficient recurrence relations for `F = (X - α) * q`.
  let n := f.natDegree
  let F : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hF_monic : F.Monic := hf.map (Int.castRingHom ℂ)
  have hF_deg : F.natDegree = n := natDegree_map_eq_of_injective Int.cast_injective f
  have hq_monic : q.Monic := Monic.of_mul_monic_left (monic_X_sub_C α) (hq ▸ hF_monic)
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  have hq_deg : q.natDegree = n - 1 := by
    have := congrArg natDegree hq
    rw [hF_deg, natDegree_mul (X_sub_C_ne_zero α) hq_ne, natDegree_X_sub_C] at this
    omega
  have ha_norm : ∀ i, ‖F.coeff i‖ = |(f.coeff i : ℝ)| := fun i ↦ by simp [F]
  have hcoeff_zero : F.coeff 0 = -α * q.coeff 0 := by
    have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hq
    change F.coeff 0 = ((X - C α) * q).coeff 0 at h1
    rw [sub_mul, coeff_sub, mul_coeff_zero, coeff_X_zero, zero_mul, zero_sub, coeff_C_mul] at h1
    rw [h1, neg_mul]
  have hcoeff_succ : ∀ j : ℕ, F.coeff (j + 1) = q.coeff j - α * q.coeff (j + 1) := fun j ↦ by
    have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff (j + 1)) hq
    change F.coeff (j + 1) = ((X - C α) * q).coeff (j + 1) at h1
    rwa [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul] at h1
  have hq_top : q.coeff (n - 1) = 1 := by
    rw [← hq_deg]
    exact hq_monic.coeff_natDegree
  have h_n_split : n - 1 = (n - 2) + 1 := by omega
  have h_top_coeff : F.coeff (n - 1) = q.coeff (n - 2) - α := by
    have h1 := hcoeff_succ (n - 2)
    rw [← h_n_split, hq_top, mul_one] at h1
    exact h1
  -- Step 2: Sum the triangle inequalities across `q`'s coefficients to prove `T < 1`.
  let S : ℝ := ∑ i ∈ Finset.range (n - 1), ‖F.coeff i‖
  let T : ℝ := ∑ k ∈ Finset.range (n - 1), ‖q.coeff k‖
  have hS_bound : 1 + S < ‖F.coeff (n - 1)‖ := by
    have hdom_real : (1 : ℝ) + ∑ i ∈ Finset.range (n - 1), |(f.coeff i : ℝ)| <
        |(f.coeff (n - 1) : ℝ)| := by
      have := Int.cast_lt (R := ℝ).mpr hdom
      push_cast at this
      exact this
    simpa only [S, ha_norm] using hdom_real
  have hα_lower : ‖F.coeff (n - 1)‖ ≤ ‖q.coeff (n - 2)‖ + ‖α‖ := by
    rw [h_top_coeff]
    exact norm_sub_le _ _
  have hsum_ineq : ‖α‖ * T ≤ S + (T - ‖q.coeff (n - 2)‖) := by
    have hT_split : T = (∑ j ∈ Finset.range (n - 2), ‖q.coeff j‖) + ‖q.coeff (n - 2)‖ := by
      simp only [T]
      rw [h_n_split, Finset.sum_range_succ]
    have hS_split : S = ‖F.coeff 0‖ + ∑ j ∈ Finset.range (n - 2), ‖F.coeff (j + 1)‖ := by
      simp only [S]
      rw [h_n_split, Finset.sum_range_succ', add_comm]
    have hL : ‖α‖ * T = ‖α‖ * ‖q.coeff 0‖ +
        ∑ j ∈ Finset.range (n - 2), ‖α‖ * ‖q.coeff (j + 1)‖ := by
      simp only [T, Finset.mul_sum]
      rw [h_n_split, Finset.sum_range_succ', add_comm]
    have h0_eq : ‖α‖ * ‖q.coeff 0‖ = ‖F.coeff 0‖ := by
      rw [hcoeff_zero, norm_mul, norm_neg]
    have hstep : ∀ j ∈ Finset.range (n - 2),
        ‖α‖ * ‖q.coeff (j + 1)‖ ≤ ‖q.coeff j‖ + ‖F.coeff (j + 1)‖ := fun j _ ↦ by
      have heq : α * q.coeff (j + 1) = q.coeff j - F.coeff (j + 1) := by
        rw [hcoeff_succ j]
        ring
      calc
        ‖α‖ * ‖q.coeff (j + 1)‖ = ‖α * q.coeff (j + 1)‖ := (norm_mul _ _).symm
        _ = ‖q.coeff j - F.coeff (j + 1)‖ := by rw [heq]
        _ ≤ ‖q.coeff j‖ + ‖F.coeff (j + 1)‖ := norm_sub_le _ _
    have hsum_step : ∑ j ∈ Finset.range (n - 2), ‖α‖ * ‖q.coeff (j + 1)‖ ≤
        (∑ j ∈ Finset.range (n - 2), ‖q.coeff j‖) +
          ∑ j ∈ Finset.range (n - 2), ‖F.coeff (j + 1)‖ := by
      calc
        ∑ j ∈ Finset.range (n - 2), ‖α‖ * ‖q.coeff (j + 1)‖ ≤
            ∑ j ∈ Finset.range (n - 2), (‖q.coeff j‖ + ‖F.coeff (j + 1)‖) :=
          Finset.sum_le_sum hstep
        _ = (∑ j ∈ Finset.range (n - 2), ‖q.coeff j‖) +
            ∑ j ∈ Finset.range (n - 2), ‖F.coeff (j + 1)‖ := Finset.sum_add_distrib
    linarith
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdiff_nonneg : 0 ≤ (‖α‖ - 1) * T := mul_nonneg (by linarith) hT_nonneg
  have hb_le_S : ‖q.coeff (n - 2)‖ ≤ S := by linarith
  have hT_lt_one : T < 1 := by
    have h1 : (‖α‖ - 1) * T ≤ S - ‖q.coeff (n - 2)‖ := by linarith
    have h2 : S - ‖q.coeff (n - 2)‖ < ‖α‖ - 1 := by linarith
    nlinarith
  -- Step 3: Any root `β` of `q` with `‖β‖ ≥ 1` forces `1 ≤ T`, contradiction.
  intro β hβ
  have hβ_root : q.IsRoot β := isRoot_of_mem_roots hβ
  by_contra! hβ1
  have hβ_eval : β ^ (n - 1) = -∑ k ∈ Finset.range (n - 1), q.coeff k * β ^ k := by
    have hev := hβ_root.eq_zero
    rw [eval_eq_sum_range, hq_deg, Finset.sum_range_succ, hq_top, one_mul] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hpow_le : ∀ k ∈ Finset.range (n - 1), ‖β‖ ^ k ≤ ‖β‖ ^ (n - 1) := fun k hk ↦
    pow_le_pow_right₀ hβ1 (Finset.mem_range.mp hk).le
  have hnorm_eq : ‖β‖ ^ (n - 1) ≤ T * ‖β‖ ^ (n - 1) := by
    calc
      ‖β‖ ^ (n - 1) = ‖β ^ (n - 1)‖ := (norm_pow _ _).symm
      _ = ‖∑ k ∈ Finset.range (n - 1), q.coeff k * β ^ k‖ := by rw [hβ_eval, norm_neg]
      _ ≤ ∑ k ∈ Finset.range (n - 1), ‖q.coeff k * β ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (n - 1), ‖q.coeff k‖ * ‖β‖ ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range (n - 1), ‖q.coeff k‖ * ‖β‖ ^ (n - 1) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact mul_le_mul_of_nonneg_left (hpow_le k hk) (norm_nonneg _)
      _ = T * ‖β‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
  have hpow_pos : 0 < ‖β‖ ^ (n - 1) := pow_pos (by linarith) _
  nlinarith

/-- **Perron's irreducibility criterion (1907)**: a monic polynomial `f : ℤ[X]` of degree
`n ≥ 2` with `f.coeff 0 ≠ 0` and `1 + ∑ i < n - 1, |f.coeff i| < |f.coeff (n - 1)|` is
irreducible in `ℤ[X]`. -/
theorem perron_dominantCoeff_irreducible {f : ℤ[X]} (hf : f.Monic) (hn : 2 ≤ f.natDegree)
    (h0 : f.coeff 0 ≠ 0)
    (hdom : 1 + ∑ i ∈ Finset.range (f.natDegree - 1), |f.coeff i| <
      |f.coeff (f.natDegree - 1)|) :
    Irreducible f := by
  have hnot_unit : ¬ IsUnit f := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnot_unit, fun g h hmul ↦ ?_⟩
  by_contra! hboth
  rcases hboth with ⟨hg_nu, hh_nu⟩
  obtain ⟨hg_lead, hh_lead, hg_deg, hh_deg⟩ :=
    int_nontrivial_factors_props hf hmul hg_nu hh_nu
  have hg0 : g.coeff 0 ≠ 0 := fun hg_zero ↦
    h0 (by rw [hmul, mul_coeff_zero, hg_zero, zero_mul])
  have hh0 : h.coeff 0 ≠ 0 := fun hh_zero ↦
    h0 (by rw [hmul, mul_coeff_zero, hh_zero, mul_zero])
  obtain ⟨α, hα_mem, hα_norm⟩ := exists_root_norm_ge_one_of_int_factor hg_deg hg_lead hg0
  obtain ⟨β, hβ_mem, hβ_norm⟩ := exists_root_norm_ge_one_of_int_factor hh_deg hh_lead hh0
  let F : ℂ[X] := f.map (Int.castRingHom ℂ)
  let G : ℂ[X] := g.map (Int.castRingHom ℂ)
  let H : ℂ[X] := h.map (Int.castRingHom ℂ)
  have hF_mul : F = G * H := by simp [F, G, H, hmul, Polynomial.map_mul]
  have hF_ne : F ≠ 0 := (hf.map (Int.castRingHom ℂ)).ne_zero
  have hF_roots : F.roots = G.roots + H.roots := by
    rw [hF_mul, roots_mul (hF_mul ▸ hF_ne)]
  have hα_root : F.IsRoot α := by
    apply isRoot_of_mem_roots
    rw [hF_roots]
    exact Multiset.mem_add.mpr (Or.inl hα_mem)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hα_root
  have hq_roots : {α} + q.roots = G.roots + H.roots := by
    rw [← roots_X_sub_C α, ← roots_mul (hq ▸ hF_ne), ← hq, hF_roots]
  have hG_erase : G.roots = α ::ₘ G.roots.erase α := (Multiset.cons_erase hα_mem).symm
  have hq_roots' : q.roots = G.roots.erase α + H.roots := by
    rw [hG_erase, ← Multiset.singleton_add, add_assoc] at hq_roots
    exact add_left_cancel hq_roots
  have hβ_q : β ∈ q.roots := by
    rw [hq_roots']
    exact Multiset.mem_add.mpr (Or.inr hβ_mem)
  have hβ_lt := perron_quotient_roots_lt_one hf hn hdom hα_norm hq β hβ_q
  linarith

/-- **Perron's irreducibility criterion over `ℚ`**: under the same dominant-coefficient hypotheses,
`f.map (algebraMap ℤ ℚ)` is irreducible in `ℚ[X]`. -/
theorem perron_dominantCoeff_irreducible_rat {f : ℤ[X]} (hf : f.Monic) (hn : 2 ≤ f.natDegree)
    (h0 : f.coeff 0 ≠ 0)
    (hdom : 1 + ∑ i ∈ Finset.range (f.natDegree - 1), |f.coeff i| <
      |f.coeff (f.natDegree - 1)|) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  have hmap : f.map (algebraMap ℤ ℚ) = f.map (Int.castRingHom ℚ) := rfl
  rw [hmap, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive]
  exact perron_dominantCoeff_irreducible hf hn h0 hdom

private theorem perron_cubic_example :
    Irreducible (X ^ 3 + 5 * X ^ 2 + X + 2 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 3 + 5 * X ^ 2 + X + 2
  have hf_eq : f = X ^ 3 + C (5 : ℤ) * X ^ 2 + C (1 : ℤ) * X + C (2 : ℤ) := by
    simp [f, map_ofNat]
  obtain ⟨hmonic, hdeg, hc0, hc1, hc2⟩ := cubic_int_monic_degree_coeffs 5 1 2
  rw [← hf_eq] at hmonic hdeg hc0 hc1 hc2
  change Irreducible f
  have hsum : ∑ i ∈ Finset.range (f.natDegree - 1), |f.coeff i| = 3 := by
    rw [hdeg]
    simp only [Nat.add_one_sub_one, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    rw [hc0, hc1]
    norm_num
  refine perron_dominantCoeff_irreducible hmonic (by omega) (by rw [hc0]; decide) ?_
  rw [hsum, hdeg, hc2]
  norm_num

-- Non-vacuity sanity witness for Perron's criterion: `X ^ 3 + 5 * X ^ 2 + X + 2` in `ℤ[X]`.
example : Irreducible (X ^ 3 + 5 * X ^ 2 + X + 2 : ℤ[X]) :=
  perron_cubic_example

private theorem osada_all_roots_norm_gt_one {f : ℤ[X]} (hf : f.Monic) (hn : 2 ≤ f.natDegree)
    {p : ℕ} (hc0 : |f.coeff 0| = (p : ℤ))
    (hdom : 1 + ∑ i ∈ Finset.Ico 1 f.natDegree, |f.coeff i| < (p : ℤ)) :
    ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖ := by
  let n := f.natDegree
  let F : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hF_monic : F.Monic := hf.map (Int.castRingHom ℂ)
  have hF_deg : F.natDegree = n := natDegree_map_eq_of_injective Int.cast_injective f
  intro z hz
  have hz_root : F.IsRoot z := isRoot_of_mem_roots hz
  by_contra! hz1
  have hF_top : F.coeff n = 1 := hF_deg ▸ hF_monic.coeff_natDegree
  have hev : F.eval z = F.coeff 0 + (∑ i ∈ Finset.Ico 1 n, F.coeff i * z ^ i) + z ^ n := by
    rw [eval_eq_sum_range, hF_deg, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ n), hF_top, one_mul,
      pow_zero, mul_one, add_assoc]
  have h0_eq : F.coeff 0 = -(z ^ n + ∑ i ∈ Finset.Ico 1 n, F.coeff i * z ^ i) := by
    have hz0 : F.eval z = 0 := hz_root.eq_zero
    rw [hev, add_assoc, add_comm _ (z ^ n)] at hz0
    exact eq_neg_of_add_eq_zero_left hz0
  have hc0_norm : ‖F.coeff 0‖ = (p : ℝ) := by
    rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast hc0
  have hbound : ‖F.coeff 0‖ ≤ 1 + ∑ i ∈ Finset.Ico 1 n, ‖F.coeff i‖ := by
    calc
      ‖F.coeff 0‖ = ‖z ^ n + ∑ i ∈ Finset.Ico 1 n, F.coeff i * z ^ i‖ := by
        rw [h0_eq, norm_neg]
      _ ≤ ‖z ^ n‖ + ‖∑ i ∈ Finset.Ico 1 n, F.coeff i * z ^ i‖ := norm_add_le _ _
      _ ≤ ‖z‖ ^ n + ∑ i ∈ Finset.Ico 1 n, ‖F.coeff i * z ^ i‖ := by
        rw [norm_pow]
        gcongr
        exact norm_sum_le _ _
      _ ≤ 1 + ∑ i ∈ Finset.Ico 1 n, ‖F.coeff i‖ := by
        have hzn : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
        refine add_le_add hzn (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1)
  have hdom_real : 1 + ∑ i ∈ Finset.Ico 1 n, ‖F.coeff i‖ < (p : ℝ) := by
    have := Int.cast_lt (R := ℝ).mpr hdom
    push_cast at this
    simpa only [F, coeff_map, Int.coe_castRingHom, Complex.norm_intCast] using this
  linarith

private theorem osada_factor_const_ne_one {f g : ℤ[X]} (hf : f.Monic)
    (hroots : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖)
    (hg_dvd : g ∣ f) (hg_deg : 1 ≤ g.natDegree) (hg_lead : |g.leadingCoeff| = 1) :
    |g.coeff 0| ≠ 1 := by
  intro hg0
  let F : ℂ[X] := f.map (Int.castRingHom ℂ)
  let G : ℂ[X] := g.map (Int.castRingHom ℂ)
  have hF_ne : F ≠ 0 := (hf.map (Int.castRingHom ℂ)).ne_zero
  have hGF : G ∣ F := map_dvd (Int.castRingHom ℂ) hg_dvd
  have hG_le : G.roots ≤ F.roots := roots.le_of_dvd hF_ne hGF
  have hG_splits : G.Splits := IsAlgClosed.splits G
  have hG_deg : G.natDegree = g.natDegree := natDegree_map_eq_of_injective Int.cast_injective g
  have hG_roots_ne : G.roots ≠ 0 := by
    intro hzero
    have := hG_splits.natDegree_eq_card_roots
    rw [hzero, Multiset.card_zero] at this
    omega
  have hprod_gt : 1 < (G.roots.map norm).prod := by
    refine one_lt_multiset_prod_of_one_lt _ (mt Multiset.map_eq_zero.mp hG_roots_ne) ?_
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
    exact hroots z (Multiset.mem_of_le hG_le hz)
  have hnorm_eq : ‖G.coeff 0‖ = (G.roots.map norm).prod :=
    complex_map_coeff_zero_norm_eq_prod_roots hg_lead
  have hnorm_one : ‖G.coeff 0‖ = 1 := by
    rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast hg0
  linarith

/-- **Osada's irreducibility criterion (1987)**: if `f : ℤ[X]` is monic of degree `n ≥ 2`,
`|f.coeff 0| = p` is prime, and `1 + ∑ i ∈ Ico 1 n, |f.coeff i| < p`, then `f` is irreducible
in `ℤ[X]`. -/
theorem osada_primeConstant_irreducible {f : ℤ[X]} (hf : f.Monic) (hn : 2 ≤ f.natDegree)
    {p : ℕ} (hp : p.Prime) (hc0 : |f.coeff 0| = (p : ℤ))
    (hdom : 1 + ∑ i ∈ Finset.Ico 1 f.natDegree, |f.coeff i| < (p : ℤ)) :
    Irreducible f := by
  have hnot_unit : ¬ IsUnit f := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  have hroots := osada_all_roots_norm_gt_one hf hn hc0 hdom
  refine ⟨hnot_unit, fun g h hmul ↦ ?_⟩
  by_contra! hboth
  rcases hboth with ⟨hg_nu, hh_nu⟩
  obtain ⟨hg_lead, hh_lead, hg_deg, hh_deg⟩ :=
    int_nontrivial_factors_props hf hmul hg_nu hh_nu
  have hprod_nat : (g.coeff 0).natAbs * (h.coeff 0).natAbs = p := by
    have h0_mul : f.coeff 0 = g.coeff 0 * h.coeff 0 := by rw [hmul, mul_coeff_zero]
    have h_abs := congrArg Int.natAbs h0_mul
    rw [Int.natAbs_mul] at h_abs
    have hp_abs : (f.coeff 0).natAbs = p := by
      have h1 := congrArg Int.natAbs hc0
      rwa [Int.natAbs_abs, Int.natAbs_natCast] at h1
    omega
  have hg_ne1 : |g.coeff 0| ≠ 1 :=
    osada_factor_const_ne_one hf hroots ⟨h, hmul⟩ hg_deg hg_lead
  have hh_ne1 : |h.coeff 0| ≠ 1 :=
    osada_factor_const_ne_one hf hroots ⟨g, hmul.trans (mul_comm g h)⟩ hh_deg hh_lead
  have hg_nat_ne1 : (g.coeff 0).natAbs ≠ 1 := fun h1 ↦
    hg_ne1 (by rw [Int.abs_eq_natAbs, h1]; rfl)
  have hh_nat_ne1 : (h.coeff 0).natAbs ≠ 1 := fun h1 ↦
    hh_ne1 (by rw [Int.abs_eq_natAbs, h1]; rfl)
  have hdvd : (g.coeff 0).natAbs ∣ p := ⟨(h.coeff 0).natAbs, hprod_nat.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exact hg_nat_ne1 h1
  · rw [hp_eq] at hprod_nat
    have : (h.coeff 0).natAbs = 1 := by nlinarith [hp.two_le]
    exact hh_nat_ne1 this

/-- **Osada's irreducibility criterion over `ℚ`**: under the same hypotheses,
`f.map (algebraMap ℤ ℚ)` is irreducible in `ℚ[X]`. -/
theorem osada_primeConstant_irreducible_rat {f : ℤ[X]} (hf : f.Monic) (hn : 2 ≤ f.natDegree)
    {p : ℕ} (hp : p.Prime) (hc0 : |f.coeff 0| = (p : ℤ))
    (hdom : 1 + ∑ i ∈ Finset.Ico 1 f.natDegree, |f.coeff i| < (p : ℤ)) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  have hmap : f.map (algebraMap ℤ ℚ) = f.map (Int.castRingHom ℚ) := rfl
  rw [hmap, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive]
  exact osada_primeConstant_irreducible hf hn hp hc0 hdom

private theorem osada_cubic_example :
    Irreducible (X ^ 3 + X ^ 2 + X + 5 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 3 + X ^ 2 + X + 5
  have hf_eq : f = X ^ 3 + C (1 : ℤ) * X ^ 2 + C (1 : ℤ) * X + C (5 : ℤ) := by
    simp [f, map_ofNat]
  obtain ⟨hmonic, hdeg, hc0, hc1, hc2⟩ := cubic_int_monic_degree_coeffs 1 1 5
  rw [← hf_eq] at hmonic hdeg hc0 hc1 hc2
  change Irreducible f
  have hsum : ∑ i ∈ Finset.Ico 1 f.natDegree, |f.coeff i| = 2 := by
    rw [hdeg]
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton]
    rw [hc1, hc2]
    norm_num
  refine osada_primeConstant_irreducible hmonic (by omega) (by decide : Nat.Prime 5)
    (by rw [hc0]; norm_num) ?_
  rw [hsum]
  norm_num

-- Non-vacuity sanity witness for Osada's criterion: `X ^ 3 + X ^ 2 + X + 5` in `ℤ[X]`.
example : Irreducible (X ^ 3 + X ^ 2 + X + 5 : ℤ[X]) :=
  osada_cubic_example

end PerronOsada

end PaperLib.NumberTheory.Polynomial
