module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MonicEuler
import PaperLib.NumberTheory.FunctionField.ZetaSeries
import PaperLib.NumberTheory.MulChar.DavenportHasse
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.FieldTheory.Perfect
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Weil's Polynomial Character Sum Bound and Quadratic Polynomial Evaluations

This module proves Weil's square-root bound for multiplicative character sums with polynomial
arguments over arbitrary finite fields (`[Field F] [Fintype F]`) under standard Lean axioms,
together with its specialization to quadratic characters and the exact closed-form evaluation for
quadratic polynomials in odd characteristic:

1. **Weil's multiplicative character sum bound (`MulChar.norm_sum_eval_le_of_not_exists_pow`)**:
   for $\psi \in \mathrm{MulChar}(F, \mathbb{C})$ of order $m > 1$, a monic $f \in F[X]$ of
   positive degree with $\neg \exists g \in F[X],\; f = g^m$, and $d$ the number of distinct roots
   of $f$ in $\overline{F}$, every $a \in F$ satisfies
   $\|\sum_{c \in F} \psi(a\,f(c))\| \le (d - 1)\sqrt{|F|}$, giving the degree corollary
   `MulChar.norm_sum_eval_le_natDegree_sub_one` and the quadratic bound
   `MulChar.abs_sum_quadraticChar_eval_le_of_not_isSquare`.
2. **Exact quadratic polynomial character sum (`MulChar.sum_quadraticChar_quadratic`)**:
   for $\mathrm{char}(F) \neq 2$, $a \neq 0$, and $b, c \in F$, completing the square and counting
   points on $y^2 - z^2 = b^2 - 4 a c$ yields $(|F| - 1)\,\eta(a)$ when $b^2 - 4 a c = 0$ and
   $-\eta(a)$ when $b^2 - 4 a c \neq 0$.
3. **Finite-field witnesses (`ZMod 5` and `ZMod 2`)**:
   positive evaluations (`MulChar.witness_weil_poly_zmod_five`) and sharpness counterexamples for
   both the non-$m$-th-power hypothesis (`MulChar.witness_weil_poly_pow_counterexample_zmod_five`)
   and odd characteristic (`MulChar.witness_sum_quadraticChar_char_two_counterexample`).

## Main declarations

- `MulChar.norm_sum_eval_le_of_not_exists_pow`: Weil's polynomial character sum bound
  $(d - 1)\sqrt{|F|}$ in terms of distinct roots in `AlgebraicClosure F`.
- `MulChar.norm_sum_eval_le_natDegree_sub_one`: degree corollary
  $(\mathrm{natDegree}(f) - 1)\sqrt{|F|}$.
- `MulChar.orderOf_quadraticChar`: exact order `2` of `quadraticChar F` when `ringChar F ≠ 2`.
- `MulChar.abs_sum_quadraticChar_eval_le_of_not_isSquare`: Weil's bound for `quadraticChar F` on
  monic non-square polynomials in odd characteristic.
- `MulChar.sum_quadraticChar_quadratic`: exact evaluation of $\sum_x \eta(a x^2 + b x + c)$.
- `MulChar.witness_weil_poly_zmod_five`, `MulChar.witness_weil_poly_pow_counterexample_zmod_five`,
  `MulChar.witness_sum_quadraticChar_char_two_counterexample`: finite-field witnesses.
-/

@[expose] public section

attribute [local instance 10] Classical.propDecidable

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace MulChar

/-! ### 1. Radical Factorization, Distinct Roots in `AlgebraicClosure F`, and GCD Reduction -/

section RadicalAndReduction

private lemma norm_mulChar_apply_eq_one {F : Type*} [Field F] [Finite F] (ψ : MulChar F ℂ)
    {x : F} (hx : x ≠ 0) : ‖ψ x‖ = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hd_pos := ExponentialSum.orderOf_mulChar_pos ψ
  have hpow : (ψ x) ^ orderOf ψ = 1 := by
    rw [← ψ.pow_apply' hd_pos.ne', pow_orderOf_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  have hn : ‖ψ x‖ ^ orderOf ψ = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hd_pos.ne').ne hn
  · exact (one_lt_pow₀ hgt hd_pos.ne').ne' hn

private lemma monic_factorization_and_radical {F : Type*} [Field F] [Finite F] {f : F[X]}
    (hmon : f.Monic) (hdeg : 0 < f.natDegree) :
    ∃ (S : Finset F[X]) (e : F[X] → ℕ),
      S.Nonempty ∧ (∀ P ∈ S, P.Monic) ∧ (∀ P ∈ S, Irreducible P) ∧ (∀ P ∈ S, 1 ≤ e P) ∧
      f = (∏ P ∈ S, P ^ e P) ∧
      (f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card =
        ∑ P ∈ S, P.natDegree := by
  classical
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  let S : Finset F[X] := nf.toFinset
  let e : F[X] → ℕ := fun P ↦ nf.count P
  have hS_mem : ∀ {P : F[X]}, P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P ∣ f := fun {P} ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hmon.ne_zero]
  have hS_mon : ∀ P ∈ S, P.Monic := fun P hP ↦ (hS_mem.mp hP).2.1
  have hS_irr : ∀ P ∈ S, Irreducible P := fun P hP ↦ (hS_mem.mp hP).1
  have he_pos : ∀ P ∈ S, 1 ≤ e P := fun P hP ↦
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
  have hf_eq : f = ∏ P ∈ S, P ^ e P := by
    have hmult : ∏ P ∈ S, P ^ e P = nf.prod := by
      conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq nf]
      rw [Multiset.prod_sum]
      exact Finset.prod_congr rfl fun P _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
    exact (hmult.trans (Polynomial.eq_of_monic_of_associated
      (by simpa using Polynomial.monic_multiset_prod_of_monic nf id fun p hp ↦
        ((Polynomial.mem_normalizedFactors_iff hmon.ne_zero).mp hp).2.1) hmon
      (UniqueFactorizationMonoid.prod_normalizedFactors hmon.ne_zero))).symm
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.prod_empty] at hf_eq; simp [hf_eq] at hdeg
  set f_rad : F[X] := ∏ P ∈ S, P
  have hrad_mon : f_rad.Monic := Polynomial.monic_prod_of_monic S _ hS_mon
  have hrad_deg : f_rad.natDegree = ∑ P ∈ S, P.natDegree :=
    Polynomial.natDegree_prod_of_monic S _ hS_mon
  have hrad_sep : f_rad.Separable := Polynomial.separable_prod'
    (fun P₁ hP₁ P₂ hP₂ hne ↦ (hS_irr P₁ hP₁).prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne (eq_of_monic_of_associated (hS_mon P₁ hP₁) (hS_mon P₂ hP₂)
        ((hS_irr P₁ hP₁).associated_of_dvd (hS_irr P₂ hP₂) hdvd)))
    (fun P hP ↦ PerfectField.separable_of_irreducible (hS_irr P hP))
  let ι := algebraMap F (AlgebraicClosure F)
  have hroots_eq : (f.map ι).roots.toFinset = (f_rad.map ι).roots.toFinset := by
    ext x; simp only [Multiset.mem_toFinset, mem_roots (hmon.map ι).ne_zero,
      mem_roots (hrad_mon.map ι).ne_zero, IsRoot.def]
    rw [hf_eq, Polynomial.map_prod, eval_prod, show f_rad = ∏ P ∈ S, P from rfl,
      Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
    exact ⟨fun ⟨P, hP, h0⟩ ↦ ⟨P, hP,
        eq_zero_of_pow_eq_zero (by rwa [Polynomial.map_pow, eval_pow] at h0)⟩,
      fun ⟨P, hP, h0⟩ ↦ ⟨P, hP, by
        rw [Polynomial.map_pow, eval_pow, h0, zero_pow (by have := he_pos P hP; omega)]⟩⟩
  have hrad_card : (f_rad.map ι).roots.toFinset.card = ∑ P ∈ S, P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hrad_sep.map),
      ← (IsAlgClosed.splits (f_rad.map ι)).natDegree_eq_card_roots, hrad_mon.natDegree_map,
      hrad_deg]
  exact ⟨S, e, hS_ne, hS_mon, hS_irr, he_pos, hf_eq, hroots_eq ▸ hrad_card⟩

private lemma exists_coprime_kummer_reduction {F : Type*} [Field F] [Finite F]
    (ψ : MulChar F ℂ) (hψ : 1 < orderOf ψ) {f : F[X]} (hmon : f.Monic)
    (hdeg : 0 < f.natDegree) (hnpow : ¬ ∃ g : F[X], f = g ^ orderOf ψ) :
    ∃ (S : Finset F[X]) (e' : F[X] → ℕ) (ψ' : MulChar F ℂ),
      S.Nonempty ∧ (∀ P ∈ S, P.Monic) ∧ (∀ P ∈ S, Irreducible P) ∧ (∀ P ∈ S, 1 ≤ e' P) ∧
      (f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card =
        ∑ P ∈ S, P.natDegree ∧ 2 ≤ orderOf ψ' ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf ψ' → ∃ P₀ ∈ S, ¬ ℓ ∣ e' P₀) ∧
      (∀ j ∈ Ico 1 (orderOf ψ'), ∃ P₀ ∈ S, (ψ' ^ j) ^ (e' P₀) ≠ 1) ∧
      (∀ c : F, ψ (f.eval c) = ψ' ((∏ P ∈ S, P ^ e' P).eval c)) := by
  classical
  obtain ⟨S, e, hS_ne, hS_mon, hS_irr, he_pos, hf_eq, hroots_card⟩ :=
    monic_factorization_and_radical hmon hdeg
  set m := orderOf ψ; set g₀ := Nat.gcd m (S.gcd e)
  have hg₀_dvd_m : g₀ ∣ m := Nat.gcd_dvd_left _ _
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg₀_dvd_e : ∀ P ∈ S, g₀ ∣ e P := fun P hP ↦
    (Nat.gcd_dvd_right m (S.gcd e)).trans (Finset.gcd_dvd hP)
  have hg₀_lt_m : g₀ < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hg₀_dvd_m) fun heq ↦
    hnpow ⟨∏ P ∈ S, P ^ (e P / m), by
      rw [← Finset.prod_pow, hf_eq]
      exact Finset.prod_congr rfl fun P hP ↦ by
        rw [← pow_mul, Nat.div_mul_cancel (heq ▸ hg₀_dvd_e P hP)]⟩
  set ψ' : MulChar F ℂ := ψ ^ g₀
  let e' : F[X] → ℕ := fun P ↦ e P / g₀
  have hψ'_ord : orderOf ψ' = m / g₀ := by
    rw [orderOf_pow' ψ hg₀_pos.ne', show orderOf ψ = m from rfl, Nat.gcd_eq_right hg₀_dvd_m]
  have hm'_ge2 : 2 ≤ orderOf ψ' := by
    rw [hψ'_ord]; generalize hq : m / g₀ = q
    have hmul : g₀ * q = m := hq ▸ Nat.mul_div_cancel' hg₀_dvd_m
    rcases q with _ | _ | q' <;> [ (simp at hmul; omega); (simp at hmul; omega); omega ]
  have he'_pos : ∀ P ∈ S, 1 ≤ e' P := fun P hP ↦ by
    have hmul : g₀ * e' P = e P := Nat.mul_div_cancel' (hg₀_dvd_e P hP)
    have := he_pos P hP
    rcases eq_or_ne (e' P) 0 with h0 | _ <;> [(rw [h0, mul_zero] at hmul; omega); omega]
  have hno_prime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf ψ' → ∃ P₀ ∈ S, ¬ ℓ ∣ e' P₀ := by
    intro ℓ hℓ hℓd; by_contra hall; push Not at hall
    have h1 : g₀ * ℓ ∣ m := by
      rw [← Nat.mul_div_cancel' hg₀_dvd_m, ← hψ'_ord]; exact mul_dvd_mul_left g₀ hℓd
    have h2 : g₀ * ℓ ∣ S.gcd e := Finset.dvd_gcd fun P hP ↦ by
      rw [← Nat.mul_div_cancel' (hg₀_dvd_e P hP)]; exact mul_dvd_mul_left g₀ (hall P hP)
    have hle := Nat.le_of_dvd hg₀_pos (Nat.dvd_gcd h1 h2)
    have := hℓ.two_le; nlinarith
  have hj_nontriv : ∀ j ∈ Ico 1 (orderOf ψ'), ∃ P₀ ∈ S, (ψ' ^ j) ^ (e' P₀) ≠ 1 := by
    intro j hj; obtain ⟨hj1, hjm'⟩ := mem_Ico.mp hj
    set m' := orderOf ψ'; set k := Nat.gcd m' j
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_right m' (by omega)
    have hmk_ne1 : m' / k ≠ 1 := fun h1 ↦ by
      have hmul : k * (m' / k) = m' := Nat.mul_div_cancel' (Nat.gcd_dvd_left m' j)
      have hkle : k ≤ j := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m' j)
      rw [h1, mul_one] at hmul; omega
    obtain ⟨ℓ, hℓ, hℓ_mk⟩ := Nat.exists_prime_and_dvd hmk_ne1
    obtain ⟨P₀, hP₀, hndvd⟩ := hno_prime ℓ hℓ
      (hℓ_mk.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m' j)))
    refine ⟨P₀, hP₀, fun hpow1 ↦ hndvd ?_⟩
    rw [← pow_mul] at hpow1
    have hdvd : k * (m' / k) ∣ k * ((j / k) * e' P₀) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m' j), ← mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right m' j)]
      exact orderOf_dvd_of_pow_eq_one hpow1
    exact hℓ_mk.trans ((Nat.coprime_div_gcd_div_gcd hk_pos).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left hk_pos).mp hdvd))
  have heval : ∀ c : F, ψ (f.eval c) = ψ' ((∏ P ∈ S, P ^ e' P).eval c) := fun c ↦ by
    rw [hf_eq, eval_prod, eval_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    rw [eval_pow, eval_pow, map_pow, map_pow, ψ.pow_apply' hg₀_pos.ne', ← pow_mul,
      Nat.mul_div_cancel' (hg₀_dvd_e P hP)]
  exact ⟨S, e', ψ', hS_ne, hS_mon, hS_irr, he'_pos, hroots_card, hm'_ge2, hno_prime, hj_nontriv,
    heval⟩

end RadicalAndReduction

/-! ### 2. Kummer Cover of `RatFunc F` for a Radical-Supported Polynomial -/

section PolyKummerCover

private lemma ord_adicOfIrreducible_prod_pow {F : Type*} [Field F] {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P) (e' : F[X] → ℕ)
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    (Place.adicOfIrreducible hqi).ord (algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)) =
      if q ∈ S then (e' q : ℤ) else 0 := by
  classical
  have hsum : ∀ (T : Finset F[X]), (∀ P ∈ T, P.Monic) → (∀ P ∈ T, Irreducible P) →
      (Place.adicOfIrreducible hqi).ord (algebraMap F[X] (RatFunc F) (∏ P ∈ T, P ^ e' P)) =
        ∑ P ∈ T, if P = q then (e' P : ℤ) else 0 := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | insert P₀ T hP₀ ih =>
      intro hTm hTi
      have hP₀m := hTm P₀ (mem_insert_self P₀ T)
      have hP₀i := hTi P₀ (mem_insert_self P₀ T)
      have hT_mon : (∏ P ∈ T, P ^ e' P).Monic :=
        Polynomial.monic_prod_of_monic T _ fun P hP ↦ (hTm P (mem_insert_of_mem hP)).pow _
      rw [prod_insert hP₀, sum_insert hP₀, map_mul,
        (Place.adicOfIrreducible hqi).ord_mul
          (RatFunc.algebraMap_ne_zero (hP₀m.pow _).ne_zero)
          (RatFunc.algebraMap_ne_zero hT_mon.ne_zero),
        map_pow, (Place.adicOfIrreducible hqi).ord_pow,
        Place.ord_adicOfIrreducible_algebraMap_irreducible hqi hP₀i,
        ih (fun P hP ↦ hTm P (mem_insert_of_mem hP)) (fun P hP ↦ hTi P (mem_insert_of_mem hP))]
      congr 1
      have hass_iff : Associated q P₀ ↔ P₀ = q :=
        ⟨fun h ↦ (eq_of_monic_of_associated hqm hP₀m h).symm, fun h ↦ h ▸ Associated.refl _⟩
      by_cases heq : P₀ = q <;> [simp [heq]; simp [heq, mt hass_iff.mp heq]]
  rw [hsum S hS_mon hS_irr, Finset.sum_ite_eq']

private lemma exists_place_ord_not_dvd_poly {F : Type*} [Field F] {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P) {e' : F[X] → ℕ} {ℓ : ℕ}
    (hex : ∃ P₀ ∈ S, ¬ ℓ ∣ e' P₀) :
    ∃ P : Place F (RatFunc F),
      ¬ (ℓ : ℤ) ∣ P.ord (algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)) := by
  obtain ⟨P₀, hP₀, hndvd⟩ := hex
  refine ⟨Place.adicOfIrreducible (hS_irr P₀ hP₀), ?_⟩
  rw [ord_adicOfIrreducible_prod_pow hS_mon hS_irr e' (hS_mon P₀ hP₀) (hS_irr P₀ hP₀),
    ite_eq_left hP₀]
  exact fun hd ↦ hndvd (Int.ofNat_dvd.mp hd)

private lemma irreducible_X_pow_sub_C_polyKummer {F : Type*} [Field F] [Fintype F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {e' : F[X] → ℕ} {d : ℕ} (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1)
    (hno_prime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ∃ P₀ ∈ S, ¬ ℓ ∣ e' P₀) :
    Irreducible (X ^ d - C (algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)) :
      (RatFunc F)[X]) := by
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot
    (hζ.map_of_injective (algebraMap F (RatFunc F)).injective) fun ℓ hℓ hℓd c hc ↦ ?_
  obtain ⟨P, hP⟩ := exists_place_ord_not_dvd_poly hS_mon hS_irr (hno_prime ℓ hℓ hℓd)
  exact hP ⟨P.ord c, by rw [← hc, P.ord_pow]⟩

private lemma isIntegrallyClosedIn_adjoinRoot_polyKummer {F : Type*} [Field F] [Fintype F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {e' : F[X] → ℕ} {d : ℕ} (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1)
    (hno_prime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ∃ P₀ ∈ S, ¬ ℓ ∣ e' P₀)
    [Fact (Irreducible (X ^ d - C (algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)) :
      (RatFunc F)[X]))] :
    IsIntegrallyClosedIn F
      (AdjoinRoot (X ^ d - C (algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)) :
        (RatFunc F)[X])) := by
  set u := algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := F⟮c⟯; let E := constantCompositum (RatFunc F) k' K
  let _ : FiniteDimensional F k' := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite F
  let _ : Algebra.IsSeparable F k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc F) k' K
  have _ : IsScalarTower F k' E := isScalarTower_base_constantCompositum F (RatFunc F) k' K
  have _ : IsScalarTower k' E K := isScalarTower_constantCompositum (RatFunc F) k' K
  have hcomp : constantCompositum (RatFunc F) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc F) k' K E).mpr rfl
  let _ : FiniteDimensional (RatFunc F) E :=
    finiteDimensional_of_constantCompositum_eq_top (k := F) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc F) E K
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun z _ ↦
    (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      simp only [Set.mem_singleton_iff] at hw; subst hw
      exact IntermediateField.mem_adjoin_simple_self E y :
        (RatFunc F)⟮y⟯ ≤ (E⟮y⟯).restrictScalars _) (by rw [hgen]; trivial)
  have hζE : IsPrimitiveRoot (algebraMap (RatFunc F) E (algebraMap F (RatFunc F) ζ)) d :=
    (hζ.map_of_injective (algebraMap F (RatFunc F)).injective).map_of_injective
      (algebraMap (RatFunc F) E).injective
  have hy_powE : y ^ d = algebraMap E K (algebraMap (RatFunc F) E u) := by
    rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc F) E K]
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζE hy_powE hK_gen
  set m := Module.finrank E K; set r := Module.finrank (RatFunc F) E
  have hrm : r * m = d := (Module.finrank_mul_finrank (RatFunc F) E K).trans hfin
  rw [show d / m = r by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1
    obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    obtain ⟨P, hP⟩ := exists_place_ord_not_dvd_poly hS_mon hS_irr
      (hno_prime ℓ hℓ (hℓr.trans ⟨m, hrm.symm⟩))
    obtain ⟨Q_F, hQF⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := E)
      hF hF.finite_extension P
    have he1 : Q_F.ramificationIdx (RatFunc F) = 1 := by
      simpa only [Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := F) hcomp
          (Place.constantsEquiv F k' E Q_F)
    have hord_eq : Q_F.ord (algebraMap (RatFunc F) E u) = P.ord u := by
      have h := Place.ord_algebraMap_restrict (k := F) (k' := F) (F := RatFunc F) (F' := E) Q_F u
      change Q_F.restrict F (RatFunc F) = P at hQF
      rwa [he1, hQF, Nat.cast_one, one_mul] at h
    exact hP (dvd_trans (Int.ofNat_dvd.mpr hℓr)
      ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩)
  have hcE : c ∈ E := algebraMap_mem_constantCompositum (RatFunc F) k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1, IntermediateField.mem_bot] at hcE
  obtain ⟨f, hf⟩ := hcE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hf ▸ hc.isIntegral))
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply F (RatFunc F) K, ha, hf]⟩

end PolyKummerCover

/-! ### 3. Resultant-Twisted Monic Polynomial Weight and CRT $L$-Polynomiality -/

section PolyEvalWeightAndLPoly

private noncomputable def resultantFactor {F : Type*} [Field F] (P h : F[X]) : F :=
  (-1 : F) ^ (h.natDegree * P.natDegree) * Algebra.norm F (AdjoinRoot.mk P h)

private lemma resultantFactor_one {F : Type*} [Field F] (P : F[X]) :
    resultantFactor P 1 = 1 := by simp [resultantFactor]

private lemma resultantFactor_mul_of_monic {F : Type*} [Field F] (P : F[X]) {h₁ h₂ : F[X]}
    (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) :
    resultantFactor P (h₁ * h₂) = resultantFactor P h₁ * resultantFactor P h₂ := by
  rw [resultantFactor, resultantFactor, resultantFactor, hm₁.natDegree_mul hm₂, add_mul, pow_add,
    map_mul, map_mul]; ring

private lemma resultantFactor_X_sub_C {F : Type*} [Field F] {P : F[X]} (hPm : P.Monic) (c : F) :
    resultantFactor P (X - C c) = P.eval c := by
  rw [resultantFactor, AdjoinRoot.norm_mk_eq_resultant hPm, natDegree_X_sub_C, one_mul,
    Polynomial.resultant_X_sub_C_right P P.natDegree c le_rfl, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma resultantFactor_comm_of_monic {F : Type*} [Field F] {P q : F[X]}
    (hPm : P.Monic) (hqm : q.Monic) :
    resultantFactor P q = Algebra.norm F (AdjoinRoot.mk q P) := by
  rw [resultantFactor, AdjoinRoot.norm_mk_eq_resultant hPm, AdjoinRoot.norm_mk_eq_resultant hqm,
    Polynomial.resultant_comm P q P.natDegree q.natDegree, mul_comm q.natDegree P.natDegree,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma resultantFactor_self_of_irreducible {F : Type*} [Field F] {q : F[X]}
    (hqm : q.Monic) (hqi : Irreducible q) : resultantFactor q q = 0 := by
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  have _ : FiniteDimensional F (AdjoinRoot q) := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  rw [resultantFactor_comm_of_monic hqm hqm, AdjoinRoot.mk_self, Algebra.norm_zero]

private lemma norm_residue_prod_pow_adicOfIrreducible {F : Type*} [Field F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (e' : F[X] → ℕ)
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hmem : algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P) ∈
      (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      ∏ P ∈ S, resultantFactor P q ^ e' P := by
  revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
  set P' := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P'.integers ⟨_, hmem⟩ =
      algebraMap F[X] P'.ResidueField (∏ P ∈ S, P ^ e' P) by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm F (AdjoinRoot.mk q (∏ P ∈ S, P ^ e' P)) = _
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun P hP ↦ by
    rw [map_pow, map_pow, resultantFactor_comm_of_monic (hS_mon P hP) hqm]

private noncomputable def polyEvalWeight {F : Type*} [Field F] (S : Finset F[X])
    (e' : F[X] → ℕ) (χ : MulChar F ℂ) (h : F[X]) : ℂ :=
  χ (∏ P ∈ S, resultantFactor P h ^ e' P)

private lemma polyEvalWeight_one {F : Type*} [Field F] (S : Finset F[X]) (e' : F[X] → ℕ)
    (χ : MulChar F ℂ) : polyEvalWeight S e' χ 1 = 1 := by
  simp [polyEvalWeight, resultantFactor_one]

private lemma polyEvalWeight_mul_of_monic {F : Type*} [Field F] (S : Finset F[X])
    (e' : F[X] → ℕ) (χ : MulChar F ℂ) {h₁ h₂ : F[X]} (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) :
    polyEvalWeight S e' χ (h₁ * h₂) = polyEvalWeight S e' χ h₁ * polyEvalWeight S e' χ h₂ := by
  simp only [polyEvalWeight, resultantFactor_mul_of_monic _ hm₁ hm₂, mul_pow,
    Finset.prod_mul_distrib, map_mul]

private lemma polyEvalWeight_X_sub_C {F : Type*} [Field F] {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (e' : F[X] → ℕ) (χ : MulChar F ℂ) (c : F) :
    polyEvalWeight S e' χ (X - C c) = χ ((∏ P ∈ S, P ^ e' P).eval c) := by
  rw [polyEvalWeight, eval_prod]; congr 1
  exact Finset.prod_congr rfl fun P hP ↦ by rw [eval_pow, resultantFactor_X_sub_C (hS_mon P hP)]

private lemma polyEvalWeight_eq_zero_of_mem {F : Type*} [Field F] {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P) {e' : F[X] → ℕ}
    (he'_pos : ∀ P ∈ S, 1 ≤ e' P) (χ : MulChar F ℂ) {q : F[X]} (hq : q ∈ S) :
    polyEvalWeight S e' χ q = 0 := by
  rw [polyEvalWeight, Finset.prod_eq_zero hq, χ.map_zero]
  rw [resultantFactor_self_of_irreducible (hS_mon q hq) (hS_irr q hq),
    zero_pow (by have := he'_pos q hq; omega)]

private lemma prod_resultantFactor_ne_zero_of_notMem {F : Type*} [Field F] {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P) (e' : F[X] → ℕ)
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q) (hqnot : q ∉ S) :
    (∏ P ∈ S, resultantFactor P q ^ e' P) ≠ 0 := by
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  have _ : FiniteDimensional F (AdjoinRoot q) := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  rw [Finset.prod_ne_zero_iff]; intro P hP; refine pow_ne_zero _ ?_
  rw [resultantFactor_comm_of_monic (hS_mon P hP) hqm, ne_eq, Algebra.norm_eq_zero_iff,
    AdjoinRoot.mk_eq_zero]
  exact fun hdvd ↦ hqnot (eq_of_monic_of_associated hqm (hS_mon P hP)
    (hqi.associated_of_dvd (hS_irr P hP) hdvd) ▸ hP)

private lemma coeff_one_monicLSeries_polyEvalWeight {F : Type*} [Field F] [Fintype F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (e' : F[X] → ℕ) (χ : MulChar F ℂ) :
    PowerSeries.coeff 1 (ExponentialSum.monicLSeries (polyEvalWeight S e' χ)) =
      ∑ c : F, χ ((∏ P ∈ S, P ^ e' P).eval c) := by
  rw [ExponentialSum.coeff_monicLSeries, ExponentialSum.monicPolys_one,
    Finset.sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun g : F[X] ↦ g.coeff 0) h]
  exact Finset.sum_congr rfl fun c _ ↦ polyEvalWeight_X_sub_C hS_mon e' χ c

private noncomputable def lowPoly {F : Type*} [Field F] (d : ℕ) (c : Fin d → F) : F[X] :=
  ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

private lemma coeff_lowPoly {F : Type*} [Field F] {d : ℕ} (c : Fin d → F) (k : ℕ) :
    (lowPoly d c).coeff k = if hk : k < d then c ⟨k, hk⟩ else 0 := by
  simp only [lowPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < d
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩
      (fun i _ hi ↦ by simp [show k ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)])
      (fun h ↦ absurd (mem_univ _) h)]; simp
  · simp only [hk, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 by omega]

private lemma degree_lowPoly_lt {F : Type*} [Field F] {d : ℕ} (c : Fin d → F) :
    (lowPoly d c).degree < (d : WithBot ℕ) := by
  by_cases h0 : lowPoly d c = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe d
  · rw [degree_eq_natDegree h0, Nat.cast_lt]; by_contra hge
    have hcoeff := coeff_lowPoly c (lowPoly d c).natDegree
    rw [dite_eq_right hge] at hcoeff; exact leadingCoeff_ne_zero.mpr h0 hcoeff

private noncomputable def crtLowEquiv {F : Type*} [Field F] [Finite F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P) :
    (Fin (∑ P ∈ S, P.natDegree) → F) ≃ (∀ P : S, AdjoinRoot P.1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set d := ∑ P ∈ S, P.natDegree
  let f_rad : F[X] := ∏ P ∈ S, P
  have hrad_deg : f_rad.natDegree = d := Polynomial.natDegree_prod_of_monic S _ hS_mon
  let Φ : (Fin d → F) → (∀ P : S, AdjoinRoot P.1) := fun c P ↦ AdjoinRoot.mk P.1 (lowPoly d c)
  have hinj : Function.Injective Φ := fun c₁ c₂ h ↦ by
    set r : F[X] := lowPoly d (fun i ↦ c₁ i - c₂ i)
    have hr_sub : r = lowPoly d c₁ - lowPoly d c₂ := by
      simp only [r, lowPoly, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sub, sub_mul]
    have hdvd_rad : f_rad ∣ r := Finset.prod_dvd_of_coprime
      (fun P₁ hP₁ P₂ hP₂ hne ↦ (hS_irr P₁ hP₁).prime.coprime_iff_not_dvd.mpr fun hd ↦
        hne (eq_of_monic_of_associated (hS_mon P₁ hP₁) (hS_mon P₂ hP₂)
          ((hS_irr P₁ hP₁).associated_of_dvd (hS_irr P₂ hP₂) hd)))
      fun P hP ↦ by
        rw [← AdjoinRoot.mk_eq_zero, hr_sub, map_sub, sub_eq_zero]; exact congrFun h ⟨P, hP⟩
    have hr0 : r = 0 := by
      by_contra hne
      have hle : d ≤ r.natDegree := hrad_deg ▸ natDegree_le_of_dvd hdvd_rad hne
      have hc := coeff_lowPoly (fun i ↦ c₁ i - c₂ i) r.natDegree
      rw [dite_eq_right (not_lt.mpr hle)] at hc
      exact leadingCoeff_ne_zero.mpr hne hc
    ext i; simpa [r, coeff_lowPoly, i.isLt, sub_eq_zero] using
      congrArg (fun g : F[X] ↦ g.coeff i.1) hr0
  have _ : ∀ P : S, Fintype (AdjoinRoot P.1) := fun P ↦ by
    have _ : Fact (Irreducible P.1) := ⟨hS_irr P.1 P.2⟩
    have _ : FiniteDimensional F (AdjoinRoot P.1) :=
      (AdjoinRoot.powerBasis (hS_irr P.1 P.2).ne_zero).finite
    have _ : Finite (AdjoinRoot P.1) := Module.finite_of_finite F
    exact Fintype.ofFinite (AdjoinRoot P.1)
  have hcard : Fintype.card (Fin d → F) = Fintype.card (∀ P : S, AdjoinRoot P.1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
    have hprod : (∏ P : S, Fintype.card (AdjoinRoot P.1)) =
        ∏ P : S, Fintype.card F ^ P.1.natDegree := Finset.prod_congr rfl fun P _ ↦ by
      have _ : Fact (Irreducible P.1) := ⟨hS_irr P.1 P.2⟩
      have _ : FiniteDimensional F (AdjoinRoot P.1) :=
        (AdjoinRoot.powerBasis (hS_irr P.1 P.2).ne_zero).finite
      rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot P.1),
        (AdjoinRoot.powerBasis (hS_irr P.1 P.2).ne_zero).finrank,
        AdjoinRoot.powerBasis_dim (hS_irr P.1 P.2).ne_zero]
    rw [hprod, Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort S (fun P ↦ P.natDegree)]
  exact Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩)

private lemma coeff_monicLSeries_polyEvalWeight_eq_zero {F : Type*} [Field F] [Fintype F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {e' : F[X] → ℕ} (he'_pos : ∀ P ∈ S, 1 ≤ e' P) {χ : MulChar F ℂ}
    (hχ : ∃ P₀ ∈ S, χ ^ e' P₀ ≠ 1) {n : ℕ} (hn : (∑ P ∈ S, P.natDegree) ≤ n) :
    PowerSeries.coeff n (ExponentialSum.monicLSeries (polyEvalWeight S e' χ)) = 0 := by
  classical
  obtain ⟨P₀, hP₀, hχ₀⟩ := hχ
  set d := ∑ P ∈ S, P.natDegree; set m₀ := n - d
  let f_rad : F[X] := ∏ P ∈ S, P
  have hrad_mon : f_rad.Monic := Polynomial.monic_prod_of_monic S _ hS_mon
  have hrad_deg : f_rad.natDegree = d := Polynomial.natDegree_prod_of_monic S _ hS_mon
  let Ψ : (Fin m₀ → F) × (Fin d → F) → F[X] :=
    fun ac ↦ f_rad * ExponentialSum.mkMonic m₀ ac.1 + lowPoly d ac.2
  have hΨ_mon_deg : ∀ ac : (Fin m₀ → F) × (Fin d → F),
      (Ψ ac).Monic ∧ (Ψ ac).natDegree = n := fun ⟨a, c⟩ ↦ by
    have hm_prod : (f_rad * ExponentialSum.mkMonic m₀ a).Monic :=
      hrad_mon.mul (ExponentialSum.mkMonic_monic a)
    have hd_prod : (f_rad * ExponentialSum.mkMonic m₀ a).natDegree = n := by
      rw [hrad_mon.natDegree_mul (ExponentialSum.mkMonic_monic a), hrad_deg,
        ExponentialSum.mkMonic_natDegree]; omega
    have hlt : (lowPoly d c).degree < (f_rad * ExponentialSum.mkMonic m₀ a).degree :=
      (degree_lowPoly_lt c).trans_le
        (by rw [degree_eq_natDegree hm_prod.ne_zero, hd_prod, Nat.cast_le]; exact hn)
    exact ⟨hm_prod.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd_prod⟩
  have hΨ_inj : Function.Injective Ψ := fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ heq ↦ by
    have hmod := congrArg (· %ₘ f_rad) heq
    have hlt₁ : (lowPoly d c₁).degree < f_rad.degree := by
      rw [degree_eq_natDegree hrad_mon.ne_zero, hrad_deg]; exact degree_lowPoly_lt c₁
    have hlt₂ : (lowPoly d c₂).degree < f_rad.degree := by
      rw [degree_eq_natDegree hrad_mon.ne_zero, hrad_deg]; exact degree_lowPoly_lt c₂
    dsimp only [Ψ] at hmod heq
    rw [hrad_mon.modByMonic_mul_add, hrad_mon.modByMonic_mul_add,
      (modByMonic_eq_self_iff hrad_mon).mpr hlt₁,
      (modByMonic_eq_self_iff hrad_mon).mpr hlt₂] at hmod
    have hc_eq : c₁ = c₂ := funext fun i ↦ by
      simpa [coeff_lowPoly, i.isLt] using congrArg (fun g : F[X] ↦ g.coeff i.1) hmod
    subst hc_eq
    exact Prod.ext (ExponentialSum.mkMonic_injective m₀
      (mul_left_cancel₀ hrad_mon.ne_zero (add_right_cancel heq))) rfl
  have himg_eq : Finset.univ.image Ψ = ExponentialSum.monicPolys F n :=
    Finset.eq_of_subset_of_card_le
      (fun g hg ↦ by
        obtain ⟨ac, _, rfl⟩ := Finset.mem_image.mp hg
        exact ExponentialSum.mem_monicPolys.mpr (hΨ_mon_deg ac))
      (by
        rw [ExponentialSum.card_monicPolys, Finset.card_image_of_injective _ hΨ_inj,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, ← pow_add, show m₀ + d = n by omega])
  rw [ExponentialSum.coeff_monicLSeries, ← himg_eq,
    Finset.sum_image (fun _ _ _ _ h ↦ hΨ_inj h), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have _ : ∀ P : S, Fact (Irreducible P.1) := fun P ↦ ⟨hS_irr P.1 P.2⟩
  have _ : ∀ P : S, FiniteDimensional F (AdjoinRoot P.1) := fun P ↦
    (AdjoinRoot.powerBasis (hS_irr P.1 P.2).ne_zero).finite
  have _ : ∀ P : S, Finite (AdjoinRoot P.1) := fun _ ↦ Module.finite_of_finite F
  have _ : ∀ P : S, Fintype (AdjoinRoot P.1) := fun P ↦ Fintype.ofFinite (AdjoinRoot P.1)
  set sgn : ℂ := χ (∏ P ∈ S, ((-1 : F) ^ (n * P.natDegree)) ^ e' P)
  have hterm : ∀ c : Fin d → F, polyEvalWeight S e' χ (Ψ (a, c)) =
      sgn * ∏ P : S, ((χ ^ e' P.1).normLift (AdjoinRoot P.1)) (crtLowEquiv hS_mon hS_irr c P) := by
    intro c; rw [polyEvalWeight]
    have hprod_eq : (∏ P ∈ S, resultantFactor P (Ψ (a, c)) ^ e' P) =
        (∏ P ∈ S, ((-1 : F) ^ (n * P.natDegree)) ^ e' P) *
          ∏ P ∈ S, Algebra.norm F (AdjoinRoot.mk P (lowPoly d c)) ^ e' P := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun P hP ↦ ?_
      have hmk : AdjoinRoot.mk P (Ψ (a, c)) = AdjoinRoot.mk P (lowPoly d c) := by
        dsimp only [Ψ]; rw [map_add, map_mul, show f_rad = ∏ i ∈ S, i from rfl,
          AdjoinRoot.mk_eq_zero.mpr (Finset.dvd_prod_of_mem (fun i ↦ i) hP), zero_mul, zero_add]
      rw [resultantFactor, (hΨ_mon_deg (a, c)).2, hmk, mul_pow]
    rw [hprod_eq, map_mul]; congr 1
    rw [map_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [map_pow, ← χ.pow_apply' (by have := he'_pos P.1 P.2; omega), ← MulChar.normLift_apply]
    rfl
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Equiv.sum_comp (crtLowEquiv hS_mon hS_irr)
    (fun z : (∀ P : S, AdjoinRoot P.1) ↦
      ∏ P : S, ((χ ^ e' P.1).normLift (AdjoinRoot P.1)) (z P)),
    ← Fintype.prod_sum]
  let P₀' : S := ⟨P₀, hP₀⟩
  have hne1 : (χ ^ e' P₀'.1).normLift (AdjoinRoot P₀'.1) ≠ 1 :=
    MulChar.normLift_ne_one_iff.mpr hχ₀
  rw [Finset.prod_eq_zero (Finset.mem_univ P₀') (MulChar.sum_eq_zero_of_ne_one hne1), mul_zero]

private noncomputable def polyEvalLPoly {F : Type*} [Field F] [Fintype F]
    (S : Finset F[X]) (e' : F[X] → ℕ) (χ : MulChar F ℂ) (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1),
    monomial i (PowerSeries.coeff i (ExponentialSum.monicLSeries (polyEvalWeight S e' χ)))

private lemma coeff_polyEvalLPoly {F : Type*} [Field F] [Fintype F]
    (S : Finset F[X]) (e' : F[X] → ℕ) (χ : MulChar F ℂ) (degBound k : ℕ) :
    (polyEvalLPoly S e' χ degBound).coeff k =
      if k ≤ degBound then
        PowerSeries.coeff k (ExponentialSum.monicLSeries (polyEvalWeight S e' χ)) else 0 := by
  simp only [polyEvalLPoly, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range,
    Nat.lt_succ_iff]

private lemma coeff_zero_polyEvalLPoly {F : Type*} [Field F] [Fintype F]
    (S : Finset F[X]) (e' : F[X] → ℕ) (χ : MulChar F ℂ) (degBound : ℕ) :
    (polyEvalLPoly S e' χ degBound).coeff 0 = 1 := by
  rw [coeff_polyEvalLPoly, ite_eq_left (Nat.zero_le _), ExponentialSum.coeff_zero_monicLSeries,
    polyEvalWeight_one]

private lemma natDegree_polyEvalLPoly_le {F : Type*} [Field F] [Fintype F]
    (S : Finset F[X]) (e' : F[X] → ℕ) (χ : MulChar F ℂ) (degBound : ℕ) :
    (polyEvalLPoly S e' χ degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by rw [coeff_polyEvalLPoly]; simp [not_le.mpr hk]

private lemma coe_polyEvalLPoly_eq {F : Type*} [Field F] [Fintype F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {e' : F[X] → ℕ} (he'_pos : ∀ P ∈ S, 1 ≤ e' P) {χ : MulChar F ℂ}
    (hχ : ∃ P₀ ∈ S, χ ^ e' P₀ ≠ 1) :
    ((polyEvalLPoly S e' χ ((∑ P ∈ S, P.natDegree) - 1) : ℂ[X]) : PowerSeries ℂ) =
      ExponentialSum.monicLSeries (polyEvalWeight S e' χ) := by
  obtain ⟨P₀, hP₀, hχ₀⟩ := hχ
  have hd_pos : 1 ≤ ∑ P ∈ S, P.natDegree := lt_of_lt_of_le (hS_irr P₀ hP₀).natDegree_pos
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP₀)
  ext n; rw [coeff_coe, coeff_polyEvalLPoly]; split_ifs with hle
  · rfl
  · exact (coeff_monicLSeries_polyEvalWeight_eq_zero hS_mon hS_irr he'_pos ⟨P₀, hP₀, hχ₀⟩
      (by omega)).symm

end PolyEvalWeightAndLPoly

/-! ### 4. Kummer Fibre Trace Decomposition and Weil's Polynomial Character Sum Bound -/

section WeilBoundProof

private noncomputable def polyBadPlacesFinset {F : Type*} [Field F] {S : Finset F[X]}
    (hS_irr : ∀ P ∈ S, Irreducible P) : Finset (Place F (RatFunc F)) :=
  insert (Place.infty F) (S.attach.image fun P ↦ Place.adicOfIrreducible (hS_irr P.1 P.2))

private lemma adicOfIrreducible_mem_polyBadPlacesFinset_iff {F : Type*} [Field F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    Place.adicOfIrreducible hqi ∈ polyBadPlacesFinset hS_irr ↔ q ∈ S := by
  simp only [polyBadPlacesFinset, mem_insert, mem_image, mem_attach, true_and, Subtype.exists]
  refine ⟨?_, fun hq ↦ Or.inr ⟨q, hq, rfl⟩⟩
  rintro (hinf | ⟨P, hP, heq⟩)
  · exact absurd hinf (Place.adicOfIrreducible_ne_infty hqi)
  · exact eq_of_monic_of_associated (hS_mon P hP) hqm
      ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff (hS_irr P hP) hqi).mp heq) ▸ hP

private noncomputable def ratFuncPlaceToPoly {F : Type*} [Field F] (P : Place F (RatFunc F)) :
    F[X] :=
  match (Place.ratFuncEquivMonicIrreducible F).symm P with | none => 0 | some q => q.1

private lemma exists_monic_irreducible_of_notMem_bad {F : Type*} [Field F] {S : Finset F[X]}
    (hS_irr : ∀ P ∈ S, Irreducible P) {P : Place F (RatFunc F)}
    (hP : P ∉ polyBadPlacesFinset hS_irr) :
    ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
      ratFuncPlaceToPoly P = q ∧ P = Place.adicOfIrreducible hqi := by
  have hne : P ≠ Place.infty F := fun h ↦ hP (h ▸ mem_insert_self _ _)
  rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm P with _ | ⟨q, hqm, hqi⟩
  · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
    rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
    exact absurd this hne
  · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
    rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
    exact ⟨q, hqm, hqi, by simp [ratFuncPlaceToPoly, hopt], this⟩

private lemma map_ratCast_seqZeta_complex (c : ℕ → ℚ) :
    PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c) =
      PowerSeries.seqZeta (fun n ↦ (c n : ℂ)) := by
  have hc1 : PowerSeries.constantCoeff
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_seqZeta, map_one]
  refine (PowerSeries.logOf_inj hc1 (PowerSeries.constantCoeff_seqZeta _)).mp ?_
  rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hc1]
  have hode := congrArg (PowerSeries.map (Rat.castHom ℂ)) (PowerSeries.mk_succ_mul_seqZeta c)
  rw [map_mul, show PowerSeries.map (Rat.castHom ℂ) (d⁄dX (PowerSeries.seqZeta c)) =
      d⁄dX (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) by
      ext k; simp [PowerSeries.coeff_derivative],
    show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk fun n ↦ c (n + 1)) =
      PowerSeries.mk fun n ↦ (c (n + 1) : ℂ) by ext k; simp] at hode
  exact hode

private lemma coeff_zero_prod_one_sub_C_mul_X (S : Multiset ℂ) :
    ((S.map fun β ↦ 1 - C β * X).prod : ℂ[X]).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_multiset_prod,
    show (S.map fun β ↦ 1 - C β * X).map (eval 0) = Multiset.replicate S.card (1 : ℂ) by
      rw [Multiset.map_map, ← Multiset.map_const']
      exact Multiset.map_congr rfl fun _ _ ↦ by simp, Multiset.prod_replicate, one_pow]

private lemma coeff_one_prod_one_sub_C_mul_X_aux (R : Multiset ℂ) :
    ((R.map fun α ↦ 1 - C α * X).prod : ℂ[X]).coeff 1 = -R.sum := by
  induction R using Multiset.induction with
  | empty => simp [coeff_one]
  | cons α S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, sub_mul, one_mul, coeff_sub,
      show C α * X * (S.map fun β ↦ 1 - C β * X).prod =
        C α * ((S.map fun β ↦ 1 - C β * X).prod * X) by ring,
      coeff_C_mul, coeff_mul_X, coeff_zero_prod_one_sub_C_mul_X S, mul_one, ih]; ring

private lemma norm_coeff_one_le_of_reciprocal_roots {P : ℂ[X]} {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hc0 : P.coeff 0 = 1) (hdeg : P.natDegree ≤ M)
    (hroots : ∀ ω : ℂ, ω ≠ 0 → P.eval ω⁻¹ = 0 → ‖ω‖ ≤ B) :
    ‖P.coeff 1‖ ≤ (M : ℝ) * B := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hc0
  have hr_ne : ∀ r ∈ P.roots, r ≠ 0 := fun r hr h0 ↦ by
    have hev : P.eval r = 0 := (mem_roots hP_ne).mp hr
    rw [h0, ← coeff_zero_eq_eval_zero, hc0] at hev; exact one_ne_zero hev
  set R : Multiset ℂ := P.roots.map Inv.inv
  have hP_prod : P = (R.map fun α ↦ 1 - C α * X).prod := by
    have hfac := (IsAlgClosed.splits P).eq_prod_roots
    have hlin : (P.roots.map fun r ↦ X - C r) =
        P.roots.map fun r ↦ C (-r) * (1 - C r⁻¹ * X) :=
      Multiset.map_congr rfl fun r hr ↦ by
        symm
        rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hr_ne r hr),
          C_neg, C_neg, C_1]; ring
    have hC_prod : (P.roots.map fun r ↦ C (-r)).prod = C (P.roots.map Neg.neg).prod := by
      rw [show (P.roots.map fun r ↦ C (-r)) = (P.roots.map Neg.neg).map C by
        rw [Multiset.map_map]; rfl, map_multiset_prod]
    rw [hlin, Multiset.prod_map_mul, hC_prod, ← mul_assoc, ← C_mul,
      show (P.roots.map fun r ↦ 1 - C r⁻¹ * X) = R.map fun α ↦ 1 - C α * X by
        simp [R, Multiset.map_map]] at hfac
    have hc_eq : P.leadingCoeff * (P.roots.map Neg.neg).prod = 1 := by
      have h0 := congrArg (fun g : ℂ[X] ↦ g.coeff 0) hfac
      rwa [hc0, coeff_C_mul, coeff_zero_prod_one_sub_C_mul_X, mul_one, eq_comm] at h0
    rwa [hc_eq, C_1, one_mul] at hfac
  rw [show P.coeff 1 = -R.sum by rw [hP_prod, coeff_one_prod_one_sub_C_mul_X_aux], norm_neg]
  have hsum : ‖R.sum‖ ≤ (R.map norm).sum := Multiset.induction_on R (by simp) fun z s ih ↦ by
    simpa only [Multiset.sum_cons, Multiset.map_cons] using
      (norm_add_le z s.sum).trans (add_le_add le_rfl ih)
  have hle : (R.map norm).sum ≤ (R.card : ℝ) * B := by
    have hmem : ∀ x ∈ R.map norm, x ≤ B := fun x hx ↦ by
      obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hω
      exact hroots r⁻¹ (inv_ne_zero (hr_ne r hr))
        (by rw [inv_inv]; exact (mem_roots hP_ne).mp hr)
    calc (R.map norm).sum ≤ (R.map norm).card • B := Multiset.sum_le_card_nsmul _ B hmem
      _ = (R.card : ℝ) * B := by rw [Multiset.card_map, nsmul_eq_mul]
  have hcard_le : R.card ≤ M := by
    rw [Multiset.card_map]; exact (Polynomial.card_roots' P).trans hdeg
  exact hsum.trans (hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hB))

private lemma map_zetaSeries_complex_eq_seqZeta {F L : Type*} [Field F] [Finite F] [Field L]
    [Algebra F L] (hL : IsFunctionField F L) :
    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum F L n : ℂ)) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.map (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries F L)) by
        ext k; simp, map_zetaSeries_eq_seqZeta hL, map_ratCast_seqZeta_complex]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp

private lemma prod_eulerFactor_complex_eq_seqZeta {ι : Type*} (T : Finset ι) (deg : ι → ℕ)
    (hpos : ∀ i ∈ T, 0 < deg i) :
    (∏ i ∈ T, PowerSeries.eulerFactor ℂ (deg i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ T, if deg i ∣ n then (deg i : ℂ) else 0) := by
  rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun i hi ↦ ?_
  rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ (deg i)) =
      PowerSeries.eulerFactor ℂ (deg i) by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta (hpos i hi), map_ratCast_seqZeta_complex]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp

private lemma placeDegreeDivSum_split_bad {F L : Type*} [Field F] [Finite F] [Field L]
    [Algebra F L] (hL : IsFunctionField F L) (B : Finset (Place F L)) {n : ℕ} (hn : 0 < n) :
    (placeDegreeDivSum F L n : ℂ) =
      (∑ v ∈ B, if v.degree ∣ n then (v.degree : ℂ) else 0) +
      ∑ v ∈ (Place.finite_setOf_degree_le hL n).toFinset.filter (· ∉ B),
        if v.degree ∣ n then (v.degree : ℂ) else 0 := by
  classical
  have hsupp : (Function.support fun v : Place F L ↦ if v.degree ∣ n then v.degree else 0) ⊆
      ((Place.finite_setOf_degree_le hL n).toFinset : Set (Place F L)) := fun v hv ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hv
    exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hv.1)
  rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [← sum_filter_add_sum_filter_not _ (· ∈ B),
    sum_subset (fun _ hv ↦ (mem_filter.mp hv).2) fun v hv hnot ↦ by
      by_cases hdvd : v.degree ∣ n
      · exact absurd (mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hv⟩) hnot
      · simp [hdvd]]

private lemma norm_le_sqrt_of_eval_zetaPoly {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K) {ω : ℂ}
    (h0 : ((zetaPolynomial F K).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  have haev : aeval ω⁻¹ (zetaPolynomial F K) = 0 := by rw [aeval_def, ← eval_map]; exact h0
  have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hex haev
  rw [norm_inv, inv_inj, Nat.card_eq_fintype_card] at hnorm
  exact hnorm.le

private lemma norm_le_sqrt_of_eval_one_sub_X_pow {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 0 < d) {ω : ℂ} (h0 : (1 - (X : ℂ[X]) ^ d).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at h0
  have h1 : ‖ω⁻¹‖ ^ d = 1 := by rw [← norm_pow, ← h0, norm_one]
  have hnorm_inv : ‖ω⁻¹‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne h1
    · exact (one_lt_pow₀ hgt hd.ne').ne' h1
  rw [norm_inv, inv_eq_one] at hnorm_inv
  exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))

private lemma ratFunc_good_place_trace_sum_poly {F : Type*} [Field F] [Fintype F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {e' : F[X] → ℕ} (he'_pos : ∀ P ∈ S, 1 ≤ e' P) {n : ℕ} (hn : 0 < n) :
    let hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
    (∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset.filter
        (· ∉ polyBadPlacesFinset hS_irr),
      if P.degree ∣ n then (P.degree : ℂ) else 0) =
      ExponentialSum.monicTraceSum (polyEvalWeight S e' 1) n := by
  intro hF; classical
  set S_F := polyBadPlacesFinset hS_irr
  set T_F := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ S_F)
  rw [ExponentialSum.monicTraceSum_def,
    ← sum_fiberwise_of_maps_to (t := ExponentialSum.monicIrredsLe F n) (g := ratFuncPlaceToPoly)
      fun P hP ↦ by
        obtain ⟨hPdeg, hPnot⟩ := mem_filter.mp hP
        obtain ⟨q, hqm, hqi, hto, hPeq⟩ := exists_monic_irreducible_of_notMem_bad hS_irr hPnot
        rw [hto, ExponentialSum.mem_monicIrredsLe]
        exact ⟨hqm, hqi, by
          rw [← Place.degree_adicOfIrreducible hqi, ← hPeq]
          exact (Set.Finite.mem_toFinset _).mp hPdeg⟩]
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hqm, hqi, hqle⟩ := ExponentialSum.mem_monicIrredsLe.mp hq
  set P := Place.adicOfIrreducible hqi
  have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := hqi.natDegree_pos
  by_cases hqS : q ∈ S
  · have hPbad : P ∈ S_F :=
      (adicOfIrreducible_mem_polyBadPlacesFinset_iff hS_mon hS_irr hqm hqi).mpr hqS
    have hempty : T_F.filter (fun P' ↦ ratFuncPlaceToPoly P' = q) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro P' hP'
      obtain ⟨hP'T, hto⟩ := mem_filter.mp hP'
      have hP'not : P' ∉ S_F := (mem_filter.mp hP'T).2
      obtain ⟨q', _, _, hto', hP'eq⟩ := exists_monic_irreducible_of_notMem_bad hS_irr hP'not
      have : q' = q := hto'.symm.trans hto; subst this
      exact hP'not (hP'eq ▸ hPbad)
    rw [hempty, sum_empty, polyEvalWeight_eq_zero_of_mem hS_mon hS_irr he'_pos 1 hqS]
    by_cases hqn : q.natDegree ∣ n
    · simp [hqn, zero_pow (Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos).ne']
    · simp [hqn]
  · have hPgood : P ∉ S_F :=
      mt (adicOfIrreducible_mem_polyBadPlacesFinset_iff hS_mon hS_irr hqm hqi).mp hqS
    have hsing : T_F.filter (fun P' ↦ ratFuncPlaceToPoly P' = q) = {P} := by
      ext P'; simp only [mem_filter, mem_singleton, T_F, Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨_, hP'good⟩, hto⟩
        obtain ⟨q', _, _, hto', hP'eq⟩ := exists_monic_irreducible_of_notMem_bad hS_irr hP'good
        have : q' = q := hto'.symm.trans hto; subst this; exact hP'eq
      · rintro rfl
        refine ⟨⟨by change P.degree ≤ n; rw [hP_deg]; exact hqle, hPgood⟩, ?_⟩
        simp only [ratFuncPlaceToPoly, show P = Place.adicOfIrreducible hqi from rfl,
          Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
    have hw1 : polyEvalWeight S e' 1 q = 1 := MulChar.one_apply (isUnit_iff_ne_zero.mpr
      (prod_resultantFactor_ne_zero_of_notMem hS_mon hS_irr e' hqm hqi hqS))
    rw [hsing, sum_singleton, hP_deg, hw1]; split_ifs <;> simp

private lemma kummer_good_place_trace_sum_poly {F : Type*} [Field F] [Fintype F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {e' : F[X] → ℕ} (he'_pos : ∀ P ∈ S, 1 ≤ e' P) (ψ' : MulChar F ℂ)
    [Fact (Irreducible (X ^ orderOf ψ' -
      C (algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)) : (RatFunc F)[X]))]
    {n : ℕ} (hn : 0 < n) :
    let m' := orderOf ψ'
    let u := algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)
    let K := AdjoinRoot (X ^ m' - C u : (RatFunc F)[X])
    let _ : FiniteDimensional (RatFunc F) K :=
      (AdjoinRoot.powerBasis (monic_X_pow_sub_C u
        (ExponentialSum.orderOf_mulChar_pos ψ').ne').ne_zero).finite
    let hK : IsFunctionField F K := (IsFunctionField.ratFunc F).finite_extension
    (∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter
        (fun Q ↦ Q.restrict F (RatFunc F) ∉ polyBadPlacesFinset hS_irr),
      if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      ExponentialSum.monicTraceSum (polyEvalWeight S e' 1) n +
        ∑ j ∈ Ico 1 m', ExponentialSum.monicTraceSum (polyEvalWeight S e' (ψ' ^ j)) n := by
  intro m' u K _ hK; classical
  have hm'_pos := ExponentialSum.orderOf_mulChar_pos ψ'
  have hm'_dvd := ExponentialSum.orderOf_mulChar_dvd_card_sub_one ψ'
  have hmonK : (X ^ m' - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hm'_pos.ne'
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hu_ne : u ≠ 0 := RatFunc.algebraMap_ne_zero
    (Polynomial.monic_prod_of_monic S _ fun P hP ↦ (hS_mon P hP).pow _).ne_zero
  set y : K := AdjoinRoot.root (X ^ m' - C u : (RatFunc F)[X])
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hmin : minpoly (RatFunc F) y = X ^ m' - C u :=
    (minpoly.eq_of_irreducible_of_monic Fact.out
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmonK).symm
  set S_F := polyBadPlacesFinset hS_irr
  set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter
    (fun Q ↦ Q.restrict F (RatFunc F) ∉ S_F)
  let toPoly : Place F K → F[X] := fun Q ↦ ratFuncPlaceToPoly (Q.restrict F (RatFunc F))
  have hfibre : ∀ q ∈ ExponentialSum.monicIrredsLe F n,
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q),
        if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (if q.natDegree ∣ n then
        (q.natDegree : ℂ) * (polyEvalWeight S e' 1 q) ^ (n / q.natDegree) else 0) +
      ∑ j ∈ Ico 1 m',
        if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (polyEvalWeight S e' (ψ' ^ j) q) ^ (n / q.natDegree) else 0 := by
    intro q hq; obtain ⟨hqm, hqi, _⟩ := ExponentialSum.mem_monicIrredsLe.mp hq
    set P := Place.adicOfIrreducible hqi
    have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
    have hq_pos : 0 < q.natDegree := hqi.natDegree_pos
    by_cases hqS : q ∈ S
    · have hPbad : P ∈ S_F :=
        (adicOfIrreducible_mem_polyBadPlacesFinset_iff hS_mon hS_irr hqm hqi).mpr hqS
      have hfil_empty : T_K.filter (fun Q ↦ toPoly Q = q) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro Q hQ
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQgood : Q.restrict F (RatFunc F) ∉ S_F := (mem_filter.mp hQT).2
        obtain ⟨q', _, _, hto', hQr⟩ := exists_monic_irreducible_of_notMem_bad hS_irr hQgood
        have : q' = q := hto'.symm.trans hto; subst this
        exact hQgood (hQr ▸ hPbad)
      rw [hfil_empty, sum_empty]
      by_cases hqn : q.natDegree ∣ n
      · have hpos : 0 < n / q.natDegree := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        simp [hqn, polyEvalWeight_eq_zero_of_mem hS_mon hS_irr he'_pos _ hqS, zero_pow hpos.ne']
      · simp [hqn]
    · have hPgood : P ∉ S_F :=
        mt (adicOfIrreducible_mem_polyBadPlacesFinset_iff hS_mon hS_irr hqm hqi).mp hqS
      set fib := (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
      have hsub_fib : T_K.filter (fun Q ↦ toPoly Q = q) ⊆ fib := fun Q hQ ↦ by
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQgood : Q.restrict F (RatFunc F) ∉ S_F := (mem_filter.mp hQT).2
        obtain ⟨q', _, _, hto', hQr⟩ := exists_monic_irreducible_of_notMem_bad hS_irr hQgood
        have : q' = q := hto'.symm.trans hto; subst this
        exact (Set.Finite.mem_toFinset _).mpr hQr
      rw [show (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q),
            if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
          ∑ Q ∈ fib, if Q.degree ∣ n then (Q.degree : ℂ) else 0 by
        refine sum_subset hsub_fib fun Q hQ hnot ↦ ?_
        by_cases hdvd : Q.degree ∣ n
        · exfalso; apply hnot
          have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            (Nat.le_of_dvd hn hdvd), hQr ▸ hPgood⟩, ?_⟩
          simp only [toPoly, ratFuncPlaceToPoly, hQr]
          rw [show P = Place.adicOfIrreducible hqi from rfl,
            Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
        · simp [hdvd]]
      by_cases hqn : q.natDegree ∣ n
      · simp only [hqn, ↓reduceIte]; set k := n / q.natDegree
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
        have hterm : ∀ Q ∈ fib,
            (if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
              (q.natDegree : ℂ) *
                (if Place.relativeDegree F (RatFunc F) Q ∣ k then
                  (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) := by
          intro Q hQ; have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg]
          have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F (RatFunc F) Q ∣ k := by
            rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
          by_cases hdiv : Place.relativeDegree F (RatFunc F) Q ∣ k
          · rw [ite_eq_left (hdvd_iff.mpr hdiv), ite_eq_left hdiv, hQdeg]; push_cast; rfl
          · rw [ite_eq_right (mt hdvd_iff.mp hdiv), ite_eq_right hdiv, mul_zero]
        rw [sum_congr rfl hterm, ← mul_sum]
        have hu_ord0 : P.ord u = 0 := by
          rw [show u = algebraMap F[X] (RatFunc F) (∏ P' ∈ S, P' ^ e' P') from rfl,
            ord_adicOfIrreducible_prod_pow hS_mon hS_irr e' hqm hqi, ite_eq_right hqS]
        have hu_mem : u ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
        set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem⟩
        have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
          have hpos := (P.mem_maximalIdeal_iff_ord_pos hu_ne).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp h0)
          change 0 < P.ord u at hpos; omega
        set φ : P.integers[X] := X ^ m' - C ⟨u, hu_mem⟩
        have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
          rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
        have _ := P.finiteDimensional_residueField hF
        have _ : Finite P.ResidueField := Module.finite_of_finite F
        have hm'L : (m' : P.ResidueField) ≠ 0 := by
          rw [← map_natCast (algebraMap F P.ResidueField)]
          exact (_root_.map_ne_zero _).mpr
            (ExponentialSum.natCast_ne_zero_of_dvd_card_sub_one hm'_dvd)
        have hsep := separable_X_pow_sub_C c₀ hm'L hc₀_ne
        have hmonP : (X ^ m' - C c₀ : P.ResidueField[X]).Monic :=
          monic_X_pow_sub_C c₀ hm'_pos.ne'
        set Sfac := (UniqueFactorizationMonoid.normalizedFactors
          (X ^ m' - C c₀ : P.ResidueField[X])).toFinset
        have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
            φ.map (IsLocalRing.residue P.integers) := by
          rw [show φ.map (IsLocalRing.residue P.integers) = X ^ m' - C c₀ by simp [φ, c₀],
            show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
              prod_coe_sort Sfac (fun γ ↦ γ),
            prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
              ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
                hsep.squarefree),
            Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
            hmonP.normalize_eq_self]
        obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F) (k' := F)
          hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.2)).2.1)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.2)).1)
          Subtype.val_injective hprod_fac
        have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree F (RatFunc F) Q ∣ k then
            (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) =
            ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
          (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).1)
            (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).2)
            (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
            (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).1,
              (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).2, by simp⟩)
            fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
        have hw1 : polyEvalWeight S e' 1 q = 1 := MulChar.one_apply (isUnit_iff_ne_zero.mpr
          (prod_resultantFactor_ne_zero_of_notMem hS_mon hS_irr e' hqm hqi hqS))
        rw [hsum_fib, ExponentialSum.sum_natDegree_factors_X_pow_sub_C ψ' hc₀_ne hk_pos,
          mul_add, mul_one, hw1, one_pow, mul_one, mul_sum]
        congr 1; refine sum_congr rfl fun j _ ↦ ?_
        rw [norm_residue_prod_pow_adicOfIrreducible hS_mon e' hqm hqi hu_mem, ← polyEvalWeight]
      · simp only [hqn, ↓reduceIte, zero_add, sum_const_zero]
        refine sum_eq_zero fun Q hQ ↦ ?_
        have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
        have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
          rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg]
        simp [show ¬ Q.degree ∣ n from fun hd ↦ hqn (dvd_of_mul_right_dvd (hQdeg ▸ hd))]
  rw [← sum_fiberwise_of_maps_to (t := ExponentialSum.monicIrredsLe F n) (g := toPoly)
    fun Q hQ ↦ by
      obtain ⟨hQdeg, hQgood⟩ := mem_filter.mp hQ
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := exists_monic_irreducible_of_notMem_bad hS_irr hQgood
      rw [show toPoly Q = q from hto, ExponentialSum.mem_monicIrredsLe]
      refine ⟨hqm, hqi, ?_⟩
      have h1 : Q.degree ≤ n := (Set.Finite.mem_toFinset _).mp hQdeg
      have h2 := Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q
      rw [hQr, Place.degree_adicOfIrreducible hqi] at h2
      have hrel := Place.one_le_relativeDegree F (RatFunc F) Q
      nlinarith,
    sum_congr rfl hfibre, sum_add_distrib, ExponentialSum.monicTraceSum_def, sum_comm]
  congr 1

/-- **Weil's Multiplicative Character Sum Bound for Polynomials**: over a finite field $F$ of
cardinality $q = |F|$, let $\psi \in \mathrm{MulChar}(F, \mathbb{C})$ have order $m > 1$, let
$f \in F[X]$ be monic of positive degree and not an $m$-th power in $F[X]$, and let $d$ be the
number of distinct roots of $f$ in `AlgebraicClosure F`. Then for every $a \in F$,
$\|\sum_{c \in F} \psi(a\,f(c))\| \le (d - 1)\sqrt{q}$. -/
theorem norm_sum_eval_le_of_not_exists_pow {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) (hψ : 1 < orderOf ψ) {f : F[X]} (hmon : f.Monic)
    (hdeg : 0 < f.natDegree) (hnpow : ¬ ∃ g : F[X], f = g ^ orderOf ψ) (a : F) :
    ‖∑ c : F, ψ (a * f.eval c)‖ ≤
      (((f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card - 1 : ℕ) : ℝ) *
        Real.sqrt (Fintype.card F) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul, ψ.map_zero, Finset.sum_const_zero, norm_zero]; positivity
  · have hscale : ‖∑ c : F, ψ (a * f.eval c)‖ = ‖∑ c : F, ψ (f.eval c)‖ := by
      simp_rw [map_mul, ← Finset.mul_sum, norm_mul, norm_mulChar_apply_eq_one ψ ha, one_mul]
    rw [hscale]
    obtain ⟨S, e', ψ', _, hS_mon, hS_irr, he'_pos, hroots_card, hm'_ge2, hno_prime,
      hj_nontriv, heval⟩ := exists_coprime_kummer_reduction ψ hψ hmon hdeg hnpow
    rw [hroots_card, Finset.sum_congr rfl fun c _ ↦ heval c]
    set d := ∑ P ∈ S, P.natDegree; set m' := orderOf ψ'
    have hm'_pos : 0 < m' := by omega
    have hm'_dvd := ExponentialSum.orderOf_mulChar_dvd_card_sub_one ψ'
    set u := algebraMap F[X] (RatFunc F) (∏ P ∈ S, P ^ e' P)
    have _ : Fact (Irreducible (X ^ m' - C u : (RatFunc F)[X])) :=
      ⟨irreducible_X_pow_sub_C_polyKummer hS_mon hS_irr hm'_pos hm'_dvd hno_prime⟩
    let K := AdjoinRoot (X ^ m' - C u : (RatFunc F)[X])
    have _ : FiniteDimensional (RatFunc F) K :=
      (AdjoinRoot.powerBasis (monic_X_pow_sub_C u hm'_pos.ne').ne_zero).finite
    have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
    have hK : IsFunctionField F K := hF.finite_extension
    have hexK : IsIntegrallyClosedIn F K :=
      isIntegrallyClosedIn_adjoinRoot_polyKummer hS_mon hS_irr hm'_pos hm'_dvd hno_prime
    set S_F : Finset (Place F (RatFunc F)) := polyBadPlacesFinset hS_irr
    set S_K : Finset (Place F K) :=
      S_F.biUnion fun P ↦
        (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
    have hmem_SK : ∀ Q : Place F K, Q ∈ S_K ↔ Q.restrict F (RatFunc F) ∈ S_F := fun Q ↦ by
      simp only [S_K, mem_biUnion, Set.Finite.mem_toFinset]
      exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
    have hSF_pos : ∀ P ∈ S_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
    have hSK_pos : ∀ Q ∈ S_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
    have hseq_eq : ∀ {n : ℕ}, 0 < n →
        (placeDegreeDivSum F K n : ℂ) + (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) =
        (placeDegreeDivSum F (RatFunc F) n : ℂ) +
          (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
          ∑ j ∈ Ico 1 m', ExponentialSum.monicTraceSum (polyEvalWeight S e' (ψ' ^ j)) n := by
      intro n hn
      have hKsum : (placeDegreeDivSum F K n : ℂ) =
          (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
          ExponentialSum.monicTraceSum (polyEvalWeight S e' 1) n +
          ∑ j ∈ Ico 1 m', ExponentialSum.monicTraceSum (polyEvalWeight S e' (ψ' ^ j)) n := by
        rw [placeDegreeDivSum_split_bad hK S_K hn, add_assoc]; congr 1
        refine Eq.trans ?_ (kummer_good_place_trace_sum_poly hS_mon hS_irr he'_pos ψ' hn)
        exact sum_congr (by ext Q; simp only [mem_filter, hmem_SK, S_F]) fun _ _ ↦ rfl
      have hFsum : (placeDegreeDivSum F (RatFunc F) n : ℂ) =
          (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) +
          ExponentialSum.monicTraceSum (polyEvalWeight S e' 1) n := by
        rw [placeDegreeDivSum_split_bad hF S_F hn]; congr 1
        exact ratFunc_good_place_trace_sum_poly hS_mon hS_irr he'_pos hn
      rw [hKsum, hFsum]; ring
    have hZ_rel : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
        (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) =
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) *
        (∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
        ∏ j ∈ Ico 1 m', ExponentialSum.monicLSeries (polyEvalWeight S e' (ψ' ^ j)) := by
      rw [map_zetaSeries_complex_eq_seqZeta hK, map_zetaSeries_complex_eq_seqZeta hF,
        prod_eulerFactor_complex_eq_seqZeta S_F Place.degree hSF_pos,
        prod_eulerFactor_complex_eq_seqZeta S_K Place.degree hSK_pos,
        Finset.prod_congr rfl fun j (_ : j ∈ Ico 1 m') ↦
          ExponentialSum.monicLSeries_eq_seqZeta (polyEvalWeight_one S e' (ψ' ^ j))
            fun _ _ h₁ h₂ ↦ polyEvalWeight_mul_of_monic S e' (ψ' ^ j) h₁ h₂,
        ← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply,
        ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
      exact PowerSeries.seqZeta_congr fun n hn ↦ hseq_eq (Nat.pos_of_ne_zero hn)
    have hcoe_L : ∀ j ∈ Ico 1 m', ((polyEvalLPoly S e' (ψ' ^ j) (d - 1) : ℂ[X]) : PowerSeries ℂ) =
        ExponentialSum.monicLSeries (polyEvalWeight S e' (ψ' ^ j)) := fun j hj ↦
      coe_polyEvalLPoly_eq hS_mon hS_irr he'_pos (hj_nontriv j hj)
    set linZ : PowerSeries ℂ :=
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)
    have hLK_coe : (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        linZ * PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) := by
      rw [show (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
          PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries F K) by
          rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hexK)]; ext k; simp,
        clearedZetaSeries_def]
      simp only [linZ, map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast]
    have hLF_coe : (1 : PowerSeries ℂ) =
        linZ * PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) := by
      have h1 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (clearedZetaSeries_ratFunc (k := F))
      rw [map_one, clearedZetaSeries_def] at h1
      simpa only [linZ, map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast] using h1.symm
    have hpoly_ps : (((zetaPolynomial F K).map (Int.castRingHom ℂ) *
        ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
        (((∏ P ∈ S_F, (1 - (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 m', polyEvalLPoly S e' (ψ' ^ j) (d - 1) : ℂ[X]) : PowerSeries ℂ) := by
      change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
      simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply,
        coe_X]
      rw [prod_congr rfl hcoe_L, hLK_coe]
      calc _ = linZ * (PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
            ((∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) *
              ∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree))) *
            ∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree) := by
            rw [PowerSeries.prod_eulerFactor_mul_prod ℂ S_F Place.degree hSF_pos]; ring
        _ = (linZ * PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F))) *
            ((∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
              ∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree)) *
            (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
            ∏ j ∈ Ico 1 m', ExponentialSum.monicLSeries (polyEvalWeight S e' (ψ' ^ j)) := by
            rw [← mul_assoc (PowerSeries.map _ _), hZ_rel]; ring
        _ = _ := by
            rw [← hLF_coe, PowerSeries.prod_eulerFactor_mul_prod ℂ S_K Place.degree hSK_pos,
              one_mul, one_mul]
    set L₁ : ℂ[X] := polyEvalLPoly S e' ψ' (d - 1)
    have hL₁_dvd : L₁ ∣ (zetaPolynomial F K).map (Int.castRingHom ℂ) *
        ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) := by
      rw [coe_injective ℂ hpoly_ps]
      have hdvd := dvd_prod_of_mem
        (fun j ↦ polyEvalLPoly S e' (ψ' ^ j) (d - 1)) (mem_Ico.mpr ⟨le_rfl, hm'_ge2⟩)
      rw [pow_one] at hdvd; exact hdvd.mul_left _
    have hL₁_c1 : L₁.coeff 1 = ∑ c : F, ψ' ((∏ P ∈ S, P ^ e' P).eval c) := by
      have h1 := congrArg (PowerSeries.coeff 1) (hcoe_L 1 (mem_Ico.mpr ⟨le_rfl, hm'_ge2⟩))
      rw [pow_one, coeff_coe, coeff_one_monicLSeries_polyEvalWeight hS_mon e' ψ'] at h1
      exact h1
    rw [← hL₁_c1]
    refine norm_coeff_one_le_of_reciprocal_roots (Real.sqrt_nonneg _)
      (coeff_zero_polyEvalLPoly S e' ψ' (d - 1))
      (natDegree_polyEvalLPoly_le S e' ψ' (d - 1)) fun ω _ hω_eval ↦ ?_
    obtain ⟨R, hR⟩ := hL₁_dvd
    have hev : ((zetaPolynomial F K).map (Int.castRingHom ℂ) *
        ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
      rw [hR, eval_mul, hω_eval, zero_mul]
    rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hbad0
    · exact norm_le_sqrt_of_eval_zetaPoly hK hexK hLK0
    · rw [eval_prod, prod_eq_zero_iff] at hbad0; obtain ⟨Q, hQ, hQ0⟩ := hbad0
      exact norm_le_sqrt_of_eval_one_sub_X_pow (hSK_pos Q hQ) hQ0

/-- Polynomial-degree corollary of `MulChar.norm_sum_eval_le_of_not_exists_pow`: over a finite
field $F$, if $\psi \in \mathrm{MulChar}(F, \mathbb{C})$ has order $m > 1$ and $f \in F[X]$ is
monic of positive degree and not an $m$-th power in $F[X]$, then
$\|\sum_{c \in F} \psi(a\,f(c))\| \le (\deg f - 1)\sqrt{|F|}$ for every $a \in F$. -/
theorem norm_sum_eval_le_natDegree_sub_one {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) (hψ : 1 < orderOf ψ) {f : F[X]} (hmon : f.Monic)
    (hdeg : 0 < f.natDegree) (hnpow : ¬ ∃ g : F[X], f = g ^ orderOf ψ) (a : F) :
    ‖∑ c : F, ψ (a * f.eval c)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  have hcard_le : (f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card ≤
      f.natDegree :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq (hmon.natDegree_map _))
  exact (norm_sum_eval_le_of_not_exists_pow ψ hψ hmon hdeg hnpow a).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hcard_le 1)
      (Real.sqrt_nonneg _))

end WeilBoundProof

/-! ### 5. Quadratic Character Polynomial Bounds and Exact Quadratic Evaluations -/

section QuadraticCharApplications

/-- Over any finite field $F$ of characteristic different from $2$, the quadratic character
`quadraticChar F : MulChar F ℤ` has exact multiplicative order $2$. -/
theorem orderOf_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) : orderOf (quadraticChar F) = 2 := by
  have hsq : (quadraticChar F) ^ 2 = 1 := by
    ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, quadraticChar_sq_one u.ne_zero]
  have hdvd : orderOf (quadraticChar F) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hne1 : orderOf (quadraticChar F) ≠ 1 :=
    mt orderOf_eq_one_iff.mp (quadraticChar_ne_one hchar)
  have hpos : 0 < orderOf (quadraticChar F) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hsq⟩)
  have hle : orderOf (quadraticChar F) ≤ 2 := Nat.le_of_dvd two_pos hdvd
  omega

private lemma orderOf_quadraticChar_ringHomComp_complex {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) :
    orderOf ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) = 2 := by
  set ψ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hsq : ψ ^ 2 = 1 := by
    ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change ((quadraticChar F u : ℤ) : ℂ) ^ 2 = 1
    exact_mod_cast quadraticChar_sq_one u.ne_zero
  have hne : ψ ≠ 1 := by
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
    intro h1; have hv := DFunLike.congr_fun h1 (u : F)
    rw [MulChar.one_apply_coe] at hv
    change ((quadraticChar F u : ℤ) : ℂ) = 1 at hv
    rw [hu] at hv; norm_num at hv
  have hdvd : orderOf ψ ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hne1 : orderOf ψ ≠ 1 := mt orderOf_eq_one_iff.mp hne
  have hpos : 0 < orderOf ψ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hsq⟩)
  have hle : orderOf ψ ≤ 2 := Nat.le_of_dvd two_pos hdvd
  omega

/-- **Weil's Bound for Quadratic Character Sums over Polynomials**: over a finite field $F$ with
$\mathrm{char}(F) \neq 2$, if $f \in F[X]$ is monic of positive degree and not a square in $F[X]$,
and $d$ is the number of distinct roots of $f$ in `AlgebraicClosure F`, then for every $a \in F$,
$|\sum_{c \in F} \eta(a\,f(c))| \le (d - 1)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {f : F[X]} (hmon : f.Monic) (hdeg : 0 < f.natDegree)
    (hnsq : ¬ ∃ g : F[X], f = g ^ 2) (a : F) :
    |(∑ c : F, (quadraticChar F (a * f.eval c) : ℝ))| ≤
      (((f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card - 1 : ℕ) : ℝ) *
        Real.sqrt (Fintype.card F) := by
  let ψ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hord : orderOf ψ = 2 := orderOf_quadraticChar_ringHomComp_complex hchar
  have hbound := norm_sum_eval_le_of_not_exists_pow ψ (hord ▸ one_lt_two) hmon hdeg
    (hord ▸ hnsq) a
  have hnorm_eq : ‖∑ c : F, ψ (a * f.eval c)‖ =
      |(∑ c : F, (quadraticChar F (a * f.eval c) : ℝ))| := by
    have hsum_cast : (∑ c : F, ψ (a * f.eval c)) =
        (((∑ c : F, (quadraticChar F (a * f.eval c) : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [ψ]
    rw [hsum_cast, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm_eq] at hbound

/-- **Exact Quadratic Polynomial Character Sum**: over any finite field $F$ with
$\mathrm{char}(F) \neq 2$, for any $a \neq 0$ and $b, c \in F$,
$\sum_{x \in F} \eta(a x^2 + b x + c)$ equals $(|F| - 1)\,\eta(a)$ when $b^2 - 4 a c = 0$ and
$-\eta(a)$ when $b^2 - 4 a c \neq 0$. -/
theorem sum_quadraticChar_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F) :
    ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c) =
      if b ^ 2 - 4 * a * c = 0 then ((Fintype.card F : ℤ) - 1) * quadraticChar F a
      else -quadraticChar F a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  set Δ : F := b ^ 2 - 4 * a * c
  have hterm : ∀ x : F, quadraticChar F (a * x ^ 2 + b * x + c) =
      quadraticChar F a * quadraticChar F ((2 * a * x + b) ^ 2 - Δ) := fun x ↦ by
    have hid : (2 * a) ^ 2 * (a * x ^ 2 + b * x + c) = a * ((2 * a * x + b) ^ 2 - Δ) := by
      dsimp only [Δ]; ring
    have h1 := congrArg (quadraticChar F) hid
    rwa [map_mul, quadraticChar_sq_one' h2a, one_mul, map_mul] at h1
  let σ : F ≃ F := (Equiv.mulLeft₀ (2 * a) h2a).trans (Equiv.addRight b)
  have hshift : (∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c)) =
      quadraticChar F a * ∑ y : F, quadraticChar F (y ^ 2 - Δ) := by
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    exact Equiv.sum_comp σ (fun y ↦ quadraticChar F (y ^ 2 - Δ))
  rw [hshift]
  split_ifs with hΔ
  · rw [hΔ]
    have hsq_sum : (∑ y : F, quadraticChar F (y ^ 2 - 0)) = (Fintype.card F : ℤ) - 1 := by
      simp only [sub_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_pow two_ne_zero,
        quadraticChar_zero, zero_add,
        Finset.sum_congr rfl fun y hy ↦ quadraticChar_sq_one' (Finset.mem_erase.mp hy).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [hsq_sum, mul_comm]
  · have hconic : (∑ y : F, (quadraticChar F (y ^ 2 - Δ) + 1)) =
        ((Fintype.card F - 1 : ℕ) : ℤ) := by
      have hfib : ∀ y : F, quadraticChar F (y ^ 2 - Δ) + 1 =
          ((Finset.univ.filter (fun z : F ↦ z ^ 2 = y ^ 2 - Δ)).card : ℤ) := fun y ↦ by
        rw [← quadraticChar_card_sqrts hchar (y ^ 2 - Δ), Set.toFinset_ofPred]
      simp_rw [hfib, ← Nat.cast_sum]; congr 1
      have hprod_card : (∑ y : F, (Finset.univ.filter (fun z : F ↦ z ^ 2 = y ^ 2 - Δ)).card) =
          (Finset.univ.filter (fun p : F × F ↦ p.2 ^ 2 = p.1 ^ 2 - Δ)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun s _ ↦ (s.1, s.2))
          (fun s hs ↦ by simp only [mem_sigma, mem_univ, mem_filter, true_and] at hs ⊢; exact hs)
          (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨⟨p.1, p.2⟩,
            by simp only [mem_filter, mem_univ, true_and, mem_sigma] at hp ⊢; exact hp, rfl⟩)
      rw [hprod_card]
      let τ : F × F ≃ F × F :=
        { toFun := fun p ↦ (p.1 + p.2, p.1 - p.2)
          invFun := fun q ↦ ((q.1 + q.2) * (2 : F)⁻¹, (q.1 - q.2) * (2 : F)⁻¹)
          left_inv := fun ⟨y, z⟩ ↦ by ext <;> dsimp only <;> field_simp [h2] <;> ring
          right_inv := fun ⟨u, v⟩ ↦ by ext <;> dsimp only <;> field_simp [h2] <;> ring }
      have hτ_card : (Finset.univ.filter (fun p : F × F ↦ p.2 ^ 2 = p.1 ^ 2 - Δ)).card =
          (Finset.univ.filter (fun q : F × F ↦ q.1 * q.2 = Δ)).card := by
        refine Finset.card_bij (fun p _ ↦ τ p) (fun p hp ↦ ?_)
          (fun _ _ _ _ h ↦ τ.injective h)
          (fun q hq ↦ ⟨τ.symm q, ?_, τ.apply_symm_apply q⟩)
        · simp only [mem_filter, mem_univ, true_and] at hp ⊢
          change (p.1 + p.2) * (p.1 - p.2) = Δ; linear_combination -hp
        · simp only [mem_filter, mem_univ, true_and] at hq ⊢
          set p' := τ.symm q
          have happly : (p'.1 + p'.2) * (p'.1 - p'.2) = Δ := by
            change (τ p').1 * (τ p').2 = Δ; rw [τ.apply_symm_apply]; exact hq
          linear_combination -happly
      rw [hτ_card]
      have hhyp : Finset.univ.filter (fun q : F × F ↦ q.1 * q.2 = Δ) =
          (Finset.univ.erase (0 : F)).image (fun u : F ↦ (u, Δ * u⁻¹)) := by
        ext ⟨u, v⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true, Prod.mk.injEq]
        refine ⟨fun huv ↦ ?_, ?_⟩
        · have hu : u ≠ 0 := fun h0 ↦ hΔ (by rw [← huv, h0, zero_mul])
          exact ⟨u, hu, rfl, by rw [← huv, mul_comm u v, mul_inv_cancel_right₀ hu]⟩
        · rintro ⟨u', hu', rfl, rfl⟩
          rw [mul_comm Δ u'⁻¹, mul_inv_cancel_left₀ hu']
      rw [hhyp, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hconic
    have hsum_neg1 : (∑ y : F, quadraticChar F (y ^ 2 - Δ)) = -1 := by linarith
    rw [hsum_neg1, mul_neg_one]

end QuadraticCharApplications

/-! ### 6. Finite-Field Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- **Positive Witness on `ZMod 5`**:
(1) for the monic non-square cubic $f = X^3 - X = X(X - 1)(X + 1)$ over $\mathbb{Z}/5\mathbb{Z}$,
$f$ has $3$ distinct roots in `AlgebraicClosure (ZMod 5)`, $\sum_{c \in \mathbb{Z}/5\mathbb{Z}}
\eta(f(c)) = 2 \neq 0$, and $|2| \le (3 - 1)\sqrt{5}$;
(2) `MulChar.sum_quadraticChar_quadratic` evaluates $\sum_x \eta(x^2 + 1) = -1$ (nonzero
discriminant $-4 = 1 \neq 0$) and $\sum_x \eta(x^2 - 2 x + 1) = 4$ (zero discriminant). -/
theorem witness_weil_poly_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let f : (ZMod 5)[X] := X ^ 3 - X
    f.Monic ∧ 0 < f.natDegree ∧ (¬ ∃ g : (ZMod 5)[X], f = g ^ 2) ∧
      (f.map (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)))).roots.toFinset.card = 3 ∧
      (∑ c : ZMod 5, quadraticChar (ZMod 5) (f.eval c)) = 2 ∧
      |(∑ c : ZMod 5, (quadraticChar (ZMod 5) (f.eval c) : ℝ))| ≤
        2 * Real.sqrt (Fintype.card (ZMod 5)) ∧
      (∑ x : ZMod 5, quadraticChar (ZMod 5) (1 * x ^ 2 + 0 * x + 1)) = -1 ∧
      (∑ x : ZMod 5, quadraticChar (ZMod 5) (1 * x ^ 2 + (-2) * x + 1)) = 4 := by
  intro _ f
  have hchar5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hdeg : f.natDegree = 3 := by
    dsimp only [f]
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_X, natDegree_X_pow]; norm_num), natDegree_X_pow]
  have hmon : f.Monic := by
    dsimp only [f]; exact (monic_X_pow 3).sub_of_left (by rw [degree_X, degree_X_pow]; decide)
  have hnsq : ¬ ∃ g : (ZMod 5)[X], f = g ^ 2 := by
    rintro ⟨g, hg⟩; have hd := congrArg Polynomial.natDegree hg
    rw [hdeg, natDegree_pow] at hd; omega
  let ι := algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))
  have hroots : (f.map ι).roots.toFinset = {0, 1, -1} := by
    ext z
    rw [Multiset.mem_toFinset, mem_roots (hmon.map ι).ne_zero, IsRoot.def]
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, eval_sub, eval_pow, eval_X,
      Finset.mem_insert, Finset.mem_singleton]
    have hfac : z ^ 3 - z = z * (z - 1) * (z + 1) := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]; tauto
  have h0n1 : (0 : AlgebraicClosure (ZMod 5)) ≠ -1 := by
    rw [← map_zero ι, ← map_one ι, ← map_neg ι]
    exact fun h ↦ absurd (ι.injective h) (by decide)
  have h1n1 : (1 : AlgebraicClosure (ZMod 5)) ≠ -1 := by
    rw [← map_one ι, ← map_neg ι]; exact fun h ↦ absurd (ι.injective h) (by decide)
  have hcard3 : (f.map ι).roots.toFinset.card = 3 := by
    rw [hroots, Finset.card_insert_of_notMem (by simp [zero_ne_one, h0n1]),
      Finset.card_insert_of_notMem (by simp [h1n1]), Finset.card_singleton]
  have hsum2 : (∑ c : ZMod 5, quadraticChar (ZMod 5) (f.eval c)) = 2 := by
    have hev : ∀ c : ZMod 5, f.eval c = c ^ 3 - c := fun c ↦ by simp [f]
    simp_rw [hev]; decide
  have hbound := abs_sum_quadraticChar_eval_le_of_not_isSquare hchar5 hmon
    (by omega : 0 < f.natDegree) hnsq 1
  simp_rw [one_mul] at hbound; rw [hcard3] at hbound; norm_num at hbound
  have hq1 := sum_quadraticChar_quadratic hchar5 (one_ne_zero : (1 : ZMod 5) ≠ 0) 0 1
  have hq2 := sum_quadraticChar_quadratic hchar5 (one_ne_zero : (1 : ZMod 5) ≠ 0) (-2) 1
  rw [ite_eq_right (by decide : (0 : ZMod 5) ^ 2 - 4 * 1 * 1 ≠ 0), map_one] at hq1
  rw [ite_eq_left (by decide : (-2 : ZMod 5) ^ 2 - 4 * 1 * 1 = 0), map_one, ZMod.card 5] at hq2
  exact ⟨hmon, by omega, hnsq, hcard3, hsum2, hbound, hq1, by simpa using hq2⟩

/-- **Hypothesis-Sharpness Counterexample on `ZMod 5`**:
when the non-$m$-th-power hypothesis `¬ ∃ g, f = g ^ orderOf ψ` is omitted in
`MulChar.norm_sum_eval_le_of_not_exists_pow` and `MulChar.norm_sum_eval_le_natDegree_sub_one`,
taking the order-$2$ character $\psi = \eta$ on $\mathbb{Z}/5\mathbb{Z}$ and the monic square
$f = (X - 1)^2$ ($d = 1$ distinct root in `AlgebraicClosure (ZMod 5)`, $\deg f = 2$) gives
$\|\sum_{c \in \mathbb{Z}/5\mathbb{Z}} \psi(f(c))\| = 4$, strictly exceeding both
$(d - 1)\sqrt{5} = 0$ and $(\deg f - 1)\sqrt{5} = \sqrt{5}$. -/
theorem witness_weil_poly_pow_counterexample_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ψ : MulChar (ZMod 5) ℂ := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
    let f : (ZMod 5)[X] := (X - 1) ^ 2
    1 < orderOf ψ ∧ f.Monic ∧ 0 < f.natDegree ∧
      (f.map (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)))).roots.toFinset.card = 1 ∧
      ‖∑ c : ZMod 5, ψ (1 * f.eval c)‖ = 4 ∧
      (((f.map (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)))).roots.toFinset.card - 1 : ℕ) :
          ℝ) * Real.sqrt (Fintype.card (ZMod 5)) <
        ‖∑ c : ZMod 5, ψ (1 * f.eval c)‖ ∧
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod 5)) <
        ‖∑ c : ZMod 5, ψ (1 * f.eval c)‖ := by
  intro _ ψ f
  have hchar5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hord : orderOf ψ = 2 := orderOf_quadraticChar_ringHomComp_complex hchar5
  have hmon : f.Monic := (monic_X_sub_C (1 : ZMod 5)).pow 2
  have hdeg : f.natDegree = 2 := by
    dsimp only [f]; rw [natDegree_pow, show (X - 1 : (ZMod 5)[X]) = X - C 1 by simp,
      natDegree_X_sub_C, mul_one]
  let ι := algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))
  have hroots : (f.map ι).roots.toFinset = {1} := by
    ext z
    rw [Multiset.mem_toFinset, mem_roots (hmon.map ι).ne_zero, IsRoot.def]
    simp only [f, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one, eval_pow,
      eval_sub, eval_X, eval_one, sq_eq_zero_iff, sub_eq_zero, Finset.mem_singleton]
  have hcard1 : (f.map ι).roots.toFinset.card = 1 := by rw [hroots, Finset.card_singleton]
  have hsum4 : (∑ c : ZMod 5, quadraticChar (ZMod 5) ((c - 1) ^ 2)) = 4 := by decide
  have hnorm4 : ‖∑ c : ZMod 5, ψ (1 * f.eval c)‖ = 4 := by
    have hcast : (∑ c : ZMod 5, ψ (1 * f.eval c)) =
        ((∑ c : ZMod 5, quadraticChar (ZMod 5) ((c - 1) ^ 2) : ℤ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun c _ ↦ by simp [ψ, f]
    rw [hcast, hsum4]; norm_num
  have hsqrt_lt : Real.sqrt 5 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by omega, hmon, by omega, hcard1, hnorm4, ?_, ?_⟩
  · rw [hcard1, hnorm4]; norm_num
  · rw [hdeg, hnorm4, ZMod.card 5]; simpa using hsqrt_lt

/-- **Sharpness of `ringChar F ≠ 2` in `MulChar.sum_quadraticChar_quadratic`**:
over $\mathbb{Z}/2\mathbb{Z}$ (`ringChar (ZMod 2) = 2`), $a = 1 \neq 0$, $b = 1$, $c = 0$ satisfy
$b^2 - 4 a c = 1 \neq 0$, yet $\sum_{x \in \mathbb{Z}/2\mathbb{Z}} \eta(x^2 + x) = 0 \neq -1 =
-\eta(1)$. -/
theorem witness_sum_quadraticChar_char_two_counterexample :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    ringChar (ZMod 2) = 2 ∧
      (1 : ZMod 2) ^ 2 - 4 * (1 : ZMod 2) * 0 ≠ 0 ∧
      (∑ x : ZMod 2, quadraticChar (ZMod 2) (1 * x ^ 2 + 1 * x + 0)) = 0 ∧
      (∑ x : ZMod 2, quadraticChar (ZMod 2) (1 * x ^ 2 + 1 * x + 0)) ≠
        -quadraticChar (ZMod 2) 1 := by
  intro _
  exact ⟨ZMod.ringChar_zmod_n 2, by decide, by decide, by decide⟩

end Witnesses

end MulChar
