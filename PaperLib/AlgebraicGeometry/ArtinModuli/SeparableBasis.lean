module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Characteristic-p Separability and Mac Lane Separating Transcendence Bases

Over any field `k` (of arbitrary characteristic, possibly finite or imperfect), formal power series
in `r` variables `k⟦X₀, …, X_{r-1}⟧` satisfy the characteristic-`p` separability property: any
nonzero polynomial relation over `k[X₀, …, X_{r-1}]` with all partial derivatives vanishing forces
positive prime characteristic `p` and can be replaced by a relation of strictly smaller total
degree. From this we construct Mac Lane's separating transcendence basis for any finite family of
power series `y : Fin M → k⟦X⟧`.

## Main declarations

- `TauCeti.Deformation.coeToMvPowerSeries_injective`: injectivity of `k[X] → k⟦X⟧`.
- `TauCeti.Deformation.exists_lower_degree_of_pderiv_eq_zero`: positive prime characteristic and
  strict degree drop for nonzero polynomial relations with vanishing partial derivatives.
- `TauCeti.Deformation.fracPolyToPowerSeries`: the induced embedding `Frac(k[X]) → Frac(k⟦X⟧)`.
- `TauCeti.Deformation.algIndep_of_minimal_separating`: existence of an algebraically independent
  subset `S ⊆ Fin M` over `k[X]` such that all `y i` are separable over `Frac(k[X])(y_S)`.
-/

@[expose] public section

universe u

namespace TauCeti.Deformation

open MvPolynomial

/-! ### 1. Characteristic-p Frobenius Extraction for Multivariate Power Series -/

section FrobeniusExtraction

/-- The canonical `algebraMap` from `MvPolynomial (Fin r) k` into `MvPowerSeries (Fin r) k` is
injective. -/
theorem coeToMvPowerSeries_injective {k : Type u} [CommSemiring k] {r : ℕ} :
    Function.Injective
      (algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k)) := by
  intro p q hpq
  ext d
  have h := congrArg (MvPowerSeries.coeff d) hpq
  change MvPowerSeries.coeff d (p : MvPowerSeries (Fin r) k) =
    MvPowerSeries.coeff d (q : MvPowerSeries (Fin r) k) at h
  simpa only [MvPolynomial.coeff_coe] using h

private theorem sum_pow_char_eq {R ι : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  have _ : Fact p.Prime := ⟨hp⟩
  change frobenius R p (∑ i ∈ s, f i) = ∑ i ∈ s, frobenius R p (f i)
  exact map_sum (frobenius R p) f s

private theorem mvPolynomial_pow_char_coeff {k : Type u} [Field k] {r p : ℕ}
    [CharP k p] (hp : p.Prime) (q : MvPolynomial (Fin r) k) (d : Fin r →₀ ℕ) :
    (q ^ p).coeff d =
      if ∀ t, p ∣ d t then (q.coeff (d.mapRange (· / p) (Nat.zero_div p))) ^ p else 0 := by
  classical
  have _ : CharP (MvPolynomial (Fin r) k) p :=
    charP_of_injective_ringHom (MvPolynomial.C_injective (R := k) (σ := Fin r)) p
  have hpow : q ^ p = ∑ e ∈ q.support, MvPolynomial.monomial (p • e) ((q.coeff e) ^ p) := by
    conv_lhs => rw [q.as_sum]
    rw [sum_pow_char_eq hp]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.monomial_pow]
  rw [hpow, MvPolynomial.coeff_sum]
  split_ifs with hd
  · let e₀ : Fin r →₀ ℕ := d.mapRange (· / p) (Nat.zero_div p)
    have he₀ : p • e₀ = d := by
      ext t
      simp only [Finsupp.smul_apply, smul_eq_mul, e₀, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hd t)
    by_cases hmem : e₀ ∈ q.support
    · rw [Finset.sum_eq_single e₀]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left he₀]
      · intro e _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hne
        ext t
        have ht := congrArg (fun f : Fin r →₀ ℕ ↦ f t) (heq.trans he₀.symm)
        simp only [Finsupp.smul_apply, smul_eq_mul] at ht
        exact Nat.eq_of_mul_eq_mul_left hp.pos ht
      · intro hnot
        exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_pow hp.ne_zero]
      · intro e he
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hmem
        convert he using 1
        ext t
        have ht := congrArg (fun f : Fin r →₀ ℕ ↦ f t) (he₀.trans heq.symm)
        simp only [Finsupp.smul_apply, smul_eq_mul] at ht
        exact Nat.eq_of_mul_eq_mul_left hp.pos ht
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    apply hd
    intro t
    rw [← heq]
    exact ⟨e t, by simp [Finsupp.smul_apply, smul_eq_mul]⟩

private theorem mvPowerSeries_pow_char_coeff {k : Type u} [Field k] {r p : ℕ}
    [CharP k p] (hp : p.Prime) (f : MvPowerSeries (Fin r) k) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (f ^ p) =
      if ∀ t, p ∣ d t then
        (MvPowerSeries.coeff (d.mapRange (· / p) (Nat.zero_div p)) f) ^ p
      else 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP (MvPowerSeries (Fin r) k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (R := k) (σ := Fin r)) p
  let N : ℕ := d.degree + 1
  let q : MvPolynomial (Fin r) k := f.truncTotal N
  let rem : MvPowerSeries (Fin r) k := f - (q : MvPowerSeries (Fin r) k)
  have hf_eq : f = (q : MvPowerSeries (Fin r) k) + rem := by ring
  have hrem_ord : (N : ℕ∞) ≤ rem.order := by
    refine MvPowerSeries.le_order_iff.mpr fun e he ↦ ?_
    have he' : e.degree < N := Nat.cast_lt.mp he
    simp [rem, q, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ he']
  have hrem_pow_ord : (N : ℕ∞) ≤ (rem ^ p).order := by
    have h1 : (N : ℕ∞) ≤ p • (N : ℕ∞) := by
      rw [nsmul_eq_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg N) (by exact_mod_cast hp.one_le)
    exact h1.trans ((nsmul_le_nsmul_right hrem_ord p).trans (MvPowerSeries.le_order_pow p))
  have hrem_coeff : MvPowerSeries.coeff d (rem ^ p) = 0 :=
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self _))
      hrem_pow_ord)
  have hfp : f ^ p = ((q ^ p : MvPolynomial (Fin r) k) : MvPowerSeries (Fin r) k) + rem ^ p := by
    conv_lhs => rw [hf_eq]
    rw [add_pow_char, MvPolynomial.coe_pow]
  rw [hfp, map_add, hrem_coeff, add_zero, MvPolynomial.coeff_coe,
    mvPolynomial_pow_char_coeff hp q d]
  split_ifs with hd
  · congr 1
    have hdeg_le : (d.mapRange (· / p) (Nat.zero_div p)).degree ≤ d.degree := by
      simp only [Finsupp.degree]
      refine (Finset.sum_le_sum fun t _ ↦ Nat.div_le_self (d t) p).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_mapRange
        (fun _ _ _ ↦ Nat.zero_le _)
    exact MvPowerSeries.coeff_truncTotal f (Nat.lt_succ_of_le hdeg_le)
  · rfl

private theorem pderiv_eq_zero_iff_dvd_char {k : Type u} [Field k] {r p : ℕ}
    {S : Type*} [CharP k p]
    (F : MvPolynomial S (MvPolynomial (Fin r) k))
    (hderiv : ∀ i : S, MvPolynomial.pderiv i F = 0)
    {d : S →₀ ℕ} (hd : d ∈ F.support) (i : S) : p ∣ d i := by
  have _ : CharP (MvPolynomial (Fin r) k) p :=
    charP_of_injective_ringHom (MvPolynomial.C_injective (R := k) (σ := Fin r)) p
  have hcoeff : (MvPolynomial.pderiv i F).coeff (d - Finsupp.single i 1) = 0 := by
    rw [hderiv i]; simp
  by_cases hdi : d i = 0
  · simp [hdi]
  · have hpos : 1 ≤ d i := Nat.pos_of_ne_zero hdi
    have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [Nat.sub_add_cancel hpos]
      · simp [hij]
    rw [MvPolynomial.coeff_pderiv, hadd] at hcoeff
    have hsub1 : ((d - Finsupp.single i 1 : S →₀ ℕ) i) + 1 = d i := by
      simp [Nat.sub_add_cancel hpos]
    have hmul : F.coeff d * (d i : MvPolynomial (Fin r) k) = 0 := by
      rw [← hsub1]
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hcoeff
    have hFne : F.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hnat : ((d i : ℕ) : MvPolynomial (Fin r) k) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hFne
    exact (CharP.cast_eq_zero_iff (MvPolynomial (Fin r) k) p (d i)).mp hnat

private theorem exists_frob_basis_expansion {k : Type u} [Field k] {p : ℕ}
    [CharP k p] (hp : p.Prime) (W : Finset k) :
    ∃ (s : ℕ) (b : Fin s → k) (α : k → Fin s → k),
      (∀ c : Fin s → k, (∑ j, (c j) ^ p * b j) = 0 → ∀ j, c j = 0) ∧
      (∀ w ∈ W, w = ∑ j, (α w j) ^ p * b j) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  induction W using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, fun _ ↦ Fin.elim0, fun _ _ j ↦ Fin.elim0 j, fun _ h ↦ absurd h (by simp)⟩
  | @insert x W hx ih =>
    obtain ⟨s, b, α, hb_li, hW⟩ := ih
    by_cases hspan : ∃ c : Fin s → k, x = ∑ j, (c j) ^ p * b j
    · obtain ⟨c, hc⟩ := hspan
      refine ⟨s, b, fun w ↦ if w = x then c else α w, hb_li, fun w hw ↦ ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hwW
      · simpa using hc
      · have hne : w ≠ x := fun h ↦ hx (h ▸ hwW)
        simpa [hne] using hW w hwW
    · refine ⟨s + 1, Fin.snoc b x,
        fun w ↦ if w = x then Fin.snoc (fun _ ↦ 0) 1 else Fin.snoc (α w) 0, ?_, ?_⟩
      · intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hlast : c (Fin.last s) = 0 := by
          by_contra hne
          apply hspan
          refine ⟨fun j ↦ -(c j.castSucc) * (c (Fin.last s))⁻¹, ?_⟩
          have hneg_pow : ∀ a : k, (-a) ^ p = -(a ^ p) := fun a ↦ by
            have h0 : (a + -a) ^ p = 0 := by rw [add_neg_cancel, zero_pow hp.ne_zero]
            rw [add_pow_char] at h0
            exact eq_neg_of_add_eq_zero_right h0
          have hsum_eq : ∑ j : Fin s, (-(c j.castSucc) * (c (Fin.last s))⁻¹) ^ p * b j =
              -((c (Fin.last s)) ^ p)⁻¹ * (∑ j : Fin s, (c j.castSucc) ^ p * b j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_pow, hneg_pow, inv_pow]
            ring
          have h1 : ∑ j : Fin s, (c j.castSucc) ^ p * b j = -(c (Fin.last s) ^ p * x) :=
            eq_neg_of_add_eq_zero_left hc
          rw [hsum_eq, h1]
          have hcp : (c (Fin.last s)) ^ p ≠ 0 := pow_ne_zero p hne
          field_simp [hcp]
        rw [hlast, zero_pow hp.ne_zero, zero_mul, add_zero] at hc
        have hinit := hb_li (fun j ↦ c j.castSucc) hc
        intro j
        refine Fin.lastCases hlast (fun i ↦ hinit i) j
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwW
        · simp [Fin.sum_univ_castSucc, zero_pow hp.ne_zero]
        · have hne : w ≠ x := fun h ↦ hx (h ▸ hwW)
          simp only [hne, ite_false, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
            zero_pow hp.ne_zero, zero_mul, add_zero]
          exact hW w hwW

/-- If `F ∈ k[X][Y]` is a nonzero polynomial vanishing at `y : S → k⟦X⟧` whose partial derivatives
with respect to all `Y`-variables vanish, then `k` has positive prime characteristic `p` and there
exists a nonzero polynomial relation `G` vanishing at `y` of strictly smaller total degree. -/
theorem exists_lower_degree_of_pderiv_eq_zero {k : Type u} [Field k] {r : ℕ}
    {S : Type*} (y : S → MvPowerSeries (Fin r) k)
    (F : MvPolynomial S (MvPolynomial (Fin r) k))
    (hF0 : F ≠ 0) (hFy : MvPolynomial.aeval y F = 0)
    (hderiv : ∀ i : S, MvPolynomial.pderiv i F = 0) :
    (∃ p : ℕ, p.Prime ∧ CharP k p) ∧
      ∃ G : MvPolynomial S (MvPolynomial (Fin r) k),
        G ≠ 0 ∧ MvPolynomial.aeval y G = 0 ∧ G.totalDegree < F.totalDegree := by
  classical
  have hFdeg : 0 < F.totalDegree := by
    by_contra hle
    have hdeg0 : F.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hF_eq : F = MvPolynomial.C (F.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hcne : F.coeff 0 ≠ 0 := by
      intro hc
      apply hF0
      rw [hF_eq, hc, map_zero]
    rw [hF_eq, MvPolynomial.aeval_C] at hFy
    exact hcne (coeToMvPowerSeries_injective (by simpa using hFy))
  rcases CharP.exists k with ⟨p, hpChar⟩
  by_cases hp0 : p = 0
  · subst hp0
    exfalso
    have _ : CharZero k := CharP.charP_to_charZero k
    have _ : CharZero (MvPolynomial (Fin r) k) :=
      charZero_of_injective_ringHom (MvPolynomial.C_injective (R := k) (σ := Fin r))
    obtain ⟨d, hd, hdeg_pos⟩ : ∃ d ∈ F.support, 0 < d.degree := by
      by_contra h
      push Not at h
      have h0 : F.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
        have := h d hd
        change d.degree ≤ 0
        omega
      omega
    obtain ⟨i, hi⟩ : ∃ i : S, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hd0 : d = 0 := Finsupp.ext hall
      simp [hd0] at hdeg_pos
    have hpos : 1 ≤ d i := Nat.pos_of_ne_zero hi
    have hcoeff : (MvPolynomial.pderiv i F).coeff (d - Finsupp.single i 1) = 0 := by
      rw [hderiv i]; simp
    have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [Nat.sub_add_cancel hpos]
      · simp [hij]
    rw [MvPolynomial.coeff_pderiv, hadd] at hcoeff
    have hsub1 : ((d - Finsupp.single i 1 : S →₀ ℕ) i) + 1 = d i := by
      simp [Nat.sub_add_cancel hpos]
    have hmul : F.coeff d * (d i : MvPolynomial (Fin r) k) = 0 := by
      rw [← hsub1]
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hcoeff
    rcases mul_eq_zero.mp hmul with hFd | hdi
    · exact (MvPolynomial.mem_support_iff.mp hd) hFd
    · exact hi (Nat.cast_eq_zero.mp hdi)
  · have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have _ : CharP (MvPolynomial (Fin r) k) p :=
      charP_of_injective_ringHom (MvPolynomial.C_injective (R := k) (σ := Fin r)) p
    have _ : CharP (MvPowerSeries (Fin r) k) p :=
      charP_of_injective_ringHom (MvPowerSeries.C_injective (R := k) (σ := Fin r)) p
    have hdvd : ∀ d ∈ F.support, ∀ i : S, p ∣ d i :=
      fun d hd i ↦ pderiv_eq_zero_iff_dvd_char F hderiv hd i
    let W : Finset k :=
      F.support.biUnion fun d ↦ (F.coeff d).support.image fun e ↦ (F.coeff d).coeff e
    obtain ⟨s, b, α, hb_li, hW⟩ := exists_frob_basis_expansion hp W
    let qExp : (Fin r →₀ ℕ) → (Fin r →₀ ℕ) := fun e ↦ e.mapRange (· / p) (Nat.zero_div p)
    let remExp : (Fin r →₀ ℕ) → (Fin r → Fin p) := fun e t ↦ ⟨e t % p, Nat.mod_lt _ hp.pos⟩
    let mkRem : (Fin r → Fin p) → (Fin r →₀ ℕ) :=
      fun γ ↦ Finsupp.equivFunOnFinite.symm fun t ↦ (γ t).val
    let u : (S →₀ ℕ) → Fin s → (Fin r → Fin p) → MvPolynomial (Fin r) k :=
      fun d j γ ↦ ∑ e ∈ (F.coeff d).support.filter (fun e ↦ remExp e = γ),
        MvPolynomial.monomial (qExp e) (α ((F.coeff d).coeff e) j)
    have hcoeff_expand : ∀ d ∈ F.support,
        F.coeff d = ∑ j : Fin s, ∑ γ : Fin r → Fin p,
          (u d j γ) ^ p * MvPolynomial.C (b j) * MvPolynomial.monomial (mkRem γ) 1 := by
      intro d hd
      have h1 : ∀ e ∈ (F.coeff d).support,
          MvPolynomial.monomial e ((F.coeff d).coeff e) =
            ∑ j : Fin s,
              MvPolynomial.monomial (p • qExp e) ((α ((F.coeff d).coeff e) j) ^ p) *
                MvPolynomial.C (b j) * MvPolynomial.monomial (mkRem (remExp e)) 1 := by
        intro e he
        have hw : (F.coeff d).coeff e ∈ W :=
          Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
        have hdecomp : p • qExp e + mkRem (remExp e) = e := by
          ext t
          change p * (e t / p) + e t % p = e t
          exact Nat.div_add_mod (e t) p
        conv_lhs => rw [hW _ hw, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, add_zero, hdecomp, mul_one]
      have h2 : F.coeff d = ∑ γ : Fin r → Fin p,
          ∑ e ∈ (F.coeff d).support.filter (fun e ↦ remExp e = γ),
            MvPolynomial.monomial e ((F.coeff d).coeff e) := by
        conv_lhs => rw [(F.coeff d).as_sum]
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have h3 : ∑ e ∈ (F.coeff d).support.filter (fun e ↦ remExp e = γ),
          MvPolynomial.monomial e ((F.coeff d).coeff e) =
            ∑ j : Fin s,
              (∑ e ∈ (F.coeff d).support.filter (fun e ↦ remExp e = γ),
                MvPolynomial.monomial (p • qExp e) ((α ((F.coeff d).coeff e) j) ^ p)) *
                MvPolynomial.C (b j) * MvPolynomial.monomial (mkRem γ) 1 := by
        calc
          ∑ e ∈ (F.coeff d).support.filter (fun e ↦ remExp e = γ),
              MvPolynomial.monomial e ((F.coeff d).coeff e)
              = ∑ e ∈ (F.coeff d).support.filter (fun e ↦ remExp e = γ),
                  ∑ j : Fin s,
                    MvPolynomial.monomial (p • qExp e) ((α ((F.coeff d).coeff e) j) ^ p) *
                      MvPolynomial.C (b j) * MvPolynomial.monomial (mkRem γ) 1 := by
                refine Finset.sum_congr rfl fun e he ↦ ?_
                have ⟨he_supp, hrem⟩ := Finset.mem_filter.mp he
                rw [h1 e he_supp, hrem]
          _ = ∑ j : Fin s,
                ∑ e ∈ (F.coeff d).support.filter (fun e ↦ remExp e = γ),
                  MvPolynomial.monomial (p • qExp e) ((α ((F.coeff d).coeff e) j) ^ p) *
                    MvPolynomial.C (b j) * MvPolynomial.monomial (mkRem γ) 1 := Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [Finset.sum_mul]
      rw [h3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      simp only [u]
      rw [sum_pow_char_eq hp]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [MvPolynomial.monomial_pow]
    let dDiv : (S →₀ ℕ) → (S →₀ ℕ) := fun d ↦ d.mapRange (· / p) (Nat.zero_div p)
    let z : (S →₀ ℕ) → MvPowerSeries (Fin r) k :=
      fun d ↦ (dDiv d).prod fun i n ↦ y i ^ n
    let H : Fin s → (Fin r → Fin p) → MvPowerSeries (Fin r) k :=
      fun j γ ↦ ∑ d ∈ F.support,
        algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k) (u d j γ) * z d
    have hH_rel : ∑ j : Fin s, ∑ γ : Fin r → Fin p,
        MvPowerSeries.C (b j) * MvPowerSeries.monomial (mkRem γ) 1 * (H j γ) ^ p = 0 := by
      have hF_eval : MvPolynomial.aeval y F =
          ∑ d ∈ F.support,
            algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k) (F.coeff d) *
              (z d) ^ p := by
        conv_lhs => rw [F.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [MvPolynomial.aeval_monomial]
        congr 1
        simp only [z, Finsupp.prod]
        rw [← Finset.prod_pow]
        have hsupp : (dDiv d).support = d.support := by
          ext i
          simp only [Finsupp.mem_support_iff, dDiv, Finsupp.mapRange_apply, ne_eq]
          constructor
          · intro hdi h0; exact hdi (by simp [h0])
          · intro hdi hq
            have := Nat.mul_div_cancel' (hdvd d hd i)
            rw [hq, mul_zero] at this
            exact hdi this.symm
        rw [hsupp]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_mul, mul_comm]
        change y i ^ d i = y i ^ (p * (d i / p))
        rw [Nat.mul_div_cancel' (hdvd d hd i)]
      rw [hF_eval] at hFy
      have hstep :
          ∑ d ∈ F.support,
            algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k) (F.coeff d) * (z d) ^ p =
          ∑ d ∈ F.support, ∑ j : Fin s, ∑ γ : Fin r → Fin p,
            MvPowerSeries.C (b j) * MvPowerSeries.monomial (mkRem γ) 1 *
              (algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k) (u d j γ) *
                z d) ^ p := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [hcoeff_expand d hd, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [map_mul, map_mul, map_pow, mul_pow]
        have hC : algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k)
            (MvPolynomial.C (b j)) = MvPowerSeries.C (b j) := by
          ext e
          change MvPowerSeries.coeff e ((MvPolynomial.C (b j) : MvPolynomial (Fin r) k) :
            MvPowerSeries (Fin r) k) = MvPowerSeries.coeff e (MvPowerSeries.C (b j))
          rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
          by_cases h0 : 0 = e
          · subst h0; simp
          · simp [h0, Ne.symm h0]
        have hM : algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k)
            (MvPolynomial.monomial (mkRem γ) 1) = MvPowerSeries.monomial (mkRem γ) 1 := by
          ext e
          change MvPowerSeries.coeff e
              ((MvPolynomial.monomial (mkRem γ) 1 : MvPolynomial (Fin r) k) :
                MvPowerSeries (Fin r) k) =
            MvPowerSeries.coeff e (MvPowerSeries.monomial (mkRem γ) 1)
          rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial]
          by_cases h0 : mkRem γ = e
          · subst h0; simp
          · simp [h0, Ne.symm h0]
        rw [hC, hM]
        ring
      have hswap :
          ∑ j : Fin s, ∑ γ : Fin r → Fin p,
            MvPowerSeries.C (b j) * MvPowerSeries.monomial (mkRem γ) 1 * (H j γ) ^ p =
          ∑ d ∈ F.support, ∑ j : Fin s, ∑ γ : Fin r → Fin p,
            MvPowerSeries.C (b j) * MvPowerSeries.monomial (mkRem γ) 1 *
              (algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k) (u d j γ) *
                z d) ^ p := by
        calc
          ∑ j : Fin s, ∑ γ : Fin r → Fin p,
              MvPowerSeries.C (b j) * MvPowerSeries.monomial (mkRem γ) 1 * (H j γ) ^ p
              = ∑ j : Fin s, ∑ γ : Fin r → Fin p, ∑ d ∈ F.support,
                  MvPowerSeries.C (b j) * MvPowerSeries.monomial (mkRem γ) 1 *
                    (algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k) (u d j γ) *
                      z d) ^ p := by
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
                simp only [H, sum_pow_char_eq hp, Finset.mul_sum]
          _ = ∑ j : Fin s, ∑ d ∈ F.support, ∑ γ : Fin r → Fin p,
                MvPowerSeries.C (b j) * MvPowerSeries.monomial (mkRem γ) 1 *
                  (algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k) (u d j γ) *
                    z d) ^ p :=
                Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap, ← hstep, hFy]
    have hH_zero : ∀ j γ, H j γ = 0 := by
      intro j γ
      ext ν
      have hterm := congrArg (MvPowerSeries.coeff (p • ν + mkRem γ)) hH_rel
      rw [map_zero, map_sum] at hterm
      have hinner : ∀ j' : Fin s,
          MvPowerSeries.coeff (p • ν + mkRem γ)
            (∑ γ' : Fin r → Fin p,
              MvPowerSeries.C (b j') * MvPowerSeries.monomial (mkRem γ') 1 * (H j' γ') ^ p) =
            (MvPowerSeries.coeff ν (H j' γ)) ^ p * b j' := by
        intro j'
        rw [map_sum, Finset.sum_eq_single γ]
        · rw [mul_assoc, MvPowerSeries.coeff_C_mul, mul_comm (b j'),
            MvPowerSeries.coeff_monomial_mul]
          have hle : mkRem γ ≤ p • ν + mkRem γ := le_add_self
          rw [ite_eq_left hle, one_mul, add_tsub_cancel_right,
            mvPowerSeries_pow_char_coeff hp (H j' γ) (p • ν)]
          have hdvd_pν : ∀ t, p ∣ (p • ν) t := fun t ↦ ⟨ν t, rfl⟩
          rw [ite_eq_left hdvd_pν]
          have hdiv_pν : (p • ν).mapRange (· / p) (Nat.zero_div p) = ν := by
            ext t
            simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
            exact Nat.mul_div_right (ν t) hp.pos
          rw [hdiv_pν]
        · intro γ' _ hne
          rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_mul]
          split_ifs with hle
          · rw [one_mul, mvPowerSeries_pow_char_coeff hp (H j' γ')]
            split_ifs with hdvd'
            · exfalso
              apply hne
              funext t
              apply Fin.ext
              have ht := hdvd' t
              have hle_t : (γ' t).val ≤ p * ν t + (γ t).val := by
                simpa [mkRem] using hle t
              have hsub_t :
                  (p • ν + mkRem γ - mkRem γ') t = p * ν t + (γ t).val - (γ' t).val := by
                simp [mkRem]
              rw [hsub_t] at ht
              have hlt1 : (γ t).val < p := (γ t).isLt
              have hlt2 : (γ' t).val < p := (γ' t).isLt
              obtain ⟨q, hq⟩ := ht
              have hsum : p * q + (γ' t).val = p * ν t + (γ t).val := by omega
              have hmod := congrArg (· % p) hsum
              rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1,
                Nat.mod_eq_of_lt hlt2] at hmod
              exact hmod
            · rw [mul_zero]
          · rw [mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ γ) hnot
      simp only [hinner] at hterm
      exact hb_li (fun j' ↦ MvPowerSeries.coeff ν (H j' γ)) hterm j
    obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ ∈ F.support := MvPolynomial.support_nonempty.mpr hF0
    have hcoeff_ne : F.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
    obtain ⟨j₀, γ₀, hu_ne⟩ : ∃ j₀ γ₀, u d₀ j₀ γ₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hcoeff_ne
      rw [hcoeff_expand d₀ hd₀]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
      rw [hall j γ, zero_pow hp.ne_zero, zero_mul, zero_mul]
    let G : MvPolynomial S (MvPolynomial (Fin r) k) :=
      ∑ d ∈ F.support, MvPolynomial.monomial (dDiv d) (u d j₀ γ₀)
    have hdDiv_inj : ∀ d₁ ∈ F.support, ∀ d₂ ∈ F.support, dDiv d₁ = dDiv d₂ → d₁ = d₂ := by
      intro d₁ h₁ d₂ h₂ heq
      ext i
      have h1 := Nat.mul_div_cancel' (hdvd d₁ h₁ i)
      have h2 := Nat.mul_div_cancel' (hdvd d₂ h₂ i)
      have h3 : (dDiv d₁) i = (dDiv d₂) i := congrArg (fun f : S →₀ ℕ ↦ f i) heq
      simp only [dDiv, Finsupp.mapRange_apply] at h3
      rw [← h1, ← h2, h3]
    have hG_ne : G ≠ 0 := by
      intro hG0
      have hc : G.coeff (dDiv d₀) = 0 := by rw [hG0]; simp
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d₀] at hc
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
        exact hu_ne hc
      · intro d hd hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        exact hne (hdDiv_inj d hd d₀ hd₀ heq)
      · intro hnot; exact absurd hd₀ hnot
    have hGy : MvPolynomial.aeval y G = 0 := by
      have hcalc : MvPolynomial.aeval y G = H j₀ γ₀ := by
        simp only [G, H, map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [MvPolynomial.aeval_monomial]
      rw [hcalc, hH_zero j₀ γ₀]
    have hGdeg : G.totalDegree < F.totalDegree := by
      rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hFdeg]
      intro e he
      have hGcoeff : G.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      rw [MvPolynomial.coeff_sum] at hGcoeff
      obtain ⟨d, hd, hde⟩ := Finset.exists_ne_zero_of_sum_ne_zero hGcoeff
      have heq : dDiv d = e := by
        by_contra hne
        exact hde (by simp [MvPolynomial.coeff_monomial, hne])
      have hpd : p • e = d := by
        rw [← heq]
        ext i
        simp only [Finsupp.smul_apply, smul_eq_mul, dDiv, Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' (hdvd d hd i)
      have hsum_eq : (d.sum fun _ m ↦ m) = p * (e.sum fun _ m ↦ m) := by
        rw [← hpd, Finsupp.sum, Finsupp.sum]
        have hsupp : (p • e).support = e.support := by
          ext i
          simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, ne_eq,
            mul_eq_zero, hp.ne_zero, false_or]
        rw [hsupp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ rfl
      have hd_le : (d.sum fun _ m ↦ m) ≤ F.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : S →₀ ℕ ↦ s.sum fun _ m ↦ m) hd
      by_cases he0 : (e.sum fun _ m ↦ m) = 0
      · change (e.sum fun _ m ↦ m) < F.totalDegree
        omega
      · have hpos : 0 < (e.sum fun _ m ↦ m) := Nat.pos_of_ne_zero he0
        have hlt : (e.sum fun _ m ↦ m) < p * (e.sum fun _ m ↦ m) :=
          lt_mul_of_one_lt_left hpos hp.one_lt
        change (e.sum fun _ m ↦ m) < F.totalDegree
        omega
    exact ⟨⟨p, hp, hpChar⟩, G, hG_ne, hGy, hGdeg⟩

end FrobeniusExtraction

/-! ### 2. Mac Lane Separating Transcendence Basis -/

section SeparatingBasis

private theorem isSeparable_of_eval_eq_zero_derivative_ne_zero {E L : Type u} [Field E] [Field L]
    [Algebra E L] (x : L) (P : Polynomial E)
    (hP0 : Polynomial.aeval x P = 0) (hP' : Polynomial.aeval x P.derivative ≠ 0) :
    IsSeparable E x := by
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivative_zero, map_zero] at hP'
    exact hP' rfl
  have hmonic : (Polynomial.C P.leadingCoeff⁻¹ * P).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hPne)
  have hint : IsIntegral E x :=
    ⟨Polynomial.C P.leadingCoeff⁻¹ * P, hmonic, by
      rw [← Polynomial.aeval_def, map_mul, hP0, mul_zero]⟩
  have hdvd : minpoly E x ∣ P := minpoly.dvd E x hP0
  obtain ⟨q, hq⟩ := hdvd
  have hmin'_ne : Polynomial.aeval x (minpoly E x).derivative ≠ 0 := by
    intro h0
    apply hP'
    rw [hq, Polynomial.derivative_mul, map_add, map_mul, map_mul, h0, minpoly.aeval E x]
    simp
  have hirr : Irreducible (minpoly E x) := minpoly.irreducible hint
  exact (hirr.coprime_iff_not_dvd).mpr fun hd ↦ by
    obtain ⟨r, hr⟩ := hd
    apply hmin'_ne
    rw [hr, map_mul, minpoly.aeval E x, zero_mul]

/-- The canonical field embedding `Frac(k[X]) → Frac(k⟦X⟧)`. -/
noncomputable def fracPolyToPowerSeries {k : Type u} [Field k] (r : ℕ) :
    FractionRing (MvPolynomial (Fin r) k) →+* FractionRing (MvPowerSeries (Fin r) k) :=
  IsFractionRing.lift (g := (algebraMap (MvPowerSeries (Fin r) k)
      (FractionRing (MvPowerSeries (Fin r) k))).comp
      (algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k)))
    ((FaithfulSMul.algebraMap_injective (MvPowerSeries (Fin r) k)
      (FractionRing (MvPowerSeries (Fin r) k))).comp coeToMvPowerSeries_injective)

/-- On polynomials `p ∈ MvPolynomial (Fin r) k`, `fracPolyToPowerSeries r` agrees with the
canonical embedding into `FractionRing (MvPowerSeries (Fin r) k)`. -/
@[simp, grind =]
theorem fracPolyToPowerSeries_algebraMap {k : Type u} [Field k] (r : ℕ)
    (p : MvPolynomial (Fin r) k) :
    fracPolyToPowerSeries r (algebraMap (MvPolynomial (Fin r) k)
      (FractionRing (MvPolynomial (Fin r) k)) p) =
      algebraMap (MvPowerSeries (Fin r) k) (FractionRing (MvPowerSeries (Fin r) k))
        (algebraMap (MvPolynomial (Fin r) k) (MvPowerSeries (Fin r) k) p) :=
  IsFractionRing.lift_algebraMap _ p

/-- Mac Lane separating transcendence basis for a finite family of multivariate power series:
there exists a subset `S ⊆ Fin M` whose coordinates are algebraically independent over `k[X]`
and over which every `y i` is separable in `Frac(k⟦X⟧)`. -/
theorem algIndep_of_minimal_separating {k : Type u} [Field k] {r M : ℕ}
    (y : Fin M → MvPowerSeries (Fin r) k) :
    ∃ (S : Finset (Fin M)),
      (∀ F : MvPolynomial S (MvPolynomial (Fin r) k),
        MvPolynomial.aeval (fun i : S ↦ y i.1) F = 0 → F = 0) ∧
      (let P := MvPowerSeries (Fin r) k
       let K₀ := FractionRing (MvPolynomial (Fin r) k)
       let L := FractionRing P
       let _ : Algebra K₀ L := (fracPolyToPowerSeries (k := k) r).toAlgebra
       let E : IntermediateField K₀ L :=
         IntermediateField.adjoin K₀ ((fun i : Fin M ↦ algebraMap P L (y i)) '' (S : Set (Fin M)))
       ∀ i : Fin M, IsSeparable E (algebraMap P L (y i))) := by
  classical
  let R₀ := MvPolynomial (Fin r) k
  let P := MvPowerSeries (Fin r) k
  let K₀ := FractionRing R₀
  let L := FractionRing P
  have hinj_PL : Function.Injective (algebraMap P L) := FaithfulSMul.algebraMap_injective P L
  let ι : K₀ →+* L := fracPolyToPowerSeries (k := k) r
  let _ : Algebra K₀ L := ι.toAlgebra
  let E : Finset (Fin M) → IntermediateField K₀ L := fun S ↦
    IntermediateField.adjoin K₀ ((fun i : Fin M ↦ algebraMap P L (y i)) '' (S : Set (Fin M)))
  let Good : Finset (Fin M) → Prop := fun S ↦ ∀ i : Fin M, IsSeparable (E S) (algebraMap P L (y i))
  have hgood_univ : Good Finset.univ := by
    intro i
    have hmem : algebraMap P L (y i) ∈ E Finset.univ :=
      IntermediateField.subset_adjoin K₀ _ ⟨i, Finset.mem_univ i, rfl⟩
    exact isSeparable_of_eval_eq_zero_derivative_ne_zero (E := E Finset.univ)
      (algebraMap P L (y i)) (Polynomial.X - Polynomial.C ⟨algebraMap P L (y i), hmem⟩)
      (by simp) (by simp)
  have hex_card : ∃ n : ℕ, ∃ S : Finset (Fin M), S.card = n ∧ Good S :=
    ⟨Finset.univ.card, Finset.univ, rfl, hgood_univ⟩
  obtain ⟨S, hScard, hSgood⟩ := Nat.find_spec hex_card
  refine ⟨S, ?_, hSgood⟩
  by_contra hnot
  push Not at hnot
  have hex_deg : ∃ d : ℕ, ∃ F : MvPolynomial S R₀,
      F.totalDegree = d ∧ F ≠ 0 ∧ MvPolynomial.aeval (fun i : S ↦ y i.1) F = 0 := by
    obtain ⟨F, hFy, hF0⟩ := hnot
    exact ⟨F.totalDegree, F, rfl, hF0, hFy⟩
  obtain ⟨F, hFdeg, hF0, hFy⟩ := Nat.find_spec hex_deg
  have hex_pderiv : ∃ i₀ : S, MvPolynomial.pderiv i₀ F ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨_, G, hG0, hGy, hGdeg⟩ :=
      exists_lower_degree_of_pderiv_eq_zero (fun i : S ↦ y i.1) F hF0 hFy hall
    exact Nat.find_min hex_deg (hFdeg ▸ hGdeg) ⟨G, rfl, hG0, hGy⟩
  obtain ⟨i₀, hi₀_ne⟩ := hex_pderiv
  have hpd_deg : (MvPolynomial.pderiv i₀ F).totalDegree < F.totalDegree := by
    have hpos : 0 < F.totalDegree := by
      by_contra h0
      have hdeg0 : F.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0, MvPolynomial.pderiv_C] at hi₀_ne
      exact hi₀_ne rfl
    rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
    intro e he
    have hc : (MvPolynomial.pderiv i₀ F).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_pderiv] at hc
    have hmem : e + Finsupp.single i₀ 1 ∈ F.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, zero_mul] at hc
      exact hc rfl
    have hle : ((e + Finsupp.single i₀ 1).sum fun _ m ↦ m) ≤ F.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : S →₀ ℕ ↦ s.sum fun _ m ↦ m) hmem
    have hlt : (e.sum fun _ m ↦ m) < ((e + Finsupp.single i₀ 1).sum fun _ m ↦ m) := by
      change e.degree < (e + Finsupp.single i₀ 1).degree
      simp [map_add, Finsupp.degree_single]
    change (e.sum fun _ m ↦ m) < F.totalDegree
    omega
  have hpd_eval_ne : MvPolynomial.aeval (fun i : S ↦ y i.1) (MvPolynomial.pderiv i₀ F) ≠ 0 := by
    intro h0
    exact Nat.find_min hex_deg (hFdeg ▸ hpd_deg) ⟨MvPolynomial.pderiv i₀ F, rfl, hi₀_ne, h0⟩
  let S' : Finset (Fin M) := S.erase i₀.1
  let eS : S ≃ Option S' :=
    { toFun := fun j ↦ if h : j = i₀ then none
        else some ⟨j.1, Finset.mem_erase.mpr ⟨fun heq ↦ h (Subtype.ext heq), j.2⟩⟩
      invFun := fun o ↦ match o with
        | none => i₀
        | some j => ⟨j.1, Finset.mem_of_mem_erase j.2⟩
      left_inv := fun j ↦ by by_cases h : j = i₀ <;> simp [h]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some j =>
          have hne : (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : S) ≠ i₀ :=
            fun h ↦ (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h)
          simp [hne] }
  let F_opt : Polynomial (MvPolynomial S' R₀) :=
    (MvPolynomial.optionEquivLeft R₀ S') (MvPolynomial.rename eS F)
  let φ_base : MvPolynomial S' R₀ →+* E S' :=
    MvPolynomial.eval₂Hom ((algebraMap K₀ (E S')).comp (algebraMap R₀ K₀))
      (fun j : S' ↦ ⟨algebraMap P L (y j.1),
        IntermediateField.subset_adjoin K₀ _ ⟨j.1, j.2, rfl⟩⟩)
  let P_uni : Polynomial (E S') := F_opt.map φ_base
  have hφ_val : ∀ (q : MvPolynomial S' R₀),
      ((φ_base q : E S') : L) = algebraMap P L (MvPolynomial.aeval (fun j : S' ↦ y j.1) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have h1 : φ_base (MvPolynomial.C a) = algebraMap K₀ (E S') (algebraMap R₀ K₀ a) := by
        simp [φ_base]
      rw [h1, MvPolynomial.aeval_C]
      change ι (algebraMap R₀ K₀ a) = algebraMap P L (algebraMap R₀ P a)
      exact IsFractionRing.lift_algebraMap _ a
    | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
    | mul_X p j hp =>
      have hX : ((φ_base (MvPolynomial.X j) : E S') : L) = algebraMap P L (y j.1) := by
        simp [φ_base]
      rw [map_mul, IntermediateField.coe_mul, hp, hX, map_mul, MvPolynomial.aeval_X, map_mul]
  have hP_eval : ∀ (H : MvPolynomial S R₀),
      Polynomial.aeval (algebraMap P L (y i₀.1))
        (((MvPolynomial.optionEquivLeft R₀ S') (MvPolynomial.rename eS H)).map φ_base) =
      algebraMap P L (MvPolynomial.aeval (fun j : S ↦ y j.1) H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C, Polynomial.map_C,
        Polynomial.aeval_C, MvPolynomial.aeval_C]
      exact (hφ_val (MvPolynomial.C a)).trans (by simp)
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hp, map_mul, map_mul]
      congr 1
      by_cases hj : j = i₀
      · subst hj
        have hX : eS j = none := by simp [eS]
        rw [MvPolynomial.rename_X, hX, MvPolynomial.optionEquivLeft_X_none,
          Polynomial.map_X, Polynomial.aeval_X, MvPolynomial.aeval_X]
      · have hj' : j.1 ∈ S' := Finset.mem_erase.mpr ⟨fun heq ↦ hj (Subtype.ext heq), j.2⟩
        have heSj : eS j = some ⟨j.1, hj'⟩ := by simp [eS, hj]
        rw [MvPolynomial.rename_X, heSj, MvPolynomial.optionEquivLeft_X_some,
          Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_X]
        exact (hφ_val (MvPolynomial.X ⟨j.1, hj'⟩)).trans (by simp)
  have hP_deriv : ∀ (H : MvPolynomial S R₀),
      (((MvPolynomial.optionEquivLeft R₀ S') (MvPolynomial.rename eS H)).derivative) =
      (MvPolynomial.optionEquivLeft R₀ S') (MvPolynomial.rename eS (MvPolynomial.pderiv i₀ H)) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C, Polynomial.derivative_C,
        MvPolynomial.pderiv_C, map_zero, map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, Polynomial.derivative_mul, hp, MvPolynomial.pderiv_mul, map_add,
        map_add, map_mul, map_mul, map_mul, map_mul]
      by_cases hj : j = i₀
      · subst hj
        have hX : eS j = none := by simp [eS]
        rw [MvPolynomial.rename_X, hX, MvPolynomial.optionEquivLeft_X_none,
          Polynomial.derivative_X, MvPolynomial.pderiv_X_self, map_one, map_one, mul_one]
      · have hj' : j.1 ∈ S' := Finset.mem_erase.mpr ⟨fun heq ↦ hj (Subtype.ext heq), j.2⟩
        have heSj : eS j = some ⟨j.1, hj'⟩ := by simp [eS, hj]
        rw [MvPolynomial.rename_X, heSj, MvPolynomial.optionEquivLeft_X_some,
          Polynomial.derivative_C, MvPolynomial.pderiv_X_of_ne hj, map_zero, map_zero, mul_zero]
  have hP0 : Polynomial.aeval (algebraMap P L (y i₀.1)) P_uni = 0 := by
    rw [hP_eval F, hFy, map_zero]
  have hP'_ne : Polynomial.aeval (algebraMap P L (y i₀.1)) P_uni.derivative ≠ 0 := by
    rw [show P_uni.derivative = (F_opt.derivative).map φ_base from
      Polynomial.derivative_map F_opt φ_base]
    rw [hP_deriv F, hP_eval (MvPolynomial.pderiv i₀ F)]
    intro h0
    exact hpd_eval_ne (hinj_PL (by simpa using h0))
  have hsep_i₀ : IsSeparable (E S') (algebraMap P L (y i₀.1)) :=
    isSeparable_of_eval_eq_zero_derivative_ne_zero (algebraMap P L (y i₀.1)) P_uni hP0 hP'_ne
  have hES_le : E S' ≤ E S :=
    IntermediateField.adjoin.mono K₀ _ _
      (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset i₀.1 S)))
  let _ : Algebra (E S') (E S) := (IntermediateField.inclusion hES_le).toAlgebra
  have _ : IsScalarTower (E S') (E S) L := IsScalarTower.of_algebraMap_eq' rfl
  have hES_sub : ∀ x ∈ E S,
      x ∈ IntermediateField.adjoin (E S') ({algebraMap P L (y i₀.1)} : Set L) := by
    intro x hx
    have hle : E S ≤ (IntermediateField.adjoin (E S')
        ({algebraMap P L (y i₀.1)} : Set L)).restrictScalars K₀ := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      by_cases hji : j = i₀.1
      · subst hji
        exact IntermediateField.subset_adjoin (E S') _ (Set.mem_singleton _)
      · have hj' : j ∈ S' := Finset.mem_erase.mpr ⟨hji, hj⟩
        have hmem : algebraMap P L (y j) ∈ E S' :=
          IntermediateField.subset_adjoin K₀ _ ⟨j, hj', rfl⟩
        exact (IntermediateField.adjoin (E S') _).algebraMap_mem ⟨algebraMap P L (y j), hmem⟩
    exact hle hx
  have hsep_ES : Algebra.IsSeparable (E S') (E S) := by
    have _ : Algebra.IsSeparable (E S')
        (IntermediateField.adjoin (E S') ({algebraMap P L (y i₀.1)} : Set L)) := by
      rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
      rintro _ rfl
      exact hsep_i₀
    constructor
    intro a
    have hmem : (a : L) ∈ IntermediateField.adjoin (E S') ({algebraMap P L (y i₀.1)} : Set L) :=
      hES_sub a.1 a.2
    have hsep_a : IsSeparable (E S')
        (⟨a.1, hmem⟩ : IntermediateField.adjoin (E S') ({algebraMap P L (y i₀.1)} : Set L)) :=
      Algebra.IsSeparable.isSeparable (E S') _
    have hmin_eq : minpoly (E S') a =
        minpoly (E S') (⟨a.1, hmem⟩ :
          IntermediateField.adjoin (E S') ({algebraMap P L (y i₀.1)} : Set L)) := by
      have h1 : minpoly (E S') (a : L) = minpoly (E S') a :=
        minpoly.algebraMap_eq (algebraMap (E S) L).injective a
      let K₁ := IntermediateField.adjoin (E S') ({algebraMap P L (y i₀.1)} : Set L)
      have h2 : minpoly (E S') (a : L) = minpoly (E S') (⟨a.1, hmem⟩ : K₁) :=
        minpoly.algebraMap_eq (algebraMap K₁ L).injective ⟨a.1, hmem⟩
      exact h1.symm.trans h2
    change (minpoly (E S') a).Separable
    rw [hmin_eq]
    exact hsep_a
  have hgood_S' : Good S' := by
    intro i
    have hsep_i : IsSeparable (E S) (algebraMap P L (y i)) := hSgood i
    let M_i := IntermediateField.adjoin (E S) ({algebraMap P L (y i)} : Set L)
    have _ : Algebra.IsSeparable (E S) M_i := by
      rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
      rintro _ rfl
      exact hsep_i
    let _ : Algebra (E S') M_i :=
      ((algebraMap (E S) M_i).comp (algebraMap (E S') (E S))).toAlgebra
    have _ : IsScalarTower (E S') (E S) M_i := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower (E S') M_i L := IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.IsSeparable (E S') M_i := Algebra.IsSeparable.trans (E S') (E S) M_i
    have hmem_i : algebraMap P L (y i) ∈ M_i :=
      IntermediateField.subset_adjoin (E S) _ (Set.mem_singleton _)
    have hsep_mi : IsSeparable (E S') (⟨algebraMap P L (y i), hmem_i⟩ : M_i) :=
      Algebra.IsSeparable.isSeparable (E S') _
    have hmin_eq : minpoly (E S') (algebraMap P L (y i)) =
        minpoly (E S') (⟨algebraMap P L (y i), hmem_i⟩ : M_i) :=
      minpoly.algebraMap_eq (algebraMap M_i L).injective ⟨algebraMap P L (y i), hmem_i⟩
    change (minpoly (E S') (algebraMap P L (y i))).Separable
    rw [hmin_eq]
    exact hsep_mi
  have hcard_lt : S'.card < Nat.find hex_card := by
    rw [← hScard]
    exact Finset.card_erase_lt_of_mem i₀.2
  exact Nat.find_min hex_card hcard_lt ⟨S', rfl, hgood_S'⟩

end SeparatingBasis

end TauCeti.Deformation
