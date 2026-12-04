module

public import PaperLib.NumberTheory.Height.ArnoEulerProduct
public import PaperLib.NumberTheory.Height.PrimitivePolyCount
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Separation.Hausdorff

/-!
# Asymptotic Density of Algebraic Numbers Satisfying the Arno–Robinson–Wheeler Condition

This module proves the asymptotic density theorems of Arno, Robinson, and Wheeler (1996) for
primitive integer polynomials and algebraic numbers of fixed degree `d ≥ 2` and cumulative degree
`k ≤ d` bounded by naive height `H`, together with the large-degree limit `ζ(3)⁻¹` and a
numerical enclosure `0.8319 < (Re ζ(3))⁻¹ < 0.8320`.

## Main results

* `Height.tendsto_primPolyOfDegHeight_div_pow`: asymptotic density `2 ^ d * (Re ζ(d + 1))⁻¹` of
  primitive integer polynomials of degree `d ≥ 2` and height at most `H`.
* `Height.tendsto_arnoPrimPolyOfDegHeight_div_pow`: asymptotic density
  `2 ^ d * (Re ζ(d + 1))⁻¹ * arnoRelEulerProd d` of primitive integer polynomials satisfying
  `Height.arnoPolyCond`.
* `Height.tendsto_algSetOfDegHeight_ncard_div_pow`,
  `Height.tendsto_arnoSetOfDegHeight_ncard_div_pow`, and
  `Height.tendsto_arnoSetOfDegHeight_ratio`: asymptotic counts and relative density
  `arnoRelEulerProd d` for algebraic numbers of fixed degree `d ≥ 2`.
* `Height.tendsto_biUnion_arnoSetOfDegHeight_ratio`: cumulative relative density
  `arnoRelEulerProd d` for algebraic numbers of degree `k ≤ d`.
* `Height.tendsto_arno_cumulative_density_atTop` and
  `Height.tendsto_arno_cumulative_density_complex_atTop`: iterated limit `(Re ζ(3))⁻¹` and
  `ζ(3)⁻¹` as `H → ∞` followed by `d → ∞`.
* `Height.inv_re_riemannZeta_three_bounds`: elementary enclosure
  `0.8319 < (Re ζ(3))⁻¹ < 0.8320`.

All results are proved under standard Lean axioms.
-/

open scoped Polynomial

namespace Height

public section

section PrimeSieve

private def primDivEvent (d p : ℕ) (P : ℤ[X]) : Prop :=
  (p : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (p : ℤ) ∣ P.coeff i.val

private def arnoDivEvent (d p : ℕ) (P : ℤ[X]) : Prop :=
  (p : ℤ) ^ 2 ∣ P.coeff d ∧ (p : ℤ) ∣ P.coeff (d - 1)

private lemma ite_true' {α : Sort*} {c : Prop} {inst : Decidable c} {t e : α} (h : c) :
    (@ite α c inst t e) = t := by
  cases inst with
  | isFalse hno => exact False.elim (hno h)
  | isTrue _ => rfl

private lemma ite_false' {α : Sort*} {c : Prop} {inst : Decidable c} {t e : α} (h : ¬ c) :
    (@ite α c inst t e) = e := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hyes => exact False.elim (h hyes)

private lemma mem_primPolyOfDegHeight_iff_forall_prime {d H : ℕ} {P : ℤ[X]} :
    P ∈ primPolyOfDegHeight d H ↔
      P ∈ intPolyOfDegHeight d H ∧ ∀ p : ℕ, p.Prime → ¬ primDivEvent d p P := by
  rw [mem_primPolyOfDegHeight]
  refine and_congr_right fun hPmem ↦ ?_
  have hP := mem_intPolyOfDegHeight.mp hPmem
  have hP0 : P ≠ 0 := by
    intro h0; have hlc := hP.2.1; rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact lt_irrefl 0 hlc
  constructor
  · intro hprim p hp ⟨hpd, hpi⟩
    have hdvd : Polynomial.C (p : ℤ) ∣ P := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      rcases lt_trichotomy i d with hi | rfl | hi
      · exact hpi ⟨i, hi⟩
      · exact hpd
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.1.symm ▸ hi)]; exact dvd_zero _
    have hu : IsUnit (p : ℤ) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) (p : ℤ) hdvd
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
  · intro hno
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    by_contra hnu
    have hr0 : r ≠ 0 := by rintro rfl; rw [map_zero, zero_dvd_iff] at hr; exact hP0 hr
    have hr_abs : 2 ≤ r.natAbs := by
      have h1 : r.natAbs ≠ 1 := fun h ↦ hnu (Int.isUnit_iff_natAbs_eq.mpr h)
      have h0 : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr0
      omega
    let p := r.natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpr : (p : ℤ) ∣ r := Int.natCast_dvd.mpr (Nat.minFac_dvd r.natAbs)
    have hr' : ∀ i, r ∣ P.coeff i := (Polynomial.C_dvd_iff_dvd_coeff r P).mp hr
    exact hno p hp ⟨dvd_trans hpr (hr' d), fun i ↦ dvd_trans hpr (hr' i.val)⟩

private lemma mem_arnoPrimPolyOfDegHeight_iff_forall_prime {d H : ℕ} {P : ℤ[X]} :
    P ∈ arnoPrimPolyOfDegHeight d H ↔
      P ∈ intPolyOfDegHeight d H ∧
        ∀ p : ℕ, p.Prime → ¬ primDivEvent d p P ∧ ¬ arnoDivEvent d p P := by
  rw [mem_arnoPrimPolyOfDegHeight, mem_primPolyOfDegHeight_iff_forall_prime, arnoPolyCond_def]
  constructor
  · rintro ⟨⟨hPmem, hprim⟩, harno⟩
    refine ⟨hPmem, fun p hp ↦ ⟨hprim p hp, ?_⟩⟩
    have hP := mem_intPolyOfDegHeight.mp hPmem
    have h1 := harno p hp
    rwa [Polynomial.leadingCoeff, hP.1] at h1
  · rintro ⟨hPmem, hall⟩
    have hP := mem_intPolyOfDegHeight.mp hPmem
    refine ⟨⟨hPmem, fun p hp ↦ (hall p hp).1⟩, fun p hp ↦ ?_⟩
    have h2 := (hall p hp).2
    rwa [Polynomial.leadingCoeff, hP.1]

private lemma coeff_d_dvd_mem_primesBelow {d H p k : ℕ} (hk : 1 ≤ k) {P : ℤ[X]}
    (hP : P ∈ intPolyOfDegHeight d H) (hp : p.Prime) (hdvd : (p : ℤ) ^ k ∣ P.coeff d) :
    p ∈ Nat.primesBelow (H + 1) := by
  rw [Nat.mem_primesBelow]
  refine ⟨?_, hp⟩
  have hPmem := mem_intPolyOfDegHeight.mp hP
  have hlc : 0 < P.coeff d := by
    have := hPmem.2.1; rwa [Polynomial.leadingCoeff, hPmem.1] at this
  have hbd : (P.coeff d).natAbs ≤ H := hPmem.2.2 d
  have hpkd : p ^ k ∣ (P.coeff d).natAbs := by
    simpa [Int.natAbs_natCast, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hpd : p ∣ (P.coeff d).natAbs := dvd_trans (dvd_pow_self p (by omega)) hpkd
  have hle : p ≤ (P.coeff d).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hlc.ne') hpd
  omega

private lemma primDivEvent_mem_primesBelow {d H p : ℕ} {P : ℤ[X]}
    (hP : P ∈ intPolyOfDegHeight d H) (hp : p.Prime) (he : primDivEvent d p P) :
    p ∈ Nat.primesBelow (H + 1) :=
  coeff_d_dvd_mem_primesBelow le_rfl hP hp (by simpa using he.1)

private lemma arnoDivEvent_mem_primesBelow {d H p : ℕ} {P : ℤ[X]}
    (hP : P ∈ intPolyOfDegHeight d H) (hp : p.Prime) (he : arnoDivEvent d p P) :
    p ∈ Nat.primesBelow (H + 1) :=
  coeff_d_dvd_mem_primesBelow (by omega) hP hp he.1

private lemma forall_dvd_iff_prod_dvd {ι : Type*} (t : Finset ι) (f : ι → ℕ)
    (hcop : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Nat.Coprime (f a) (f b)) (x : ℤ) :
    (∀ a ∈ t, (f a : ℤ) ∣ x) ↔ ((∏ a ∈ t, f a : ℕ) : ℤ) ∣ x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.forall_mem_insert]
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ t, f b) := Nat.Coprime.prod_right fun b hb ↦
      hcop a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have hcop_t : ∀ b ∈ t, ∀ c ∈ t, b ≠ c → Nat.Coprime (f b) (f c) :=
      fun b hb c hc hbc ↦ hcop b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
    rw [ih hcop_t]
    constructor
    · rintro ⟨ha_dvd, ht_dvd⟩
      have hcopZ : IsCoprime (f a : ℤ) ((∏ b ∈ t, f b : ℕ) : ℤ) :=
        (Int.isCoprime_iff_nat_coprime (a := (f a : ℤ))
          (b := ((∏ b ∈ t, f b : ℕ) : ℤ))).mpr (by simpa using hcop_prod)
      rw [Nat.cast_mul]
      exact hcopZ.mul_dvd ha_dvd ht_dvd
    · intro hmul
      rw [Nat.cast_mul] at hmul
      exact ⟨dvd_trans (dvd_mul_right _ _) hmul, dvd_trans (dvd_mul_left _ _) hmul⟩

private lemma coprime_prime_pow_sub {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (e₁ e₂ : ↥s → ℕ) :
    ∀ a : ↥s, ∀ b : ↥s, a ≠ b → Nat.Coprime (a.1 ^ e₁ a) (b.1 ^ e₂ b) := by
  intro a b hab
  have hcop : Nat.Coprime a.1 b.1 :=
    (Nat.coprime_primes (hs a.1 a.2) (hs b.1 b.2)).mpr (fun h ↦ hab (Subtype.ext h))
  exact hcop.pow (e₁ a) (e₂ b)

private lemma tendsto_nat_div_cast_div (a : ℕ) (ha : 0 < a) :
    Filter.Tendsto (fun H : ℕ ↦ ((H / a : ℕ) : ℝ) / (H : ℝ))
      Filter.atTop (nhds (a : ℝ)⁻¹) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlim_sub : Filter.Tendsto (fun H : ℕ ↦ (a : ℝ)⁻¹ - (H : ℝ)⁻¹)
      Filter.atTop (nhds (a : ℝ)⁻¹) := by
    have h0 : Filter.Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_sub tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with H hH
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hlt : H < a * (H / a + 1) := by have := Nat.lt_div_mul_add ha (a := H); linarith
    have hltR : (H : ℝ) < (a : ℝ) * (((H / a : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have h1 : (H : ℝ) / (a : ℝ) - 1 < ((H / a : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ ha_pos]; linarith
    have h2 : (a : ℝ)⁻¹ - (H : ℝ)⁻¹ = ((H : ℝ) - (a : ℝ)) / ((a : ℝ) * (H : ℝ)) := by
      field_simp [ha_pos.ne', hH_pos.ne']
    rw [h2, div_le_div_iff₀ (mul_pos ha_pos hH_pos) hH_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with H hH
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hle : ((H / a : ℕ) : ℝ) * (a : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self H a
    rw [div_le_iff₀ hH_pos]
    calc ((H / a : ℕ) : ℝ) ≤ (H : ℝ) / (a : ℝ) := (le_div_iff₀ ha_pos).mpr hle
      _ = (a : ℝ)⁻¹ * (H : ℝ) := by ring

private lemma tendsto_two_mul_nat_div_add_one_div (b : ℕ) (hb : 0 < b) :
    Filter.Tendsto (fun H : ℕ ↦ ((2 * (H / b) + 1 : ℕ) : ℝ) / (H : ℝ))
      Filter.atTop (nhds (2 * (b : ℝ)⁻¹)) := by
  have h1 := (tendsto_nat_div_cast_div b hb).const_mul 2
  have h0 : Filter.Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsum : Filter.Tendsto (fun H : ℕ ↦ 2 * (((H / b : ℕ) : ℝ) / (H : ℝ)) + (H : ℝ)⁻¹)
      Filter.atTop (nhds (2 * (b : ℝ)⁻¹)) := by simpa using h1.add h0
  refine hsum.congr fun H ↦ ?_; push_cast; ring

private lemma tendsto_finset_prod' {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    {l : Filter α} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (b i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    {l : Filter α} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (b i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_card_filter_dvd_div_pow {d a : ℕ} {b : Fin d → ℕ}
    (ha : 0 < a) (hb : ∀ i, 0 < b i) :
    Filter.Tendsto
      (fun H : ℕ ↦
        ((((intPolyOfDegHeight d H).filter
          (fun P ↦ (a : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (b i : ℤ) ∣ P.coeff i.val)).card : ℝ)) /
          (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((2 : ℝ) ^ d * ((a : ℝ) * ∏ i : Fin d, (b i : ℝ))⁻¹)) := by
  have hterm0 := tendsto_nat_div_cast_div a ha
  have hterm_i : ∀ i : Fin d,
      Filter.Tendsto (fun H : ℕ ↦ ((2 * (H / b i) + 1 : ℕ) : ℝ) / (H : ℝ))
        Filter.atTop (nhds (2 * (b i : ℝ)⁻¹)) :=
    fun i ↦ tendsto_two_mul_nat_div_add_one_div (b i) (hb i)
  have hprod : Filter.Tendsto
      (fun H : ℕ ↦ (((H / a : ℕ) : ℝ) / (H : ℝ)) *
        ∏ i : Fin d, (((2 * (H / b i) + 1 : ℕ) : ℝ) / (H : ℝ)))
      Filter.atTop
      (nhds ((a : ℝ)⁻¹ * ∏ i : Fin d, (2 * (b i : ℝ)⁻¹))) :=
    hterm0.mul (tendsto_finset_prod' Finset.univ
      (fun i H ↦ ((2 * (H / b i) + 1 : ℕ) : ℝ) / (H : ℝ)) fun i _ ↦ hterm_i i)
  have hlim_eq : (a : ℝ)⁻¹ * ∏ i : Fin d, (2 * (b i : ℝ)⁻¹) =
      (2 : ℝ) ^ d * ((a : ℝ) * ∏ i : Fin d, (b i : ℝ))⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, mul_inv]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with H hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  rw [card_filter_dvd_intPolyOfDegHeight ha hb]
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (H : ℝ) ^ (d + 1) = (H : ℝ) * (H : ℝ) ^ d := by rw [pow_succ']
  rw [hpow]
  field_simp [hH_pos.ne', (pow_ne_zero d hH_pos.ne')]

private lemma tendsto_primeSieve_gen {d M : ℕ} {κ : Type} [Fintype κ]
    (keep : ℕ → ℤ[X] → Prop) [DecidablePred (fun P ↦ ∀ p ∈ Nat.primesBelow M, keep p P)]
    (aLead : ↥(Nat.primesBelow M) → κ → ℕ)
    (bCoeff : ↥(Nat.primesBelow M) → Fin d → κ → ℕ)
    (sgn : κ → ℝ) (fLim : ↥(Nat.primesBelow M) → κ → ℝ)
    (g : ↥(Nat.primesBelow M) → ℤ[X] → κ → ℝ)
    (ha_pos : ∀ p j, 0 < aLead p j)
    (hb_pos : ∀ p i j, 0 < bCoeff p i j)
    (hcopA : ∀ (σ : ↥(Nat.primesBelow M) → κ) (p q : ↥(Nat.primesBelow M)),
      p ≠ q → Nat.Coprime (aLead p (σ p)) (aLead q (σ q)))
    (hcopB : ∀ (σ : ↥(Nat.primesBelow M) → κ) (i : Fin d) (p q : ↥(Nat.primesBelow M)),
      p ≠ q → Nat.Coprime (bCoeff p i (σ p)) (bCoeff q i (σ q)))
    (hprod_ind : ∀ P : ℤ[X],
      ((if (∀ p ∈ Nat.primesBelow M, keep p P) then 1 else 0 : ℕ) : ℝ) =
        ∏ p : ↥(Nat.primesBelow M), ∑ j : κ, g p P j)
    (hg_eval : ∀ (P : ℤ[X]) (σ : ↥(Nat.primesBelow M) → κ),
      ∏ p : ↥(Nat.primesBelow M), g p P (σ p) =
        (∏ p : ↥(Nat.primesBelow M), sgn (σ p)) *
          if (∀ p : ↥(Nat.primesBelow M),
            (aLead p (σ p) : ℤ) ∣ P.coeff d ∧
              ∀ i : Fin d, (bCoeff p i (σ p) : ℤ) ∣ P.coeff i.val)
          then (1 : ℝ) else 0)
    (hfLim : ∀ p j,
      sgn j * ((aLead p j : ℝ) * ∏ i : Fin d, (bCoeff p i j : ℝ))⁻¹ = fLim p j) :
    Filter.Tendsto
      (fun H : ℕ ↦
        ((((intPolyOfDegHeight d H).filter
          (fun P ↦ ∀ p ∈ Nat.primesBelow M, keep p P)).card : ℝ)) /
          (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((2 : ℝ) ^ d * ∏ p : ↥(Nat.primesBelow M), ∑ j : κ, fLim p j)) := by
  classical
  let s := Nat.primesBelow M
  let ev (σ : ↥s → κ) (P : ℤ[X]) : Prop :=
    ∀ p : ↥s, (aLead p (σ p) : ℤ) ∣ P.coeff d ∧
      ∀ i : Fin d, (bCoeff p i (σ p) : ℤ) ∣ P.coeff i.val
  have hlim_sig : ∀ σ : ↥s → κ,
      Filter.Tendsto
        (fun H : ℕ ↦ (∏ p : ↥s, sgn (σ p)) *
          ((((intPolyOfDegHeight d H).filter (ev σ)).card : ℝ)) / (H : ℝ) ^ (d + 1))
        Filter.atTop
        (nhds ((2 : ℝ) ^ d * ∏ p : ↥s, fLim p (σ p))) := by
    intro σ
    let A : ℕ := ∏ p : ↥s, aLead p (σ p)
    let B : Fin d → ℕ := fun i ↦ ∏ p : ↥s, bCoeff p i (σ p)
    have hA_pos : 0 < A := Finset.prod_pos fun p _ ↦ ha_pos p (σ p)
    have hB_pos : ∀ i : Fin d, 0 < B i := fun i ↦ Finset.prod_pos fun p _ ↦ hb_pos p i (σ p)
    have hfilter_eq : ∀ H : ℕ,
        (intPolyOfDegHeight d H).filter (ev σ) =
          (intPolyOfDegHeight d H).filter
            (fun P ↦ (A : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (B i : ℤ) ∣ P.coeff i.val) := by
      intro H
      ext P
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      have h1 : ev σ P ↔
          (∀ p ∈ (Finset.univ : Finset ↥s), (aLead p (σ p) : ℤ) ∣ P.coeff d) ∧
            (∀ i : Fin d, ∀ p ∈ (Finset.univ : Finset ↥s),
              (bCoeff p i (σ p) : ℤ) ∣ P.coeff i.val) := by
        constructor
        · intro h
          exact ⟨fun p _ ↦ (h p).1, fun i p _ ↦ (h p).2 i⟩
        · rintro ⟨hd_all, hi_all⟩ p
          exact ⟨hd_all p (Finset.mem_univ p), fun i ↦ hi_all i p (Finset.mem_univ p)⟩
      rw [h1, forall_dvd_iff_prod_dvd Finset.univ (fun p ↦ aLead p (σ p))
        (fun p _ q _ hpq ↦ hcopA σ p q hpq) (P.coeff d)]
      refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
      exact forall_dvd_iff_prod_dvd Finset.univ (fun p ↦ bCoeff p i (σ p))
        (fun p _ q _ hpq ↦ hcopB σ i p q hpq) (P.coeff i.val)
    have hdiv := tendsto_card_filter_dvd_div_pow (d := d) hA_pos hB_pos
    have hmul := hdiv.const_mul (∏ p : ↥s, sgn (σ p))
    have hEq_lim : (∏ p : ↥s, sgn (σ p)) *
          ((2 : ℝ) ^ d * ((A : ℝ) * ∏ i : Fin d, (B i : ℝ))⁻¹) =
        (2 : ℝ) ^ d * ∏ p : ↥s, fLim p (σ p) := by
      have hprod_B : (∏ i : Fin d, (B i : ℝ)) =
          ∏ p : ↥s, ∏ i : Fin d, (bCoeff p i (σ p) : ℝ) := by
        have : ∀ i : Fin d, (B i : ℝ) = ∏ p : ↥s, (bCoeff p i (σ p) : ℝ) := by
          intro i
          dsimp only [B]
          push_cast
          rfl
        simp_rw [this]
        exact Finset.prod_comm
      have hAB : (A : ℝ) * ∏ i : Fin d, (B i : ℝ) =
          ∏ p : ↥s, ((aLead p (σ p) : ℝ) * ∏ i : Fin d, (bCoeff p i (σ p) : ℝ)) := by
        rw [hprod_B]; dsimp only [A]; push_cast; rw [Finset.prod_mul_distrib]
      rw [hAB, ← Finset.prod_inv_distrib, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p _ ↦ hfLim p (σ p)
    rw [hEq_lim] at hmul
    refine hmul.congr fun H ↦ ?_
    rw [hfilter_eq H]
    ring
  have hsum_lim := tendsto_finset_sum' (Finset.univ : Finset (↥s → κ))
    (fun σ H ↦ (∏ p : ↥s, sgn (σ p)) *
      ((((intPolyOfDegHeight d H).filter (ev σ)).card : ℝ)) / (H : ℝ) ^ (d + 1))
    fun σ _ ↦ hlim_sig σ
  have hRHS : (∑ σ : ↥s → κ, (2 : ℝ) ^ d * ∏ p : ↥s, fLim p (σ p)) =
      (2 : ℝ) ^ d * ∏ p : ↥s, ∑ j : κ, fLim p j := by
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
  rw [hRHS] at hsum_lim
  refine hsum_lim.congr fun H ↦ ?_
  have hcard_eq :
      ((((intPolyOfDegHeight d H).filter
        (fun P ↦ ∀ p ∈ s, keep p P)).card : ℝ)) =
      ∑ σ : ↥s → κ, (∏ p : ↥s, sgn (σ p)) *
        (((intPolyOfDegHeight d H).filter (ev σ)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    calc ∑ P ∈ intPolyOfDegHeight d H,
          ((if (∀ p ∈ s, keep p P) then 1 else 0 : ℕ) : ℝ)
        = ∑ P ∈ intPolyOfDegHeight d H, ∑ σ : ↥s → κ, ∏ p : ↥s, g p P (σ p) :=
          Finset.sum_congr rfl fun P _ ↦ by rw [hprod_ind P, Fintype.prod_sum]
      _ = ∑ σ : ↥s → κ, ∑ P ∈ intPolyOfDegHeight d H, ∏ p : ↥s, g p P (σ p) :=
          Finset.sum_comm
      _ = ∑ σ : ↥s → κ, (∏ p : ↥s, sgn (σ p)) *
            (((intPolyOfDegHeight d H).filter (ev σ)).card : ℝ) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hP : ∑ P ∈ intPolyOfDegHeight d H, ∏ p : ↥s, g p P (σ p) =
              ∑ P ∈ intPolyOfDegHeight d H, (∏ p : ↥s, sgn (σ p)) *
                if ev σ P then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun P _ ↦ hg_eval P σ
          rw [hP, ← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
          congr 1
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          split_ifs <;> simp
  rw [hcard_eq, Finset.sum_div]

/-- Exact inclusion-exclusion limit for integer polynomials of degree `d` and height at most `H`
that are not divisible by any prime `p < M`. -/
theorem tendsto_primSieve_div_pow (d M : ℕ) :
    Filter.Tendsto
      (fun H : ℕ ↦
        ((((@Finset.filter _ (fun P : ℤ[X] ↦
            ∀ p ∈ Nat.primesBelow M, ¬ ((p : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (p : ℤ) ∣ P.coeff i.val))
          (Classical.decPred _) (intPolyOfDegHeight d H)).card : ℝ)) / (H : ℝ) ^ (d + 1)))
      Filter.atTop
      (nhds ((2 : ℝ) ^ d * ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (d + 1))⁻¹))) := by
  classical
  let s := Nat.primesBelow M
  have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesBelow hp
  let aLead : ↥s → Fin 2 → ℕ := fun p j ↦ if j = 0 then 1 else p.1
  let bCoeff : ↥s → Fin d → Fin 2 → ℕ := fun p _ j ↦ if j = 0 then 1 else p.1
  let sgn : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else -1
  let fLim : ↥s → Fin 2 → ℝ := fun p j ↦ if j = 0 then 1 else -((p.1 : ℝ) ^ (d + 1))⁻¹
  let g : ↥s → ℤ[X] → Fin 2 → ℝ := fun p P j ↦
    if j = 0 then 1 else (if primDivEvent d p.1 P then -1 else 0)
  have hgen := tendsto_primeSieve_gen (d := d) (M := M) (κ := Fin 2)
    (fun p P ↦ ¬ primDivEvent d p P) aLead bCoeff sgn fLim g
    (fun p j ↦ by fin_cases j <;> simp [aLead, (hs p.1 p.2).pos])
    (fun p _ j ↦ by fin_cases j <;> simp [bCoeff, (hs p.1 p.2).pos])
    (fun σ p q hpq ↦ by
      have he : ∀ r : ↥s, aLead r (σ r) = r.1 ^ (if σ r = 0 then 0 else 1) := fun r ↦ by
        generalize hj : σ r = j; fin_cases j <;> simp [aLead]
      rw [he p, he q]
      exact coprime_prime_pow_sub hs
        (fun r ↦ if σ r = 0 then 0 else 1) (fun r ↦ if σ r = 0 then 0 else 1) p q hpq)
    (fun σ i p q hpq ↦ by
      have he : ∀ r : ↥s, bCoeff r i (σ r) = r.1 ^ (if σ r = 0 then 0 else 1) := fun r ↦ by
        generalize hj : σ r = j; fin_cases j <;> simp [bCoeff]
      rw [he p, he q]
      exact coprime_prime_pow_sub hs
        (fun r ↦ if σ r = 0 then 0 else 1) (fun r ↦ if σ r = 0 then 0 else 1) p q hpq)
    (fun P ↦ by
      by_cases hall : ∀ p ∈ s, ¬ primDivEvent d p P
      · rw [ite_true' hall, Nat.cast_one]
        symm
        refine Finset.prod_eq_one fun p _ ↦ ?_
        rw [Fin.sum_univ_two]
        simp [g, hall p.1 p.2]
      · rw [ite_false' hall, Nat.cast_zero]
        rw [not_forall] at hall
        obtain ⟨p, hp⟩ := hall
        rw [not_imp, not_not] at hp
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨p, hp.1⟩ : ↥s)) ?_
        rw [Fin.sum_univ_two]
        simp [g, hp.2])
    (fun P σ ↦ by
      by_cases hcond : ∀ p : ↥s, (aLead p (σ p) : ℤ) ∣ P.coeff d ∧
          ∀ i : Fin d, (bCoeff p i (σ p) : ℤ) ∣ P.coeff i.val
      · rw [ite_true' hcond, mul_one]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rcases Fin.exists_fin_two.mp ⟨σ p, rfl⟩ with hj | hj
        · simp [g, sgn, hj]
        · have hpe : primDivEvent d p.1 P := by
            simpa [primDivEvent, aLead, bCoeff, hj] using hcond p
          simp [g, sgn, hj, hpe]
      · rw [ite_false' hcond, mul_zero]
        rw [not_forall] at hcond
        obtain ⟨p, hpno⟩ := hcond
        refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
        rcases Fin.exists_fin_two.mp ⟨σ p, rfl⟩ with hj | hj
        · simp [aLead, bCoeff, hj] at hpno
        · have hne : ¬ primDivEvent d p.1 P := by
            simpa [primDivEvent, aLead, bCoeff, hj] using hpno
          simp [g, hj, hne])
    (fun p j ↦ by
      fin_cases j
      · simp [sgn, aLead, bCoeff, fLim]
      · simp [sgn, aLead, bCoeff, fLim, Finset.prod_const, ← pow_succ'])
  have hRHS : ((2 : ℝ) ^ d * ∏ p : ↥s, ∑ j : Fin 2, fLim p j) =
      (2 : ℝ) ^ d * ∏ p ∈ s, (1 - ((p : ℝ) ^ (d + 1))⁻¹) := by
    congr 1
    have h1 : ∏ p : ↥s, ∑ j : Fin 2, fLim p j =
        ∏ p : ↥s, (1 - ((p.1 : ℝ) ^ (d + 1))⁻¹) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Fin.sum_univ_two]; simp [fLim, sub_eq_add_neg]
    rw [h1, Finset.prod_coe_sort s (fun p ↦ 1 - ((p : ℝ) ^ (d + 1))⁻¹)]
  rw [hRHS] at hgen
  have hfilt : ∀ H : ℕ, (intPolyOfDegHeight d H).filter (fun P ↦ ∀ p ∈ s, ¬ primDivEvent d p P) =
      @Finset.filter _ (fun P : ℤ[X] ↦
          ∀ p ∈ Nat.primesBelow M, ¬ ((p : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (p : ℤ) ∣ P.coeff i.val))
        (Classical.decPred _) (intPolyOfDegHeight d H) := by
    intro H; ext P; simp [s, primDivEvent]
  refine hgen.congr fun H ↦ ?_
  rw [hfilt H]

/-- Exact inclusion-exclusion limit for integer polynomials of degree `d ≥ 2` and height at most
`H` satisfying neither `primDivEvent d p` nor `arnoDivEvent d p` for primes `p < M`. -/
theorem tendsto_arnoSieve_div_pow {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    Filter.Tendsto
      (fun H : ℕ ↦
        ((((@Finset.filter _ (fun P : ℤ[X] ↦
            ∀ p ∈ Nat.primesBelow M,
              ¬ ((p : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (p : ℤ) ∣ P.coeff i.val) ∧
              ¬ ((p : ℤ) ^ 2 ∣ P.coeff d ∧ (p : ℤ) ∣ P.coeff (d - 1)))
          (Classical.decPred _) (intPolyOfDegHeight d H)).card : ℝ)) / (H : ℝ) ^ (d + 1)))
      Filter.atTop
      (nhds ((2 : ℝ) ^ d * ∏ p ∈ Nat.primesBelow M, arnoFullEulerFactor d p)) := by
  classical
  let s := Nat.primesBelow M
  have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesBelow hp
  let aLead : ↥s → Fin 4 → ℕ := fun p j ↦
    match j with | 0 => 1 | 1 => p.1 | 2 => p.1 ^ 2 | 3 => p.1 ^ 2
  let bCoeff : ↥s → Fin d → Fin 4 → ℕ := fun p i j ↦
    match j with | 0 => 1 | 1 => p.1 | 2 => if i.val = d - 1 then p.1 else 1 | 3 => p.1
  let sgn : Fin 4 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1
  let fLim : ↥s → Fin 4 → ℝ := fun p j ↦
    match j with
    | 0 => 1
    | 1 => -((p.1 : ℝ) ^ (d + 1))⁻¹
    | 2 => -((p.1 : ℝ) ^ 3)⁻¹
    | 3 => ((p.1 : ℝ) ^ (d + 2))⁻¹
  let g : ↥s → ℤ[X] → Fin 4 → ℝ := fun p P j ↦
    match j with
    | 0 => 1
    | 1 => if primDivEvent d p.1 P then -1 else 0
    | 2 => if arnoDivEvent d p.1 P then -1 else 0
    | 3 => if primDivEvent d p.1 P ∧ arnoDivEvent d p.1 P then 1 else 0
  have hev_iff : ∀ (p : ↥s) (j : Fin 4) (P : ℤ[X]),
      ((aLead p j : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (bCoeff p i j : ℤ) ∣ P.coeff i.val) ↔
        match j with
        | 0 => True
        | 1 => primDivEvent d p.1 P
        | 2 => arnoDivEvent d p.1 P
        | 3 => primDivEvent d p.1 P ∧ arnoDivEvent d p.1 P := by
    intro p j P
    fin_cases j
    · simp [aLead, bCoeff]
    · simp [aLead, bCoeff, primDivEvent]
    · simp only [aLead, bCoeff, arnoDivEvent, Nat.cast_pow]
      refine and_congr Iff.rfl ?_
      constructor
      · intro hall; simpa using hall ⟨d - 1, by omega⟩
      · intro hp1 i; split_ifs with hi <;> simp [hi, hp1]
    · simp only [aLead, bCoeff, primDivEvent, arnoDivEvent, Nat.cast_pow]
      constructor
      · rintro ⟨hp2d, hpi⟩
        exact ⟨⟨dvd_trans (dvd_pow_self (p.1 : ℤ) two_ne_zero) hp2d, hpi⟩,
          ⟨hp2d, hpi ⟨d - 1, by omega⟩⟩⟩
      · rintro ⟨⟨_, hpi⟩, ⟨hp2d, _⟩⟩
        exact ⟨hp2d, hpi⟩
  have hgen := tendsto_primeSieve_gen (d := d) (M := M) (κ := Fin 4)
    (fun p P ↦ ¬ primDivEvent d p P ∧ ¬ arnoDivEvent d p P) aLead bCoeff sgn fLim g
    (fun p j ↦ by fin_cases j <;> simp [aLead, (hs p.1 p.2).pos])
    (fun p i j ↦ by
      fin_cases j
      · simp [bCoeff]
      · simp [bCoeff, (hs p.1 p.2).pos]
      · dsimp only [bCoeff]; split_ifs <;> simp [(hs p.1 p.2).pos]
      · simp [bCoeff, (hs p.1 p.2).pos])
    (fun σ p q hpq ↦ by
      have he : ∀ r : ↥s, aLead r (σ r) =
          r.1 ^ (match σ r with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2) := fun r ↦ by
        generalize hj : σ r = j; fin_cases j <;> simp [aLead]
      rw [he p, he q]
      exact coprime_prime_pow_sub hs
        (fun r ↦ match σ r with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2)
        (fun r ↦ match σ r with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2) p q hpq)
    (fun σ i p q hpq ↦ by
      have he : ∀ r : ↥s, bCoeff r i (σ r) =
          r.1 ^ (match σ r with
            | 0 => 0 | 1 => 1 | 2 => (if i.val = d - 1 then 1 else 0) | 3 => 1) := fun r ↦ by
        generalize hj : σ r = j; fin_cases j <;> simp [bCoeff]
      rw [he p, he q]
      exact coprime_prime_pow_sub hs
        (fun r ↦ match σ r with
          | 0 => 0 | 1 => 1 | 2 => (if i.val = d - 1 then 1 else 0) | 3 => 1)
        (fun r ↦ match σ r with
          | 0 => 0 | 1 => 1 | 2 => (if i.val = d - 1 then 1 else 0) | 3 => 1) p q hpq)
    (fun P ↦ by
      by_cases hall : ∀ p ∈ s, ¬ primDivEvent d p P ∧ ¬ arnoDivEvent d p P
      · rw [ite_true' hall, Nat.cast_one]
        symm
        refine Finset.prod_eq_one fun p _ ↦ ?_
        rw [Fin.sum_univ_four]
        obtain ⟨h1, h2⟩ := hall p.1 p.2
        simp [g, h1, h2]
      · rw [ite_false' hall, Nat.cast_zero]
        rw [not_forall] at hall
        obtain ⟨p, hp⟩ := hall
        rw [not_imp, not_and_or, not_not, not_not] at hp
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨p, hp.1⟩ : ↥s)) ?_
        rw [Fin.sum_univ_four]
        by_cases h1 : primDivEvent d p P <;> by_cases h2 : arnoDivEvent d p P
        · simp [g, h1, h2]
        · simp [g, h1, h2]
        · simp [g, h1, h2]
        · exact False.elim (hp.2.elim h1 h2))
    (fun P σ ↦ by
      by_cases hcond : ∀ p : ↥s, (aLead p (σ p) : ℤ) ∣ P.coeff d ∧
          ∀ i : Fin d, (bCoeff p i (σ p) : ℤ) ∣ P.coeff i.val
      · rw [ite_true' hcond, mul_one]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hp := (hev_iff p (σ p) P).mp (hcond p)
        rcases hσ : σ p with ⟨_ | _ | _ | _ | _, isLt⟩
        · simp [g, sgn]
        · rw [hσ] at hp; simp [g, sgn, hp]
        · rw [hσ] at hp; simp [g, sgn, hp]
        · rw [hσ] at hp; simp [g, sgn, hp]
        · omega
      · rw [ite_false' hcond, mul_zero]
        rw [not_forall] at hcond
        obtain ⟨p, hpno⟩ := hcond
        rw [hev_iff] at hpno
        refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
        rcases hσ : σ p with ⟨_ | _ | _ | _ | _, isLt⟩
        · rw [hσ] at hpno; simp at hpno
        · rw [hσ] at hpno; simp [g, hpno]
        · rw [hσ] at hpno; simp [g, hpno]
        · rw [hσ] at hpno; simp [g, hpno]
        · omega)
    (fun p j ↦ by
      fin_cases j
      · simp [sgn, aLead, bCoeff, fLim]
      · simp [sgn, aLead, bCoeff, fLim, Finset.prod_const, ← pow_succ']
      · simp only [sgn, aLead, bCoeff, fLim, Nat.cast_pow, Nat.cast_ite, Nat.cast_one]
        have hbi : ∏ i : Fin d, (if i.val = d - 1 then (p.1 : ℝ) else 1) = (p.1 : ℝ) := by
          have hsub : (fun i : Fin d ↦ if i.val = d - 1 then (p.1 : ℝ) else 1) =
              fun i : Fin d ↦ if i = ⟨d - 1, by omega⟩ then (p.1 : ℝ) else 1 := by
            ext i; simp [Fin.ext_iff]
          rw [hsub, Finset.prod_ite_eq']; simp
        rw [hbi]; ring
      · simp [sgn, aLead, bCoeff, fLim, Finset.prod_const, pow_add]; ring)
  have hRHS : ((2 : ℝ) ^ d * ∏ p : ↥s, ∑ j : Fin 4, fLim p j) =
      (2 : ℝ) ^ d * ∏ p ∈ s, arnoFullEulerFactor d p := by
    congr 1
    have h1 : ∏ p : ↥s, ∑ j : Fin 4, fLim p j = ∏ p : ↥s, arnoFullEulerFactor d p.1 := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Fin.sum_univ_four, arnoFullEulerFactor_def]; simp [fLim]; ring
    rw [h1, Finset.prod_coe_sort s (fun p ↦ arnoFullEulerFactor d p)]
  rw [hRHS] at hgen
  have hfilt : ∀ H : ℕ,
      (intPolyOfDegHeight d H).filter
        (fun P ↦ ∀ p ∈ s, ¬ primDivEvent d p P ∧ ¬ arnoDivEvent d p P) =
      @Finset.filter _ (fun P : ℤ[X] ↦
          ∀ p ∈ Nat.primesBelow M,
            ¬ ((p : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (p : ℤ) ∣ P.coeff i.val) ∧
            ¬ ((p : ℤ) ^ 2 ∣ P.coeff d ∧ (p : ℤ) ∣ P.coeff (d - 1)))
        (Classical.decPred _) (intPolyOfDegHeight d H) := by
    intro H; ext P; simp [s, primDivEvent, arnoDivEvent]
  refine hgen.congr fun H ↦ ?_
  rw [hfilt H]

private lemma card_filter_primDivEvent_le {d H p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    ((((@Finset.filter _ (primDivEvent d p) (Classical.decPred _)
        (intPolyOfDegHeight d H)).card : ℝ)) ≤
      (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * ((p : ℝ) ^ 3)⁻¹) := by
  classical
  have hp_pos : 0 < p := hp.pos
  have hfilt : @Finset.filter _ (primDivEvent d p) (Classical.decPred _)
        (intPolyOfDegHeight d H) =
      (intPolyOfDegHeight d H).filter
        (fun P ↦ (p : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (p : ℤ) ∣ P.coeff i.val) := by
    ext P; simp [primDivEvent]
  have hcard : (@Finset.filter _ (primDivEvent d p) (Classical.decPred _)
      (intPolyOfDegHeight d H)).card = (H / p) * (2 * (H / p) + 1) ^ d := by
    rw [hfilt, card_filter_dvd_intPolyOfDegHeight hp_pos (fun _ : Fin d ↦ hp_pos),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard]; push_cast
  by_cases hpH : H < p
  · simp only [Nat.div_eq_of_lt hpH, Nat.cast_zero, zero_mul]; positivity
  · have h1R : (1 : ℝ) ≤ ((H / p : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos (not_lt.mp hpH) hp_pos
    have h2 : (2 * ((H / p : ℕ) : ℝ) + 1) ≤ 3 * ((H / p : ℕ) : ℝ) := by linarith
    have hdiv_le : ((H / p : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp_pos)]; exact_mod_cast Nat.div_mul_le_self H p
    have hpow : ((p : ℝ) ^ (d + 1))⁻¹ ≤ ((p : ℝ) ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega))
    calc ((H / p : ℕ) : ℝ) * (2 * ((H / p : ℕ) : ℝ) + 1) ^ d
        ≤ ((H / p : ℕ) : ℝ) * (3 * ((H / p : ℕ) : ℝ)) ^ d := by gcongr
      _ = (3 : ℝ) ^ d * ((H / p : ℕ) : ℝ) ^ (d + 1) := by rw [mul_pow, pow_succ']; ring
      _ ≤ (3 : ℝ) ^ d * ((H : ℝ) / (p : ℝ)) ^ (d + 1) := by gcongr
      _ = (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * ((p : ℝ) ^ (d + 1))⁻¹ := by
          rw [div_pow, div_eq_mul_inv]; ring
      _ ≤ (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * ((p : ℝ) ^ 3)⁻¹ := by gcongr

private lemma card_filter_arnoDivEvent_le {d H p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    ((((@Finset.filter _ (arnoDivEvent d p) (Classical.decPred _)
        (intPolyOfDegHeight d H)).card : ℝ)) ≤
      (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * ((p : ℝ) ^ 3)⁻¹) := by
  classical
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp_pos
  let b : Fin d → ℕ := fun i ↦ if i.val = d - 1 then p else 1
  have hb_pos : ∀ i : Fin d, 0 < b i := fun i ↦ by dsimp only [b]; split_ifs <;> omega
  have hfilter_eq : @Finset.filter _ (arnoDivEvent d p) (Classical.decPred _)
        (intPolyOfDegHeight d H) =
      (intPolyOfDegHeight d H).filter
        (fun P ↦ ((p ^ 2 : ℕ) : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (b i : ℤ) ∣ P.coeff i.val) := by
    ext P
    simp only [Finset.mem_filter, arnoDivEvent, Nat.cast_pow]
    refine and_congr_right fun _ ↦ and_congr Iff.rfl ?_
    constructor
    · intro hp1 i; dsimp only [b]; split_ifs with hi <;> simp [hi, hp1]
    · intro hall; simpa [b] using hall ⟨d - 1, by omega⟩
  have hcard : (@Finset.filter _ (arnoDivEvent d p) (Classical.decPred _)
      (intPolyOfDegHeight d H)).card =
      (H / p ^ 2) * ((2 * (H / p) + 1) * (2 * H + 1) ^ (d - 1)) := by
    rw [hfilter_eq, card_filter_dvd_intPolyOfDegHeight hp2_pos hb_pos]
    congr 1
    let i0 : Fin d := ⟨d - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ 2 * (H / b i) + 1)
      (Finset.mem_univ i0)]
    have hi0 : 2 * (H / b i0) + 1 = 2 * (H / p) + 1 := by simp [b, i0]
    rw [hi0]
    congr 1
    have hrest : ∀ i ∈ Finset.univ.erase i0, 2 * (H / b i) + 1 = 2 * H + 1 := by
      intro i hi
      have hval : i.val ≠ d - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [b, hval]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  rw [hcard]; push_cast
  by_cases hp2H : H < p ^ 2
  · simp only [Nat.div_eq_of_lt hp2H, Nat.cast_zero, zero_mul]; positivity
  · have hH_ge : p ^ 2 ≤ H := not_lt.mp hp2H
    have hp_le_H : p ≤ H := le_trans (Nat.le_self_pow two_ne_zero p) hH_ge
    have h1R : (1 : ℝ) ≤ ((H / p : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hp_le_H hp_pos
    have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_trans hp_pos hp_le_H
    have h2 : (2 * ((H / p : ℕ) : ℝ) + 1) ≤ 3 * ((H / p : ℕ) : ℝ) := by linarith
    have h3 : (2 * (H : ℝ) + 1) ≤ 3 * (H : ℝ) := by linarith
    have hdiv_p2 : ((H / p ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self H (p ^ 2)
    have hdiv_p : ((H / p : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp_pos)]; exact_mod_cast Nat.div_mul_le_self H p
    have hpow_H : (H : ℝ) ^ 2 * (H : ℝ) ^ (d - 1) = (H : ℝ) ^ (d + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow_3 : (3 : ℝ) * (3 : ℝ) ^ (d - 1) = (3 : ℝ) ^ d := by
      rw [← pow_succ']; congr 1; omega
    calc ((H / p ^ 2 : ℕ) : ℝ) * ((2 * ((H / p : ℕ) : ℝ) + 1) * (2 * (H : ℝ) + 1) ^ (d - 1))
        ≤ ((H / p ^ 2 : ℕ) : ℝ) * ((3 * ((H / p : ℕ) : ℝ)) * (3 * (H : ℝ)) ^ (d - 1)) := by
          gcongr
      _ ≤ ((H : ℝ) / (p : ℝ) ^ 2) * ((3 * ((H : ℝ) / (p : ℝ))) * (3 * (H : ℝ)) ^ (d - 1)) := by
          gcongr
      _ = (3 * (3 : ℝ) ^ (d - 1)) * ((H : ℝ) ^ 2 * (H : ℝ) ^ (d - 1)) * ((p : ℝ) ^ 3)⁻¹ := by
          rw [mul_pow]; ring
      _ = (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * ((p : ℝ) ^ 3)⁻¹ := by rw [hpow_H, hpow_3]

private lemma tendsto_of_uniform_sieve_approx {a : ℕ → ℝ} {sieve : ℕ → ℕ → ℝ}
    {L : ℕ → ℝ} {L_inf C : ℝ} (hC : 0 ≤ C)
    (happrox : ∀ M : ℕ, 1 ≤ M → ∀ H : ℕ, 1 ≤ H → |a H - sieve M H| ≤ C / (M : ℝ))
    (hsieve : ∀ M : ℕ, Filter.Tendsto (sieve M) Filter.atTop (nhds (L M)))
    (hL : Filter.Tendsto L Filter.atTop (nhds L_inf)) :
    Filter.Tendsto a Filter.atTop (nhds L_inf) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hL (ε / 3) hε3
  have hCM : Filter.Tendsto (fun M : ℕ ↦ C / (M : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using h0.const_mul C
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hCM (ε / 3) hε3
  let M := max 1 (max M₁ M₂)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_L : |L M - L_inf| < ε / 3 := by
    simpa [Real.dist_eq] using hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
  have hM_C : C / (M : ℝ) < ε / 3 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC (Nat.cast_nonneg M))] at h
  obtain ⟨H₁, hH₁⟩ := Metric.tendsto_atTop.mp (hsieve M) (ε / 3) hε3
  refine ⟨max 1 H₁, fun H hH ↦ ?_⟩
  have hH_s : |sieve M H - L M| < ε / 3 := by
    simpa [Real.dist_eq] using hH₁ H (le_trans (le_max_right _ _) hH)
  have hH_a : |a H - sieve M H| ≤ C / (M : ℝ) := happrox M hM1 H (le_trans (le_max_left _ _) hH)
  rw [Real.dist_eq]
  calc |a H - L_inf|
      = |(a H - sieve M H + (sieve M H - L M)) + (L M - L_inf)| := by ring_nf
    _ ≤ |a H - sieve M H + (sieve M H - L M)| + |L M - L_inf| := abs_add_le _ _
    _ ≤ |a H - sieve M H| + |sieve M H - L M| + |L M - L_inf| := by gcongr; exact abs_add_le _ _
    _ < ε := by linarith

private lemma abs_sub_sieve_le_of_tail_bound {d H M : ℕ} (hH : 1 ≤ H)
    {A S : Finset ℤ[X]} (hsub : A ⊆ S) {C : ℝ}
    (htail : ((S \ A).card : ℝ) ≤ C * (H : ℝ) ^ (d + 1) * (1 / (M : ℝ))) :
    |(A.card : ℝ) / (H : ℝ) ^ (d + 1) - (S.card : ℝ) / (H : ℝ) ^ (d + 1)| ≤ C / (M : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hsdiff_eq : (S.card : ℝ) - (A.card : ℝ) = ((S \ A).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hnonpos : (A.card : ℝ) / (H : ℝ) ^ (d + 1) - (S.card : ℝ) / (H : ℝ) ^ (d + 1) ≤ 0 := by
    rw [sub_nonpos]; gcongr
  rw [abs_of_nonpos hnonpos, neg_sub, ← sub_div, hsdiff_eq, div_le_iff₀ (by positivity)]
  calc ((S \ A).card : ℝ) ≤ C * (H : ℝ) ^ (d + 1) * (1 / (M : ℝ)) := htail
    _ = C / (M : ℝ) * (H : ℝ) ^ (d + 1) := by ring

/-- Asymptotic count of primitive integer polynomials of degree `d ≥ 2` and height at most `H`. -/
theorem tendsto_primPolyOfDegHeight_div_pow {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦ ((primPolyOfDegHeight d H).card : ℝ) / (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹)) := by
  classical
  let sieveSet (M H : ℕ) : Finset ℤ[X] :=
    (intPolyOfDegHeight d H).filter (fun P ↦ ∀ p ∈ Nat.primesBelow M, ¬ primDivEvent d p P)
  have happrox : ∀ M : ℕ, 1 ≤ M → ∀ H : ℕ, 1 ≤ H →
      |((primPolyOfDegHeight d H).card : ℝ) / (H : ℝ) ^ (d + 1) -
          ((sieveSet M H).card : ℝ) / (H : ℝ) ^ (d + 1)| ≤
        (3 : ℝ) ^ d / (M : ℝ) := by
    intro M hM H hH
    have hsub : primPolyOfDegHeight d H ⊆ sieveSet M H := by
      intro P hP
      rw [mem_primPolyOfDegHeight_iff_forall_prime] at hP
      exact Finset.mem_filter.mpr ⟨hP.1, fun p hp ↦ hP.2 p (Nat.prime_of_mem_primesBelow hp)⟩
    have hdiff_sub : sieveSet M H \ primPolyOfDegHeight d H ⊆
        (Nat.primesBelow (H + 1) \ Nat.primesBelow M).biUnion
          (fun p ↦ (intPolyOfDegHeight d H).filter (primDivEvent d p)) := by
      intro P hP
      rw [Finset.mem_sdiff, Finset.mem_filter, mem_primPolyOfDegHeight_iff_forall_prime] at hP
      have hPmem := hP.1.1
      have hnot : ¬ ∀ p : ℕ, p.Prime → ¬ primDivEvent d p P := fun h ↦ hP.2 ⟨hPmem, h⟩
      push Not at hnot
      obtain ⟨p, hp, hpe⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_sdiff.mpr ⟨primDivEvent_mem_primesBelow hPmem hp hpe,
          fun hpM ↦ hP.1.2 p hpM hpe⟩,
        Finset.mem_filter.mpr ⟨hPmem, hpe⟩⟩
    refine abs_sub_sieve_le_of_tail_bound hH hsub ?_
    have h1R : ((sieveSet M H \ primPolyOfDegHeight d H).card : ℝ) ≤
        ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M,
          (((intPolyOfDegHeight d H).filter (primDivEvent d p)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hdiff_sub) Finset.card_biUnion_le
    calc ((sieveSet M H \ primPolyOfDegHeight d H).card : ℝ)
        ≤ ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M,
            (((intPolyOfDegHeight d H).filter (primDivEvent d p)).card : ℝ) := h1R
      _ ≤ ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M,
            (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * ((p : ℝ) ^ 3)⁻¹ :=
          Finset.sum_le_sum fun p hp ↦
            card_filter_primDivEvent_le hd (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp))
      _ = (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) *
            ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * (1 / (M : ℝ)) := by
          gcongr; exact sum_primesBelow_sdiff_inv_cube_le hM
  have hsieve_eq : ∀ M H, sieveSet M H =
      @Finset.filter _ (fun P : ℤ[X] ↦
          ∀ p ∈ Nat.primesBelow M, ¬ ((p : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (p : ℤ) ∣ P.coeff i.val))
        (Classical.decPred _) (intPolyOfDegHeight d H) := by
    intro M H; ext P; simp [sieveSet, primDivEvent]
  simp_rw [hsieve_eq] at happrox ⊢
  refine tendsto_of_uniform_sieve_approx (C := (3 : ℝ) ^ d) (by positivity) happrox
    (fun M ↦ tendsto_primSieve_div_pow d M) ?_
  exact (tendsto_primPartialEulerProd (k := d + 1) (by omega)).const_mul ((2 : ℝ) ^ d)

/-- Asymptotic count of primitive integer polynomials of degree `d ≥ 2` and height at most `H`
satisfying `Height.arnoPolyCond`. -/
theorem tendsto_arnoPrimPolyOfDegHeight_div_pow {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦ ((arnoPrimPolyOfDegHeight d H).card : ℝ) / (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ * arnoRelEulerProd d)) := by
  classical
  let sieveSet (M H : ℕ) : Finset ℤ[X] :=
    (intPolyOfDegHeight d H).filter
      (fun P ↦ ∀ p ∈ Nat.primesBelow M, ¬ primDivEvent d p P ∧ ¬ arnoDivEvent d p P)
  have happrox : ∀ M : ℕ, 1 ≤ M → ∀ H : ℕ, 1 ≤ H →
      |((arnoPrimPolyOfDegHeight d H).card : ℝ) / (H : ℝ) ^ (d + 1) -
          ((sieveSet M H).card : ℝ) / (H : ℝ) ^ (d + 1)| ≤
        (2 * (3 : ℝ) ^ d) / (M : ℝ) := by
    intro M hM H hH
    have hsub : arnoPrimPolyOfDegHeight d H ⊆ sieveSet M H := by
      intro P hP
      rw [mem_arnoPrimPolyOfDegHeight_iff_forall_prime] at hP
      exact Finset.mem_filter.mpr ⟨hP.1, fun p hp ↦ hP.2 p (Nat.prime_of_mem_primesBelow hp)⟩
    have hdiff_sub : sieveSet M H \ arnoPrimPolyOfDegHeight d H ⊆
        (Nat.primesBelow (H + 1) \ Nat.primesBelow M).biUnion (fun p ↦
          (intPolyOfDegHeight d H).filter (primDivEvent d p) ∪
            (intPolyOfDegHeight d H).filter (arnoDivEvent d p)) := by
      intro P hP
      rw [Finset.mem_sdiff, Finset.mem_filter, mem_arnoPrimPolyOfDegHeight_iff_forall_prime] at hP
      have hPmem := hP.1.1
      have hnot : ¬ ∀ p : ℕ, p.Prime → ¬ primDivEvent d p P ∧ ¬ arnoDivEvent d p P :=
        fun h ↦ hP.2 ⟨hPmem, h⟩
      push Not at hnot
      obtain ⟨p, hp, hpe⟩ := hnot
      by_cases h1 : primDivEvent d p P
      · exact Finset.mem_biUnion.mpr ⟨p,
          Finset.mem_sdiff.mpr ⟨primDivEvent_mem_primesBelow hPmem hp h1,
            fun hpM ↦ (hP.1.2 p hpM).1 h1⟩,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hPmem, h1⟩)⟩
      · have h2 : arnoDivEvent d p P := hpe h1
        exact Finset.mem_biUnion.mpr ⟨p,
          Finset.mem_sdiff.mpr ⟨arnoDivEvent_mem_primesBelow hPmem hp h2,
            fun hpM ↦ (hP.1.2 p hpM).2 h2⟩,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hPmem, h2⟩)⟩
    refine abs_sub_sieve_le_of_tail_bound hH hsub ?_
    have h1 : (sieveSet M H \ arnoPrimPolyOfDegHeight d H).card ≤
        ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M,
          (((intPolyOfDegHeight d H).filter (primDivEvent d p)).card +
            ((intPolyOfDegHeight d H).filter (arnoDivEvent d p)).card) :=
      le_trans (Finset.card_le_card hdiff_sub)
        (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _))
    have h1R : ((sieveSet M H \ arnoPrimPolyOfDegHeight d H).card : ℝ) ≤
        ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M,
          ((((intPolyOfDegHeight d H).filter (primDivEvent d p)).card : ℝ) +
            (((intPolyOfDegHeight d H).filter (arnoDivEvent d p)).card : ℝ)) := by
      exact_mod_cast h1
    calc ((sieveSet M H \ arnoPrimPolyOfDegHeight d H).card : ℝ)
        ≤ ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M,
            ((((intPolyOfDegHeight d H).filter (primDivEvent d p)).card : ℝ) +
              (((intPolyOfDegHeight d H).filter (arnoDivEvent d p)).card : ℝ)) := h1R
      _ ≤ ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M,
            ((3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * ((p : ℝ) ^ 3)⁻¹ +
              (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * ((p : ℝ) ^ 3)⁻¹) :=
          Finset.sum_le_sum fun p hp ↦ add_le_add
            (card_filter_primDivEvent_le hd
              (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp)))
            (card_filter_arnoDivEvent_le hd
              (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp)))
      _ = 2 * (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) *
            ∑ p ∈ Nat.primesBelow (H + 1) \ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
      _ ≤ 2 * (3 : ℝ) ^ d * (H : ℝ) ^ (d + 1) * (1 / (M : ℝ)) := by
          gcongr; exact sum_primesBelow_sdiff_inv_cube_le hM
  have hsieve_eq : ∀ M H, sieveSet M H =
      @Finset.filter _ (fun P : ℤ[X] ↦
          ∀ p ∈ Nat.primesBelow M,
            ¬ ((p : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (p : ℤ) ∣ P.coeff i.val) ∧
            ¬ ((p : ℤ) ^ 2 ∣ P.coeff d ∧ (p : ℤ) ∣ P.coeff (d - 1)))
        (Classical.decPred _) (intPolyOfDegHeight d H) := by
    intro M H; ext P; simp [sieveSet, primDivEvent, arnoDivEvent]
  simp_rw [hsieve_eq] at happrox ⊢
  refine tendsto_of_uniform_sieve_approx (C := 2 * (3 : ℝ) ^ d) (by positivity) happrox
    (fun M ↦ tendsto_arnoSieve_div_pow hd M) ?_
  have hprod_lim :=
    ((tendsto_primPartialEulerProd (k := d + 1) (by omega)).const_mul ((2 : ℝ) ^ d)).mul
      (tendsto_arnoPartialEulerProd hd)
  refine hprod_lim.congr fun M ↦ ?_
  rw [arnoPartialEulerProd_def, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact (arnoFullEulerFactor_eq_mul hd (Nat.prime_of_mem_primesBelow hp)).symm

end PrimeSieve

section DegreeDensity

/-- Asymptotic count of algebraic numbers in `AlgebraicClosure ℚ` of fixed degree `d ≥ 2` and
naive height at most `H`. -/
theorem tendsto_algSetOfDegHeight_ncard_div_pow {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦
        (({γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = d ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}.ncard : ℝ)) /
          (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((d : ℝ) * (2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹)) := by
  have hirred : Filter.Tendsto
      (fun H : ℕ ↦ ((irredPolyOfDegHeight d H).card : ℝ) / (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹)) := by
    have hdiff :=
      (tendsto_primPolyOfDegHeight_div_pow hd).sub (tendsto_reduciblePoly_div_pow_zero hd)
    simp only [sub_zero] at hdiff
    refine hdiff.congr fun H ↦ ?_
    have hsub := irredPolyOfDegHeight_subset_primPolyOfDegHeight (by omega : 1 ≤ d) H
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub hle]
    ring
  have hmul := hirred.const_mul (d : ℝ)
  rw [show (d : ℝ) * ((2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹) =
      (d : ℝ) * (2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ by ring] at hmul
  refine hmul.congr fun H ↦ ?_
  rw [ncard_algSetOfDegHeight_eq (by omega : 1 ≤ d) H]
  push_cast
  ring

/-- Asymptotic count of algebraic numbers in `AlgebraicClosure ℚ` of fixed degree `d ≥ 2` and
naive height at most `H` whose denominator equals the leading coefficient of their primitive
minimal polynomial. -/
theorem tendsto_arnoSetOfDegHeight_ncard_div_pow {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦
        (({γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = d ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
            (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs =
              Algebra.natDenominator γ}.ncard : ℝ)) /
          (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((d : ℝ) * (2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ *
        arnoRelEulerProd d)) := by
  have hirred : Filter.Tendsto
      (fun H : ℕ ↦ ((arnoIrredPolyOfDegHeight d H).card : ℝ) / (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ * arnoRelEulerProd d)) := by
    have hdiff :=
      (tendsto_arnoPrimPolyOfDegHeight_div_pow hd).sub (tendsto_arnoReduciblePoly_div_pow_zero hd)
    simp only [sub_zero] at hdiff
    refine hdiff.congr fun H ↦ ?_
    have hsub := arnoIrredPolyOfDegHeight_subset_arnoPrimPolyOfDegHeight (by omega : 1 ≤ d) H
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub hle]
    ring
  have hmul := hirred.const_mul (d : ℝ)
  rw [show (d : ℝ) * ((2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ * arnoRelEulerProd d) =
      (d : ℝ) * (2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ *
        arnoRelEulerProd d by ring] at hmul
  refine hmul.congr fun H ↦ ?_
  rw [ncard_arnoSetOfDegHeight_eq (by omega : 1 ≤ d) H]
  push_cast
  ring

/-- Relative asymptotic density `arnoRelEulerProd d` for algebraic numbers of fixed degree
`d ≥ 2`. -/
theorem tendsto_arnoSetOfDegHeight_ratio {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦
        (({γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = d ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
            (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs =
              Algebra.natDenominator γ}.ncard : ℝ)) /
        (({γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = d ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}.ncard : ℝ)))
      Filter.atTop
      (nhds (arnoRelEulerProd d)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hzeta_pos : 0 < (riemannZeta ((d + 1 : ℕ) : ℂ)).re := by
    have h1 : (1 : ℝ) < ((d + 1 : ℕ) : ℝ) := by
      have : (3 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ d + 1)
      linarith
    simpa using riemannZeta_re_pos_of_one_lt h1
  have hden_ne : (d : ℝ) * (2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ ≠ 0 := by
    positivity
  have hdiv :=
    (tendsto_arnoSetOfDegHeight_ncard_div_pow hd).div
      (tendsto_algSetOfDegHeight_ncard_div_pow hd) hden_ne
  rw [mul_div_cancel_left₀ _ hden_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with H hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hHpow : (H : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) hH_pos.ne'
  dsimp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hHpow]

end DegreeDensity

section CumulativeDensity

private lemma algSetOfDegHeight_zero_eq_empty (H : ℕ) :
    {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = 0 ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)} = ∅ := by
  ext γ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  have hpos := minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) γ).isIntegral
  omega

private lemma arnoSetOfDegHeight_zero_eq_empty (H : ℕ) :
    {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = 0 ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
        (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs = Algebra.natDenominator γ} = ∅ := by
  ext γ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  have hpos := minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) γ).isIntegral
  omega

private lemma algSetOfDegHeight_finite (k H : ℕ) :
    {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}.Finite := by
  classical
  let rootFin (P : ℤ[X]) : Finset (AlgebraicClosure ℚ) :=
    (P.map (Int.castRingHom (AlgebraicClosure ℚ))).roots.toFinset
  have hsub : {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)} ⊆
      (((intPolyOfDegHeight k H).biUnion rootFin : Finset (AlgebraicClosure ℚ)) :
        Set (AlgebraicClosure ℚ)) := by
    intro γ ⟨hdeg, hht⟩
    have hmem : TauCeti.primitiveMinpoly γ ∈ intPolyOfDegHeight k H := by
      rw [mem_intPolyOfDegHeight_iff_supNorm]
      refine ⟨?_, TauCeti.leadingCoeff_primitiveMinpoly_pos γ, ?_⟩
      · rw [TauCeti.natDegree_primitiveMinpoly, hdeg]
      · rwa [← TauCeti.naiveHeight_def]
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨TauCeti.primitiveMinpoly γ, hmem, ?_⟩
    have hne : (TauCeti.primitiveMinpoly γ).map (Int.castRingHom (AlgebraicClosure ℚ)) ≠ 0 := by
      intro h0
      exact TauCeti.primitiveMinpoly_ne_zero γ
        (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map]
    exact TauCeti.aeval_primitiveMinpoly (Algebra.IsAlgebraic.isAlgebraic γ)
  exact (Finset.finite_toSet _).subset hsub

private lemma arnoSetOfDegHeight_finite (k H : ℕ) :
    {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
        (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs = Algebra.natDenominator γ}.Finite :=
  (algSetOfDegHeight_finite k H).subset fun _ ⟨hdeg, hht, _⟩ ↦ ⟨hdeg, hht⟩

/-- Equality between the cumulative union of fixed-degree algebraic numbers over `k ≤ d` and over
`k ∈ Set.Icc 1 d`. -/
theorem biUnion_le_algSetOfDegHeight_eq_Icc (d H : ℕ) :
    (⋃ k ≤ d, {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}) =
      ⋃ k ∈ Set.Icc 1 d, {γ : AlgebraicClosure ℚ |
        (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)} := by
  ext γ
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, exists_prop]
  constructor
  · rintro ⟨k, hk, hdeg, hht⟩
    have hpos := minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) γ).isIntegral
    exact ⟨k, ⟨by omega, hk⟩, hdeg, hht⟩
  · rintro ⟨k, ⟨_, hk⟩, hdeg, hht⟩
    exact ⟨k, hk, hdeg, hht⟩

/-- Equality between the cumulative union of fixed-degree Arno algebraic numbers over `k ≤ d` and
over `k ∈ Set.Icc 1 d`. -/
theorem biUnion_le_arnoSetOfDegHeight_eq_Icc (d H : ℕ) :
    (⋃ k ≤ d, {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
        (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs = Algebra.natDenominator γ}) =
      ⋃ k ∈ Set.Icc 1 d, {γ : AlgebraicClosure ℚ |
        (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
          (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs = Algebra.natDenominator γ} := by
  ext γ
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, exists_prop]
  constructor
  · rintro ⟨k, hk, hdeg, hht, harno⟩
    have hpos := minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) γ).isIntegral
    exact ⟨k, ⟨by omega, hk⟩, hdeg, hht, harno⟩
  · rintro ⟨k, ⟨_, hk⟩, hdeg, hht, harno⟩
    exact ⟨k, hk, hdeg, hht, harno⟩

/-- For any `k < d`, the number of algebraic numbers of degree `k` and naive height at most `H`
is `o(H^(d + 1))`. -/
theorem tendsto_algSetOfDegHeight_ncard_div_pow_lt {k d : ℕ} (hk : k < d) :
    Filter.Tendsto
      (fun H : ℕ ↦
        (({γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}.ncard : ℝ)) /
          (H : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [algSetOfDegHeight_zero_eq_empty, Set.ncard_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  · have hbound : ∀ H : ℕ, 1 ≤ H →
        (({γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}.ncard : ℝ)) /
          (H : ℝ) ^ (d + 1) ≤ ((k : ℝ) * (3 : ℝ) ^ k) * (H : ℝ)⁻¹ := by
      intro H hH
      have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
      have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      have hnc : ({γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}.ncard : ℝ) ≤
          (k : ℝ) * (H : ℝ) * (2 * (H : ℝ) + 1) ^ k := by
        rw [ncard_algSetOfDegHeight_eq hk_pos H]
        have hirr : (irredPolyOfDegHeight k H).card ≤ (intPolyOfDegHeight k H).card :=
          Finset.card_le_card fun P hP ↦ (mem_irredPolyOfDegHeight.mp hP).1
        rw [card_intPolyOfDegHeight] at hirr
        have hirrR : (k * (irredPolyOfDegHeight k H).card : ℝ) ≤
            (k : ℝ) * ((H : ℝ) * (2 * (H : ℝ) + 1) ^ k) := by
          exact_mod_cast Nat.mul_le_mul_left k hirr
        simpa [mul_assoc] using hirrR
      have h3 : (2 * (H : ℝ) + 1) ≤ 3 * (H : ℝ) := by linarith
      have hpow_le : (H : ℝ) ^ (k + 1) ≤ (H : ℝ) ^ d :=
        pow_le_pow_right₀ hH_ge1 (by omega)
      calc (({γ : AlgebraicClosure ℚ |
            (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}.ncard : ℝ)) /
            (H : ℝ) ^ (d + 1)
          ≤ ((k : ℝ) * (H : ℝ) * (2 * (H : ℝ) + 1) ^ k) / (H : ℝ) ^ (d + 1) := by gcongr
        _ ≤ ((k : ℝ) * (H : ℝ) * (3 * (H : ℝ)) ^ k) / (H : ℝ) ^ (d + 1) := by gcongr
        _ = (k : ℝ) * (3 : ℝ) ^ k * ((H : ℝ) ^ (k + 1) / (H : ℝ) ^ (d + 1)) := by
            rw [mul_pow, pow_succ']; ring
        _ ≤ (k : ℝ) * (3 : ℝ) ^ k * ((H : ℝ) ^ d / (H : ℝ) ^ (d + 1)) := by gcongr
        _ = (k : ℝ) * (3 : ℝ) ^ k * (H : ℝ)⁻¹ := by
            rw [pow_succ']
            have hHd : (H : ℝ) ^ d ≠ 0 := pow_ne_zero d hH_pos.ne'
            field_simp [hHd, hH_pos.ne']
    have hzero : Filter.Tendsto (fun H : ℕ ↦ ((k : ℝ) * (3 : ℝ) ^ k) * (H : ℝ)⁻¹)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul ((k : ℝ) * (3 : ℝ) ^ k)
    refine squeeze_zero' (Filter.Eventually.of_forall fun H ↦ by positivity) ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop 1] with H hH
    exact hbound H hH

private lemma ncard_biUnion_le_eq_sum {d : ℕ} (hd : 2 ≤ d)
    (S : ℕ → Set (AlgebraicClosure ℚ))
    (hS0 : S 0 = ∅)
    (hSfin : ∀ k, (S k).Finite)
    (hSdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂)) :
    (⋃ k ≤ d, S k).ncard =
      (S d).ncard + ∑ k ∈ Finset.Icc 1 (d - 1), (S k).ncard := by
  have hEq : (⋃ k ≤ d, S k) = ⋃ k ∈ ((Finset.Icc 1 d : Finset ℕ) : Set ℕ), S k := by
    ext γ
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, hγ⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [hS0] at hγ; exact False.elim hγ
      · exact ⟨k, ⟨hk_pos, hk⟩, hγ⟩
    · rintro ⟨k, ⟨_, hk⟩, hγ⟩
      exact ⟨k, hk, hγ⟩
  rw [hEq]
  have hnc := Set.Finite.ncard_biUnion (Finset.finite_toSet (Finset.Icc 1 d))
    (fun k _ ↦ hSfin k) (fun k₁ _ k₂ _ hne ↦ hSdisj k₁ k₂ hne)
  rw [hnc, finsum_mem_coe_finset]
  have hd_mem : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hd_mem]
  congr 1
  have herase : (Finset.Icc 1 d).erase d = Finset.Icc 1 (d - 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase]

/-- Relative asymptotic density `arnoRelEulerProd d` for the cumulative union of algebraic numbers
of degree `k ≤ d` (`2 ≤ d`). -/
theorem tendsto_biUnion_arnoSetOfDegHeight_ratio {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦
        ((⋃ k ≤ d, {γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
            (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs =
              Algebra.natDenominator γ}).ncard : ℝ) /
        ((⋃ k ≤ d, {γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}).ncard : ℝ))
      Filter.atTop
      (nhds (arnoRelEulerProd d)) := by
  let algSet (k H : ℕ) : Set (AlgebraicClosure ℚ) :=
    {γ : AlgebraicClosure ℚ | (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}
  let arnoSet (k H : ℕ) : Set (AlgebraicClosure ℚ) :=
    {γ : AlgebraicClosure ℚ | (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
      (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs = Algebra.natDenominator γ}
  have halg_disj : ∀ k₁ k₂ H, k₁ ≠ k₂ → Disjoint (algSet k₁ H) (algSet k₂ H) := fun _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have harno_disj : ∀ k₁ k₂ H, k₁ ≠ k₂ → Disjoint (arnoSet k₁ H) (arnoSet k₂ H) := fun _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have harno_lt_zero : ∀ k ∈ Finset.Icc 1 (d - 1),
      Filter.Tendsto (fun H : ℕ ↦ ((arnoSet k H).ncard : ℝ) / (H : ℝ) ^ (d + 1))
        Filter.atTop (nhds 0) := by
    intro k hk
    have hk_lt : k < d := by rw [Finset.mem_Icc] at hk; omega
    refine squeeze_zero' (Filter.Eventually.of_forall fun H ↦ by positivity)
      (Filter.Eventually.of_forall fun H ↦ ?_) (tendsto_algSetOfDegHeight_ncard_div_pow_lt hk_lt)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
      (fun γ hγ ↦ ⟨hγ.1, hγ.2.1⟩) (algSetOfDegHeight_finite k H))) (by positivity)
  have halg_lt_sum_zero : Filter.Tendsto
      (fun H : ℕ ↦ ∑ k ∈ Finset.Icc 1 (d - 1), ((algSet k H).ncard : ℝ) / (H : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_finset_sum' (Finset.Icc 1 (d - 1))
      (fun k H ↦ ((algSet k H).ncard : ℝ) / (H : ℝ) ^ (d + 1))
      fun k hk ↦ tendsto_algSetOfDegHeight_ncard_div_pow_lt (d := d)
        (by rw [Finset.mem_Icc] at hk; omega)
  have harno_lt_sum_zero : Filter.Tendsto
      (fun H : ℕ ↦ ∑ k ∈ Finset.Icc 1 (d - 1), ((arnoSet k H).ncard : ℝ) / (H : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_finset_sum' (Finset.Icc 1 (d - 1))
      (fun k H ↦ ((arnoSet k H).ncard : ℝ) / (H : ℝ) ^ (d + 1)) harno_lt_zero
  have halg_lim : Filter.Tendsto
      (fun H : ℕ ↦ ((⋃ k ≤ d, algSet k H).ncard : ℝ) / (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((d : ℝ) * (2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹)) := by
    have hadd := (tendsto_algSetOfDegHeight_ncard_div_pow hd).add halg_lt_sum_zero
    simp only [add_zero] at hadd
    refine hadd.congr fun H ↦ ?_
    rw [ncard_biUnion_le_eq_sum hd (fun k ↦ algSet k H)
      (algSetOfDegHeight_zero_eq_empty H) (fun k ↦ algSetOfDegHeight_finite k H)
      (fun k₁ k₂ hne ↦ halg_disj k₁ k₂ H hne)]
    dsimp only [algSet]; push_cast; rw [add_div, Finset.sum_div]
  have harno_lim : Filter.Tendsto
      (fun H : ℕ ↦ ((⋃ k ≤ d, arnoSet k H).ncard : ℝ) / (H : ℝ) ^ (d + 1))
      Filter.atTop
      (nhds ((d : ℝ) * (2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ *
        arnoRelEulerProd d)) := by
    have hadd := (tendsto_arnoSetOfDegHeight_ncard_div_pow hd).add harno_lt_sum_zero
    simp only [add_zero] at hadd
    refine hadd.congr fun H ↦ ?_
    rw [ncard_biUnion_le_eq_sum hd (fun k ↦ arnoSet k H)
      (arnoSetOfDegHeight_zero_eq_empty H) (fun k ↦ arnoSetOfDegHeight_finite k H)
      (fun k₁ k₂ hne ↦ harno_disj k₁ k₂ H hne)]
    dsimp only [arnoSet]; push_cast; rw [add_div, Finset.sum_div]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hzeta_pos : 0 < (riemannZeta ((d + 1 : ℕ) : ℂ)).re := by
    have h1 : (1 : ℝ) < ((d + 1 : ℕ) : ℝ) := by
      have : (3 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ d + 1)
      linarith
    simpa using riemannZeta_re_pos_of_one_lt h1
  have hden_ne : (d : ℝ) * (2 : ℝ) ^ d * ((riemannZeta ((d + 1 : ℕ) : ℂ)).re)⁻¹ ≠ 0 := by
    positivity
  have hdiv := harno_lim.div halg_lim hden_ne
  rw [mul_div_cancel_left₀ _ hden_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with H hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hHpow : (H : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) hH_pos.ne'
  dsimp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hHpow]

/-- `Set.Icc 1 d` variant of `Height.tendsto_biUnion_arnoSetOfDegHeight_ratio`. -/
theorem tendsto_biUnion_Icc_arnoSetOfDegHeight_ratio {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦
        ((⋃ k ∈ Set.Icc 1 d, {γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
            (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs =
              Algebra.natDenominator γ}).ncard : ℝ) /
        ((⋃ k ∈ Set.Icc 1 d, {γ : AlgebraicClosure ℚ |
          (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}).ncard : ℝ))
      Filter.atTop
      (nhds (arnoRelEulerProd d)) := by
  refine (tendsto_biUnion_arnoSetOfDegHeight_ratio hd).congr fun H ↦ ?_
  rw [← biUnion_le_arnoSetOfDegHeight_eq_Icc d H, ← biUnion_le_algSetOfDegHeight_eq_Icc d H]

/-- Iterated Arno–Robinson–Wheeler limit theorem: as `H → ∞` followed by `d → ∞`, the cumulative
relative density converges to `(Re ζ(3))⁻¹`. -/
theorem tendsto_arno_cumulative_density_atTop :
    Filter.Tendsto
      (fun d : ℕ ↦
        Filter.limUnder Filter.atTop (fun H : ℕ ↦
          ((⋃ k ≤ d, {γ : AlgebraicClosure ℚ |
            (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
              (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs =
                Algebra.natDenominator γ}).ncard : ℝ) /
          ((⋃ k ≤ d, {γ : AlgebraicClosure ℚ |
            (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}).ncard : ℝ)))
      Filter.atTop
      (nhds ((riemannZeta (3 : ℂ)).re)⁻¹) := by
  refine tendsto_arnoRelEulerProd_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  exact (tendsto_biUnion_arnoSetOfDegHeight_ratio hd).limUnder_eq.symm

/-- Complex-valued iterated Arno–Robinson–Wheeler limit theorem converging to `ζ(3)⁻¹`. -/
theorem tendsto_arno_cumulative_density_complex_atTop :
    Filter.Tendsto
      (fun d : ℕ ↦
        ((Filter.limUnder Filter.atTop (fun H : ℕ ↦
          ((⋃ k ≤ d, {γ : AlgebraicClosure ℚ |
            (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
              (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs =
                Algebra.natDenominator γ}).ncard : ℝ) /
          ((⋃ k ≤ d, {γ : AlgebraicClosure ℚ |
            (minpoly ℚ γ).natDegree = k ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}).ncard : ℝ)) : ℝ) : ℂ))
      Filter.atTop
      (nhds (riemannZeta (3 : ℂ))⁻¹) := by
  refine tendsto_arnoRelEulerProd_complex_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  congr 1
  exact (tendsto_biUnion_arnoSetOfDegHeight_ratio hd).limUnder_eq.symm

end CumulativeDensity

section NumericBounds

private lemma inv_cube_le_telescope {n : ℕ} (hn : 2 ≤ n) :
    1 / (n : ℝ) ^ 3 ≤
      1 / 2 * (1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) - 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2]
  have hfac : (n : ℝ) ^ 3 - (n : ℝ) = ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) := by ring
  have hsub : 1 / 2 * (1 / (((n : ℝ) - 1) * (n : ℝ)) - 1 / ((n : ℝ) * ((n : ℝ) + 1))) =
      1 / ((n : ℝ) ^ 3 - (n : ℝ)) := by
    rw [hfac]
    field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0),
      (by linarith : (n : ℝ) + 1 ≠ 0)]
    ring
  rw [hsub, one_div, one_div]
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  exact inv_anti₀ (by rw [hfac]; positivity) (by linarith)

private lemma telescope_le_inv_cube (n : ℕ) (hn : 1 ≤ n) :
    1 / 2 * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hsub : 1 / 2 * (1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2) =
      (2 * (n : ℝ) + 1) / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) + 1 ≠ 0)]; ring
  rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma sum_Ico_telescope_upper (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b,
        (1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) - 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) =
      1 / (((a - 1 : ℕ) : ℝ) * (a : ℝ)) - 1 / (((b - 1 : ℕ) : ℝ) * (b : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih, Nat.add_sub_cancel]; ring

private lemma sum_Ico_telescope_lower (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) =
      1 / (a : ℝ) ^ 2 - 1 / (b : ℝ) ^ 2 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih]; ring

/-- Numerical enclosure for `(Re ζ(3))⁻¹` obtained via 20-term rational partial sums and
telescoping remainder bounds. -/
theorem inv_re_riemannZeta_three_bounds :
    (0.8319 : ℝ) < ((riemannZeta (3 : ℂ)).re)⁻¹ ∧
      ((riemannZeta (3 : ℂ)).re)⁻¹ < (0.8320 : ℝ) := by
  have hzeta_tsum : riemannZeta (3 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ 3 :=
    zeta_nat_eq_tsum_of_gt_one (by norm_num)
  have hsumm_R : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsumm_C : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ 3) := by
    have hcomp : (fun n : ℕ ↦ 1 / (n : ℂ) ^ 3) =
        Complex.ofRealCLM ∘ (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by ext n; simp
    exact hcomp ▸ Complex.ofRealCLM.summable hsumm_R
  have hre_tsum : (riemannZeta (3 : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ 3 := by
    rw [hzeta_tsum, Complex.re_tsum hsumm_C]
    congr 1; ext n
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, 1 / (n : ℝ) ^ 3)
      Filter.atTop (nhds (riemannZeta (3 : ℂ)).re) :=
    (hre_tsum ▸ hsumm_R.hasSum).tendsto_sum_nat
  let S20 : ℚ := ∑ n ∈ Finset.Ico (1 : ℕ) 21, 1 / (n : ℚ) ^ 3
  have hS20_cast : (S20 : ℝ) = ∑ n ∈ Finset.Ico (1 : ℕ) 21, 1 / (n : ℝ) ^ 3 := by
    simp only [S20, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]
  have hsplit : ∀ N : ℕ, 21 ≤ N →
      ∑ n ∈ Finset.range N, 1 / (n : ℝ) ^ 3 =
        (S20 : ℝ) + ∑ n ∈ Finset.Ico 21 N, 1 / (n : ℝ) ^ 3 := by
    intro N hN
    have hsub : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hr0 : ∑ n ∈ Finset.range N, 1 / (n : ℝ) ^ 3 =
        ∑ n ∈ Finset.Ico 1 N, 1 / (n : ℝ) ^ 3 := by
      rw [hsub, Finset.sum_insert (by simp)]; simp
    rw [hr0, ← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 21) hN, hS20_cast]
  have hupper : (riemannZeta (3 : ℂ)).re ≤ (S20 : ℝ) + 1 / (840 : ℝ) := by
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop 21] with N hN
    rw [hsplit N hN]
    have htail : ∑ n ∈ Finset.Ico 21 N, 1 / (n : ℝ) ^ 3 ≤ 1 / (840 : ℝ) := by
      calc ∑ n ∈ Finset.Ico 21 N, 1 / (n : ℝ) ^ 3
          ≤ ∑ n ∈ Finset.Ico 21 N, (1 / 2 * (1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) -
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum fun n hn ↦
              inv_cube_le_telescope (by have := (Finset.mem_Ico.mp hn).1; omega)
        _ = 1 / 2 * (1 / (((21 - 1 : ℕ) : ℝ) * ((21 : ℕ) : ℝ)) -
              1 / (((N - 1 : ℕ) : ℝ) * (N : ℝ))) := by
            rw [← Finset.mul_sum, sum_Ico_telescope_upper 21 N hN]
        _ ≤ 1 / (840 : ℝ) := by
            have h20 : (1 : ℝ) / (((21 - 1 : ℕ) : ℝ) * ((21 : ℕ) : ℝ)) = 1 / 420 := by norm_num
            have hnn : (0 : ℝ) ≤ 1 / (((N - 1 : ℕ) : ℝ) * (N : ℝ)) := by positivity
            rw [h20]; linarith
    linarith
  have hlower : (S20 : ℝ) + 1 / (882 : ℝ) ≤ (riemannZeta (3 : ℂ)).re := by
    have hlim_low : Filter.Tendsto (fun N : ℕ ↦ (S20 : ℝ) + (1 / (882 : ℝ) - 1 / 2 * (N : ℝ)⁻¹ ^ 2))
        Filter.atTop (nhds ((S20 : ℝ) + 1 / (882 : ℝ))) := by
      have h0 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.sub ((h0.pow 2).const_mul (1 / 2 : ℝ)))
    refine le_of_tendsto_of_tendsto hlim_low htend ?_
    filter_upwards [Filter.eventually_ge_atTop 21] with N hN
    rw [hsplit N hN]
    have htail : 1 / (882 : ℝ) - 1 / 2 * (N : ℝ)⁻¹ ^ 2 ≤
        ∑ n ∈ Finset.Ico 21 N, 1 / (n : ℝ) ^ 3 := by
      calc 1 / (882 : ℝ) - 1 / 2 * (N : ℝ)⁻¹ ^ 2
          = ∑ n ∈ Finset.Ico 21 N, (1 / 2 * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [← Finset.mul_sum, sum_Ico_telescope_lower 21 N hN]; ring
        _ ≤ ∑ n ∈ Finset.Ico 21 N, 1 / (n : ℝ) ^ 3 :=
            Finset.sum_le_sum fun n hn ↦
              telescope_le_inv_cube n (by have := (Finset.mem_Ico.mp hn).1; omega)
    linarith
  have hS20_lo : (10000 / 8320 : ℚ) < S20 + 1 / 882 := by decide +kernel
  have hS20_hi : S20 + 1 / 840 < (10000 / 8319 : ℚ) := by decide +kernel
  have hq_lo : (10000 / 8320 : ℝ) < (S20 : ℝ) + 1 / (882 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hS20_lo
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    exact h
  have hq_hi : (S20 : ℝ) + 1 / (840 : ℝ) < (10000 / 8319 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hS20_hi
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    exact h
  have hre_lo : (10000 / 8320 : ℝ) < (riemannZeta (3 : ℂ)).re := lt_of_lt_of_le hq_lo hlower
  have hre_hi : (riemannZeta (3 : ℂ)).re < (10000 / 8319 : ℝ) := lt_of_le_of_lt hupper hq_hi
  have hre_pos : 0 < (riemannZeta (3 : ℂ)).re := by linarith
  refine ⟨?_, ?_⟩
  · have h := (inv_lt_inv₀ (by norm_num) hre_pos).mpr hre_hi
    norm_num at h ⊢; exact h
  · have h := (inv_lt_inv₀ hre_pos (by norm_num)).mpr hre_lo
    norm_num at h ⊢; exact h

end NumericBounds

end

end Height
