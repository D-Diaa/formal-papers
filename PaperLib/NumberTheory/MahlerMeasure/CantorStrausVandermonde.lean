module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.NumberTheory.MahlerMeasure.JensenMahlerHeight
import PaperLib.NumberTheory.MahlerMeasure.KroneckerCyclotomicUnit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde

/-!
# Prime Frobenius Resultants and the Cantor–Straus Confluent Vandermonde Inequality

This module develops the arithmetic and determinant machinery underlying Dobrowolski's theorem on
Lehmer's problem, proved unconditionally under standard Lean axioms.

## Main results

* **Prime Frobenius resultant divisibility** (`namespace PaperLib.Polynomial`):
  `PaperLib.Polynomial.exists_comp_X_pow_eq_pow_add_prime_mul`,
  `PaperLib.Polynomial.prime_pow_dvd_resultant_comp_X_pow`, and
  `PaperLib.Polynomial.resultant_comp_X_pow_eq_prod_roots_sub`.
* **Prime-power degree reduction** (`namespace PaperLib.NumberField`):
  `PaperLib.NumberField.exists_degree_reduction_of_pow_natDegree_lt`.
* **Cantor–Straus confluent Vandermonde master inequality**:
  `PaperLib.NumberField.cantorStraus_master_inequality`, combining Hadamard's inequality
  (`TauCeti.Analysis.InnerProductSpace.Gram.Hadamard`), the confluent Vandermonde determinant
  formula (`TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde`), and prime Frobenius resultant
  divisibility.

## References

* E. Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*,
  Acta Arith. 34 (1979), 391–401.
* D. C. Cantor and E. G. Straus, *On a conjecture of D. H. Lehmer*, Acta Arith. 42 (1982),
  97–100.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Section 4.4.
-/

open scoped Polynomial Real
open Polynomial (X C)

public section

/-! ### Section 1: Prime Frobenius resultant divisibility -/

namespace PaperLib.Polynomial

open _root_.Polynomial

private theorem map_zmod_pow_eq_map_comp_X_pow (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    (f.map (Int.castRingHom (ZMod p))) ^ p =
      (f.comp (X ^ p)).map (Int.castRingHom (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  refine Polynomial.induction_on' f (fun g h hg hh ↦ ?_) (fun n a ↦ ?_)
  · simp only [Polynomial.map_add, Polynomial.add_comp]
    rw [add_pow_char, hg, hh]
  · simp only [Polynomial.map_monomial, Polynomial.monomial_comp,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← Polynomial.C_pow, ZMod.pow_card]
    ring

/-- **Frobenius congruence in `ℤ[X]`**: for any integer polynomial `f` and prime `p`, the
polynomial `f(X ^ p) - f(X) ^ p` has all coefficients divisible by `p`. -/
theorem exists_comp_X_pow_eq_pow_add_prime_mul (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    ∃ h : ℤ[X], f.comp (X ^ p) = f ^ p + C (p : ℤ) * h := by
  set d : ℤ[X] := f.comp (X ^ p) - f ^ p
  have hd_dvd : ∀ k : ℕ, (p : ℤ) ∣ d.coeff k := by
    intro k
    have hmap : d.map (Int.castRingHom (ZMod p)) = 0 := by
      simp [d, Polynomial.map_sub, Polynomial.map_pow, map_zmod_pow_eq_map_comp_X_pow f hp]
    have hc : ((d.coeff k : ℤ) : ZMod p) = 0 := by
      simpa [Polynomial.coeff_map] using congrArg (fun q ↦ q.coeff k) hmap
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d.coeff k) p).mp hc
  refine ⟨∑ k ∈ d.support, Polynomial.monomial k (d.coeff k / (p : ℤ)), ?_⟩
  have hmul : C (p : ℤ) * ∑ k ∈ d.support, Polynomial.monomial k (d.coeff k / (p : ℤ)) = d := by
    ext k
    rw [Polynomial.coeff_C_mul]
    change (p : ℤ) * Polynomial.lcoeff ℤ k
      (∑ j ∈ d.support, Polynomial.monomial j (d.coeff j / (p : ℤ))) = d.coeff k
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hk
    · exact Int.mul_ediv_cancel' (hd_dvd k)
    · rw [mul_zero]
      exact (Polynomial.notMem_support_iff.mp hk).symm
  rw [hmul]
  simp [d]

/-- **Prime-power divisibility of Frobenius resultants**: for any integer polynomial `f` and
prime `p`, `(p : ℤ) ^ f.natDegree` divides the resultant of `f` and `f(X ^ p)`. -/
theorem prime_pow_dvd_resultant_comp_X_pow (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ^ f.natDegree ∣ f.resultant (f.comp (X ^ p)) f.natDegree (f.natDegree * p) := by
  obtain ⟨h, hh⟩ := exists_comp_X_pow_eq_pow_add_prime_mul f hp
  have hpow : f ^ p = f * f ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp.pos, pow_succ']
  have hcomp : f.comp (X ^ p) = C (p : ℤ) * h + f * f ^ (p - 1) := by
    rw [hh, hpow, add_comm]
  have hdeg : (f ^ (p - 1)).natDegree + f.natDegree ≤ f.natDegree * p := by
    have h1 : (f ^ (p - 1)).natDegree ≤ (p - 1) * f.natDegree := Polynomial.natDegree_pow_le
    have h2 : (p - 1) * f.natDegree + f.natDegree = f.natDegree * p := by
      cases p with
      | zero => exact absurd hp.pos (by omega)
      | succ k => simp [Nat.succ_mul, mul_comm]
    omega
  rw [hcomp, Polynomial.resultant_add_mul_right f (C (p : ℤ) * h) (f ^ (p - 1))
    f.natDegree (f.natDegree * p) hdeg le_rfl, Polynomial.resultant_C_mul_right]
  exact dvd_mul_right _ _

private theorem resultant_prod_X_sub_C_left (m : Multiset ℂ) (q : ℂ[X]) (n : ℕ)
    (hq : q.natDegree ≤ n) :
    (m.map fun r ↦ X - C r).prod.resultant q m.card n = (m.map fun r ↦ q.eval r).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [Polynomial.resultant_zero_left_deg]
  | cons r s ih =>
    have hdeg_s : (s.map fun w ↦ X - C w).prod.natDegree = s.card := by
      have hmon : ∀ w ∈ s.map (fun w ↦ X - C w), w.Monic := by
        intro w hw; rcases Multiset.mem_map.mp hw with ⟨u, _, rfl⟩; exact Polynomial.monic_X_sub_C u
      rw [Polynomial.natDegree_multiset_prod_of_monic _ hmon]
      simp
    have hcard : (r ::ₘ s).card = (X - C r).natDegree + (s.map fun w ↦ X - C w).prod.natDegree := by
      rw [Polynomial.natDegree_X_sub_C, hdeg_s, Multiset.card_cons, add_comm]
    rw [Multiset.map_cons, Multiset.prod_cons, hcard, Polynomial.resultant_mul_left _ _ q n hq,
      Polynomial.natDegree_X_sub_C, hdeg_s, Polynomial.resultant_X_sub_C_left q n r hq, ih,
      Multiset.map_cons, Multiset.prod_cons]

private theorem multiset_prod_map_prod {α β M : Type*} [CommMonoid M]
    (s : Multiset α) (t : Multiset β) (g : α → β → M) :
    (s.map fun a ↦ (t.map fun b ↦ g a b).prod).prod =
      ((s ×ˢ t).map fun ab ↦ g ab.1 ab.2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.cons_product, Multiset.map_add,
      Multiset.prod_add, ← ih, Multiset.map_map]
    rfl

/-- **Complex root product formula for Frobenius resultants**: for a monic integer polynomial `f`
and `p : ℕ`, the resultant of `f` and `f(X ^ p)` equals `∏_{r, s} (r ^ p - s)` over all ordered
pairs of complex roots of `f`. -/
theorem resultant_comp_X_pow_eq_prod_roots_sub {f : ℤ[X]} (hm : f.Monic) (p : ℕ) :
    ((f.resultant (f.comp (X ^ p)) f.natDegree (f.natDegree * p) : ℤ) : ℂ) =
      (((f.map (Int.castRingHom ℂ)).roots ×ˢ (f.map (Int.castRingHom ℂ)).roots).map
        fun ij ↦ ij.1 ^ p - ij.2).prod := by
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hmC : fC.Monic := hm.map (Int.castRingHom ℂ)
  have hdegC : fC.natDegree = f.natDegree := hm.natDegree_map (Int.castRingHom ℂ)
  have hsplits : fC.Splits := IsAlgClosed.splits fC
  have hcard : fC.roots.card = f.natDegree := by
    rw [← hdegC]; exact hsplits.natDegree_eq_card_roots.symm
  have hcomp_map : (f.comp (X ^ p)).map (Int.castRingHom ℂ) = fC.comp (X ^ p) := by
    simp [fC, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  have hcomp_deg : (fC.comp (X ^ p)).natDegree ≤ f.natDegree * p :=
    Polynomial.natDegree_comp_le.trans (by rw [hdegC, Polynomial.natDegree_X_pow])
  have hres_map :
      ((f.resultant (f.comp (X ^ p)) f.natDegree (f.natDegree * p) : ℤ) : ℂ) =
        fC.resultant (fC.comp (X ^ p)) fC.roots.card (f.natDegree * p) := by
    rw [hcard, ← hcomp_map]
    exact (Polynomial.resultant_map_map f (f.comp (X ^ p)) f.natDegree (f.natDegree * p)
      (Int.castRingHom ℂ)).symm
  rw [hres_map, show fC.resultant (fC.comp (X ^ p)) fC.roots.card (f.natDegree * p) =
      (fC.roots.map fun r ↦ X - C r).prod.resultant (fC.comp (X ^ p))
        fC.roots.card (f.natDegree * p) by rw [← hsplits.eq_prod_roots_of_monic hmC]]
  rw [resultant_prod_X_sub_C_left fC.roots (fC.comp (X ^ p)) (f.natDegree * p) hcomp_deg]
  have heval : ∀ r : ℂ, (fC.comp (X ^ p)).eval r = (fC.roots.map fun s ↦ r ^ p - s).prod := by
    intro r
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    exact hsplits.eval_eq_prod_roots_of_monic hmC (r ^ p)
  simp_rw [heval]
  exact multiset_prod_map_prod fC.roots fC.roots (fun r s ↦ r ^ p - s)

end PaperLib.Polynomial

/-! ### Section 2: Prime-power degree reduction -/

namespace PaperLib.NumberField

private theorem isIntegral_int_of_pow_eq {F : Type*} [Field F] {α β : F} {p : ℕ} (hp : 0 < p)
    (hα : IsIntegral ℤ α) (hpow : β ^ p = α ^ p) : IsIntegral ℤ β := by
  obtain ⟨q, hq_monic, hq_eval⟩ := hα.pow p
  refine ⟨q.comp (X ^ p), hq_monic.comp (Polynomial.monic_X_pow p) (by simp [hp.ne']), ?_⟩
  change Polynomial.aeval β (q.comp (X ^ p)) = 0
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hpow]
  exact hq_eval

private theorem minpoly_natDegree_le_of_mem_adjoin {F : Type*} [Field F] [CharZero F]
    {α β : F} (hα : IsAlgebraic ℚ α) (hβ : β ∈ IntermediateField.adjoin ℚ ({α} : Set F)) :
    (minpoly ℚ β).natDegree ≤ (minpoly ℚ α).natDegree := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set F)) :=
    IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have hβ_int : IsIntegral ℚ β :=
    (Algebra.IsIntegral.isIntegral (R := ℚ)
      (⟨β, hβ⟩ : IntermediateField.adjoin ℚ ({α} : Set F))).map (IntermediateField.val _)
  have hle : IntermediateField.adjoin ℚ ({β} : Set F) ≤
      IntermediateField.adjoin ℚ ({α} : Set F) :=
    IntermediateField.adjoin_simple_le_iff.mpr hβ
  have hfin_le : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set F)) ≤
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set F)) :=
    Submodule.finrank_mono (show (IntermediateField.adjoin ℚ ({β} : Set F)).toSubalgebra.toSubmodule
      ≤ (IntermediateField.adjoin ℚ ({α} : Set F)).toSubalgebra.toSubmodule from hle)
  rwa [IntermediateField.adjoin.finrank hβ_int, IntermediateField.adjoin.finrank hα.isIntegral]
    at hfin_le

/-- **Prime-power degree reduction**: if `α` is a nonzero non-cyclotomic algebraic integer and
`p` is a prime with `deg(α ^ p) < deg(α)`, then there exists a nonzero non-cyclotomic algebraic
integer `β` of strictly smaller degree with `log M(β) ≤ log M(α)`. -/
theorem exists_degree_reduction_of_pow_natDegree_lt {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {p : ℕ} (hp : p.Prime) (hlt : (minpoly ℚ (α ^ p)).natDegree < (minpoly ℚ α).natDegree) :
    ∃ β : F, IsIntegral ℤ β ∧ β ≠ 0 ∧ (∀ n : ℕ, 0 < n → β ^ n ≠ 1) ∧
      (minpoly ℚ β).natDegree < (minpoly ℚ α).natDegree ∧
      Real.log (TauCeti.mahlerMeasure β) ≤ Real.log (TauCeti.mahlerMeasure α) := by
  have hα_intQ : IsIntegral ℚ α := hα.tower_top
  have hαp_intQ : IsIntegral ℚ (α ^ p) := (hα.pow p).tower_top
  set d := (minpoly ℚ α).natDegree
  set dp := (minpoly ℚ (α ^ p)).natDegree
  have hdp_pos : 0 < dp := minpoly.natDegree_pos hαp_intQ
  have hd_pos : 0 < d := lt_trans hdp_pos hlt
  set K := IntermediateField.adjoin ℚ ({α ^ p} : Set F)
  set L := IntermediateField.adjoin ℚ ({α} : Set F)
  have hKL : K ≤ L :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p)
  let : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hα_intQ
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hαp_intQ
  have hmul_deg : dp * Module.finrank K L = d := by
    dsimp only [dp, d]
    rw [← IntermediateField.adjoin.finrank hαp_intQ, ← IntermediateField.adjoin.finrank hα_intQ,
      Module.finrank_mul_finrank ℚ K L]
  have hα_intK : IsIntegral K α := hα_intQ.tower_top
  set g : K[X] := minpoly K α
  set e : ℕ := g.natDegree
  have he_eq : e = Module.finrank K L := by
    have hsub1 : (IntermediateField.adjoin K ({α} : Set F)).restrictScalars ℚ ≤ L := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup]
      exact sup_le hKL le_rfl
    have hsub2 : L ≤ (IntermediateField.adjoin K ({α} : Set F)).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.mem_adjoin_simple_self K α
    have hfin_eq : Module.finrank K (IntermediateField.adjoin K ({α} : Set F)) =
        Module.finrank K L :=
      LinearEquiv.finrank_eq
        { toFun := fun x ↦ ⟨x.1, hsub1 x.2⟩
          invFun := fun x ↦ ⟨x.1, hsub2 x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    dsimp only [e, g]
    rw [← IntermediateField.adjoin.finrank hα_intK, hfin_eq]
  have hd_eq : dp * e = d := by rw [he_eq, hmul_deg]
  have he_ge_two : 2 ≤ e := by nlinarith
  set ap : K := ⟨α ^ p, IntermediateField.mem_adjoin_simple_self ℚ (α ^ p)⟩
  have hg_dvd : g ∣ (X ^ p - C ap : K[X]) := minpoly.dvd K α (by simp [ap, sub_self])
  have hXpow_monic : (X ^ p - C ap : K[X]).Monic := Polynomial.monic_X_pow_sub_C ap hp.ne_zero
  have he_le_p : e ≤ p := by
    have h1 := Polynomial.natDegree_le_of_dvd hg_dvd hXpow_monic.ne_zero
    rwa [Polynomial.natDegree_X_pow_sub_C] at h1
  by_cases hep : e = p
  · refine ⟨α ^ p, hα.pow p, pow_ne_zero p h0, fun n hn h1 ↦ ?_, hlt, ?_⟩
    · rw [← pow_mul] at h1
      exact hnot (p * n) (Nat.mul_pos hp.pos hn) h1
    · have hlog := NumberField.log_mahlerMeasure_pow_mul_natDegree α p
      have hdp_mul : (p : ℝ) * (dp : ℝ) = (d : ℝ) := by
        exact_mod_cast (by rw [mul_comm, ← hep, hd_eq] : p * dp = d)
      rw [hdp_mul] at hlog
      exact le_of_eq (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne') hlog)
  · have hep_lt : e < p := lt_of_le_of_ne he_le_p hep
    have hcop : Nat.Coprime e p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hep_lt)).symm
    set c : K := (-1 : K) ^ e * g.coeff 0
    have hc_pow : c ^ p = ap ^ e := by
      let E := (X ^ p - C ap : K[X]).SplittingField
      have hg_map_dvd : g.map (algebraMap K E) ∣ (X ^ p - C ap : K[X]).map (algebraMap K E) :=
        Polynomial.map_dvd (algebraMap K E) hg_dvd
      have hsplit_g : (g.map (algebraMap K E)).Splits :=
        (Polynomial.SplittingField.splits _).of_dvd
          (hXpow_monic.map (algebraMap K E)).ne_zero hg_map_dvd
      have hg_monic : g.Monic := minpoly.monic hα_intK
      have hgE_monic : (g.map (algebraMap K E)).Monic := hg_monic.map (algebraMap K E)
      have hdeg_gE : (g.map (algebraMap K E)).natDegree = e := hg_monic.natDegree_map _
      have hcard_gE : (g.map (algebraMap K E)).roots.card = e := by
        rw [← hdeg_gE]; exact hsplit_g.natDegree_eq_card_roots.symm
      have hc_img : algebraMap K E c = (g.map (algebraMap K E)).roots.prod := by
        have hcoeff0 := hsplit_g.coeff_zero_eq_prod_roots_of_monic hgE_monic
        rw [hdeg_gE, Polynomial.coeff_map] at hcoeff0
        simp only [c, map_mul, map_pow, map_neg, map_one, hcoeff0]
        rw [← mul_assoc, ← mul_pow]; simp
      have hroot_pow : ∀ r ∈ (g.map (algebraMap K E)).roots, r ^ p = algebraMap K E ap := by
        intro r hr
        have hzero := (Polynomial.mem_roots hgE_monic.ne_zero).mp hr
        have hdvd_r := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hg_map_dvd hzero
        simpa [sub_eq_zero] using hdvd_r
      have hprod_pow : (g.map (algebraMap K E)).roots.prod ^ p = (algebraMap K E ap) ^ e := by
        have h1 : (g.map (algebraMap K E)).roots.prod ^ p =
            ((g.map (algebraMap K E)).roots.map (· ^ p)).prod := by
          simpa using (Multiset.prod_map_pow (m := (g.map (algebraMap K E)).roots)
            (f := id) (n := p)).symm
        have hrep : (g.map (algebraMap K E)).roots.map (· ^ p) =
            Multiset.replicate e (algebraMap K E ap) :=
          Multiset.eq_replicate.mpr ⟨by simp [hcard_gE], fun x hx ↦ by
            rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
            exact hroot_pow r hr⟩
        rw [h1, hrep, Multiset.prod_replicate]
      apply (algebraMap K E).injective
      rw [map_pow, hc_img, hprod_pow, map_pow]
    have hap_ne : ap ≠ 0 := fun h ↦ pow_ne_zero p h0 (congrArg Subtype.val h)
    set u : ℤ := Nat.gcdA e p
    set v : ℤ := Nat.gcdB e p
    have hbez : (e : ℤ) * u + (p : ℤ) * v = 1 := by
      have h := Nat.gcd_eq_gcd_ab e p
      rw [hcop.gcd_eq_one] at h
      push_cast at h
      linarith
    set bK : K := c ^ u * ap ^ v
    set β : F := (bK : F)
    have hbK_pow : bK ^ p = ap := by
      have h1 : bK ^ (p : ℤ) = ap := by
        calc bK ^ (p : ℤ)
          _ = (c ^ u) ^ (p : ℤ) * (ap ^ v) ^ (p : ℤ) := mul_zpow _ _ _
          _ = (c ^ (p : ℤ)) ^ u * ap ^ (v * (p : ℤ)) := by
              rw [← zpow_mul c u (p : ℤ), mul_comm u (p : ℤ), zpow_mul c (p : ℤ) u,
                ← zpow_mul ap v (p : ℤ)]
          _ = (ap ^ (e : ℤ)) ^ u * ap ^ ((p : ℤ) * v) := by
              rw [zpow_natCast, hc_pow, ← zpow_natCast, mul_comm v (p : ℤ)]
          _ = ap ^ ((e : ℤ) * u + (p : ℤ) * v) := by
              rw [← zpow_mul, ← zpow_add₀ hap_ne]
          _ = ap := by rw [hbez, zpow_one]
      simpa [zpow_natCast] using h1
    have hβ_pow : β ^ p = α ^ p := by simpa [β, ap] using congrArg (Subtype.val : K → F) hbK_pow
    have hβ_int : IsIntegral ℤ β := isIntegral_int_of_pow_eq hp.pos hα hβ_pow
    have hβ_ne : β ≠ 0 := fun h ↦ pow_ne_zero p h0 (by rw [← hβ_pow, h, zero_pow hp.ne_zero])
    have hβ_not : ∀ n : ℕ, 0 < n → β ^ n ≠ 1 := fun n hn h1 ↦
      hnot (p * n) (Nat.mul_pos hp.pos hn)
        (by rw [pow_mul, ← hβ_pow, ← pow_mul, mul_comm, pow_mul, h1, one_pow])
    have hβ_deg_lt : (minpoly ℚ β).natDegree < d :=
      lt_of_le_of_lt (minpoly_natDegree_le_of_mem_adjoin hαp_intQ.isAlgebraic bK.2) hlt
    have hβ_log : Real.log (TauCeti.mahlerMeasure β) ≤ Real.log (TauCeti.mahlerMeasure α) := by
      have hlog_β := NumberField.log_mahlerMeasure_pow_mul_natDegree β p
      have hlog_α := NumberField.log_mahlerMeasure_pow_mul_natDegree α p
      rw [hβ_pow] at hlog_β
      have hdp_posR : (0 : ℝ) < (p : ℝ) * (dp : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hp.pos) (Nat.cast_pos.mpr hdp_pos)
      have hmul_eq : (d : ℝ) * Real.log (TauCeti.mahlerMeasure β) =
          ((minpoly ℚ β).natDegree : ℝ) * Real.log (TauCeti.mahlerMeasure α) := by
        apply mul_left_cancel₀ hdp_posR.ne'; nlinarith
      have hlog_α_nonneg : 0 ≤ Real.log (TauCeti.mahlerMeasure α) :=
        le_of_lt (NumberField.log_mahlerMeasure_pos_of_not_rootOfUnity hα h0 hnot)
      have hmul_le : (d : ℝ) * Real.log (TauCeti.mahlerMeasure β) ≤
          (d : ℝ) * Real.log (TauCeti.mahlerMeasure α) := by
        rw [hmul_eq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hβ_deg_lt.le) hlog_α_nonneg
      exact le_of_mul_le_mul_left hmul_le (Nat.cast_pos.mpr hd_pos)
    exact ⟨β, hβ_int, hβ_ne, hβ_not, hβ_deg_lt, hβ_log⟩

end PaperLib.NumberField

/-! ### Section 3: Cantor–Straus confluent Vandermonde master inequality -/

namespace PaperLib.NumberField

private theorem minpoly_int_map_rat_eq {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) :
    (minpoly ℤ α).map (Int.castRingHom ℚ) = minpoly ℚ α :=
  (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα).symm

private theorem minpoly_int_natDegree_eq {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) :
    (minpoly ℤ α).natDegree = (minpoly ℚ α).natDegree := by
  rw [← minpoly_int_map_rat_eq hα, (minpoly.monic hα).natDegree_map (Int.castRingHom ℚ)]

private theorem minpoly_int_roots_nodup {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) :
    ((minpoly ℤ α).map (Int.castRingHom ℂ)).roots.Nodup := by
  have hsep : (minpoly ℚ α).Separable := (minpoly.irreducible hα.tower_top).separable
  have hmap : (minpoly ℤ α).map (Int.castRingHom ℂ) = (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
    rw [← minpoly_int_map_rat_eq hα, Polynomial.map_map]
    congr 1
  rw [hmap]
  exact Polynomial.nodup_roots hsep.map

private theorem aeval_rat_of_eval_int_complex {f : ℤ[X]} {z : ℂ}
    (h : (f.map (Int.castRingHom ℂ)).eval z = 0) :
    Polynomial.aeval z (f.map (Int.castRingHom ℚ)) = 0 := by
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h

private theorem eval_int_complex_of_aeval_rat {f : ℤ[X]} {z : ℂ}
    (h : Polynomial.aeval z (f.map (Int.castRingHom ℚ)) = 0) :
    (f.map (Int.castRingHom ℂ)).eval z = 0 := by
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap] at h
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h

private theorem pow_roots_surj {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) (p : ℕ) {w : ℂ}
    (hw : w ∈ ((minpoly ℤ (α ^ p)).map (Int.castRingHom ℂ)).roots) :
    ∃ z ∈ ((minpoly ℤ α).map (Int.castRingHom ℂ)).roots, z ^ p = w := by
  have hα_intQ : IsIntegral ℚ α := hα.tower_top
  have hαp_intQ : IsIntegral ℚ (α ^ p) := (hα.pow p).tower_top
  set K := IntermediateField.adjoin ℚ ({α ^ p} : Set F)
  set L := IntermediateField.adjoin ℚ ({α} : Set F)
  have hKL : K ≤ L :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p)
  have hw_evalQ : Polynomial.aeval w (minpoly ℚ (α ^ p)) = 0 := by
    rw [← minpoly_int_map_rat_eq (hα.pow p)]
    exact aeval_rat_of_eval_int_complex
      ((Polynomial.mem_roots ((minpoly.monic (hα.pow p)).map _).ne_zero).mp hw)
  let pb := IntermediateField.adjoin.powerBasis hαp_intQ
  have hw_pb : Polynomial.aeval w (minpoly ℚ pb.gen) = 0 := by
    have hgen : minpoly ℚ pb.gen = minpoly ℚ (α ^ p) := by
      have h1 := minpoly.algHom_eq (IntermediateField.val K)
        (IntermediateField.val K).injective pb.gen
      simpa [pb, IntermediateField.adjoin.powerBasis_gen] using h1.symm
    rwa [hgen]
  let φ : K →ₐ[ℚ] ℂ := pb.lift w hw_pb
  have hφ_ap : φ ⟨α ^ p, IntermediateField.mem_adjoin_simple_self ℚ (α ^ p)⟩ = w :=
    pb.lift_gen w hw_pb
  let : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  let : Algebra K ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun q ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hα_intQ
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let ψ : L →ₐ[K] ℂ := IsAlgClosed.lift
  set z : ℂ := ψ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hz_eval : ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval z = 0 := by
    have h1 : Polynomial.aeval (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : L)
        (minpoly ℚ α) = 0 := by
      apply (IntermediateField.val L).injective
      change (IntermediateField.val L) _ = (IntermediateField.val L) 0
      rw [← Polynomial.aeval_algHom_apply (IntermediateField.val L), map_zero]
      exact minpoly.aeval ℚ α
    have h2 : Polynomial.aeval z (minpoly ℚ α) = 0 := by
      have hψQ : ψ.restrictScalars ℚ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ = z := rfl
      rw [← hψQ, Polynomial.aeval_algHom_apply, h1, map_zero]
    rw [← minpoly_int_map_rat_eq hα] at h2
    exact eval_int_complex_of_aeval_rat h2
  have hz_mem : z ∈ ((minpoly ℤ α).map (Int.castRingHom ℂ)).roots :=
    (Polynomial.mem_roots ((minpoly.monic hα).map (Int.castRingHom ℂ)).ne_zero).mpr hz_eval
  have hz_pow : z ^ p = w := by
    have hpowL : (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : L) ^ p =
        algebraMap K L ⟨α ^ p, IntermediateField.mem_adjoin_simple_self ℚ (α ^ p)⟩ :=
      Subtype.ext rfl
    calc z ^ p
      _ = ψ ((⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : L) ^ p) := (map_pow ψ _ p).symm
      _ = ψ (algebraMap K L ⟨α ^ p, IntermediateField.mem_adjoin_simple_self ℚ (α ^ p)⟩) := by
          rw [hpowL]
      _ = algebraMap K ℂ ⟨α ^ p, IntermediateField.mem_adjoin_simple_self ℚ (α ^ p)⟩ :=
          ψ.commutes _
      _ = w := hφ_ap
  exact ⟨z, hz_mem, hz_pow⟩

private theorem norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem one_le_prod_sub_of_monic_int_roots {d : ℕ} {g : ℤ[X]} (hm : g.Monic)
    {w : Fin d → ℂ} (hw_inj : Function.Injective w)
    (hroots : (g.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map w) :
    (1 : ℝ) ≤ ∏ i : Fin d, ∏ j : Fin d, if i < j then ‖w j - w i‖ else 1 := by
  by_cases hd : d ≤ 1
  · have htriv : ∀ i j : Fin d, ¬ (i < j) := fun i j hij ↦ by omega
    simp [htriv]
  · push Not at hd
    set gC : ℂ[X] := g.map (Int.castRingHom ℂ)
    have hmC : gC.Monic := hm.map (Int.castRingHom ℂ)
    have hsplits : gC.Splits := IsAlgClosed.splits gC
    have hdeg_gC : gC.natDegree = d := by rw [hsplits.natDegree_eq_card_roots, hroots]; simp
    have hdeg_g : g.natDegree = d := by rw [← hm.natDegree_map (Int.castRingHom ℂ), hdeg_gC]
    have hpos_degC : 0 < gC.degree := by
      rw [Polynomial.degree_eq_natDegree hmC.ne_zero, hdeg_gC]; exact_mod_cast (by omega : 0 < d)
    have hres_deriv : gC.resultant gC.derivative d (d - 1) =
        (-1 : ℂ) ^ (d * (d - 1) / 2) * (g.discr : ℂ) := by
      have h1 := Polynomial.resultant_deriv hpos_degC
      rw [hdeg_gC, hmC.leadingCoeff, mul_one] at h1
      have hpos_g : 0 < g.degree := by
        rw [Polynomial.degree_eq_natDegree hm.ne_zero, hdeg_g]; exact_mod_cast (by omega : 0 < d)
      have hg_deriv := Polynomial.resultant_deriv hpos_g
      rw [hdeg_g, hm.leadingCoeff, mul_one] at hg_deriv
      have hmap_res := Polynomial.resultant_map_map g g.derivative d (d - 1) (Int.castRingHom ℂ)
      rw [← Polynomial.derivative_map] at hmap_res
      have hcast := congrArg (Int.castRingHom ℂ) hg_deriv
      rw [← hmap_res] at hcast
      simpa [gC, map_mul, map_pow, map_neg, map_one] using hcast
    have hres_eval : gC.resultant gC.derivative d (d - 1) =
        ∏ i : Fin d, gC.derivative.eval (w i) := by
      have hderiv_deg : gC.derivative.natDegree ≤ d - 1 :=
        (Polynomial.natDegree_derivative_le gC).trans (by rw [hdeg_gC])
      have hcard_eq : d = gC.roots.card := by rw [hroots]; simp
      rw [show gC.resultant gC.derivative d (d - 1) =
          (gC.roots.map fun r ↦ X - C r).prod.resultant gC.derivative gC.roots.card (d - 1) by
        rw [← hsplits.eq_prod_roots_of_monic hmC, hcard_eq]]
      rw [Polynomial.resultant_prod_X_sub_C_left gC.roots gC.derivative (d - 1) hderiv_deg,
        hroots, Multiset.map_map]
      rfl
    have heval_deriv : ∀ i : Fin d, gC.derivative.eval (w i) =
        ∏ j ∈ Finset.univ.erase i, (w i - w j) := by
      intro i
      have hprod : gC = (Finset.univ.val.map fun j : Fin d ↦ X - C (w j)).prod := by
        rw [hsplits.eq_prod_roots_of_monic hmC, hroots, Multiset.map_map]; rfl
      rw [hprod, Polynomial.derivative_prod]
      change (Polynomial.evalRingHom (w i))
        (∑ j : Fin d, ((Finset.univ.erase j).val.map fun k ↦ X - C (w k)).prod *
          Polynomial.derivative (X - C (w j))) = _
      rw [map_sum, Finset.sum_eq_single i]
      · simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, mul_one]
        change Polynomial.eval (w i) (∏ k ∈ Finset.univ.erase i, (X - C (w k))) = _
        rw [Polynomial.eval_prod]
        simp
      · intro j _ hji
        simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, mul_one]
        change Polynomial.eval (w i) (∏ k ∈ Finset.univ.erase j, (X - C (w k))) = 0
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hnorm_discr : ‖(g.discr : ℂ)‖ =
        (∏ i : Fin d, ∏ j : Fin d, if i < j then ‖w j - w i‖ else 1) ^ 2 := by
      have hnorm_eq : ‖(g.discr : ℂ)‖ =
          ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ := by
        calc ‖(g.discr : ℂ)‖
          _ = ‖(-1 : ℂ) ^ (d * (d - 1) / 2) * (g.discr : ℂ)‖ := by simp
          _ = ‖gC.resultant gC.derivative d (d - 1)‖ := by rw [hres_deriv]
          _ = ∏ i : Fin d, ‖gC.derivative.eval (w i)‖ := by rw [hres_eval, norm_prod]
          _ = ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ := by
              congr 1; ext i; rw [heval_deriv i, norm_prod]
      rw [hnorm_eq, sq]
      have hsplit : ∀ i : Fin d,
          ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ =
            (∏ j : Fin d, if i < j then ‖w j - w i‖ else 1) *
            (∏ j : Fin d, if j < i then ‖w i - w j‖ else 1) := by
        intro i
        rw [← Finset.prod_mul_distrib,
          show ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ =
            ∏ j : Fin d, if j ≠ i then ‖w i - w j‖ else 1 by
            rw [← Finset.prod_filter]; congr 1; ext j; simp]
        congr 1; ext j
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij.ne', hij, not_lt.mpr hij.le, norm_sub_rev]
        · simp
        · simp [hji.ne, not_lt.mpr hji.le, hji]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
    have hprod_pos : 0 < ∏ i : Fin d, ∏ j : Fin d, if i < j then ‖w j - w i‖ else 1 := by
      refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
      split_ifs with hij
      · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hij.ne' (hw_inj h))
      · norm_num
    have hdiscr_ne : g.discr ≠ 0 := fun h0 ↦
      (pow_pos hprod_pos 2).ne' (by rw [← hnorm_discr, h0, Int.cast_zero, norm_zero])
    have hdiscr_ge_one : (1 : ℝ) ≤ ‖(g.discr : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hdiscr_ne
    rw [hnorm_discr] at hdiscr_ge_one
    nlinarith

private theorem sum_log_pow_div_factorial_le {m N : ℕ} (hm : 2 ≤ m) (hN : m ≤ N) :
    ∑ k ∈ Finset.range m, Real.log ((N : ℝ) ^ k / (k.factorial : ℝ)) ≤
      ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 2 * (N : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ k ∈ Finset.range m,
      Real.log ((N : ℝ) ^ k / (k.factorial : ℝ)) ≤
        (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + (m : ℝ) / Real.exp 1 := by
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.log_one,
        CharP.cast_eq_zero, zero_mul, zero_add]
      positivity
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hfact_le : ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        le_trans (Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
          (Real.sum_le_exp_of_nonneg (by positivity) (k + 1))
      have hpow_le : (N : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
        have h1 : (N : ℝ) ^ k / (k.factorial : ℝ) =
            ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [div_pow]; field_simp [hk_pos.ne']
        rw [h1, mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm (Real.exp (k : ℝ))]
        exact mul_le_mul_of_nonneg_left hfact_le (by positivity)
      have hlog1 : Real.log ((N : ℝ) ^ k / (k.factorial : ℝ)) ≤
          (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)) :=
        (Real.log_le_log (by positivity) hpow_le).trans_eq (Real.log_pow _ k)
      have hsplit : Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)) =
          Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + Real.log ((m : ℝ) / (k : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [hm_pos.ne', hk_pos.ne']
      have hlog_mk : Real.log ((m : ℝ) / (k : ℝ)) ≤ (m : ℝ) / (Real.exp 1 * (k : ℝ)) := by
        have h2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < (m : ℝ) / (Real.exp 1 * (k : ℝ)) by positivity)
        have hrew : (m : ℝ) / (Real.exp 1 * (k : ℝ)) = ((m : ℝ) / (k : ℝ)) / Real.exp 1 := by ring
        rw [hrew, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h2
        linarith
      calc Real.log ((N : ℝ) ^ k / (k.factorial : ℝ))
        _ ≤ (k : ℝ) * (Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) +
            (m : ℝ) / (Real.exp 1 * (k : ℝ))) :=
            hlog1.trans (hsplit ▸ mul_le_mul_of_nonneg_left (add_le_add_right hlog_mk _) hk_pos.le)
        _ = (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + (m : ℝ) / Real.exp 1 := by
            field_simp [hk_pos.ne']
  have hsum_le : ∑ k ∈ Finset.range m, Real.log ((N : ℝ) ^ k / (k.factorial : ℝ)) ≤
      (∑ k ∈ Finset.range m, (k : ℝ)) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) +
      (m : ℝ) ^ 2 / Real.exp 1 := by
    calc ∑ k ∈ Finset.range m, Real.log ((N : ℝ) ^ k / (k.factorial : ℝ))
      _ ≤ ∑ k ∈ Finset.range m, ((k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) +
          (m : ℝ) / Real.exp 1) := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range m, (k : ℝ)) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) +
          (m : ℝ) ^ 2 / Real.exp 1 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]; ring
  have hsum_k : (∑ k ∈ Finset.range m, (k : ℝ)) ≤ (m : ℝ) ^ 2 / 2 := by
    have hnat : 2 * ∑ k ∈ Finset.range m, k = m * (m - 1) := by
      rw [mul_comm, Finset.sum_range_id_mul_two]
    have hreal : (2 : ℝ) * (∑ k ∈ Finset.range m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
      have h1 : ((2 * ∑ k ∈ Finset.range m, k : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h1; exact h1
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) := by
    apply Real.log_nonneg
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.exp_one_gt_d9])
      ((one_le_div hm_pos).mpr (Nat.cast_le.mpr hN))
  have h2_div_e : (m : ℝ) ^ 2 / Real.exp 1 ≤ (m : ℝ) ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [Real.exp_one_gt_d9])
  have hlog_exp2 : Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + 1 =
      Real.log (Real.exp 2 * (N : ℝ) / (m : ℝ)) := by
    rw [show Real.exp 2 * (N : ℝ) / (m : ℝ) = Real.exp 1 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring,
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, add_comm]
  calc ∑ k ∈ Finset.range m, Real.log ((N : ℝ) ^ k / (k.factorial : ℝ))
    _ ≤ ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + (m : ℝ) ^ 2 / 2 :=
        hsum_le.trans (add_le_add (mul_le_mul_of_nonneg_right hsum_k hlog_nonneg) h2_div_e)
    _ = ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 2 * (N : ℝ) / (m : ℝ)) := by
        rw [← hlog_exp2]; ring

private theorem confluentVandermonde_hadamard_bound {d s m : ℕ}
    (z : Fin d → ℂ) (pEmb : Fin s ↪o ℕ) :
    let node : Fin ((s + 1) * d) → ℂ := fun x ↦
      match (finProdFinEquiv.symm x).1 with
      | ⟨0, _⟩ => z (finProdFinEquiv.symm x).2
      | ⟨r + 1, _⟩ => z (finProdFinEquiv.symm x).2 ^ pEmb ⟨r, by omega⟩
    let mult : Fin ((s + 1) * d) → ℕ := fun x ↦
      if (finProdFinEquiv.symm x).1.1 = 0 then m else 1
    let N : ℕ := ∑ x : Fin ((s + 1) * d), mult x
    ‖(Matrix.confluentVandermonde node mult).det‖ ≤
      (Real.sqrt (N : ℝ)) ^ N *
      (∏ k ∈ Finset.range m, ((N : ℝ) ^ k / (k.factorial : ℝ))) ^ d *
      (∏ i : Fin d, max 1 ‖z i‖) ^ (N * (m + ∑ r : Fin s, pEmb r)) := by
  intro node mult N
  set V : Matrix (Fin N) (Fin N) ℂ := Matrix.confluentVandermonde node mult
  have hnode0 : ∀ b : Fin d, node (finProdFinEquiv (0, b)) = z b := fun b ↦ by
    dsimp only [node]; rw [Equiv.symm_apply_apply]; rfl
  have hnodeS : ∀ (r : Fin s) (b : Fin d), node (finProdFinEquiv (r.succ, b)) = z b ^ pEmb r :=
    fun r b ↦ by dsimp only [node]; rw [Equiv.symm_apply_apply]; rfl
  have hmult0 : ∀ b : Fin d, mult (finProdFinEquiv (0, b)) = m := fun b ↦ by
    dsimp only [mult]; rw [Equiv.symm_apply_apply]; simp
  have hmultS : ∀ (r : Fin s) (b : Fin d), mult (finProdFinEquiv (r.succ, b)) = 1 := fun r b ↦ by
    dsimp only [mult]; rw [Equiv.symm_apply_apply]; simp
  have hhad : ‖V.det‖ ≤ ∏ x : (i : Fin ((s + 1) * d)) × Fin (mult i),
      Real.sqrt (∑ j : Fin N, ‖V (finSigmaFinEquiv x) j‖ ^ 2) := by
    have h := Matrix.norm_det_le_prod_norm_toLp V
    rw [← Equiv.prod_comp finSigmaFinEquiv] at h
    simpa [EuclideanSpace.norm_eq] using h
  have hrow_bound : ∀ x : (i : Fin ((s + 1) * d)) × Fin (mult i),
      Real.sqrt (∑ j : Fin N, ‖V (finSigmaFinEquiv x) j‖ ^ 2) ≤
        Real.sqrt (N : ℝ) * ((N : ℝ) ^ (x.2 : ℕ) / ((x.2 : ℕ).factorial : ℝ)) *
          max 1 ‖node x.1‖ ^ N := by
    intro ⟨i, k⟩
    set B : ℝ := ((N : ℝ) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) * max 1 ‖node i‖ ^ N
    have hentry : ∀ j : Fin N, ‖V (finSigmaFinEquiv ⟨i, k⟩) j‖ ≤ B := by
      intro j
      rw [show V (finSigmaFinEquiv ⟨i, k⟩) j =
          (((j : ℕ).choose (k : ℕ) : ℂ)) * node i ^ ((j : ℕ) - (k : ℕ)) from
        Matrix.confluentVandermonde_finSigmaFinEquiv node mult ⟨i, k⟩ j,
        norm_mul, norm_pow, Complex.norm_natCast]
      have hch : ((j : ℕ).choose (k : ℕ) : ℝ) ≤ (N : ℝ) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        have h1 : (j : ℕ).choose (k : ℕ) * (k : ℕ).factorial ≤ N ^ (k : ℕ) := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left j.2.le _)
        exact_mod_cast h1
      have hpow : ‖node i‖ ^ ((j : ℕ) - (k : ℕ)) ≤ max 1 ‖node i‖ ^ N :=
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
          (pow_le_pow_right₀ (le_max_left 1 _) ((Nat.sub_le _ _).trans j.2.le))
      exact mul_le_mul hch hpow (pow_nonneg (norm_nonneg _) _)
        (div_nonneg (pow_nonneg (Nat.cast_nonneg N) _) (Nat.cast_nonneg _))
    have hB_nonneg : 0 ≤ B :=
      mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg N) _) (Nat.cast_nonneg _))
        (pow_nonneg (le_trans zero_le_one (le_max_left 1 _)) _)
    have hsum_le : ∑ j : Fin N, ‖V (finSigmaFinEquiv ⟨i, k⟩) j‖ ^ 2 ≤ (N : ℝ) * B ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ sq_le_sq'
        (by linarith [norm_nonneg (V (finSigmaFinEquiv ⟨i, k⟩) j), hB_nonneg])
        (hentry j)).trans_eq (by simp)
    calc Real.sqrt (∑ j : Fin N, ‖V (finSigmaFinEquiv ⟨i, k⟩) j‖ ^ 2)
      _ ≤ Real.sqrt ((N : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (N : ℝ) * B := by
          rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hB_nonneg]
      _ = _ := by ring
  have hprod_le : ‖V.det‖ ≤ ∏ x : (i : Fin ((s + 1) * d)) × Fin (mult i),
      (Real.sqrt (N : ℝ) * ((N : ℝ) ^ (x.2 : ℕ) / ((x.2 : ℕ).factorial : ℝ)) *
        max 1 ‖node x.1‖ ^ N) :=
    hhad.trans (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) (fun x _ ↦ hrow_bound x))
  have hfactor :
      ∏ x : (i : Fin ((s + 1) * d)) × Fin (mult i),
        (Real.sqrt (N : ℝ) * ((N : ℝ) ^ (x.2 : ℕ) / ((x.2 : ℕ).factorial : ℝ)) *
          max 1 ‖node x.1‖ ^ N) =
      (Real.sqrt (N : ℝ)) ^ N *
      (∏ k ∈ Finset.range m, ((N : ℝ) ^ k / (k.factorial : ℝ))) ^ d *
      (∏ i : Fin d, max 1 ‖z i‖) ^ (N * (m + ∑ r : Fin s, pEmb r)) := by
    simp_rw [Finset.prod_mul_distrib, Fintype.prod_sigma]
    have h1 : (∏ i : Fin ((s + 1) * d), ∏ _k : Fin (mult i), Real.sqrt (N : ℝ)) =
        (Real.sqrt (N : ℝ)) ^ N := by
      simp [N, ← Finset.prod_pow_eq_pow_sum]
    have h2 : (∏ i : Fin ((s + 1) * d), ∏ k : Fin (mult i),
        ((N : ℝ) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ))) =
        (∏ k ∈ Finset.range m, ((N : ℝ) ^ k / (k.factorial : ℝ))) ^ d := by
      rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type, Fin.prod_univ_succ]
      have hzero : ∏ b : Fin d, ∏ k : Fin (mult (finProdFinEquiv (0, b))),
          ((N : ℝ) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) =
          (∏ k ∈ Finset.range m, ((N : ℝ) ^ k / (k.factorial : ℝ))) ^ d := by
        have hinner : ∀ b : Fin d, ∏ k : Fin (mult (finProdFinEquiv (0, b))),
            ((N : ℝ) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) =
            ∏ k ∈ Finset.range m, ((N : ℝ) ^ k / (k.factorial : ℝ)) := fun b ↦ by
          rw [Fin.prod_univ_eq_prod_range (fun k ↦ (N : ℝ) ^ k / (k.factorial : ℝ)), hmult0 b]
        simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsucc : ∀ r : Fin s, ∏ b : Fin d, ∏ k : Fin (mult (finProdFinEquiv (r.succ, b))),
          ((N : ℝ) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) = 1 := fun r ↦
        Finset.prod_eq_one fun b _ ↦ by
          rw [Fin.prod_univ_eq_prod_range (fun k ↦ (N : ℝ) ^ k / (k.factorial : ℝ)), hmultS r b]
          simp
      rw [hzero, Finset.prod_eq_one (fun r _ ↦ hsucc r), mul_one]
    have h3 : (∏ i : Fin ((s + 1) * d), ∏ _k : Fin (mult i), max 1 ‖node i‖ ^ N) =
        (∏ i : Fin d, max 1 ‖z i‖) ^ (N * (m + ∑ r : Fin s, pEmb r)) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type, Fin.prod_univ_succ]
      have hzero : ∏ b : Fin d, (max 1 ‖node (finProdFinEquiv (0, b))‖ ^ N) ^
          mult (finProdFinEquiv (0, b)) = (∏ i : Fin d, max 1 ‖z i‖) ^ (N * m) := by
        rw [← Finset.prod_pow]; congr 1; ext b
        simp only [hnode0, hmult0, ← pow_mul]
      have hsucc : ∏ r : Fin s, ∏ b : Fin d,
          (max 1 ‖node (finProdFinEquiv (r.succ, b))‖ ^ N) ^
          mult (finProdFinEquiv (r.succ, b)) =
          (∏ i : Fin d, max 1 ‖z i‖) ^ (N * ∑ r : Fin s, pEmb r) := by
        rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]; congr 1; ext r
        rw [← Finset.prod_pow]; congr 1; ext b
        have hmax_pow : max (1 : ℝ) (‖z b‖ ^ pEmb r) = (max 1 ‖z b‖) ^ pEmb r := by
          rcases le_total (1 : ℝ) ‖z b‖ with h1 | h1
          · rw [max_eq_right h1, max_eq_right (one_le_pow₀ h1)]
          · rw [max_eq_left h1, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h1)]
        simp only [hnodeS, hmultS, pow_one, norm_pow, hmax_pow, ← pow_mul, mul_comm (pEmb r) N]
      rw [hzero, hsucc, ← pow_add, ← mul_add]
    rw [h1, h2, h3]
  exact hfactor ▸ hprod_le

/-- **Cantor–Straus confluent Vandermonde master inequality**: for a nonzero non-cyclotomic
algebraic integer `α`, multiplicity `m ≥ 1`, and a finite set of primes `P` preserving the degree
of `α ^ p`, the confluent Vandermonde determinant on the conjugates of `α` (multiplicity `m`) and
of `α ^ p` for `p ∈ P` (multiplicity `1`) yields an explicit upper bound on `m * ∑_{p ∈ P} log p`
in terms of `log M(α)`. -/
theorem cantorStraus_master_inequality {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_deg : ∀ p ∈ P, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    (m : ℝ) * (∑ p ∈ P, Real.log (p : ℝ)) ≤
      (if m = 1 then 0 else ((m : ℝ) ^ 2 / 2) *
        Real.log (Real.exp 2 * ((m + P.card : ℕ) : ℝ) *
          ((minpoly ℚ α).natDegree : ℝ) / (m : ℝ))) +
      (((m + P.card : ℕ) : ℝ) / 2) *
        Real.log (((m + P.card : ℕ) : ℝ) * ((minpoly ℚ α).natDegree : ℝ)) +
      ((m + P.card : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ)) *
        Real.log (TauCeti.mahlerMeasure α) := by
  set f : ℤ[X] := minpoly ℤ α
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  set d : ℕ := (minpoly ℚ α).natDegree
  have hα_alg : IsAlgebraic ℚ α := hα.tower_top.isAlgebraic
  have hd_pos : 0 < d := minpoly.natDegree_pos hα.tower_top
  have hf_monic : f.Monic := minpoly.monic hα
  have hf_deg : f.natDegree = d := minpoly_int_natDegree_eq hα
  have hfC_monic : fC.Monic := hf_monic.map (Int.castRingHom ℂ)
  have hfC_nodup : fC.roots.Nodup := minpoly_int_roots_nodup hα
  have hfC_finset_card : fC.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hfC_nodup,
      (IsAlgClosed.splits fC).natDegree_eq_card_roots.symm,
      hf_monic.natDegree_map (Int.castRingHom ℂ), hf_deg]
  let eRoot : Fin d ≃ fC.roots.toFinset := (fC.roots.toFinset.equivFinOfCardEq hfC_finset_card).symm
  let z : Fin d → ℂ := fun i ↦ (eRoot i).1
  have hz_inj : Function.Injective z := fun i j h ↦ eRoot.injective (Subtype.ext h)
  have hz_mem_roots : ∀ i : Fin d, z i ∈ fC.roots := fun i ↦ Multiset.mem_toFinset.mp (eRoot i).2
  have hz_mem_rootSet : ∀ i : Fin d, z i ∈ (minpoly ℚ α).rootSet ℂ := fun i ↦ by
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hα.tower_top), ← minpoly_int_map_rat_eq hα]
    exact aeval_rat_of_eval_int_complex
      ((Polynomial.mem_roots hfC_monic.ne_zero).mp (hz_mem_roots i))
  have hfC_roots_eq : fC.roots = Finset.univ.val.map z := by
    refine (Multiset.Nodup.ext hfC_nodup (Finset.univ.nodup.map hz_inj)).mpr fun w ↦ ?_
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    exact ⟨fun hw ↦ ⟨eRoot.symm ⟨w, Multiset.mem_toFinset.mpr hw⟩, by simp [z]⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ hz_mem_roots i⟩
  have hM_eq : TauCeti.mahlerMeasure α = ∏ i : Fin d, max 1 ‖z i‖ := by
    rw [NumberField.mahlerMeasure_eq_minpoly_int hα,
      Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hfC_monic.leadingCoeff, norm_one,
      one_mul, hfC_roots_eq, Multiset.map_map]; rfl
  have hp_roots : ∀ p ∈ P,
      Function.Injective (fun i : Fin d ↦ z i ^ p) ∧
      ((minpoly ℤ (α ^ p)).map (Int.castRingHom ℂ)).roots =
        Finset.univ.val.map (fun i : Fin d ↦ z i ^ p) := by
    intro p hp
    set fp : ℤ[X] := minpoly ℤ (α ^ p)
    set fpC : ℂ[X] := fp.map (Int.castRingHom ℂ)
    have hfpC_nodup : fpC.roots.Nodup := minpoly_int_roots_nodup (hα.pow p)
    have hfpC_card : fpC.roots.toFinset.card = d := by
      rw [Multiset.toFinset_card_of_nodup hfpC_nodup,
        (IsAlgClosed.splits fpC).natDegree_eq_card_roots.symm,
        (minpoly.monic (hα.pow p)).natDegree_map (Int.castRingHom ℂ),
        minpoly_int_natDegree_eq (hα.pow p), hP_deg p hp]
    have hsub : fpC.roots.toFinset ⊆ Finset.univ.image (fun i : Fin d ↦ z i ^ p) := by
      intro w hw
      obtain ⟨z₀, hz₀, rfl⟩ := pow_roots_surj hα p (Multiset.mem_toFinset.mp hw)
      rw [hfC_roots_eq, Multiset.mem_map] at hz₀
      rcases hz₀ with ⟨i, _, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hcard_eq : (Finset.univ.image (fun i : Fin d ↦ z i ^ p)).card = Finset.univ.card :=
      le_antisymm Finset.card_image_le
        (by simpa [hfpC_card] using Finset.card_le_card hsub)
    have hinj : Function.Injective (fun i : Fin d ↦ z i ^ p) := fun i j hij ↦
      (Finset.card_image_iff.mp hcard_eq) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have heq_fs : fpC.roots.toFinset = Finset.univ.image (fun i : Fin d ↦ z i ^ p) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hfpC_card, hcard_eq]; simp)
    refine ⟨hinj, (Multiset.Nodup.ext hfpC_nodup (Finset.univ.nodup.map hinj)).mpr fun w ↦ ?_⟩
    rw [← Multiset.mem_toFinset, heq_fs]; simp
  -- Build confluent Vandermonde matrix on `Fin ((s + 1) * d)` nodes
  set s : ℕ := P.card
  let pEmb : Fin s ↪o ℕ := P.orderEmbOfFin rfl
  have hpEmb_mem : ∀ r : Fin s, pEmb r ∈ P := fun r ↦ P.orderEmbOfFin_mem rfl r
  let node : Fin ((s + 1) * d) → ℂ := fun x ↦
    match (finProdFinEquiv.symm x).1 with
    | ⟨0, _⟩ => z (finProdFinEquiv.symm x).2
    | ⟨r + 1, _⟩ => z (finProdFinEquiv.symm x).2 ^ pEmb ⟨r, by omega⟩
  let mult : Fin ((s + 1) * d) → ℕ := fun x ↦
    if (finProdFinEquiv.symm x).1.1 = 0 then m else 1
  have hnode0 : ∀ b : Fin d, node (finProdFinEquiv (0, b)) = z b := fun b ↦ by
    dsimp only [node]; rw [Equiv.symm_apply_apply]; rfl
  have hnodeS : ∀ (r : Fin s) (b : Fin d), node (finProdFinEquiv (r.succ, b)) = z b ^ pEmb r :=
    fun r b ↦ by dsimp only [node]; rw [Equiv.symm_apply_apply]; rfl
  have hmult0 : ∀ b : Fin d, mult (finProdFinEquiv (0, b)) = m := fun b ↦ by
    dsimp only [mult]; rw [Equiv.symm_apply_apply]; simp
  have hmultS : ∀ (r : Fin s) (b : Fin d), mult (finProdFinEquiv (r.succ, b)) = 1 := fun r b ↦ by
    dsimp only [mult]; rw [Equiv.symm_apply_apply]; simp
  have hN_eq : ∑ x : Fin ((s + 1) * d), mult x = (m + s) * d := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Fin.sum_univ_succ]
    simp only [hmult0, hmultS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    ring
  set N : ℕ := ∑ x : Fin ((s + 1) * d), mult x
  have hN_pos : 0 < N := by rw [hN_eq]; exact Nat.mul_pos (by omega) hd_pos
  set V : Matrix (Fin N) (Fin N) ℂ := Matrix.confluentVandermonde node mult
  -- Lower bound on ‖V.det‖
  let blk (a₁ a₂ : Fin (s + 1)) : ℝ :=
    ∏ b₁ : Fin d, ∏ b₂ : Fin d,
      ‖if a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) then
        (node (finProdFinEquiv (a₂, b₂)) - node (finProdFinEquiv (a₁, b₁))) ^
          (mult (finProdFinEquiv (a₁, b₁)) * mult (finProdFinEquiv (a₂, b₂)))
      else 1‖
  have hdet_eq_blk : ‖V.det‖ = ∏ a₁ : Fin (s + 1), ∏ a₂ : Fin (s + 1), blk a₁ a₂ := by
    rw [Matrix.det_confluentVandermonde, norm_prod]
    simp_rw [norm_prod]
    rw [← Equiv.prod_comp finProdFinEquiv]
    simp_rw [← Equiv.prod_comp finProdFinEquiv]
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_prod_type]
    have hlt_iff : ∀ (a₁ a₂ : Fin (s + 1)) (b₁ b₂ : Fin d),
        finProdFinEquiv (a₁, b₁) < finProdFinEquiv (a₂, b₂) ↔
          a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) := by
      intro a₁ a₂ b₁ b₂
      change b₁.1 + d * a₁.1 < b₂.1 + d * a₂.1 ↔ a₁.1 < a₂.1 ∨ (a₁ = a₂ ∧ b₁.1 < b₂.1)
      constructor
      · intro h
        by_cases ha : a₁.1 < a₂.1
        · exact Or.inl ha
        · have ha_eq : a₁.1 = a₂.1 := by
            by_contra hne
            have : a₂.1 + 1 ≤ a₁.1 := by omega
            nlinarith [b₂.2]
          exact Or.inr ⟨Fin.ext ha_eq, by nlinarith⟩
      · rintro (ha | ⟨rfl, hb⟩)
        · have : a₁.1 + 1 ≤ a₂.1 := ha; nlinarith [b₁.2]
        · omega
    congr 1; ext a₁
    rw [Finset.prod_comm]
    congr 1; ext a₂; congr 1; ext b₁; congr 1; ext b₂
    simp only [hlt_iff]
  have hdet_lower : ∏ r : Fin s, ((pEmb r : ℝ) ^ (d * m)) ≤ ‖V.det‖ := by
    rw [hdet_eq_blk, Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ]
    have hB00 : (1 : ℝ) ≤ blk 0 0 := by
      have heq : blk 0 0 =
          (∏ b₁ : Fin d, ∏ b₂ : Fin d, if b₁ < b₂ then ‖z b₂ - z b₁‖ else 1) ^ (m * m) := by
        simp only [blk, ← Finset.prod_pow, lt_self_iff_false, true_and, false_or, hnode0, hmult0]
        congr 1; ext b₁; congr 1; ext b₂; split_ifs <;> simp [norm_pow]
      rw [heq]
      exact one_le_pow₀ (one_le_prod_sub_of_monic_int_roots hf_monic hz_inj hfC_roots_eq)
    have hB0r : ∀ r : Fin s, ((pEmb r : ℝ) ^ (d * m)) ≤ blk 0 r.succ := by
      intro r
      set p := pEmb r
      have hp_prime : p.Prime := hP_prime p (hpEmb_mem r)
      have hres_norm : ∏ b₁ : Fin d, ∏ b₂ : Fin d, ‖z b₂ ^ p - z b₁‖ =
          ‖((f.resultant (f.comp (X ^ p)) f.natDegree (f.natDegree * p) : ℤ) : ℂ)‖ := by
        rw [Polynomial.resultant_comp_X_pow_eq_prod_roots_sub hf_monic p, hfC_roots_eq,
          Finset.prod_comm, ← Polynomial.multiset_prod_map_prod (Finset.univ.val.map z)
            (Finset.univ.val.map z) (fun a b ↦ a ^ p - b),
          norm_multiset_prod, Multiset.map_map, Multiset.map_map]
        change ∏ b₂ : Fin d, ∏ b₁ : Fin d, ‖z b₂ ^ p - z b₁‖ =
          ∏ b₂ : Fin d, ‖((Finset.univ.val.map z).map fun b ↦ z b₂ ^ p - b).prod‖
        congr 1; ext b₂; rw [norm_multiset_prod, Multiset.map_map, Multiset.map_map]; rfl
      have hres_ne : f.resultant (f.comp (X ^ p)) f.natDegree (f.natDegree * p) ≠ 0 := by
        intro hzero
        have hpos : 0 < ∏ b₁ : Fin d, ∏ b₂ : Fin d, ‖z b₂ ^ p - z b₁‖ :=
          Finset.prod_pos fun b₁ _ ↦ Finset.prod_pos fun b₂ _ ↦ norm_pos_iff.mpr <|
            sub_ne_zero.mpr <| by
              simpa using NumberField.not_pow_eq_pow_of_mem_rootSet_of_not_rootOfUnity
                hα_alg h0 hnot (m := p) (n := 1) hp_prime.ne_one
                (hz_mem_rootSet b₂) (hz_mem_rootSet b₁)
        exact hpos.ne' (by rw [hres_norm, hzero, Int.cast_zero, norm_zero])
      have hdvd := Polynomial.prime_pow_dvd_resultant_comp_X_pow f hp_prime
      have hge_pd : (p : ℝ) ^ d ≤
          ‖((f.resultant (f.comp (X ^ p)) f.natDegree (f.natDegree * p) : ℤ) : ℂ)‖ := by
        rw [Complex.norm_intCast, ← hf_deg]
        have hnat := Nat.le_of_dvd (Int.natAbs_pos.mpr hres_ne) (Int.natAbs_dvd_natAbs.mpr hdvd)
        have hcast : (((p : ℤ) ^ f.natDegree).natAbs : ℝ) ≤
            ((f.resultant (f.comp (X ^ p)) f.natDegree (f.natDegree * p)).natAbs : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [Int.natAbs_pow, ← Int.cast_abs, Int.natCast_natAbs] using hcast
      have hblk_eq : blk 0 r.succ = (∏ b₁ : Fin d, ∏ b₂ : Fin d, ‖z b₂ ^ p - z b₁‖) ^ m := by
        simp only [blk, ← Finset.prod_pow, Fin.succ_pos, true_or, ↓reduceIte, hnode0, hnodeS,
          hmult0, hmultS, mul_one, norm_pow, p]
      rw [hblk_eq, hres_norm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hge_pd m
    have hBr0 : ∀ r : Fin s, blk r.succ 0 = 1 := fun r ↦ by
      simp [blk, Fin.succ_ne_zero]
    have hBrr : ∀ r₁ r₂ : Fin s, (1 : ℝ) ≤ blk r₁.succ r₂.succ := by
      intro r₁ r₂
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · set p₁ := pEmb r₁
        set p₂ := pEmb r₂
        set fp₁ : ℤ[X] := minpoly ℤ (α ^ p₁)
        set fp₂ : ℤ[X] := minpoly ℤ (α ^ p₂)
        have hm₁ : fp₁.Monic := minpoly.monic (hα.pow p₁)
        have hm₂ : fp₂.Monic := minpoly.monic (hα.pow p₂)
        have hres_eq : ∏ b₁ : Fin d, ∏ b₂ : Fin d, ‖z b₂ ^ p₂ - z b₁ ^ p₁‖ =
            ‖((fp₁.resultant fp₂ : ℤ) : ℂ)‖ := by
          have hmap : ((fp₁.resultant fp₂ : ℤ) : ℂ) =
              (fp₁.map (Int.castRingHom ℂ)).resultant (fp₂.map (Int.castRingHom ℂ)) := by
            have hd₁ := hm₁.natDegree_map (Int.castRingHom ℂ)
            have hd₂ := hm₂.natDegree_map (Int.castRingHom ℂ)
            change ((fp₁.resultant fp₂ fp₁.natDegree fp₂.natDegree : ℤ) : ℂ) =
              (fp₁.map (Int.castRingHom ℂ)).resultant (fp₂.map (Int.castRingHom ℂ))
                (fp₁.map (Int.castRingHom ℂ)).natDegree (fp₂.map (Int.castRingHom ℂ)).natDegree
            rw [hd₁, hd₂]
            exact (Polynomial.resultant_map_map fp₁ fp₂ fp₁.natDegree fp₂.natDegree
              (Int.castRingHom ℂ)).symm
          rw [hmap, Polynomial.resultant_eq_prod_roots_sub _ _
            (hm₁.map (Int.castRingHom ℂ)) (hm₂.map (Int.castRingHom ℂ))
            (IsAlgClosed.splits _) (IsAlgClosed.splits _),
            norm_multiset_prod, Multiset.map_map,
            (hp_roots p₁ (hpEmb_mem r₁)).2, (hp_roots p₂ (hpEmb_mem r₂)).2]
          simp only [Function.comp_def]
          rw [← Polynomial.multiset_prod_map_prod _ _ (fun a b ↦ ‖a - b‖), Multiset.map_map]
          change ∏ b₁ : Fin d, ∏ b₂ : Fin d, ‖z b₂ ^ p₂ - z b₁ ^ p₁‖ =
            ∏ b₁ : Fin d, ((Finset.univ.val.map fun i ↦ z i ^ p₂).map
              fun b ↦ ‖z b₁ ^ p₁ - b‖).prod
          congr 1; ext b₁; rw [Multiset.map_map]
          change ∏ b₂ : Fin d, ‖z b₂ ^ p₂ - z b₁ ^ p₁‖ = ∏ b₂ : Fin d, ‖z b₁ ^ p₁ - z b₂ ^ p₂‖
          congr 1; ext b₂; exact norm_sub_rev _ _
        have hres_ne : fp₁.resultant fp₂ ≠ 0 := by
          intro hzero
          have hpos : 0 < ∏ b₁ : Fin d, ∏ b₂ : Fin d, ‖z b₂ ^ p₂ - z b₁ ^ p₁‖ :=
            Finset.prod_pos fun b₁ _ ↦ Finset.prod_pos fun b₂ _ ↦ norm_pos_iff.mpr <|
              sub_ne_zero.mpr (NumberField.not_pow_eq_pow_of_mem_rootSet_of_not_rootOfUnity
                hα_alg h0 hnot (pEmb.strictMono hlt).ne' (hz_mem_rootSet b₂) (hz_mem_rootSet b₁))
          exact hpos.ne' (by rw [hres_eq, hzero, Int.cast_zero, norm_zero])
        have hblk_eq : blk r₁.succ r₂.succ =
            ∏ b₁ : Fin d, ∏ b₂ : Fin d, ‖z b₂ ^ p₂ - z b₁ ^ p₁‖ := by
          simp only [blk, Fin.succ_lt_succ_iff.mpr hlt, true_or, ↓reduceIte, hnodeS, hmultS,
            mul_one, pow_one, p₁, p₂]
        rw [hblk_eq, hres_eq, Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hres_ne
      · have hblk_eq : blk r₁.succ r₁.succ =
            ∏ b₁ : Fin d, ∏ b₂ : Fin d,
              if b₁ < b₂ then ‖z b₂ ^ pEmb r₁ - z b₁ ^ pEmb r₁‖ else 1 := by
          simp only [blk, lt_self_iff_false, true_and, false_or, hnodeS, hmultS, mul_one, pow_one]
          congr 1; ext b₁; congr 1; ext b₂; split_ifs <;> simp
        rw [hblk_eq]
        exact one_le_prod_sub_of_monic_int_roots (minpoly.monic (hα.pow (pEmb r₁)))
          (hp_roots (pEmb r₁) (hpEmb_mem r₁)).1 (hp_roots (pEmb r₁) (hpEmb_mem r₁)).2
      · have hfalse : ¬ (r₁.succ < r₂.succ) ∧ r₁.succ ≠ r₂.succ :=
          ⟨not_lt.mpr (Fin.succ_le_succ_iff.mpr hgt.le), fun h ↦ hgt.ne' (Fin.succ_injective _ h)⟩
        simp [blk, hfalse]
    have hB0r_prod : ∏ r : Fin s, ((pEmb r : ℝ) ^ (d * m)) ≤ ∏ r : Fin s, blk 0 r.succ :=
      Finset.prod_le_prod₀ (fun r _ ↦ by positivity) (fun r _ ↦ hB0r r)
    have hBrr_prod : (1 : ℝ) ≤ ∏ r₁ : Fin s, (blk r₁.succ 0 * ∏ r₂ : Fin s, blk r₁.succ r₂.succ) :=
      Finset.one_le_prod₀ fun r₁ _ ↦ by
        rw [hBr0 r₁, one_mul]; exact Finset.one_le_prod₀ fun r₂ _ ↦ hBrr r₁ r₂
    calc ∏ r : Fin s, ((pEmb r : ℝ) ^ (d * m))
      _ = 1 * (∏ r : Fin s, ((pEmb r : ℝ) ^ (d * m))) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hB00 hB0r_prod (by positivity) (by positivity))
          hBrr_prod zero_le_one (by positivity)
  -- Upper bound on ‖V.det‖ via Hadamard row bound
  have hdet_upper : ‖V.det‖ ≤
      (Real.sqrt (N : ℝ)) ^ N *
      (∏ k ∈ Finset.range m, ((N : ℝ) ^ k / (k.factorial : ℝ))) ^ d *
      (TauCeti.mahlerMeasure α) ^ (N * (m + ∑ r : Fin s, pEmb r)) := by
    rw [hM_eq]
    exact confluentVandermonde_hadamard_bound z pEmb
  -- Take logarithms of `hdet_lower ≤ hdet_upper` and divide by `d > 0`
  have hlhs_pos : 0 < ∏ r : Fin s, ((pEmb r : ℝ) ^ (d * m)) :=
    Finset.prod_pos fun r _ ↦ by
      have hp := (hP_prime (pEmb r) (hpEmb_mem r)).pos; positivity
  have hlog_le := Real.log_le_log hlhs_pos (hdet_lower.trans hdet_upper)
  have hM_pos : 0 < TauCeti.mahlerMeasure α :=
    lt_trans zero_lt_one (NumberField.one_lt_mahlerMeasure_of_not_rootOfUnity hα h0 hnot)
  have hprod_fact_pos : 0 < ∏ k ∈ Finset.range m, ((N : ℝ) ^ k / (k.factorial : ℝ)) :=
    Finset.prod_pos fun k _ ↦ by positivity
  have hsum_emb : ∀ g : ℕ → ℝ, ∑ r : Fin s, g (pEmb r) = ∑ p ∈ P, g p := fun g ↦
    Finset.sum_nbij (fun r ↦ pEmb r) (fun r _ ↦ hpEmb_mem r)
      (fun _ _ _ _ h ↦ pEmb.injective h)
      (fun p hp ↦ by
        have hr : p ∈ Set.range pEmb := by rw [Finset.range_orderEmbOfFin]; exact hp
        rcases hr with ⟨r, rfl⟩; exact ⟨r, Finset.mem_univ r, rfl⟩)
      (fun _ _ ↦ rfl)
  have hlog_lhs : Real.log (∏ r : Fin s, ((pEmb r : ℝ) ^ (d * m))) =
      (d : ℝ) * ((m : ℝ) * ∑ p ∈ P, Real.log (p : ℝ)) := by
    rw [Real.log_prod fun r _ ↦ by
      have hp := (hP_prime (pEmb r) (hpEmb_mem r)).pos; positivity]
    simp_rw [Real.log_pow, Nat.cast_mul, mul_assoc, ← Finset.mul_sum]
    rw [hsum_emb (fun p ↦ Real.log (p : ℝ))]
  have hN_cast : (N : ℝ) = ((m + s : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hN_eq
  have hsumP_cast : ((∑ r : Fin s, pEmb r : ℕ) : ℝ) = ∑ p ∈ P, (p : ℝ) := by
    rw [Nat.cast_sum, hsum_emb (fun p ↦ (p : ℝ))]
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
  have hlog_rhs :
      Real.log ((Real.sqrt (N : ℝ)) ^ N *
        (∏ k ∈ Finset.range m, ((N : ℝ) ^ k / (k.factorial : ℝ))) ^ d *
        (TauCeti.mahlerMeasure α) ^ (N * (m + ∑ r : Fin s, pEmb r))) =
      (d : ℝ) * ((∑ k ∈ Finset.range m, Real.log ((N : ℝ) ^ k / (k.factorial : ℝ))) +
        (((m + s : ℕ) : ℝ) / 2) * Real.log (N : ℝ) +
        ((m + s : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ)) *
          Real.log (TauCeti.mahlerMeasure α)) := by
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hsqrtN_pos.ne') (pow_ne_zero _ hprod_fact_pos.ne'))
        (pow_ne_zero _ hM_pos.ne'),
      Real.log_mul (pow_ne_zero _ hsqrtN_pos.ne') (pow_ne_zero _ hprod_fact_pos.ne'),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_sqrt (Nat.cast_nonneg N),
      Real.log_prod (fun k _ ↦ div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN_pos.ne'))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))),
      Nat.cast_mul, Nat.cast_add, hsumP_cast, hN_cast]
    ring
  rw [hlog_lhs, hlog_rhs] at hlog_le
  have hdiv := le_of_mul_le_mul_left hlog_le (Nat.cast_pos.mpr hd_pos)
  have hfact_bound : ∑ k ∈ Finset.range m,
      Real.log ((((m + s : ℕ) : ℝ) * (d : ℝ)) ^ k / (k.factorial : ℝ)) ≤
      if m = 1 then 0 else ((m : ℝ) ^ 2 / 2) *
        Real.log (Real.exp 2 * ((m + s : ℕ) : ℝ) * (d : ℝ) / (m : ℝ)) := by
    split_ifs with hm1
    · rw [hm1]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, Real.log_one, le_refl]
    · have hNm : m ≤ N := by
        rw [hN_eq]; exact (Nat.le_add_right m s).trans (Nat.le_mul_of_pos_right _ hd_pos)
      have hb := sum_log_pow_div_factorial_le (by omega : 2 ≤ m) hNm
      rwa [hN_cast, ← mul_assoc] at hb
  rw [hN_cast] at hdiv
  linarith

end PaperLib.NumberField
