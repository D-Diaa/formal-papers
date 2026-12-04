module

public import PaperLib.Algebra.Polynomial.DerivativeSplits
public import PaperLib.Analysis.Polynomial.HyperbolicPolynomial.Basic
public import PaperLib.Probability.FiniteFreeProbability.Basic
public import PaperLib.Probability.FiniteFreeProbability.Cumulants
public import PaperLib.Probability.FiniteFreeProbability.HermiteRoots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.Probability.FiniteFreeProbability.RealRoots
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root Entropy, Discriminant Scaling, and the Finite Free Entropy Power Conjecture

Develops the discriminant and entropy foundations for finite free additive convolution:

1. **Discriminant of real-rooted polynomials** (`Polynomial.discr_eq_prod_sortedRoots_sub_sq`,
   `Polynomial.discr_pos_of_splits_nodup`, `Polynomial.discr_pos_iff_nodup_of_splits`,
   `Polynomial.roots_comp_X_sub_C`, `Polynomial.discr_dilate`): expressions and root/dilation
   scaling of `p.discr` via sorted real roots (reusing `Polynomial.discr_nonneg_of_splits` and
   `Polynomial.discr_comp_X_sub_C` from `PaperLib.Algebra.Polynomial.DerivativeSplits`).
2. **Polynomial root entropy** (`Polynomial.rootEntropy`,
   `Polynomial.exp_two_mul_rootEntropy_eq_discr_rpow`, `Polynomial.rootEntropy_comp_X_sub_C`,
   `Polynomial.rootEntropy_dilate`): `h(p) = (1 / binom(d, 2)) ∑_{i < j} log |λ_i - λ_j|` and
   the entropy-power identity `exp (2 * h(p)) = Dis(p)^{1 / binom(d, 2)}` for simple real roots.
3. **Generalized Hermite polynomials, quadratic equality, and the entropy power conjecture**
   (`Polynomial.IsGeneralizedHermite`, `Polynomial.discr_finiteFreeAddConv_two`,
   `Polynomial.finiteFreeEntropyPower_equality_degree_two`,
   `Polynomial.finiteFreeEntropyPower_equality_generalizedHermite`,
   `Polynomial.FiniteFreeEntropyPowerConjectureAt`, `Polynomial.FiniteFreeEntropyPowerConjecture`,
   `Polynomial.finiteFreeEntropyPowerConjectureAt_two`): exact equality at `d = 2` and for
   generalized Hermite laws in every degree `d ≥ 2`, together with the open finite free entropy
   power conjecture.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

/-! ### 1. Discriminant formulas, translations, and dilations for real-rooted polynomials -/

section DiscriminantScaling

private lemma prod_fin_list_eq_list_prod {α β : Type*} [CommMonoid β] (f : α → β)
    (l : List α) :
    (∏ i : Fin l.length, f l[i.val]) = (l.map f).prod := by
  have h : ∀ (n : ℕ) (m : List α) (hm : m.length = n),
      (∏ i : Fin n, f (m[i.val]'(hm.symm ▸ i.isLt))) = (m.map f).prod := by
    intro n
    induction n with
    | zero =>
      intro m hm
      cases m with
      | nil => simp
      | cons _ _ => simp at hm
    | succ n ih =>
      intro m hm
      cases m with
      | nil => simp at hm
      | cons a t =>
        rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons]
        exact congrArg (f a * ·) (ih t (Nat.succ.inj hm))
  exact h l.length l rfl

private lemma sum_Ioi_card_eq_choose_two (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))) = Finset.univ.map (Fin.succEmb n) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Fin.coe_succEmb, true_and]
      constructor
      · intro hj
        refine ⟨j.pred (ne_of_gt hj), ?_⟩
        exact Fin.succ_pred j _
      · rintro ⟨k, rfl⟩
        exact Fin.succ_pos k
    have hsucc : ∀ i : Fin n,
        Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := fun i ↦ by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Fin.coe_succEmb]
      constructor
      · intro hj
        have hj0 : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hj)
        refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
        exact Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using hj)
      · rintro ⟨k, hk, rfl⟩
        exact Fin.succ_lt_succ_iff.mpr hk
    rw [h0, Finset.card_map, Finset.card_fin]
    have hsum : (∑ i : Fin n, (Finset.Ioi i.succ).card) = n.choose 2 := by
      rw [← ih]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsucc i, Finset.card_map]
    rw [hsum, Nat.choose_succ_succ n 1, Nat.choose_one_right]

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  rcases heven with ⟨k, hk⟩
  omega

private lemma prod_sortedRoots_X_sub_C {p : ℝ[X]} (hp : p.Monic) (hps : p.Splits) :
    p = ∏ i : Fin (PaperLib.Polynomial.sortedRootsAsc p).length,
      (X - C ((PaperLib.Polynomial.sortedRootsAsc p)[i.val])) := by
  have h1 := hps.eq_prod_roots
  rw [hp.leadingCoeff, C_1, one_mul, ← PaperLib.Polynomial.coe_sortedRootsAsc p,
    Multiset.map_coe, Multiset.prod_coe, ← prod_fin_list_eq_list_prod] at h1
  exact h1

/-- Explicit product formula for the discriminant of a monic splitting polynomial over `ℝ` in terms
of its sorted roots. -/
theorem discr_eq_prod_sortedRoots_sub_sq {p : ℝ[X]} (hp : p.Monic) (hps : p.Splits) :
    p.discr =
      ∏ i : Fin (PaperLib.Polynomial.sortedRootsAsc p).length,
        ∏ j ∈ Finset.Ioi i,
          ((PaperLib.Polynomial.sortedRootsAsc p)[i.val] -
            (PaperLib.Polynomial.sortedRootsAsc p)[j.val]) ^ 2 := by
  conv_lhs => rw [prod_sortedRoots_X_sub_C hp hps]
  exact discr_prod_X_sub_C _

/-- Every monic real-rooted polynomial with simple roots (`p.roots.Nodup`) has strictly positive
discriminant. -/
theorem discr_pos_of_splits_nodup {p : ℝ[X]} (hp : p.Monic) (hps : p.Splits)
    (hnd : p.roots.Nodup) : 0 < p.discr := by
  rw [discr_eq_prod_sortedRoots_sub_sq hp hps]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  have hr_nd : (PaperLib.Polynomial.sortedRootsAsc p).Nodup := by
    rwa [← Multiset.coe_nodup, PaperLib.Polynomial.coe_sortedRootsAsc]
  have hij : i.val ≠ j.val := Fin.val_ne_of_ne (ne_of_lt (Finset.mem_Ioi.mp hj))
  have hne : (PaperLib.Polynomial.sortedRootsAsc p)[i.val] ≠
      (PaperLib.Polynomial.sortedRootsAsc p)[j.val] :=
    fun heq ↦ hij (hr_nd.getElem_inj_iff.mp heq)
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)

/-- For a monic real-rooted polynomial `p : ℝ[X]`, `0 < p.discr` if and only if `p` has simple
roots (`p.roots.Nodup`). -/
theorem discr_pos_iff_nodup_of_splits {p : ℝ[X]} (hp : p.Monic) (hps : p.Splits) :
    0 < p.discr ↔ p.roots.Nodup := by
  constructor
  · intro hpos
    have hsep : p.Separable := hp.discr_ne_zero_iff.mp hpos.ne'
    exact Polynomial.nodup_roots hsep
  · exact discr_pos_of_splits_nodup hp hps

/-- Translation invariance of roots for monic real-rooted polynomials:
`(p.comp (X - C c)).roots = p.roots.map (· + c)`. -/
theorem roots_comp_X_sub_C {p : ℝ[X]} (hp : p.Monic) (hps : p.Splits) (c : ℝ) :
    (p.comp (X - C c)).roots = p.roots.map (· + c) := by
  have hprod := hps.eq_prod_roots
  rw [hp.leadingCoeff, C_1, one_mul] at hprod
  have hcomp : p.comp (X - C c) = ((p.roots.map (· + c)).map fun r ↦ X - C r).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp only [Function.comp_apply, sub_comp, X_comp, C_comp, C_add]
    ring
  rw [hcomp, roots_multiset_prod_X_sub_C]

/-- Degree-`d` dilation scales the discriminant of a monic real-rooted degree-`d` polynomial by
`a ^ (d * (d - 1))`. -/
theorem discr_dilate {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hps : p.Splits) (a : ℝ) :
    (dilate d a p).discr = a ^ (d * (d - 1)) * p.discr := by
  set r := PaperLib.Polynomial.sortedRootsAsc p
  have hr_len : r.length = d := by
    rw [PaperLib.Polynomial.length_sortedRootsAsc, ← hps.natDegree_eq_card_roots, hd]
  have hdil : dilate d a p = ∏ i : Fin r.length, (X - C (a * r[i.val])) := by
    have h1 := dilate_eq_prod_roots hp hd (hps.natDegree_eq_card_roots.symm.trans hd) a
    rw [← PaperLib.Polynomial.coe_sortedRootsAsc p,
      Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe, List.map_map] at h1
    simp only [Function.comp_def] at h1
    rw [← prod_fin_list_eq_list_prod (fun x ↦ X - C (a * x)) r] at h1
    exact h1
  rw [hdil, discr_prod_X_sub_C, discr_eq_prod_sortedRoots_sub_sq hp hps]
  have hexp : ∀ i : Fin r.length, ∀ j : Fin r.length,
      (a * r[i.val] - a * r[j.val]) ^ 2 = a ^ 2 * (r[i.val] - r[j.val]) ^ 2 :=
    fun i j ↦ by ring
  have hsplit : (∏ i : Fin r.length, ∏ j ∈ Finset.Ioi i,
        (a * r[i.val] - a * r[j.val]) ^ 2) =
      (∏ i : Fin r.length, ∏ _j ∈ Finset.Ioi i, a ^ 2) *
        (∏ i : Fin r.length, ∏ j ∈ Finset.Ioi i, (r[i.val] - r[j.val]) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ hexp i j
  rw [hsplit]
  congr 1
  simp only [Finset.prod_const, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    sum_Ioi_card_eq_choose_two, hr_len, two_mul_choose_two]

end DiscriminantScaling

/-! ### 2. Polynomial root entropy -/

section RootEntropy

/-- The polynomial root entropy `h(p) = (1 / binom(d, 2)) ∑_{i < j} log |λ_i(p) - λ_j(p)|` of a
polynomial `p : ℝ[X]` (guarded to `0` when `p.natDegree < 2`). -/
@[expose] def rootEntropy (p : ℝ[X]) : ℝ :=
  if p.natDegree < 2 then 0
  else
    let r := PaperLib.Polynomial.sortedRootsAsc p
    (1 / ((p.natDegree.choose 2 : ℕ) : ℝ)) *
      ∑ i : Fin r.length, ∑ j ∈ Finset.Ioi i, Real.log |r[i.val] - r[j.val]|

/-- Definitional unfolding of `Polynomial.rootEntropy`. -/
theorem rootEntropy_def (p : ℝ[X]) :
    rootEntropy p =
      if p.natDegree < 2 then 0
      else
        let r := PaperLib.Polynomial.sortedRootsAsc p
        (1 / ((p.natDegree.choose 2 : ℕ) : ℝ)) *
          ∑ i : Fin r.length, ∑ j ∈ Finset.Ioi i, Real.log |r[i.val] - r[j.val]| := rfl

@[simp]
theorem rootEntropy_eq_zero_of_natDegree_lt_two {p : ℝ[X]} (hp : p.natDegree < 2) :
    rootEntropy p = 0 := by
  simp [rootEntropy_def, hp]

/-- Entropy-power identity: for a monic real-rooted polynomial `p : ℝ[X]` of degree `d ≥ 2` with
simple roots, `exp (2 * rootEntropy p) = p.discr ^ (1 / (d.choose 2 : ℝ))`. -/
theorem exp_two_mul_rootEntropy_eq_discr_rpow {p : ℝ[X]} (hp : p.Monic) (hd : 2 ≤ p.natDegree)
    (hps : p.Splits) (hnd : p.roots.Nodup) :
    Real.exp (2 * rootEntropy p) =
      p.discr ^ (1 / ((p.natDegree.choose 2 : ℕ) : ℝ)) := by
  set r := PaperLib.Polynomial.sortedRootsAsc p
  have hr_nd : r.Nodup := by
    rwa [← Multiset.coe_nodup, PaperLib.Polynomial.coe_sortedRootsAsc]
  have hne : ∀ i : Fin r.length, ∀ j ∈ Finset.Ioi i, (r[i.val] - r[j.val]) ^ 2 ≠ 0 := by
    intro i j hj
    have hij : i.val ≠ j.val := Fin.val_ne_of_ne (ne_of_lt (Finset.mem_Ioi.mp hj))
    have hdiff : r[i.val] ≠ r[j.val] := fun h ↦ hij (hr_nd.getElem_inj_iff.mp h)
    exact pow_ne_zero 2 (sub_ne_zero.mpr hdiff)
  have hprod_ne : ∀ i : Fin r.length,
      (∏ j ∈ Finset.Ioi i, (r[i.val] - r[j.val]) ^ 2) ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hne i j hj
  have hdiscr_pos : 0 < p.discr := discr_pos_of_splits_nodup hp hps hnd
  rw [Real.rpow_def_of_pos hdiscr_pos]
  congr 1
  have hnot : ¬(p.natDegree < 2) := by omega
  rw [rootEntropy_def, ite_eq_right hnot, discr_eq_prod_sortedRoots_sub_sq hp hps]
  have hlog_outer :
      Real.log (∏ i : Fin r.length, ∏ j ∈ Finset.Ioi i, (r[i.val] - r[j.val]) ^ 2) =
        ∑ i : Fin r.length, Real.log (∏ j ∈ Finset.Ioi i, (r[i.val] - r[j.val]) ^ 2) :=
    Real.log_prod fun i _ ↦ hprod_ne i
  have hlog_inner : ∀ i : Fin r.length,
      Real.log (∏ j ∈ Finset.Ioi i, (r[i.val] - r[j.val]) ^ 2) =
        ∑ j ∈ Finset.Ioi i, 2 * Real.log |r[i.val] - r[j.val]| := fun i ↦ by
    rw [Real.log_prod fun j hj ↦ hne i j hj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← sq_abs, Real.log_pow, Nat.cast_ofNat]
  rw [hlog_outer]
  simp_rw [hlog_inner, ← Finset.mul_sum]
  ring

/-- Translation invariance of polynomial root entropy for simple-rooted monic polynomials of
degree at least `2`. -/
theorem rootEntropy_comp_X_sub_C {p : ℝ[X]} (hp : p.Monic) (hd : 2 ≤ p.natDegree)
    (hps : p.Splits) (hnd : p.roots.Nodup) (c : ℝ) :
    rootEntropy (p.comp (X - C c)) = rootEntropy p := by
  have hp_c : (p.comp (X - C c)).Monic := hp.comp (monic_X_sub_C c) (by simp)
  have hd_c : (p.comp (X - C c)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  have hps_c : (p.comp (X - C c)).Splits := hps.comp_X_sub_C c
  have hnd_c : (p.comp (X - C c)).roots.Nodup := by
    rw [roots_comp_X_sub_C hp hps c]
    exact hnd.map (add_left_injective c)
  have hexp : Real.exp (2 * rootEntropy (p.comp (X - C c))) = Real.exp (2 * rootEntropy p) := by
    rw [exp_two_mul_rootEntropy_eq_discr_rpow hp_c (by omega) hps_c hnd_c,
      exp_two_mul_rootEntropy_eq_discr_rpow hp hd hps hnd,
      discr_comp_X_sub_C p c, hd_c]
  linarith [Real.exp_injective hexp]

/-- Dilation scaling of polynomial root entropy: for `a ≠ 0` and a monic real-rooted polynomial `p`
of degree `d ≥ 2` with simple roots, `h(D_a p) = h(p) + log |a|`. -/
theorem rootEntropy_dilate {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hps : p.Splits) (hnd : p.roots.Nodup) {a : ℝ} (ha : a ≠ 0) :
    rootEntropy (dilate d a p) = rootEntropy p + Real.log |a| := by
  have hpd_monic : (dilate d a p).Monic := dilate_monic hp hd a
  have hpd_deg : (dilate d a p).natDegree = d := natDegree_dilate hp hd a
  have hcard : p.roots.card = d := hps.natDegree_eq_card_roots.symm.trans hd
  have hpd_roots : (dilate d a p).roots = p.roots.map (a * ·) := roots_dilate hp hd hcard a
  have hpd_splits : (dilate d a p).Splits := by
    refine splits_iff_card_roots.mpr ?_
    rw [hpd_roots, Multiset.card_map, hcard, hpd_deg]
  have hpd_nd : (dilate d a p).roots.Nodup := by
    rw [hpd_roots]
    exact hnd.map (mul_right_injective₀ ha)
  have hdiscr_pos : 0 < p.discr := discr_pos_of_splits_nodup hp hps hnd
  have hc_pos : (0 : ℝ) < (d.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hd2
  have hexp :
      Real.exp (2 * rootEntropy (dilate d a p)) =
        Real.exp (2 * (rootEntropy p + Real.log |a|)) := by
    rw [exp_two_mul_rootEntropy_eq_discr_rpow hpd_monic (by omega) hpd_splits hpd_nd,
      hpd_deg, discr_dilate hp hd hps a, ← two_mul_choose_two d,
      pow_mul, ← sq_abs a,
      Real.mul_rpow (pow_nonneg (sq_nonneg |a|) _) hdiscr_pos.le,
      ← Real.rpow_natCast (|a| ^ 2) (d.choose 2),
      ← Real.rpow_mul (sq_nonneg |a|),
      mul_one_div_cancel hc_pos.ne', Real.rpow_one,
      ← hd, ← exp_two_mul_rootEntropy_eq_discr_rpow hp (by omega) hps hnd,
      mul_add, Real.exp_add, show 2 * Real.log |a| = Real.log (|a| ^ 2) by
        rw [Real.log_pow, Nat.cast_ofNat],
      Real.exp_log (sq_pos_of_ne_zero (abs_ne_zero.mpr ha))]
    ring
  linarith [Real.exp_injective hexp]

end RootEntropy

/-! ### 3. Generalized Hermite polynomials, quadratic equality, and the conjecture -/

section GeneralizedHermiteAndConjecture

/-- Degree-`2` quadratic discriminant additivity under `finiteFreeAddConv 2`:
for any characteristic-zero field `R` and monic quadratics `p, q : R[X]`,
`(p ⊞_2 q).discr = p.discr + q.discr`. -/
theorem discr_finiteFreeAddConv_two {R : Type*} [Field R] [CharZero R] {p q : R[X]}
    (hp : p.Monic) (hpd : p.natDegree = 2) (hq : q.Monic) (hqd : q.natDegree = 2) :
    (finiteFreeAddConv 2 p q).discr = p.discr + q.discr := by
  have hp_deg : p.degree = 2 := by rw [degree_eq_natDegree hp.ne_zero, hpd]; rfl
  have hq_deg : q.degree = 2 := by rw [degree_eq_natDegree hq.ne_zero, hqd]; rfl
  have hconv_m : (finiteFreeAddConv 2 p q).Monic := finiteFreeAddConv_monic hp hpd hq hqd
  have hconv_d : (finiteFreeAddConv 2 p q).natDegree = 2 :=
    natDegree_finiteFreeAddConv hp hpd hq hqd
  have hconv_deg : (finiteFreeAddConv 2 p q).degree = 2 := by
    rw [degree_eq_natDegree hconv_m.ne_zero, hconv_d]; rfl
  rw [discr_eq_discrim_of_degree_eq_two hconv_deg,
    discr_eq_discrim_of_degree_eq_two hp_deg,
    discr_eq_discrim_of_degree_eq_two hq_deg]
  have hp2 : p.coeff 2 = 1 := by simpa [leadingCoeff, hpd] using hp.leadingCoeff
  have hq2 : q.coeff 2 = 1 := by simpa [leadingCoeff, hqd] using hq.leadingCoeff
  have hc2 : (finiteFreeAddConv 2 p q).coeff 2 = 1 := by
    simpa [leadingCoeff, hconv_d] using hconv_m.leadingCoeff
  have hc1 : (finiteFreeAddConv 2 p q).coeff 1 = p.coeff 1 + q.coeff 1 := by
    have hsc := signedCoeff_finiteFreeAddConv 2 p q (by omega : 1 ≤ 2)
    simp only [signedCoeff_def, Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, one_mul,
      neg_one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsc
    rw [show p.coeff 2 = 1 from hp2, show q.coeff 2 = 1 from hq2] at hsc
    norm_num at hsc
    exact neg_inj.mp (by rw [hsc]; ring)
  have hc0 : (finiteFreeAddConv 2 p q).coeff 0 =
      p.coeff 0 + p.coeff 1 * q.coeff 1 / 2 + q.coeff 0 := by
    have hsc := signedCoeff_finiteFreeAddConv 2 p q (by omega : 2 ≤ 2)
    simp only [signedCoeff_def, Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, one_mul,
      neg_one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsc
    rw [show p.coeff 2 = 1 from hp2, show q.coeff 2 = 1 from hq2] at hsc
    norm_num at hsc
    rw [hsc]; ring
  rw [hp2, hq2, hc2, hc1, hc0, discrim, discrim, discrim]
  ring

/-- A degree-`d` polynomial `p : ℝ[X]` is a (non-degenerate) generalized Hermite polynomial if it
arises from the monic probabilists' Hermite polynomial `hermiteReal d` by dilation by some `σ > 0`
and translation by some `μ : ℝ`: `p(x) = (dilate d σ (hermiteReal d))(x - μ)`. -/
@[expose] def IsGeneralizedHermite (d : ℕ) (p : ℝ[X]) : Prop :=
  ∃ σ μ : ℝ, 0 < σ ∧ p = (dilate d σ (hermiteReal d)).comp (X - C μ)

theorem isGeneralizedHermite_def (d : ℕ) (p : ℝ[X]) :
    IsGeneralizedHermite d p =
      (∃ σ μ : ℝ, 0 < σ ∧ p = (dilate d σ (hermiteReal d)).comp (X - C μ)) := rfl

@[simp, grind =]
theorem isGeneralizedHermite_iff (d : ℕ) (p : ℝ[X]) :
    IsGeneralizedHermite d p ↔
      ∃ σ μ : ℝ, 0 < σ ∧ p = (dilate d σ (hermiteReal d)).comp (X - C μ) := Iff.rfl

private lemma hermiteReal_splits (d : ℕ) : (hermiteReal d).Splits := by
  rw [hermiteReal_eq_prod_X_sub_C d]
  exact Finset.prod_induction _ (fun (g : ℝ[X]) ↦ g.Splits) (fun _ _ ha hb ↦ ha.mul hb)
    Splits.one fun _ _ ↦ Splits.X_sub_C _

theorem IsGeneralizedHermite.monic {d : ℕ} {p : ℝ[X]} (hp : IsGeneralizedHermite d p) :
    p.Monic := by
  rcases hp with ⟨σ, μ, _, rfl⟩
  exact (dilate_monic (hermiteReal_monic d) (natDegree_hermiteReal d) σ).comp
    (monic_X_sub_C μ) (by simp)

theorem IsGeneralizedHermite.natDegree {d : ℕ} {p : ℝ[X]} (hp : IsGeneralizedHermite d p) :
    p.natDegree = d := by
  rcases hp with ⟨σ, μ, _, rfl⟩
  rw [natDegree_comp, natDegree_X_sub_C, mul_one,
    natDegree_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) σ]

theorem IsGeneralizedHermite.splits {d : ℕ} {p : ℝ[X]} (hp : IsGeneralizedHermite d p) :
    p.Splits := by
  rcases hp with ⟨σ, μ, _, rfl⟩
  have hdil : (dilate d σ (hermiteReal d)).Splits := by
    refine splits_iff_card_roots.mpr ?_
    rw [roots_dilate (hermiteReal_monic d) (natDegree_hermiteReal d)
        (card_roots_hermiteReal d) σ,
      Multiset.card_map, card_roots_hermiteReal d,
      natDegree_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) σ]
  exact hdil.comp_X_sub_C μ

theorem IsGeneralizedHermite.nodup_roots {d : ℕ} {p : ℝ[X]} (hp : IsGeneralizedHermite d p) :
    p.roots.Nodup := by
  rcases hp with ⟨σ, μ, hσ, rfl⟩
  have hdil_m : (dilate d σ (hermiteReal d)).Monic :=
    dilate_monic (hermiteReal_monic d) (natDegree_hermiteReal d) σ
  have hdil_s : (dilate d σ (hermiteReal d)).Splits := by
    refine splits_iff_card_roots.mpr ?_
    rw [roots_dilate (hermiteReal_monic d) (natDegree_hermiteReal d)
        (card_roots_hermiteReal d) σ,
      Multiset.card_map, card_roots_hermiteReal d,
      natDegree_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) σ]
  rw [roots_comp_X_sub_C hdil_m hdil_s μ,
    roots_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) (card_roots_hermiteReal d) σ]
  exact ((nodup_roots_hermiteReal d).map (mul_right_injective₀ hσ.ne')).map (add_left_injective μ)

theorem IsGeneralizedHermite.discr_pos {d : ℕ} {p : ℝ[X]} (hp : IsGeneralizedHermite d p) :
    0 < p.discr :=
  discr_pos_of_splits_nodup hp.monic hp.splits hp.nodup_roots

private lemma eq_of_finiteFreeCumulant_eq {d : ℕ} {p q : ℝ[X]} (hp : p.Monic)
    (hpd : p.natDegree = d) (hq : q.Monic) (hqd : q.natDegree = d)
    (hk : ∀ k, 1 ≤ k → k ≤ d → finiteFreeCumulant d p k = finiteFreeCumulant d q k) :
    p = q := by
  rw [eq_sum_signedCoeff hpd.le, eq_sum_signedCoeff hqd.le]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnd : n ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hn)
  rw [signedCoeff_eq_sum_finpartition_cumulant hp hpd hnd,
    signedCoeff_eq_sum_finpartition_cumulant hq hqd hnd]
  refine congrArg (fun x ↦ C ((-1 : ℝ) ^ n * x) * X ^ (d - n)) ?_
  refine congrArg (((d.descFactorial n : ℝ) / ((d : ℝ) ^ n * (n ! : ℝ))) * ·) ?_
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  refine congrArg ((d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π * ·) ?_
  refine Finpartition.prodCard_congr π fun (B : Finset (Fin n)) hB ↦ ?_
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hB))
  have hB_le : B.card ≤ n := by
    simpa using Finset.card_le_card (π.le hB)
  exact hk B.card hB_pos (hB_le.trans hnd)

/-- Generalized Hermite polynomials of degree `d` are closed under `finiteFreeAddConv d`. -/
theorem IsGeneralizedHermite.finiteFreeAddConv {d : ℕ} {p q : ℝ[X]}
    (hp : IsGeneralizedHermite d p) (hq : IsGeneralizedHermite d q) :
    IsGeneralizedHermite d (Polynomial.finiteFreeAddConv d p q) := by
  rcases hp with ⟨σ₁, μ₁, hσ₁, rfl⟩
  rcases hq with ⟨σ₂, μ₂, hσ₂, rfl⟩
  have hσ_sq : 0 < σ₁ ^ 2 + σ₂ ^ 2 := by positivity
  let σ : ℝ := Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)
  let μ : ℝ := μ₁ + μ₂
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq
  have hp_g : IsGeneralizedHermite d ((dilate d σ₁ (hermiteReal d)).comp (X - C μ₁)) :=
    ⟨σ₁, μ₁, hσ₁, rfl⟩
  have hq_g : IsGeneralizedHermite d ((dilate d σ₂ (hermiteReal d)).comp (X - C μ₂)) :=
    ⟨σ₂, μ₂, hσ₂, rfl⟩
  let r : ℝ[X] := (dilate d σ (hermiteReal d)).comp (X - C μ)
  have hr_g : IsGeneralizedHermite d r := ⟨σ, μ, hσ_pos, rfl⟩
  refine ⟨σ, μ, hσ_pos, eq_of_finiteFreeCumulant_eq
    (finiteFreeAddConv_monic hp_g.monic hp_g.natDegree hq_g.monic hq_g.natDegree)
    (natDegree_finiteFreeAddConv hp_g.monic hp_g.natDegree hq_g.monic hq_g.natDegree)
    hr_g.monic hr_g.natDegree fun k hk1 hkd ↦ ?_⟩
  rw [finiteFreeCumulant_finiteFreeAddConv hp_g.monic hp_g.natDegree hq_g.monic hq_g.natDegree
    hk1 hkd]
  have hcum_herm : ∀ (s m : ℝ), 1 ≤ d →
      finiteFreeCumulant d ((dilate d s (hermiteReal d)).comp (X - C m)) k =
        if k = 1 then m else if k = 2 then s ^ 2 * (d : ℝ) else 0 := fun s m hd1 ↦ by
    have hs_m : (dilate d s (hermiteReal d)).Monic :=
      dilate_monic (hermiteReal_monic d) (natDegree_hermiteReal d) s
    have hs_d : (dilate d s (hermiteReal d)).natDegree = d :=
      natDegree_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) s
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [finiteFreeCumulant_comp_X_sub_C_one hd1 hs_m hs_d m,
        finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
        finiteFreeCumulant_hermiteReal_one hd1, mul_zero, zero_add]
      simp
    · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
      · rw [finiteFreeCumulant_comp_X_sub_C_of_two_le le_rfl hkd hs_m hs_d m,
          finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
          finiteFreeCumulant_hermiteReal_two hkd]
        simp
      · rw [finiteFreeCumulant_comp_X_sub_C_of_two_le (by omega) hkd hs_m hs_d m,
          finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
          finiteFreeCumulant_hermiteReal_of_three_le hk3 hkd, mul_zero]
        simp [show k ≠ 1 by omega, show k ≠ 2 by omega]
  have hd1 : 1 ≤ d := hk1.trans hkd
  rw [hcum_herm σ₁ μ₁ hd1, hcum_herm σ₂ μ₂ hd1, hcum_herm σ μ hd1]
  split_ifs with h1 h2
  · simp [μ]
  · simp only [σ, Real.sq_sqrt hσ_sq.le]; ring
  · ring

/-- Exact finite free entropy power equality for generalized Hermite polynomials in every
degree `d ≥ 2`, in both the discriminant-power form and the `exp (2 * h)` form. -/
theorem finiteFreeEntropyPower_equality_generalizedHermite {d : ℕ} (hd2 : 2 ≤ d) {p q : ℝ[X]}
    (hp : IsGeneralizedHermite d p) (hq : IsGeneralizedHermite d q) :
    (finiteFreeAddConv d p q).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) =
        p.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) + q.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ∧
      Real.exp (2 * rootEntropy (finiteFreeAddConv d p q)) =
        Real.exp (2 * rootEntropy p) + Real.exp (2 * rootEntropy q) := by
  rcases hp with ⟨σ₁, μ₁, hσ₁, rfl⟩
  rcases hq with ⟨σ₂, μ₂, hσ₂, rfl⟩
  have hσ_sq : 0 < σ₁ ^ 2 + σ₂ ^ 2 := by positivity
  let σ : ℝ := Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)
  let μ : ℝ := μ₁ + μ₂
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq
  have hp_g : IsGeneralizedHermite d ((dilate d σ₁ (hermiteReal d)).comp (X - C μ₁)) :=
    ⟨σ₁, μ₁, hσ₁, rfl⟩
  have hq_g : IsGeneralizedHermite d ((dilate d σ₂ (hermiteReal d)).comp (X - C μ₂)) :=
    ⟨σ₂, μ₂, hσ₂, rfl⟩
  let r : ℝ[X] := (dilate d σ (hermiteReal d)).comp (X - C μ)
  have hr_g : IsGeneralizedHermite d r := ⟨σ, μ, hσ_pos, rfl⟩
  have hconv_eq : finiteFreeAddConv d ((dilate d σ₁ (hermiteReal d)).comp (X - C μ₁))
      ((dilate d σ₂ (hermiteReal d)).comp (X - C μ₂)) = r := by
    refine eq_of_finiteFreeCumulant_eq
      (finiteFreeAddConv_monic hp_g.monic hp_g.natDegree hq_g.monic hq_g.natDegree)
      (natDegree_finiteFreeAddConv hp_g.monic hp_g.natDegree hq_g.monic hq_g.natDegree)
      hr_g.monic hr_g.natDegree fun k hk1 hkd ↦ ?_
    rw [finiteFreeCumulant_finiteFreeAddConv hp_g.monic hp_g.natDegree hq_g.monic hq_g.natDegree
      hk1 hkd]
    have hcum_herm : ∀ (s m : ℝ),
        finiteFreeCumulant d ((dilate d s (hermiteReal d)).comp (X - C m)) k =
          if k = 1 then m else if k = 2 then s ^ 2 * (d : ℝ) else 0 := fun s m ↦ by
      have hs_m : (dilate d s (hermiteReal d)).Monic :=
        dilate_monic (hermiteReal_monic d) (natDegree_hermiteReal d) s
      have hs_d : (dilate d s (hermiteReal d)).natDegree = d :=
        natDegree_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) s
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [finiteFreeCumulant_comp_X_sub_C_one (by omega) hs_m hs_d m,
          finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
          finiteFreeCumulant_hermiteReal_one (by omega), mul_zero, zero_add]
        simp
      · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
        · rw [finiteFreeCumulant_comp_X_sub_C_of_two_le le_rfl hkd hs_m hs_d m,
            finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
            finiteFreeCumulant_hermiteReal_two hkd]
          simp
        · rw [finiteFreeCumulant_comp_X_sub_C_of_two_le (by omega) hkd hs_m hs_d m,
            finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
            finiteFreeCumulant_hermiteReal_of_three_le hk3 hkd, mul_zero]
          simp [show k ≠ 1 by omega, show k ≠ 2 by omega]
    rw [hcum_herm σ₁ μ₁, hcum_herm σ₂ μ₂, hcum_herm σ μ]
    split_ifs <;> simp [σ, μ, Real.sq_sqrt hσ_sq.le]; ring
  have hher_discr : 0 < (hermiteReal d).discr :=
    discr_pos_of_splits_nodup (hermiteReal_monic d) (hermiteReal_splits d)
      (nodup_roots_hermiteReal d)
  have hc_pos : (0 : ℝ) < (d.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hd2
  have hdiscr_scale : ∀ (s m : ℝ), 0 < s →
      (((dilate d s (hermiteReal d)).comp (X - C m)).discr) ^ (1 / ((d.choose 2 : ℕ) : ℝ)) =
        s ^ 2 * (hermiteReal d).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) := fun s m hs ↦ by
    rw [discr_comp_X_sub_C (dilate d s (hermiteReal d)) m,
      discr_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) (hermiteReal_splits d) s,
      ← two_mul_choose_two d, pow_mul,
      Real.mul_rpow (pow_nonneg (sq_nonneg s) _) hher_discr.le,
      ← Real.rpow_natCast (s ^ 2) (d.choose 2),
      ← Real.rpow_mul (sq_nonneg s),
      mul_one_div_cancel hc_pos.ne', Real.rpow_one]
  have hdiscr_eq :
      (finiteFreeAddConv d ((dilate d σ₁ (hermiteReal d)).comp (X - C μ₁))
          ((dilate d σ₂ (hermiteReal d)).comp (X - C μ₂))).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) =
        ((dilate d σ₁ (hermiteReal d)).comp (X - C μ₁)).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) +
          ((dilate d σ₂ (hermiteReal d)).comp (X - C μ₂)).discr ^
            (1 / ((d.choose 2 : ℕ) : ℝ)) := by
    rw [hconv_eq]
    dsimp [r]
    rw [hdiscr_scale σ μ hσ_pos, hdiscr_scale σ₁ μ₁ hσ₁, hdiscr_scale σ₂ μ₂ hσ₂,
      Real.sq_sqrt hσ_sq.le]
    ring
  refine ⟨hdiscr_eq, ?_⟩
  have hconv_g : IsGeneralizedHermite d (finiteFreeAddConv d
      ((dilate d σ₁ (hermiteReal d)).comp (X - C μ₁))
      ((dilate d σ₂ (hermiteReal d)).comp (X - C μ₂))) := by
    rw [hconv_eq]; exact hr_g
  rw [exp_two_mul_rootEntropy_eq_discr_rpow hconv_g.monic (by rw [hconv_g.natDegree]; exact hd2)
      hconv_g.splits hconv_g.nodup_roots,
    exp_two_mul_rootEntropy_eq_discr_rpow hp_g.monic (by rw [hp_g.natDegree]; exact hd2)
      hp_g.splits hp_g.nodup_roots,
    exp_two_mul_rootEntropy_eq_discr_rpow hq_g.monic (by rw [hq_g.natDegree]; exact hd2)
      hq_g.splits hq_g.nodup_roots,
    hconv_g.natDegree, hp_g.natDegree, hq_g.natDegree]
  exact hdiscr_eq

/-- Every simple-rooted monic quadratic over `ℝ` is a generalized Hermite polynomial of
degree `2`. -/
theorem isGeneralizedHermite_two_of_nodup {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = 2)
    (hps : p.Splits) (hnd : p.roots.Nodup) : IsGeneralizedHermite 2 p := by
  set r := PaperLib.Polynomial.sortedRootsAsc p
  have hr_len : r.length = 2 := by
    rw [PaperLib.Polynomial.length_sortedRootsAsc, ← hps.natDegree_eq_card_roots, hd]
  have hr_nd : r.Nodup := by
    rwa [← Multiset.coe_nodup, PaperLib.Polynomial.coe_sortedRootsAsc]
  have hp_prod : p = (r.map fun x ↦ X - C x).prod := by
    have h1 := hps.eq_prod_roots
    rwa [hp.leadingCoeff, C_1, one_mul, ← PaperLib.Polynomial.coe_sortedRootsAsc p,
      Multiset.map_coe, Multiset.prod_coe] at h1
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · simp at hr_len
  · simp at hr_len
  · have hab : a ≠ b := by
      intro h; subst h; simp at hr_nd
    let μ : ℝ := (a + b) / 2
    let σ : ℝ := |a - b| / 2
    have hσ : 0 < σ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) (by norm_num)
    refine ⟨σ, μ, hσ, ?_⟩
    have hp_eq : p = (X - C a) * (X - C b) := by
      simpa using hp_prod
    have h2 : hermiteReal 2 = X ^ 2 - 1 := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, hermiteReal_add_two 0, hermiteReal_one,
        hermiteReal_zero, Nat.cast_zero, zero_add, C_1, one_mul, sq]
    have hdil : dilate 2 σ (X ^ 2 - 1) = X ^ 2 - C (σ ^ 2) := by
      rw [dilate_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [coeff_X_pow, coeff_one]
      ring
    rw [h2, hdil, sub_comp, pow_comp, X_comp, C_comp, hp_eq]
    have hsq : σ ^ 2 = (a - b) ^ 2 / 4 := by
      dsimp [σ]; rw [div_pow, sq_abs]; norm_num
    have h1 : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
      simp only [C_add, C_mul]; ring
    have h2' : (X - C μ) ^ 2 - C (σ ^ 2) =
        X ^ 2 - C (2 * μ) * X + C (μ ^ 2 - σ ^ 2) := by
      simp only [C_sub, C_mul, C_pow, C_ofNat]; ring
    rw [h1, h2']
    have hmu : 2 * μ = a + b := by dsimp [μ]; ring
    have hconst : μ ^ 2 - σ ^ 2 = a * b := by dsimp [μ]; rw [hsq]; ring
    rw [hmu, hconst]
  · simp at hr_len

/-- Exact finite free entropy power equality for all monic real-rooted quadratics `p, q : ℝ[X]`. -/
theorem finiteFreeEntropyPower_equality_degree_two {p q : ℝ[X]} (hp : p.Monic)
    (hpd : p.natDegree = 2) (hps : p.Splits) (hq : q.Monic) (hqd : q.natDegree = 2)
    (hqs : q.Splits) :
    (finiteFreeAddConv 2 p q).discr ^ (1 / ((2 : ℕ).choose 2 : ℝ)) =
        p.discr ^ (1 / ((2 : ℕ).choose 2 : ℝ)) + q.discr ^ (1 / ((2 : ℕ).choose 2 : ℝ)) ∧
      (p.roots.Nodup → q.roots.Nodup →
        Real.exp (2 * rootEntropy (finiteFreeAddConv 2 p q)) =
          Real.exp (2 * rootEntropy p) + Real.exp (2 * rootEntropy q)) := by
  have hexp1 : (1 / ((2 : ℕ).choose 2 : ℝ)) = 1 := by norm_num
  have hdiscr_eq :
      (finiteFreeAddConv 2 p q).discr ^ (1 / ((2 : ℕ).choose 2 : ℝ)) =
        p.discr ^ (1 / ((2 : ℕ).choose 2 : ℝ)) + q.discr ^ (1 / ((2 : ℕ).choose 2 : ℝ)) := by
    rw [hexp1, Real.rpow_one, Real.rpow_one, Real.rpow_one,
      discr_finiteFreeAddConv_two hp hpd hq hqd]
  refine ⟨hdiscr_eq, fun hp_nd hq_nd ↦ ?_⟩
  exact (finiteFreeEntropyPower_equality_generalizedHermite le_rfl
    (isGeneralizedHermite_two_of_nodup hp hpd hps hp_nd)
    (isGeneralizedHermite_two_of_nodup hq hqd hqs hq_nd)).2

/-- Fixed-degree statement of Gribinski's finite free entropy power conjecture (2019):
for all monic real-rooted degree-`d` polynomials `p, q : ℝ[X]` with simple roots,
`Dis(p ⊞_d q)^{1 / binom(d, 2)} ≥ Dis(p)^{1 / binom(d, 2)} + Dis(q)^{1 / binom(d, 2)}`,
with equality if and only if both `p` and `q` are generalized Hermite polynomials. -/
@[expose] def FiniteFreeEntropyPowerConjectureAt (d : ℕ) : Prop :=
  ∀ p q : ℝ[X], p.Monic → p.natDegree = d → p.Splits → p.roots.Nodup →
    q.Monic → q.natDegree = d → q.Splits → q.roots.Nodup →
      p.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) + q.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ≤
          (finiteFreeAddConv d p q).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ∧
        ((finiteFreeAddConv d p q).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) =
            p.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) + q.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ↔
          IsGeneralizedHermite d p ∧ IsGeneralizedHermite d q)

theorem finiteFreeEntropyPowerConjectureAt_def (d : ℕ) :
    FiniteFreeEntropyPowerConjectureAt d =
      (∀ p q : ℝ[X], p.Monic → p.natDegree = d → p.Splits → p.roots.Nodup →
        q.Monic → q.natDegree = d → q.Splits → q.roots.Nodup →
          p.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) + q.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ≤
              (finiteFreeAddConv d p q).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ∧
            ((finiteFreeAddConv d p q).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) =
                p.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) +
                  q.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ↔
              IsGeneralizedHermite d p ∧ IsGeneralizedHermite d q)) := rfl

@[simp, grind =]
theorem finiteFreeEntropyPowerConjectureAt_iff (d : ℕ) :
    FiniteFreeEntropyPowerConjectureAt d ↔
      ∀ p q : ℝ[X], p.Monic → p.natDegree = d → p.Splits → p.roots.Nodup →
        q.Monic → q.natDegree = d → q.Splits → q.roots.Nodup →
          p.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) + q.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ≤
              (finiteFreeAddConv d p q).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ∧
            ((finiteFreeAddConv d p q).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) =
                p.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) +
                  q.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ↔
              IsGeneralizedHermite d p ∧ IsGeneralizedHermite d q) := Iff.rfl

/-- **Finite free entropy power conjecture**: `FiniteFreeEntropyPowerConjectureAt d` holds for every
degree `d ≥ 2`. -/
@[expose] def FiniteFreeEntropyPowerConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → FiniteFreeEntropyPowerConjectureAt d

theorem finiteFreeEntropyPowerConjecture_def :
    FiniteFreeEntropyPowerConjecture =
      (∀ d : ℕ, 2 ≤ d → FiniteFreeEntropyPowerConjectureAt d) := rfl

@[simp, grind =]
theorem finiteFreeEntropyPowerConjecture_iff :
    FiniteFreeEntropyPowerConjecture ↔
      ∀ d : ℕ, 2 ≤ d → FiniteFreeEntropyPowerConjectureAt d := Iff.rfl

/-- Equivalence between the discriminant-power form and the `exp (2 * h)` form whenever `p`, `q`,
and `p ⊞_d q` have simple real roots and degree `d ≥ 2`. -/
theorem finiteFreeEntropyPower_entropy_iff_discr {d : ℕ} (hd2 : 2 ≤ d) {p q : ℝ[X]}
    (hp : p.Monic) (hpd : p.natDegree = d) (hps : p.Splits) (hp_nd : p.roots.Nodup)
    (hq : q.Monic) (hqd : q.natDegree = d) (hqs : q.Splits) (hq_nd : q.roots.Nodup)
    (hconv_nd : (finiteFreeAddConv d p q).roots.Nodup) :
    Real.exp (2 * rootEntropy p) + Real.exp (2 * rootEntropy q) ≤
        Real.exp (2 * rootEntropy (finiteFreeAddConv d p q)) ↔
      p.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) + q.discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) ≤
        (finiteFreeAddConv d p q).discr ^ (1 / ((d.choose 2 : ℕ) : ℝ)) := by
  have hcm : (finiteFreeAddConv d p q).Monic := finiteFreeAddConv_monic hp hpd hq hqd
  have hcd : (finiteFreeAddConv d p q).natDegree = d :=
    natDegree_finiteFreeAddConv hp hpd hq hqd
  have hcs : (finiteFreeAddConv d p q).Splits :=
    PaperLib.Polynomial.splits_finiteFreeAddConv hp hpd hps hq hqd hqs
  rw [exp_two_mul_rootEntropy_eq_discr_rpow hp (hpd ▸ hd2) hps hp_nd,
    exp_two_mul_rootEntropy_eq_discr_rpow hq (hqd ▸ hd2) hqs hq_nd,
    exp_two_mul_rootEntropy_eq_discr_rpow (p := finiteFreeAddConv d p q)
      hcm (hcd.symm ▸ hd2) hcs hconv_nd,
    hpd, hqd, hcd]

/-- The finite free entropy power conjecture holds unconditionally at degree `d = 2`. -/
theorem finiteFreeEntropyPowerConjectureAt_two : FiniteFreeEntropyPowerConjectureAt 2 := by
  intro p q hp hpd hps hp_nd hq hqd hqs hq_nd
  have heq := (finiteFreeEntropyPower_equality_degree_two hp hpd hps hq hqd hqs).1
  refine ⟨heq.ge, ⟨fun _ ↦ ⟨isGeneralizedHermite_two_of_nodup hp hpd hps hp_nd,
    isGeneralizedHermite_two_of_nodup hq hqd hqs hq_nd⟩, fun _ ↦ heq⟩⟩

end GeneralizedHermiteAndConjecture

end Polynomial
