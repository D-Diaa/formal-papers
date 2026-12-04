module

public import PaperLib.Combinatorics.Enumerative.ModularSymmetric.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Sym.Card
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Generating Functions and Convolutions for Modular and $s$-Elementary Symmetric Polynomials

Formal power series generating functions, all-ones evaluations, and symmetric-function convolution
identities for the $\ell$-modular (`PaperLib.MvPolynomial.lModSymm`), modular
(`PaperLib.MvPolynomial.modSymm`), and $s$-elementary (`PaperLib.MvPolynomial.sElemSymm`)
symmetric polynomials in `PowerSeries (MvPolynomial σ R)` over a finite index type `σ`.

## Main results

- Generating functions for `lModSymm` and `modSymm`:
  `PaperLib.MvPolynomial.mk_lModSymm_eq_prod`,
  `PaperLib.MvPolynomial.mk_aeval_lModSymm_eq_prod`,
  `PaperLib.MvPolynomial.mk_modSymm_eq_prod`,
  `PaperLib.MvPolynomial.mk_aeval_modSymm_eq_prod`,
  `PaperLib.MvPolynomial.mk_lModSymm_mul_prod_one_sub`,
  `PaperLib.MvPolynomial.mk_lModSymm_eq_prod_mul_inverse`,
  `PaperLib.MvPolynomial.mk_modSymm_mul_prod_one_sub`,
  `PaperLib.MvPolynomial.mk_aeval_modSymm_mul_prod_one_sub`,
  `PaperLib.MvPolynomial.mk_modSymm_eq_prod_mul_inverse`,
  `PaperLib.MvPolynomial.mk_modSymm_eq_mul_inverse_prod`,
  `PaperLib.MvPolynomial.mk_aeval_modSymm_eq_prod_mul_inverse`,
  `PaperLib.MvPolynomial.mk_aeval_modSymm_eq_mul_inverse_prod`,
  `PaperLib.MvPolynomial.isUnit_and_mk_aeval_modSymm_eq_mul_inverse_prod`.
- Generating functions for `sElemSymm`:
  `PaperLib.MvPolynomial.mk_sElemSymm_eq_prod_sum`,
  `PaperLib.MvPolynomial.mk_aeval_sElemSymm_eq_prod_sum`,
  `PaperLib.MvPolynomial.mk_sElemSymm_mul_prod_one_sub`,
  `PaperLib.MvPolynomial.mk_neg_one_pow_mul_sElemSymm_eq_prod_sum`,
  `PaperLib.MvPolynomial.mk_neg_one_pow_mul_sElemSymm_mul_prod_one_add`,
  `PaperLib.MvPolynomial.mk_neg_one_pow_mul_sElemSymm_eq_prod_mul_inverse`.
- Symmetric-function convolutions (`1 ≤ s` or `Odd s`):
  `PaperLib.MvPolynomial.sum_range_neg_one_pow_sElemSymm_mul_modSymm`,
  `PaperLib.MvPolynomial.sum_range_neg_one_pow_sElemSymm_mul_modSymm_eq_zero`,
  `PaperLib.MvPolynomial.modSymm_eq_sum_aeval_pow_hsymm_mul_esymm`,
  `PaperLib.MvPolynomial.aeval_pow_hsymm_eq_sum_modSymm`,
  `PaperLib.MvPolynomial.esymm_eq_sum_aeval_pow_esymm_mul_modSymm`,
  `PaperLib.MvPolynomial.sum_neg_one_pow_hsymm_mul_modSymm_eq_zero`,
  `PaperLib.MvPolynomial.sum_esymm_mul_hsymm_eq_sum_modSymm_mul_sElemSymm`.
- All-ones specialization of `modSymm`:
  `PaperLib.MvPolynomial.aeval_const_one_modSymm_all`,
  `PaperLib.MvPolynomial.eval_const_one_modSymm_all`,
  `PaperLib.MvPolynomial.aeval_const_one_modSymm`,
  `PaperLib.MvPolynomial.eval_const_one_modSymm`.

## References

- S. Doty and G. Walker, *Modular symmetric functions and irreducible modular representations of
  general linear groups*, J. Pure Appl. Algebra 82 (1992), 1–26,
  DOI: 10.1016/0022-4049(92)90007-3.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, DOI: 10.1093/oso/9780198534891.001.0001.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2011,
  DOI: 10.1017/CBO9781139058520, and Vol. 2, 1999, DOI: 10.1017/CBO9780511609589.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  DOI: 10.1017/CBO9780511801655.
-/

public section

open Finset MvPolynomial

namespace PaperLib.MvPolynomial

/-! ### 1. Private Power-Series Helpers -/

section PrivateSeriesHelpers

private lemma prod_ite_forall_zero {σ A : Type*} [Fintype σ] [CommSemiring A]
    (P : σ → Prop) [DecidablePred P] (g : σ → A) :
    (∏ i : σ, if P i then g i else 0) = if ∀ i, P i then ∏ i : σ, g i else 0 := by
  split_ifs with h
  · exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (h i)
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

private lemma mk_sum_piAntidiag_filter_eq_prod {σ A : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring A] (Q : ℕ → Prop) [DecidablePred Q] (f : σ → A) :
    PowerSeries.mk (fun k ↦
        ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, Q (a i)),
          ∏ i, f i ^ a i) =
      ∏ i : σ, PowerSeries.mk (fun m ↦ if Q m then f i ^ m else 0) := by
  have hlhs (k : ℕ) :
      ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, Q (a i)),
          ∏ i, f i ^ a i =
        ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset σ) k,
          ∏ i, if Q (a i) then f i ^ a i else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦
      (prod_ite_forall_zero (fun i ↦ Q (a i)) (fun i ↦ f i ^ a i)).symm
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_mk, hlhs, PowerSeries.coeff_prod, Finset.finsuppAntidiag, Finset.sum_map,
    ← Finset.sum_attach (Finset.piAntidiag Finset.univ k)]
  simp

private lemma one_add_pow_mul_mk_dvd_eq {A : Type*} [CommSemiring A] (a : A)
    {s l : ℕ} (hl : l % (s + 1) ≠ 0) :
    (1 + (PowerSeries.C a * PowerSeries.X) ^ (l % (s + 1))) *
        PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then a ^ m else 0) =
      PowerSeries.mk (fun m ↦
        if m % (s + 1) = 0 ∨ m % (s + 1) = l % (s + 1) then a ^ m else 0) := by
  set r := l % (s + 1)
  have hrs : r < s + 1 := Nat.mod_lt l (by omega)
  refine PowerSeries.ext fun m ↦ ?_
  simp only [add_mul, one_mul, mul_pow, ← map_pow, mul_assoc, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  by_cases hdvd : s + 1 ∣ m
  · have hm0 : m % (s + 1) = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hndvd_sub : ¬ (r ≤ m ∧ s + 1 ∣ m - r) := by
      rintro ⟨hrm, hmr⟩
      have hm_eq : m = m - r + r := (Nat.sub_add_cancel hrm).symm
      rw [hm_eq] at hdvd
      have hdvd_r : s + 1 ∣ r := (Nat.dvd_add_right hmr).mp hdvd
      exact hl (Nat.eq_zero_of_dvd_of_lt hdvd_r hrs)
    simp only [hdvd, hm0, true_or, ↓reduceIte]
    split_ifs with hrm hmr
    · exact absurd ⟨hrm, hmr⟩ hndvd_sub
    · simp
    · simp
  · have hm0 : m % (s + 1) ≠ 0 := fun h ↦ hdvd (Nat.dvd_iff_mod_eq_zero.mpr h)
    simp only [hdvd, hm0, false_or, ↓reduceIte, zero_add]
    by_cases hmr_eq : m % (s + 1) = r
    · have hrm : r ≤ m := hmr_eq ▸ Nat.mod_le m (s + 1)
      have hmr_dvd : s + 1 ∣ m - r := by
        refine ⟨m / (s + 1), ?_⟩
        have hdiv := Nat.div_add_mod m (s + 1)
        omega
      simp only [hrm, hmr_eq, hmr_dvd, ↓reduceIte]
      rw [← pow_add, Nat.add_sub_of_le hrm]
    · simp only [hmr_eq, ↓reduceIte]
      split_ifs with hrm hnd
      · exfalso
        obtain ⟨q, hq⟩ := hnd
        have hm_eq : m = (s + 1) * q + r := by omega
        have hmod : m % (s + 1) = r := by
          rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrs]
        exact hmr_eq hmod
      · exact mul_zero _
      · exact mul_zero _

private lemma sum_range_pow_eq_mk_le {A : Type*} [CommSemiring A] (a : A) (s : ℕ) :
    (∑ j ∈ Finset.range (s + 1), (PowerSeries.C a * PowerSeries.X) ^ j) =
      PowerSeries.mk (fun m ↦ if m ≤ s then a ^ m else 0) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [map_sum, PowerSeries.coeff_mk]
  simp_rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hms
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [Ne.symm hjm]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hms)) hm
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hne : m ≠ j := by omega
    simp [hne]

private lemma mk_dvd_mul_one_sub_pow {A : Type*} [CommRing A] (a : A) (s : ℕ) :
    PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then a ^ m else 0) *
        (1 - (PowerSeries.C a * PowerSeries.X) ^ (s + 1)) = 1 := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [mul_sub, mul_one, mul_pow, ← map_pow, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hshift : PowerSeries.coeff m
      (PowerSeries.mk (fun n ↦ if (s + 1) ∣ n then a ^ n else 0) *
        (PowerSeries.C (a ^ (s + 1)) * PowerSeries.X ^ (s + 1))) =
      a ^ (s + 1) * (if s + 1 ≤ m then
        (if (s + 1) ∣ (m - (s + 1)) then a ^ (m - (s + 1)) else 0) else 0) := by
    rw [mul_comm _ (PowerSeries.C _ * _), mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_mk]
  rw [hshift]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · simp only [hm0, ↓reduceIte]
    rcases lt_or_ge m (s + 1) with hlt | hge
    · have hndvd : ¬ (s + 1) ∣ m :=
        fun hd ↦ not_le_of_gt hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd)
      simp [hndvd, not_le_of_gt hlt]
    · simp only [hge, ↓reduceIte]
      have hdvd_iff : (s + 1) ∣ (m - (s + 1)) ↔ (s + 1) ∣ m := by
        constructor
        · intro h; simpa [Nat.sub_add_cancel hge] using dvd_add h (dvd_refl (s + 1))
        · intro h; exact Nat.dvd_sub h (dvd_refl (s + 1))
      by_cases hd : (s + 1) ∣ m
      · have hd' : (s + 1) ∣ (m - (s + 1)) := hdvd_iff.mpr hd
        simp only [hd, hd', ↓reduceIte]; rw [← pow_add, Nat.add_sub_of_le hge, sub_self]
      · have hd' : ¬ (s + 1) ∣ (m - (s + 1)) := mt hdvd_iff.mp hd
        simp [hd, hd']

private lemma isUnit_of_mul_eq_one_comm {A : Type*} [CommMonoid A] (x y : A) (h : y * x = 1) :
    IsUnit x :=
  (Units.mkOfMulEqOne x y (mul_comm y x ▸ h)).isUnit

private lemma isUnit_finset_prod {ι A : Type*} [CommMonoid A] (t : Finset ι) (g : ι → A)
    (hg : ∀ i ∈ t, IsUnit (g i)) : IsUnit (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma isUnit_one_sub_C_mul_X_pow {A : Type*} [CommRing A] (a : A) (s : ℕ) :
    IsUnit (1 - (PowerSeries.C a * PowerSeries.X) ^ (s + 1)) :=
  isUnit_of_mul_eq_one_comm _ _ (mk_dvd_mul_one_sub_pow a s)

private lemma ringInverse_one_sub_C_mul_X_pow {A : Type*} [CommRing A] (a : A) (s : ℕ) :
    Ring.inverse (1 - (PowerSeries.C a * PowerSeries.X) ^ (s + 1)) =
      PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then a ^ m else 0) := by
  symm
  simpa only [one_mul] using
    (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (isUnit_one_sub_C_mul_X_pow a s)).mpr
      (mk_dvd_mul_one_sub_pow a s)

private lemma mk_neg_pow_mul_one_add_C_mul_X {A : Type*} [CommRing A] (a : A) :
    PowerSeries.mk (fun m ↦ (-a) ^ m) * (1 + PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [show 1 + PowerSeries.C a * PowerSeries.X = 1 - PowerSeries.C (-a) * PowerSeries.X by
    rw [map_neg, neg_mul, sub_neg_eq_add]]
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (-a)

private lemma isUnit_one_add_C_mul_X {A : Type*} [CommRing A] (a : A) :
    IsUnit (1 + PowerSeries.C a * PowerSeries.X) :=
  isUnit_of_mul_eq_one_comm _ _ (mk_neg_pow_mul_one_add_C_mul_X a)

private lemma sum_range_pow_mul_one_sub {A : Type*} [CommRing A] (u : A) (s : ℕ) :
    (∑ j ∈ Finset.range (s + 1), u ^ j) * (1 - u) = 1 - u ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma ringInverse_prod {ι A : Type*} [Fintype ι] [CommRing A] (g : ι → A)
    (hg : ∀ i, IsUnit (g i)) :
    Ring.inverse (∏ i : ι, g i) = ∏ i : ι, Ring.inverse (g i) := by
  have hunit : IsUnit (∏ i : ι, g i) := isUnit_finset_prod Finset.univ g fun i _ ↦ hg i
  symm
  refine (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ hunit).mpr ?_ |>
    fun h ↦ by simpa only [one_mul] using h
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ Ring.inverse_mul_cancel (g i) (hg i)

/-! #### Stretched Power Series (`m ↦ coeff (m / p) φ` when `p ∣ m`) -/

private noncomputable def stretch {A : Type*} [CommSemiring A] (p : ℕ) (φ : PowerSeries A) :
    PowerSeries A :=
  PowerSeries.mk fun m ↦ if p ∣ m then PowerSeries.coeff (m / p) φ else 0

private lemma coeff_stretch {A : Type*} [CommSemiring A] (p : ℕ) (φ : PowerSeries A) (m : ℕ) :
    PowerSeries.coeff m (stretch p φ) = if p ∣ m then PowerSeries.coeff (m / p) φ else 0 :=
  PowerSeries.coeff_mk _ _

private lemma coeff_stretch_mul_self {A : Type*} [CommSemiring A] {p : ℕ} (hp : 0 < p)
    (φ : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff (p * k) (stretch p φ) = PowerSeries.coeff k φ := by
  simp [coeff_stretch, dvd_mul_right p k, Nat.mul_div_cancel_left k hp]

private lemma stretch_one {A : Type*} [CommSemiring A] {p : ℕ} (hp : 0 < p) :
    stretch p (1 : PowerSeries A) = 1 := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [coeff_stretch, PowerSeries.coeff_one]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [hm, ↓reduceIte]
    split_ifs with hd hdiv
    · obtain ⟨k, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left k hp] at hdiv
      simp [hdiv] at hm
    · rfl
    · rfl

private lemma coeff_stretch_mul {A : Type*} [CommSemiring A] {p : ℕ} (hp : 0 < p)
    (φ ψ : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (stretch p φ * ψ) =
      ∑ j ∈ Finset.range (k / p + 1),
        PowerSeries.coeff j φ * PowerSeries.coeff (k - p * j) ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : (Finset.range (k / p + 1)).image (p * ·) ⊆ Finset.range (k + 1) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp, mul_comm] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ Nat.mul_left_cancel hp h)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_stretch_mul_self hp]
  · intro u hu hnot
    rw [Finset.mem_range, Nat.lt_succ_iff] at hu
    rw [coeff_stretch]
    split_ifs with hpu
    · exfalso; obtain ⟨j, rfl⟩ := hpu
      have hjk : j ≤ k / p := (Nat.le_div_iff_mul_le hp).mpr (mul_comm p j ▸ hu)
      exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), rfl⟩)
    · exact zero_mul _

private lemma stretch_mul {A : Type*} [CommSemiring A] {p : ℕ} (hp : 0 < p)
    (φ ψ : PowerSeries A) :
    stretch p (φ * ψ) = stretch p φ * stretch p ψ := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_stretch_mul hp, coeff_stretch]
  by_cases hm : p ∣ m
  · obtain ⟨k, rfl⟩ := hm
    simp only [dvd_mul_right p k, ↓reduceIte, Nat.mul_div_cancel_left k hp, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : p * k - p * j = p * (k - j) := (Nat.mul_sub_left_distrib p k j).symm
    rw [hsub, coeff_stretch_mul_self hp]
  · simp only [hm, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp, mul_comm] at hj
    have hnd : ¬ p ∣ (m - p * j) := fun hd ↦
      hm (Nat.sub_add_cancel hj ▸ dvd_add hd (dvd_mul_right p j))
    rw [coeff_stretch]; simp [hnd]

private lemma stretch_prod {ι A : Type*} [CommSemiring A] {p : ℕ} (hp : 0 < p)
    (t : Finset ι) (F : ι → PowerSeries A) :
    stretch p (∏ i ∈ t, F i) = ∏ i ∈ t, stretch p (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [stretch_one hp]
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, stretch_mul hp, ih]

private lemma stretch_mk_pow {A : Type*} [CommSemiring A] (s : ℕ) (a : A) :
    stretch (s + 1) (PowerSeries.mk fun j ↦ (a ^ (s + 1)) ^ j) =
      PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then a ^ m else 0) := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [coeff_stretch, PowerSeries.coeff_mk]
  split_ifs with hm
  · obtain ⟨j, rfl⟩ := hm
    rw [Nat.mul_div_cancel_left j (by omega : 0 < s + 1), ← pow_mul]
  · rfl

private lemma stretch_one_sub_C_mul_X {A : Type*} [CommRing A] (s : ℕ) (a : A) :
    stretch (s + 1) (1 - PowerSeries.C (a ^ (s + 1)) * PowerSeries.X) =
      1 - (PowerSeries.C a * PowerSeries.X) ^ (s + 1) := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [coeff_stretch, mul_pow, ← map_pow, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · simp only [hm0, ↓reduceIte, zero_sub, PowerSeries.coeff_X_pow]
    by_cases hms : m = s + 1
    · subst hms
      simp [Nat.div_self (by omega : 0 < s + 1)]
    · simp only [hms, ↓reduceIte, mul_zero, neg_zero]
      by_cases hd : s + 1 ∣ m
      · obtain ⟨q, rfl⟩ := hd
        have hq0 : q ≠ 0 := fun h ↦ hm0 (by simp [h])
        have hq1 : q ≠ 1 := fun h ↦ hms (by simp [h])
        have hdiv : (s + 1) * q / (s + 1) = q := Nat.mul_div_cancel_left q (by omega)
        simp only [dvd_mul_right, ↓reduceIte, hdiv]
        simp [hq0, hq1]
      · simp [hd]

end PrivateSeriesHelpers

/-! ### 2. Generating Series for `lModSymm`, `modSymm`, and `sElemSymm` -/

section SemiringGeneratingFunctions

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

/-- Over any commutative semiring `R`, whenever `l % (s + 1) ≠ 0`, the generating series of
`lModSymm σ R s l` factors over `i : σ` into `(1 + (X i * t) ^ (l % (s + 1)))` times the
`(s + 1)`-divisible geometric series `∑_{(s + 1) ∣ m} (X i * t) ^ m`. -/
theorem mk_lModSymm_eq_prod {s l : ℕ} (hl : l % (s + 1) ≠ 0) :
    PowerSeries.mk (fun k ↦ lModSymm σ R s l k) =
      ∏ i : σ, (1 + (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (l % (s + 1))) *
        PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then (X i : MvPolynomial σ R) ^ m else 0) := by
  simp_rw [lModSymm_def, one_add_pow_mul_mk_dvd_eq _ hl]
  exact mk_sum_piAntidiag_filter_eq_prod
    (fun m ↦ m % (s + 1) = 0 ∨ m % (s + 1) = l % (s + 1)) (fun i ↦ (X i : MvPolynomial σ R))

/-- Specialization of `mk_lModSymm_eq_prod` along `aeval f` for `f : σ → S` (`l % (s + 1) ≠ 0`). -/
theorem mk_aeval_lModSymm_eq_prod {S : Type*} [CommSemiring S] [Algebra R S] (f : σ → S)
    {s l : ℕ} (hl : l % (s + 1) ≠ 0) :
    PowerSeries.mk (fun k ↦ aeval f (lModSymm σ R s l k)) =
      ∏ i : σ, (1 + (PowerSeries.C (f i) * PowerSeries.X) ^ (l % (s + 1))) *
        PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then f i ^ m else 0) := by
  simp_rw [aeval_lModSymm, one_add_pow_mul_mk_dvd_eq _ hl]
  exact mk_sum_piAntidiag_filter_eq_prod
    (fun m ↦ m % (s + 1) = 0 ∨ m % (s + 1) = l % (s + 1)) f

/-- Over any commutative semiring `R`, for `1 ≤ s`, the generating series of `modSymm σ R s`
factors over `i : σ` into `(1 + X i * t)` times `∑_{(s + 1) ∣ m} (X i * t) ^ m`. -/
theorem mk_modSymm_eq_prod {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun k ↦ modSymm σ R s k) =
      ∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) *
        PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then (X i : MvPolynomial σ R) ^ m else 0) := by
  have hmod : 1 % (s + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have hne : 1 % (s + 1) ≠ 0 := by omega
  simp_rw [modSymm_eq_lModSymm_one]
  simpa [hmod] using mk_lModSymm_eq_prod (σ := σ) (R := R) hne

/-- Specialization of `mk_modSymm_eq_prod` along `aeval f` for `f : σ → S` (`1 ≤ s`). -/
theorem mk_aeval_modSymm_eq_prod {S : Type*} [CommSemiring S] [Algebra R S] (f : σ → S)
    {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun k ↦ aeval f (modSymm σ R s k)) =
      ∏ i : σ, (1 + PowerSeries.C (f i) * PowerSeries.X) *
        PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then f i ^ m else 0) := by
  have hmod : 1 % (s + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have hne : 1 % (s + 1) ≠ 0 := by omega
  simp_rw [modSymm_eq_lModSymm_one]
  simpa [hmod] using mk_aeval_lModSymm_eq_prod (R := R) f hne

/-- Over any commutative semiring `R`, the generating series of `sElemSymm σ R s` is the finite
product `∏ i : σ, ∑ j ∈ range (s + 1), (X i * t) ^ j`. -/
theorem mk_sElemSymm_eq_prod_sum (s : ℕ) :
    PowerSeries.mk (fun k ↦ sElemSymm σ R s k) =
      ∏ i : σ, ∑ j ∈ Finset.range (s + 1),
        (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ j := by
  simp_rw [sElemSymm_def, sum_range_pow_eq_mk_le]
  exact mk_sum_piAntidiag_filter_eq_prod (fun m ↦ m ≤ s) (fun i ↦ (X i : MvPolynomial σ R))

/-- Specialization of `mk_sElemSymm_eq_prod_sum` along `aeval f` for `f : σ → S`. -/
theorem mk_aeval_sElemSymm_eq_prod_sum {S : Type*} [CommSemiring S] [Algebra R S] (f : σ → S)
    (s : ℕ) :
    PowerSeries.mk (fun k ↦ aeval f (sElemSymm σ R s k)) =
      ∏ i : σ, ∑ j ∈ Finset.range (s + 1), (PowerSeries.C (f i) * PowerSeries.X) ^ j := by
  simp_rw [aeval_sElemSymm, sum_range_pow_eq_mk_le]
  exact mk_sum_piAntidiag_filter_eq_prod (fun m ↦ m ≤ s) f

end SemiringGeneratingFunctions

section RingGeneratingFunctions

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Over a commutative ring `R`, whenever `l % (s + 1) ≠ 0`, clearing the denominator of the
`lModSymm` generating series yields
`(∑_k M_k^{(s,l)} t^k) * ∏_i (1 - (X_i t)^{s + 1}) = ∏_i (1 + (X_i t)^{l % (s + 1)})`. -/
theorem mk_lModSymm_mul_prod_one_sub {s l : ℕ} (hl : l % (s + 1) ≠ 0) :
    PowerSeries.mk (fun k ↦ lModSymm σ R s l k) *
        ∏ i : σ, (1 - (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (s + 1)) =
      ∏ i : σ, (1 + (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (l % (s + 1))) := by
  rw [mk_lModSymm_eq_prod hl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, mk_dvd_mul_one_sub_pow, mul_one]

/-- Rational-product form of the `lModSymm` generating series (`l % (s + 1) ≠ 0`) over a
commutative ring `R`, expressed via `Ring.inverse` on the unit factors
`1 - (C (X i) * X) ^ (s + 1)`. -/
theorem mk_lModSymm_eq_prod_mul_inverse {s l : ℕ} (hl : l % (s + 1) ≠ 0) :
    PowerSeries.mk (fun k ↦ lModSymm σ R s l k) =
      ∏ i : σ, (1 + (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (l % (s + 1))) *
        Ring.inverse (1 - (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (s + 1)) := by
  rw [mk_lModSymm_eq_prod hl]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ringInverse_one_sub_C_mul_X_pow]

/-- Over a commutative ring `R`, for `1 ≤ s`, clearing the denominator of the `modSymm`
generating series gives
`(∑_k M_k^{(s)} t^k) * ∏_i (1 - (X_i t)^{s + 1}) = ∏_i (1 + X_i t)`. -/
theorem mk_modSymm_mul_prod_one_sub {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun k ↦ modSymm σ R s k) *
        ∏ i : σ, (1 - (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (s + 1)) =
      ∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) := by
  rw [mk_modSymm_eq_prod hs, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, mk_dvd_mul_one_sub_pow, mul_one]

/-- Rational-product form of the `modSymm` generating series (`1 ≤ s`) over a commutative ring `R`,
expressed factorwise via `Ring.inverse`. -/
theorem mk_modSymm_eq_prod_mul_inverse {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun k ↦ modSymm σ R s k) =
      ∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) *
        Ring.inverse (1 - (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (s + 1)) := by
  rw [mk_modSymm_eq_prod hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ringInverse_one_sub_C_mul_X_pow]

/-- Quotient-of-products form of the `modSymm` generating series (`1 ≤ s`) over a commutative ring
`R`, multiplying `∏_i (1 + X_i t)` by `Ring.inverse (∏_i (1 - (X_i t)^{s + 1}))`. -/
theorem mk_modSymm_eq_mul_inverse_prod {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun k ↦ modSymm σ R s k) =
      (∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)) *
        Ring.inverse (∏ i : σ,
          (1 - (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (s + 1))) := by
  rw [mk_modSymm_eq_prod_mul_inverse hs, Finset.prod_mul_distrib,
    ringInverse_prod _ (fun i ↦ isUnit_one_sub_C_mul_X_pow _ s)]

/-- Over a commutative ring `R`, clearing the denominator of the `sElemSymm` generating series
gives `(∑_k E_k^{(s)} t^k) * ∏_i (1 - X_i t) = ∏_i (1 - (X_i t)^{s + 1})`. -/
theorem mk_sElemSymm_mul_prod_one_sub (s : ℕ) :
    PowerSeries.mk (fun k ↦ sElemSymm σ R s k) *
        ∏ i : σ, (1 - PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) =
      ∏ i : σ, (1 - (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (s + 1)) := by
  rw [mk_sElemSymm_eq_prod_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ sum_range_pow_mul_one_sub _ s

/-- Signed generating series of `sElemSymm` over a commutative ring `R`, obtained by rescaling
`t ↦ -t`: `∑_k (-1)^k E_k^{(s)} t^k = ∏_i ∑_{j=0}^s (-X_i t)^j`. -/
theorem mk_neg_one_pow_mul_sElemSymm_eq_prod_sum (s : ℕ) :
    PowerSeries.mk (fun k ↦ (-1 : MvPolynomial σ R) ^ k * sElemSymm σ R s k) =
      ∏ i : σ, ∑ j ∈ Finset.range (s + 1),
        (-(PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)) ^ j := by
  rw [← PowerSeries.rescale_mk, mk_sElemSymm_eq_prod_sum, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_mul, PowerSeries.rescale_C, PowerSeries.rescale_X, map_neg, map_one]
  congr 1; ring

/-- Over a commutative ring `R`, multiplying the signed `sElemSymm` generating series by
`∏_i (1 + X_i t)` yields `∏_i (1 - (-X_i t)^{s + 1})`. -/
theorem mk_neg_one_pow_mul_sElemSymm_mul_prod_one_add (s : ℕ) :
    PowerSeries.mk (fun k ↦ (-1 : MvPolynomial σ R) ^ k * sElemSymm σ R s k) *
        ∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) =
      ∏ i : σ, (1 - (-(PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)) ^ (s + 1)) := by
  rw [mk_neg_one_pow_mul_sElemSymm_eq_prod_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) =
      1 - (-(PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)) :=
    (sub_neg_eq_add _ _).symm
  rw [h1, sum_range_pow_mul_one_sub]

/-- Rational-product form of the signed `sElemSymm` generating series over a commutative ring `R`:
`∑_k (-1)^k E_k^{(s)} t^k = ∏_i (1 - (-X_i t)^{s + 1}) * Ring.inverse (1 + X_i t)`. -/
theorem mk_neg_one_pow_mul_sElemSymm_eq_prod_mul_inverse (s : ℕ) :
    PowerSeries.mk (fun k ↦ (-1 : MvPolynomial σ R) ^ k * sElemSymm σ R s k) =
      ∏ i : σ, (1 - (-(PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)) ^ (s + 1)) *
        Ring.inverse (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) := by
  have hunit : IsUnit (∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)) :=
    isUnit_finset_prod Finset.univ _ fun i _ ↦ isUnit_one_add_C_mul_X _
  have hinv := (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hunit).mpr
    (mk_neg_one_pow_mul_sElemSymm_mul_prod_one_add (σ := σ) (R := R) s)
  rw [hinv, ringInverse_prod _ (fun i ↦ isUnit_one_add_C_mul_X _), ← Finset.prod_mul_distrib]

end RingGeneratingFunctions

section AevalRingGeneratingFunctions

variable {σ R S : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] [CommRing S] [Algebra R S]

/-- Specialization of `mk_modSymm_mul_prod_one_sub` along `aeval f` for `f : σ → S` into any
commutative `R`-algebra ring `S` (`1 ≤ s`). -/
theorem mk_aeval_modSymm_mul_prod_one_sub (f : σ → S) {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun k ↦ aeval f (modSymm σ R s k)) *
        ∏ i : σ, (1 - (PowerSeries.C (f i) * PowerSeries.X) ^ (s + 1)) =
      ∏ i : σ, (1 + PowerSeries.C (f i) * PowerSeries.X) := by
  rw [mk_aeval_modSymm_eq_prod f hs, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, mk_dvd_mul_one_sub_pow, mul_one]

/-- Factorwise `Ring.inverse` generating series for `aeval f (modSymm σ R s k)` (`1 ≤ s`) in
`PowerSeries S`. -/
theorem mk_aeval_modSymm_eq_prod_mul_inverse (f : σ → S) {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun k ↦ aeval f (modSymm σ R s k)) =
      ∏ i : σ, (1 + PowerSeries.C (f i) * PowerSeries.X) *
        Ring.inverse (1 - (PowerSeries.C (f i) * PowerSeries.X) ^ (s + 1)) := by
  rw [mk_aeval_modSymm_eq_prod f hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ringInverse_one_sub_C_mul_X_pow]

/-- Quotient-of-products `Ring.inverse` generating series for `aeval f (modSymm σ R s k)` (`1 ≤ s`)
in `PowerSeries S`. -/
theorem mk_aeval_modSymm_eq_mul_inverse_prod (f : σ → S) {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun k ↦ aeval f (modSymm σ R s k)) =
      (∏ i : σ, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
        Ring.inverse (∏ i : σ, (1 - (PowerSeries.C (f i) * PowerSeries.X) ^ (s + 1))) := by
  rw [mk_aeval_modSymm_eq_prod_mul_inverse f hs, Finset.prod_mul_distrib,
    ringInverse_prod _ (fun i ↦ isUnit_one_sub_C_mul_X_pow (f i) s)]

/-- Combined unit-certification and `Ring.inverse` identity for the specialized `modSymm`
generating series (`1 ≤ s`) in `PowerSeries S`: the denominator product
`∏ i : σ, (1 - (C (f i) * X) ^ (s + 1))` is a unit and its `Ring.inverse` multiplies
`∏ i : σ, (1 + C (f i) * X)` to `∑_k aeval f (modSymm σ R s k) t^k`. -/
theorem isUnit_and_mk_aeval_modSymm_eq_mul_inverse_prod (f : σ → S) {s : ℕ} (hs : 1 ≤ s) :
    IsUnit (∏ i : σ, (1 - (PowerSeries.C (f i) * PowerSeries.X) ^ (s + 1))) ∧
      PowerSeries.mk (fun k ↦ aeval f (modSymm σ R s k)) =
        (∏ i : σ, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
          Ring.inverse (∏ i : σ, (1 - (PowerSeries.C (f i) * PowerSeries.X) ^ (s + 1))) :=
  ⟨isUnit_finset_prod Finset.univ _ fun i _ ↦ isUnit_one_sub_C_mul_X_pow (f i) s,
    mk_aeval_modSymm_eq_mul_inverse_prod f hs⟩

end AevalRingGeneratingFunctions

/-! ### 3. Symmetric-Function Convolutions -/

section SemiringConvolutions

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

private lemma stretch_mk_aeval_pow_hsymm (s : ℕ) :
    stretch (s + 1)
        (PowerSeries.mk fun j ↦
          aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (hsymm σ R j)) =
      ∏ i : σ,
        PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then (X i : MvPolynomial σ R) ^ m else 0) := by
  rw [TauCeti.mk_aeval_hsymm_eq_prod_mk_pow, stretch_prod (by omega : 0 < s + 1)]
  refine Finset.prod_congr rfl fun i _ ↦ stretch_mk_pow s (X i : MvPolynomial σ R)

private lemma mk_dvd_mul_sum_range_pow {A : Type*} [CommSemiring A] (a : A) (s : ℕ) :
    PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then a ^ m else 0) *
        (∑ q ∈ Finset.range (s + 1), (PowerSeries.C a * PowerSeries.X) ^ q) =
      PowerSeries.mk (fun m ↦ a ^ m) := by
  rw [← stretch_mk_pow s a, sum_range_pow_eq_mk_le]
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_stretch_mul (by omega : 0 < s + 1), PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single (m / (s + 1))]
  · have hdiv := Nat.div_add_mod m (s + 1)
    have hlt := Nat.mod_lt m (by omega : 0 < s + 1)
    have hmod : m - (s + 1) * (m / (s + 1)) ≤ s := by omega
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]; simp only [hmod, ↓reduceIte]
    rw [← pow_mul, ← pow_add]; congr 1; omega
  · intro r hr hne
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    have hlt_r : r + 1 ≤ m / (s + 1) := by omega
    have hmul : (s + 1) * (r + 1) ≤ m := by
      have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < s + 1)).mp hlt_r; rwa [mul_comm] at h1
    have hgt : ¬ m - (s + 1) * r ≤ s := by
      have hexp : (s + 1) * r + (s + 1) ≤ m := by simpa [Nat.mul_succ] using hmul
      omega
    rw [PowerSeries.coeff_mk]; simp [hgt]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

/-- Complete--elementary expansion of `modSymm` over any commutative semiring `R` (`1 ≤ s`):
`M_k^{(s)}(X) = ∑_{j = 0}^{⌊k / (s + 1)⌋} h_j(X^{s + 1}) * e_{k - (s + 1) j}(X)`. -/
theorem modSymm_eq_sum_aeval_pow_hsymm_mul_esymm {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    modSymm σ R s k =
      ∑ j ∈ Finset.range (k / (s + 1) + 1),
        aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (hsymm σ R j) *
          esymm σ R (k - (s + 1) * j) := by
  have hser : PowerSeries.mk (fun m ↦ modSymm σ R s m) =
      stretch (s + 1)
          (PowerSeries.mk fun j ↦
            aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (hsymm σ R j)) *
        PowerSeries.mk (fun m ↦ esymm σ R m) := by
    rw [mk_modSymm_eq_prod hs, Finset.prod_mul_distrib, mul_comm, stretch_mk_aeval_pow_hsymm,
      TauCeti.mk_esymm_eq_prod_one_add_X]
  have hcoeff := congrArg (PowerSeries.coeff k) hser
  rw [PowerSeries.coeff_mk, coeff_stretch_mul (by omega : 0 < s + 1)] at hcoeff
  simpa only [PowerSeries.coeff_mk] using hcoeff

/-- Over any commutative semiring `R` (`1 ≤ s`), the degree-`k` convolution of `esymm` and `hsymm`
equals the degree-`k` convolution of `modSymm` and `sElemSymm`:
`∑_{j = 0}^k e_j(X) * h_{k - j}(X) = ∑_{j = 0}^k M_j^{(s)}(X) * E_{k - j}^{(s)}(X)`. -/
theorem sum_esymm_mul_hsymm_eq_sum_modSymm_mul_sElemSymm {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), esymm σ R j * hsymm σ R (k - j) =
      ∑ j ∈ Finset.range (k + 1), modSymm σ R s j * sElemSymm σ R s (k - j) := by
  have hser : PowerSeries.mk (fun j ↦ esymm σ R j) * PowerSeries.mk (fun m ↦ hsymm σ R m) =
      PowerSeries.mk (fun j ↦ modSymm σ R s j) * PowerSeries.mk (fun m ↦ sElemSymm σ R s m) := by
    rw [mk_modSymm_eq_prod hs, mk_sElemSymm_eq_prod_sum, ← Finset.prod_mul_distrib]
    have hprod :
        (∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) *
            PowerSeries.mk (fun m ↦ if (s + 1) ∣ m then (X i : MvPolynomial σ R) ^ m else 0) *
            ∑ q ∈ Finset.range (s + 1),
              (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ q) =
          ∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) *
            PowerSeries.mk (fun m ↦ (X i : MvPolynomial σ R) ^ m) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, mk_dvd_mul_sum_range_pow]
    rw [hprod, Finset.prod_mul_distrib, ← TauCeti.mk_esymm_eq_prod_one_add_X,
      ← TauCeti.mk_hsymm_eq_prod_mk_pow]
  have hcoeff := congrArg (PowerSeries.coeff k) hser
  simpa only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk] using hcoeff

end SemiringConvolutions

section RingConvolutions

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

private lemma mk_neg_one_pow_hsymm_mul_modSymm {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.mk (fun j ↦ (-1 : MvPolynomial σ R) ^ j * hsymm σ R j) *
        PowerSeries.mk (fun m ↦ modSymm σ R s m) =
      stretch (s + 1)
        (PowerSeries.mk fun r ↦
          aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (hsymm σ R r)) := by
  have hneg_hsymm : PowerSeries.mk (fun j ↦ (-1 : MvPolynomial σ R) ^ j * hsymm σ R j) =
      ∏ i : σ, PowerSeries.mk (fun m ↦ (-(X i : MvPolynomial σ R)) ^ m) := by
    rw [← PowerSeries.rescale_mk, TauCeti.mk_hsymm_eq_prod_mk_pow, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      neg_pow (X i : MvPolynomial σ R) m]
  have hcancel : PowerSeries.mk (fun j ↦ (-1 : MvPolynomial σ R) ^ j * hsymm σ R j) *
      (∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)) = 1 := by
    rw [hneg_hsymm, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mk_neg_pow_mul_one_add_C_mul_X (X i : MvPolynomial σ R)
  rw [mk_modSymm_eq_prod hs, Finset.prod_mul_distrib, ← stretch_mk_aeval_pow_hsymm, ← mul_assoc,
    hcancel, one_mul]

/-- Odd-`s` signed orthogonality between `sElemSymm` and `modSymm` over any commutative ring `R`:
when `Odd s`, `∑_{i = 0}^k (-1)^i * E_i^{(s)}(X) * M_{k - i}^{(s)}(X) = δ_{k, 0}`. -/
theorem sum_range_neg_one_pow_sElemSymm_mul_modSymm {s : ℕ} (hs : Odd s) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        (-1 : MvPolynomial σ R) ^ i * sElemSymm σ R s i * modSymm σ R s (k - i) =
      if k = 0 then 1 else 0 := by
  have hs1 : 1 ≤ s := by obtain ⟨m, rfl⟩ := hs; omega
  have heven : Even (s + 1) := hs.add_one
  let P_add : PowerSeries (MvPolynomial σ R) :=
    ∏ i : σ, (1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)
  let P_sub : PowerSeries (MvPolynomial σ R) :=
    ∏ i : σ, (1 - (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (s + 1))
  have hE : PowerSeries.mk (fun i ↦ (-1 : MvPolynomial σ R) ^ i * sElemSymm σ R s i) * P_add =
      P_sub := by
    rw [mk_neg_one_pow_mul_sElemSymm_mul_prod_one_add]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [heven.neg_pow]
  have hM : PowerSeries.mk (fun m ↦ modSymm σ R s m) * P_sub = P_add :=
    mk_modSymm_mul_prod_one_sub hs1
  have hunit : IsUnit (P_add * P_sub) :=
    (isUnit_finset_prod Finset.univ _ fun i _ ↦ isUnit_one_add_C_mul_X _).mul
      (isUnit_finset_prod Finset.univ _ fun i _ ↦ isUnit_one_sub_C_mul_X_pow _ s)
  have hmul_eq :
      (PowerSeries.mk (fun i ↦ (-1 : MvPolynomial σ R) ^ i * sElemSymm σ R s i) *
          PowerSeries.mk (fun m ↦ modSymm σ R s m)) * (P_add * P_sub) =
        1 * (P_add * P_sub) := by
    calc
      (PowerSeries.mk (fun i ↦ (-1 : MvPolynomial σ R) ^ i * sElemSymm σ R s i) *
            PowerSeries.mk (fun m ↦ modSymm σ R s m)) * (P_add * P_sub)
          = (PowerSeries.mk (fun i ↦ (-1 : MvPolynomial σ R) ^ i * sElemSymm σ R s i) * P_add) *
              (PowerSeries.mk (fun m ↦ modSymm σ R s m) * P_sub) := by ring
      _ = P_sub * P_add := by rw [hE, hM]
      _ = 1 * (P_add * P_sub) := by ring
  have hser : PowerSeries.mk (fun i ↦ (-1 : MvPolynomial σ R) ^ i * sElemSymm σ R s i) *
      PowerSeries.mk (fun m ↦ modSymm σ R s m) = 1 :=
    hunit.mul_left_inj.mp hmul_eq
  have hcoeff := congrArg (PowerSeries.coeff k) hser
  simpa only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_one] using hcoeff

/-- Positive-degree vanishing (`1 ≤ k`) of the odd-`s` signed convolution between `sElemSymm` and
`modSymm` over a commutative ring `R`. -/
theorem sum_range_neg_one_pow_sElemSymm_mul_modSymm_eq_zero {s : ℕ} (hs : Odd s) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
        (-1 : MvPolynomial σ R) ^ i * sElemSymm σ R s i * modSymm σ R s (k - i) = 0 := by
  rw [sum_range_neg_one_pow_sElemSymm_mul_modSymm hs]
  have hne : k ≠ 0 := by omega
  simp [hne]

/-- Inversion formula expressing `h_k(X^{s + 1})` (`1 ≤ s`) as the signed convolution of `hsymm`
and `modSymm` of total degree `k * (s + 1)` over a commutative ring `R`. -/
theorem aeval_pow_hsymm_eq_sum_modSymm {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (hsymm σ R k) =
      ∑ j ∈ Finset.range (k * (s + 1) + 1),
        (-1 : MvPolynomial σ R) ^ j * hsymm σ R j * modSymm σ R s (k * (s + 1) - j) := by
  have hcoeff := congrArg (PowerSeries.coeff ((s + 1) * k))
    (mk_neg_one_pow_hsymm_mul_modSymm (σ := σ) (R := R) hs)
  rw [coeff_stretch_mul_self (by omega : 0 < s + 1), PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_comm (s + 1) k] at hcoeff
  simpa only [PowerSeries.coeff_mk] using hcoeff.symm

/-- Vanishing of the signed convolution `∑_{j = 0}^k (-1)^j * h_j(X) * M_{k - j}^{(s)}(X)` (`1 ≤ s`)
whenever `¬ (s + 1) ∣ k` over a commutative ring `R`. -/
theorem sum_neg_one_pow_hsymm_mul_modSymm_eq_zero {s : ℕ} (hs : 1 ≤ s) {k : ℕ}
    (hk : ¬ (s + 1) ∣ k) :
    ∑ j ∈ Finset.range (k + 1),
        (-1 : MvPolynomial σ R) ^ j * hsymm σ R j * modSymm σ R s (k - j) = 0 := by
  have hcoeff :=
    congrArg (PowerSeries.coeff k) (mk_neg_one_pow_hsymm_mul_modSymm (σ := σ) (R := R) hs)
  rw [coeff_stretch, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simpa only [PowerSeries.coeff_mk, hk, ↓reduceIte] using hcoeff

/-- Inversion formula expressing `e_k(X)` (`1 ≤ s`) via `e_j(X^{s + 1})` and `modSymm` over a
commutative ring `R`:
`e_k(X) = ∑_{j = 0}^{⌊k / (s + 1)⌋} (-1)^j * e_j(X^{s + 1}) * M_{k - j (s + 1)}^{(s)}(X)`. -/
theorem esymm_eq_sum_aeval_pow_esymm_mul_modSymm {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    esymm σ R k =
      ∑ j ∈ Finset.range (k / (s + 1) + 1),
        (-1 : MvPolynomial σ R) ^ j *
          aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (esymm σ R j) *
          modSymm σ R s (k - j * (s + 1)) := by
  let φ : MvPolynomial σ R →+* MvPolynomial σ R :=
    (aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1))).toRingHom
  have hesymm_pow :
      PowerSeries.mk (fun j ↦ (-1 : MvPolynomial σ R) ^ j *
          aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (esymm σ R j)) =
        ∏ i : σ, (1 - PowerSeries.C ((X i : MvPolynomial σ R) ^ (s + 1)) * PowerSeries.X) := by
    have hmap := congrArg (PowerSeries.map φ)
      (TauCeti.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (σ := σ) R)
    have hlhs : PowerSeries.map φ
          (PowerSeries.mk fun n ↦ (-1 : MvPolynomial σ R) ^ n * esymm σ R n) =
        PowerSeries.mk (fun j ↦ (-1 : MvPolynomial σ R) ^ j *
          aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (esymm σ R j)) :=
      PowerSeries.ext fun j ↦ by simp [φ, PowerSeries.coeff_map]
    have hrhs : PowerSeries.map φ
          (∏ i : σ, (1 - PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)) =
        ∏ i : σ, (1 - PowerSeries.C ((X i : MvPolynomial σ R) ^ (s + 1)) * PowerSeries.X) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp [φ]
    rwa [hlhs, hrhs] at hmap
  have hstretch :
      stretch (s + 1)
          (PowerSeries.mk fun j ↦ (-1 : MvPolynomial σ R) ^ j *
            aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (esymm σ R j)) =
        ∏ i : σ, (1 - (PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X) ^ (s + 1)) := by
    rw [hesymm_pow, stretch_prod (by omega : 0 < s + 1)]
    exact Finset.prod_congr rfl fun i _ ↦ stretch_one_sub_C_mul_X s (X i : MvPolynomial σ R)
  have hser :
      stretch (s + 1)
          (PowerSeries.mk fun j ↦ (-1 : MvPolynomial σ R) ^ j *
            aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (esymm σ R j)) *
        PowerSeries.mk (fun m ↦ modSymm σ R s m) =
      PowerSeries.mk (fun m ↦ esymm σ R m) := by
    rw [hstretch, mul_comm, mk_modSymm_mul_prod_one_sub hs, ← TauCeti.mk_esymm_eq_prod_one_add_X]
  have hcoeff := congrArg (PowerSeries.coeff k) hser
  rw [coeff_stretch_mul (by omega : 0 < s + 1), PowerSeries.coeff_mk] at hcoeff
  rw [← hcoeff]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_comm (s + 1) j]

end RingConvolutions

/-! ### 4. All-Ones Evaluation of `modSymm` -/

section AllOnesEval

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

omit [DecidableEq σ] in
private lemma aeval_const_one_esymm {S : Type*} [CommSemiring S] [Algebra R S] (m : ℕ) :
    aeval (fun _ : σ ↦ (1 : S)) (esymm σ R m) = ((Fintype.card σ).choose m : S) := by
  rw [esymm, map_sum]
  have h1 : ∀ t ∈ (Finset.univ : Finset σ).powersetCard m,
      aeval (fun _ : σ ↦ (1 : S)) (∏ i ∈ t, (X i : MvPolynomial σ R)) = 1 := fun t _ ↦ by
    simp [map_prod]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_one]

private lemma aeval_const_one_pow_hsymm {S : Type*} [CommSemiring S] [Algebra R S] (s j : ℕ) :
    aeval (fun _ : σ ↦ (1 : S))
        (aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1)) (hsymm σ R j)) =
      ((j + Fintype.card σ - 1).choose j : S) := by
  rw [hsymm, map_sum, map_sum]
  have h1 : ∀ t ∈ (Finset.univ : Finset (Sym σ j)),
      aeval (fun _ : σ ↦ (1 : S))
          (aeval (fun i ↦ (X i : MvPolynomial σ R) ^ (s + 1))
            ((t.1.map (X : σ → MvPolynomial σ R)).prod)) = 1 := fun t _ ↦ by
    simp [map_multiset_prod, Multiset.map_map]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Sym.card_sym_eq_choose,
    add_comm (Fintype.card σ) j, nsmul_one]

/-- All-ones evaluation of `modSymm σ R s k` (`1 ≤ s`) valid for every finite variable type `σ`
(including empty `σ`), using `(j + Fintype.card σ - 1).choose j` for the multichoose factor. -/
theorem aeval_const_one_modSymm_all {S : Type*} [CommSemiring S] [Algebra R S] {s : ℕ}
    (hs : 1 ≤ s) (k : ℕ) :
    aeval (fun _ : σ ↦ (1 : S)) (modSymm σ R s k) =
      ∑ j ∈ Finset.range (k / (s + 1) + 1),
        ((Fintype.card σ).choose (k - j * (s + 1)) *
          (j + Fintype.card σ - 1).choose j : S) := by
  rw [modSymm_eq_sum_aeval_pow_hsymm_mul_esymm hs, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_const_one_pow_hsymm, aeval_const_one_esymm, mul_comm (s + 1) j, mul_comm]

/-- Ring all-ones evaluation of `modSymm σ R s k` (`1 ≤ s`) valid for every `[Fintype σ]`. -/
theorem eval_const_one_modSymm_all {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    eval (fun _ : σ ↦ (1 : R)) (modSymm σ R s k) =
      ∑ j ∈ Finset.range (k / (s + 1) + 1),
        ((Fintype.card σ).choose (k - j * (s + 1)) *
          (j + Fintype.card σ - 1).choose j : R) :=
  aeval_const_one_modSymm_all hs k

/-- All-ones evaluation of `modSymm σ R s k` (`1 ≤ s`) on any nonempty finite alphabet `σ`:
`M_k^{(s)}(1, …, 1) = ∑_{j = 0}^{⌊k / (s + 1)⌋} (|σ|).choose (k - j(s + 1)) *
  (j + |σ| - 1).choose (|σ| - 1)`. -/
theorem aeval_const_one_modSymm {S : Type*} [CommSemiring S] [Algebra R S] [Nonempty σ] {s : ℕ}
    (hs : 1 ≤ s) (k : ℕ) :
    aeval (fun _ : σ ↦ (1 : S)) (modSymm σ R s k) =
      ∑ j ∈ Finset.range (k / (s + 1) + 1),
        ((Fintype.card σ).choose (k - j * (s + 1)) *
          (j + Fintype.card σ - 1).choose (Fintype.card σ - 1) : S) := by
  rw [aeval_const_one_modSymm_all hs]
  have hcard : 1 ≤ Fintype.card σ := Fintype.card_pos
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym := Nat.choose_symm (by omega : Fintype.card σ - 1 ≤ j + Fintype.card σ - 1)
  have hsub : j + Fintype.card σ - 1 - (Fintype.card σ - 1) = j := by omega
  rw [hsub] at hsym; rw [hsym]

/-- Ring all-ones evaluation of `modSymm σ R s k` (`1 ≤ s`) on any nonempty `[Fintype σ]`. -/
theorem eval_const_one_modSymm [Nonempty σ] {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    eval (fun _ : σ ↦ (1 : R)) (modSymm σ R s k) =
      ∑ j ∈ Finset.range (k / (s + 1) + 1),
        ((Fintype.card σ).choose (k - j * (s + 1)) *
          (j + Fintype.card σ - 1).choose (Fintype.card σ - 1) : R) :=
  aeval_const_one_modSymm hs k

end AllOnesEval

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section GFSharpnessWitnesses

/- Concrete intended-domain evaluations and hypothesis-sharpness counterexamples over `ℤ` and
`Fin 2` (together with `Fin 0`):
- non-vacuity on `(σ, R) = (Fin 2, ℤ)` at `s = 3` (`Odd 3`) and `s = 2` (`aeval_const_one_modSymm`
  at `k = 3` equals `2`);
- sharpness of `Odd s` in `sum_range_neg_one_pow_sElemSymm_mul_modSymm`: at even `s = 2` (`1 ≤ s`)
  and `k = 3` on `Fin 2`, the signed convolution does not vanish;
- sharpness of `1 ≤ s` in `mk_modSymm_mul_prod_one_sub`: at `s = 0` on `Fin 2`, the product does
  not equal `∏ i, (1 + C (X i) * X)`;
- sharpness of `[Nonempty σ]` in `aeval_const_one_modSymm`: on `σ = Fin 0` at `(s, k) = (1, 2)`,
  the `[Nonempty σ]` formula evaluates to `1` while `aeval 1 (modSymm (Fin 0) ℤ 1 2) = 0`, whereas
  `aeval_const_one_modSymm_all` holds on `Fin 0` at both `k = 0` and `k = 2`;
- sharpness of the exponent/step `s + 1` versus `s` in `aeval_pow_hsymm_eq_sum_modSymm` at
  `(σ, R, s, k) = (Fin 2, ℤ, 2, 1)`. -/
private theorem exists_modularSymmetric_gf_witness :
    Nontrivial ℤ ∧ Nontrivial (Fin 2) ∧
      (∑ i ∈ Finset.range (3 + 1),
          (-1 : MvPolynomial (Fin 2) ℤ) ^ i * sElemSymm (Fin 2) ℤ 3 i *
            modSymm (Fin 2) ℤ 3 (3 - i) = 0 ∧
        aeval (fun _ : Fin 2 ↦ (1 : ℤ)) (modSymm (Fin 2) ℤ 2 3) = 2) ∧
      (1 ≤ 2 ∧ ∑ i ∈ Finset.range (3 + 1),
          (-1 : MvPolynomial (Fin 2) ℤ) ^ i * sElemSymm (Fin 2) ℤ 2 i *
            modSymm (Fin 2) ℤ 2 (3 - i) ≠ 0) ∧
      (PowerSeries.mk (fun k ↦ modSymm (Fin 2) ℤ 0 k) *
          ∏ i : Fin 2, (1 - (PowerSeries.C (X i : MvPolynomial (Fin 2) ℤ) * PowerSeries.X) ^
            (0 + 1)) ≠
        ∏ i : Fin 2, (1 + PowerSeries.C (X i : MvPolynomial (Fin 2) ℤ) * PowerSeries.X)) ∧
      (aeval (fun _ : Fin 0 ↦ (1 : ℤ)) (modSymm (Fin 0) ℤ 1 2) ≠
          ∑ j ∈ Finset.range (2 / (1 + 1) + 1),
            ((Fintype.card (Fin 0)).choose (2 - j * (1 + 1)) *
              (j + Fintype.card (Fin 0) - 1).choose (Fintype.card (Fin 0) - 1) : ℤ) ∧
        aeval (fun _ : Fin 0 ↦ (1 : ℤ)) (modSymm (Fin 0) ℤ 1 0) = 1 ∧
        aeval (fun _ : Fin 0 ↦ (1 : ℤ)) (modSymm (Fin 0) ℤ 1 2) = 0) ∧
      (aeval (fun i ↦ (X i : MvPolynomial (Fin 2) ℤ) ^ 2) (hsymm (Fin 2) ℤ 1) ≠
          ∑ j ∈ Finset.range (1 * (2 + 1) + 1),
            (-1 : MvPolynomial (Fin 2) ℤ) ^ j * hsymm (Fin 2) ℤ j *
              modSymm (Fin 2) ℤ 2 (1 * (2 + 1) - j) ∧
        aeval (fun i ↦ (X i : MvPolynomial (Fin 2) ℤ) ^ 2) (hsymm (Fin 2) ℤ 1) ≠
          ∑ j ∈ Finset.range (1 * 2 + 1),
            (-1 : MvPolynomial (Fin 2) ℤ) ^ j * hsymm (Fin 2) ℤ j *
              modSymm (Fin 2) ℤ 2 (1 * 2 - j)) := by
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hpos_conv : ∑ i ∈ Finset.range (3 + 1),
      (-1 : MvPolynomial (Fin 2) ℤ) ^ i * sElemSymm (Fin 2) ℤ 3 i *
        modSymm (Fin 2) ℤ 3 (3 - i) = 0 :=
    sum_range_neg_one_pow_sElemSymm_mul_modSymm_eq_zero hodd3 (by omega)
  have hpos_eval : aeval (fun _ : Fin 2 ↦ (1 : ℤ)) (modSymm (Fin 2) ℤ 2 3) = 2 := by
    rw [aeval_const_one_modSymm (by omega : 1 ≤ 2), Fintype.card_fin]; decide
  have hfail_even : ∑ i ∈ Finset.range (3 + 1),
      (-1 : MvPolynomial (Fin 2) ℤ) ^ i * sElemSymm (Fin 2) ℤ 2 i *
        modSymm (Fin 2) ℤ 2 (3 - i) ≠ 0 := by
    intro h; have hev := congrArg (eval ![1, 0]) h
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, eval_sElemSymm, eval_modSymm] at hev
    revert hev; decide
  have hfail_s0 : PowerSeries.mk (fun k ↦ modSymm (Fin 2) ℤ 0 k) *
        ∏ i : Fin 2, (1 - (PowerSeries.C (X i : MvPolynomial (Fin 2) ℤ) * PowerSeries.X) ^
          (0 + 1)) ≠
      ∏ i : Fin 2, (1 + PowerSeries.C (X i : MvPolynomial (Fin 2) ℤ) * PowerSeries.X) := by
    intro h
    have h1 : PowerSeries.mk (fun k ↦ modSymm (Fin 2) ℤ 0 k) *
        ∏ i : Fin 2, (1 - (PowerSeries.C (X i : MvPolynomial (Fin 2) ℤ) * PowerSeries.X) ^
          (0 + 1)) = 1 := by
      have hmod : (fun k ↦ modSymm (Fin 2) ℤ 0 k) = fun k ↦ hsymm (Fin 2) ℤ k :=
        funext fun k ↦ modSymm_zero_eq_hsymm k
      rw [hmod, TauCeti.mk_hsymm_eq_prod_mk_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [pow_one]
        exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (X i : MvPolynomial (Fin 2) ℤ)
    rw [h1, ← TauCeti.mk_esymm_eq_prod_one_add_X] at h
    have hc1 := congrArg (fun F ↦ eval ![1, 0] (PowerSeries.coeff 1 F)) h
    simp only [PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, map_zero, PowerSeries.coeff_mk,
      esymm_one, Fin.sum_univ_two, map_add, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero] at hc1
    norm_num at hc1
  have hfin0_0 : aeval (fun _ : Fin 0 ↦ (1 : ℤ)) (modSymm (Fin 0) ℤ 1 0) = 1 := by
    rw [modSymm_zero_deg, map_one]
  have hfin0_2 : aeval (fun _ : Fin 0 ↦ (1 : ℤ)) (modSymm (Fin 0) ℤ 1 2) = 0 := by
    rw [modSymm_of_isEmpty]; simp
  have hfail_empty_nat : aeval (fun _ : Fin 0 ↦ (1 : ℤ)) (modSymm (Fin 0) ℤ 1 2) ≠
      ∑ j ∈ Finset.range (2 / (1 + 1) + 1),
        ((Fintype.card (Fin 0)).choose (2 - j * (1 + 1)) *
          (j + Fintype.card (Fin 0) - 1).choose (Fintype.card (Fin 0) - 1) : ℤ) := by
    rw [hfin0_2, Fintype.card_fin]; decide
  have hfail_step1 : aeval (fun i ↦ (X i : MvPolynomial (Fin 2) ℤ) ^ 2) (hsymm (Fin 2) ℤ 1) ≠
      ∑ j ∈ Finset.range (1 * (2 + 1) + 1),
        (-1 : MvPolynomial (Fin 2) ℤ) ^ j * hsymm (Fin 2) ℤ j *
          modSymm (Fin 2) ℤ 2 (1 * (2 + 1) - j) := by
    rw [← aeval_pow_hsymm_eq_sum_modSymm (by omega : 1 ≤ 2) 1]
    intro h; have hev := congrArg (eval ![2, 0]) h; simp [hsymm_one, Fin.sum_univ_two] at hev
  have hfail_step2 : aeval (fun i ↦ (X i : MvPolynomial (Fin 2) ℤ) ^ 2) (hsymm (Fin 2) ℤ 1) ≠
      ∑ j ∈ Finset.range (1 * 2 + 1),
        (-1 : MvPolynomial (Fin 2) ℤ) ^ j * hsymm (Fin 2) ℤ j *
          modSymm (Fin 2) ℤ 2 (1 * 2 - j) := by
    rw [show 1 * 2 = 2 by rfl,
      sum_neg_one_pow_hsymm_mul_modSymm_eq_zero (by omega : 1 ≤ 2) (by decide : ¬ (2 + 1) ∣ 2)]
    intro h; have hev := congrArg (eval ![1, 0]) h; simp [hsymm_one, Fin.sum_univ_two] at hev
  exact ⟨inferInstance, inferInstance, ⟨hpos_conv, hpos_eval⟩, ⟨by omega, hfail_even⟩, hfail_s0,
    ⟨hfail_empty_nat, hfin0_0, hfin0_2⟩, ⟨hfail_step1, hfail_step2⟩⟩

end GFSharpnessWitnesses

end PaperLib.MvPolynomial
