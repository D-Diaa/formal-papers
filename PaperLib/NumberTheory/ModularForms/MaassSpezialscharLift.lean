module

public import PaperLib.NumberTheory.ModularForms.JacobiForms.JacobiCoeffPeriodicity
public import PaperLib.NumberTheory.ModularForms.JacobiForms.ThetaDecomposition
public import PaperLib.NumberTheory.ModularForms.JacobiForms.IndexRaisingOperator
public import PaperLib.NumberTheory.ModularForms.JacobiForms.MaassRecurrenceSpace
public import PaperLib.NumberTheory.ModularForms.JacobiForms.AndrianovSpinorFactor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Maass Spezialschar Lift and Saito–Kurokawa Spinor Theory

This headline textbook synthesis module unifies the Eichler–Zagier index-raising operators $V_\ell$,
elliptic and discriminant periodicity of Jacobi Fourier expansions, Kohnen's plus-space scalar
correspondence, the genus-two Maass Spezialschar $\mathcal{S}_k^{\mathrm{Maass}}$, and the
Andrianov–Zagier local and global spinor $L$-function factorization, following:
- M. Eichler and D. Zagier (1985), *The Theory of Jacobi Forms*, Progress in Math. 55, Birkhäuser,
  Chapter I, §4 and Chapter II, §6;
- A. N. Andrianov (1979), *Modular descent and the Saito–Kurokawa conjecture*, Invent. Math. 53,
  267–280;
- D. Zagier (1981), *Sur la conjecture de Saito–Kurokawa (d'après H. Maass)*, Séminaire
  Delange–Pisot–Poitou 1979–80, Birkhäuser, 371–394.

## Main declarations

- **Index-Raising on Periodic Spaces**: `JacobiForm.indexRaiseAnalyticLinearMap`,
  `JacobiForm.indexRaiseCoeffLinearMap`, `JacobiForm.IsEllipticPeriodicCoeff.indexRaiseCoeff`,
  `JacobiForm.IsDiscPeriodicCoeff.indexRaiseCoeff`, `JacobiForm.indexRaiseDiscSubmoduleMap`.
- **Fourier–Jacobi Slice Theorem**: `JacobiForm.spezialscharSliceLinearMap`,
  `JacobiForm.fourierJacobiCoeff_maassLiftCoeff_eq_indexRaiseCoeff`,
  `JacobiForm.spezialscharSlice_eq_indexRaiseCoeff`, `JacobiForm.spezialscharSlice_hecke_comp`,
  `JacobiForm.spezialscharSlice_two_hecke_ne_four`.
- **Analytic Maass Lift & Kohnen Isomorphism**: `JacobiForm.jacobiCuspOneCoeff`,
  `JacobiForm.jacobiCuspOneCoeffLinearMap`, `JacobiForm.analyticMaassLift`,
  `JacobiForm.analyticMaassLift_injective`, `JacobiForm.kohnenPlusCuspSubmodule`,
  `JacobiForm.kohnenPlusCuspToMaassLinearEquiv`, `JacobiForm.igusaChiTenMaassLift`,
  `JacobiForm.chiTwelveMaassLift`.
- **Saito–Kurokawa Spinor Factorization**: `JacobiForm.cuspDiscLift`,
  `JacobiForm.fourierJacobiCoeff_maassLift_eq_skHeckeMaassCoeff`,
  `JacobiForm.saitoKurokawa_hecke_descent_of_cusp`,
  `JacobiForm.saitoKurokawa_local_spinor_factorization`,
  `JacobiForm.saitoKurokawa_formal_euler_inverse`,
  `JacobiForm.saitoKurokawa_global_spinor_lseries`,
  `JacobiForm.saitoKurokawa_chi10_and_sharpness`.
-/

@[expose] public noncomputable section

open Complex Finset Function Polynomial
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm Real

namespace JacobiForm

/-! ### Private Definitional Bridges to Precompiled Sub-Pillar Carriers -/

private lemma indexRaiseCoeff_eq_sum (k : ℤ) (ℓ : ℕ) (c : ℕ → ℤ → ℂ) (n : ℕ) (r : ℤ) :
    indexRaiseCoeff k ℓ c n r =
      ∑ a ∈ (Nat.divisors ℓ).filter (fun a ↦ a ∣ n ∧ (a : ℤ) ∣ r),
        (a : ℂ) ^ (k - 1) * c ((n * ℓ) / (a ^ 2)) (r / (a : ℤ)) :=
  rfl

private lemma ellipticScaleCoeff_eq_ite (ℓ : ℕ) (c : ℕ → ℤ → ℂ) (n : ℕ) (r : ℤ) :
    ellipticScaleCoeff ℓ c n r = if (ℓ : ℤ) ∣ r then c n (r / (ℓ : ℤ)) else 0 :=
  rfl

private lemma fourierJacobiCoeff_eq_eval (A : HalfIntSym2 → ℂ) (m n : ℕ) (r : ℤ) :
    fourierJacobiCoeff A m n r = A ⟨(n : ℤ), r, (m : ℤ)⟩ :=
  rfl

private lemma halfIntSym2_isPosDef_iff (T : HalfIntSym2) :
    T.IsPosDef ↔ 0 < T.n ∧ 0 < T.m ∧ 0 < 4 * T.n * T.m - T.r ^ 2 :=
  Iff.rfl

private lemma skHeckeMaassCoeff_eq_sum {R : Type*} [CommRing R] (k : ℕ) (C : ℤ → R)
    (n r : ℤ) (m : ℕ) :
    skHeckeMaassCoeff k C n r m =
      ∑ d ∈ (Nat.gcd (Int.gcd n r) m).divisors,
        (d : R) ^ (k - 1) * C ((4 * n * (m : ℤ) - r ^ 2) / (d : ℤ) ^ 2) :=
  rfl

private lemma skHeckeT_eq_add {R : Type*} [CommRing R] (k : ℕ) (p ap : R) :
    skHeckeT k p ap = ap + p ^ (k - 1) + p ^ (k - 2) :=
  rfl

/-! ### 1. Index-Raising Operators on Periodic and Discriminant-Periodic Spaces -/

/-- $\mathbb{C}$-linear Eichler–Zagier analytic index-raising operator $V_{k, \ell}^{\mathrm{an}}$
on two-variable functions $\varphi : \mathbb{H} \to \mathbb{C} \to \mathbb{C}$
(`\label{def:msl-index-raise-linear-maps}`). -/
def indexRaiseAnalyticLinearMap (k : ℤ) (ℓ : ℕ) :
    (ℍ → ℂ → ℂ) →ₗ[ℂ] (ℍ → ℂ → ℂ) where
  toFun := indexRaiseAnalytic k ℓ
  map_add' := indexRaiseAnalytic_add k ℓ
  map_smul' := indexRaiseAnalytic_smul k ℓ

/-- Application of `indexRaiseAnalyticLinearMap` evaluates to `indexRaiseAnalytic`
(`\label{def:msl-index-raise-linear-maps}`). -/
@[simp]
theorem indexRaiseAnalyticLinearMap_apply (k : ℤ) (ℓ : ℕ) (φ : ℍ → ℂ → ℂ) :
    indexRaiseAnalyticLinearMap k ℓ φ = indexRaiseAnalytic k ℓ φ :=
  rfl

/-- $\mathbb{C}$-linear Eichler–Zagier Fourier-coefficient index-raising operator
$V_{k, \ell}^{\mathrm{coeff}}$ on coefficient tables $c : \mathbb{N} \to \mathbb{Z} \to \mathbb{C}$
(`\label{def:msl-index-raise-linear-maps}`). -/
def indexRaiseCoeffLinearMap (k : ℤ) (ℓ : ℕ) :
    (ℕ → ℤ → ℂ) →ₗ[ℂ] (ℕ → ℤ → ℂ) where
  toFun := indexRaiseCoeff k ℓ
  map_add' := indexRaiseCoeff_add k ℓ
  map_smul' := indexRaiseCoeff_smul k ℓ

/-- Application of `indexRaiseCoeffLinearMap` evaluates to `indexRaiseCoeff`
(`\label{def:msl-index-raise-linear-maps}`). -/
@[simp]
theorem indexRaiseCoeffLinearMap_apply (k : ℤ) (ℓ : ℕ) (c : ℕ → ℤ → ℂ) :
    indexRaiseCoeffLinearMap k ℓ c = indexRaiseCoeff k ℓ c :=
  rfl

private lemma dvd_shift_terms {m ℓ a : ℕ} {r lam : ℤ} (ha : a ∈ Nat.divisors ℓ) :
    (a : ℤ) ∣ 2 * ((m * ℓ : ℕ) : ℤ) * lam ∧
      ((a : ℤ) ∣ r → (a : ℤ) ∣ lam * r + ((m * ℓ : ℕ) : ℤ) * lam ^ 2) := by
  have haℓ : (a : ℤ) ∣ (ℓ : ℤ) := Int.ofNat_dvd.mpr (Nat.mem_divisors.mp ha).1
  refine ⟨?_, fun har ↦ ?_⟩
  · rcases haℓ with ⟨d, hd⟩
    refine ⟨2 * (m : ℤ) * d * lam, ?_⟩
    push_cast
    rw [hd]
    ring
  · rcases haℓ with ⟨d, hd⟩
    rcases har with ⟨r₀, hr₀⟩
    refine ⟨lam * r₀ + (m : ℤ) * d * lam ^ 2, ?_⟩
    push_cast
    rw [hd, hr₀]
    ring

private lemma indexRaise_elliptic_filter_eq {m ℓ n n' : ℕ} {r r' lam : ℤ}
    (hr' : r' = r + 2 * ((m * ℓ : ℕ) : ℤ) * lam)
    (hn' : (n' : ℤ) = (n : ℤ) + lam * r + ((m * ℓ : ℕ) : ℤ) * lam ^ 2) :
    (Nat.divisors ℓ).filter (fun a ↦ a ∣ n' ∧ (a : ℤ) ∣ r') =
      (Nat.divisors ℓ).filter (fun a ↦ a ∣ n ∧ (a : ℤ) ∣ r) := by
  ext a
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨ha, han', har'⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, han, har⟩ ↦ ⟨ha, ?_⟩⟩
  · obtain ⟨hshift_r, hshift_n_imp⟩ := dvd_shift_terms (m := m) (r := r) (lam := lam) ha
    have har : (a : ℤ) ∣ r := by
      rw [hr'] at har'
      exact (Int.dvd_add_left hshift_r).mp har'
    have han'Z : (a : ℤ) ∣ (n : ℤ) + (lam * r + ((m * ℓ : ℕ) : ℤ) * lam ^ 2) := by
      rw [← add_assoc, ← hn']
      exact Int.ofNat_dvd.mpr han'
    exact ⟨Int.ofNat_dvd.mp ((Int.dvd_add_left (hshift_n_imp har)).mp han'Z), har⟩
  · obtain ⟨hshift_r, hshift_n_imp⟩ := dvd_shift_terms (m := m) (r := r) (lam := lam) ha
    have har' : (a : ℤ) ∣ r' := hr' ▸ dvd_add har hshift_r
    have han'Z : (a : ℤ) ∣ (n' : ℤ) := by
      rw [hn', add_assoc]
      exact dvd_add (Int.ofNat_dvd.mpr han) (hshift_n_imp har)
    exact ⟨Int.ofNat_dvd.mp han'Z, har'⟩

private lemma indexRaise_elliptic_summand_shift {m ℓ n n' a : ℕ} {r r' lam : ℤ}
    (ha : a ∈ Nat.divisors ℓ) (han : a ∣ n) (han' : a ∣ n') (har : (a : ℤ) ∣ r)
    (hr' : r' = r + 2 * ((m * ℓ : ℕ) : ℤ) * lam)
    (hn' : (n' : ℤ) = (n : ℤ) + lam * r + ((m * ℓ : ℕ) : ℤ) * lam ^ 2) :
    r' / (a : ℤ) = r / (a : ℤ) + 2 * (m : ℤ) * (((ℓ / a : ℕ) : ℤ) * lam) ∧
      (((n' * ℓ) / (a ^ 2) : ℕ) : ℤ) =
        (((n * ℓ) / (a ^ 2) : ℕ) : ℤ) +
          (((ℓ / a : ℕ) : ℤ) * lam) * (r / (a : ℤ)) +
          (m : ℤ) * (((ℓ / a : ℕ) : ℤ) * lam) ^ 2 := by
  have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
  have haZ_ne : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have ha2Z_ne : (a : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 haZ_ne
  have ha_dvd : a ∣ ℓ := (Nat.mem_divisors.mp ha).1
  set d : ℕ := ℓ / a
  have hadZ : (a : ℤ) * (d : ℤ) = (ℓ : ℤ) := by exact_mod_cast Nat.mul_div_cancel' ha_dvd
  have hr_mul : (a : ℤ) * (r / (a : ℤ)) = r := Int.mul_ediv_cancel' har
  have hr_div : r' / (a : ℤ) = r / (a : ℤ) + 2 * (m : ℤ) * ((d : ℤ) * lam) := by
    have hr'_eq : r' = (a : ℤ) * (r / (a : ℤ) + 2 * (m : ℤ) * ((d : ℤ) * lam)) := by
      rw [hr']
      push_cast
      rw [← hadZ]
      linear_combination -hr_mul
    rw [hr'_eq, Int.mul_ediv_cancel_left _ haZ_ne]
  have hn_mul : (a : ℤ) ^ 2 * (((n * ℓ) / (a ^ 2) : ℕ) : ℤ) = (n : ℤ) * (ℓ : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (sq a ▸ mul_dvd_mul han ha_dvd)
  have hn'_mul : (a : ℤ) ^ 2 * (((n' * ℓ) / (a ^ 2) : ℕ) : ℤ) = (n' : ℤ) * (ℓ : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (sq a ▸ mul_dvd_mul han' ha_dvd)
  refine ⟨hr_div, mul_left_cancel₀ ha2Z_ne ?_⟩
  calc
    (a : ℤ) ^ 2 * (((n' * ℓ) / (a ^ 2) : ℕ) : ℤ) = (n' : ℤ) * (ℓ : ℤ) := hn'_mul
    _ = ((n : ℤ) + lam * r + ((m * ℓ : ℕ) : ℤ) * lam ^ 2) * (ℓ : ℤ) := by rw [hn']
    _ = (n : ℤ) * (ℓ : ℤ) + lam * ((a : ℤ) * (r / (a : ℤ))) * ((a : ℤ) * (d : ℤ)) +
          (m : ℤ) * ((a : ℤ) * (d : ℤ)) ^ 2 * lam ^ 2 := by
        push_cast
        rw [← hadZ]
        nth_rw 1 [← hr_mul]
        ring
    _ = (a : ℤ) ^ 2 *
          ((((n * ℓ) / (a ^ 2) : ℕ) : ℤ) +
            ((d : ℤ) * lam) * (r / (a : ℤ)) + (m : ℤ) * ((d : ℤ) * lam) ^ 2) := by
        rw [← hn_mul]
        ring

/-- **Eichler–Zagier Index-Raising Periodicity Theorem**: for all $k \in \mathbb{Z}$ and
$m, \ell \in \mathbb{N}$, `indexRaiseCoeff k ℓ` maps index-$m$ elliptic-periodic Fourier tables to
index-$(m \ell)$ elliptic-periodic Fourier tables (`\label{thm:msl-index-raise-periodicity}`). -/
theorem IsEllipticPeriodicCoeff.indexRaiseCoeff {k : ℤ} {m : ℕ} (ℓ : ℕ) {c : ℕ → ℤ → ℂ}
    (hc : IsEllipticPeriodicCoeff k m c) :
    IsEllipticPeriodicCoeff k (m * ℓ) (JacobiForm.indexRaiseCoeff k ℓ c) := by
  rcases hc with ⟨hpar, hshift⟩
  refine ⟨fun n r ↦ ?_, fun n n' r r' lam hr' hn' ↦ ?_⟩
  · rw [indexRaiseCoeff_eq_sum, indexRaiseCoeff_eq_sum, Finset.mul_sum]
    have hfilt : (Nat.divisors ℓ).filter (fun a ↦ a ∣ n ∧ (a : ℤ) ∣ -r) =
        (Nat.divisors ℓ).filter (fun a ↦ a ∣ n ∧ (a : ℤ) ∣ r) := by
      ext a
      simp only [Finset.mem_filter, dvd_neg]
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨_, _, har⟩ := Finset.mem_filter.mp ha
    rw [Int.neg_ediv_of_dvd har, hpar]
    ring
  · rw [indexRaiseCoeff_eq_sum, indexRaiseCoeff_eq_sum, indexRaise_elliptic_filter_eq hr' hn']
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha_div, han, har⟩ := Finset.mem_filter.mp ha
    have ha_mem' : a ∈ (Nat.divisors ℓ).filter (fun a ↦ a ∣ n' ∧ (a : ℤ) ∣ r') := by
      rwa [indexRaise_elliptic_filter_eq hr' hn']
    obtain ⟨_, han', _⟩ := Finset.mem_filter.mp ha_mem'
    obtain ⟨hr_d, hn_d⟩ := indexRaise_elliptic_summand_shift ha_div han han' har hr' hn'
    rw [hshift ((n * ℓ) / (a ^ 2)) ((n' * ℓ) / (a ^ 2)) (r / (a : ℤ)) (r' / (a : ℤ))
      (((ℓ / a : ℕ) : ℤ) * lam) hr_d hn_d]

/-- Every positive-index elliptic-periodic table supported on $4 n m \ge r^2$ lies in the
discriminant-periodic space $\mathcal{P}_m^{\mathrm{disc}}$
(`\label{thm:msl-index-raise-periodicity}`). -/
theorem isDiscPeriodicCoeff_of_isEllipticPeriodicCoeff {k : ℤ} {m : ℕ} (hm : 0 < m)
    {c : ℕ → ℤ → ℂ} (hc : IsEllipticPeriodicCoeff k m c)
    (hsupp : ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) < r ^ 2 → c n r = 0) :
    IsDiscPeriodicCoeff m c := by
  rw [isDiscPeriodicCoeff_iff]
  refine ⟨hsupp, fun n n' r r' hdisc hdvd ↦ ?_⟩
  apply hc.eq_of_jacobiDisc_eq hm
  · rw [jacobiDisc_def, jacobiDisc_def]
    exact hdisc
  · exact hdvd

private lemma exists_elliptic_shift_of_disc_dvd {M n n' : ℕ} {r r' : ℤ} (hM : 0 < M)
    (hdisc : 4 * (n : ℤ) * (M : ℤ) - r ^ 2 = 4 * (n' : ℤ) * (M : ℤ) - r' ^ 2)
    (hdvd : (2 * (M : ℤ)) ∣ (r' - r)) :
    ∃ lam : ℤ, r' = r + 2 * (M : ℤ) * lam ∧
      (n' : ℤ) = (n : ℤ) + lam * r + (M : ℤ) * lam ^ 2 := by
  rcases hdvd with ⟨lam, hlam⟩
  have hr' : r' = r + 2 * (M : ℤ) * lam := by linarith
  have h4M_ne : (4 * (M : ℤ)) ≠ 0 := by positivity
  refine ⟨lam, hr', mul_left_cancel₀ h4M_ne ?_⟩
  rw [hr'] at hdisc
  linarith

/-- **Index-Raising Preservation of Discriminant Periodicity**: for every $m > 0$,
$k \in \mathbb{Z}$, and $\ell \in \mathbb{N}$, `indexRaiseCoeff k ℓ` maps `IsDiscPeriodicCoeff m`
into `IsDiscPeriodicCoeff (m * ℓ)` (`\label{thm:msl-index-raise-periodicity}`). -/
theorem IsDiscPeriodicCoeff.indexRaiseCoeff (k : ℤ) {m : ℕ} (hm : 0 < m) (ℓ : ℕ)
    {c : ℕ → ℤ → ℂ} (hc : IsDiscPeriodicCoeff m c) :
    IsDiscPeriodicCoeff (m * ℓ) (JacobiForm.indexRaiseCoeff k ℓ c) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · rw [Nat.mul_zero, indexRaiseCoeff_zero_left]
    exact isDiscPeriodicCoeff_zero 0
  · have hmℓ : 0 < m * ℓ := Nat.mul_pos hm (Nat.pos_of_ne_zero hℓ0)
    rw [isDiscPeriodicCoeff_iff]
    refine ⟨indexRaiseCoeff_eq_zero_of_lt_sq k m ℓ (fun n r hlt ↦ hc.eq_zero_of_lt hlt),
      fun n n' r r' hdisc hdvd ↦ ?_⟩
    obtain ⟨lam, hr', hn'⟩ := exists_elliptic_shift_of_disc_dvd hmℓ hdisc hdvd
    rw [indexRaiseCoeff_eq_sum, indexRaiseCoeff_eq_sum, indexRaise_elliptic_filter_eq hr' hn']
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha_div, han, har⟩ := Finset.mem_filter.mp ha
    have ha_mem' : a ∈ (Nat.divisors ℓ).filter (fun a ↦ a ∣ n' ∧ (a : ℤ) ∣ r') := by
      rwa [indexRaise_elliptic_filter_eq hr' hn']
    obtain ⟨_, han', _⟩ := Finset.mem_filter.mp ha_mem'
    obtain ⟨hr_d, hn_d⟩ := indexRaise_elliptic_summand_shift ha_div han han' har hr' hn'
    congr 1
    apply hc.eq_of_disc_dvd
    · rw [hn_d, hr_d]
      ring
    · refine ⟨((ℓ / a : ℕ) : ℤ) * lam, ?_⟩
      linear_combination hr_d

/-- Restricted $\mathbb{C}$-linear index-raising map $V_{k, m, \ell}^{\mathrm{disc}}$ from
`discPeriodicCoeffSubmodule m` to `discPeriodicCoeffSubmodule (m * ℓ)` for $m > 0$
(`\label{def:msl-index-raise-linear-maps}`). -/
def indexRaiseDiscSubmoduleMap (k : ℤ) {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    discPeriodicCoeffSubmodule m →ₗ[ℂ] discPeriodicCoeffSubmodule (m * ℓ) where
  toFun c :=
    ⟨indexRaiseCoeff k ℓ c.1, (mem_discPeriodicCoeffSubmodule.mp c.2).indexRaiseCoeff k hm ℓ⟩
  map_add' c₁ c₂ := Subtype.ext (indexRaiseCoeff_add k ℓ c₁.1 c₂.1)
  map_smul' α c := Subtype.ext (indexRaiseCoeff_smul k ℓ α c.1)

/-- Underlying table of `indexRaiseDiscSubmoduleMap` evaluates to `indexRaiseCoeff`
(`\label{def:msl-index-raise-linear-maps}`). -/
@[simp]
theorem indexRaiseDiscSubmoduleMap_apply_coe (k : ℤ) {m : ℕ} (hm : 0 < m) (ℓ : ℕ)
    (c : discPeriodicCoeffSubmodule m) :
    (indexRaiseDiscSubmoduleMap k hm ℓ c : ℕ → ℤ → ℂ) = indexRaiseCoeff k ℓ c.1 :=
  rfl

/-- At $\ell = 0$, `indexRaiseDiscSubmoduleMap k hm 0 = 0`
(`\label{thm:msl-index-raise-periodicity}`). -/
@[simp]
theorem indexRaiseDiscSubmoduleMap_zero_right (k : ℤ) {m : ℕ} (hm : 0 < m) :
    indexRaiseDiscSubmoduleMap k hm 0 = 0 := by
  ext c n r
  simp [indexRaiseDiscSubmoduleMap]

/-- Every index-one cusp Fourier table lies in `IsDiscPeriodicCoeff 1`
(`\label{thm:msl-index-raise-periodicity}`). -/
theorem isDiscPeriodicCoeff_of_isIndexOneCuspCoeff {c : ℕ → ℤ → ℂ} (hc : IsIndexOneCuspCoeff c) :
    IsDiscPeriodicCoeff 1 c := by
  rcases hc with ⟨hcusp, hdisc⟩
  rw [isDiscPeriodicCoeff_iff]
  refine ⟨fun n r hlt ↦ ?_, fun n n' r r' hd _ ↦ ?_⟩
  · simp only [Nat.cast_one, mul_one] at hlt
    exact hcusp n r hlt.le
  · simp only [Nat.cast_one, mul_one] at hd
    exact (hdisc n n' r r' hd).symm

/-- Non-triviality witness for `indexRaiseDiscSubmoduleMap` at $\ell = 1$ on $\delta_3$
(`\label{thm:msl-index-raise-periodicity}`). -/
theorem indexRaiseDiscSubmoduleMap_cuspDelta_three_ne_zero (k : ℤ) :
    indexRaiseDiscSubmoduleMap k Nat.one_pos 1
        ⟨cuspDeltaCoeff 3, mem_discPeriodicCoeffSubmodule.mpr
          (isDiscPeriodicCoeff_of_isIndexOneCuspCoeff isIndexOneCuspCoeff_cuspDeltaCoeff_three)⟩ ≠
      0 := by
  intro h0
  have hev := congrFun (congrFun (congrArg Subtype.val h0) 1) 1
  simp only [indexRaiseDiscSubmoduleMap_apply_coe, indexRaiseCoeff_one, Submodule.coe_zero,
    Pi.zero_apply] at hev
  rw [cuspDeltaCoeff_three_eval] at hev
  exact one_ne_zero hev

/-- Every index-one cusp Fourier table is elliptic-periodic of any even weight $2 j$ and index $1$
(`\label{thm:msl-index-raise-periodicity}`). -/
theorem isEllipticPeriodicCoeff_even_of_isIndexOneCuspCoeff (j : ℤ) {c : ℕ → ℤ → ℂ}
    (hc : IsIndexOneCuspCoeff c) :
    IsEllipticPeriodicCoeff (2 * j) 1 c := by
  rcases hc with ⟨_, hdisc⟩
  refine ⟨fun n r ↦ ?_, fun n n' r r' lam hr' hn' ↦ ?_⟩
  · have hpow : (-1 : ℂ) ^ (2 * j) = 1 := by
      rw [zpow_mul]
      norm_num
    rw [hpow, one_mul]
    exact hdisc n n (-r) r (by ring)
  · apply hdisc n' n r' r
    rw [hn', hr']
    push_cast
    ring

/-- For any $c \in \mathcal{C}_1^{\mathrm{cusp}}$ and $\ell \in \mathbb{N}$,
`indexRaiseCoeff k ℓ c` is discriminant-periodic of index $\ell$ and vanishes on $4 n \ell \le r^2$
(`\label{thm:msl-index-raise-periodicity}`). -/
theorem isDiscPeriodicCoeff_indexRaiseCoeff_of_cusp (k : ℤ) (ℓ : ℕ) {c : ℕ → ℤ → ℂ}
    (hc : IsIndexOneCuspCoeff c) :
    IsDiscPeriodicCoeff ℓ (indexRaiseCoeff k ℓ c) ∧
      ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (ℓ : ℤ) ≤ r ^ 2 → indexRaiseCoeff k ℓ c n r = 0 := by
  refine ⟨?_, fun n r hle ↦ ?_⟩
  · have h1 := (isDiscPeriodicCoeff_of_isIndexOneCuspCoeff hc).indexRaiseCoeff k Nat.one_pos ℓ
    rwa [Nat.one_mul] at h1
  · have hc1 : ∀ (n' : ℕ) (r' : ℤ), 4 * (n' : ℤ) * ((1 : ℕ) : ℤ) ≤ r' ^ 2 → c n' r' = 0 := by
      intro n' r' hle'
      simp only [Nat.cast_one, mul_one] at hle'
      exact hc.1 n' r' hle'
    have hle1 : 4 * (n : ℤ) * ((1 * ℓ : ℕ) : ℤ) ≤ r ^ 2 := by
      rwa [Nat.one_mul]
    exact indexRaiseCoeff_eq_zero_of_le_sq k 1 ℓ hc1 n r hle1

/-- For any $c \in \mathcal{C}_1^{\mathrm{cusp}}$, $j \in \mathbb{Z}$, and $\ell \in \mathbb{N}$,
`indexRaiseCoeff (2 * j) ℓ c` is elliptic-periodic of weight $2 j$ and index $\ell$
(`\label{thm:msl-index-raise-periodicity}`). -/
theorem isEllipticPeriodicCoeff_indexRaiseCoeff_of_cusp (j : ℤ) (ℓ : ℕ) {c : ℕ → ℤ → ℂ}
    (hc : IsIndexOneCuspCoeff c) :
    IsEllipticPeriodicCoeff (2 * j) ℓ (indexRaiseCoeff (2 * j) ℓ c) := by
  have h := (isEllipticPeriodicCoeff_even_of_isIndexOneCuspCoeff j hc).indexRaiseCoeff ℓ
  rwa [Nat.one_mul] at h

/-- Zero specialization $V_{k, 0}^{\mathrm{an}} = 0$ as a linear map
(`\label{thm:msl-index-raise-periodicity}`). -/
@[simp]
theorem indexRaiseAnalyticLinearMap_zero (k : ℤ) :
    indexRaiseAnalyticLinearMap k 0 = 0 := by
  ext φ τ z
  simp

/-- Identity specialization $V_{k, 1}^{\mathrm{an}} = \mathrm{id}$ as a linear map
(`\label{thm:msl-index-raise-periodicity}`). -/
@[simp]
theorem indexRaiseAnalyticLinearMap_one (k : ℤ) :
    indexRaiseAnalyticLinearMap k 1 = LinearMap.id := by
  ext φ τ z
  simp

/-- Zero specialization $V_{k, 0}^{\mathrm{coeff}} = 0$ as a linear map
(`\label{thm:msl-index-raise-periodicity}`). -/
@[simp]
theorem indexRaiseCoeffLinearMap_zero (k : ℤ) :
    indexRaiseCoeffLinearMap k 0 = 0 := by
  ext c n r
  simp

/-- Identity specialization $V_{k, 1}^{\mathrm{coeff}} = \mathrm{id}$ as a linear map
(`\label{thm:msl-index-raise-periodicity}`). -/
@[simp]
theorem indexRaiseCoeffLinearMap_one (k : ℤ) :
    indexRaiseCoeffLinearMap k 1 = LinearMap.id := by
  ext c n r
  simp

/-- Commutativity $V_{k, \ell_1}^{\mathrm{coeff}} \circ V_{k, \ell_2}^{\mathrm{coeff}} =
V_{k, \ell_2}^{\mathrm{coeff}} \circ V_{k, \ell_1}^{\mathrm{coeff}}$ of the linear operators
(`\label{thm:msl-index-raise-periodicity}`). -/
theorem indexRaiseCoeffLinearMap_comm (k : ℤ) (ℓ₁ ℓ₂ : ℕ) :
    (indexRaiseCoeffLinearMap k ℓ₁).comp (indexRaiseCoeffLinearMap k ℓ₂) =
      (indexRaiseCoeffLinearMap k ℓ₂).comp (indexRaiseCoeffLinearMap k ℓ₁) := by
  ext c n r
  simp only [LinearMap.comp_apply, indexRaiseCoeffLinearMap_apply]
  rw [indexRaiseCoeff_comm]

/-- Coprime multiplicativity $V_{k, \ell_1}^{\mathrm{coeff}} \circ V_{k, \ell_2}^{\mathrm{coeff}} =
V_{k, \ell_1 \ell_2}^{\mathrm{coeff}}$ for $\gcd(\ell_1, \ell_2) = 1$
(`\label{thm:msl-index-raise-periodicity}`). -/
theorem indexRaiseCoeffLinearMap_comp_of_coprime (k : ℤ) {ℓ₁ ℓ₂ : ℕ}
    (hcop : Nat.Coprime ℓ₁ ℓ₂) :
    (indexRaiseCoeffLinearMap k ℓ₁).comp (indexRaiseCoeffLinearMap k ℓ₂) =
      indexRaiseCoeffLinearMap k (ℓ₁ * ℓ₂) := by
  ext c n r
  simp only [LinearMap.comp_apply, indexRaiseCoeffLinearMap_apply]
  rw [indexRaiseCoeff_comp_of_coprime k hcop]

/-- Non-multiplicativity $V_{k, 2}^{\mathrm{coeff}} \circ V_{k, 2}^{\mathrm{coeff}} \neq
V_{k, 4}^{\mathrm{coeff}}$ at prime squares (`\label{thm:msl-index-raise-periodicity}`). -/
theorem indexRaiseCoeffLinearMap_two_comp_self_ne_four (k : ℤ) :
    (indexRaiseCoeffLinearMap k 2).comp (indexRaiseCoeffLinearMap k 2) ≠
      indexRaiseCoeffLinearMap k 4 := by
  intro heq
  let c₀ : ℕ → ℤ → ℂ := fun n r ↦ if n = 1 ∧ r = 0 then 1 else 0
  have hev := congrFun (congrFun (LinearMap.congr_fun heq c₀) 1) 0
  simp only [LinearMap.comp_apply, indexRaiseCoeffLinearMap_apply] at hev
  exact indexRaiseCoeff_two_comp_self_ne_four k hev

/-- Analytic Fourier intertwining of $V_{k, \ell}^{\mathrm{an}}$ on holomorphic Jacobi forms
$\varphi \in J_{k, m}$ (`\label{thm:msl-index-raise-periodicity}`). -/
theorem isWeakJacobiExpansion_indexRaiseAnalyticLinearMap {k : ℤ} {m : ℕ} (ℓ : ℕ)
    {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : IsHolomorphicJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    (∀ τ : ℍ, Differentiable ℂ (indexRaiseAnalyticLinearMap k ℓ φ τ)) ∧
      (∀ (lam mu : ℤ) (τ : ℍ) (z : ℂ),
        indexRaiseAnalyticLinearMap k ℓ φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m * ℓ : ℕ) : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
          indexRaiseAnalyticLinearMap k ℓ φ τ z) ∧
      TauCeti.IsWeakJacobiExpansion (indexRaiseAnalyticLinearMap k ℓ φ)
        (indexRaiseCoeffLinearMap k ℓ c) ∧
      (∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * ((m * ℓ : ℕ) : ℤ) < r ^ 2 →
        indexRaiseCoeffLinearMap k ℓ c n r = 0) := by
  rcases hφ with ⟨hwk, c', hc', hsupp'⟩
  have hcc' : c = c' := hc.unique hc'
  subst hcc'
  rcases (isWeakJacobiForm_iff k m φ).mp hwk with ⟨_, hdiff_z, _, hell, _⟩
  refine ⟨differentiable_indexRaiseAnalytic k ℓ hdiff_z,
    indexRaiseAnalytic_elliptic k m ℓ hell,
    isWeakJacobiExpansion_indexRaiseAnalytic k ℓ hc,
    indexRaiseCoeff_eq_zero_of_lt_sq k m ℓ hsupp'⟩

/-! ### 2. Fourier–Jacobi Slice Decomposition of the Maass Spezialschar -/

/-- $\mathbb{C}$-linear index-$m$ Fourier–Jacobi slice operator $\pi_{k, m}^{\mathrm{FJ}}$ on
`maassSpezialscharSubmodule k` (`\label{def:msl-spezialschar-slice-map}`). -/
def spezialscharSliceLinearMap (k : ℤ) (m : ℕ) :
    maassSpezialscharSubmodule k →ₗ[ℂ] (ℕ → ℤ → ℂ) where
  toFun A := fourierJacobiCoeff A.1 m
  map_add' A₁ A₂ := by
    ext n r
    simp only [Pi.add_apply, fourierJacobiCoeff_eq_eval]
    rfl
  map_smul' α A := by
    ext n r
    simp only [RingHom.id_apply, Pi.smul_apply, fourierJacobiCoeff_eq_eval]
    rfl

/-- Application of `spezialscharSliceLinearMap` evaluates to `fourierJacobiCoeff`
(`\label{def:msl-spezialschar-slice-map}`). -/
@[simp]
theorem spezialscharSliceLinearMap_apply (k : ℤ) (m : ℕ) (A : maassSpezialscharSubmodule k) :
    spezialscharSliceLinearMap k m A = fourierJacobiCoeff A.1 m :=
  rfl

private lemma divisors_gcd_eq_filter_divisors {m : ℕ} (hm : 0 < m) (n : ℕ) (r : ℤ) :
    Nat.divisors (Int.gcd (n : ℤ) (Int.gcd r (m : ℤ))) =
      (Nat.divisors m).filter (fun d ↦ d ∣ n ∧ (d : ℤ) ∣ r) := by
  have hmZ_ne : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hgcd_inner_pos : 0 < Int.gcd r (m : ℤ) := Int.gcd_pos_of_ne_zero_right r hmZ_ne
  have hgcd_pos : 0 < Int.gcd (n : ℤ) (Int.gcd r (m : ℤ)) :=
    Int.gcd_pos_of_ne_zero_right (n : ℤ) (Nat.cast_ne_zero.mpr hgcd_inner_pos.ne')
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, hm.ne', hgcd_pos.ne', ne_eq,
    not_false_eq_true, and_true]
  rw [← Int.ofNat_dvd, Int.dvd_coe_gcd_iff, Int.dvd_coe_gcd_iff, Int.ofNat_dvd, Int.ofNat_dvd]
  exact ⟨fun ⟨hn, hr, hm_d⟩ ↦ ⟨hm_d, hn, hr⟩, fun ⟨hm_d, hn, hr⟩ ↦ ⟨hn, hr, hm_d⟩⟩

private lemma toNat_ediv_sq_eq_nat_div (n m d : ℕ) :
    Int.toNat (((n : ℤ) * (m : ℤ)) / ((d : ℤ) ^ 2)) = (n * m) / (d ^ 2) := by
  have hcast : ((n : ℤ) * (m : ℤ)) / ((d : ℤ) ^ 2) = (((n * m) / (d ^ 2) : ℕ) : ℤ) := by
    exact_mod_cast (Int.natCast_ediv (n * m) (d ^ 2)).symm
  rw [hcast, Int.toNat_natCast]

/-- **Eichler–Zagier Theorem 6.2 (Fourier–Jacobi Slice Theorem for the Maass Lift)**: for every
$k \in \mathbb{Z}$, every index-one cusp table $c \in \mathcal{C}_1^{\mathrm{cusp}}$, and every
positive integer $m \ge 1$, the $m$-th Fourier–Jacobi slice of `maassLiftCoeff k c` equals
`indexRaiseCoeff k m c` (`\label{thm:msl-fourier-jacobi-slice}`). -/
theorem fourierJacobiCoeff_maassLiftCoeff_eq_indexRaiseCoeff (k : ℤ) {c : ℕ → ℤ → ℂ}
    (hc : IsIndexOneCuspCoeff c) {m : ℕ} (hm : 0 < m) :
    fourierJacobiCoeff (maassLiftCoeff k c) m = indexRaiseCoeff k m c := by
  ext n r
  by_cases hdisc : r ^ 2 < 4 * (n : ℤ) * (m : ℤ)
  · have hn : 0 < n := by
      by_contra hn0
      have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
      rw [hn_eq, Nat.cast_zero, mul_zero, zero_mul] at hdisc
      nlinarith [sq_nonneg r]
    have hspec := isMaassSpezialschar_maassLiftCoeff k hc
    rw [fourierJacobiCoeff_eq_sum_divisors hspec hm hn hdisc,
      fourierJacobiCoeff_one_maassLiftCoeff k hc, divisors_gcd_eq_filter_divisors hm n r,
      indexRaiseCoeff_eq_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [toNat_ediv_sq_eq_nat_div]
  · have hle : 4 * (n : ℤ) * (m : ℤ) ≤ r ^ 2 := not_lt.mp hdisc
    have hnot_pos : ¬ (⟨(n : ℤ), r, (m : ℤ)⟩ : HalfIntSym2).IsPosDef := by
      rw [halfIntSym2_isPosDef_iff]
      rintro ⟨_, _, hpos⟩
      dsimp only at hpos
      linarith
    have hlhs : fourierJacobiCoeff (maassLiftCoeff k c) m n r = 0 := by
      rw [fourierJacobiCoeff_eq_eval]
      exact maassLiftCoeff_of_not_isPosDef k c hnot_pos
    have hc1 : ∀ (n' : ℕ) (r' : ℤ), 4 * (n' : ℤ) * ((1 : ℕ) : ℤ) ≤ r' ^ 2 → c n' r' = 0 := by
      intro n' r' hle'
      simp only [Nat.cast_one, mul_one] at hle'
      exact hc.1 n' r' hle'
    have hle1 : 4 * (n : ℤ) * ((1 * m : ℕ) : ℤ) ≤ r ^ 2 := by
      rwa [Nat.one_mul]
    rw [hlhs, indexRaiseCoeff_eq_zero_of_le_sq k 1 m hc1 n r hle1]

/-- At index $m = 0$, the $0$-th Fourier–Jacobi slice of any $A \in \mathcal{S}_k^{\mathrm{Maass}}$
vanishes identically (`\label{thm:msl-fourier-jacobi-slice}`). -/
theorem spezialscharSlice_zero {k : ℤ} {A : HalfIntSym2 → ℂ} (hA : IsMaassSpezialschar k A) :
    fourierJacobiCoeff A 0 = 0 := by
  ext n r
  rw [fourierJacobiCoeff_eq_eval, Pi.zero_apply]
  apply hA.1
  rw [halfIntSym2_isPosDef_iff]
  rintro ⟨_, hm0, _⟩
  dsimp only at hm0
  omega

/-- At $m = 0$, `spezialscharSliceLinearMap k 0 = 0` (`\label{thm:msl-fourier-jacobi-slice}`). -/
@[simp]
theorem spezialscharSliceLinearMap_zero (k : ℤ) :
    spezialscharSliceLinearMap k 0 = 0 := by
  ext A n r
  rw [spezialscharSliceLinearMap_apply, spezialscharSlice_zero A.2, LinearMap.zero_apply,
    Pi.zero_apply]

/-- For every $A \in \mathcal{S}_k^{\mathrm{Maass}}$ and every $m \ge 1$, the $m$-th Fourier–Jacobi
slice satisfies $c_m(A) = V_{k, m}^{\mathrm{coeff}}(c_1(A))$
(`\label{thm:msl-fourier-jacobi-slice}`). -/
theorem spezialscharSlice_eq_indexRaiseCoeff {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) {m : ℕ} (hm : 0 < m) :
    fourierJacobiCoeff A m = indexRaiseCoeff k m (fourierJacobiCoeff A 1) := by
  have hc1 := isIndexOneCuspCoeff_fourierJacobiCoeff_one hA
  nth_rw 1 [← maassLiftCoeff_fourierJacobiCoeff_one hA]
  exact fourierJacobiCoeff_maassLiftCoeff_eq_indexRaiseCoeff k hc1 hm

/-- Injectivity of the index-one Fourier–Jacobi slice map $\pi_{k, 1}^{\mathrm{FJ}}$ on
`maassSpezialscharSubmodule k` (`\label{thm:msl-fourier-jacobi-slice}`). -/
theorem spezialscharSliceLinearMap_one_injective (k : ℤ) :
    Injective (spezialscharSliceLinearMap k 1) := by
  intro A₁ A₂ heq
  rw [spezialscharSliceLinearMap_apply, spezialscharSliceLinearMap_apply] at heq
  apply Subtype.ext
  rw [← maassLiftCoeff_fourierJacobiCoeff_one A₁.2,
    ← maassLiftCoeff_fourierJacobiCoeff_one A₂.2, heq]

/-- Every positive-index Fourier–Jacobi slice $c_m(A)$ of $A \in \mathcal{S}_k^{\mathrm{Maass}}$
is discriminant-periodic of index $m$ (`\label{thm:msl-fourier-jacobi-slice}`). -/
theorem isDiscPeriodicCoeff_spezialscharSlice {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) {m : ℕ} (hm : 0 < m) :
    IsDiscPeriodicCoeff m (fourierJacobiCoeff A m) := by
  rw [spezialscharSlice_eq_indexRaiseCoeff hA hm]
  exact (isDiscPeriodicCoeff_indexRaiseCoeff_of_cusp k m
    (isIndexOneCuspCoeff_fourierJacobiCoeff_one hA)).1

/-- Strict cusp vanishing $c_m(A)(n, r) = 0$ for $4 n m \le r^2$ on every slice of
$A \in \mathcal{S}_k^{\mathrm{Maass}}$ (`\label{thm:msl-fourier-jacobi-slice}`). -/
theorem spezialscharSlice_cusp_vanishing {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) (m n : ℕ) (r : ℤ)
    (hle : 4 * (n : ℤ) * (m : ℤ) ≤ r ^ 2) :
    fourierJacobiCoeff A m n r = 0 := by
  rw [fourierJacobiCoeff_eq_eval]
  apply hA.1
  rw [halfIntSym2_isPosDef_iff]
  rintro ⟨_, _, hpos⟩
  dsimp only at hpos
  linarith

/-- For even weight $2 j$ and every $m \in \mathbb{N}$, $c_m(A)$ is elliptic-periodic of weight
$2 j$ and index $m$ (`\label{thm:msl-fourier-jacobi-slice}`). -/
theorem isEllipticPeriodicCoeff_spezialscharSlice (j : ℤ) {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar (2 * j) A) (m : ℕ) :
    IsEllipticPeriodicCoeff (2 * j) m (fourierJacobiCoeff A m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [spezialscharSlice_zero hA]
    exact isEllipticPeriodicCoeff_zero (2 * j) 0
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    rw [spezialscharSlice_eq_indexRaiseCoeff hA hm]
    exact isEllipticPeriodicCoeff_indexRaiseCoeff_of_cusp j m
      (isIndexOneCuspCoeff_fourierJacobiCoeff_one hA)

/-- **Hecke Action on Fourier–Jacobi Slices of the Spezialschar**: for
$A \in \mathcal{S}_k^{\mathrm{Maass}}$ and $\ell_1, \ell_2 \ge 1$, applying
$V_{k, \ell_1}^{\mathrm{coeff}}$ to $c_{\ell_2}(A)$ expands into rescaled slices
$c_{(\ell_1 \ell_2) / d^2}(A)$ (`\label{cor:msl-spezialschar-hecke-slices}`). -/
theorem spezialscharSlice_hecke_comp {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) {ℓ₁ ℓ₂ : ℕ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (n : ℕ) (r : ℤ) :
    indexRaiseCoeff k ℓ₁ (fourierJacobiCoeff A ℓ₂) n r =
      ∑ d ∈ Nat.divisors (Nat.gcd ℓ₁ ℓ₂),
        (d : ℂ) ^ (k - 1) *
          ellipticScaleCoeff d (fourierJacobiCoeff A ((ℓ₁ * ℓ₂) / (d ^ 2))) n r := by
  rw [spezialscharSlice_eq_indexRaiseCoeff hA h₂,
    indexRaiseCoeff_comp_eq_sum_gcd k h₁ h₂ (fourierJacobiCoeff A 1) n r]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_gcd : d ∣ Nat.gcd ℓ₁ ℓ₂ := (Nat.mem_divisors.mp hd).1
  have hd₁ : d ∣ ℓ₁ := dvd_trans hd_gcd (Nat.gcd_dvd_left _ _)
  have hd₂ : d ∣ ℓ₂ := dvd_trans hd_gcd (Nat.gcd_dvd_right _ _)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd₁ h₁
  have hq₁ : 0 < ℓ₁ / d := Nat.div_pos (Nat.le_of_dvd h₁ hd₁) hd_pos
  have hq₂ : 0 < ℓ₂ / d := Nat.div_pos (Nat.le_of_dvd h₂ hd₂) hd_pos
  have hquot_eq : (ℓ₁ * ℓ₂) / (d ^ 2) = (ℓ₁ / d) * (ℓ₂ / d) := by
    have hm₁ := Nat.mul_div_cancel' hd₁
    have hm₂ := Nat.mul_div_cancel' hd₂
    have hprod : ℓ₁ * ℓ₂ = d ^ 2 * ((ℓ₁ / d) * (ℓ₂ / d)) := by
      calc ℓ₁ * ℓ₂ = (d * (ℓ₁ / d)) * (d * (ℓ₂ / d)) := by rw [hm₁, hm₂]
        _ = d ^ 2 * ((ℓ₁ / d) * (ℓ₂ / d)) := by ring
    rw [hprod, Nat.mul_div_cancel_left _ (pow_pos hd_pos 2)]
  have hquot_pos : 0 < (ℓ₁ * ℓ₂) / (d ^ 2) := by
    rw [hquot_eq]
    exact Nat.mul_pos hq₁ hq₂
  rw [← spezialscharSlice_eq_indexRaiseCoeff hA hquot_pos]

/-- For coprime positive indices $\ell_1, \ell_2 \ge 1$ and $A \in \mathcal{S}_k^{\mathrm{Maass}}$,
`indexRaiseCoeff k ℓ₁ (fourierJacobiCoeff A ℓ₂) = fourierJacobiCoeff A (ℓ₁ * ℓ₂)`
(`\label{cor:msl-spezialschar-hecke-slices}`). -/
theorem spezialscharSlice_hecke_coprime {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) {ℓ₁ ℓ₂ : ℕ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂)
    (hcop : Nat.Coprime ℓ₁ ℓ₂) :
    indexRaiseCoeff k ℓ₁ (fourierJacobiCoeff A ℓ₂) = fourierJacobiCoeff A (ℓ₁ * ℓ₂) := by
  rw [spezialscharSlice_eq_indexRaiseCoeff hA h₂,
    indexRaiseCoeff_comp_of_coprime k hcop,
    ← spezialscharSlice_eq_indexRaiseCoeff hA (Nat.mul_pos h₁ h₂)]

/-- Prime-square slice relation $V_{k, p}(c_p(A)) = c_{p^2}(A) + p^{k-1} U_p(c_1(A))$ on
$\mathcal{S}_k^{\mathrm{Maass}}$ (`\label{cor:msl-spezialschar-hecke-slices}`). -/
theorem spezialscharSlice_hecke_prime_self {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) {p : ℕ} (hp : p.Prime) :
    indexRaiseCoeff k p (fourierJacobiCoeff A p) =
      fourierJacobiCoeff A (p ^ 2) +
        (p : ℂ) ^ (k - 1) • ellipticScaleCoeff p (fourierJacobiCoeff A 1) := by
  ext n r
  rw [spezialscharSlice_eq_indexRaiseCoeff hA hp.pos,
    indexRaiseCoeff_comp_prime_self k hp (fourierJacobiCoeff A 1) n r,
    ← spezialscharSlice_eq_indexRaiseCoeff hA (pow_pos hp.pos 2)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Sharpness of prime-square Hecke composition on the Maass Spezialschar itself: for
$A_4 = \mathcal{M}_k(\delta_4) \in \mathcal{S}_k^{\mathrm{Maass}}$,
$(V_{k, 2} c_2(A_4))(1, 0) \neq c_4(A_4)(1, 0)$ (`\label{cor:msl-spezialschar-hecke-slices}`). -/
theorem spezialscharSlice_two_hecke_ne_four (k : ℤ) :
    indexRaiseCoeff k 2 (fourierJacobiCoeff (maassLiftCoeff k (cuspDeltaCoeff 4)) 2) 1 0 ≠
      fourierJacobiCoeff (maassLiftCoeff k (cuspDeltaCoeff 4)) 4 1 0 := by
  intro heq
  have hspec := isMaassSpezialschar_cuspDelta_four k
  have hpr := congrFun (congrFun (spezialscharSlice_hecke_prime_self hspec Nat.prime_two) 1) 0
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hpr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    fourierJacobiCoeff_one_maassLiftCoeff k isIndexOneCuspCoeff_cuspDeltaCoeff_four,
    ellipticScaleCoeff_eq_ite, dvd_zero, ↓reduceIte, Int.zero_ediv,
    cuspDeltaCoeff_four_eval, mul_one] at hpr
  have hpow : (2 : ℂ) ^ (k - 1) = 0 := by linear_combination heq - hpr
  exact zpow_ne_zero (k - 1) (by norm_num : (2 : ℂ) ≠ 0) hpow

/-! ### 3. Analytic Maass–Saito–Kurokawa Lift and Kohnen Plus-Space Isomorphism -/

private lemma eq_of_isWeakJacobiExpansion {φ₁ φ₂ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (h₁ : TauCeti.IsWeakJacobiExpansion φ₁ c) (h₂ : TauCeti.IsWeakJacobiExpansion φ₂ c) :
    φ₁ = φ₂ := by
  obtain ⟨f₁, hf₁, hq₁⟩ := (TauCeti.isWeakJacobiExpansion_iff φ₁ c).mp h₁
  obtain ⟨f₂, hf₂, hq₂⟩ := (TauCeti.isWeakJacobiExpansion_iff φ₂ c).mp h₂
  have hf_eq : f₁ = f₂ := by
    ext n z
    exact (hf₁ n z).unique (hf₂ n z)
  subst hf_eq
  ext τ z
  exact (hq₁ τ z).unique (hq₂ τ z)

/-- Canonical Fourier coefficient table $c_\varphi : \mathbb{N} \to \mathbb{Z} \to \mathbb{C}$ of
an analytic index-one Jacobi cusp form $\varphi \in J_{k, 1}^{\mathrm{cusp}}$
(`\label{def:msl-analytic-maass-lift}`). -/
def jacobiCuspOneCoeff {k : ℤ} (φ : jacobiCuspSubmodule k 1) : ℕ → ℤ → ℂ :=
  Classical.choose φ.2.2

/-- Every $\varphi \in J_{k, 1}^{\mathrm{cusp}}$ admits the weak Jacobi Fourier expansion
`jacobiCuspOneCoeff φ` (`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem isWeakJacobiExpansion_jacobiCuspOneCoeff {k : ℤ} (φ : jacobiCuspSubmodule k 1) :
    TauCeti.IsWeakJacobiExpansion φ.1 (jacobiCuspOneCoeff φ) :=
  (Classical.choose_spec φ.2.2).1

/-- For every $\varphi \in J_{k, 1}^{\mathrm{cusp}}$, `jacobiCuspOneCoeff φ` satisfies both cusp
vanishing and index-one discriminant invariance (`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem isIndexOneCuspCoeff_jacobiCuspOneCoeff {k : ℤ} (φ : jacobiCuspSubmodule k 1) :
    IsIndexOneCuspCoeff (jacobiCuspOneCoeff φ) := by
  have hexp := isWeakJacobiExpansion_jacobiCuspOneCoeff φ
  have hcusp_raw := (Classical.choose_spec φ.2.2).2
  have hper := isEllipticPeriodicCoeff_of_isWeakJacobiForm φ.2.1 hexp
  refine ⟨fun n r hle ↦ ?_, fun n n' r r' hdisc ↦ ?_⟩
  · have hle1 : 4 * (n : ℤ) * ((1 : ℕ) : ℤ) ≤ r ^ 2 := by
      simpa using hle
    exact hcusp_raw n r hle1
  · have hD : jacobiDisc 1 n r = jacobiDisc 1 n' r' := by
      rw [jacobiDisc_def, jacobiDisc_def]
      simpa using hdisc
    exact (hper.eq_of_jacobiDisc_one_eq hD).symm

/-- For every $\varphi \in J_{k, 1}^{\mathrm{cusp}}$, there exists a unique Fourier table $c$ such
that $\varphi$ admits the weak Jacobi expansion $c$ and $c \in \mathcal{C}_1^{\mathrm{cusp}}$
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem existsUnique_expansion_of_mem_jacobiCuspOne {k : ℤ} (φ : jacobiCuspSubmodule k 1) :
    ∃! c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion φ.1 c ∧ IsIndexOneCuspCoeff c := by
  refine ⟨jacobiCuspOneCoeff φ,
    ⟨isWeakJacobiExpansion_jacobiCuspOneCoeff φ, isIndexOneCuspCoeff_jacobiCuspOneCoeff φ⟩,
    fun c ⟨hc, _⟩ ↦ ?_⟩
  exact hc.unique (isWeakJacobiExpansion_jacobiCuspOneCoeff φ)

/-- The canonical Fourier table of $0 \in J_{k, 1}^{\mathrm{cusp}}$ is $0$
(`\label{thm:msl-analytic-maass-kohnen}`). -/
@[simp]
theorem jacobiCuspOneCoeff_zero (k : ℤ) :
    jacobiCuspOneCoeff (0 : jacobiCuspSubmodule k 1) = 0 := by
  have h0 : TauCeti.IsWeakJacobiExpansion (0 : ℍ → ℂ → ℂ) 0 := by
    rw [TauCeti.isWeakJacobiExpansion_iff]
    refine ⟨0, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · simp
    · simp
  exact (isWeakJacobiExpansion_jacobiCuspOneCoeff (0 : jacobiCuspSubmodule k 1)).unique h0

/-- $\mathbb{C}$-linear Fourier coefficient extraction map
$\mathcal{F}_{k, 1}^{\mathrm{cusp}} : J_{k, 1}^{\mathrm{cusp}} \to \mathcal{C}_1^{\mathrm{cusp}}$
(`\label{def:msl-analytic-maass-lift}`). -/
def jacobiCuspOneCoeffLinearMap (k : ℤ) :
    jacobiCuspSubmodule k 1 →ₗ[ℂ] indexOneCuspSubmodule where
  toFun φ := ⟨jacobiCuspOneCoeff φ, isIndexOneCuspCoeff_jacobiCuspOneCoeff φ⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext
    obtain ⟨f₁, hf₁, hq₁⟩ := (TauCeti.isWeakJacobiExpansion_iff _ _).mp
      (isWeakJacobiExpansion_jacobiCuspOneCoeff φ₁)
    obtain ⟨f₂, hf₂, hq₂⟩ := (TauCeti.isWeakJacobiExpansion_iff _ _).mp
      (isWeakJacobiExpansion_jacobiCuspOneCoeff φ₂)
    have hsum : TauCeti.IsWeakJacobiExpansion (φ₁ + φ₂).1
        (jacobiCuspOneCoeff φ₁ + jacobiCuspOneCoeff φ₂) := by
      rw [TauCeti.isWeakJacobiExpansion_iff]
      refine ⟨fun n z ↦ f₁ n z + f₂ n z, fun n z ↦ ?_, fun τ z ↦ ?_⟩
      · simpa [add_mul] using (hf₁ n z).add (hf₂ n z)
      · simpa [add_mul] using (hq₁ τ z).add (hq₂ τ z)
    exact (isWeakJacobiExpansion_jacobiCuspOneCoeff (φ₁ + φ₂)).unique hsum
  map_smul' α φ := by
    apply Subtype.ext
    obtain ⟨f, hf, hq⟩ := (TauCeti.isWeakJacobiExpansion_iff _ _).mp
      (isWeakJacobiExpansion_jacobiCuspOneCoeff φ)
    have hsm : TauCeti.IsWeakJacobiExpansion (α • φ).1 (α • jacobiCuspOneCoeff φ) := by
      rw [TauCeti.isWeakJacobiExpansion_iff]
      refine ⟨fun n z ↦ α * f n z, fun n z ↦ ?_, fun τ z ↦ ?_⟩
      · simpa [mul_assoc] using (hf n z).mul_left α
      · simpa [mul_assoc] using (hq τ z).mul_left α
    exact (isWeakJacobiExpansion_jacobiCuspOneCoeff (α • φ)).unique hsm

/-- Underlying Fourier table of `jacobiCuspOneCoeffLinearMap` evaluates to `jacobiCuspOneCoeff`
(`\label{def:msl-analytic-maass-lift}`). -/
@[simp]
theorem jacobiCuspOneCoeffLinearMap_apply_coe (k : ℤ) (φ : jacobiCuspSubmodule k 1) :
    (jacobiCuspOneCoeffLinearMap k φ : ℕ → ℤ → ℂ) = jacobiCuspOneCoeff φ :=
  rfl

/-- Injectivity of `jacobiCuspOneCoeffLinearMap k` (`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem jacobiCuspOneCoeffLinearMap_injective (k : ℤ) :
    Injective (jacobiCuspOneCoeffLinearMap k) := by
  intro φ₁ φ₂ heq
  have hc_eq : jacobiCuspOneCoeff φ₁ = jacobiCuspOneCoeff φ₂ := congrArg Subtype.val heq
  apply Subtype.ext
  exact eq_of_isWeakJacobiExpansion (isWeakJacobiExpansion_jacobiCuspOneCoeff φ₁)
    (hc_eq ▸ isWeakJacobiExpansion_jacobiCuspOneCoeff φ₂)

/-- **Analytic Maass–Saito–Kurokawa Lift** $\mathcal{L}_k^{\mathrm{Maass}} :
J_{k, 1}^{\mathrm{cusp}} \to \mathcal{S}_k^{\mathrm{Maass}}$ composing Fourier extraction with the
Maass Spezialschar isomorphism (`\label{def:msl-analytic-maass-lift}`). -/
def analyticMaassLift (k : ℤ) :
    jacobiCuspSubmodule k 1 →ₗ[ℂ] maassSpezialscharSubmodule k :=
  (maassSpezialscharLinearEquiv k).toLinearMap.comp (jacobiCuspOneCoeffLinearMap k)

/-- Underlying genus-two coefficient function of `analyticMaassLift` evaluates to
`maassLiftCoeff k (jacobiCuspOneCoeff φ)` (`\label{def:msl-analytic-maass-lift}`). -/
@[simp]
theorem analyticMaassLift_apply_coe (k : ℤ) (φ : jacobiCuspSubmodule k 1) :
    ((analyticMaassLift k φ : maassSpezialscharSubmodule k) : HalfIntSym2 → ℂ) =
      maassLiftCoeff k (jacobiCuspOneCoeff φ) := by
  rw [analyticMaassLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    maassSpezialscharLinearEquiv_apply_coe, jacobiCuspOneCoeffLinearMap_apply_coe]

/-- **Injectivity of the Analytic Maass–Saito–Kurokawa Lift**: `analyticMaassLift k` is injective
for every weight $k \in \mathbb{Z}$ (`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem analyticMaassLift_injective (k : ℤ) :
    Injective (analyticMaassLift k) :=
  (maassSpezialscharLinearEquiv k).injective.comp (jacobiCuspOneCoeffLinearMap_injective k)

/-- The kernel of `analyticMaassLift k` is trivial (`\label{thm:msl-analytic-maass-kohnen}`). -/
@[simp]
theorem ker_analyticMaassLift (k : ℤ) :
    LinearMap.ker (analyticMaassLift k) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (analyticMaassLift_injective k)

/-- Odd-weight vanishing $J_{k, 1}^{\mathrm{cusp}} = \{0\}$ for odd $k \in \mathbb{Z}$
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem jacobiCuspSubmodule_one_eq_bot_of_odd {k : ℤ} (hk : Odd k) :
    jacobiCuspSubmodule k 1 = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  exact eq_zero_of_odd_isHolomorphicJacobiForm_one hk
    ((mem_jacobiCuspSubmodule_iff.mp hφ).isHolomorphicJacobiForm)

/-- For odd weight $k$, `analyticMaassLift k = 0` (`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem analyticMaassLift_eq_zero_of_odd {k : ℤ} (hk : Odd k) :
    analyticMaassLift k = 0 := by
  ext φ T
  have hφ0 : φ = 0 := by
    apply Subtype.ext
    exact eq_zero_of_odd_isHolomorphicJacobiForm_one hk φ.2.isHolomorphicJacobiForm
  rw [hφ0, map_zero]
  rfl

/-- **Analytic Fourier–Jacobi Slice Convergence**: for every $\varphi \in J_{k, 1}^{\mathrm{cusp}}$
and every $m \ge 1$, the analytic function $V_{k, m}^{\mathrm{an}}(\varphi)$ admits the convergent
weak Jacobi Fourier expansion $c_m(\mathcal{L}_k^{\mathrm{Maass}}(\varphi))$
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem isWeakJacobiExpansion_indexRaiseAnalytic_maassSlice {k : ℤ}
    (φ : jacobiCuspSubmodule k 1) {m : ℕ} (hm : 0 < m) :
    TauCeti.IsWeakJacobiExpansion (indexRaiseAnalytic k m φ.1)
      (fourierJacobiCoeff (analyticMaassLift k φ).1 m) := by
  rw [analyticMaassLift_apply_coe,
    fourierJacobiCoeff_maassLiftCoeff_eq_indexRaiseCoeff k
      (isIndexOneCuspCoeff_jacobiCuspOneCoeff φ) hm]
  exact isWeakJacobiExpansion_indexRaiseAnalytic k m (isWeakJacobiExpansion_jacobiCuspOneCoeff φ)

/-- Cuspidal Kohnen plus-space support predicate requiring `IsKohnenPlusSupport a` together with
vanishing at $D = 0$ (`\label{def:msl-analytic-maass-lift}`). -/
def IsKohnenPlusCuspSupport (a : ℕ → ℂ) : Prop :=
  IsKohnenPlusSupport a ∧ a 0 = 0

/-- The zero sequence satisfies `IsKohnenPlusCuspSupport`
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem isKohnenPlusCuspSupport_zero : IsKohnenPlusCuspSupport 0 :=
  ⟨isKohnenPlusSupport_zero, rfl⟩

/-- The discriminant-$3$ basis indicator satisfies `IsKohnenPlusCuspSupport`
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem isKohnenPlusCuspSupport_single_three :
    IsKohnenPlusCuspSupport (fun D : ℕ ↦ if D = 3 then 1 else 0) :=
  ⟨isKohnenPlusSupport_single_three, by simp⟩

/-- The discriminant-$4$ basis indicator satisfies `IsKohnenPlusCuspSupport`
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem isKohnenPlusCuspSupport_single_four :
    IsKohnenPlusCuspSupport (fun D : ℕ ↦ if D = 4 then 1 else 0) :=
  ⟨isKohnenPlusSupport_single_four, by simp⟩

/-- For every $c \in \mathcal{C}_1^{\mathrm{cusp}}$, `kohnenScalarMap c` satisfies
`IsKohnenPlusCuspSupport` (`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem isKohnenPlusCuspSupport_kohnenScalarMap_of_cusp {c : ℕ → ℤ → ℂ}
    (hc : IsIndexOneCuspCoeff c) :
    IsKohnenPlusCuspSupport (kohnenScalarMap c) := by
  refine ⟨isKohnenPlusSupport_kohnenScalarMap c, ?_⟩
  rw [kohnenScalarMap_of_mod_zero c (by decide : 0 % 4 = 0)]
  exact hc.1 0 0 (by norm_num)

/-- For every $a$ satisfying `IsKohnenPlusCuspSupport a`, `kohnenScalarInv a` belongs to
$\mathcal{C}_1^{\mathrm{cusp}}$ (`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem isIndexOneCuspCoeff_kohnenScalarInv_of_cusp {a : ℕ → ℂ}
    (ha : IsKohnenPlusCuspSupport a) :
    IsIndexOneCuspCoeff (kohnenScalarInv a) := by
  refine ⟨fun n r hle ↦ ?_, fun n n' r r' hdisc ↦ ?_⟩
  · by_cases hr : r ^ 2 ≤ 4 * (n : ℤ)
    · rw [kohnenScalarInv_of_le a hr]
      have h0 : 4 * (n : ℤ) - r ^ 2 = 0 := by linarith
      rw [h0]
      exact ha.2
    · exact kohnenScalarInv_of_not_le a hr
  · by_cases hr : r ^ 2 ≤ 4 * (n : ℤ)
    · have hr' : r' ^ 2 ≤ 4 * (n' : ℤ) := by linarith
      rw [kohnenScalarInv_of_le a hr, kohnenScalarInv_of_le a hr', hdisc]
    · have hr' : ¬ (r' ^ 2 ≤ 4 * (n' : ℤ)) := by
        intro hle'
        exact hr (by linarith)
      rw [kohnenScalarInv_of_not_le a hr, kohnenScalarInv_of_not_le a hr']

/-- The $\mathbb{C}$-linear subspace $\mathcal{K}^{+, \mathrm{cusp}}$ of cuspidal Kohnen plus-space
coefficient sequences (`\label{def:msl-analytic-maass-lift}`). -/
def kohnenPlusCuspSubmodule : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | IsKohnenPlusCuspSupport a}
  zero_mem' := isKohnenPlusCuspSupport_zero
  add_mem' {a₁ a₂} h₁ h₂ := ⟨h₁.1.add h₂.1, by simp [h₁.2, h₂.2]⟩
  smul_mem' α {a} ha := ⟨ha.1.smul α, by simp [ha.2]⟩

/-- Membership criterion for `kohnenPlusCuspSubmodule` (`\label{thm:msl-analytic-maass-kohnen}`). -/
@[simp]
theorem mem_kohnenPlusCuspSubmodule_iff {a : ℕ → ℂ} :
    a ∈ kohnenPlusCuspSubmodule ↔ IsKohnenPlusCuspSupport a :=
  Iff.rfl

/-- Membership of the discriminant-$3$ indicator in `kohnenPlusCuspSubmodule`
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem single_three_mem_kohnenPlusCuspSubmodule :
    (fun D : ℕ ↦ if D = 3 then 1 else 0) ∈ kohnenPlusCuspSubmodule :=
  isKohnenPlusCuspSupport_single_three

/-- Membership of `kohnenScalarMap c` in `kohnenPlusCuspSubmodule` for $c \in
\mathcal{C}_1^{\mathrm{cusp}}$ (`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem kohnenScalarMap_mem_kohnenPlusCuspSubmodule_of_cusp {c : ℕ → ℤ → ℂ}
    (hc : IsIndexOneCuspCoeff c) :
    kohnenScalarMap c ∈ kohnenPlusCuspSubmodule :=
  isKohnenPlusCuspSupport_kohnenScalarMap_of_cusp hc

/-- $\mathbb{C}$-linear isomorphism $\Phi_{\mathrm{Koh}}^{\mathrm{cusp}} :
\mathcal{K}^{+, \mathrm{cusp}} \xrightarrow{\sim} \mathcal{C}_1^{\mathrm{cusp}}$
(`\label{def:msl-analytic-maass-lift}`). -/
def kohnenPlusCuspToIndexOneLinearEquiv :
    kohnenPlusCuspSubmodule ≃ₗ[ℂ] indexOneCuspSubmodule where
  toFun a := ⟨kohnenScalarInv a.1, isIndexOneCuspCoeff_kohnenScalarInv_of_cusp a.2⟩
  invFun c := ⟨kohnenScalarMap c.1, isKohnenPlusCuspSupport_kohnenScalarMap_of_cusp c.2⟩
  left_inv a := Subtype.ext (kohnenScalarMap_kohnenScalarInv a.2.1)
  right_inv c := Subtype.ext
    (kohnenScalarInv_kohnenScalarMap (isDiscPeriodicCoeff_of_isIndexOneCuspCoeff c.2))
  map_add' a₁ a₂ := by
    apply Subtype.ext
    change kohnenScalarInv (a₁.1 + a₂.1) = kohnenScalarInv a₁.1 + kohnenScalarInv a₂.1
    rw [kohnenScalarInv_eq_jacobiCoeffFromDisc, kohnenScalarInv_eq_jacobiCoeffFromDisc,
      kohnenScalarInv_eq_jacobiCoeffFromDisc]
    exact jacobiCoeffFromDisc_add 1 (fun _ D ↦ a₁.1 D) (fun _ D ↦ a₂.1 D)
  map_smul' α a := by
    apply Subtype.ext
    change kohnenScalarInv (α • a.1) = α • kohnenScalarInv a.1
    rw [kohnenScalarInv_eq_jacobiCoeffFromDisc, kohnenScalarInv_eq_jacobiCoeffFromDisc]
    exact jacobiCoeffFromDisc_smul 1 α (fun _ D ↦ a.1 D)

/-- Forward evaluation of `kohnenPlusCuspToIndexOneLinearEquiv`
(`\label{def:msl-analytic-maass-lift}`). -/
@[simp]
theorem kohnenPlusCuspToIndexOneLinearEquiv_apply_coe (a : kohnenPlusCuspSubmodule) :
    (kohnenPlusCuspToIndexOneLinearEquiv a : ℕ → ℤ → ℂ) = kohnenScalarInv a.1 :=
  rfl

/-- Inverse evaluation of `kohnenPlusCuspToIndexOneLinearEquiv`
(`\label{def:msl-analytic-maass-lift}`). -/
@[simp]
theorem kohnenPlusCuspToIndexOneLinearEquiv_symm_apply_coe (c : indexOneCuspSubmodule) :
    (kohnenPlusCuspToIndexOneLinearEquiv.symm c : ℕ → ℂ) = kohnenScalarMap c.1 :=
  rfl

/-- Bijectivity of `kohnenPlusCuspToIndexOneLinearEquiv`
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem kohnenPlusCuspToIndexOneLinearEquiv_bijective :
    Bijective kohnenPlusCuspToIndexOneLinearEquiv :=
  kohnenPlusCuspToIndexOneLinearEquiv.bijective

/-- Composite $\mathbb{C}$-linear isomorphism $\mathcal{K}^{+, \mathrm{cusp}} \xrightarrow{\sim}
\mathcal{S}_k^{\mathrm{Maass}}$ between the cuspidal Kohnen plus space and the weight-$k$ Maass
Spezialschar (`\label{def:msl-analytic-maass-lift}`). -/
def kohnenPlusCuspToMaassLinearEquiv (k : ℤ) :
    kohnenPlusCuspSubmodule ≃ₗ[ℂ] maassSpezialscharSubmodule k :=
  kohnenPlusCuspToIndexOneLinearEquiv.trans (maassSpezialscharLinearEquiv k)

/-- Forward evaluation of `kohnenPlusCuspToMaassLinearEquiv`
(`\label{def:msl-analytic-maass-lift}`). -/
@[simp]
theorem kohnenPlusCuspToMaassLinearEquiv_apply_coe (k : ℤ) (a : kohnenPlusCuspSubmodule) :
    ((kohnenPlusCuspToMaassLinearEquiv k a : maassSpezialscharSubmodule k) : HalfIntSym2 → ℂ) =
      maassLiftCoeff k (kohnenScalarInv a.1) :=
  rfl

/-- Inverse evaluation of `kohnenPlusCuspToMaassLinearEquiv`
(`\label{def:msl-analytic-maass-lift}`). -/
@[simp]
theorem kohnenPlusCuspToMaassLinearEquiv_symm_apply_coe (k : ℤ)
    (A : maassSpezialscharSubmodule k) :
    ((kohnenPlusCuspToMaassLinearEquiv k).symm A : ℕ → ℂ) =
      kohnenScalarMap (fourierJacobiCoeff A.1 1) :=
  rfl

/-- Bijectivity of `kohnenPlusCuspToMaassLinearEquiv k`
(`\label{thm:msl-analytic-maass-kohnen}`). -/
theorem kohnenPlusCuspToMaassLinearEquiv_bijective (k : ℤ) :
    Bijective (kohnenPlusCuspToMaassLinearEquiv k) :=
  (kohnenPlusCuspToMaassLinearEquiv k).bijective

/-- Analytic Maass–Saito–Kurokawa lift $\Psi_{10} \in \mathcal{S}_{10}^{\mathrm{Maass}}$ of
$\varphi_{10, 1} = \Delta \varphi_{-2, 1}$ corresponding to Igusa's cusp form $\chi_{10}$
(`\label{def:msl-analytic-maass-lift}`). -/
def igusaChiTenMaassLift : maassSpezialscharSubmodule 10 :=
  analyticMaassLift 10 ⟨jacobiPhiTenOne, phiTenOne_mem_jacobiCuspSubmodule⟩

/-- Analytic Maass–Saito–Kurokawa lift $\Psi_{12} \in \mathcal{S}_{12}^{\mathrm{Maass}}$ of
$\varphi_{12, 1} = \Delta \varphi_{0, 1}$ corresponding to $\chi_{12}$
(`\label{def:msl-analytic-maass-lift}`). -/
def chiTwelveMaassLift : maassSpezialscharSubmodule 12 :=
  analyticMaassLift 12 ⟨jacobiPhiTwelveOne, phiTwelveOne_mem_jacobiCuspSubmodule⟩

/-- Non-vanishing of `jacobiCuspOneCoeffLinearMap 10` on $\varphi_{10, 1}$
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem jacobiCuspOneCoeffLinearMap_phiTenOne_ne_zero :
    jacobiCuspOneCoeffLinearMap 10 ⟨jacobiPhiTenOne, phiTenOne_mem_jacobiCuspSubmodule⟩ ≠ 0 := by
  intro h0
  rw [← map_zero (jacobiCuspOneCoeffLinearMap 10)] at h0
  have heq := jacobiCuspOneCoeffLinearMap_injective 10 h0
  exact jacobiPhiTenOne_ne_zero (congrArg Subtype.val heq)

/-- Non-vanishing of `jacobiCuspOneCoeff` on $\varphi_{10, 1}$
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem jacobiCuspOneCoeff_phiTenOne_ne_zero :
    jacobiCuspOneCoeff ⟨jacobiPhiTenOne, phiTenOne_mem_jacobiCuspSubmodule⟩ ≠ 0 := by
  intro h0
  apply jacobiCuspOneCoeffLinearMap_phiTenOne_ne_zero
  apply Subtype.ext
  simpa using h0

/-- `igusaChiTenMaassLift` is non-zero in $\mathcal{S}_{10}^{\mathrm{Maass}}$
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem igusaChiTenMaassLift_ne_zero : igusaChiTenMaassLift ≠ 0 := by
  intro h0
  rw [igusaChiTenMaassLift, ← map_zero (analyticMaassLift 10)] at h0
  have heq := analyticMaassLift_injective 10 h0
  exact jacobiPhiTenOne_ne_zero (congrArg Subtype.val heq)

/-- Membership of `igusaChiTenMaassLift` in `IsMaassSpezialschar 10`
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem isMaassSpezialschar_igusaChiTenMaassLift :
    IsMaassSpezialschar 10 igusaChiTenMaassLift.1 :=
  igusaChiTenMaassLift.2

/-- Unimodular $\mathrm{GL}_2(\mathbb{Z})$-congruence invariance of `igusaChiTenMaassLift`
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem igusaChiTenMaassLift_congrGL2 (U : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (T : HalfIntSym2) :
    igusaChiTenMaassLift.1 (T.congrGL2 U) = igusaChiTenMaassLift.1 T :=
  igusaChiTenMaassLift.2.2.1 U T

/-- Analytic Fourier–Jacobi slice convergence for `igusaChiTenMaassLift` at every $m \ge 1$
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem isWeakJacobiExpansion_igusaChiTen_slice {m : ℕ} (hm : 0 < m) :
    TauCeti.IsWeakJacobiExpansion (indexRaiseAnalytic 10 m jacobiPhiTenOne)
      (fourierJacobiCoeff igusaChiTenMaassLift.1 m) :=
  isWeakJacobiExpansion_indexRaiseAnalytic_maassSlice
    ⟨jacobiPhiTenOne, phiTenOne_mem_jacobiCuspSubmodule⟩ hm

/-- `chiTwelveMaassLift` is non-zero in $\mathcal{S}_{12}^{\mathrm{Maass}}$
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem chiTwelveMaassLift_ne_zero : chiTwelveMaassLift ≠ 0 := by
  intro h0
  rw [chiTwelveMaassLift, ← map_zero (analyticMaassLift 12)] at h0
  have heq := analyticMaassLift_injective 12 h0
  exact jacobiPhiTwelveOne_ne_zero (congrArg Subtype.val heq)

/-- Membership of `chiTwelveMaassLift` in `IsMaassSpezialschar 12`
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem isMaassSpezialschar_chiTwelveMaassLift :
    IsMaassSpezialschar 12 chiTwelveMaassLift.1 :=
  chiTwelveMaassLift.2

/-- Unimodular $\mathrm{GL}_2(\mathbb{Z})$-congruence invariance of `chiTwelveMaassLift`
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem chiTwelveMaassLift_congrGL2 (U : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (T : HalfIntSym2) :
    chiTwelveMaassLift.1 (T.congrGL2 U) = chiTwelveMaassLift.1 T :=
  chiTwelveMaassLift.2.2.1 U T

/-- Analytic Fourier–Jacobi slice convergence for `chiTwelveMaassLift` at every $m \ge 1$
(`\label{cor:msl-igusa-chi10-chi12-lifts}`). -/
theorem isWeakJacobiExpansion_chiTwelve_slice {m : ℕ} (hm : 0 < m) :
    TauCeti.IsWeakJacobiExpansion (indexRaiseAnalytic 12 m jacobiPhiTwelveOne)
      (fourierJacobiCoeff chiTwelveMaassLift.1 m) :=
  isWeakJacobiExpansion_indexRaiseAnalytic_maassSlice
    ⟨jacobiPhiTwelveOne, phiTwelveOne_mem_jacobiCuspSubmodule⟩ hm

/-! ### 4. Andrianov Hecke Descent and Global Saito–Kurokawa Spinor Factorization -/

/-- Signed discriminant extension $C_c : \mathbb{Z} \to \mathbb{C}$ of a Fourier table
$c : \mathbb{N} \to \mathbb{Z} \to \mathbb{C}$, vanishing on $D \le 0$ and agreeing with
`kohnenScalarMap c` on positive discriminants (`\label{def:msl-cusp-disc-lift}`). -/
def cuspDiscLift (c : ℕ → ℤ → ℂ) (D : ℤ) : ℂ :=
  if D ≤ 0 then 0 else kohnenScalarMap c (Int.toNat D)

/-- Vanishing of `cuspDiscLift c D` for $D \le 0$ (`\label{def:msl-cusp-disc-lift}`). -/
@[simp]
theorem cuspDiscLift_of_nonpos (c : ℕ → ℤ → ℂ) {D : ℤ} (hD : D ≤ 0) :
    cuspDiscLift c D = 0 := by
  simp [cuspDiscLift, hD]

/-- Evaluation of `cuspDiscLift c` on positive natural casts $D > 0$
(`\label{def:msl-cusp-disc-lift}`). -/
@[simp]
theorem cuspDiscLift_natCast_pos (c : ℕ → ℤ → ℂ) {D : ℕ} (hD : 0 < D) :
    cuspDiscLift c (D : ℤ) = kohnenScalarMap c D := by
  simp [cuspDiscLift, hD.ne']

/-- Zero table specialization `cuspDiscLift 0 = 0` (`\label{def:msl-cusp-disc-lift}`). -/
@[simp]
theorem cuspDiscLift_zero : cuspDiscLift 0 = 0 := by
  ext D
  by_cases hD : D ≤ 0
  · simp [cuspDiscLift, hD]
  · simp [cuspDiscLift, hD, kohnenScalarMap_zero]

/-- Any signed sequence $C : \mathbb{Z} \to \mathbb{C}$ vanishing on $D \le 0$ defines an
index-one cusp Fourier table $c_C(n, r) = C(4 n - r^2)$
(`\label{thm:msl-master-saito-kurokawa}`). -/
theorem isIndexOneCuspCoeff_of_nonpos_vanishing {C : ℤ → ℂ} (hC : ∀ D : ℤ, D ≤ 0 → C D = 0) :
    IsIndexOneCuspCoeff (fun n r ↦ C (4 * (n : ℤ) - r ^ 2)) := by
  refine ⟨fun n r hle ↦ hC (4 * (n : ℤ) - r ^ 2) (by linarith),
    fun n n' r r' hdisc ↦ ?_⟩
  dsimp only
  rw [hdisc]

private lemma divisors_gcd_left_eq_filter {m : ℕ} (hm : 0 < m) (n : ℕ) (r : ℤ) :
    (Nat.gcd (Int.gcd (n : ℤ) r) m).divisors =
      (Nat.divisors m).filter (fun d ↦ d ∣ n ∧ (d : ℤ) ∣ r) := by
  have hg_pos : 0 < Nat.gcd (Int.gcd (n : ℤ) r) m := Nat.gcd_pos_of_pos_right _ hm
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, hm.ne', hg_pos.ne', ne_eq,
    not_false_eq_true, and_true, Nat.dvd_gcd_iff]
  rw [← Int.ofNat_dvd, Int.dvd_coe_gcd_iff, Int.ofNat_dvd]
  exact ⟨fun ⟨⟨hn, hr⟩, hm_d⟩ ↦ ⟨hm_d, hn, hr⟩, fun ⟨hm_d, hn, hr⟩ ↦ ⟨⟨hn, hr⟩, hm_d⟩⟩

private lemma int_ediv_nonpos_of_nonpos_pos {A B : ℤ} (hA : A ≤ 0) (hB : 0 < B) :
    A / B ≤ 0 := by
  by_contra hgt
  have hge1 : 1 ≤ A / B := by omega
  have hmod_nn : 0 ≤ A % B := Int.emod_nonneg A hB.ne'
  have hdiv_mod := (Int.mul_ediv_add_emod A B).symm
  have hmul_ge : B ≤ B * (A / B) := le_mul_of_one_le_right hB.le hge1
  linarith

/-- **Exact Maass–Andrianov Coefficient Bridge**: for $C : \mathbb{Z} \to \mathbb{C}$ vanishing on
$D \le 0$, $k \ge 1$, and $m \ge 1$, the $m$-th Fourier–Jacobi slice of
$\mathcal{M}_k(c_C)$ equals `skHeckeMaassCoeff k C` unconditionally on all $(n, r)$
(`\label{thm:msl-master-saito-kurokawa}`). -/
theorem fourierJacobiCoeff_maassLift_eq_skHeckeMaassCoeff {k : ℕ} (hk : 1 ≤ k)
    {C : ℤ → ℂ} (hC : ∀ D : ℤ, D ≤ 0 → C D = 0) {m : ℕ} (hm : 0 < m) (n : ℕ) (r : ℤ) :
    fourierJacobiCoeff (maassLiftCoeff (k : ℤ) (fun n' r' ↦ C (4 * (n' : ℤ) - r' ^ 2))) m n r =
      skHeckeMaassCoeff k C (n : ℤ) r m := by
  have hcusp := isIndexOneCuspCoeff_of_nonpos_vanishing hC
  rw [fourierJacobiCoeff_maassLiftCoeff_eq_indexRaiseCoeff (k : ℤ) hcusp hm]
  by_cases hdisc : r ^ 2 < 4 * (n : ℤ) * (m : ℤ)
  · rw [indexRaiseCoeff_eq_sum, skHeckeMaassCoeff_eq_sum, divisors_gcd_left_eq_filter hm n r]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hd_div, hdn, hdr⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
    have hd2Z_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hpow : (d : ℂ) ^ ((k : ℤ) - 1) = (d : ℂ) ^ (k - 1) := by
      have hk_sub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
      rw [hk_sub, zpow_natCast]
    have hd2_nm : d ^ 2 ∣ n * m := sq d ▸ mul_dvd_mul hdn (Nat.mem_divisors.mp hd_div).1
    have hnm_mul : (((n * m) / (d ^ 2) : ℕ) : ℤ) * (d : ℤ) ^ 2 = (n : ℤ) * (m : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hd2_nm
    have hr_mul : (r / (d : ℤ)) ^ 2 * (d : ℤ) ^ 2 = r ^ 2 := by
      rw [← mul_pow, Int.ediv_mul_cancel hdr]
    have hquot : 4 * (n : ℤ) * (m : ℤ) - r ^ 2 =
        (d : ℤ) ^ 2 * (4 * (((n * m) / (d ^ 2) : ℕ) : ℤ) - (r / (d : ℤ)) ^ 2) := by
      linear_combination -4 * hnm_mul + hr_mul
    rw [hpow, hquot, Int.mul_ediv_cancel_left _ hd2Z_ne]
  · have hle : 4 * (n : ℤ) * (m : ℤ) ≤ r ^ 2 := not_lt.mp hdisc
    have hc1 : ∀ (n' : ℕ) (r' : ℤ),
        4 * (n' : ℤ) * ((1 : ℕ) : ℤ) ≤ r' ^ 2 → C (4 * (n' : ℤ) - r' ^ 2) = 0 := by
      intro n' r' hle'
      simp only [Nat.cast_one, mul_one] at hle'
      exact hC _ (by linarith)
    have hle1 : 4 * (n : ℤ) * ((1 * m : ℕ) : ℤ) ≤ r ^ 2 := by
      rwa [Nat.one_mul]
    rw [indexRaiseCoeff_eq_zero_of_le_sq (k : ℤ) 1 m hc1 n r hle1, skHeckeMaassCoeff_eq_sum]
    symm
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hg_pos : 0 < Nat.gcd (Int.gcd (n : ℤ) r) m := Nat.gcd_pos_of_pos_right _ hm
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg_pos
    have hd2_pos : (0 : ℤ) < (d : ℤ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hd_pos)
    have hq_le : (4 * (n : ℤ) * (m : ℤ) - r ^ 2) / (d : ℤ) ^ 2 ≤ 0 :=
      int_ediv_nonpos_of_nonpos_pos (by linarith) hd2_pos
    rw [hC _ hq_le, mul_zero]

/-- For every $c \in \mathcal{C}_1^{\mathrm{cusp}}$, `cuspDiscLift c` recovers $c(n, r)$ at
$4 n - r^2$ (`\label{thm:msl-master-saito-kurokawa}`). -/
theorem cuspDiscLift_jacobiDisc_one_of_cusp {c : ℕ → ℤ → ℂ} (hc : IsIndexOneCuspCoeff c)
    (n : ℕ) (r : ℤ) :
    cuspDiscLift c (4 * (n : ℤ) - r ^ 2) = c n r := by
  by_cases hle : 4 * (n : ℤ) ≤ r ^ 2
  · rw [cuspDiscLift_of_nonpos c (by linarith), hc.1 n r hle]
  · have hgt : r ^ 2 < 4 * (n : ℤ) := not_le.mp hle
    have hnot_le : ¬ (4 * (n : ℤ) - r ^ 2 ≤ 0) := by linarith
    have hinv := congrFun (congrFun
      (kohnenScalarInv_kohnenScalarMap (isDiscPeriodicCoeff_of_isIndexOneCuspCoeff hc)) n) r
    rw [kohnenScalarInv_of_le (kohnenScalarMap c) hgt.le] at hinv
    simp only [cuspDiscLift, hnot_le, ↓reduceIte]
    exact hinv

/-- Converse Maass–Andrianov bridge: for every $c \in \mathcal{C}_1^{\mathrm{cusp}}$, $k \ge 1$,
and $m \ge 1$, `fourierJacobiCoeff (maassLiftCoeff k c) m n r` equals
`skHeckeMaassCoeff k (cuspDiscLift c) n r m` (`\label{thm:msl-master-saito-kurokawa}`). -/
theorem fourierJacobiCoeff_maassLift_eq_skHeckeMaassCoeff_cuspDiscLift {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℤ → ℂ} (hc : IsIndexOneCuspCoeff c) {m : ℕ} (hm : 0 < m) (n : ℕ) (r : ℤ) :
    fourierJacobiCoeff (maassLiftCoeff (k : ℤ) c) m n r =
      skHeckeMaassCoeff k (cuspDiscLift c) (n : ℤ) r m := by
  have hc_eq : c = fun (n' : ℕ) r' ↦ cuspDiscLift c (4 * (n' : ℤ) - r' ^ 2) := by
    ext n' r'
    exact (cuspDiscLift_jacobiDisc_one_of_cusp hc n' r').symm
  nth_rw 1 [hc_eq]
  exact fourierJacobiCoeff_maassLift_eq_skHeckeMaassCoeff hk
    (fun _ hD ↦ cuspDiscLift_of_nonpos c hD) hm n r

/-- **Saito–Kurokawa Odd-Prime Hecke Descent on Maass Cusp Lifts**: if $c \in
\mathcal{C}_1^{\mathrm{cusp}}$ satisfies the Kohnen–Shimura half-integral Hecke eigenrelation at
$(n, r)$ with eigenvalue $a_p$ for an odd prime $p$, then the genus-two Siegel Hecke action at
index $1$ scales $\mathcal{M}_k(c)(n, r, 1)$ by $a_p + p^{k - 1} + p^{k - 2}$
(`\label{thm:msl-master-saito-kurokawa}`). -/
theorem saitoKurokawa_hecke_descent_of_cusp {k : ℕ} (hk : 2 ≤ k) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) {c : ℕ → ℤ → ℂ} (hc : IsIndexOneCuspCoeff c) (ap : ℂ) {n : ℕ} {r : ℤ}
    (heigen :
      cuspDiscLift c ((p : ℤ) ^ 2 * (4 * (n : ℤ) - r ^ 2)) +
          (legendreSym p (r ^ 2 - 4 * (n : ℤ)) : ℂ) * (p : ℂ) ^ (k - 2) *
            cuspDiscLift c (4 * (n : ℤ) - r ^ 2) +
          (if (p : ℤ) ^ 2 ∣ 4 * (n : ℤ) - r ^ 2 then
            (p : ℂ) ^ (2 * k - 3) * cuspDiscLift c ((4 * (n : ℤ) - r ^ 2) / (p : ℤ) ^ 2)
          else 0) =
        ap * cuspDiscLift c (4 * (n : ℤ) - r ^ 2)) :
    skHeckeSiegelAtOne k p (cuspDiscLift c) (n : ℤ) r =
      (ap + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) *
        maassLiftCoeff (k : ℤ) c ⟨(n : ℤ), r, 1⟩ := by
  rw [skHeckeSiegelAtOne_of_eigen hk p hp2 (cuspDiscLift c) ap heigen, skHeckeT_eq_add,
    skHeckeMaassCoeff_one, cuspDiscLift_jacobiDisc_one_of_cusp hc n r,
    maassLiftCoeff_index_one (k : ℤ) hc.1 n r]

/-- **Local Saito–Kurokawa Spinor Polynomial Factorization** over any commutative ring $R$ for
weight $k \ge 3$ (`\label{thm:msl-master-saito-kurokawa}`). -/
theorem saitoKurokawa_local_spinor_factorization {R : Type*} [CommRing R] {k : ℕ} (hk : 3 ≤ k)
    (p ap : R) :
    SiegelGSp4.spinorHeckePoly p (skHeckeT k p ap) (skHeckeR k p ap) (skHeckeS k p) =
        (X - C (p ^ (k - 1))) * (X - C (p ^ (k - 2))) *
          (X ^ 2 - C ap * X + C (p ^ (2 * k - 3))) ∧
      spinorEulerFactor k p ap =
        (1 - C (p ^ (k - 1)) * X) * (1 - C (p ^ (k - 2)) * X) *
          (1 - C ap * X + C (p ^ (2 * k - 3)) * X ^ 2) :=
  ⟨spinorHeckePoly_skHecke_eq_mul hk p ap, spinorEulerFactor_eq_mul hk p ap⟩

/-- **Formal Prime-Power Spinor Euler Inverse** in $\mathbb{C}[[X]]$ for weight $k \ge 3$ and any
prime $p$ (`\label{thm:msl-master-saito-kurokawa}`). -/
theorem saitoKurokawa_formal_euler_inverse {k : ℕ} (hk : 3 ≤ k) {p : ℕ} (hp : p.Prime)
    (f : ArithmeticFunction ℂ) (hf1 : f 1 = 1)
    (hrec : ∀ e : ℕ, f (p ^ (e + 2)) = f p * f (p ^ (e + 1)) - (p : ℂ) ^ (2 * k - 3) * f (p ^ e)) :
    PowerSeries.mk (fun e ↦ spinorDirichletArith k f (p ^ e)) *
        (spinorEulerFactor k (p : ℂ) (f p) : PowerSeries ℂ) = 1 :=
  powerSeries_spinorDirichletArith_mul_spinorEulerFactor_eq_one hk hp f hf1 hrec

/-- **Global Analytic Saito–Kurokawa Spinor $L$-Series Factorization** on $\mathrm{Re}(s) > k$ for
weight $k \ge 2$ (`\label{thm:msl-master-saito-kurokawa}`). -/
theorem saitoKurokawa_global_spinor_lseries {k : ℕ} (hk : 2 ≤ k) (f : ArithmeticFunction ℂ)
    {s : ℂ} (hs : (k : ℝ) < s.re) (hf : LSeriesSummable (fun n ↦ f n) s) :
    LSeriesSummable (fun n ↦ spinorDirichletArith k f n) s ∧
      LSeries (fun n ↦ spinorDirichletArith k f n) s =
        riemannZeta (s - (k : ℂ) + 1) * riemannZeta (s - (k : ℂ) + 2) *
          LSeries (fun n ↦ f n) s :=
  ⟨LSeriesSummable_spinorDirichletArith hk f hs hf, LSeries_spinorDirichletArith hk f hs hf⟩

/-- **Igusa $\chi_{10}$ Spinor Eigenvalue Witness and Sharpness Counterexamples**: local $p = 2$
eigenvalue $240$ and Euler factor for $\chi_{10}$, non-divisibility for generic Yoshida parameters,
and $\mathrm{GL}_2(\mathbb{Z})$ non-invariance without discriminant invariance
(`\label{thm:msl-master-saito-kurokawa}`). -/
theorem saitoKurokawa_chi10_and_sharpness (k : ℤ) :
    skHeckeT 10 (2 : ℤ) (-528) = 240 ∧
      spinorEulerFactor 10 (2 : ℤ) (-528) =
        (1 - C (512 : ℤ) * X) * (1 - C (256 : ℤ) * X) *
          (1 + C (528 : ℤ) * X + C (131072 : ℤ) * X ^ 2) ∧
      ¬ ((X - C ((2 : ℤ) ^ (3 - 1))) * (X - C ((2 : ℤ) ^ (3 - 2))) ∣
          SiegelGSp4.spinorHeckePoly (2 : ℤ) 7 9 (skHeckeS 3 2)) ∧
      maassLiftCoeff k nonDiscInvCoeff (HalfIntSym2.unitDiag.congrGL2 upperShearGL2) ≠
        maassLiftCoeff k nonDiscInvCoeff HalfIntSym2.unitDiag :=
  ⟨skHeckeT_chi10_two, spinorEulerFactor_chi10_two,
    not_dvd_spinorHeckePoly_yoshida_witness, maassLiftCoeff_congrGL2_ne_of_nonDiscInvCoeff k⟩

end JacobiForm
