module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkTeichmuller
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Log

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Dwork Uniformizer, Restricted Power Series, and the Artin–Hasse Exponential

Constructs the Dwork uniformizer `π ∈ ℂ_[p]` solving `π ^ (p - 1) = -p`, establishes its exact
`p`-adic norm and Legendre-valuation factorial bound, develops formal exponential substitution,
rescaling, and ultrametric restricted power-series evaluation on the closed unit disk, and proves
the Dieudonné–Dwork `p`-adic integrality of the Artin–Hasse exponential
`E_p(X) = exp(∑_{k ≥ 0} X ^ (p ^ k) / p ^ k) ∈ ℚ⟦X⟧`.

## Main declarations

* `AlgebraicGeometry.Dwork.dworkPi`, `AlgebraicGeometry.Dwork.dworkPi_pow`,
  `AlgebraicGeometry.Dwork.norm_dworkPi`, `AlgebraicGeometry.Dwork.norm_dworkPi_pos`,
  `AlgebraicGeometry.Dwork.norm_dworkPi_lt_one`,
  `AlgebraicGeometry.Dwork.norm_factorial_inv_mul_dworkPi_pow_le`
* `AlgebraicGeometry.Dwork.subst_exp_add`, `AlgebraicGeometry.Dwork.subst_exp_nsmul`,
  `AlgebraicGeometry.Dwork.subst_exp_sum`, `AlgebraicGeometry.Dwork.coeff_subst_eq_sum`,
  `AlgebraicGeometry.Dwork.rescale_subst`, `AlgebraicGeometry.Dwork.map_subst_exp`
* `AlgebraicGeometry.Dwork.norm_coeff_mul_pow_mul_le`,
  `AlgebraicGeometry.Dwork.norm_coeff_mul_pow_pow_le`,
  `AlgebraicGeometry.Dwork.norm_coeff_mul_pow_prod_le`,
  `AlgebraicGeometry.Dwork.isRestricted_one_of_decay`,
  `AlgebraicGeometry.Dwork.isRestricted_subst_X_pow`,
  `AlgebraicGeometry.Dwork.evalAt_subst_X_pow`,
  `AlgebraicGeometry.Dwork.evalAt_prod_of_isRestricted`,
  `AlgebraicGeometry.Dwork.evalAt_pow_of_isRestricted`,
  `AlgebraicGeometry.Dwork.norm_le_of_hasSum_norm_le`
* `AlgebraicGeometry.Dwork.artinHasseLog`, `AlgebraicGeometry.Dwork.artinHasse`,
  `AlgebraicGeometry.Dwork.constantCoeff_artinHasse`,
  `AlgebraicGeometry.Dwork.coeff_one_artinHasse`,
  `AlgebraicGeometry.Dwork.norm_coeff_artinHasse_le_one`
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace AlgebraicGeometry.Dwork

/-- Existence of a `(p - 1)`-st root `π ∈ ℂ_[p]` of `-p` for every prime `p`. -/
lemma exists_dworkPi (p : ℕ) [hp : Fact p.Prime] :
    ∃ π : ℂ_[p], π ^ (p - 1) = -(p : ℂ_[p]) := by
  let Q : Polynomial ℂ_[p] := Polynomial.X ^ (p - 1) + Polynomial.C (p : ℂ_[p])
  have hdeg : Q.degree ≠ 0 := by
    have hpm1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.1.one_lt
    have hnd : Q.natDegree = p - 1 := by
      have hlt : (Polynomial.C (p : ℂ_[p])).natDegree <
          (Polynomial.X ^ (p - 1) : Polynomial ℂ_[p]).natDegree := by
        simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hQne : Q ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hnd; omega
    rw [Polynomial.degree_eq_natDegree hQne, hnd]
    exact_mod_cast (by omega : p - 1 ≠ 0)
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_root Q hdeg
  refine ⟨π, ?_⟩
  have hev : π ^ (p - 1) + (p : ℂ_[p]) = 0 := by simpa [Q] using hπ
  exact eq_neg_of_add_eq_zero_left hev

/-- A fixed root `π ∈ ℂ_[p]` of `π ^ (p - 1) = -p`. -/
noncomputable def dworkPi (p : ℕ) [Fact p.Prime] : ℂ_[p] :=
  Classical.choose (exists_dworkPi p)

/-- Defining equation `(dworkPi p) ^ (p - 1) = -p` of the Dwork uniformizer in `ℂ_[p]`. -/
theorem dworkPi_pow (p : ℕ) [Fact p.Prime] : (dworkPi p) ^ (p - 1) = -(p : ℂ_[p]) :=
  Classical.choose_spec (exists_dworkPi p)

/-- Exact `p`-adic norm `‖dworkPi p‖ = p ^ (-1 / (p - 1))` of the Dwork uniformizer. -/
theorem norm_dworkPi (p : ℕ) [hp : Fact p.Prime] :
    ‖dworkPi p‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
  have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.1.one_lt
  have hpm1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpm1_pos.ne'
  have hpow : ‖dworkPi p‖ ^ (p - 1) =
      ((p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ))) ^ (p - 1) := by
    rw [← norm_pow, dworkPi_pow, norm_neg, show (p : ℂ_[p]) = ((p : ℚ) : ℂ_[p]) by simp,
      norm_ratCast_cp, Rat.cast_natCast, Padic.norm_p, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ hpm1_ne, Real.rpow_neg_one]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) hpm1_pos.ne').mp hpow

/-- Positivity of the `p`-adic norm `‖dworkPi p‖`. -/
theorem norm_dworkPi_pos (p : ℕ) [hp : Fact p.Prime] : 0 < ‖dworkPi p‖ := by
  rw [norm_dworkPi]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.1.pos) _

/-- Strict unit-ball bound `‖dworkPi p‖ < 1` for the Dwork uniformizer. -/
theorem norm_dworkPi_lt_one (p : ℕ) [hp : Fact p.Prime] : ‖dworkPi p‖ < 1 := by
  rw [norm_dworkPi]
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.1.one_lt
  have hexp : -(1 : ℝ) / ((p - 1 : ℕ) : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.1.one_lt))
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hexp

private lemma norm_factorial_inv_cp (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖((m.factorial : ℂ_[p])⁻¹)‖ = (p : ℝ) ^ (multiplicity p m.factorial : ℝ) := by
  rw [norm_inv, show (m.factorial : ℂ_[p]) = ((m.factorial : ℚ) : ℂ_[p]) by simp,
    norm_ratCast_cp, Rat.cast_natCast,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    Padic.valuation_natCast, zpow_neg, inv_inv, ← Real.rpow_intCast, Int.cast_natCast]

/-- Legendre-valuation factorial bound `‖(m!)⁻¹‖ * ‖dworkPi p‖ ^ m ≤ ‖dworkPi p‖` for `m ≥ 1`. -/
theorem norm_factorial_inv_mul_dworkPi_pow_le {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : 1 ≤ m) :
    ‖((m.factorial : ℂ_[p])⁻¹)‖ * ‖dworkPi p‖ ^ m ≤ ‖dworkPi p‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.1.one_lt.le
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.1.one_lt)
  have hv_lt : (p - 1) * multiplicity p m.factorial < m :=
    sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega)
  have hv_le : (p - 1) * multiplicity p m.factorial ≤ m - 1 := by omega
  have hv_r : (multiplicity p m.factorial : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hpm1_pos, mul_comm]
    exact_mod_cast hv_le
  rw [norm_factorial_inv_cp, norm_dworkPi, ← Real.rpow_natCast,
    ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  calc
    (multiplicity p m.factorial : ℝ) + -(1 : ℝ) / ((p - 1 : ℕ) : ℝ) * (m : ℝ)
        ≤ ((m - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) + -(1 : ℝ) / ((p - 1 : ℕ) : ℝ) * (m : ℝ) := by
          linarith
    _ = -(1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
          rw [hm_sub]; ring

private lemma norm_p_pow_div_factorial_le {p : ℕ} [hp : Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    ‖(((p : ℚ) ^ m / (m.factorial : ℚ) : ℚ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.1.one_lt.le
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  have hv_lt : multiplicity p m.factorial < m :=
    multiplicity_factorial_lt_of_ne_zero p (by omega)
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast, norm_div, norm_pow,
    Padic.norm_p, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    Padic.valuation_natCast]
  rw [← zpow_neg_one (p : ℝ), ← zpow_natCast, ← zpow_mul, neg_one_mul, ← zpow_sub₀ hp_ne,
    sub_neg_eq_add]
  exact zpow_le_zpow_right₀ hp1 (by omega)

/-- Additive law `exp(g₁ + g₂) = exp(g₁) * exp(g₂)` for formal power series with zero constant
term over a commutative `ℚ`-algebra. -/
theorem subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] {g₁ g₂ : A⟦X⟧}
    (hg₁ : PowerSeries.constantCoeff g₁ = 0) (hg₂ : PowerSeries.constantCoeff g₂ = 0) :
    (PowerSeries.exp A).subst (g₁ + g₂) =
      (PowerSeries.exp A).subst g₁ * (PowerSeries.exp A).subst g₂ := by
  have hg12 : PowerSeries.constantCoeff (g₁ + g₂) = 0 := by simp [hg₁, hg₂]
  rw [← PowerSeries.logOf_inj (PowerSeries.constantCoeff_subst_exp hg12)
      (by simp [hg₁, hg₂]), PowerSeries.logOf_mul (by simp [hg₁]) (by simp [hg₂]),
    PowerSeries.logOf_subst_exp hg12, PowerSeries.logOf_subst_exp hg₁,
    PowerSeries.logOf_subst_exp hg₂]

/-- Natural-multiple power law `exp(m • g) = exp(g) ^ m` for a formal power series `g` with zero
constant term over a commutative `ℚ`-algebra. -/
theorem subst_exp_nsmul {A : Type*} [CommRing A] [Algebra ℚ A] {g : A⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) (m : ℕ) :
    (PowerSeries.exp A).subst (m • g) = ((PowerSeries.exp A).subst g) ^ m := by
  induction m with
  | zero =>
    rw [zero_nsmul, pow_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one, map_one]
  | succ m ih =>
    rw [succ_nsmul, subst_exp_add (by simp [hg]) hg, ih, pow_succ]

/-- Finite-sum product law `exp(∑ i ∈ s, g i) = ∏ i ∈ s, exp(g i)` for formal power series with
zero constant terms over a commutative `ℚ`-algebra. -/
theorem subst_exp_sum {A : Type*} [CommRing A] [Algebra ℚ A] {ι : Type*} (s : Finset ι)
    (g : ι → A⟦X⟧) (hg : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 0) :
    (PowerSeries.exp A).subst (∑ i ∈ s, g i) = ∏ i ∈ s, (PowerSeries.exp A).subst (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one, map_one]
  | insert a s ha ih =>
    have hsum0 : PowerSeries.constantCoeff (∑ i ∈ s, g i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      subst_exp_add (hg a (Finset.mem_insert_self a s)) hsum0,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Truncated coefficient formula for formal substitution `f.subst g` when `g` has zero constant
term: `[X^k](f ∘ g) = ∑_{j = 0}^k ([X^j] f) * ([X^k] g^j)`. -/
theorem coeff_subst_eq_sum {A : Type*} [CommRing A] (f g : A⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 0) (k : ℕ) :
    PowerSeries.coeff k (f.subst g) =
      ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j f * PowerSeries.coeff k (g ^ j) := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := Finset.range (k + 1))]
  · rfl
  · intro j hj
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hj ⊢
    by_contra hge
    have hdvd : PowerSeries.X ^ j ∣ g ^ j :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hg) j
    have h0 : PowerSeries.coeff k (g ^ j) = 0 := PowerSeries.X_pow_dvd_iff.mp hdvd k (by omega)
    exact hj (by rw [h0, smul_zero])

/-- Commutation of power-series rescaling `h(X) ↦ h(c X)` with formal substitution `f.subst g`
when `g` has zero constant term. -/
theorem rescale_subst {A : Type*} [CommRing A] (c : A) (f g : A⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.rescale c (f.subst g) = f.subst (PowerSeries.rescale c g) := by
  have hcg : PowerSeries.constantCoeff (PowerSeries.rescale c g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  ext k
  rw [PowerSeries.coeff_rescale, coeff_subst_eq_sum f g hg k,
    coeff_subst_eq_sum f (PowerSeries.rescale c g) hcg k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_pow, PowerSeries.coeff_rescale]
  ring

/-- Commutation of coefficientwise ring homomorphisms `φ : A →+* B` between commutative
`ℚ`-algebras with formal exponential substitution `(exp A).subst g` when `g(0) = 0`. -/
theorem map_subst_exp {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →+* B) (g : A⟦X⟧) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.map φ ((PowerSeries.exp A).subst g) =
      (PowerSeries.exp B).subst (PowerSeries.map φ g) := by
  have hbg : PowerSeries.constantCoeff (PowerSeries.map φ g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, map_zero]
  ext k
  rw [PowerSeries.coeff_map, coeff_subst_eq_sum _ g hg k,
    coeff_subst_eq_sum _ (PowerSeries.map φ g) hbg k, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac : φ (algebraMap ℚ A (1 / (j.factorial : ℚ))) =
      algebraMap ℚ B (1 / (j.factorial : ℚ)) := by
    have h1 : φ (algebraMap ℚ A (1 / (j.factorial : ℚ))) * (j.factorial : B) = 1 := by
      rw [← map_natCast φ, ← map_mul, ← map_natCast (algebraMap ℚ A), ← map_mul,
        one_div_mul_cancel hj_ne, map_one, map_one]
    have h2 : (j.factorial : B) * algebraMap ℚ B (1 / (j.factorial : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ B), ← map_mul, mul_one_div_cancel hj_ne, map_one]
    calc
      φ (algebraMap ℚ A (1 / (j.factorial : ℚ)))
          = φ (algebraMap ℚ A (1 / (j.factorial : ℚ))) *
              ((j.factorial : B) * algebraMap ℚ B (1 / (j.factorial : ℚ))) := by rw [h2, mul_one]
      _ = (φ (algebraMap ℚ A (1 / (j.factorial : ℚ))) * (j.factorial : B)) *
              algebraMap ℚ B (1 / (j.factorial : ℚ)) := by rw [mul_assoc]
      _ = algebraMap ℚ B (1 / (j.factorial : ℚ)) := by rw [h1, one_mul]
  rw [map_mul, PowerSeries.coeff_exp, PowerSeries.coeff_exp, hfac,
    ← PowerSeries.coeff_map, map_pow]

/-- Ultrametric Cauchy-product decay bound: if `‖coeff n f‖ * R ^ n ≤ M` and
`‖coeff n g‖ * R ^ n ≤ N` for all `n`, then `‖coeff n (f * g)‖ * R ^ n ≤ M * N`. -/
theorem norm_coeff_mul_pow_mul_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f g : K⟦X⟧} {R M N : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ * R ^ n ≤ M)
    (hg : ∀ n, ‖PowerSeries.coeff n g‖ * R ^ n ≤ N) (n : ℕ) :
    ‖PowerSeries.coeff n (f * g)‖ * R ^ n ≤ M * N := by
  rw [PowerSeries.coeff_mul]
  have hRn : 0 ≤ R ^ n := pow_nonneg hR n
  calc
    ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * R ^ n
        ≤ (M * N / R ^ n) * R ^ n := by
          rcases eq_or_lt_of_le hRn with h0 | hpos
          · rw [← h0, mul_zero, mul_zero]
          · refine mul_le_mul_of_nonneg_right ?_ hpos.le
            refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
              (div_nonneg (mul_nonneg hM hN) hpos.le) fun p hp ↦ ?_
            have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
            rw [norm_mul, le_div_iff₀ hpos, ← hsum, pow_add]
            calc
              ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ * (R ^ p.1 * R ^ p.2)
                  = (‖PowerSeries.coeff p.1 f‖ * R ^ p.1) *
                      (‖PowerSeries.coeff p.2 g‖ * R ^ p.2) := by ring
              _ ≤ M * N :=
                    mul_le_mul (hf p.1) (hg p.2)
                      (mul_nonneg (norm_nonneg _) (pow_nonneg hR _)) hM
    _ ≤ M * N := by
          rcases eq_or_lt_of_le hRn with h0 | hpos
          · rw [← h0, mul_zero]; exact mul_nonneg hM hN
          · rw [div_mul_cancel₀ _ hpos.ne']

/-- Ultrametric power decay bound: if `‖coeff n f‖ * R ^ n ≤ M` for all `n`, then
`‖coeff n (f ^ m)‖ * R ^ n ≤ M ^ m` for every `m, n : ℕ`. -/
theorem norm_coeff_mul_pow_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : K⟦X⟧} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ * R ^ n ≤ M) (m : ℕ) :
    ∀ n, ‖PowerSeries.coeff n (f ^ m)‖ * R ^ n ≤ M ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ m ih =>
    intro n
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_pow_mul_le hR (pow_nonneg hM m) hM ih hf n

/-- Ultrametric finite-product unit decay bound: if every factor `f i` (`i ∈ s`) satisfies
`‖coeff n (f i)‖ * R ^ n ≤ 1`, then so does `∏ i ∈ s, f i`. -/
theorem norm_coeff_mul_pow_prod_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} (s : Finset ι) (f : ι → K⟦X⟧) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ i ∈ s, ∀ n, ‖PowerSeries.coeff n (f i)‖ * R ^ n ≤ 1) :
    ∀ n, ‖PowerSeries.coeff n (∏ i ∈ s, f i)‖ * R ^ n ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro n
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | insert a s ha ih =>
    intro n
    rw [Finset.prod_insert ha]
    have hmul := norm_coeff_mul_pow_mul_le hR zero_le_one zero_le_one
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) n
    rwa [mul_one] at hmul

/-- Any power series `f ∈ K⟦X⟧` satisfying a uniform decay bound `‖coeff n f‖ * R ^ n ≤ M` with
radius `R > 1` is restricted on the closed unit disk (`f.IsRestricted 1`). -/
theorem isRestricted_one_of_decay {K : Type*} [NormedField K] {f : K⟦X⟧} {R M : ℝ}
    (hR : 1 < R) (hf : ∀ n, ‖PowerSeries.coeff n f‖ * R ^ n ≤ M) :
    f.IsRestricted 1 := by
  rw [PowerSeries.isRestricted_iff']
  have hR_pos : 0 < R := by linarith
  have hinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have htend : Filter.Tendsto (fun n : ℕ ↦ M * (R⁻¹) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hR_pos.le) hinv_lt).const_mul M
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) htend
  rw [one_pow, mul_one, inv_pow]
  exact (le_mul_inv_iff₀ (pow_pos hR_pos n)).mpr (hf n)

/-- Substitution of `X ^ k` (`k ≥ 1`) preserves restrictedness on the closed unit disk. -/
theorem isRestricted_subst_X_pow {K : Type*} [NormedField K] {f : K⟦X⟧}
    (hf : f.IsRestricted 1) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.IsRestricted 1 (f.subst (PowerSeries.X ^ k : K⟦X⟧)) := by
  rw [PowerSeries.isRestricted_iff'] at hf ⊢
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨k * N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_pow, mul_one,
    PowerSeries.coeff_subst_X_pow (by omega : k ≠ 0)]
  split_ifs with hdvd
  · have hdiv : N ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hn)
    have h := hN (n / k) hdiv
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), one_pow, mul_one] using h
  · simpa using hε

/-- Evaluation of `f(X ^ k)` (`k ≥ 1`) at `x ∈ ℂ_[p]` with `‖x‖ ≤ 1` agrees with `f.evalAt (x ^ k)`
for any restricted power series `f ∈ ℂ_[p]⟦X⟧`. -/
theorem evalAt_subst_X_pow {p : ℕ} [Fact p.Prime] {f : ℂ_[p]⟦X⟧}
    (hf : f.IsRestricted 1) {k : ℕ} (hk : 1 ≤ k) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    PowerSeries.evalAt (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) x = f.evalAt (x ^ k) := by
  have hsub : PowerSeries.IsRestricted 1 (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) :=
    isRestricted_subst_X_pow hf hk
  have hxk : ‖x ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx
  have h1 : HasSum (fun n ↦ PowerSeries.coeff n (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) • x ^ n)
      (PowerSeries.evalAt (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) x) :=
    PowerSeries.IsRestricted.hasSum_evalAt hsub hx
  have h2 : HasSum (fun m ↦ PowerSeries.coeff m f • (x ^ k) ^ m) (f.evalAt (x ^ k)) :=
    hf.hasSum_evalAt hxk
  have h2' : HasSum (fun n ↦ PowerSeries.coeff n (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) • x ^ n)
      (f.evalAt (x ^ k)) := by
    have hinj : Function.Injective (fun m : ℕ ↦ k * m) := mul_right_injective₀ (by omega)
    rw [← hinj.hasSum_iff]
    · convert h2 using 1
      ext m
      dsimp only [Function.comp_apply]
      rw [PowerSeries.coeff_subst_X_pow (by omega : k ≠ 0)]
      have hdvd : k ∣ k * m := dvd_mul_right k m
      simp only [hdvd, ↓reduceIte, Nat.mul_div_right m (by omega : 0 < k), pow_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    · intro n hn
      rw [PowerSeries.coeff_subst_X_pow (by omega : k ≠ 0)]
      have hndvd : ¬ k ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
      simp only [hndvd, ↓reduceIte, zero_smul]
  exact h1.unique h2'

/-- Finite products of restricted power series in `ℂ_[p]⟦X⟧` are restricted on the closed unit disk,
and unit-disk evaluation `evalAt` is multiplicative over finite products. -/
theorem evalAt_prod_of_isRestricted {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℂ_[p]⟦X⟧) (hf : ∀ i ∈ s, (f i).IsRestricted 1) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    (∏ i ∈ s, f i).IsRestricted 1 ∧
      (∏ i ∈ s, f i).evalAt x = ∏ i ∈ s, (f i).evalAt x := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by rw [Finset.prod_empty]; exact PowerSeries.isRestricted_one 1, ?_⟩
    simp [PowerSeries.evalAt_one]
  | insert a s ha ih =>
    obtain ⟨hs_res, hs_ev⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_res : (f a).IsRestricted 1 := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · rw [Finset.prod_insert ha]
      exact MvPowerSeries.IsRestricted.mul ha_res hs_res
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, ha_res.evalAt_mul hs_res hx, hs_ev]

/-- Natural powers of a restricted power series `f ∈ ℂ_[p]⟦X⟧` are restricted on the closed unit
disk and satisfy `(f ^ m).evalAt x = (f.evalAt x) ^ m` for `‖x‖ ≤ 1`. -/
theorem evalAt_pow_of_isRestricted {p : ℕ} [Fact p.Prime] {f : ℂ_[p]⟦X⟧}
    (hf : f.IsRestricted 1) (m : ℕ) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    (f ^ m).IsRestricted 1 ∧ (f ^ m).evalAt x = (f.evalAt x) ^ m := by
  have h := evalAt_prod_of_isRestricted (Finset.range m) (fun _ ↦ f) (fun _ _ ↦ hf) hx
  simpa using h

/-- Ultrametric norm bound for convergent infinite sums: if `HasSum f s` in an ultrametric normed
field and `‖f n‖ ≤ B` for every `n` (`0 ≤ B`), then `‖s‖ ≤ B`. -/
theorem norm_le_of_hasSum_norm_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : ℕ → K} {s : K} {B : ℝ} (hB : 0 ≤ B) (hs : HasSum f s)
    (hf : ∀ n, ‖f n‖ ≤ B) :
    ‖s‖ ≤ B := by
  have hclosed : IsClosed {x : K | ‖x‖ ≤ B} := isClosed_le continuous_norm continuous_const
  refine hclosed.mem_of_tendsto hs (Filter.Eventually.of_forall fun F ↦ ?_)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun n _ ↦ hf n

/-- The Artin–Hasse logarithm series `L_p(X) = ∑_{k ≥ 0} X ^ (p ^ k) / p ^ k ∈ ℚ⟦X⟧`. -/
noncomputable def artinHasseLog (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ @ite _ (∃ k : ℕ, n = p ^ k) (Classical.propDecidable _) (n : ℚ)⁻¹ 0

/-- Definitional unfolding of `artinHasseLog p` as its coefficient-wise `PowerSeries.mk` formula. -/
theorem artinHasseLog_def (p : ℕ) :
    artinHasseLog p =
      PowerSeries.mk fun n ↦ @ite _ (∃ k : ℕ, n = p ^ k) (Classical.propDecidable _) (n : ℚ)⁻¹ 0 :=
  rfl

/-- The Artin–Hasse exponential `E_p(X) = exp(L_p(X)) ∈ ℚ⟦X⟧`. -/
noncomputable def artinHasse (p : ℕ) : ℚ⟦X⟧ :=
  (PowerSeries.exp ℚ).subst (artinHasseLog p)

/-- Definitional unfolding `artinHasse p = (PowerSeries.exp ℚ).subst (artinHasseLog p)`. -/
theorem artinHasse_def (p : ℕ) :
    artinHasse p = (PowerSeries.exp ℚ).subst (artinHasseLog p) := rfl

/-- The Artin–Hasse logarithm `artinHasseLog p` has constant term `0` for any prime `p`. -/
@[simp]
theorem constantCoeff_artinHasseLog (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.constantCoeff (artinHasseLog p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, artinHasseLog, PowerSeries.coeff_mk]
  have h0 : ¬ ∃ k : ℕ, (0 : ℕ) = p ^ k := fun ⟨k, hk⟩ ↦ pow_ne_zero k hp.1.ne_zero hk.symm
  simp [h0]

/-- The Artin–Hasse exponential `artinHasse p` has constant term `1` for any prime `p`. -/
@[simp]
theorem constantCoeff_artinHasse (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (artinHasse p) = 1 :=
  PowerSeries.constantCoeff_subst_exp (constantCoeff_artinHasseLog p)

/-- The linear coefficient `[X^1] E_p(X)` of the Artin–Hasse exponential equals `1`. -/
theorem coeff_one_artinHasse (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.coeff 1 (artinHasse p) = 1 := by
  dsimp only [artinHasse]
  rw [coeff_subst_eq_sum _ _ (constantCoeff_artinHasseLog p) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : ∃ k : ℕ, 1 = p ^ k := ⟨0, by simp⟩
  simp [PowerSeries.coeff_exp, artinHasseLog, h1]

private lemma artinHasse_pow_p (p : ℕ) [hp : Fact p.Prime] :
    (artinHasse p) ^ p =
      (artinHasse p).subst (PowerSeries.X ^ p : ℚ⟦X⟧) *
        (PowerSeries.exp ℚ).subst (PowerSeries.C (p : ℚ) * PowerSeries.X) := by
  have hlog0 : PowerSeries.constantCoeff (artinHasseLog p) = 0 := constantCoeff_artinHasseLog p
  have hsubXp : PowerSeries.HasSubst (PowerSeries.X ^ p : ℚ⟦X⟧) :=
    PowerSeries.HasSubst.X_pow hp.1.ne_zero
  have hsubLog : PowerSeries.HasSubst (artinHasseLog p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hlog0
  have hEp_Xp : (artinHasse p).subst (PowerSeries.X ^ p : ℚ⟦X⟧) =
      (PowerSeries.exp ℚ).subst ((artinHasseLog p).subst (PowerSeries.X ^ p : ℚ⟦X⟧)) := by
    dsimp only [artinHasse]
    exact PowerSeries.subst_comp_subst_apply hsubLog hsubXp (PowerSeries.exp ℚ)
  have hLogXp0 :
      PowerSeries.constantCoeff ((artinHasseLog p).subst (PowerSeries.X ^ p : ℚ⟦X⟧)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_X_pow hp.1.ne_zero]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hlog0]
  have hpX0 : PowerSeries.constantCoeff (PowerSeries.C (p : ℚ) * PowerSeries.X) = 0 := by simp
  rw [hEp_Xp, artinHasse, ← subst_exp_nsmul hlog0 p, ← subst_exp_add hLogXp0 hpX0]
  congr 1
  ext n
  rw [map_nsmul, nsmul_eq_mul, map_add, PowerSeries.coeff_subst_X_pow hp.1.ne_zero,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases n with _ | n
  · simp [artinHasseLog]
  · rcases n with _ | n
    · have hnd : ¬ p ∣ 1 := fun hd ↦ hp.1.ne_one (Nat.dvd_one.mp hd)
      have h1 : ∃ k : ℕ, 1 = p ^ k := ⟨0, by simp⟩
      simp [artinHasseLog, hnd, h1]
    · have hne1 : n + 2 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, mul_zero, add_zero, artinHasseLog, PowerSeries.coeff_mk]
      by_cases hpow : ∃ k : ℕ, n + 2 = p ^ k
      · rcases hpow with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · simp at hk
          · omega
        have hdvd : p ∣ n + 2 := ⟨p ^ (k - 1), by
          rw [hk, ← pow_succ', show k - 1 + 1 = k by omega]⟩
        have hdiv : (n + 2) / p = p ^ (k - 1) := by
          rw [hk, show p ^ k = p * p ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega],
            Nat.mul_div_right _ hp.1.pos]
        have hex_div : ∃ j : ℕ, (n + 2) / p = p ^ j := ⟨k - 1, hdiv⟩
        have hex_n : ∃ j : ℕ, n + 2 = p ^ j := ⟨k, hk⟩
        simp only [hdvd, hex_div, hex_n, ↓reduceIte]
        rw [hdiv, hk]
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
        have hpk : ((p ^ k : ℕ) : ℚ) = (p : ℚ) * ((p ^ (k - 1) : ℕ) : ℚ) := by
          exact_mod_cast (show p ^ k = p * p ^ (k - 1) by
            rw [← pow_succ', show k - 1 + 1 = k by omega])
        rw [hpk, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
      · simp only [hpow, ↓reduceIte, mul_zero]
        split_ifs with hdvd hex
        · exfalso
          rcases hex with ⟨j, hj⟩
          refine hpow ⟨j + 1, ?_⟩
          rw [pow_succ', ← hj, Nat.mul_div_cancel' hdvd]
        · rfl
        · rfl

private lemma norm_rat_pow_p_sub_self_le {p : ℕ} [hp : Fact p.Prime] {c : ℚ}
    (hc : ‖(c : ℚ_[p])‖ ≤ 1) : ‖((c ^ p - c : ℚ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hden_not_dvd : ¬ p ∣ c.den := by
    intro hdvd
    have hcop : Nat.Coprime c.num.natAbs c.den := c.reduced
    have hnum_not_dvd : ¬ (p : ℤ) ∣ c.num := fun hd ↦
      hp.1.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hd) hdvd))
    have hnum1 : ‖(c.num : ℚ_[p])‖ = 1 :=
      le_antisymm (Padic.norm_int_le_one _)
        (not_lt.mp (Padic.norm_intCast_lt_one_iff.not.mpr hnum_not_dvd))
    have hden_lt : ‖(c.den : ℚ_[p])‖ < 1 := by
      have : (p : ℤ) ∣ (c.den : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
      simpa using Padic.norm_intCast_lt_one_iff (p := p) (k := (c.den : ℤ)) |>.mpr this
    have hden_pos : 0 < ‖(c.den : ℚ_[p])‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr c.pos.ne')
    have hc_eq : (c : ℚ_[p]) = (c.num : ℚ_[p]) / (c.den : ℚ_[p]) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [hc_eq, norm_div, hnum1, one_div] at hc
    have h1lt : (1 : ℝ) < ‖(c.den : ℚ_[p])‖⁻¹ := one_lt_inv₀ hden_pos |>.mpr hden_lt
    linarith
  have hden_norm1 : ‖(c.den : ℚ_[p])‖ = 1 := by
    have hnd : ¬ (p : ℤ) ∣ (c.den : ℤ) :=
      fun hd ↦ hden_not_dvd (Int.natCast_dvd_natCast.mp hd)
    simpa using le_antisymm (Padic.norm_int_le_one (c.den : ℤ))
      (not_lt.mp (Padic.norm_intCast_lt_one_iff (p := p) (k := (c.den : ℤ)) |>.not.mpr hnd))
  have hden_ne : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
  have hnum_zmod : ((c.num ^ p - c.num * (c.den : ℤ) ^ (p - 1) : ℤ) : ZMod p) = 0 := by
    have hden_z_ne : ((c.den : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hden_not_dvd
    have hpow_self : ((c.num : ZMod p) ^ p) = (c.num : ZMod p) := by
      by_cases hz : (c.num : ZMod p) = 0
      · rw [hz, zero_pow hp.1.ne_zero]
      · have h1 := ZMod.pow_card_sub_one_eq_one hz
        calc
          (c.num : ZMod p) ^ p = (c.num : ZMod p) ^ (p - 1 + 1) :=
            congrArg ((c.num : ZMod p) ^ ·) (Nat.sub_add_cancel hp.1.pos).symm
          _ = (c.num : ZMod p) * (c.num : ZMod p) ^ (p - 1) := pow_succ' _ _
          _ = (c.num : ZMod p) := by rw [h1, mul_one]
    rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_pow, hpow_self,
      ZMod.pow_card_sub_one_eq_one hden_z_ne, mul_one, sub_self]
  have hdvd_z : (p : ℤ) ∣ c.num ^ p - c.num * (c.den : ℤ) ^ (p - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hnum_zmod
  have hfrac : c ^ p - c =
      ((c.num ^ p - c.num * (c.den : ℤ) ^ (p - 1) : ℤ) : ℚ) / ((c.den : ℚ) ^ p) := by
    have hsplit : (c.den : ℚ) ^ p = (c.den : ℚ) * (c.den : ℚ) ^ (p - 1) := by
      rw [← pow_succ', show p - 1 + 1 = p by have := hp.1.pos; omega]
    conv_lhs => rw [← Rat.num_div_den c]
    rw [div_pow, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    field_simp [hden_ne]
    rw [hsplit]; ring
  rw [hfrac, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast, norm_div, norm_pow,
    hden_norm1, one_pow, div_one]
  rcases hdvd_z with ⟨m, hm⟩
  rw [hm, Int.cast_mul, Int.cast_natCast, norm_mul, Padic.norm_p]
  calc
    (p : ℝ)⁻¹ * ‖(m : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (Padic.norm_int_le_one m) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = (p : ℝ)⁻¹ := mul_one _

private lemma norm_coeff_poly_pow_p_sub_comp_le {p : ℕ} [hp : Fact p.Prime] (P : Polynomial ℚ)
    (hP : ∀ k, ‖(P.coeff k : ℚ_[p])‖ ≤ 1) :
    ∀ k, ‖(((P ^ p - P.comp (Polynomial.X ^ p)).coeff k : ℚ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hmul_le : ∀ A B : Polynomial ℚ, (∀ k, ‖(A.coeff k : ℚ_[p])‖ ≤ 1) →
      (∀ k, ‖(B.coeff k : ℚ_[p])‖ ≤ 1) → ∀ k, ‖((A * B).coeff k : ℚ_[p])‖ ≤ 1 := by
    intro A B hA hB k
    rw [Polynomial.coeff_mul, Rat.cast_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ ↦ ?_
    rw [Rat.cast_mul, norm_mul]
    calc
      ‖(A.coeff x.1 : ℚ_[p])‖ * ‖(B.coeff x.2 : ℚ_[p])‖ ≤ 1 * 1 :=
        mul_le_mul (hA x.1) (hB x.2) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hpow_le : ∀ (A : Polynomial ℚ) (m : ℕ), (∀ k, ‖(A.coeff k : ℚ_[p])‖ ≤ 1) →
      ∀ k, ‖((A ^ m).coeff k : ℚ_[p])‖ ≤ 1 := by
    intro A m hA
    induction m with
    | zero =>
      intro k; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
    | succ m ih =>
      rw [pow_succ]; exact hmul_le _ _ ih hA
  have hsum_case : ∀ (N : ℕ) (c : ℕ → ℚ), (∀ j, ‖(c j : ℚ_[p])‖ ≤ 1) →
      ∀ k, ‖((((∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ j) ^ p -
        (∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ j).comp
          (Polynomial.X ^ p)).coeff k : ℚ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    intro N c hc
    induction N with
    | zero =>
      intro k
      simp [zero_pow hp.1.ne_zero, hinv_nonneg]
    | succ N ih =>
      intro k
      let Q : Polynomial ℚ := ∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ j
      let M : Polynomial ℚ := Polynomial.C (c N) * Polynomial.X ^ N
      have hQM_eq : (∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * Polynomial.X ^ j) = Q + M :=
        Finset.sum_range_succ _ N
      have hQ_le : ∀ j, ‖(Q.coeff j : ℚ_[p])‖ ≤ 1 := fun j ↦ by
        simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        by_cases hj : j < N
        · rw [Finset.sum_eq_single j]
          · simpa using hc j
          · intro i _ hij; simp [hij.symm]
          · intro h; exact absurd (Finset.mem_range.mpr hj) h
        · rw [Finset.sum_eq_zero]
          · simp
          · intro i hi; rw [Finset.mem_range] at hi; simp [show j ≠ i by omega]
      have hM_le : ∀ j, ‖(M.coeff j : ℚ_[p])‖ ≤ 1 := fun j ↦ by
        simp only [M, Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact hc N
        · simp
      have hbin : (Q + M) ^ p = Q ^ p + M ^ p +
          ∑ i ∈ (Finset.range p).erase 0, Q ^ i * M ^ (p - i) * (p.choose i : Polynomial ℚ) := by
        rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_self, Nat.cast_one, mul_one,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.1.pos)]
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        ring
      have hdiff : (Q + M) ^ p - (Q + M).comp (Polynomial.X ^ p) =
          (Q ^ p - Q.comp (Polynomial.X ^ p)) + (M ^ p - M.comp (Polynomial.X ^ p)) +
          ∑ i ∈ (Finset.range p).erase 0, Q ^ i * M ^ (p - i) * (p.choose i : Polynomial ℚ) := by
        rw [hbin, Polynomial.add_comp]; ring
      rw [hQM_eq, hdiff, Polynomial.coeff_add, Polynomial.coeff_add, Rat.cast_add, Rat.cast_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih k) ?_)
        have hM_diff : M ^ p - M.comp (Polynomial.X ^ p) =
            Polynomial.C (c N ^ p - c N) * Polynomial.X ^ (p * N) := by
          dsimp only [M]
          rw [mul_pow, ← map_pow, ← pow_mul, mul_comm N p, Polynomial.mul_comp,
            Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
            map_sub, sub_mul]
        rw [hM_diff, Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact norm_rat_pow_p_sub_self_le (hc N)
        · simp [hinv_nonneg]
      · rw [Polynomial.finsetSum_coeff, Rat.cast_sum]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hinv_nonneg fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hilt : i < p := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
        have hdvd : p ∣ p.choose i := hp.1.dvd_choose_self hi0 hilt
        have hch_eq : (Q ^ i * M ^ (p - i) * (p.choose i : Polynomial ℚ)).coeff k =
            (Q ^ i * M ^ (p - i)).coeff k * (p.choose i : ℚ) := by
          rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, mul_comm]
        rw [hch_eq, Rat.cast_mul, Rat.cast_natCast, norm_mul]
        have hprod1 : ‖(((Q ^ i * M ^ (p - i)).coeff k : ℚ) : ℚ_[p])‖ ≤ 1 :=
          hmul_le _ _ (hpow_le Q i hQ_le) (hpow_le M (p - i) hM_le) k
        have hch_le : ‖((p.choose i : ℕ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
          rcases hdvd with ⟨m, hm⟩
          rw [hm, Nat.cast_mul, norm_mul, Padic.norm_p]
          calc
            (p : ℝ)⁻¹ * ‖(m : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (by simpa using Padic.norm_int_le_one (m : ℤ)) hinv_nonneg
            _ = (p : ℝ)⁻¹ := mul_one _
        calc
          ‖(((Q ^ i * M ^ (p - i)).coeff k : ℚ) : ℚ_[p])‖ * ‖((p.choose i : ℕ) : ℚ_[p])‖
              ≤ 1 * (p : ℝ)⁻¹ := mul_le_mul hprod1 hch_le (norm_nonneg _) zero_le_one
          _ = (p : ℝ)⁻¹ := one_mul _
  have hP_sum : P =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range P]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.C_mul_X_pow_eq_monomial]
  intro k
  conv_lhs => rw [hP_sum]
  exact hsum_case (P.natDegree + 1) (fun j ↦ P.coeff j) hP k

/-- **Dieudonné–Dwork $p$-Adic Integrality of the Artin–Hasse Exponential**: every rational
coefficient `[X^n] E_p(X)` of `artinHasse p` has `p`-adic norm at most `1`. -/
theorem norm_coeff_artinHasse_le_one {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    ‖((PowerSeries.coeff n (artinHasse p) : ℚ) : ℚ_[p])‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_artinHasse]
      simp
    · set m : ℕ := n + 1
      have hm_pos : 0 < m := Nat.succ_pos n
      let a : ℕ → ℚ := fun k ↦ PowerSeries.coeff k (artinHasse p)
      let P : Polynomial ℚ := ∑ k ∈ Finset.range m, Polynomial.C (a k) * Polynomial.X ^ k
      have hP_coeff : ∀ k, P.coeff k = if k < m then a k else 0 := fun k ↦ by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        by_cases hk : k < m
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk.symm]
          · intro h; exact absurd (Finset.mem_range.mpr hk) h
        · simp only [hk, ↓reduceIte]
          exact Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj; simp [show k ≠ j by omega]
      have hP_norm : ∀ k, ‖(P.coeff k : ℚ_[p])‖ ≤ 1 := fun k ↦ by
        rw [hP_coeff k]
        split_ifs with hk
        · exact ih k hk
        · simp
      let R : ℚ⟦X⟧ := artinHasse p - (P : ℚ⟦X⟧)
      have hR_lt : ∀ k < m, PowerSeries.coeff k R = 0 := fun k hk ↦ by
        simp only [R, map_sub, Polynomial.coeff_coe, hP_coeff k, hk, ↓reduceIte, a, sub_self]
      have hR_m : PowerSeries.coeff m R = a m := by
        simp only [R, map_sub, Polynomial.coeff_coe, hP_coeff m, lt_irrefl, ↓reduceIte, sub_zero, a]
      have hP0 : PowerSeries.constantCoeff (P : ℚ⟦X⟧) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hP_coeff 0]
        simp [a, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_artinHasse, m]
      have hR2_mul : ∀ S : ℚ⟦X⟧, PowerSeries.coeff m (R ^ 2 * S) = 0 := by
        intro S
        have hR2 : ∀ k ≤ m, PowerSeries.coeff k (R ^ 2) = 0 := fun k hk ↦ by
          rw [sq, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 < m
          · rw [hR_lt x.1 hx1, zero_mul]
          · have hx2 : x.2 < m := by omega
            rw [hR_lt x.2 hx2, mul_zero]
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        rw [hR2 x.1 (by omega), zero_mul]
      have hlhs : PowerSeries.coeff m ((artinHasse p) ^ p) = (P ^ p).coeff m + (p : ℚ) * a m := by
        have hsplit : artinHasse p = R + (P : ℚ⟦X⟧) := by dsimp only [R]; ring
        rw [hsplit, add_pow, map_sum]
        have h2p : 2 ≤ p := hp.1.two_le
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < p + 1)),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega : 1 < p + 1)⟩)]
        have hrest : ∑ i ∈ ((Finset.range (p + 1)).erase 0).erase 1,
            PowerSeries.coeff m (R ^ i * (P : ℚ⟦X⟧) ^ (p - i) * (p.choose i : ℚ⟦X⟧)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hge2 : 2 ≤ i := by omega
          have hfac : R ^ i * (P : ℚ⟦X⟧) ^ (p - i) * (p.choose i : ℚ⟦X⟧) =
              R ^ 2 * (R ^ (i - 2) * (P : ℚ⟦X⟧) ^ (p - i) * (p.choose i : ℚ⟦X⟧)) := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2 + (i - 2) = i by omega]
          rw [hfac]
          exact hR2_mul _
        rw [hrest, add_zero]
        have ht0 : PowerSeries.coeff m (R ^ 0 * (P : ℚ⟦X⟧) ^ (p - 0) * (p.choose 0 : ℚ⟦X⟧)) =
            (P ^ p).coeff m := by
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
        have ht1 : PowerSeries.coeff m (R ^ 1 * (P : ℚ⟦X⟧) ^ (p - 1) * (p.choose 1 : ℚ⟦X⟧)) =
            (p : ℚ) * a m := by
          rw [pow_one, Nat.choose_one_right, mul_comm _ (p : ℚ⟦X⟧),
            ← map_natCast (PowerSeries.C (R := ℚ)) p, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_mul, Finset.sum_eq_single (m, 0)]
          · rw [hR_m, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hP0, one_pow,
              mul_one]
          · intro x hx hne
            have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
            have hx1 : x.1 < m := by
              by_contra hge
              have hx1m : x.1 = m := by omega
              have hx20 : x.2 = 0 := by omega
              exact hne (Prod.ext hx1m hx20)
            rw [hR_lt x.1 hx1, zero_mul]
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero m)) h
        rw [ht0, ht1]
      have hXp_eq : ∀ k ≤ m,
          PowerSeries.coeff k ((artinHasse p).subst (PowerSeries.X ^ p : ℚ⟦X⟧)) =
            (P.comp (Polynomial.X ^ p)).coeff k := fun k hk ↦ by
        rw [PowerSeries.coeff_subst_X_pow hp.1.ne_zero]
        have hcomp : (P.comp (Polynomial.X ^ p)).coeff k =
            ∑ j ∈ Finset.range m, if k = p * j then a j else 0 := by
          dsimp only [P]
          rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            ← pow_mul, Polynomial.coeff_C_mul_X_pow]
        rw [hcomp]
        by_cases hdvd : p ∣ k
        · simp only [hdvd, ↓reduceIte]
          have hdiv_lt : k / p < m := by
            have h2 := hp.1.two_le
            have hmul : p * (k / p) = k := Nat.mul_div_cancel' hdvd
            nlinarith
          rw [Finset.sum_eq_single (k / p)]
          · simp [Nat.mul_div_cancel' hdvd, a]
          · intro j _ hj
            have hne : k ≠ p * j := fun heq ↦ hj (by rw [heq, Nat.mul_div_right j hp.1.pos])
            simp [hne]
          · intro h; exact absurd (Finset.mem_range.mpr hdiv_lt) h
        · simp only [hdvd, ↓reduceIte]
          symm
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hne : k ≠ p * j := fun heq ↦ hdvd ⟨j, heq⟩
            simp [hne]
      have hexp_p : ∀ k, PowerSeries.coeff k ((PowerSeries.exp ℚ).subst
          (PowerSeries.C (p : ℚ) * PowerSeries.X)) = (p : ℚ) ^ k / (k.factorial : ℚ) := fun k ↦ by
        have hres : (PowerSeries.exp ℚ).subst (PowerSeries.C (p : ℚ) * PowerSeries.X) =
            PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) := by
          have hX0 : PowerSeries.constantCoeff (PowerSeries.X : ℚ⟦X⟧) = 0 := by simp
          have hsub := rescale_subst (p : ℚ) (PowerSeries.exp ℚ) PowerSeries.X hX0
          rw [PowerSeries.X_subst] at hsub
          have hrX : PowerSeries.rescale (p : ℚ) (PowerSeries.X : ℚ⟦X⟧) =
              PowerSeries.C (p : ℚ) * PowerSeries.X := by
            ext j; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
            split_ifs with h <;> simp [h]
          rw [hrX] at hsub
          exact hsub.symm
        rw [hres, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
          RingHom.id_apply, one_div, div_eq_mul_inv]
      have hrhs : PowerSeries.coeff m ((artinHasse p) ^ p) =
          (P.comp (Polynomial.X ^ p)).coeff m +
            ∑ x ∈ (Finset.antidiagonal m).erase (m, 0),
              PowerSeries.coeff x.1 ((artinHasse p).subst (PowerSeries.X ^ p : ℚ⟦X⟧)) *
                ((p : ℚ) ^ x.2 / (x.2.factorial : ℚ)) := by
        rw [artinHasse_pow_p p, PowerSeries.coeff_mul,
          ← Finset.add_sum_erase _ _
            ((Finset.mem_antidiagonal (n := m) (a := (m, 0))).mpr (add_zero m)),
          hXp_eq m le_rfl, hexp_p 0]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        congr 1
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hexp_p x.2]
      have hpa_eq : (p : ℚ) * a m =
          ((P.comp (Polynomial.X ^ p)).coeff m - (P ^ p).coeff m) +
            ∑ x ∈ (Finset.antidiagonal m).erase (m, 0),
              PowerSeries.coeff x.1 ((artinHasse p).subst (PowerSeries.X ^ p : ℚ⟦X⟧)) *
                ((p : ℚ) ^ x.2 / (x.2.factorial : ℚ)) := by
        linarith
      have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
      have hpa_norm : ‖(((p : ℚ) * a m : ℚ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        rw [hpa_eq, Rat.cast_add, Rat.cast_sub, Rat.cast_sum]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [← norm_neg, neg_sub, ← Rat.cast_sub, ← Polynomial.coeff_sub]
          exact norm_coeff_poly_pow_p_sub_comp_le P hP_norm m
        · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hinv_nonneg fun x hx ↦ ?_
          have hne : x ≠ (m, 0) := (Finset.mem_erase.mp hx).1
          have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
          have hx2_pos : 1 ≤ x.2 := by
            by_contra h0
            have hx20 : x.2 = 0 := by omega
            exact hne (Prod.ext (by omega) hx20)
          rw [Rat.cast_mul, norm_mul]
          have h1 :
              ‖((PowerSeries.coeff x.1
                ((artinHasse p).subst (PowerSeries.X ^ p : ℚ⟦X⟧)) : ℚ) : ℚ_[p])‖ ≤ 1 := by
            rw [PowerSeries.coeff_subst_X_pow hp.1.ne_zero]
            split_ifs with hdvd
            · have hlt : x.1 / p < m := by
                have h2 := hp.1.two_le
                have hmul : p * (x.1 / p) = x.1 := Nat.mul_div_cancel' hdvd
                nlinarith
              exact ih (x.1 / p) hlt
            · simp
          have h2 : ‖(((p : ℚ) ^ x.2 / (x.2.factorial : ℚ) : ℚ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ :=
            norm_p_pow_div_factorial_le hx2_pos
          calc
            ‖((PowerSeries.coeff x.1
                ((artinHasse p).subst (PowerSeries.X ^ p : ℚ⟦X⟧)) : ℚ) : ℚ_[p])‖ *
                ‖(((p : ℚ) ^ x.2 / (x.2.factorial : ℚ) : ℚ) : ℚ_[p])‖
                ≤ 1 * (p : ℝ)⁻¹ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = (p : ℝ)⁻¹ := one_mul _
      rw [Rat.cast_mul, Rat.cast_natCast, norm_mul, Padic.norm_p] at hpa_norm
      have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.1.pos)
      exact le_of_mul_le_mul_left (by simpa using hpa_norm) hp_inv_pos

end AlgebraicGeometry.Dwork
