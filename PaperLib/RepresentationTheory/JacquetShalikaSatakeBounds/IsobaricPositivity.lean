module

public import PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.RankinSelbergPoles
public import Mathlib.Algebra.BigOperators.Fin

import TauCeti.NumberTheory.LSeries.Conjugate

/-!
# Isobaric Concatenation, Character Twists, and Positivity of Self-Dual Rankin--Selberg Series

This module isolates the additive and multiplicative functoriality operations on Satake parameter
families needed for the global Jacquet--Shalika nonvanishing theorem on $\mathrm{Re}(s) = 1$:

1. **Isobaric sums and character twists**: `isobaricSatake` (via `finSigmaFinEquiv`) and
   `satakeTwist` ($A(\mathfrak{p})_i \mathrm{N}\mathfrak{p}^{-w}$), together with power-sum
   additivity `satakePowerSum_isobaric` and preservation of `IsHermitianSatakeTuple`.
2. **Global Dirichlet series identities**: conjugation symmetry `partialRankinDirichlet_star`,
   twist-shift identities `partialRankinDirichlet_twist_left` and
   `partialRankinDirichlet_twist_right`, and nonnegativity/positivity
   `partialRankinDirichlet_self_star_ge_one` ($L^S(\sigma, \Sigma \times \overline{\Sigma}) \ge 1$).
3. **Analytic-continuation factorization and log convergence**:
   `partialRankinDirichlet_isobaric_of_two_lt_re`,
   `partialRankinDirichlet_isobaric_of_differentiableOn`, and
   `summable_globalSelfLogRealTerm_of_idealTerm_summable`.

## Scope notes

Self-contained under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace JacquetShalika

open Complex Finset Filter IsDedekindDomain MvPolynomial NumberField
open scoped BigOperators ComplexOrder NNReal Topology nonZeroDivisors

/-! ### Section 1: Isobaric Sums and Character Twists -/

section IsobaricAndTwists

/-- Isobaric concatenation of `k` Satake parameter families of ranks `d j` via
`finSigmaFinEquiv`. -/
def isobaricSatake {R : Type*} [CommRing R] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ j : Fin k, HeightOneSpectrum R → Fin (d j) → ℂ)
    (p : HeightOneSpectrum R) (i : Fin (∑ j, d j)) : ℂ :=
  A (finSigmaFinEquiv.symm i).1 p (finSigmaFinEquiv.symm i).2

lemma isobaricSatake_def {R : Type*} [CommRing R] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ j : Fin k, HeightOneSpectrum R → Fin (d j) → ℂ)
    (p : HeightOneSpectrum R) (i : Fin (∑ j, d j)) :
    isobaricSatake A p i = A (finSigmaFinEquiv.symm i).1 p (finSigmaFinEquiv.symm i).2 := (rfl)

/-- Unwrapping lemma for `isobaricSatake` at `finSigmaFinEquiv x`. -/
@[simp, grind =]
theorem isobaricSatake_finSigmaFinEquiv {R : Type*} [CommRing R]
    {k : ℕ} {d : Fin k → ℕ} (A : ∀ j : Fin k, HeightOneSpectrum R → Fin (d j) → ℂ)
    (p : HeightOneSpectrum R) (x : (j : Fin k) × Fin (d j)) :
    isobaricSatake A p (finSigmaFinEquiv x) = A x.1 p x.2 := by
  rw [isobaricSatake_def, finSigmaFinEquiv.symm_apply_apply]

/-- Unramified character twist $A(\mathfrak{p})_i \mathrm{N}\mathfrak{p}^{-w}$ of a Satake family
over a number field `F`. -/
noncomputable def satakeTwist (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (w : ℂ)
    (p : HeightOneSpectrum (𝓞 F)) (i : Fin n) : ℂ :=
  A p i * (Ideal.absNorm p.asIdeal : ℂ) ^ (-w)

lemma satakeTwist_def (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (w : ℂ)
    (p : HeightOneSpectrum (𝓞 F)) (i : Fin n) :
    satakeTwist F A w p i = A p i * (Ideal.absNorm p.asIdeal : ℂ) ^ (-w) := (rfl)

/-- Triviality of the zero character twist: `satakeTwist F A 0 = A`. -/
@[simp, grind =]
theorem satakeTwist_zero (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) :
    satakeTwist F A 0 = A := by
  ext p i
  simp [satakeTwist_def]

/-- Norm scaling under character twisting:
$\|(A \otimes |\cdot|^{-w})(\mathfrak{p})_i\| =
  \|A(\mathfrak{p})_i\| \mathrm{N}\mathfrak{p}^{-\mathrm{Re}(w)}$. -/
theorem norm_satakeTwist (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (w : ℂ)
    (p : HeightOneSpectrum (𝓞 F)) (i : Fin n) :
    ‖satakeTwist F A w p i‖ = ‖A p i‖ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-w.re) := by
  have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p))
  rw [satakeTwist_def, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  simp

/-- Additivity of power-sum traces under isobaric concatenation. -/
theorem satakePowerSum_isobaric {R : Type*} [CommRing R]
    {k : ℕ} {d : Fin k → ℕ} (A : ∀ j : Fin k, HeightOneSpectrum R → Fin (d j) → ℂ)
    (p : HeightOneSpectrum R) (m : ℕ) :
    satakePowerSum (isobaricSatake A p) m = ∑ j : Fin k, satakePowerSum (A j p) m := by
  simp only [satakePowerSum_def]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [isobaricSatake_finSigmaFinEquiv]

/-- Closure of `IsHermitianSatakeTuple` under finite isobaric concatenation `isobaricSatake`. -/
theorem isHermitianSatakeTuple_isobaric {R : Type*} [CommRing R]
    {k : ℕ} {d : Fin k → ℕ} {A : ∀ j : Fin k, HeightOneSpectrum R → Fin (d j) → ℂ}
    {p : HeightOneSpectrum R} (hA : ∀ j : Fin k, IsHermitianSatakeTuple (A j p)) :
    IsHermitianSatakeTuple (isobaricSatake A p) := by
  rw [isHermitianSatakeTuple_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa [isobaricSatake_def] using (hA (finSigmaFinEquiv.symm i).1).ne_zero _
  · have h1 : (Finset.univ : Finset (Fin (∑ j, d j))) =
        (Finset.univ.sigma fun j : Fin k ↦ (Finset.univ : Finset (Fin (d j)))).map
          ⟨finSigmaFinEquiv, finSigmaFinEquiv.injective⟩ := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_map, Finset.mem_sigma, Function.Embedding.coeFn_mk,
        true_and, true_iff]
      exact ⟨⟨(finSigmaFinEquiv.symm i).1, (finSigmaFinEquiv.symm i).2⟩,
        finSigmaFinEquiv.apply_symm_apply i⟩
    have hmap : ∀ f : Fin (∑ j, d j) → ℂ,
        Finset.univ.val.map f =
          Multiset.bind (Finset.univ : Finset (Fin k)).val
            fun j ↦ Finset.univ.val.map fun l ↦ f (finSigmaFinEquiv ⟨j, l⟩) := by
      intro f
      conv_lhs => rw [h1, Finset.map_val]
      change Multiset.map f (Multiset.map finSigmaFinEquiv
        ((Finset.univ : Finset (Fin k)).val.bind
          fun j ↦ (Finset.univ : Finset (Fin (d j))).val.map (Sigma.mk j))) = _
      rw [Multiset.map_bind, Multiset.map_bind]
      refine congrArg (Multiset.bind (Finset.univ : Finset (Fin k)).val) (funext fun j ↦ ?_)
      rw [Multiset.map_map, Multiset.map_map]
      rfl
    rw [hmap, hmap]
    refine congrArg (Multiset.bind (Finset.univ : Finset (Fin k)).val) (funext fun j ↦ ?_)
    simp only [isobaricSatake_finSigmaFinEquiv]
    exact (hA j).multiset_eq

/-- Closure of `IsHermitianSatakeTuple` under purely imaginary twists `w.re = 0`. -/
theorem isHermitianSatakeTuple_twist (F : Type*) [Field F] [NumberField F] {n : ℕ}
    {A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {p : HeightOneSpectrum (𝓞 F)}
    (hA : IsHermitianSatakeTuple (A p)) {w : ℂ} (hw : w.re = 0) :
    IsHermitianSatakeTuple (satakeTwist F A w p) := by
  have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p))
  have hu : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-w)‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    simp [hw]
  have hsm := hA.smul_unitCircle hu
  have heq : (fun i ↦ (Ideal.absNorm p.asIdeal : ℂ) ^ (-w) * A p i) = satakeTwist F A w p := by
    ext i
    rw [satakeTwist_def, mul_comm]
  rwa [← heq]

end IsobaricAndTwists

/-! ### Section 2: Conjugation, Twist Shifts, and Self-Dual Positivity -/

section GlobalIdentities

/-- Complex conjugation symmetry $\lambda_{\overline{A} \times \overline{B}}(I) =
\overline{\lambda_{A \times B}(I)}$. -/
theorem unramifiedRSCoeff_star {R : Type*} [CommRing R] [IsDedekindDomain R] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum R → Fin n₁ → ℂ) (B : HeightOneSpectrum R → Fin n₂ → ℂ)
    (I : Ideal R) :
    unramifiedRSCoeff (fun p i ↦ star (A p i)) (fun p j ↦ star (B p j)) I =
      star (unramifiedRSCoeff A B I) := by
  rw [unramifiedRSCoeff_eq_sum_schur, unramifiedRSCoeff_eq_sum_schur, star_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [idealSatakeSchurProd_star, idealSatakeSchurProd_star, star_mul, mul_comm]

/-- Global Schwarz reflection identity $L^S(\overline{s}, \overline{A} \times \overline{B}) =
\overline{L^S(s, A \times B)}$. -/
theorem partialRankinDirichlet_star (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialRankinDirichlet F (fun p i ↦ star (A p i)) (fun p j ↦ star (B p j)) S
        (starRingEnd ℂ s) =
      star (partialRankinDirichlet F A B S s) := by
  rw [partialRankinDirichlet_def, partialRankinDirichlet_def]
  have hfun : ⇑(TauCeti.normCoeff F (unramifiedRankinEulerData F
        (fun p i ↦ star (A p i)) (fun p j ↦ star (B p j)) S).toIdealArithmeticFunction) =
      star ⇑(TauCeti.normCoeff F (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction)
        := by
    ext m
    simp only [Pi.star_apply, TauCeti.normCoeff_eq_sum_normFiber, star_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [unramifiedRankinEulerData_apply, unramifiedRankinEulerData_apply]
    by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F)))
    · rw [ite_eq_left hI, ite_eq_left hI]
      exact unramifiedRSCoeff_star A B I.1
    · rw [ite_eq_right hI, ite_eq_right hI, star_zero]
  rw [hfun, TauCeti.LSeries.LSeries_star]

/-- Twist homogeneity $\lambda_{(A \otimes |\cdot|^{-w}) \times B}(I) =
\lambda_{A \times B}(I) \mathrm{N}I^{-w}$. -/
theorem unramifiedRSCoeff_twist_left (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ) (w : ℂ) (I : Ideal (𝓞 F)) :
    unramifiedRSCoeff (satakeTwist F A w) B I =
      unramifiedRSCoeff A B I * (Ideal.absNorm I : ℂ) ^ (-w) := by
  classical
  by_cases hI : I = ⊥
  · subst hI
    simp [unramifiedRSCoeff_bot]
  have hI_prod : I = ∏ p ∈ idealPrimeSupport I, p.asIdeal ^ idealPrimeOrd I p :=
    (prod_idealPrimeSupport_pow_idealPrimeOrd hI).symm
  have hnorm_prod : (Ideal.absNorm I : ℂ) ^ (-w) =
      ∏ p ∈ idealPrimeSupport I, ((Ideal.absNorm p.asIdeal : ℂ) ^ idealPrimeOrd I p) ^ (-w) := by
    have habs : Ideal.absNorm I =
        ∏ p ∈ idealPrimeSupport I, Ideal.absNorm p.asIdeal ^ idealPrimeOrd I p := by
      conv_lhs => rw [hI_prod]
      rw [map_prod Ideal.absNorm]
      exact Finset.prod_congr rfl fun p _ ↦ map_pow Ideal.absNorm p.asIdeal _
    rw [habs, Nat.cast_prod]
    push_cast
    clear hI_prod habs
    induction idealPrimeSupport I using Finset.induction_on with
    | empty => simp
    | @insert p P hp ih =>
      have hp_base : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
        Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p))
      have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) ^ idealPrimeOrd I p :=
        pow_pos hp_base _
      have hP_pos : (0 : ℝ) < ∏ q ∈ P, (Ideal.absNorm q.asIdeal : ℝ) ^ idealPrimeOrd I q :=
        Finset.prod_pos fun q _ ↦ pow_pos (Nat.cast_pos.mpr
          (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm q))) _
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ← ih]
      have hp_c : (Ideal.absNorm p.asIdeal : ℂ) ^ idealPrimeOrd I p =
          (((Ideal.absNorm p.asIdeal : ℝ) ^ idealPrimeOrd I p : ℝ) : ℂ) := by push_cast; rfl
      have hP_c : (∏ x ∈ P, (Ideal.absNorm x.asIdeal : ℂ) ^ idealPrimeOrd I x) =
          ((∏ x ∈ P, (Ideal.absNorm x.asIdeal : ℝ) ^ idealPrimeOrd I x : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hp_c, hP_c, Complex.mul_cpow_ofReal_nonneg hp_pos.le hP_pos.le]
  rw [unramifiedRSCoeff_of_ne_bot _ _ hI, unramifiedRSCoeff_of_ne_bot _ _ hI,
    hnorm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [TauCeti.hsymm_eq_sum_piAntidiag ℂ (idealPrimeOrd I p), map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hsum_deg : ∑ x : Fin n₁ × Fin n₂, γ x = idealPrimeOrd I p :=
    (Finset.mem_piAntidiag.mp hγ).1
  simp only [map_prod, map_pow, aeval_X]
  have hfac : ∀ x : Fin n₁ × Fin n₂,
      (satakeTwist F A w p x.1 * B p x.2) ^ γ x =
        (A p x.1 * B p x.2) ^ γ x * ((Ideal.absNorm p.asIdeal : ℂ) ^ (-w)) ^ γ x := fun x ↦ by
    rw [satakeTwist_def, mul_right_comm, mul_pow]
  rw [Finset.prod_congr rfl fun x _ ↦ hfac x, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hsum_deg]
  congr 1
  have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p))
  have hp_ne : ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hpk_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) ^ idealPrimeOrd I p := pow_pos hp_pos _
  have hpk_ne : (((Ideal.absNorm p.asIdeal : ℝ) ^ idealPrimeOrd I p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpk_pos.ne'
  simp_rw [← Complex.ofReal_natCast]
  rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_nat_mul,
    ← Complex.ofReal_pow, Complex.cpow_def_of_ne_zero hpk_ne, ← Complex.ofReal_log hp_pos.le,
    ← Complex.ofReal_log hpk_pos.le, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

/-- Ideal-term parameter shift for a left character twist: twisting `A` by `|\cdot|^{-w}` shifts
the Dirichlet parameter $s \mapsto s + w$. -/
theorem idealTerm_unramifiedRankin_twist_left (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w s : ℂ) (I : (Ideal (𝓞 F))⁰) :
    TauCeti.idealTerm F
        (unramifiedRankinEulerData F (satakeTwist F A w) B S).toIdealArithmeticFunction s I =
      TauCeti.idealTerm F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction (s + w) I := by
  rw [TauCeti.idealTerm_def, TauCeti.idealTerm_def, unramifiedRankinEulerData_apply,
    unramifiedRankinEulerData_apply]
  by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F)))
  · rw [ite_eq_left hI, ite_eq_left hI, unramifiedRSCoeff_twist_left]
    have hpos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
        (nonZeroDivisors.coe_ne_zero I)))
    have hne : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [Complex.cpow_neg, Complex.cpow_add _ _ hne]
    have hcw : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ w ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
    have hcs : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
    field_simp
  · rw [ite_eq_right hI, ite_eq_right hI, zero_div, zero_div]

/-- Left twist shift identity $L^S(s, (A \otimes |\cdot|^{-w}) \times B) =
L^S(s + w, A \times B)$. -/
theorem partialRankinDirichlet_twist_left (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w s : ℂ) :
    partialRankinDirichlet F (satakeTwist F A w) B S s =
      partialRankinDirichlet F A B S (s + w) := by
  rw [partialRankinDirichlet_def, partialRankinDirichlet_def]
  have hdata : (unramifiedRankinEulerData F (satakeTwist F A w) B S).toIdealArithmeticFunction =
      fun I ↦ (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction I *
        (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-w) := by
    ext I
    rw [unramifiedRankinEulerData_apply, unramifiedRankinEulerData_apply]
    by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F)))
    · rw [ite_eq_left hI, ite_eq_left hI, unramifiedRSCoeff_twist_left]
    · rw [ite_eq_right hI, ite_eq_right hI, zero_mul]
  have h1 : ∀ m : ℕ, LSeries.term (TauCeti.normCoeff F
        (unramifiedRankinEulerData F (satakeTwist F A w) B S).toIdealArithmeticFunction) s m =
      LSeries.term (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction) (s + w) m := by
    intro m
    dsimp only [LSeries.term]
    split_ifs with hm
    · rfl
    · have hne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [hdata, TauCeti.normCoeff_mul_absNorm_cpow, Complex.cpow_neg, Complex.cpow_add _ _ hne]
      have hcw : (m : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
      have hcs : (m : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
      field_simp
  simp only [LSeries, h1]

/-- Right twist shift identity $L^S(s, A \times (B \otimes |\cdot|^{-w})) =
L^S(s + w, A \times B)$. -/
theorem partialRankinDirichlet_twist_right (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w s : ℂ) :
    partialRankinDirichlet F A (satakeTwist F B w) S s =
      partialRankinDirichlet F A B S (s + w) := by
  have hcomm : ∀ {m₁ m₂ : ℕ} (A₁ : HeightOneSpectrum (𝓞 F) → Fin m₁ → ℂ)
      (B₁ : HeightOneSpectrum (𝓞 F) → Fin m₂ → ℂ) (I : Ideal (𝓞 F)),
      unramifiedRSCoeff A₁ B₁ I = unramifiedRSCoeff B₁ A₁ I := fun A₁ B₁ I ↦ by
    rw [unramifiedRSCoeff_eq_sum_schur, unramifiedRSCoeff_eq_sum_schur]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hswap : ∀ {m₁ m₂ : ℕ} (A₁ : HeightOneSpectrum (𝓞 F) → Fin m₁ → ℂ)
      (B₁ : HeightOneSpectrum (𝓞 F) → Fin m₂ → ℂ) (z : ℂ),
      partialRankinDirichlet F A₁ B₁ S z = partialRankinDirichlet F B₁ A₁ S z := by
    intro m₁ m₂ A₁ B₁ z
    rw [partialRankinDirichlet_def, partialRankinDirichlet_def]
    congr 1; ext m
    simp only [TauCeti.normCoeff_eq_sum_normFiber]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [unramifiedRankinEulerData_apply, unramifiedRankinEulerData_apply]
    by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F)))
    · rw [ite_eq_left hI, ite_eq_left hI]
      exact hcomm A₁ B₁ I.1
    · rw [ite_eq_right hI, ite_eq_right hI]
  rw [hswap A (satakeTwist F B w) s, partialRankinDirichlet_twist_left, hswap B A (s + w)]

/-- At any real point $\sigma$ where the self-dual Dirichlet series converges,
$L^S(\sigma, A \times \overline{A}) \in \mathbb{R}$ and $L^S(\sigma,
  A \times \overline{A}) \ge 1$. -/
theorem partialRankinDirichlet_self_star_ge_one (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {σ : ℝ}
    (hs : Summable (TauCeti.idealTerm F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
      (σ : ℂ))) :
    (1 : ℝ) ≤ (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S (σ : ℂ)).re ∧
      (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S (σ : ℂ)).im = 0 := by
  rw [partialRankinDirichlet_def, TauCeti.LSeries_normCoeff F hs]
  have him : (∑' I, TauCeti.idealTerm F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ) I).im = 0 := by
    rw [← Complex.imCLM_apply, Complex.imCLM.map_tsum hs]
    have h0 : ∀ I : (Ideal (𝓞 F))⁰,
      (Complex.imCLM (TauCeti.idealTerm F (unramifiedRankinEulerData F A
        (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ) I)) = 0 := fun I ↦
      (Complex.le_def.mp (TauCeti.idealTerm_nonneg F
        (unramifiedRankinEulerData_self_star_nonneg F A S I) σ)).2.symm
    simp_rw [h0]
    exact tsum_zero
  have hre_summ : Summable (fun I ↦ (TauCeti.idealTerm F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ) I).re) :=
    Complex.reCLM.summable hs
  have hre_eq : (∑' I, TauCeti.idealTerm F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ) I).re =
      ∑' I, (TauCeti.idealTerm F (unramifiedRankinEulerData F A
        (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ) I).re := by
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
    rfl
  have hnn : ∀ I, 0 ≤ (TauCeti.idealTerm F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ) I).re := fun I ↦ by
    simpa using (Complex.le_def.mp (TauCeti.idealTerm_nonneg F
      (unramifiedRankinEulerData_self_star_nonneg F A S I) σ)).1
  have h1 : (TauCeti.idealTerm F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ) (1 : (Ideal (𝓞 F))⁰)).re =
        1 := by
    have hprime1 : Ideal.IsPrimeTo ((1 : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F))
        (S : Set (HeightOneSpectrum (𝓞 F))) := by
      rw [Ideal.isPrimeTo_iff]
      refine ⟨one_ne_zero, fun p _ hdvd ↦ ?_⟩
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.dvd_iff_le.mp hdvd (by simp))
        isUnit_one)
    rw [TauCeti.idealTerm_def, unramifiedRankinEulerData_apply, ite_eq_left hprime1]
    simp [unramifiedRSCoeff_top]
  have hle : (1 : ℝ) ≤ ∑' I, (TauCeti.idealTerm F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ) I).re := by
    have hsum1 := hre_summ.sum_le_tsum {(1 : (Ideal (𝓞 F))⁰)} (fun I _ ↦ hnn I)
    rw [Finset.sum_singleton, h1] at hsum1
    exact hsum1
  exact ⟨hre_eq ▸ hle, him⟩

end GlobalIdentities

/-! ### Section 3: Analytic Factorization and Global Log-Series Convergence -/

section FactorizationAndLogConvergence

/-- Multiplicative factorization of `partialRankinDirichlet` over isobaric sums on
$\mathrm{Re}(s) > 2$: $L^S(s, (\boxplus A_j) \times (\boxplus B_l)) =
\prod_{j_1, j_2} L^S(s, A_{j_1} \times B_{j_2})$. -/
theorem partialRankinDirichlet_isobaric_of_two_lt_re (F : Type*) [Field F] [NumberField F]
    {k₁ k₂ : ℕ} {d₁ : Fin k₁ → ℕ} {d₂ : Fin k₂ → ℕ}
    (A : ∀ j : Fin k₁, HeightOneSpectrum (𝓞 F) → Fin (d₁ j) → ℂ)
    (B : ∀ j : Fin k₂, HeightOneSpectrum (𝓞 F) → Fin (d₂ j) → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hA : ∀ j p, p ∉ S → ∀ i : Fin (d₁ j), ‖A j p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hB : ∀ j p, p ∉ S → ∀ l : Fin (d₂ j), ‖B j p l‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {s : ℂ} (hs : 2 < s.re) :
    partialRankinDirichlet F (isobaricSatake A) (isobaricSatake B) S s =
      ∏ j₁ : Fin k₁, ∏ j₂ : Fin k₂, partialRankinDirichlet F (A j₁) (B j₂) S s := by
  have hSfamA : ∀ p ∉ S, ∀ i : Fin (∑ j, d₁ j),
      ‖isobaricSatake A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
    fun p hp i ↦ by simpa [isobaricSatake_def] using hA _ p hp _
  have hSfamB : ∀ p ∉ S, ∀ l : Fin (∑ j, d₂ j),
      ‖isobaricSatake B p l‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
    fun p hp l ↦ by simpa [isobaricSatake_def] using hB _ p hp _
  have hlogA := summable_globalSelfLogRealTerm_of_two_lt F (isobaricSatake A) S hSfamA hs
  have hlogB := summable_globalSelfLogRealTerm_of_two_lt F (isobaricSatake B) S hSfamB hs
  have hlogAj : ∀ j₁ : Fin k₁, Summable (globalSelfLogRealTerm F (A j₁) S s.re) := fun j₁ ↦
    summable_globalSelfLogRealTerm_of_two_lt F (A j₁) S (fun p hp i ↦ hA j₁ p hp i) hs
  have hlogBj : ∀ j₂ : Fin k₂, Summable (globalSelfLogRealTerm F (B j₂) S s.re) := fun j₂ ↦
    summable_globalSelfLogRealTerm_of_two_lt F (B j₂) S (fun p hp l ↦ hB j₂ p hp l) hs
  have hb_of : ∀ {m₁ m₂ : ℕ} (C₁ : HeightOneSpectrum (𝓞 F) → Fin m₁ → ℂ)
      (C₂ : HeightOneSpectrum (𝓞 F) → Fin m₂ → ℂ),
      (∀ p ∉ S, ∀ i, ‖C₁ p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) →
      (∀ p ∉ S, ∀ l, ‖C₂ p l‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) →
      ∀ p ∉ S, ∀ i l, ‖C₁ p i * C₂ p l * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    intro m₁ m₂ C₁ C₂ hC₁ hC₂ p hp i l
    have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p))
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
    calc ‖C₁ p i‖ * ‖C₂ p l‖ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)
        ≤ ((Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) *
            (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) *
            (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hC₁ p hp i) (hC₂ p hp l) (norm_nonneg _) (by positivity)) (by positivity)
      _ = (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - s.re) := by
          rw [← Real.rpow_add hp_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
          conv_lhs => lhs; rw [← Real.rpow_one (Ideal.absNorm p.asIdeal : ℝ)]
          rw [← Real.rpow_add hp_pos, sub_eq_add_neg]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p) (by linarith)
  have hpair_id : ∀ j₁ j₂, Summable (TauCeti.idealTerm F (unramifiedRankinEulerData F
      (A j₁) (B j₂) S).toIdealArithmeticFunction s) := fun j₁ j₂ ↦
    (summable_idealTerm_unramifiedRankin_of_two_lt_re F (A j₁) (B j₂) S
      (fun p hp ↦ hA j₁ p hp) (fun p hp ↦ hB j₂ p hp) hs).1
  have hSfam_id := (summable_idealTerm_unramifiedRankin_of_two_lt_re F
    (isobaricSatake A) (isobaricSatake B) S hSfamA hSfamB hs).1
  have hlog_eq : (∑' pm, globalRankinLogTerm F (isobaricSatake A) (isobaricSatake B) S s pm) =
      ∑ j₁ : Fin k₁, ∑ j₂ : Fin k₂, ∑' pm, globalRankinLogTerm F (A j₁) (B j₂) S s pm := by
    have hterm : ∀ pm, globalRankinLogTerm F (isobaricSatake A) (isobaricSatake B) S s pm =
        ∑ j₁ : Fin k₁, ∑ j₂ : Fin k₂, globalRankinLogTerm F (A j₁) (B j₂) S s pm := by
      intro ⟨p, m⟩
      rw [globalRankinLogTerm_def, localRankinLogTerm_def, satakePowerSum_isobaric,
        satakePowerSum_isobaric, Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₂ _ ↦ by
        rw [globalRankinLogTerm_def, localRankinLogTerm_def]
    have hlog_sum : ∀ j₁ j₂, Summable (globalRankinLogTerm F (A j₁) (B j₂) S s) := fun j₁ j₂ ↦
      summable_globalRankinLogTerm_of_self_summable F (A j₁) (B j₂) S s (hlogAj j₁) (hlogBj j₂)
    rw [tsum_congr hterm]
    exact (hasSum_sum fun j₁ _ ↦ hasSum_sum fun j₂ _ ↦ (hlog_sum j₁ j₂).hasSum).tsum_eq
  have hSfam_exp := (exp_tsum_globalRankinLogTerm_eq_partialRankinDirichlet F (isobaricSatake A)
    (isobaricSatake B) S hSfam_id hlogA hlogB (hb_of _ _ hSfamA hSfamB)).1
  rw [← hSfam_exp, hlog_eq, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j₁ _ ↦ ?_
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j₂ _ ↦ ?_
  exact (exp_tsum_globalRankinLogTerm_eq_partialRankinDirichlet F (A j₁) (B j₂) S
    (hpair_id j₁ j₂) (hlogAj j₁) (hlogBj j₂)
    (hb_of _ _ (fun p hp ↦ hA j₁ p hp) (fun p hp ↦ hB j₂ p hp))).1

private lemma differentiableWithinAt_finset_prod {ι : Type*} (T : Finset ι)
    (g : ι → ℂ → ℂ) (U : Set ℂ) (s : ℂ) (hg : ∀ i ∈ T, DifferentiableWithinAt ℂ (g i) U s) :
    DifferentiableWithinAt ℂ (fun z ↦ ∏ i ∈ T, g i z) U s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using differentiableWithinAt_const (1 : ℂ)
  | @insert i T hi ih =>
    have h1 := (hg i (Finset.mem_insert_self i T)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi, Pi.mul_def] using h1

/-- Isobaric Landau extension and positivity: if every cross-term $L(j_1, j_2)$ continues
holomorphically to $\mathrm{Re}(s) > 1$, then the self-dual isobaric series converges on
$\mathrm{Re}(s) > 1$, equals $\prod_{j_1, j_2} L(j_1, j_2; s)$, and is real and $\ge 1$ on
$(1, \infty)$. -/
theorem partialRankinDirichlet_isobaric_of_differentiableOn (F : Type*) [Field F] [NumberField F]
    {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ j : Fin k, HeightOneSpectrum (𝓞 F) → Fin (d j) → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hA : ∀ j p, p ∉ S → ∀ i : Fin (d j), ‖A j p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (L : Fin k → Fin k → ℂ → ℂ)
    (hL_diff : ∀ j₁ j₂, DifferentiableOn ℂ (L j₁ j₂) {s : ℂ | 1 < s.re})
    (hL_eq : ∀ j₁ j₂, ∀ s : ℂ, 2 < s.re →
      L j₁ j₂ s = partialRankinDirichlet F (A j₁) (fun p l ↦ star (A j₂ p l)) S s) :
    LSeries.abscissaOfAbsConv (TauCeti.normCoeff F (unramifiedRankinEulerData F
      (isobaricSatake A) (fun p i ↦ star (isobaricSatake A p i)) S).toIdealArithmeticFunction) ≤
        1 ∧
    (∀ s : ℂ, 1 < s.re →
      Summable (TauCeti.idealTerm F (unramifiedRankinEulerData F (isobaricSatake A)
        (fun p i ↦ star (isobaricSatake A p i)) S).toIdealArithmeticFunction s) ∧
      partialRankinDirichlet F (isobaricSatake A) (fun p i ↦ star (isobaricSatake A p i)) S s =
        ∏ j₁ : Fin k, ∏ j₂ : Fin k, L j₁ j₂ s) ∧
    (∀ σ : ℝ, 1 < σ →
      (1 : ℝ) ≤ (∏ j₁ : Fin k, ∏ j₂ : Fin k, L j₁ j₂ (σ : ℂ)).re ∧
      (∏ j₁ : Fin k, ∏ j₂ : Fin k, L j₁ j₂ (σ : ℂ)).im = 0) := by
  let Sfam := isobaricSatake A
  let SfamBar : HeightOneSpectrum (𝓞 F) → Fin (∑ j, d j) → ℂ := fun p i ↦ star (Sfam p i)
  let Lprod : ℂ → ℂ := fun s ↦ ∏ j₁ : Fin k, ∏ j₂ : Fin k, L j₁ j₂ s
  have hSfam_bd : ∀ p ∉ S, ∀ i, ‖Sfam p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
    fun p hp i ↦ by simpa [Sfam, isobaricSatake_def] using hA _ p hp _
  have hLprod_diff : DifferentiableOn ℂ Lprod {s : ℂ | 1 < s.re} := by
    intro s hs
    exact differentiableWithinAt_finset_prod Finset.univ (fun j₁ z ↦ ∏ j₂ : Fin k, L j₁ j₂ z)
      {s : ℂ | 1 < s.re} s fun j₁ _ ↦
        differentiableWithinAt_finset_prod Finset.univ (fun j₂ z ↦ L j₁ j₂ z)
          {s : ℂ | 1 < s.re} s fun j₂ _ ↦ hL_diff j₁ j₂ s hs
  have hLprod_eq : ∀ s : ℂ, 2 < s.re → Lprod s = partialRankinDirichlet F Sfam SfamBar S s := by
    intro s hs
    have hstar : SfamBar = isobaricSatake (fun j p l ↦ star (A j p l)) := by
      ext p i; simp [SfamBar, Sfam, isobaricSatake_def]
    rw [hstar, partialRankinDirichlet_isobaric_of_two_lt_re F A (fun j p l ↦ star (A j p l)) S
      hA (fun j p hp l ↦ by simpa using hA j p hp l) hs]
    exact Finset.prod_congr rfl fun j₁ _ ↦ Finset.prod_congr rfl fun j₂ _ ↦ hL_eq j₁ j₂ s hs
  have hab := abscissaOfAbsConv_self_le_one_of_differentiableOn
    F Sfam S hSfam_bd hLprod_diff hLprod_eq
  have hΩ_open : IsOpen ({s : ℂ | (1 : ℝ) < s.re}) :=
    isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conv : Convex ℝ ({s : ℂ | (1 : ℝ) < s.re}) :=
    convex_halfSpace_gt (Complex.reCLM.isLinear) _
  have hdir_diff : DifferentiableOn ℂ (partialRankinDirichlet F Sfam SfamBar S) {s : ℂ | 1 < s.re}
    := by
    intro s hs
    have hLS : LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
        (unramifiedRankinEulerData F Sfam SfamBar S).toIdealArithmeticFunction) < s.re :=
      lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (by simpa using hs))
    have hD := LSeries_differentiableOn (TauCeti.normCoeff F
      (unramifiedRankinEulerData F Sfam SfamBar S).toIdealArithmeticFunction) s hLS
    have hfun : partialRankinDirichlet F Sfam SfamBar S = LSeries (TauCeti.normCoeff F
        (unramifiedRankinEulerData F Sfam SfamBar S).toIdealArithmeticFunction) :=
      funext fun z ↦ partialRankinDirichlet_def _ _ _ _ z
    rw [hfun]
    exact hD.mono
      (fun z hz ↦ lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (by simpa using hz)))
  have heq_all : ∀ s : ℂ, 1 < s.re → partialRankinDirichlet F Sfam SfamBar S s = Lprod s := by
    intro s hs
    have h3 : (3 : ℂ) ∈ ({s : ℂ | (1 : ℝ) < s.re}) := by norm_num
    have hev3 : partialRankinDirichlet F Sfam SfamBar S =ᶠ[𝓝 (3 : ℂ)] Lprod := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z hz
      exact (hLprod_eq z hz).symm
    exact (hdir_diff.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_eventuallyEq
      (hLprod_diff.analyticOnNhd hΩ_open) hΩ_conv.isPreconnected h3 hev3 hs
  refine ⟨hab, fun s hs ↦ ?_, fun σ hσ ↦ ?_⟩
  · have hLS : LSeriesSummable (TauCeti.normCoeff F
        (unramifiedRankinEulerData F Sfam SfamBar S).toIdealArithmeticFunction) s :=
      _root_.LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (by simpa using hs)))
    exact ⟨TauCeti.summable_idealTerm_of_nonneg F _
      (unramifiedRankinEulerData_self_star_nonneg F Sfam S) hLS, heq_all s hs⟩
  · have hLS : LSeriesSummable (TauCeti.normCoeff F
        (unramifiedRankinEulerData F Sfam SfamBar S).toIdealArithmeticFunction) (σ : ℂ) :=
      _root_.LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (by simpa using hσ)))
    have hId := TauCeti.summable_idealTerm_of_nonneg F _
      (unramifiedRankinEulerData_self_star_nonneg F Sfam S) hLS
    have hge := partialRankinDirichlet_self_star_ge_one F Sfam S hId
    rw [heq_all (σ : ℂ) (by simpa using hσ)] at hge
    exact hge

private lemma idealPrimeOrd_prod_pow_eq_zero {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} (f : ι ↪ HeightOneSpectrum R) (T : Finset ι) (e : ι → ℕ)
    {x : ι} (hx : x ∉ T) :
    idealPrimeOrd (∏ z ∈ T, (f z).asIdeal ^ e z) (f x) = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [idealPrimeOrd_top]
  | @insert z U hz ihU =>
    have hUne : (∏ w ∈ U, (f w).asIdeal ^ e w) ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ (f w).ne_bot
    have hzx : f x ≠ f z := fun h ↦ hx (f.injective h ▸ Finset.mem_insert_self z U)
    have hxU : x ∉ U := fun h ↦ hx (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hz, idealPrimeOrd_mul (pow_ne_zero _ (f z).ne_bot) hUne,
      idealPrimeOrd_prime_pow, ite_eq_right hzx, zero_add, ihU hxU]

private lemma idealPrimeOrd_prod_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} (f : ι ↪ HeightOneSpectrum R) (Q : Finset ι) (e : ι → ℕ)
    (x : ι) (hx : x ∈ Q) :
    idealPrimeOrd (∏ y ∈ Q, (f y).asIdeal ^ e y) (f x) = e x := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp at hx
  | @insert y T hy ih =>
    have hTne : (∏ z ∈ T, (f z).asIdeal ^ e z) ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr fun z _ ↦ pow_ne_zero _ (f z).ne_bot
    rw [Finset.prod_insert hy, idealPrimeOrd_mul (pow_ne_zero _ (f y).ne_bot) hTne,
      idealPrimeOrd_prime_pow]
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · rw [ite_eq_left rfl, idealPrimeOrd_prod_pow_eq_zero f T e hy, add_zero]
    · have hxy : f x ≠ f y := fun h ↦ hy (f.injective h ▸ hxT)
      rw [ite_eq_right hxy, zero_add, ih hxT]

private lemma finset_prod_rpow_nonneg {ι : Type*} (Q : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ Q, 0 ≤ f x) (σ : ℝ) :
    (∏ x ∈ Q, f x) ^ σ = ∏ x ∈ Q, f x ^ σ := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert y T hy ih =>
    rw [Finset.prod_insert hy, Finset.prod_insert hy,
      Real.mul_rpow (hf y (Finset.mem_insert_self y T))
        (Finset.prod_nonneg fun z hz ↦ hf z (Finset.mem_insert_of_mem hz)),
      ih fun z hz ↦ hf z (Finset.mem_insert_of_mem hz)]

private lemma tendsto_prod_of_tendsto {ι : Type*} (Q : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ x ∈ Q, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun K ↦ ∏ x ∈ Q, f x K) atTop (𝓝 (∏ x ∈ Q, g x)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert y T hy ih =>
    simp_rw [Finset.prod_insert hy]
    exact (hf y (Finset.mem_insert_self y T)).mul
      (ih fun z hz ↦ hf z (Finset.mem_insert_of_mem hz))

/-- Convergence of the global self-dual logarithmic series `globalSelfLogRealTerm` whenever
the global self-dual Dirichlet series converges at real $\sigma$ and all local factors satisfy
$\|A(\mathfrak{p})_i \overline{A(\mathfrak{p})_j}\| \mathrm{N}\mathfrak{p}^{-\sigma} < 1$. -/
theorem summable_globalSelfLogRealTerm_of_idealTerm_summable (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {σ : ℝ}
    (hs : Summable (TauCeti.idealTerm F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (σ : ℂ)))
    (hb : ∀ p ∉ S, ∀ i j : Fin n,
      ‖A p i * star (A p j)‖ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-σ) < 1) :
    Summable (globalSelfLogRealTerm F A S σ) := by
  classical
  let D := unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S
  let Sval : ℝ := (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S (σ : ℂ)).re
  have hre_summ : Summable (fun I ↦
      (TauCeti.idealTerm F D.toIdealArithmeticFunction (σ : ℂ) I).re) :=
    Complex.reCLM.summable hs
  have hre_nn : ∀ I, 0 ≤ (TauCeti.idealTerm F D.toIdealArithmeticFunction (σ : ℂ) I).re :=
    fun I ↦ by
      dsimp [D]
      simpa using (Complex.le_def.mp (TauCeti.idealTerm_nonneg F
        (unramifiedRankinEulerData_self_star_nonneg F A S I) σ)).1
  have hre_tsum : (∑' I, (TauCeti.idealTerm F D.toIdealArithmeticFunction (σ : ℂ) I).re) =
      Sval := by
    rw [show Sval = (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S (σ : ℂ)).re from rfl,
      partialRankinDirichlet_def, TauCeti.LSeries_normCoeff F hs, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum hs]
    rfl
  have hprod_le : ∀ P0 : Finset {p : HeightOneSpectrum (𝓞 F) // p ∉ S},
      ∏ p ∈ P0, (localRSFactor (A p.1)
          ((((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) : ℝ)) : ℂ)).re ≤ Sval := by
    intro P0
    let r : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} → ℝ :=
      fun p ↦ (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)
    have hr_nn : ∀ p, 0 ≤ r p := fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hK_bound : ∀ K : ℕ, ∏ p ∈ P0, ∑ k ∈ Finset.range (K + 1),
        localRSCauchyCoeff n (A p.1) k * (r p) ^ k ≤ Sval := by
      intro K
      rw [Finset.prod_sum P0 (fun _ ↦ Finset.range (K + 1))
        (fun p k ↦ localRSCauchyCoeff n (A p.1) k * (r p) ^ k)]
      let emb : ↥P0 ↪ HeightOneSpectrum (𝓞 F) :=
        ⟨fun q ↦ q.1.1, fun a b h ↦ Subtype.ext (Subtype.ext h)⟩
      let toIdeal : (∀ p ∈ P0, ℕ) → (Ideal (𝓞 F))⁰ := fun e ↦
        ⟨∏ q ∈ P0.attach, (emb q).asIdeal ^ e q.1 q.2,
          mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦
            pow_ne_zero _ (emb q).ne_bot)⟩
      have hInj : Set.InjOn toIdeal
          (P0.pi fun _ ↦ Finset.range (K + 1) : Set (∀ p ∈ P0, ℕ)) := by
        intro e₁ _ e₂ _ heq
        have hIeq : (toIdeal e₁ : Ideal (𝓞 F)) = (toIdeal e₂ : Ideal (𝓞 F)) :=
          congrArg Subtype.val heq
        ext p hp
        have h1 := idealPrimeOrd_prod_pow emb P0.attach (fun q ↦ e₁ q.1 q.2) ⟨p, hp⟩
          (Finset.mem_attach P0 ⟨p, hp⟩)
        have h2 := idealPrimeOrd_prod_pow emb P0.attach (fun q ↦ e₂ q.1 q.2) ⟨p, hp⟩
          (Finset.mem_attach P0 ⟨p, hp⟩)
        have hord := congrArg (fun I : Ideal (𝓞 F) ↦ idealPrimeOrd I p.1) hIeq
        exact h1.symm.trans (hord.trans h2)
      have hterm_eq : ∀ e : ∀ p ∈ P0, ℕ,
          (∏ p ∈ P0.attach, localRSCauchyCoeff n (A p.1.1) (e p.1 p.2) * (r p.1) ^ (e p.1 p.2)) =
            (TauCeti.idealTerm F D.toIdealArithmeticFunction (σ : ℂ) (toIdeal e)).re := by
        intro e
        let I : (Ideal (𝓞 F))⁰ := toIdeal e
        have hI_prime : Ideal.IsPrimeTo (I : Ideal (𝓞 F))
            (S : Set (HeightOneSpectrum (𝓞 F))) := by
          rw [Ideal.isPrimeTo_iff]
          refine ⟨nonZeroDivisors.coe_ne_zero I, fun v hv hdvd ↦ ?_⟩
          obtain ⟨q, -, hqv⟩ := (v.isPrime.prod_le).mp (Ideal.dvd_iff_le.mp hdvd)
          by_cases he0 : e q.1 q.2 = 0
          · rw [he0, pow_zero, Ideal.one_eq_top] at hqv
            exact v.isPrime.ne_top (top_le_iff.mp hqv)
          · have hqv' := v.isPrime.le_of_pow_le hqv
            have heq_v : q.1.1 = v := HeightOneSpectrum.ext
              (q.1.1.isMaximal.eq_of_le v.isPrime.ne_top hqv')
            exact q.1.2 (heq_v ▸ hv)
        have hcoeff : unramifiedRSCoeff A (fun p j ↦ star (A p j)) I.1 =
            ((∏ q ∈ P0.attach, localRSCauchyCoeff n (A q.1.1) (e q.1 q.2) : ℝ) : ℂ) := by
          rw [unramifiedRSCoeff_of_ne_bot _ _ (nonZeroDivisors.coe_ne_zero I)]
          let T : Finset (HeightOneSpectrum (𝓞 F)) := P0.attach.image emb
          have hsub : idealPrimeSupport I.1 ⊆ T := by
            intro v hv
            have hIv : I.1 ≤ v.asIdeal :=
              (mem_idealPrimeSupport_iff_le (nonZeroDivisors.coe_ne_zero I) v).mp hv
            obtain ⟨q, hq, hqv⟩ := (v.isPrime.prod_le).mp hIv
            by_cases he0 : e q.1 q.2 = 0
            · rw [he0, pow_zero, Ideal.one_eq_top] at hqv
              exact absurd (top_le_iff.mp hqv) v.isPrime.ne_top
            · have heq_v : q.1.1 = v := HeightOneSpectrum.ext
                (q.1.1.isMaximal.eq_of_le v.isPrime.ne_top (v.isPrime.le_of_pow_le hqv))
              exact Finset.mem_image.mpr ⟨q, hq, heq_v⟩
          have hprod_sub : ∏ v ∈ idealPrimeSupport I.1,
              MvPolynomial.aeval (fun q : Fin n × Fin n ↦ A v q.1 * star (A v q.2))
                (MvPolynomial.hsymm (Fin n × Fin n) ℂ (idealPrimeOrd I.1 v)) =
              ∏ v ∈ T, MvPolynomial.aeval (fun q : Fin n × Fin n ↦ A v q.1 * star (A v q.2))
                (MvPolynomial.hsymm (Fin n × Fin n) ℂ (idealPrimeOrd I.1 v)) := by
            refine Finset.prod_subset hsub fun v _ hvnot ↦ ?_
            have h0 : idealPrimeOrd I.1 v = 0 := by
              by_contra hne
              exact hvnot ((mem_idealPrimeSupport_iff I.1 v).mpr hne)
            rw [h0, ← unramifiedRSCoeff_prime_pow A (fun p j ↦ star (A p j)) v 0,
              pow_zero, Ideal.one_eq_top, unramifiedRSCoeff_top]
          rw [hprod_sub, Finset.prod_image (fun a _ b _ hab ↦ emb.injective hab)]
          push_cast
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hord_q : idealPrimeOrd I.1 (emb q) = e q.1 q.2 :=
            idealPrimeOrd_prod_pow emb P0.attach (fun x ↦ e x.1 x.2) q hq
          rw [hord_q, coe_localRSCauchyCoeff_eq_aeval_hsymm]
          rfl
        have hnorm_eq : ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-σ)) =
            ∏ q ∈ P0.attach, (r q.1) ^ (e q.1 q.2) := by
          have habs : Ideal.absNorm (I : Ideal (𝓞 F)) =
              ∏ q ∈ P0.attach, Ideal.absNorm q.1.1.asIdeal ^ e q.1 q.2 := by
            dsimp [I, toIdeal]
            rw [map_prod Ideal.absNorm]
            exact Finset.prod_congr rfl fun q _ ↦ map_pow Ideal.absNorm q.1.1.asIdeal _
          rw [habs, Nat.cast_prod, finset_prod_rpow_nonneg _ _ (fun q _ ↦ by positivity)]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          have hq_nn : (0 : ℝ) ≤ (Ideal.absNorm q.1.1.asIdeal : ℝ) := Nat.cast_nonneg _
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_nn, mul_comm,
            Real.rpow_mul hq_nn, Real.rpow_natCast]
        have hI_pos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
            (nonZeroDivisors.coe_ne_zero I)))
        rw [TauCeti.idealTerm_def, unramifiedRankinEulerData_apply, ite_eq_left hI_prime,
          hcoeff, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hI_pos.le,
          ← Complex.ofReal_div, Complex.ofReal_re, div_eq_mul_inv,
          ← Real.rpow_neg hI_pos.le, hnorm_eq, ← Finset.prod_mul_distrib]
      calc ∑ e ∈ P0.pi fun _ ↦ Finset.range (K + 1),
              ∏ p ∈ P0.attach, localRSCauchyCoeff n (A p.1.1) (e p.1 p.2) * (r p.1) ^ (e p.1 p.2)
          = ∑ e ∈ P0.pi fun _ ↦ Finset.range (K + 1),
              (TauCeti.idealTerm F D.toIdealArithmeticFunction (σ : ℂ) (toIdeal e)).re :=
            Finset.sum_congr rfl fun e _ ↦ hterm_eq e
        _ = ∑ I ∈ (P0.pi fun _ ↦ Finset.range (K + 1)).image toIdeal,
              (TauCeti.idealTerm F D.toIdealArithmeticFunction (σ : ℂ) I).re := by
            rw [Finset.sum_image]
            intro e₁ he₁ e₂ he₂ heq
            exact hInj he₁ he₂ heq
        _ ≤ ∑' I, (TauCeti.idealTerm F D.toIdealArithmeticFunction (σ : ℂ) I).re :=
            hre_summ.sum_le_tsum _ (fun I _ ↦ hre_nn I)
        _ = Sval := hre_tsum
    have htend_fac : ∀ p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S},
        Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1),
          localRSCauchyCoeff n (A p.1) k * (r p) ^ k) atTop
          (𝓝 (localRSFactor (A p.1) ((r p : ℝ) : ℂ)).re) := by
      intro p
      have hhas := hasSum_localRSCauchyCoeff_mul_pow (A p.1) (hr_nn p) (hb p.1 p.2)
      have hhas_re : HasSum (fun k : ℕ ↦ localRSCauchyCoeff n (A p.1) k * (r p) ^ k)
          (localRSFactor (A p.1) ((r p : ℝ) : ℂ)).re := by
        refine (Complex.hasSum_re hhas).congr_fun fun k ↦ ?_
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact hhas_re.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have htend_prod : Tendsto (fun K : ℕ ↦ ∏ p ∈ P0, ∑ k ∈ Finset.range (K + 1),
        localRSCauchyCoeff n (A p.1) k * (r p) ^ k) atTop
        (𝓝 (∏ p ∈ P0, (localRSFactor (A p.1) ((r p : ℝ) : ℂ)).re)) :=
      tendsto_prod_of_tendsto P0 _ _ fun p _ ↦ htend_fac p
    exact le_of_tendsto htend_prod (Eventually.of_forall hK_bound)
  have hloc_log : ∀ p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S},
      Summable (fun m : ℕ+ ↦ globalSelfLogRealTerm F A S σ (p, m)) ∧
        1 ≤ (localRSFactor (A p.1)
          (((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ)).re ∧
        Real.log (localRSFactor (A p.1)
          (((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ)).re =
          ∑' m : ℕ+, globalSelfLogRealTerm F A S σ (p, m) := by
    intro p
    let r : ℝ := (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hrl := real_log_norm_localRSFactor (A p.1) hr_nn (hb p.1 p.2)
    have hnorm_re : ‖localRSFactor (A p.1) (r : ℂ)‖ = (localRSFactor (A p.1) (r : ℂ)).re := by
      have him := hrl.2.2.1
      have hre : 0 ≤ (localRSFactor (A p.1) (r : ℂ)).re := by linarith [hrl.1, hrl.2.1]
      have hcx : localRSFactor (A p.1) (r : ℂ) = ((localRSFactor (A p.1) (r : ℂ)).re : ℂ) :=
        Complex.ext rfl (by simpa using him)
      conv_lhs => rw [hcx]
      rw [Complex.norm_real, Real.norm_of_nonneg hre]
    have hsum_nat : Summable (fun m : ℕ ↦ ‖satakePowerSum (A p.1) m‖ ^ 2 / (m : ℝ) * r ^ m) := by
      have hbc : ∀ i j : Fin n, ‖A p.1 i * star (A p.1 j) * (r : ℂ)‖ < 1 := fun i j ↦ by
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn] using hb p.1 p.2 i j
      have hhas := hasSum_localRankinLogTerm (A p.1) (fun j ↦ star (A p.1 j)) hbc
      have hreal : HasSum (fun m : ℕ ↦
          ((‖satakePowerSum (A p.1) m‖ ^ 2 / (m : ℝ) * r ^ m : ℝ) : ℂ)) _ :=
        hhas.congr_fun fun m ↦ (localRankinLogTerm_self_star_ofReal (A p.1) m r).symm
      exact ((Complex.hasSum_re hreal).congr_fun fun m ↦ Complex.ofReal_re _).summable
    have hpnat_sum : Summable (fun m : ℕ+ ↦ globalSelfLogRealTerm F A S σ (p, m)) :=
      (hsum_nat.comp_injective PNat.coe_injective).congr fun m ↦
        (globalSelfLogRealTerm_def F A S σ (p, m)).symm
    have htsum_eq : (∑' m : ℕ+, ‖satakePowerSum (A p.1) m.1‖ ^ 2 / (m.1 : ℝ) * r ^ m.1) =
        ∑' m : ℕ+, globalSelfLogRealTerm F A S σ (p, m) :=
      tsum_congr fun m ↦ (globalSelfLogRealTerm_def F A S σ (p, m)).symm
    refine ⟨hpnat_sum, hrl.2.1, ?_⟩
    rw [← hnorm_re, hrl.2.2.2, htsum_eq]
  refine summable_of_sum_le (c := Real.log Sval)
    (fun pm ↦ globalSelfLogRealTerm_nonneg F A S σ pm) fun J ↦ ?_
  let P0 := J.image Prod.fst
  let M0 := J.image Prod.snd
  have hsub : J ⊆ P0 ×ˢ M0 := fun pm hpm ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpm, Finset.mem_image_of_mem _ hpm⟩
  calc ∑ pm ∈ J, globalSelfLogRealTerm F A S σ pm
      ≤ ∑ pm ∈ P0 ×ˢ M0, globalSelfLogRealTerm F A S σ pm :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun pm _ _ ↦
          globalSelfLogRealTerm_nonneg F A S σ pm
    _ = ∑ p ∈ P0, ∑ m ∈ M0, globalSelfLogRealTerm F A S σ (p, m) :=
        Finset.sum_product' P0 M0 (fun p m ↦ globalSelfLogRealTerm F A S σ (p, m))
    _ ≤ ∑ p ∈ P0, ∑' m : ℕ+, globalSelfLogRealTerm F A S σ (p, m) :=
        Finset.sum_le_sum fun p _ ↦ (hloc_log p).1.sum_le_tsum M0 fun m _ ↦
          globalSelfLogRealTerm_nonneg F A S σ (p, m)
    _ = ∑ p ∈ P0, Real.log (localRSFactor (A p.1)
          ((((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) : ℝ)) : ℂ)).re :=
        Finset.sum_congr rfl fun p _ ↦ (hloc_log p).2.2.symm
    _ = Real.log (∏ p ∈ P0, (localRSFactor (A p.1)
          ((((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) : ℝ)) : ℂ)).re) :=
        (Real.log_prod fun p _ ↦ by linarith [(hloc_log p).2.1]).symm
    _ ≤ Real.log Sval :=
        Real.log_le_log (Finset.prod_pos fun p _ ↦ by linarith [(hloc_log p).2.1]) (hprod_le P0)

end FactorizationAndLogConvergence

end JacquetShalika
