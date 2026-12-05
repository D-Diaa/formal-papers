/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.RankOneHecke

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Data
import TauCeti.NumberTheory.LSeries.Landau
import TauCeti.NumberTheory.LSeries.ThreeFourOne
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

/-!
# Standard Automorphic Euler Convergence, Jacquet–Shalika Bounds, and Edge Nonvanishing
-/

public noncomputable section

open AutomorphicForm

open Complex Filter IsDedekindDomain Matrix NumberField Polynomial TauCeti
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace MatrixGroups
open scoped NumberField nonZeroDivisors Topology

namespace PaperLib

open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.StandardEuler
variable {F : Type*} [Field F] [NumberField F]
private lemma norm_apply_of_mem_unitary {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : ContRepresentation ℂ G H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H)) (g : G) (x : H) : ‖π g x‖ = ‖x‖ :=
  (ContRepresentation.isUnitary_iff_norm_map π).mp
    ((ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit) g x

/-- Unitary spherical Hecke operator eigenvalue bound in terms of double-coset cardinality. -/
theorem norm_esymm_le_card_of_isUnitary_of_hasUnramifiedSatakeParameter {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H)) {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) {ϖ : (v.adicCompletion F)ˣ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (k : Fin n) : Finite
    (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ (k.1 + 1)) ∧
    (Ideal.absNorm v.asIdeal : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2) *
    ‖MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ)) (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))‖ ≤
    (Nat.card (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ (k.1 + 1)) : ℝ)
    := by
  obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff _ _ _).mp hα
  obtain ⟨hfin, hsum⟩ := heig ϖ hϖ k
  refine ⟨hfin, ?_⟩
  let ft := @Fintype.ofFinite _ hfin
  have hlhs : ‖(@Finset.univ _ ft).sum
    (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1))‖ ≤
    (Nat.card (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ (k.1 + 1)) : ℝ) *
    ‖x₀‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [show ∀ q, ‖sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1) q‖ =
      ‖x₀‖ from fun q ↦ by
        obtain ⟨u, rfl⟩ := Quotient.exists_rep q
        rw [sphericalCosetTerm_mk]
        exact norm_apply_of_mem_unitary hunit _ x₀]
    rw [Finset.sum_const, Finset.card_univ, @Nat.card_eq_fintype_card _ ft, nsmul_eq_mul]
  rw [hsum, norm_smul, norm_mul, Complex.norm_natCast_cpow_of_pos
    (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)), Complex.ofReal_re] at hlhs
  exact le_of_mul_le_mul_right hlhs (norm_pos_iff.mpr hx₀)

/-- Unitary Satake determinant modulus identity $\|\prod_j \alpha_j\| = 1$ for $n \ge 1$. -/
theorem norm_prod_satake_eq_one_of_isUnitary_of_hasUnramifiedSatakeParameter {n : ℕ} (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H)) {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) : ‖∏ j : Fin n, (α j : ℂ)‖ = 1 :=
  AdelicRankinSelberg.QuotientHaar.norm_prod_satake_eq_one_of_unitary hn hunit hα

/-- Unramified partial Rankin–Selberg ideal Dirichlet coefficients away from $S$. -/
def partialRankinSelbergLIdealCoeff {m m' : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin m → ℂˣ) (β : HeightOneSpectrum (𝓞 F) → Fin m' → ℂˣ) :
    IdealArithmeticFunction F :=
  fun I ↦ unramifiedRankinCoeff
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun i ↦ (α v i : ℂ)))
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j ↦ (β v j : ℂ))) (I : Ideal (𝓞 F))

/-- Unramified partial self-Rankin–Selberg ideal Dirichlet coefficients away from $S$. -/
def partialSelfRankinLIdealCoeff {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) : IdealArithmeticFunction F :=
  fun I ↦ unramifiedRankinCoeff
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j ↦ (α v j : ℂ)))
    (fun v j ↦ star ((@ite _ (v ∈ S) (Classical.propDecidable _) (0 : Fin n → ℂ)
      (fun i ↦ (α v i : ℂ))) j)) (I : Ideal (𝓞 F))

/-- Pointwise evaluation formula for `partialSelfRankinLIdealCoeff`. -/
theorem partialSelfRankinLIdealCoeff_apply {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (I : (Ideal (𝓞 F))⁰) :
    partialSelfRankinLIdealCoeff S α I =
      unramifiedRankinCoeff
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j ↦ (α v j : ℂ)))
        (fun v j ↦ star ((@ite _ (v ∈ S) (Classical.propDecidable _) (0 : Fin n → ℂ)
          (fun i ↦ (α v i : ℂ))) j)) (I : Ideal (𝓞 F)) := by
  rfl

private def conjUnits {n : ℕ} (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) : HeightOneSpectrum (𝓞 F)
    → Fin n → ℂˣ :=
  fun v j ↦ Units.mk0 (star (α v j : ℂ)) (star_ne_zero.mpr (Units.ne_zero (α v j)))

private lemma partialSelfRankin_eq_rankin_conjUnits {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) : partialSelfRankinLIdealCoeff S α =
    partialRankinSelbergLIdealCoeff S α (conjUnits α) := by
  classical
  ext I
  rw [partialSelfRankinLIdealCoeff, partialRankinSelbergLIdealCoeff,
    unramifiedRankinCoeff_of_ne_bot _ _ (nonZeroDivisors.coe_ne_zero I),
    unramifiedRankinCoeff_of_ne_bot _ _ (nonZeroDivisors.coe_ne_zero I)]
  exact Finset.prod_congr rfl fun p _ ↦
    if hp : p ∈ S then by simp [hp] else by simp [hp, conjUnits]

private lemma partialStandardLIdealCoeff_eq_rankin_one {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) :
    partialStandardLIdealCoeff S α =
      partialRankinSelbergLIdealCoeff S α (fun _ (_ : Fin 1) ↦ 1) := by
  classical
  ext I
  rw [partialStandardLIdealCoeff_apply, partialRankinSelbergLIdealCoeff,
    unramifiedRankinCoeff_of_ne_bot _ _ (nonZeroDivisors.coe_ne_zero I),
    unramifiedRankinCoeff_of_ne_bot _ _ (nonZeroDivisors.coe_ne_zero I)]
  exact Finset.prod_congr rfl fun p _ ↦ if hp : p ∈ S then by simp [hp] else by simp [hp]

/-- Coprime multiplicativity of `partialRankinSelbergLIdealCoeff`. -/
theorem partialRankinSelbergLIdealCoeff_isMultiplicative {m m' : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin m → ℂˣ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m' → ℂˣ) :
    (partialRankinSelbergLIdealCoeff S α β).IsMultiplicative := by
  refine ⟨by simp [partialRankinSelbergLIdealCoeff, Ideal.one_eq_top],
    fun {I J} hIJ ↦ unramifiedRankinCoeff_mul_of_isCoprime _ _ ?_⟩
  by_contra hne
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
  exact h𝔪_max.ne_top (Ideal.isUnit_iff.mp
    (hIJ (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))
      (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))))

/-- Coprime multiplicativity of `AutomorphicForm.partialStandardLIdealCoeff`. -/
theorem partialStandardLIdealCoeff_isMultiplicative {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) : (partialStandardLIdealCoeff S α).IsMultiplicative
    :=
  partialStandardLIdealCoeff_eq_rankin_one S α ▸
    partialRankinSelbergLIdealCoeff_isMultiplicative S α _

/-- Coprime multiplicativity of `partialSelfRankinLIdealCoeff`. -/
theorem partialSelfRankinLIdealCoeff_isMultiplicative {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) :
    (partialSelfRankinLIdealCoeff S α).IsMultiplicative :=
  partialSelfRankin_eq_rankin_conjUnits S α ▸
    partialRankinSelbergLIdealCoeff_isMultiplicative S α _

private lemma prod_rpow_nonneg {ι : Type*} (T : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ T, 0 ≤ f i)
    (θ : ℝ) : (∏ i ∈ T, f i) ^ θ = ∏ i ∈ T, f i ^ θ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a R haR ih =>
      rw [Finset.prod_insert haR, Finset.prod_insert haR,
        Real.mul_rpow (hf a (Finset.mem_insert_self a R))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma aeval_hsymm_fin_one_prod (c : ℂ) (k : ℕ) : MvPolynomial.aeval
    (fun _ : Fin 1 × Fin 1 ↦ c) (MvPolynomial.hsymm (Fin 1 × Fin 1) ℂ k) = c ^ k := by
  have h := congrArg (PowerSeries.coeff k)
    (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (fun _ : Fin 1 × Fin 1 ↦ c))
  rwa [PowerSeries.coeff_mk, Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_one,
    PowerSeries.coeff_mk] at h

private def divPowIdeal : ℕ → IdealArithmeticFunction F
  | 0 => IdealArithmeticFunction.delta
  | m + 1 => (divPowIdeal m).convolution 1

private lemma divPowIdeal_isMultiplicative : ∀ m : ℕ, (divPowIdeal (F := F) m).IsMultiplicative
  | 0 => IdealArithmeticFunction.isMultiplicative_delta
  | m + 1 =>
      (divPowIdeal_isMultiplicative m).convolution IdealArithmeticFunction.isMultiplicative_one

private lemma divPowIdeal_nonneg : ∀ (m : ℕ) (I : (Ideal (𝓞 F))⁰), 0 ≤ divPowIdeal m I
  | 0, I => by
      rcases eq_or_ne I 1 with rfl | hI
      · simp [divPowIdeal]
      · simp [divPowIdeal, IdealArithmeticFunction.delta_of_ne_one hI]
  | m + 1, I => by
      rw [divPowIdeal, IdealArithmeticFunction.convolution_apply]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (divPowIdeal_nonneg m q.1) (by simp)

private lemma summable_idealTerm_divPowIdeal {s : ℂ} (hs : 1 < s.re) :
    ∀ m : ℕ, Summable (idealTerm F (divPowIdeal m) s)
  | 0 => summable_of_ne_finset_zero (s := {1}) fun I hI ↦ by
      rw [Finset.mem_singleton] at hI
      rw [divPowIdeal, idealTerm_def, IdealArithmeticFunction.delta_of_ne_one hI, zero_div]
  | m + 1 => summable_idealTerm_convolution (summable_idealTerm_divPowIdeal hs m)
      ((summable_idealTerm_one_iff (K := F)).mpr hs)

private lemma card_piAntidiag_le_divPowIdeal (v : HeightOneSpectrum (𝓞 F)) :
    ∀ (m k : ℕ), ((Finset.piAntidiag (Finset.univ : Finset (Fin m)) k).card : ℝ) ≤
      (divPowIdeal m (v.primeIdealPow k)).re
  | 0, k => by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [divPowIdeal, v.primeIdealPow_zero, IdealArithmeticFunction.delta_one, Complex.one_re]
        exact_mod_cast (Finset.card_le_one.mpr fun a _ b _ ↦ funext fun i ↦ Fin.elim0 i)
      · rw [show Finset.piAntidiag (Finset.univ : Finset (Fin 0)) k = ∅ by
          ext γ
          simp [hk.symm], Finset.card_empty, Nat.cast_zero]
        exact (Complex.le_def.mp (divPowIdeal_nonneg 0 (v.primeIdealPow k))).1
  | m + 1, k => by
      have hcard_le : (Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) k).card ≤ ∑ e ∈
        Finset.antidiagonal k, (Finset.piAntidiag (Finset.univ : Finset (Fin m)) e.1).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn
          (fun γ ↦ ⟨(∑ i : Fin m, γ i.castSucc, γ (Fin.last m)), fun i ↦ γ i.castSucc⟩)
          (fun γ hγ ↦ ?_) fun γ₁ _ γ₂ _ heq ↦ ?_
        · have hsum := (Finset.mem_piAntidiag.mp hγ).1
          rw [Fin.sum_univ_castSucc] at hsum
          exact Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hsum,
            Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩⟩
        · have h12 := Sigma.mk.inj_iff.mp heq
          exact funext fun j ↦
            Fin.lastCases (Prod.mk.inj h12.1).2 (fun i ↦ congrFun (eq_of_heq h12.2) i) j
      refine (Nat.cast_le.mpr hcard_le).trans ?_
      rw [Nat.cast_sum, divPowIdeal, IdealArithmeticFunction.convolution_primeIdealPow,
        Complex.re_sum]
      exact Finset.sum_le_sum fun e _ ↦ by
        simpa using card_piAntidiag_le_divPowIdeal v m e.1

/-- Absolute ideal-series convergence of `partialRankinSelbergLIdealCoeff` on $\{1 + \theta_1 +
\theta_2 < \mathrm{Re}(s)\}$ under local $\theta$-bounds outside $S$. -/
theorem summable_idealTerm_partialRankinSelbergLIdealCoeff_of_norm_le_rpow {m m' : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin m → ℂˣ}
    {β : HeightOneSpectrum (𝓞 F) → Fin m' → ℂˣ} {θ₁ θ₂ : ℝ}
    (hα : ∀ v ∉ S, ∀ i : Fin m, ‖(α v i : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ₁)
    (hβ : ∀ v ∉ S, ∀ j : Fin m', ‖(β v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ₂) {s : ℂ}
    (hs : 1 + θ₁ + θ₂ < s.re) : Summable (idealTerm F (partialRankinSelbergLIdealCoeff S α β) s) :=
    by
  set θ : ℝ := θ₁ + θ₂
  have hs' : 1 < ((s.re - θ : ℝ) : ℂ).re := by
    simpa only [Complex.ofReal_re] using (by linarith : 1 < s.re - θ)
  refine Summable.of_norm_bounded ((summable_idealTerm_divPowIdeal hs' (m * m')).norm) fun I ↦ ?_
  have hI : (I : Ideal (𝓞 F)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  have hNpos : 0 < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  rw [norm_idealTerm, norm_idealTerm, Complex.ofReal_re, Real.rpow_sub hNpos, div_div_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le s.re)
  have hfact := (prod_primeIdealSupport_pow_primeIdealOrd hI).symm
  have hnorm_div : ‖divPowIdeal (m * m') I‖ = ∏ p ∈ primeIdealSupport (I : Ideal (𝓞 F)),
    (divPowIdeal (m * m') (p.primeIdealPow (primeIdealOrd (I : Ideal (𝓞 F)) p))).re := by
    rw [(divPowIdeal_isMultiplicative (m * m')).map_prod_pow _ _ I hfact, norm_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [show (⟨p.asIdeal ^ primeIdealOrd (I : Ideal (𝓞 F)) p,
        mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ p.ne_bot)⟩ : (Ideal (𝓞 F))⁰) =
        p.primeIdealPow (primeIdealOrd (I : Ideal (𝓞 F)) p) from
      Subtype.ext (p.coe_primeIdealPow _).symm]
    have hnn := Complex.le_def.mp
      (divPowIdeal_nonneg (m * m') (p.primeIdealPow (primeIdealOrd (I : Ideal (𝓞 F)) p)))
    rw [show divPowIdeal (m * m') (p.primeIdealPow (primeIdealOrd (I : Ideal (𝓞 F)) p)) =
        ((divPowIdeal (m * m') (p.primeIdealPow (primeIdealOrd (I : Ideal (𝓞 F)) p))).re : ℂ) from
      Complex.ext rfl (by simpa using hnn.2.symm), Complex.norm_of_nonneg hnn.1, Complex.ofReal_re]
  have hnorm_fact : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ θ = ∏ p ∈ primeIdealSupport
    (I : Ideal (𝓞 F)), ((Ideal.absNorm p.asIdeal : ℝ) ^ θ) ^ primeIdealOrd (I : Ideal (𝓞 F)) p :=
    by
    conv_lhs => rw [hfact]
    rw [map_prod, Nat.cast_prod, prod_rpow_nonneg _ _ (fun _ _ ↦ Nat.cast_nonneg _) θ]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
  rw [partialRankinSelbergLIdealCoeff, unramifiedRankinCoeff_of_ne_bot _ _ hI, norm_prod,
    hnorm_div, hnorm_fact, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ ?_
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (g := fun _ ↦ ((Ideal.absNorm p.asIdeal : ℝ) ^ θ) ^ primeIdealOrd (I : Ideal (𝓞 F)) p)
      fun γ hγ ↦ ?_)).trans ?_
  · rw [map_prod, norm_prod, ← (Finset.mem_piAntidiag.mp hγ).1, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ ?_
    rw [map_pow, MvPolynomial.aeval_X, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    by_cases hpS : p ∈ S
    · simp [hpS, Real.rpow_nonneg (Nat.cast_nonneg _) θ]
    · simp only [hpS, ↓reduceIte, norm_mul, θ]
      rw [Real.rpow_add (Nat.cast_pos.mpr
        (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm p)))]
      exact mul_le_mul (hα p hpS q.1) (hβ p hpS q.2) (norm_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) θ) _)
    rw [Finset.card_nbij' (fun γ r ↦ γ (finProdFinEquiv.symm r)) (fun δ q ↦ δ (finProdFinEquiv q))
      (fun γ hγ ↦ Finset.mem_piAntidiag.mpr
        ⟨(Equiv.sum_comp finProdFinEquiv.symm γ).trans (Finset.mem_piAntidiag.mp hγ).1,
          fun _ _ ↦ Finset.mem_univ _⟩)
      (fun δ hδ ↦ Finset.mem_piAntidiag.mpr
        ⟨(Equiv.sum_comp finProdFinEquiv δ).trans (Finset.mem_piAntidiag.mp hδ).1,
          fun _ _ ↦ Finset.mem_univ _⟩)
      (fun γ _ ↦ funext fun q ↦ congrArg γ (finProdFinEquiv.symm_apply_apply q))
      (fun δ _ ↦ funext fun r ↦ congrArg δ (finProdFinEquiv.apply_symm_apply r))]
    exact card_piAntidiag_le_divPowIdeal p (m * m') _

/-- Absolute ideal-series convergence of `partialStandardLIdealCoeff` on $\{1 + \theta <
\mathrm{Re}(s)\}$. -/
theorem summable_idealTerm_partialStandardLIdealCoeff_of_norm_le_rpow {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ} {θ : ℝ}
    (hα : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ) {s : ℂ}
    (hs : 1 + θ < s.re) : Summable (idealTerm F (partialStandardLIdealCoeff S α) s) := by
  rw [partialStandardLIdealCoeff_eq_rankin_one]
  exact summable_idealTerm_partialRankinSelbergLIdealCoeff_of_norm_le_rpow hα
    (θ₂ := 0) (fun _ _ _ ↦ by simp) (by linarith)

/-- Holomorphy of the partial standard automorphic $L$-series on $\{1 + \theta < \mathrm{Re}(s)\}$.
-/
theorem analyticOnNhd_LSeries_partialStandardLIdealCoeff_of_norm_le_rpow {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ} {θ : ℝ}
    (hα : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ) : AnalyticOnNhd
    ℂ (LSeries (normCoeff F (partialStandardLIdealCoeff S α))) {s : ℂ | 1 + θ < s.re} := by
  refine (LSeries_analyticOnNhd _).mono fun s (hs : 1 + θ < s.re) ↦ ?_
  refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1 + θ) fun y hy ↦
    LSeriesSummable_normCoeff F
      (summable_idealTerm_partialStandardLIdealCoeff_of_norm_le_rpow hα
        (by simpa using hy))).trans_lt ?_
  exact_mod_cast hs

private lemma aeval_zero_hsymm_of_ne_zero (ι : Type*) [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : k ≠ 0) : MvPolynomial.aeval (fun _ : ι ↦ (0 : ℂ)) (MvPolynomial.hsymm ι ℂ k) = 0 := by
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  obtain ⟨q₀, _, hq₀⟩ : ∃ q₀ ∈ (Finset.univ : Finset ι), γ q₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk ((Finset.mem_piAntidiag.mp hγ).1.symm.trans (Finset.sum_eq_zero hall))
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [zero_pow hq₀])

private lemma mk_geom_mul_one_sub (a : ℂ) : PowerSeries.mk (fun k ↦ a ^ k) *
    (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext k
  rcases k with _ | k
  · simp
  · rw [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), pow_succ, sub_self]

private lemma coe_prod_polynomial {ι : Type*} (T : Finset ι) (f : ι → Polynomial ℂ) :
    ((∏ i ∈ T, f i : Polynomial ℂ) : PowerSeries ℂ) = ∏ i ∈ T, (f i : PowerSeries ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a R haR ih =>
      rw [Finset.prod_insert haR, Finset.prod_insert haR, Polynomial.coe_mul, ih]

private lemma tsum_hsymm_mul_prod_one_sub_eq_one {m m' : ℕ} (u : Fin m → ℂ) (w : Fin m' → ℂ) {z : ℂ}
    (hsum : Summable fun k : ℕ ↦ MvPolynomial.aeval (fun q : Fin m × Fin m' ↦ u q.1 * w q.2)
      (MvPolynomial.hsymm (Fin m × Fin m') ℂ k) * z ^ k) :
    (∑' k : ℕ, MvPolynomial.aeval (fun q : Fin m × Fin m' ↦ u q.1 * w q.2)
      (MvPolynomial.hsymm (Fin m × Fin m') ℂ k) * z ^ k) *
      (∏ i : Fin m, ∏ j : Fin m', (1 - u i * w j * z)) = 1 := by
  let c : ℕ → ℂ := fun k ↦ MvPolynomial.aeval (fun q : Fin m × Fin m' ↦ u q.1 * w q.2)
    (MvPolynomial.hsymm (Fin m × Fin m') ℂ k)
  let P : Polynomial ℂ := ∏ i : Fin m, ∏ j : Fin m', (1 - Polynomial.C (u i * w j) * Polynomial.X)
  have hcd : PowerSeries.mk c * (P : PowerSeries ℂ) = 1 := by
    have hc := TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ)
      (fun q : Fin m × Fin m' ↦ u q.1 * w q.2)
    rw [Fintype.prod_prod_type] at hc
    rw [hc, show (P : PowerSeries ℂ) =
        ∏ i : Fin m, ∏ j : Fin m', (1 - PowerSeries.C (u i * w j) * PowerSeries.X) by
      dsimp only [P]
      rw [coe_prod_polynomial]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [coe_prod_polynomial]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_X], ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ mk_geom_mul_one_sub (u i * w j)
  have hd_zero : ∀ k ∉ Finset.range (P.natDegree + 1), P.coeff k * z ^ k = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_mul]
  rw [← show (∑' k : ℕ, P.coeff k * z ^ k) = ∏ i : Fin m, ∏ j : Fin m', (1 - u i * w j * z) by
      rw [tsum_eq_sum hd_zero, ← Polynomial.eval_eq_sum_range]
      dsimp only [P]
      rw [Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun _ _ ↦ by simp,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum.norm
      (summable_of_ne_finset_zero hd_zero).norm]
  change (∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
    (c kl.1 * z ^ kl.1) * (P.coeff kl.2 * z ^ kl.2)) = 1
  rw [show (∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
        (c kl.1 * z ^ kl.1) * (P.coeff kl.2 * z ^ kl.2)) =
      ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.mk c * (P : PowerSeries ℂ)) * z ^ n from
    tsum_congr fun n ↦ by
      rw [PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, ← Finset.mem_antidiagonal.mp hkl, pow_add]
      ring, hcd, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [PowerSeries.coeff_one, ite_eq_right hk, zero_mul]

/-- Closed-form Euler factor and nonvanishing for `partialRankinSelbergLIdealCoeff` at every point
of absolute ideal-series convergence. -/
theorem eulerFactor_partialRankinSelbergLIdealCoeff_eq {m m' : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin m → ℂˣ}
    {β : HeightOneSpectrum (𝓞 F) → Fin m' → ℂˣ} {s : ℂ}
    (hs : Summable (idealTerm F (partialRankinSelbergLIdealCoeff S α β) s))
    (v : HeightOneSpectrum (𝓞 F)) :
    (EulerProductData.mk (partialRankinSelbergLIdealCoeff S α β)
        (partialRankinSelbergLIdealCoeff_isMultiplicative S α β)).eulerFactor v s =
      @ite _ (v ∈ S) (Classical.propDecidable _) (1 : ℂ)
        (∏ i : Fin m, ∏ j : Fin m',
          (1 - (α v i : ℂ) * (β v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ ∧
    (EulerProductData.mk (partialRankinSelbergLIdealCoeff S α β)
        (partialRankinSelbergLIdealCoeff_isMultiplicative S α β)).eulerFactor v s ≠ 0 := by
  let D : EulerProductData F := ⟨partialRankinSelbergLIdealCoeff S α β,
    partialRankinSelbergLIdealCoeff_isMultiplicative S α β⟩
  by_cases hv : v ∈ S
  · have heq1 : D.eulerFactor v s = 1 := by
      rw [D.eulerFactor_eq_tsum v, tsum_eq_single 0]
      · rw [v.primeIdealPow_zero, idealTerm_def]
        simp [D, partialRankinSelbergLIdealCoeff, Ideal.one_eq_top]
      · intro k hk
        rw [idealTerm_def, show D.toIdealArithmeticFunction (v.primeIdealPow k) = 0 from ?_,
          zero_div]
        change partialRankinSelbergLIdealCoeff S α β (v.primeIdealPow k) = 0
        rw [partialRankinSelbergLIdealCoeff, v.coe_primeIdealPow, unramifiedRankinCoeff_prime_pow]
        simp only [hv, ↓reduceIte, Pi.zero_apply, zero_mul]
        exact aeval_zero_hsymm_of_ne_zero (Fin m × Fin m') hk
    rw [ite_eq_left hv]
    exact ⟨heq1, heq1.symm ▸ one_ne_zero⟩
  · rw [ite_eq_right hv]
    have hterm : ∀ k : ℕ, idealTerm F (partialRankinSelbergLIdealCoeff S α β) s (v.primeIdealPow k)
      = MvPolynomial.aeval (fun q : Fin m × Fin m' ↦ (α v q.1 : ℂ) * (β v q.2 : ℂ))
      (MvPolynomial.hsymm (Fin m × Fin m') ℂ k) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k := fun
      k ↦ by
      rw [IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
        partialRankinSelbergLIdealCoeff, v.coe_primeIdealPow, unramifiedRankinCoeff_prime_pow]
      simp [hv]
    have hmul1 := tsum_hsymm_mul_prod_one_sub_eq_one (fun i ↦ (α v i : ℂ)) (fun j ↦ (β v j : ℂ))
      ((hs.comp_injective v.primeIdealPow_injective).congr hterm)
    rw [← (D.eulerFactor_eq_tsum v s).trans (tsum_congr hterm)] at hmul1
    exact ⟨eq_inv_of_mul_eq_one_left hmul1, left_ne_zero_of_mul_eq_one hmul1⟩

private lemma hasProd_partialRankinSelberg {m m' : ℕ} {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α : HeightOneSpectrum (𝓞 F) → Fin m → ℂˣ} {β : HeightOneSpectrum (𝓞 F) → Fin m' → ℂˣ} {s : ℂ}
    (hs : Summable (idealTerm F (partialRankinSelbergLIdealCoeff S α β) s)) : HasProd
      (fun v : HeightOneSpectrum (𝓞 F) ↦ @ite _ (v ∈ S) (Classical.propDecidable _) (1 : ℂ)
        (∏ i : Fin m, ∏ j : Fin m',
          (1 - (α v i : ℂ) * (β v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (LSeries (normCoeff F (partialRankinSelbergLIdealCoeff S α β)) s) ∧
    LSeries (normCoeff F (partialRankinSelbergLIdealCoeff S α β)) s ≠ 0 := by
  let D : EulerProductData F := ⟨partialRankinSelbergLIdealCoeff S α β,
    partialRankinSelbergLIdealCoeff_isMultiplicative S α β⟩
  exact ⟨(D.hasProd_eulerFactor hs).congr_fun fun v ↦
      (eulerFactor_partialRankinSelbergLIdealCoeff_eq hs v).1.symm,
    D.LSeries_ne_zero_of_forall_eulerFactor_ne_zero hs fun v ↦
      (eulerFactor_partialRankinSelbergLIdealCoeff_eq hs v).2⟩

private lemma hasProd_and_ne_zero_partialStandardL_of_summable {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ} {s : ℂ}
    (hs : Summable (idealTerm F (partialStandardLIdealCoeff S α) s)) : HasProd
      (fun v : HeightOneSpectrum (𝓞 F) ↦ @ite _ (v ∈ S) (Classical.propDecidable _) (1 : ℂ)
        (∏ j : Fin n, (1 - (α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s) ∧
    LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s ≠ 0 := by
  classical
  rw [partialStandardLIdealCoeff_eq_rankin_one S α] at hs ⊢
  obtain ⟨hp, hne⟩ := hasProd_partialRankinSelberg hs
  exact ⟨hp.congr_fun fun v ↦ if hv : v ∈ S then by simp [hv] else by simp [hv], hne⟩

/-- Analytic Euler product `HasProd` and nonvanishing for `partialStandardLIdealCoeff` on $\{1 +
\theta < \mathrm{Re}(s)\}$. -/
theorem hasProd_and_ne_zero_partialStandardLIdealCoeff_of_norm_le_rpow {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ} {θ : ℝ}
    (hα : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ) {s : ℂ}
    (hs : 1 + θ < s.re) : HasProd
      (fun v : HeightOneSpectrum (𝓞 F) ↦ @ite _ (v ∈ S) (Classical.propDecidable _) (1 : ℂ)
        (∏ j : Fin n, (1 - (α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s) ∧
    LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s ≠ 0 :=
  hasProd_and_ne_zero_partialStandardL_of_summable
    (summable_idealTerm_partialStandardLIdealCoeff_of_norm_le_rpow hα hs)

/-- Unit-bound standard $L$-series convergence, Euler product, and nonvanishing on $\{1 <
\mathrm{Re}(s)\}$ whenever $\|\alpha_{v, j}\| \le 1$ outside $S$. -/
theorem LSeries_partialStandardLIdealCoeff_ne_zero_of_norm_le_one {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ}
    (hα : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm F (partialStandardLIdealCoeff S α) s) ∧ HasProd
      (fun v : HeightOneSpectrum (𝓞 F) ↦ @ite _ (v ∈ S) (Classical.propDecidable _) (1 : ℂ)
        (∏ j : Fin n, (1 - (α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s) ∧
    LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s ≠ 0 := by
  have hα0 : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (0 : ℝ) :=
    fun v hv j ↦ by simpa only [Real.rpow_zero] using hα v hv j
  have hs0 : 1 + (0 : ℝ) < s.re := by linarith
  exact ⟨summable_idealTerm_partialStandardLIdealCoeff_of_norm_le_rpow hα0 hs0,
    hasProd_and_ne_zero_partialStandardLIdealCoeff_of_norm_le_rpow hα0 hs0⟩

/-- Every ideal Dirichlet coefficient of `partialSelfRankinLIdealCoeff` is nonnegative. -/
theorem partialSelfRankinLIdealCoeff_nonneg {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (I : (Ideal (𝓞 F))⁰) : 0 ≤
    partialSelfRankinLIdealCoeff S α I :=
  Complex.le_def.mpr ⟨by simpa [partialSelfRankinLIdealCoeff] using
      unramifiedRankinCoeff_self_star_nonneg _ (I : Ideal (𝓞 F)),
    by simpa [partialSelfRankinLIdealCoeff] using
      (unramifiedRankinCoeff_self_star_im _ (I : Ideal (𝓞 F))).symm⟩

private lemma norm_sq_unramifiedRankinCoeff_le {m m' : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin m → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m' → ℂ) (I : Ideal (𝓞 F)) : ‖unramifiedRankinCoeff A B I‖ ^
    2 ≤ (unramifiedRankinCoeff A (fun p i ↦ star (A p i)) I).re *
    (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re := by
  rw [unramifiedRankinCoeff_eq_sum_schur, unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq,
    unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul])) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Schur Cauchy–Schwarz bound $\|\lambda_\pi^S(I)\|^2 \le \mathrm{Re}\,\lambda_{\pi \times
\tilde\pi}^S(I)$. -/
theorem norm_sq_partialStandardLIdealCoeff_le_selfRankin_re {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (I : (Ideal (𝓞 F))⁰) : ‖partialStandardLIdealCoeff S α I‖ ^ 2 ≤
    (partialSelfRankinLIdealCoeff S α I).re := by
  rw [partialStandardLIdealCoeff_apply, partialSelfRankinLIdealCoeff]
  have hcs := norm_sq_unramifiedRankinCoeff_le
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j ↦ (α v j : ℂ)))
    (fun _ (_ : Fin 1) ↦ (1 : ℂ)) (I : Ideal (𝓞 F))
  rwa [show unramifiedRankinCoeff (fun _ (_ : Fin 1) ↦ (1 : ℂ))
      (fun _ (_ : Fin 1) ↦ star (1 : ℂ)) (I : Ideal (𝓞 F)) = 1 by
    rw [unramifiedRankinCoeff_of_ne_bot _ _ (nonZeroDivisors.coe_ne_zero I)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [show (fun _ : Fin 1 × Fin 1 ↦ (1 : ℂ) * star (1 : ℂ)) = fun _ ↦ (1 : ℂ) from
      funext fun _ ↦ by simp, aeval_hsymm_fin_one_prod, one_pow], Complex.one_re, mul_one] at hcs

private lemma norm_sq_lt_inv_of_summable_selfRankin_pow {n : ℕ} (u : Fin n → ℂˣ) {R : ℝ}
    (hR : 0 < R) (hsum : Summable fun k : ℕ ↦
      ‖MvPolynomial.aeval (fun q : Fin n × Fin n ↦ (u q.1 : ℂ) * star (u q.2 : ℂ))
        (MvPolynomial.hsymm (Fin n × Fin n) ℂ k)‖ * R ^ k) (j : Fin n) : ‖(u j : ℂ)‖ ^ 2 < R⁻¹ := by
  by_contra hnot
  have hr_pos : 0 < ‖(u j : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (Units.ne_zero (u j)))
  set z : ℂ := (((‖(u j : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ)
  have hz_norm : ‖z‖ ≤ R := by
    rw [Complex.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact (inv_le_comm₀ hr_pos hR).mpr (not_lt.mp hnot)
  have hprod1 := tsum_hsymm_mul_prod_one_sub_eq_one (fun i ↦ (u i : ℂ)) (fun i ↦ star (u i : ℂ))
    (Summable.of_norm_bounded hsum fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_norm k) (norm_nonneg _))
  have hfac0 : ∏ i : Fin n, ∏ j' : Fin n, (1 - (u i : ℂ) * star (u j' : ℂ) * z) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [show (u j : ℂ) * star (u j : ℂ) * z = 1 by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        dsimp only [z]
        exact_mod_cast mul_inv_cancel₀ hr_pos.ne', sub_self]))
  rw [hfac0, mul_zero] at hprod1
  exact zero_ne_one hprod1

private lemma abscissaOfAbsConv_le_of_analyticOnNhd_gt {f : IdealArithmeticFunction F}
    (hf_nn : ∀ I, 0 ≤ f I) {σ₀ σ₁ : ℝ} (hconv : Summable (idealTerm F f σ₀)) {G : ℂ → ℂ}
    (hG_an : AnalyticOnNhd ℂ G {s : ℂ | σ₁ < s.re})
    (hG_eq : ∀ s : ℂ, max σ₁ σ₀ < s.re → G s = LSeries (normCoeff F f) s) :
    LSeries.abscissaOfAbsConv (normCoeff F f) ≤ σ₁ ∧ ∀ s : ℂ, σ₁ < s.re → Summable
    (idealTerm F f s) ∧ G s = LSeries (normCoeff F f) s := by
  set a : ℕ → ℂ := ⇑(normCoeff F f)
  have ha_nn : (0 : ℕ → ℂ) ≤ a := fun m ↦ by
    change 0 ≤ normCoeff F f m
    rw [normCoeff_eq_sum_normFiber]
    exact Finset.sum_nonneg fun I _ ↦ hf_nn I
  have habs_le_σ₀ : LSeries.abscissaOfAbsConv a ≤ σ₀ := by
    simpa only [Complex.ofReal_re] using (LSeriesSummable_normCoeff F hconv).abscissaOfAbsConv_le
  have hF_eq : ∀ s : ℂ, σ₁ < s.re → LSeries.abscissaOfAbsConv a < s.re → G s = LSeries a s := by
    intro s hs habs
    let U : Set ℂ := {z : ℂ | σ₁ < z.re ∧ LSeries.abscissaOfAbsConv a < z.re}
    have hU_conn : IsPreconnected U :=
      Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ hsum ↦ by
        have hmin : min z₁.re z₂.re ≤ (t₁ • z₁ + t₂ • z₂).re := by
          rw [show (t₁ • z₁ + t₂ • z₂).re = t₁ * z₁.re + t₂ * z₂.re by simp [Complex.real_smul]]
          calc min z₁.re z₂.re = (t₁ + t₂) * min z₁.re z₂.re := by rw [hsum, one_mul]
            _ ≤ t₁ * z₁.re + t₂ * z₂.re := by
                nlinarith [min_le_left z₁.re z₂.re, min_le_right z₁.re z₂.re]
        refine ⟨(lt_min hz₁.1 hz₂.1).trans_le hmin, ?_⟩
        change LSeries.abscissaOfAbsConv a < ((t₁ • z₁ + t₂ • z₂).re : EReal)
        by_cases hle : z₁.re ≤ z₂.re
        · exact hz₁.2.trans_le (EReal.coe_le_coe_iff.mpr ((min_eq_left hle) ▸ hmin))
        · exact hz₂.2.trans_le (EReal.coe_le_coe_iff.mpr ((min_eq_right (le_of_not_ge hle)) ▸ hmin))
    set z₀ : ℂ := ((max σ₁ σ₀ + 1 : ℝ) : ℂ)
    have hz₀_gt : max σ₁ σ₀ < z₀.re := by simp [z₀]
    exact (hG_an.mono fun _ (hz : _ ∈ U) ↦ hz.1).eqOn_of_preconnected_of_eventuallyEq
      ((LSeries_analyticOnNhd a).mono fun _ (hz : _ ∈ U) ↦ hz.2) hU_conn
      ⟨(le_max_left σ₁ σ₀).trans_lt hz₀_gt,
        habs_le_σ₀.trans_lt (EReal.coe_lt_coe_iff.mpr ((le_max_right σ₁ σ₀).trans_lt hz₀_gt))⟩
      (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀_gt)
        fun z hz ↦ hG_eq z hz) ⟨hs, habs⟩
  have habs1 : LSeries.abscissaOfAbsConv a ≤ σ₁ :=
    TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn ha_nn
      (habs_le_σ₀.trans_lt (EReal.coe_lt_top σ₀)).ne hG_an.differentiableOn hF_eq
  refine ⟨habs1, fun s hs ↦ ?_⟩
  have habs_s : LSeries.abscissaOfAbsConv a < s.re := habs1.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  exact ⟨summable_idealTerm_of_nonneg F f hf_nn (LSeriesSummable_of_abscissaOfAbsConv_lt_re habs_s),
    hF_eq s hs habs_s⟩

/-- Landau abscissa bound for `partialSelfRankinLIdealCoeff` on $\{1 < \mathrm{Re}(s)\}$. -/
theorem abscissaOfAbsConv_partialSelfRankinL_le_one {n : ℕ} {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ} {σ₀ : ℝ}
    (hconv : Summable (idealTerm F (partialSelfRankinLIdealCoeff S α) σ₀)) {G_RS : ℂ → ℂ}
    (hRS_an : AnalyticOnNhd ℂ G_RS {s : ℂ | 1 < s.re})
    (hRS_eq : ∀ s : ℂ, max 1 σ₀ < s.re →
      G_RS s = (s - 1) * LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s) :
    LSeries.abscissaOfAbsConv (normCoeff F (partialSelfRankinLIdealCoeff S α)) ≤ 1 ∧ ∀ s : ℂ, 1 <
      s.re → Summable (idealTerm F (partialSelfRankinLIdealCoeff S α) s) ∧ G_RS s = (s - 1) *
      LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s := by
  have h := abscissaOfAbsConv_le_of_analyticOnNhd_gt (partialSelfRankinLIdealCoeff_nonneg S α) hconv
    (G := fun s ↦ G_RS s / (s - 1))
    (fun s hs ↦ (hRS_an s hs).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr fun h1 ↦ by simp [h1] at hs))
    (fun s hs ↦ by
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
        have hgt := (le_max_left 1 σ₀).trans_lt hs
        simp [h1] at hgt
      rw [hRS_eq s hs, mul_div_cancel_left₀ _ hs1])
  refine ⟨h.1, fun s hs ↦ ⟨(h.2 s hs).1, ?_⟩⟩
  exact (div_eq_iff (sub_ne_zero.mpr fun h1 ↦ by simp [h1] at hs)).mp (h.2 s hs).2 ▸
    mul_comm _ (s - 1)

/-- Weak Jacquet–Shalika local bound $\|\alpha_{v, j}\| \le N(v)^{1/2}$ from `abscissaOfAbsConv ≤
1`. -/
theorem norm_satake_le_absNorm_rpow_half_of_selfRankin_abscissa_le_one {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ}
    (habs : LSeries.abscissaOfAbsConv (normCoeff F (partialSelfRankinLIdealCoeff S α)) ≤ 1)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (j : Fin n) : ‖(α v j : ℂ)‖ ≤
    (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
  have hN1 : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  set q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
  have hq1 : 1 < q := Nat.one_lt_cast.mpr hN1
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hsq_le : ‖(α v j : ℂ)‖ ^ 2 ≤ q := by
    have hforall : ∀ σ : ℝ, 1 < σ → ‖(α v j : ℂ)‖ ^ 2 < q ^ σ := fun σ hσ ↦ by
      have hsum_id := summable_idealTerm_of_nonneg F _ (partialSelfRankinLIdealCoeff_nonneg S α)
        (LSeriesSummable_of_abscissaOfAbsConv_lt_re (s := (σ : ℂ))
          (by simpa only [Complex.ofReal_re] using habs.trans_lt (EReal.coe_lt_coe_iff.mpr hσ)))
      have hlt := norm_sq_lt_inv_of_summable_selfRankin_pow (α v)
        (Real.rpow_pos_of_pos hq_pos (-σ))
        (((hsum_id.comp_injective v.primeIdealPow_injective).norm).congr fun k ↦ by
          rw [Function.comp_apply, IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
            norm_mul, norm_pow, partialSelfRankinLIdealCoeff, v.coe_primeIdealPow,
            unramifiedRankinCoeff_prime_pow]
          simp only [hv, ↓reduceIte]
          congr 2
          rw [Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hN1)]
          simp [q]) j
      rwa [Real.rpow_neg hq_pos.le, inv_inv] at hlt
    by_contra hnot
    have hgt : q < ‖(α v j : ℂ)‖ ^ 2 := not_le.mp hnot
    have hlogq : 0 < Real.log q := Real.log_pos hq1
    set σ : ℝ := Real.log (‖(α v j : ℂ)‖ ^ 2) / Real.log q
    have hqσ : q ^ σ = ‖(α v j : ℂ)‖ ^ 2 := by
      rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlogq.ne', Real.exp_log (hq_pos.trans hgt)]
    exact lt_irrefl _ (hqσ ▸ hforall σ ((one_lt_div hlogq).mpr (Real.log_lt_log hq_pos hgt)))
  simpa only [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using
    Real.rpow_le_rpow (sq_nonneg _) hsq_le (by positivity : (0 : ℝ) ≤ 1 / 2)

/-- Rankin–Selberg positivity convergence, Euler product, and nonvanishing of
`partialStandardLIdealCoeff` on $\{1 < \mathrm{Re}(s)\}$ without assuming Ramanujan. -/
theorem summable_and_ne_zero_partialStandardL_of_selfRankin_abscissa_le_one {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ}
    (habs : LSeries.abscissaOfAbsConv (normCoeff F (partialSelfRankinLIdealCoeff S α)) ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : Summable (idealTerm F (partialStandardLIdealCoeff S α) s) ∧ HasProd
      (fun v : HeightOneSpectrum (𝓞 F) ↦ @ite _ (v ∈ S) (Classical.propDecidable _) (1 : ℂ)
        (∏ j : Fin n, (1 - (α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s) ∧
    LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s ≠ 0 := by
  have hsum_RS := summable_idealTerm_of_nonneg F _ (partialSelfRankinLIdealCoeff_nonneg S α)
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs.trans_lt (EReal.coe_lt_coe_iff.mpr hs)))
  have hsum_std : Summable (idealTerm F (partialStandardLIdealCoeff S α) s) := by
    refine Summable.of_norm_bounded
      (((summable_idealTerm_one_iff (K := F)).mpr hs).norm.add hsum_RS.norm) fun I ↦ ?_
    rw [norm_idealTerm, norm_idealTerm, norm_idealTerm, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) s.re)
    rw [show ‖(1 : IdealArithmeticFunction F) I‖ = 1 by simp]
    nlinarith [norm_sq_partialStandardLIdealCoeff_le_selfRankin_re S α I,
      Complex.re_le_norm (partialSelfRankinLIdealCoeff S α I),
      sq_nonneg (‖partialStandardLIdealCoeff S α I‖ - 1),
      norm_nonneg (partialStandardLIdealCoeff S α I)]
  exact ⟨hsum_std, hasProd_and_ne_zero_partialStandardL_of_summable hsum_std⟩

private def rectDiagram (N c : ℕ) : YoungDiagram where
  cells := Finset.range N ×ˢ Finset.range c
  isLowerSet := fun _ _ hab ha ↦ by
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha ⊢
    exact ⟨lt_of_le_of_lt hab.1 ha.1, lt_of_le_of_lt hab.2 ha.2⟩

private lemma schurEval_rectDiagram (N c : ℕ) (u : Fin N → ℂ) : (rectDiagram N c).card = N * c ∧
    schurEval N u (rectDiagram N c) = (∏ i : Fin N, u i) ^ c := by
  refine ⟨by rw [YoungDiagram.card, rectDiagram, Finset.card_product, Finset.card_range,
    Finset.card_range], ?_⟩
  have hbot : (⊥ : YoungDiagram).colLen 0 ≤ N := by
    by_contra hlt
    exact Finset.notMem_empty _
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.zero_lt_of_lt (not_le.mp hlt)))
  have hrect : (rectDiagram N c).colLen 0 ≤ N := by
    by_contra hlt
    have hm := YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt)
    change (N, 0) ∈ Finset.range N ×ˢ Finset.range c at hm
    simp at hm
  have hrow : ∀ j < N, (rectDiagram N c).rowLen j = (⊥ : YoungDiagram).rowLen j + c := fun j hj ↦
    by
    rw [show (⊥ : YoungDiagram).rowLen j = 0 by
      by_contra hne
      exact Finset.notMem_empty _ (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)),
      zero_add]
    refine le_antisymm ?_ ?_
    · by_contra hlt
      have hm := YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hlt)
      change (j, c) ∈ Finset.range N ×ˢ Finset.range c at hm
      simp at hm
    · rcases eq_or_ne c 0 with rfl | hc
      · exact Nat.zero_le _
      · have hm : (j, c - 1) ∈ rectDiagram N c := by
          change (j, c - 1) ∈ Finset.range N ×ˢ Finset.range c
          simp [hj, Nat.sub_lt (Nat.pos_of_ne_zero hc) zero_lt_one]
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hm
        omega
  rw [schurEval_def, TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add ℂ hbot hrect hrow,
    map_mul, map_pow, map_prod, ← schurEval_def, schurEval_bot, mul_one]
  exact congrArg (· ^ c) (Finset.prod_congr rfl fun i _ ↦ MvPolynomial.aeval_X u i)

private lemma primeIdealOrd_pow_nz (I : (Ideal (𝓞 F))⁰) :
    ∀ (m : ℕ) (p : HeightOneSpectrum (𝓞 F)),
      primeIdealOrd ((I ^ m : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) p =
        m * primeIdealOrd (I : Ideal (𝓞 F)) p
  | 0, _ => by simp [Ideal.one_eq_top]
  | m + 1, p => by
      rw [pow_succ, Submonoid.coe_mul,
        primeIdealOrd_mul (nonZeroDivisors.coe_ne_zero (I ^ m)) (nonZeroDivisors.coe_ne_zero I),
        primeIdealOrd_pow_nz I m p]
      ring

private lemma pow_injective_nz {m : ℕ} (hm : 1 ≤ m) : Function.Injective
    (fun I : (Ideal (𝓞 F))⁰ ↦ I ^ m) := fun I J h ↦
  Subtype.ext (eq_of_primeIdealOrd_eq (nonZeroDivisors.coe_ne_zero I)
    (nonZeroDivisors.coe_ne_zero J) fun p ↦ by
      have hp := congrArg (fun K : (Ideal (𝓞 F))⁰ ↦ primeIdealOrd (K : Ideal (𝓞 F)) p) h
      rw [primeIdealOrd_pow_nz, primeIdealOrd_pow_nz] at hp
      exact Nat.eq_of_mul_eq_mul_left (by omega) hp)

private lemma not_summable_idealTerm_ofBadPrimes_one (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ¬ Summable (idealTerm F (MultiplicativeIdealWeight.ofBadPrimes (T : Set (HeightOneSpectrum
      (𝓞 F))) T.finite_toSet).toIdealArithmeticFunction (1 : ℂ)) := by
  intro hsum
  set f_T := (MultiplicativeIdealWeight.ofBadPrimes (T : Set (HeightOneSpectrum (𝓞 F)))
    T.finite_toSet).toIdealArithmeticFunction
  set M : ℝ := ∑' I, ‖idealTerm F f_T (1 : ℂ) I‖
  have hmaj : Tendsto (fun σ : ℝ ↦ (σ - 1) * M) (𝓝[>] 1) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_id.sub continuous_const).mul continuous_const).tendsto' 1 0 (by simp))
  have hnorm_tend : Tendsto (fun σ : ℝ ↦ ‖((σ : ℂ) - 1) * LSeries (normCoeff F f_T) (σ : ℂ)‖)
    (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hle_re : (1 : ℂ).re ≤ (σ : ℂ).re := by simpa using hσ.le
    have hsum_σ := summable_idealTerm_of_re_le_re F hle_re hsum
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hσ.le), LSeries_normCoeff F hsum_σ]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum_σ.norm).trans
      (Summable.tsum_le_tsum (norm_idealTerm_le_of_re_le_re F f_T hle_re) hsum_σ.norm hsum.norm))
      (sub_nonneg.mpr hσ.le)
  have hneBot : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact TauCeti.dedekindZeta_residue_mul_prod_one_sub_absNorm_cpow_neg_one_ne_zero T
    (tendsto_nhds_unique (TauCeti.tendsto_sub_one_mul_LSeries_ofBadPrimes T)
      (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend))

private lemma not_analyticOnNhd_re_pos_of_unitDet_selfRankin {m : ℕ} (hm : 1 ≤ m)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (A : HeightOneSpectrum (𝓞 F) → Fin m → ℂ)
    (hdet : ∀ v ∉ T, ‖∏ i : Fin m, A v i‖ = 1) {σ₀ : ℝ}
    (hconv : Summable (idealTerm F
      (fun I ↦ unramifiedRankinCoeff A (fun v i ↦ star (A v i)) (I : Ideal (𝓞 F))) σ₀))
    {F_ext : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F_ext {s : ℂ | 0 < s.re})
    (hF_eq : ∀ s : ℂ, max 0 σ₀ < s.re → F_ext s = LSeries (normCoeff F
      (fun I ↦ unramifiedRankinCoeff A (fun v i ↦ star (A v i)) (I : Ideal (𝓞 F)))) s) : False := by
  let f_A : IdealArithmeticFunction F :=
    fun I ↦ unramifiedRankinCoeff A (fun v i ↦ star (A v i)) (I : Ideal (𝓞 F))
  have hf_nn : ∀ I, 0 ≤ f_A I := fun I ↦ Complex.le_def.mpr
    ⟨by simpa [f_A] using unramifiedRankinCoeff_self_star_nonneg A (I : Ideal (𝓞 F)),
     by simpa [f_A] using (unramifiedRankinCoeff_self_star_im A (I : Ideal (𝓞 F))).symm⟩
  obtain ⟨_, hgt0⟩ := abscissaOfAbsConv_le_of_analyticOnNhd_gt hf_nn hconv hF_an hF_eq
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_f := (hgt0 (((m : ℝ)⁻¹ : ℝ) : ℂ)
    (by simpa only [Complex.ofReal_re] using inv_pos.mpr hm_pos)).1
  refine not_summable_idealTerm_ofBadPrimes_one T
    (Summable.of_norm_bounded ((hsum_f.comp_injective (pow_injective_nz hm)).norm) fun I ↦ ?_)
  rw [Function.comp_apply, norm_idealTerm, norm_idealTerm,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.ofBadPrimes_apply]
  by_cases hIT : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (T : Set _)
  · rw [ite_eq_left hIT, norm_one, Complex.one_re, Real.rpow_one, Complex.ofReal_re,
      SubmonoidClass.coe_pow, map_pow, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    refine div_le_div_of_nonneg_right (le_trans ?_ (Complex.re_le_norm _)) (Nat.cast_nonneg _)
    let μ : HeightOneSpectrum (𝓞 F) → YoungDiagram :=
      fun p ↦ rectDiagram m (primeIdealOrd (I : Ideal (𝓞 F)) p)
    have hμ_mem : μ ∈ idealPartitionTuples ((I ^ m : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) := by
      rw [mem_idealPartitionTuples_iff (nonZeroDivisors.coe_ne_zero _)]
      intro p
      rw [(schurEval_rectDiagram m _ (A p)).1, primeIdealOrd_pow_nz]
    have hprod_norm : ‖satakeSchurProd ((I ^ m : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) A μ‖ = 1 := by
      rw [satakeSchurProd_def, norm_prod]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hp_ord := (mem_primeIdealSupport_iff _ p).mp hp
      rw [primeIdealOrd_pow_nz] at hp_ord
      have hdvd := Ideal.dvd_iff_le.mpr
        ((mem_primeIdealSupport_iff_le (nonZeroDivisors.coe_ne_zero I) p).mp
          ((mem_primeIdealSupport_iff _ p).mpr (right_ne_zero_of_mul hp_ord)))
      rw [(schurEval_rectDiagram m _ (A p)).2, norm_pow,
        hdet p (fun hmem ↦ (Ideal.isPrimeTo_iff.mp hIT).2 p hmem hdvd), one_pow]
    change 1 ≤ (unramifiedRankinCoeff A (fun v i ↦ star (A v i))
      ((I ^ m : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F))).re
    rw [unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq]
    simpa only [hprod_norm, one_pow] using Finset.single_le_sum
      (f := fun ν ↦ ‖satakeSchurProd ((I ^ m : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) A ν‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hμ_mem
  · rw [ite_eq_right hIT, norm_zero, zero_div]
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Nonvanishing of the self-Rankin–Selberg residue at $s = 1$ under unit determinant modulus. -/
theorem selfRankin_residue_ne_zero {n : ℕ} (hn : 1 ≤ n) {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ} (hdet : ∀ v ∉ S, ‖∏ j : Fin n, (α v j : ℂ)‖ = 1)
    {σ₀ : ℝ} (hconv : Summable (idealTerm F (partialSelfRankinLIdealCoeff S α) σ₀)) {G_RS : ℂ → ℂ}
    (hRS_an : AnalyticOnNhd ℂ G_RS {s : ℂ | 0 < s.re})
    (hRS_eq : ∀ s : ℂ, max 1 σ₀ < s.re →
      G_RS s = (s - 1) * LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s) :
    G_RS 1 ≠ 0 := fun hG1 ↦
  not_analyticOnNhd_re_pos_of_unitDet_selfRankin hn S
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j ↦ (α v j : ℂ)))
    (fun v hv ↦ by simp [hv, hdet v hv])
    (summable_idealTerm_of_re_le_re F (s := σ₀) (s' := ((max 1 σ₀ : ℝ) : ℂ)) (by simp) hconv)
    (hRS_an.dslope 1) fun s hs ↦ by
      rw [max_eq_right (zero_le_one.trans (le_max_left 1 σ₀))] at hs
      have hs1 : s ≠ 1 := fun h ↦ by
        have hgt := (le_max_left 1 σ₀).trans_lt hs
        simp [h] at hgt
      change dslope G_RS 1 s = LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s
      rw [dslope_of_ne G_RS hs1, slope_def_field, hG1, sub_zero, hRS_eq s hs,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)]

private lemma analyticAt_one_sub_mul_cpow (c q : ℂ) (hq : q ≠ 0) (z : ℂ) : AnalyticAt ℂ
    (fun s ↦ 1 - c * q ^ (-s)) z :=
  analyticAt_const.sub (analyticAt_const.mul
    (Differentiable.analyticAt (fun _ ↦ differentiableAt_id.neg.const_cpow (Or.inl hq)) z))

/-- Strict Jacquet–Shalika local Satake bound $\|\alpha_{v, j}\| < N(v)^{1/2}$ from meromorphic
self-Rankin–Selberg continuation with at most a simple pole at $s = 1$. -/
theorem norm_satake_lt_absNorm_rpow_half_of_selfRankin_atMostSimplePole {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ}
    (hdet : ∀ w ∉ S, ‖∏ j : Fin n, (α w j : ℂ)‖ = 1) {σ₀ : ℝ}
    (hconv : Summable (idealTerm F (partialSelfRankinLIdealCoeff S α) σ₀)) {G_RS : ℂ → ℂ}
    (hRS_an : AnalyticOnNhd ℂ G_RS {s : ℂ | 0 < s.re})
    (hRS_eq : ∀ s : ℂ, max 1 σ₀ < s.re →
      G_RS s = (s - 1) * LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (j : Fin n) : ‖(α v j : ℂ)‖ <
    (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨habs1, hRS_gt1⟩ := abscissaOfAbsConv_partialSelfRankinL_le_one hconv
    (hRS_an.mono fun z (hz : 1 < z.re) ↦ zero_lt_one.trans hz) hRS_eq
  refine lt_of_le_of_ne (norm_satake_le_absNorm_rpow_half_of_selfRankin_abscissa_le_one habs1 hv j)
    fun heq ↦ ?_
  classical
  set q_nat : ℕ := Ideal.absNorm v.asIdeal
  have hq_pos : 0 < (q_nat : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have hq_ne0 : (q_nat : ℂ) ≠ 0 := v.natCast_absNorm_ne_zero
  have hjj_eq : (α v j : ℂ) * star (α v j : ℂ) = (q_nat : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast show ‖(α v j : ℂ)‖ ^ 2 = (q_nat : ℝ) by
      rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      norm_num
  have hsum_ins : ∀ {s : ℂ}, 2 < s.re → Summable
    (idealTerm F (partialSelfRankinLIdealCoeff (insert v S) α) s) := fun hs ↦ by
    rw [partialSelfRankin_eq_rankin_conjUnits]
    exact summable_idealTerm_partialRankinSelbergLIdealCoeff_of_norm_le_rpow
      (fun w hw i ↦ norm_satake_le_absNorm_rpow_half_of_selfRankin_abscissa_le_one habs1
        (fun h ↦ hw (Finset.mem_insert_of_mem h)) i)
      (fun w hw i ↦ by
        rw [show (conjUnits α w i : ℂ) = star (α w i : ℂ) from rfl, norm_star]
        exact norm_satake_le_absNorm_rpow_half_of_selfRankin_abscissa_le_one habs1
          (fun h ↦ hw (Finset.mem_insert_of_mem h)) i)
      (by linarith)
  let h₀ : ℂ → ℂ := fun s ↦ 1 - (q_nat : ℂ) * (q_nat : ℂ) ^ (-s)
  let H_rest : ℂ → ℂ := fun s ↦ ∏ r ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (j, j),
    (1 - (α v r.1 : ℂ) * star (α v r.2 : ℂ) * (q_nat : ℂ) ^ (-s))
  have hh₀_an : AnalyticOnNhd ℂ h₀ Set.univ := fun w _ ↦
    analyticAt_one_sub_mul_cpow _ _ hq_ne0 w
  have hh₀_one : h₀ 1 = 0 := by
    dsimp only [h₀]
    rw [Complex.cpow_neg, Complex.cpow_one, mul_inv_cancel₀ hq_ne0, sub_self]
  exact not_analyticOnNhd_re_pos_of_unitDet_selfRankin hn (insert v S)
    (fun w ↦ @ite _ (w ∈ insert v S) (Classical.propDecidable _) 0 (fun i ↦ (α w i : ℂ)))
    (fun w hw ↦ by simp [hw, hdet w (fun h ↦ hw (Finset.mem_insert_of_mem h))])
    (hsum_ins (s := ((max 3 σ₀ : ℝ) : ℂ)) (by
      simpa only [Complex.ofReal_re] using lt_of_lt_of_le (by norm_num) (le_max_left 3 σ₀)))
    (F_ext := fun s ↦ G_RS s * dslope h₀ 1 s * H_rest s)
    (fun z hz ↦ ((hRS_an z hz).mul ((hh₀_an.dslope 1) z (Set.mem_univ z))).mul
      (Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_one_sub_mul_cpow _ _ hq_ne0 z))
    fun s hs_max ↦ by
      rw [max_eq_right (by linarith [le_max_left (3 : ℝ) σ₀] : 0 ≤ max 3 σ₀)] at hs_max
      have hs2 : 2 < s.re := (lt_of_lt_of_le (by norm_num) (le_max_left 3 σ₀)).trans hs_max
      have hs1 : 1 < s.re := by linarith
      have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
      have hs_RS : Summable (idealTerm F
          (partialRankinSelbergLIdealCoeff S α (conjUnits α)) s) :=
        partialSelfRankin_eq_rankin_conjUnits S α ▸ (hRS_gt1 s hs1).1
      obtain ⟨hp_S, -⟩ := hasProd_partialRankinSelberg hs_RS
      obtain ⟨hp_ins, -⟩ := hasProd_partialRankinSelberg
        (partialSelfRankin_eq_rankin_conjUnits (insert v S) α ▸ hsum_ins hs2)
      have hprod_split :
        (∏ i : Fin n, ∏ j' : Fin n, (1 - (α v i : ℂ) * (conjUnits α v j' : ℂ) * (q_nat : ℂ) ^ (-s)))
        = h₀ s * H_rest s := by
        rw [← Fintype.prod_prod_type (f := fun r : Fin n × Fin n ↦
          1 - (α v r.1 : ℂ) * (conjUnits α v r.2 : ℂ) * (q_nat : ℂ) ^ (-s)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (j, j))]
        congr 1
        dsimp only [h₀, conjUnits, Units.val_mk0]
        rw [hjj_eq]
      have hinv_ne : h₀ s * H_rest s ≠ 0 := fun h0 ↦ by
        obtain ⟨hef_eq, hef_ne⟩ := eulerFactor_partialRankinSelbergLIdealCoeff_eq hs_RS v
        rw [ite_eq_right hv, show Ideal.absNorm v.asIdeal = q_nat from rfl, hprod_split, h0,
          (inv_zero : (0 : ℂ)⁻¹ = 0)] at hef_eq
        exact hef_ne hef_eq
      have hmul_eq : LSeries (normCoeff F
            (partialRankinSelbergLIdealCoeff (insert v S) α (conjUnits α))) s *
          (h₀ s * H_rest s)⁻¹ =
          LSeries (normCoeff F (partialRankinSelbergLIdealCoeff S α (conjUnits α))) s :=
        (hp_ins.mul (hasProd_ite_eq v (h₀ s * H_rest s)⁻¹)).unique (hp_S.congr_fun fun w ↦ by
          by_cases hwv : w = v
          · subst hwv
            simp [hv, show Ideal.absNorm w.asIdeal = q_nat from rfl, hprod_split]
          · exact if hwS : w ∈ S then by simp [hwv, hwS] else by simp [hwv, hwS])
      change G_RS s * dslope h₀ 1 s * H_rest s =
        LSeries (normCoeff F (partialSelfRankinLIdealCoeff (insert v S) α)) s
      rw [partialSelfRankin_eq_rankin_conjUnits (insert v S) α,
        show LSeries (normCoeff F
          (partialRankinSelbergLIdealCoeff (insert v S) α (conjUnits α))) s =
          LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s * (h₀ s * H_rest s) by
          rw [partialSelfRankin_eq_rankin_conjUnits S α, ← hmul_eq, mul_assoc,
            inv_mul_cancel₀ hinv_ne, mul_one],
        hRS_eq s (max_lt hs1 ((le_max_right 3 σ₀).trans_lt hs_max)),
        dslope_of_ne h₀ hs_ne1, slope_def_field, hh₀_one, sub_zero]
      field_simp [sub_ne_zero.mpr hs_ne1]

/-- Unitary representation specialization of $\|\alpha_{v, j}\| < N(v)^{1/2}$. -/
theorem norm_satake_lt_absNorm_rpow_half_of_isUnitary {n : ℕ} (hn : 1 ≤ n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H)) {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ}
    (hα : ∀ w ∉ S, HasUnramifiedSatakeParameter π w (α w)) {σ₀ : ℝ}
    (hconv : Summable (idealTerm F (partialSelfRankinLIdealCoeff S α) σ₀)) {G_RS : ℂ → ℂ}
    (hRS_an : AnalyticOnNhd ℂ G_RS {s : ℂ | 0 < s.re})
    (hRS_eq : ∀ s : ℂ, max 1 σ₀ < s.re →
      G_RS s = (s - 1) * LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (j : Fin n) : ‖(α v j : ℂ)‖ <
    (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
  norm_satake_lt_absNorm_rpow_half_of_selfRankin_atMostSimplePole hn
    (fun w hw ↦ norm_prod_satake_eq_one_of_isUnitary_of_hasUnramifiedSatakeParameter hn hunit
      (hα w hw))
    hconv hRS_an hRS_eq hv j

private def localLogEuler {m m' : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin m → ℂˣ) (β : HeightOneSpectrum (𝓞 F) → Fin m' → ℂˣ) (s : ℂ)
    (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  (Complex.log ((EulerProductData.mk (partialRankinSelbergLIdealCoeff S α β)
    (partialRankinSelbergLIdealCoeff_isMultiplicative S α β)).eulerFactor v s)).re

private lemma norm_LSeries_eq_exp_tsum_localLogEuler {m m' : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin m → ℂˣ}
    {β : HeightOneSpectrum (𝓞 F) → Fin m' → ℂˣ} {s : ℂ}
    (hs : Summable (idealTerm F (partialRankinSelbergLIdealCoeff S α β) s)) : Summable
    (localLogEuler S α β s) ∧ ‖LSeries (normCoeff F (partialRankinSelbergLIdealCoeff S α β)) s‖ =
    Real.exp (∑' v, localLogEuler S α β s v) := by
  let D : EulerProductData F := ⟨partialRankinSelbergLIdealCoeff S α β,
    partialRankinSelbergLIdealCoeff_isMultiplicative S α β⟩
  have hre := Complex.hasSum_re (D.summable_log_eulerFactor hs).hasSum
  refine ⟨hre.summable, ?_⟩
  rw [← D.exp_tsum_log_eulerFactor_eq_LSeries hs
    (fun v ↦ (eulerFactor_partialRankinSelbergLIdealCoeff_eq hs v).2),
    Complex.norm_exp, ← hre.tsum_eq]
  rfl

private lemma localLogEuler_of_mem {m m' : ℕ} {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α : HeightOneSpectrum (𝓞 F) → Fin m → ℂˣ} {β : HeightOneSpectrum (𝓞 F) → Fin m' → ℂˣ} {s : ℂ}
    (hs : Summable (idealTerm F (partialRankinSelbergLIdealCoeff S α β) s))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) : localLogEuler S α β s v = 0 := by
  rw [localLogEuler, (eulerFactor_partialRankinSelbergLIdealCoeff_eq hs v).1, ite_eq_left hv,
    Complex.log_one, Complex.zero_re]

private lemma ofBadPrimes_eq_partialRankinSelberg_one (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (MultiplicativeIdealWeight.ofBadPrimes (S : Set (HeightOneSpectrum (𝓞 F)))
      S.finite_toSet).toIdealArithmeticFunction =
    partialRankinSelbergLIdealCoeff S (fun _ (_ : Fin 1) ↦ 1) (fun _ (_ : Fin 1) ↦ 1) := by
  ext I
  rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.ofBadPrimes_apply, partialRankinSelbergLIdealCoeff,
    unramifiedRankinCoeff_of_ne_bot _ _ (nonZeroDivisors.coe_ne_zero I)]
  by_cases hIS : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set _)
  · rw [ite_eq_left hIS]
    refine (Finset.prod_eq_one fun p hp ↦ ?_).symm
    have hpS : p ∉ S := fun hmem ↦ (Ideal.isPrimeTo_iff.mp hIS).2 p hmem
      (Ideal.dvd_iff_le.mpr
        ((mem_primeIdealSupport_iff_le (nonZeroDivisors.coe_ne_zero I) p).mp hp))
    simp only [hpS, ↓reduceIte, Units.val_one, mul_one]
    exact (aeval_hsymm_fin_one_prod 1 _).trans (one_pow _)
  · rw [ite_eq_right hIS]
    obtain ⟨p, hpS, hdvd⟩ : ∃ p ∈ S, p.asIdeal ∣ (I : Ideal (𝓞 F)) := by
      by_contra hnone
      push Not at hnone
      exact hIS (Ideal.isPrimeTo_iff.mpr ⟨nonZeroDivisors.coe_ne_zero I, hnone⟩)
    have hp_supp := (mem_primeIdealSupport_iff_le (nonZeroDivisors.coe_ne_zero I) p).mpr
      (Ideal.le_of_dvd hdvd)
    symm
    refine Finset.prod_eq_zero hp_supp ?_
    simp only [hpS, ↓reduceIte, Pi.zero_apply, zero_mul]
    exact aeval_zero_hsymm_of_ne_zero (Fin 1 × Fin 1)
      ((mem_primeIdealSupport_iff _ p).mp hp_supp)

private lemma local_threeFourOne_prod_nonneg {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 ≤ (3 * n : ℕ) *
      (Complex.log ((1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹)).re + (4 : ℕ) *
      (Complex.log ((∏ j : Fin n,
        (1 - u j * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((σ : ℂ) + Complex.I * t))))⁻¹)).re +
      (Complex.log ((∏ j : Fin n, (1 - u j ^ 2 *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * t))))⁻¹)).re := by
  have hN1 : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := v.natCast_absNorm_ne_zero
  set a : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hN1) (neg_lt_zero.mpr hσ)
  have ha_eq : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)) = (a : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
  let z : Fin n → ℂ := fun j ↦ u j * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * t))
  have hz : ∀ j, ‖z j‖ ≤ 1 := fun j ↦ by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hN1)]
    simpa using hu j
  have hlog_p : ∀ w : Fin n → ℂ, (∀ j, ‖w j‖ ≤ 1) →
    (Complex.log ((∏ j : Fin n, (1 - (a : ℂ) * w j))⁻¹)).re = ∑ j : Fin n,
    (-Complex.log (1 - a * w j)).re := fun w hw ↦ by
    have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖1 - (a : ℂ) * w j‖ ≠ 0 := fun j _ ↦ by
      have hlt : ‖(a : ℂ) * w j‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg ha0]
        exact (mul_le_of_le_one_right ha0 (hw j)).trans_lt ha1
      have htri := norm_sub_norm_le (1 : ℂ) (a * w j)
      rw [norm_one] at htri
      linarith
    simp_rw [Complex.log_re, norm_inv, Real.log_inv, norm_prod]
    rw [Real.log_prod hne, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.neg_re, Complex.log_re]
  have he1 : ∀ j, u j * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((σ : ℂ) + Complex.I * t)) = a * z j :=
    fun j ↦ by
    dsimp only [z]
    rw [neg_add, Complex.cpow_add _ _ hq0, ha_eq]
    ring
  have he2 : ∀ j, u j ^ 2 * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * t)) = a *
    z j ^ 2 := fun j ↦ by
    dsimp only [z]
    rw [show -((σ : ℂ) + 2 * Complex.I * t) = -(σ : ℂ) + (-(Complex.I * t) + -(Complex.I * t)) by
      ring, Complex.cpow_add _ _ hq0, Complex.cpow_add _ _ hq0, ha_eq]
    ring
  have hlog0 : ((3 * n : ℕ) : ℝ) *
    (Complex.log ((1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹)).re = ∑ _ : Fin n, 3 *
    (-Complex.log (1 - a)).re := by
    rw [ha_eq, Complex.log_re, norm_inv, Real.log_inv, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Complex.neg_re, Complex.log_re]
    push_cast
    ring
  simp_rw [he1, he2]
  rw [hlog0, hlog_p z hz, hlog_p (fun j ↦ z j ^ 2) (fun j ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz j)),
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  simpa only [Nat.cast_ofNat] using
    TauCeti.LSeries.threeFourOne_re_neg_log_one_sub_nonneg ha0 ha1 (hz j)

/-- Classical Hadamard–de la Vallée Poussin $3$–$4$–$1$ inequality for
`AutomorphicForm.partialStandardLIdealCoeff` under unit local Satake bounds $\|\alpha_{v, j}\| \le
1$. -/
theorem one_le_norm_partialStandardL_threeFourOne_of_norm_le_one {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ}
    (hα : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (normCoeff F (MultiplicativeIdealWeight.ofBadPrimes (S : Set _)
          S.finite_toSet).toIdealArithmeticFunction) σ ^ (3 * n) *
        LSeries (normCoeff F (partialStandardLIdealCoeff S α)) (σ + Complex.I * t) ^ 4 *
        LSeries (normCoeff F (partialStandardLIdealCoeff S (fun v j ↦ α v j ^ 2)))
          (σ + 2 * Complex.I * t)‖ := by
  have hs_ζ : Summable (idealTerm F
      (partialRankinSelbergLIdealCoeff S (fun _ (_ : Fin 1) ↦ 1) (fun _ (_ : Fin 1) ↦ 1)) σ) :=
    summable_idealTerm_partialRankinSelbergLIdealCoeff_of_norm_le_rpow
      (θ₁ := 0) (θ₂ := 0) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (by simpa using hσ)
  have hs_1 : Summable (idealTerm F
      (partialRankinSelbergLIdealCoeff S α (fun _ (_ : Fin 1) ↦ 1)) (σ + Complex.I * t)) :=
    partialStandardLIdealCoeff_eq_rankin_one S α ▸
      (LSeries_partialStandardLIdealCoeff_ne_zero_of_norm_le_one hα (by simpa using hσ)).1
  have hs_2 : Summable (idealTerm F
      (partialRankinSelbergLIdealCoeff S (fun v j ↦ α v j ^ 2) (fun _ (_ : Fin 1) ↦ 1))
      (σ + 2 * Complex.I * t)) :=
    partialStandardLIdealCoeff_eq_rankin_one S (fun v j ↦ α v j ^ 2) ▸
      (LSeries_partialStandardLIdealCoeff_ne_zero_of_norm_le_one
        (fun v hv j ↦ by
          rw [Units.val_pow_eq_pow_val, norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (hα v hv j)) (by simpa using hσ)).1
  rw [ofBadPrimes_eq_partialRankinSelberg_one S, partialStandardLIdealCoeff_eq_rankin_one S α,
    partialStandardLIdealCoeff_eq_rankin_one S (fun v j ↦ α v j ^ 2), norm_mul, norm_mul, norm_pow,
    norm_pow, (norm_LSeries_eq_exp_tsum_localLogEuler hs_ζ).2,
    (norm_LSeries_eq_exp_tsum_localLogEuler hs_1).2,
    (norm_LSeries_eq_exp_tsum_localLogEuler hs_2).2, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
  have hl_ζ := (norm_LSeries_eq_exp_tsum_localLogEuler hs_ζ).1.mul_left ((3 * n : ℕ) : ℝ)
  have hl_1 := (norm_LSeries_eq_exp_tsum_localLogEuler hs_1).1.mul_left ((4 : ℕ) : ℝ)
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add hl_ζ hl_1,
    ← Summable.tsum_add (hl_ζ.add hl_1) (norm_LSeries_eq_exp_tsum_localLogEuler hs_2).1]
  refine tsum_nonneg fun v ↦ ?_
  by_cases hv : v ∈ S
  · rw [localLogEuler_of_mem hs_ζ hv, localLogEuler_of_mem hs_1 hv, localLogEuler_of_mem hs_2 hv]
    norm_num
  · simp only [localLogEuler, (eulerFactor_partialRankinSelbergLIdealCoeff_eq hs_ζ v).1,
      (eulerFactor_partialRankinSelbergLIdealCoeff_eq hs_1 v).1,
      (eulerFactor_partialRankinSelbergLIdealCoeff_eq hs_2 v).1,
      ite_eq_right hv, Fin.prod_univ_one, Units.val_one, mul_one, one_mul,
      Units.val_pow_eq_pow_val]
    exact local_threeFourOne_prod_nonneg v (fun j ↦ (α v j : ℂ)) (hα v hv)
      (zero_lt_one.trans hσ) t

private lemma hasDerivAt_star_comp_star {f : ℂ → ℂ} {z f' : ℂ} (hf : HasDerivAt f f' (star z)) :
    HasDerivAt (fun w : ℂ ↦ star (f (star w))) (star f') z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  have hst : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa only [star_zero] using (continuous_star (R := ℂ)).tendsto 0
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [hst.eventually (Asymptotics.isLittleO_iff.mp hf hc)] with h hh
  rw [show star (f (star (z + h))) - star (f (star z)) - h • star f' =
    star (f (star z + star h) - f (star z) - star h • f') by
      simp [star_add, star_sub, smul_eq_mul, star_mul, mul_comm], norm_star]
  simpa only [norm_star] using hh

private lemma analyticOnNhd_shift_im {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re})
    (c : ℂ) (hc : c.re = 0) : AnalyticOnNhd ℂ (fun z ↦ f (z + c)) {s : ℂ | 0 < s.re} :=
  DifferentiableOn.analyticOnNhd
    (hf.differentiableOn.comp (differentiable_id.add (differentiable_const c)).differentiableOn
      fun z (hz : 0 < z.re) ↦ by
        change 0 < (z + c).re
        simpa [hc] using hz)
    (isOpen_lt continuous_const Complex.continuous_re)

private lemma star_absNorm_cpow (v : HeightOneSpectrum (𝓞 F)) (z : ℂ) : star
    ((Ideal.absNorm v.asIdeal : ℂ) ^ z) = (Ideal.absNorm v.asIdeal : ℂ) ^ (star z) := by
  set q : ℂ := (Ideal.absNorm v.asIdeal : ℂ)
  have hq_st : (starRingEnd ℂ) q = q := by simp [q]
  have hq_arg : ((starRingEnd ℂ) q).arg ≠ Real.pi := by
    rw [hq_st, show q = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) by simp [q],
      Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  simpa only [hq_st, ← RCLike.star_def] using (Complex.cpow_conj ((starRingEnd ℂ) q) z hq_arg).symm

private lemma hasProd_star_complex {ι : Type*} {f : ι → ℂ} {a : ℂ} (hf : HasProd f a) : HasProd
    (fun i ↦ star (f i)) (star a) := by
  simpa only [HasProd, Function.comp_def, star_prod] using
    ((continuous_star (R := ℂ)).tendsto a).comp hf

/-- Unified all-$t$ Landau and rectangular-Schur edge nonvanishing $L_{\mathrm{fn}}(1 + it) \neq 0$
from meromorphic self-Rankin–Selberg continuation with at most a simple pole at $s = 1$. -/
theorem standardLFunction_one_add_I_mul_ne_zero_of_selfRankin_atMostSimplePole {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ}
    (hdet : ∀ v ∉ S, ‖∏ j : Fin n, (α v j : ℂ)‖ = 1) {σ₀ : ℝ}
    (hconv : Summable (idealTerm F (partialSelfRankinLIdealCoeff S α) σ₀)) {G_RS : ℂ → ℂ}
    (hRS_an : AnalyticOnNhd ℂ G_RS {s : ℂ | 0 < s.re})
    (hRS_eq : ∀ s : ℂ, max 1 σ₀ < s.re →
      G_RS s = (s - 1) * LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s)
    {L_fn : ℂ → ℂ} (hL_an : AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re})
    (hL_eq : Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
      {s : ℂ | 1 < s.re}) (t : ℝ) : L_fn (1 + Complex.I * t) ≠ 0 := by
  obtain ⟨habs1, hRS_gt1⟩ := abscissaOfAbsConv_partialSelfRankinL_le_one hconv
    (hRS_an.mono fun _ (hs : 1 < _) ↦ zero_lt_one.trans hs) hRS_eq
  intro hzero
  let B : HeightOneSpectrum (𝓞 F) → Fin (n + 1) → ℂˣ := fun v ↦
    Fin.snoc (fun j : Fin n ↦ Units.mk0
      ((α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * t)))
      (mul_ne_zero (Units.ne_zero _)
        (Complex.cpow_ne_zero_iff.mpr (Or.inl v.natCast_absNorm_ne_zero)))) 1
  have hB_det : ∀ v ∉ S, ‖∏ i : Fin (n + 1), (B v i : ℂ)‖ = 1 := fun v hv ↦ by
    dsimp only [B]
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, Units.val_one, mul_one]
    simp_rw [Fin.snoc_castSucc, Units.val_mk0]
    rw [Finset.prod_mul_distrib, norm_mul, hdet v hv, one_mul, norm_prod]
    exact Finset.prod_eq_one fun _ _ ↦ by
      simp [Complex.norm_natCast_cpow_of_pos
        (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v))]
  have hB_bd : ∀ v ∉ S, ∀ i : Fin (n + 1), ‖(B v i : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^
    (1 / 2 : ℝ) := fun v hv i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [B]
      rw [Fin.snoc_last, Units.val_one, norm_one]
      exact Real.one_le_rpow
        (Nat.one_le_cast.mpr (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)))
        (by positivity)
    · dsimp only [B]
      rw [Fin.snoc_castSucc, Units.val_mk0, norm_mul, Complex.norm_natCast_cpow_of_pos
        (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v))]
      simpa using norm_satake_le_absNorm_rpow_half_of_selfRankin_abscissa_le_one habs1 hv j
  have hA4_sum : ∀ {s : ℂ}, 2 < s.re → Summable (idealTerm F (partialSelfRankinLIdealCoeff S B) s)
    := fun hs ↦ by
    rw [partialSelfRankin_eq_rankin_conjUnits]
    exact summable_idealTerm_partialRankinSelbergLIdealCoeff_of_norm_le_rpow hB_bd
      (fun v hv i ↦ by
        rw [show (conjUnits B v i : ℂ) = star (B v i : ℂ) from rfl, norm_star]
        exact hB_bd v hv i) (by linarith)
  obtain ⟨Z, hZ_an, hZ_eq, -⟩ := exists_analyticOnNhd_sub_one_mul_LSeries_normalized (K := F)
    HeckeCharacter.shift_one heckeAvgImShift_one
  let Z_S : ℂ → ℂ := fun s ↦ Z s * ∏ P ∈ S, (1 - 1 * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
  have hZS_an : AnalyticOnNhd ℂ Z_S {s : ℂ | 0 < s.re} := fun z hz ↦
    (hZ_an z hz).mul (Finset.analyticAt_fun_prod _
      (fun P _ ↦ analyticAt_one_sub_mul_cpow _ _ P.natCast_absNorm_ne_zero z))
  let L_dual : ℂ → ℂ := fun s ↦ star (L_fn (star s))
  have hLd_an : AnalyticOnNhd ℂ L_dual {s : ℂ | 0 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦
      (hasDerivAt_star_comp_star
        (hL_an (star z) (by simpa using hz)).differentiableAt.hasDerivAt
      ).differentiableAt.differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  let g₁ : ℂ → ℂ := fun z ↦ L_fn (z + Complex.I * t)
  let g₂ : ℂ → ℂ := fun z ↦ L_dual (z + -(Complex.I * t))
  have hg₁_an : AnalyticOnNhd ℂ g₁ {s : ℂ | 0 < s.re} :=
    analyticOnNhd_shift_im hL_an (Complex.I * t) (by simp)
  have hg₂_an : AnalyticOnNhd ℂ g₂ {s : ℂ | 0 < s.re} :=
    analyticOnNhd_shift_im hLd_an (-(Complex.I * t)) (by simp)
  have hg₂_1 : g₂ 1 = 0 := by
    dsimp only [g₂, L_dual]
    rw [show star ((1 : ℂ) + -(Complex.I * t)) = 1 + Complex.I * t by simp, hzero, star_zero]
  exact not_analyticOnNhd_re_pos_of_unitDet_selfRankin (Nat.le_add_left 1 n) S
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun i ↦ (B v i : ℂ)))
    (fun v hv ↦ by simp [hv, hB_det v hv])
    (hA4_sum (s := (3 : ℂ)) (by norm_num))
    (F_ext := fun s ↦ G_RS s * Z_S s * dslope g₁ 1 s * dslope g₂ 1 s)
    (fun z hz ↦ (((hRS_an z hz).mul (hZS_an z hz)).mul ((hg₁_an.dslope 1) z hz)).mul
      ((hg₂_an.dslope 1) z hz))
    fun s hs_max ↦ by
      have hs1 : 1 < s.re := by linarith [show 3 < s.re by simpa using hs_max]
      have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
      have hZS_s : Z_S s = (s - 1) * LSeries (normCoeff F
          (MultiplicativeIdealWeight.ofBadPrimes (S : Set _)
            S.finite_toSet).toIdealArithmeticFunction) s := by
        have hZ1 := hZ_eq s hs1
        rw [unitaryHeckeWeight_one, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
          ← dedekindZeta_eq_LSeries_normCoeff_one] at hZ1
        dsimp only [Z_S]
        simp_rw [one_mul]
        rw [hZ1, TauCeti.LSeries_ofBadPrimes S hs1, mul_assoc]
      have hprod4 : LSeries (normCoeff F (partialSelfRankinLIdealCoeff S B)) s = LSeries
          (normCoeff F (partialSelfRankinLIdealCoeff S α)) s * LSeries (normCoeff F
          (MultiplicativeIdealWeight.ofBadPrimes (S : Set _)
            S.finite_toSet).toIdealArithmeticFunction) s *
          L_fn (s + Complex.I * t) * L_dual (s + -(Complex.I * t)) := by
        obtain ⟨hp_B, -⟩ := hasProd_partialRankinSelberg
          (partialSelfRankin_eq_rankin_conjUnits S B ▸
            hA4_sum (by linarith [show 3 < s.re by simpa using hs_max]))
        obtain ⟨hp_RS, -⟩ := hasProd_partialRankinSelberg
          (partialSelfRankin_eq_rankin_conjUnits S α ▸ (hRS_gt1 s hs1).1)
        obtain ⟨hp_ζ, -⟩ := hasProd_partialRankinSelberg
          (summable_idealTerm_partialRankinSelbergLIdealCoeff_of_norm_le_rpow (S := S)
            (α := fun _ (_ : Fin 1) ↦ 1) (β := fun _ (_ : Fin 1) ↦ 1)
            (θ₁ := 0) (θ₂ := 0) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (by linarith))
        rw [← partialSelfRankin_eq_rankin_conjUnits] at hp_B hp_RS
        rw [← ofBadPrimes_eq_partialRankinSelberg_one] at hp_ζ
        have hp_std1 := (summable_and_ne_zero_partialStandardL_of_selfRankin_abscissa_le_one habs1
          (s := s + Complex.I * t) (by simpa using hs1)).2.1
        rw [← hL_eq (show 1 < (s + Complex.I * t).re by simpa using hs1)] at hp_std1
        have hp_std2 : HasProd (fun i ↦ star (@ite _ (i ∈ S) (Classical.propDecidable _) (1 : ℂ)
            (∏ j : Fin n, (1 - (α i j : ℂ) *
              (Ideal.absNorm i.asIdeal : ℂ) ^ (-(star s + Complex.I * t))))⁻¹))
            (L_dual (s + -(Complex.I * t))) := by
          have hst := hasProd_star_complex
            (summable_and_ne_zero_partialStandardL_of_selfRankin_abscissa_le_one habs1
              (s := star s + Complex.I * t) (by simpa using hs1)).2.1
          rwa [show star (LSeries (normCoeff F (partialStandardLIdealCoeff S α))
              (star s + Complex.I * t)) = L_dual (s + -(Complex.I * t)) by
            dsimp only [L_dual]
            rw [← hL_eq (show 1 < (star s + Complex.I * t).re by simpa using hs1)]
            congr 2
            simp] at hst
        refine hp_B.unique ((((hp_RS.mul hp_ζ).mul hp_std1).mul hp_std2).congr_fun fun v ↦ ?_)
        by_cases hv : v ∈ S
        · simp [hv]
        · simp only [hv, ↓reduceIte, Fin.prod_univ_one, Units.val_one, one_mul, star_inv₀,
            star_prod, star_sub, star_one, star_mul']
          rw [← mul_inv, ← mul_inv, ← mul_inv]
          congr 1
          set q_v : ℂ := (Ideal.absNorm v.asIdeal : ℂ)
          have hqv0 : q_v ≠ 0 := v.natCast_absNorm_ne_zero
          have hst_it : star (q_v ^ (-(Complex.I * t))) = q_v ^ (Complex.I * t) := by
            simpa [q_v] using star_absNorm_cpow v (-(Complex.I * t))
          have hnorm_it : q_v ^ (-(Complex.I * t)) * star (q_v ^ (-(Complex.I * t))) = 1 := by
            rw [hst_it, ← Complex.cpow_add _ _ hqv0, neg_add_cancel, Complex.cpow_zero]
          have hconj_q : star (q_v ^ (-(star s + Complex.I * t))) = q_v ^ (Complex.I * t) * q_v ^
            (-s) := by
            have h1 := star_absNorm_cpow v (-(star s + Complex.I * t))
            change star (q_v ^ (-(star s + Complex.I * t))) = q_v ^ star (-(star s + Complex.I * t))
              at h1
            rw [h1, show star (-(star s + Complex.I * (t : ℂ))) = Complex.I * (t : ℂ) + -s by simp,
              Complex.cpow_add _ _ hqv0]
          rw [Fin.prod_univ_castSucc]
          simp_rw [Fin.prod_univ_castSucc]
          dsimp only [B, conjUnits]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Units.val_mk0, Units.val_one, star_one,
            one_mul, mul_one, star_mul']
          rw [Finset.prod_mul_distrib,
            show (∏ x : Fin n, ∏ y : Fin n, (1 - (α v x : ℂ) * q_v ^ (-(Complex.I * t)) *
              (star (α v y : ℂ) * star (q_v ^ (-(Complex.I * t)))) * q_v ^ (-s))) =
              ∏ x : Fin n, ∏ y : Fin n, (1 - (α v x : ℂ) * star (α v y : ℂ) * q_v ^ (-s)) from
              Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ by
                rw [show (α v x : ℂ) * q_v ^ (-(Complex.I * t)) *
                    (star (α v y : ℂ) * star (q_v ^ (-(Complex.I * t)))) =
                    (α v x : ℂ) * star (α v y : ℂ) *
                      (q_v ^ (-(Complex.I * t)) * star (q_v ^ (-(Complex.I * t)))) by ring,
                  hnorm_it, mul_one],
            show (∏ x : Fin n, (1 - (α v x : ℂ) * q_v ^ (-(Complex.I * t)) * q_v ^ (-s))) =
              ∏ x : Fin n, (1 - (α v x : ℂ) * q_v ^ (-(s + Complex.I * t))) from
              Finset.prod_congr rfl fun _ _ ↦ by
                rw [neg_add, Complex.cpow_add _ _ hqv0]
                ring,
            show (∏ y : Fin n, (1 - star (α v y : ℂ) * star (q_v ^ (-(Complex.I * t))) *
              q_v ^ (-s))) =
              ∏ y : Fin n, (1 - star (α v y : ℂ) * star (q_v ^ (-(star s + Complex.I * t)))) from
              Finset.prod_congr rfl fun _ _ ↦ by rw [hconj_q, hst_it, mul_assoc]]
          ring
      change G_RS s * Z_S s * dslope g₁ 1 s * dslope g₂ 1 s =
        LSeries (normCoeff F (partialSelfRankinLIdealCoeff S B)) s
      rw [(hRS_gt1 s hs1).2, hZS_s, dslope_of_ne g₁ hs_ne1, dslope_of_ne g₂ hs_ne1,
        slope_def_field, slope_def_field, show g₁ 1 = 0 from hzero, hg₂_1, sub_zero, sub_zero,
        hprod4]
      dsimp only [g₁, g₂]
      field_simp [sub_ne_zero.mpr hs_ne1]

/-- Closed half-plane nonvanishing ($\mathrm{Re}(s) \ge 1$) for any unitary representation $\pi$
with unramified Satake parameters and meromorphic self-Rankin–Selberg continuation. -/
theorem standardLFunction_ne_zero_of_one_le_re_of_selfRankin_atMostSimplePole {n : ℕ} (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H)) {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ}
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v)) {σ₀ : ℝ}
    (hconv : Summable (idealTerm F (partialSelfRankinLIdealCoeff S α) σ₀)) {G_RS : ℂ → ℂ}
    (hRS_an : AnalyticOnNhd ℂ G_RS {s : ℂ | 0 < s.re})
    (hRS_eq : ∀ s : ℂ, max 1 σ₀ < s.re →
      G_RS s = (s - 1) * LSeries (normCoeff F (partialSelfRankinLIdealCoeff S α)) s)
    {L_fn : ℂ → ℂ} (hL_an : AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re})
    (hL_eq : Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
      {s : ℂ | 1 < s.re}) : ∀ s : ℂ, 1 ≤ s.re → L_fn s ≠ 0 := by
  have hdet : ∀ v ∉ S, ‖∏ j : Fin n, (α v j : ℂ)‖ = 1 := fun v hv ↦
    norm_prod_satake_eq_one_of_isUnitary_of_hasUnramifiedSatakeParameter hn hunit (hα v hv)
  obtain ⟨habs1, -⟩ := abscissaOfAbsConv_partialSelfRankinL_le_one hconv
    (hRS_an.mono fun _ (hs : 1 < _) ↦ zero_lt_one.trans hs) hRS_eq
  intro s hs
  rcases lt_or_eq_of_le hs with hgt | heq
  · rw [hL_eq hgt]
    exact (summable_and_ne_zero_partialStandardL_of_selfRankin_abscissa_le_one habs1 hgt).2.2
  · rw [show s = 1 + Complex.I * s.im from Complex.ext (by simp [← heq]) (by simp)]
    exact standardLFunction_one_add_I_mul_ne_zero_of_selfRankin_atMostSimplePole hdet hconv
      hRS_an hRS_eq hL_an hL_eq s.im

/-- Unitary $\mathrm{GL}_1$ cuspidal automorphic representation via `AutomorphicForm.heckeGL1Rep`
exhibiting unramified Satake parameters, strict Jacquet–Shalika local bounds $\|\alpha_{v, 0}\| <
N(v)^{1/2}$, and closed half-plane nonvanishing $\mathrm{Re}(s) \ge 1$. -/
theorem heckeGL1Rep_hasUnramifiedSatakeParameter_and_standardLFunction_ne_zero
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    (hnt : ∀ t : ℝ, ω ≠ HeckeCharacter.normPow F (Complex.I * t)) : IsUnitaryCuspidalAutomorphicRep
    ω (heckeGL1Rep ω) ∧ ∃ (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂˣ) (L_fn : ℂ → ℂ),
    (∀ v ∉ S, HasUnramifiedSatakeParameter (heckeGL1Rep ω) v (α v)) ∧
    (∀ v ∉ S, ‖(α v 0 : ℂ)‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ∧ AnalyticOnNhd ℂ L_fn
    {s : ℂ | 0 < s.re} ∧ Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
    {s : ℂ | 1 < s.re} ∧ ∀ s : ℂ, 1 ≤ s.re → L_fn s ≠ 0 := by
  classical
  refine ⟨isUnitaryCuspidalAutomorphicRep_heckeGL1Rep hω, ?_⟩
  let S := (finiteConductorModulus ω).support
  choose β hβ using fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
    hasUnramifiedSatakeParameter_heckeGL1Rep hω v.2
  let α : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂˣ := fun v ↦
    if hv : v ∉ S then β ⟨v, hv⟩ else fun _ ↦ 1
  have hα : ∀ v ∉ S, HasUnramifiedSatakeParameter (heckeGL1Rep ω) v (α v) := fun v hv ↦ by
    simpa only [α, dite_eq_left hv] using (hβ ⟨v, hv⟩).2
  obtain ⟨L_fn, hL_an, hL_eq, hL_ne⟩ :=
    gl1_standardLFunction_ne_zero_of_one_le_re hω hnt S Finset.Subset.rfl α hα
  refine ⟨S, α, L_fn, hα, fun v hv ↦ ?_, hL_an, hL_eq, hL_ne⟩
  dsimp only [α]
  rw [dite_eq_left hv, (hβ ⟨v, hv⟩).1]
  exact ((unitaryHeckeWeight ω hω).norm_le_one v.asIdeal).trans_lt
    (Real.one_lt_rpow (Nat.one_lt_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v))
      (by positivity))
end AutomorphicForm.RankinSelberg.StandardEuler

end PaperLib
