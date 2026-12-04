module

public import PaperLib.NumberTheory.Multiquadratic.DedekindZeta.LocalCounts
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.Multiquadratic.MinusFive.GenusField
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Subfield
public import TauCeti.NumberTheory.NumberField.Discriminant.Basic

import PaperLib.NumberTheory.Multiquadratic.DedekindZeta.DirichletConvolution
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.Multiquadratic.Galois.Exponent
import TauCeti.NumberTheory.Multiquadratic.Subfield.Classification

/-!
# Analytic, Meromorphic, and Residue Factorizations of Multiquadratic Dedekind Zeta Functions

For an arbitrary finite Galois number field $K / \mathbb{Q}$ whose Galois group
$\mathrm{Gal}(K / \mathbb{Q})$ has exponent dividing $2$, this module lifts the Dirichlet
convolution identity for `normCoeff K 1` to:
1. Analytic factorizations of $\zeta_K(s)$ on $\mathrm{Re}(s) > 1$ into $\zeta(s) \prod_F L(s,
   \chi_{D_F})$ and the Brauer–Kuroda subfield product relations.
2. Meromorphic continuation factorizations of `TauCeti.LFunctions.dedekindZetaC K` as punctured
   germs at every $s \in \mathbb{C}$ and pointwise equalities at every $s \neq 1$.
3. Exact complex and real simple-pole residue factorizations at $s = 1$.
4. Biquadratic ($[K : \mathbb{Q}] = 4$) and radical-compositum ($\mathbb{Q}(\sqrt{d_1}, \dots,
   \sqrt{d_n})$) specializations together with concrete non-vacuity and non-tautology witnesses.

## Main declarations

- `TauCeti.Multiquadratic.dedekindZeta_eq_riemannZeta_mul_prod_LFunction`,
  `TauCeti.Multiquadratic.dedekindZeta_mul_riemannZeta_pow_eq_riemannZeta_mul_prod`,
  `TauCeti.Multiquadratic.dedekindZeta_mul_riemannZeta_pow_sub_one_eq_prod`: analytic Dedekind zeta
  factorizations on $\mathrm{Re}(s) > 1$.
- `TauCeti.Multiquadratic.dedekindZetaC_eventuallyEq_riemannZeta_mul_prod_LFunction`,
  `TauCeti.Multiquadratic.dedekindZetaC_eq_riemannZeta_mul_prod_LFunction`,
  `TauCeti.Multiquadratic.dedekindZetaC_eq_dedekindZeta_of_one_lt_re`,
  `TauCeti.Multiquadratic.dedekindZetaC_mul_riemannZeta_pow_eq_riemannZeta_mul_prod`,
  `TauCeti.Multiquadratic.dedekindZetaC_mul_riemannZeta_pow_sub_one_eq_prod`,
  `TauCeti.Multiquadratic.dedekindZetaC_mul_riemannZeta_pow_sub_one_eventuallyEq_prod`: meromorphic
  continuation factorizations across $\mathbb{C}$.
- `TauCeti.Multiquadratic.dedekindZeta_residue_eq_prod_LFunction_one`,
  `TauCeti.Multiquadratic.dedekindZeta_residue_eq_prod_dedekindZeta_residue`: complex and real
  residue factorizations at $s = 1$.
- `TauCeti.Multiquadratic.dedekindZeta_mul_riemannZeta_sq_eq_prod_of_finrank_eq_four`,
  `TauCeti.Multiquadratic.dedekindZetaC_mul_riemannZeta_sq_eq_prod_of_finrank_eq_four`,
  `TauCeti.Multiquadratic.dedekindZeta_adjoin_range_eq_riemannZeta_mul_prod_nonemptyFinset`,
  `TauCeti.Multiquadratic.dedekindZeta_residue_adjoin_range_eq_prod_nonemptyFinset`,
  `TauCeti.Multiquadratic.instIsGaloisAdjoinISqrtFive`,
  `TauCeti.Multiquadratic.biquadratic_adjoin_I_sqrt_five_dedekindZeta_witness`,
  `TauCeti.Multiquadratic.not_exponent_dvd_two_zmod_four_witness`: biquadratic and radical
  specializations with concrete witnesses.
-/

public section

open Filter IntermediateField Module NumberField
open TauCeti.LFunctions TauCeti.Multiquadratic
open scoped NumberField Real Topology

namespace TauCeti.Multiquadratic

/-! ### Analytic, meromorphic, and residue factorizations -/

section AnalyticFactorization

private lemma LSeries_prod_and_summable {ι : Type*} (s : Finset ι)
    {f : ι → ArithmeticFunction ℂ} {z : ℂ} (hf : ∀ i ∈ s, LSeriesSummable (f i) z) :
    LSeries (↑(∏ i ∈ s, f i)) z = (∏ i ∈ s, LSeries (f i) z) ∧
      LSeriesSummable (↑(∏ i ∈ s, f i)) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, ArithmeticFunction.one_eq_delta]
      refine ⟨by rw [LSeries_delta, Pi.one_apply], ?_⟩
      refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [LSeries.term_delta, hn]
  | insert a s ha ih =>
      have ha' := hf a (Finset.mem_insert_self a s)
      obtain ⟨ih_eq, ih_sum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact ⟨(ArithmeticFunction.LSeries_mul' ha' ih_sum).trans (by rw [ih_eq]),
        ArithmeticFunction.LSeriesSummable_mul ha' ih_sum⟩

private lemma LSeriesSummable_toArithmeticFunction_dirichletChar {N : ℕ}
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (toArithmeticFunction (χ ·)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn ↦ ?_) hs
  simpa only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
    using DirichletCharacter.norm_le_one χ _

private lemma LSeries_toArithmeticFunction_dirichletChar {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (toArithmeticFunction (χ ·)) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact LSeries_congr (fun {n} hn ↦ by simp [toArithmeticFunction, hn]) s

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- **Analytic factorization of the Dedekind zeta function of an exponent-two Galois number field.**
On `1 < s.re`, `ζ_K(s)` factors as `ζ(s)` times the product of the Dirichlet `L`-functions
`L(s, χ_{D_F})` over all quadratic intermediate fields `F` of `K / ℚ`. -/
theorem dedekindZeta_eq_riemannZeta_mul_prod_LFunction
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s *
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) s := by
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  have hprod := LSeries_prod_and_summable (Finset.univ : Finset Φ)
    (f := fun F : Φ ↦ toArithmeticFunction (quadFieldChar F.2 ·)) (z := s)
    (fun F _ ↦ LSeriesSummable_toArithmeticFunction_dirichletChar (quadFieldChar F.2) hs)
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (ArithmeticFunction.zeta : ArithmeticFunction ℂ))
    (g := ∏ F : Φ, toArithmeticFunction (quadFieldChar F.2 ·))
    (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs) hprod.2
  have hzeta : LSeries (⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) s = riemannZeta s := by
    simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
      ← ArithmeticFunction.natCoe_apply]
  rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
    normCoeff_one_eq_zeta_mul_prod_quadFieldChar hexp, hmul, hzeta, hprod.1]
  congr 1
  refine Finset.prod_congr rfl fun F _ ↦ ?_
  exact LSeries_toArithmeticFunction_dirichletChar (quadFieldChar F.2) hs

/-- **Unconditional subfield Dedekind zeta relation on `1 < s.re`.** For any exponent-two Galois
number field `K / ℚ` (including `K = ℚ`, where the product over quadratic subfields is empty),
`ζ_K(s) ζ(s)^{#Φ} = ζ(s) ∏_{F ∈ Φ} ζ_F(s)`. -/
theorem dedekindZeta_mul_riemannZeta_pow_eq_riemannZeta_mul_prod
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s *
        riemannZeta s ^ Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} =
      riemannZeta s *
        ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZeta F.1 s := by
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  have hcard : Nat.card Φ = (Finset.univ : Finset Φ).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  rw [dedekindZeta_eq_riemannZeta_mul_prod_LFunction hexp hs, hcard, ← Finset.prod_const,
    mul_assoc]
  congr 1
  rw [mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun F _ ↦ ?_
  rw [TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction F.2 hs,
    ← quadFieldChar_def F.2]

/-- **Brauer–Kuroda subfield Dedekind zeta relation for nontrivial multiquadratic fields.** When
`1 < [K : ℚ]`, cancelling one factor of `ζ(s)` yields
`ζ_K(s) ζ(s)^{#Φ - 1} = ∏_{F ∈ Φ} ζ_F(s)`, equivalently `ζ_K(s) ζ(s)^{[K : ℚ] - 2} = ∏_F ζ_F(s)`. -/
theorem dedekindZeta_mul_riemannZeta_pow_sub_one_eq_prod
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hK : 1 < finrank ℚ K)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s *
        riemannZeta s ^ (Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} - 1) =
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZeta F.1 s := by
  have hcard_pos : 1 ≤ Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} := by
    rw [card_quadraticSubfield hexp]
    omega
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  apply mul_left_cancel₀ hζ_ne
  calc riemannZeta s * (dedekindZeta K s *
        riemannZeta s ^ (Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} - 1))
      = dedekindZeta K s *
          (riemannZeta s ^ (Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} - 1) *
            riemannZeta s) := by ring
    _ = dedekindZeta K s *
          riemannZeta s ^ Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} := by
        rw [← pow_succ, Nat.sub_add_cancel hcard_pos]
    _ = riemannZeta s *
          ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZeta F.1 s :=
        dedekindZeta_mul_riemannZeta_pow_eq_riemannZeta_mul_prod hexp hs

/-! ### Meromorphic continuation of `ζ_K` across `ℂ` -/

private lemma differentiable_prod_LFunction :
    Differentiable ℂ fun z : ℂ ↦
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) z :=
  Differentiable.fun_finsetProd fun F _ ↦
    DirichletCharacter.differentiable_LFunction (quadFieldChar_ne_one F.2)

private lemma analyticAt_riemannZeta_mul_prod_LFunction {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (fun z ↦ riemannZeta z *
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) z) s :=
  (analyticOn_riemannZeta s hs).mul
    ((differentiable_prod_LFunction (K := K)).analyticAt s)

private lemma meromorphic_riemannZeta_mul_prod_LFunction :
    Meromorphic fun z ↦ riemannZeta z *
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) z := fun z ↦
  (TauCeti.meromorphic_riemannZeta z).mul
    ((differentiable_prod_LFunction (K := K)).analyticAt z).meromorphicAt

private lemma analyticOnNhd_riemannZeta_mul_prod_LFunction :
    AnalyticOnNhd ℂ (fun z ↦ riemannZeta z *
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) z) {s | 1 < s.re} := fun s hs ↦
  analyticAt_riemannZeta_mul_prod_LFunction fun h ↦ by simp [h] at hs

private lemma eqOn_riemannZeta_mul_prod_LFunction
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    Set.EqOn (fun z ↦ riemannZeta z *
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) z) (dedekindZeta K) {s | 1 < s.re} :=
  fun _ hs ↦ (dedekindZeta_eq_riemannZeta_mul_prod_LFunction hexp hs).symm

/-- **Meromorphic germ factorization of the continued Dedekind zeta function.** At every `s : ℂ`
(including the pole `s = 1`), `dedekindZetaC K` agrees on a punctured neighborhood of `s` with
`ζ(z) ∏_F L(z, χ_{D_F})`. -/
theorem dedekindZetaC_eventuallyEq_riemannZeta_mul_prod_LFunction
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (s : ℂ) :
    dedekindZetaC K =ᶠ[𝓝[≠] s] fun z ↦ riemannZeta z *
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) z := by
  rw [dedekindZetaC_def]
  exact TauCeti.meromorphicContinuation_eventuallyEq
    meromorphic_riemannZeta_mul_prod_LFunction
    analyticOnNhd_riemannZeta_mul_prod_LFunction
    (eqOn_riemannZeta_mul_prod_LFunction hexp) s

/-- **Pointwise meromorphic factorization of the continued Dedekind zeta function away from `1`.**
For every `s ≠ 1`, `dedekindZetaC K s = ζ(s) ∏_F L(s, χ_{D_F})`. -/
theorem dedekindZetaC_eq_riemannZeta_mul_prod_LFunction
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s = riemannZeta s *
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) s := by
  rw [dedekindZetaC_def]
  exact TauCeti.meromorphicContinuation_apply
    meromorphic_riemannZeta_mul_prod_LFunction
    analyticOnNhd_riemannZeta_mul_prod_LFunction
    (eqOn_riemannZeta_mul_prod_LFunction hexp)
    (analyticAt_riemannZeta_mul_prod_LFunction hs)

/-- `dedekindZetaC K` agrees with `dedekindZeta K` on the half-plane `1 < s.re`. -/
theorem dedekindZetaC_eq_dedekindZeta_of_one_lt_re
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaC K s = dedekindZeta K s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [dedekindZetaC_eq_riemannZeta_mul_prod_LFunction hexp hs1,
    dedekindZeta_eq_riemannZeta_mul_prod_LFunction hexp hs]

/-- **Continued subfield Dedekind zeta relation away from `s = 1`.** For every `s ≠ 1`,
`dedekindZetaC K s * ζ(s)^{#Φ} = ζ(s) * ∏_F dedekindZetaC F.1 s`. -/
theorem dedekindZetaC_mul_riemannZeta_pow_eq_riemannZeta_mul_prod
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s *
        riemannZeta s ^ Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} =
      riemannZeta s *
        ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZetaC F.1 s := by
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  have hcard : Nat.card Φ = (Finset.univ : Finset Φ).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  rw [dedekindZetaC_eq_riemannZeta_mul_prod_LFunction hexp hs, hcard, ← Finset.prod_const,
    mul_assoc]
  congr 1
  rw [mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun F _ ↦ ?_
  rw [TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_LFunction F.2 hs,
    ← quadFieldChar_def F.2]

/-- **Continued subfield Dedekind zeta relation for nontrivial multiquadratic fields away from
`s = 1` (including all zeros of `ζ`).** When `1 < [K : ℚ]` and `s ≠ 1`,
`dedekindZetaC K s * ζ(s)^{#Φ - 1} = ∏_F dedekindZetaC F.1 s`. -/
theorem dedekindZetaC_mul_riemannZeta_pow_sub_one_eq_prod
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hK : 1 < finrank ℚ K)
    {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s *
        riemannZeta s ^ (Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} - 1) =
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZetaC F.1 s := by
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  have hcard_pos : 1 ≤ Nat.card Φ := by
    rw [card_quadraticSubfield hexp]
    omega
  have hcard : Nat.card Φ = (Finset.univ : Finset Φ).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hrhs : (∏ F : Φ, dedekindZetaC F.1 s) =
      riemannZeta s ^ Nat.card Φ *
        ∏ F : Φ, DirichletCharacter.LFunction (quadFieldChar F.2) s := by
    rw [hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun F _ ↦ ?_
    rw [TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_LFunction F.2 hs,
      ← quadFieldChar_def F.2]
  rw [dedekindZetaC_eq_riemannZeta_mul_prod_LFunction hexp hs, hrhs]
  have hpow : riemannZeta s ^ Nat.card Φ = riemannZeta s * riemannZeta s ^ (Nat.card Φ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ']
  rw [hpow]
  ring

/-- **Meromorphic germ form of the continued subfield Dedekind zeta relation.** For any nontrivial
exponent-two Galois number field `K / ℚ` (`1 < [K : ℚ]`) and every `s : ℂ` (including `s = 1`),
`dedekindZetaC K z * ζ(z)^{#Φ - 1}` agrees with `∏_F dedekindZetaC F.1 z` on a punctured
neighborhood of `s`. -/
theorem dedekindZetaC_mul_riemannZeta_pow_sub_one_eventuallyEq_prod
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hK : 1 < finrank ℚ K) (s : ℂ) :
    (fun z ↦ dedekindZetaC K z *
        riemannZeta z ^ (Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} - 1)) =ᶠ[𝓝[≠] s]
      fun z ↦ ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZetaC F.1 z := by
  have hev : ∀ᶠ z : ℂ in 𝓝[≠] s, z ≠ 1 := by
    by_cases hs : s = 1
    · subst hs
      exact eventually_nhdsWithin_of_forall fun _ hz ↦ hz
    · exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hs)
  exact hev.mono fun _ hz ↦ dedekindZetaC_mul_riemannZeta_pow_sub_one_eq_prod hexp hK hz

/-! ### Exact residue identities at `s = 1` -/

/-- **Residue factorization of `ζ_K` at `s = 1` in terms of quadratic `L`-values.** The residue
`dedekindZeta_residue K` at `s = 1` equals `∏_F L(1, χ_{D_F})`. -/
theorem dedekindZeta_residue_eq_prod_LFunction_one
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    (dedekindZeta_residue K : ℂ) =
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) 1 := by
  set L1 : ℂ := ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
    DirichletCharacter.LFunction (quadFieldChar F.2) 1
  have hζ : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * riemannZeta s) (𝓝[>] 1) (𝓝 1) :=
    riemannZeta_residue_one.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by simpa using (Set.mem_Ioi.mp hs).ne')
  have hL : Tendsto (fun s : ℝ ↦
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        DirichletCharacter.LFunction (quadFieldChar F.2) s) (𝓝[>] 1) (𝓝 L1) :=
    (((differentiable_prod_LFunction (K := K)).continuous.comp
      Complex.continuous_ofReal).tendsto' 1 L1 (by simp [L1])).mono_left nhdsWithin_le_nhds
  have hF : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * dedekindZeta K s) (𝓝[>] 1) (𝓝 L1) := by
    refine (one_mul L1 ▸ hζ.mul hL).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    dsimp only
    rw [dedekindZeta_eq_riemannZeta_mul_prod_LFunction hexp (s := s) (by simpa using hs),
      mul_assoc]
  exact tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) hF

/-- **Brauer–Kuroda real residue factorization at `s = 1`.** In `ℝ`, the Dedekind zeta residue of
an exponent-two Galois number field `K / ℚ` is the product of the Dedekind zeta residues of its
quadratic subfields: `dedekindZeta_residue K = ∏_F dedekindZeta_residue F.1`. -/
theorem dedekindZeta_residue_eq_prod_dedekindZeta_residue
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    dedekindZeta_residue K =
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
        dedekindZeta_residue F.1 := by
  apply Complex.ofReal_injective
  rw [dedekindZeta_residue_eq_prod_LFunction_one hexp, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun F _ ↦ ?_
  rw [TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one F.2, ← quadFieldChar_def F.2]

end AnalyticFactorization

/-! ### Biquadratic specializations (`[K : ℚ] = 4`) and concrete witnesses -/

section BiquadraticAndWitnesses

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- In an exponent-two Galois biquadratic field (`[K : ℚ] = 4`), there are `3` quadratic subfields
and `ζ_K(s) ζ(s)² = ∏_F ζ_F(s)` on `1 < s.re`. -/
theorem dedekindZeta_mul_riemannZeta_sq_eq_prod_of_finrank_eq_four
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hK : finrank ℚ K = 4)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * riemannZeta s ^ 2 =
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZeta F.1 s := by
  have h := dedekindZeta_mul_riemannZeta_pow_sub_one_eq_prod hexp (by omega) hs
  rwa [card_quadraticSubfield hexp, hK] at h

/-- In an exponent-two Galois biquadratic field (`[K : ℚ] = 4`), the continued Dedekind zeta
function satisfies `dedekindZetaC K s * ζ(s)³ = ζ(s) * ∏_F dedekindZetaC F.1 s` away from `1`. -/
theorem dedekindZetaC_mul_riemannZeta_cube_eq_riemannZeta_mul_prod_of_finrank_eq_four
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hK : finrank ℚ K = 4)
    {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s * riemannZeta s ^ 3 =
      riemannZeta s *
        ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZetaC F.1 s := by
  have h := dedekindZetaC_mul_riemannZeta_pow_eq_riemannZeta_mul_prod hexp hs
  rwa [card_quadraticSubfield hexp, hK] at h

/-- In an exponent-two Galois biquadratic field (`[K : ℚ] = 4`), the continued Dedekind zeta
function satisfies `dedekindZetaC K s * ζ(s)² = ∏_F dedekindZetaC F.1 s` for every `s ≠ 1`. -/
theorem dedekindZetaC_mul_riemannZeta_sq_eq_prod_of_finrank_eq_four
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hK : finrank ℚ K = 4)
    {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s * riemannZeta s ^ 2 =
      ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2}, dedekindZetaC F.1 s := by
  have h := dedekindZetaC_mul_riemannZeta_pow_sub_one_eq_prod hexp (by omega) hs
  rwa [card_quadraticSubfield hexp, hK] at h

/-- **Radical-compositum bridge (`ℚ(√d₁, …, √dₙ)`).** For any finite family of square-class
independent radicands `d : ι → ℚ` with roots `root : ι → L` in a number field `L`, the Dedekind
zeta function of `adjoin ℚ (Set.range root)` factors on `1 < s.re` into `ζ(s)` times the
`L`-functions of the subset-product subfields indexed by `{S : Finset ι // S.Nonempty}`. -/
theorem dedekindZeta_adjoin_range_eq_riemannZeta_mul_prod_nonemptyFinset
    {L : Type*} [Field L] [NumberField L] {ι : Type*} [Finite ι]
    [Fintype {S : Finset ι // S.Nonempty}] {d : ι → ℚ} {root : ι → L}
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (adjoin ℚ (Set.range root)) s =
      riemannZeta s * ∏ S : {S : Finset ι // S.Nonempty},
        DirichletCharacter.LFunction
          (quadFieldChar (quadraticSubfieldOfFinset hroot hindep S).2) s := by
  let _ : IsGalois ℚ (adjoin ℚ (Set.range root)) := isGalois hroot
  have hmain := dedekindZeta_eq_riemannZeta_mul_prod_LFunction
    (K := adjoin ℚ (Set.range root)) (aut_exponent_dvd_two hroot) hs
  rw [hmain]
  congr 1
  exact ((nonemptyFinsetEquivQuadraticSubfield hroot hindep).prod_comp
    (fun F ↦ DirichletCharacter.LFunction (quadFieldChar F.2) s)).symm

/-- **Real residue factorization for radical composita `ℚ(√d₁, …, √dₙ)`** indexed by nonempty
subsets `{S : Finset ι // S.Nonempty}`. -/
theorem dedekindZeta_residue_adjoin_range_eq_prod_nonemptyFinset
    {L : Type*} [Field L] [NumberField L] {ι : Type*} [Finite ι]
    [Fintype {S : Finset ι // S.Nonempty}] {d : ι → ℚ} {root : ι → L}
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) :
    dedekindZeta_residue (adjoin ℚ (Set.range root)) =
      ∏ S : {S : Finset ι // S.Nonempty},
        dedekindZeta_residue (quadraticSubfieldOfFinset hroot hindep S).1 := by
  let _ : IsGalois ℚ (adjoin ℚ (Set.range root)) := isGalois hroot
  have hmain := dedekindZeta_residue_eq_prod_dedekindZeta_residue
    (K := adjoin ℚ (Set.range root)) (aut_exponent_dvd_two hroot)
  rw [hmain]
  exact ((nonemptyFinsetEquivQuadraticSubfield hroot hindep).prod_comp
    (fun F ↦ dedekindZeta_residue F.1)).symm

/-- The biquadratic CM genus field `ℚ(i, √5)` is Galois over `ℚ`. -/
scoped instance instIsGaloisAdjoinISqrtFive :
    IsGalois ℚ (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) := by
  have hrange : ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ) = Set.range (cmRoot ![5]) := by
    ext z
    simp [range_cmRoot]
  let e : adjoin ℚ (Set.range (cmRoot ![5])) ≃ₐ[ℚ]
      adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ) :=
    (IntermediateField.equivOfEq (congrArg (adjoin ℚ) hrange)).symm
  have := isGalois (cmRoot_sq ![5])
  exact IsGalois.of_algEquiv e

/-- **Non-vacuity witness (`K = ℚ(i, √5)`):** the biquadratic CM genus field `ℚ(i, √5)` is a
nontrivial degree-`4` Galois number field whose Galois group has exponent `2`, has `3` quadratic
subfields, and satisfies the analytic Dedekind zeta factorization and real residue product
identity. -/
theorem biquadratic_adjoin_I_sqrt_five_dedekindZeta_witness :
    Nontrivial (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) ∧
      finrank ℚ (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) = 4 ∧
      Monoid.exponent (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ) ≃ₐ[ℚ]
        adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) ∣ 2 ∧
      Nat.card {F : IntermediateField ℚ (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) //
        finrank ℚ F = 2} = 3 ∧
      (∀ s : ℂ, 1 < s.re →
        dedekindZeta (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) s * riemannZeta s ^ 2 =
          ∏ F : {F : IntermediateField ℚ (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) //
            finrank ℚ F = 2}, dedekindZeta F.1 s) ∧
      dedekindZeta_residue (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) =
        ∏ F : {F : IntermediateField ℚ (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) //
          finrank ℚ F = 2}, dedekindZeta_residue F.1 := by
  have hrange : ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ) = Set.range (cmRoot ![5]) := by
    ext z
    simp [range_cmRoot]
  have hKeq : adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ) =
      adjoin ℚ (Set.range (cmRoot ![5])) := congrArg (adjoin ℚ) hrange
  have hexp : Monoid.exponent (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ) ≃ₐ[ℚ]
      adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) ∣ 2 := by
    let e : adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ) ≃ₐ[ℚ]
        adjoin ℚ (Set.range (cmRoot ![5])) := IntermediateField.equivOfEq hKeq
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro σ
    have h2 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (aut_exponent_dvd_two (cmRoot_sq ![5])) (e.symm.trans (σ.trans e))
    ext x
    have hx := AlgEquiv.congr_fun h2 (e x)
    simpa [e, pow_two, AlgEquiv.mul_apply] using congrArg e.symm hx
  have hdeg : finrank ℚ (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) = 4 :=
    finrank_adjoin_I_sqrt_five
  refine ⟨inferInstance, hdeg, hexp, ?_, ?_, ?_⟩
  · rw [card_quadraticSubfield hexp, hdeg]
  · intro s hs
    exact dedekindZeta_mul_riemannZeta_sq_eq_prod_of_finrank_eq_four hexp hdeg hs
  · exact dedekindZeta_residue_eq_prod_dedekindZeta_residue hexp

/-- **Non-tautology witness (`Multiplicative (ZMod 4)`):** the cyclic group of order `4` is a
nontrivial finite abelian `2`-group whose exponent does not divide `2`. -/
theorem not_exponent_dvd_two_zmod_four_witness :
    Nontrivial (Multiplicative (ZMod 4)) ∧
      ¬ Monoid.exponent (Multiplicative (ZMod 4)) ∣ 2 := by
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
    have h01 := Multiplicative.ofAdd.injective h
    revert h01; decide⟩, fun hdvd ↦ ?_⟩
  have hpow := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hdvd (Multiplicative.ofAdd (1 : ZMod 4))
  have hadd : (2 : ℕ) • (1 : ZMod 4) = 0 := by
    simpa [ofAdd_nsmul] using congrArg Multiplicative.toAdd hpow
  revert hadd
  decide

end BiquadraticAndWitnesses

end TauCeti.Multiquadratic

end
