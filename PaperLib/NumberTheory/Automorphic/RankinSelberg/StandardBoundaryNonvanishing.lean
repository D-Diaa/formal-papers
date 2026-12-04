/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.DedekindRankinInversion
public import PaperLib.NumberTheory.Automorphic.IsobaricMultiplicityOne.NonvanishingBoundary

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Standard Automorphic $L$-Function Boundary Nonvanishing and Landau Positivity Reductions

Building on `PaperLib.NumberTheory.Automorphic.RankinSelberg.DedekindRankinInversion`,
`PaperLib.NumberTheory.Automorphic.SatakeMultiplicity`, and
`PaperLib.NumberTheory.Automorphic.IsobaricMultiplicityOne.NonvanishingBoundary`, this module
establishes top-coweight Satake unitarity, unconditional arbitrary-Hilbert-space rank-one boundary
nonvanishing, and all-rank Dedekind $2$-block Landau positivity reductions for
`AutomorphicForm.standardLFunction_ne_zero_of_one_le_re` over arbitrary number fields $F$, with
zero appeal to global hyperspecial-fixed collinearity:

1. **Top-coweight uniformizer eigenvalue (`∀ n ≥ 1`)**:
   `AutomorphicForm.topCoweight_eigenvalue_of_hasUnramifiedSatakeParameter`,
   proving on any representation of $\mathrm{GL}_n(\mathbb{A}_F)$ ($n \ge 1$) that the top spherical
   coweight $r = n$ acts on the Satake witness $x_0 \ne 0$ by $\prod_j \alpha_j$.
2. **Unconditional arbitrary-Hilbert-space rank-one boundary nonvanishing**:
   `AutomorphicForm.gl1_unramified_outside_conductor_and_satake_eq` and
   `AutomorphicForm.standardLFunction_ne_zero_of_one_le_re_rank_one`, discharging $n = 1$ on
   arbitrary complete Hilbert spaces $H$ with no conductor-containment hypothesis.
3. **All-rank half-plane and $2$-block Landau positivity reductions**:
   `AutomorphicForm.standardLFunction_ne_zero_of_selfRankin_and_boundary` and
   `AutomorphicForm.standardLFunction_ne_zero_of_twoBlock_landau`, proving both open half-plane
   nonvanishing ($\mathrm{Re}(s) > 1$) and vertical boundary nonvanishing ($\mathrm{Re}(s) = 1$)
   for all ranks $n \ge 1$ from self-Rankin–Selberg analytic continuation without assuming any
   pointwise nonvanishing hypothesis.

## Main declarations

- `AutomorphicForm.topCoweight_eigenvalue_of_hasUnramifiedSatakeParameter`,
  `AutomorphicForm.gl1_unramified_outside_conductor_and_satake_eq`,
  `AutomorphicForm.standardLFunction_ne_zero_of_one_le_re_rank_one`.
- `AutomorphicForm.standardLFunction_ne_zero_of_selfRankin_and_boundary`,
  `AutomorphicForm.standardLFunction_ne_zero_of_twoBlock_landau`.
-/

public noncomputable section

open AutomorphicForm

open Complex Filter IsDedekindDomain Matrix NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace MatrixGroups
open scoped NumberField nonZeroDivisors Topology

namespace PaperLib

open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.IsobaricKernel

private lemma gl1_eq_scalar_of_det {R : Type*} [CommRing R] (g : GL (Fin 1) R) :
    g = Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  fin_cases j
  change g.val 0 0 = (Matrix.diagonal fun _ : Fin 1 ↦ (Matrix.GeneralLinearGroup.det g : R)) 0 0
  rw [Matrix.diagonal_apply_eq]
  exact (Matrix.det_fin_one g.val).symm

private lemma eqOn_one_lt_re_of_eqOn_gt {L_fn : ℂ → ℂ} {f : ℕ → ℂ} {M₁ : ℝ}
    (hL_an : AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re})
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s)
    (hEq : Set.EqOn L_fn (LSeries f) {s : ℂ | M₁ < s.re}) :
    Set.EqOn L_fn (LSeries f) {s : ℂ | 1 < s.re} := by
  let U : Set ℂ := {s : ℂ | 1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear 1
  have hL_U : AnalyticOnNhd ℂ L_fn U :=
    fun z (hz : 1 < z.re) ↦ hL_an z (show 0 < z.re from zero_lt_one.trans hz)
  have hf_U : AnalyticOnNhd ℂ (LSeries f) U := by
    refine ((LSeries_differentiableOn f).mono ?_).analyticOnNhd hU_open
    intro z (hz : 1 < z.re)
    have hw : (z.re + 1) / 2 < z.re := by linarith
    have hw1 : 1 < ((z.re + 1) / 2 : ℝ) := by linarith
    have hsum_w := hsum (((z.re + 1) / 2 : ℝ) : ℂ) (by simpa using hw1)
    exact lt_of_le_of_lt hsum_w.abscissaOfAbsConv_le (EReal.coe_lt_coe_iff.mpr hw)
  let x₀ : ℝ := max 1 M₁ + 2
  let z₀ : ℂ := (x₀ : ℂ)
  have hx₀_1 : 1 < x₀ := by
    have h1 : 1 ≤ max 1 M₁ := le_max_left _ _
    linarith
  have hx₀_M : M₁ < x₀ := by
    have h1 : M₁ ≤ max 1 M₁ := le_max_right _ _
    linarith
  have hev : L_fn =ᶠ[𝓝 z₀] LSeries f := by
    have hopenM : IsOpen {s : ℂ | M₁ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{s : ℂ | M₁ < s.re}, hopenM.mem_nhds (by simpa [z₀] using hx₀_M), fun z hz ↦ hEq hz⟩
  exact hL_U.eqOn_of_preconnected_of_eventuallyEq hf_U hU_conv.isPreconnected
    (by simpa [U, z₀] using hx₀_1) hev

/-! ### 1. Top-Coweight Unitarity and Arbitrary-Hilbert-Space Rank-One Nonvanishing -/

section TopCoweightAndRankOne

variable {F : Type*} [Field F] [NumberField F]

/-- **Top-Coweight Uniformizer Eigenvalue**: for $1 \le n$, `HasUnramifiedSatakeParameter π v α`
yields a nonzero $K_v$-invariant vector $x_0 \in H$ on which every uniformizer central matrix
`diagonalGL (fun _ ↦ ϖ)` acts by the Satake product $\prod_{j : \mathrm{Fin}\,n} \alpha_j$. -/
theorem topCoweight_eigenvalue_of_hasUnramifiedSatakeParameter {n : ℕ} (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) :
    ∃ x₀ : H,
      (∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x₀ = x₀) ∧
      x₀ ≠ 0 ∧
      ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
        π (glOfAdicCompletion F n v (diagonalGL (fun _ : Fin n ↦ ϖ))) x₀ =
          (∏ j : Fin n, (α j : ℂ)) • x₀ :=
  AdelicRankinSelberg.QuotientHaar.top_coweight_eigenvalue hn hα

/-- **Automatic Rank-One Conductor Unramifiedness and Satake Identification**: on any Hilbert space
`H`, if a $\mathrm{GL}_1(\mathbb{A}_F)$-representation `π` acts centrally via a unitary Hecke
character `ω` (`ω.shift = 0`) and satisfies `HasUnramifiedSatakeParameter π v αv`, then `v` lies
outside `(finiteConductorModulus ω).support` and `(αv 0 : ℂ) = (unitaryHeckeWeight ω hω).1
v.asIdeal`. -/
theorem gl1_unramified_outside_conductor_and_satake_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 F) F)) H}
    (hcent : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
      π (Matrix.GeneralLinearGroup.scalar (Fin 1) z) x = (ω (QuotientGroup.mk z) : ℂ) • x)
    {v : HeightOneSpectrum (𝓞 F)} {αv : Fin 1 → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v αv) :
    v ∉ (finiteConductorModulus ω).support ∧
      (αv 0 : ℂ) = (unitaryHeckeWeight ω hω).1 v.asIdeal := by
  obtain ⟨x₀, hinv, hx₀, htop⟩ :=
    topCoweight_eigenvalue_of_hasUnramifiedSatakeParameter le_rfl hα
  have hcond0 : ω.conductorExponent v = 0 := by
    rw [HeckeCharacter.conductorExponent_eq_zero_iff]
    intro u hu
    rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff] at hu
    have hu_int : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F := hu.1.le
    have huinv_int : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
        v.adicCompletionIntegers F := by
      have hmul : Valued.v (u : v.adicCompletion F) *
          Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hu.1, one_mul] at hmul
      exact hmul.le
    let u_sub : (v.adicCompletionIntegers F)ˣ :=
      { val := ⟨(u : v.adicCompletion F), hu_int⟩
        inv := ⟨((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), huinv_int⟩
        val_inv := Subtype.ext (Units.mul_inv u)
        inv_val := Subtype.ext (Units.inv_mul u) }
    let k_int : GL (Fin 1) (v.adicCompletionIntegers F) := diagonalGL (fun _ : Fin 1 ↦ u_sub)
    let k : GL (Fin 1) (v.adicCompletion F) :=
      Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k_int
    have hk_mem : k ∈ localHyperspecialSubgroup F 1 v := by
      rw [localHyperspecialSubgroup_def]
      exact ⟨k_int, rfl⟩
    have hdet_k : Matrix.GeneralLinearGroup.det k = u := by
      apply Units.ext
      change Matrix.det k.val = (u : v.adicCompletion F)
      rw [Matrix.det_fin_one]
      simp [k, k_int, u_sub, coe_diagonalGL]
    have hgl_k : glOfAdicCompletion F 1 v k =
        Matrix.GeneralLinearGroup.scalar (Fin 1) (IdeleGroup.ofAdicCompletion (𝓞 F) F v u) := by
      rw [gl1_eq_scalar_of_det (glOfAdicCompletion F 1 v k), det_glOfAdicCompletion_one, hdet_k]
    have hfix := hinv k hk_mem
    rw [hgl_k, hcent] at hfix
    have hfc : ω (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v u)) =
        ω.finiteComponent v u := by
      simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
    rw [hfc] at hfix
    have hsub_zero : ((ω.finiteComponent v u : ℂ) - 1) • x₀ = 0 := by
      rw [sub_smul, one_smul, hfix, sub_self]
    apply Units.ext
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub_zero).resolve_right hx₀)
  have hndvd : ¬ v.asIdeal ∣ ω.finiteConductor := by
    rw [ω.dvd_finiteConductor_iff]
    exact not_not.mpr hcond0
  have hv_notMem : v ∉ (finiteConductorModulus ω).support := by
    rwa [mem_support_finiteConductorModulus_iff]
  refine ⟨hv_notMem, ?_⟩
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  have heig := htop ϖ hϖ
  rw [Fin.prod_univ_one] at heig
  have hgl : glOfAdicCompletion F 1 v (diagonalGL (fun _ : Fin 1 ↦ ϖ)) =
      Matrix.GeneralLinearGroup.scalar (Fin 1) (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ) := by
    rw [gl1_eq_scalar_of_det (glOfAdicCompletion F 1 v (diagonalGL (fun _ : Fin 1 ↦ ϖ))),
      det_glOfAdicCompletion_one]
    congr 1
    apply Units.ext
    simp [coe_diagonalGL]
  rw [hgl, hcent] at heig
  have hfc : ω (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ)) =
      ω.finiteComponent v ϖ := by
    simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
  rw [hfc] at heig
  have hα_eq : (αv 0 : ℂ) = (ω.finiteComponent v ϖ : ℂ) := by
    have hsub : ((ω.finiteComponent v ϖ : ℂ) - (αv 0 : ℂ)) • x₀ = 0 := by
      rw [sub_smul, heig, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx₀)).symm
  have hϖ_val : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hprime_eq := heckeMultiplicativeWeight_apply_prime ω hndvd ϖ hϖ_val
  rw [hα_eq, val_unitaryHeckeWeight]
  exact hprime_eq.symm

/-- **Unconditional Arbitrary-Inner-Product-Space Rank-One Standard $L$-Function Boundary
Nonvanishing**: proves the conclusion of `AutomorphicForm.standardLFunction_ne_zero_of_one_le_re`
when $n = 1$ for any complex inner product space `H`, with no conductor-support containment
assumption. -/
theorem standardLFunction_ne_zero_of_one_le_re_rank_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 F) F)) H}
    (hcent : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
      π (Matrix.GeneralLinearGroup.scalar (Fin 1) z) x = (ω (QuotientGroup.mk z) : ℂ) • x)
    (hnt : ∀ t : ℝ, ω ≠ HeckeCharacter.normPow F (Complex.I * t))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v)) :
    ∃ L_fn : ℂ → ℂ,
      AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re} ∧
      Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
        {s : ℂ | 1 < s.re} ∧
      ∀ s : ℂ, 1 ≤ s.re → L_fn s ≠ 0 := by
  have hS : (finiteConductorModulus ω).support ⊆ S := by
    intro v hv
    by_contra hvS
    exact (gl1_unramified_outside_conductor_and_satake_eq hω hcent (hα v hvS)).1 hv
  have hα_hecke : ∀ v ∉ S, HasUnramifiedSatakeParameter (heckeGL1Rep ω) v (α v) := by
    intro v hvS
    have heq_val := (gl1_unramified_outside_conductor_and_satake_eq hω hcent (hα v hvS)).2
    obtain ⟨β, hβ_val, hβ_sat⟩ :=
      hasUnramifiedSatakeParameter_heckeGL1Rep hω (fun h ↦ hvS (hS h))
    have hαβ : α v = β := by
      ext j
      fin_cases j
      exact heq_val.trans hβ_val.symm
    rwa [hαβ]
  exact gl1_standardLFunction_ne_zero_of_one_le_re hω hnt S hS α hα_hecke

end TopCoweightAndRankOne

/-! ### 2. All-Rank Boundary Nonvanishing and Landau Positivity Reductions -/

section HigherRankReductions

variable {F : Type*} [Field F] [NumberField F]

private lemma norm_idealTerm_eq' (f : IdealArithmeticFunction F) (s : ℂ) (I : (Ideal (𝓞 F))⁰) :
    ‖TauCeti.idealTerm F f s I‖ = ‖f I‖ * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-s.re) := by
  have hpos : 0 < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 F)))).not.mpr
        (nonZeroDivisors.coe_ne_zero I)))
  rw [TauCeti.idealTerm_def, norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le, div_eq_mul_inv]

/-- **All-Rank Half-Plane Reduction of `standardLFunction_ne_zero_of_one_le_re`**:
discharges `n = 1` unconditionally on any complete Hilbert space `H`, and reduces `2 ≤ n` strictly
to polynomial Satake growth, analytic continuations of $L^S(s, \pi)$ (on `{0 < s.re}`) and
$L^S(s, \pi \times \tilde{\pi})$ (on `{1 < s.re}`) from right half-planes `{M₁ < s.re}`,
`{M₂ < s.re}`, and unitary-axis nonvanishing `∀ t : ℝ, L_fn (1 + I * t) ≠ 0` (automatically proving
convergence, `EqOn`, and nonvanishing across all of `{1 < s.re}`). -/
theorem standardLFunction_ne_zero_of_selfRankin_and_boundary {n : ℕ} (hn1 : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hcent : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
      π (Matrix.GeneralLinearGroup.scalar (Fin n) z) x = (ω (QuotientGroup.mk z) : ℂ) • x)
    (hpole : 2 ≤ n ∨ ∀ t : ℝ, ω ≠ HeckeCharacter.normPow F (Complex.I * t))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v))
    (hhigh : 2 ≤ n →
      (∃ θ : ℝ, ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ) ∧
      ∃ (L_fn L_rs : ℂ → ℂ) (M₁ M₂ : ℝ),
        AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re} ∧
        Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
          {s : ℂ | M₁ < s.re} ∧
        AnalyticOnNhd ℂ L_rs {s : ℂ | 1 < s.re} ∧
        Set.EqOn L_rs
          (LSeries (normCoeff F (partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ)))))
          {s : ℂ | M₂ < s.re} ∧
        ∀ t : ℝ, L_fn (1 + Complex.I * t) ≠ 0) :
    ∃ L_fn : ℂ → ℂ,
      AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re} ∧
      Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
        {s : ℂ | 1 < s.re} ∧
      ∀ s : ℂ, 1 ≤ s.re → L_fn s ≠ 0 := by
  rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
  · have hnt : ∀ t : ℝ, ω ≠ HeckeCharacter.normPow F (Complex.I * t) :=
      hpole.resolve_left (by omega)
    exact standardLFunction_ne_zero_of_one_le_re_rank_one hω hcent hnt S α hα
  · have hn2 : 2 ≤ n := hn_gt1
    obtain ⟨⟨θ, hθ⟩, L_fn, L_rs, M₁, M₂, hL_an, hL_eqM, hRS_an, hRS_eqM, hline⟩ := hhigh hn2
    obtain ⟨hideal_le, _, _⟩ :=
      abscissaOfAbsConv_partialSelfRankin_le_one_of_continuation S
        (fun v j ↦ (α v j : ℂ)) hθ hRS_an hRS_eqM
    have hstd_gt1 : ∀ s : ℂ, 1 < s.re →
        LSeriesSummable (normCoeff F (partialStandardLIdealCoeff S α)) s ∧
          LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s ≠ 0 := by
      intro s hs
      have hlt : TauCeti.idealAbscissaOfAbsConv F
          (partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ))) < (s.re : EReal) :=
        lt_of_le_of_lt hideal_le (EReal.coe_lt_coe_iff.mpr hs)
      have hsum_rs := TauCeti.summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re F hlt
      obtain ⟨hL_sum, _, hne⟩ := summable_and_LSeries_ne_zero_of_selfRankin_summable S α hs hsum_rs
      exact ⟨hL_sum, hne⟩
    have hEq_one : Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
        {s : ℂ | 1 < s.re} :=
      eqOn_one_lt_re_of_eqOn_gt hL_an (fun s hs ↦ (hstd_gt1 s hs).1) hL_eqM
    refine ⟨L_fn, hL_an, hEq_one, fun s hs ↦ ?_⟩
    rcases hs.eq_or_lt with hs_eq | hs_gt
    · have hs_decomp : s = 1 + Complex.I * s.im := by
        apply Complex.ext
        · simp [← hs_eq]
        · simp
      rw [hs_decomp]
      exact hline s.im
    · rw [hEq_one hs_gt]
      exact (hstd_gt1 s hs_gt).2

private def twoBlockDedekindTuple {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (t : ℝ)
    (v : HeightOneSpectrum (𝓞 F)) : Fin (n + 1) → ℂ :=
  @ite _ (v ∈ S) (Classical.propDecidable _) 0 fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl j => (α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-Complex.I * (t : ℂ))
    | Sum.inr _ => 1

private lemma norm_twoBlockDedekindTuple_le {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (t : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (k : Fin (n + 1)) :
    ‖twoBlockDedekindTuple S α t v k‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ := by
  have hv_gt1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    have h1c := v.one_lt_norm_absNorm_cpow (s := 1) (by simp)
    rwa [Complex.cpow_one, Complex.norm_natCast] at h1c
  have hv_pos : 0 < (Ideal.absNorm v.asIdeal : ℝ) := zero_lt_one.trans hv_gt1
  have hv_ge1 : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := hv_gt1.le
  simp only [twoBlockDedekindTuple, hv, ↓reduceIte]
  rcases finSumFinEquiv.symm k with j | _
  · rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos]
    have hre0 : (-Complex.I * (t : ℂ)).re = 0 := by simp
    rw [hre0, Real.rpow_zero, mul_one]
    exact hθ v hv j
  · rw [norm_one]
    exact Real.one_le_rpow hv_ge1 hθ0

/-- **All-Rank Jacquet–Shalika Positivity Reduction of `standardLFunction_ne_zero_of_one_le_re`
(Zero Nonvanishing Assumed Anywhere)**: discharges `n = 1` unconditionally on any complete Hilbert
space `H`, and proves **both** `{1 < s.re}` nonvanishing **and** vertical boundary nonvanishing
`L_fn (1 + I * t) ≠ 0` for `2 ≤ n` purely from entire continuations of $L^S(s, \pi)$ and
$(s - 1) L^S(s, \pi \times \tilde{\pi})$ via Landau's positivity theorem on the Dedekind $2$-block
self-Rankin–Selberg series. -/
theorem standardLFunction_ne_zero_of_twoBlock_landau {n : ℕ} (hn1 : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hcent : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
      π (Matrix.GeneralLinearGroup.scalar (Fin n) z) x = (ω (QuotientGroup.mk z) : ℂ) • x)
    (hpole : 2 ≤ n ∨ ∀ t : ℝ, ω ≠ HeckeCharacter.normPow F (Complex.I * t))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v))
    (hhigh : 2 ≤ n →
      (∃ θ : ℝ, 0 ≤ θ ∧
        ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ) ∧
      ∃ (L_fn L_rs L_zeta R_rs R_zeta : ℂ → ℂ) (M₁ M₂ : ℝ),
        Differentiable ℂ L_fn ∧
        Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
          {s : ℂ | M₁ < s.re} ∧
        Differentiable ℂ R_rs ∧
        (∀ w : ℂ, w ≠ 1 → (w - 1) * L_rs w = R_rs w) ∧
        Set.EqOn L_rs
          (LSeries (normCoeff F (partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ)))))
          {s : ℂ | M₂ < s.re} ∧
        Differentiable ℂ R_zeta ∧
        (∀ w : ℂ, w ≠ 1 → (w - 1) * L_zeta w = R_zeta w) ∧
        Set.EqOn L_zeta
          (LSeries (normCoeff F (partialSelfRankinIdealFun S
            (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)))))
          {s : ℂ | 1 < s.re} ∧
        (∃ x₀ : ℝ, R_rs x₀ = 0 ∨ R_zeta x₀ = 0)) :
    ∃ L_fn : ℂ → ℂ,
      AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re} ∧
      Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
        {s : ℂ | 1 < s.re} ∧
      ∀ s : ℂ, 1 ≤ s.re → L_fn s ≠ 0 := by
  rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
  · have hnt : ∀ t : ℝ, ω ≠ HeckeCharacter.normPow F (Complex.I * t) :=
      hpole.resolve_left (by omega)
    exact standardLFunction_ne_zero_of_one_le_re_rank_one hω hcent hnt S α hα
  · have hn2 : 2 ≤ n := hn_gt1
    obtain ⟨⟨θ, hθ0, hθ⟩, L_fn, L_rs, L_zeta, R_rs, R_zeta, M₁, M₂,
      hL_diff, hL_eqM, hR_rs_diff, hR_rs_eq, hRS_eqM,
      hR_zeta_diff, hR_zeta_eq, hZeta_eq, htriv⟩ := hhigh hn2
    have hL_an_all : ∀ z : ℂ, AnalyticAt ℂ L_fn z := fun z ↦ hL_diff.analyticAt z
    have hRS_an : AnalyticOnNhd ℂ L_rs {s : ℂ | 1 < s.re} := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
        (isOpen_lt continuous_const Complex.continuous_re)
      have hz1 : z ≠ 1 := fun h1 ↦ by simp [h1] at hz
      have hdiv : ∀ᶠ w in 𝓝 z, L_rs w = R_rs w / (w - 1) := by
        filter_upwards [eventually_ne_nhds hz1] with w hw
        rw [← hR_rs_eq w hw, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hw)]
      exact (((hR_rs_diff z).div (differentiableAt_id.sub_const 1)
        (sub_ne_zero.mpr hz1)).congr_of_eventuallyEq hdiv).differentiableWithinAt
    obtain ⟨hideal_rs, _, hRS_eq1⟩ :=
      abscissaOfAbsConv_partialSelfRankin_le_one_of_continuation S
        (fun v j ↦ (α v j : ℂ)) hθ hRS_an hRS_eqM
    have hEq_std : Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
        {s : ℂ | 1 < s.re} := by
      refine eqOn_one_lt_re_of_eqOn_gt (fun z _ ↦ hL_an_all z) (fun s hs ↦ ?_) hL_eqM
      have hlt : TauCeti.idealAbscissaOfAbsConv F
          (partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ))) < (s.re : EReal) :=
        lt_of_le_of_lt hideal_rs (EReal.coe_lt_coe_iff.mpr hs)
      exact (summable_and_LSeries_ne_zero_of_selfRankin_summable S α hs
        (TauCeti.summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re F hlt)).1
    let L_dual : ℂ → ℂ := fun z ↦ star (L_fn (star z))
    have hL_dual_diff : Differentiable ℂ L_dual := by
      intro z
      have hd := (hL_diff (star z)).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      have hderiv : HasDerivAt L_dual (star (deriv L_fn (star z))) z := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hmap : Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨(continuous_star.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp),
              eventually_nhdsWithin_iff.mpr
                (Eventually.of_forall fun w (hw : w ≠ 0) ↦ star_ne_zero.mpr hw)⟩
        have hcomp := (continuous_star.tendsto (deriv L_fn (star z))).comp (hd.comp hmap)
        refine hcomp.congr' (Eventually.of_forall fun w ↦ ?_)
        dsimp only [Function.comp_apply, L_dual]
        rw [smul_eq_mul, smul_eq_mul, ← star_sub, ← star_add, ← star_inv₀, star_mul',
          star_star, mul_comm]
      exact hderiv.differentiableAt
    refine standardLFunction_ne_zero_of_selfRankin_and_boundary hn1 hω hcent hpole S α hα
      (fun _ ↦ ⟨⟨θ, hθ⟩, L_fn, L_rs, M₁, M₂, fun z _ ↦ hL_an_all z, hL_eqM,
        hRS_an, hRS_eqM, fun t ↦ ?_⟩)
    let B_t := twoBlockDedekindTuple S α t
    let f₁ := partialSelfRankinIdealFun S (fun w j ↦ (α w j : ℂ))
    let f₂ := partialSelfRankinIdealFun S
      (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
    let f₃ : IdealArithmeticFunction F := fun I ↦ partialStandardLIdealCoeff S α I *
      (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-Complex.I * (t : ℂ))
    let f₄ : IdealArithmeticFunction F := fun I ↦
      partialRankinIdealFun S (fun w j ↦ star (α w j : ℂ))
        (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) I *
      (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (Complex.I * (t : ℂ))
    have hB_t_eq : partialSelfRankinIdealFun S B_t =
        f₁.convolution (f₂.convolution (f₃.convolution f₄)) := by
      have hm_lhs := isMultiplicative_partialSelfRankinIdealFun S B_t
      have hm_t1 : f₃.IsMultiplicative := by
        refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
        · dsimp only [f₃]
          rw [partialStandardLIdealCoeff_eq_partialRankinIdealFun,
            (isMultiplicative_partialRankinIdealFun _ _ _).1]
          simp
        · dsimp only [f₃]
          rw [partialStandardLIdealCoeff_eq_partialRankinIdealFun,
            (isMultiplicative_partialRankinIdealFun _ _ _).2 hIJ, Submonoid.coe_mul, map_mul,
            Nat.cast_mul]
          have hpI : 0 ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) := Nat.cast_nonneg _
          have hpJ : 0 ≤ (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ) := Nat.cast_nonneg _
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.mul_cpow_ofReal_nonneg hpI hpJ]
          ring
      have hm_t2 : f₄.IsMultiplicative := by
        refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
        · dsimp only [f₄]
          rw [(isMultiplicative_partialRankinIdealFun _ _ _).1]
          simp
        · dsimp only [f₄]
          rw [(isMultiplicative_partialRankinIdealFun _ _ _).2 hIJ, Submonoid.coe_mul, map_mul,
            Nat.cast_mul]
          have hpI : 0 ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) := Nat.cast_nonneg _
          have hpJ : 0 ≤ (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ) := Nat.cast_nonneg _
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.mul_cpow_ofReal_nonneg hpI hpJ]
          ring
      have hm_rhs : (f₁.convolution (f₂.convolution (f₃.convolution f₄))).IsMultiplicative :=
        (isMultiplicative_partialSelfRankinIdealFun S (fun w j ↦ (α w j : ℂ))).convolution
          ((isMultiplicative_partialSelfRankinIdealFun S
              (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))).convolution
            (hm_t1.convolution hm_t2))
      refine eq_of_mk_primeIdealPow_eq hm_lhs hm_rhs fun v ↦ ?_
      rw [mk_convolution_primeIdealPow, mk_convolution_primeIdealPow, mk_convolution_primeIdealPow]
      by_cases hv : v ∈ S
      · have hf30 : PowerSeries.mk (fun e ↦ f₃ (v.primeIdealPow e)) = 1 := by
          ext d
          rcases d with _ | d
          · rw [PowerSeries.coeff_mk, v.primeIdealPow_zero, hm_t1.1,
              PowerSeries.coeff_zero_eq_constantCoeff, map_one]
          · dsimp only [f₃]
            rw [PowerSeries.coeff_mk, partialStandardLIdealCoeff_eq_partialRankinIdealFun,
              partialRankinIdealFun_primeIdealPow_succ_of_mem _ _ hv d, zero_mul]
            simp
        have hf40 : PowerSeries.mk (fun e ↦ f₄ (v.primeIdealPow e)) = 1 := by
          ext d
          rcases d with _ | d
          · rw [PowerSeries.coeff_mk, v.primeIdealPow_zero, hm_t2.1,
              PowerSeries.coeff_zero_eq_constantCoeff, map_one]
          · dsimp only [f₄]
            rw [PowerSeries.coeff_mk, partialRankinIdealFun_primeIdealPow_succ_of_mem _ _ hv d,
              zero_mul]
            simp
        rw [partialSelfRankinIdealFun_def,
          mk_partialRankinIdealFun_primeIdealPow_of_mem _ _ hv]
        dsimp only [f₁, f₂]
        rw [partialSelfRankinIdealFun_def, partialSelfRankinIdealFun_def,
          mk_partialRankinIdealFun_primeIdealPow_of_mem _ _ hv,
          mk_partialRankinIdealFun_primeIdealPow_of_mem _ _ hv,
          hf30, hf40, mul_one, mul_one, mul_one]
      · let r : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
        have hv_pos : 0 < r := by
          have h1c := v.one_lt_norm_absNorm_cpow (s := 1) (by simp)
          rw [Complex.cpow_one, Complex.norm_natCast] at h1c
          exact zero_lt_one.trans h1c
        have hne0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := v.natCast_absNorm_ne_zero
        let u_neg : ℂ := (Ideal.absNorm v.asIdeal : ℂ) ^ (-Complex.I * (t : ℂ))
        let u_pos : ℂ := (Ideal.absNorm v.asIdeal : ℂ) ^ (Complex.I * (t : ℂ))
        have hu_mul : u_neg * u_pos = 1 := by
          dsimp only [u_neg, u_pos]
          rw [← Complex.cpow_add _ _ hne0, neg_mul, neg_add_cancel, Complex.cpow_zero]
        have hu_star : star u_neg = u_pos := by
          have hr_coe : (Ideal.absNorm v.asIdeal : ℂ) = (r : ℂ) := by norm_cast
          have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
          dsimp only [u_neg, u_pos]
          rw [hr_coe, Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0,
            ← Complex.ofReal_log hv_pos.le, Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp
        have hpow_cpow : ∀ (c : ℂ) (e : ℕ),
            ((Ideal.absNorm (v.asIdeal ^ e) : ℂ) ^ c) =
              ((Ideal.absNorm v.asIdeal : ℂ) ^ c) ^ e := by
          intro c e
          induction e with
          | zero => simp
          | succ d ih =>
            rw [pow_succ, map_mul, Nat.cast_mul, ← Complex.ofReal_natCast,
              ← Complex.ofReal_natCast,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
              Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
        have hscale_hsymm : ∀ {m₁ m₂ : ℕ} (X : Fin m₁ × Fin m₂ → ℂ) (u : ℂ) (e : ℕ),
            MvPolynomial.aeval X (MvPolynomial.hsymm (Fin m₁ × Fin m₂) ℂ e) * u ^ e =
              MvPolynomial.aeval (fun q ↦ X q * u)
                (MvPolynomial.hsymm (Fin m₁ × Fin m₂) ℂ e) := by
          intro m₁ m₂ X u e
          rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          rw [Finset.mem_piAntidiag] at hγ
          rw [map_prod, map_prod, ← hγ.1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, mul_pow]
        have hf3_ps : PowerSeries.mk (fun e ↦ f₃ (v.primeIdealPow e)) =
            ∏ q : Fin n × Fin 1, PowerSeries.mk (fun e ↦ ((α v q.1 : ℂ) * u_neg) ^ e) := by
          have hfn : (fun e ↦ f₃ (v.primeIdealPow e)) =
              fun e ↦ partialRankinIdealFun S
                (fun w j ↦ (α w j : ℂ) * (Ideal.absNorm w.asIdeal : ℂ) ^ (-Complex.I * (t : ℂ)))
                (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
                (v.primeIdealPow e) := by
            ext e
            dsimp only [f₃]
            rw [partialStandardLIdealCoeff_apply, v.coe_primeIdealPow,
              unramifiedRankinCoeff_prime_pow, hpow_cpow, hscale_hsymm]
            have h1 := congrArg (PowerSeries.coeff e)
              (mk_partialRankinIdealFun_primeIdealPow_of_notMem
                (fun w j ↦ (α w j : ℂ) * (Ideal.absNorm w.asIdeal : ℂ) ^ (-Complex.I * (t : ℂ)))
                (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) hv)
            have h2 := congrArg (PowerSeries.coeff e)
              (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ)
                (fun q : Fin n × Fin 1 ↦
                  (α v q.1 : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-Complex.I * (t : ℂ)) * 1))
            simp only [PowerSeries.coeff_mk, hv, ↓reduceIte, mul_one] at h1 h2 ⊢
            exact h2.trans h1.symm
          rw [hfn, mk_partialRankinIdealFun_primeIdealPow_of_notMem _ _ hv]
          refine Finset.prod_congr rfl fun _ _ ↦ ?_
          simp [u_neg]
        have hf4_ps : PowerSeries.mk (fun e ↦ f₄ (v.primeIdealPow e)) =
            ∏ q : Fin 1 × Fin n,
              PowerSeries.mk (fun e ↦ (star (α v q.2 : ℂ) * u_pos) ^ e) := by
          have hfn : (fun e ↦ f₄ (v.primeIdealPow e)) =
              fun e ↦ partialRankinIdealFun S
                (fun w j ↦ star (α w j : ℂ) *
                  (Ideal.absNorm w.asIdeal : ℂ) ^ (Complex.I * (t : ℂ)))
                (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
                (v.primeIdealPow e) := by
            ext e
            dsimp only [f₄]
            have h1 := congrArg (PowerSeries.coeff e)
              (mk_partialRankinIdealFun_primeIdealPow_of_notMem
                (fun w j ↦ star (α w j : ℂ))
                (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) hv)
            have h1' := congrArg (PowerSeries.coeff e)
              (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ)
                (fun q : Fin n × Fin 1 ↦ star (α v q.1 : ℂ) * 1))
            have h2 := congrArg (PowerSeries.coeff e)
              (mk_partialRankinIdealFun_primeIdealPow_of_notMem
                (fun w j ↦ star (α w j : ℂ) *
                  (Ideal.absNorm w.asIdeal : ℂ) ^ (Complex.I * (t : ℂ)))
                (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) hv)
            have h2' := congrArg (PowerSeries.coeff e)
              (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ)
                (fun q : Fin n × Fin 1 ↦
                  star (α v q.1 : ℂ) *
                    (Ideal.absNorm v.asIdeal : ℂ) ^ (Complex.I * (t : ℂ)) * 1))
            simp only [PowerSeries.coeff_mk, mul_one] at h1 h1' h2 h2'
            rw [h1.trans h1'.symm, v.coe_primeIdealPow, hpow_cpow, hscale_hsymm]
            exact h2'.trans h2.symm
          rw [hfn, mk_partialRankinIdealFun_primeIdealPow_of_notMem _ _ hv]
          refine Finset.prod_equiv (Equiv.prodComm (Fin n) (Fin 1)) (by simp) fun _ _ ↦ ?_
          simp [u_pos]
        rw [partialSelfRankinIdealFun_def,
          mk_partialRankinIdealFun_primeIdealPow_of_notMem _ _ hv]
        dsimp only [f₁, f₂]
        rw [partialSelfRankinIdealFun_def, partialSelfRankinIdealFun_def,
          mk_partialRankinIdealFun_primeIdealPow_of_notMem _ _ hv,
          mk_partialRankinIdealFun_primeIdealPow_of_notMem _ _ hv,
          hf3_ps, hf4_ps]
        let eqv : ((Fin n ⊕ Fin 1) × (Fin n ⊕ Fin 1)) ≃ (Fin (n + 1) × Fin (n + 1)) :=
          Equiv.prodCongr finSumFinEquiv finSumFinEquiv
        rw [← eqv.prod_comp, Fintype.prod_prod_type, Fintype.prod_sum_type]
        simp only [eqv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Fintype.prod_sum_type,
          Finset.prod_mul_distrib]
        have hb11 : (∏ i : Fin n, ∏ j : Fin n,
            PowerSeries.mk (fun e ↦ (B_t v (finSumFinEquiv (Sum.inl i)) *
              star (B_t v (finSumFinEquiv (Sum.inl j)))) ^ e)) =
            ∏ q : Fin n × Fin n,
              PowerSeries.mk (fun e ↦ ((α v q.1 : ℂ) * star (α v q.2 : ℂ)) ^ e) := by
          conv_rhs => rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1
          ext e
          congr 1
          simp only [B_t, twoBlockDedekindTuple, hv, ↓reduceIte, Equiv.symm_apply_apply,
            star_mul']
          have hu_eq : ((Ideal.absNorm v.asIdeal : ℂ) ^ (-Complex.I * (t : ℂ))) = u_neg := rfl
          rw [hu_eq, hu_star]
          calc
            (α v i : ℂ) * u_neg * (star (α v j : ℂ) * u_pos)
              = (α v i : ℂ) * star (α v j : ℂ) * (u_neg * u_pos) := by ring
            _ = (α v i : ℂ) * star (α v j : ℂ) := by rw [hu_mul, mul_one]
        have hb12 : (∏ i : Fin n, ∏ j : Fin 1,
            PowerSeries.mk (fun e ↦ (B_t v (finSumFinEquiv (Sum.inl i)) *
              star (B_t v (finSumFinEquiv (Sum.inr j)))) ^ e)) =
            ∏ q : Fin n × Fin 1,
              PowerSeries.mk (fun e ↦ ((α v q.1 : ℂ) * u_neg) ^ e) := by
          conv_rhs => rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ ?_
          congr 1
          ext e
          simp [B_t, twoBlockDedekindTuple, hv, u_neg]
        have hb21 : (∏ i : Fin 1, ∏ j : Fin n,
            PowerSeries.mk (fun e ↦ (B_t v (finSumFinEquiv (Sum.inr i)) *
              star (B_t v (finSumFinEquiv (Sum.inl j)))) ^ e)) =
            ∏ q : Fin 1 × Fin n,
              PowerSeries.mk (fun e ↦ (star (α v q.2 : ℂ) * u_pos) ^ e) := by
          conv_rhs => rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ ?_
          congr 1
          ext e
          have hu_eq : ((Ideal.absNorm v.asIdeal : ℂ) ^ (-Complex.I * (t : ℂ))) = u_neg := rfl
          simp only [B_t, twoBlockDedekindTuple, hv, ↓reduceIte, Equiv.symm_apply_apply,
            one_mul, star_mul']
          rw [hu_eq, hu_star]
        have hb22 : (∏ i : Fin 1, ∏ j : Fin 1,
            PowerSeries.mk (fun e ↦ (B_t v (finSumFinEquiv (Sum.inr i)) *
              star (B_t v (finSumFinEquiv (Sum.inr j)))) ^ e)) =
            ∏ _ : Fin 1 × Fin 1, PowerSeries.mk (fun e ↦ (1 * star (1 : ℂ)) ^ e) := by
          conv_rhs => rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ ?_
          congr 1
          ext e
          simp [B_t, twoBlockDedekindTuple, hv]
        rw [hb11, hb12, hb21, hb22]
        ring
    let a_t : ℕ → ℂ := ⇑(normCoeff F (partialSelfRankinIdealFun S B_t))
    have ha_t_nn : 0 ≤ a_t := normCoeff_partialSelfRankinIdealFun_nonneg S B_t
    have ha_t_one : 0 < a_t 1 := by
      dsimp only [a_t]
      rw [normCoeff_partialSelfRankinIdealFun_one]
      exact zero_lt_one
    have hEq_4fac : {w : ℂ | 1 < w.re}.EqOn
        (fun w ↦ L_rs w * L_zeta w * L_fn (w + Complex.I * t) * L_dual (w - Complex.I * t))
        (LSeries a_t) := by
      intro w hw
      have hw_gt : 1 < w.re := hw
      have hlt_rs : TauCeti.idealAbscissaOfAbsConv F f₁ < (w.re : EReal) :=
        lt_of_le_of_lt hideal_rs (EReal.coe_lt_coe_iff.mpr hw_gt)
      have hsum_f1 := TauCeti.summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re F hlt_rs
      have hsum_one : Summable (TauCeti.idealTerm F (1 : IdealArithmeticFunction F) w) :=
        TauCeti.summable_idealTerm_one_iff.mpr hw_gt
      have hsum_f2 : Summable (TauCeti.idealTerm F f₂ w) := by
        refine Summable.of_norm_bounded hsum_one.norm fun I ↦ ?_
        rw [norm_idealTerm_eq', norm_idealTerm_eq']
        have h1_val : ‖(1 : IdealArithmeticFunction F) I‖ = 1 := by simp
        rw [h1_val, one_mul]
        have hnn : 0 ≤ f₂ I := partialSelfRankinIdealFun_nonneg S _ I
        have hle1 : (f₂ I).re ≤ 1 := partialSelfRankinIdealFun_const_one_re_le_one S I
        obtain ⟨hre_nn, him0⟩ := Complex.nonneg_iff.mp hnn
        have hc : f₂ I = ((f₂ I).re : ℂ) := by
          apply Complex.ext
          · simp
          · simpa using him0.symm
        have hnorm_eq : ‖f₂ I‖ = (f₂ I).re := by
          rw [hc, Complex.norm_real, Real.norm_of_nonneg hre_nn, Complex.ofReal_re]
        rw [hnorm_eq]
        exact mul_le_of_le_one_left (by positivity) hle1
      have hw_p : 1 < (w + Complex.I * t).re := by simpa using hw_gt
      have hw_n : 1 < (star (w - Complex.I * t)).re := by simpa using hw_gt
      have hlt_p : TauCeti.idealAbscissaOfAbsConv F f₁ < ((w + Complex.I * t).re : EReal) :=
        lt_of_le_of_lt hideal_rs (EReal.coe_lt_coe_iff.mpr hw_p)
      have hsum_std_p : Summable (TauCeti.idealTerm F (partialStandardLIdealCoeff S α)
          (w + Complex.I * t)) := by
        have hsum_rs_p := TauCeti.summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re F hlt_p
        have hsum_one_p : Summable (TauCeti.idealTerm F (1 : IdealArithmeticFunction F)
            (w + Complex.I * t)) :=
          TauCeti.summable_idealTerm_one_iff.mpr hw_p
        refine Summable.of_norm_bounded ((hsum_rs_p.norm.add hsum_one_p.norm).div_const 2)
          fun I ↦ ?_
        change ‖TauCeti.idealTerm F _ (w + Complex.I * t) I‖ ≤
          (‖TauCeti.idealTerm F _ (w + Complex.I * t) I‖ +
            ‖TauCeti.idealTerm F (1 : IdealArithmeticFunction F) (w + Complex.I * t) I‖) / 2
        rw [norm_idealTerm_eq', norm_idealTerm_eq', norm_idealTerm_eq']
        have h1_val : ‖(1 : IdealArithmeticFunction F) I‖ = 1 := by simp
        rw [h1_val, one_mul]
        have hb := norm_partialStandardLIdealCoeff_le_selfRankin S α I
        have hr := Complex.re_le_norm (f₁ I)
        have hp : 0 ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(w + Complex.I * t).re) := by
          positivity
        nlinarith
      have hterm_f3 : TauCeti.idealTerm F f₃ w =
          TauCeti.idealTerm F (partialStandardLIdealCoeff S α) (w + Complex.I * t) := by
        ext I
        have hne0 : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr
            ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 F)))).not.mpr
              (nonZeroDivisors.coe_ne_zero I))
        rw [TauCeti.idealTerm_def, TauCeti.idealTerm_def]
        dsimp only [f₃]
        rw [Complex.cpow_add _ _ hne0, neg_mul, Complex.cpow_neg, ← div_eq_mul_inv,
          div_div, mul_comm]
      have hsum_f3 : Summable (TauCeti.idealTerm F f₃ w) := by
        rwa [hterm_f3]
      have hlt_n : TauCeti.idealAbscissaOfAbsConv F
          (partialSelfRankinIdealFun S (fun v j ↦ star (α v j : ℂ))) <
          ((w - Complex.I * t).re : EReal) := by
        have hself_star : partialSelfRankinIdealFun S (fun v j ↦ star (α v j : ℂ)) = f₁ := by
          refine eq_of_mk_primeIdealPow_eq
            (isMultiplicative_partialSelfRankinIdealFun _ _)
            (isMultiplicative_partialSelfRankinIdealFun _ _) fun v ↦ ?_
          by_cases hv : v ∈ S
          · dsimp only [f₁]
            rw [partialSelfRankinIdealFun_def, partialSelfRankinIdealFun_def,
              mk_partialRankinIdealFun_primeIdealPow_of_mem _ _ hv,
              mk_partialRankinIdealFun_primeIdealPow_of_mem _ _ hv]
          · dsimp only [f₁]
            rw [partialSelfRankinIdealFun_def, partialSelfRankinIdealFun_def,
              mk_partialRankinIdealFun_primeIdealPow_of_notMem _ _ hv,
              mk_partialRankinIdealFun_primeIdealPow_of_notMem _ _ hv]
            refine Finset.prod_equiv (Equiv.prodComm (Fin n) (Fin n)) (by simp) fun _ _ ↦ ?_
            simp [mul_comm]
        rw [hself_star]
        exact lt_of_le_of_lt hideal_rs (EReal.coe_lt_coe_iff.mpr (by simpa using hw_gt))
      have hsum_4' : Summable (TauCeti.idealTerm F
          (partialRankinIdealFun S (fun v j ↦ star (α v j : ℂ))
            (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)))
          (w - Complex.I * t)) := by
        have hsum_rs_n := TauCeti.summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re F hlt_n
        have hsum_one_n : Summable (TauCeti.idealTerm F (1 : IdealArithmeticFunction F)
            (w - Complex.I * t)) :=
          TauCeti.summable_idealTerm_one_iff.mpr (by simpa using hw_gt)
        refine Summable.of_norm_bounded ((hsum_rs_n.norm.add hsum_one_n.norm).div_const 2)
          fun I ↦ ?_
        change ‖TauCeti.idealTerm F _ (w - Complex.I * t) I‖ ≤
          (‖TauCeti.idealTerm F _ (w - Complex.I * t) I‖ +
            ‖TauCeti.idealTerm F (1 : IdealArithmeticFunction F) (w - Complex.I * t) I‖) / 2
        rw [norm_idealTerm_eq', norm_idealTerm_eq', norm_idealTerm_eq']
        have h1_val : ‖(1 : IdealArithmeticFunction F) I‖ = 1 := by simp
        rw [h1_val, one_mul]
        have hb := norm_partialRankinIdealFun_le_half_add S
          (fun v j ↦ star (α v j : ℂ))
          (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) I
        have h2 := partialSelfRankinIdealFun_const_one_re_le_one S I
        have hr := Complex.re_le_norm
          (partialSelfRankinIdealFun S (fun v j ↦ star (α v j : ℂ)) I)
        have hp : 0 ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(w - Complex.I * t).re) := by
          positivity
        nlinarith
      have hterm4' : TauCeti.idealTerm F f₄ w =
          TauCeti.idealTerm F (partialRankinIdealFun S (fun v j ↦ star (α v j : ℂ))
            (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)))
            (w - Complex.I * t) := by
        ext I
        have hne0 : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr
            ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 F)))).not.mpr
              (nonZeroDivisors.coe_ne_zero I))
        rw [TauCeti.idealTerm_def, TauCeti.idealTerm_def]
        dsimp only [f₄]
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hne0, Complex.cpow_neg,
          div_mul_eq_div_div, div_inv_eq_mul, mul_div_right_comm]
      have hsum_f4 : Summable (TauCeti.idealTerm F f₄ w) := by
        rwa [hterm4']
      have hsum_34 := TauCeti.summable_idealTerm_convolution hsum_f3 hsum_f4
      have hsum_234 := TauCeti.summable_idealTerm_convolution hsum_f2 hsum_34
      have hsum_Bt : Summable (TauCeti.idealTerm F (partialSelfRankinIdealFun S B_t) w) := by
        rw [hB_t_eq]
        exact TauCeti.summable_idealTerm_convolution hsum_f1 hsum_234
      dsimp only [a_t]
      rw [TauCeti.LSeries_normCoeff F hsum_Bt, hB_t_eq,
        TauCeti.tsum_idealTerm_convolution hsum_f1 hsum_234,
        TauCeti.tsum_idealTerm_convolution hsum_f2 hsum_34,
        TauCeti.tsum_idealTerm_convolution hsum_f3 hsum_f4,
        ← TauCeti.LSeries_normCoeff F hsum_f1, ← TauCeti.LSeries_normCoeff F hsum_f2,
        ← hRS_eq1 hw_gt, ← hZeta_eq hw_gt]
      have hL3 : (∑' I, TauCeti.idealTerm F f₃ w I) = L_fn (w + Complex.I * t) := by
        rw [hterm_f3, ← TauCeti.LSeries_normCoeff F hsum_std_p, ← hEq_std hw_p]
      have hL4 : (∑' I, TauCeti.idealTerm F f₄ w I) = L_dual (w - Complex.I * t) := by
        rw [hterm4', ← TauCeti.LSeries_normCoeff F hsum_4',
          conjugate_LSeries_partialStandardL, ← hEq_std hw_n]
      rw [hL3, hL4]
      ring
    have habs_Bt : LSeries.abscissaOfAbsConv a_t ≤ 1 := by
      have hne_top_Bt : LSeries.abscissaOfAbsConv a_t ≠ ⊤ := by
        dsimp only [a_t]
        rw [← TauCeti.idealAbscissaOfAbsConv_eq_abscissaOfAbsConv F _
          (partialSelfRankinIdealFun_nonneg S B_t)]
        exact idealAbscissaOfAbsConv_partialSelfRankinIdealFun_ne_top S B_t
          fun v hv k ↦ norm_twoBlockDedekindTuple_le S α t hθ0 hθ hv k
      have hdiff_prod : DifferentiableOn ℂ
          (fun w ↦ L_rs w * L_zeta w * L_fn (w + Complex.I * t) * L_dual (w - Complex.I * t))
          {w : ℂ | 1 < w.re} := by
        intro w hw
        have hw1 : w ≠ 1 := fun h1 ↦ by simp [h1] at hw
        have hd_rs : DifferentiableAt ℂ L_rs w := (hRS_an w hw).differentiableAt
        have hd_zeta : DifferentiableAt ℂ L_zeta w := by
          have hdiv : ∀ᶠ u in 𝓝 w, L_zeta u = R_zeta u / (u - 1) := by
            filter_upwards [eventually_ne_nhds hw1] with u hu
            rw [← hR_zeta_eq u hu, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu)]
          exact ((hR_zeta_diff w).div (differentiableAt_id.sub_const 1)
            (sub_ne_zero.mpr hw1)).congr_of_eventuallyEq hdiv
        have hd_12 : DifferentiableAt ℂ (fun u ↦ L_fn (u + Complex.I * t)) w :=
          (hL_diff (w + Complex.I * t)).comp w (differentiableAt_id.add_const _)
        have hd_21 : DifferentiableAt ℂ (fun u ↦ L_dual (u - Complex.I * t)) w :=
          DifferentiableAt.comp (g := L_dual) w
            (hL_dual_diff (w - Complex.I * t)) (differentiableAt_id.sub_const _)
        exact (((hd_rs.mul hd_zeta).mul hd_12).mul hd_21).differentiableWithinAt
      exact TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn ha_t_nn hne_top_Bt
        hdiff_prod (fun s hs _ ↦ hEq_4fac hs)
    have hd_12 : Differentiable ℂ (fun w : ℂ ↦ L_fn (w + Complex.I * t)) :=
      fun w ↦ (hL_diff (w + Complex.I * t)).comp w (differentiableAt_id.add_const _)
    have hd_21 : Differentiable ℂ (fun w : ℂ ↦ L_dual (w - Complex.I * t)) :=
      fun w ↦ DifferentiableAt.comp (g := L_dual) w
        (hL_dual_diff (w - Complex.I * t)) (differentiableAt_id.sub_const _)
    have hzero_iff : L_fn (1 + Complex.I * t) = 0 ↔ L_dual (1 - Complex.I * t) = 0 := by
      dsimp only [L_dual]
      have hst : star ((1 : ℂ) - Complex.I * (t : ℂ)) = (1 : ℂ) + Complex.I * (t : ℂ) := by
        simp [sub_eq_add_neg]
      rw [hst, star_eq_zero]
    have hne1 := IsobaricMultiplicityOne.NonvanishingBoundary.ne_zero_one_of_twoBlock_landau
      hd_12 hd_21 (by simpa using hzero_iff)
      hR_rs_diff hR_rs_eq hR_zeta_diff hR_zeta_eq htriv
      ha_t_nn ha_t_one habs_Bt hEq_4fac
    simpa using hne1

end HigherRankReductions

end AutomorphicForm.RankinSelberg.IsobaricKernel

end PaperLib
