/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.Norm.Cusps
public import TauCeti.NumberTheory.ModularForms.Order.AtCusp
public import TauCeti.NumberTheory.ModularForms.WithCenter

import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.DedekindSum
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
import TauCeti.NumberTheory.ModularForms.Norm.Valence
import TauCeti.NumberTheory.ModularForms.Order.OfVanishing
import TauCeti.NumberTheory.ModularForms.Order.SubgroupOrbits

/-!
# Projective Index, Valence Formula, and Sturm Bounds for Congruence Subgroups

This module develops the projective-index formulation of the valence formula and Sturm bounds
for holomorphic modular forms and cusp forms on arbitrary finite-index subgroups
`Γ ≤ SL(2, ℤ)` under standard Lean axioms.

For `Γ ≤ SL(2, ℤ)`, its projective image `Γ̄ ≤ PSL(2, ℤ)` has index
`μ(Γ) = [SL(2, ℤ) : Γ · {±I}]`. For any nonzero modular form `f` of weight `k` on `Γ`, the
square `f²` has even weight `2k`, descends to `Γ.withCenter = Γ · {±I}`, and yields the
projective valence formula
$$\sum_{o \in \Gamma \backslash \mathbb{H}} \frac{\mathrm{ord}_o(f)}{e_o}
  + \sum_{s \in \mathrm{Cusps}(\bar{\Gamma})} \mathrm{ord}_s(f)
  = \frac{k \, \mu(\Gamma)}{12},$$
valid uniformly for all finite-index `Γ ≤ SL(2, ℤ)` and all `k : ℤ` (including irregular cusps
in odd weight). From this we deduce the cusp-sum bound, the sharp projective Sturm bound
`⌊k · μ(Γ) / 12⌋`, the sharpened cusp-form Sturm bound `⌊k · μ(Γ) / 12⌋ - (|Cusps(Γ̄)| - 1)`
when `-I ∈ Γ`, and an explicit sharpness witness `η(τ)² η(11τ)² ∈ S₂(Γ₀(11))`.
-/

public section

open Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane MulAction ModularForm
open scoped ModularForm MatrixGroups Modular Real Topology Manifold Pointwise

namespace PaperLib.ModularForm

/-! ### Section 1: Projective index `μ(Γ) = [SL(2, ℤ) : Γ · {±I}]` -/

/-- The **projective index** `μ(Γ) = [PSL(2, ℤ) : Γ̄] = [SL(2, ℤ) : Γ · {±I}]` of a subgroup
`Γ ≤ SL(2, ℤ)`. -/
noncomputable def projectiveIndex (Γ : Subgroup SL(2, ℤ)) : ℕ := Γ.withCenter.index

/-- Unfolding lemma for `projectiveIndex`. -/
theorem projectiveIndex_def (Γ : Subgroup SL(2, ℤ)) : projectiveIndex Γ = Γ.withCenter.index := by
  rfl

/-- The projective index equals `|𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ|`. -/
theorem projectiveIndex_eq_card_quotient (Γ : Subgroup SL(2, ℤ)) :
    projectiveIndex Γ = Nat.card (𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ) :=
  (Subgroup.card_quotient_mapGL_eq_index Γ.withCenter).symm

/-- Every finite-index subgroup of `SL(2, ℤ)` has strictly positive projective index. -/
theorem projectiveIndex_pos (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] : 0 < projectiveIndex Γ :=
  Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- When `-I ∈ Γ`, the projective index coincides with the full index `[SL(2, ℤ) : Γ]`. -/
theorem projectiveIndex_of_neg_one_mem {Γ : Subgroup SL(2, ℤ)} (h : (-1 : SL(2, ℤ)) ∈ Γ) :
    projectiveIndex Γ = Γ.index := by
  rw [projectiveIndex_def, Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr h)]

/-- When `-I ∉ Γ`, twice the projective index equals the full index `[SL(2, ℤ) : Γ]`. -/
theorem two_mul_projectiveIndex_of_neg_one_not_mem {Γ : Subgroup SL(2, ℤ)}
    (h : (-1 : SL(2, ℤ)) ∉ Γ) : 2 * projectiveIndex Γ = Γ.index :=
  (index_eq_two_mul_index_withCenter_of_neg_one_notMem h).symm

/-- Unified relation between `[SL(2, ℤ) : Γ]` and `projectiveIndex Γ`. -/
theorem index_eq_projectiveIndex_mul (Γ : Subgroup SL(2, ℤ))
    [Decidable ((-1 : SL(2, ℤ)) ∈ Γ)] :
    Γ.index = projectiveIndex Γ * (if (-1 : SL(2, ℤ)) ∈ Γ then 1 else 2) := by
  by_cases h : (-1 : SL(2, ℤ)) ∈ Γ
  · simp [h, projectiveIndex_of_neg_one_mem h]
  · simp [h, ← two_mul_projectiveIndex_of_neg_one_not_mem h, mul_comm]

/-- The projective index of `SL(2, ℤ)` itself is `1`. -/
@[simp]
theorem projectiveIndex_top : projectiveIndex (⊤ : Subgroup SL(2, ℤ)) = 1 := by
  rw [projectiveIndex_of_neg_one_mem (Subgroup.mem_top _), Subgroup.index_top]

/-- Since `-I ∈ Γ₀(N)`, the projective index of `Γ₀(N)` equals `[SL(2, ℤ) : Γ₀(N)]`. -/
@[simp]
theorem projectiveIndex_Gamma0 (N : ℕ) :
    projectiveIndex (CongruenceSubgroup.Gamma0 N) = (CongruenceSubgroup.Gamma0 N).index :=
  projectiveIndex_of_neg_one_mem CongruenceSubgroup.neg_one_mem_Gamma0

/-- For prime `p`, the projective index of `Γ₀(p)` is `p + 1`. -/
theorem projectiveIndex_Gamma0_prime {p : ℕ} (hp : p.Prime) :
    projectiveIndex (CongruenceSubgroup.Gamma0 p) = p + 1 := by
  rw [projectiveIndex_Gamma0, CongruenceSubgroup.Gamma0_prime_index p hp]

/-- Prime-power factorization formula for `projectiveIndex (Gamma0 N)` when `N ≠ 0`. -/
theorem projectiveIndex_Gamma0_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    projectiveIndex (CongruenceSubgroup.Gamma0 N) =
      N.factorization.prod fun p k ↦ p ^ (k - 1) * (p + 1) := by
  rw [projectiveIndex_Gamma0, CongruenceSubgroup.Gamma0_index_eq_prod_factorization hN]

/-- Multiplicative identity `μ(Γ₀(N)) · ∏_{p ∣ N} p = N · ∏_{p ∣ N} (p + 1)`. -/
theorem projectiveIndex_Gamma0_mul_prod_primeFactors (N : ℕ) :
    projectiveIndex (CongruenceSubgroup.Gamma0 N) * ∏ p ∈ N.primeFactors, p =
      N * ∏ p ∈ N.primeFactors, (p + 1) := by
  rw [projectiveIndex_Gamma0, CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors]

/-- The projective index of `Γ₁(1)` is `1`. -/
@[simp]
theorem projectiveIndex_Gamma1_one : projectiveIndex (CongruenceSubgroup.Gamma1 1) = 1 := by
  rw [projectiveIndex_of_neg_one_mem (CongruenceSubgroup.neg_one_mem_Gamma1_iff.mpr (one_dvd 2)),
    CongruenceSubgroup.Gamma1_index, CongruenceSubgroup.Gamma0_one_top, Subgroup.index_top,
    mul_one, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  norm_num

/-- The projective index of `Γ₁(2)` is `3`. -/
@[simp]
theorem projectiveIndex_Gamma1_two : projectiveIndex (CongruenceSubgroup.Gamma1 2) = 3 := by
  rw [projectiveIndex_of_neg_one_mem (CongruenceSubgroup.neg_one_mem_Gamma1_iff.mpr dvd_rfl),
    CongruenceSubgroup.Gamma1_index, CongruenceSubgroup.Gamma0_prime_index 2 Nat.prime_two,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  norm_num

/-- For `N > 2`, `-I ∉ Γ₁(N)` and hence `2 · μ(Γ₁(N)) = φ(N) · [SL(2, ℤ) : Γ₀(N)]`. -/
theorem two_mul_projectiveIndex_Gamma1 {N : ℕ} (hN : 2 < N) :
    2 * projectiveIndex (CongruenceSubgroup.Gamma1 N) =
      Nat.totient N * (CongruenceSubgroup.Gamma0 N).index := by
  have hneg : (-1 : SL(2, ℤ)) ∉ CongruenceSubgroup.Gamma1 N := by
    rw [CongruenceSubgroup.neg_one_mem_Gamma1_iff]
    exact fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have : NeZero N := ⟨by omega⟩
  rw [two_mul_projectiveIndex_of_neg_one_not_mem hneg, CongruenceSubgroup.Gamma1_index,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- For `N > 2`, `μ(Γ₁(N)) = φ(N) · [SL(2, ℤ) : Γ₀(N)] / 2`. -/
theorem projectiveIndex_Gamma1_of_two_lt {N : ℕ} (hN : 2 < N) :
    projectiveIndex (CongruenceSubgroup.Gamma1 N) =
      Nat.totient N * (CongruenceSubgroup.Gamma0 N).index / 2 := by
  have := two_mul_projectiveIndex_Gamma1 hN; omega

/-- For an odd prime `p > 2`, `μ(Γ₁(p)) = (p - 1)(p + 1) / 2`. -/
theorem projectiveIndex_Gamma1_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    projectiveIndex (CongruenceSubgroup.Gamma1 p) = (p - 1) * (p + 1) / 2 := by
  rw [projectiveIndex_Gamma1_of_two_lt hp2, Nat.totient_prime hp,
    CongruenceSubgroup.Gamma0_prime_index p hp]

/-! ### Section 2: Projective cusps, widths, and uniformized cusp vanishing orders -/

/-- The **projective cusps** of `Γ ≤ SL(2, ℤ)`, modeled as the `T`-translation orbits on the
projective coset space `𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ`. -/
abbrev ProjectiveCusp (Γ : Subgroup SL(2, ℤ)) : Type :=
  TauCeti.ModularForm.CuspTranslationOrbit (Γ.withCenter.map (mapGL ℝ))

/-- The projective cusp at `∞`, represented by the identity coset. -/
def projectiveCuspInfty (Γ : Subgroup SL(2, ℤ)) : ProjectiveCusp Γ :=
  ⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧

/-- The **projective width** of a projective cusp `s` of `Γ`: the least `h > 0` such that
`γ⁻¹ T^h γ ∈ Γ.withCenter` for any representative `γ` of `s`. -/
noncomputable def projectiveCuspWidth {Γ : Subgroup SL(2, ℤ)} (s : ProjectiveCusp Γ) : ℕ :=
  TauCeti.ModularForm.cuspTranslationOrbitWidth s

/-- Unfolding lemma for `projectiveCuspWidth`. -/
theorem projectiveCuspWidth_def {Γ : Subgroup SL(2, ℤ)} (s : ProjectiveCusp Γ) :
    projectiveCuspWidth s = TauCeti.ModularForm.cuspTranslationOrbitWidth s := by rfl

/-- Every projective cusp of a finite-index subgroup has positive width. -/
theorem projectiveCuspWidth_pos {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (s : ProjectiveCusp Γ) : 0 < projectiveCuspWidth s :=
  TauCeti.ModularForm.cuspTranslationOrbitWidth_pos s

/-- The projective cusp widths of a finite-index subgroup sum to its projective index `μ(Γ)`. -/
theorem sum_projectiveCuspWidth (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∑ s : ProjectiveCusp Γ, projectiveCuspWidth s = projectiveIndex Γ := by
  simp_rw [projectiveCuspWidth_def]
  rw [TauCeti.ModularForm.sum_cuspTranslationOrbitWidth, projectiveIndex_eq_card_quotient]

/-- The projective cusp width of `Γ₀(N)` at `∞` is `1`. -/
@[simp]
theorem projectiveCuspWidth_infty_Gamma0 (N : ℕ) :
    projectiveCuspWidth (projectiveCuspInfty (CongruenceSubgroup.Gamma0 N)) = 1 := by
  have hwc : (CongruenceSubgroup.Gamma0 N).withCenter = CongruenceSubgroup.Gamma0 N :=
    Subgroup.withCenter_eq_self_iff.mpr
      (center_le_iff_neg_one_mem.mpr CongruenceSubgroup.neg_one_mem_Gamma0)
  rw [projectiveCuspWidth_def, projectiveCuspInfty,
    TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_one, hwc]
  have h1 : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]; exact AddSubgroup.mem_zmultiples 1
  exact Nat.dvd_one.mp
    (TauCeti.Subgroup.natCast_mem_strictPeriods_iff.mp (by rw [Nat.cast_one]; exact h1))

/-- The projective cusp width of `Γ₁(N)` at `∞` is `1`. -/
@[simp]
theorem projectiveCuspWidth_infty_Gamma1 (N : ℕ) :
    projectiveCuspWidth (projectiveCuspInfty (CongruenceSubgroup.Gamma1 N)) = 1 := by
  rw [projectiveCuspWidth_def, projectiveCuspInfty,
    TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_one]
  have h1Γ1 : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  have h1 : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma1 N).withCenter.map (mapGL ℝ)).strictPeriods :=
    Subgroup.mem_strictPeriods_iff.mpr
      (Subgroup.map_mono (Subgroup.le_withCenter _) (Subgroup.mem_strictPeriods_iff.mp h1Γ1))
  exact Nat.dvd_one.mp
    (TauCeti.Subgroup.natCast_mem_strictPeriods_iff.mp (by rw [Nat.cast_one]; exact h1))

/-! #### Squaring a modular form onto `Γ.withCenter` -/

private lemma isCusp_mapGL_smul_infty (γ : SL(2, ℤ)) :
    IsCusp (mapGL ℝ γ • OnePoint.infty) 𝒮ℒ := by
  have h := (Fact.out : IsCusp OnePoint.infty 𝒮ℒ).smul (mapGL ℝ γ)
  have hconj : ConjAct.toConjAct (mapGL ℝ γ) • 𝒮ℒ = 𝒮ℒ := by
    ext x; constructor
    · rintro ⟨y, ⟨δ, rfl⟩, rfl⟩
      exact ⟨γ * δ * γ⁻¹, by simp [ConjAct.smul_def, map_mul, map_inv]⟩
    · rintro ⟨δ, rfl⟩
      exact ⟨mapGL ℝ (γ⁻¹ * δ * γ), ⟨γ⁻¹ * δ * γ, rfl⟩, by
        simp [ConjAct.smul_def, map_mul, map_inv, mul_assoc]⟩
  rwa [hconj] at h

/-- Squaring a holomorphic modular form of weight `k` on `Γ` produces a holomorphic modular
form of weight `2k` on `Γ.withCenter = Γ · {±I}`. -/
noncomputable def squareWithCenter {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k] (f : F) :
    ModularForm (Γ.withCenter.map (mapGL ℝ)) (2 * k) where
  toFun := ⇑f * ⇑f
  slash_action_eq' := by
    intro g hg; obtain ⟨γ, hγ, rfl⟩ := hg
    rcases Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ with ⟨γ', hγ', rfl | rfl⟩
    · rw [← coe_GL_eq_mapGL, ← ModularForm.SL_slash, two_mul, ModularForm.mul_slash_SL2,
        ModularForm.SL_slash, coe_GL_eq_mapGL,
        SlashInvariantFormClass.slash_action_eq f (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ')]
    · have hneg : mapGL ℝ (-γ') = -(mapGL ℝ γ') := by ext i j; simp [mapGL_coe_matrix]
      rw [hneg, ModularForm.slash_neg, ← coe_GL_eq_mapGL, ← ModularForm.SL_slash, two_mul,
        ModularForm.mul_slash_SL2, ModularForm.SL_slash, coe_GL_eq_mapGL,
        SlashInvariantFormClass.slash_action_eq f (mapGL ℝ γ') (Subgroup.mem_map_of_mem _ hγ')]
      have hpow : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, _root_.zpow_mul]; norm_num
      ext τ; simp [hpow]
  holo' := (ModularFormClass.holo f).mul (ModularFormClass.holo f)
  bdd_at_cusps' := by
    intro c hc
    have hrel : (Γ.withCenter.map (mapGL ℝ)).relIndex 𝒮ℒ ≠ 0 :=
      (inferInstance : (Γ.withCenter.map (mapGL ℝ)).IsFiniteRelIndex 𝒮ℒ).relIndex_ne_zero
    have hcΓ : IsCusp c (Γ.map (mapGL ℝ)) := IsCusp.of_isFiniteRelIndex
      ((isCusp_iff_of_relIndex_ne_zero (Subgroup.map_le_range _ _) hrel c).mp hc)
    let fmf : ModularForm (Γ.map (mapGL ℝ)) k :=
      { toFun := ⇑f, slash_action_eq' := fun g hg ↦ SlashInvariantFormClass.slash_action_eq f g hg
        holo' := ModularFormClass.holo f, bdd_at_cusps' :=
          fun hc' ↦ ModularFormClass.bdd_at_cusps f hc' }
    rw [two_mul]; exact (fmf.mul fmf).bdd_at_cusps' hcΓ

/-- Pointwise evaluation of `squareWithCenter f`. -/
@[simp]
theorem squareWithCenter_apply {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k] (f : F) (τ : ℍ) :
    squareWithCenter f τ = f τ * f τ := by rfl

/-- The **uniformized vanishing order** of a slash-invariant form `f` at a projective cusp `s`
of `Γ`, measured in the projective uniformizer `q_h = exp(2πi τ / h)` where `h` is the
projective cusp width of `s`. For irregular cusps in odd weight this value lies in `½ ℤ`. -/
noncomputable def uniformizedCuspOrder {Γ : Subgroup SL(2, ℤ)} (k : ℤ)
    {F : Type*} [FunLike F ℍ ℂ] (f : F) (s : ProjectiveCusp Γ) : ℚ :=
  TauCeti.orderAtCusp (projectiveCuspWidth s : ℝ)
    (⇑f ∣[k] ((s.out.out : 𝒮ℒ) : GL (Fin 2) ℝ)⁻¹)

/-- Unfolding lemma for `uniformizedCuspOrder`. -/
theorem uniformizedCuspOrder_def {Γ : Subgroup SL(2, ℤ)} (k : ℤ)
    {F : Type*} [FunLike F ℍ ℂ] (f : F) (s : ProjectiveCusp Γ) :
    uniformizedCuspOrder k f s =
      TauCeti.orderAtCusp (projectiveCuspWidth s : ℝ)
        (⇑f ∣[k] ((s.out.out : 𝒮ℒ) : GL (Fin 2) ℝ)⁻¹) := by rfl

/-- The uniformized cusp order is always nonnegative. -/
theorem uniformizedCuspOrder_nonneg {Γ : Subgroup SL(2, ℤ)} (k : ℤ)
    {F : Type*} [FunLike F ℍ ℂ] (f : F) (s : ProjectiveCusp Γ) :
    0 ≤ uniformizedCuspOrder k f s :=
  TauCeti.orderAtCusp_nonneg _ _

private lemma periodic_of_slash_T_pow {k : ℤ} {g : ℍ → ℂ} {m : ℕ}
    (hslash : g ∣[k] (ModularGroup.T ^ m : SL(2, ℤ)) = g) :
    Function.Periodic (g ∘ ofComplex) (m : ℝ) := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + (m : ℝ)).im := by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
    have h1 : ofComplex (z + (m : ℝ)) = (m : ℝ) +ᵥ ofComplex z := by
      apply UpperHalfPlane.ext
      rw [ofComplex_apply_of_im_pos hz', coe_vadd, ofComplex_apply_of_im_pos hz]; simp [add_comm]
    simp only [Function.comp_apply, h1]
    have hT := congrFun hslash (ofComplex z)
    rw [← zpow_natCast, TauCeti.ModularForm.slash_T_zpow_apply] at hT
    simpa only [Int.cast_natCast] using hT
  · have hz' : ¬ 0 < (z + (m : ℝ)).im := by
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (le_of_not_gt hz),
      ofComplex_apply_of_im_nonpos (le_of_not_gt hz')]

private lemma periodic_slash_two_mul_width {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (γ : SL(2, ℤ)) :
    let s : ProjectiveCusp Γ :=
      ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧
    Function.Periodic ((⇑f ∣[k] (mapGL ℝ γ)⁻¹) ∘ ofComplex)
      ((2 * (projectiveCuspWidth s : ℝ) : ℝ) : ℂ) := by
  intro s; set h := projectiveCuspWidth s
  have hmem : γ⁻¹ * ModularGroup.T ^ h * γ ∈ Γ.withCenter :=
    (TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_dvd_iff γ h).mp dvd_rfl
  have hsq : γ⁻¹ * ModularGroup.T ^ (2 * h) * γ =
      (γ⁻¹ * ModularGroup.T ^ h * γ) * (γ⁻¹ * ModularGroup.T ^ h * γ) := by
    rw [two_mul, pow_add]; group
  have hmem2 : γ⁻¹ * ModularGroup.T ^ (2 * h) * γ ∈ Γ := by
    rcases Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hmem with ⟨δ, hδ, hEq | hNeg⟩
    · rw [hsq, hEq]; exact Γ.mul_mem hδ hδ
    · rw [hsq, hNeg, neg_mul_neg]; exact Γ.mul_mem hδ hδ
  have hslash : (⇑f ∣[k] (mapGL ℝ γ)⁻¹) ∣[k] (ModularGroup.T ^ (2 * h) : SL(2, ℤ)) =
      ⇑f ∣[k] (mapGL ℝ γ)⁻¹ := by
    rw [ModularForm.SL_slash, coe_GL_eq_mapGL, ← SlashAction.slash_mul, ← map_inv, ← map_mul]
    have hconj : γ⁻¹ * ModularGroup.T ^ (2 * h) = (γ⁻¹ * ModularGroup.T ^ (2 * h) * γ) * γ⁻¹ := by
      group
    rw [hconj, map_mul, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hmem2), map_inv]
  have hcast : (((2 * h : ℕ) : ℝ) : ℂ) = ((2 * (h : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  exact hcast ▸ periodic_of_slash_T_pow hslash

private lemma isBoundedAtImInfty_slash_inv {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (γ : SL(2, ℤ)) : IsBoundedAtImInfty (⇑f ∣[k] (mapGL ℝ γ)⁻¹) := by
  have hcSL : IsCusp ((mapGL ℝ γ)⁻¹ • OnePoint.infty) 𝒮ℒ := by
    rw [← map_inv]; exact isCusp_mapGL_smul_infty γ⁻¹
  exact (OnePoint.isBoundedAt_iff (g := (mapGL ℝ γ)⁻¹) rfl).mp
    (ModularFormClass.bdd_at_cusps f (IsCusp.of_isFiniteRelIndex hcSL))

private lemma orderAtCusp_slash_eq_half_sq {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (γ : SL(2, ℤ)) :
    let s : ProjectiveCusp Γ :=
      ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧
    TauCeti.orderAtCusp (projectiveCuspWidth s : ℝ) (⇑f ∣[k] (mapGL ℝ γ)⁻¹) =
      (TauCeti.ModularForm.orderAtCuspTranslationOrbit (squareWithCenter f) s : ℚ) / 2 := by
  intro s; set h : ℕ := projectiveCuspWidth s; set g : ℍ → ℂ := ⇑f ∣[k] (mapGL ℝ γ)⁻¹
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast projectiveCuspWidth_pos s
  have hg_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := (ModularFormClass.holo f).slash k (mapGL ℝ γ)⁻¹
  have hg_bdd : IsBoundedAtImInfty g := isBoundedAtImInfty_slash_inv f γ
  have hg_ana : AnalyticAt ℂ (cuspFunction (2 * (h : ℝ)) g) 0 :=
    analyticAt_cuspFunction_zero (by linarith) (periodic_slash_two_mul_width f γ) hg_holo hg_bdd
  have hsq_eq : g ^ 2 = _root_.SlashInvariantForm.quotientFunc (squareWithCenter f)
      (QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ) := by
    rw [_root_.SlashInvariantForm.quotientFunc_mk]
    change (⇑f ∣[k] (mapGL ℝ γ)⁻¹) ^ 2 = (⇑f * ⇑f) ∣[2 * k] (mapGL ℝ γ)⁻¹
    rw [← map_inv, ← coe_GL_eq_mapGL, ← ModularForm.SL_slash, ← ModularForm.SL_slash,
      sq, two_mul, ModularForm.mul_slash_SL2]
  have hw : Function.minimalPeriod (TauCeti.ModularForm.TSL • ·)
      (QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ) = h := by
    rw [← TauCeti.ModularForm.cuspTranslationOrbitWidth_mk]; rfl
  have hsq_per : Function.Periodic ((g ^ 2) ∘ ofComplex) (h : ℝ) := by
    rw [hsq_eq]
    exact hw ▸ TauCeti.ModularForm.periodic_quotientFunc (squareWithCenter f) _
  have h1 : TauCeti.qExpansionOrderAtCusp (2 * (h : ℝ)) (g ^ 2) =
      2 * TauCeti.qExpansionOrderAtCusp (2 * (h : ℝ)) g := by
    simpa using TauCeti.qExpansionOrderAtCusp_pow 2 hg_ana
  have h2 : TauCeti.qExpansionOrderAtCusp (2 * (h : ℝ)) (g ^ 2) =
      2 * TauCeti.qExpansionOrderAtCusp (h : ℝ) (g ^ 2) := by
    simpa using TauCeti.qExpansionOrderAtCusp_nat_mul (m := 2) hhpos hsq_per
      (by rw [sq]; exact hg_bdd.mul hg_bdd) (by rw [sq]; exact hg_holo.mul hg_holo)
  have heq : TauCeti.qExpansionOrderAtCusp (2 * (h : ℝ)) g =
      TauCeti.qExpansionOrderAtCusp (h : ℝ) (g ^ 2) := by omega
  rw [TauCeti.orderAtCusp_def, heq, hsq_eq,
    TauCeti.ModularForm.orderAtCuspTranslationOrbit_mk, hw]

/-- For a modular form `f` of weight `k` on a finite-index subgroup `Γ`, the uniformized cusp
order at `s` equals half the cusp translation-orbit order of `squareWithCenter f` at `s`. -/
theorem uniformizedCuspOrder_eq_half_sq {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (s : ProjectiveCusp Γ) :
    uniformizedCuspOrder k f s =
      (TauCeti.ModularForm.orderAtCuspTranslationOrbit (squareWithCenter f) s : ℚ) / 2 := by
  obtain ⟨γ, hγ⟩ := s.out.out.property
  have hx : s.out.out = (mapGL ℝ).rangeRestrict γ := Subtype.ext hγ.symm
  have hq : (QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
      𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ) = s.out := by
    rw [← hx]; exact Quotient.out_eq s.out
  have hs : s = ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
      𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ := by
    rw [hq]; exact (Quotient.out_eq s).symm
  rw [uniformizedCuspOrder_def, show ((s.out.out : 𝒮ℒ) : GL (Fin 2) ℝ) = mapGL ℝ γ from hγ.symm]
  conv_lhs => rw [hs]
  conv_rhs => rw [hs]
  exact orderAtCusp_slash_eq_half_sq f γ

/-- Evaluating `uniformizedCuspOrder` on a representative `γ : SL(2, ℤ)` gives the
`TauCeti.orderAtCusp` of `f ∣[k] γ⁻¹` at the projective cusp width. -/
theorem uniformizedCuspOrder_mk {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (γ : SL(2, ℤ)) :
    uniformizedCuspOrder k f
        (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
          𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ : ProjectiveCusp Γ) =
      TauCeti.orderAtCusp
        (projectiveCuspWidth
          (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
            𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ : ProjectiveCusp Γ) : ℝ)
        (⇑f ∣[k] (mapGL ℝ γ)⁻¹) := by
  rw [uniformizedCuspOrder_eq_half_sq, orderAtCusp_slash_eq_half_sq]

/-- When the projective width at `∞` is a strict period of `Γ`, the uniformized order at `∞`
equals the integer `q`-expansion order at that width. -/
theorem uniformizedCuspOrder_infty_eq_qExpansionOrderAtCusp {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F (Γ.map (mapGL ℝ)) k] (f : F)
    (hw : (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) ∈
      (Γ.map (mapGL ℝ)).strictPeriods) :
    uniformizedCuspOrder k f (projectiveCuspInfty Γ) =
      (TauCeti.qExpansionOrderAtCusp (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) ⇑f : ℚ) := by
  have h1 : projectiveCuspInfty Γ =
      ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict (1 : SL(2, ℤ))) :
        𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ := by simp [projectiveCuspInfty]
  rw [h1, uniformizedCuspOrder_mk]
  simp only [map_one, inv_one, SlashAction.slash_one]
  exact TauCeti.orderAtCusp_eq_qExpansionOrderAtCusp
    (by exact_mod_cast projectiveCuspWidth_pos (projectiveCuspInfty Γ))
    (SlashInvariantFormClass.periodic_comp_ofComplex f hw)
    (ModularFormClass.bdd_at_infty f) (ModularFormClass.holo f)

/-- When `-I ∈ Γ`, the uniformized cusp order at every projective cusp is an integer. -/
theorem uniformizedCuspOrder_eq_int_of_neg_one_mem {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (f : F) (s : ProjectiveCusp Γ) :
    ∃ m : ℤ, uniformizedCuspOrder k f s = (m : ℚ) := by
  induction s using TauCeti.ModularForm.CuspTranslationOrbit.induction_on with
  | h γ =>
    set s : ProjectiveCusp Γ :=
      ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧
    set h : ℕ := projectiveCuspWidth s
    have hwc : Γ.withCenter = Γ :=
      Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr hneg)
    have hmem : γ⁻¹ * ModularGroup.T ^ h * γ ∈ Γ := by
      rw [← hwc]; exact (TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_dvd_iff γ h).mp dvd_rfl
    have hslash : (⇑f ∣[k] (mapGL ℝ γ)⁻¹) ∣[k] (ModularGroup.T ^ h : SL(2, ℤ)) =
        ⇑f ∣[k] (mapGL ℝ γ)⁻¹ := by
      rw [ModularForm.SL_slash, coe_GL_eq_mapGL, ← SlashAction.slash_mul, ← map_inv, ← map_mul]
      have hconj : γ⁻¹ * ModularGroup.T ^ h = (γ⁻¹ * ModularGroup.T ^ h * γ) * γ⁻¹ := by group
      rw [hconj, map_mul, SlashAction.slash_mul,
        SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hmem), map_inv]
    refine ⟨TauCeti.qExpansionOrderAtCusp (h : ℝ) (⇑f ∣[k] (mapGL ℝ γ)⁻¹), ?_⟩
    rw [uniformizedCuspOrder_mk]
    exact TauCeti.orderAtCusp_eq_qExpansionOrderAtCusp
      (by exact_mod_cast projectiveCuspWidth_pos s) (periodic_of_slash_T_pow hslash)
      (isBoundedAtImInfty_slash_inv f γ) ((ModularFormClass.holo f).slash k (mapGL ℝ γ)⁻¹)

/-- Every nonzero cusp form has strictly positive uniformized vanishing order at every
projective cusp. -/
theorem uniformizedCuspOrder_pos_of_cuspForm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (hf : f ≠ 0) (s : ProjectiveCusp Γ) :
    0 < uniformizedCuspOrder k f s := by
  induction s using TauCeti.ModularForm.CuspTranslationOrbit.induction_on with
  | h γ =>
    set s : ProjectiveCusp Γ :=
      ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ (Γ.withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧
    set h : ℕ := projectiveCuspWidth s; set g : ℍ → ℂ := ⇑f ∣[k] (mapGL ℝ γ)⁻¹
    have h2hpos : (0 : ℝ) < 2 * (h : ℝ) := by
      have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast projectiveCuspWidth_pos s
      linarith
    have hg_per := periodic_slash_two_mul_width f γ
    have hg_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := (ModularFormClass.holo f).slash k (mapGL ℝ γ)⁻¹
    have hcSL : IsCusp ((mapGL ℝ γ)⁻¹ • OnePoint.infty) 𝒮ℒ := by
      rw [← map_inv]; exact isCusp_mapGL_smul_infty γ⁻¹
    have hg_zero : IsZeroAtImInfty g :=
      (OnePoint.isZeroAt_iff (g := (mapGL ℝ γ)⁻¹) rfl).mp
        (CuspFormClass.zero_at_cusps f (IsCusp.of_isFiniteRelIndex hcSL))
    have hg_ana : AnalyticAt ℂ (cuspFunction (2 * (h : ℝ)) g) 0 :=
      analyticAt_cuspFunction_zero h2hpos hg_per hg_holo hg_zero.isBoundedAtImInfty
    have hg_ne : g ≠ 0 := fun h0 ↦ hf <| by
      ext τ; have h1 := congrFun (congrArg (· ∣[k] mapGL ℝ γ) h0) τ
      rwa [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one,
        SlashAction.zero_slash] at h1
    have hord_ne : analyticOrderAt (cuspFunction (2 * (h : ℝ)) g) 0 ≠ ⊤ := by
      rw [← TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction hg_ana, Ne,
        PowerSeries.order_eq_top]
      exact mt (qExpansion_eq_zero_iff h2hpos hg_per hg_holo hg_zero.isBoundedAtImInfty).mp hg_ne
    have hpos_int : 0 < TauCeti.qExpansionOrderAtCusp (2 * (h : ℝ)) g :=
      (TauCeti.qExpansionOrderAtCusp_pos_iff hg_ana hord_ne).mpr
        (hg_zero.cuspFunction_apply_zero h2hpos)
    rw [uniformizedCuspOrder_mk, TauCeti.orderAtCusp_def]
    have hpos_q : (0 : ℚ) < (TauCeti.qExpansionOrderAtCusp (2 * (h : ℝ)) g : ℚ) := by
      exact_mod_cast hpos_int
    linarith

/-- When `-I ∈ Γ`, every nonzero cusp form has uniformized vanishing order at least `1` at
every projective cusp. -/
theorem one_le_uniformizedCuspOrder_of_cuspForm_of_neg_one_mem {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] {k : ℤ} (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (hf : f ≠ 0) (s : ProjectiveCusp Γ) :
    1 ≤ uniformizedCuspOrder k f s := by
  obtain ⟨m, hm⟩ := uniformizedCuspOrder_eq_int_of_neg_one_mem hneg f s
  have hpos := uniformizedCuspOrder_pos_of_cuspForm f hf s
  rw [hm] at hpos ⊢
  have hm_ge : (1 : ℤ) ≤ m := by exact_mod_cast hpos
  exact_mod_cast hm_ge

/-! ### Section 3: Projective valence formula and Sturm bounds -/

/-- The **projective interior vanishing order** `ord_o(f) / e_o = 2 · ord_o(f) / |Stab_{±Γ}(o)|`
of a slash-invariant form `f` at a `Γ.withCenter`-orbit `o` in `ℍ`. -/
noncomputable def projectiveInteriorOrder {Γ : Subgroup SL(2, ℤ)}
    {F : Type*} [FunLike F ℍ ℂ]
    (f : F) (o : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ) : ℚ :=
  2 * (TauCeti.orderOfVanishingAt (⇑f) o.out : ℚ) / (TauCeti.cardStabilizerOnOrbit o : ℚ)

/-- Unfolding lemma for `projectiveInteriorOrder`. -/
theorem projectiveInteriorOrder_def {Γ : Subgroup SL(2, ℤ)}
    {F : Type*} [FunLike F ℍ ℂ]
    (f : F) (o : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ) :
    projectiveInteriorOrder f o =
      2 * (TauCeti.orderOfVanishingAt (⇑f) o.out : ℚ) / (TauCeti.cardStabilizerOnOrbit o : ℚ) := by
  rfl

private lemma det_mapGL_pos (γ : SL(2, ℤ)) : 0 < (mapGL ℝ γ).val.det := by
  have hdet : (mapGL ℝ γ).val.det = 1 := by
    rw [mapGL_coe_matrix]; exact (SpecialLinearGroup.map (algebraMap ℤ ℝ) γ).prop
  linarith

private lemma mapGL_neg_smul (γ : SL(2, ℤ)) (p : ℍ) : mapGL ℝ (-γ) • p = mapGL ℝ γ • p := by
  rw [show mapGL ℝ (-γ) = mapGL ℝ (-1 : SL(2, ℤ)) * mapGL ℝ γ by rw [← map_mul, neg_one_mul],
    mul_smul]
  change (-1 : SL(2, ℤ)) • (mapGL ℝ γ • p) = mapGL ℝ γ • p
  apply UpperHalfPlane.ext; rw [UpperHalfPlane.specialLinearGroup_apply]; simp

private lemma orderOfVanishingAt_smul_withCenter {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) {g : GL (Fin 2) ℝ} (hg : g ∈ Γ.withCenter.map (mapGL ℝ)) (p : ℍ) :
    TauCeti.orderOfVanishingAt (⇑f) (g • p) = TauCeti.orderOfVanishingAt (⇑f) p := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  rcases Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ with ⟨γ', hγ', rfl | rfl⟩
  · exact TauCeti.orderOfVanishingAt_smul f (Subgroup.mem_map_of_mem _ hγ') (det_mapGL_pos γ) p
  · rw [mapGL_neg_smul]
    exact TauCeti.orderOfVanishingAt_smul f (Subgroup.mem_map_of_mem _ hγ') (det_mapGL_pos γ') p

/-- Evaluating `projectiveInteriorOrder` at the orbit of a point `p : ℍ`. -/
@[simp]
theorem projectiveInteriorOrder_mk {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (p : ℍ) :
    projectiveInteriorOrder f
        (Quotient.mk'' p : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ) =
      2 * (TauCeti.orderOfVanishingAt (⇑f) p : ℚ) /
        (Nat.card (stabilizer (Γ.withCenter.map (mapGL ℝ)) p) : ℚ) := by
  rw [projectiveInteriorOrder_def, TauCeti.cardStabilizerOnOrbit_mk]
  obtain ⟨⟨g, hg⟩, hgp⟩ := (orbitRel_apply (G := Γ.withCenter.map (mapGL ℝ))).mp
    (Quotient.eq.mp (Quotient.out_eq
      (Quotient.mk'' p : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ)))
  change g • p = _ at hgp
  rw [← hgp, orderOfVanishingAt_smul_withCenter f hg p]

/-- For a modular form, `projectiveInteriorOrder f o` is nonnegative. -/
theorem projectiveInteriorOrder_nonneg {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (o : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ) :
    0 ≤ projectiveInteriorOrder f o := by
  rw [projectiveInteriorOrder_def]
  have hnn := TauCeti.orderOfVanishingAt_nonneg (ModularFormClass.holo f) o.out
  exact div_nonneg (mul_nonneg zero_le_two (by exact_mod_cast hnn)) (Nat.cast_nonneg _)

/-- The projective interior order of `f` equals half the weighted order of `squareWithCenter f`
on `Γ.withCenter`. -/
theorem projectiveInteriorOrder_eq_half_sq {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (o : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ) :
    projectiveInteriorOrder f o =
      TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit
        (squareWithCenter f) o / 2 := by
  induction o using Quotient.inductionOn' with
  | h p =>
    rw [projectiveInteriorOrder_mk, TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit_mk,
      show (⇑(squareWithCenter f) : ℍ → ℂ) = (⇑f : ℍ → ℂ) ^ 2 by ext τ; simp [sq],
      TauCeti.orderOfVanishingAt_pow (ModularFormClass.holo f) 2 p]
    push_cast; ring

/-- **Projective valence formula** for any finite-index subgroup `Γ ≤ SL(2, ℤ)` and any integer
weight `k`: for every nonzero modular form `f` on `Γ` of weight `k`, the sum of projective
interior vanishing orders and uniformized cusp vanishing orders equals `k · μ(Γ) / 12`. -/
theorem projective_valence_formula {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ o : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ,
        projectiveInteriorOrder f o) +
      ∑ s : ProjectiveCusp Γ, uniformizedCuspOrder k f s =
      (k : ℚ) * (projectiveIndex Γ : ℚ) / 12 := by
  have hsq_ne : (⇑(squareWithCenter f) : ℍ → ℂ) ≠ 0 := fun h0 ↦ hf <| by
    ext τ; simpa using mul_self_eq_zero.mp (congrFun h0 τ)
  have hval := TauCeti.ModularForm.valence_formula_finiteIndex (Γ := Γ.withCenter)
    (squareWithCenter f) hsq_ne
  have hint : (∑ᶠ o : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ,
        projectiveInteriorOrder f o) =
      (∑ᶠ o, TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit
        (squareWithCenter f) o) / 2 := by
    simp_rw [projectiveInteriorOrder_eq_half_sq, div_eq_mul_inv]; rw [← finsum_mul]
  have hcusp : ∑ s : ProjectiveCusp Γ, uniformizedCuspOrder k f s =
      (∑ s : ProjectiveCusp Γ,
        (TauCeti.ModularForm.orderAtCuspTranslationOrbit (squareWithCenter f) s : ℚ)) / 2 := by
    simp_rw [uniformizedCuspOrder_eq_half_sq]; rw [← Finset.sum_div]
  rw [hint, hcusp, ← add_div, hval, ← projectiveIndex_eq_card_quotient Γ]; push_cast; ring

/-- **Cusp-sum valence bound**: for any nonzero modular form `f` of weight `k` on a finite-index
subgroup `Γ ≤ SL(2, ℤ)`, the sum of its uniformized cusp orders is at most `k · μ(Γ) / 12`. -/
theorem sum_uniformizedCuspOrder_le {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ.map (mapGL ℝ)) k]
    (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    ∑ s : ProjectiveCusp Γ, uniformizedCuspOrder k f s ≤
      (k : ℚ) * (projectiveIndex Γ : ℚ) / 12 := by
  have hinterior : (0 : ℚ) ≤ ∑ᶠ o : orbitRel.Quotient (Γ.withCenter.map (mapGL ℝ)) ℍ,
      projectiveInteriorOrder f o :=
    finsum_nonneg (projectiveInteriorOrder_nonneg f)
  linarith [projective_valence_formula f hf]

/-- The **projective Sturm bound** `⌊k · μ(Γ) / 12⌋` (truncated to `0` for `k < 0`). -/
noncomputable def projectiveSturmBound (k : ℤ) (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  (k * (projectiveIndex Γ : ℤ)).toNat / 12

/-- Unfolding lemma for `projectiveSturmBound`. -/
theorem projectiveSturmBound_def (k : ℤ) (Γ : Subgroup SL(2, ℤ)) :
    projectiveSturmBound k Γ = (k * (projectiveIndex Γ : ℤ)).toNat / 12 := by rfl

/-- For nonnegative weight `k ≥ 0`, `projectiveSturmBound k Γ` equals `⌊k · μ(Γ) / 12⌋`. -/
theorem projectiveSturmBound_eq_floor {k : ℤ} (hk : 0 ≤ k) (Γ : Subgroup SL(2, ℤ)) :
    (projectiveSturmBound k Γ : ℤ) = ⌊(k : ℚ) * (projectiveIndex Γ : ℚ) / 12⌋ := by
  rw [projectiveSturmBound_def]
  have hnn : 0 ≤ k * (projectiveIndex Γ : ℤ) := mul_nonneg hk (Nat.cast_nonneg _)
  have h1 : (((k * (projectiveIndex Γ : ℤ)).toNat / 12 : ℕ) : ℤ) =
      (k * (projectiveIndex Γ : ℤ)) / 12 := by rw [Int.natCast_ediv, Int.toNat_of_nonneg hnn]; rfl
  rw [h1]; symm; rw [Int.floor_eq_iff]
  have hrem_q : (12 : ℚ) * ((k * (projectiveIndex Γ : ℤ) / 12 : ℤ) : ℚ) +
      ((k * (projectiveIndex Γ : ℤ) % 12 : ℤ) : ℚ) = (k : ℚ) * (projectiveIndex Γ : ℚ) := by
    exact_mod_cast Int.mul_ediv_add_emod (k * (projectiveIndex Γ : ℤ)) 12
  have hmod_nn_q : (0 : ℚ) ≤ ((k * (projectiveIndex Γ : ℤ) % 12 : ℤ) : ℚ) := by
    exact_mod_cast Int.emod_nonneg (k * (projectiveIndex Γ : ℤ)) (by decide)
  have hmod_lt_q : ((k * (projectiveIndex Γ : ℤ) % 12 : ℤ) : ℚ) < 12 := by
    exact_mod_cast Int.emod_lt_of_pos (k * (projectiveIndex Γ : ℤ)) (by decide)
  constructor <;> linarith

private lemma weight_mul_projectiveIndex_div_twelve_lt_sturm_add_one
    (k : ℤ) (Γ : Subgroup SL(2, ℤ)) :
    (k : ℚ) * (projectiveIndex Γ : ℚ) / 12 < (projectiveSturmBound k Γ : ℚ) + 1 := by
  rw [projectiveSturmBound_def]
  by_cases hk : 0 ≤ k
  · have hnn : 0 ≤ k * (projectiveIndex Γ : ℤ) := mul_nonneg hk (Nat.cast_nonneg _)
    have hlt_z : k * (projectiveIndex Γ : ℤ) <
        ((12 * ((k * (projectiveIndex Γ : ℤ)).toNat / 12 + 1) : ℕ) : ℤ) := by
      have := Int.ofNat_lt.mpr
        (show (k * (projectiveIndex Γ : ℤ)).toNat <
          12 * ((k * (projectiveIndex Γ : ℤ)).toNat / 12 + 1) by omega)
      rwa [Int.toNat_of_nonneg hnn] at this
    have hlt_q : (k : ℚ) * (projectiveIndex Γ : ℚ) <
        12 * (((k * (projectiveIndex Γ : ℤ)).toNat / 12 : ℕ) + 1 : ℚ) := by
      have hq : ((k * (projectiveIndex Γ : ℤ) : ℤ) : ℚ) <
          (((12 * ((k * (projectiveIndex Γ : ℤ)).toNat / 12 + 1) : ℕ) : ℤ) : ℚ) := by
        exact_mod_cast hlt_z
      push_cast at hq; exact hq
    linarith
  · push Not at hk
    have hle : (k : ℚ) * (projectiveIndex Γ : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk.le) (Nat.cast_nonneg _)
    have hnn : (0 : ℚ) ≤ ((k * (projectiveIndex Γ : ℤ)).toNat / 12 : ℕ) := Nat.cast_nonneg _
    linarith

/-- **Exact rational cusp vanishing criterion**: if a modular form vanishes at a single
projective cusp `s` to uniformized order strictly exceeding `k · μ(Γ) / 12`, then `f = 0`. -/
theorem eq_zero_of_weight_mul_projectiveIndex_div_twelve_lt_uniformizedCuspOrder
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) (s : ProjectiveCusp Γ)
    (h : (k : ℚ) * (projectiveIndex Γ : ℚ) / 12 < uniformizedCuspOrder k f s) : f = 0 := by
  by_contra hf
  have hf_fun : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦ hf (by ext τ; exact congrFun h0 τ)
  have hsingle : uniformizedCuspOrder k f s ≤
      ∑ s' : ProjectiveCusp Γ, uniformizedCuspOrder k f s' :=
    Finset.single_le_sum (fun s' _ ↦ uniformizedCuspOrder_nonneg k f s') (Finset.mem_univ s)
  linarith [sum_uniformizedCuspOrder_le f hf_fun]

/-- If `uniformizedCuspOrder k f s ≥ projectiveSturmBound k Γ + 1` at any projective cusp `s`,
then `f = 0`. -/
theorem eq_zero_of_projectiveSturmBound_add_one_le_uniformizedCuspOrder
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) (s : ProjectiveCusp Γ)
    (h : (projectiveSturmBound k Γ : ℚ) + 1 ≤ uniformizedCuspOrder k f s) : f = 0 :=
  eq_zero_of_weight_mul_projectiveIndex_div_twelve_lt_uniformizedCuspOrder f s
    (lt_of_lt_of_le (weight_mul_projectiveIndex_div_twelve_lt_sturm_add_one k Γ) h)

/-- **Projective Sturm vanishing criterion at an integer-order cusp**: if `uniformizedCuspOrder`
is an integer and strictly exceeds `projectiveSturmBound k Γ`, then `f = 0`.
The integrality hypothesis is sharp: at an irregular cusp in odd weight (e.g. weight `1` on
`Γ₁(4)` with `μ = 6`), a nonzero form can vanish to half-integer order `1/2 = k · μ / 12 > 0`. -/
theorem eq_zero_of_projectiveSturmBound_lt_uniformizedCuspOrder
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) (s : ProjectiveCusp Γ)
    (hint : ∃ m : ℤ, uniformizedCuspOrder k f s = (m : ℚ))
    (h : (projectiveSturmBound k Γ : ℚ) < uniformizedCuspOrder k f s) : f = 0 := by
  obtain ⟨m, hm⟩ := hint
  have hlt : (projectiveSturmBound k Γ : ℤ) < m := by rw [hm] at h; exact_mod_cast h
  refine eq_zero_of_projectiveSturmBound_add_one_le_uniformizedCuspOrder f s ?_
  rw [hm]; exact_mod_cast (show (projectiveSturmBound k Γ : ℤ) + 1 ≤ m from hlt)

/-- When `-I ∈ Γ`, every cusp is regular, so `projectiveSturmBound k Γ < uniformizedCuspOrder`
implies `f = 0`. -/
theorem eq_zero_of_projectiveSturmBound_lt_uniformizedCuspOrder_of_neg_one_mem
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (f : ModularForm (Γ.map (mapGL ℝ)) k) (s : ProjectiveCusp Γ)
    (h : (projectiveSturmBound k Γ : ℚ) < uniformizedCuspOrder k f s) : f = 0 :=
  eq_zero_of_projectiveSturmBound_lt_uniformizedCuspOrder f s
    (uniformizedCuspOrder_eq_int_of_neg_one_mem hneg f s) h

private lemma le_qExpansionOrderAtCusp_of_coeff_eq_zero {h : ℝ} {f : ℍ → ℂ} {B : ℕ}
    (hne : qExpansion h f ≠ 0) (hcoeff : ∀ n ≤ B, (qExpansion h f).coeff n = 0) :
    ((B + 1 : ℕ) : ℤ) ≤ TauCeti.qExpansionOrderAtCusp h f := by
  rw [TauCeti.qExpansionOrderAtCusp_def]
  set m := (qExpansion h f).order.toNat
  have hge : B + 1 ≤ m := by
    by_contra hlt; push Not at hlt
    exact PowerSeries.coeff_order hne (hcoeff m (by omega))
  exact_mod_cast hge

/-- **Projective Sturm bound on `q`-expansions at `∞`**: if `w = projectiveCuspWidth ∞` is a
strict period of `Γ` and all `q`-expansion coefficients of `f` up to `projectiveSturmBound k Γ`
vanish, then `f = 0`. -/
theorem eq_zero_of_qExpansion_coeff_eq_zero_le_projectiveSturmBound
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k)
    (hw : (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods)
    (hcoeff : ∀ n ≤ projectiveSturmBound k Γ,
      (qExpansion (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) f).coeff n = 0) : f = 0 := by
  by_contra hf
  have hf_fun : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦ hf (by ext τ; exact congrFun h0 τ)
  have hhpos : (0 : ℝ) < (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) := by
    exact_mod_cast projectiveCuspWidth_pos (projectiveCuspInfty Γ)
  have hqne : qExpansion (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) f ≠ 0 :=
    mt (qExpansion_eq_zero_iff hhpos (SlashInvariantFormClass.periodic_comp_ofComplex f hw)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)).mp hf_fun
  have hge : (projectiveSturmBound k Γ : ℚ) + 1 ≤
      uniformizedCuspOrder k f (projectiveCuspInfty Γ) := by
    rw [uniformizedCuspOrder_infty_eq_qExpansionOrderAtCusp f hw]
    exact_mod_cast le_qExpansionOrderAtCusp_of_coeff_eq_zero hqne hcoeff
  exact hf (eq_zero_of_projectiveSturmBound_add_one_le_uniformizedCuspOrder f _ hge)

/-- The **sharpened cusp-form Sturm bound** `⌊k · μ(Γ) / 12⌋ - (|Cusps(Γ̄)| - 1)`. -/
noncomputable def cuspFormSturmBound (k : ℤ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] : ℕ :=
  projectiveSturmBound k Γ - (Fintype.card (ProjectiveCusp Γ) - 1)

/-- Unfolding lemma for `cuspFormSturmBound`. -/
theorem cuspFormSturmBound_def (k : ℤ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    cuspFormSturmBound k Γ = projectiveSturmBound k Γ - (Fintype.card (ProjectiveCusp Γ) - 1) := by
  rfl

/-- **Sharpened Sturm bound for cusp forms when `-I ∈ Γ`**: vanishing of the `q`-expansion at `∞`
through `cuspFormSturmBound k Γ` forces `f = 0`. -/
theorem eq_zero_of_qExpansion_coeff_eq_zero_le_cuspFormSturmBound
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (f : CuspForm (Γ.map (mapGL ℝ)) k)
    (hcoeff : ∀ n ≤ cuspFormSturmBound k Γ,
      (qExpansion (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) f).coeff n = 0) : f = 0 := by
  classical
  by_contra hf
  have hf_fun : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦ hf (by ext τ; exact congrFun h0 τ)
  have hwc : Γ.withCenter = Γ :=
    Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr hneg)
  have hw : (projectiveCuspWidth (projectiveCuspInfty Γ)
    : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods := by
    rw [projectiveCuspWidth_def, projectiveCuspInfty,
      TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_one, hwc]
    exact TauCeti.Subgroup.integerCuspWidth_mem_strictPeriods
  have hhpos : (0 : ℝ) < (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) := by
    exact_mod_cast projectiveCuspWidth_pos (projectiveCuspInfty Γ)
  have hqne : qExpansion (projectiveCuspWidth (projectiveCuspInfty Γ) : ℝ) f ≠ 0 :=
    mt (qExpansion_eq_zero_iff hhpos (SlashInvariantFormClass.periodic_comp_ofComplex f hw)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)).mp hf_fun
  have hord_infty : ((cuspFormSturmBound k Γ + 1 : ℕ) : ℚ) ≤
      uniformizedCuspOrder k f (projectiveCuspInfty Γ) := by
    rw [uniformizedCuspOrder_infty_eq_qExpansionOrderAtCusp f hw]
    exact_mod_cast le_qExpansionOrderAtCusp_of_coeff_eq_zero hqne hcoeff
  have hother : ((Fintype.card (ProjectiveCusp Γ) - 1 : ℕ) : ℚ) ≤
      ∑ s ∈ Finset.univ.erase (projectiveCuspInfty Γ), uniformizedCuspOrder k f s := by
    calc ((Fintype.card (ProjectiveCusp Γ) - 1 : ℕ) : ℚ)
        = ∑ _s ∈ Finset.univ.erase (projectiveCuspInfty Γ), (1 : ℚ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
      _ ≤ ∑ s ∈ Finset.univ.erase (projectiveCuspInfty Γ), uniformizedCuspOrder k f s :=
          Finset.sum_le_sum fun s _ ↦
            one_le_uniformizedCuspOrder_of_cuspForm_of_neg_one_mem hneg f hf s
  have hsplit := (Finset.add_sum_erase Finset.univ (uniformizedCuspOrder k f)
    (Finset.mem_univ (projectiveCuspInfty Γ))).symm
  have hnat_q : (projectiveSturmBound k Γ : ℚ) + 1 ≤
      ((cuspFormSturmBound k Γ + 1 : ℕ) : ℚ) + ((Fintype.card (ProjectiveCusp Γ) - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show projectiveSturmBound k Γ + 1 ≤
      (cuspFormSturmBound k Γ + 1) + (Fintype.card (ProjectiveCusp Γ) - 1) by
        rw [cuspFormSturmBound_def]; omega)
  linarith [sum_uniformizedCuspOrder_le f hf_fun,
    weight_mul_projectiveIndex_div_twelve_lt_sturm_add_one k Γ]

/-- For every prime `p`, `Γ₀(p)` has exactly `2` projective cusps (namely `∞` and `0`). -/
theorem card_projectiveCusp_Gamma0_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    Fintype.card (ProjectiveCusp (CongruenceSubgroup.Gamma0 p)) = 2 := by
  classical
  have hwc : (CongruenceSubgroup.Gamma0 p).withCenter = CongruenceSubgroup.Gamma0 p :=
    Subgroup.withCenter_eq_self_iff.mpr
      (center_le_iff_neg_one_mem.mpr CongruenceSubgroup.neg_one_mem_Gamma0)
  set cInf : ProjectiveCusp (CongruenceSubgroup.Gamma0 p) :=
    projectiveCuspInfty (CongruenceSubgroup.Gamma0 p)
  set cZero : ProjectiveCusp (CongruenceSubgroup.Gamma0 p) :=
    ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict ModularGroup.S) :
      𝒮ℒ ⧸ ((CongruenceSubgroup.Gamma0 p).withCenter.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧
  have hwInf : projectiveCuspWidth cInf = 1 := projectiveCuspWidth_infty_Gamma0 p
  have hwZero : projectiveCuspWidth cZero = p := by
    have h0 := TauCeti.ModularForm.cuspTranslationOrbitWidth_Gamma0 p ModularGroup.S
    rw [show (ModularGroup.S 1 0 : ℤ).natAbs = 1 by simp [ModularGroup.S]] at h0
    simp only [one_pow, Nat.gcd_one_right, Nat.div_one] at h0
    refine Nat.dvd_right_iff_eq.mp fun m ↦ ?_
    rw [projectiveCuspWidth_def, TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_dvd_iff, hwc,
      ← TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_dvd_iff, h0]
  have hne : cInf ≠ cZero := fun heq ↦ hp.ne_one (show 1 = p by rw [← hwInf, heq, hwZero]).symm
  have hsum : ∑ s : ProjectiveCusp (CongruenceSubgroup.Gamma0 p), projectiveCuspWidth s =
    p + 1 := by
    rw [sum_projectiveCuspWidth, projectiveIndex_Gamma0_prime hp]
  have huniv :
      (Finset.univ : Finset (ProjectiveCusp (CongruenceSubgroup.Gamma0 p))) = {cInf, cZero} := by
    ext s; simp only [Finset.mem_univ, true_iff]; by_contra hs
    have hle := Finset.sum_le_sum_of_subset (f := projectiveCuspWidth)
      (Finset.subset_univ (insert s {cInf, cZero}))
    rw [Finset.sum_insert hs, Finset.sum_pair hne, hwInf, hwZero, add_comm, hsum] at hle
    have := projectiveCuspWidth_pos s; omega
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-! ### Section 4: Instantiated Sanity Witnesses and `η(τ)² η(11τ)² ∈ S₂(Γ₀(11))` -/

/-- For weight `12` on `SL(2, ℤ)`, the projective Sturm bound is `1`. -/
theorem projectiveSturmBound_twelve_top : projectiveSturmBound 12 (⊤ : Subgroup SL(2, ℤ)) = 1 := by
  rw [projectiveSturmBound_def, projectiveIndex_top]; norm_num

/-- For weight `2` on `Γ₀(11)`, the projective Sturm bound is `2`. -/
theorem projectiveSturmBound_two_Gamma0_eleven :
    projectiveSturmBound 2 (CongruenceSubgroup.Gamma0 11) = 2 := by
  rw [projectiveSturmBound_def, projectiveIndex_Gamma0_prime (by decide : Nat.Prime 11)]; norm_num

/-- For weight `2` cusp forms on `Γ₀(11)`, the sharpened cusp-form Sturm bound is `1`. -/
theorem cuspFormSturmBound_two_Gamma0_eleven :
    cuspFormSturmBound 2 (CongruenceSubgroup.Gamma0 11) = 1 := by
  rw [cuspFormSturmBound_def, projectiveSturmBound_two_Gamma0_eleven,
    card_projectiveCusp_Gamma0_prime (by decide : Nat.Prime 11)]

/-- The projective index of `Γ₁(5)` is `12`. -/
theorem projectiveIndex_Gamma1_five : projectiveIndex (CongruenceSubgroup.Gamma1 5) = 12 := by
  rw [projectiveIndex_Gamma1_prime (by decide : Nat.Prime 5) (by decide)]

/-! #### Explicit weight-`2` cusp form `η(τ)² η(11τ)² ∈ S₂(Γ₀(11))` -/

private noncomputable def etaElevenFun (τ : ℍ) : ℂ := η (τ : ℂ) ^ 2 * η (11 * (τ : ℂ)) ^ 2

private lemma im_eleven_mul_pos (τ : ℍ) : 0 < (11 * (τ : ℂ)).im := by
  have : (11 * (τ : ℂ)).im = 11 * τ.im := by simp
  linarith [τ.im_pos]

private def etaElevenStab : Subgroup SL(2, ℤ) where
  carrier := {γ : SL(2, ℤ) | etaElevenFun ∣[(2 : ℤ)] γ = etaElevenFun}
  one_mem' := SlashAction.slash_one 2 etaElevenFun
  mul_mem' {a b} ha hb := by
    change etaElevenFun ∣[(2 : ℤ)] (a * b) = etaElevenFun; rw [SlashAction.slash_mul, ha, hb]
  inv_mem' {a} ha := by
    change etaElevenFun ∣[(2 : ℤ)] a⁻¹ = etaElevenFun
    conv_lhs => rw [← (ha : etaElevenFun ∣[(2 : ℤ)] a = etaElevenFun)]
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private def scaleGamma11 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 11) : SL(2, ℤ) :=
  ⟨!![γ 0 0, 11 * γ 0 1; γ 1 0 / 11, γ 1 1], by
    have hmul : 11 * (γ 1 0 / 11) = γ 1 0 :=
      Int.mul_ediv_cancel' (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ)
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.prop
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [show 11 * γ 0 1 * (γ 1 0 / 11) = γ 0 1 * γ 1 0 by linear_combination γ 0 1 * hmul]⟩

private lemma etaElevenFun_slash_eq_mul_etaMultiplier {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 11) (τ : ℍ) :
    (etaElevenFun ∣[(2 : ℤ)] γ) τ =
      (TauCeti.ModularForm.etaMultiplier γ *
        TauCeti.ModularForm.etaMultiplier (scaleGamma11 γ hγ)) ^ 2 * etaElevenFun τ := by
  have hmul : 11 * (γ 1 0 / 11) = γ 1 0 :=
    Int.mul_ediv_cancel' (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ)
  set γ₁₁ := scaleGamma11 γ hγ; set τ₁₁ : ℍ := ⟨11 * (τ : ℂ), im_eleven_mul_pos τ⟩
  have h10 : ((γ₁₁ 1 0 : ℤ) : ℂ) * (11 * (τ : ℂ)) = ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) := by
    have hcast : ((γ 1 0 / 11 : ℤ) : ℂ) * 11 = ((γ 1 0 : ℤ) : ℂ) := by
      exact_mod_cast (mul_comm (γ 1 0 / 11) 11 ▸ hmul)
    have : ((γ₁₁ 1 0 : ℤ) : ℂ) * 11 = ((γ 1 0 : ℤ) : ℂ) := by simpa [γ₁₁, scaleGamma11] using hcast
    linear_combination (τ : ℂ) * this
  have hsmul11 : (11 : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ₁₁ • τ₁₁ : ℍ) : ℂ) := by
    simp only [UpperHalfPlane.coe_specialLinearGroup_apply]
    have hγ01 : ((γ₁₁ 0 1 : ℤ) : ℂ) = 11 * (γ 0 1 : ℂ) := by simp [γ₁₁, scaleGamma11]
    change (11 : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      (((γ 0 0 : ℂ) * (11 * (τ : ℂ)) + (γ₁₁ 0 1 : ℂ)) /
      (((γ₁₁ 1 0 : ℤ) : ℂ) * (11 * (τ : ℂ)) + (γ 1 1 : ℂ)))
    rw [hγ01, h10]; ring
  have hdenom : ((γ₁₁ 1 0 : ℤ) : ℂ) * (τ₁₁ : ℂ) + (γ₁₁ 1 1 : ℂ) =
      ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    change ((γ₁₁ 1 0 : ℤ) : ℂ) * (11 * (τ : ℂ)) + (γ 1 1 : ℂ) = _; rw [h10]
  have hne : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
  have h1sq : η ((γ • τ : ℍ) : ℂ) ^ 2 = TauCeti.ModularForm.etaMultiplier γ ^ 2 *
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * η (τ : ℂ) ^ 2 := by
    rw [TauCeti.ModularForm.eta_smul γ τ]
    linear_combination (TauCeti.ModularForm.etaMultiplier γ ^ 2 * η (τ : ℂ) ^ 2) *
      Complex.sq_sqrt (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))
  have h2sq : η (11 * ((γ • τ : ℍ) : ℂ)) ^ 2 = TauCeti.ModularForm.etaMultiplier γ₁₁ ^ 2 *
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * η (11 * (τ : ℂ)) ^ 2 := by
    rw [hsmul11, TauCeti.ModularForm.eta_smul γ₁₁ τ₁₁, hdenom]
    linear_combination (TauCeti.ModularForm.etaMultiplier γ₁₁ ^ 2 * η (11 * (τ : ℂ)) ^ 2) *
      Complex.sq_sqrt (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))
  rw [ModularForm.SL_slash_apply, etaElevenFun, etaElevenFun, h1sq, h2sq,
    show (denom γ τ : ℂ) = ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) by simp [UpperHalfPlane.denom],
    _root_.zpow_neg, zpow_ofNat]; field_simp [hne]

private lemma neg_one_mem_etaElevenStab : (-1 : SL(2, ℤ)) ∈ etaElevenStab := by
  change etaElevenFun ∣[(2 : ℤ)] (-1 : SL(2, ℤ)) = etaElevenFun
  rw [TauCeti.ModularForm.SL_slash_neg, SlashAction.slash_one]; norm_num

private lemma mem_etaElevenStab_of_neg_mem {γ : SL(2, ℤ)} (h : -γ ∈ etaElevenStab) :
    γ ∈ etaElevenStab := by simpa using etaElevenStab.mul_mem neg_one_mem_etaElevenStab h

private lemma T_mem_etaElevenStab : ModularGroup.T ∈ etaElevenStab := by
  change etaElevenFun ∣[(2 : ℤ)] ModularGroup.T = etaElevenFun
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 11 := by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [ModularGroup.T]
  ext τ
  have h2 : scaleGamma11 ModularGroup.T hT = ModularGroup.T ^ (11 : ℤ) := by
    apply Subtype.ext; rw [ModularGroup.coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [scaleGamma11, ModularGroup.T]
  rw [etaElevenFun_slash_eq_mul_etaMultiplier hT τ, TauCeti.ModularForm.etaMultiplier_T, h2,
    TauCeti.ModularForm.etaMultiplier_T_zpow, ← Complex.exp_add, ← Complex.exp_nat_mul,
    show (2 : ℕ) * (π * Complex.I / 12 + π * Complex.I * (11 : ℤ) / 12) =
      (1 : ℤ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma mem_etaElevenStab_of_c_eq_eleven {γ : SL(2, ℤ)} (hc : γ 1 0 = 11)
    (hint : ∃ m : ℤ,
      ((γ 0 0 + γ 1 1 : ℚ) / 11 - TauCeti.dedekindSum (γ 1 1) 11 - 1 / 2) = (m : ℚ)) :
    γ ∈ etaElevenStab := by
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 11 := by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd, hc]; norm_num
  obtain ⟨m, hm⟩ := hint
  change etaElevenFun ∣[(2 : ℤ)] γ = etaElevenFun; ext τ
  rw [etaElevenFun_slash_eq_mul_etaMultiplier hγ τ,
    TauCeti.ModularForm.etaMultiplier_of_c_pos γ (by omega),
    TauCeti.ModularForm.etaMultiplier_of_c_eq_one (scaleGamma11 γ hγ) (by simp [scaleGamma11, hc]),
    hc]
  change (Complex.exp (π * Complex.I * (((γ 0 0 : ℂ) + γ 1 1) / (12 * (11 : ℤ)) -
      (TauCeti.dedekindSum (γ 1 1) (11 : ℤ) : ℂ) - 1 / 4)) *
    Complex.exp (π * Complex.I * (((γ 0 0 : ℂ) + γ 1 1) / 12 - 1 / 4))) ^ 2 *
    etaElevenFun τ = etaElevenFun τ
  have hcast : (((γ 0 0 : ℂ) + γ 1 1) / 11 - (TauCeti.dedekindSum (γ 1 1) 11 : ℂ) - 1 / 2) =
      (m : ℂ) := by have hq := congrArg (Rat.cast (K := ℂ)) hm; push_cast at hq; exact hq
  rw [← Complex.exp_add, ← Complex.exp_nat_mul,
    show (2 : ℕ) * (π * Complex.I * (((γ 0 0 : ℂ) + γ 1 1) / (12 * (11 : ℤ)) -
          (TauCeti.dedekindSum (γ 1 1) (11 : ℤ) : ℂ) - 1 / 4) +
        π * Complex.I * (((γ 0 0 : ℂ) + γ 1 1) / 12 - 1 / 4)) =
      (m : ℂ) * (2 * π * Complex.I) by rw [← hcast]; push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma dedekindSum_one_eleven : TauCeti.dedekindSum 1 11 = 15 / 22 := by
  rw [TauCeti.dedekindSum_one_left (by decide)]; norm_num

private lemma dedekindSum_two_eleven : TauCeti.dedekindSum 2 11 = 5 / 22 := by
  have h := TauCeti.dedekindSum_add_dedekindSum (h := 2) (c := 11) (by decide) (by decide)
    (by decide)
  rw [TauCeti.dedekindSum_two_right] at h; linarith

private lemma dedekindSum_three_eleven : TauCeti.dedekindSum 3 11 = 3 / 22 := by
  have h := TauCeti.dedekindSum_add_dedekindSum (h := 3) (c := 11) (by decide) (by decide)
    (by decide)
  have h113 : TauCeti.dedekindSum 11 3 = -(1 / 18) := by
    rw [TauCeti.dedekindSum_congr (d₁ := 11) (d₂ := -1) (by decide), TauCeti.dedekindSum_neg,
      TauCeti.dedekindSum_one_left (by decide)]; norm_num
  linarith

private lemma dedekindSum_four_eleven : TauCeti.dedekindSum 4 11 = 3 / 22 := by
  rw [← TauCeti.dedekindSum_eq_of_mul_modEq_one (d := 3) (d' := 4) (c := 11) (by decide),
    dedekindSum_three_eleven]

private lemma dedekindSum_five_eleven : TauCeti.dedekindSum 5 11 = -(5 / 22) := by
  have h := TauCeti.dedekindSum_eq_of_mul_modEq_one (d := 2) (d' := -5) (c := 11) (by decide)
  rw [TauCeti.dedekindSum_neg] at h; linarith [dedekindSum_two_eleven]

private def symMod11 (j : ZMod 11) : ℤ := if j.val ≤ 5 then (j.val : ℤ) else (j.val : ℤ) - 11

private lemma symMod11_cast (j : ZMod 11) : (symMod11 j : ZMod 11) = j := by
  have h11 : (11 : ZMod 11) = 0 := by decide
  unfold symMod11; split_ifs <;> simp [h11]

private def gamma0ElevenRep : Option (ZMod 11) → SL(2, ℤ)
  | none => 1
  | some j => ModularGroup.S * ModularGroup.T ^ symMod11 j

private def gamma0ElevenCoset (γ : SL(2, ℤ)) : Option (ZMod 11) :=
  if ((γ 1 0 : ℤ) : ZMod 11) = 0 then none
  else some (((γ 1 1 : ℤ) : ZMod 11) * ((γ 1 0 : ℤ) : ZMod 11)⁻¹)

private lemma S_inv_eq_neg_S : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
  calc (ModularGroup.S⁻¹ : SL(2, ℤ)) = ModularGroup.S⁻¹ * ModularGroup.S ^ 2 * (-1) := by
        rw [TauCeti.ModularGroup.S_sq]; simp
    _ = -ModularGroup.S := by rw [sq]; group; simp

private lemma gamma0ElevenCoset_S_mul_T_zpow (k : ℤ) :
    gamma0ElevenCoset (ModularGroup.S * ModularGroup.T ^ k) = some (k : ZMod 11) := by
  have hmat : ((ModularGroup.S * ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, -1; 1, k] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S, ModularGroup.coe_T_zpow]
  have h1 : (1 : ZMod 11) ≠ 0 := by decide
  unfold gamma0ElevenCoset
  rw [show (ModularGroup.S * ModularGroup.T ^ k : SL(2, ℤ)) 1 0 = 1 by
      simpa using congrFun (congrFun hmat 1) 0,
    show (ModularGroup.S * ModularGroup.T ^ k : SL(2, ℤ)) 1 1 = k by
      simpa using congrFun (congrFun hmat 1) 1]
  simp [h1]

private lemma schreier_S_matrix (k k' : ℤ) :
    (((ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S *
      (ModularGroup.S * ModularGroup.T ^ k')⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-k', -1; k * k' + 1, k] := by
  rw [_root_.mul_inv_rev, ← _root_.zpow_neg, S_inv_eq_neg_S]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S, ModularGroup.coe_T_zpow, add_comm]

private lemma mul_inv_rep_mem_Gamma0_eleven (γ : SL(2, ℤ)) :
    γ * (gamma0ElevenRep (gamma0ElevenCoset γ))⁻¹ ∈ CongruenceSubgroup.Gamma0 11 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold gamma0ElevenCoset; split_ifs with h0
  · simp [gamma0ElevenRep, h0]
  · set j : ZMod 11 := ((γ 1 1 : ℤ) : ZMod 11) * ((γ 1 0 : ℤ) : ZMod 11)⁻¹
    have hcalc : (γ * (gamma0ElevenRep (some j))⁻¹) 1 0 = γ 1 0 * symMod11 j - γ 1 1 := by
      simp only [gamma0ElevenRep, _root_.mul_inv_rev, ← _root_.zpow_neg, S_inv_eq_neg_S]
      have hS1 : ((ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_neg, hS1, Matrix.neg_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    rw [hcalc]; push_cast; rw [symMod11_cast]
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    rw [show ((γ 1 0 : ℤ) : ZMod 11) * j = ((γ 1 1 : ℤ) : ZMod 11) by
      simp only [j]; rw [mul_left_comm, mul_inv_cancel₀ h0, mul_one], sub_self]

private lemma gamma0ElevenCoset_mul_left {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma0 11)
    (γ : SL(2, ℤ)) : gamma0ElevenCoset (g * γ) = gamma0ElevenCoset γ := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hg10 : ((g 1 0 : ℤ) : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hg)
  have hg11_ne : ((g 1 1 : ℤ) : ZMod 11) ≠ 0 := fun h0 ↦ by
    have hdet := CongruenceSubgroup.intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hg
    rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
  have h10 : (((g * γ) 1 0 : ℤ) : ZMod 11) = ((g 1 1 : ℤ) : ZMod 11) * ((γ 1 0 : ℤ) : ZMod 11) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; rw [hg10, zero_mul, zero_add]
  have h11 : (((g * γ) 1 1 : ℤ) : ZMod 11) = ((g 1 1 : ℤ) : ZMod 11) * ((γ 1 1 : ℤ) : ZMod 11) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; rw [hg10, zero_mul, zero_add]
  unfold gamma0ElevenCoset; rw [h10, h11]
  by_cases hc : ((γ 1 0 : ℤ) : ZMod 11) = 0
  · simp [hc]
  · simp only [mul_ne_zero hg11_ne hc, hc, ↓reduceIte, _root_.mul_inv_rev]; congr 1
    rw [mul_assoc, ← mul_assoc ((γ 1 1 : ℤ) : ZMod 11), mul_left_comm ((g 1 1 : ℤ) : ZMod 11),
      mul_assoc, mul_inv_cancel₀ hg11_ne, mul_one]

private lemma schreier_T_mem_etaElevenStab (r : Option (ZMod 11)) :
    gamma0ElevenRep r * ModularGroup.T *
      (gamma0ElevenRep (gamma0ElevenCoset (gamma0ElevenRep r * ModularGroup.T)))⁻¹ ∈
        etaElevenStab := by
  rcases r with _ | j
  · simp only [gamma0ElevenRep, one_mul]
    have hcos : gamma0ElevenCoset ModularGroup.T = none := by
      simp [gamma0ElevenCoset, ModularGroup.T]
    simp only [hcos, inv_one, mul_one]; exact T_mem_etaElevenStab
  · simp only [gamma0ElevenRep]
    rw [show ModularGroup.S * ModularGroup.T ^ symMod11 j * ModularGroup.T =
        ModularGroup.S * ModularGroup.T ^ (symMod11 j + 1) by rw [mul_assoc, _root_.zpow_add_one],
      gamma0ElevenCoset_S_mul_T_zpow,
      show ((symMod11 j + 1 : ℤ) : ZMod 11) = j + 1 by push_cast; rw [symMod11_cast]]
    by_cases hj : j = 5
    · subst hj
      simp only [show symMod11 (5 : ZMod 11) = 5 by decide,
        show symMod11 ((5 : ZMod 11) + 1) = -5 by decide]
      have hsimp : -(ModularGroup.S * ModularGroup.T ^ (5 + 1 : ℤ) *
          (ModularGroup.S * ModularGroup.T ^ (-5 : ℤ))⁻¹) =
          ModularGroup.S * ModularGroup.T ^ (11 : ℤ) * ModularGroup.S := by
        rw [_root_.mul_inv_rev, ← _root_.zpow_neg, S_inv_eq_neg_S, mul_assoc, mul_assoc,
          ← mul_assoc (ModularGroup.T ^ (5 + 1 : ℤ)), ← _root_.zpow_add]; simp
      have hmat : ((ModularGroup.S * ModularGroup.T ^ (11 : ℤ) * ModularGroup.S : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 11, -1] := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          ModularGroup.coe_T_zpow]
        ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
      refine mem_etaElevenStab_of_neg_mem ?_; rw [hsimp]
      refine mem_etaElevenStab_of_c_eq_eleven (by simpa using congrFun (congrFun hmat 1) 0) ?_
      rw [show (ModularGroup.S * ModularGroup.T ^ (11 : ℤ) * ModularGroup.S) 0 0 = -1 by
          simpa using congrFun (congrFun hmat 0) 0,
        show (ModularGroup.S * ModularGroup.T ^ (11 : ℤ) * ModularGroup.S) 1 1 = -1 by
          simpa using congrFun (congrFun hmat 1) 1,
        TauCeti.dedekindSum_neg, dedekindSum_one_eleven]
      exact ⟨0, by norm_num⟩
    · have hsym : symMod11 (j + 1) = symMod11 j + 1 := by
        fin_cases j <;> first | contradiction | decide
      simp only [hsym, mul_inv_cancel]; exact etaElevenStab.one_mem

private lemma schreier_S_pos {k k' : ℤ} (hpos : k * k' + 1 = 11)
    (hint : ∃ m : ℤ, ((-k' + k : ℚ) / 11 - TauCeti.dedekindSum k 11 - 1 / 2) = (m : ℚ)) :
    (ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S *
      (ModularGroup.S * ModularGroup.T ^ k')⁻¹ ∈ etaElevenStab := by
  have hmat := schreier_S_matrix k k'
  refine mem_etaElevenStab_of_c_eq_eleven (by simpa [hpos] using congrFun (congrFun hmat 1) 0) ?_
  rw [show ((ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S *
        (ModularGroup.S * ModularGroup.T ^ k')⁻¹) 0 0 = -k' by
      simpa using congrFun (congrFun hmat 0) 0,
    show ((ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S *
        (ModularGroup.S * ModularGroup.T ^ k')⁻¹) 1 1 = k by
      simpa using congrFun (congrFun hmat 1) 1]
  exact_mod_cast hint

private lemma schreier_S_neg {k k' : ℤ} (hneg : k * k' + 1 = -11)
    (hint : ∃ m : ℤ, ((k' - k : ℚ) / 11 - TauCeti.dedekindSum (-k) 11 - 1 / 2) = (m : ℚ)) :
    (ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S *
      (ModularGroup.S * ModularGroup.T ^ k')⁻¹ ∈ etaElevenStab := by
  set M := (ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S *
    (ModularGroup.S * ModularGroup.T ^ k')⁻¹
  have hmat : (M : Matrix (Fin 2) (Fin 2) ℤ) = !![-k', -1; k * k' + 1, k] := schreier_S_matrix k k'
  have h00 : M 0 0 = -k' := by simpa using congrFun (congrFun hmat 0) 0
  have h10 : M 1 0 = k * k' + 1 := by simpa using congrFun (congrFun hmat 1) 0
  have h11 : M 1 1 = k := by simpa using congrFun (congrFun hmat 1) 1
  refine mem_etaElevenStab_of_neg_mem (mem_etaElevenStab_of_c_eq_eleven
    (by change -(M 1 0) = 11; rw [h10, hneg]; norm_num) ?_)
  change ∃ m : ℤ, ((-(M 0 0) + -(M 1 1) : ℚ) / 11 -
    TauCeti.dedekindSum (-(M 1 1)) 11 - 1 / 2) = (m : ℚ)
  rw [h00, h11]; obtain ⟨m, hm⟩ := hint; exact ⟨m, by push_cast; linarith⟩

private lemma gamma0ElevenCoset_S_mul_T_zpow_mul_S (k : ℤ) :
    gamma0ElevenCoset ((ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S) =
      if (k : ZMod 11) = 0 then none else some (-(k : ZMod 11)⁻¹) := by
  have hmat : (((ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; k, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S, ModularGroup.coe_T_zpow,
        Matrix.mul_apply, Fin.sum_univ_two]
  unfold gamma0ElevenCoset
  rw [show ((ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S) 1 0 = k by
      simpa using congrFun (congrFun hmat 1) 0,
    show ((ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S) 1 1 = -1 by
      simpa using congrFun (congrFun hmat 1) 1]
  simp

private lemma schreier_S_case {j j' : ZMod 11} {k k' : ℤ} (hjj' : j * j' = -1)
    (hk : symMod11 j = k) (hk' : symMod11 j' = k')
    (hmem : (ModularGroup.S * ModularGroup.T ^ k) * ModularGroup.S *
      (ModularGroup.S * ModularGroup.T ^ k')⁻¹ ∈ etaElevenStab) :
    gamma0ElevenRep (some j) * ModularGroup.S *
      (gamma0ElevenRep (gamma0ElevenCoset (gamma0ElevenRep (some j) * ModularGroup.S)))⁻¹ ∈
        etaElevenStab := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hj : j ≠ 0 := fun h0 ↦ by simp [h0] at hjj'
  have hinv : -j⁻¹ = j' := by
    calc -j⁻¹ = j⁻¹ * (j * j') := by rw [hjj']; ring
      _ = j' := by rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]
  change (ModularGroup.S * ModularGroup.T ^ symMod11 j) * ModularGroup.S *
    (gamma0ElevenRep (gamma0ElevenCoset
      ((ModularGroup.S * ModularGroup.T ^ symMod11 j) * ModularGroup.S)))⁻¹ ∈ etaElevenStab
  rw [gamma0ElevenCoset_S_mul_T_zpow_mul_S, symMod11_cast,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hj), hinv]
  change (ModularGroup.S * ModularGroup.T ^ symMod11 j) * ModularGroup.S *
    (ModularGroup.S * ModularGroup.T ^ symMod11 j')⁻¹ ∈ etaElevenStab
  rw [hk, hk']; exact hmem

private lemma schreier_S_mem_etaElevenStab (r : Option (ZMod 11)) :
    gamma0ElevenRep r * ModularGroup.S *
      (gamma0ElevenRep (gamma0ElevenCoset (gamma0ElevenRep r * ModularGroup.S)))⁻¹ ∈
        etaElevenStab := by
  rcases r with _ | j
  · simp only [gamma0ElevenRep, one_mul]
    rw [show gamma0ElevenCoset ModularGroup.S = some 0 by
      simpa using gamma0ElevenCoset_S_mul_T_zpow 0]
    change ModularGroup.S * (ModularGroup.S * ModularGroup.T ^ symMod11 0)⁻¹ ∈ _
    rw [show symMod11 (0 : ZMod 11) = 0 by decide, zpow_zero, mul_one, mul_inv_cancel]
    exact etaElevenStab.one_mem
  · fin_cases j
    · change (ModularGroup.S * ModularGroup.T ^ symMod11 0) * ModularGroup.S *
        (gamma0ElevenRep (gamma0ElevenCoset
          ((ModularGroup.S * ModularGroup.T ^ symMod11 0) * ModularGroup.S)))⁻¹ ∈ etaElevenStab
      rw [gamma0ElevenCoset_S_mul_T_zpow_mul_S, symMod11_cast,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      change (ModularGroup.S * ModularGroup.T ^ symMod11 0) * ModularGroup.S * 1⁻¹ ∈ etaElevenStab
      rw [show symMod11 (0 : ZMod 11) = 0 by decide, zpow_zero, mul_one, inv_one, mul_one, ← sq,
        TauCeti.ModularGroup.S_sq]
      exact neg_one_mem_etaElevenStab
    · refine schreier_S_case (j' := 10) (k := 1) (k' := -1) (by decide) (by decide) (by decide) ?_
      have heq : (ModularGroup.S * ModularGroup.T ^ (1 : ℤ)) * ModularGroup.S *
          (ModularGroup.S * ModularGroup.T ^ (-1 : ℤ))⁻¹ = ModularGroup.T⁻¹ := by
        have hmat := schreier_S_matrix 1 (-1)
        ext i j; have hij := congrFun (congrFun hmat i) j
        fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_inv,
          ModularGroup.T] at hij ⊢
      rw [heq]; exact etaElevenStab.inv_mem T_mem_etaElevenStab
    · exact schreier_S_case (j' := 5) (k := 2) (k' := 5) (by decide) (by decide) (by decide)
        (schreier_S_pos (by norm_num) ⟨-1, by rw [dedekindSum_two_eleven]; norm_num⟩)
    · exact schreier_S_case (j' := 7) (k := 3) (k' := -4) (by decide) (by decide) (by decide)
        (schreier_S_neg (by norm_num)
          ⟨-1, by rw [TauCeti.dedekindSum_neg, dedekindSum_three_eleven]; norm_num⟩)
    · exact schreier_S_case (j' := 8) (k := 4) (k' := -3) (by decide) (by decide) (by decide)
        (schreier_S_neg (by norm_num)
          ⟨-1, by rw [TauCeti.dedekindSum_neg, dedekindSum_four_eleven]; norm_num⟩)
    · exact schreier_S_case (j' := 2) (k := 5) (k' := 2) (by decide) (by decide) (by decide)
        (schreier_S_pos (by norm_num) ⟨0, by rw [dedekindSum_five_eleven]; norm_num⟩)
    · exact schreier_S_case (j' := 9) (k := -5) (k' := -2) (by decide) (by decide) (by decide)
        (schreier_S_pos (by norm_num)
          ⟨-1, by rw [TauCeti.dedekindSum_neg, dedekindSum_five_eleven]; norm_num⟩)
    · exact schreier_S_case (j' := 3) (k := -4) (k' := 3) (by decide) (by decide) (by decide)
        (schreier_S_neg (by norm_num) ⟨0, by rw [neg_neg, dedekindSum_four_eleven]; norm_num⟩)
    · exact schreier_S_case (j' := 4) (k := -3) (k' := 4) (by decide) (by decide) (by decide)
        (schreier_S_neg (by norm_num) ⟨0, by rw [neg_neg, dedekindSum_three_eleven]; norm_num⟩)
    · exact schreier_S_case (j' := 6) (k := -2) (k' := -5) (by decide) (by decide) (by decide)
        (schreier_S_pos (by norm_num)
          ⟨0, by rw [TauCeti.dedekindSum_neg, dedekindSum_two_eleven]; norm_num⟩)
    · refine schreier_S_case (j' := 1) (k := -1) (k' := 1) (by decide) (by decide) (by decide)
        (mem_etaElevenStab_of_neg_mem ?_)
      have heq : -((ModularGroup.S * ModularGroup.T ^ (-1 : ℤ)) * ModularGroup.S *
          (ModularGroup.S * ModularGroup.T ^ (1 : ℤ))⁻¹) = ModularGroup.T := by
        have hmat := schreier_S_matrix (-1) 1
        ext i j; have hij := congrFun (congrFun hmat i) j
        fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_neg,
          ModularGroup.T] at hij ⊢
      rw [heq]; exact T_mem_etaElevenStab

private lemma Gamma0_eleven_le_etaElevenStab : CongruenceSubgroup.Gamma0 11 ≤ etaElevenStab := by
  let P : SL(2, ℤ) → Prop := fun γ ↦ γ * (gamma0ElevenRep (gamma0ElevenCoset γ))⁻¹ ∈ etaElevenStab
  let Q : Subgroup SL(2, ℤ) :=
    { carrier := {x : SL(2, ℤ) | ∀ γ, P γ ↔ P (γ * x)}
      one_mem' := fun γ ↦ by simp
      mul_mem' := fun {x y} hx hy γ ↦ by rw [← mul_assoc]; exact (hx γ).trans (hy (γ * x))
      inv_mem' := fun {x} hx γ ↦ by
        have h := hx (γ * x⁻¹); rw [mul_assoc, inv_mul_cancel, mul_one] at h; exact h.symm }
  have hstep : ∀ x : SL(2, ℤ), (∀ r, gamma0ElevenRep r * x *
      (gamma0ElevenRep (gamma0ElevenCoset (gamma0ElevenRep r * x)))⁻¹ ∈ etaElevenStab) →
      x ∈ Q := by
    intro x hx γ; set r := gamma0ElevenCoset γ
    have hcos : gamma0ElevenCoset (γ * x) = gamma0ElevenCoset (gamma0ElevenRep r * x) := by
      rw [show γ * x = (γ * (gamma0ElevenRep r)⁻¹) * (gamma0ElevenRep r * x) by group,
        gamma0ElevenCoset_mul_left (mul_inv_rep_mem_Gamma0_eleven γ)]
    change γ * (gamma0ElevenRep r)⁻¹ ∈ etaElevenStab ↔
      γ * x * (gamma0ElevenRep (gamma0ElevenCoset (γ * x)))⁻¹ ∈ etaElevenStab
    rw [show γ * x * (gamma0ElevenRep (gamma0ElevenCoset (γ * x)))⁻¹ =
        (γ * (gamma0ElevenRep r)⁻¹) * (gamma0ElevenRep r * x *
          (gamma0ElevenRep (gamma0ElevenCoset (gamma0ElevenRep r * x)))⁻¹) by rw [hcos]; group]
    have hmem := hx r
    exact ⟨fun h ↦ etaElevenStab.mul_mem h hmem, fun h ↦ by
      simpa [mul_assoc] using etaElevenStab.mul_mem h (etaElevenStab.inv_mem hmem)⟩
  have hS : ModularGroup.S ∈ Q := hstep ModularGroup.S schreier_S_mem_etaElevenStab
  have hT : ModularGroup.T ∈ Q := hstep ModularGroup.T schreier_T_mem_etaElevenStab
  have htop : Q = ⊤ := by
    rw [eq_top_iff, ← TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S, Subgroup.closure_le]
    rintro x (rfl | hx')
    · exact hS
    · rw [Set.mem_singleton_iff.mp hx']; exact Q.mul_mem hT hS
  intro γ hγ
  have hPγ : P γ := by
    have hP1 : P 1 := by simp [P, gamma0ElevenCoset, gamma0ElevenRep, etaElevenStab.one_mem]
    simpa using (htop.symm ▸ Subgroup.mem_top γ : γ ∈ Q) 1 |>.mp hP1
  have hcosγ : gamma0ElevenCoset γ = none := by
    have h0 : ((γ 1 0 : ℤ) : ZMod 11) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ)
    simp [gamma0ElevenCoset, h0]
  simpa [P, hcosγ, gamma0ElevenRep] using hPγ

private lemma etaElevenFun_eq_qParam_mul_tprod (τ : ℍ) :
    etaElevenFun τ = Function.Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - Function.Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (τ : ℂ) ^ 11) ^ (n + 1))) ^ 2 := by
  rw [etaElevenFun, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have hq : Complex.exp (2 * π * Complex.I * (τ : ℂ)) = Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam]
  have hq11 : Complex.exp (2 * π * Complex.I * (11 * (τ : ℂ))) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ 11 := by
    rw [← hq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp : (Complex.exp (2 * π * Complex.I * (τ : ℂ) / 24)) ^ 2 *
      (Complex.exp (2 * π * Complex.I * (11 * (τ : ℂ)) / 24)) ^ 2 =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← hq]
    congr 1; push_cast; ring
  rw [hq, hq11]
  linear_combination ((∏' n : ℕ, (1 - Function.Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 2 *
    (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (τ : ℂ) ^ 11) ^ (n + 1))) ^ 2) * hexp

private lemma tendsto_exp_mul_I_atImInfty {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℍ ↦ Complex.exp ((a : ℂ) * Complex.I * (τ : ℂ))) atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ τ : ℍ, ‖Complex.exp ((a : ℂ) * Complex.I * (τ : ℂ))‖ = Real.exp (-a * τ.im) :=
    fun τ ↦ by rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  simp_rw [hnorm]
  exact Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_comap)

private lemma tendsto_eta_sq_atImInfty (c : ℝ) (hc : 0 < c) :
    Tendsto (fun τ : ℍ ↦ η ((c : ℂ) * (τ : ℂ)) ^ 2) atImInfty (𝓝 0) := by
  have hq0 : Tendsto (fun τ : ℍ ↦ Complex.exp (2 * π * Complex.I * ((c : ℂ) * (τ : ℂ))))
      atImInfty (𝓝 0) :=
    (tendsto_exp_mul_I_atImInfty (a := 2 * π * c) (by positivity)).congr fun τ ↦ by
      congr 1; push_cast; ring
  have hlead0 : Tendsto (fun τ : ℍ ↦
      Complex.exp (2 * π * Complex.I * ((c : ℂ) * (τ : ℂ)) / 24) ^ 2) atImInfty (𝓝 0) :=
    (tendsto_exp_mul_I_atImInfty (a := π * c / 6) (by positivity)).congr fun τ ↦ by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have htprod : Tendsto (fun τ : ℍ ↦
      (∏' n : ℕ, (1 - Complex.exp (2 * π * Complex.I * ((c : ℂ) * (τ : ℂ))) ^ (n + 1))) ^ 2)
      atImInfty (𝓝 1) := by
    simpa using (TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℍ ↦ (1 : ℂ)) hq0
      (by simpa using hq0)).pow 2
  refine (by simpa using hlead0.mul htprod :
      Tendsto (fun τ : ℍ ↦ Complex.exp (2 * π * Complex.I * ((c : ℂ) * (τ : ℂ)) / 24) ^ 2 *
        (∏' n : ℕ, (1 - Complex.exp (2 * π * Complex.I * ((c : ℂ) * (τ : ℂ))) ^ (n + 1))) ^ 2)
        atImInfty (𝓝 0)).congr fun τ ↦ by rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_pow]

private lemma isZeroAtImInfty_etaElevenFun : IsZeroAtImInfty etaElevenFun := by
  have h1 : Tendsto (fun τ : ℍ ↦ η (τ : ℂ) ^ 2) atImInfty (𝓝 0) := by
    simpa using tendsto_eta_sq_atImInfty 1 one_pos
  have h11 : Tendsto (fun τ : ℍ ↦ η (11 * (τ : ℂ)) ^ 2) atImInfty (𝓝 0) := by
    simpa using tendsto_eta_sq_atImInfty 11 (by norm_num)
  have h := h1.mul h11; rw [mul_zero] at h; exact h

private lemma isZeroAtImInfty_etaElevenFun_slash_S :
    IsZeroAtImInfty (etaElevenFun ∣[(2 : ℤ)] ModularGroup.S) := by
  have hfun : (etaElevenFun ∣[(2 : ℤ)] ModularGroup.S) =
      fun τ : ℍ ↦ (-(1 / 11 : ℂ)) * (η (τ : ℂ) ^ 2 * η (((1 / 11 : ℝ) : ℂ) * (τ : ℂ)) ^ 2) := by
    ext τ; rw [ModularForm.SL_slash_apply, etaElevenFun]
    have hτne : (τ : ℂ) ≠ 0 := τ.ne_zero
    have him11 : 0 < (((1 / 11 : ℝ) : ℂ) * (τ : ℂ)).im := by
      have h : (((1 / 11 : ℝ) : ℂ) * (τ : ℂ)).im = (1 / 11 : ℝ) * τ.im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rfl
      rw [h]; linarith [τ.im_pos]
    rw [show ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) by
        rw [UpperHalfPlane.specialLinearGroup_apply]; simp [ModularGroup.S],
      show (denom ModularGroup.S τ : ℂ) = (τ : ℂ) by simp [UpperHalfPlane.denom, ModularGroup.S],
      show (11 : ℂ) * (-1 / (τ : ℂ)) = -1 / (((1 / 11 : ℝ) : ℂ) * (τ : ℂ)) by
        push_cast; field_simp [hτne],
      TauCeti.ModularForm.eta_neg_one_div_sq τ.im_pos,
      TauCeti.ModularForm.eta_neg_one_div_sq him11, _root_.zpow_neg, zpow_ofNat]
    push_cast; field_simp [hτne]; rw [Complex.I_sq]; ring
  rw [hfun]; change Tendsto _ atImInfty (𝓝 0)
  have hprod := (tendsto_eta_sq_atImInfty 1 one_pos).mul
    (tendsto_eta_sq_atImInfty (1 / 11) (by positivity))
  simpa using (tendsto_const_nhds (x := -(1 / 11 : ℂ))).mul hprod

private lemma mdifferentiable_etaElevenFun : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) etaElevenFun := by
  rw [UpperHalfPlane.mdifferentiable_iff]; intro z hz
  have hz11 : 11 * z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (11 * z).im; have : (11 * z).im = 11 * z.im := by simp
    rw [this]; linarith [show (0 : ℝ) < z.im from hz]
  have hmul : DifferentiableAt ℂ (fun w : ℂ ↦ η w ^ 2 * η (11 * w) ^ 2) z :=
    ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 2).mul
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz11).comp z
        ((differentiableAt_const (11 : ℂ)).mul differentiableAt_id)).pow 2)
  refine hmul.differentiableWithinAt.congr_of_eventuallyEq ?_
    (by simp [etaElevenFun, ofComplex_apply_of_im_pos hz])
  filter_upwards [nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)]
    with w hw
  simp [etaElevenFun, ofComplex_apply_of_im_pos hw]

/-- The unique normalized weight-`2` cusp form `η(τ)² η(11τ)²` on `Γ₀(11)`. -/
noncomputable def gamma0ElevenWeightTwoCuspForm :
    CuspForm ((CongruenceSubgroup.Gamma0 11).map (mapGL ℝ)) 2 where
  toFun := etaElevenFun
  slash_action_eq' := by
    rintro g ⟨γ, hγ, rfl⟩
    rw [← coe_GL_eq_mapGL, ← ModularForm.SL_slash]; exact Gamma0_eleven_le_etaElevenStab hγ
  holo' := mdifferentiable_etaElevenFun
  zero_at_cusps' := by
    intro c hc
    have hfin : ((CongruenceSubgroup.Gamma0 11).map (mapGL ℝ)).IsFiniteRelIndex 𝒮ℒ := inferInstance
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp
      ((isCusp_iff_of_relIndex_ne_zero (Subgroup.map_le_range _ _) hfin.relIndex_ne_zero c).mp hc)
    rw [OnePoint.isZeroAt_iff (g := mapGL ℝ γ) rfl, ← coe_GL_eq_mapGL, ← ModularForm.SL_slash]
    set r := gamma0ElevenCoset γ
    rw [show γ = (γ * (gamma0ElevenRep r)⁻¹) * gamma0ElevenRep r by group, SlashAction.slash_mul,
      Gamma0_eleven_le_etaElevenStab (mul_inv_rep_mem_Gamma0_eleven γ)]
    rcases r with _ | j
    · simpa [gamma0ElevenRep, SlashAction.slash_one] using isZeroAtImInfty_etaElevenFun
    · simp only [gamma0ElevenRep, SlashAction.slash_mul]
      have hshift : Tendsto (fun τ : ℍ ↦ ((symMod11 j : ℤ) : ℝ) +ᵥ τ) atImInfty atImInfty := by
        simpa only [TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul] using
          tendsto_smul_atImInfty
            (g := Matrix.GeneralLinearGroup.upperRightHom ((symMod11 j : ℤ) : ℝ))
            (by simp [Matrix.GeneralLinearGroup.upperRightHom_apply])
      rw [show (etaElevenFun ∣[(2 : ℤ)] ModularGroup.S) ∣[(2 : ℤ)]
            (ModularGroup.T ^ symMod11 j : SL(2, ℤ)) =
          (etaElevenFun ∣[(2 : ℤ)] ModularGroup.S) ∘ fun τ : ℍ ↦ ((symMod11 j : ℤ) : ℝ) +ᵥ τ by
        ext τ; exact TauCeti.ModularForm.slash_T_zpow_apply 2 (symMod11 j) _ τ]
      exact isZeroAtImInfty_etaElevenFun_slash_S.comp hshift

/-- Pointwise evaluation of `gamma0ElevenWeightTwoCuspForm`. -/
@[simp]
theorem gamma0ElevenWeightTwoCuspForm_apply (τ : ℍ) :
    gamma0ElevenWeightTwoCuspForm τ = η (τ : ℂ) ^ 2 * η (11 * (τ : ℂ)) ^ 2 := by rfl

/-- The constant `q`-expansion coefficient of `η(τ)² η(11τ)²` is `0`. -/
theorem qExpansion_coeff_zero_gamma0ElevenWeightTwoCuspForm :
    (qExpansion 1 (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ)).coeff 0 = 0 := by
  refine CuspFormClass.qExpansion_coeff_zero gamma0ElevenWeightTwoCuspForm one_pos ?_
  rw [CongruenceSubgroup.strictPeriods_Gamma0]; exact AddSubgroup.mem_zmultiples 1

/-- The leading `q¹`-coefficient of `η(τ)² η(11τ)²` is `1`. -/
theorem qExpansion_coeff_one_gamma0ElevenWeightTwoCuspForm :
    (qExpansion 1 (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ)).coeff 1 = 1 := by
  rw [UpperHalfPlane.qExpansion_coeff]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one]
  have hcf0 : cuspFunction 1 (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ) 0 = 0 :=
    isZeroAtImInfty_etaElevenFun.cuspFunction_apply_zero one_pos
  have hev : (fun q : ℂ ↦ cuspFunction 1 (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ) q) =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - (q ^ 11) ^ (n + 1))) ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
      with q hq1 hq0
    have hq0' : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
    change Function.Periodic.cuspFunction 1 (etaElevenFun ∘ ofComplex) q = _
    rw [Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0', Function.comp_apply,
      etaElevenFun_eq_qParam_mul_tprod,
      ofComplex_apply_of_im_pos (Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
        (by simpa [Metric.mem_ball, dist_zero_right] using hq1) hq0'),
      Function.Periodic.qParam_right_inv one_ne_zero hq0']
  have hid : Tendsto (fun q : ℂ ↦ q) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq11 : Tendsto (fun q : ℂ ↦ q ^ 11) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa using hid.pow 11
  have hprod : Tendsto (fun q : ℂ ↦
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 - (q ^ 11) ^ (n + 1))) ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa using ((TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℂ ↦ (1 : ℂ))
      hid (by simpa using hid)).pow 2).mul
      ((TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℂ ↦ (1 : ℂ))
        hq11 (by simpa using hq11)).pow 2)
  refine HasDerivAt.deriv (hasDerivAt_iff_tendsto_slope_zero.mpr (hprod.congr' ?_))
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hq0
  have hq0' : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
  simp only [zero_add, hcf0, hq, sub_zero, smul_eq_mul]; field_simp [hq0']

/-- The weight-`2` cusp form `η(τ)² η(11τ)²` on `Γ₀(11)` is nonzero. -/
theorem gamma0ElevenWeightTwoCuspForm_ne_zero : gamma0ElevenWeightTwoCuspForm ≠ 0 := fun h0 ↦ by
  have hval := congrFun (congrArg (fun f : CuspForm _ 2 ↦ (⇑f : ℍ → ℂ)) h0) UpperHalfPlane.I
  simp only [gamma0ElevenWeightTwoCuspForm_apply, FunLike.coe_zero, Pi.zero_apply] at hval
  exact mul_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos))
    (pow_ne_zero 2 (ModularForm.eta_ne_zero (im_eleven_mul_pos UpperHalfPlane.I))) hval

/-- The uniformized vanishing order of `η(τ)² η(11τ)²` at `∞` equals `1`, witnessing tightness
of `cuspFormSturmBound 2 (Γ₀(11)) = 1`. -/
theorem uniformizedCuspOrder_gamma0ElevenWeightTwoCuspForm_infty :
    uniformizedCuspOrder 2 gamma0ElevenWeightTwoCuspForm
      (projectiveCuspInfty (CongruenceSubgroup.Gamma0 11)) = 1 := by
  have hw1 : (projectiveCuspWidth (projectiveCuspInfty (CongruenceSubgroup.Gamma0 11)) : ℝ) =
      1 := by rw [projectiveCuspWidth_infty_Gamma0]; norm_num
  have hmem : (projectiveCuspWidth (projectiveCuspInfty (CongruenceSubgroup.Gamma0 11)) : ℝ) ∈
      ((CongruenceSubgroup.Gamma0 11).map (mapGL ℝ)).strictPeriods := by
    rw [hw1]
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 11 : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]; exact AddSubgroup.mem_zmultiples 1
  rw [uniformizedCuspOrder_infty_eq_qExpansionOrderAtCusp gamma0ElevenWeightTwoCuspForm hmem, hw1,
    TauCeti.qExpansionOrderAtCusp_def,
    show (qExpansion 1 (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ)).order = ((1 : ℕ) : ℕ∞) by
      rw [PowerSeries.order_eq_nat]
      refine ⟨qExpansion_coeff_one_gamma0ElevenWeightTwoCuspForm.symm ▸ one_ne_zero, fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := by omega
      exact qExpansion_coeff_zero_gamma0ElevenWeightTwoCuspForm]
  norm_num

end PaperLib.ModularForm

end
