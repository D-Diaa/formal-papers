/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SchubertSphericalCosets
public import PaperLib.NumberTheory.Automorphic.RankinCauchyIdentity.AnalyticCauchyConvergence
public import PaperLib.NumberTheory.Automorphic.RankinSelbergConvolution.CasselmanShalikaZeta
public import PaperLib.NumberTheory.Automorphic.RankinSelbergConvolution.ResidueCriterion
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Shintani–Casselman–Shalika Formula and Local Rankin–Selberg Euler Evaluations

Building on `SchubertSphericalCosets`, `SchurWhittakerValue`, `AnalyticCauchyConvergence`, and
`ResidueCriterion`, this module establishes at every finite place $v$ of a number field $F$, under
standard Lean axioms:

1. **Block-diagonal Levi embeddings**: `leviBlockGL`, `coe_leviBlockGL_apply`, `det_leviBlockGL`,
   `leviBlockGL_mem_upperUnipotent`, `superdiagSum_leviBlockGL`, `padZeroCoweight`,
   `leviBlockGL_mem_localHyperspecialSubgroup`, and `leviBlockGL_localCoweightDiag`.
2. **Spherical Hecke unfolding and the unramified Shintani–Casselman–Shalika formula**:
   `localHalfNormUnit`, `whittakerHeckeCosetTerm`, `IsWhittakerHeckeEigen`,
   `isWhittakerHeckeEigen_of_sphericalCosetTerm`, `sum_whittakerHeckeCosetTerm_eq_torusHeckeOp`,
   `whittaker_non_dominant_vanishing`, `sphericalWhittakerCS`,
   `isWhittakerHeckeEigen_sphericalWhittakerCS`, `eq_mul_sphericalWhittakerCS_of_hecke_eigen`,
   `whittaker_iwasawa_eq_casselmanShalika`, and `whittaker_dominant_iwasawa_formula`.
3. **Unramified local Rankin–Selberg Iwasawa sum-integral evaluations ($m = n$ and $1 \le m < n$)**:
   `sup_norm_mul_lt_rpow_iff`, `norm_mul_lt_rpow_iff_isInCauchyPolydisc`,
   `quotientIwasawaCoweight`, `iwasawaQuotientCell`, `mirabolicSchwartzIndicator`, `bottomRowVec`,
   `mirabolicSchwartzIndicator_iwasawa_eq_one_iff`,
   `mirabolicSchwartzIndicator_last_iwasawa_eq_one_iff`, `equalRankLocalIntegrand`,
   `equal_rank_iwasawa_tsum_eq_localEulerFactor`,
   `equal_rank_iwasawa_quotient_integral_eq_localEulerFactor`,
   `weylTwoRhoExponent_padZeroCoweight_sub`, `strictRankLocalIntegrand`,
   `strict_rank_iwasawa_tsum_eq_localEulerFactor`, and
   `strict_rank_iwasawa_quotient_integral_eq_localEulerFactor`.

## Main declarations

- `isWhittakerHeckeEigen_of_sphericalCosetTerm`, `whittaker_non_dominant_vanishing`,
  `whittaker_iwasawa_eq_casselmanShalika`, `whittaker_dominant_iwasawa_formula`
- `mirabolicSchwartzIndicator_iwasawa_eq_one_iff`, `equal_rank_iwasawa_tsum_eq_localEulerFactor`,
  `equal_rank_iwasawa_quotient_integral_eq_localEulerFactor`
- `weylTwoRhoExponent_padZeroCoweight_sub`, `strict_rank_iwasawa_tsum_eq_localEulerFactor`,
  `strict_rank_iwasawa_quotient_integral_eq_localEulerFactor`
-/

public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm

namespace PaperLib

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix
open _root_.NumberField
open ValuativeRel
open Automorphic.AnalyticCauchyConvergence
open Automorphic.DominantCoweightSchur (IsDominantCoweight isDominantCoweight_def
  IsEffectiveCoweight isEffectiveCoweight_def effectiveDiagram rowLen_effectiveDiagram
  rowLen_effectiveDiagram_eq_zero_of_le algBorelHalfModulus algBorelHalfModulus_def
  dominantSchurOrZero dominantSchurOrZero_of_dominant laurentSchur laurentSchur_def
  laurentSchur_eq_eval_effectiveDiagram minEntry coweightBaseDiagram)
open Automorphic.IwahoriWhittakerRecurrence Automorphic.UnipotentConductorVanishing
open Automorphic.SchurWhittakerValue (canonicalWhittaker canonicalWhittaker_one
  canonicalWhittaker_diagCoweight isSphericalWhittaker_canonicalWhittaker
  canonicalWhittakerModel SphericalWhittakerModel isIwasawaField_of_isUniformizerValuedField
  sphericalWhittakerModel_unique_W₀ casselmanShalika_iwasawa_formula)
open RankinSelbergConvolution.ResidueCriterion (localEulerFactor localEulerFactor_apply)
open scoped BigOperators ComplexConjugate ENNReal MatrixGroups _root_.NumberField Topology

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SphericalShintani

/-! ### 1. Block-Diagonal Levi Embeddings `diag(h, I_{n-m})` -/

section LeviEmbedding

private lemma finSumCongr_symm_eq {m n : ℕ} (hm : m ≤ n) (i : Fin n) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))).symm i =
      if hi : i.1 < m then Sum.inl ⟨i.1, hi⟩
      else Sum.inr ⟨i.1 - m, by omega⟩ := by
  apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))).injective
  rw [Equiv.apply_symm_apply]
  split_ifs with hi
  · ext
    simp
  · ext
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
      Fin.val_natAdd]
    omega

/-- Upper-left block-diagonal Levi embedding `h ↦ diag(h, I_{n-m})` (`GL_m(R) →* GL_n(R)`). -/
@[expose]
def leviBlockGL {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n) :
    GL (Fin m) R →* GL (Fin n) R :=
  Units.map
    ((Matrix.reindexRingEquiv R
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))).toMonoidHom.comp
      { toFun := fun A ↦ Matrix.fromBlocks A 0 0 1
        map_one' := Matrix.fromBlocks_one
        map_mul' := fun A B ↦ by simp [Matrix.fromBlocks_multiply] })

@[simp, grind =]
theorem coe_leviBlockGL_apply {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n) (h : GL (Fin m) R)
    (i j : Fin n) :
    (leviBlockGL hm h).val i j =
      if hi : i.1 < m then
        if hj : j.1 < m then h.val ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if i = j then 1 else 0 := by
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  rw [leviBlockGL, Units.coe_map]
  change Matrix.reindex e e (Matrix.fromBlocks h.val 0 0 1) i j = _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumCongr_symm_eq hm i,
    finSumCongr_symm_eq hm j]
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · simp [hi, hj]
    · simp [hi, hj]
  · by_cases hj : j.1 < m
    · have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      simp [hi, hj, hij]
    · have hij_iff :
          (⟨i.1 - m, by omega⟩ : Fin (n - m)) = ⟨j.1 - m, by omega⟩ ↔ i = j := by
        rw [Fin.ext_iff, Fin.ext_iff]
        dsimp only
        omega
      simp [hi, hj, Matrix.one_apply, hij_iff]

/-- `leviBlockGL hm` preserves determinants (`det(diag(h, I_{n-m})) = det h`). -/
@[simp, grind =]
theorem det_leviBlockGL {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n) (h : GL (Fin m) R) :
    (leviBlockGL hm h).val.det = h.val.det := by
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  rw [leviBlockGL, Units.coe_map]
  change (Matrix.reindex e e (Matrix.fromBlocks h.val 0 0 1)).det = h.val.det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- `leviBlockGL hm` maps `upperUnipotent m F₀` into `upperUnipotent n F₀`. -/
theorem leviBlockGL_mem_upperUnipotent {F₀ : Type*} [Field F₀] {m n : ℕ} (hm : m ≤ n)
    (u : upperUnipotent m F₀) :
    leviBlockGL hm u.1 ∈ upperUnipotent n F₀ := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [coe_leviBlockGL_apply]
    by_cases hi : i.1 < m
    · rw [dite_eq_left hi, dite_eq_left hi]
      exact u.2.1 ⟨i.1, hi⟩
    · simp [hi]
  · rw [coe_leviBlockGL_apply]
    by_cases hi : i.1 < m
    · have hj : j.1 < m := lt_trans hij hi
      rw [dite_eq_left hi, dite_eq_left hj]
      exact u.2.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · simp [hi, ne_of_gt hij]

/-- `leviBlockGL hm` preserves `UnipotentConductorVanishing.superdiagSum` for every `m ≤ n`. -/
theorem superdiagSum_leviBlockGL {F₀ : Type*} [Field F₀] {m n : ℕ} (hm : m ≤ n)
    (u : upperUnipotent m F₀) :
    Automorphic.UnipotentConductorVanishing.superdiagSum
        ⟨leviBlockGL hm u.1, leviBlockGL_mem_upperUnipotent hm u⟩ =
      Automorphic.UnipotentConductorVanishing.superdiagSum u := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_superdiagSum, toAdd_superdiagSum]
  let emb : Fin (m - 1) ↪ Fin (n - 1) :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsub : (∑ k : Fin (n - 1),
        (leviBlockGL hm u.1).val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) =
      ∑ k ∈ Finset.univ.map emb,
        (leviBlockGL hm u.1).val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnk ↦ ?_
    have hk_ge : ¬ k.1 < m - 1 :=
      fun hlt ↦ hnk (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [coe_leviBlockGL_apply]
    by_cases hk_lt : k.1 < m
    · have hsucc_nlt : ¬ k.1 + 1 < m := by omega
      simp [hk_lt, hsucc_nlt]
    · have hne : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩ :=
        Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k.1))
      simp [hk_lt, hne]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : k.1 < m := by omega
  have hk2 : k.1 + 1 < m := by omega
  change (leviBlockGL hm u.1).val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
    u.1.val ⟨k.1, hk1⟩ ⟨k.1 + 1, hk2⟩
  rw [coe_leviBlockGL_apply, dite_eq_left hk1, dite_eq_left hk2]

/-- Block-diagonal coweight embedding `Fin m → ℤ` into `Fin n → ℤ` (`m ≤ n`) by zero-padding. -/
@[expose]
def padZeroCoweight {m n : ℕ} (_hm : m ≤ n) (μ : Fin m → ℤ) (i : Fin n) : ℤ :=
  if hi : i.1 < m then μ ⟨i.1, hi⟩ else 0

@[simp, grind =]
theorem padZeroCoweight_apply {m n : ℕ} (hm : m ≤ n) (μ : Fin m → ℤ) (i : Fin n) :
    padZeroCoweight hm μ i = if hi : i.1 < m then μ ⟨i.1, hi⟩ else 0 := rfl

end LeviEmbedding

/-! ### 2. Spherical Hecke Unfolding and the Shintani–Casselman–Shalika Formula -/

section ShintaniAndRankinSelberg

variable {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
  {ϖ : (v.adicCompletion F)ˣ} {ψ : Multiplicative (v.adicCompletion F) →* ℂˣ}

private local instance instFiniteQuotientAsIdealUSH (w : HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ w.asIdeal) := finite_quotient_asIdeal w

private local instance instFintypeQuotientAsIdealUSH (w : HeightOneSpectrum (𝓞 F)) :
    Fintype (𝓞 F ⧸ w.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)

/-- `leviBlockGL hm` maps `localHyperspecialSubgroup F m v` into `localHyperspecialSubgroup F n v`.
-/
theorem leviBlockGL_mem_localHyperspecialSubgroup {m n : ℕ} (hm : m ≤ n)
    (v : HeightOneSpectrum (𝓞 F)) {k : GL (Fin m) (v.adicCompletion F)}
    (hk : k ∈ localHyperspecialSubgroup F m v) :
    leviBlockGL hm k ∈ localHyperspecialSubgroup F n v := by
  obtain ⟨hk1, hk2⟩ := mem_localHyperspecialSubgroup_iff_entries.mp hk
  have hent (g : GL (Fin m) (v.adicCompletion F))
      (hg : ∀ i' j', g.val i' j' ∈ v.adicCompletionIntegers F) (i j : Fin n) :
      (leviBlockGL hm g).val i j ∈ v.adicCompletionIntegers F := by
    rw [coe_leviBlockGL_apply]
    split_ifs with hi hj
    · exact hg ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · exact zero_mem _
    · exact one_mem _
    · exact zero_mem _
  rw [mem_localHyperspecialSubgroup_iff_entries, ← map_inv]
  exact ⟨hent k hk1, hent k⁻¹ hk2⟩

/-- `leviBlockGL hm` maps `localCoweightDiag ϖ μ` to `localCoweightDiag ϖ (padZeroCoweight hm μ)`.
-/
@[simp]
theorem leviBlockGL_localCoweightDiag {m n : ℕ} (hm : m ≤ n)
    (ϖ : (v.adicCompletion F)ˣ) (μ : Fin m → ℤ) :
    leviBlockGL hm (localCoweightDiag ϖ μ) = localCoweightDiag ϖ (padZeroCoweight hm μ) := by
  apply Units.ext
  rw [coe_localCoweightDiag]
  have hdiag_m (a b : Fin m) : (localCoweightDiag ϖ μ).val a b =
      Matrix.diagonal (fun r : Fin m ↦ (ϖ : v.adicCompletion F) ^ μ r) a b :=
    congrFun (congrFun (coe_localCoweightDiag ϖ μ) a) b
  refine Matrix.ext fun i j ↦ ?_
  rw [coe_leviBlockGL_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.1 < m
    · rw [dite_eq_left hi, dite_eq_left hi, hdiag_m, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_eq, padZeroCoweight_apply, dite_eq_left hi]
    · simp [hi, padZeroCoweight_apply]
  · rw [Matrix.diagonal_apply_ne _ hij]
    by_cases hi : i.1 < m
    · by_cases hj : j.1 < m
      · have hij' : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun h ↦ hij (Fin.ext (Fin.mk.inj h))
        rw [dite_eq_left hi, dite_eq_left hj, hdiag_m, Matrix.diagonal_apply_ne _ hij']
      · simp [hi, hj]
    · simp [hi, hij]

private lemma absNorm_real_gt_one (v : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

private lemma absNorm_real_pos (v : HeightOneSpectrum (𝓞 F)) :
    (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
  zero_lt_one.trans (absNorm_real_gt_one v)

/-- Positive real square root $\sqrt{N(v)} \in \mathbb{C}^\times$ of the norm of $v$. -/
@[expose]
def localHalfNormUnit (v : HeightOneSpectrum (𝓞 F)) : ℂˣ :=
  Units.mk0 ((Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)))).ne')

/-- Integer powers of `localHalfNormUnit v` agree with half-integral powers of `N(v)`. -/
theorem coe_localHalfNormUnit_zpow (v : HeightOneSpectrum (𝓞 F)) (z : ℤ) :
    ((localHalfNormUnit v ^ z : ℂˣ) : ℂ) =
      (((Ideal.absNorm v.asIdeal : ℝ) ^ ((z : ℝ) / 2) : ℝ) : ℂ) := by
  have hpos := absNorm_real_pos v
  have hr : (Real.sqrt (Ideal.absNorm v.asIdeal : ℝ)) ^ z =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((z : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos.le, one_div_mul_eq_div]
  rw [Units.val_zpow_eq_zpow_val]
  change (((Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ^ z) = _
  rw [← Complex.ofReal_zpow, hr]

private lemma absNorm_pow_schubertRootPairs_eq {n r : ℕ} (v : HeightOneSpectrum (𝓞 F))
    {I : Finset (Fin n)} (hI : I.card = r) :
    ((Ideal.absNorm v.asIdeal : ℂ) ^ (schubertRootPairs I).card) =
      ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((r : ℝ) * ((n - r : ℕ) : ℝ) / 2 : ℝ) : ℂ))) *
        ((localHalfNormUnit v ^ weylTwoRhoExponent (indicatorCoweight I) : ℂˣ) : ℂ) := by
  have hpos := absNorm_real_pos v
  have hdim : (((schubertRootPairs I).card : ℕ) : ℝ) =
      ((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 +
        (weylTwoRhoExponent (indicatorCoweight I) : ℝ) / 2 := by
    have h2r : (2 : ℝ) * (((schubertRootPairs I).card : ℕ) : ℝ) =
        (r : ℝ) * ((n - r : ℕ) : ℝ) + (weylTwoRhoExponent (indicatorCoweight I) : ℝ) := by
      exact_mod_cast two_mul_card_schubertRootPairs hI
    linarith
  rw [coe_localHalfNormUnit_zpow]
  have hr : ((Ideal.absNorm v.asIdeal : ℝ) ^ (schubertRootPairs I).card) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2) *
        (Ideal.absNorm v.asIdeal : ℝ) ^ ((weylTwoRhoExponent (indicatorCoweight I) : ℝ) / 2) := by
    rw [← Real.rpow_natCast, hdim, Real.rpow_add hpos]
  simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_cpow hpos.le,
    Complex.ofReal_natCast] using congrArg (fun x : ℝ ↦ (x : ℂ)) hr

/-- Right spherical Hecke coset term `u H_r ↦ W (g * u * t_r)` for right-`K_v`-invariant `W`. -/
@[expose]
def whittakerHeckeCosetTerm {n : ℕ}
    (W : GL (Fin n) (v.adicCompletion F) → ℂ)
    (hW_right : ∀ (x k : GL (Fin n) (v.adicCompletion F)),
      k ∈ localHyperspecialSubgroup F n v → W (x * k) = W x)
    (g : GL (Fin n) (v.adicCompletion F)) (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) :
    localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r → ℂ :=
  Quotient.lift
    (fun u : localHyperspecialSubgroup F n v ↦
      W (g * u.1 * fundamentalCoweightDiag (n := n) ϖ r))
    (fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ sphericalDoubleCosetStab F n v ϖ r :=
        QuotientGroup.leftRel_apply.mp hab
      rw [mem_sphericalDoubleCosetStab_iff, Subgroup.coe_mul, Subgroup.coe_inv] at hmem
      let k' := (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * ((a.1)⁻¹ * b.1) *
        fundamentalCoweightDiag (n := n) ϖ r
      have hbeq : g * b.1 * fundamentalCoweightDiag (n := n) ϖ r =
          (g * a.1 * fundamentalCoweightDiag (n := n) ϖ r) * k' := by
        dsimp only [k']
        group
      rw [hbeq, hW_right _ k' hmem])

@[simp]
theorem whittakerHeckeCosetTerm_mk {n : ℕ}
    (W : GL (Fin n) (v.adicCompletion F) → ℂ)
    (hW_right : ∀ (x k : GL (Fin n) (v.adicCompletion F)),
      k ∈ localHyperspecialSubgroup F n v → W (x * k) = W x)
    (g : GL (Fin n) (v.adicCompletion F)) (ϖ : (v.adicCompletion F)ˣ) (r : ℕ)
    (u : localHyperspecialSubgroup F n v) :
    whittakerHeckeCosetTerm W hW_right g ϖ r
        (Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab F n v ϖ r)) u) =
      W (g * u.1 * fundamentalCoweightDiag (n := n) ϖ r) := rfl

/-- Spherical Whittaker Hecke eigenfunction predicate on `GL_n(F_v)` with Satake parameter `α`. -/
@[expose]
def IsWhittakerHeckeEigen {n : ℕ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (ψ : Multiplicative (v.adicCompletion F) →* ℂˣ) (α : Fin n → ℂˣ)
    (W : GL (Fin n) (v.adicCompletion F) → ℂ) : Prop :=
  ∃ hW : IsSphericalWhittaker (v.adicCompletionIntegers F).toSubring ψ W,
    ∀ (k : Fin n) (lam : Fin n → ℤ), Antitone lam →
      (@Finset.univ _ (@Fintype.ofFinite _
          (finite_sphericalDoubleCosetQuotient (n := n) v hϖ (k.1 + 1)))).sum
        (whittakerHeckeCosetTerm W
          (fun x k' hk' ↦ hW.mul_right x ⟨k', (localHyperspecialSubgroup_eq_integralGL n v) ▸ hk'⟩)
          (localCoweightDiag ϖ lam) ϖ (k.1 + 1)) =
      (((Ideal.absNorm v.asIdeal : ℂ) ^
        ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
          (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) * W (localCoweightDiag ϖ lam)

/-- **Adelic-to-Local Spherical Coset Bridge**: applying any right-equivariant Whittaker linear
functional `ℓ` to an `AdelicSatake` spherical Hecke eigenvector `x₀` yields `IsWhittakerHeckeEigen`.
-/
theorem isWhittakerHeckeEigen_of_sphericalCosetTerm {n : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (locHom : GL (Fin n) (v.adicCompletion F) →* G)
    (x₀ : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (locHom k) x₀ = x₀)
    {α : Fin n → ℂˣ} (ℓ : GL (Fin n) (v.adicCompletion F) → (H →ₗ[ℂ] ℂ))
    (hℓ_eq : ∀ (g h : GL (Fin n) (v.adicCompletion F)) (x : H),
      ℓ g (π (locHom h) x) = ℓ (g * h) x)
    (hW : IsSphericalWhittaker (v.adicCompletionIntegers F).toSubring ψ (fun g ↦ ℓ g x₀))
    (heig : ∀ k : Fin n,
      ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
          sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (sphericalCosetTerm π locHom x₀ hinv ϖ (k.1 + 1)) =
          (((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀) :
    IsWhittakerHeckeEigen hϖ ψ α (fun g ↦ ℓ g x₀) := by
  refine ⟨hW, fun k lam _ ↦ ?_⟩
  obtain ⟨hfin, hk_eq⟩ := heig k
  have hfintype :
      @Fintype.ofFinite _ (finite_sphericalDoubleCosetQuotient (n := n) v hϖ (k.1 + 1)) =
        @Fintype.ofFinite _ hfin := Subsingleton.elim _ _
  have hap := congrArg (ℓ (localCoweightDiag ϖ lam)) hk_eq
  rw [map_sum, map_smul, smul_eq_mul, ← hfintype] at hap
  rw [← hap]
  refine Finset.sum_congr rfl fun q _ ↦ Quotient.inductionOn q fun u ↦ ?_
  rw [whittakerHeckeCosetTerm_mk, sphericalCosetTerm_mk, hℓ_eq, mul_assoc]

/-- **All-Rank Schubert–Hecke Unfolding Lemma on Dominant Torus Elements**: for spherical `W`,
`r ≤ n`, and `Antitone lam`, the right-Hecke coset sum unfolds to `N(v)^{r(n-r)/2} * torusHeckeOp`.
-/
theorem sum_whittakerHeckeCosetTerm_eq_torusHeckeOp {n r : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ_int : ∀ x ∈ v.adicCompletionIntegers F, ψ (Multiplicative.ofAdd x) = 1)
    {W : GL (Fin n) (v.adicCompletion F) → ℂ}
    (hW : IsSphericalWhittaker (v.adicCompletionIntegers F).toSubring ψ W)
    (hr : r ≤ n) {lam : Fin n → ℤ} (hlam : Antitone lam) :
    (@Finset.univ _ (@Fintype.ofFinite _ (finite_sphericalDoubleCosetQuotient (n := n) v hϖ r))).sum
        (whittakerHeckeCosetTerm W
          (fun x k hk ↦ hW.mul_right x ⟨k, (localHyperspecialSubgroup_eq_integralGL n v) ▸ hk⟩)
          (localCoweightDiag ϖ lam) ϖ r) =
      ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((r : ℝ) * ((n - r : ℕ) : ℝ) / 2 : ℝ) : ℂ))) *
        torusHeckeOp (localHalfNormUnit v) r (fun μ ↦ W (localCoweightDiag ϖ μ)) lam := by
  let hW_right : ∀ (x k : GL (Fin n) (v.adicCompletion F)),
      k ∈ localHyperspecialSubgroup F n v → W (x * k) = W x := fun x k hk ↦
    hW.mul_right x ⟨k, (localHyperspecialSubgroup_eq_integralGL n v) ▸ hk⟩
  let instFinQ : Fintype (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) :=
    @Fintype.ofFinite _ (finite_sphericalDoubleCosetQuotient (n := n) v hϖ r)
  have hsum_eq := @Equiv.sum_comp
    (Σ I : {I : Finset (Fin n) // I.card = r}, (schubertRootPairs I.1 → (𝓞 F ⧸ v.asIdeal)))
    (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) ℂ
    inferInstance instFinQ _ (schubertCosetEquiv v hϖ hr)
    (whittakerHeckeCosetTerm W hW_right (localCoweightDiag ϖ lam) ϖ r)
  rw [← hsum_eq]
  have hterm : ∀ x : Σ I : {I : Finset (Fin n) // I.card = r},
      (schubertRootPairs I.1 → (𝓞 F ⧸ v.asIdeal)),
      whittakerHeckeCosetTerm W hW_right (localCoweightDiag ϖ lam) ϖ r
          (schubertCosetEquiv v hϖ hr x) =
        W (localCoweightDiag ϖ (lam + indicatorCoweight x.1.1)) := by
    rintro ⟨I, c⟩
    rw [schubertCosetEquiv_apply, whittakerHeckeCosetTerm_mk, mul_assoc,
      schubertCosetRep_mul_fundamentalCoweightDiag]
    let u_conj_gl : GL (Fin n) (v.adicCompletion F) :=
      localCoweightDiag ϖ (- -lam) * schubertUnipotentGL v I.1 c * localCoweightDiag ϖ (-lam)
    let u' : upperUnipotent n (v.adicCompletion F) :=
      ⟨u_conj_gl, localCoweightDiag_conj_mem_upperUnipotent ϖ (-lam)
        ⟨schubertUnipotentGL v I.1 c, schubertUnipotentGL_mem_upperUnipotent v I.1 c⟩⟩
    have hu'_int : u'.1 ∈ integralGL n (v.adicCompletionIntegers F).toSubring := by
      refine (upperUnipotent_mem_integralGL_iff u').mpr fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        rw [u'.2.1 i]
        exact one_mem _
      · change (((localCoweightDiag ϖ (- -lam) * schubertUnipotentGL v I.1 c) *
          localCoweightDiag ϖ (-lam)).val i j) ∈ v.adicCompletionIntegers F
        rw [neg_neg, Units.val_mul, Units.val_mul, coe_localCoweightDiag, coe_localCoweightDiag,
          schubertUnipotentGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply,
          Matrix.one_apply_ne hij, zero_add]
        change (_ * (if hp : (i, j) ∈ schubertRootPairs I.1 then
          (residueLift v (c ⟨(i, j), hp⟩) : v.adicCompletion F) else 0) * _) ∈ _
        split_ifs with hp
        · have hlt : i < j := (mem_schubertRootPairs.mp hp).1
          have hassoc (a b x : v.adicCompletion F) : a * x * b = (a * b) * x := by ring
          simp only [Pi.neg_apply]
          rw [hassoc, ← zpow_add₀ ϖ.ne_zero]
          exact mul_mem
            ((uniformizer_zpow_mem_integers_iff hϖ _).mpr (sub_nonneg.mpr (hlam hlt.le)))
            (residueLift v (c ⟨(i, j), hp⟩)).2
        · simp [zero_mem]
    have hperm_int : permGL (permOfCardEq hr I.1 I.2) ∈
        integralGL n (v.adicCompletionIntegers F).toSubring :=
      (localHyperspecialSubgroup_eq_integralGL n v) ▸ permGL_mem_localHyperspecialSubgroup v _
    have hfac : localCoweightDiag ϖ lam *
        (schubertUnipotentGL v I.1 c * localCoweightDiag ϖ (indicatorCoweight I.1) *
          permGL (permOfCardEq hr I.1 I.2)) =
        u'.1 * localCoweightDiag ϖ (lam + indicatorCoweight I.1) *
          permGL (permOfCardEq hr I.1 I.2) := by
      dsimp only [u', u_conj_gl]
      rw [neg_neg, localCoweightDiag_add, ← localCoweightDiag_inv]
      group
    rw [hfac, hW u' (localCoweightDiag ϖ (lam + indicatorCoweight I.1)) ⟨_, hperm_int⟩,
      whittakerChar_eq_one_of_mem_integralGL hψ_int hu'_int, Units.val_one, one_mul]
  simp_rw [hterm]
  rw [Fintype.sum_sigma]
  have hinner (I : {I : Finset (Fin n) // I.card = r}) :
      (∑ _c : schubertRootPairs I.1 → (𝓞 F ⧸ v.asIdeal),
        W (localCoweightDiag ϖ (lam + indicatorCoweight I.1))) =
      ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((r : ℝ) * ((n - r : ℕ) : ℝ) / 2 : ℝ) : ℂ))) *
        (((localHalfNormUnit v ^ weylTwoRhoExponent (indicatorCoweight I.1) : ℂˣ) : ℂ) *
          W (localCoweightDiag ϖ (lam + indicatorCoweight I.1))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul,
      Nat.cast_pow, Nat.card_eq_fintype_card.symm, natCard_quotient_asIdeal,
      absNorm_pow_schubertRootPairs_eq v I.2, mul_assoc]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  congr 1
  exact (Finset.sum_subtype (Finset.powersetCard r (Finset.univ : Finset (Fin n)))
    (fun _ ↦ Finset.mem_powersetCard_univ)
    (fun I ↦ ((localHalfNormUnit v ^ weylTwoRhoExponent (indicatorCoweight I) : ℂˣ) : ℂ) *
      W (localCoweightDiag ϖ (lam + indicatorCoweight I)))).symm

/-- **Casselman–Shalika Non-Dominant Vanishing on `v.adicCompletion F`**: `W (diag(ϖ^lam)) = 0`
whenever `¬ Antitone lam`. -/
theorem whittaker_non_dominant_vanishing {n : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    {W : GL (Fin n) (v.adicCompletion F) → ℂ}
    (hW : IsSphericalWhittaker (v.adicCompletionIntegers F).toSubring ψ W)
    {lam : Fin n → ℤ} (hndom : ¬ Antitone lam) :
    W (localCoweightDiag ϖ lam) = 0 := by
  rw [localCoweightDiag_eq_diagCoweight]
  exact casselman_shalika_non_dominant_vanishing
    (isUniformizerValuedField_adicCompletion hϖ).1 ϖ.ne_zero hψ hW hndom

/-- Normalized group-level Shintani–Casselman–Shalika spherical Whittaker function on `GL_n(F_v)`.
-/
@[expose]
def sphericalWhittakerCS {n : ℕ} (_hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (ψ : Multiplicative (v.adicCompletion F) →* ℂˣ) (α : Fin n → ℂˣ) :
    GL (Fin n) (v.adicCompletion F) → ℂ :=
  canonicalWhittaker (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ϖ.ne_zero
    ψ (localHalfNormUnit v) α

/-- `sphericalWhittakerCS` satisfies `IsWhittakerHeckeEigen` with identity value `1`. -/
theorem isWhittakerHeckeEigen_sphericalWhittakerCS {n : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    (α : Fin n → ℂˣ) :
    sphericalWhittakerCS hϖ ψ α 1 = 1 ∧
    IsWhittakerHeckeEigen hϖ ψ α (sphericalWhittakerCS hϖ ψ α) := by
  have hval := isUniformizerValuedField_adicCompletion hϖ
  have hsph : IsSphericalWhittaker (v.adicCompletionIntegers F).toSubring ψ
      (sphericalWhittakerCS hϖ ψ α) :=
    isSphericalWhittaker_canonicalWhittaker hval.1 ϖ.ne_zero hψ (localHalfNormUnit v) α
  have hdiag : (fun μ ↦ sphericalWhittakerCS hϖ ψ α (localCoweightDiag ϖ μ)) =
      whittakerTorusProfile (localHalfNormUnit v) α :=
    funext fun μ ↦ by
      rw [localCoweightDiag_eq_diagCoweight]
      exact canonicalWhittaker_diagCoweight hval.1 ϖ.ne_zero hψ (localHalfNormUnit v) α μ
  refine ⟨canonicalWhittaker_one hval.1 ϖ.ne_zero hψ (localHalfNormUnit v) α, hsph,
    fun k lam hlam ↦ ?_⟩
  rw [sum_whittakerHeckeCosetTerm_eq_torusHeckeOp hϖ hψ.1 hsph (Nat.succ_le_of_lt k.isLt) hlam,
    hdiag, torusHeckeOp_whittakerTorusProfile _ _ (k.1 + 1) hlam, ← congrFun hdiag lam,
    MvPolynomial.aeval_eq_eval, mul_assoc]

/-- **All-Rank Group-Level Shintani–Casselman–Shalika Uniqueness Theorem**: every spherical
Whittaker Hecke eigenfunction `W` satisfies `W g = W 1 * sphericalWhittakerCS hϖ ψ α g`. -/
theorem eq_mul_sphericalWhittakerCS_of_hecke_eigen {n : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    {α : Fin n → ℂˣ} {W : GL (Fin n) (v.adicCompletion F) → ℂ}
    (hWeig : IsWhittakerHeckeEigen hϖ ψ α W) (g : GL (Fin n) (v.adicCompletion F)) :
    W g = W 1 * sphericalWhittakerCS hϖ ψ α g := by
  obtain ⟨hW, heig⟩ := hWeig
  let hval := isUniformizerValuedField_adicCompletion hϖ
  let M_can := canonicalWhittakerModel n hval hψ (localHalfNormUnit v) α
  have htorus_W (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (lam : Fin n → ℤ) (hlam : Antitone lam) :
      torusHeckeOp (localHalfNormUnit v) r
          (fun μ ↦ W (diagCoweight (ϖ : v.adicCompletion F) ϖ.ne_zero μ)) lam =
        MvPolynomial.eval (fun j : Fin n ↦ (α j : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) *
          W (diagCoweight (ϖ : v.adicCompletion F) ϖ.ne_zero lam) := by
    let k : Fin n := ⟨r - 1, by omega⟩
    have hk : k.1 + 1 = r := by
      dsimp only [k]
      omega
    have heq := heig k lam hlam
    rw [sum_whittakerHeckeCosetTerm_eq_torusHeckeOp hϖ hψ.1 hW (hk ▸ hrn) hlam, hk,
      MvPolynomial.aeval_eq_eval, mul_assoc] at heq
    simpa only [localCoweightDiag_eq_diagCoweight] using mul_left_cancel₀
      (Complex.cpow_ne_zero_iff.mpr (Or.inl v.natCast_absNorm_ne_zero)) heq
  let W_adj : GL (Fin n) (v.adicCompletion F) → ℂ := fun x ↦ W x + (1 - W 1) * M_can.W₀ x
  let M_adj : SphericalWhittakerModel n (v.adicCompletionIntegers F).toSubring
      (ϖ : v.adicCompletion F) ψ (localHalfNormUnit v) α :=
    { W₀ := W_adj
      uniformizer_ne_zero := ϖ.ne_zero
      uniformizerValued := hval
      iwasawa := isIwasawaField_of_isUniformizerValuedField hval
      conductorZero := hψ
      spherical := fun u x k ↦ by
        dsimp only [W_adj]
        rw [hW u x k, M_can.spherical u x k]
        ring
      map_one := by
        dsimp only [W_adj]
        rw [M_can.map_one]
        ring
      heckeEigen := fun r hr1 hrn lam hlam ↦ by
        have hlin : torusHeckeOp (localHalfNormUnit v) r
            (fun μ ↦ W_adj (diagCoweight (ϖ : v.adicCompletion F) ϖ.ne_zero μ)) lam =
            torusHeckeOp (localHalfNormUnit v) r
              (fun μ ↦ W (diagCoweight (ϖ : v.adicCompletion F) ϖ.ne_zero μ)) lam +
            (1 - W 1) * torusHeckeOp (localHalfNormUnit v) r
              (fun μ ↦ M_can.W₀ (diagCoweight (ϖ : v.adicCompletion F) ϖ.ne_zero μ)) lam := by
          change ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), _ =
            (∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), _) +
              (1 - W 1) * ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), _
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun I _ ↦ by
            dsimp only [W_adj]
            ring
        rw [hlin, htorus_W r hr1 hrn lam hlam, M_can.heckeEigen r hr1 hrn lam hlam]
        dsimp only [W_adj]
        ring }
  have huniq := congrFun (sphericalWhittakerModel_unique_W₀ M_adj M_can) g
  change W g + (1 - W 1) * sphericalWhittakerCS hϖ ψ α g = sphericalWhittakerCS hϖ ψ α g at huniq
  linear_combination huniq

/-- **Direct Bridge to `casselmanShalika_iwasawa_formula`**:
`W (u * diag(ϖ^lam) * k) = ψ_U(u) * δ_B(ϖ^lam)^{1/2} * dominantSchurOrZero α lam * W 1`. -/
theorem whittaker_iwasawa_eq_casselmanShalika {n : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    {α : Fin n → ℂˣ} {W : GL (Fin n) (v.adicCompletion F) → ℂ}
    (hWeig : IsWhittakerHeckeEigen hϖ ψ α W)
    (u : upperUnipotent n (v.adicCompletion F)) (lam : Fin n → ℤ)
    (k : localHyperspecialSubgroup F n v) :
    W (u.1 * localCoweightDiag ϖ lam * k.1) =
      ((whittakerChar ψ u).1 : ℂ) * (algBorelHalfModulus (localHalfNormUnit v) lam : ℂ) *
        dominantSchurOrZero α lam * W 1 := by
  let M_can := canonicalWhittakerModel n (isUniformizerValuedField_adicCompletion hϖ) hψ
    (localHalfNormUnit v) α
  have hk_int : k.1 ∈ integralGL n (v.adicCompletionIntegers F).toSubring :=
    (localHyperspecialSubgroup_eq_integralGL n v) ▸ k.2
  have hcs := casselmanShalika_iwasawa_formula M_can u lam ⟨k.1, hk_int⟩
  rw [eq_mul_sphericalWhittakerCS_of_hecke_eigen hϖ hψ hWeig, localCoweightDiag_eq_diagCoweight]
  change W 1 * M_can.W₀ (u.1 * diagCoweight (ϖ : v.adicCompletion F) ϖ.ne_zero lam * k.1) = _
  rw [hcs]
  ring

/-- **Dominant Iwasawa Shintani–Casselman–Shalika Formula with Central Shift**: for `Antitone lam`,
`W (u * diag(ϖ^lam) * k) = ψ_U(u) * δ_B(ϖ^lam)^{1/2} * s_lam(α) * W 1` with central shift
`((∏ i, α i) ^ minEntry lam)` on `coweightBaseDiagram`. -/
theorem whittaker_dominant_iwasawa_formula {n : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    {α : Fin n → ℂˣ} {W : GL (Fin n) (v.adicCompletion F) → ℂ}
    (hWeig : IsWhittakerHeckeEigen hϖ ψ α W)
    (u : upperUnipotent n (v.adicCompletion F)) {lam : Fin n → ℤ} (hlam : Antitone lam)
    (k : localHyperspecialSubgroup F n v) :
    W (u.1 * localCoweightDiag ϖ lam * k.1) =
      ((whittakerChar ψ u).1 : ℂ) * (algBorelHalfModulus (localHalfNormUnit v) lam : ℂ) *
        laurentSchur α lam (show IsDominantCoweight lam from hlam) * W 1 ∧
    laurentSchur α lam (show IsDominantCoweight lam from hlam) =
      (((∏ i : Fin n, α i) ^ minEntry lam : ℂˣ) : ℂ) *
        MvPolynomial.eval (fun i : Fin n ↦ (α i : ℂ))
          (TauCeti.diagramSchurPoly n ℂ
            (coweightBaseDiagram lam (show IsDominantCoweight lam from hlam))) := by
  let hdom : IsDominantCoweight lam := hlam
  refine ⟨?_, laurentSchur_def α lam hdom⟩
  rw [whittaker_iwasawa_eq_casselmanShalika hϖ hψ hWeig u lam k,
    dominantSchurOrZero_of_dominant α hdom]

/-! ### 3. Unramified Local Rankin–Selberg Iwasawa Sum-Integral Evaluations -/

lemma weylTwoRhoExponent_eq_dcs {n : ℕ} (lam : Fin n → ℤ) :
    Automorphic.DominantCoweightSchur.weylTwoRhoExponent lam = weylTwoRhoExponent lam := rfl

/-- Equivalence between `max_i ‖α₁ i‖ * max_j ‖α₂ j‖ < N(v)^{s.re}` (`Finset.sup'`) and pointwise
Satake norm bounds for `1 ≤ n` and `1 ≤ m`. -/
theorem sup_norm_mul_lt_rpow_iff (v : HeightOneSpectrum (𝓞 F)) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (α₁ : Fin n → ℂˣ) (α₂ : Fin m → ℂˣ) (s : ℂ) :
    (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖(α₁ i : ℂ)‖)) *
        (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ ‖(α₂ j : ℂ)‖)) <
        (Ideal.absNorm v.asIdeal : ℝ) ^ s.re ↔
      ∀ (i : Fin n) (j : Fin m),
        ‖(α₁ i : ℂ)‖ * ‖(α₂ j : ℂ)‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re := by
  let ne₁ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let ne₂ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  constructor
  · intro hlt i j
    have h1 := Finset.le_sup' (s := Finset.univ) (f := fun a : Fin n ↦ ‖(α₁ a : ℂ)‖)
      (Finset.mem_univ i)
    have h2 := Finset.le_sup' (s := Finset.univ) (f := fun b : Fin m ↦ ‖(α₂ b : ℂ)‖)
      (Finset.mem_univ j)
    exact lt_of_le_of_lt (mul_le_mul h1 h2 (norm_nonneg _)
      ((norm_nonneg (α₁ ⟨0, hn⟩ : ℂ)).trans
        (Finset.le_sup' (fun a : Fin n ↦ ‖(α₁ a : ℂ)‖) (Finset.mem_univ _)))) hlt
  · intro hpt
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ne₁ (fun a : Fin n ↦ ‖(α₁ a : ℂ)‖)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ne₂ (fun b : Fin m ↦ ‖(α₂ b : ℂ)‖)
    rw [hi₀, hj₀]
    exact hpt i₀ j₀

/-- Pointwise bound `‖α₁ i‖ * ‖α₂ j‖ < N(v)^{s.re}` characterizes `IsInCauchyPolydisc` for
`(α₁, star ∘ α₂, N(v)^(-s))`. -/
theorem norm_mul_lt_rpow_iff_isInCauchyPolydisc (v : HeightOneSpectrum (𝓞 F)) {n m : ℕ}
    (α₁ : Fin n → ℂˣ) (α₂ : Fin m → ℂˣ) (s : ℂ) :
    (∀ (i : Fin n) (j : Fin m),
        ‖(α₁ i : ℂ)‖ * ‖(α₂ j : ℂ)‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re) ↔
      IsInCauchyPolydisc (fun i ↦ (α₁ i : ℂ)) (fun j ↦ star (α₂ j : ℂ))
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  rw [isInCauchyPolydisc_iff]
  have hpos := absNorm_real_pos v
  have hrpos : 0 < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re := Real.rpow_pos_of_pos hpos s.re
  refine forall₂_congr fun i j ↦ ?_
  have hcpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ =
      ((Ideal.absNorm v.asIdeal : ℝ) ^ s.re)⁻¹ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos (-s), Complex.neg_re,
      Real.rpow_neg hpos.le]
  rw [norm_mul, norm_mul, norm_star, hcpow, ← div_eq_mul_inv, div_lt_one hrpos]

private lemma det_norm_cpow_split (v : HeightOneSpectrum (𝓞 F)) (n m d : ℕ) (s : ℂ) :
    (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(d : ℤ)) : ℝ) : ℂ) ^ (s - ((n - m : ℕ) : ℂ) / 2) =
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ d *
        (((Ideal.absNorm v.asIdeal : ℝ) ^ (((n - m : ℕ) : ℝ) * (d : ℝ) / 2) : ℝ) : ℂ) := by
  let q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
  have hq : 0 < q := absNorm_real_pos v
  have hqd : 0 < q ^ (-(d : ℤ)) := zpow_pos hq _
  have hqr : 0 < q ^ (((n - m : ℕ) : ℝ) * (d : ℝ) / 2) := Real.rpow_pos_of_pos hq _
  change ((q ^ (-(d : ℤ)) : ℝ) : ℂ) ^ (s - ((n - m : ℕ) : ℂ) / 2) =
    ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ d *
      ((q ^ (((n - m : ℕ) : ℝ) * (d : ℝ) / 2) : ℝ) : ℂ)
  rw [← Complex.ofReal_natCast (Ideal.absNorm v.asIdeal),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hqd.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'), ← Complex.exp_nat_mul,
    ← Complex.exp_log (Complex.ofReal_ne_zero.mpr hqr.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log hqd.le, ← Complex.ofReal_log hq.le, ← Complex.ofReal_log hqr.le,
    Real.log_zpow q (-(d : ℤ)), Real.log_rpow hq]
  congr 1
  push_cast
  ring

lemma norm_det_localCoweightDiag {m : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (lam : Fin m → ℤ) :
    ‖(localCoweightDiag ϖ lam).val.det‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(∑ i : Fin m, lam i)) := by
  have h1 : localCoweightDiag ϖ lam =
      (1 : upperUnipotent m (v.adicCompletion F)).1 * localCoweightDiag ϖ lam *
        (1 : localHyperspecialSubgroup F m v).1 := by simp
  rw [h1, norm_det_iwasawa hϖ 1 lam 1]

lemma whittaker_pair_iwasawa_cancel {n m : ℕ}
    (hψ_unit : ∀ a : Multiplicative (v.adicCompletion F), ‖(ψ a : ℂ)‖ = 1)
    {W₁ : GL (Fin n) (v.adicCompletion F) → ℂ} {W₂ : GL (Fin m) (v.adicCompletion F) → ℂ}
    (hW₁ : IsSphericalWhittaker (v.adicCompletionIntegers F).toSubring ψ W₁)
    (hW₂ : IsSphericalWhittaker (v.adicCompletionIntegers F).toSubring ψ W₂)
    (u₁ : upperUnipotent n (v.adicCompletion F)) (u₂ : upperUnipotent m (v.adicCompletion F))
    (hchar : whittakerChar ψ u₁ = whittakerChar ψ u₂)
    (g₁ : GL (Fin n) (v.adicCompletion F)) (g₂ : GL (Fin m) (v.adicCompletion F))
    (k₁ : localHyperspecialSubgroup F n v) (k₂ : localHyperspecialSubgroup F m v) :
    W₁ (u₁.1 * g₁ * k₁.1) * star (W₂ (u₂.1 * g₂ * k₂.1)) = W₁ g₁ * star (W₂ g₂) := by
  have hk₁ : k₁.1 ∈ integralGL n (v.adicCompletionIntegers F).toSubring :=
    (localHyperspecialSubgroup_eq_integralGL n v) ▸ k₁.2
  have hk₂ : k₂.1 ∈ integralGL m (v.adicCompletionIntegers F).toSubring :=
    (localHyperspecialSubgroup_eq_integralGL m v) ▸ k₂.2
  have h1 : ‖((whittakerChar ψ u₂).1 : ℂ)‖ = 1 := hψ_unit _
  have hu : ((whittakerChar ψ u₂).1 : ℂ) * star ((whittakerChar ψ u₂).1 : ℂ) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, one_pow,
      Complex.ofReal_one]
  rw [hW₁ u₁ g₁ ⟨k₁.1, hk₁⟩, hW₂ u₂ g₂ ⟨k₂.1, hk₂⟩, hchar, star_mul',
    show (((whittakerChar ψ u₂).1 : ℂ) * W₁ g₁) *
        (star ((whittakerChar ψ u₂).1 : ℂ) * star (W₂ g₂)) =
      (((whittakerChar ψ u₂).1 : ℂ) * star ((whittakerChar ψ u₂).1 : ℂ)) *
        (W₁ g₁ * star (W₂ g₂)) by ring,
    hu, one_mul]

/-- Well-defined Iwasawa coweight projection `U_m(F_v) g ↦ λ` on `U_m(F_v) \ GL_m(F_v)`. -/
@[expose]
def quotientIwasawaCoweight {m : ℕ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) :
    RightCosetQuotient (upperUnipotent m (v.adicCompletion F)) → (Fin m → ℤ) :=
  Quotient.lift
    (fun g : GL (Fin m) (v.adicCompletion F) ↦
      (exists_local_iwasawa_decomposition hϖ g).choose_spec.choose)
    (fun a b hab ↦ by
      have hba : b * a⁻¹ ∈ upperUnipotent m (v.adicCompletion F) :=
        QuotientGroup.rightRel_apply.mp hab
      obtain ⟨ka, hka⟩ := (exists_local_iwasawa_decomposition hϖ a).choose_spec.choose_spec
      obtain ⟨kb, hkb⟩ := (exists_local_iwasawa_decomposition hϖ b).choose_spec.choose_spec
      let u_top : upperUnipotent m (v.adicCompletion F) :=
        ⟨b * a⁻¹, hba⟩ * (exists_local_iwasawa_decomposition hϖ a).choose
      have heq : u_top.1 * localCoweightDiag ϖ
          (exists_local_iwasawa_decomposition hϖ a).choose_spec.choose * ka.1 =
          (exists_local_iwasawa_decomposition hϖ b).choose.1 *
            localCoweightDiag ϖ (exists_local_iwasawa_decomposition hϖ b).choose_spec.choose *
            kb.1 := by
        dsimp only [u_top]
        rw [Subgroup.coe_mul, mul_assoc (b * a⁻¹), mul_assoc (b * a⁻¹), ← hka]
        simpa [mul_assoc] using hkb
      exact local_iwasawa_coweight_unique hϖ heq)

@[simp]
theorem quotientIwasawaCoweight_mk_iwasawa {m : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (u : upperUnipotent m (v.adicCompletion F)) (lam : Fin m → ℤ)
    (k : localHyperspecialSubgroup F m v) :
    quotientIwasawaCoweight hϖ
        (Quotient.mk (QuotientGroup.rightRel (upperUnipotent m (v.adicCompletion F)))
          (u.1 * localCoweightDiag ϖ lam * k.1)) = lam := by
  let d := exists_local_iwasawa_decomposition hϖ (u.1 * localCoweightDiag ϖ lam * k.1)
  obtain ⟨k₀, hk₀⟩ := d.choose_spec.choose_spec
  exact (local_iwasawa_coweight_unique hϖ hk₀).symm

/-- Local Iwasawa double-coset cell `U_m(F_v) \ U_m(F_v) diag(ϖ^lam) K_v`. -/
@[expose]
def iwasawaQuotientCell {m : ℕ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (lam : Fin m → ℤ) : Set (RightCosetQuotient (upperUnipotent m (v.adicCompletion F))) :=
  quotientIwasawaCoweight hϖ ⁻¹' {lam}

private lemma quotient_integral_eq_weighted_tsum {m : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    [MeasurableSpace (RightCosetQuotient (upperUnipotent m (v.adicCompletion F)))]
    (μ : Measure (RightCosetQuotient (upperUnipotent m (v.adicCompletion F))))
    (hcell_meas : ∀ lam : Fin m → ℤ, MeasurableSet (iwasawaQuotientCell hϖ lam))
    (hcell_vol : ∀ lam : Fin m → ℤ,
      μ (iwasawaQuotientCell hϖ lam) =
        ENNReal.ofReal ((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent lam : ℝ)))
    {G_fn : GL (Fin m) (v.adicCompletion F) → ℂ} {f_torus : (Fin m → ℤ) → ℂ}
    (hG_eq : ∀ g : GL (Fin m) (v.adicCompletion F),
      G_fn g = f_torus (quotientIwasawaCoweight hϖ
        (Quotient.mk (QuotientGroup.rightRel (upperUnipotent m (v.adicCompletion F))) g)))
    (hsum : Summable (fun lam : Fin m → ℤ ↦
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent lam : ℝ) : ℝ) : ℂ) * f_torus lam)) :
    IsLeftSubgroupInvariant (upperUnipotent m (v.adicCompletion F)) G_fn ∧
    Integrable (leftCosetEval (upperUnipotent m (v.adicCompletion F)) G_fn) μ ∧
    (∫ z : RightCosetQuotient (upperUnipotent m (v.adicCompletion F)),
        leftCosetEval (upperUnipotent m (v.adicCompletion F)) G_fn z ∂μ) =
      ∑' lam : Fin m → ℤ,
        (((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent lam : ℝ) : ℝ) : ℂ) * f_torus lam := by
  let w : (Fin m → ℤ) → ℝ := fun lam ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent lam : ℝ)
  have hw_nn (lam : Fin m → ℤ) : 0 ≤ w lam := Real.rpow_nonneg (absNorm_real_pos v).le _
  have hf_meas : Measurable (quotientIwasawaCoweight (m := m) hϖ) := fun s _ ↦ by
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion (Set.to_countable s) fun lam _ ↦ hcell_meas lam
  have hmap_eq : Measure.map (quotientIwasawaCoweight hϖ) μ =
      Measure.count.withDensity (fun lam ↦ ENNReal.ofReal (w lam)) :=
    Measure.ext_of_singleton fun lam ↦ by
      rw [Measure.map_apply hf_meas (measurableSet_singleton lam),
        show quotientIwasawaCoweight hϖ ⁻¹' {lam} = iwasawaQuotientCell hϖ lam from rfl,
        hcell_vol lam, withDensity_apply _ (measurableSet_singleton lam), lintegral_singleton,
        Measure.count_singleton, mul_one]
  have hinv : IsLeftSubgroupInvariant (upperUnipotent m (v.adicCompletion F)) G_fn :=
    fun u hu g ↦ by
      have hmk : Quotient.mk (QuotientGroup.rightRel (upperUnipotent m (v.adicCompletion F)))
          (u * g) = Quotient.mk _ g :=
        Quotient.sound (QuotientGroup.rightRel_apply.mpr
          (by simpa [mul_assoc] using Subgroup.inv_mem _ hu))
      rw [hG_eq (u * g), hG_eq g, hmk]
  have hcoset : leftCosetEval (upperUnipotent m (v.adicCompletion F)) G_fn =
      fun z ↦ f_torus (quotientIwasawaCoweight hϖ z) :=
    funext fun z ↦ Quotient.inductionOn z fun g ↦ by rw [leftCosetEval_mk hinv g, hG_eq g]
  have hw_meas : Measurable (fun lam : Fin m → ℤ ↦ ENNReal.ofReal (w lam)) :=
    measurable_of_countable _
  have hw_lt : ∀ᵐ _lam ∂(Measure.count : Measure (Fin m → ℤ)), ENNReal.ofReal (w _lam) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hsmul_eq : (fun lam : Fin m → ℤ ↦ (ENNReal.ofReal (w lam)).toReal • f_torus lam) =
      fun lam : Fin m → ℤ ↦ (w lam : ℂ) * f_torus lam :=
    funext fun lam ↦ by rw [ENNReal.toReal_ofReal (hw_nn lam), Complex.real_smul]
  have hint_count : Integrable (fun lam ↦ (w lam : ℂ) * f_torus lam) Measure.count :=
    integrable_count_iff.mpr hsum.norm
  have hint_wd : Integrable f_torus
      (Measure.count.withDensity (fun lam ↦ ENNReal.ofReal (w lam))) := by
    rw [integrable_withDensity_iff_integrable_smul' hw_meas hw_lt, hsmul_eq]
    exact hint_count
  have haesm : AEStronglyMeasurable f_torus (Measure.map (quotientIwasawaCoweight hϖ) μ) :=
    (measurable_of_countable f_torus).aestronglyMeasurable
  rw [← hmap_eq] at hint_wd
  refine ⟨hinv, hcoset ▸ hint_wd.comp_measurable hf_meas, ?_⟩
  rw [hcoset, ← integral_map hf_meas.aemeasurable haesm, hmap_eq,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt f_torus, hsmul_eq,
    integral_countable hint_count]
  refine tsum_congr fun lam ↦ ?_
  rw [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

/-- **Levi Weyl Half-Sum Exponent Shift Identity (`m ≤ n`)**:
`⟨2ρ_n, padZeroCoweight hm μ⟩ - ⟨2ρ_m, μ⟩ = (n - m) * ∑ i : Fin m, μ i`. -/
theorem weylTwoRhoExponent_padZeroCoweight_sub {m n : ℕ} (hm : m ≤ n) (μ : Fin m → ℤ) :
    weylTwoRhoExponent (padZeroCoweight hm μ) - weylTwoRhoExponent μ =
      ((n - m : ℕ) : ℤ) * ∑ i : Fin m, μ i := by
  let emb : Fin m ↪ Fin n :=
    ⟨fun r ↦ ⟨r.1, r.isLt.trans_le hm⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hpad_sum : (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * padZeroCoweight hm μ i) =
      ∑ r : Fin m, ((n : ℤ) - 1 - 2 * (r.1 : ℤ)) * μ r := by
    have hsub : (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * padZeroCoweight hm μ i) =
        ∑ i ∈ Finset.univ.map emb, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * padZeroCoweight hm μ i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_
      have hi : ¬ i.1 < m :=
        fun hlt ↦ hni (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [padZeroCoweight_apply, hi]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ((n : ℤ) - 1 - 2 * (r.1 : ℤ)) * padZeroCoweight hm μ ⟨r.1, r.isLt.trans_le hm⟩ = _
    rw [padZeroCoweight_apply, dite_eq_left r.isLt]
  change (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * padZeroCoweight hm μ i) -
    (∑ r : Fin m, ((m : ℤ) - 1 - 2 * (r.1 : ℤ)) * μ r) = _
  rw [hpad_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Int.ofNat_sub hm]
  ring

private lemma isDominant_padZeroCoweight_of_effective {m n : ℕ} (hm : m ≤ n) {μ : Fin m → ℤ}
    (hdom : IsDominantCoweight μ) (heff : IsEffectiveCoweight μ) :
    IsDominantCoweight (padZeroCoweight hm μ) ∧ IsEffectiveCoweight (padZeroCoweight hm μ) := by
  rw [isDominantCoweight_def] at hdom ⊢
  rw [isEffectiveCoweight_def] at heff ⊢
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hj : j.1 < m
    · have hi : i.1 < m := lt_of_le_of_lt hij hj
      have hle : (⟨i.1, hi⟩ : Fin m) ≤ ⟨j.1, hj⟩ := hij
      simpa [padZeroCoweight_apply, hi, hj] using hdom hle
    · by_cases hi : i.1 < m
      · simpa [padZeroCoweight_apply, hi, hj] using heff ⟨i.1, hi⟩
      · simp [padZeroCoweight_apply, hi, hj]
  · by_cases hi : i.1 < m
    · simpa [padZeroCoweight_apply, hi] using heff ⟨i.1, hi⟩
    · simp [padZeroCoweight_apply, hi]

lemma colLen_effectiveDiagram_le {m : ℕ} (μ : Fin m → ℤ) (hμ : IsDominantCoweight μ) :
    (effectiveDiagram μ hμ).colLen 0 ≤ m := by
  by_contra hlt
  have hpos : 0 < (effectiveDiagram μ hμ).rowLen m :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt))
  rw [rowLen_effectiveDiagram_eq_zero_of_le μ hμ le_rfl] at hpos
  omega

/-- Equivalence between dominant effective `m`-coweights and bounded-height Young diagrams. -/
@[expose] def dominantEffectiveRectEquiv {m n : ℕ} (hm : m ≤ n) :
    {μ : Fin m → ℤ // IsDominantCoweight μ ∧ IsEffectiveCoweight μ} ≃
      {D : YoungDiagram // D.colLen 0 ≤ min n m} where
  toFun x := ⟨effectiveDiagram x.1 x.2.1,
    (colLen_effectiveDiagram_le x.1 x.2.1).trans_eq (Nat.min_eq_right hm).symm⟩
  invFun D := ⟨fun i : Fin m ↦ (D.1.rowLen i : ℤ),
    ⟨(isDominantCoweight_def _).mpr (fun i j hij ↦ Int.ofNat_le.mpr (D.1.rowLen_anti i j hij)),
      (isEffectiveCoweight_def _).mpr (fun _ ↦ Int.natCast_nonneg _)⟩⟩
  left_inv x := Subtype.ext (funext fun i ↦ by
    have hrow := rowLen_effectiveDiagram x.1 x.2.1 i
    have hi0 := (isEffectiveCoweight_def x.1).mp x.2.2 i
    dsimp only
    rw [hrow, Int.toNat_of_nonneg hi0])
  right_inv D := by
    let μD : Fin m → ℤ := fun i ↦ (D.1.rowLen i : ℤ)
    have hdomD : IsDominantCoweight μD :=
      (isDominantCoweight_def _).mpr (fun i j hij ↦ Int.ofNat_le.mpr (D.1.rowLen_anti i j hij))
    apply Subtype.ext
    apply YoungDiagram.rowLen_injective
    ext j
    change (effectiveDiagram μD hdomD).rowLen j = D.1.rowLen j
    by_cases hj : j < m
    · simpa [μD] using rowLen_effectiveDiagram μD hdomD ⟨j, hj⟩
    · rw [rowLen_effectiveDiagram_eq_zero_of_le μD hdomD (Nat.le_of_not_lt hj),
        YoungDiagram.rowLen_eq_zero_of_colLen_le
          ((D.2.trans_eq (Nat.min_eq_right hm)).trans (Nat.le_of_not_lt hj))]

lemma dominant_effective_weighted_term_eq {m n : ℕ} (hm : m ≤ n)
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    {α₁ : Fin n → ℂˣ} {α₂ : Fin m → ℂˣ}
    {W₁ : GL (Fin n) (v.adicCompletion F) → ℂ} {W₂ : GL (Fin m) (v.adicCompletion F) → ℂ}
    (hW₁ : IsWhittakerHeckeEigen hϖ ψ α₁ W₁) (hW₂ : IsWhittakerHeckeEigen hϖ ψ α₂ W₂)
    (s : ℂ) (x : {μ : Fin m → ℤ // IsDominantCoweight μ ∧ IsEffectiveCoweight μ}) :
    (((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent x.1 : ℝ) : ℝ) : ℂ) *
      (W₁ (localCoweightDiag ϖ (padZeroCoweight hm x.1)) * star (W₂ (localCoweightDiag ϖ x.1)) *
        ((‖(localCoweightDiag ϖ x.1).val.det‖ : ℂ) ^ (s - ((n - m : ℕ) : ℂ) / 2))) =
    (W₁ 1 * star (W₂ 1)) *
      cauchySchurTerm (fun i ↦ (α₁ i : ℂ)) (fun j ↦ star (α₂ j : ℂ))
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (dominantEffectiveRectEquiv hm x).1 := by
  let q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
  have hq : 0 < q := absNorm_real_pos v
  obtain ⟨hpad, hpad0⟩ := isDominant_padZeroCoweight_of_effective hm x.2.1 x.2.2
  let D : YoungDiagram := (dominantEffectiveRectEquiv hm x).1
  have hD_pad : effectiveDiagram (padZeroCoweight hm x.1) hpad = D :=
    YoungDiagram.rowLen_injective (funext fun j ↦ by
      by_cases hjm : j < m
      · have h1 := rowLen_effectiveDiagram (padZeroCoweight hm x.1) hpad ⟨j, hjm.trans_le hm⟩
        have h2 := rowLen_effectiveDiagram x.1 x.2.1 ⟨j, hjm⟩
        simp only [padZeroCoweight_apply, dite_eq_left hjm] at h1 h2
        exact h1.trans h2.symm
      · rw [show D.rowLen j = 0 from
          rowLen_effectiveDiagram_eq_zero_of_le x.1 x.2.1 (Nat.le_of_not_lt hjm)]
        by_cases hjn : j < n
        · simpa [padZeroCoweight_apply, hjm] using
            rowLen_effectiveDiagram (padZeroCoweight hm x.1) hpad ⟨j, hjn⟩
        · exact rowLen_effectiveDiagram_eq_zero_of_le _ hpad (Nat.le_of_not_lt hjn))
  have hcard_z : (D.card : ℤ) = ∑ i : Fin m, x.1 i := by
    have hof := YoungDiagram.ofRowLensFin_rowLen D (colLen_effectiveDiagram_le x.1 x.2.1)
    have hcard_nat : D.card = ∑ i : Fin m, D.rowLen i :=
      (congrArg YoungDiagram.card hof.symm).trans (YoungDiagram.card_ofRowLensFin _ _)
    rw [hcard_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((effectiveDiagram x.1 x.2.1).rowLen i : ℤ) = x.1 i
    rw [rowLen_effectiveDiagram, Int.toNat_of_nonneg ((isEffectiveCoweight_def x.1).mp x.2.2 i)]
  have hw_eval {d : ℕ} {α : Fin d → ℂˣ} {W : GL (Fin d) (v.adicCompletion F) → ℂ}
      (hW : IsWhittakerHeckeEigen hϖ ψ α W) {ν : Fin d → ℤ}
      (hν : IsDominantCoweight ν) (hν0 : IsEffectiveCoweight ν) :
      W (localCoweightDiag ϖ ν) =
        ((q ^ (-(weylTwoRhoExponent ν : ℝ) / 2) : ℝ) : ℂ) *
          MvPolynomial.eval (fun i ↦ (α i : ℂ))
            (TauCeti.diagramSchurPoly d ℂ (effectiveDiagram ν hν)) * W 1 := by
    have h1 : localCoweightDiag ϖ ν =
        (1 : upperUnipotent d (v.adicCompletion F)).1 * localCoweightDiag ϖ ν *
          (1 : localHyperspecialSubgroup F d v).1 := by simp
    rw [h1, (whittaker_dominant_iwasawa_formula hϖ hψ hW 1
        ((isDominantCoweight_def ν).mp hν) 1).1, map_one, Units.val_one, one_mul,
      algBorelHalfModulus_def, weylTwoRhoExponent_eq_dcs, coe_localHalfNormUnit_zpow,
      Int.cast_neg, laurentSchur_eq_eval_effectiveDiagram α hν hν0]
  have hw1 := hw_eval hW₁ hpad hpad0
  rw [hD_pad] at hw1
  have hw2 : star (W₂ (localCoweightDiag ϖ x.1)) =
      ((q ^ (-(weylTwoRhoExponent x.1 : ℝ) / 2) : ℝ) : ℂ) *
        MvPolynomial.eval (fun j ↦ star (α₂ j : ℂ)) (TauCeti.diagramSchurPoly m ℂ D) *
        star (W₂ 1) := by
    rw [hw_eval hW₂ x.2.1 x.2.2, star_mul', star_mul', RCLike.star_def, Complex.conj_ofReal,
      star_eval_diagramSchurPoly]
    rfl
  have hjac_c : ((q ^ (weylTwoRhoExponent x.1 : ℝ) : ℝ) : ℂ) *
      ((q ^ (-(weylTwoRhoExponent (padZeroCoweight hm x.1) : ℝ) / 2) : ℝ) : ℂ) *
      ((q ^ (-(weylTwoRhoExponent x.1 : ℝ) / 2) : ℝ) : ℂ) *
      ((q ^ (((n - m : ℕ) : ℝ) * (D.card : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    rw [← Real.rpow_add hq, ← Real.rpow_add hq, ← Real.rpow_add hq]
    have hshift : (weylTwoRhoExponent (padZeroCoweight hm x.1) : ℝ) -
        (weylTwoRhoExponent x.1 : ℝ) = ((n - m : ℕ) : ℝ) * (D.card : ℝ) := by
      have hz := weylTwoRhoExponent_padZeroCoweight_sub hm x.1
      rw [← hcard_z] at hz
      exact_mod_cast hz
    have hzero : (weylTwoRhoExponent x.1 : ℝ) +
        -(weylTwoRhoExponent (padZeroCoweight hm x.1) : ℝ) / 2 +
        -(weylTwoRhoExponent x.1 : ℝ) / 2 +
        ((n - m : ℕ) : ℝ) * (D.card : ℝ) / 2 = 0 := by linarith
    rw [hzero, Real.rpow_zero]
  change ((q ^ (weylTwoRhoExponent x.1 : ℝ) : ℝ) : ℂ) * _ =
    (W₁ 1 * star (W₂ 1)) * cauchySchurTerm (fun i ↦ (α₁ i : ℂ)) (fun j ↦ star (α₂ j : ℂ))
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) D
  rw [hw1, hw2, norm_det_localCoweightDiag hϖ x.1, ← hcard_z,
    det_norm_cpow_split v n m D.card s, cauchySchurTerm_def]
  linear_combination (W₁ 1 * star (W₂ 1)) *
    (MvPolynomial.eval (fun i ↦ (α₁ i : ℂ)) (TauCeti.diagramSchurPoly n ℂ D) *
      MvPolynomial.eval (fun j ↦ star (α₂ j : ℂ)) (TauCeti.diagramSchurPoly m ℂ D) *
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ D.card) * hjac_c

private lemma summable_and_tsum_of_rect_cauchy {m n : ℕ} (hm : m ≤ n)
    {α₁ : Fin n → ℂˣ} {α₂ : Fin m → ℂˣ} {s : ℂ}
    (hconv : ∀ (i : Fin n) (j : Fin m),
      ‖(α₁ i : ℂ)‖ * ‖(α₂ j : ℂ)‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re)
    (c₀ : ℂ) (g_term : (Fin m → ℤ) → ℂ)
    (hg_on : ∀ x : {μ : Fin m → ℤ // IsDominantCoweight μ ∧ IsEffectiveCoweight μ},
      g_term x.1 = c₀ * cauchySchurTerm (fun i ↦ (α₁ i : ℂ)) (fun j ↦ star (α₂ j : ℂ))
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (dominantEffectiveRectEquiv hm x).1)
    (hg_off : ∀ μ : Fin m → ℤ, ¬ (IsDominantCoweight μ ∧ IsEffectiveCoweight μ) → g_term μ = 0) :
    Summable g_term ∧
    (∑' μ : Fin m → ℤ, g_term μ) =
      c₀ * localEulerFactor (Ideal.absNorm v.asIdeal : ℝ)
        (fun i ↦ (α₁ i : ℂ)) (fun j ↦ (α₂ j : ℂ)) s := by
  have hP := (norm_mul_lt_rpow_iff_isInCauchyPolydisc v α₁ α₂ s).mp hconv
  let S_dom : Set (Fin m → ℤ) := {μ | IsDominantCoweight μ ∧ IsEffectiveCoweight μ}
  let e_dom : S_dom ≃ {D : YoungDiagram // D.colLen 0 ≤ min n m} := dominantEffectiveRectEquiv hm
  have hg_ind : S_dom.indicator g_term = g_term := funext fun μ ↦ by
    by_cases hμ : μ ∈ S_dom
    · exact Set.indicator_of_mem hμ g_term
    · rw [Set.indicator_of_notMem hμ, hg_off μ hμ]
  have hsum_sub : Summable (fun x : S_dom ↦ g_term x.1) :=
    (e_dom.summable_iff.mpr ((summable_cauchySchurTerm hP).mul_left c₀)).congr
      fun x ↦ (hg_on x).symm
  have hsum_all : Summable g_term := by
    rw [← hg_ind]
    exact (summable_subtype_iff_indicator (s := S_dom) (f := g_term)).mp hsum_sub
  refine ⟨hsum_all, ?_⟩
  rw [← hg_ind, ← tsum_subtype S_dom g_term, tsum_congr (fun x : S_dom ↦ hg_on x),
    e_dom.tsum_eq (fun D ↦ c₀ * cauchySchurTerm (fun i ↦ (α₁ i : ℂ)) (fun j ↦ star (α₂ j : ℂ))
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) D.1), tsum_mul_left]
  simp only [cauchySchurTerm_def]
  rw [tsum_cauchySchur_eq_inv_prod hP, localEulerFactor_apply, Complex.ofReal_natCast]

/-- Unramified spherical Schwartz indicator `Φ_v^0(x) = 1_{𝒪_v^n}(x)` on `Fin n → F_v`. -/
@[expose]
def mirabolicSchwartzIndicator {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (x : Fin n → v.adicCompletion F) : ℂ :=
  @ite _ (∀ j : Fin n, x j ∈ v.adicCompletionIntegers F) (Classical.propDecidable _) 1 0

/-- Bottom row vector `e_n^T g` (`Fin n → R`) of `g : GL (Fin n) R` for `1 ≤ n`. -/
@[expose]
def bottomRowVec {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (g : GL (Fin n) R) :
    Fin n → R :=
  fun j ↦ g.val ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ j

lemma mirabolicSchwartzIndicator_iwasawa_eq_ite {n : ℕ} (hn : 1 ≤ n)
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (u : upperUnipotent n (v.adicCompletion F)) (lam : Fin n → ℤ)
    (k : localHyperspecialSubgroup F n v) :
    mirabolicSchwartzIndicator v (bottomRowVec hn (u.1 * localCoweightDiag ϖ lam * k.1)) =
      if 0 ≤ lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then 1 else 0 := by
  let idx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hrow (j : Fin n) : bottomRowVec hn (u.1 * localCoweightDiag ϖ lam * k.1) j =
      (ϖ : v.adicCompletion F) ^ (lam idx) * k.1.val idx j := by
    change ((u.1 * localCoweightDiag ϖ lam) * k.1).val idx j = _
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single idx]
    · rw [Units.val_mul, coe_localCoweightDiag, Matrix.mul_diagonal, u.2.1 idx, one_mul]
    · intro m _ hmi
      have hlt : m < idx := by
        change m.1 < n - 1
        have hm_lt := m.isLt
        have hne : m.1 ≠ n - 1 := fun h ↦ hmi (Fin.ext h)
        omega
      rw [Units.val_mul, coe_localCoweightDiag, Matrix.mul_diagonal, u.2.2 idx m hlt, zero_mul,
        zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ idx))
  obtain ⟨hk1, hk2⟩ := mem_localHyperspecialSubgroup_iff_entries.mp k.2
  have hmem_iff : (∀ j : Fin n,
      bottomRowVec hn (u.1 * localCoweightDiag ϖ lam * k.1) j ∈ v.adicCompletionIntegers F) ↔
      0 ≤ lam idx := by
    simp_rw [hrow]
    constructor
    · intro hall
      have hsum : (∑ j : Fin n,
          ((ϖ : v.adicCompletion F) ^ (lam idx) * k.1.val idx j) * (k.1⁻¹).val j idx) ∈
          v.adicCompletionIntegers F :=
        sum_mem fun j _ ↦ mul_mem (hall j) (hk2 j idx)
      have hsimp : (∑ j : Fin n,
          ((ϖ : v.adicCompletion F) ^ (lam idx) * k.1.val idx j) * (k.1⁻¹).val j idx) =
          (ϖ : v.adicCompletion F) ^ (lam idx) := by
        have hassoc (j : Fin n) :
            ((ϖ : v.adicCompletion F) ^ (lam idx) * k.1.val idx j) * (k.1⁻¹).val j idx =
              (ϖ : v.adicCompletion F) ^ (lam idx) * (k.1.val idx j * (k.1⁻¹).val j idx) :=
          mul_assoc _ _ _
        simp_rw [hassoc, ← Finset.mul_sum, ← Matrix.mul_apply, Units.mul_inv,
          Matrix.one_apply_eq, mul_one]
      exact (uniformizer_zpow_mem_integers_iff hϖ (lam idx)).mp (hsimp ▸ hsum)
    · exact fun hnn j ↦
        mul_mem ((uniformizer_zpow_mem_integers_iff hϖ (lam idx)).mpr hnn) (hk1 idx j)
  dsimp only [mirabolicSchwartzIndicator]
  by_cases h0 : 0 ≤ lam idx
  · rw [ite_eq_left (hmem_iff.mpr h0), ite_eq_left h0]
  · rw [ite_eq_right (mt hmem_iff.mp h0), ite_eq_right h0]

/-- **Bottom-Row Mirabolic Schwartz Indicator Iwasawa Criterion (`1 ≤ n`)**:
`1_{𝒪_v^n}(e_n^T (u * diag(ϖ^lam) * k)) = 1 ↔ 0 ≤ lam ⟨n - 1, _⟩`. -/
theorem mirabolicSchwartzIndicator_iwasawa_eq_one_iff {n : ℕ} (hn : 1 ≤ n)
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (u : upperUnipotent n (v.adicCompletion F)) (lam : Fin n → ℤ)
    (k : localHyperspecialSubgroup F n v) :
    mirabolicSchwartzIndicator v (bottomRowVec hn (u.1 * localCoweightDiag ϖ lam * k.1)) = 1 ↔
      0 ≤ lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  rw [mirabolicSchwartzIndicator_iwasawa_eq_ite hn hϖ u lam k]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ False.elim (zero_ne_one h01), fun hc ↦ False.elim (h hc)⟩

/-- `Fin.last` specialization of `mirabolicSchwartzIndicator_iwasawa_eq_one_iff` on `Fin (d + 1)`.
-/
theorem mirabolicSchwartzIndicator_last_iwasawa_eq_one_iff {d : ℕ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (u : upperUnipotent (d + 1) (v.adicCompletion F)) (lam : Fin (d + 1) → ℤ)
    (k : localHyperspecialSubgroup F (d + 1) v) :
    mirabolicSchwartzIndicator v
        (bottomRowVec (Nat.succ_pos d) (u.1 * localCoweightDiag ϖ lam * k.1)) = 1 ↔
      0 ≤ lam (Fin.last d) :=
  mirabolicSchwartzIndicator_iwasawa_eq_one_iff (Nat.succ_pos d) hϖ u lam k

private lemma mirabolicSchwartzIndicator_localCoweightDiag {n : ℕ} (hn : 1 ≤ n)
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (lam : Fin n → ℤ) :
    mirabolicSchwartzIndicator v (bottomRowVec hn (localCoweightDiag ϖ lam)) =
      if 0 ≤ lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then 1 else 0 := by
  have h1 : localCoweightDiag ϖ lam =
      (1 : upperUnipotent n (v.adicCompletion F)).1 * localCoweightDiag ϖ lam *
        (1 : localHyperspecialSubgroup F n v).1 := by simp
  rw [h1, mirabolicSchwartzIndicator_iwasawa_eq_ite hn hϖ 1 lam 1]

/-- Unramified equal-rank (`m = n`, `1 ≤ n`) local Rankin–Selberg integrand on `GL_n(F_v)`. -/
@[expose]
def equalRankLocalIntegrand {n : ℕ} (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 F))
    (W₁ W₂ : GL (Fin n) (v.adicCompletion F) → ℂ) (s : ℂ)
    (g : GL (Fin n) (v.adicCompletion F)) : ℂ :=
  W₁ g * star (W₂ g) * mirabolicSchwartzIndicator v (bottomRowVec hn g) * ((‖g.val.det‖ : ℂ) ^ s)

@[simp, grind =]
theorem equalRankLocalIntegrand_apply {n : ℕ} (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 F))
    (W₁ W₂ : GL (Fin n) (v.adicCompletion F) → ℂ) (s : ℂ)
    (g : GL (Fin n) (v.adicCompletion F)) :
    equalRankLocalIntegrand hn v W₁ W₂ s g =
      W₁ g * star (W₂ g) * mirabolicSchwartzIndicator v (bottomRowVec hn g) *
        ((‖g.val.det‖ : ℂ) ^ s) := rfl

/-- **Equal-Rank (`m = n`, `1 ≤ n`) Unramified Local Rankin–Selberg Iwasawa Coweight Sum-Integral**:
converges absolutely to `W₁ 1 * star (W₂ 1) * localEulerFactor N(v) α₁ α₂ s`. -/
theorem equal_rank_iwasawa_tsum_eq_localEulerFactor {n : ℕ} (hn : 1 ≤ n)
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    {α₁ α₂ : Fin n → ℂˣ} {W₁ W₂ : GL (Fin n) (v.adicCompletion F) → ℂ}
    (hW₁ : IsWhittakerHeckeEigen hϖ ψ α₁ W₁) (hW₂ : IsWhittakerHeckeEigen hϖ ψ α₂ W₂) {s : ℂ}
    (hconv : ∀ (i j : Fin n), ‖(α₁ i : ℂ)‖ * ‖(α₂ j : ℂ)‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re) :
    Summable (fun lam : Fin n → ℤ ↦
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent lam : ℝ) : ℝ) : ℂ) *
        equalRankLocalIntegrand hn v W₁ W₂ s (localCoweightDiag ϖ lam)) ∧
    (∑' lam : Fin n → ℤ,
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent lam : ℝ) : ℝ) : ℂ) *
        equalRankLocalIntegrand hn v W₁ W₂ s (localCoweightDiag ϖ lam)) =
      W₁ 1 * star (W₂ 1) * localEulerFactor (Ideal.absNorm v.asIdeal : ℝ)
        (fun i ↦ (α₁ i : ℂ)) (fun j ↦ (α₂ j : ℂ)) s := by
  refine summable_and_tsum_of_rect_cauchy (le_rfl : n ≤ n) hconv (W₁ 1 * star (W₂ 1)) _
    (fun x ↦ ?_) (fun lam hnot ↦ ?_)
  · have hpad_id : padZeroCoweight (le_rfl : n ≤ n) x.1 = x.1 := funext fun i ↦ dite_eq_left i.isLt
    have hshift0 : s - ((n - n : ℕ) : ℂ) / 2 = s := by simp
    have hdom_eq := dominant_effective_weighted_term_eq (le_rfl : n ≤ n) hϖ hψ hW₁ hW₂ s x
    have hlast0 := (isEffectiveCoweight_def x.1).mp x.2.2 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [hpad_id, hshift0] at hdom_eq
    rw [equalRankLocalIntegrand_apply, mirabolicSchwartzIndicator_localCoweightDiag hn hϖ x.1,
      ite_eq_left hlast0, mul_one, hdom_eq]
  · rw [equalRankLocalIntegrand_apply]
    by_cases hanti : Antitone lam
    · have hneg : ¬ 0 ≤ lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
        fun h0 ↦ hnot ⟨(isDominantCoweight_def lam).mpr hanti,
          (isEffectiveCoweight_def lam).mpr
            (fun i ↦ h0.trans (hanti (show i.1 ≤ n - 1 by omega)))⟩
      rw [mirabolicSchwartzIndicator_localCoweightDiag hn hϖ lam, ite_eq_right hneg,
        mul_zero, zero_mul, mul_zero]
    · rw [whittaker_non_dominant_vanishing hϖ hψ hW₁.1 hanti, zero_mul, zero_mul, zero_mul,
        mul_zero]

/-- **Equal-Rank (`m = n`, `1 ≤ n`) Unramified Local Rankin–Selberg Quotient Bochner Integral**:
evaluates to `W₁ 1 * star (W₂ 1) * localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) α₁ α₂ s` whenever
`max_i ‖α₁ i‖ * max_j ‖α₂ j‖ < N(v)^{s.re}`. -/
theorem equal_rank_iwasawa_quotient_integral_eq_localEulerFactor {n : ℕ} (hn : 1 ≤ n)
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    [MeasurableSpace (RightCosetQuotient (upperUnipotent n (v.adicCompletion F)))]
    (μ : Measure (RightCosetQuotient (upperUnipotent n (v.adicCompletion F))))
    (hcell_meas : ∀ lam : Fin n → ℤ, MeasurableSet (iwasawaQuotientCell hϖ lam))
    (hcell_vol : ∀ lam : Fin n → ℤ,
      μ (iwasawaQuotientCell hϖ lam) =
        ENNReal.ofReal ((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent lam : ℝ)))
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    (hψ_unit : ∀ a : Multiplicative (v.adicCompletion F), ‖(ψ a : ℂ)‖ = 1)
    {α₁ α₂ : Fin n → ℂˣ} {W₁ W₂ : GL (Fin n) (v.adicCompletion F) → ℂ}
    (hW₁ : IsWhittakerHeckeEigen hϖ ψ α₁ W₁) (hW₂ : IsWhittakerHeckeEigen hϖ ψ α₂ W₂) {s : ℂ}
    (hconv : (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖(α₁ i : ℂ)‖)) *
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ ‖(α₂ j : ℂ)‖)) <
        (Ideal.absNorm v.asIdeal : ℝ) ^ s.re) :
    IsLeftSubgroupInvariant (upperUnipotent n (v.adicCompletion F))
      (equalRankLocalIntegrand hn v W₁ W₂ s) ∧
    Integrable (leftCosetEval (upperUnipotent n (v.adicCompletion F))
      (equalRankLocalIntegrand hn v W₁ W₂ s)) μ ∧
    (∫ z : RightCosetQuotient (upperUnipotent n (v.adicCompletion F)),
        leftCosetEval (upperUnipotent n (v.adicCompletion F))
          (equalRankLocalIntegrand hn v W₁ W₂ s) z ∂μ) =
      W₁ 1 * star (W₂ 1) * localEulerFactor (Ideal.absNorm v.asIdeal : ℝ)
        (fun i ↦ (α₁ i : ℂ)) (fun j ↦ (α₂ j : ℂ)) s := by
  obtain ⟨hsum_eq, htsum_eq⟩ := equal_rank_iwasawa_tsum_eq_localEulerFactor hn hϖ hψ hW₁ hW₂
    ((sup_norm_mul_lt_rpow_iff v hn hn α₁ α₂ s).mp hconv)
  have hG_torus (g : GL (Fin n) (v.adicCompletion F)) :
      equalRankLocalIntegrand hn v W₁ W₂ s g =
        equalRankLocalIntegrand hn v W₁ W₂ s
          (localCoweightDiag ϖ (quotientIwasawaCoweight hϖ
            (Quotient.mk (QuotientGroup.rightRel (upperUnipotent n (v.adicCompletion F))) g))) := by
    obtain ⟨u, lam, k, rfl⟩ := exists_local_iwasawa_decomposition hϖ g
    rw [quotientIwasawaCoweight_mk_iwasawa hϖ u lam k, equalRankLocalIntegrand_apply,
      equalRankLocalIntegrand_apply,
      whittaker_pair_iwasawa_cancel hψ_unit hW₁.1 hW₂.1 u u rfl
        (localCoweightDiag ϖ lam) (localCoweightDiag ϖ lam) k k,
      mirabolicSchwartzIndicator_iwasawa_eq_ite hn hϖ u lam k,
      mirabolicSchwartzIndicator_localCoweightDiag hn hϖ lam,
      norm_det_iwasawa hϖ u lam k, norm_det_localCoweightDiag hϖ lam]
  obtain ⟨hinv, hint_q, hint_val⟩ :=
    quotient_integral_eq_weighted_tsum hϖ μ hcell_meas hcell_vol hG_torus hsum_eq
  exact ⟨hinv, hint_q, hint_val.trans htsum_eq⟩

lemma antitone_padZeroCoweight_iff_of_lt {m n : ℕ} (hm : m < n) (μ : Fin m → ℤ) :
    Antitone (padZeroCoweight hm.le μ) ↔ IsDominantCoweight μ ∧ IsEffectiveCoweight μ := by
  rw [isDominantCoweight_def, isEffectiveCoweight_def]
  constructor
  · intro hpad
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hle := hpad (show (⟨i.1, i.isLt.trans hm⟩ : Fin n) ≤ ⟨j.1, j.isLt.trans hm⟩ from hij)
      simpa [padZeroCoweight_apply, i.isLt, j.isLt] using hle
    · have hle := hpad (show (⟨i.1, i.isLt.trans hm⟩ : Fin n) ≤ ⟨m, hm⟩ from i.isLt.le)
      simpa [padZeroCoweight_apply, i.isLt] using hle
  · rintro ⟨hμ, h0⟩
    exact (isDominantCoweight_def _).mp (isDominant_padZeroCoweight_of_effective hm.le
      ((isDominantCoweight_def _).mpr hμ) ((isEffectiveCoweight_def _).mpr h0)).1

/-- Unramified strict-rank (`m < n`) local Rankin–Selberg integrand on `GL_m(F_v)`. -/
@[expose]
def strictRankLocalIntegrand {m n : ℕ} (hm : m < n)
    (W₁ : GL (Fin n) (v.adicCompletion F) → ℂ) (W₂ : GL (Fin m) (v.adicCompletion F) → ℂ)
    (s : ℂ) (h : GL (Fin m) (v.adicCompletion F)) : ℂ :=
  W₁ (leviBlockGL hm.le h) * star (W₂ h) * ((‖h.val.det‖ : ℂ) ^ (s - ((n - m : ℕ) : ℂ) / 2))

@[simp, grind =]
theorem strictRankLocalIntegrand_apply {m n : ℕ} (hm : m < n)
    (W₁ : GL (Fin n) (v.adicCompletion F) → ℂ) (W₂ : GL (Fin m) (v.adicCompletion F) → ℂ)
    (s : ℂ) (h : GL (Fin m) (v.adicCompletion F)) :
    strictRankLocalIntegrand hm W₁ W₂ s h =
      W₁ (leviBlockGL hm.le h) * star (W₂ h) *
        ((‖h.val.det‖ : ℂ) ^ (s - ((n - m : ℕ) : ℂ) / 2)) := rfl

/-- **Strict-Rank (`m < n`) Unramified Local Rankin–Selberg Iwasawa Coweight Sum-Integral**:
converges absolutely to `W₁ 1 * star (W₂ 1) * localEulerFactor N(v) α₁ α₂ s`. -/
theorem strict_rank_iwasawa_tsum_eq_localEulerFactor {m n : ℕ} (hm : m < n)
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    {α₁ : Fin n → ℂˣ} {α₂ : Fin m → ℂˣ}
    {W₁ : GL (Fin n) (v.adicCompletion F) → ℂ} {W₂ : GL (Fin m) (v.adicCompletion F) → ℂ}
    (hW₁ : IsWhittakerHeckeEigen hϖ ψ α₁ W₁) (hW₂ : IsWhittakerHeckeEigen hϖ ψ α₂ W₂) {s : ℂ}
    (hconv : ∀ (i : Fin n) (j : Fin m),
      ‖(α₁ i : ℂ)‖ * ‖(α₂ j : ℂ)‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re) :
    Summable (fun μ : Fin m → ℤ ↦
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent μ : ℝ) : ℝ) : ℂ) *
        strictRankLocalIntegrand hm W₁ W₂ s (localCoweightDiag ϖ μ)) ∧
    (∑' μ : Fin m → ℤ,
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent μ : ℝ) : ℝ) : ℂ) *
        strictRankLocalIntegrand hm W₁ W₂ s (localCoweightDiag ϖ μ)) =
      W₁ 1 * star (W₂ 1) * localEulerFactor (Ideal.absNorm v.asIdeal : ℝ)
        (fun i ↦ (α₁ i : ℂ)) (fun j ↦ (α₂ j : ℂ)) s := by
  refine summable_and_tsum_of_rect_cauchy hm.le hconv (W₁ 1 * star (W₂ 1)) _
    (fun x ↦ ?_) (fun μ hnot ↦ ?_)
  · rw [strictRankLocalIntegrand_apply, leviBlockGL_localCoweightDiag]
    exact dominant_effective_weighted_term_eq hm.le hϖ hψ hW₁ hW₂ s x
  · rw [strictRankLocalIntegrand_apply, leviBlockGL_localCoweightDiag,
      whittaker_non_dominant_vanishing hϖ hψ hW₁.1
        (mt (antitone_padZeroCoweight_iff_of_lt hm μ).mp hnot),
      zero_mul, zero_mul, mul_zero]

/-- **Strict-Rank (`1 ≤ m < n`) Unramified Local Rankin–Selberg Quotient Bochner Integral**:
evaluates to `W₁ 1 * star (W₂ 1) * localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) α₁ α₂ s` whenever
`max_i ‖α₁ i‖ * max_j ‖α₂ j‖ < N(v)^{s.re}`. -/
theorem strict_rank_iwasawa_quotient_integral_eq_localEulerFactor {m n : ℕ}
    (hm1 : 1 ≤ m) (hm : m < n) (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    [MeasurableSpace (RightCosetQuotient (upperUnipotent m (v.adicCompletion F)))]
    (μ : Measure (RightCosetQuotient (upperUnipotent m (v.adicCompletion F))))
    (hcell_meas : ∀ ν : Fin m → ℤ, MeasurableSet (iwasawaQuotientCell hϖ ν))
    (hcell_vol : ∀ ν : Fin m → ℤ,
      μ (iwasawaQuotientCell hϖ ν) =
        ENNReal.ofReal ((Ideal.absNorm v.asIdeal : ℝ) ^ (weylTwoRhoExponent ν : ℝ)))
    (hψ : IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F) ψ)
    (hψ_unit : ∀ a : Multiplicative (v.adicCompletion F), ‖(ψ a : ℂ)‖ = 1)
    {α₁ : Fin n → ℂˣ} {α₂ : Fin m → ℂˣ}
    {W₁ : GL (Fin n) (v.adicCompletion F) → ℂ} {W₂ : GL (Fin m) (v.adicCompletion F) → ℂ}
    (hW₁ : IsWhittakerHeckeEigen hϖ ψ α₁ W₁) (hW₂ : IsWhittakerHeckeEigen hϖ ψ α₂ W₂) {s : ℂ}
    (hconv : (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_of_lt hm⟩, Finset.mem_univ _⟩
          (fun i : Fin n ↦ ‖(α₁ i : ℂ)‖)) *
        (Finset.univ.sup' ⟨⟨0, hm1⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ ‖(α₂ j : ℂ)‖)) <
        (Ideal.absNorm v.asIdeal : ℝ) ^ s.re) :
    IsLeftSubgroupInvariant (upperUnipotent m (v.adicCompletion F))
      (strictRankLocalIntegrand hm W₁ W₂ s) ∧
    Integrable (leftCosetEval (upperUnipotent m (v.adicCompletion F))
      (strictRankLocalIntegrand hm W₁ W₂ s)) μ ∧
    (∫ z : RightCosetQuotient (upperUnipotent m (v.adicCompletion F)),
        leftCosetEval (upperUnipotent m (v.adicCompletion F))
          (strictRankLocalIntegrand hm W₁ W₂ s) z ∂μ) =
      W₁ 1 * star (W₂ 1) * localEulerFactor (Ideal.absNorm v.asIdeal : ℝ)
        (fun i ↦ (α₁ i : ℂ)) (fun j ↦ (α₂ j : ℂ)) s := by
  obtain ⟨hsum_st, htsum_st⟩ := strict_rank_iwasawa_tsum_eq_localEulerFactor hm hϖ hψ hW₁ hW₂
    ((sup_norm_mul_lt_rpow_iff v (hm1.trans hm.le) hm1 α₁ α₂ s).mp hconv)
  have hG_torus (h : GL (Fin m) (v.adicCompletion F)) :
      strictRankLocalIntegrand hm W₁ W₂ s h =
        strictRankLocalIntegrand hm W₁ W₂ s
          (localCoweightDiag ϖ (quotientIwasawaCoweight hϖ
            (Quotient.mk (QuotientGroup.rightRel (upperUnipotent m (v.adicCompletion F))) h))) := by
    obtain ⟨u, ν, k, rfl⟩ := exists_local_iwasawa_decomposition hϖ h
    let u_n : upperUnipotent n (v.adicCompletion F) :=
      ⟨leviBlockGL hm.le u.1, leviBlockGL_mem_upperUnipotent hm.le u⟩
    have hfac : leviBlockGL hm.le (u.1 * localCoweightDiag ϖ ν * k.1) =
        u_n.1 * leviBlockGL hm.le (localCoweightDiag ϖ ν) * leviBlockGL hm.le k.1 := by
      rw [map_mul, map_mul]
    have hchar : whittakerChar ψ u_n = whittakerChar ψ u := by
      rw [whittakerChar_apply, whittakerChar_apply, superdiagSum_leviBlockGL hm.le u]
    rw [quotientIwasawaCoweight_mk_iwasawa hϖ u ν k, strictRankLocalIntegrand_apply,
      strictRankLocalIntegrand_apply, hfac,
      whittaker_pair_iwasawa_cancel hψ_unit hW₁.1 hW₂.1 u_n u hchar
        (leviBlockGL hm.le (localCoweightDiag ϖ ν)) (localCoweightDiag ϖ ν)
        ⟨leviBlockGL hm.le k.1, leviBlockGL_mem_localHyperspecialSubgroup hm.le v k.2⟩ k,
      norm_det_iwasawa hϖ u ν k, norm_det_localCoweightDiag hϖ ν]
  obtain ⟨hinv, hint_q, hint_val⟩ :=
    quotient_integral_eq_weighted_tsum hϖ μ hcell_meas hcell_vol hG_torus hsum_st
  exact ⟨hinv, hint_q, hint_val.trans htsum_st⟩

end ShintaniAndRankinSelberg

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SphericalShintani

end PaperLib
