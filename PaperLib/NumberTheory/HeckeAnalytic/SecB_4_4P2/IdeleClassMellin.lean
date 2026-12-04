module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.Support
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Test Functions and Spectral Mellin Functionals on the Idele Class Group

This module develops compactly supported smooth (finite-place locally constant) test functions on
the idele class group $C_F = \mathbb{A}_F^\times / F^\times$ of a number field $F$, their
pullbacks to local Schwartz--Bruhat spaces $C_c^\infty(F_v^\times)$ at every finite place $v$, and
the normalized spectral Mellin functional
$$M(\varphi, c) = \int_{-\infty}^{\infty} \left( \frac{1}{\mu_1(C_F^1)}
  \int_{C_F^1} \varphi(u s_w(e^x)) c(u s_w(e^x)) \, d\mu_1(u) \right) e^{-x/2} \, dx$$
attached to a Haar measure $\mu_1$ on the compact norm-one idele class group $C_F^1$, an infinite
place $w$, and a Hecke character $c$ of $F$.

## Main declarations

* `TauCeti.GlobalNumberFields.coe_ideleClassNorm_ofAdicCompletion`: compatibility between the
  global idele class norm and the local normalized absolute value at every finite place.
* `TauCeti.GlobalNumberFields.IsIdeleClassTestFun`: continuous compactly supported functions on
  $C_F$ invariant under an open compact congruence subgroup of the finite ideles, with closure
  under linear combinations, multiplication, conjugation, radial pullbacks, and Hecke character
  twists.
* `TauCeti.GlobalNumberFields.IsIdeleClassTestFun.comp_ofAdicCompletion_mem_localSchwartz` and
  `TauCeti.GlobalNumberFields.IsIdeleClassTestFun.eventually_comp_ofAdicCompletion_eq_indicator`:
  every test function pulls back to $C_c^\infty(F_v^\times)$ at every finite place $v$ and agrees
  with $\varphi(1) \cdot \mathbf{1}_{\mathcal{O}_v^\times}$ for almost all $v$.
* `TauCeti.GlobalNumberFields.radialTentTestFun`: a concrete nonzero radial test function with
  value $1$ at $1$.
* `TauCeti.GlobalNumberFields.posRealExp`, `TauCeti.GlobalNumberFields.normOneAvg`,
  `TauCeti.GlobalNumberFields.ideleClassMellin`: the exponential map
  $\mathbb{R} \to \mathbb{R}_{>0}$, norm-one fiber average, and spectral Mellin functional,
  together with Haar-measure independence, section independence, norm-power shift identity,
  orthogonality vanishing, and explicit positivity on `radialTentTestFun` at the trivial character.

## Source correspondence

Reusable global idele-class test-function and Mellin-functional infrastructure supporting the
spectral side of explicit formulas over number fields.
-/

@[expose] public section

open Filter IsDedekindDomain MeasureTheory Measure NumberField Set Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise

namespace TauCeti.GlobalNumberFields

section LocalGlobalNorm

variable {F : Type*} [Field F] [NumberField F]

/-- The global idele class norm of an idele class concentrated at a finite place $v$ equals the
local normalized absolute value $|u|_v$. -/
theorem coe_ideleClassNorm_ofAdicCompletion (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) :
    ((ideleClassNorm (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) : ℝ≥0) : ℝ) =
      (TauCeti.normalizedAbsoluteValue (v.adicCompletion F) (u : v.adicCompletion F) : ℝ) := by
  rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
    coe_ideleNorm_ofAdicCompletion,
    NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v u.ne_zero,
    TauCeti.normalizedAbsoluteValue_coe]
  have hq : (Nat.card 𝓀[v.adicCompletion F] : ℝ) = (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast v.natCard_residueField_adicCompletion_eq_absNorm (K := F)
  have hval : (TauCeti.normalizedValuation (v.adicCompletion F) u : WithZero (Multiplicative ℤ)) =
      (Valued.v (u : v.adicCompletion F))⁻¹ := by
    rw [← TauCeti.normalizedValuationWithZero_coe,
      v.normalizedValuationWithZero_adicCompletion (K := F)]
  have hlog : -(TauCeti.normalizedValuation (v.adicCompletion F) u).toAdd =
      WithZero.log (Valued.v (u : v.adicCompletion F)) := by
    have hlog_inv := congrArg WithZero.log hval
    rw [← ofAdd_toAdd (TauCeti.normalizedValuation (v.adicCompletion F) u),
      ← WithZero.exp_eq_coe_ofAdd, WithZero.log_exp, WithZero.log_inv] at hlog_inv
    linarith
  rw [NNRat.cast_zpow, NNRat.cast_natCast, hq, hlog]

end LocalGlobalNorm

/-! ### Smooth Compactly Supported Test Functions on the Idele Class Group -/

section IdeleClassTestFun

variable (F : Type*) [Field F] [NumberField F]

/-- A smooth compactly supported test function on $C_F = \mathbb{A}_F^\times / F^\times$:
continuous, compactly supported, and invariant under right translation by an open compact
congruence subgroup $\prod_{v \in S} U(F_v, m(v)) \times \prod_{v \notin S} U(F_v, 0)$ of the
finite ideles. -/
def IsIdeleClassTestFun (φ : IdeleClassGroup (𝓞 F) F → ℂ) : Prop :=
  Continuous φ ∧ HasCompactSupport φ ∧
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : HeightOneSpectrum (𝓞 F) → ℕ),
      ∀ (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ),
        (v ∈ S → u ∈ TauCeti.unitFiltration (v.adicCompletion F) (m v)) →
        (v ∉ S → u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0) →
          ∀ g : IdeleClassGroup (𝓞 F) F,
            φ (g * IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = φ g

/-- Definitional formula for `IsIdeleClassTestFun`. -/
theorem isIdeleClassTestFun_def (φ : IdeleClassGroup (𝓞 F) F → ℂ) :
    IsIdeleClassTestFun F φ = (Continuous φ ∧ HasCompactSupport φ ∧
      ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : HeightOneSpectrum (𝓞 F) → ℕ),
        ∀ (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ),
          (v ∈ S → u ∈ TauCeti.unitFiltration (v.adicCompletion F) (m v)) →
          (v ∉ S → u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0) →
            ∀ g : IdeleClassGroup (𝓞 F) F,
              φ (g * IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = φ g) := rfl

variable {F}

@[simp, grind =]
theorem isIdeleClassTestFun_iff {φ : IdeleClassGroup (𝓞 F) F → ℂ} :
    IsIdeleClassTestFun F φ ↔ Continuous φ ∧ HasCompactSupport φ ∧
      ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : HeightOneSpectrum (𝓞 F) → ℕ),
        ∀ (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ),
          (v ∈ S → u ∈ TauCeti.unitFiltration (v.adicCompletion F) (m v)) →
          (v ∉ S → u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0) →
            ∀ g : IdeleClassGroup (𝓞 F) F,
              φ (g * IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = φ g := Iff.rfl

/-- The zero function on $C_F$ is a test function. -/
theorem isIdeleClassTestFun_zero :
    IsIdeleClassTestFun F (0 : IdeleClassGroup (𝓞 F) F → ℂ) :=
  ⟨continuous_const, HasCompactSupport.zero, ∅, fun _ ↦ 0, fun _ _ _ _ _ ↦ rfl⟩

/-- Helper combining congruence invariance data for two test functions. -/
private lemma combine_invariance {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F))}
    {m₁ m₂ : HeightOneSpectrum (𝓞 F) → ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {u : (v.adicCompletion F)ˣ}
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (hmem : v ∈ S₁ ∪ S₂ → u ∈ TauCeti.unitFiltration (v.adicCompletion F) (max (m₁ v) (m₂ v)))
    (hnot : v ∉ S₁ ∪ S₂ → u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0) :
    ((v ∈ S₁ → u ∈ TauCeti.unitFiltration (v.adicCompletion F) (m₁ v)) ∧
     (v ∉ S₁ → u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0)) ∧
    ((v ∈ S₂ → u ∈ TauCeti.unitFiltration (v.adicCompletion F) (m₂ v)) ∧
     (v ∉ S₂ → u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0)) := by
  refine ⟨⟨fun hv₁ ↦ TauCeti.unitFiltration_antitone (le_max_left _ _)
      (hmem (Finset.mem_union_left _ hv₁)), fun hv₁ ↦ ?_⟩,
    ⟨fun hv₂ ↦ TauCeti.unitFiltration_antitone (le_max_right _ _)
      (hmem (Finset.mem_union_right _ hv₂)), fun hv₂ ↦ ?_⟩⟩
  · by_cases hv : v ∈ S₁ ∪ S₂
    · exact TauCeti.unitFiltration_antitone (Nat.zero_le _) (hmem hv)
    · exact hnot hv
  · by_cases hv : v ∈ S₁ ∪ S₂
    · exact TauCeti.unitFiltration_antitone (Nat.zero_le _) (hmem hv)
    · exact hnot hv

/-- The sum of two idele-class test functions is a test function. -/
theorem isIdeleClassTestFun_add {φ ψ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) (hψ : IsIdeleClassTestFun F ψ) :
    IsIdeleClassTestFun F (φ + ψ) := by
  classical
  rcases hφ with ⟨hφc, hφs, S₁, m₁, hφinv⟩
  rcases hψ with ⟨hψc, hψs, S₂, m₂, hψinv⟩
  refine ⟨hφc.add hψc, hφs.add hψs, S₁ ∪ S₂, fun v ↦ max (m₁ v) (m₂ v),
    fun v u hmem hnot g ↦ ?_⟩
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := combine_invariance hmem hnot
  simp only [Pi.add_apply, hφinv v u h1a h1b g, hψinv v u h2a h2b g]

/-- Scalar multiplication preserves idele-class test functions. -/
theorem isIdeleClassTestFun_smul (a : ℂ) {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) :
    IsIdeleClassTestFun F (a • φ) := by
  rcases hφ with ⟨hφc, hφs, S, m, hφinv⟩
  refine ⟨continuous_const.mul hφc, hφs.smul_left, S, m, fun v u hmem hnot g ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hφinv v u hmem hnot g]

/-- The difference of two idele-class test functions is a test function. -/
theorem isIdeleClassTestFun_sub {φ ψ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) (hψ : IsIdeleClassTestFun F ψ) :
    IsIdeleClassTestFun F (φ - ψ) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ ψ]
  exact isIdeleClassTestFun_add hφ (isIdeleClassTestFun_smul (-1) hψ)

/-- Pointwise multiplication preserves idele-class test functions. -/
theorem isIdeleClassTestFun_mul {φ ψ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) (hψ : IsIdeleClassTestFun F ψ) :
    IsIdeleClassTestFun F (φ * ψ) := by
  classical
  rcases hφ with ⟨hφc, hφs, S₁, m₁, hφinv⟩
  rcases hψ with ⟨hψc, hψs, S₂, m₂, hψinv⟩
  refine ⟨hφc.mul hψc, hφs.mul_right, S₁ ∪ S₂, fun v ↦ max (m₁ v) (m₂ v),
    fun v u hmem hnot g ↦ ?_⟩
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := combine_invariance hmem hnot
  simp only [Pi.mul_apply, hφinv v u h1a h1b g, hψinv v u h2a h2b g]

/-- Complex conjugation preserves idele-class test functions. -/
theorem isIdeleClassTestFun_conj {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) :
    IsIdeleClassTestFun F (fun g ↦ starRingEnd ℂ (φ g)) := by
  rcases hφ with ⟨hφc, hφs, S, m, hφinv⟩
  refine ⟨Complex.continuous_conj.comp hφc, hφs.comp_left (map_zero _), S, m,
    fun v u hmem hnot g ↦ ?_⟩
  dsimp only
  rw [hφinv v u hmem hnot g]

private lemma exists_norm_bounds_of_hasCompactSupport {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφs : HasCompactSupport φ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ g : IdeleClassGroup (𝓞 F) F, φ g ≠ 0 →
      R⁻¹ ≤ ((ideleClassNorm g : ℝ≥0) : ℝ) ∧ ((ideleClassNorm g : ℝ≥0) : ℝ) ≤ R := by
  have hK : IsCompact ((fun g : IdeleClassGroup (𝓞 F) F ↦
      ((ideleClassNorm g : ℝ≥0) : ℝ)) '' tsupport φ) :=
    hφs.image (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleClassNorm))
  have hKinv : IsCompact ((fun g : IdeleClassGroup (𝓞 F) F ↦
      (((ideleClassNorm g : ℝ≥0) : ℝ))⁻¹) '' tsupport φ) :=
    hφs.image ((NNReal.continuous_coe.comp
      (Units.continuous_val.comp continuous_ideleClassNorm)).inv₀
        fun g ↦ (coe_ideleClassNorm_pos g).ne')
  obtain ⟨M₁, hM₁⟩ := hK.bddAbove
  obtain ⟨M₂, hM₂⟩ := hKinv.bddAbove
  refine ⟨max 1 (max M₁ M₂), le_max_left _ _, fun g hg ↦ ?_⟩
  have hgt : g ∈ tsupport φ := subset_tsupport φ hg
  have hle₁ : ((ideleClassNorm g : ℝ≥0) : ℝ) ≤ M₁ := hM₁ ⟨g, hgt, rfl⟩
  have hle₂ : (((ideleClassNorm g : ℝ≥0) : ℝ))⁻¹ ≤ M₂ := hM₂ ⟨g, hgt, rfl⟩
  have hR_ge₁ : M₁ ≤ max 1 (max M₁ M₂) := (le_max_left M₁ M₂).trans (le_max_right 1 _)
  have hR_ge₂ : M₂ ≤ max 1 (max M₁ M₂) := (le_max_right M₁ M₂).trans (le_max_right 1 _)
  refine ⟨?_, hle₁.trans hR_ge₁⟩
  have hinv : (((ideleClassNorm g : ℝ≥0) : ℝ))⁻¹ ≤ max 1 (max M₁ M₂) := hle₂.trans hR_ge₂
  rw [← inv_inv ((ideleClassNorm g : ℝ≥0) : ℝ)]
  exact inv_anti₀ (inv_pos.mpr (coe_ideleClassNorm_pos g)) hinv

/-- Pullback of an idele-class test function to $F_v^\times$ at any finite place $v$ lies in the
local Schwartz--Bruhat space $C_c^\infty(F_v^\times)$. -/
theorem IsIdeleClassTestFun.comp_ofAdicCompletion_mem_localSchwartz
    {φ : IdeleClassGroup (𝓞 F) F → ℂ} (hφ : IsIdeleClassTestFun F φ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (fun u : (v.adicCompletion F)ˣ ↦ φ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) ∈
      TauCeti.localSchwartz (v.adicCompletion F)ˣ := by
  classical
  rcases hφ with ⟨_, hφs, S, m, hφinv⟩
  rw [TauCeti.mem_localSchwartz_iff]
  set k : ℕ := if v ∈ S then m v else 0
  have hinv_k : ∀ (w : (v.adicCompletion F)ˣ), w ∈ TauCeti.unitFiltration (v.adicCompletion F) k →
      ∀ g : IdeleClassGroup (𝓞 F) F,
        φ (g * IdeleClassGroup.ofAdicCompletion (𝓞 F) F v w) = φ g := by
    intro w hw g
    refine hφinv v w (fun hv ↦ ?_) (fun hv ↦ ?_) g
    · simpa only [k, hv, ↓reduceIte] using hw
    · simpa only [k, hv, ↓reduceIte] using hw
  have hloc : IsLocallyConstant
      (fun u : (v.adicCompletion F)ˣ ↦ φ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u₀
    have hnhds : (fun u : (v.adicCompletion F)ˣ ↦ u₀⁻¹ * u) ⁻¹'
        (TauCeti.unitFiltration (v.adicCompletion F) k : Set (v.adicCompletion F)ˣ) ∈ 𝓝 u₀ := by
      have hopen : IsOpen ((fun u : (v.adicCompletion F)ˣ ↦ u₀⁻¹ * u) ⁻¹'
          (TauCeti.unitFiltration (v.adicCompletion F) k : Set (v.adicCompletion F)ˣ)) :=
        (TauCeti.isOpen_unitFiltration k).preimage (continuous_const.mul continuous_id)
      exact hopen.mem_nhds (by simp)
    filter_upwards [hnhds] with u hu
    have hmul : u = u₀ * (u₀⁻¹ * u) := by group
    rw [hmul, map_mul, hinv_k (u₀⁻¹ * u) hu]
  refine ⟨hloc, ?_⟩
  obtain ⟨R, hR1, hR⟩ := exists_norm_bounds_of_hasCompactSupport hφs
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := v.adicCompletion F) (.ofAdd 1)
  have hq_gt1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hlogq : 0 < Real.log (v.asIdeal.absNorm : ℝ) := Real.log_pos hq_gt1
  set N : ℕ := Nat.ceil (Real.log R / Real.log (v.asIdeal.absNorm : ℝ))
  let Kset : Set (v.adicCompletion F)ˣ :=
    ⋃ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (fun w : (v.adicCompletion F)ˣ ↦ ϖ ^ n * w) ''
        (TauCeti.unitFiltration (v.adicCompletion F) 0 : Set (v.adicCompletion F)ˣ)
  have hKset : IsCompact Kset :=
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet.isCompact_biUnion fun n _ ↦
      (TauCeti.isCompact_unitFiltration 0).image (continuous_const.mul continuous_id)
  refine HasCompactSupport.of_support_subset_isCompact hKset fun u hu ↦ ?_
  have hbounds := hR (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) hu
  rw [coe_ideleClassNorm_ofAdicCompletion, TauCeti.normalizedAbsoluteValue_coe, NNRat.cast_zpow,
    NNRat.cast_natCast] at hbounds
  have hq_eq : (Nat.card 𝓀[v.adicCompletion F] : ℝ) = (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast v.natCard_residueField_adicCompletion_eq_absNorm (K := F)
  rw [hq_eq] at hbounds
  set n : ℤ := (TauCeti.normalizedValuation (v.adicCompletion F) u).toAdd
  have hqpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := lt_trans zero_lt_one hq_gt1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hlog_hi : (-(n : ℝ)) * Real.log (v.asIdeal.absNorm : ℝ) ≤ Real.log R := by
    have h := Real.log_le_log (zpow_pos hqpos (-n)) hbounds.2
    rwa [Real.log_zpow, Int.cast_neg] at h
  have hlog_lo : -Real.log R ≤ (-(n : ℝ)) * Real.log (v.asIdeal.absNorm : ℝ) := by
    have h := Real.log_le_log (inv_pos.mpr hRpos) hbounds.1
    rwa [Real.log_inv, Real.log_zpow, Int.cast_neg] at h
  have hN_ge : Real.log R / Real.log (v.asIdeal.absNorm : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hn_le : (n : ℝ) ≤ (N : ℝ) := by
    have h1 : (n : ℝ) * Real.log (v.asIdeal.absNorm : ℝ) ≤ Real.log R := by linarith
    exact ((le_div_iff₀ hlogq).mpr h1).trans hN_ge
  have hn_ge : -(N : ℝ) ≤ (n : ℝ) := by
    have h1 : -(n : ℝ) * Real.log (v.asIdeal.absNorm : ℝ) ≤ Real.log R := by linarith
    have h2 : -(n : ℝ) ≤ Real.log R / Real.log (v.asIdeal.absNorm : ℝ) :=
      (le_div_iff₀ hlogq).mpr h1
    linarith
  have hn_mem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast hn_ge, by exact_mod_cast hn_le⟩
  refine Set.mem_biUnion hn_mem ⟨ϖ ^ (-n) * u, ?_, by group⟩
  rw [SetLike.mem_coe, TauCeti.mem_unitFiltration_zero, ← TauCeti.normalizedValuation_eq_one_iff,
    map_mul, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ (-n)]
  apply Multiplicative.toAdd.injective
  simp [n]

/-- For an idele-class test function $\varphi$, at all but finitely many finite places $v$ its
pullback to $F_v^\times$ equals $\varphi(1) \cdot \mathbf{1}_{\mathcal{O}_v^\times}$. -/
theorem IsIdeleClassTestFun.eventually_comp_ofAdicCompletion_eq_indicator
    {φ : IdeleClassGroup (𝓞 F) F → ℂ} (hφ : IsIdeleClassTestFun F φ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      (fun u : (v.adicCompletion F)ˣ ↦ φ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) =
        (TauCeti.unitFiltration (v.adicCompletion F) 0 : Set (v.adicCompletion F)ˣ).indicator
          (fun _ ↦ φ 1) := by
  classical
  rcases hφ with ⟨_, hφs, S, m, hφinv⟩
  obtain ⟨R, hR1, hR⟩ := exists_norm_bounds_of_hasCompactSupport hφs
  set B : ℕ := Nat.floor R
  have hfin_B : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ B}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le B
  have hfin : ((S : Set (HeightOneSpectrum (𝓞 F))) ∪
      {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ B}).Finite :=
    S.finite_toSet.union hfin_B
  filter_upwards [hfin.eventually_cofinite_notMem] with v hv
  have hvS : v ∉ S := fun h ↦ hv (Or.inl h)
  have hvB : ¬ v.asIdeal.absNorm ≤ B := fun h ↦ hv (Or.inr h)
  have hq_gt_R : R < (v.asIdeal.absNorm : ℝ) := by
    have h1 : B < v.asIdeal.absNorm := Nat.lt_of_not_ge hvB
    have h2 : R < (B : ℝ) + 1 := Nat.lt_floor_add_one R
    have h3 : (B : ℝ) + 1 ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast h1
    linarith
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  ext u
  by_cases hu : u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0
  · rw [Set.indicator_of_mem hu]
    have hinv := hφinv v u (fun h ↦ (hvS h).elim) (fun _ ↦ hu) 1
    rwa [one_mul] at hinv
  · rw [Set.indicator_of_notMem hu]
    by_contra hne
    have hbounds := hR (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) hne
    rw [coe_ideleClassNorm_ofAdicCompletion, TauCeti.normalizedAbsoluteValue_coe,
      NNRat.cast_zpow, NNRat.cast_natCast] at hbounds
    have hq_eq : (Nat.card 𝓀[v.adicCompletion F] : ℝ) = (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast v.natCard_residueField_adicCompletion_eq_absNorm (K := F)
    rw [hq_eq] at hbounds
    set n : ℤ := (TauCeti.normalizedValuation (v.adicCompletion F) u).toAdd
    have hn0 : n ≠ 0 := by
      intro h0
      apply hu
      rw [TauCeti.mem_unitFiltration_zero, ← TauCeti.normalizedValuation_eq_one_iff]
      exact Multiplicative.toAdd.injective (by simpa [n] using h0)
    have hq_gt1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := lt_of_le_of_lt hR1 hq_gt_R
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have h1 : (1 : ℤ) ≤ -n := by omega
      have hpow : (v.asIdeal.absNorm : ℝ) ≤ (v.asIdeal.absNorm : ℝ) ^ (-n) := by
        simpa using zpow_le_zpow_right₀ hq_gt1.le h1
      linarith [hbounds.2]
    · have h1 : -n ≤ (-1 : ℤ) := by omega
      have hpow : (v.asIdeal.absNorm : ℝ) ^ (-n) ≤ ((v.asIdeal.absNorm : ℝ))⁻¹ := by
        simpa using zpow_le_zpow_right₀ hq_gt1.le h1
      have hinv_lt : ((v.asIdeal.absNorm : ℝ))⁻¹ < R⁻¹ := inv_strictAnti₀ hRpos hq_gt_R
      linarith [hbounds.1]

/-- Any continuous compactly supported radial function $\psi(\|\cdot\|)$ on $C_F$ is an
idele-class test function. -/
theorem isIdeleClassTestFun_comp_ideleClassNorm {ψ : ℝ≥0ˣ → ℂ}
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    IsIdeleClassTestFun F (fun g ↦ ψ (ideleClassNorm g)) := by
  refine ⟨hψc.comp continuous_ideleClassNorm, ?_, ∅, fun _ ↦ 0, fun v u _ hnot g ↦ ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    let e := normOneProdEquiv w
    have hK : IsCompact (e.symm '' ((Set.univ : Set (IdeleClassGroup.normOne F)) ×ˢ tsupport ψ)) :=
      (isCompact_univ.prod hψs).image e.symm.continuous
    refine HasCompactSupport.of_support_subset_isCompact hK fun g hg ↦ ?_
    refine ⟨e g, ⟨Set.mem_univ _, ?_⟩, e.symm_apply_apply g⟩
    have hnorm : (e g).2 = ideleClassNorm g := normOneProdEquiv_snd w g
    rw [hnorm]
    exact subset_tsupport ψ hg
  · have hu : u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0 := hnot (Finset.notMem_empty v)
    have h1 : ideleClassNorm (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = 1 := by
      apply Units.ext
      apply NNReal.eq
      rw [coe_ideleClassNorm_ofAdicCompletion, Units.val_one, NNReal.coe_one]
      have hv1 : TauCeti.normalizedAbsoluteValue (v.adicCompletion F) (u : v.adicCompletion F) =
          1 := (TauCeti.normalizedAbsoluteValue_eq_one_iff _).mpr
        ((TauCeti.mem_unitFiltration_zero u).mp hu)
      rw [hv1]
      norm_num
    dsimp only
    rw [map_mul, h1, mul_one]

/-- Twisting an idele-class test function by a Hecke character yields an idele-class test
function. -/
theorem IsIdeleClassTestFun.mul_heckeCharacter {φ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) (χ : HeckeCharacter F) :
    IsIdeleClassTestFun F (fun g ↦ φ g * (χ g : ℂ)) := by
  classical
  rcases hφ with ⟨hφc, hφs, S, m, hφinv⟩
  obtain ⟨𝔪, h𝔪⟩ := χ.exists_modulus_finiteComponent_eq_one
  refine ⟨hφc.mul (Units.continuous_val.comp χ.continuous), hφs.mul_right,
    S ∪ 𝔪.support, fun v ↦ max (m v) (𝔪.exponent v), fun v u hmem hnot g ↦ ?_⟩
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := combine_invariance hmem hnot
  have huχ : u ∈ TauCeti.unitFiltration (v.adicCompletion F) (𝔪.exponent v) := by
    by_cases hv𝔪 : v ∈ 𝔪.support
    · exact h2a hv𝔪
    · have hexp0 : 𝔪.exponent v = 0 :=
        not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).not.mp hv𝔪)
      rw [hexp0]
      exact h2b hv𝔪
  have hχu : χ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = 1 := by
    simpa [HeckeCharacter.finiteComponent_apply] using h𝔪 v u huχ
  dsimp only
  rw [hφinv v u h1a h1b g, map_mul, hχu, mul_one]

/-! ### Exponential Parametrization of $\mathbb{R}_{>0}$ and Concrete Radial Tent Witness -/

/-- The exponential map $\mathbb{R} \to \mathbb{R}_{>0}$ valued in $\mathbb{R}_{\ge 0}^\times$. -/
noncomputable def posRealExp (x : ℝ) : ℝ≥0ˣ :=
  Units.mk0 (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0)
    (fun h ↦ (Real.exp_pos x).ne' (congrArg NNReal.toReal h))

/-- Definitional formula for `posRealExp`. -/
theorem posRealExp_def (x : ℝ) :
    posRealExp x = Units.mk0 (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0)
      (fun h ↦ (Real.exp_pos x).ne' (congrArg NNReal.toReal h)) := rfl

@[simp, grind =]
theorem coe_posRealExp (x : ℝ) : ((posRealExp x : ℝ≥0) : ℝ) = Real.exp x := rfl

@[simp, grind =]
theorem posRealExp_zero : posRealExp 0 = 1 :=
  Units.ext (NNReal.eq (by rw [coe_posRealExp, Real.exp_zero, Units.val_one, NNReal.coe_one]))

@[simp, grind =]
theorem posRealExp_add (x y : ℝ) : posRealExp (x + y) = posRealExp x * posRealExp y :=
  Units.ext (NNReal.eq (by
    rw [coe_posRealExp, Units.val_mul, NNReal.coe_mul, coe_posRealExp, coe_posRealExp,
      Real.exp_add]))

/-- `posRealExp` is continuous from $\mathbb{R}$ to $\mathbb{R}_{\ge 0}^\times$. -/
@[continuity, fun_prop]
theorem continuous_posRealExp : Continuous posRealExp := by
  refine Units.continuous_iff.mpr ⟨Real.continuous_exp.subtype_mk _, ?_⟩
  have hinv : (fun x : ℝ ↦ ((posRealExp x)⁻¹ : ℝ≥0)) =
      fun x ↦ ⟨Real.exp (-x), (Real.exp_pos (-x)).le⟩ := by
    ext x
    change ((Real.exp x)⁻¹ : ℝ) = Real.exp (-x)
    rw [Real.exp_neg]
  change Continuous fun x : ℝ ↦ ((posRealExp x)⁻¹ : ℝ≥0)
  rw [hinv]
  exact (Real.continuous_exp.comp continuous_neg).subtype_mk _

variable (F) in
/-- A concrete nonzero radial test function on $C_F$: the tent function
$g \mapsto \max(1 - |\log \|g\||, 0)$. -/
noncomputable def radialTentTestFun (g : IdeleClassGroup (𝓞 F) F) : ℂ :=
  ((max (1 - |Real.log ((ideleClassNorm g : ℝ≥0) : ℝ)|) 0 : ℝ) : ℂ)

/-- Definitional formula for `radialTentTestFun`. -/
theorem radialTentTestFun_def (g : IdeleClassGroup (𝓞 F) F) :
    radialTentTestFun F g =
      ((max (1 - |Real.log ((ideleClassNorm g : ℝ≥0) : ℝ)|) 0 : ℝ) : ℂ) := rfl

/-- The radial tent test function takes value $1$ at the identity of $C_F$. -/
@[simp, grind =]
theorem radialTentTestFun_one : radialTentTestFun F 1 = 1 := by
  simp [radialTentTestFun_def]

/-- The radial tent test function is an idele-class test function. -/
theorem isIdeleClassTestFun_radialTentTestFun :
    IsIdeleClassTestFun F (radialTentTestFun F) := by
  let ψ : ℝ≥0ˣ → ℂ := fun t ↦ ((max (1 - |Real.log ((t : ℝ≥0) : ℝ)|) 0 : ℝ) : ℂ)
  have hψc : Continuous ψ := by
    refine Complex.continuous_ofReal.comp (Continuous.max ?_ continuous_const)
    refine continuous_const.sub (continuous_abs.comp ?_)
    exact (NNReal.continuous_coe.comp Units.continuous_val).log fun t ↦
      (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'
  have hψs : HasCompactSupport ψ := by
    let e : ℝ ≃ₜ ℝ≥0ˣ :=
      { toFun := posRealExp
        invFun := fun t ↦ Real.log ((t : ℝ≥0) : ℝ)
        left_inv := fun x ↦ by dsimp only; rw [coe_posRealExp, Real.log_exp]
        right_inv := fun t ↦ Units.ext (NNReal.eq (by
          rw [coe_posRealExp, Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)]))
        continuous_toFun := continuous_posRealExp
        continuous_invFun := (NNReal.continuous_coe.comp Units.continuous_val).log fun t ↦
          (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne' }
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.image e.continuous : IsCompact (e '' Set.Icc (-1 : ℝ) 1)) fun t ht ↦ ?_
    refine ⟨Real.log ((t : ℝ≥0) : ℝ), ?_, e.apply_symm_apply t⟩
    have hpos : 0 < 1 - |Real.log ((t : ℝ≥0) : ℝ)| := by
      by_contra hle
      push Not at hle
      exact ht (by simp [ψ, max_eq_right hle])
    exact abs_le.mp (by linarith)
  exact isIdeleClassTestFun_comp_ideleClassNorm hψc hψs

/-- At every finite place $v$ with $e < N(v)$, the pullback of `radialTentTestFun F` to
$F_v^\times$ is identically the indicator of $\mathcal{O}_v^\times$. -/
theorem radialTentTestFun_comp_ofAdicCompletion_eq_indicator_of_lt
    (v : HeightOneSpectrum (𝓞 F)) (hv : Real.exp 1 < (v.asIdeal.absNorm : ℝ)) :
    (fun u : (v.adicCompletion F)ˣ ↦
      radialTentTestFun F (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) =
      (TauCeti.unitFiltration (v.adicCompletion F) 0 : Set (v.adicCompletion F)ˣ).indicator
        (fun _ ↦ (1 : ℂ)) := by
  ext u
  by_cases hu : u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0
  · rw [Set.indicator_of_mem hu, radialTentTestFun_def, coe_ideleClassNorm_ofAdicCompletion]
    have hv1 : TauCeti.normalizedAbsoluteValue (v.adicCompletion F) (u : v.adicCompletion F) =
        1 := (TauCeti.normalizedAbsoluteValue_eq_one_iff _).mpr
      ((TauCeti.mem_unitFiltration_zero u).mp hu)
    simp [hv1]
  · rw [Set.indicator_of_notMem hu, radialTentTestFun_def, coe_ideleClassNorm_ofAdicCompletion,
      TauCeti.normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast]
    have hq_eq : (Nat.card 𝓀[v.adicCompletion F] : ℝ) = (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast v.natCard_residueField_adicCompletion_eq_absNorm (K := F)
    rw [hq_eq, Real.log_zpow]
    set n : ℤ := (TauCeti.normalizedValuation (v.adicCompletion F) u).toAdd
    have hn0 : n ≠ 0 := by
      intro h0
      apply hu
      rw [TauCeti.mem_unitFiltration_zero, ← TauCeti.normalizedValuation_eq_one_iff]
      exact Multiplicative.toAdd.injective (by simpa [n] using h0)
    have hlogq : 1 < Real.log (v.asIdeal.absNorm : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos 1) hv
      rwa [Real.log_exp] at h
    have habs_n : (1 : ℝ) ≤ |(n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      exact_mod_cast h1
    have habs : 1 ≤ |((-n : ℤ) : ℝ) * Real.log (v.asIdeal.absNorm : ℝ)| := by
      rw [Int.cast_neg, abs_mul, abs_neg, abs_of_pos (lt_trans zero_lt_one hlogq)]
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ |(n : ℝ)| * Real.log (v.asIdeal.absNorm : ℝ) :=
            mul_le_mul habs_n hlogq.le zero_le_one (abs_nonneg _)
    rw [max_eq_right (by linarith :
      1 - |((-n : ℤ) : ℝ) * Real.log (v.asIdeal.absNorm : ℝ)| ≤ 0), Complex.ofReal_zero]

end IdeleClassTestFun

/-! ### Spectral Mellin Functional on the Idele Class Group -/

section SpectralMellinBasic

variable {F : Type*} [Field F] [NumberField F]
variable [MeasurableSpace (IdeleClassGroup.normOne F)]

/-- Normalized norm-one fiber average of $\varphi \cdot c$ at norm parameter $t \in \mathbb{R}_{>0}$
using the section $s_w$ at an infinite place $w$ and measure $\mu_1$ on $C_F^1$. -/
noncomputable def normOneAvg (μ₁ : Measure (IdeleClassGroup.normOne F)) (w : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F) (t : ℝ≥0ˣ) : ℂ :=
  ((μ₁.real Set.univ)⁻¹ : ℂ) *
    ∫ u : IdeleClassGroup.normOne F,
      φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
        (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ) ∂μ₁

/-- Definitional formula for `normOneAvg`. -/
theorem normOneAvg_def (μ₁ : Measure (IdeleClassGroup.normOne F)) (w : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F) (t : ℝ≥0ˣ) :
    normOneAvg μ₁ w φ c t =
      ((μ₁.real Set.univ)⁻¹ : ℂ) *
        ∫ u : IdeleClassGroup.normOne F,
          φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
            (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ) ∂μ₁ := rfl

/-- The normalized spectral Mellin functional on $C_F$:
$$M(\varphi, c) = \int_{-\infty}^{\infty} \mathrm{normOneAvg}(\mu_1, w, \varphi, c, e^x)\,
  e^{-x/2}\,dx.$$ -/
noncomputable def ideleClassMellin (μ₁ : Measure (IdeleClassGroup.normOne F)) (w : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F) : ℂ :=
  ∫ x : ℝ, normOneAvg μ₁ w φ c (posRealExp x) * ((Real.exp (-(1 / 2 : ℝ) * x) : ℝ) : ℂ)

/-- Definitional formula for `ideleClassMellin`. -/
theorem ideleClassMellin_def (μ₁ : Measure (IdeleClassGroup.normOne F)) (w : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F) :
    ideleClassMellin μ₁ w φ c =
      ∫ x : ℝ, normOneAvg μ₁ w φ c (posRealExp x) *
        ((Real.exp (-(1 / 2 : ℝ) * x) : ℝ) : ℂ) := rfl

/-- Evaluating `ideleClassMellin` on the zero test function gives $0$. -/
@[simp, grind =]
theorem ideleClassMellin_zero (μ₁ : Measure (IdeleClassGroup.normOne F)) (w : InfinitePlace F)
    (c : HeckeCharacter F) :
    ideleClassMellin μ₁ w 0 c = 0 := by
  simp [ideleClassMellin_def, normOneAvg_def]

/-- Complex scalar homogeneity of `ideleClassMellin`. -/
theorem ideleClassMellin_smul (μ₁ : Measure (IdeleClassGroup.normOne F)) (w : InfinitePlace F)
    (a : ℂ) (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F) :
    ideleClassMellin μ₁ w (a • φ) c = a * ideleClassMellin μ₁ w φ c := by
  have havg (t : ℝ≥0ˣ) : normOneAvg μ₁ w (a • φ) c t = a * normOneAvg μ₁ w φ c t := by
    simp only [normOneAvg_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    ring
  simp only [ideleClassMellin_def, havg, mul_assoc, integral_const_mul]

/-- Explicit formula for `ideleClassMellin` at the trivial character $c = 1$. -/
theorem ideleClassMellin_one (μ₁ : Measure (IdeleClassGroup.normOne F)) (w : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) :
    ideleClassMellin μ₁ w φ 1 =
      ∫ x : ℝ, (((μ₁.real Set.univ)⁻¹ : ℂ) *
        ∫ u : IdeleClassGroup.normOne F,
          φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w (posRealExp x)) ∂μ₁) *
        ((Real.exp (-(1 / 2 : ℝ) * x) : ℝ) : ℂ) := by
  simp [ideleClassMellin_def, normOneAvg_def]

/-- Twisting the Hecke character $c$ by the norm character $\|\cdot\|^s$ multiplies the
`ideleClassMellin` integrand by $e^{s x}$. -/
theorem ideleClassMellin_mul_normPow (μ₁ : Measure (IdeleClassGroup.normOne F))
    (w : InfinitePlace F) (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F) (s : ℂ) :
    ideleClassMellin μ₁ w φ (c * HeckeCharacter.normPow F s) =
      ∫ x : ℝ, normOneAvg μ₁ w φ c (posRealExp x) *
        Complex.exp (s * (x : ℂ)) * ((Real.exp (-(1 / 2 : ℝ) * x) : ℝ) : ℂ) := by
  simp only [ideleClassMellin_def]
  congr 1
  ext x
  have havg : normOneAvg μ₁ w φ (c * HeckeCharacter.normPow F s) (posRealExp x) =
      normOneAvg μ₁ w φ c (posRealExp x) * Complex.exp (s * (x : ℂ)) := by
    simp only [normOneAvg_def]
    have hfactor (u : IdeleClassGroup.normOne F) :
        ((HeckeCharacter.normPow F s
          ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w (posRealExp x)) : ℂˣ) : ℂ) =
          Complex.exp (s * (x : ℂ)) := by
      rw [HeckeCharacter.normPow_apply, map_mul, IdeleClassGroup.mem_normOne_iff.mp u.2, one_mul,
        ideleClassNorm_ideleClassNormSection, coe_posRealExp,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
        ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]
    have hpt (u : IdeleClassGroup.normOne F) :
        φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w (posRealExp x)) *
          (((c * HeckeCharacter.normPow F s)
            ((u : IdeleClassGroup (𝓞 F) F) *
              ideleClassNormSection F w (posRealExp x)) : ℂˣ) : ℂ) =
          (φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w (posRealExp x)) *
            (c ((u : IdeleClassGroup (𝓞 F) F) *
              ideleClassNormSection F w (posRealExp x)) : ℂ)) *
            Complex.exp (s * (x : ℂ)) := by
      rw [ContinuousMonoidHom.mul_apply, Units.val_mul, hfactor u, mul_assoc]
    simp_rw [hpt]
    rw [integral_mul_const, mul_assoc]
  rw [havg]

/-- Explicit formula for `ideleClassMellin` at the norm character $c = \|\cdot\|^1$. -/
theorem ideleClassMellin_normPow_one (μ₁ : Measure (IdeleClassGroup.normOne F))
    (w : InfinitePlace F) (φ : IdeleClassGroup (𝓞 F) F → ℂ) :
    ideleClassMellin μ₁ w φ (HeckeCharacter.normPow F 1) =
      ∫ x : ℝ, normOneAvg μ₁ w φ 1 (posRealExp x) * ((Real.exp ((1 / 2 : ℝ) * x) : ℝ) : ℂ) := by
  have h := ideleClassMellin_mul_normPow μ₁ w φ 1 1
  rw [one_mul] at h
  rw [h]
  congr 1
  ext x
  rw [one_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

private lemma hasCompactSupport_normOneAvg_comp_posRealExp
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (w : InfinitePlace F)
    {φ : IdeleClassGroup (𝓞 F) F → ℂ} (hφs : HasCompactSupport φ) (c : HeckeCharacter F) :
    HasCompactSupport (fun x : ℝ ↦ normOneAvg μ₁ w φ c (posRealExp x)) := by
  obtain ⟨R, hR1, hR⟩ := exists_norm_bounds_of_hasCompactSupport hφs
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -Real.log R) (b := Real.log R)) fun x hx ↦ ?_
  by_contra hnot
  apply hx
  dsimp only
  rw [normOneAvg_def]
  have hzero : ∀ u : IdeleClassGroup.normOne F,
      φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w (posRealExp x)) *
        (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w (posRealExp x)) : ℂ) = 0 := by
    intro u
    suffices hφ0 :
        φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w (posRealExp x)) = 0 by
      rw [hφ0, zero_mul]
    by_contra hne
    have hb := hR _ hne
    have hnorm : ((ideleClassNorm ((u : IdeleClassGroup (𝓞 F) F) *
        ideleClassNormSection F w (posRealExp x)) : ℝ≥0) : ℝ) = Real.exp x := by
      rw [map_mul, IdeleClassGroup.mem_normOne_iff.mp u.2, one_mul,
        ideleClassNorm_ideleClassNormSection, coe_posRealExp]
    rw [hnorm] at hb
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hx_le : x ≤ Real.log R := by
      have h := Real.log_le_log (Real.exp_pos x) hb.2
      rwa [Real.log_exp] at h
    have hx_ge : -Real.log R ≤ x := by
      have h := Real.log_le_log (inv_pos.mpr hRpos) hb.1
      rwa [Real.log_inv, Real.log_exp] at h
    exact hnot ⟨hx_ge, hx_le⟩
  simp_rw [hzero]
  simp

end SpectralMellinBasic

section SpectralMellinBorel

variable {F : Type*} [Field F] [NumberField F]
variable [MeasurableSpace (IdeleClassGroup.normOne F)] [BorelSpace (IdeleClassGroup.normOne F)]

private lemma continuous_normOneAvg (μ₁ : Measure (IdeleClassGroup.normOne F))
    [IsFiniteMeasureOnCompacts μ₁] (w : InfinitePlace F)
    {φ : IdeleClassGroup (𝓞 F) F → ℂ} (hφ : Continuous φ) (c : HeckeCharacter F) :
    Continuous (normOneAvg μ₁ w φ c) := by
  have huncurry : Continuous (Function.uncurry fun (t : ℝ≥0ˣ) (u : IdeleClassGroup.normOne F) ↦
      φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
        (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ)) := by
    have hmul : Continuous (fun p : ℝ≥0ˣ × IdeleClassGroup.normOne F ↦
        (p.2 : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w p.1) :=
      (continuous_subtype_val.comp continuous_snd).mul
        ((ideleClassNormSection F w).continuous.comp continuous_fst)
    exact (hφ.comp hmul).mul ((Units.continuous_val.comp c.continuous).comp hmul)
  have hint : Continuous (fun t : ℝ≥0ˣ ↦
      ∫ u : IdeleClassGroup.normOne F,
        φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
          (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ) ∂μ₁) := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support isCompact_univ huncurry.continuousOn
      (fun _ _ _ h ↦ (h (Set.mem_univ _)).elim)
  exact continuous_const.mul hint

private lemma integrable_normOneAvg_mul_exp (μ₁ : Measure (IdeleClassGroup.normOne F))
    [IsFiniteMeasureOnCompacts μ₁] (w : InfinitePlace F)
    {φ : IdeleClassGroup (𝓞 F) F → ℂ} (hφ : IsIdeleClassTestFun F φ) (c : HeckeCharacter F) :
    Integrable (fun x : ℝ ↦
      normOneAvg μ₁ w φ c (posRealExp x) * ((Real.exp (-(1 / 2 : ℝ) * x) : ℝ) : ℂ)) := by
  have hc : Continuous (fun x : ℝ ↦
      normOneAvg μ₁ w φ c (posRealExp x) * ((Real.exp (-(1 / 2 : ℝ) * x) : ℝ) : ℂ)) :=
    ((continuous_normOneAvg μ₁ w hφ.1 c).comp continuous_posRealExp).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hs : HasCompactSupport (fun x : ℝ ↦
      normOneAvg μ₁ w φ c (posRealExp x) * ((Real.exp (-(1 / 2 : ℝ) * x) : ℝ) : ℂ)) :=
    (hasCompactSupport_normOneAvg_comp_posRealExp μ₁ w hφ.2.1 c).mul_right
  exact hc.integrable_of_hasCompactSupport hs

/-- Additivity of `ideleClassMellin` on idele-class test functions. -/
theorem ideleClassMellin_add (μ₁ : Measure (IdeleClassGroup.normOne F))
    [IsFiniteMeasureOnCompacts μ₁] (w : InfinitePlace F)
    {φ ψ : IdeleClassGroup (𝓞 F) F → ℂ}
    (hφ : IsIdeleClassTestFun F φ) (hψ : IsIdeleClassTestFun F ψ) (c : HeckeCharacter F) :
    ideleClassMellin μ₁ w (φ + ψ) c =
      ideleClassMellin μ₁ w φ c + ideleClassMellin μ₁ w ψ c := by
  have havg (t : ℝ≥0ˣ) :
      normOneAvg μ₁ w (φ + ψ) c t = normOneAvg μ₁ w φ c t + normOneAvg μ₁ w ψ c t := by
    simp only [normOneAvg_def, Pi.add_apply, add_mul, ← mul_add]
    congr 1
    have hcont (f : IdeleClassGroup (𝓞 F) F → ℂ) (hf : Continuous f) :
        Integrable (fun u : IdeleClassGroup.normOne F ↦
          f ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
            (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ)) μ₁ := by
      have hm : Continuous (fun u : IdeleClassGroup.normOne F ↦
          (u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) :=
        continuous_subtype_val.mul continuous_const
      exact ((hf.comp hm).mul
        ((Units.continuous_val.comp c.continuous).comp hm)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    exact integral_add (hcont φ hφ.1) (hcont ψ hψ.1)
  simp only [ideleClassMellin_def, havg, add_mul]
  exact integral_add (integrable_normOneAvg_mul_exp μ₁ w hφ c)
    (integrable_normOneAvg_mul_exp μ₁ w hψ c)

private lemma integral_complex_isMulLeftInvariant_eq_smul
    (μ₁ μ₂ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure]
    {f : IdeleClassGroup.normOne F → ℂ} (hf : Continuous f) :
    ∫ u, f u ∂μ₂ = ((Measure.haarScalarFactor μ₂ μ₁ : ℝ≥0) : ℂ) * ∫ u, f u ∂μ₁ := by
  have hint (μ : Measure (IdeleClassGroup.normOne F)) [IsFiniteMeasureOnCompacts μ] :
      Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : ∫ u, (f u).re ∂μ₂ = (Measure.haarScalarFactor μ₂ μ₁ : ℝ) * ∫ u, (f u).re ∂μ₁ := by
    have h := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ₂ μ₁
      (f := fun u ↦ (f u).re) (Complex.continuous_re.comp hf)
      (HasCompactSupport.of_compactSpace _)
    rwa [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h
  have him : ∫ u, (f u).im ∂μ₂ = (Measure.haarScalarFactor μ₂ μ₁ : ℝ) * ∫ u, (f u).im ∂μ₁ := by
    have h := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ₂ μ₁
      (f := fun u ↦ (f u).im) (Complex.continuous_im.comp hf)
      (HasCompactSupport.of_compactSpace _)
    rwa [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h
  rw [← integral_re_add_im (hint μ₂), ← integral_re_add_im (hint μ₁)]
  change ((∫ u, (f u).re ∂μ₂ : ℝ) : ℂ) + ((∫ u, (f u).im ∂μ₂ : ℝ) : ℂ) * Complex.I =
    ((Measure.haarScalarFactor μ₂ μ₁ : ℝ≥0) : ℂ) *
      (((∫ u, (f u).re ∂μ₁ : ℝ) : ℂ) + ((∫ u, (f u).im ∂μ₁ : ℝ) : ℂ) * Complex.I)
  rw [hre, him]
  push_cast
  ring

/-- The normalized norm-one fiber average is independent of the choice of Haar measure on $C_F^1$.
-/
theorem normOneAvg_eq_of_isHaarMeasure (μ₁ μ₂ : Measure (IdeleClassGroup.normOne F))
    [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure] (w : InfinitePlace F)
    {φ : IdeleClassGroup (𝓞 F) F → ℂ} (hφ : Continuous φ) (c : HeckeCharacter F) (t : ℝ≥0ˣ) :
    normOneAvg μ₁ w φ c t = normOneAvg μ₂ w φ c t := by
  have hm : Continuous (fun u : IdeleClassGroup.normOne F ↦
      (u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) :=
    continuous_subtype_val.mul continuous_const
  have hf : Continuous (fun u : IdeleClassGroup.normOne F ↦
      φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
        (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ)) :=
    (hφ.comp hm).mul ((Units.continuous_val.comp c.continuous).comp hm)
  have hvol_eq : μ₂.real Set.univ = (Measure.haarScalarFactor μ₂ μ₁ : ℝ) * μ₁.real Set.univ := by
    have h1 := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ₂ μ₁
      (f := fun _ : IdeleClassGroup.normOne F ↦ (1 : ℝ)) continuous_const
      (HasCompactSupport.of_compactSpace _)
    rw [integral_smul_nnreal_measure, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, NNReal.smul_def, smul_eq_mul] at h1
    exact h1
  have hfac_ne : ((Measure.haarScalarFactor μ₂ μ₁ : ℝ≥0) : ℂ) ≠ 0 := by
    have hpos : 0 < μ₂.real Set.univ := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (isOpen_univ.measure_pos μ₂ Set.univ_nonempty).ne'
        (isCompact_univ.measure_lt_top.ne)
    have hne : (Measure.haarScalarFactor μ₂ μ₁ : ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hvol_eq
      exact hpos.ne' hvol_eq
    exact_mod_cast hne
  simp only [normOneAvg_def, integral_complex_isMulLeftInvariant_eq_smul μ₁ μ₂ hf, hvol_eq]
  push_cast
  rw [mul_inv, mul_comm (((Measure.haarScalarFactor μ₂ μ₁ : ℝ≥0) : ℂ))⁻¹, mul_assoc,
    ← mul_assoc (((Measure.haarScalarFactor μ₂ μ₁ : ℝ≥0) : ℂ))⁻¹,
    inv_mul_cancel₀ hfac_ne, one_mul]

/-- The spectral Mellin functional `ideleClassMellin` is independent of the choice of Haar measure
on $C_F^1$. -/
theorem ideleClassMellin_eq_of_isHaarMeasure (μ₁ μ₂ : Measure (IdeleClassGroup.normOne F))
    [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure] (w : InfinitePlace F)
    {φ : IdeleClassGroup (𝓞 F) F → ℂ} (hφ : Continuous φ) (c : HeckeCharacter F) :
    ideleClassMellin μ₁ w φ c = ideleClassMellin μ₂ w φ c := by
  simp only [ideleClassMellin_def]
  congr 1
  ext x
  rw [normOneAvg_eq_of_isHaarMeasure μ₁ μ₂ w hφ c (posRealExp x)]

/-- The norm-one fiber average is independent of the choice of infinite place $w$ defining the norm
section. -/
theorem normOneAvg_eq_of_infinitePlace (μ₁ : Measure (IdeleClassGroup.normOne F))
    [μ₁.IsMulLeftInvariant] (w₁ w₂ : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F) (t : ℝ≥0ˣ) :
    normOneAvg μ₁ w₁ φ c t = normOneAvg μ₁ w₂ φ c t := by
  simp only [normOneAvg_def]
  congr 1
  have hmem : ideleClassNormSection F w₁ t * (ideleClassNormSection F w₂ t)⁻¹ ∈
      IdeleClassGroup.normOne F := by
    rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv, ideleClassNorm_ideleClassNormSection,
      ideleClassNorm_ideleClassNormSection, mul_inv_cancel]
  let a : IdeleClassGroup.normOne F := ⟨_, hmem⟩
  rw [← integral_mul_left_eq_self (μ := μ₁) (fun u : IdeleClassGroup.normOne F ↦
    φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w₂ t) *
      (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w₂ t) : ℂ)) a]
  congr 1
  ext u
  have hcoe : ((a * u : IdeleClassGroup.normOne F) : IdeleClassGroup (𝓞 F) F) *
      ideleClassNormSection F w₂ t =
      (u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w₁ t := by
    change (ideleClassNormSection F w₁ t * (ideleClassNormSection F w₂ t)⁻¹) *
        (u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w₂ t =
      (u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w₁ t
    rw [mul_comm (ideleClassNormSection F w₁ t * (ideleClassNormSection F w₂ t)⁻¹), mul_assoc,
      mul_assoc, inv_mul_cancel, mul_one]
  rw [hcoe]

/-- The spectral Mellin functional `ideleClassMellin` is independent of the choice of infinite place
$w$ defining the norm section. -/
theorem ideleClassMellin_eq_of_infinitePlace (μ₁ : Measure (IdeleClassGroup.normOne F))
    [μ₁.IsMulLeftInvariant] (w₁ w₂ : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F) :
    ideleClassMellin μ₁ w₁ φ c = ideleClassMellin μ₁ w₂ φ c := by
  simp only [ideleClassMellin_def]
  congr 1
  ext x
  rw [normOneAvg_eq_of_infinitePlace μ₁ w₁ w₂ φ c (posRealExp x)]

/-- **Orthogonality vanishing of `normOneAvg`**: if $\varphi$ is invariant under translation by some
$u_0 \in C_F^1$ with $c(u_0) \ne 1$, then the norm-one fiber average vanishes identically. -/
theorem normOneAvg_eq_zero_of_exists_invariant_ne_one (μ₁ : Measure (IdeleClassGroup.normOne F))
    [μ₁.IsMulLeftInvariant] (w : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F)
    (u₀ : IdeleClassGroup.normOne F)
    (hinv : ∀ g : IdeleClassGroup (𝓞 F) F, φ (g * (u₀ : IdeleClassGroup (𝓞 F) F)) = φ g)
    (hc : c (u₀ : IdeleClassGroup (𝓞 F) F) ≠ 1) (t : ℝ≥0ˣ) :
    normOneAvg μ₁ w φ c t = 0 := by
  set I : ℂ := ∫ u : IdeleClassGroup.normOne F,
    φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
      (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ) ∂μ₁
  have hshift : (c (u₀ : IdeleClassGroup (𝓞 F) F) : ℂ) * I = I := by
    have h1 := integral_mul_left_eq_self (μ := μ₁) (fun u : IdeleClassGroup.normOne F ↦
      φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
        (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ)) u₀
    have hpt (u : IdeleClassGroup.normOne F) :
        φ (((u₀ * u : IdeleClassGroup.normOne F) : IdeleClassGroup (𝓞 F) F) *
            ideleClassNormSection F w t) *
          (c (((u₀ * u : IdeleClassGroup.normOne F) : IdeleClassGroup (𝓞 F) F) *
            ideleClassNormSection F w t) : ℂ) =
          (c (u₀ : IdeleClassGroup (𝓞 F) F) : ℂ) *
            (φ ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
              (c ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) : ℂ)) := by
      have harg : ((u₀ * u : IdeleClassGroup.normOne F) : IdeleClassGroup (𝓞 F) F) *
          ideleClassNormSection F w t =
          ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w t) *
            (u₀ : IdeleClassGroup (𝓞 F) F) := by
        change (u₀ : IdeleClassGroup (𝓞 F) F) * (u : IdeleClassGroup (𝓞 F) F) *
            ideleClassNormSection F w t = _
        rw [mul_assoc, mul_comm (u₀ : IdeleClassGroup (𝓞 F) F)]
      rw [harg, hinv, map_mul, Units.val_mul]
      ring
    simp_rw [hpt, integral_const_mul] at h1
    exact h1
  have hne : (c (u₀ : IdeleClassGroup (𝓞 F) F) : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h ↦ hc (Units.ext h)
  have hI0 : I = 0 := by
    have hmul : ((c (u₀ : IdeleClassGroup (𝓞 F) F) : ℂ) - 1) * I = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  rw [normOneAvg_def]
  change ((μ₁.real Set.univ)⁻¹ : ℂ) * I = 0
  rw [hI0, mul_zero]

/-- **Orthogonality vanishing of `ideleClassMellin`**: if $\varphi$ is invariant under translation
by some $u_0 \in C_F^1$ with $c(u_0) \ne 1$, then `ideleClassMellin μ₁ w φ c = 0`. -/
theorem ideleClassMellin_eq_zero_of_exists_invariant_ne_one
    (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsMulLeftInvariant] (w : InfinitePlace F)
    (φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : HeckeCharacter F)
    (u₀ : IdeleClassGroup.normOne F)
    (hinv : ∀ g : IdeleClassGroup (𝓞 F) F, φ (g * (u₀ : IdeleClassGroup (𝓞 F) F)) = φ g)
    (hc : c (u₀ : IdeleClassGroup (𝓞 F) F) ≠ 1) :
    ideleClassMellin μ₁ w φ c = 0 := by
  simp only [ideleClassMellin_def,
    normOneAvg_eq_zero_of_exists_invariant_ne_one μ₁ w φ c u₀ hinv hc, zero_mul, integral_zero]

end SpectralMellinBorel

section SpectralMellinWitness

variable {F : Type*} [Field F] [NumberField F]
variable [MeasurableSpace (IdeleClassGroup.normOne F)]

/-- The spectral Mellin functional at $c = 1$ evaluated on `radialTentTestFun F` has strictly
positive real part, witnessing non-triviality of the test-function and Mellin-functional API. -/
theorem ideleClassMellin_radialTentTestFun_one_re_pos
    (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure] (w : InfinitePlace F) :
    0 < (ideleClassMellin μ₁ w (radialTentTestFun F) 1).re := by
  have hvol_pos : 0 < μ₁.real Set.univ := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos μ₁ Set.univ_nonempty).ne'
      (isCompact_univ.measure_lt_top.ne)
  let g : ℝ → ℝ := fun x ↦ max (1 - |x|) 0 * Real.exp (-(1 / 2 : ℝ) * x)
  have heq : ideleClassMellin μ₁ w (radialTentTestFun F) 1 = ((∫ x : ℝ, g x : ℝ) : ℂ) := by
    rw [ideleClassMellin_one, ← integral_complex_ofReal]
    congr 1
    ext x
    have hconst (u : IdeleClassGroup.normOne F) :
        radialTentTestFun F
          ((u : IdeleClassGroup (𝓞 F) F) * ideleClassNormSection F w (posRealExp x)) =
          ((max (1 - |x|) 0 : ℝ) : ℂ) := by
      rw [radialTentTestFun_def, map_mul, IdeleClassGroup.mem_normOne_iff.mp u.2, one_mul,
        ideleClassNorm_ideleClassNormSection, coe_posRealExp, Real.log_exp]
    simp_rw [hconst]
    rw [integral_const, Complex.real_smul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hvol_pos.ne'), one_mul]
    simp [g]
  rw [heq, Complex.ofReal_re]
  have hg_cont : Continuous g :=
    (Continuous.max (continuous_const.sub continuous_abs) continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
      fun x hx ↦ ?_
    have hpos : 0 < 1 - |x| := by
      by_contra hle
      push Not at hle
      exact hx (by simp [g, max_eq_right hle])
    exact abs_le.mp (by linarith)
  have hg_nonneg : 0 ≤ g := fun x ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hg_zero : g 0 ≠ 0 := by simp [g]
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_supp hg_nonneg hg_zero

end SpectralMellinWitness

end TauCeti.GlobalNumberFields
