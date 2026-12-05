/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.ClassGroup
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.LatticeBound
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.LocalRing
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.MellinBounds
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.SchwartzBruhat
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.ThetaFunction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# The `S`-Local Unit Theta Series and Its Logarithmic Growth Bounds

For a number field `K`, a finite set `S` of finite places of `K`, and `f : SLocalSchwartz K S`,
this module defines the pure `S`-unit theta series `sLocalUnitTheta`, its class-group descent
`sLocalUnitThetaClass`, and its character-twisted average `sLocalUnitThetaChar`, proving
logarithmic growth bounds as `|g|_{K, S} → 0⁺`, rapid decay for `|g|_{K, S} ≥ 1`, Mellin
`L¹`-integrability on `(0, ∞)`, and uniformity over von Neumann bounded families.

## Main declarations

- **Definitions, invariance, character twist, and decay**: `sUnitToNonzeroSInteger`,
  `sLocalUnitSummand`, `sLocalUnitTheta`, `summable_norm_sLocalUnitSummand`,
  `sLocalUnitTheta_sUnitEmbedding_mul`, `sLocalUnitThetaClass`, `sLocalUnitThetaChar`,
  `norm_sLocalUnitThetaChar_le_of_forall_le`, `exists_sLocalUnitTheta_level_large_t_bound`.
- **Logarithmic counting and small-`t` bounds**: `finite_torsion_sUnit`, `exists_card_sUnit_log_le`,
  `exists_one_add_log_inv_pow_le`, `exists_sLocalUnitTheta_small_t_bound`,
  `exists_sLocalUnitTheta_level_small_t_bound`, `exists_sLocalUnitTheta_level_integral_Ioi_bound`.
- **Global `|g|_{K, S}^ε`-weighted bounds and uniformity**: `sLocalUnitTheta_mul_rpow_le`,
  `sLocalUnitTheta_mul_rpow_isBigO`, `sLocalUnitThetaChar_mul_rpow_le`,
  `sLocalUnitThetaChar_mul_rpow_isBigO`, `exists_uniform_bound_sLocalUnitTheta_of_isVonNBounded`,
  `exists_threshold_bound_sLocalUnitTheta_of_isVonNBounded`,
  `exists_uniform_bound_sLocalUnitTheta_lt_one_of_isVonNBounded`, `rat_empty_unitTheta_nonvacuity`.

## Source correspondence

Reusable `S`-unit theta series growth theory on `𝔸_{K, S}ˣ`, establishing `O((1 + R)^(rank K + #S))`
logarithmic `S`-unit counting, `O_ε(|g|_{K, S}^{-ε})` bounds near zero, rapid decay at infinity,
Mellin `L¹`-integrability on `(0, ∞)`, and Montel uniformity over bounded Schwartz families.
-/

public section
noncomputable section

open Asymptotics Filter Height IsDedekindDomain MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set Topology
open scoped NNReal SchwartzMap

namespace NumberField.AdelicTheta.Sec243

attribute [local instance] Classical.propDecidable

private abbrev SUnitG (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) := (S : Set (HeightOneSpectrum (𝓞 K))).unit K

private abbrev archAct {K : Type*} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (g : SLocalIdeleGroup K S) : mixedSpace K :=
  InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1

private abbrev finAct {K : Type*} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (g : SLocalIdeleGroup K S) (x : K) :
    SLocalFiniteRing K S :=
  fun v : S ↦ (g : SLocalAdeleRing K S).2 v * algebraMap K (v.1.adicCompletion K) x

/-! ### Section 1: `S`-unit theta series, invariance, character twist, and large-`t` decay -/

section UnitThetaDefinitions

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Canonical inclusion of an `S`-unit `u ∈ 𝒪_{K, S}ˣ` into `{α : SIntegers K S // α ≠ 0}`. -/
def sUnitToNonzeroSInteger (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    {α : SIntegers K S // α ≠ 0} :=
  ⟨⟨((u : Kˣ) : K), fun v hv ↦ (u.2 v hv).le⟩, fun h0 ↦ (u : Kˣ).ne_zero (congrArg Subtype.val h0)⟩

/-- `sUnitToNonzeroSInteger K S` is injective. -/
theorem sUnitToNonzeroSInteger_injective : Function.Injective (sUnitToNonzeroSInteger K S) :=
  fun _ _ h ↦ Subtype.ext <| Units.ext <|
    congrArg (fun x : {α : SIntegers K S // α ≠ 0} ↦ (x.1 : K)) h

/-- The individual `S`-unit summand `f(g_∞ u, g_S u)` of the `S`-local unit theta series. -/
def sLocalUnitSummand (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S)
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) : ℂ :=
  f.evalAt (archAct g * mixedEmbedding K ((u : Kˣ) : K)) (finAct g ((u : Kˣ) : K))

/-- Definitional formula for `sLocalUnitSummand`. -/
theorem sLocalUnitSummand_def (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S)
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    sLocalUnitSummand K S f g u =
      f.evalAt
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1 *
          mixedEmbedding K ((u : Kˣ) : K))
        (fun v : S ↦ (g : SLocalAdeleRing K S).2 v *
          algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K)) := by
  unfold sLocalUnitSummand
  rfl

/-- The pure `S`-local unit theta series `∑_{u ∈ 𝒪_{K, S}ˣ} f(g_∞ u, g_S u)`. -/
def sLocalUnitTheta (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) : ℂ :=
  ∑' u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K, sLocalUnitSummand K S f g u

/-- Definitional formula for `sLocalUnitTheta`. -/
theorem sLocalUnitTheta_def (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalUnitTheta K S f g =
      ∑' u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K, sLocalUnitSummand K S f g u := by
  unfold sLocalUnitTheta
  rfl

private lemma sLocalUnitSummand_section_mul (f : SLocalSchwartz K S) (t : ℝ≥0ˣ)
    (g₁ : sLocalIdeleNormOne K S) (u : SUnitG K S) :
    sLocalUnitSummand K S f (sLocalNormSection K S t * g₁.1) u =
      f.toFun (finAct g₁.1 ((u : Kˣ) : K)) ((((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (archAct g₁.1 * mixedEmbedding K ((u : Kˣ) : K))) := by
  rw [sLocalUnitSummand, SLocalSchwartz.evalAt_apply]; congr 1
  · congr 1; funext v; change (sLocalNormSection K S t : SLocalAdeleRing K S).2 v * _ * _ = _
    rw [sLocalNormSection_snd_apply, one_mul]
  · change InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((sLocalNormSection K S t : SLocalAdeleRing K S).1 * (g₁.1 : SLocalAdeleRing K S).1) * _ = _
    rw [ringEquiv_mixedSpace_sLocalNormSection_mul, smul_mul_assoc]

private def sBoundedSUnitToBounded (M : ℕ)
    (u : {u : SUnitG K S // ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M}) :
    {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} := ⟨((u.1 : Kˣ) : K), u.2, (u.1 : Kˣ).ne_zero⟩

private lemma sBoundedSUnitToBounded_injective (M : ℕ) :
    Function.Injective (sBoundedSUnitToBounded K S M) := fun _ _ h ↦
  Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val h)))

private def extendBounded (M : ℕ) (w₀ : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ)
    (u : SUnitG K S) : ℝ :=
  if h : ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M then
    w₀ ⟨((u : Kˣ) : K), h, (u : Kˣ).ne_zero⟩ else 0

private lemma summable_and_tsum_extendBounded (M : ℕ)
    {w₀ : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ} (hw₀ : Summable w₀)
    (hnn : ∀ α, 0 ≤ w₀ α) :
    Summable (extendBounded K S M w₀) ∧ ∑' u, extendBounded K S M w₀ u ≤ ∑' α, w₀ α := by
  have hvan : ∀ u : SUnitG K S, u ∉ range (Subtype.val :
      {u : SUnitG K S // ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M} → _) →
      extendBounded K S M w₀ u = 0 := fun u hn ↦ dite_eq_right fun hm ↦ hn ⟨⟨u, hm⟩, rfl⟩
  have heq : extendBounded K S M w₀ ∘ (Subtype.val :
      {u : SUnitG K S // ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M} → _) =
      w₀ ∘ sBoundedSUnitToBounded K S M := funext fun u ↦ by
    dsimp only [Function.comp_apply, extendBounded, sBoundedSUnitToBounded]; exact dite_eq_left u.2
  have hcomp := hw₀.comp_injective (sBoundedSUnitToBounded_injective K S M)
  refine ⟨(Subtype.val_injective.summable_iff hvan).mp (heq ▸ hcomp), ?_⟩
  rw [← Subtype.val_injective.tsum_eq fun u hu ↦ Classical.byContradiction fun hn ↦ hu (hvan u hn)]
  exact (tsum_congr fun u ↦ congrFun heq u).trans_le
    (tsum_comp_le_tsum_of_inj hw₀ hnn (sBoundedSUnitToBounded_injective K S M))

private lemma norm_summand_le_extendBounded {n M : ℕ} (f : SLocalSchwartzLevel K S n) (t : ℝ≥0ˣ)
    (g₁ : sLocalIdeleNormOne K S) (hM : ∀ α : K, α ∈ SIntegers K S →
      finAct g₁.1 α ∈ sLocalCompactBall K S n → α ∈ sIntegerBoundedSet K S M)
    {w₀ : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ}
    (hle : ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
      ‖f.1.toFun (finAct g₁.1 α.1) ((((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (archAct g₁.1 * mixedEmbedding K α.1))‖ ≤ w₀ α) (u : SUnitG K S) :
    ‖sLocalUnitSummand K S f.1 (sLocalNormSection K S t * g₁.1) u‖ ≤ extendBounded K S M w₀ u := by
  dsimp only [extendBounded]; rw [sLocalUnitSummand_section_mul]
  by_cases hm : ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M
  · rw [dite_eq_left hm]; exact hle ⟨_, hm, (u : Kˣ).ne_zero⟩
  · rw [dite_eq_right hm, (mem_sLocalSchwartzLevel_iff.mp f.2).1 _ fun hb ↦
      hm (hM _ (sUnitToNonzeroSInteger K S u).1.2 hb), zero_apply, norm_zero]

private lemma exists_ray_majorant {n : ℕ} (fL : SLocalSchwartzLevel K S n)
    (g₁ : sLocalIdeleNormOne K S) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ w : SUnitG K S → ℝ, Summable w ∧ ∀ ⦃t : ℝ⦄, t₀ ≤ t → ∀ u : SUnitG K S,
      ‖sLocalUnitSummand K S fL.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1) u‖ ≤ w u := by
  obtain ⟨c, _, hc, _, hbounds⟩ :=
    exists_bounds_of_isCompact_sLocalIdeleNormOne (isCompact_singleton (x := g₁))
  obtain ⟨M, hM⟩ :=
    exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne (isCompact_singleton (x := g₁)) n
  obtain ⟨w₀, hw₀_sum, hw₀_nn, hw₀_bd⟩ := exists_sInteger_schwartz_weierstrass_majorant S M hc ht₀
  let C := levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) fL
  refine ⟨extendBounded K S M (fun α ↦ C * w₀ α),
    (summable_and_tsum_extendBounded K S M (hw₀_sum.mul_left C)
      fun α ↦ mul_nonneg (levelSchwartzSeminorm_nonneg n _ fL) (hw₀_nn α)).1, fun t ht u ↦
    norm_summand_le_extendBounded K S fL (posRealOfPos t) g₁ (hM g₁ rfl) (fun α ↦ ?_) u⟩
  rw [coe_posRealOfPos (ht₀.trans_le ht)]
  exact (hw₀_bd _ _ (fun x ↦ ((hbounds g₁ rfl).2.2 x).1) ht α).trans (mul_le_mul_of_nonneg_right
    (seminorm_toFun_le_levelSchwartzSeminorm (Module.finrank ℚ K + 1) fL _) (hw₀_nn α))

/-- The norms of the `S`-local unit theta summands are summable for every `f` and `g`. -/
theorem summable_norm_sLocalUnitSummand (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    Summable fun u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K ↦
      ‖sLocalUnitSummand K S f g u‖ := by
  obtain ⟨n, hn⟩ := f.exists_level
  set t : ℝ := ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)
  let g₁ : sLocalIdeleNormOne K S := (sLocalNormOneProdEquiv K S g).1
  rw [show g = sLocalNormSection K S (posRealOfPos t) * g₁.1 by
    rw [posRealOfPos_coe, coe_sLocalNormOneProdEquiv_fst, mul_comm, inv_mul_cancel_right]]
  obtain ⟨w, hw, hbd⟩ := exists_ray_majorant K S ⟨f, hn⟩ g₁ (sLocalIdeleNorm_pos g)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbd le_rfl) hw

/-- The `S`-local unit theta series is unconditionally summable for every `f` and `g`. -/
theorem summable_sLocalUnitSummand (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    Summable (sLocalUnitSummand K S f g) := (summable_norm_sLocalUnitSummand K S f g).of_norm

@[simp] theorem sLocalUnitTheta_zero (g : SLocalIdeleGroup K S) : sLocalUnitTheta K S 0 g = 0 := by
  simp [sLocalUnitTheta, sLocalUnitSummand]

/-- `sLocalUnitTheta` is additive in `f`. -/
theorem sLocalUnitTheta_add (f₁ f₂ : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalUnitTheta K S (f₁ + f₂) g = sLocalUnitTheta K S f₁ g + sLocalUnitTheta K S f₂ g := by
  rw [sLocalUnitTheta, sLocalUnitTheta, sLocalUnitTheta,
    ← (summable_sLocalUnitSummand K S f₁ g).tsum_add (summable_sLocalUnitSummand K S f₂ g)]; rfl

/-- `sLocalUnitTheta` is `ℂ`-homogeneous in `f`. -/
theorem sLocalUnitTheta_smul (c : ℂ) (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalUnitTheta K S (c • f) g = c * sLocalUnitTheta K S f g := by
  rw [sLocalUnitTheta, sLocalUnitTheta, ← tsum_mul_left]; exact tsum_congr fun _ ↦ rfl

/-- `sLocalUnitTheta` preserves subtraction in `f`. -/
theorem sLocalUnitTheta_sub (f₁ f₂ : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalUnitTheta K S (f₁ - f₂) g = sLocalUnitTheta K S f₁ g - sLocalUnitTheta K S f₂ g := by
  rw [show f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ by ext y; simp [sub_eq_add_neg],
    sLocalUnitTheta_add, sLocalUnitTheta_smul]; ring

/-- **`𝒪_{K, S}ˣ`-invariance of `sLocalUnitTheta`**. -/
theorem sLocalUnitTheta_sUnitEmbedding_mul (f : SLocalSchwartz K S)
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (g : SLocalIdeleGroup K S) :
    sLocalUnitTheta K S f (sUnitEmbedding K S u * g) = sLocalUnitTheta K S f g := by
  rw [sLocalUnitTheta, sLocalUnitTheta, ← (Equiv.mulLeft u⁻¹).tsum_eq]
  refine tsum_congr fun v ↦ ?_; rw [sLocalUnitSummand, sLocalUnitSummand]
  have huv : ((u : Kˣ) : K) * ((((Equiv.mulLeft u⁻¹ v : SUnitG K S) : Kˣ)) : K) =
      ((v : Kˣ) : K) := by exact_mod_cast mul_inv_cancel_left (u : Kˣ) (v : Kˣ)
  have h1 : ((sUnitEmbedding K S u * g : SLocalIdeleGroup K S) : SLocalAdeleRing K S).1 =
      algebraMap K (InfiniteAdeleRing K) ((u : Kˣ) : K) * (g : SLocalAdeleRing K S).1 :=
    funext fun w ↦ by
      change (sUnitEmbedding K S u : SLocalAdeleRing K S).1 w * _ = _
      rw [sUnitEmbedding_fst_apply]; rfl
  congr 1
  · rw [archAct, h1, map_mul, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
      mul_right_comm, ← map_mul, huv, mul_comm]
  · funext w; change (sUnitEmbedding K S u : SLocalAdeleRing K S).2 w * _ * _ = _
    rw [sUnitEmbedding_snd_apply, mul_right_comm, ← map_mul, huv, mul_comm]

/-- Descent of `sLocalUnitTheta` to `SLocalIdeleClassGroup K S`. -/
def sLocalUnitThetaClass (f : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) : ℂ :=
  Quotient.liftOn' c (sLocalUnitTheta K S f) fun g₁ g₂ h ↦ by
    obtain ⟨u, hu⟩ := mem_sUnitSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp h)
    have h1 : g₁ * (g₁⁻¹ * g₂) = g₁ * sUnitEmbedding K S u := congrArg (g₁ * ·) hu.symm
    rw [mul_inv_cancel_left, mul_comm] at h1; rw [h1, sLocalUnitTheta_sUnitEmbedding_mul]

@[simp] theorem sLocalUnitThetaClass_mk (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalUnitThetaClass K S f (QuotientGroup.mk g) = sLocalUnitTheta K S f g := by rfl

@[simp] theorem sLocalUnitThetaClass_zero (c : SLocalIdeleClassGroup K S) :
    sLocalUnitThetaClass K S 0 c = 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; exact sLocalUnitTheta_zero K S g

/-- `sLocalUnitThetaClass` is additive in `f`. -/
theorem sLocalUnitThetaClass_add (f₁ f₂ : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) :
    sLocalUnitThetaClass K S (f₁ + f₂) c =
      sLocalUnitThetaClass K S f₁ c + sLocalUnitThetaClass K S f₂ c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; exact sLocalUnitTheta_add K S f₁ f₂ g

/-- `sLocalUnitThetaClass` is `ℂ`-homogeneous in `f`. -/
theorem sLocalUnitThetaClass_smul (a : ℂ) (f : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) :
    sLocalUnitThetaClass K S (a • f) c = a * sLocalUnitThetaClass K S f c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; exact sLocalUnitTheta_smul K S a f g

/-- `sLocalUnitThetaClass` preserves subtraction in `f`. -/
theorem sLocalUnitThetaClass_sub (f₁ f₂ : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) :
    sLocalUnitThetaClass K S (f₁ - f₂) c =
      sLocalUnitThetaClass K S f₁ c - sLocalUnitThetaClass K S f₂ c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; exact sLocalUnitTheta_sub K S f₁ f₂ g

/-- The character-twisted `S`-local unit theta series on `𝔸_{K, S}ˣ`. -/
def sLocalUnitThetaChar (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) : ℂ :=
  ∫ h : SLocalNormOneClassGroup K S,
    sLocalUnitThetaClass K S f (sLocalNormOneInclusion K S h * QuotientGroup.mk g) *
      (ω h : ℂ) ∂(sLocalNormOneHaar K S)

/-- Definitional formula for `sLocalUnitThetaChar`. -/
theorem sLocalUnitThetaChar_def (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalUnitThetaChar K S ω f g =
      ∫ h : SLocalNormOneClassGroup K S,
        sLocalUnitThetaClass K S f (sLocalNormOneInclusion K S h * QuotientGroup.mk g) *
          (ω h : ℂ) ∂(sLocalNormOneHaar K S) := by
  rw [sLocalUnitThetaChar]

/-- `sLocalUnitThetaChar` is invariant under multiplying `g` by a diagonally embedded `S`-unit. -/
theorem sLocalUnitThetaChar_sUnitEmbedding_mul (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (g : SLocalIdeleGroup K S) :
    sLocalUnitThetaChar K S ω f (sUnitEmbedding K S u * g) = sLocalUnitThetaChar K S ω f g := by
  have hu1 : QuotientGroup.mk' (sUnitSubgroup K S) (sUnitEmbedding K S u) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (mem_sUnitSubgroup_iff.mpr ⟨u, rfl⟩)
  have hmk : (QuotientGroup.mk (sUnitEmbedding K S u * g) : SLocalIdeleClassGroup K S) =
      QuotientGroup.mk g := by
    change QuotientGroup.mk' (sUnitSubgroup K S) (sUnitEmbedding K S u * g) =
      QuotientGroup.mk' (sUnitSubgroup K S) g
    rw [map_mul, hu1, one_mul]
  simp only [sLocalUnitThetaChar, hmk]

/-- The modulus of `sLocalUnitThetaChar K S ω f g` depends only on `sLocalIdeleNorm K S g`. -/
theorem norm_sLocalUnitThetaChar_eq_section (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    ‖sLocalUnitThetaChar K S ω f g‖ =
      ‖sLocalUnitThetaChar K S ω f (sLocalNormSection K S (sLocalIdeleNorm K S g))‖ := by
  let g₁ : SLocalNormOneClassGroup K S := (sLocalClassNormOneProdEquiv K S (QuotientGroup.mk g)).1
  let t : ℝ≥0ˣ := sLocalIdeleNorm K S g
  have hdecomp : (QuotientGroup.mk g : SLocalIdeleClassGroup K S) =
      sLocalNormOneInclusion K S g₁ * QuotientGroup.mk (sLocalNormSection K S t) := by
    have h := (sLocalClassNormOneProdEquiv K S).symm_apply_apply (QuotientGroup.mk g)
    rwa [sLocalClassNormOneProdEquiv_symm_apply, sLocalClassNormOneProdEquiv_snd,
      sLocalIdeleClassNorm_mk, sLocalClassNormSection_apply, eq_comm] at h
  have hshift : sLocalUnitThetaChar K S ω f g =
      ((ω g₁⁻¹ : ℂ)) * sLocalUnitThetaChar K S ω f (sLocalNormSection K S t) := by
    rw [sLocalUnitThetaChar, sLocalUnitThetaChar, ← integral_const_mul,
      ← integral_mul_right_eq_self (μ := sLocalNormOneHaar K S)
        (fun h : SLocalNormOneClassGroup K S ↦ ((ω g₁⁻¹ : ℂ)) *
          (sLocalUnitThetaClass K S f (sLocalNormOneInclusion K S h *
            QuotientGroup.mk (sLocalNormSection K S t)) * (ω h : ℂ))) g₁]
    refine integral_congr_ae (.of_forall fun h ↦ ?_); dsimp only
    have hchar : ((ω g₁⁻¹ : ℂ)) * (ω (h * g₁) : ℂ) = (ω h : ℂ) := by
      rw [map_inv, map_mul, Units.val_mul, Units.val_inv_eq_inv_val]
      have hne : (ω g₁ : ℂ) ≠ 0 := (ω g₁).ne_zero; field_simp
    rw [hdecomp, map_mul, mul_assoc, ← mul_assoc _ _ (ω _ : ℂ), mul_comm ((ω g₁⁻¹ : ℂ)),
      mul_assoc, hchar]
  rw [hshift, norm_mul, norm_sLocalNormOneChar_eq_one ω g₁⁻¹, one_mul]

/-- A uniform bound on `‖sLocalUnitTheta K S f (sLocalNormSection K S t * g₁.1)‖` over all
`g₁ : sLocalIdeleNormOne K S` transfers to `‖sLocalUnitThetaChar K S ω f g‖`. -/
theorem norm_sLocalUnitThetaChar_le_of_forall_le (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) {t : ℝ≥0ˣ} {C : ℝ}
    (hbound : ∀ g₁ : sLocalIdeleNormOne K S,
      ‖sLocalUnitTheta K S f (sLocalNormSection K S t * g₁.1)‖ ≤ C)
    {g : SLocalIdeleGroup K S} (hg : sLocalIdeleNorm K S g = t) :
    ‖sLocalUnitThetaChar K S ω f g‖ ≤ C := by
  rw [norm_sLocalUnitThetaChar_eq_section, hg, sLocalUnitThetaChar]
  refine norm_integral_mul_char_le (norm_sLocalNormOneChar_eq_one ω) fun h ↦ ?_
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective h
  have harg : sLocalNormOneInclusion K S (QuotientGroup.mk g₁) *
      QuotientGroup.mk (sLocalNormSection K S t) =
      QuotientGroup.mk (sLocalNormSection K S t * g₁.1) := by
    rw [sLocalNormOneInclusion_mk]
    change QuotientGroup.mk' (sUnitSubgroup K S) _ * QuotientGroup.mk' (sUnitSubgroup K S) _ =
      QuotientGroup.mk' (sUnitSubgroup K S) _; rw [← map_mul, mul_comm]
  rw [harg, sLocalUnitThetaClass_mk]; exact hbound g₁

end UnitThetaDefinitions

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

private lemma norm_toFun_le_sum_finQuot {n : ℕ} (f : SLocalSchwartzLevel K S n)
    (y : SLocalFiniteRing K S) (x : mixedSpace K) :
    ‖f.1.toFun y x‖ ≤ ∑ q ∈ (finite_univ : (univ : Set (SLocalFinQuot K S n)).Finite).toFinset,
        ‖f.1.toFun (sLocalFinQuotRep K S n q) x‖ := by
  by_cases hy : y ∈ sLocalCompactBall K S n
  · let q : SLocalFinQuot K S n := ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩
    have hdiff := QuotientAddGroup.eq.mp (mk_sLocalFinQuotRep K S n q).symm
    rw [show f.1.toFun y = f.1.toFun (sLocalFinQuotRep K S n q) by
      rw [show sLocalFinQuotRep K S n q = y + (-y + sLocalFinQuotRep K S n q) by abel,
        (mem_sLocalSchwartzLevel_iff.mp f.2).2 y _ hdiff]]
    exact Finset.single_le_sum (fun q' _ ↦ norm_nonneg (f.1.toFun (sLocalFinQuotRep K S n q') x))
      ((Finite.mem_toFinset _).mpr (mem_univ q))
  · rw [(mem_sLocalSchwartzLevel_iff.mp f.2).1 y hy, zero_apply, norm_zero]
    exact Finset.sum_nonneg fun q' _ ↦ norm_nonneg (f.1.toFun (sLocalFinQuotRep K S n q') x)

private lemma sLocalUnitTheta_section_sUnit_shift (f : SLocalSchwartz K S)
    (u : SUnitG K S) (g₁ : sLocalIdeleNormOne K S) (t : ℝ) :
    sLocalUnitTheta K S f (sLocalNormSection K S (posRealOfPos t) * g₁.1) =
      sLocalUnitTheta K S f
        (sLocalNormSection K S (posRealOfPos t) * (sUnitNormOneEmbedding K S u * g₁).1) := by
  rw [← sLocalUnitTheta_sUnitEmbedding_mul K S f u]; congr 1
  rw [Subgroup.coe_mul, coe_sUnitNormOneEmbedding, ← mul_assoc, mul_comm (sUnitEmbedding K S u),
    mul_assoc]

variable (K S) in
/-- **Global uniform large-`t` rapid decay of `sLocalUnitTheta` on `SLocalSchwartzLevel K S n`**. -/
theorem exists_sLocalUnitTheta_level_large_t_bound (n N : ℕ) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S) (t : ℝ), 1 ≤ t →
      ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ ≤
        C * levelSchwartzSeminorm K S n
          ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f * t ^ (-(N : ℝ)) := by
  obtain ⟨E, hE, _, _, hEcover⟩ := exists_isCompact_sLocalIdeleNormOne_sUnit_cover K S
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨M, hM⟩ := exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne hE n
  obtain ⟨C_lat, hC_lat, hlat⟩ := exists_sInteger_schwartz_large_t_bound (K := K) S M hc N
  refine ⟨C_lat, hC_lat, fun f g₀ t ht1 ↦ ?_⟩
  obtain ⟨u₀, hg₁⟩ := hEcover g₀
  let g₁ := sUnitNormOneEmbedding K S u₀ * g₀
  rw [sLocalUnitTheta_section_sUnit_shift f.1 u₀ g₀ t]
  let F := (finite_univ : (univ : Set (SLocalFinQuot K S n)).Finite).toFinset
  let g_q (q : SLocalFinQuot K S n) (α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0}) : ℝ :=
    ‖f.1.toFun (sLocalFinQuotRep K S n q)
      ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (archAct g₁.1 * mixedEmbedding K α.1))‖
  have hq (q : SLocalFinQuot K S n) := hlat (f.1.toFun (sLocalFinQuotRep K S n q))
    (archAct g₁.1) (fun x ↦ ((hbounds g₁ hg₁).2.2 x).1) ht1
  have hext := summable_and_tsum_extendBounded K S M (w₀ := fun α ↦ ∑ q ∈ F, g_q q α)
    (summable_sum fun q _ ↦ (hq q).1) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have htsum_u : (∑' u, ‖sLocalUnitSummand K S f.1 (sLocalNormSection K S (posRealOfPos t) *
      g₁.1) u‖) ≤ ∑' α, ∑ q ∈ F, g_q q α :=
    ((summable_norm_sLocalUnitSummand K S f.1 _).tsum_le_tsum
      (norm_summand_le_extendBounded K S f (posRealOfPos t) g₁ (hM g₁ hg₁) fun α ↦ by
        rw [coe_posRealOfPos (zero_lt_one.trans_le ht1)]; exact norm_toFun_le_sum_finQuot f _ _)
      hext.1).trans hext.2
  have htsum_nn : 0 ≤ ∑' α, ∑ q ∈ F, g_q q α :=
    tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖
      ≤ ∑' u, ‖sLocalUnitSummand K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1) u‖ :=
        norm_tsum_le_tsum_norm (summable_norm_sLocalUnitSummand K S f.1 _)
    _ ≤ t * ∑' α, ∑ q ∈ F, g_q q α := htsum_u.trans (le_mul_of_one_le_left htsum_nn ht1)
    _ = ∑ q ∈ F, t * ∑' α, g_q q α := by
        rw [Summable.tsum_finsetSum fun q _ ↦ (hq q).1, Finset.mul_sum]
    _ ≤ C_lat * levelSchwartzSeminorm K S n
          ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f * t ^ (-(N : ℝ)) :=
        (Finset.sum_le_sum fun q _ ↦ (hq q).2).trans_eq
          (by rw [← Finset.sum_mul, ← Finset.mul_sum, levelSchwartzSeminorm_def])

private lemma continuousOn_sLocalUnitTheta_section {n : ℕ} (fL : SLocalSchwartzLevel K S n)
    (g₁ : sLocalIdeleNormOne K S) :
    ContinuousOn (fun x : ℝ ↦ sLocalUnitTheta K S fL.1
      (sLocalNormSection K S (posRealOfPos x) * g₁.1)) (Ioi 0) := fun x₀ hx₀ ↦ by
  have hx₀_pos : 0 < x₀ := mem_Ioi.mp hx₀
  let I : Set ℝ := Ioo (x₀ / 2) (x₀ + 1)
  obtain ⟨w, hw, hbd⟩ := exists_ray_majorant K S fL g₁ (half_pos hx₀_pos)
  refine (continuousOn_tsum (s := I) (fun u ↦ ?_) hw fun u x hxI ↦ hbd hxI.1.le u).continuousAt
    (isOpen_Ioo.mem_nhds ⟨half_lt_self hx₀_pos, lt_add_one x₀⟩) |>.continuousWithinAt
  have hfn : ContinuousOn (fun x : ℝ ↦ fL.1.toFun (finAct g₁.1 ((u : Kˣ) : K))
      ((x ^ (Module.finrank ℚ K : ℝ)⁻¹) • (archAct g₁.1 * mixedEmbedding K ((u : Kˣ) : K)))) I :=
    (fL.1.toFun _).continuous.comp_continuousOn <|
      ((continuousOn_id' I).rpow_const fun x hxI ↦
        Or.inl ((half_pos hx₀_pos).trans hxI.1).ne').smul continuousOn_const
  exact hfn.congr fun x hxI ↦ by
    rw [sLocalUnitSummand_section_mul, coe_posRealOfPos ((half_pos hx₀_pos).trans hxI.1)]

/-! ### Section 2: Torsion finiteness and `S`-unit logarithmic lattice counting (`O((1 + R)^r)`) -/

variable (K S) in
/-- The torsion subgroup of the `S`-units `𝒪_{K, S}ˣ` of a number field `K` is finite. -/
theorem finite_torsion_sUnit :
    Finite (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :=
  Finite.to_subtype <| ((NumberField.finite_setOfPred_logHeight₁_le (K := K) 0).preimage
    ((Units.val_injective.comp Subtype.val_injective).injOn)).subset fun u hu ↦
      ((TauCeti.NumberField.SUnit.logHeight₁_eq_zero_iff u).mpr hu).le

private lemma norm_logEmbedding_le_of_log_bounds (S : Finset (HeightOneSpectrum (𝓞 K)))
    {L₁ R : ℝ} (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R) {u : SUnitG K S}
    (hinf : ∀ w : InfinitePlace K, Real.log (w ((u : Kˣ) : K)) ≤ R)
    (hfin : ∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) ≤ L₁) :
    ‖TauCeti.NumberField.SUnit.logEmbedding S (Additive.ofMul u)‖ ≤
      (Module.finrank ℚ K : ℝ) * R + (S.card : ℝ) * L₁ := by
  set M : ℝ := (Module.finrank ℚ K : ℝ) * R + (S.card : ℝ) * L₁
  let g : InfinitePlace K ⊕ S → ℝ := Sum.elim
    (fun w ↦ (w.mult : ℝ) * R - (w.mult : ℝ) * Real.log (w ((u : Kˣ) : K)))
    (fun v ↦ L₁ - Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)))
  have hg_nn : ∀ p, 0 ≤ g p := Sum.rec
    (fun w ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hinf w) (Nat.cast_nonneg _)))
    (fun v ↦ sub_nonneg.mpr (hfin v))
  have hsum_g : ∑ p : InfinitePlace K ⊕ S, g p = M := by
    rw [Fintype.sum_sum_type]; simp only [g, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib]
    have hmR : ∑ w : InfinitePlace K, (w.mult : ℝ) * R = (Module.finrank ℚ K : ℝ) * R := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have hmL : ∑ _v : S, L₁ = (S.card : ℝ) * L₁ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    linarith [TauCeti.NumberField.SUnit.sum_mult_mul_log_add_sum_log_finitePlace S u, hmR, hmL]
  have habs {x B : ℝ} (hB0 : 0 ≤ B) (hBM : B ≤ M) (hx : x ≤ B) (hsub : B - x ≤ M) : |x| ≤ M :=
    abs_le.mpr ⟨by linarith, hx.trans hBM⟩
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hR)
    (mul_nonneg (Nat.cast_nonneg _) hL₁))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]; cases i with
  | inl w =>
    rw [TauCeti.NumberField.SUnit.logEmbedding_apply_inl]
    have hm : (w.1.mult : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K) ▸
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w.1))
    exact habs (mul_nonneg (Nat.cast_nonneg _) hR) ((mul_le_mul_of_nonneg_right hm hR).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL₁)))
      (mul_le_mul_of_nonneg_left (hinf w.1) (Nat.cast_nonneg _))
      ((Finset.single_le_sum (fun p _ ↦ hg_nn p) (Finset.mem_univ (Sum.inl w.1))).trans_eq hsum_g)
  | inr v =>
    rw [TauCeti.NumberField.SUnit.logEmbedding_apply_inr]
    have hc1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨v.1, v.2⟩
    exact habs hL₁ ((one_mul L₁).symm.trans_le ((mul_le_mul_of_nonneg_right hc1 hL₁).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hR)))) (hfin v)
      ((Finset.single_le_sum (fun p _ ↦ hg_nn p) (Finset.mem_univ (Sum.inr v))).trans_eq hsum_g)

variable (K S) in
/-- **Logarithmic lattice counting bound for `S`-units**: for every `L₁ ≥ 0`, there exists
`C_u ≥ 0` such that for all `R ≥ 0`, the `S`-units with `log |u|_w ≤ R` at all infinite places and
`log |u|_v ≤ L₁` at `v ∈ S` form a finite set of size at most `C_u * (1 + R) ^ (rank K + #S)`. -/
theorem exists_card_sUnit_log_le {L₁ : ℝ} (hL₁ : 0 ≤ L₁) :
    ∃ C_u ≥ (0 : ℝ), ∀ R : ℝ, 0 ≤ R →
      let A : Set ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
        {u | (∀ w : InfinitePlace K, Real.log (w ((u : Kˣ) : K)) ≤ R) ∧
          (∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) ≤ L₁)}
      A.Finite ∧ (A.ncard : ℝ) ≤ C_u * (1 + R) ^ (NumberField.Units.rank K + S.card) := by
  classical
  let S' : Set (HeightOneSpectrum (𝓞 K)) := S
  have _ : Finite (CommGroup.torsion (SUnitG K S)) := finite_torsion_sUnit K S
  let r' : ℕ := NumberField.Units.rank K + Nat.card S'
  let r : ℕ := NumberField.Units.rank K + S.card
  have hr_eq : r' = r := by dsimp only [r', r, S']; rw [Nat.card_coe_set_eq, ncard_coe_finset]
  let bℝ := (TauCeti.NumberField.SUnit.basisUnitLattice S).ofZLatticeBasis ℝ
    (TauCeti.NumberField.SUnit.unitLattice S)
  let Φ : TauCeti.NumberField.SUnit.logSpace S ≃L[ℝ] (Fin r' → ℝ) :=
    (bℝ.repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin r'))).toContinuousLinearEquiv
  set B_op : ℝ := ‖Φ.toContinuousLinearMap‖
  have hB_op : 0 ≤ B_op := norm_nonneg _
  set M₁ : ℝ := 2 * B_op * ((Module.finrank ℚ K : ℝ) + (S.card : ℝ) * L₁) + 1
  have hM₁_nn : 0 ≤ M₁ := add_nonneg (mul_nonneg (mul_nonneg zero_le_two hB_op)
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hL₁))) zero_le_one
  let C_u : ℝ := (Nat.card (CommGroup.torsion (SUnitG K S)) : ℝ) * M₁ ^ r
  refine ⟨C_u, mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM₁_nn r), fun R hR ↦ ?_⟩; intro A
  set B_rad : ℝ := B_op * ((Module.finrank ℚ K : ℝ) * R + (S.card : ℝ) * L₁)
  set K_rad : ℕ := Nat.floor B_rad
  let decomp (u : SUnitG K S) := (TauCeti.NumberField.SUnit.exist_unique_eq_mul_prod S' u).choose
  have hdecomp_eq (u : SUnitG K S) : u = (decomp u).1 *
      ∏ i, TauCeti.NumberField.SUnit.fundSystem S' i ^ (decomp u).2 i :=
    (TauCeti.NumberField.SUnit.exist_unique_eq_mul_prod S' u).choose_spec.1
  have hcube : ∀ u : A, (decomp u.1).2 ∈ intCube r' K_rad := fun u ↦ by
    rw [mem_intCube_iff, intSupNorm_le_iff]; intro i
    have hlog := TauCeti.NumberField.SUnit.logEmbedding_mul_prod_zpow (S := S)
      (γ := TauCeti.NumberField.SUnit.fundSystem S') (decomp u.1).1.2 (decomp u.1).2
    rw [← hdecomp_eq u.1] at hlog
    have hcoord : Φ (TauCeti.NumberField.SUnit.logEmbedding S (Additive.ofMul u.1)) i =
        ((decomp u.1).2 i : ℝ) := by
      change bℝ.repr (TauCeti.NumberField.SUnit.logEmbedding S (Additive.ofMul u.1)) i = _
      rw [hlog, show ∑ j : Fin r', (decomp u.1).2 j • TauCeti.NumberField.SUnit.logEmbedding S
          (Additive.ofMul (TauCeti.NumberField.SUnit.fundSystem S' j)) =
          ∑ j : Fin r', ((decomp u.1).2 j : ℝ) • bℝ j from Finset.sum_congr rfl fun j _ ↦ by
        rw [TauCeti.NumberField.SUnit.logEmbedding_fundSystem,
          ← Module.Basis.ofZLatticeBasis_apply ℝ (TauCeti.NumberField.SUnit.unitLattice S),
          Int.cast_smul_eq_zsmul], bℝ.repr_sum_self]
    refine Nat.le_floor ?_
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← Real.norm_eq_abs, ← hcoord]
    exact (norm_le_pi_norm _ i).trans ((Φ.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_logEmbedding_le_of_log_bounds S hL₁ hR u.2.1 u.2.2) hB_op))
  let φ : A → CommGroup.torsion (SUnitG K S) × ↥(intCube r' K_rad) :=
    fun u ↦ ((decomp u.1).1, ⟨(decomp u.1).2, hcube u⟩)
  have hφ_inj : Function.Injective φ := fun u₁ u₂ h12 ↦ Subtype.ext <| by
    have h1 : (decomp u₁.1).1 = (decomp u₂.1).1 := congrArg (fun p ↦ p.1) h12
    have h2 : (decomp u₁.1).2 = (decomp u₂.1).2 := congrArg (fun p ↦ p.2.1) h12
    rw [hdecomp_eq u₁.1, hdecomp_eq u₂.1, h1, h2]
  have _ : Finite A := Finite.of_injective φ hφ_inj
  have hncard : (A.ncard : ℝ) ≤
      (Nat.card (CommGroup.torsion (SUnitG K S)) : ℝ) * ((2 * K_rad + 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast (Nat.card_coe_set_eq A).symm.trans_le
      ((Nat.card_le_card_of_injective φ hφ_inj).trans_eq <| by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥(intCube r' K_rad)), Fintype.card_coe,
          card_intCube, hr_eq])
  have hbase : ((2 * K_rad + 1 : ℕ) : ℝ) ≤ M₁ * (1 + R) := by
    have hK_le : (K_rad : ℝ) ≤ B_rad := Nat.floor_le (mul_nonneg hB_op
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hR) (mul_nonneg (Nat.cast_nonneg _) hL₁)))
    have hLR : 0 ≤ (2 * B_op * ((S.card : ℝ) * L₁)) * R :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hB_op) (mul_nonneg (Nat.cast_nonneg _) hL₁)) hR
    have hdB : 0 ≤ 2 * B_op * (Module.finrank ℚ K : ℝ) :=
      mul_nonneg (mul_nonneg zero_le_two hB_op) (Nat.cast_nonneg _)
    push_cast; dsimp only [M₁, B_rad]; linarith
  exact ⟨toFinite A, (hncard.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase r) (Nat.cast_nonneg _))).trans_eq
    (by dsimp only [C_u]; rw [mul_pow]; ring)⟩

/-! ### Section 3: Small-`t` logarithmic / `O_ε(t^{-ε/2})` bound (`0 < t ≤ 1`) -/

/-- Elementary logarithmic-to-polynomial domination on `(0, 1]`: for every `r : ℕ` and `δ > 0`,
there exists `C_log ≥ 0` such that `(1 + log(t⁻¹))^r ≤ C_log * t ^ (-δ)` for all `0 < t ≤ 1`. -/
theorem exists_one_add_log_inv_pow_le (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_log ≥ (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 → (1 + Real.log t⁻¹) ^ r ≤ C_log * t ^ (-δ) := by
  let k : ℕ := max 1 r
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
  set η : ℝ := δ / (k : ℝ); have hη : 0 < η := div_pos hδ hk
  refine ⟨(1 + η⁻¹) ^ k, by positivity, fun t ht0 ht1 ↦ ?_⟩
  set u : ℝ := t⁻¹; have hu1 : 1 ≤ u := (one_le_inv₀ ht0).mpr ht1
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlog_le : Real.log u ≤ η⁻¹ * u ^ η := by
    rw [← div_eq_inv_mul, le_div_iff₀' hη, ← Real.log_rpow hu0 η]
    exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 η)).trans
      (sub_le_self _ zero_le_one)
  have huη1 : 1 ≤ u ^ η := Real.one_le_rpow hu1 hη.le
  have hu_pow : (u ^ η) ^ k = t ^ (-δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, div_mul_cancel₀ δ hk.ne',
      Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
  exact ((pow_le_pow_right₀ (by linarith) (le_max_right 1 r)).trans
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 + Real.log u ≤ (1 + η⁻¹) * u ^ η) k)).trans_eq
    (by rw [mul_pow, hu_pow])

private lemma sum_range_one_add_pow_mul_exp_neg_le (r : ℕ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((1 + R₀ + (j : ℝ)) ^ r * Real.exp (-(j : ℝ))) ≤ (2 : ℝ) ^ r *
      ((∑' j : ℕ, Real.exp (-(j : ℝ))) + ∑' j : ℕ, (j : ℝ) ^ r * Real.exp (-(j : ℝ))) *
      (1 + R₀) ^ r := by
  have hsum0 : Summable fun j : ℕ ↦ Real.exp (-(j : ℝ)) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 zero_lt_one
  have hsumr : Summable fun j : ℕ ↦ (j : ℝ) ^ r * Real.exp (-(j : ℝ)) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul r zero_lt_one
  have hterm (j : ℕ) : (1 + R₀ + (j : ℝ)) ^ r * Real.exp (-(j : ℝ)) ≤
      (2 : ℝ) ^ r * ((1 + R₀) ^ r * Real.exp (-(j : ℝ)) + (j : ℝ) ^ r * Real.exp (-(j : ℝ))) := by
    have hmax : (max (1 + R₀) (j : ℝ)) ^ r ≤ (1 + R₀) ^ r + (j : ℝ) ^ r := by
      rcases le_total (1 + R₀) (j : ℝ) with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (by linarith) r)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (Nat.cast_nonneg j) r)
    have h2 : (1 + R₀ + (j : ℝ)) ^ r ≤ (2 : ℝ) ^ r * ((1 + R₀) ^ r + (j : ℝ) ^ r) :=
      (pow_le_pow_left₀ (by positivity)
        (by linarith [le_max_left (1 + R₀) (j : ℝ), le_max_right (1 + R₀) (j : ℝ)]) r).trans
        ((mul_pow 2 _ r).trans_le (mul_le_mul_of_nonneg_left hmax (by positivity)))
    linarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(j : ℝ))).le]
  have hmaj := ((hsum0.mul_left ((1 + R₀) ^ r)).add hsumr).mul_left ((2 : ℝ) ^ r)
  refine ((Finset.sum_le_sum fun j _ ↦ hterm j).trans
    (hmaj.sum_le_tsum (Finset.range N) fun j _ ↦ by positivity)).trans ?_
  rw [tsum_mul_left, (hsum0.mul_left _).tsum_add hsumr, tsum_mul_left]
  have hpow1 : (1 : ℝ) ≤ (1 + R₀) ^ r := one_le_pow₀ (by linarith)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_left
    (tsum_nonneg fun _ ↦ by positivity) hpow1)) (by positivity)).trans_eq (by ring)

private lemma exists_log_finitePlace_le_of_isCompact
    {E : Set (sLocalIdeleNormOne K S)} (hE : IsCompact E) (n : ℕ) :
    ∃ L₁ ≥ (0 : ℝ), ∀ g₁ ∈ E, ∀ u : SUnitG K S,
      finAct g₁.1 ((u : Kˣ) : K) ∈ sLocalCompactBall K S n →
      ∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) ≤ L₁ := by
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨B_ball, _, hB_le⟩ := (isCompact_sLocalCompactBall K S n).isBounded.exists_pos_norm_le
  refine ⟨Real.log (max 1 (B_ball / c)), Real.log_nonneg (le_max_left 1 _),
    fun g₁ hg₁ u hball v ↦ ?_⟩
  have hpos_u : 0 < FinitePlace.mk v.1 ((u : Kˣ) : K) := FinitePlace.pos_iff.mpr (u : Kˣ).ne_zero
  refine Real.log_le_log hpos_u ((le_max_right 1 (B_ball / c)).trans' ((le_div_iff₀' hc).mpr ?_))
  have hy_le := (norm_le_pi_norm (finAct g₁.1 ((u : Kˣ) : K)) v).trans (hB_le _ hball)
  rw [finAct, norm_mul, show ‖algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K)‖ =
    FinitePlace.mk v.1 ((u : Kˣ) : K) by
      rw [FinitePlace.mk_apply, FinitePlace.embedding_apply,
        HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply]] at hy_le
  exact (mul_le_mul_of_nonneg_right ((hbounds g₁ hg₁).2.1 v).1 hpos_u.le).trans hy_le

private lemma exp_le_scaled_mixed_norm {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t)
    {a : mixedSpace K} (ha : ∀ x, c * ‖x‖ ≤ ‖a * x‖) {u : SUnitG K S} {w : InfinitePlace K} {j : ℕ}
    (hw : (Module.finrank ℚ K : ℝ)⁻¹ * Real.log t⁻¹ + Real.log (max 1 c⁻¹) + 1 + (j : ℝ) <
      Real.log (w ((u : Kˣ) : K))) :
    Real.exp (((j + 1 : ℕ) : ℝ)) ≤
      ‖(t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K ((u : Kˣ) : K))‖ := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have htd_pos : 0 < t ^ d⁻¹ := Real.rpow_pos_of_pos ht0 d⁻¹
  have hexp_lt : (t⁻¹) ^ d⁻¹ * max 1 c⁻¹ * Real.exp (((j + 1 : ℕ) : ℝ)) < w ((u : Kˣ) : K) := by
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 c⁻¹)),
      Real.rpow_def_of_pos (inv_pos.mpr ht0), mul_comm (Real.log t⁻¹), ← Real.exp_add,
      ← Real.exp_add, Nat.cast_add, Nat.cast_one]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq
      (Real.exp_log (InfinitePlace.pos_iff.mpr (u : Kˣ).ne_zero))
  have ht_cancel : t ^ d⁻¹ * (t⁻¹) ^ d⁻¹ = 1 := by
    rw [← Real.mul_rpow ht0.le (inv_nonneg.mpr ht0.le), mul_inv_cancel₀ ht0.ne', Real.one_rpow]
  have hc_ge : 1 ≤ c * max 1 c⁻¹ :=
    (mul_inv_cancel₀ hc.ne').symm.trans_le (mul_le_mul_of_nonneg_left (le_max_right 1 c⁻¹) hc.le)
  have hw_le : w ((u : Kˣ) : K) ≤ ‖mixedEmbedding K ((u : Kˣ) : K)‖ := by
    rw [← mixedEmbedding.normAtPlace_apply, mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (f := fun v : InfinitePlace K ↦ normAtPlace v _) (Finset.mem_univ w)
  calc Real.exp (((j + 1 : ℕ) : ℝ))
      ≤ (t ^ d⁻¹ * (t⁻¹) ^ d⁻¹) * (c * max 1 c⁻¹) * Real.exp (((j + 1 : ℕ) : ℝ)) := by
        simpa only [ht_cancel, one_mul] using mul_le_mul_of_nonneg_right hc_ge (Real.exp_pos _).le
    _ = t ^ d⁻¹ * (c * ((t⁻¹) ^ d⁻¹ * max 1 c⁻¹ * Real.exp (((j + 1 : ℕ) : ℝ)))) := by ring
    _ ≤ t ^ d⁻¹ * (c * ‖mixedEmbedding K ((u : Kˣ) : K)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp_lt.le.trans hw_le) hc.le)
          htd_pos.le
    _ ≤ ‖(t ^ d⁻¹) • (a * mixedEmbedding K ((u : Kˣ) : K))‖ := by
        rw [_root_.norm_smul, Real.norm_of_nonneg htd_pos.le]
        exact mul_le_mul_of_nonneg_left (ha _) htd_pos.le

/-- **Uniform small-`t` bound for `sLocalUnitTheta` on compact subsets `E ⊆ (𝔸_{K, S}ˣ)¹`**. -/
theorem exists_sLocalUnitTheta_small_t_bound {E : Set (sLocalIdeleNormOne K S)}
    (hE : IsCompact E) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n), ∀ g₁ ∈ E, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ * t ^ (ε / 2) ≤
        C * (levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f) := by
  classical
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨L₁, hL₁, hfin_log⟩ := exists_log_finitePlace_le_of_isCompact hE n
  obtain ⟨C_u, hC_u, hcard_u⟩ := exists_card_sUnit_log_le K S hL₁
  let r : ℕ := NumberField.Units.rank K + S.card
  obtain ⟨C_log, hC_log, hlog_bound⟩ := exists_one_add_log_inv_pow_le r (half_pos hε)
  let S_exp : ℝ := (∑' j : ℕ, Real.exp (-(j : ℝ))) + ∑' j : ℕ, (j : ℝ) ^ r * Real.exp (-(j : ℝ))
  have hS_exp_nn : 0 ≤ S_exp := add_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    (tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
  let B_c : ℝ := Real.log (max 1 c⁻¹) + 2
  have hlog_c_nn : 0 ≤ Real.log (max 1 c⁻¹) := Real.log_nonneg (le_max_left 1 c⁻¹)
  have hBc_ge_one : 1 ≤ B_c := by dsimp only [B_c]; linarith
  let C_tot : ℝ := C_u * ((2 : ℝ) ^ r * S_exp) * B_c ^ r * C_log
  refine ⟨C_tot, mul_nonneg (mul_nonneg (mul_nonneg hC_u (mul_nonneg (pow_nonneg zero_le_two r)
    hS_exp_nn)) (pow_nonneg (zero_le_one.trans hBc_ge_one) r)) hC_log,
    fun f g₁ hg₁ t ht0 ht1 ↦ ?_⟩
  have hd_ge_one : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  set R₀ : ℝ := (Module.finrank ℚ K : ℝ)⁻¹ * Real.log t⁻¹ + Real.log (max 1 c⁻¹) + 1
  have hlog_t_nn : 0 ≤ Real.log t⁻¹ := Real.log_nonneg ((one_le_inv₀ ht0).mpr ht1)
  have hR₀_nn : 0 ≤ R₀ := add_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    hlog_t_nn) hlog_c_nn) zero_le_one
  set P : ℝ := levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f
  have hP_nn : 0 ≤ P :=
    add_nonneg (levelSchwartzSeminorm_nonneg n 0 f) (levelSchwartzSeminorm_nonneg n 1 f)
  let cumul (k : ℕ) : Set (SUnitG K S) :=
    {u | (∀ w : InfinitePlace K, Real.log (w ((u : Kˣ) : K)) ≤ R₀ + (k : ℝ)) ∧
      (∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) ≤ L₁)}
  have hcumul_fin (k : ℕ) := hcard_u (R₀ + (k : ℝ)) (add_nonneg hR₀_nn (Nat.cast_nonneg k))
  let supLog (u : SUnitG K S) : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun w : InfinitePlace K ↦ Real.log (w ((u : Kˣ) : K))
  let idx (u : SUnitG K S) : ℕ := Nat.ceil (max 0 (supLog u - R₀))
  let g_term (u : SUnitG K S) : ℝ :=
    ‖sLocalUnitSummand K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1) u‖
  have htsum_bound : ∑' u, g_term u ≤ C_u * P * ((2 : ℝ) ^ r * S_exp * (1 + R₀) ^ r) := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun J ↦ ?_
    let J' := J.filter fun u : SUnitG K S ↦
      ∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) ≤ L₁
    have hJ_eq : ∑ u ∈ J, g_term u = ∑ u ∈ J', g_term u := by
      refine (Finset.sum_filter_of_ne fun u _ hne ↦ ?_).symm
      by_contra hnot; apply hne; dsimp only [g_term]
      rw [sLocalUnitSummand_section_mul, coe_posRealOfPos ht0,
        (mem_sLocalSchwartzLevel_iff.mp f.2).1 _ fun hball ↦ hnot (hfin_log g₁ hg₁ u hball),
        zero_apply, norm_zero]
    let N : ℕ := J'.sup idx + 1
    rw [hJ_eq, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range N)
      (fun u hu ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hu))) g_term]
    refine ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (sum_range_one_add_pow_mul_exp_neg_le r hR₀_nn N)
        (mul_nonneg hC_u hP_nn))
    have hpt : ∀ u ∈ J'.filter (fun u ↦ idx u = k), g_term u ≤ P * Real.exp (-(k : ℝ)) := by
      intro u hu; have hidx : idx u = k := (Finset.mem_filter.mp hu).2
      dsimp only [g_term]; rw [sLocalUnitSummand_section_mul, coe_posRealOfPos ht0]
      cases k with
      | zero =>
        rw [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
        exact (SchwartzMap.norm_le_seminorm ℝ _ _).trans
          ((seminorm_toFun_le_levelSchwartzSeminorm 0 f _).trans
            (le_add_of_nonneg_right (levelSchwartzSeminorm_nonneg n 1 f)))
      | succ j =>
        have hgt : R₀ + (j : ℝ) < supLog u := by
          by_contra hle
          have hsub : supLog u - R₀ ≤ (j : ℝ) := by linarith [not_lt.mp hle]
          have hc_le : idx u ≤ j := Nat.ceil_le.mpr (max_le (Nat.cast_nonneg j) hsub)
          omega
        obtain ⟨w, _, hw⟩ := (Finset.lt_sup'_iff (H := Finset.univ_nonempty)).mp hgt
        rw [Real.exp_neg, le_mul_inv_iff₀' (Real.exp_pos _)]
        have hexp_le := exp_le_scaled_mixed_norm hc ht0 (fun x ↦ ((hbounds g₁ hg₁).2.2 x).1) hw
        have hsem1 := (SchwartzMap.norm_pow_mul_le_seminorm ℝ
          (f.1.toFun (finAct g₁.1 ((u : Kˣ) : K))) 1 ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) •
            (archAct g₁.1 * mixedEmbedding K ((u : Kˣ) : K)))).trans
          (seminorm_toFun_le_levelSchwartzSeminorm 1 f _)
        rw [pow_one] at hsem1
        exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans
          (hsem1.trans (le_add_of_nonneg_left (levelSchwartzSeminorm_nonneg n 0 f)))
    have hsub_k : ((J'.filter fun u ↦ idx u = k : Finset _) : Set (SUnitG K S)) ⊆ cumul k := by
      intro u hu; obtain ⟨huJ', rfl⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      refine ⟨fun w ↦ ?_, (Finset.mem_filter.mp huJ').2⟩
      have hw_le := Finset.le_sup' (f := fun v : InfinitePlace K ↦ Real.log (v ((u : Kˣ) : K)))
        (Finset.mem_univ w)
      linarith [(le_max_right 0 (supLog u - R₀)).trans (Nat.le_ceil _)]
    have hcard_k : (((J'.filter fun u ↦ idx u = k).card : ℝ)) ≤ C_u * (1 + R₀ + (k : ℝ)) ^ r :=
      (show (((J'.filter fun u ↦ idx u = k).card : ℝ)) ≤ ((cumul k).ncard : ℝ) by
        exact_mod_cast (ncard_coe_finset _).symm.trans_le
          (ncard_le_ncard hsub_k (hcumul_fin k).1)).trans ((hcumul_fin k).2.trans_eq (by ring))
    exact ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hcard_k (mul_nonneg hP_nn (Real.exp_pos _).le)).trans_eq
        (by ring))
  have h1R₀_le : 1 + R₀ ≤ B_c * (1 + Real.log t⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_right
      ((inv_le_one_of_one_le₀ hd_ge_one).trans hBc_ge_one) hlog_t_nn
    dsimp only [R₀, B_c] at hmul ⊢; linarith
  have hpow_R₀ : (1 + R₀) ^ r ≤ B_c ^ r * (C_log * t ^ (-(ε / 2))) :=
    (pow_le_pow_left₀ (by linarith) h1R₀_le r).trans ((mul_pow B_c _ r).trans_le
      (mul_le_mul_of_nonneg_left (hlog_bound t ht0 ht1)
        (pow_nonneg (zero_le_one.trans hBc_ge_one) r)))
  calc ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ * t ^ (ε / 2)
      ≤ (C_u * P * ((2 : ℝ) ^ r * S_exp * (1 + R₀) ^ r)) * t ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right
          ((norm_tsum_le_tsum_norm (summable_norm_sLocalUnitSummand K S f.1 _)).trans htsum_bound)
          (Real.rpow_nonneg ht0.le _)
    _ ≤ (C_u * P * ((2 : ℝ) ^ r * S_exp * (B_c ^ r * (C_log * t ^ (-(ε / 2)))))) * t ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_R₀
          (mul_nonneg (pow_nonneg zero_le_two r) hS_exp_nn)) (mul_nonneg hC_u hP_nn))
          (Real.rpow_nonneg ht0.le _)
    _ = C_tot * P * (t ^ (-(ε / 2)) * t ^ (ε / 2)) := by dsimp only [C_tot]; ring
    _ = C_tot * P := by rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]

variable (K S) in
/-- **Global uniform small-`t` bound for `sLocalUnitTheta` on `SLocalSchwartzLevel K S n`**. -/
theorem exists_sLocalUnitTheta_level_small_t_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S) (t : ℝ),
      0 < t → t ≤ 1 →
      ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ * t ^ (ε / 2) ≤
        C * (levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f) := by
  obtain ⟨E, hEcomp, _, _, hEcover⟩ := exists_isCompact_sLocalIdeleNormOne_sUnit_cover K S
  obtain ⟨C, hC, hbound⟩ := exists_sLocalUnitTheta_small_t_bound hEcomp n hε
  refine ⟨C, hC, fun f g₁ t ht0 ht1 ↦ ?_⟩; obtain ⟨u, huE⟩ := hEcover g₁
  rw [sLocalUnitTheta_section_sUnit_shift f.1 u g₁ t]
  exact hbound f (sUnitNormOneEmbedding K S u * g₁) huE t ht0 ht1

/-! ### Section 4: Mellin `L¹`-integrability and global `|g|_{K, S}^ε` growth bounds -/

variable (K S) in
/-- Uniform Mellin `L¹`-integrability and level-seminorm bound on `(0, ∞)` for `sLocalUnitTheta`
along every ray `s(x) g₁` (`g₁ ∈ (𝔸_{K, S}ˣ)¹`). -/
theorem exists_sLocalUnitTheta_level_integral_Ioi_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S),
      IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) •
        sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ),
        ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ * x ^ (ε - 1) ≤
        C * (levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f +
          levelSchwartzSeminorm K S n
            ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f) := by
  set N : ℕ := Nat.floor ε + 1
  have hN : ε < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one ε
  have hδε : ε / 2 < ε := half_lt_self hε
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_sLocalUnitTheta_level_small_t_bound K S n hε
  obtain ⟨C₂, hC₂, hlarge⟩ := exists_sLocalUnitTheta_level_large_t_bound K S n N
  refine ⟨max (C₁ / (ε - ε / 2)) (C₂ / ((N : ℝ) - ε)),
    le_max_of_le_left (div_nonneg hC₁ (sub_pos.mpr hδε).le), fun f g₁ ↦ ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1))
      (volume.restrict (Ioi 0)) :=
    (continuousOn_sLocalUnitTheta_section f g₁).aestronglyMeasurable measurableSet_Ioi
  have hsm : ∀ x ∈ Ioc (0 : ℝ) 1,
      ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ ≤
        (C₁ * (levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f)) *
          x ^ (-(ε / 2)) := fun x hx ↦ by
    rw [Real.rpow_neg hx.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx.1 _)]
    exact hsmall f g₁ x hx.1 hx.2
  have hlg : ∀ x ∈ Ioi (1 : ℝ),
      ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ ≤
        (C₂ * levelSchwartzSeminorm K S n
          ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f) * x ^ (-(N : ℝ)) :=
    fun x hx ↦ hlarge f g₁ x (mem_Ioi.mp hx).le
  refine ⟨integrableOn_Ioi_rpow_sub_one_of_rpow_bounds one_pos hδε hN hmeas hsm hlg, ?_⟩
  have hint_le :=
    setIntegral_Ioi_norm_mul_rpow_sub_one_le_of_rpow_bounds one_pos hδε hN hmeas hsm hlg
  rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one,
    show N + 1 = Nat.floor ε + 2 by omega] at hint_le
  set pA : ℝ := levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f
  set pB : ℝ := levelSchwartzSeminorm K S n
    ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f
  have hpA : 0 ≤ pA :=
    add_nonneg (levelSchwartzSeminorm_nonneg n 0 f) (levelSchwartzSeminorm_nonneg n 1 f)
  have hpB : 0 ≤ pB := levelSchwartzSeminorm_nonneg n _ f
  exact (hint_le.trans_eq (by ring : C₁ * pA / (ε - ε / 2) + C₂ * pB / ((N : ℝ) - ε) =
    (C₁ / (ε - ε / 2)) * pA + (C₂ / ((N : ℝ) - ε)) * pB)).trans
    ((add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hpA)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hpB)).trans_eq (by ring))

private lemma norm_sLocalUnitThetaChar_mul_rpow_le_of_forall
    (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ) (f : SLocalSchwartz K S) {ε C : ℝ}
    (hbound : ∀ g : SLocalIdeleGroup K S,
      ‖sLocalUnitTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C)
    (g : SLocalIdeleGroup K S) :
    ‖sLocalUnitThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C := by
  set t : ℝ≥0ˣ := sLocalIdeleNorm K S g
  have hpow_pos : 0 < ((t : ℝ≥0) : ℝ) ^ ε := Real.rpow_pos_of_pos (sLocalIdeleNorm_pos g) ε
  refine (le_div_iff₀ hpow_pos).mp
    (norm_sLocalUnitThetaChar_le_of_forall_le K S ω f (t := t) (fun g₁ ↦ ?_) rfl)
  rw [le_div_iff₀ hpow_pos]
  have hnorm : sLocalIdeleNorm K S (sLocalNormSection K S t * g₁.1) = t := by
    rw [map_mul, sLocalIdeleNorm_sLocalNormSection, mem_sLocalIdeleNormOne_iff.mp g₁.2, mul_one]
  simpa only [hnorm] using hbound (sLocalNormSection K S t * g₁.1)

private lemma isBigO_rpow_of_forall_le {Φ : SLocalIdeleGroup K S → ℂ} {ε C : ℝ}
    (hC : ∀ g : SLocalIdeleGroup K S, ‖Φ g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) :
    (fun g : SLocalIdeleGroup K S ↦ Φ g * ((((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ))
      =O[comap (fun g ↦ ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)) (𝓝[>] 0)] (fun _ ↦ (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun g ↦ ?_⟩
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (sLocalIdeleNorm_pos g).le _), norm_one, mul_one]
  exact hC g

/-- Global uniform `|g|_{K, S}^ε`-weighted bound over any von Neumann bounded subset
`B ⊆ SLocalSchwartz K S` for both `sLocalUnitTheta` and `sLocalUnitThetaChar`. -/
theorem exists_uniform_bound_sLocalUnitTheta_of_isVonNBounded
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ),
      (∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
        ‖sLocalUnitTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) ∧
      (∀ (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ), ∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
        ‖sLocalUnitThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) := by
  obtain ⟨n, B₀, hB₀, hsub⟩ := isVonNBounded_iff_exists_level.mp hB
  set N : ℕ := Nat.floor ε + 1
  have hN : ε < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one ε
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_sLocalUnitTheta_level_small_t_bound K S n hε
  obtain ⟨C₂, hC₂, hlarge⟩ := exists_sLocalUnitTheta_level_large_t_bound K S n N
  obtain ⟨M₀, hM₀, hB₀_0⟩ := bddAbove_levelSchwartzSeminorm_of_isVonNBounded 0 hB₀
  obtain ⟨M₁, hM₁, hB₀_1⟩ := bddAbove_levelSchwartzSeminorm_of_isVonNBounded 1 hB₀
  obtain ⟨M₂, hM₂, hB₀_2⟩ := bddAbove_levelSchwartzSeminorm_of_isVonNBounded
    ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) hB₀
  let C : ℝ := max (C₁ * (M₀ + M₁)) (C₂ * M₂)
  have htheta : ∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
      ‖sLocalUnitTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C := by
    intro f hfB g; obtain ⟨f₀, hf₀, rfl⟩ := hsub hfB
    set t : ℝ := ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)
    have ht0 : 0 < t := sLocalIdeleNorm_pos g
    let g₁ : sLocalIdeleNormOne K S := (sLocalNormOneProdEquiv K S g).1
    have hg_eq : g = sLocalNormSection K S (posRealOfPos t) * g₁.1 := by
      rw [posRealOfPos_coe, coe_sLocalNormOneProdEquiv_fst, mul_comm, inv_mul_cancel_right]
    rcases le_or_gt t 1 with ht1 | ht1
    · have hrpow : t ^ ε ≤ t ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      rw [hg_eq]; exact (mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)).trans
        (((hsmall f₀ g₁ t ht0 ht1).trans (mul_le_mul_of_nonneg_left
          (add_le_add (hB₀_0 f₀ hf₀) (hB₀_1 f₀ hf₀)) hC₁)).trans (le_max_left _ _))
    · have hpow : t ^ (-(N : ℝ)) * t ^ ε ≤ 1 := by
        rw [← Real.rpow_add ht0]; exact Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
      rw [hg_eq]; exact ((mul_le_mul_of_nonneg_right (hlarge f₀ g₁ t ht1.le)
        (Real.rpow_nonneg ht0.le _)).trans_eq (mul_assoc _ _ _)).trans
        (((mul_le_mul (mul_le_mul_of_nonneg_left (hB₀_2 f₀ hf₀) hC₂) hpow (by positivity)
          (mul_nonneg hC₂ hM₂)).trans_eq (mul_one _)).trans (le_max_right _ _))
  exact ⟨C, le_max_of_le_left (mul_nonneg hC₁ (add_nonneg hM₀ hM₁)), htheta,
    fun ω f hfB g ↦ norm_sLocalUnitThetaChar_mul_rpow_le_of_forall ω f (htheta f hfB) g⟩

/-- Global `|g|_{K, S}^ε`-weighted bound on `sLocalUnitTheta K S f` for every `ε > 0`. -/
theorem sLocalUnitTheta_mul_rpow_le (f : SLocalSchwartz K S) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ g : SLocalIdeleGroup K S,
      ‖sLocalUnitTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C := by
  obtain ⟨C, hC, h1, _⟩ :=
    exists_uniform_bound_sLocalUnitTheta_of_isVonNBounded (Bornology.isVonNBounded_singleton f) hε
  exact ⟨C, hC, h1 f (mem_singleton f)⟩

/-- Asymptotic growth bound `Θ^×_{K, S}(f)(g) * |g|_{K, S}^ε = O(1)` along `|g|_{K, S} → 0⁺`. -/
theorem sLocalUnitTheta_mul_rpow_isBigO (f : SLocalSchwartz K S) {ε : ℝ} (hε : 0 < ε) :
    (fun g : SLocalIdeleGroup K S ↦
      sLocalUnitTheta K S f g * ((((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ))
      =O[Filter.comap (fun g ↦ ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)) (𝓝[>] 0)]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨_, _, hC⟩ := sLocalUnitTheta_mul_rpow_le f hε; exact isBigO_rpow_of_forall_le hC

/-- Global `|g|_{K, S}^ε`-weighted bound on `sLocalUnitThetaChar K S ω f` for every `ε > 0`. -/
theorem sLocalUnitThetaChar_mul_rpow_le (f : SLocalSchwartz K S)
    (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ g : SLocalIdeleGroup K S,
      ‖sLocalUnitThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C := by
  obtain ⟨C, hC, hbound⟩ := sLocalUnitTheta_mul_rpow_le f hε
  exact ⟨C, hC, fun g ↦ norm_sLocalUnitThetaChar_mul_rpow_le_of_forall ω f hbound g⟩

/-- Asymptotic growth bound `Θ^×_{K, S, ω}(f)(g) * |g|_{K, S}^ε = O(1)` along `|g|_{K, S} → 0⁺`. -/
theorem sLocalUnitThetaChar_mul_rpow_isBigO (f : SLocalSchwartz K S)
    (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ) {ε : ℝ} (hε : 0 < ε) :
    (fun g : SLocalIdeleGroup K S ↦
      sLocalUnitThetaChar K S ω f g * ((((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ))
      =O[Filter.comap (fun g ↦ ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)) (𝓝[>] 0)]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨_, _, hC⟩ := sLocalUnitThetaChar_mul_rpow_le f ω hε; exact isBigO_rpow_of_forall_le hC

/-- Threshold-uniform growth bound on any von Neumann bounded subset `B ⊆ SLocalSchwartz K S`. -/
theorem exists_threshold_bound_sLocalUnitTheta_of_isVonNBounded
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      (∀ f ∈ B, ∀ g : SLocalIdeleGroup K S, ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) < T →
        ‖sLocalUnitTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) ∧
      (∀ (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ), ∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
        ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) < T →
        ‖sLocalUnitThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) := by
  obtain ⟨C, hC, h1, h2⟩ := exists_uniform_bound_sLocalUnitTheta_of_isVonNBounded hB hε
  exact ⟨1, one_pos, C, hC, fun f hf g _ ↦ h1 f hf g, fun ω f hf g _ ↦ h2 ω f hf g⟩

/-- Unit-threshold (`|g|_{K, S} < 1`) uniform growth bound on any von Neumann bounded subset
`B ⊆ SLocalSchwartz K S`. -/
theorem exists_uniform_bound_sLocalUnitTheta_lt_one_of_isVonNBounded
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ),
      (∀ f ∈ B, ∀ g : SLocalIdeleGroup K S, ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) < 1 →
        ‖sLocalUnitTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) ∧
      (∀ (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ), ∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
        ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) < 1 →
        ‖sLocalUnitThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) := by
  obtain ⟨C, hC, h1, h2⟩ := exists_uniform_bound_sLocalUnitTheta_of_isVonNBounded hB hε
  exact ⟨C, hC, fun f hf g _ ↦ h1 f hf g, fun ω f hf g _ ↦ h2 ω f hf g⟩

/-! ### Section 5: Non-vacuity witness on `ℚ` with `S = ∅` -/

/-- **Non-vacuity on `ℚ` with `S = ∅`**: `sLocalUnitTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1` has
strictly positive real part (hence is nonzero), and the global `|g|^{1/2}`-weighted bound holds for
both `sLocalUnitTheta` and `sLocalUnitThetaChar` with a strictly positive constant `C > 0`. -/
theorem rat_empty_unitTheta_nonvacuity :
    0 < (sLocalUnitTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1).re ∧
      sLocalUnitTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 ≠ 0 ∧
      ∃ C > (0 : ℝ),
        (∀ g : SLocalIdeleGroup ℚ ∅, ‖sLocalUnitTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) g‖ *
          ((sLocalIdeleNorm ℚ ∅ g : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) ≤ C) ∧
        (∀ (ω : SLocalNormOneClassGroup ℚ ∅ →ₜ* ℂˣ) (g : SLocalIdeleGroup ℚ ∅),
          ‖sLocalUnitThetaChar ℚ ∅ ω (gaussianSLocalSchwartz ℚ ∅) g‖ *
            ((sLocalIdeleNorm ℚ ∅ g : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) ≤ C) := by
  have hre_pos (u : SUnitG ℚ ∅) :
      0 < (sLocalUnitSummand ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 u).re := by
    have hmem : finAct (1 : SLocalIdeleGroup ℚ ∅) ((u : ℚˣ) : ℚ) ∈ sLocalCompactSubgroup ℚ ∅ 0 :=
      fun v ↦ (Finset.notMem_empty v.1 v.2).elim
    have hy : (gaussianSLocalSchwartz ℚ ∅).toFun (finAct 1 ((u : ℚˣ) : ℚ)) =
        TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one) := by
      change (if finAct (1 : SLocalIdeleGroup ℚ ∅) ((u : ℚˣ) : ℚ) ∈
        sLocalCompactSubgroup ℚ ∅ 0 then _ else 0) = _; exact ite_eq_left hmem
    rw [sLocalUnitSummand, SLocalSchwartz.evalAt_apply, hy,
      TauCeti.LFunctions.archGaussianSchwartz_apply]
    exact TauCeti.LFunctions.archGaussian_re_pos _ _
  have hsum := summable_sLocalUnitSummand ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1
  have hre_eq : (sLocalUnitTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1).re =
      ∑' u : SUnitG ℚ ∅, (sLocalUnitSummand ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 u).re :=
    Complex.reCLM.map_tsum hsum
  have hpos : 0 < (sLocalUnitTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1).re :=
    hre_eq ▸ (hre_pos 1).trans_le ((Complex.reCLM.summable hsum).le_tsum 1 fun u _ ↦ (hre_pos u).le)
  have hne : sLocalUnitTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 ≠ 0 :=
    fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨C, _, h1, h2⟩ := exists_uniform_bound_sLocalUnitTheta_of_isVonNBounded
    (Bornology.isVonNBounded_singleton (gaussianSLocalSchwartz ℚ ∅)) (by norm_num : (0 : ℝ) < 1 / 2)
  have hCpos : 0 < C := by
    have hval := h1 (gaussianSLocalSchwartz ℚ ∅) rfl 1
    rw [map_one, Units.val_one, NNReal.coe_one, Real.one_rpow, mul_one] at hval
    exact (norm_pos_iff.mpr hne).trans_le hval
  exact ⟨hpos, hne, C, hCpos, h1 (gaussianSLocalSchwartz ℚ ∅) rfl,
    fun ω g ↦ h2 ω (gaussianSLocalSchwartz ℚ ∅) rfl g⟩

end NumberField.AdelicTheta.Sec243
