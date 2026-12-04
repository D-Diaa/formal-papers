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

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The `S`-Local Adelic Theta Function and Its Analytic Properties

For a number field `K`, a finite set `S` of finite places of `K`, and an `S`-local
Schwartz–Bruhat function `f : SLocalSchwartz K S`, this module defines the `S`-local adelic
theta function
$$\Phi_{K, S}(f)(g) = |g|_{K, S} \sum_{\alpha \in \mathcal{O}_{K, S} \setminus \{0\}}
f(g_\infty \alpha, g_S \alpha)$$
(`sLocalAdelicTheta`), its descent to the `S`-local idele class group `J_{K, S}`
(`sLocalAdelicThetaClass`), and its character-twisted / `ω`-isotypic average
$$\Phi_{K, S, \omega}(f)(g) = \int_{J_{K, S}^1} \Phi_{K, S}(f)(h g) \omega(h)\, d\mu_{K, S, 1}(h)$$
(`sLocalAdelicThetaChar`).

## Main declarations

- **Level seminorms**: `levelSchwartzSeminorm`, `levelSchwartzSeminorm_nonneg`,
  `seminorm_toFun_le_levelSchwartzSeminorm`, `continuous_levelSchwartzSeminorm`,
  `bddAbove_levelSchwartzSeminorm_of_isVonNBounded`.
- **Theta definitions, convergence, invariance, descent, and character twist**:
  `sLocalThetaSummand`, `sLocalThetaRaw`, `sLocalAdelicTheta`,
  `summable_norm_sLocalThetaSummand`, `summable_sLocalThetaSummand`,
  `sLocalAdelicTheta_zero`, `sLocalAdelicTheta_add`, `sLocalAdelicTheta_smul`,
  `sLocalAdelicTheta_sub`, `sLocalAdelicTheta_sUnitEmbedding_mul`,
  `sLocalAdelicThetaClass`, `sLocalAdelicThetaClass_mk`,
  `sLocalAdelicThetaClass_zero`, `sLocalAdelicThetaClass_add`,
  `sLocalAdelicThetaClass_smul`, `sLocalAdelicThetaClass_sub`,
  `sLocalAdelicThetaChar`, `sLocalAdelicThetaChar_sUnitEmbedding_mul`,
  `norm_sLocalAdelicThetaChar_eq_section`, `norm_sLocalAdelicThetaChar_le_of_forall_le`.
- **Uniform bounds, continuity, and Euler differentiation**:
  `exists_sLocalAdelicTheta_small_t_bound`, `exists_sLocalAdelicTheta_large_t_bound`,
  `exists_sLocalAdelicTheta_level_small_t_bound`,
  `exists_sLocalAdelicTheta_level_large_t_bound`,
  `continuous_sLocalAdelicTheta`, `continuous_sLocalAdelicThetaClass`,
  `hasDerivAt_sLocalAdelicTheta_section`.
- **Non-vacuity on `ℚ` with `S = ∅`**:
  `sLocalAdelicTheta_rat_gaussian_pos`, `sLocalAdelicThetaChar_rat_gaussian_ne_zero`.

## Source correspondence

Reusable `S`-local adelic theta function infrastructure covering convergence, `S`-unit
invariance, descent to the `S`-local idele class group, character-twisted averaging, uniform
small-`t` and large-`t` polynomial decay estimates, continuity, and radial Euler differentiation.
-/

public section
noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Topology
open scoped NNReal SchwartzMap

namespace NumberField.AdelicTheta.Sec243

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Level seminorms on `SLocalSchwartzLevel K S n` -/

section LevelSeminorms

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The level-`n` sup-sum Schwartz seminorm of order `(k, 0)` on `SLocalSchwartzLevel K S n`,
summing `SchwartzMap.seminorm ℝ k 0` over the finitely many coset representatives in
`SLocalFinQuot K S n`. -/
def levelSchwartzSeminorm (n k : ℕ) (f : SLocalSchwartzLevel K S n) : ℝ :=
  ∑ q ∈ (Set.finite_univ : (Set.univ : Set (SLocalFinQuot K S n)).Finite).toFinset,
    SchwartzMap.seminorm ℝ k 0 (f.1.toFun (sLocalFinQuotRep K S n q))

/-- Definitional formula for `levelSchwartzSeminorm`. -/
theorem levelSchwartzSeminorm_def (n k : ℕ) (f : SLocalSchwartzLevel K S n) :
    levelSchwartzSeminorm K S n k f =
      ∑ q ∈ (Set.finite_univ : (Set.univ : Set (SLocalFinQuot K S n)).Finite).toFinset,
        SchwartzMap.seminorm ℝ k 0 (f.1.toFun (sLocalFinQuotRep K S n q)) := by
  rw [levelSchwartzSeminorm]

/-- `levelSchwartzSeminorm` vanishes at `0`. -/
@[simp]
theorem levelSchwartzSeminorm_zero (n k : ℕ) :
    levelSchwartzSeminorm K S n k 0 = 0 := by
  rw [levelSchwartzSeminorm]
  exact Finset.sum_eq_zero fun q _ ↦ by
    change SchwartzMap.seminorm ℝ k 0 (0 : 𝓢(mixedSpace K, ℂ)) = 0
    simp

variable {K S}

private lemma level_toFun_eq_rep_or_zero {n : ℕ} (f : SLocalSchwartzLevel K S n)
    (y : SLocalFiniteRing K S) :
    (∃ q : SLocalFinQuot K S n, f.1.toFun y = f.1.toFun (sLocalFinQuotRep K S n q)) ∨
      f.1.toFun y = 0 := by
  by_cases hy : y ∈ sLocalCompactBall K S n
  · let q : SLocalFinQuot K S n := ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩
    have hdiff : -y + sLocalFinQuotRep K S n q ∈ sLocalCompactSubgroup K S n :=
      QuotientAddGroup.eq.mp (mk_sLocalFinQuotRep K S n q).symm
    refine Or.inl ⟨q, ?_⟩
    rw [show sLocalFinQuotRep K S n q = y + (-y + sLocalFinQuotRep K S n q) by abel,
      f.2.2 y _ hdiff]
  · exact Or.inr (f.2.1 y hy)

/-- `levelSchwartzSeminorm` is always nonnegative. -/
theorem levelSchwartzSeminorm_nonneg (n k : ℕ) (f : SLocalSchwartzLevel K S n) :
    0 ≤ levelSchwartzSeminorm K S n k f :=
  Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _

/-- Every finite-place evaluation `f.1.toFun y` has its `(k, 0)` Schwartz seminorm dominated by
`levelSchwartzSeminorm K S n k f`. -/
theorem seminorm_toFun_le_levelSchwartzSeminorm {n : ℕ} (k : ℕ)
    (f : SLocalSchwartzLevel K S n) (y : SLocalFiniteRing K S) :
    SchwartzMap.seminorm ℝ k 0 (f.1.toFun y) ≤ levelSchwartzSeminorm K S n k f := by
  rcases level_toFun_eq_rep_or_zero f y with ⟨q, hEq⟩ | h0
  · rw [hEq, levelSchwartzSeminorm]
    exact Finset.single_le_sum
      (fun q' _ ↦ apply_nonneg (SchwartzMap.seminorm ℝ k 0)
        (f.1.toFun (sLocalFinQuotRep K S n q')))
      ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ q))
  · rw [h0, map_zero]
    exact levelSchwartzSeminorm_nonneg n k f

/-- `levelSchwartzSeminorm K S n k` is continuous on `SLocalSchwartzLevel K S n`. -/
theorem continuous_levelSchwartzSeminorm (n k : ℕ) :
    Continuous (levelSchwartzSeminorm K S n k) := by
  refine continuous_finsetSum _ fun q _ ↦ ?_
  have hsem : Continuous (SchwartzMap.seminorm ℝ k 0 : 𝓢(mixedSpace K, ℂ) → ℝ) :=
    (schwartz_withSeminorms ℝ (mixedSpace K) ℂ).continuous_seminorm (k, 0)
  have heval : Continuous (fun f : SLocalSchwartzLevel K S n ↦
      f.1.toFun (sLocalFinQuotRep K S n q)) :=
    (sLocalEvalFiniteCLM K S (sLocalFinQuotRep K S n q)).continuous.comp continuous_subtype_val
  exact hsem.comp heval

/-- On any von Neumann bounded subset `B₀ ⊆ SLocalSchwartzLevel K S n`, the level seminorm
`levelSchwartzSeminorm K S n k` is uniformly bounded by a nonnegative constant. -/
theorem bddAbove_levelSchwartzSeminorm_of_isVonNBounded {n : ℕ} (k : ℕ)
    {B₀ : Set (SLocalSchwartzLevel K S n)} (hB₀ : Bornology.IsVonNBounded ℂ B₀) :
    ∃ C ≥ 0, ∀ f ∈ B₀, levelSchwartzSeminorm K S n k f ≤ C :=
  bddAbove_image_of_isCompact_closure (isCompact_closure_of_isVonNBounded_level hB₀)
    (continuous_levelSchwartzSeminorm n k)

end LevelSeminorms

/-! ### Section 2: Definitions, convergence, linearity, and `𝒪_{K, S}ˣ`-invariance -/

section ThetaDefinitions

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The individual nonzero `S`-integer summand of the `S`-local adelic theta series. -/
def sLocalThetaSummand (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S)
    (α : {α : SIntegers K S // α ≠ 0}) : ℂ :=
  f.evalAt
    (InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1 *
      NumberField.mixedEmbedding K (α.1 : K))
    (fun v : S ↦ (g : SLocalAdeleRing K S).2 v *
      algebraMap K (v.1.adicCompletion K) (α.1 : K))

/-- The raw `S`-local theta series `∑_{α ∈ 𝒪_{K, S} \ {0}} f(g_∞ α, g_S α)` without the
`|g|_{K, S}` normalization factor. -/
def sLocalThetaRaw (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) : ℂ :=
  ∑' α : {α : SIntegers K S // α ≠ 0}, sLocalThetaSummand K S f g α

/-- The normalized `S`-local adelic theta function
`Φ_{K, S}(f)(g) = |g|_{K, S} ∑_{α ∈ 𝒪_{K, S} \ {0}} f(g_∞ α, g_S α)`. -/
def sLocalAdelicTheta (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) : ℂ :=
  (((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) : ℂ) * sLocalThetaRaw K S f g

private lemma sLocalThetaSummand_section_mul (f : SLocalSchwartz K S) (t : ℝ≥0ˣ)
    (g₁ : sLocalIdeleNormOne K S) (α : {α : SIntegers K S // α ≠ 0}) :
    sLocalThetaSummand K S f (sLocalNormSection K S t * g₁.1) α =
      f.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
          algebraMap K (v.1.adicCompletion K) (α.1 : K))
        ((((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
          (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
            NumberField.mixedEmbedding K (α.1 : K))) := by
  rw [sLocalThetaSummand, SLocalSchwartz.evalAt_apply]
  have hfst : InfiniteAdeleRing.ringEquiv_mixedSpace K
        (((sLocalNormSection K S t * g₁.1 : SLocalIdeleGroup K S) : SLocalAdeleRing K S).1) *
      NumberField.mixedEmbedding K (α.1 : K) =
      (((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
          NumberField.mixedEmbedding K (α.1 : K)) := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((sLocalNormSection K S t : SLocalAdeleRing K S).1 *
          (g₁.1 : SLocalAdeleRing K S).1) * _ = _
    rw [ringEquiv_mixedSpace_sLocalNormSection_mul, smul_mul_assoc]
  have hsnd : (fun v : S ↦
        (((sLocalNormSection K S t * g₁.1 : SLocalIdeleGroup K S) : SLocalAdeleRing K S).2 v) *
          algebraMap K (v.1.adicCompletion K) (α.1 : K)) =
      fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) (α.1 : K) := by
    funext v
    change (sLocalNormSection K S t : SLocalAdeleRing K S).2 v *
        (g₁.1 : SLocalAdeleRing K S).2 v * _ = _
    rw [sLocalNormSection_snd_apply, one_mul]
  rw [hfst, hsnd]

private lemma sLocalIdeleNorm_section_mul (t : ℝ≥0ˣ) (g₁ : sLocalIdeleNormOne K S) :
    sLocalIdeleNorm K S (sLocalNormSection K S t * g₁.1) = t := by
  rw [map_mul, sLocalIdeleNorm_sLocalNormSection, mem_sLocalIdeleNormOne_iff.mp g₁.2, mul_one]

private lemma eq_section_mul_normOne (g : SLocalIdeleGroup K S) :
    g = sLocalNormSection K S (sLocalIdeleNorm K S g) * (sLocalNormOneProdEquiv K S g).1.1 := by
  rw [coe_sLocalNormOneProdEquiv_fst, mul_comm, inv_mul_cancel_right]

private def sBoundedToSInteger (M : ℕ)
    (α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0}) :
    {α : SIntegers K S // α ≠ 0} :=
  ⟨⟨α.1, (mem_sIntegerBoundedSet_iff.mp α.2.1).1⟩, fun h0 ↦ α.2.2 (congrArg Subtype.val h0)⟩

private lemma sBoundedToSInteger_injective (M : ℕ) :
    Function.Injective (sBoundedToSInteger K S M) := fun _ _ h ↦
  Subtype.ext (congrArg (fun x : {α : SIntegers K S // α ≠ 0} ↦ (x.1 : K)) h)

private lemma sLocalThetaSummand_eq_zero_of_not_mem_bounded {n M : ℕ}
    (f : SLocalSchwartzLevel K S n) (t : ℝ≥0ˣ) (g₁ : sLocalIdeleNormOne K S)
    (hM : ∀ α : K, α ∈ SIntegers K S →
      (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) α) ∈ sLocalCompactBall K S n →
      α ∈ sIntegerBoundedSet K S M)
    (α : {α : SIntegers K S // α ≠ 0})
    (hnot : (α.1 : K) ∉ sIntegerBoundedSet K S M) :
    sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1) α = 0 := by
  rw [sLocalThetaSummand_section_mul]
  have hnotBall : (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
      algebraMap K (v.1.adicCompletion K) (α.1 : K)) ∉ sLocalCompactBall K S n :=
    fun hball ↦ hnot (hM (α.1 : K) α.1.2 hball)
  rw [f.2.1 _ hnotBall]; rfl

private lemma summable_norm_of_bounded_majorant {n M : ℕ}
    (f : SLocalSchwartzLevel K S n) (t : ℝ≥0ˣ) (g₁ : sLocalIdeleNormOne K S)
    (hM : ∀ α : K, α ∈ SIntegers K S →
      (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) α) ∈ sLocalCompactBall K S n →
      α ∈ sIntegerBoundedSet K S M)
    {u : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ}
    (hu : Summable u)
    (hle : ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
      ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1)
        (sBoundedToSInteger K S M α)‖ ≤ u α) :
    Summable (fun α : {α : SIntegers K S // α ≠ 0} ↦
      ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1) α‖) ∧
    ∑' α : {α : SIntegers K S // α ≠ 0},
      ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1) α‖ ≤ ∑' α, u α := by
  have hsub_sum : Summable (fun α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} ↦
      ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1)
        (sBoundedToSInteger K S M α)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hu
  have hvanish : ∀ α : {α : SIntegers K S // α ≠ 0},
      α ∉ Set.range (sBoundedToSInteger K S M) →
      ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1) α‖ = 0 := by
    intro α hnot
    have hnotM : (α.1 : K) ∉ sIntegerBoundedSet K S M := fun hmem ↦
      hnot ⟨⟨α.1, hmem, fun h0 ↦ α.2 (Subtype.ext h0)⟩, Subtype.ext (Subtype.ext rfl)⟩
    rw [sLocalThetaSummand_eq_zero_of_not_mem_bounded K S f t g₁ hM α hnotM, norm_zero]
  have hsum_all : Summable (fun α : {α : SIntegers K S // α ≠ 0} ↦
      ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1) α‖) := by
    rw [← Function.Injective.summable_iff (sBoundedToSInteger_injective K S M) hvanish]
    exact hsub_sum
  have hsupp : Function.support (fun α : {α : SIntegers K S // α ≠ 0} ↦
      ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1) α‖) ⊆
      Set.range (sBoundedToSInteger K S M) := fun α hα ↦ by
    by_contra hnot; exact hα (hvanish α hnot)
  have htsum_eq : ∑' α : {α : SIntegers K S // α ≠ 0},
        ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1) α‖ =
      ∑' α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
        ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S t * g₁.1)
          (sBoundedToSInteger K S M α)‖ :=
    ((sBoundedToSInteger_injective K S M).tsum_eq hsupp).symm
  exact ⟨hsum_all, htsum_eq ▸ hsub_sum.tsum_le_tsum hle hu⟩

/-- The norms of the `S`-local theta summands are summable for every `f` and `g`. -/
theorem summable_norm_sLocalThetaSummand (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    Summable fun α : {α : SIntegers K S // α ≠ 0} ↦ ‖sLocalThetaSummand K S f g α‖ := by
  obtain ⟨n, hn⟩ := f.exists_level
  let fL : SLocalSchwartzLevel K S n := ⟨f, hn⟩
  let t : ℝ≥0ˣ := sLocalIdeleNorm K S g
  let g₁ : sLocalIdeleNormOne K S := (sLocalNormOneProdEquiv K S g).1
  rw [eq_section_mul_normOne K S g]
  have hE : IsCompact ({g₁} : Set (sLocalIdeleNormOne K S)) := isCompact_singleton
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨M, hM⟩ := exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne hE n
  have htpos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  obtain ⟨u, hu_sum, hu_nonneg, hu_bound⟩ :=
    exists_sInteger_schwartz_weierstrass_majorant S M hc htpos
  have ha := (hbounds g₁ (Set.mem_singleton g₁)).2.2
  have hle : ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
      ‖sLocalThetaSummand K S fL.1 (sLocalNormSection K S t * g₁.1)
        (sBoundedToSInteger K S M α)‖ ≤
      levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) fL * u α := fun α ↦ by
    rw [sLocalThetaSummand_section_mul]
    have h1 := hu_bound (fL.1.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
      algebraMap K (v.1.adicCompletion K) α.1))
      (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1)
      (fun x ↦ (ha x).1) le_rfl α
    exact h1.trans (mul_le_mul_of_nonneg_right
      (seminorm_toFun_le_levelSchwartzSeminorm (Module.finrank ℚ K + 1) fL _) (hu_nonneg α))
  exact (summable_norm_of_bounded_majorant K S fL t g₁ (hM g₁ (Set.mem_singleton g₁))
    (hu_sum.mul_left _) hle).1

/-- The `S`-local theta series is unconditionally summable for every `f` and `g`. -/
theorem summable_sLocalThetaSummand (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    Summable (sLocalThetaSummand K S f g) :=
  (summable_norm_sLocalThetaSummand K S f g).of_norm

@[simp]
theorem sLocalAdelicTheta_zero (g : SLocalIdeleGroup K S) :
    sLocalAdelicTheta K S 0 g = 0 := by
  simp [sLocalAdelicTheta, sLocalThetaRaw, sLocalThetaSummand]

/-- `sLocalAdelicTheta` is additive in the Schwartz–Bruhat test function `f`. -/
theorem sLocalAdelicTheta_add (f₁ f₂ : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalAdelicTheta K S (f₁ + f₂) g =
      sLocalAdelicTheta K S f₁ g + sLocalAdelicTheta K S f₂ g := by
  simp only [sLocalAdelicTheta, sLocalThetaRaw, ← mul_add]
  rw [← (summable_sLocalThetaSummand K S f₁ g).tsum_add (summable_sLocalThetaSummand K S f₂ g)]
  rfl

/-- `sLocalAdelicTheta` is `ℂ`-homogeneous in the Schwartz–Bruhat test function `f`. -/
theorem sLocalAdelicTheta_smul (c : ℂ) (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalAdelicTheta K S (c • f) g = c * sLocalAdelicTheta K S f g := by
  simp only [sLocalAdelicTheta, sLocalThetaRaw]
  have hsum : (∑' α : {α : SIntegers K S // α ≠ 0}, sLocalThetaSummand K S (c • f) g α) =
      c * ∑' α : {α : SIntegers K S // α ≠ 0}, sLocalThetaSummand K S f g α := by
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ rfl
  rw [hsum]; ring

/-- `sLocalAdelicTheta` preserves subtraction in the Schwartz–Bruhat test function `f`. -/
theorem sLocalAdelicTheta_sub (f₁ f₂ : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalAdelicTheta K S (f₁ - f₂) g =
      sLocalAdelicTheta K S f₁ g - sLocalAdelicTheta K S f₂ g := by
  have hsub : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by ext y; simp [sub_eq_add_neg]
  rw [hsub, sLocalAdelicTheta_add, sLocalAdelicTheta_smul]; ring

private def sUnitMulSIntegerEquiv (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    {α : SIntegers K S // α ≠ 0} ≃ {α : SIntegers K S // α ≠ 0} where
  toFun α :=
    ⟨⟨((u : Kˣ) : K) * (α.1 : K), fun v hv ↦ by
        rw [map_mul, u.2 v hv, one_mul]; exact α.1.2 v hv⟩,
      fun h0 ↦ α.2 (Subtype.ext <| (mul_eq_zero.mp (congrArg Subtype.val h0)).resolve_left
        (u : Kˣ).ne_zero)⟩
  invFun α :=
    ⟨⟨((u⁻¹ : Kˣ) : K) * (α.1 : K), fun v hv ↦ by
        have huinv : v.valuation K (((u⁻¹ : Kˣ) : K)) = 1 := u⁻¹.2 v hv
        rw [map_mul, huinv, one_mul]; exact α.1.2 v hv⟩,
      fun h0 ↦ α.2 (Subtype.ext <| (mul_eq_zero.mp (congrArg Subtype.val h0)).resolve_left
        (u⁻¹ : Kˣ).ne_zero)⟩
  left_inv α := Subtype.ext <| Subtype.ext <| by
    change (((u⁻¹ : Kˣ) : K) * (((u : Kˣ) : K) * (α.1 : K))) = (α.1 : K)
    rw [← mul_assoc, show ((u⁻¹ : Kˣ) : K) * ((u : Kˣ) : K) = 1 from Units.inv_mul (u : Kˣ),
      one_mul]
  right_inv α := Subtype.ext <| Subtype.ext <| by
    change (((u : Kˣ) : K) * (((u⁻¹ : Kˣ) : K) * (α.1 : K))) = (α.1 : K)
    rw [← mul_assoc, show ((u : Kˣ) : K) * ((u⁻¹ : Kˣ) : K) = 1 from Units.mul_inv (u : Kˣ),
      one_mul]

/-- **`𝒪_{K, S}ˣ`-invariance of the `S`-local adelic theta function**: multiplying `g` by a
diagonally embedded `S`-unit leaves `sLocalAdelicTheta K S f g` unchanged. -/
theorem sLocalAdelicTheta_sUnitEmbedding_mul (f : SLocalSchwartz K S)
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (g : SLocalIdeleGroup K S) :
    sLocalAdelicTheta K S f (sUnitEmbedding K S u * g) = sLocalAdelicTheta K S f g := by
  rw [sLocalAdelicTheta, sLocalAdelicTheta, map_mul, sLocalIdeleNorm_sUnitEmbedding, one_mul]
  congr 1
  rw [sLocalThetaRaw, sLocalThetaRaw, ← (sUnitMulSIntegerEquiv K S u).symm.tsum_eq]
  refine tsum_congr fun α ↦ ?_
  rw [sLocalThetaSummand, sLocalThetaSummand]
  have hcoe : ((((sUnitMulSIntegerEquiv K S u).symm α).1 : SIntegers K S) : K) =
      ((u⁻¹ : Kˣ) : K) * (α.1 : K) := rfl
  have huinv : ((u : Kˣ) : K) * ((u⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (u : Kˣ)
  have hfst : InfiniteAdeleRing.ringEquiv_mixedSpace K
        (((sUnitEmbedding K S u * g : SLocalIdeleGroup K S) : SLocalAdeleRing K S).1) *
      NumberField.mixedEmbedding K
        ((((sUnitMulSIntegerEquiv K S u).symm α).1 : SIntegers K S) : K) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1 *
        NumberField.mixedEmbedding K (α.1 : K) := by
    have h1 : (((sUnitEmbedding K S u * g : SLocalIdeleGroup K S) : SLocalAdeleRing K S).1) =
        algebraMap K (InfiniteAdeleRing K) ((u : Kˣ) : K) * (g : SLocalAdeleRing K S).1 :=
      funext fun w ↦ by
        change (sUnitEmbedding K S u : SLocalAdeleRing K S).1 w * (g : SLocalAdeleRing K S).1 w = _
        rw [sUnitEmbedding_fst_apply]; rfl
    rw [h1, map_mul, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, hcoe, map_mul]
    calc NumberField.mixedEmbedding K ((u : Kˣ) : K) *
            InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1 *
            (NumberField.mixedEmbedding K ((u⁻¹ : Kˣ) : K) *
              NumberField.mixedEmbedding K (α.1 : K))
        = (NumberField.mixedEmbedding K ((u : Kˣ) : K) *
            NumberField.mixedEmbedding K ((u⁻¹ : Kˣ) : K)) *
            (InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1 *
              NumberField.mixedEmbedding K (α.1 : K)) := by ring
      _ = InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1 *
            NumberField.mixedEmbedding K (α.1 : K) := by rw [← map_mul, huinv, map_one, one_mul]
  have hsnd : (fun v : S ↦
        (((sUnitEmbedding K S u * g : SLocalIdeleGroup K S) : SLocalAdeleRing K S).2 v) *
          algebraMap K (v.1.adicCompletion K)
            ((((sUnitMulSIntegerEquiv K S u).symm α).1 : SIntegers K S) : K)) =
      fun v : S ↦ (g : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) (α.1 : K) := by
    funext v
    change (sUnitEmbedding K S u : SLocalAdeleRing K S).2 v * (g : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K)
          ((((sUnitMulSIntegerEquiv K S u).symm α).1 : SIntegers K S) : K) = _
    rw [sUnitEmbedding_snd_apply, hcoe, map_mul]
    calc algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K) * (g : SLocalAdeleRing K S).2 v *
            (algebraMap K (v.1.adicCompletion K) ((u⁻¹ : Kˣ) : K) *
              algebraMap K (v.1.adicCompletion K) (α.1 : K))
        = (algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K) *
            algebraMap K (v.1.adicCompletion K) ((u⁻¹ : Kˣ) : K)) *
            ((g : SLocalAdeleRing K S).2 v * algebraMap K (v.1.adicCompletion K) (α.1 : K)) := by
          ring
      _ = (g : SLocalAdeleRing K S).2 v * algebraMap K (v.1.adicCompletion K) (α.1 : K) := by
          rw [← map_mul, huinv, map_one, one_mul]
  rw [hfst, hsnd]

/-- Descent of the `S`-local adelic theta function to the `S`-local idele class group `J_{K, S}`. -/
def sLocalAdelicThetaClass (f : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) : ℂ :=
  Quotient.liftOn' c (sLocalAdelicTheta K S f) fun g₁ g₂ h ↦ by
    obtain ⟨u, hu⟩ := mem_sUnitSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp h)
    have h1 : g₁ * (g₁⁻¹ * g₂) = g₁ * sUnitEmbedding K S u := congrArg (g₁ * ·) hu.symm
    rw [mul_inv_cancel_left, mul_comm] at h1
    rw [h1, sLocalAdelicTheta_sUnitEmbedding_mul]

@[simp]
theorem sLocalAdelicThetaClass_mk (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    sLocalAdelicThetaClass K S f (QuotientGroup.mk g) = sLocalAdelicTheta K S f g := by rfl

@[simp]
theorem sLocalAdelicThetaClass_zero (c : SLocalIdeleClassGroup K S) :
    sLocalAdelicThetaClass K S 0 c = 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; exact sLocalAdelicTheta_zero K S g

/-- `sLocalAdelicThetaClass` is additive in `f`. -/
theorem sLocalAdelicThetaClass_add (f₁ f₂ : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) :
    sLocalAdelicThetaClass K S (f₁ + f₂) c =
      sLocalAdelicThetaClass K S f₁ c + sLocalAdelicThetaClass K S f₂ c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; exact sLocalAdelicTheta_add K S f₁ f₂ g

/-- `sLocalAdelicThetaClass` is `ℂ`-homogeneous in `f`. -/
theorem sLocalAdelicThetaClass_smul (a : ℂ) (f : SLocalSchwartz K S)
    (c : SLocalIdeleClassGroup K S) :
    sLocalAdelicThetaClass K S (a • f) c = a * sLocalAdelicThetaClass K S f c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; exact sLocalAdelicTheta_smul K S a f g

/-- `sLocalAdelicThetaClass` preserves subtraction in `f`. -/
theorem sLocalAdelicThetaClass_sub (f₁ f₂ : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) :
    sLocalAdelicThetaClass K S (f₁ - f₂) c =
      sLocalAdelicThetaClass K S f₁ c - sLocalAdelicThetaClass K S f₂ c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; exact sLocalAdelicTheta_sub K S f₁ f₂ g

/-- The character-twisted / `ω`-isotypic `S`-local adelic theta function
`Φ_{K, S, ω}(f)(g) = ∫_{J_{K, S}¹} Φ_{K, S}(f)(h · g) ω(h) dμ_{K, S, 1}(h)`. -/
def sLocalAdelicThetaChar (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) : ℂ :=
  ∫ h : SLocalNormOneClassGroup K S,
    sLocalAdelicThetaClass K S f (sLocalNormOneInclusion K S h * QuotientGroup.mk g) *
      (ω h : ℂ) ∂(sLocalNormOneHaar K S)

/-- `sLocalAdelicThetaChar` is invariant under multiplying `g` by a diagonally embedded `S`-unit. -/
theorem sLocalAdelicThetaChar_sUnitEmbedding_mul (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (g : SLocalIdeleGroup K S) :
    sLocalAdelicThetaChar K S ω f (sUnitEmbedding K S u * g) =
      sLocalAdelicThetaChar K S ω f g := by
  have hmk : (QuotientGroup.mk (sUnitEmbedding K S u * g) : SLocalIdeleClassGroup K S) =
      QuotientGroup.mk g := by
    have hu1 : QuotientGroup.mk' (sUnitSubgroup K S) (sUnitEmbedding K S u) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (mem_sUnitSubgroup_iff.mpr ⟨u, rfl⟩)
    change QuotientGroup.mk' (sUnitSubgroup K S) (sUnitEmbedding K S u * g) =
      QuotientGroup.mk' (sUnitSubgroup K S) g
    rw [map_mul, hu1, one_mul]
  simp only [sLocalAdelicThetaChar, hmk]

/-- The modulus of `sLocalAdelicThetaChar K S ω f g` depends only on the `S`-local idele norm
`t = sLocalIdeleNorm K S g` and agrees with its modulus at `sLocalNormSection K S t`. -/
theorem norm_sLocalAdelicThetaChar_eq_section (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) (g : SLocalIdeleGroup K S) :
    ‖sLocalAdelicThetaChar K S ω f g‖ =
      ‖sLocalAdelicThetaChar K S ω f (sLocalNormSection K S (sLocalIdeleNorm K S g))‖ := by
  let g₁ : SLocalNormOneClassGroup K S := (sLocalClassNormOneProdEquiv K S (QuotientGroup.mk g)).1
  let t : ℝ≥0ˣ := sLocalIdeleNorm K S g
  have hdecomp : (QuotientGroup.mk g : SLocalIdeleClassGroup K S) =
      sLocalNormOneInclusion K S g₁ * QuotientGroup.mk (sLocalNormSection K S t) := by
    have h := (sLocalClassNormOneProdEquiv K S).symm_apply_apply (QuotientGroup.mk g)
    rw [sLocalClassNormOneProdEquiv_symm_apply, sLocalClassNormOneProdEquiv_snd,
      sLocalIdeleClassNorm_mk, sLocalClassNormSection_apply] at h
    exact h.symm
  have hshift : sLocalAdelicThetaChar K S ω f g =
      ((ω g₁⁻¹ : ℂ)) * sLocalAdelicThetaChar K S ω f (sLocalNormSection K S t) := by
    rw [sLocalAdelicThetaChar, sLocalAdelicThetaChar, ← integral_const_mul]
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := sLocalNormOneHaar K S)
      (fun h : SLocalNormOneClassGroup K S ↦
        ((ω g₁⁻¹ : ℂ)) *
          (sLocalAdelicThetaClass K S f
              (sLocalNormOneInclusion K S h * QuotientGroup.mk (sLocalNormSection K S t)) *
            (ω h : ℂ))) g₁]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    have harg : sLocalNormOneInclusion K S h * QuotientGroup.mk g =
        sLocalNormOneInclusion K S (h * g₁) * QuotientGroup.mk (sLocalNormSection K S t) := by
      rw [hdecomp, map_mul, mul_assoc]
    have hchar : ((ω g₁⁻¹ : ℂ)) * (ω (h * g₁) : ℂ) = (ω h : ℂ) := by
      rw [map_inv, map_mul, Units.val_mul, Units.val_inv_eq_inv_val]
      have hne : (ω g₁ : ℂ) ≠ 0 := (ω g₁).ne_zero
      field_simp
    rw [harg, ← mul_assoc, mul_comm ((ω g₁⁻¹ : ℂ)), mul_assoc, hchar]
  rw [hshift, norm_mul, norm_sLocalNormOneChar_eq_one ω g₁⁻¹, one_mul]

/-- A uniform bound on `‖sLocalAdelicTheta K S f (sLocalNormSection K S t * g₁.1)‖` over all
`g₁ : sLocalIdeleNormOne K S` transfers directly to `‖sLocalAdelicThetaChar K S ω f g‖` for
every `g` of norm `t`. -/
theorem norm_sLocalAdelicThetaChar_le_of_forall_le (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) {t : ℝ≥0ˣ} {C : ℝ}
    (hbound : ∀ g₁ : sLocalIdeleNormOne K S,
      ‖sLocalAdelicTheta K S f (sLocalNormSection K S t * g₁.1)‖ ≤ C)
    {g : SLocalIdeleGroup K S} (hg : sLocalIdeleNorm K S g = t) :
    ‖sLocalAdelicThetaChar K S ω f g‖ ≤ C := by
  rw [norm_sLocalAdelicThetaChar_eq_section, hg, sLocalAdelicThetaChar]
  refine norm_integral_mul_char_le (norm_sLocalNormOneChar_eq_one ω) fun h ↦ ?_
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective h
  have harg : sLocalNormOneInclusion K S (QuotientGroup.mk g₁) *
        QuotientGroup.mk (sLocalNormSection K S t) =
      QuotientGroup.mk (sLocalNormSection K S t * g₁.1) := by
    rw [sLocalNormOneInclusion_mk]
    change QuotientGroup.mk' (sUnitSubgroup K S) g₁.1 *
        QuotientGroup.mk' (sUnitSubgroup K S) (sLocalNormSection K S t) =
      QuotientGroup.mk' (sUnitSubgroup K S) (sLocalNormSection K S t * g₁.1)
    rw [← map_mul, mul_comm]
  rw [harg, sLocalAdelicThetaClass_mk]
  exact hbound g₁

end ThetaDefinitions

/-! ### Section 3: Uniform small-`t` and large-`t` bounds (compact and global) -/

section UniformBounds

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

private lemma norm_toFun_le_sum_finQuot {n : ℕ} (f : SLocalSchwartzLevel K S n)
    (y : SLocalFiniteRing K S) (x : mixedSpace K) :
    ‖f.1.toFun y x‖ ≤
      ∑ q ∈ (Set.finite_univ : (Set.univ : Set (SLocalFinQuot K S n)).Finite).toFinset,
        ‖f.1.toFun (sLocalFinQuotRep K S n q) x‖ := by
  rcases level_toFun_eq_rep_or_zero f y with ⟨q, hEq⟩ | h0
  · rw [hEq]
    exact Finset.single_le_sum (fun q' _ ↦ norm_nonneg (f.1.toFun (sLocalFinQuotRep K S n q') x))
      ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ q))
  · rw [h0, zero_apply, norm_zero]
    exact Finset.sum_nonneg fun q' _ ↦ norm_nonneg (f.1.toFun (sLocalFinQuotRep K S n q') x)

private lemma norm_sLocalAdelicTheta_section_le_sum_finQuot {n M : ℕ}
    (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S) {t : ℝ} (ht0 : 0 < t)
    (hM : ∀ α : K, α ∈ SIntegers K S →
      (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) α) ∈ sLocalCompactBall K S n →
      α ∈ sIntegerBoundedSet K S M)
    (hsum : ∀ q : SLocalFinQuot K S n,
      Summable fun α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} ↦
        ‖f.1.toFun (sLocalFinQuotRep K S n q)
          ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) •
            (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
              NumberField.mixedEmbedding K α.1))‖) :
    ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ ≤
      ∑ q ∈ (Set.finite_univ : (Set.univ : Set (SLocalFinQuot K S n)).Finite).toFinset,
        t * ∑' α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
          ‖f.1.toFun (sLocalFinQuotRep K S n q)
            ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) •
              (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
                NumberField.mixedEmbedding K α.1))‖ := by
  let F := (Set.finite_univ : (Set.univ : Set (SLocalFinQuot K S n)).Finite).toFinset
  let tPos : ℝ≥0ˣ := posRealOfPos t
  have htcoe : ((tPos : ℝ≥0) : ℝ) = t := coe_posRealOfPos ht0
  have hnorm_theta :
      ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S tPos * g₁.1)‖ ≤
        t * ∑' α : {α : SIntegers K S // α ≠ 0},
          ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S tPos * g₁.1) α‖ := by
    rw [sLocalAdelicTheta, sLocalIdeleNorm_section_mul, htcoe, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_left
      (norm_tsum_le_tsum_norm (summable_norm_sLocalThetaSummand K S f.1 _)) ht0.le
  let g_q (q : SLocalFinQuot K S n) (α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0}) : ℝ :=
    ‖f.1.toFun (sLocalFinQuotRep K S n q) ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) •
      (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
        NumberField.mixedEmbedding K α.1))‖
  have hle : ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
      ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S tPos * g₁.1)
        (sBoundedToSInteger K S M α)‖ ≤ ∑ q ∈ F, g_q q α := fun α ↦ by
    rw [sLocalThetaSummand_section_mul, htcoe]; exact norm_toFun_le_sum_finQuot f _ _
  have htsum_u := (summable_norm_of_bounded_majorant K S f tPos g₁ hM
    (summable_sum fun q _ ↦ hsum q) hle).2
  calc ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S tPos * g₁.1)‖
      ≤ t * ∑' α, ‖sLocalThetaSummand K S f.1 (sLocalNormSection K S tPos * g₁.1) α‖ := hnorm_theta
    _ ≤ t * ∑' α, ∑ q ∈ F, g_q q α := mul_le_mul_of_nonneg_left htsum_u ht0.le
    _ = ∑ q ∈ F, t * ∑' α, g_q q α := by
        rw [Summable.tsum_finsetSum fun q _ ↦ hsum q, Finset.mul_sum]

private lemma sLocalAdelicTheta_section_sUnit_shift (f : SLocalSchwartz K S)
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (g₁ : sLocalIdeleNormOne K S) (t : ℝ) :
    sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos t) * g₁.1) =
      sLocalAdelicTheta K S f
        (sLocalNormSection K S (posRealOfPos t) * (sUnitNormOneEmbedding K S u * g₁).1) := by
  rw [← sLocalAdelicTheta_sUnitEmbedding_mul K S f u]; congr 1
  rw [Subgroup.coe_mul, coe_sUnitNormOneEmbedding, ← mul_assoc, mul_comm (sUnitEmbedding K S u),
    mul_assoc]

/-- **Uniform small-`t` bound on compact subsets `E ⊆ (𝔸_{K, S}ˣ)¹`**: for every level `n`, there
exists `C ≥ 0` such that for all `f : SLocalSchwartzLevel K S n`, all `g₁ ∈ E`, and all
`0 < t ≤ 1`, `‖Φ_{K, S}(f)(s(t) g₁)‖ ≤ C * (p_{n, 0}(f) + p_{n, [K : ℚ] + 1}(f))`. -/
theorem exists_sLocalAdelicTheta_small_t_bound {E : Set (sLocalIdeleNormOne K S)}
    (hE : IsCompact E) (n : ℕ) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n), ∀ g₁ ∈ E, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ ≤
        C * (levelSchwartzSeminorm K S n 0 f +
          levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f) := by
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨M, hM⟩ := exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne hE n
  obtain ⟨C_lat, hC_lat, hlat⟩ := exists_sInteger_schwartz_small_t_bound (K := K) S M hc
  refine ⟨C_lat, hC_lat, fun f g₁ hg₁ t ht0 ht1 ↦ ?_⟩
  have hq (q : SLocalFinQuot K S n) := hlat (f.1.toFun (sLocalFinQuotRep K S n q))
    (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1)
    (fun x ↦ ((hbounds g₁ hg₁).2.2 x).1) ht0 ht1
  refine (norm_sLocalAdelicTheta_section_le_sum_finQuot f g₁ ht0 (hM g₁ hg₁)
    fun q ↦ (hq q).1).trans ((Finset.sum_le_sum fun q _ ↦ (hq q).2).trans_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, levelSchwartzSeminorm, levelSchwartzSeminorm]

/-- **Uniform large-`t` rapid decay on compact subsets `E ⊆ (𝔸_{K, S}ˣ)¹`**: for every level `n`
and decay order `N`, there exists `C ≥ 0` such that for all `f : SLocalSchwartzLevel K S n`,
all `g₁ ∈ E`, and all `t ≥ 1`,
`‖Φ_{K, S}(f)(s(t) g₁)‖ ≤ C * p_{n, (N + 1)[K:ℚ] + [K:ℚ] + 1}(f) * t ^ (-N)`. -/
theorem exists_sLocalAdelicTheta_large_t_bound {E : Set (sLocalIdeleNormOne K S)}
    (hE : IsCompact E) (n N : ℕ) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n), ∀ g₁ ∈ E, ∀ t : ℝ, 1 ≤ t →
      ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ ≤
        C * levelSchwartzSeminorm K S n
          ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f * t ^ (-(N : ℝ)) := by
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨M, hM⟩ := exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne hE n
  obtain ⟨C_lat, hC_lat, hlat⟩ := exists_sInteger_schwartz_large_t_bound (K := K) S M hc N
  refine ⟨C_lat, hC_lat, fun f g₁ hg₁ t ht1 ↦ ?_⟩
  have hq (q : SLocalFinQuot K S n) := hlat (f.1.toFun (sLocalFinQuotRep K S n q))
    (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1)
    (fun x ↦ ((hbounds g₁ hg₁).2.2 x).1) ht1
  refine (norm_sLocalAdelicTheta_section_le_sum_finQuot f g₁ (zero_lt_one.trans_le ht1)
    (hM g₁ hg₁) fun q ↦ (hq q).1).trans ((Finset.sum_le_sum fun q _ ↦ (hq q).2).trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum, levelSchwartzSeminorm]

variable (K S) in
/-- **Global uniform small-`t` bound on `SLocalSchwartzLevel K S n`**: using cocompactness of
`S`-units and `𝒪_{K, S}ˣ`-invariance, the small-`t` bound holds uniformly over all
`g₁ : sLocalIdeleNormOne K S` and all `0 < t ≤ 1`. -/
theorem exists_sLocalAdelicTheta_level_small_t_bound (n : ℕ) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S) (t : ℝ),
      0 < t → t ≤ 1 →
      ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ ≤
        C * (levelSchwartzSeminorm K S n 0 f +
          levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f) := by
  obtain ⟨E, hEcomp, _, _, hEcover⟩ := exists_isCompact_sLocalIdeleNormOne_sUnit_cover K S
  obtain ⟨C, hC, hbound⟩ := exists_sLocalAdelicTheta_small_t_bound hEcomp n
  refine ⟨C, hC, fun f g₁ t ht0 ht1 ↦ ?_⟩
  obtain ⟨u, huE⟩ := hEcover g₁
  rw [sLocalAdelicTheta_section_sUnit_shift f.1 u g₁ t]
  exact hbound f (sUnitNormOneEmbedding K S u * g₁) huE t ht0 ht1

variable (K S) in
/-- **Global uniform large-`t` rapid decay on `SLocalSchwartzLevel K S n`**: using cocompactness
of `S`-units and `𝒪_{K, S}ˣ`-invariance, the rapid-decay bound of order `N` holds uniformly over
all `g₁ : sLocalIdeleNormOne K S` and all `t ≥ 1`. -/
theorem exists_sLocalAdelicTheta_level_large_t_bound (n N : ℕ) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S) (t : ℝ),
      1 ≤ t →
      ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ ≤
        C * levelSchwartzSeminorm K S n
          ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f * t ^ (-(N : ℝ)) := by
  obtain ⟨E, hEcomp, _, _, hEcover⟩ := exists_isCompact_sLocalIdeleNormOne_sUnit_cover K S
  obtain ⟨C, hC, hbound⟩ := exists_sLocalAdelicTheta_large_t_bound hEcomp n N
  refine ⟨C, hC, fun f g₁ t ht1 ↦ ?_⟩
  obtain ⟨u, huE⟩ := hEcover g₁
  rw [sLocalAdelicTheta_section_sUnit_shift f.1 u g₁ t]
  exact hbound f (sUnitNormOneEmbedding K S u * g₁) huE t ht1

end UniformBounds

/-! ### Section 4: Continuity and radial Euler differentiation -/

section ContinuityAndDifferentiability

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

private lemma continuous_toFun_eval_of_level {n : ℕ} (f : SLocalSchwartzLevel K S n) :
    Continuous fun p : mixedSpace K × SLocalFiniteRing K S ↦ f.1.toFun p.2 p.1 := by
  rw [continuous_iff_continuousAt]; intro ⟨x₀, y₀⟩
  have hUopen : IsOpen {y : SLocalFiniteRing K S | y - y₀ ∈ sLocalCompactSubgroup K S n} :=
    (isOpen_sLocalCompactSubgroup K S n).preimage (continuous_id.sub continuous_const)
  have hconst : ∀ y ∈ {y : SLocalFiniteRing K S | y - y₀ ∈ sLocalCompactSubgroup K S n},
      f.1.toFun y = f.1.toFun y₀ := fun y hy ↦ by
    rw [show y = y₀ + (y - y₀) by abel, f.2.2 y₀ _ hy]
  refine ((f.1.toFun y₀).continuous.continuousAt.comp continuous_fst.continuousAt).congr ?_
  filter_upwards [(isOpen_univ.prod hUopen).mem_nhds ⟨Set.mem_univ x₀, by simp⟩] with p hp
  exact (congrFun (congrArg DFunLike.coe (hconst p.2 hp.2)) p.1).symm

private lemma continuous_sLocalThetaSummand (f : SLocalSchwartz K S)
    (α : {α : SIntegers K S // α ≠ 0}) :
    Continuous fun g : SLocalIdeleGroup K S ↦ sLocalThetaSummand K S f g α := by
  obtain ⟨n, hn⟩ := f.exists_level
  have harch : Continuous fun g : SLocalIdeleGroup K S ↦
      InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1 *
        NumberField.mixedEmbedding K (α.1 : K) :=
    ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
      (continuous_fst.comp Units.continuous_val)).mul continuous_const
  have hfin : Continuous fun g : SLocalIdeleGroup K S ↦
      (fun v : S ↦ (g : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) (α.1 : K)) :=
    continuous_pi fun v ↦
      (((continuous_apply v).comp continuous_snd).comp Units.continuous_val).mul continuous_const
  exact (continuous_toFun_eval_of_level ⟨f, hn⟩).comp (harch.prodMk hfin)

private lemma summable_majorant_ext {M : ℕ} (C : ℝ)
    {u : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ} (hu : Summable u) :
    Summable fun α : {α : SIntegers K S // α ≠ 0} ↦
      if h : (α.1 : K) ∈ sIntegerBoundedSet K S M then
        C * u ⟨α.1, h, fun h0 ↦ α.2 (Subtype.ext h0)⟩
      else 0 := by
  have hvanish : ∀ α : {α : SIntegers K S // α ≠ 0},
      α ∉ Set.range (sBoundedToSInteger K S M) →
      (if h : (α.1 : K) ∈ sIntegerBoundedSet K S M then
        C * u ⟨α.1, h, fun h0 ↦ α.2 (Subtype.ext h0)⟩ else 0) = 0 := fun α hnot ↦
    dite_eq_right fun hmem ↦
      hnot ⟨⟨α.1, hmem, fun h0 ↦ α.2 (Subtype.ext h0)⟩, Subtype.ext (Subtype.ext rfl)⟩
  rw [← Function.Injective.summable_iff (sBoundedToSInteger_injective K S M) hvanish]
  refine (hu.mul_left C).congr fun α ↦ ?_
  rw [Function.comp_apply]
  have hmem : ((sBoundedToSInteger K S M α).1 : K) ∈ sIntegerBoundedSet K S M := α.2.1
  rw [dite_eq_left hmem]; rfl

private lemma weierstrass_dom_step {n M : ℕ} (fL : SLocalSchwartzLevel K S n)
    (g₁ : sLocalIdeleNormOne K S) {c t₀ t : ℝ} (ht_ge : t₀ ≤ t)
    (ha : ∀ x, c * ‖x‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace K
      (g₁.1 : SLocalAdeleRing K S).1 * x‖)
    (hM : ∀ α : K, α ∈ SIntegers K S →
      (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) α) ∈ sLocalCompactBall K S n →
      α ∈ sIntegerBoundedSet K S M)
    {u : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ}
    (hu_nonneg : ∀ α, 0 ≤ u α)
    (hu_bound : ∀ (φ : 𝓢(mixedSpace K, ℂ)) (a : mixedSpace K), (∀ x, c * ‖x‖ ≤ ‖a * x‖) →
      ∀ {s : ℝ}, t₀ ≤ s → ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
        ‖φ ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖ ≤
          SchwartzMap.seminorm ℝ (Module.finrank ℚ K + 1) 0 φ * u α)
    (α : {α : SIntegers K S // α ≠ 0}) :
    ‖fL.1.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) (α.1 : K))
      ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
          NumberField.mixedEmbedding K (α.1 : K)))‖ ≤
      if h : (α.1 : K) ∈ sIntegerBoundedSet K S M then
        levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) fL *
          u ⟨α.1, h, fun h0 ↦ α.2 (Subtype.ext h0)⟩
      else 0 := by
  by_cases hmem : (α.1 : K) ∈ sIntegerBoundedSet K S M
  · rw [dite_eq_left hmem]
    have hne : (α.1 : K) ≠ 0 := fun h0 ↦ α.2 (Subtype.ext h0)
    exact (hu_bound _ _ ha ht_ge ⟨α.1, hmem, hne⟩).trans (mul_le_mul_of_nonneg_right
      (seminorm_toFun_le_levelSchwartzSeminorm (Module.finrank ℚ K + 1) fL _)
      (hu_nonneg ⟨α.1, hmem, hne⟩))
  · rw [dite_eq_right hmem, fL.2.1 _ fun hball ↦ hmem (hM (α.1 : K) α.1.2 hball),
      zero_apply, norm_zero]

/-- For every `f : SLocalSchwartz K S`, the `S`-local adelic theta function
`sLocalAdelicTheta K S f` is continuous on `SLocalIdeleGroup K S`. -/
theorem continuous_sLocalAdelicTheta (f : SLocalSchwartz K S) :
    Continuous (sLocalAdelicTheta K S f) := by
  obtain ⟨n, hn⟩ := f.exists_level
  let fL : SLocalSchwartzLevel K S n := ⟨f, hn⟩
  refine (Complex.continuous_ofReal.comp <|
    NNReal.continuous_coe.comp <| Units.continuous_val.comp (continuous_sLocalIdeleNorm K S)).mul ?_
  rw [continuous_iff_continuousAt]; intro g₀
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds g₀
  let E : Set (sLocalIdeleNormOne K S) :=
    (fun g : SLocalIdeleGroup K S ↦ (sLocalNormOneProdEquiv K S g).1) '' V
  have hE_comp : IsCompact E :=
    hV_comp.image (continuous_fst.comp (sLocalNormOneProdEquiv K S).continuous)
  have hnormR_cont : Continuous fun g : SLocalIdeleGroup K S ↦
      ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp <| Units.continuous_val.comp (continuous_sLocalIdeleNorm K S)
  obtain ⟨g_min, _, hg_min⟩ :=
    hV_comp.exists_isMinOn ⟨g₀, mem_of_mem_nhds hV_nhds⟩ hnormR_cont.continuousOn
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE_comp
  obtain ⟨M, hM⟩ := exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne hE_comp n
  obtain ⟨u, hu_sum, hu_nonneg, hu_bound⟩ :=
    exists_sInteger_schwartz_weierstrass_majorant S M hc (sLocalIdeleNorm_pos g_min)
  refine (continuousOn_tsum (fun α ↦ (continuous_sLocalThetaSummand f α).continuousOn)
    (summable_majorant_ext (levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) fL) hu_sum)
    fun α g hgV ↦ ?_).continuousAt hV_nhds
  let g₁ : sLocalIdeleNormOne K S := (sLocalNormOneProdEquiv K S g).1
  rw [eq_section_mul_normOne K S g, sLocalThetaSummand_section_mul]
  exact weierstrass_dom_step fL g₁ (hg_min hgV) (fun x ↦ ((hbounds g₁ ⟨g, hgV, rfl⟩).2.2 x).1)
    (hM g₁ ⟨g, hgV, rfl⟩) hu_nonneg hu_bound α

/-- For every `f : SLocalSchwartz K S`, the descended theta function
`sLocalAdelicThetaClass K S f` is continuous on `SLocalIdeleClassGroup K S`. -/
theorem continuous_sLocalAdelicThetaClass (f : SLocalSchwartz K S) :
    Continuous (sLocalAdelicThetaClass K S f) :=
  (QuotientGroup.isQuotientMap_mk (sUnitSubgroup K S)).continuous_iff.mpr
    (continuous_sLocalAdelicTheta f)

/-- **Radial Euler differentiation along the canonical `1`-parameter section**: for every
`f : SLocalSchwartz K S`, `g₁ : sLocalIdeleNormOne K S`, and `t > 0`,
`d/dt [Φ_{K, S}(f)(s(t) g₁)] = t⁻¹ • Φ_{K, S}(sLocalEulerDeriv f)(s(t) g₁)`. -/
theorem hasDerivAt_sLocalAdelicTheta_section (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos s) * g₁.1))
      (t⁻¹ • sLocalAdelicTheta K S (sLocalEulerDeriv K S f)
        (sLocalNormSection K S (posRealOfPos t) * g₁.1)) t := by
  obtain ⟨n, hn⟩ := f.exists_level
  let Df : SLocalSchwartz K S := sLocalEulerDeriv K S f
  let DfL : SLocalSchwartzLevel K S n := ⟨Df, sLocalEulerDeriv_mem_level hn⟩
  let I : Set ℝ := Set.Ioo (t / 2) (t + 1)
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  have ht₀ : 0 < t / 2 := half_pos ht
  have hE : IsCompact ({g₁} : Set (sLocalIdeleNormOne K S)) := isCompact_singleton
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨M, hM⟩ := exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne hE n
  obtain ⟨u, hu_sum, hu_nonneg, hu_bound⟩ :=
    exists_sInteger_schwartz_weierstrass_majorant S M hc ht₀
  let G (α : {α : SIntegers K S // α ≠ 0}) (s : ℝ) : ℂ :=
    (s : ℂ) * f.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) (α.1 : K))
      ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
          NumberField.mixedEmbedding K (α.1 : K)))
  let G' (α : {α : SIntegers K S // α ≠ 0}) (s : ℝ) : ℂ :=
    Df.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) (α.1 : K))
      ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
          NumberField.mixedEmbedding K (α.1 : K)))
  have hderiv : ∀ α s, s ∈ I → HasDerivAt (G α) (G' α s) s := fun α s hs ↦ by
    simpa only [G, G', Df, sLocalEulerDeriv_apply] using
      hasDerivAt_rpow_eval_arch K _ _ (ht₀.trans hs.1)
  have hdom : ∀ α s, s ∈ I → ‖G' α s‖ ≤
      if h : (α.1 : K) ∈ sIntegerBoundedSet K S M then
        levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) DfL *
          u ⟨α.1, h, fun h0 ↦ α.2 (Subtype.ext h0)⟩
      else 0 := fun α s hs ↦
    weierstrass_dom_step DfL g₁ hs.1.le
      (fun x ↦ ((hbounds g₁ (Set.mem_singleton g₁)).2.2 x).1) (hM g₁ (Set.mem_singleton g₁))
      hu_nonneg hu_bound α
  have hG0 : Summable fun α ↦ G α t :=
    ((summable_sLocalThetaSummand K S f
      (sLocalNormSection K S (posRealOfPos t) * g₁.1)).mul_left (t : ℂ)).congr fun α ↦ by
      dsimp only [G]; rw [sLocalThetaSummand_section_mul, coe_posRealOfPos ht]
  have htsum_deriv : HasDerivAt (fun s ↦ ∑' α, G α s) (∑' α, G' α t) t :=
    hasDerivAt_tsum_of_isPreconnected
      (summable_majorant_ext (levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) DfL) hu_sum)
      isOpen_Ioo isPreconnected_Ioo hderiv hdom htI hG0 htI
  have heq_ev :
      (fun s : ℝ ↦ sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos s) * g₁.1))
        =ᶠ[𝓝 t] fun s : ℝ ↦ ∑' α, G α s := by
    filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
    have hs_pos : 0 < s := ht₀.trans hs.1
    rw [sLocalAdelicTheta, sLocalIdeleNorm_section_mul, coe_posRealOfPos hs_pos,
      sLocalThetaRaw, ← tsum_mul_left]
    exact tsum_congr fun α ↦ by rw [sLocalThetaSummand_section_mul, coe_posRealOfPos hs_pos]
  have hval : (∑' α, G' α t) =
      t⁻¹ • sLocalAdelicTheta K S Df (sLocalNormSection K S (posRealOfPos t) * g₁.1) := by
    rw [sLocalAdelicTheta, sLocalIdeleNorm_section_mul, coe_posRealOfPos ht, sLocalThetaRaw,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
      Complex.ofReal_one, one_mul]
    exact tsum_congr fun α ↦ by rw [sLocalThetaSummand_section_mul, coe_posRealOfPos ht]
  exact (htsum_deriv.congr_of_eventuallyEq heq_ev).congr_deriv hval

end ContinuityAndDifferentiability

/-! ### Section 5: Non-vacuity witness on `ℚ` with `S = ∅` -/

section NonVacuity

private lemma rat_empty_gaussian_toFun (y : SLocalFiniteRing ℚ ∅) :
    (gaussianSLocalSchwartz ℚ ∅).toFun y =
      TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one) := by
  have hmem : y ∈ sLocalCompactSubgroup ℚ ∅ 0 := fun v ↦ (Finset.notMem_empty v.1 v.2).elim
  change (if y ∈ sLocalCompactSubgroup ℚ ∅ 0 then
    TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one) else 0) = _
  exact ite_eq_left hmem

private lemma rat_empty_sLocalThetaSummand_gaussian_re_pos (g₁ : sLocalIdeleNormOne ℚ ∅)
    (α : {α : SIntegers ℚ ∅ // α ≠ 0}) :
    0 < (sLocalThetaSummand ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) g₁.1 α).re := by
  rw [sLocalThetaSummand, SLocalSchwartz.evalAt_apply, rat_empty_gaussian_toFun,
    TauCeti.LFunctions.archGaussianSchwartz_apply]
  exact TauCeti.LFunctions.archGaussian_re_pos _ _

private lemma rat_empty_normOne_normAtPlace_eq_one (g₁ : sLocalIdeleNormOne ℚ ∅)
    (w : InfinitePlace ℚ) :
    normAtPlace w
      (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ (g₁.1 : SLocalAdeleRing ℚ ∅).1) = 1 := by
  have hnorm1 : ((sLocalIdeleNorm ℚ ∅ g₁.1 : ℝ≥0) : ℝ) = 1 := by
    rw [mem_sLocalIdeleNormOne_iff.mp g₁.2, Units.val_one, NNReal.coe_one]
  have hfin1 : (∏ v : (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
      ‖(g₁.1 : SLocalAdeleRing ℚ ∅).2 v‖) = 1 :=
    Finset.prod_eq_one fun v _ ↦ (Finset.notMem_empty v.1 v.2).elim
  rw [coe_sLocalIdeleNorm, hfin1, mul_one, Fintype.prod_subsingleton _ w,
    completionNormalizedAbsValue_apply] at hnorm1
  have hreal : w.IsReal := by
    rw [Subsingleton.elim w Rat.infinitePlace]; exact Rat.isReal_infinitePlace
  have hmult : w.mult = 1 := by simp [InfinitePlace.mult, hreal]
  rw [hmult, pow_one] at hnorm1
  rw [mixedEmbedding.normAtPlace_apply_of_isReal hreal]
  change ‖InfinitePlace.Completion.extensionEmbeddingOfIsReal hreal
    ((g₁.1 : SLocalAdeleRing ℚ ∅).1 w)‖ = 1
  rw [(InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hreal).norm_map_of_map_zero
    (map_zero _), hnorm1]

private lemma rat_empty_sLocalAdelicTheta_gaussian_normOne_eq_one (g₁ : sLocalIdeleNormOne ℚ ∅) :
    sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) g₁.1 =
      sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 := by
  rw [sLocalAdelicTheta, sLocalAdelicTheta, mem_sLocalIdeleNormOne_iff.mp g₁.2, map_one]; congr 1
  refine tsum_congr fun α ↦ ?_
  rw [sLocalThetaSummand, sLocalThetaSummand, SLocalSchwartz.evalAt_apply,
    SLocalSchwartz.evalAt_apply, rat_empty_gaussian_toFun, rat_empty_gaussian_toFun,
    TauCeti.LFunctions.archGaussianSchwartz_apply, TauCeti.LFunctions.archGaussianSchwartz_apply,
    TauCeti.LFunctions.archGaussian_apply, TauCeti.LFunctions.archGaussian_apply]
  congr 3; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h1 : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
      ((1 : SLocalIdeleGroup ℚ ∅) : SLocalAdeleRing ℚ ∅).1 = 1 := map_one _
  rw [h1, one_mul, map_mul, rat_empty_normOne_normAtPlace_eq_one g₁ w, one_mul]

/-- **Non-vacuity on `ℚ` with `S = ∅`**: the `S`-local adelic theta function of the Gaussian
test function `gaussianSLocalSchwartz ℚ ∅` at `g = 1` has strictly positive real part, hence is
nonzero. -/
theorem sLocalAdelicTheta_rat_gaussian_pos :
    0 < (sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1).re ∧
      sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 ≠ 0 := by
  have hsum := summable_sLocalThetaSummand ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1
  have hre_sum := Complex.reCLM.summable hsum
  have hre_eq : (sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1).re =
      ∑' α : {α : SIntegers ℚ ∅ // α ≠ 0},
        (sLocalThetaSummand ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 α).re := by
    rw [sLocalAdelicTheta, map_one, Units.val_one, NNReal.coe_one, Complex.ofReal_one, one_mul,
      sLocalThetaRaw]
    exact Complex.reCLM.map_tsum hsum
  let α₁ : {α : SIntegers ℚ ∅ // α ≠ 0} := ⟨1, one_ne_zero⟩
  have hpos : 0 < (sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1).re :=
    hre_eq ▸ (rat_empty_sLocalThetaSummand_gaussian_re_pos 1 α₁).trans_le
      (hre_sum.le_tsum α₁ fun α _ ↦ (rat_empty_sLocalThetaSummand_gaussian_re_pos 1 α).le)
  exact ⟨hpos, fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos⟩

/-- **Non-vacuity for the character-twisted theta function on `ℚ` with `S = ∅`**: for the trivial
character `ω = 1`, `sLocalAdelicThetaChar ℚ ∅ 1 (gaussianSLocalSchwartz ℚ ∅) 1 ≠ 0`. -/
theorem sLocalAdelicThetaChar_rat_gaussian_ne_zero :
    sLocalAdelicThetaChar ℚ ∅ 1 (gaussianSLocalSchwartz ℚ ∅) 1 ≠ 0 := by
  have hconst : sLocalAdelicThetaChar ℚ ∅ 1 (gaussianSLocalSchwartz ℚ ∅) 1 =
      sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 := by
    rw [sLocalAdelicThetaChar]
    have hfun : (fun h : SLocalNormOneClassGroup ℚ ∅ ↦
          sLocalAdelicThetaClass ℚ ∅ (gaussianSLocalSchwartz ℚ ∅)
            (sLocalNormOneInclusion ℚ ∅ h * QuotientGroup.mk 1) *
            ((1 : SLocalNormOneClassGroup ℚ ∅ →ₜ* ℂˣ) h : ℂ)) =
        fun _ ↦ sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1 := funext fun h ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective h
      change sLocalAdelicThetaClass ℚ ∅ (gaussianSLocalSchwartz ℚ ∅)
          (sLocalNormOneInclusion ℚ ∅ (QuotientGroup.mk g₁) * 1) * 1 = _
      rw [mul_one, mul_one, sLocalNormOneInclusion_mk, sLocalAdelicThetaClass_mk,
        rat_empty_sLocalAdelicTheta_gaussian_normOne_eq_one g₁]
    rw [hfun, integral_const, probReal_univ, one_smul]
  exact hconst ▸ sLocalAdelicTheta_rat_gaussian_pos.2

end NonVacuity

end NumberField.AdelicTheta.Sec243
