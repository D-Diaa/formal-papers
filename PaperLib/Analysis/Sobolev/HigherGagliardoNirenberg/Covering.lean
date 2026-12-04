/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HigherGagliardoNirenberg.IntervalLemma

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Real-Line Covering and Balanced Gagliardo--Nirenberg Estimate

This module develops the real-line covering and balanced-exponent machinery supporting the full
one-dimensional Gagliardo--Nirenberg inequality on `ℝ`:

1. **Whole-line `L^p(ℝ)` real norm and `L^{p₀}`–`L^∞` interpolation**:
`HigherGagliardoNirenberg.realLineLpNorm`,
   algebraic/scaling properties, `HigherGagliardoNirenberg.intervalLpNorm_le_realLineLpNorm`, and
   `HigherGagliardoNirenberg.realLineLpNorm_le_of_lt_top_of_top` for `1 ≤ p₀ ≤ p < ∞`.
2. **Multiplicity-2 one-dimensional finite interval cover discarding**:
   `HigherGagliardoNirenberg.exists_subcover_multiplicity_le_two` and
`HigherGagliardoNirenberg.sum_indicator_Ioo_le_two_of_card_le_two`, extracting from any finite cover
   of `E`
   by open intervals `Ioo (l i) (r i)` a subcover `J` with pointwise multiplicity at most `2`.
3. **Vanishing top derivative and polynomial rigidity**:
   `HigherGagliardoNirenberg.eq_zero_of_contDiff_weakDeriv_top_ae_zero`, showing that any
   `g ∈ C^{m-1}(ℝ) ∩ L^q(ℝ)` (`1 ≤ q < ∞`) whose weak `m`-th derivative vanishes a.e. must vanish
   identically.
4. **Balanced-exponent whole-line interpolation (`θ = j / m`)**:
`HigherGagliardoNirenberg.exists_balanced_realLine_bound`, establishing the balanced `L^{p₀}(ℝ)`
   bound for
   `1 / p₀ = (j / m) / r + (1 - j / m) / q` via symmetric interval balancing, multiplicity-2
   subcover extraction, discrete Hölder summation, and monotone convergence.

## Main declarations

* `HigherGagliardoNirenberg.realLineLpNorm`, `HigherGagliardoNirenberg.realLineLpNorm_def`,
  `HigherGagliardoNirenberg.realLineLpNorm_nonneg`,
`HigherGagliardoNirenberg.realLineLpNorm_congr_ae`, `HigherGagliardoNirenberg.realLineLpNorm_zero`,
  `HigherGagliardoNirenberg.realLineLpNorm_fun_zero`, `HigherGagliardoNirenberg.realLineLpNorm_neg`,
`HigherGagliardoNirenberg.realLineLpNorm_const_smul`,
  `HigherGagliardoNirenberg.realLineLpNorm_const_mul`,
`HigherGagliardoNirenberg.realLineLpNorm_eq_norm_Lp`,
  `HigherGagliardoNirenberg.realLineLpNorm_eq_norm_Lp_top`,
`HigherGagliardoNirenberg.intervalLpNorm_le_realLineLpNorm`,
  `HigherGagliardoNirenberg.realLineLpNorm_le_of_ae_bound_top`,
`HigherGagliardoNirenberg.realLineLpNorm_comp_mul_left`,
  `HigherGagliardoNirenberg.realLineLpNorm_le_of_lt_top_of_top`
* `HigherGagliardoNirenberg.exists_subcover_multiplicity_le_two`,
  `HigherGagliardoNirenberg.sum_indicator_Ioo_le_two_of_card_le_two`
* `HigherGagliardoNirenberg.eq_zero_of_contDiff_weakDeriv_top_ae_zero`
* `HigherGagliardoNirenberg.exists_balanced_realLine_bound`
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open TopologicalSpace intervalIntegral OneDimensionalSobolev TauCeti
open scoped ContDiff ENNReal Interval Topology

namespace HigherGagliardoNirenberg

/-! ### Section 1: Whole-line `L^p(ℝ)` real norm and `L^{p₀}`–`L^∞` interpolation -/

section RealLineLpNorm

/-- Real-valued `L^p(ℝ)` seminorm `(eLpNorm f p volume).toReal`. Since `ENNReal.toReal ⊤ = 0`,
norm inequalities using `realLineLpNorm` are always paired with `MemLp f p volume`. -/
@[expose] def realLineLpNorm (p : ℝ≥0∞) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f p volume).toReal

/-- Definitional formula for `HigherGagliardoNirenberg.realLineLpNorm`. -/
theorem realLineLpNorm_def (p : ℝ≥0∞) (f : ℝ → ℝ) :
    realLineLpNorm p f = (eLpNorm f p volume).toReal := rfl

/-- `HigherGagliardoNirenberg.realLineLpNorm` is always nonnegative. -/
theorem realLineLpNorm_nonneg (p : ℝ≥0∞) (f : ℝ → ℝ) : 0 ≤ realLineLpNorm p f :=
  ENNReal.toReal_nonneg

/-- `HigherGagliardoNirenberg.realLineLpNorm` depends only on the almost-everywhere equivalence
class on `ℝ`. -/
theorem realLineLpNorm_congr_ae {p : ℝ≥0∞} {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    realLineLpNorm p f = realLineLpNorm p g := by
  simp only [realLineLpNorm_def, eLpNorm_congr_ae h]

@[simp, grind =]
theorem realLineLpNorm_zero (p : ℝ≥0∞) : realLineLpNorm p (0 : ℝ → ℝ) = 0 := by
  simp [realLineLpNorm_def]

@[simp, grind =]
theorem realLineLpNorm_fun_zero (p : ℝ≥0∞) : realLineLpNorm p (fun _ ↦ 0) = 0 := by
  simp [realLineLpNorm_def]

@[simp, grind =]
theorem realLineLpNorm_neg (p : ℝ≥0∞) (f : ℝ → ℝ) :
    realLineLpNorm p (-f) = realLineLpNorm p f := by
  simp [realLineLpNorm_def]

@[simp, grind =]
theorem realLineLpNorm_const_smul (p : ℝ≥0∞) (c : ℝ) (f : ℝ → ℝ) :
    realLineLpNorm p (c • f) = |c| * realLineLpNorm p f := by
  rw [realLineLpNorm_def, realLineLpNorm_def, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Scalar multiplication homogeneity of `HigherGagliardoNirenberg.realLineLpNorm`. -/
theorem realLineLpNorm_const_mul (p : ℝ≥0∞) (c : ℝ) (f : ℝ → ℝ) :
    realLineLpNorm p (fun x ↦ c * f x) = |c| * realLineLpNorm p f :=
  realLineLpNorm_const_smul p c f

/-- `HigherGagliardoNirenberg.realLineLpNorm` of an `Lp ℝ p volume` element equals its canonical
`Lp` norm. -/
theorem realLineLpNorm_eq_norm_Lp {p : ℝ≥0∞} (F : Lp ℝ p (volume : Measure ℝ)) :
    realLineLpNorm p F = ‖F‖ := by
  rw [realLineLpNorm_def, Lp.norm_def]

/-- `HigherGagliardoNirenberg.realLineLpNorm` of an `Lp ℝ p (volume.restrict ⊤)` element equals its
`Lp` norm. -/
theorem realLineLpNorm_eq_norm_Lp_top {p : ℝ≥0∞}
    (F : Lp ℝ p ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    realLineLpNorm p F = ‖F‖ := by
  have hvol : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rw [realLineLpNorm_def, Lp.norm_def]
  congr 1
  exact le_antisymm (eLpNorm_mono_measure _ hvol.symm.le)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- On `MemLp f p volume`, the interval norm on `(a, b)` is bounded by `realLineLpNorm p f`. -/
theorem intervalLpNorm_le_realLineLpNorm {p : ℝ≥0∞} (a b : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f p volume) :
    intervalLpNorm p a b f ≤ realLineLpNorm p f := by
  rw [intervalLpNorm_def, realLineLpNorm_def]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- An almost-everywhere bound `|f x| ≤ C` on `ℝ` (`0 ≤ C`) bounds `realLineLpNorm ⊤ f ≤ C`. -/
theorem realLineLpNorm_le_of_ae_bound_top {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᵐ x ∂volume, |f x| ≤ C) :
    realLineLpNorm ⊤ f ≤ C := by
  by_cases hf : AEStronglyMeasurable f volume
  · rw [realLineLpNorm_def, eLpNorm_exponent_top hf]
    exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound
      (by simpa only [Real.norm_eq_abs] using hle))
  · rw [realLineLpNorm_def, eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.toReal_top]
    exact hC

private lemma toReal_one_div_ennreal (p : ℝ≥0∞) : (1 / p).toReal = 1 / p.toReal := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne p ⊤ with rfl | hpt; · simp
  rw [one_div, one_div, ENNReal.toReal_inv]

/-- Exact dilation scaling `realLineLpNorm p (fun x ↦ f (s * x)) = s ^ (-(1 / p.toReal)) *
realLineLpNorm p f` for `s > 0`. -/
theorem realLineLpNorm_comp_mul_left {s : ℝ} (hs : 0 < s) (p : ℝ≥0∞) (f : ℝ → ℝ) :
    realLineLpNorm p (fun x ↦ f (s * x)) = s ^ (-(1 / p.toReal)) * realLineLpNorm p f := by
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ s * x
      invFun := fun y ↦ s⁻¹ * y
      left_inv := fun x ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      right_inv := fun y ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hmap : Measure.map e volume = ENNReal.ofReal |s⁻¹| • volume := by
    have hsm : (e : ℝ → ℝ) = fun x ↦ s • x := funext fun _ ↦ rfl
    rw [hsm, Measure.map_addHaar_smul volume hs.ne']; simp
  have hel : eLpNorm (fun x ↦ f (s * x)) p volume =
      ENNReal.ofReal s⁻¹ ^ (1 / p).toReal * eLpNorm f p volume := by
    rw [show (fun x ↦ f (s * x)) = f ∘ e from rfl, ← e.measurableEmbedding.eLpNorm_map_measure,
      hmap, eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul,
      abs_of_pos (inv_pos.mpr hs)]
  rw [realLineLpNorm_def, realLineLpNorm_def, hel, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (inv_pos.mpr hs).le, toReal_one_div_ennreal, Real.inv_rpow hs.le,
    ← Real.rpow_neg hs.le]

/-- **Hölder interpolation between `L^{p₀}(ℝ)` and `L^∞(ℝ)`:** for `1 ≤ p₀ ≤ p < ∞`, with
`α = p₀.toReal / p.toReal`, any `f ∈ L^{p₀}(ℝ) ∩ L^∞(ℝ)` lies in `L^p(ℝ)` and satisfies
`‖f‖_{L^p(ℝ)} ≤ ‖f‖_{L^{p₀}(ℝ)} ^ α * ‖f‖_{L^∞(ℝ)} ^ (1 - α)`. -/
theorem realLineLpNorm_le_of_lt_top_of_top {p₀ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀p : p₀ ≤ p) (hp_top : p ≠ ⊤)
    {f : ℝ → ℝ} (hf₀ : MemLp f p₀ volume) (hf_top : MemLp f ⊤ volume) :
    MemLp f p volume ∧
    realLineLpNorm p f ≤
      realLineLpNorm p₀ f ^ (p₀.toReal / p.toReal) *
        realLineLpNorm ⊤ f ^ (1 - p₀.toReal / p.toReal) := by
  have hp₀_ne_zero : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₀_ne_top : p₀ ≠ ⊤ := ne_top_of_le_ne_top hp_top hp₀p
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_ne_zero hp₀_ne_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (hp₀_ne_zero.bot_lt.trans_le hp₀p).ne' hp_top
  let α : ℝ := p₀.toReal / p.toReal
  have hα_pos : 0 < α := div_pos hp₀_pos hp_pos
  have hα_le : α ≤ 1 := (div_le_one hp_pos).mpr (ENNReal.toReal_mono hp_top hp₀p)
  let θ : ℝ := 1 - α
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hα_le, sub_le_self 1 hα_pos.le⟩
  have h1θ : 1 - θ = α := by dsimp [θ]; ring
  have hinv_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * (⊤ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, h1θ, ← ENNReal.ofReal_toReal hp_top,
      ← ENNReal.ofReal_toReal hp₀_ne_top, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_inv_of_pos hp₀_pos, ← ENNReal.ofReal_mul hα_pos.le]
    congr 1; dsimp [α]; field_simp [hp₀_pos.ne', hp_pos.ne']
  have hel := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := volume) (f := f) hθ_mem hinv_eq
  rw [h1θ] at hel
  have hne : eLpNorm f p₀ volume ^ α * eLpNorm f ⊤ volume ^ θ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα_pos.le hf₀.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hθ_mem.1 hf_top.eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono hne hel
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal
  exact ⟨hf₀.of_le_of_le hf_top hp₀_ne_zero hp₀p le_top, hreal⟩

end RealLineLpNorm

/-! ### Section 2: Finite 1D open-interval cover discarding lemma (`multiplicity ≤ 2`) -/

section IntervalCover

private lemma exists_subfinset_iUnion_eq_multiplicity_le_two {ι : Type*}
    (n : ℕ) : ∀ (S : Finset ι), S.card = n → ∀ (l r : ι → ℝ),
      ∃ J ⊆ S, (⋃ i ∈ S, Ioo (l i) (r i) ⊆ ⋃ i ∈ J, Ioo (l i) (r i)) ∧
        ∀ x : ℝ, (J.filter fun i ↦ x ∈ Ioo (l i) (r i)).card ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn l r
    classical
    by_cases hsub : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ l j ≤ l i ∧ r i ≤ r j
    · obtain ⟨i, hi, j, hj, hij, hlj, hrj⟩ := hsub
      obtain ⟨J, hJS, hcov, hmult⟩ := ih (S.erase i).card
        (by rw [← hn]; exact Finset.card_erase_lt_of_mem hi) (S.erase i) rfl l r
      refine ⟨J, hJS.trans (Finset.erase_subset i S), fun x hx ↦ ?_, hmult⟩
      obtain ⟨k, hkS, hxk⟩ := mem_iUnion₂.mp hx
      by_cases hki : k = i
      · subst hki
        exact hcov (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩,
          Ioo_subset_Ioo hlj hrj hxk⟩)
      · exact hcov (mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, hkS⟩, hxk⟩)
    · push Not at hsub
      have hlinj : Set.InjOn l S := fun i hi j hj hij ↦ by
        by_contra hne
        rcases le_total (r i) (r j) with hri | hrj
        · exact (hsub i hi j hj hne hij.symm.le).not_ge hri
        · exact (hsub j hj i hi (Ne.symm hne) hij.le).not_ge hrj
      let T : Finset ℝ := S.image l
      let e : Fin S.card ≃o (T : Set ℝ) := T.orderIsoOfFin (Finset.card_image_of_injOn hlinj)
      choose f hfS hfl using fun k : Fin S.card ↦
        Finset.mem_image.mp (Finset.mem_coe.mp (e k).2)
      have hf_inj : Function.Injective f := fun a b hab ↦
        e.injective (Subtype.ext (by rw [← hfl a, ← hfl b, hab]))
      have hf_surj : ∀ i ∈ S, ∃ k : Fin S.card, f k = i := fun i hi ↦ by
        let k := e.symm ⟨l i, Finset.mem_coe.mpr (Finset.mem_image_of_mem l hi)⟩
        refine ⟨k, hlinj (hfS k) hi ?_⟩
        rw [hfl k]; exact congrArg Subtype.val (e.apply_symm_apply _)
      have hstrictL : StrictMono (fun k ↦ l (f k)) := fun a b hab ↦ by
        dsimp only; rw [hfl a, hfl b]; exact e.strictMono hab
      have hstrictR : StrictMono (fun k ↦ r (f k)) := fun a b hab ↦ by
        by_contra hle; rw [not_lt] at hle
        exact (hsub (f b) (hfS b) (f a) (hfS a) (fun h ↦ hab.ne (hf_inj h).symm)
          (hstrictL hab).le).not_ge hle
      by_cases htriple : ∃ a b c : Fin S.card, a < b ∧ b < c ∧ l (f c) < r (f a)
      · obtain ⟨a, b, c, hab, hbc, hca⟩ := htriple
        obtain ⟨J, hJS, hcov, hmult⟩ := ih (S.erase (f b)).card
          (by rw [← hn]; exact Finset.card_erase_lt_of_mem (hfS b)) (S.erase (f b)) rfl l r
        refine ⟨J, hJS.trans (Finset.erase_subset (f b) S), fun x hx ↦ ?_, hmult⟩
        obtain ⟨k, hkS, hxk⟩ := mem_iUnion₂.mp hx
        by_cases hkfb : k = f b
        · subst hkfb
          rcases lt_or_ge x (r (f a)) with hxa | hxa
          · exact hcov (mem_iUnion₂.mpr ⟨f a, Finset.mem_erase.mpr
              ⟨fun h ↦ hab.ne (hf_inj h), hfS a⟩, (hstrictL hab).trans hxk.1, hxa⟩)
          · exact hcov (mem_iUnion₂.mpr ⟨f c, Finset.mem_erase.mpr
              ⟨fun h ↦ hbc.ne' (hf_inj h), hfS c⟩, hca.trans_le hxa, hxk.2.trans (hstrictR hbc)⟩)
        · exact hcov (mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hkfb, hkS⟩, hxk⟩)
      · push Not at htriple
        refine ⟨S, Finset.Subset.rfl, fun _ hx ↦ hx, fun x ↦ ?_⟩
        let A : Finset (Fin S.card) :=
          Finset.univ.filter fun k ↦ x ∈ Ioo (l (f k)) (r (f k))
        have hsub_img : S.filter (fun i ↦ x ∈ Ioo (l i) (r i)) ⊆ A.image f := by
          intro i hi; rw [Finset.mem_filter] at hi
          obtain ⟨k, rfl⟩ := hf_surj i hi.1
          exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi.2⟩, rfl⟩
        refine ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans ?_
        by_contra hgt; rw [not_le] at hgt
        have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
        let a := A.min' hA_ne
        have haA : a ∈ A := Finset.min'_mem A hA_ne
        let B := A.erase a
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haA]; omega)
        let c := B.max' hB_ne
        have hcB : c ∈ B := Finset.max'_mem B hB_ne
        have hcA : c ∈ A := Finset.erase_subset a A hcB
        obtain ⟨b, hbC⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hcB, Finset.card_erase_of_mem haA]; omega :
          0 < (B.erase c).card)
        have hbB : b ∈ B := Finset.erase_subset c B hbC
        have hbA : b ∈ A := Finset.erase_subset a A hbB
        exact (htriple a b c
          (lt_of_le_of_ne (A.min'_le b hbA) (Finset.mem_erase.mp hbB).1.symm)
          (lt_of_le_of_ne (B.le_max' b hbB) (Finset.mem_erase.mp hbC).1)).not_gt
          ((Finset.mem_filter.mp hcA).2.1.trans (Finset.mem_filter.mp haA).2.2)

/-- **One-dimensional finite open-interval cover discarding lemma (`multiplicity ≤ 2`).**
Given a finite family of open intervals `Ioo (l i) (r i)` indexed by `S` covering a set `E`,
there exists a sub-finset `J ⊆ S` still covering `E` such that every point `x : ℝ` lies in at
most `2` intervals of `J`. -/
theorem exists_subcover_multiplicity_le_two {ι : Type*}
    (S : Finset ι) (l r : ι → ℝ) {E : Set ℝ} (hcov : E ⊆ ⋃ i ∈ S, Ioo (l i) (r i)) :
    ∃ J ⊆ S, E ⊆ ⋃ i ∈ J, Ioo (l i) (r i) ∧
      ∀ x : ℝ, (J.filter fun i ↦ x ∈ Ioo (l i) (r i)).card ≤ 2 := by
  obtain ⟨J, hJS, hU, hmult⟩ := exists_subfinset_iUnion_eq_multiplicity_le_two S.card S rfl l r
  exact ⟨J, hJS, hcov.trans hU, hmult⟩

/-- Equivalent indicator-sum formulation of multiplicity `≤ 2` for open intervals: if every `x`
belongs to at most `2` intervals `Ioo (l i) (r i)` (`i ∈ J`), then
`∑ i ∈ J, (Ioo (l i) (r i)).indicator (1 : ℝ → ℝ) x ≤ 2`. -/
theorem sum_indicator_Ioo_le_two_of_card_le_two {ι : Type*} (J : Finset ι) (l r : ι → ℝ)
    (hmult : ∀ x : ℝ, (J.filter fun i ↦ x ∈ Ioo (l i) (r i)).card ≤ 2) (x : ℝ) :
    ∑ i ∈ J, (Ioo (l i) (r i)).indicator (1 : ℝ → ℝ) x ≤ 2 := by
  have hsum : ∑ i ∈ J, (Ioo (l i) (r i)).indicator (1 : ℝ → ℝ) x =
      ((J.filter fun i ↦ x ∈ Ioo (l i) (r i)).card : ℝ) := by
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  rw [hsum]; exact_mod_cast hmult x

end IntervalCover

/-! ### Section 3: Vanishing top derivative and polynomial triviality in `L^q(ℝ)` -/

section VanishingTopDeriv

private lemma exists_poly_degreeLT_of_iteratedDeriv_eq_const :
    ∀ (k : ℕ) (g : ℝ → ℝ), ContDiff ℝ k g → ∀ c : ℝ,
      (∀ x : ℝ, iteratedDeriv k g x = c) →
      ∃ P : Polynomial ℝ, P ∈ Polynomial.degreeLT ℝ (k + 1) ∧ ∀ x : ℝ, g x = P.eval x
  | 0, g, _, c, hc => ⟨Polynomial.C c,
      Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (by norm_cast)),
      fun x ↦ by simpa only [iteratedDeriv_zero, Polynomial.eval_C] using hc x⟩
  | k + 1, g, hg, c, hc => by
      have hg' : ContDiff ℝ k (deriv g) := by
        rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from by push_cast; rfl,
          contDiff_succ_iff_deriv] at hg
        exact hg.2.2
      obtain ⟨Q, hQmem, hQ⟩ := exists_poly_degreeLT_of_iteratedDeriv_eq_const k (deriv g) hg' c
        fun x ↦ by rw [← iteratedDeriv_succ']; exact hc x
      let P : Polynomial ℝ := Polynomial.C (g 0) + ∑ i ∈ Finset.range (k + 1),
        Polynomial.C (Q.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)
      have hPmem : P ∈ Polynomial.degreeLT ℝ (k + 2) := by
        rw [Polynomial.mem_degreeLT]
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt
          (Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos (k + 1)))
          ((Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2
            fun i hi ↦ (Polynomial.degree_C_mul_X_pow_le (i + 1) _).trans_lt
              (by norm_cast; exact Nat.succ_lt_succ (Finset.mem_range.mp hi)))))
      have hPderiv : P.derivative = Q := by
        have hsum_d : P.derivative = ∑ i ∈ Finset.range (k + 1),
            Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
          dsimp only [P]
          rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
            Polynomial.derivative_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, Nat.cast_add, Nat.cast_one]
          rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ (by positivity),
            Nat.add_sub_cancel]
        rw [hsum_d]
        by_cases h0 : Q = 0
        · subst h0; simp
        · have hlt : Q.natDegree < k + 1 := by
            have h := Polynomial.mem_degreeLT.mp hQmem
            rw [Polynomial.degree_eq_natDegree h0] at h
            exact WithBot.coe_lt_coe.mp h
          simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
          exact (Polynomial.as_sum_range' Q (k + 1) hlt).symm
      have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
      have hdiff_zero : ∀ x : ℝ, deriv (fun y ↦ g y - P.eval y) x = 0 := fun x ↦ by
        rw [((hg_diff x).hasDerivAt.fun_sub P.differentiableAt.hasDerivAt).deriv, hQ x, P.deriv,
          hPderiv, sub_self]
      have hconst := fun x ↦ is_const_of_deriv_eq_zero
        (fun y ↦ (hg_diff y).sub P.differentiableAt) hdiff_zero x 0
      have hP0 : P.eval 0 = g 0 := by
        dsimp only [P]
        rw [Polynomial.eval_add, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
        simp
      refine ⟨P, hPmem, fun x ↦ ?_⟩
      have hcx := hconst x; dsimp only [Pi.sub_apply] at hcx; linarith

private lemma eq_zero_of_poly_memLp {q : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤)
    {P : Polynomial ℝ} (hP : MemLp (fun x : ℝ ↦ P.eval x) q volume) : P = 0 := by
  by_contra hne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq_lo).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_hi
  have hbelow : ∃ (c R : ℝ), 0 < c ∧ ∀ x : ℝ, R ≤ x → c ≤ |P.eval x| := by
    by_cases hdeg : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hne ⊢
      exact ⟨|P.coeff 0|, 0, abs_pos.mpr fun h ↦ hne (by simp [h]), fun _ _ ↦ by simp⟩
    · let d := P.natDegree; let a := P.leadingCoeff
      have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      let S : ℝ := ∑ i ∈ Finset.range d, |P.coeff i|
      refine ⟨|a| / 2, max 1 (2 * S / |a|), by positivity, fun x hx ↦ ?_⟩
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hxS : 2 * S / |a| ≤ x := (le_max_right _ _).trans hx
      have hPeq : P = monomial d a + ∑ i ∈ Finset.range d, monomial i (P.coeff i) := by
        conv_lhs => rw [Polynomial.as_sum_range P, Finset.sum_range_succ, add_comm]
        rfl
      have heval : P.eval x = a * x ^ d + ∑ i ∈ Finset.range d, P.coeff i * x ^ i := by
        conv_lhs => rw [hPeq, Polynomial.eval_add, Polynomial.eval_monomial]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      have htail : |∑ i ∈ Finset.range d, P.coeff i * x ^ i| ≤ S * x ^ (d - 1) := by
        calc |∑ i ∈ Finset.range d, P.coeff i * x ^ i|
            ≤ ∑ i ∈ Finset.range d, |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range d, |P.coeff i| * x ^ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hx1)]
          _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * x ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact pow_le_pow_right₀ hx1 (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
          _ = S * x ^ (d - 1) := (Finset.sum_mul _ _ _).symm
      have htail2 : S * x ^ (d - 1) ≤ (|a| / 2) * x ^ d := by
        have hS_le : S ≤ (|a| / 2) * x := by
          have := mul_le_mul_of_nonneg_left hxS (abs_pos.mpr ha).le
          rw [mul_div_cancel₀ _ (abs_pos.mpr ha).ne'] at this; linarith
        rw [show x ^ d = x * x ^ (d - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hdeg)], ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hS_le (pow_nonneg (zero_le_one.trans hx1) _)
      have hlead : |a| * x ^ d = |a * x ^ d| := by
        rw [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hx1)]
      have hxd1 : 1 ≤ x ^ d := one_le_pow₀ hx1
      have hsub := abs_sub_abs_le_abs_sub (a * x ^ d) (-(∑ i ∈ Finset.range d, P.coeff i * x ^ i))
      rw [sub_neg_eq_add, abs_neg, ← heval, ← hlead] at hsub
      nlinarith [abs_pos.mpr ha]
  obtain ⟨c, R, hc_pos, hR⟩ := hbelow
  have htop_lt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq_hi hP.eLpNorm_lt_top
  have hconst_pos : 0 < ENNReal.ofReal c ^ q.toReal :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc_pos) ENNReal.ofReal_ne_top
  have hge_top : (⊤ : ℝ≥0∞) ≤ ∫⁻ x : ℝ, ‖P.eval x‖ₑ ^ q.toReal ∂volume := calc
    (⊤ : ℝ≥0∞) = ENNReal.ofReal c ^ q.toReal * volume (Ici R) := by
        rw [Real.volume_Ici, ENNReal.mul_top hconst_pos.ne']
    _ = ∫⁻ _x in Ici R, ENNReal.ofReal c ^ q.toReal ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Ici R, ‖P.eval x‖ₑ ^ q.toReal ∂volume := setLIntegral_mono' measurableSet_Ici
        fun x hx ↦ ENNReal.rpow_le_rpow
          (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hR x hx)) hq_pos.le
    _ ≤ ∫⁻ x : ℝ, ‖P.eval x‖ₑ ^ q.toReal ∂volume := setLIntegral_le_lintegral _ _
  exact absurd (hge_top.trans_lt htop_lt) (lt_irrefl ⊤)

/-- **Polynomial rigidity for vanishing top weak derivative in `L^q(ℝ)`:** if `1 ≤ q < ∞`,
`g ∈ C^{m-1}(ℝ) ∩ L^q(ℝ)`, and the weak derivative `um` of `iteratedDeriv (m - 1) g` vanishes
almost everywhere on `ℝ`, then `g = 0`. -/
theorem eq_zero_of_contDiff_weakDeriv_top_ae_zero {m : ℕ}
    {q : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) {g um : ℝ → ℝ}
    (hgCD : ContDiff ℝ (m - 1 : ℕ) g)
    (hweak : HasWeakLineDerivOn volume ⊤ (iteratedDeriv (m - 1) g) um 1)
    (hg_mem : MemLp g q volume) (hum0 : um =ᵐ[volume] 0) :
    g = 0 := by
  have hweak0 := hweak.congr_ae_deriv (ae_restrict_of_ae hum0)
  obtain ⟨c, hc⟩ := hweak0.exists_ae_eq_add_intervalIntegral_top 0
  have hc_ae : iteratedDeriv (m - 1) g =ᵐ[volume] fun _ ↦ c := by
    filter_upwards [hc] with x hx
    simpa only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero] using hx
  have hc_all : ∀ x : ℝ, iteratedDeriv (m - 1) g x = c := congrFun
    ((Continuous.ae_eq_iff_eq volume
      (hgCD.continuous_iteratedDeriv (m - 1) (by exact_mod_cast le_rfl)) continuous_const).mp hc_ae)
  obtain ⟨P, _, hP⟩ := exists_poly_degreeLT_of_iteratedDeriv_eq_const (m - 1) g hgCD c hc_all
  have hP0 := eq_zero_of_poly_memLp hq_lo hq_hi (hg_mem.ae_eq (EventuallyEq.of_eq (funext hP)))
  ext x; rw [hP x, hP0, Polynomial.eval_zero, Pi.zero_apply]

end VanishingTopDeriv

/-! ### Section 4: Balanced `L^{p₀}` step (`θ = j / m`) -/

section BalancedStep

private lemma continuousOn_intervalLpNorm_symm {s : ℝ≥0∞} (hs_lo : 1 ≤ s) (hs_hi : s ≠ ⊤)
    {f : ℝ → ℝ} (hf : MemLp f s volume) (x : ℝ) :
    ContinuousOn (fun h : ℝ ↦ intervalLpNorm s (x - h / 2) (x + h / 2) f) (Ici 0) := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs_lo).ne'
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_hi
  let F : ℝ → ℝ := fun t ↦ |f t| ^ s.toReal
  have hF_int : Integrable F volume := by
    simpa only [F, Real.norm_eq_abs] using hf.integrable_norm_rpow hs0 hs_hi
  have hprim : Continuous fun b : ℝ ↦ ∫ t in x..b, F t :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hF_int.intervalIntegrable) x
  have hI_cont : Continuous fun h : ℝ ↦ ∫ t in (x - h / 2)..(x + h / 2), F t := by
    have heq : (fun h : ℝ ↦ ∫ t in (x - h / 2)..(x + h / 2), F t) =
        fun h : ℝ ↦ (∫ t in x..(x + h / 2), F t) - (∫ t in x..(x - h / 2), F t) := funext fun h ↦
      (intervalIntegral.integral_interval_sub_left
        hF_int.intervalIntegrable hF_int.intervalIntegrable).symm
    rw [heq]
    exact (hprim.comp (continuous_const.add (continuous_id.div_const 2))).sub
      (hprim.comp (continuous_const.sub (continuous_id.div_const 2)))
  refine (hI_cont.rpow_const (p := s.toReal⁻¹)
    (fun _ ↦ Or.inr (by positivity))).continuousOn.congr fun h hh ↦ ?_
  have hle : x - h / 2 ≤ x + h / 2 := by linarith [mem_Ici.mp hh]
  dsimp only
  rw [intervalLpNorm_def, MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hs0 hs_hi
      (hf.restrict _).aestronglyMeasurable,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  simp only [F, Real.norm_eq_abs]

private lemma exists_symm_interval_positive_lower_bound {r : ℝ≥0∞} (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤)
    {um : ℝ → ℝ} (hum : MemLp um r volume) (hum_pos : 0 < realLineLpNorm r um) :
    ∃ (R₀ c₀ : ℝ), 0 < R₀ ∧ 0 < c₀ ∧
      ∀ x h : ℝ, 2 * (|x| + R₀) ≤ h → c₀ ≤ intervalLpNorm r (x - h / 2) (x + h / 2) um := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr_lo).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_hi
  let F : ℝ → ℝ := fun t ↦ |um t| ^ r.toReal
  have hF_int : Integrable F volume := by
    simpa only [F, Real.norm_eq_abs] using hum.integrable_norm_rpow hr0 hr_hi
  have hnorm_eq : realLineLpNorm r um = (∫ t, F t) ^ (1 / r.toReal) := by
    rw [realLineLpNorm_def, MeasureTheory.toReal_eLpNorm,
      MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hr0 hr_hi hum.aestronglyMeasurable]
    simp only [F, Real.norm_eq_abs, one_div]
  have hI_pos : 0 < ∫ t, F t := by
    by_contra hle; rw [not_lt] at hle
    have h0 : ∫ t, F t = 0 :=
      le_antisymm hle (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    rw [hnorm_eq, h0, Real.zero_rpow (one_div_pos.mpr hr_pos).ne'] at hum_pos
    exact lt_irrefl 0 hum_pos
  let I : ℕ → Set ℝ := fun n ↦ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have htend : Tendsto (fun n : ℕ ↦ ∫ t in I n, F t) atTop (𝓝 (∫ t, F t)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∫ t, (I n).indicator F t) atTop (𝓝 (∫ t, F t)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence F
        (fun n ↦ hF_int.aestronglyMeasurable.indicator measurableSet_Ioo) hF_int
        (fun n ↦ Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
      · rw [Real.norm_eq_abs]
        by_cases ht : t ∈ I n
        · rw [indicator_of_mem ht, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        · rw [indicator_of_notMem ht, abs_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
      · obtain ⟨N, hN⟩ := exists_nat_gt |t|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
        have hlt := abs_lt.mp (hN.trans_le hNn)
        have ht : t ∈ I n := ⟨by linarith, by linarith⟩
        exact (indicator_of_mem ht F).symm
    have h2 : (fun n : ℕ ↦ ∫ t, (I n).indicator F t) = fun n : ℕ ↦ ∫ t in I n, F t :=
      funext fun n ↦ MeasureTheory.integral_indicator measurableSet_Ioo
    rw [h2] at h1; exact h1
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (htend.eventually (lt_mem_nhds (by linarith : (∫ t, F t) / 2 < ∫ t, F t)))
  let R₀ : ℝ := (n : ℝ) + 1
  let c₀ : ℝ := ((∫ t, F t) / 2) ^ (1 / r.toReal)
  refine ⟨R₀, c₀, by positivity, Real.rpow_pos_of_pos (by positivity) _, fun x h hh ↦ ?_⟩
  have hsub : Ioo (-R₀) R₀ ⊆ Ioo (x - h / 2) (x + h / 2) :=
    Ioo_subset_Ioo (by linarith [neg_abs_le x, le_abs_self x])
      (by linarith [neg_abs_le x, le_abs_self x])
  have hc₀_le : c₀ ≤ intervalLpNorm r (-R₀) R₀ um := by
    rw [intervalLpNorm_def, MeasureTheory.toReal_eLpNorm,
      MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hr0 hr_hi
        (hum.restrict _).aestronglyMeasurable, ← one_div]
    simp only [Real.norm_eq_abs]
    exact Real.rpow_le_rpow (by positivity) (hn n le_rfl).le (one_div_pos.mpr hr_pos).le
  refine hc₀_le.trans ?_
  rw [intervalLpNorm_def, intervalLpNorm_def]
  exact ENNReal.toReal_mono (hum.restrict _).eLpNorm_ne_top
    (eLpNorm_mono_measure um (Measure.restrict_mono hsub le_rfl))

private lemma exists_balanced_step_width
    {q r : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤)
    {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) {g um : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_mem : MemLp g q volume) (hum_mem : MemLp um r volume)
    (hg_pos : 0 < realLineLpNorm q g) (hum_pos : 0 < realLineLpNorm r um)
    {R₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ x h : ℝ, 2 * (|x| + R₀) ≤ h → c₀ ≤ intervalLpNorm r (x - h / 2) (x + h / 2) um)
    {p₀ : ℝ≥0∞} {x ε : ℝ} (hε : 0 < ε) (hx_lb : ε ≤ |g x|) :
    ∃ h > 0,
      h ^ (-(j : ℝ) + (1 / p₀.toReal - 1 / q.toReal)) *
          intervalLpNorm q (x - h / 2) (x + h / 2) g =
        h ^ ((m : ℝ) - j + (1 / p₀.toReal - 1 / r.toReal)) *
          intervalLpNorm r (x - h / 2) (x + h / 2) um := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq_lo).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_hi
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr_lo).ne' hr_hi
  have h1r : 1 / r.toReal ≤ 1 :=
    div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hr_hi hr_lo) hr_pos.le
  let a_q : ℝ := -(j : ℝ) + (1 / p₀.toReal - 1 / q.toReal)
  let a_r : ℝ := (m : ℝ) - j + (1 / p₀.toReal - 1 / r.toReal)
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have ha_diff_pos : 0 < a_r - a_q := by
    have hdiff : a_r - a_q = (m : ℝ) + (1 / q.toReal - 1 / r.toReal) := by dsimp [a_r, a_q]; ring
    linarith [one_div_pos.mpr hq_pos]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 2) (half_pos hε)
  let A : ℝ := realLineLpNorm r um; let B : ℝ := realLineLpNorm q g
  let h₁ : ℝ := min δ (min 1 ((ε / 2) / A))
  have hh₁_pos : 0 < h₁ := lt_min hδ_pos (lt_min one_pos (div_pos (half_pos hε) hum_pos))
  have hh₁_δ : h₁ ≤ δ := min_le_left _ _
  have hh₁_1 : h₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hh₁_r : h₁ ≤ (ε / 2) / A := (min_le_right _ _).trans (min_le_right _ _)
  have hphi_lb : (ε / 2) * h₁ ^ (-(j : ℝ) + 1 / p₀.toReal) ≤
      h₁ ^ a_q * intervalLpNorm q (x - h₁ / 2) (x + h₁ / 2) g := by
    have hae : ∀ᵐ y ∂volume.restrict (Ioo (x - h₁ / 2) (x + h₁ / 2)),
        ‖(fun _ : ℝ ↦ ε / 2) y‖ ≤ ‖g y‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      have hsub_y := abs_sub_abs_le_abs_sub (g x) (g y)
      rw [← Real.dist_eq, dist_comm] at hsub_y
      rw [Real.norm_of_nonneg (half_pos hε).le, Real.norm_eq_abs]; linarith [hδ hdist]
    have hconst_le : intervalLpNorm q (x - h₁ / 2) (x + h₁ / 2) (fun _ ↦ ε / 2) ≤
        intervalLpNorm q (x - h₁ / 2) (x + h₁ / 2) g := by
      rw [intervalLpNorm_def, intervalLpNorm_def]
      exact ENNReal.toReal_mono (hg_mem.restrict _).eLpNorm_ne_top
        (eLpNorm_mono_ae aestronglyMeasurable_const hae)
    rw [intervalLpNorm_const hq0 (by linarith : x - h₁ / 2 < x + h₁ / 2) (ε / 2),
      abs_of_pos (half_pos hε), show (x + h₁ / 2) - (x - h₁ / 2) = h₁ by ring] at hconst_le
    calc (ε / 2) * h₁ ^ (-(j : ℝ) + 1 / p₀.toReal)
        = h₁ ^ a_q * (h₁ ^ (1 / q.toReal) * (ε / 2)) := by
          rw [mul_comm (h₁ ^ (1 / q.toReal)) (ε / 2), ← mul_assoc, mul_comm (h₁ ^ a_q),
            mul_assoc, ← Real.rpow_add hh₁_pos]
          congr 2; dsimp [a_q]; ring
      _ ≤ h₁ ^ a_q * intervalLpNorm q (x - h₁ / 2) (x + h₁ / 2) g :=
          mul_le_mul_of_nonneg_left hconst_le (Real.rpow_pos_of_pos hh₁_pos _).le
  have hpsi_ub : h₁ ^ a_r * intervalLpNorm r (x - h₁ / 2) (x + h₁ / 2) um ≤
      (ε / 2) * h₁ ^ (-(j : ℝ) + 1 / p₀.toReal) := by
    have hpow_le : h₁ ^ ((m : ℝ) - 1 / r.toReal) ≤ (ε / 2) / A :=
      (Real.rpow_le_rpow_of_exponent_ge (y := (m : ℝ) - 1 / r.toReal) (z := 1)
        hh₁_pos hh₁_1 (by linarith)).trans (by simpa only [Real.rpow_one] using hh₁_r)
    have hmul_le : A * h₁ ^ ((m : ℝ) - 1 / r.toReal) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hpow_le hum_pos.le).trans_eq (mul_div_cancel₀ _ hum_pos.ne')
    calc h₁ ^ a_r * intervalLpNorm r (x - h₁ / 2) (x + h₁ / 2) um
        ≤ h₁ ^ a_r * A := mul_le_mul_of_nonneg_left
          (intervalLpNorm_le_realLineLpNorm _ _ hum_mem) (Real.rpow_pos_of_pos hh₁_pos _).le
      _ = (A * h₁ ^ ((m : ℝ) - 1 / r.toReal)) * h₁ ^ (-(j : ℝ) + 1 / p₀.toReal) := by
          rw [mul_assoc, ← Real.rpow_add hh₁_pos, mul_comm _ A]; congr 2; dsimp [a_r]; ring
      _ ≤ (ε / 2) * h₁ ^ (-(j : ℝ) + 1 / p₀.toReal) :=
          mul_le_mul_of_nonneg_right hmul_le (Real.rpow_pos_of_pos hh₁_pos _).le
  let h₂ : ℝ := max (h₁ + 1) (max (2 * (|x| + R₀)) ((B / c₀) ^ (1 / (a_r - a_q))))
  have hh₁_lt_h₂ : h₁ < h₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hh₂_pos : 0 < h₂ := hh₁_pos.trans hh₁_lt_h₂
  have hratio_le : B / c₀ ≤ h₂ ^ (a_r - a_q) := by
    have h1 : (B / c₀) ^ (1 / (a_r - a_q)) ≤ h₂ := (le_max_right _ _).trans (le_max_right _ _)
    have h := Real.rpow_le_rpow (by positivity) h1 ha_diff_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel ha_diff_pos.ne', Real.rpow_one] at h
  have hphi_ub2 : h₂ ^ a_q * intervalLpNorm q (x - h₂ / 2) (x + h₂ / 2) g ≤ h₂ ^ a_q * B :=
    mul_le_mul_of_nonneg_left (intervalLpNorm_le_realLineLpNorm _ _ hg_mem)
      (Real.rpow_pos_of_pos hh₂_pos _).le
  have hmid2 : h₂ ^ a_q * B ≤ h₂ ^ a_r * intervalLpNorm r (x - h₂ / 2) (x + h₂ / 2) um := by
    have h1 : h₂ ^ a_q * B ≤ h₂ ^ a_r * c₀ := by
      calc h₂ ^ a_q * B ≤ h₂ ^ a_q * (h₂ ^ (a_r - a_q) * c₀) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hc₀).mp hratio_le)
              (Real.rpow_pos_of_pos hh₂_pos _).le
        _ = h₂ ^ a_r * c₀ := by rw [← mul_assoc, ← Real.rpow_add hh₂_pos]; congr 2; ring
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hlow x h₂ ((le_max_left _ _).trans (le_max_right _ _)))
      (Real.rpow_pos_of_pos hh₂_pos _).le)
  let φ : ℝ → ℝ := fun h ↦ h ^ a_q * intervalLpNorm q (x - h / 2) (x + h / 2) g
  let ψ : ℝ → ℝ := fun h ↦ h ^ a_r * intervalLpNorm r (x - h / 2) (x + h / 2) um
  have hφ_cont : ContinuousOn φ (Icc h₁ h₂) :=
    ((continuousOn_id (s := Icc h₁ h₂)).rpow_const fun _ hh ↦
      Or.inl (hh₁_pos.trans_le hh.1).ne').mul
      ((continuousOn_intervalLpNorm_symm hq_lo hq_hi hg_mem x).mono
        fun _ hh ↦ hh₁_pos.le.trans hh.1)
  have hψ_cont : ContinuousOn ψ (Icc h₁ h₂) :=
    ((continuousOn_id (s := Icc h₁ h₂)).rpow_const fun _ hh ↦
      Or.inl (hh₁_pos.trans_le hh.1).ne').mul
      ((continuousOn_intervalLpNorm_symm hr_lo hr_hi hum_mem x).mono
        fun _ hh ↦ hh₁_pos.le.trans hh.1)
  obtain ⟨h, hh_mem, hh_eq⟩ := isPreconnected_Icc.intermediate_value₂
    (left_mem_Icc.mpr hh₁_lt_h₂.le) (right_mem_Icc.mpr hh₁_lt_h₂.le)
    hψ_cont hφ_cont (hpsi_ub.trans hphi_lb) (by dsimp only [φ, ψ]; exact hphi_ub2.trans hmid2)
  exact ⟨h, hh₁_pos.trans_le hh_mem.1, hh_eq.symm⟩

private lemma eLpNorm_rpow_eq_lintegral_enorm {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f p μ) :
    ENNReal.ofReal ((eLpNorm f p μ).toReal ^ p.toReal) = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma lintegral_rpow_sum_le_two_mul_of_filter_le_two {ι : Type*}
    (J : Finset ι) (l r_end : ι → ℝ)
    (hmult : ∀ x : ℝ, (J.filter fun i ↦ x ∈ Ioo (l i) (r_end i)).card ≤ 2)
    {s : ℝ≥0∞} (hs_lo : 1 ≤ s) (hs_hi : s ≠ ⊤) {f : ℝ → ℝ} (hf : MemLp f s volume) :
    ∑ i ∈ J, intervalLpNorm s (l i) (r_end i) f ^ s.toReal ≤
      2 * realLineLpNorm s f ^ s.toReal := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs_lo).ne'
  have hsum_en : ∑ i ∈ J, ∫⁻ x in Ioo (l i) (r_end i), ‖f x‖ₑ ^ s.toReal ∂volume ≤
      2 * ∫⁻ x : ℝ, ‖f x‖ₑ ^ s.toReal ∂volume := by
    have heq1 : ∑ i ∈ J, ∫⁻ x in Ioo (l i) (r_end i), ‖f x‖ₑ ^ s.toReal ∂volume =
        ∫⁻ x : ℝ, ∑ i ∈ J, (Ioo (l i) (r_end i)).indicator
          (fun y ↦ ‖f y‖ₑ ^ s.toReal) x ∂volume := by
      simp_rw [← lintegral_indicator (measurableSet_Ioo (a := l _) (b := r_end _))]
      exact (lintegral_finsetSum' J fun i _ ↦
        (hf.aestronglyMeasurable.aemeasurable.eNorm.pow_const _).indicator measurableSet_Ioo).symm
    rw [heq1, ← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun x ↦ ?_
    classical
    have hpt : ∑ i ∈ J, (Ioo (l i) (r_end i)).indicator (fun y ↦ ‖f y‖ₑ ^ s.toReal) x =
        ((J.filter fun i ↦ x ∈ Ioo (l i) (r_end i)).card : ℝ≥0∞) * (‖f x‖ₑ ^ s.toReal) := by
      simp only [Set.indicator_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hpt]; gcongr; exact_mod_cast hmult x
  have hle_ofReal : ENNReal.ofReal (∑ i ∈ J, intervalLpNorm s (l i) (r_end i) f ^ s.toReal) ≤
      ENNReal.ofReal (2 * realLineLpNorm s f ^ s.toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (intervalLpNorm_nonneg _ _ _ _) _),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc ∑ i ∈ J, ENNReal.ofReal (intervalLpNorm s (l i) (r_end i) f ^ s.toReal)
        = ∑ i ∈ J, ∫⁻ x in Ioo (l i) (r_end i), ‖f x‖ₑ ^ s.toReal ∂volume :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [intervalLpNorm_def]; exact eLpNorm_rpow_eq_lintegral_enorm hs0 hs_hi (hf.restrict _)
      _ ≤ 2 * ∫⁻ x : ℝ, ‖f x‖ₑ ^ s.toReal ∂volume := hsum_en
      _ = 2 * ENNReal.ofReal (realLineLpNorm s f ^ s.toReal) := by
          rw [realLineLpNorm_def, eLpNorm_rpow_eq_lintegral_enorm hs0 hs_hi hf]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (realLineLpNorm_nonneg _ _) _))).mp hle_ofReal

private lemma stepOne_on_compact_level
    {q r : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤)
    {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m)
    {p₀ : ℝ≥0∞} (hp₀_lo : 1 ≤ p₀) (hp₀_hi : p₀ ≠ ⊤)
    (hp₀_def : 1 / p₀.toReal = (j : ℝ) / m / r.toReal + (1 - (j : ℝ) / m) / q.toReal)
    {C_int : ℝ} (hC_int : 0 < C_int)
    (hInt : ∀ {a b : ℝ}, a < b → ∀ {g um : ℝ → ℝ},
      ContDiff ℝ (m - 1 : ℕ) g →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (iteratedDeriv (m - 1) g) um 1 →
      MemLp um r (volume.restrict (Ioo a b)) →
      MemLp (iteratedDeriv j g) p₀ (volume.restrict (Ioo a b)) ∧
      intervalLpNorm p₀ a b (iteratedDeriv j g) ≤
        C_int * ((b - a) ^ ((m : ℝ) - j + (1 / p₀.toReal - 1 / r.toReal)) *
            intervalLpNorm r a b um +
          (b - a) ^ (-(j : ℝ) + (1 / p₀.toReal - 1 / q.toReal)) *
            intervalLpNorm q a b g))
    {g um : ℝ → ℝ} (hgCD : ContDiff ℝ (m - 1 : ℕ) g)
    (hweak : HasWeakLineDerivOn volume ⊤ (iteratedDeriv (m - 1) g) um 1)
    (hg_mem : MemLp g q volume) (hum_mem : MemLp um r volume)
    (hg_pos : 0 < realLineLpNorm q g) (hum_pos : 0 < realLineLpNorm r um)
    {R₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ x h : ℝ, 2 * (|x| + R₀) ≤ h → c₀ ≤ intervalLpNorm r (x - h / 2) (x + h / 2) um)
    (k : ℕ) :
    ∫⁻ y in Icc (-(k : ℝ)) (k : ℝ) ∩ {y : ℝ | 1 / ((k : ℝ) + 1) ≤ |g y|},
      ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume ≤
      ENNReal.ofReal ((2 * C_int * 2 ^ (1 / p₀.toReal) *
        realLineLpNorm r um ^ ((j : ℝ) / m) *
        realLineLpNorm q g ^ (1 - (j : ℝ) / m)) ^ p₀.toReal) := by
  let E_k : Set ℝ := Icc (-(k : ℝ)) (k : ℝ) ∩ {y : ℝ | 1 / ((k : ℝ) + 1) ≤ |g y|}
  have hEk_cpt : IsCompact E_k := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_le continuous_const hgCD.continuous.abs)) inter_subset_left
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀_lo).ne'
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀_hi
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr_lo).ne' hr_hi
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq_lo).ne' hq_hi
  let θ₀ : ℝ := (j : ℝ) / m
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hθ₀_pos : 0 < θ₀ := div_pos (by exact_mod_cast hj) (by exact_mod_cast (by omega : 0 < m))
  have hθ₀_lt : θ₀ < 1 := (div_lt_one (by exact_mod_cast (by omega : 0 < m))).mpr
    (by exact_mod_cast hjm)
  have h1θ₀_pos : 0 < 1 - θ₀ := sub_pos.mpr hθ₀_lt
  choose h hx_pos hx_bal using fun x : E_k ↦
    exists_balanced_step_width hq_lo hq_hi hr_lo hr_hi hj hjm hgCD.continuous hg_mem hum_mem
      hg_pos hum_pos hc₀ hlow (p₀ := p₀) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) x.2.2
  obtain ⟨S, hScov⟩ := hEk_cpt.elim_finite_subcover
    (fun x : E_k ↦ Ioo (x.1 - h x / 2) (x.1 + h x / 2)) (fun _ ↦ isOpen_Ioo)
    (fun x hx ↦ mem_iUnion.mpr
      ⟨⟨x, hx⟩, by linarith [hx_pos ⟨x, hx⟩], by linarith [hx_pos ⟨x, hx⟩]⟩)
  obtain ⟨J, -, hJcov, hJmult⟩ := exists_subcover_multiplicity_le_two S
    (fun x : E_k ↦ x.1 - h x / 2) (fun x : E_k ↦ x.1 + h x / 2) hScov
  let l : E_k → ℝ := fun x ↦ x.1 - h x / 2
  let r_end : E_k → ℝ := fun x ↦ x.1 + h x / 2
  have hterm_le : ∀ x : E_k,
      intervalLpNorm p₀ (l x) (r_end x) (iteratedDeriv j g) ^ p₀.toReal ≤
        (2 * C_int) ^ p₀.toReal *
          (intervalLpNorm r (l x) (r_end x) um ^ (p₀.toReal * θ₀) *
            intervalLpNorm q (l x) (r_end x) g ^ (p₀.toReal * (1 - θ₀))) := fun x ↦ by
    have hlt : l x < r_end x := by dsimp [l, r_end]; linarith [hx_pos x]
    have hI := (hInt hlt hgCD (hweak.mono le_top) (hum_mem.restrict _)).2
    rw [show r_end x - l x = h x by dsimp [l, r_end]; ring] at hI
    let ψ : ℝ := h x ^ ((m : ℝ) - j + (1 / p₀.toReal - 1 / r.toReal)) *
      intervalLpNorm r (l x) (r_end x) um
    let φ : ℝ := h x ^ (-(j : ℝ) + (1 / p₀.toReal - 1 / q.toReal)) *
      intervalLpNorm q (l x) (r_end x) g
    have hψ_nn : 0 ≤ ψ := mul_nonneg (Real.rpow_pos_of_pos (hx_pos x) _).le
      (intervalLpNorm_nonneg _ _ _ _)
    have hsum_eq : ψ + φ = 2 * (ψ ^ θ₀ * φ ^ (1 - θ₀)) := by
      rw [show φ = ψ from hx_bal x]
      calc ψ + ψ = 2 * ψ := by ring
        _ = 2 * (ψ ^ θ₀ * ψ ^ (1 - θ₀)) := by
            congr 1
            rcases eq_or_lt_of_le hψ_nn with h0 | hpos
            · rw [← h0, Real.zero_rpow hθ₀_pos.ne', Real.zero_rpow h1θ₀_pos.ne', mul_zero]
            · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
    have hexp0 : ((m : ℝ) - j + (1 / p₀.toReal - 1 / r.toReal)) * θ₀ +
        (-(j : ℝ) + (1 / p₀.toReal - 1 / q.toReal)) * (1 - θ₀) = 0 := by
      rw [hp₀_def]; dsimp [θ₀]; field_simp [hm_ne]; ring
    have hcancel : ψ ^ θ₀ * φ ^ (1 - θ₀) =
        intervalLpNorm r (l x) (r_end x) um ^ θ₀ *
          intervalLpNorm q (l x) (r_end x) g ^ (1 - θ₀) := by
      dsimp only [ψ, φ]
      rw [Real.mul_rpow (Real.rpow_pos_of_pos (hx_pos x) _).le (intervalLpNorm_nonneg _ _ _ _),
        Real.mul_rpow (Real.rpow_pos_of_pos (hx_pos x) _).le (intervalLpNorm_nonneg _ _ _ _),
        ← Real.rpow_mul (hx_pos x).le, ← Real.rpow_mul (hx_pos x).le]
      calc (h x ^ (((m : ℝ) - j + (1 / p₀.toReal - 1 / r.toReal)) * θ₀) *
              intervalLpNorm r (l x) (r_end x) um ^ θ₀) *
            (h x ^ ((-(j : ℝ) + (1 / p₀.toReal - 1 / q.toReal)) * (1 - θ₀)) *
              intervalLpNorm q (l x) (r_end x) g ^ (1 - θ₀))
          = (h x ^ (((m : ℝ) - j + (1 / p₀.toReal - 1 / r.toReal)) * θ₀) *
              h x ^ ((-(j : ℝ) + (1 / p₀.toReal - 1 / q.toReal)) * (1 - θ₀))) *
            (intervalLpNorm r (l x) (r_end x) um ^ θ₀ *
              intervalLpNorm q (l x) (r_end x) g ^ (1 - θ₀)) := by ring
        _ = h x ^ (0 : ℝ) * (intervalLpNorm r (l x) (r_end x) um ^ θ₀ *
              intervalLpNorm q (l x) (r_end x) g ^ (1 - θ₀)) := by
            rw [← Real.rpow_add (hx_pos x), hexp0]
        _ = _ := by rw [Real.rpow_zero, one_mul]
    have hI2 : intervalLpNorm p₀ (l x) (r_end x) (iteratedDeriv j g) ≤
        (2 * C_int) * (intervalLpNorm r (l x) (r_end x) um ^ θ₀ *
          intervalLpNorm q (l x) (r_end x) g ^ (1 - θ₀)) := by
      calc intervalLpNorm p₀ (l x) (r_end x) (iteratedDeriv j g) ≤ C_int * (ψ + φ) := hI
        _ = (2 * C_int) * (intervalLpNorm r (l x) (r_end x) um ^ θ₀ *
              intervalLpNorm q (l x) (r_end x) g ^ (1 - θ₀)) := by
            rw [hsum_eq, hcancel]; ring
    refine (Real.rpow_le_rpow (intervalLpNorm_nonneg _ _ _ _) hI2 hp₀_pos.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg
      (intervalLpNorm_nonneg _ _ _ _) _) (Real.rpow_nonneg (intervalLpNorm_nonneg _ _ _ _) _)),
      Real.mul_rpow (Real.rpow_nonneg (intervalLpNorm_nonneg _ _ _ _) _)
        (Real.rpow_nonneg (intervalLpNorm_nonneg _ _ _ _) _),
      ← Real.rpow_mul (intervalLpNorm_nonneg _ _ _ _),
      ← Real.rpow_mul (intervalLpNorm_nonneg _ _ _ _), mul_comm θ₀ p₀.toReal,
      mul_comm (1 - θ₀) p₀.toReal]
  let P : ℝ := r.toReal / (p₀.toReal * θ₀)
  let Q : ℝ := q.toReal / (p₀.toReal * (1 - θ₀))
  have hP_pos : 0 < P := div_pos hr_pos (mul_pos hp₀_pos hθ₀_pos)
  have hQ_pos : 0 < Q := div_pos hq_pos (mul_pos hp₀_pos h1θ₀_pos)
  have hP_inv : 1 / P = p₀.toReal * θ₀ / r.toReal := by dsimp [P]; rw [one_div_div]
  have hQ_inv : 1 / Q = p₀.toReal * (1 - θ₀) / q.toReal := by dsimp [Q]; rw [one_div_div]
  have hinv_PQ : P⁻¹ + Q⁻¹ = 1 := by
    rw [← one_div, ← one_div, hP_inv, hQ_inv]
    calc (p₀.toReal * θ₀) / r.toReal + (p₀.toReal * (1 - θ₀)) / q.toReal
        = p₀.toReal * (θ₀ / r.toReal + (1 - θ₀) / q.toReal) := by ring
      _ = p₀.toReal * (1 / p₀.toReal) := by rw [← hp₀_def]
      _ = 1 := mul_one_div_cancel hp₀_pos.ne'
  have hP_gt : 1 < P := by
    rw [← inv_inv P]
    exact (one_lt_inv₀ (inv_pos.mpr hP_pos)).mpr (by linarith [inv_pos.mpr hQ_pos])
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg J
    (Real.holderConjugate_iff.mpr ⟨hP_gt, hinv_PQ⟩)
    (f := fun x ↦ intervalLpNorm r (l x) (r_end x) um ^ (p₀.toReal * θ₀))
    (g := fun x ↦ intervalLpNorm q (l x) (r_end x) g ^ (p₀.toReal * (1 - θ₀)))
    (fun _ _ ↦ Real.rpow_nonneg (intervalLpNorm_nonneg _ _ _ _) _)
    (fun _ _ ↦ Real.rpow_nonneg (intervalLpNorm_nonneg _ _ _ _) _)
  have hsr : ∀ x ∈ J, (intervalLpNorm r (l x) (r_end x) um ^ (p₀.toReal * θ₀)) ^ P =
      intervalLpNorm r (l x) (r_end x) um ^ r.toReal := fun x _ ↦ by
    rw [← Real.rpow_mul (intervalLpNorm_nonneg _ _ _ _)]
    congr 1; dsimp [P]; field_simp [(mul_pos hp₀_pos hθ₀_pos).ne']
  have hsq : ∀ x ∈ J, (intervalLpNorm q (l x) (r_end x) g ^ (p₀.toReal * (1 - θ₀))) ^ Q =
      intervalLpNorm q (l x) (r_end x) g ^ q.toReal := fun x _ ↦ by
    rw [← Real.rpow_mul (intervalLpNorm_nonneg _ _ _ _)]
    congr 1; dsimp [Q]; field_simp [(mul_pos hp₀_pos h1θ₀_pos).ne']
  have hsum_r : ∑ x ∈ J, (intervalLpNorm r (l x) (r_end x) um ^ (p₀.toReal * θ₀)) ^ P ≤
      2 * realLineLpNorm r um ^ r.toReal :=
    (Finset.sum_congr rfl hsr).trans_le
      (lintegral_rpow_sum_le_two_mul_of_filter_le_two J l r_end hJmult hr_lo hr_hi hum_mem)
  have hsum_q : ∑ x ∈ J, (intervalLpNorm q (l x) (r_end x) g ^ (p₀.toReal * (1 - θ₀))) ^ Q ≤
      2 * realLineLpNorm q g ^ q.toReal :=
    (Finset.sum_congr rfl hsq).trans_le
      (lintegral_rpow_sum_le_two_mul_of_filter_le_two J l r_end hJmult hq_lo hq_hi hg_mem)
  have hholder2 :
      ∑ x ∈ J, intervalLpNorm r (l x) (r_end x) um ^ (p₀.toReal * θ₀) *
          intervalLpNorm q (l x) (r_end x) g ^ (p₀.toReal * (1 - θ₀)) ≤
        2 * (realLineLpNorm r um ^ (p₀.toReal * θ₀) *
          realLineLpNorm q g ^ (p₀.toReal * (1 - θ₀))) := by
    have hmul := mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.rpow_nonneg
        (intervalLpNorm_nonneg _ _ _ _) _) _) hsum_r (div_nonneg zero_le_one hP_pos.le))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.rpow_nonneg
        (intervalLpNorm_nonneg _ _ _ _) _) _) hsum_q (div_nonneg zero_le_one hQ_pos.le))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.rpow_nonneg
        (intervalLpNorm_nonneg _ _ _ _) _) _) _)
      (Real.rpow_nonneg
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (realLineLpNorm_nonneg _ _) _)) _)
    refine hholder.trans (hmul.trans_eq ?_)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (realLineLpNorm_nonneg _ _) _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (realLineLpNorm_nonneg _ _) _),
      ← Real.rpow_mul (realLineLpNorm_nonneg _ _), ← Real.rpow_mul (realLineLpNorm_nonneg _ _),
      hP_inv, hQ_inv,
      show r.toReal * (p₀.toReal * θ₀ / r.toReal) = p₀.toReal * θ₀ by field_simp [hr_pos.ne'],
      show q.toReal * (p₀.toReal * (1 - θ₀) / q.toReal) = p₀.toReal * (1 - θ₀) by
        field_simp [hq_pos.ne'] ]
    have h2 : (2 : ℝ) ^ (p₀.toReal * θ₀ / r.toReal) *
        (2 : ℝ) ^ (p₀.toReal * (1 - θ₀) / q.toReal) = 2 := by
      rw [← Real.rpow_add (by norm_num),
        show p₀.toReal * θ₀ / r.toReal + p₀.toReal * (1 - θ₀) / q.toReal = 1 by
          rw [← hP_inv, ← hQ_inv, one_div, one_div, hinv_PQ], Real.rpow_one]
    calc _ = ((2 : ℝ) ^ (p₀.toReal * θ₀ / r.toReal) * (2 : ℝ) ^ (p₀.toReal * (1 - θ₀) / q.toReal)) *
            (realLineLpNorm r um ^ (p₀.toReal * θ₀) *
              realLineLpNorm q g ^ (p₀.toReal * (1 - θ₀))) := by ring
      _ = _ := by rw [h2]
  have hsum_j : ∑ x ∈ J, intervalLpNorm p₀ (l x) (r_end x) (iteratedDeriv j g) ^ p₀.toReal ≤
      (2 * C_int * 2 ^ (1 / p₀.toReal) * realLineLpNorm r um ^ θ₀ *
        realLineLpNorm q g ^ (1 - θ₀)) ^ p₀.toReal := by
    calc ∑ x ∈ J, intervalLpNorm p₀ (l x) (r_end x) (iteratedDeriv j g) ^ p₀.toReal
        ≤ (2 * C_int) ^ p₀.toReal * ∑ x ∈ J,
            intervalLpNorm r (l x) (r_end x) um ^ (p₀.toReal * θ₀) *
              intervalLpNorm q (l x) (r_end x) g ^ (p₀.toReal * (1 - θ₀)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ hterm_le x
      _ ≤ (2 * C_int) ^ p₀.toReal * (2 * (realLineLpNorm r um ^ (p₀.toReal * θ₀) *
            realLineLpNorm q g ^ (p₀.toReal * (1 - θ₀)))) :=
          mul_le_mul_of_nonneg_left hholder2 (Real.rpow_nonneg (by positivity) _)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (realLineLpNorm_nonneg _ _) _),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (realLineLpNorm_nonneg _ _) _),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp₀_pos.ne', Real.rpow_one,
            ← Real.rpow_mul (realLineLpNorm_nonneg _ _),
            ← Real.rpow_mul (realLineLpNorm_nonneg _ _),
            mul_comm θ₀ p₀.toReal, mul_comm (1 - θ₀) p₀.toReal]
          ring
  have hcont_j : Continuous (iteratedDeriv j g) :=
    hgCD.continuous_iteratedDeriv j (by exact_mod_cast (by omega : j ≤ m - 1))
  have hterm_en : ∀ x ∈ J,
      ENNReal.ofReal (intervalLpNorm p₀ (l x) (r_end x) (iteratedDeriv j g) ^ p₀.toReal) =
        ∫⁻ y in Ioo (l x) (r_end x), ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume := fun x _ ↦ by
    have hmem_loc : MemLp (iteratedDeriv j g) p₀ (volume.restrict (Ioo (l x) (r_end x))) :=
      ContinuousOn.memLp_restrict_of_subset_isCompact hcont_j.continuousOn isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self p₀
    rw [intervalLpNorm_def]; exact eLpNorm_rpow_eq_lintegral_enorm hp₀0 hp₀_hi hmem_loc
  have hbiUnion_le :
      ∫⁻ y in ⋃ x ∈ J, Ioo (l x) (r_end x), ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume ≤
        ∑ x ∈ J, ∫⁻ y in Ioo (l x) (r_end x), ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume := by
    have hs_meas : MeasurableSet (⋃ x ∈ J, Ioo (l x) (r_end x)) :=
      Finset.measurableSet_biUnion J fun _ _ ↦ measurableSet_Ioo
    rw [← lintegral_indicator hs_meas]
    calc ∫⁻ y : ℝ, (⋃ x ∈ J, Ioo (l x) (r_end x)).indicator
          (fun z ↦ ‖iteratedDeriv j g z‖ₑ ^ p₀.toReal) y ∂volume
        ≤ ∫⁻ y : ℝ, ∑ x ∈ J, (Ioo (l x) (r_end x)).indicator
            (fun z ↦ ‖iteratedDeriv j g z‖ₑ ^ p₀.toReal) y ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ ⋃ x ∈ J, Ioo (l x) (r_end x)
          · obtain ⟨x₀, hx₀, hy₀⟩ := mem_iUnion₂.mp hy
            rw [indicator_of_mem hy,
              ← indicator_of_mem hy₀ (fun z ↦ ‖iteratedDeriv j g z‖ₑ ^ p₀.toReal)]
            exact Finset.single_le_sum
              (f := fun x ↦ (Ioo (l x) (r_end x)).indicator
                (fun z ↦ ‖iteratedDeriv j g z‖ₑ ^ p₀.toReal) y)
              (fun _ _ ↦ zero_le) hx₀
          · rw [indicator_of_notMem hy]; exact zero_le
      _ = ∑ x ∈ J, ∫⁻ y in Ioo (l x) (r_end x), ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume := by
          rw [lintegral_finsetSum' J fun _ _ ↦
            (hcont_j.measurable.aemeasurable.eNorm.pow_const _).indicator measurableSet_Ioo]
          exact Finset.sum_congr rfl fun _ _ ↦ lintegral_indicator measurableSet_Ioo _
  calc ∫⁻ y in E_k, ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume
      ≤ ∫⁻ y in ⋃ x ∈ J, Ioo (l x) (r_end x), ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume :=
        lintegral_mono_set hJcov
    _ ≤ ∑ x ∈ J, ∫⁻ y in Ioo (l x) (r_end x), ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume :=
        hbiUnion_le
    _ = ENNReal.ofReal
          (∑ x ∈ J, intervalLpNorm p₀ (l x) (r_end x) (iteratedDeriv j g) ^ p₀.toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg
          (intervalLpNorm_nonneg _ _ _ _) _)]
        exact (Finset.sum_congr rfl hterm_en).symm
    _ ≤ ENNReal.ofReal ((2 * C_int * 2 ^ (1 / p₀.toReal) *
          realLineLpNorm r um ^ θ₀ * realLineLpNorm q g ^ (1 - θ₀)) ^ p₀.toReal) :=
        ENNReal.ofReal_le_ofReal hsum_j

/-- **Balanced-exponent whole-line Gagliardo--Nirenberg estimate (`θ = j / m`):**
for `1 ≤ q, r < ∞` and `0 ≤ j < m`, with balanced exponent
`1 / p₀ = (j / m) / r + (1 - j / m) / q` (`1 ≤ p₀ < ∞`), there exists `C₀ > 0` depending only on
`q, r, m, j` such that every `g ∈ C^{m-1}(ℝ) ∩ L^q(ℝ)` with positive norms and weak `m`-th
derivative `um ∈ L^r(ℝ)` satisfies `iteratedDeriv j g ∈ L^{p₀}(ℝ)` and
`‖g^{(j)}‖_{L^{p₀}(ℝ)} ≤ C₀ * ‖um‖_{L^r(ℝ)}^{j/m} * ‖g‖_{L^q(ℝ)}^{1 - j/m}`. -/
theorem exists_balanced_realLine_bound
    {q r : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤)
    {m j : ℕ} (hjm : j < m) :
    ∃ (p₀ : ℝ≥0∞) (C₀ : ℝ), 1 ≤ p₀ ∧ p₀ ≠ ⊤ ∧ 0 < C₀ ∧
      1 / p₀.toReal = (j : ℝ) / m / r.toReal + (1 - (j : ℝ) / m) / q.toReal ∧
      ∀ {g um : ℝ → ℝ}, ContDiff ℝ (m - 1 : ℕ) g →
        HasWeakLineDerivOn volume ⊤ (iteratedDeriv (m - 1) g) um 1 →
        MemLp g q volume → MemLp um r volume →
        0 < realLineLpNorm q g → 0 < realLineLpNorm r um →
        MemLp (iteratedDeriv j g) p₀ volume ∧
        realLineLpNorm p₀ (iteratedDeriv j g) ≤
          C₀ * realLineLpNorm r um ^ ((j : ℝ) / m) * realLineLpNorm q g ^ (1 - (j : ℝ) / m) := by
  have hm : 1 ≤ m := Nat.one_le_of_lt hjm
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq_lo).ne' hq_hi
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr_lo).ne' hr_hi
  have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_hi hq_lo
  have hr_ge : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_hi hr_lo
  let θ₀ : ℝ := (j : ℝ) / m
  have hθ₀_nn : 0 ≤ θ₀ := by positivity
  have hθ₀_lt : θ₀ < 1 := (div_lt_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hjm)
  let inv_p₀ : ℝ := θ₀ / r.toReal + (1 - θ₀) / q.toReal
  have hinv_pos : 0 < inv_p₀ := by positivity
  have hinv_le : inv_p₀ ≤ 1 := by
    calc inv_p₀ = θ₀ * (1 / r.toReal) + (1 - θ₀) * (1 / q.toReal) := by dsimp [inv_p₀]; ring
      _ ≤ θ₀ * 1 + (1 - θ₀) * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hr_ge hr_pos.le) hθ₀_nn)
          (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hq_ge hq_pos.le) (sub_nonneg.mpr hθ₀_lt.le))
      _ = 1 := by ring
  let p₀ : ℝ≥0∞ := ENNReal.ofReal (1 / inv_p₀)
  have hp₀_lo : 1 ≤ p₀ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ((one_le_div hinv_pos).mpr hinv_le)
  have hp₀_hi : p₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp₀_toReal : 1 / p₀.toReal = inv_p₀ := by
    dsimp [p₀]; rw [ENNReal.toReal_ofReal (one_div_pos.mpr hinv_pos).le, one_div_one_div]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · refine ⟨p₀, 1, hp₀_lo, hp₀_hi, one_pos, hp₀_toReal, fun {g um} _ _ hg_mem _ _ _ ↦ ?_⟩
    have hp₀_eq : p₀ = q := by
      have hp₀' : 1 / p₀.toReal = 1 / q.toReal := by simpa [θ₀, inv_p₀] using hp₀_toReal
      have htr : p₀.toReal = q.toReal := by
        have h := congrArg (1 / ·) hp₀'; simpa only [one_div_one_div] using h
      rw [← ENNReal.ofReal_toReal hp₀_hi, ← ENNReal.ofReal_toReal hq_hi, htr]
    rw [hp₀_eq]
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, sub_zero, Real.rpow_one, one_mul,
      iteratedDeriv_zero]
    exact ⟨hg_mem, le_rfl⟩
  · obtain ⟨C_int, hC_int, hInt⟩ :=
      exists_interval_interpolation_const_of_contDiff hq_lo hq_hi hm hjm
    let C₀ : ℝ := 2 * C_int * 2 ^ (1 / p₀.toReal)
    refine ⟨p₀, C₀, hp₀_lo, hp₀_hi, by positivity, hp₀_toReal,
      fun {g um} hgCD hweak hg_mem hum_mem hg_pos hum_pos ↦ ?_⟩
    obtain ⟨R₀, c₀, _, hc₀, hlow⟩ :=
      exists_symm_interval_positive_lower_bound hr_lo hr_hi hum_mem hum_pos
    have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀_lo).ne'
    have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀_hi
    let E_k : ℕ → Set ℝ := fun k ↦ Icc (-(k : ℝ)) (k : ℝ) ∩ {y : ℝ | 1 / ((k : ℝ) + 1) ≤ |g y|}
    have hEk_mono : Monotone E_k := fun k₁ k₂ hk y hy ↦ by
      have hk' : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast hk
      simp only [E_k, mem_inter_iff, mem_Icc, mem_ofPred_eq] at hy ⊢
      exact ⟨⟨by linarith, by linarith⟩,
        (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hy.2⟩
    have hcont_j : Continuous (iteratedDeriv j g) :=
      hgCD.continuous_iteratedDeriv j (by exact_mod_cast (by omega : j ≤ m - 1))
    let f_seq : ℕ → ℝ → ℝ≥0∞ :=
      fun k ↦ (E_k k).indicator (fun y ↦ ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal)
    have hf_meas : ∀ k : ℕ, Measurable (f_seq k) := fun k ↦
      (hcont_j.measurable.eNorm.pow_const _).indicator
        (measurableSet_Icc.inter (measurableSet_le measurable_const hgCD.continuous.abs.measurable))
    have hae_sup : (fun y ↦ ⨆ k : ℕ, f_seq k y) =ᵐ[volume]
        fun y ↦ ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal := by
      filter_upwards [(measure_eq_zero_iff_ae_notMem.mp
        (measure_zero_and_iteratedDeriv_ne_zero_of_lt hj_pos hjm hgCD))] with y hy
      by_cases hgy : g y = 0
      · have hdj0 : iteratedDeriv j g y = 0 := by by_contra hne; exact hy ⟨hgy, hne⟩
        simp [f_seq, hdj0, ENNReal.zero_rpow_of_pos hp₀_pos]
      · have hgy_pos : 0 < |g y| := abs_pos.mpr hgy
        obtain ⟨k₁, hk₁⟩ := exists_nat_ge |y|
        obtain ⟨k₂, hk₂⟩ := exists_nat_gt |g y|⁻¹
        let k : ℕ := max k₁ k₂
        have hk1' : |y| ≤ k := hk₁.trans (by exact_mod_cast le_max_left k₁ k₂)
        have hk2' : |g y|⁻¹ < (k : ℝ) + 1 := by
          have hk₂_le : (k₂ : ℝ) ≤ k := by exact_mod_cast le_max_right k₁ k₂
          linarith
        have hy_mem : y ∈ E_k k := by
          refine ⟨⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩, ?_⟩
          dsimp only [mem_ofPred_eq]
          rw [one_div_le (by positivity) hgy_pos]
          simpa only [one_div] using hk2'.le
        exact le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ y)
          (le_iSup_of_le k (by simp [f_seq, hy_mem]))
    let B_bound : ℝ := (C₀ * realLineLpNorm r um ^ θ₀ * realLineLpNorm q g ^ (1 - θ₀)) ^ p₀.toReal
    have hEk_bound : ∀ k : ℕ, ∫⁻ y, f_seq k y ∂volume ≤ ENNReal.ofReal B_bound := fun k ↦ by
      rw [lintegral_indicator (measurableSet_Icc.inter
        (measurableSet_le measurable_const hgCD.continuous.abs.measurable))]
      exact stepOne_on_compact_level hq_lo hq_hi hr_lo hr_hi hj_pos hjm hp₀_lo hp₀_hi hp₀_toReal
        hC_int (fun {a b} hab {g' um'} ↦ hInt (p := p₀) (r := r) hab hp₀_lo hr_lo)
        hgCD hweak hg_mem hum_mem hg_pos hum_pos hc₀ hlow k
    have htot_bound : ∫⁻ y : ℝ, ‖iteratedDeriv j g y‖ₑ ^ p₀.toReal ∂volume ≤
        ENNReal.ofReal B_bound := by
      rw [← lintegral_congr_ae hae_sup,
        lintegral_iSup hf_meas (fun _ _ hk ↦ Set.indicator_le_indicator_of_subset (hEk_mono hk)
          (fun _ ↦ bot_le))]
      exact iSup_le hEk_bound
    have hmem_j : MemLp (iteratedDeriv j g) p₀ volume :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀0 hp₀_hi
        hcont_j.aestronglyMeasurable).mpr (htot_bound.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hmem_j, ?_⟩
    have hel_rpow : eLpNorm (iteratedDeriv j g) p₀ volume ^ p₀.toReal ≤ ENNReal.ofReal B_bound := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀0 hp₀_hi hcont_j.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]
      exact htot_bound
    have h1 := ENNReal.rpow_le_rpow hel_rpow (one_div_pos.mpr hp₀_pos).le
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp₀_pos).le] at h1
    have hB_root : B_bound ^ (1 / p₀.toReal) =
        C₀ * realLineLpNorm r um ^ θ₀ * realLineLpNorm q g ^ (1 - θ₀) := by
      dsimp [B_bound]
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp₀_pos.ne', Real.rpow_one]
    rw [realLineLpNorm_def]; rw [hB_root] at h1
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

end BalancedStep

end HigherGagliardoNirenberg

end
