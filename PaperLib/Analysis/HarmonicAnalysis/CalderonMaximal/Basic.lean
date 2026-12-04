/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Directional and Calderón Maximal Operators

This module develops the one-sided directional Hardy–Littlewood maximal operator
`PaperLib.MeasureTheory.dirMaximal` and the $L^p$-spherical directional maximal operator (Calderón
maximal operator) `PaperLib.MeasureTheory.calderonMaximal` (together with its real-valued
projection `PaperLib.MeasureTheory.calderonMaximalReal`) on normed real vector spaces, including
their basic algebraic, order, measurability, equivariance, and $L^p$ ($1 < p < \infty$)
boundedness APIs.

## Main declarations

* `PaperLib.MeasureTheory.dirMaximal`: one-sided directional maximal function
  `⨆ t > 0, (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioo 0 t, ‖h (x + s • ν)‖ₑ`, with `dirMaximal_def`,
  `rayAverage_le_dirMaximal`, `dirMaximal_le`, `lt_dirMaximal_iff`, `dirMaximal_zero`,
  `dirMaximal_enorm`, `dirMaximal_const`, `dirMaximal_const_smul`, `dirMaximal_neg`,
  `dirMaximal_mono_of_le`, `dirMaximal_mono_ae_ray`, `dirMaximal_congr_ae_ray`,
  `dirMaximal_add_le`, `dirMaximal_comp_add_right`, `dirMaximal_eq_iSup_rat`, and
  `measurable_dirMaximal`.
* `PaperLib.MeasureTheory.calderonMaximal`, `PaperLib.MeasureTheory.calderonMaximalReal`: extended
  (`ℝ≥0∞`) and real Calderón maximal operators
  `(∫⁻ ν : sphere (0 : E) 1, dirMaximal h x ν ^ p ∂μ.toSphere) ^ (1 / p)`, with
  `calderonMaximal_def`, `calderonMaximalReal_def`, `calderonMaximalReal_nonneg`,
  `calderonMaximal_zero`, `calderonMaximalReal_zero`, `calderonMaximal_enorm`,
  `calderonMaximalReal_enorm`, `calderonMaximal_const`, `calderonMaximal_const_smul`,
  `calderonMaximal_neg`, `calderonMaximalReal_neg`, `calderonMaximal_mono_ae`,
  `calderonMaximal_congr_ae`, `measurable_calderonMaximal`,
  `measurable_calderonMaximal_of_aemeasurable`, `measurable_calderonMaximalReal_of_aemeasurable`,
  `calderonMaximal_add_le`, `calderonMaximal_sub_le`, `calderonMaximalReal_sub_le`,
  `abs_calderonMaximalReal_sub_le`, `calderonMaximal_comp_add_right`, and
  `calderonMaximalReal_comp_add_right`.
* `PaperLib.MeasureTheory.dirMaximal_le_two_mul_maximalFunction`,
  `PaperLib.MeasureTheory.lintegral_rpow_dirMaximal_le`,
  `PaperLib.MeasureTheory.lintegral_rpow_calderonMaximal_le`,
  `PaperLib.MeasureTheory.eLpNorm_calderonMaximal_le`,
  `PaperLib.MeasureTheory.eLpNorm_calderonMaximalReal_le`,
  `PaperLib.MeasureTheory.memLp_calderonMaximalReal`,
  `PaperLib.MeasureTheory.ae_calderonMaximal_lt_top`,
  `PaperLib.MeasureTheory.MemLp.ae_calderonMaximal_lt_top`:
  pointwise 1D maximal domination along rays, strong-type `(p, p)` bounds for `1 < p < ∞`,
  `MemLp` preservation, and a.e. finiteness.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Directional maximal operator `dirMaximal` -/

section DirMaximal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ENorm F]

/-- The one-sided directional Hardy–Littlewood maximal function of `h : E → F` at base point
`x : E` along direction `ν : E`: the supremum over `t > 0` of
`(ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioo 0 t, ‖h (x + s • ν)‖ₑ`. -/
noncomputable def dirMaximal (h : E → F) (x ν : E) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, (ENNReal.ofReal t.1)⁻¹ * ∫⁻ s in Ioo 0 t.1, ‖h (x + s • ν)‖ₑ

/-- Definitional unfolding of `dirMaximal`. -/
theorem dirMaximal_def (h : E → F) (x ν : E) :
    dirMaximal h x ν =
      ⨆ t : {t : ℝ // 0 < t},
        (ENNReal.ofReal t.1)⁻¹ * ∫⁻ s in Ioo 0 t.1, ‖h (x + s • ν)‖ₑ := by
  rw [dirMaximal]

/-- Every positive-length ray average is bounded above by `dirMaximal`. -/
theorem rayAverage_le_dirMaximal (h : E → F) (x ν : E) {t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioo 0 t, ‖h (x + s • ν)‖ₑ ≤ dirMaximal h x ν := by
  rw [dirMaximal_def]
  exact le_iSup (fun r : {r : ℝ // 0 < r} ↦
    (ENNReal.ofReal r.1)⁻¹ * ∫⁻ s in Ioo 0 r.1, ‖h (x + s • ν)‖ₑ) ⟨t, ht⟩

/-- Upper bound elimination rule for `dirMaximal`. -/
theorem dirMaximal_le {h : E → F} {x ν : E} {a : ℝ≥0∞}
    (ha : ∀ t : ℝ, 0 < t → (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioo 0 t, ‖h (x + s • ν)‖ₑ ≤ a) :
    dirMaximal h x ν ≤ a := by
  rw [dirMaximal_def]
  exact iSup_le fun ⟨t, ht⟩ ↦ ha t ht

/-- Strict lower bound characterization for `dirMaximal`. -/
theorem lt_dirMaximal_iff {h : E → F} {x ν : E} {a : ℝ≥0∞} :
    a < dirMaximal h x ν ↔
      ∃ t : ℝ, 0 < t ∧ a < (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioo 0 t, ‖h (x + s • ν)‖ₑ := by
  simp only [dirMaximal_def, lt_iSup_iff, Subtype.exists, exists_prop]

@[simp, grind =]
theorem dirMaximal_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] (x ν : E) :
    dirMaximal (0 : E → G) x ν = 0 := by
  rw [dirMaximal_def]
  simp

@[simp]
theorem dirMaximal_const (c : F) (x ν : E) :
    dirMaximal (fun _ ↦ c) x ν = ‖c‖ₑ := by
  rw [dirMaximal_def]
  have hterm (t : {t : ℝ // 0 < t}) :
      (ENNReal.ofReal t.1)⁻¹ * ∫⁻ _ in Ioo 0 t.1, ‖c‖ₑ = ‖c‖ₑ := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_left_comm,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr t.2).ne' ENNReal.ofReal_ne_top, mul_one]
  simp_rw [hterm]
  exact iSup_const (α := ℝ≥0∞) (ι := {t : ℝ // 0 < t})

@[simp]
theorem dirMaximal_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (c : 𝕜) (h : E → F) (x ν : E) :
    dirMaximal (c • h) x ν = ‖c‖ₑ * dirMaximal h x ν := by
  rw [dirMaximal_def, dirMaximal_def, ENNReal.mul_iSup]
  refine iSup_congr fun ⟨t, _⟩ ↦ ?_
  simp_rw [Pi.smul_apply, eNorm_smul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  ring

/-- Monotonicity of `dirMaximal` from a pointwise everywhere `‖·‖ₑ` domination bound. -/
theorem dirMaximal_mono_of_le {F₁ F₂ : Type*} [ENorm F₁] [ENorm F₂]
    {h₁ : E → F₁} {h₂ : E → F₂} (hle : ∀ y, ‖h₁ y‖ₑ ≤ ‖h₂ y‖ₑ) (x ν : E) :
    dirMaximal h₁ x ν ≤ dirMaximal h₂ x ν := by
  refine dirMaximal_le fun t ht ↦ le_trans ?_ (rayAverage_le_dirMaximal h₂ x ν ht)
  gcongr with s
  exact hle _

/-- Monotonicity of `dirMaximal` from an a.e. bound along the positive ray `x + (0, ∞) • ν`. -/
theorem dirMaximal_mono_ae_ray {F₁ F₂ : Type*} [ENorm F₁] [ENorm F₂]
    {h₁ : E → F₁} {h₂ : E → F₂} {x ν : E}
    (hle : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖h₁ (x + s • ν)‖ₑ ≤ ‖h₂ (x + s • ν)‖ₑ) :
    dirMaximal h₁ x ν ≤ dirMaximal h₂ x ν := by
  refine dirMaximal_le fun t ht ↦ le_trans ?_ (rayAverage_le_dirMaximal h₂ x ν ht)
  have hsub : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t), ‖h₁ (x + s • ν)‖ₑ ≤ ‖h₂ (x + s • ν)‖ₑ :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hle
  exact mul_le_mul_right (lintegral_mono_ae hsub) _

/-- `dirMaximal` depends only on the a.e. values of `‖h‖ₑ` along the positive ray. -/
theorem dirMaximal_congr_ae_ray {F₁ F₂ : Type*} [ENorm F₁] [ENorm F₂]
    {h₁ : E → F₁} {h₂ : E → F₂} {x ν : E}
    (heq : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖h₁ (x + s • ν)‖ₑ = ‖h₂ (x + s • ν)‖ₑ) :
    dirMaximal h₁ x ν = dirMaximal h₂ x ν :=
  le_antisymm (dirMaximal_mono_ae_ray (heq.mono fun _ h ↦ h.le))
    (dirMaximal_mono_ae_ray (heq.mono fun _ h ↦ h.ge))

@[simp]
theorem dirMaximal_enorm (h : E → F) :
    dirMaximal (fun y ↦ ‖h y‖ₑ) = dirMaximal h := by
  ext x ν
  exact dirMaximal_congr_ae_ray (.of_forall fun _ ↦ by simp)

@[simp]
theorem dirMaximal_neg {G : Type*} [SeminormedAddCommGroup G] (h : E → G) (x ν : E) :
    dirMaximal (-h) x ν = dirMaximal h x ν :=
  dirMaximal_congr_ae_ray (.of_forall fun _ ↦ by simp)

/-- Subadditivity of `dirMaximal` under pointwise addition. -/
theorem dirMaximal_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    {h₁ h₂ : E → G} {x ν : E}
    (hh₁ : AEMeasurable (fun s ↦ ‖h₁ (x + s • ν)‖ₑ) (volume.restrict (Ioi (0 : ℝ)))) :
    dirMaximal (h₁ + h₂) x ν ≤ dirMaximal h₁ x ν + dirMaximal h₂ x ν := by
  refine dirMaximal_le fun t ht ↦ ?_
  have hh₁_sub : AEMeasurable (fun s ↦ ‖h₁ (x + s • ν)‖ₑ) (volume.restrict (Ioo (0 : ℝ) t)) :=
    hh₁.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  calc (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioo 0 t, ‖(h₁ + h₂) (x + s • ν)‖ₑ
      ≤ (ENNReal.ofReal t)⁻¹ *
          ∫⁻ s in Ioo 0 t, (‖h₁ (x + s • ν)‖ₑ + ‖h₂ (x + s • ν)‖ₑ) := by
        gcongr with s
        exact eNorm_add_le _ _
    _ = ((ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioo 0 t, ‖h₁ (x + s • ν)‖ₑ) +
          ((ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioo 0 t, ‖h₂ (x + s • ν)‖ₑ) := by
        rw [lintegral_add_left' hh₁_sub, mul_add]
    _ ≤ dirMaximal h₁ x ν + dirMaximal h₂ x ν :=
        add_le_add (rayAverage_le_dirMaximal h₁ x ν ht) (rayAverage_le_dirMaximal h₂ x ν ht)

/-- Translation equivariance of `dirMaximal`. -/
theorem dirMaximal_comp_add_right (h : E → F) (a x ν : E) :
    dirMaximal (fun y ↦ h (y + a)) x ν = dirMaximal h (x + a) ν := by
  simp only [dirMaximal_def, add_right_comm]

/-- Rational-length supremum representation of `dirMaximal` (holding unconditionally without
measurability assumptions). -/
theorem dirMaximal_eq_iSup_rat (h : E → F) (x ν : E) :
    dirMaximal h x ν =
      ⨆ q : {q : ℚ // 0 < q},
        (ENNReal.ofReal (q : ℝ))⁻¹ * ∫⁻ s in Ioo 0 (q : ℝ), ‖h (x + s • ν)‖ₑ := by
  refine le_antisymm (dirMaximal_le fun t ht ↦ ?_) ?_
  · obtain ⟨u, hu_mono, hu_mem, hu_tend⟩ :=
      Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt Rat.cast_strictMono.monotone ht
    have hmono : Monotone (fun n ↦ Ioo (0 : ℝ) (u n : ℝ)) :=
      fun _ _ hmn ↦ Ioo_subset_Ioo_right (Rat.cast_le.mpr (hu_mono.monotone hmn))
    have hunion : Ioo (0 : ℝ) t = ⋃ n : ℕ, Ioo (0 : ℝ) (u n : ℝ) := by
      ext s
      simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨hs0, hst⟩ ↦ ?_, fun ⟨n, hs0, hsu⟩ ↦ ⟨hs0, hsu.trans (hu_mem n).2⟩⟩
      obtain ⟨n, hn⟩ := (hu_tend.eventually (Ioi_mem_nhds hst)).exists
      exact ⟨n, hs0, hn⟩
    rw [hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le, ENNReal.mul_iSup]
    refine iSup_le fun n ↦ ?_
    have hun_pos : 0 < u n := Rat.cast_pos.mp (hu_mem n).1
    have hinv : (ENNReal.ofReal t)⁻¹ ≤ (ENNReal.ofReal (u n : ℝ))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hu_mem n).2.le)
    exact le_trans (by gcongr)
      (le_iSup (fun q : {q : ℚ // 0 < q} ↦
        (ENNReal.ofReal (q : ℝ))⁻¹ * ∫⁻ s in Ioo 0 (q : ℝ), ‖h (x + s • ν)‖ₑ) ⟨u n, hun_pos⟩)
  · exact iSup_le fun q ↦ rayAverage_le_dirMaximal h x ν (Rat.cast_pos.mpr q.2)

/-- Joint Borel measurability of `(x, ν) ↦ dirMaximal h x ν` on second-countable spaces when
`‖h‖ₑ` is Borel measurable. -/
@[fun_prop]
theorem measurable_dirMaximal [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {h : E → F} (hh : Measurable (fun y ↦ ‖h y‖ₑ)) :
    Measurable (fun p : E × E ↦ dirMaximal h p.1 p.2) := by
  have hfun : (fun p : E × E ↦ dirMaximal h p.1 p.2) = fun p : E × E ↦
      ⨆ q : {q : ℚ // 0 < q},
        (ENNReal.ofReal (q : ℝ))⁻¹ * ∫⁻ s in Ioo 0 (q : ℝ), ‖h (p.1 + s • p.2)‖ₑ := by
    ext p
    exact dirMaximal_eq_iSup_rat h p.1 p.2
  rw [hfun]
  refine Measurable.iSup fun q ↦ Measurable.const_mul ?_ _
  have hmap : Measurable (fun z : (E × E) × ℝ ↦ z.1.1 + z.2 • z.1.2) :=
    ((continuous_fst.comp continuous_fst).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))).measurable
  exact (hh.comp hmap).lintegral_prod_right'

end DirMaximal

/-! ### 2. Calderón maximal operators `calderonMaximal` and `calderonMaximalReal` -/

section CalderonMaximalBasic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [ENorm F]

/-- The extended nonnegative Calderón maximal operator of `h : E → F` with exponent `p` and
measure `μ`:
`(∫⁻ ν : sphere (0 : E) 1, dirMaximal h x ν ^ p ∂μ.toSphere) ^ (1 / p)`. -/
noncomputable def calderonMaximal (μ : Measure E) (p : ℝ) (h : E → F) (x : E) : ℝ≥0∞ :=
  (∫⁻ ν : sphere (0 : E) 1, dirMaximal h x ν ^ p ∂μ.toSphere) ^ (1 / p)

/-- The real-valued projection of `calderonMaximal` via `ENNReal.toReal`. -/
noncomputable def calderonMaximalReal (μ : Measure E) (p : ℝ) (h : E → F) (x : E) : ℝ :=
  (calderonMaximal μ p h x).toReal

/-- Definitional unfolding of `calderonMaximal`. -/
theorem calderonMaximal_def (μ : Measure E) (p : ℝ) (h : E → F) (x : E) :
    calderonMaximal μ p h x =
      (∫⁻ ν : sphere (0 : E) 1, dirMaximal h x ν ^ p ∂μ.toSphere) ^ (1 / p) := by
  rw [calderonMaximal]

/-- Definitional unfolding of `calderonMaximalReal`. -/
theorem calderonMaximalReal_def (μ : Measure E) (p : ℝ) (h : E → F) (x : E) :
    calderonMaximalReal μ p h x = (calderonMaximal μ p h x).toReal := by
  rw [calderonMaximalReal]

/-- `calderonMaximalReal` is everywhere nonnegative. -/
theorem calderonMaximalReal_nonneg (μ : Measure E) (p : ℝ) (h : E → F) (x : E) :
    0 ≤ calderonMaximalReal μ p h x :=
  ENNReal.toReal_nonneg

@[simp]
theorem calderonMaximal_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (μ : Measure E) {p : ℝ} (hp : 0 < p) (x : E) :
    calderonMaximal μ p (0 : E → G) x = 0 := by
  rw [calderonMaximal_def]
  simp [hp]

@[simp]
theorem calderonMaximalReal_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (μ : Measure E) {p : ℝ} (hp : 0 < p) (x : E) :
    calderonMaximalReal μ p (0 : E → G) x = 0 := by
  simp [calderonMaximalReal_def, hp]

@[simp]
theorem calderonMaximal_enorm (μ : Measure E) (p : ℝ) (h : E → F) :
    calderonMaximal μ p (fun y ↦ ‖h y‖ₑ) = calderonMaximal μ p h := by
  ext x
  simp only [calderonMaximal_def, dirMaximal_enorm]

@[simp]
theorem calderonMaximalReal_enorm (μ : Measure E) (p : ℝ) (h : E → F) :
    calderonMaximalReal μ p (fun y ↦ ‖h y‖ₑ) = calderonMaximalReal μ p h := by
  ext x
  simp only [calderonMaximalReal_def, calderonMaximal_enorm]

@[simp]
theorem calderonMaximal_neg {G : Type*} [SeminormedAddCommGroup G]
    (μ : Measure E) (p : ℝ) (h : E → G) (x : E) :
    calderonMaximal μ p (-h) x = calderonMaximal μ p h x := by
  simp only [calderonMaximal_def, dirMaximal_neg]

@[simp]
theorem calderonMaximalReal_neg {G : Type*} [SeminormedAddCommGroup G]
    (μ : Measure E) (p : ℝ) (h : E → G) (x : E) :
    calderonMaximalReal μ p (-h) x = calderonMaximalReal μ p h x := by
  simp only [calderonMaximalReal_def, calderonMaximal_neg]

/-- Exact value of `calderonMaximal` on constant functions for `0 < p`. -/
theorem calderonMaximal_const (μ : Measure E) {p : ℝ} (hp : 0 < p) (c : F) (x : E) :
    calderonMaximal μ p (fun _ ↦ c) x = μ.toSphere univ ^ (1 / p) * ‖c‖ₑ := by
  rw [calderonMaximal_def]
  simp only [dirMaximal_const, lintegral_const]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, mul_comm]

/-- Positive homogeneity of `calderonMaximal` for `0 < p`. -/
theorem calderonMaximal_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (μ : Measure E) {p : ℝ} (hp : 0 < p) (c : 𝕜) (h : E → F) (x : E) :
    calderonMaximal μ p (c • h) x = ‖c‖ₑ * calderonMaximal μ p h x := by
  rw [calderonMaximal_def, calderonMaximal_def]
  simp_rw [dirMaximal_const_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Translation equivariance of `calderonMaximal`. -/
theorem calderonMaximal_comp_add_right (μ : Measure E) (p : ℝ) (h : E → F) (a x : E) :
    calderonMaximal μ p (fun y ↦ h (y + a)) x = calderonMaximal μ p h (x + a) := by
  simp only [calderonMaximal_def, dirMaximal_comp_add_right]

/-- Translation equivariance of `calderonMaximalReal`. -/
theorem calderonMaximalReal_comp_add_right (μ : Measure E) (p : ℝ) (h : E → F) (a x : E) :
    calderonMaximalReal μ p (fun y ↦ h (y + a)) x = calderonMaximalReal μ p h (x + a) := by
  simp only [calderonMaximalReal_def, calderonMaximal_comp_add_right]

/-- Borel measurability of `calderonMaximal μ p h` when `‖h‖ₑ` is Borel measurable and
`μ.toSphere` is `s`-finite. -/
@[fun_prop]
theorem measurable_calderonMaximal [SecondCountableTopology E] [BorelSpace E]
    (μ : Measure E) [SFinite μ.toSphere] (p : ℝ) {h : E → F}
    (hh : Measurable (fun y ↦ ‖h y‖ₑ)) :
    Measurable (calderonMaximal μ p h) := by
  have hint : Measurable (fun q : E × sphere (0 : E) 1 ↦ dirMaximal h q.1 (q.2 : E) ^ p) :=
    ((measurable_dirMaximal hh).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).pow_const p
  exact hint.lintegral_prod_right'.pow_const (1 / p)

end CalderonMaximalBasic

section CalderonMaximalHaar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ENorm F]

/-- Monotonicity of `calderonMaximal` under a.e. domination of `‖·‖ₑ` for `0 ≤ p` and any
additive Haar measure `μ`. -/
theorem calderonMaximal_mono_ae {F₁ F₂ : Type*} [ENorm F₁] [ENorm F₂]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 0 ≤ p) {h₁ : E → F₁} {h₂ : E → F₂}
    (hle : ∀ᵐ y ∂μ, ‖h₁ y‖ₑ ≤ ‖h₂ y‖ₑ) (x : E) :
    calderonMaximal μ p h₁ x ≤ calderonMaximal μ p h₂ x := by
  have htrans : ∀ᵐ z ∂μ, ‖h₁ (x + z)‖ₑ ≤ ‖h₂ (x + z)‖ₑ :=
    (measurePreserving_add_left μ x).quasiMeasurePreserving.ae hle
  have hray : ∀ᵐ ν : sphere (0 : E) 1 ∂μ.toSphere,
      dirMaximal h₁ x ν ≤ dirMaximal h₂ x ν := by
    filter_upwards [μ.ae_toSphere_ae_Ioi_of_ae htrans] with ν hν
    exact dirMaximal_mono_ae_ray ((ae_restrict_iff' measurableSet_Ioi).mpr hν)
  rw [calderonMaximal_def, calderonMaximal_def]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (one_div_nonneg.mpr hp)
  exact hray.mono fun ν hν ↦ ENNReal.rpow_le_rpow hν hp

/-- Almost-everywhere congruence of `calderonMaximal` for any `p : ℝ` and additive Haar measure
`μ`. -/
theorem calderonMaximal_congr_ae {F₁ F₂ : Type*} [ENorm F₁] [ENorm F₂]
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ) {h₁ : E → F₁} {h₂ : E → F₂}
    (heq : ∀ᵐ y ∂μ, ‖h₁ y‖ₑ = ‖h₂ y‖ₑ) (x : E) :
    calderonMaximal μ p h₁ x = calderonMaximal μ p h₂ x := by
  have htrans : ∀ᵐ z ∂μ, ‖h₁ (x + z)‖ₑ = ‖h₂ (x + z)‖ₑ :=
    (measurePreserving_add_left μ x).quasiMeasurePreserving.ae heq
  have hray : ∀ᵐ ν : sphere (0 : E) 1 ∂μ.toSphere,
      dirMaximal h₁ x ν = dirMaximal h₂ x ν := by
    filter_upwards [μ.ae_toSphere_ae_Ioi_of_ae htrans] with ν hν
    exact dirMaximal_congr_ae_ray ((ae_restrict_iff' measurableSet_Ioi).mpr hν)
  rw [calderonMaximal_def, calderonMaximal_def]
  congr 1
  exact lintegral_congr_ae (hray.mono fun ν hν ↦ by simp [hν])

/-- Borel measurability of `calderonMaximal μ p h` when `‖h‖ₑ` is `μ`-a.e. measurable for an
additive Haar measure `μ`. -/
theorem measurable_calderonMaximal_of_aemeasurable (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ℝ) {h : E → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) μ) :
    Measurable (calderonMaximal μ p h) := by
  let g : E → ℝ≥0∞ := hh.mk (fun y ↦ ‖h y‖ₑ)
  have heq : calderonMaximal μ p h = calderonMaximal μ p g := by
    ext x
    exact calderonMaximal_congr_ae μ p (hh.ae_eq_mk.mono fun y hy ↦ by simp [g, hy]) x
  rw [heq]
  exact measurable_calderonMaximal μ p (by simpa only [eNorm_eq_self] using hh.measurable_mk)

/-- Borel measurability of `calderonMaximalReal μ p h` when `‖h‖ₑ` is `μ`-a.e. measurable for an
additive Haar measure `μ`. -/
theorem measurable_calderonMaximalReal_of_aemeasurable (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ℝ) {h : E → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) μ) :
    Measurable (calderonMaximalReal μ p h) :=
  (measurable_calderonMaximal_of_aemeasurable μ p hh).ennreal_toReal

/-- Subadditivity of `calderonMaximal` for `1 ≤ p` and additive Haar measures `μ`. -/
theorem calderonMaximal_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {h₁ h₂ : E → G}
    (hh₁ : AEMeasurable (fun y ↦ ‖h₁ y‖ₑ) μ) (hh₂ : AEMeasurable (fun y ↦ ‖h₂ y‖ₑ) μ)
    (x : E) :
    calderonMaximal μ p (h₁ + h₂) x ≤ calderonMaximal μ p h₁ x + calderonMaximal μ p h₂ x := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let G₁ : E → ℝ≥0∞ := hh₁.mk (fun y ↦ ‖h₁ y‖ₑ)
  let G₂ : E → ℝ≥0∞ := hh₂.mk (fun y ↦ ‖h₂ y‖ₑ)
  have hG₁ : Measurable G₁ := hh₁.measurable_mk
  have hG₂ : Measurable G₂ := hh₂.measurable_mk
  have hle_sum : ∀ᵐ y ∂μ, ‖(h₁ + h₂) y‖ₑ ≤ ‖(G₁ + G₂) y‖ₑ := by
    filter_upwards [hh₁.ae_eq_mk, hh₂.ae_eq_mk] with y hy₁ hy₂
    calc ‖(h₁ + h₂) y‖ₑ
        ≤ ‖h₁ y‖ₑ + ‖h₂ y‖ₑ := eNorm_add_le (h₁ y) (h₂ y)
      _ = G₁ y + G₂ y := by rw [hy₁, hy₂]
      _ = ‖(G₁ + G₂) y‖ₑ := by simp
  have hm₁ : AEMeasurable (fun ν : sphere (0 : E) 1 ↦ dirMaximal G₁ x ν) μ.toSphere :=
    ((measurable_dirMaximal (by simpa [eNorm_eq_self] using hG₁)).comp
      (measurable_const.prodMk measurable_subtype_coe)).aemeasurable
  have hm₂ : AEMeasurable (fun ν : sphere (0 : E) 1 ↦ dirMaximal G₂ x ν) μ.toSphere :=
    ((measurable_dirMaximal (by simpa [eNorm_eq_self] using hG₂)).comp
      (measurable_const.prodMk measurable_subtype_coe)).aemeasurable
  have hadd_dir (ν : sphere (0 : E) 1) :
      dirMaximal (G₁ + G₂) x ν ≤ dirMaximal G₁ x ν + dirMaximal G₂ x ν := by
    refine dirMaximal_add_le ?_
    have hcomp : Measurable (fun s : ℝ ↦ G₁ (x + s • (ν : E))) :=
      hG₁.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
    simpa only [eNorm_eq_self] using hcomp.aemeasurable
  have hae₁ : ∀ᵐ y ∂μ, ‖G₁ y‖ₑ = ‖h₁ y‖ₑ :=
    hh₁.ae_eq_mk.symm.mono fun y hy ↦ by simp only [eNorm_eq_self]; exact hy
  have hae₂ : ∀ᵐ y ∂μ, ‖G₂ y‖ₑ = ‖h₂ y‖ₑ :=
    hh₂.ae_eq_mk.symm.mono fun y hy ↦ by simp only [eNorm_eq_self]; exact hy
  calc calderonMaximal μ p (h₁ + h₂) x
      ≤ calderonMaximal μ p (G₁ + G₂) x := calderonMaximal_mono_ae μ hp0 hle_sum x
    _ ≤ (∫⁻ ν : sphere (0 : E) 1,
          (dirMaximal G₁ x ν + dirMaximal G₂ x ν) ^ p ∂μ.toSphere) ^ (1 / p) := by
        rw [calderonMaximal_def]
        exact ENNReal.rpow_le_rpow
          (lintegral_mono fun ν ↦ ENNReal.rpow_le_rpow (hadd_dir ν) hp0)
          (one_div_nonneg.mpr hp0)
    _ ≤ calderonMaximal μ p G₁ x + calderonMaximal μ p G₂ x :=
        ENNReal.lintegral_Lp_add_le hm₁ hm₂ hp
    _ = calderonMaximal μ p h₁ x + calderonMaximal μ p h₂ x := by
        rw [calderonMaximal_congr_ae μ p hae₁ x, calderonMaximal_congr_ae μ p hae₂ x]

/-- Subadditivity of `calderonMaximal` under subtraction for `1 ≤ p`. -/
theorem calderonMaximal_sub_le {G : Type*} [SeminormedAddCommGroup G]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {h₁ h₂ : E → G}
    (hh₁ : AEMeasurable (fun y ↦ ‖h₁ y‖ₑ) μ) (hh₂ : AEMeasurable (fun y ↦ ‖h₂ y‖ₑ) μ)
    (x : E) :
    calderonMaximal μ p (h₁ - h₂) x ≤ calderonMaximal μ p h₁ x + calderonMaximal μ p h₂ x := by
  rw [sub_eq_add_neg]
  have hh₂_neg : AEMeasurable (fun y ↦ ‖(-h₂) y‖ₑ) μ := by simpa using hh₂
  simpa only [calderonMaximal_neg] using calderonMaximal_add_le μ hp hh₁ hh₂_neg x

/-- One-sided difference bound for `calderonMaximalReal` at finite endpoints (`1 ≤ p`). -/
theorem calderonMaximalReal_sub_le {G : Type*} [SeminormedAddCommGroup G]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {h₁ h₂ : E → G}
    (hh₁ : AEMeasurable (fun y ↦ ‖h₁ y‖ₑ) μ) (hh₂ : AEMeasurable (fun y ↦ ‖h₂ y‖ₑ) μ)
    {x : E} (hf₁ : calderonMaximal μ p h₁ x ≠ ⊤) (hf₂ : calderonMaximal μ p h₂ x ≠ ⊤) :
    calderonMaximalReal μ p h₁ x - calderonMaximalReal μ p h₂ x ≤
      calderonMaximalReal μ p (h₁ - h₂) x := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hdiff_ne_top : calderonMaximal μ p (h₁ - h₂) x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf₁, hf₂⟩)
      (calderonMaximal_sub_le μ hp hh₁ hh₂ x)
  let G₁ : E → ℝ≥0∞ := hh₁.mk (fun y ↦ ‖h₁ y‖ₑ)
  let G₂ : E → ℝ≥0∞ := hh₂.mk (fun y ↦ ‖h₂ y‖ₑ)
  let D : E → ℝ≥0∞ := fun y ↦ G₁ y - G₂ y
  have hD_meas : Measurable D := hh₁.measurable_mk.sub hh₂.measurable_mk
  have hD_ae : AEMeasurable (fun y ↦ ‖D y‖ₑ) μ := by
    simpa only [eNorm_eq_self] using hD_meas.aemeasurable
  have hG₂_ae : AEMeasurable (fun y ↦ ‖G₂ y‖ₑ) μ := by
    simpa only [eNorm_eq_self] using hh₂.measurable_mk.aemeasurable
  have hD_le : ∀ᵐ y ∂μ, ‖D y‖ₑ ≤ ‖(h₁ - h₂) y‖ₑ := by
    filter_upwards [hh₁.ae_eq_mk, hh₂.ae_eq_mk] with y hy₁ hy₂
    have h₁_eq : G₁ y = ‖h₁ y‖ₑ := hy₁.symm
    have h₂_eq : G₂ y = ‖h₂ y‖ₑ := hy₂.symm
    simp only [D, eNorm_eq_self, Pi.sub_apply]
    rw [h₁_eq, h₂_eq, tsub_le_iff_right]
    simpa [sub_add_cancel] using eNorm_add_le (h₁ y - h₂ y) (h₂ y)
  have hG₁_le : ∀ᵐ y ∂μ, ‖G₁ y‖ₑ ≤ ‖(D + G₂) y‖ₑ :=
    .of_forall fun y ↦ by
      simp only [D, eNorm_eq_self, Pi.add_apply]
      exact le_tsub_add
  have hae₁ : ∀ᵐ y ∂μ, ‖h₁ y‖ₑ = ‖G₁ y‖ₑ :=
    hh₁.ae_eq_mk.mono fun y hy ↦ by simp only [eNorm_eq_self]; exact hy
  have hae₂ : ∀ᵐ y ∂μ, ‖G₂ y‖ₑ = ‖h₂ y‖ₑ :=
    hh₂.ae_eq_mk.symm.mono fun y hy ↦ by simp only [eNorm_eq_self]; exact hy
  have hle : calderonMaximal μ p h₁ x ≤
      calderonMaximal μ p (h₁ - h₂) x + calderonMaximal μ p h₂ x := by
    calc calderonMaximal μ p h₁ x
        = calderonMaximal μ p G₁ x := calderonMaximal_congr_ae μ p hae₁ x
      _ ≤ calderonMaximal μ p (D + G₂) x := calderonMaximal_mono_ae μ hp0 hG₁_le x
      _ ≤ calderonMaximal μ p D x + calderonMaximal μ p G₂ x :=
          calderonMaximal_add_le μ hp hD_ae hG₂_ae x
      _ ≤ calderonMaximal μ p (h₁ - h₂) x + calderonMaximal μ p h₂ x :=
          add_le_add (calderonMaximal_mono_ae μ hp0 hD_le x)
            (calderonMaximal_congr_ae μ p hae₂ x).le
  have hreal : calderonMaximalReal μ p h₁ x ≤
      calderonMaximalReal μ p (h₁ - h₂) x + calderonMaximalReal μ p h₂ x := by
    rw [calderonMaximalReal_def, calderonMaximalReal_def, calderonMaximalReal_def,
      ← ENNReal.toReal_add hdiff_ne_top hf₂]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdiff_ne_top, hf₂⟩) hle
  linarith

/-- Reverse triangle inequality for `calderonMaximalReal` at finite endpoints (`1 ≤ p`). -/
theorem abs_calderonMaximalReal_sub_le {G : Type*} [SeminormedAddCommGroup G]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {h₁ h₂ : E → G}
    (hh₁ : AEMeasurable (fun y ↦ ‖h₁ y‖ₑ) μ) (hh₂ : AEMeasurable (fun y ↦ ‖h₂ y‖ₑ) μ)
    {x : E} (hf₁ : calderonMaximal μ p h₁ x ≠ ⊤) (hf₂ : calderonMaximal μ p h₂ x ≠ ⊤) :
    |calderonMaximalReal μ p h₁ x - calderonMaximalReal μ p h₂ x| ≤
      calderonMaximalReal μ p (h₁ - h₂) x := by
  refine abs_sub_le_iff.mpr ⟨calderonMaximalReal_sub_le μ hp hh₁ hh₂ hf₁ hf₂, ?_⟩
  have h := calderonMaximalReal_sub_le μ hp hh₂ hh₁ hf₂ hf₁
  rwa [← neg_sub h₁ h₂, calderonMaximalReal_neg] at h

end CalderonMaximalHaar

/-! ### 3. Pointwise 1D maximal domination and `L^p` bounds (`1 < p < ∞`) -/

section LpBounds

private lemma rayAverage_add_smul_le {f : ℝ → ℝ≥0∞} {s t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal t)⁻¹ * ∫⁻ u in Ioo 0 t, f (s + u) ∂volume ≤
      2 * TauCeti.maximalFunction volume f s := by
  have hshift : ∫⁻ u in Ioo 0 t, f (s + u) ∂volume = ∫⁻ w in Ioo s (s + t), f w ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo]
    have hind : (fun u ↦ (Ioo 0 t).indicator (fun u ↦ f (s + u)) u) =
        fun u ↦ (Ioo s (s + t)).indicator f (s + u) := by
      ext u
      by_cases hu : u ∈ Ioo 0 t
      · rw [indicator_of_mem hu, indicator_of_mem]
        exact ⟨lt_add_of_pos_right s hu.1, by linarith [hu.2]⟩
      · rw [indicator_of_notMem hu, indicator_of_notMem]
        rintro ⟨h1, h2⟩
        exact hu ⟨by linarith, by linarith⟩
    rw [hind, lintegral_add_left_eq_self (fun w ↦ (Ioo s (s + t)).indicator f w) s,
      lintegral_indicator measurableSet_Ioo]
  have hsub : Ioo s (s + t) ⊆ ball s t := fun w hw ↦ by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hw.1)]
    linarith [hw.2]
  have hball : ∫⁻ w in ball s t, f w ∂volume ≤
      2 * ENNReal.ofReal t * TauCeti.maximalFunction volume f s := by
    have hle := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (μ := volume) (f := f)
      (x := s) ht (measure_ball_lt_top (μ := volume) (x := s) (r := t)).ne
    simp only [eNorm_eq_self, Real.volume_ball] at hle
    rwa [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hle
  calc (ENNReal.ofReal t)⁻¹ * ∫⁻ u in Ioo 0 t, f (s + u) ∂volume
      = (ENNReal.ofReal t)⁻¹ * ∫⁻ w in Ioo s (s + t), f w ∂volume := by rw [hshift]
    _ ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ w in ball s t, f w ∂volume := by gcongr
    _ ≤ (ENNReal.ofReal t)⁻¹ * (2 * ENNReal.ofReal t * TauCeti.maximalFunction volume f s) := by
        gcongr
    _ = ((ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t) * (2 * TauCeti.maximalFunction volume f s) := by
        ring
    _ = 2 * TauCeti.maximalFunction volume f s := by
        rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Pointwise domination of the one-sided directional maximal function along a shifted line
by twice the 1D centered Hardy–Littlewood maximal function on `ℝ`. -/
theorem dirMaximal_le_two_mul_maximalFunction {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ENorm F] (h : E → F) (x ν : E) (s : ℝ) :
    dirMaximal h (x + s • ν) ν ≤
      2 * TauCeti.maximalFunction volume (fun u ↦ h (x + u • ν)) s := by
  refine dirMaximal_le fun t ht ↦ ?_
  have heq : (fun u ↦ ‖h ((x + s • ν) + u • ν)‖ₑ) = fun u ↦ ‖h (x + (s + u) • ν)‖ₑ := by
    ext u
    rw [add_assoc, add_smul]
  rw [heq, ← TauCeti.maximalFunction_enorm volume (fun u ↦ h (x + u • ν))]
  simpa only [eNorm_eq_self] using
    rayAverage_add_smul_le (f := fun u ↦ ‖h (x + u • ν)‖ₑ) (s := s) ht

private noncomputable def dirMaximalRatTrunc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ≥0∞) (T : ℝ) (x ν : E) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < q ∧ (q : ℝ) < T},
    (ENNReal.ofReal (q : ℝ))⁻¹ * ∫⁻ s in Ioo 0 (q : ℝ), g (x + s • ν)

private lemma dirMaximalRatTrunc_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ≥0∞) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (x ν : E) :
    dirMaximalRatTrunc g T₁ x ν ≤ dirMaximalRatTrunc g T₂ x ν :=
  iSup_le fun q ↦
    le_iSup (fun r : {r : ℚ // 0 < r ∧ (r : ℝ) < T₂} ↦
      (ENNReal.ofReal (r : ℝ))⁻¹ * ∫⁻ s in Ioo 0 (r : ℝ), g (x + s • ν))
      ⟨q.1, q.2.1, q.2.2.trans_le hT⟩

private lemma iSup_dirMaximalRatTrunc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ≥0∞) (x ν : E) :
    (⨆ N : ℕ, dirMaximalRatTrunc g (N + 1 : ℝ) x ν) = dirMaximal g x ν := by
  rw [dirMaximal_eq_iSup_rat]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N ↦ iSup_le fun q ↦ ?_
    simpa only [eNorm_eq_self] using
      le_iSup (fun r : {r : ℚ // 0 < r} ↦
        (ENNReal.ofReal (r : ℝ))⁻¹ * ∫⁻ s in Ioo 0 (r : ℝ), ‖g (x + s • ν)‖ₑ) ⟨q.1, q.2.1⟩
  · refine iSup_le fun q ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (q.1 : ℝ)
    refine le_iSup_of_le N ?_
    have hlt : (q.1 : ℝ) < (N : ℝ) + 1 := hN.trans (lt_add_one (N : ℝ))
    have hle : (ENNReal.ofReal (q.1 : ℝ))⁻¹ * ∫⁻ s in Ioo 0 (q.1 : ℝ), g (x + s • ν) ≤
        dirMaximalRatTrunc g (N + 1 : ℝ) x ν :=
      le_iSup (fun r : {r : ℚ // 0 < r ∧ (r : ℝ) < (N + 1 : ℝ)} ↦
        (ENNReal.ofReal (r : ℝ))⁻¹ * ∫⁻ s in Ioo 0 (r : ℝ), g (x + s • ν)) ⟨q.1, q.2, hlt⟩
    simpa only [eNorm_eq_self] using hle

private lemma measurable_dirMaximalRatTrunc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ≥0∞} (hg : Measurable g) (T : ℝ) :
    Measurable (fun p : E × E ↦ dirMaximalRatTrunc g T p.1 p.2) := by
  refine Measurable.iSup fun q ↦ Measurable.const_mul ?_ _
  have hmap : Measurable (fun z : (E × E) × ℝ ↦ z.1.1 + z.2 • z.1.2) :=
    ((continuous_fst.comp continuous_fst).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))).measurable
  exact (hg.comp hmap).lintegral_prod_right'

private lemma lintegral_rpow_dirMaximalRatTrunc_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ≥0∞} (hg : Measurable g)
    {p : ℝ} (hp : 1 < p) (ν : E) {T : ℝ} (hT : 0 < T) {C : ℝ≥0∞}
    (hC_def : C = 2 ^ p * (ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) *
      4 ^ Module.finrank ℝ ℝ))
    (hC_ne_top : C ≠ ⊤) :
    ∫⁻ x, dirMaximalRatTrunc g T x ν ^ p ∂μ ≤ C * ∫⁻ x, g x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let cHL : ℝ≥0∞ := ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ Module.finrank ℝ ℝ
  have hfixed (L : ℝ) (hL : 0 < L) :
      ENNReal.ofReal L * ∫⁻ x, dirMaximalRatTrunc g T x ν ^ p ∂μ ≤
        ENNReal.ofReal (L + T) * (C * ∫⁻ x, g x ^ p ∂μ) := by
    let hCut : E → ℝ → ℝ≥0∞ := fun x u ↦ (Ioo 0 (L + T)).indicator (fun w ↦ g (x + w • ν)) u
    have hhCut_meas (x : E) : Measurable (fun u ↦ ‖hCut x u‖ₑ) := by
      have hcomp : Measurable (fun u : ℝ ↦ g (x + u • ν)) :=
        hg.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
      simpa only [eNorm_eq_self] using hcomp.indicator measurableSet_Ioo
    have hpoint (x : E) {s : ℝ} (hs : s ∈ Ioo 0 L) :
        dirMaximalRatTrunc g T (x + s • ν) ν ≤ 2 * TauCeti.maximalFunction volume (hCut x) s := by
      refine iSup_le fun q ↦ ?_
      have hcongr : ∫⁻ u in Ioo 0 (q.1 : ℝ), g ((x + s • ν) + u • ν) ∂volume =
          ∫⁻ u in Ioo 0 (q.1 : ℝ), hCut x (s + u) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hmem : s + u ∈ Ioo 0 (L + T) :=
          ⟨add_pos hs.1 hu.1, add_lt_add hs.2 (hu.2.trans q.2.2)⟩
        dsimp only [hCut]
        rw [indicator_of_mem hmem, add_assoc, add_smul]
      rw [hcongr]
      exact rayAverage_add_smul_le (Rat.cast_pos.mpr q.2.1)
    have hx_slice (x : E) :
        ∫⁻ s in Ioo 0 L, dirMaximalRatTrunc g T (x + s • ν) ν ^ p ∂volume ≤
          C * ∫⁻ u in Ioo 0 (L + T), g (x + u • ν) ^ p ∂volume := by
      calc ∫⁻ s in Ioo 0 L, dirMaximalRatTrunc g T (x + s • ν) ν ^ p ∂volume
          ≤ ∫⁻ s in Ioo 0 L, (2 * TauCeti.maximalFunction volume (hCut x) s) ^ p ∂volume := by
            refine lintegral_mono_ae ?_
            exact (ae_restrict_iff' measurableSet_Ioo).mpr
              (.of_forall fun s hs ↦ ENNReal.rpow_le_rpow (hpoint x hs) hp0.le)
        _ ≤ ∫⁻ s, (2 * TauCeti.maximalFunction volume (hCut x) s) ^ p ∂volume :=
            setLIntegral_le_lintegral _ _
        _ = 2 ^ p * ∫⁻ s, TauCeti.maximalFunction volume (hCut x) s ^ p ∂volume := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
            exact lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top)
        _ ≤ 2 ^ p * (cHL * ∫⁻ u, ‖hCut x u‖ₑ ^ p ∂volume) := by
            gcongr
            rw [show cHL = TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) p from
              (TauCeti.maximalFunctionConst_def _ _).symm]
            exact TauCeti.lintegral_rpow_maximalFunction_le volume (hhCut_meas x).aemeasurable hp
        _ = C * ∫⁻ u in Ioo 0 (L + T), g (x + u • ν) ^ p ∂volume := by
            rw [← mul_assoc, ← hC_def, ← lintegral_indicator measurableSet_Ioo]
            congr 1
            refine lintegral_congr fun u ↦ ?_
            by_cases hu : u ∈ Ioo 0 (L + T)
            · simp [hCut, hu]
            · simp [hCut, hu, ENNReal.zero_rpow_of_pos hp0]
    have hLHS : ∫⁻ x, (∫⁻ s in Ioo 0 L, dirMaximalRatTrunc g T (x + s • ν) ν ^ p ∂volume) ∂μ =
        ENNReal.ofReal L * ∫⁻ x, dirMaximalRatTrunc g T x ν ^ p ∂μ := by
      have hm : Measurable (Function.uncurry fun x (s : ℝ) ↦
          dirMaximalRatTrunc g T (x + s • ν) ν ^ p) := by
        have hcomp : Measurable (fun q : E × ℝ ↦ q.1 + q.2 • ν) :=
          (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
        exact ((measurable_dirMaximalRatTrunc hg T).comp
          (hcomp.prodMk measurable_const)).pow_const p
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have hinner (s : ℝ) :
          ∫⁻ x, dirMaximalRatTrunc g T (x + s • ν) ν ^ p ∂μ =
            ∫⁻ x, dirMaximalRatTrunc g T x ν ^ p ∂μ :=
        lintegral_add_right_eq_self (fun x ↦ dirMaximalRatTrunc g T x ν ^ p) (s • ν)
      simp_rw [hinner]
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    have hRHS : ∫⁻ x, (∫⁻ u in Ioo 0 (L + T), g (x + u • ν) ^ p ∂volume) ∂μ =
        ENNReal.ofReal (L + T) * ∫⁻ x, g x ^ p ∂μ := by
      have hm : Measurable (Function.uncurry fun x (u : ℝ) ↦ g (x + u • ν) ^ p) :=
        (hg.comp
          (continuous_fst.add (continuous_snd.smul continuous_const)).measurable).pow_const p
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have hinner (u : ℝ) : ∫⁻ x, g (x + u • ν) ^ p ∂μ = ∫⁻ x, g x ^ p ∂μ :=
        lintegral_add_right_eq_self (fun x ↦ g x ^ p) (u • ν)
      simp_rw [hinner]
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    calc ENNReal.ofReal L * ∫⁻ x, dirMaximalRatTrunc g T x ν ^ p ∂μ
        = ∫⁻ x, (∫⁻ s in Ioo 0 L, dirMaximalRatTrunc g T (x + s • ν) ν ^ p ∂volume) ∂μ :=
          hLHS.symm
      _ ≤ ∫⁻ x, C * ∫⁻ u in Ioo 0 (L + T), g (x + u • ν) ^ p ∂volume ∂μ :=
          lintegral_mono hx_slice
      _ = C * ∫⁻ x, (∫⁻ u in Ioo 0 (L + T), g (x + u • ν) ^ p ∂volume) ∂μ :=
          lintegral_const_mul' _ _ hC_ne_top
      _ = ENNReal.ofReal (L + T) * (C * ∫⁻ x, g x ^ p ∂μ) := by
          rw [hRHS]; ring
  have hdiv (k : ℕ) :
      ∫⁻ x, dirMaximalRatTrunc g T x ν ^ p ∂μ ≤
        ENNReal.ofReal (1 + T / (k + 1 : ℝ)) * (C * ∫⁻ x, g x ^ p ∂μ) := by
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hmul := hfixed (k + 1 : ℝ) hk_pos
    have hL_ne0 : ENNReal.ofReal (k + 1 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hk_pos).ne'
    have hL_top : ENNReal.ofReal (k + 1 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hratio : ENNReal.ofReal ((k + 1 : ℝ) + T) / ENNReal.ofReal (k + 1 : ℝ) =
        ENNReal.ofReal (1 + T / (k + 1 : ℝ)) := by
      rw [← ENNReal.ofReal_div_of_pos hk_pos]
      congr 1
      field_simp
    calc ∫⁻ x, dirMaximalRatTrunc g T x ν ^ p ∂μ
        ≤ (ENNReal.ofReal ((k + 1 : ℝ) + T) * (C * ∫⁻ x, g x ^ p ∂μ)) /
            ENNReal.ofReal (k + 1 : ℝ) :=
          ENNReal.le_div_iff_mul_le (Or.inl hL_ne0) (Or.inl hL_top) |>.mpr
            (by simpa only [mul_comm] using hmul)
      _ = (ENNReal.ofReal ((k + 1 : ℝ) + T) / ENNReal.ofReal (k + 1 : ℝ)) *
            (C * ∫⁻ x, g x ^ p ∂μ) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ = ENNReal.ofReal (1 + T / (k + 1 : ℝ)) * (C * ∫⁻ x, g x ^ p ∂μ) := by
          rw [hratio]
  have htend : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (1 + T / (k + 1 : ℝ)) * (C * ∫⁻ x, g x ^ p ∂μ))
      atTop (𝓝 (C * ∫⁻ x, g x ^ p ∂μ)) := by
    have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 : Tendsto (fun k : ℕ ↦ T / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + T / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + T / ((k : ℝ) + 1))) atTop (𝓝 1) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto 1).comp h1
      rw [ENNReal.ofReal_one] at hcomp
      exact hcomp
    simpa only [one_mul] using ENNReal.Tendsto.mul_const h2 (Or.inl one_ne_zero)
  exact ge_of_tendsto htend (Eventually.of_forall hdiv)

private lemma lintegral_rpow_dirMaximal_le_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ≥0∞} (hg : Measurable g)
    {p : ℝ} (hp : 1 < p) (ν : E) :
    ∫⁻ x, dirMaximal g x ν ^ p ∂μ ≤
      ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, g x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp
  let cHL : ℝ≥0∞ := ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ Module.finrank ℝ ℝ
  let C : ℝ≥0∞ := 2 ^ p * cHL
  have hC_eq : C = ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) := by
    have h2p : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal ((2 : ℝ) ^ p) := by
      simpa using (ENNReal.ofReal_rpow_of_pos two_pos (p := p))
    have h4 : (4 : ℝ≥0∞) ^ Module.finrank ℝ ℝ = ENNReal.ofReal 4 := by
      simp
    have hcHL_nn : 0 ≤ 2 * p * 2 ^ (p - 1) / (p - 1) := by positivity
    rw [show C = 2 ^ p * (ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) *
        4 ^ Module.finrank ℝ ℝ) from rfl,
      h2p, h4, ← ENNReal.ofReal_mul hcHL_nn, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    congr 1
    have hpow : (2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (p - 1)) = (4 : ℝ) ^ p := by
      calc (2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (p - 1))
          = (2 : ℝ) ^ p * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (1 + (p - 1)) := by rw [← Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by ring_nf
        _ = (2 * 2 : ℝ) ^ p := (Real.mul_rpow zero_le_two zero_le_two).symm
        _ = (4 : ℝ) ^ p := by norm_num
    calc (2 : ℝ) ^ p * (2 * p * 2 ^ (p - 1) / (p - 1) * 4)
        = 4 * p * ((2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (p - 1))) / (p - 1) := by ring
      _ = 4 * p * 4 ^ p / (p - 1) := by rw [hpow]
  have hC_ne_top : C ≠ ⊤ := hC_eq ▸ ENNReal.ofReal_ne_top
  have hmono_trunc : Monotone (fun N : ℕ ↦ fun x ↦ dirMaximalRatTrunc g (N + 1 : ℝ) x ν ^ p) :=
    fun m n hmn x ↦ ENNReal.rpow_le_rpow
      (dirMaximalRatTrunc_mono g (by exact_mod_cast Nat.add_le_add_right hmn 1) x ν) hp0.le
  have hmeas_trunc (N : ℕ) : Measurable (fun x ↦ dirMaximalRatTrunc g (N + 1 : ℝ) x ν ^ p) :=
    ((measurable_dirMaximalRatTrunc hg (N + 1 : ℝ)).comp
      (measurable_id.prodMk measurable_const)).pow_const p
  have hsup_rpow (x : E) :
      dirMaximal g x ν ^ p = ⨆ N : ℕ, dirMaximalRatTrunc g (N + 1 : ℝ) x ν ^ p := by
    rw [← iSup_dirMaximalRatTrunc_eq g x ν]
    refine le_antisymm ?_ (iSup_le fun N ↦
      ENNReal.rpow_le_rpow (le_iSup (fun k : ℕ ↦ dirMaximalRatTrunc g (k + 1 : ℝ) x ν) N) hp0.le)
    have hbase : ⨆ N : ℕ, dirMaximalRatTrunc g (N + 1 : ℝ) x ν ≤
        (⨆ N : ℕ, dirMaximalRatTrunc g (N + 1 : ℝ) x ν ^ p) ^ (1 / p) := by
      refine iSup_le fun N ↦ ?_
      have h1 : dirMaximalRatTrunc g (N + 1 : ℝ) x ν ^ p ≤
          ⨆ k : ℕ, dirMaximalRatTrunc g (k + 1 : ℝ) x ν ^ p :=
        le_iSup (fun k : ℕ ↦ dirMaximalRatTrunc g (k + 1 : ℝ) x ν ^ p) N
      have h2 := ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hp0).le
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h2
    have h3 := ENNReal.rpow_le_rpow hbase hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h3
  calc ∫⁻ x, dirMaximal g x ν ^ p ∂μ
      = ∫⁻ x, ⨆ N : ℕ, dirMaximalRatTrunc g (N + 1 : ℝ) x ν ^ p ∂μ := by simp_rw [hsup_rpow]
    _ = ⨆ N : ℕ, ∫⁻ x, dirMaximalRatTrunc g (N + 1 : ℝ) x ν ^ p ∂μ :=
        lintegral_iSup hmeas_trunc hmono_trunc
    _ ≤ C * ∫⁻ x, g x ^ p ∂μ :=
        iSup_le fun N ↦ lintegral_rpow_dirMaximalRatTrunc_le μ hg hp ν (by positivity)
          rfl hC_ne_top
    _ = ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, g x ^ p ∂μ := by rw [hC_eq]

/-- Strong-type `(p, p)` `lintegral` bound for the one-sided directional maximal function
along any fixed direction `ν : E` (`1 < p < ∞`). -/
theorem lintegral_rpow_dirMaximal_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) μ)
    {p : ℝ} (hp : 1 < p) (ν : E) :
    ∫⁻ x, dirMaximal h x ν ^ p ∂μ ≤
      ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
  let g : E → ℝ≥0∞ := hh.mk (fun y ↦ ‖h y‖ₑ)
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hh.ae_eq_mk)
  have hprod_null : (μ.prod volume) {z : E × ℝ | z.1 + z.2 • ν ∈ N} = 0 := by
    have hm_set : MeasurableSet {z : E × ℝ | z.1 + z.2 • ν ∈ N} :=
      hN_meas.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
    rw [Measure.prod_apply_symm hm_set]
    have hslice (s : ℝ) : μ {a : E | a + s • ν ∈ N} = 0 := by
      have hpre : {a : E | a + s • ν ∈ N} = (· + s • ν) ⁻¹' N := rfl
      rw [hpre, (measurePreserving_add_right μ (s • ν)).measure_preimage hN_meas.nullMeasurableSet,
        hN_null]
    simp [hslice]
  have hae_x : ∀ᵐ x ∂μ, ∀ᵐ s : ℝ ∂volume, x + s • ν ∉ N := by
    have hprod_ae : ∀ᵐ z : E × ℝ ∂(μ.prod volume), z.1 + z.2 • ν ∉ N := by
      rw [ae_iff]; simpa only [not_not] using hprod_null
    exact Measure.ae_ae_of_ae_prod hprod_ae
  have hdir_ae : ∀ᵐ x ∂μ, dirMaximal h x ν = dirMaximal g x ν := by
    filter_upwards [hae_x] with x hx
    refine dirMaximal_congr_ae_ray ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hx] with s hs _
    by_contra hne
    exact hs (hN_sub hne)
  calc ∫⁻ x, dirMaximal h x ν ^ p ∂μ
      = ∫⁻ x, dirMaximal g x ν ^ p ∂μ :=
        lintegral_congr_ae (hdir_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    _ ≤ ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, g x ^ p ∂μ :=
        lintegral_rpow_dirMaximal_le_aux μ hh.measurable_mk hp ν
    _ = ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
        congr 1
        exact lintegral_congr_ae (hh.ae_eq_mk.symm.mono fun x hx ↦ by dsimp [g]; rw [hx])

/-- Strong-type `(p, p)` `lintegral` bound for `calderonMaximal` (`1 < p < ∞`). -/
theorem lintegral_rpow_calderonMaximal_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) μ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, calderonMaximal μ p h x ^ p ∂μ ≤
      μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let g : E → ℝ≥0∞ := hh.mk (fun y ↦ ‖h y‖ₑ)
  have hg : Measurable g := hh.measurable_mk
  have hcongr : ∀ x, calderonMaximal μ p h x = calderonMaximal μ p g x := fun x ↦
    calderonMaximal_congr_ae μ p (hh.ae_eq_mk.mono fun y hy ↦ by simp [g, hy]) x
  have hmeas : Measurable (Function.uncurry fun x (ν : sphere (0 : E) 1) ↦
      dirMaximal g x ν ^ p) :=
    ((measurable_dirMaximal (by simpa only [eNorm_eq_self] using hg)).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).pow_const p
  have hpow (x : E) :
      calderonMaximal μ p g x ^ p =
        ∫⁻ ν : sphere (0 : E) 1, dirMaximal g x ν ^ p ∂μ.toSphere := by
    rw [calderonMaximal_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc ∫⁻ x, calderonMaximal μ p h x ^ p ∂μ
      = ∫⁻ x, calderonMaximal μ p g x ^ p ∂μ := by simp_rw [hcongr]
    _ = ∫⁻ x, ∫⁻ ν : sphere (0 : E) 1, dirMaximal g x ν ^ p ∂μ.toSphere ∂μ := by
        simp_rw [hpow]
    _ = ∫⁻ ν : sphere (0 : E) 1, ∫⁻ x, dirMaximal g x ν ^ p ∂μ ∂μ.toSphere :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ _ : sphere (0 : E) 1,
          ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, g x ^ p ∂μ ∂μ.toSphere := by
        refine lintegral_mono fun ν ↦ ?_
        exact lintegral_rpow_dirMaximal_le μ
          (by simpa only [eNorm_eq_self] using hg.aemeasurable) hp ν
    _ = μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, g x ^ p ∂μ := by
        rw [lintegral_const]
        ring
    _ = μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
        congr 1
        exact lintegral_congr_ae (hh.ae_eq_mk.symm.mono fun x hx ↦ by dsimp [g]; rw [hx])

/-- Strong-type `(p, p)` `eLpNorm` bound for `calderonMaximal` (`1 < p < ∞`). -/
theorem eLpNorm_calderonMaximal_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) μ)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (calderonMaximal μ p h) (ENNReal.ofReal p) μ ≤
      (μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1))) ^ (1 / p) *
        eLpNorm h (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hm_cal : AEStronglyMeasurable (calderonMaximal μ p h) μ :=
    (measurable_calderonMaximal_of_aemeasurable μ p hh).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hm_cal,
    ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  have hfle : (∫⁻ x, ‖h x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ eLpNorm h (ENNReal.ofReal p) μ := by
    by_cases hhm : AEStronglyMeasurable h μ
    · simpa only [ENNReal.toReal_ofReal hp0.le, one_div] using
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hhm).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hhm]
  calc (∫⁻ x, calderonMaximal μ p h x ^ p ∂μ) ^ (1 / p)
      ≤ (μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1)) *
          ∫⁻ x, ‖h x‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_rpow_calderonMaximal_le μ hh hp)
          (one_div_pos.mpr hp0).le
    _ = (μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1))) ^ (1 / p) *
          (∫⁻ x, ‖h x‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le
    _ ≤ (μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1))) ^ (1 / p) *
          eLpNorm h (ENNReal.ofReal p) μ := by gcongr

/-- Strong-type `(p, p)` `eLpNorm` bound for `calderonMaximalReal` (`1 < p < ∞`). -/
theorem eLpNorm_calderonMaximalReal_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) μ)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (calderonMaximalReal μ p h) (ENNReal.ofReal p) μ ≤
      (μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1))) ^ (1 / p) *
        eLpNorm h (ENNReal.ofReal p) μ := by
  have hm_real : AEStronglyMeasurable (calderonMaximalReal μ p h) μ :=
    (measurable_calderonMaximalReal_of_aemeasurable μ p hh).aestronglyMeasurable
  have hmono : eLpNorm (calderonMaximalReal μ p h) (ENNReal.ofReal p) μ ≤
      eLpNorm (calderonMaximal μ p h) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_eNorm hm_real fun x ↦ by
      rw [calderonMaximalReal_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self]
      exact ENNReal.ofReal_toReal_le
  exact hmono.trans (eLpNorm_calderonMaximal_le μ hh hp)

/-- `MemLp` preservation for `calderonMaximalReal` (`1 < p < ∞`). -/
theorem memLp_calderonMaximalReal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 < p)
    {h : E → F} (hh : MemLp h (ENNReal.ofReal p) μ) :
    MemLp (calderonMaximalReal μ p h) (ENNReal.ofReal p) μ := by
  have hh_meas : AEMeasurable (fun y ↦ ‖h y‖ₑ) μ := hh.aestronglyMeasurable.eNorm
  rw [memLp_iff]
  refine (eLpNorm_calderonMaximalReal_le μ hh_meas hp).trans_lt ?_
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr (zero_lt_one.trans hp)).le
      (ENNReal.mul_ne_top (measure_lt_top μ.toSphere univ).ne ENNReal.ofReal_ne_top))
    hh.eLpNorm_lt_top

/-- Almost-everywhere finiteness of `calderonMaximal μ p h` when `∫⁻ x, ‖h x‖ₑ ^ p ∂μ ≠ ∞`
(`1 < p < ∞`). -/
theorem ae_calderonMaximal_lt_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → F} (hh : AEMeasurable (fun y ↦ ‖h y‖ₑ) μ)
    {p : ℝ} (hp : 1 < p) (hfin : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, calderonMaximal μ p h x < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlt_top : ∫⁻ x, calderonMaximal μ p h x ^ p ∂μ < ∞ :=
    (lintegral_rpow_calderonMaximal_le μ hh hp).trans_lt <|
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (measure_lt_top μ.toSphere univ) ENNReal.ofReal_lt_top)
        hfin.lt_top
  have hm : AEMeasurable (fun x ↦ calderonMaximal μ p h x ^ p) μ :=
    ((measurable_calderonMaximal_of_aemeasurable μ p hh).pow_const p).aemeasurable
  filter_upwards [ae_lt_top' hm hlt_top.ne] with x hx
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hp0] at hx
  exact hx.ne rfl

/-- Almost-everywhere finiteness of `calderonMaximal μ p h` for `MemLp h (ENNReal.ofReal p) μ`
(`1 < p < ∞`). -/
theorem MemLp.ae_calderonMaximal_lt_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    [ContinuousENorm F] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 < p)
    {h : E → F} (hh : MemLp h (ENNReal.ofReal p) μ) :
    ∀ᵐ x ∂μ, calderonMaximal μ p h x < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfin : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ ≠ ∞ := by
    have hpow := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hh.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp0.le] at hpow
    have hlt := ENNReal.rpow_lt_top_of_nonneg hp0.le hh.eLpNorm_lt_top.ne
    rw [hpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hlt
    exact hlt.ne
  exact PaperLib.MeasureTheory.ae_calderonMaximal_lt_top μ hh.aestronglyMeasurable.eNorm hp hfin

end LpBounds

end PaperLib.MeasureTheory
