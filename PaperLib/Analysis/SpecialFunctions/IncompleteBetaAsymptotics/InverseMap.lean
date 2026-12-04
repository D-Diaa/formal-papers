module

public import PaperLib.Analysis.SpecialFunctions.IncompleteBetaAsymptotics.Eta

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Temme Inverse Change of Variables and IBP Amplitude Hierarchy

This module constructs the smooth inverse map `TauCeti.temmeBetaT` of `t ↦ temmeBetaEta t x₀` on
`(0, 1) × ℝ`, the real integration-by-parts amplitude hierarchy `temmeF0`, `temmeG1`, `temmeF1`,
`temmeG2`, `temmeF2`, `temmeG3`, `temmeF3`, and Temme's first two uniform asymptotic coefficients
`TauCeti.temmeBetaC0` and `TauCeti.temmeBetaC1`, establishing their joint `C^∞` smoothness across
the saddle diagonal `x = x₀`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace TauCeti

/-! ### Temme coefficients `c₀`, `c₁`, inverse map `t(x₀, s)`, and real IBP hierarchy -/

/-- First Stirling-ratio coefficient `(1 - x₀ + x₀ ^ 2) / (12 * x₀ * (1 - x₀))` appearing in
`1 / W^*(x₀, N) = 1 - γ₁(x₀) / N + O(1 / N ^ 2)`. -/
def temmeGamma1 (x₀ : ℝ) : ℝ := (1 - x₀ + x₀ ^ 2) / (12 * x₀ * (1 - x₀))

/-- Definitional unfolding of `TauCeti.temmeGamma1`. -/
theorem temmeGamma1_def (x₀ : ℝ) :
    temmeGamma1 x₀ = (1 - x₀ + x₀ ^ 2) / (12 * x₀ * (1 - x₀)) := by rw [temmeGamma1]

/-- Closed interior interval `[δ, 1 - δ]` lies inside `(0, 1)` whenever `0 < δ`. -/
theorem Icc_sub_one_subset_Ioo {δ : ℝ} (hδ : 0 < δ) :
    Icc δ (1 - δ) ⊆ Ioo 0 1 := fun _ hx ↦ ⟨hδ.trans_le hx.1, hx.2.trans_lt (by linarith)⟩

/-- Uniform bound `|temmeGamma1 x₀| ≤ 1 / (12 * δ ^ 2)` on `[δ, 1 - δ]`. -/
theorem abs_temmeGamma1_le {δ x₀ : ℝ} (hδ : 0 < δ) (hx₀ : x₀ ∈ Icc δ (1 - δ)) :
    |temmeGamma1 x₀| ≤ 1 / (12 * δ ^ 2) := by
  have hx₀' := Icc_sub_one_subset_Ioo hδ hx₀
  have hs₂ : δ ^ 2 ≤ x₀ * (1 - x₀) := by nlinarith [hx₀.1, hx₀.2]
  have hnum : |1 - x₀ + x₀ ^ 2| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [hx₀'.1, hx₀'.2], by nlinarith [hx₀'.1, hx₀'.2]⟩
  have hden : 0 < 12 * x₀ * (1 - x₀) := by nlinarith [hx₀'.1, hx₀'.2]
  rw [temmeGamma1, abs_div, abs_of_pos hden]
  calc |1 - x₀ + x₀ ^ 2| / (12 * x₀ * (1 - x₀)) ≤ 1 / (12 * x₀ * (1 - x₀)) := by gcongr
    _ ≤ 1 / (12 * δ ^ 2) := one_div_le_one_div_of_le (by positivity) (by nlinarith [hs₂])

/-- Temme's first uniform asymptotic coefficient `c₀(x, x₀)` on `(0, 1) × (0, 1)`, extended
smoothly across `x = x₀` by `(1 - 2 * x₀) / (3 * √(x₀ * (1 - x₀)))`, and totalized by `0` outside
`(0, 1) × (0, 1)`. -/
def temmeBetaC0 (x x₀ : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1 then
    if x = x₀ then (1 - 2 * x₀) / (3 * Real.sqrt (x₀ * (1 - x₀)))
    else 1 / temmeBetaEta x x₀ - Real.sqrt (x₀ * (1 - x₀)) / (x - x₀)
  else 0

/-- Definitional unfolding of `TauCeti.temmeBetaC0`. -/
theorem temmeBetaC0_def (x x₀ : ℝ) :
    temmeBetaC0 x x₀ =
      if x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1 then
        if x = x₀ then (1 - 2 * x₀) / (3 * Real.sqrt (x₀ * (1 - x₀)))
        else 1 / temmeBetaEta x x₀ - Real.sqrt (x₀ * (1 - x₀)) / (x - x₀)
      else 0 := by rw [temmeBetaC0]

/-- Formula for `TauCeti.temmeBetaC0 x x₀` off the diagonal on `(0, 1) × (0, 1)`. -/
theorem temmeBetaC0_of_ne {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hne : x ≠ x₀) :
    temmeBetaC0 x x₀ = 1 / temmeBetaEta x x₀ - Real.sqrt (x₀ * (1 - x₀)) / (x - x₀) := by
  rw [temmeBetaC0_def, ite_eq_left ⟨hx, hx₀⟩, ite_eq_right hne]

@[simp, grind =]
theorem temmeBetaC0_self {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeBetaC0 x₀ x₀ = (1 - 2 * x₀) / (3 * Real.sqrt (x₀ * (1 - x₀))) := by
  rw [temmeBetaC0_def, ite_eq_left ⟨hx₀, hx₀⟩, ite_eq_left rfl]

/-- Temme's second uniform asymptotic coefficient `c₁(x, x₀)` on `(0, 1) × (0, 1)`, extended
smoothly across `x = x₀` by
`(1 - 2 * x₀) * (1 + 23 * x₀ - 23 * x₀ ^ 2) / (540 * (x₀ * (1 - x₀)) * √(x₀ * (1 - x₀)))`,
and totalized by `0` outside `(0, 1) × (0, 1)`. -/
def temmeBetaC1 (x x₀ : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1 then
    if x = x₀ then
      (1 - 2 * x₀) * (1 + 23 * x₀ - 23 * x₀ ^ 2) /
        (540 * (x₀ * (1 - x₀)) * Real.sqrt (x₀ * (1 - x₀)))
    else
      -(1 / temmeBetaEta x x₀ ^ 3) +
        (1 - 13 * x₀ + 13 * x₀ ^ 2) / (12 * Real.sqrt (x₀ * (1 - x₀))) / (x - x₀) +
        (1 - 2 * x₀) * Real.sqrt (x₀ * (1 - x₀)) / (x - x₀) ^ 2 +
        (x₀ * (1 - x₀)) * Real.sqrt (x₀ * (1 - x₀)) / (x - x₀) ^ 3
  else 0

/-- Definitional unfolding of `TauCeti.temmeBetaC1`. -/
theorem temmeBetaC1_def (x x₀ : ℝ) :
    temmeBetaC1 x x₀ =
      if x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1 then
        if x = x₀ then
          (1 - 2 * x₀) * (1 + 23 * x₀ - 23 * x₀ ^ 2) /
            (540 * (x₀ * (1 - x₀)) * Real.sqrt (x₀ * (1 - x₀)))
        else
          -(1 / temmeBetaEta x x₀ ^ 3) +
            (1 - 13 * x₀ + 13 * x₀ ^ 2) / (12 * Real.sqrt (x₀ * (1 - x₀))) / (x - x₀) +
            (1 - 2 * x₀) * Real.sqrt (x₀ * (1 - x₀)) / (x - x₀) ^ 2 +
            (x₀ * (1 - x₀)) * Real.sqrt (x₀ * (1 - x₀)) / (x - x₀) ^ 3
      else 0 := by rw [temmeBetaC1]

/-- Factorization `s ^ (3 / 2) = s * √s` for `0 ≤ s`. -/
theorem rpow_three_halves {s : ℝ} (hs : 0 ≤ s) : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hs zero_le_one
    (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- Formula for `TauCeti.temmeBetaC1 x x₀` off the diagonal on `(0, 1) × (0, 1)`. -/
theorem temmeBetaC1_of_ne {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hne : x ≠ x₀) :
    temmeBetaC1 x x₀ =
      -(1 / temmeBetaEta x x₀ ^ 3) +
        (1 - 13 * x₀ + 13 * x₀ ^ 2) / (12 * Real.sqrt (x₀ * (1 - x₀))) / (x - x₀) +
        (1 - 2 * x₀) * Real.sqrt (x₀ * (1 - x₀)) / (x - x₀) ^ 2 +
        (x₀ * (1 - x₀)) ^ (3 / 2 : ℝ) / (x - x₀) ^ 3 := by
  rw [temmeBetaC1_def, ite_eq_left ⟨hx, hx₀⟩, ite_eq_right hne,
    rpow_three_halves (mul_pos hx₀.1 (sub_pos.mpr hx₀.2)).le]

@[simp, grind =]
theorem temmeBetaC1_self {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeBetaC1 x₀ x₀ =
      (1 - 2 * x₀) * (1 + 23 * x₀ - 23 * x₀ ^ 2) /
        (540 * (x₀ * (1 - x₀)) * Real.sqrt (x₀ * (1 - x₀))) := by
  rw [temmeBetaC1_def, ite_eq_left ⟨hx₀, hx₀⟩, ite_eq_left rfl]

/-- Existence and uniqueness of `t ∈ (0, 1)` solving `temmeBetaEta t x₀ = s` for
`x₀ ∈ (0, 1)` and `s ∈ ℝ`. -/
theorem exists_temmeBetaEta_eq {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ∃! t ∈ Ioo (0 : ℝ) 1, temmeBetaEta t x₀ = s := by
  obtain ⟨a, has, ha⟩ := ((tendsto_temmeBetaEta_nhdsGT_zero hx₀).eventually
    (eventually_lt_atBot s)).and (Ioo_mem_nhdsGT hx₀.1) |>.exists
  obtain ⟨b, hbs, hb⟩ := ((tendsto_temmeBetaEta_nhdsLT_one hx₀).eventually
    (eventually_gt_atTop s)).and (Ioo_mem_nhdsLT hx₀.2) |>.exists
  have hcont : ContinuousOn (fun t : ℝ ↦ temmeBetaEta t x₀) (Icc a b) :=
    (contDiffOn_temmeBetaEta.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨ht, hx₀⟩).mono fun _ ht ↦ ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (by linarith [ha.2, hb.1]) hcont ⟨has.le, hbs.le⟩
  refine ⟨t, ⟨⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩, hts⟩, fun _ ht' ↦ ?_⟩
  exact (strictMonoOn_temmeBetaEta hx₀).injOn ht'.1 ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    (ht'.2.trans hts.symm)

/-- Inverse of `t ↦ temmeBetaEta t x₀` on `(0, 1)`, returning the unique `t ∈ (0, 1)` with
`temmeBetaEta t x₀ = s` when `x₀ ∈ (0, 1)`, and `0` otherwise. -/
def temmeBetaT (x₀ s : ℝ) : ℝ :=
  if hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 then Classical.choose (exists_temmeBetaEta_eq hx₀ s).exists else 0

/-- `temmeBetaT x₀ s` lies in `(0, 1)` whenever `x₀ ∈ (0, 1)`. -/
theorem temmeBetaT_mem_Ioo {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    temmeBetaT x₀ s ∈ Ioo (0 : ℝ) 1 := by
  rw [temmeBetaT, dite_eq_left hx₀]
  exact (Classical.choose_spec (exists_temmeBetaEta_eq hx₀ s).exists).1

/-- Right-inverse identity `temmeBetaEta (temmeBetaT x₀ s) x₀ = s` for `x₀ ∈ (0, 1)`. -/
theorem temmeBetaEta_temmeBetaT {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    temmeBetaEta (temmeBetaT x₀ s) x₀ = s := by
  rw [temmeBetaT, dite_eq_left hx₀]
  exact (Classical.choose_spec (exists_temmeBetaEta_eq hx₀ s).exists).2

/-- Left-inverse identity `temmeBetaT x₀ (temmeBetaEta x x₀) = x` for `x, x₀ ∈ (0, 1)`. -/
theorem temmeBetaT_temmeBetaEta {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : temmeBetaT x₀ (temmeBetaEta x x₀) = x :=
  (exists_temmeBetaEta_eq hx₀ (temmeBetaEta x x₀)).unique
    ⟨temmeBetaT_mem_Ioo hx₀ _, temmeBetaEta_temmeBetaT hx₀ _⟩ ⟨hx, rfl⟩

/-- Value `temmeBetaT x₀ 0 = x₀` at the saddle point `s = 0`. -/
theorem temmeBetaT_zero {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : temmeBetaT x₀ 0 = x₀ := by
  simpa [temmeBetaEta_self] using temmeBetaT_temmeBetaEta hx₀ hx₀

/-- `temmeBetaT x₀ s ≠ x₀` whenever `s ≠ 0` and `x₀ ∈ (0, 1)`. -/
theorem temmeBetaT_ne_self {x₀ s : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hs : s ≠ 0) :
    temmeBetaT x₀ s ≠ x₀ := fun h ↦
  hs (by simpa [h, temmeBetaEta_self] using (temmeBetaEta_temmeBetaT hx₀ s).symm)

/-- Strict monotonicity of `s ↦ temmeBetaT x₀ s` on `ℝ` for `x₀ ∈ (0, 1)`. -/
theorem strictMono_temmeBetaT {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    StrictMono (temmeBetaT x₀) := fun s₁ s₂ hlt ↦ by
  by_contra hle
  have hη := (strictMonoOn_temmeBetaEta hx₀).monotoneOn
    (temmeBetaT_mem_Ioo hx₀ s₂) (temmeBetaT_mem_Ioo hx₀ s₁) (not_lt.mp hle)
  rw [temmeBetaEta_temmeBetaT hx₀ s₂, temmeBetaEta_temmeBetaT hx₀ s₁] at hη; linarith

/-- Image of `(-∞, η(x, x₀)]` under `temmeBetaT x₀` is `(0, x]`. -/
theorem image_temmeBetaT_Iic {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeBetaT x₀ '' Iic (temmeBetaEta x x₀) = Ioc 0 x := by
  ext y; constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(temmeBetaT_mem_Ioo hx₀ s).1,
      ((strictMono_temmeBetaT hx₀).monotone hs).trans_eq (temmeBetaT_temmeBetaEta hx hx₀)⟩
  · intro hy; have hy' : y ∈ Ioo 0 1 := ⟨hy.1, hy.2.trans_lt hx.2⟩
    exact ⟨temmeBetaEta y x₀, (strictMonoOn_temmeBetaEta hx₀).monotoneOn hy' hx hy.2,
      temmeBetaT_temmeBetaEta hy' hx₀⟩

/-- Image of `ℝ` under `temmeBetaT x₀` is `(0, 1)`. -/
theorem image_temmeBetaT_univ {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeBetaT x₀ '' univ = Ioo 0 1 := by
  ext y; exact ⟨by rintro ⟨s, -, rfl⟩; exact temmeBetaT_mem_Ioo hx₀ s,
    fun hy ↦ ⟨temmeBetaEta y x₀, mem_univ _, temmeBetaT_temmeBetaEta hy hx₀⟩⟩

private lemma continuousLinearMap_isInvertible_of_apply_one_ne_zero {M : ℝ →L[ℝ] ℝ}
    (hM : M 1 ≠ 0) : M.IsInvertible := by
  have he : ∀ x : ℝ, M x = x * M 1 := fun x ↦ by simpa [smul_eq_mul] using M.map_smul x 1
  refine ⟨ContinuousLinearEquiv.equivOfInverse M ((M 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [he x]; field_simp)
    (fun y ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [he]; field_simp),
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- Joint `C^∞` smoothness of `(x₀, s) ↦ temmeBetaT x₀ s` on `(0, 1) × ℝ`. -/
theorem contDiffOn_temmeBetaT :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ temmeBetaT p.1 p.2) (Ioo 0 1 ×ˢ univ) := by
  intro p hp
  have hx₀ : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  set t₀ := temmeBetaT p.1 p.2
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := temmeBetaT_mem_Ioo hx₀ p.2
  let F : ℝ × ℝ → ℝ := fun q ↦ temmeBetaEta q.2 q.1
  have hF_cd : ContDiffAt ℝ ∞ F (p.1, t₀) :=
    (contDiffOn_temmeBetaEta.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht₀, hx₀⟩)).comp
      (p.1, t₀) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hF_sd : HasStrictFDerivAt F (fderiv ℝ F (p.1, t₀)) (p.1, t₀) :=
    hF_cd.hasStrictFDerivAt_fderiv (by simp)
  have hslice := hasDerivAt_temmeBetaEta_aux ht₀ hx₀
  have hpair : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) t₀ :=
    (hasDerivAt_const t₀ p.1).prodMk (hasDerivAt_id' t₀)
  have hslice2 : HasDerivAt (fun t : ℝ ↦ F (p.1, t))
      ((fderiv ℝ F (p.1, t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) t₀ :=
    (hF_sd.hasFDerivAt.comp_hasDerivAt t₀ hpair).congr_deriv
      (by simp [ContinuousLinearMap.comp_apply])
  have hinv : (fderiv ℝ F (p.1, t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine continuousLinearMap_isInvertible_of_apply_one_ne_zero ?_
    rw [hslice2.unique hslice]
    exact (div_pos one_pos (mul_pos (mul_pos ht₀.1 (sub_pos.mpr ht₀.2))
      (Real.sqrt_pos.mpr (temmeJ_pos ht₀ hx₀)))).ne'
  have huniq : (fun q : ℝ × ℝ ↦ temmeBetaT q.1 q.2) =ᶠ[𝓝 (p.1, p.2)]
      hF_sd.jointImplicitFunctionOfProdDomain hinv := by
    have heq_self : F (p.1, t₀) = p.2 := temmeBetaEta_temmeBetaT hx₀ p.2
    rw [← heq_self]
    refine hF_sd.eventuallyEq_jointImplicitFunctionOfProdDomain hinv ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx₀, ht₀⟩] with q hq
    exact temmeBetaT_temmeBetaEta hq.2 hq.1
  have hcd := hF_sd.contDiffAt_jointImplicitFunctionOfProdDomain hinv hF_cd
  change ContDiffAt ℝ ∞ (hF_sd.jointImplicitFunctionOfProdDomain hinv)
    (p.1, temmeBetaEta (temmeBetaT p.1 p.2) p.1) at hcd
  rw [temmeBetaEta_temmeBetaT hx₀ p.2] at hcd
  exact (hcd.congr_of_eventuallyEq huniq).contDiffWithinAt

/-- Derivative of `s ↦ temmeBetaT x₀ s` for `x₀ ∈ (0, 1)`. -/
theorem hasDerivAt_temmeBetaT {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (temmeBetaT x₀)
      (temmeBetaT x₀ s * (1 - temmeBetaT x₀ s) * Real.sqrt (temmeJ (temmeBetaT x₀ s) x₀)) s := by
  have hd : HasDerivAt (temmeBetaT x₀) (deriv (temmeBetaT x₀) s) s :=
    (((contDiffOn_temmeBetaT.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hx₀, mem_univ s⟩)).comp s (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)).hasDerivAt
  have hcomp : HasDerivAt (fun s' : ℝ ↦ temmeBetaEta (temmeBetaT x₀ s') x₀) _ s :=
    (hasDerivAt_temmeBetaEta_aux (temmeBetaT_mem_Ioo hx₀ s) hx₀).comp s hd
  have h1 := (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦
    (temmeBetaEta_temmeBetaT hx₀ s').symm)).unique (hasDerivAt_id s)
  set t := temmeBetaT x₀ s
  have ht := temmeBetaT_mem_Ioo hx₀ s
  have hne : t * (1 - t) * Real.sqrt (temmeJ t x₀) ≠ 0 := mul_ne_zero
    (mul_ne_zero ht.1.ne' (sub_pos.mpr ht.2).ne') (Real.sqrt_pos.mpr (temmeJ_pos ht hx₀)).ne'
  have hdv : deriv (temmeBetaT x₀) s = t * (1 - t) * Real.sqrt (temmeJ t x₀) := by
    rw [one_div, inv_mul_eq_div, div_eq_iff hne] at h1; linarith
  exact hdv ▸ hd

/-- Off-diagonal derivative `dt/ds = s * t * (1 - t) / (t - x₀)` for `s ≠ 0`. -/
theorem hasDerivAt_temmeBetaT_of_ne {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ≠ 0) :
    HasDerivAt (temmeBetaT x₀)
      (s * temmeBetaT x₀ s * (1 - temmeBetaT x₀ s) / (temmeBetaT x₀ s - x₀)) s := by
  set t := temmeBetaT x₀ s
  have ht := temmeBetaT_mem_Ioo hx₀ s
  have hη : s = (t - x₀) * Real.sqrt (temmeJ t x₀) := by
    rw [← temmeBetaEta_temmeBetaT hx₀ s, temmeBetaEta_eq_sub_mul_sqrt_temmeJ ht hx₀]
  refine (hasDerivAt_temmeBetaT hx₀ s).congr_deriv ?_
  have hne : t - x₀ ≠ 0 := sub_ne_zero.mpr (temmeBetaT_ne_self hx₀ hs)
  calc t * (1 - t) * Real.sqrt (temmeJ t x₀)
      = ((t - x₀) * Real.sqrt (temmeJ t x₀)) * t * (1 - t) / (t - x₀) := by field_simp
    _ = s * t * (1 - t) / (t - x₀) := by rw [← hη]

private noncomputable def temmeDs (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ h p (0, 1)

private noncomputable def temmeDivDiff (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, temmeDs h (p.1, θ * p.2)

private lemma contDiffOn_temmeDs {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo 0 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (temmeDs h) (Ioo 0 1 ×ˢ univ) :=
  (hh.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) le_rfl).clm_apply contDiffOn_const

private lemma contDiffOn_temmeDivDiff {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo 0 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (temmeDivDiff h) (Ioo 0 1 ×ˢ univ) := by
  let W : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 ∈ Ioo (0 : ℝ) 1}
  have hW : IsOpen W := isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)
  have hF : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ temmeDs h (q.1.1, q.2 * q.1.2)) W :=
    (contDiffOn_temmeDs hh).comp (by fun_prop) fun _ hq ↦ ⟨hq, mem_univ _⟩
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure unitInterval))
    (g := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) continuous_subtype_val hW hF
    (U := Ioo (0 : ℝ) 1 ×ˢ univ) fun _ hp _ ↦ hp.1).congr fun p _ ↦ ?_
  dsimp only [temmeDivDiff]; rw [TauCeti.intervalIntegral_eq_integral_unitInterval]; simp

private lemma hasDerivAt_temmeDs_slice {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo 0 1 ×ˢ univ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ h (x₀, t)) (temmeDs h (x₀, s)) s :=
  ((hh.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ s⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x₀).prodMk (hasDerivAt_id s))

private lemma mul_temmeDivDiff_eq {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo 0 1 ×ˢ univ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    s * temmeDivDiff h (x₀, s) = h (x₀, s) - h (x₀, 0) := by
  have hder : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun θ' : ℝ ↦ h (x₀, θ' * s)) (temmeDs h (x₀, θ * s) * s) θ := fun θ _ ↦ by
    have h1 := hasDerivAt_temmeDs_slice hh hx₀ (θ * s)
    have h2 : HasDerivAt (fun θ' : ℝ ↦ θ' * s) (1 * s) θ := (hasDerivAt_id' θ).mul_const s
    have hc : HasDerivAt ((fun t : ℝ ↦ h (x₀, t)) ∘ fun θ' : ℝ ↦ θ' * s)
        (temmeDs h (x₀, θ * s) * (1 * s)) θ := h1.comp θ h2
    exact hc.congr_deriv (by ring)
  have hcont : ContinuousOn (fun θ : ℝ ↦ temmeDs h (x₀, θ * s) * s) (Icc 0 1) :=
    ((contDiffOn_temmeDs hh).continuousOn.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
      fun _ _ ↦ ⟨hx₀, mem_univ _⟩).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ ↦ hder θ (by simpa [uIcc_of_le zero_le_one] using hθ))
    (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  rw [one_mul, zero_mul, intervalIntegral.integral_mul_const] at hftc
  change temmeDivDiff h (x₀, s) * s = h (x₀, s) - h (x₀, 0) at hftc; linarith

/-- Zeroth Temme IBP amplitude `f₀(x₀, s) = √(x₀ (1 - x₀) J(t(x₀, s), x₀))`. -/
def temmeF0 (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 * (1 - p.1) * temmeJ (temmeBetaT p.1 p.2) p.1)

/-- Definitional unfolding of `TauCeti.temmeF0`. -/
theorem temmeF0_def (p : ℝ × ℝ) :
    temmeF0 p = Real.sqrt (p.1 * (1 - p.1) * temmeJ (temmeBetaT p.1 p.2) p.1) := by rw [temmeF0]

/-- First divided-difference amplitude `g₁(x₀, s) = (f₀(x₀, s) - f₀(x₀, 0)) / s`. -/
def temmeG1 : ℝ × ℝ → ℝ := temmeDivDiff temmeF0

/-- First IBP derivative amplitude `f₁(x₀, s) = ∂_s g₁(x₀, s)`. -/
def temmeF1 : ℝ × ℝ → ℝ := temmeDs temmeG1

/-- Second divided-difference amplitude `g₂(x₀, s) = (f₁(x₀, s) - f₁(x₀, 0)) / s`. -/
def temmeG2 : ℝ × ℝ → ℝ := temmeDivDiff temmeF1

/-- Second IBP derivative amplitude `f₂(x₀, s) = ∂_s g₂(x₀, s)`. -/
def temmeF2 : ℝ × ℝ → ℝ := temmeDs temmeG2

/-- Third divided-difference amplitude `g₃(x₀, s) = (f₂(x₀, s) - f₂(x₀, 0)) / s`. -/
def temmeG3 : ℝ × ℝ → ℝ := temmeDivDiff temmeF2

/-- Third IBP derivative amplitude `f₃(x₀, s) = ∂_s g₃(x₀, s)`. -/
def temmeF3 : ℝ × ℝ → ℝ := temmeDs temmeG3

/-- Joint `C^∞` smoothness of `TauCeti.temmeF0` on `(0, 1) × ℝ`. -/
theorem contDiffOn_temmeF0 : ContDiffOn ℝ ∞ temmeF0 (Ioo 0 1 ×ˢ univ) := fun p hp ↦
  let hJ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 * (1 - q.1) * temmeJ (temmeBetaT q.1 q.2) q.1) p :=
    (contDiffAt_fst.mul (contDiffAt_const.sub contDiffAt_fst)).mul
      ((contDiffOn_temmeJ.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨temmeBetaT_mem_Ioo hp.1 p.2, hp.1⟩)).comp p
        ((contDiffOn_temmeBetaT.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).prodMk
          contDiffAt_fst))
  (hJ.sqrt (mul_pos (mul_pos hp.1.1 (sub_pos.mpr hp.1.2))
    (temmeJ_pos (temmeBetaT_mem_Ioo hp.1 p.2) hp.1)).ne').contDiffWithinAt

/-- Joint `C^∞` smoothness of `TauCeti.temmeG1` on `(0, 1) × ℝ`. -/
theorem contDiffOn_temmeG1 : ContDiffOn ℝ ∞ temmeG1 (Ioo 0 1 ×ˢ univ) :=
  contDiffOn_temmeDivDiff contDiffOn_temmeF0

/-- Joint `C^∞` smoothness of `TauCeti.temmeF1` on `(0, 1) × ℝ`. -/
theorem contDiffOn_temmeF1 : ContDiffOn ℝ ∞ temmeF1 (Ioo 0 1 ×ˢ univ) :=
  contDiffOn_temmeDs contDiffOn_temmeG1

/-- Joint `C^∞` smoothness of `TauCeti.temmeG2` on `(0, 1) × ℝ`. -/
theorem contDiffOn_temmeG2 : ContDiffOn ℝ ∞ temmeG2 (Ioo 0 1 ×ˢ univ) :=
  contDiffOn_temmeDivDiff contDiffOn_temmeF1

/-- Joint `C^∞` smoothness of `TauCeti.temmeF2` on `(0, 1) × ℝ`. -/
theorem contDiffOn_temmeF2 : ContDiffOn ℝ ∞ temmeF2 (Ioo 0 1 ×ˢ univ) :=
  contDiffOn_temmeDs contDiffOn_temmeG2

/-- Joint `C^∞` smoothness of `TauCeti.temmeG3` on `(0, 1) × ℝ`. -/
theorem contDiffOn_temmeG3 : ContDiffOn ℝ ∞ temmeG3 (Ioo 0 1 ×ˢ univ) :=
  contDiffOn_temmeDivDiff contDiffOn_temmeF2

/-- Joint `C^∞` smoothness of `TauCeti.temmeF3` on `(0, 1) × ℝ`. -/
theorem contDiffOn_temmeF3 : ContDiffOn ℝ ∞ temmeF3 (Ioo 0 1 ×ˢ univ) :=
  contDiffOn_temmeDs contDiffOn_temmeG3

/-- Divided-difference identity `s * temmeG1 (x₀, s) = temmeF0 (x₀, s) - temmeF0 (x₀, 0)`. -/
theorem mul_temmeG1_eq {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    s * temmeG1 (x₀, s) = temmeF0 (x₀, s) - temmeF0 (x₀, 0) :=
  mul_temmeDivDiff_eq contDiffOn_temmeF0 hx₀ s

/-- Divided-difference identity `s * temmeG2 (x₀, s) = temmeF1 (x₀, s) - temmeF1 (x₀, 0)`. -/
theorem mul_temmeG2_eq {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    s * temmeG2 (x₀, s) = temmeF1 (x₀, s) - temmeF1 (x₀, 0) :=
  mul_temmeDivDiff_eq contDiffOn_temmeF1 hx₀ s

/-- Divided-difference identity `s * temmeG3 (x₀, s) = temmeF2 (x₀, s) - temmeF2 (x₀, 0)`. -/
theorem mul_temmeG3_eq {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    s * temmeG3 (x₀, s) = temmeF2 (x₀, s) - temmeF2 (x₀, 0) :=
  mul_temmeDivDiff_eq contDiffOn_temmeF2 hx₀ s

/-- Slice derivative `∂_s temmeG1 (x₀, s) = temmeF1 (x₀, s)`. -/
theorem hasDerivAt_temmeG1_slice {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ temmeG1 (x₀, t)) (temmeF1 (x₀, s)) s :=
  hasDerivAt_temmeDs_slice contDiffOn_temmeG1 hx₀ s

/-- Slice derivative `∂_s temmeG2 (x₀, s) = temmeF2 (x₀, s)`. -/
theorem hasDerivAt_temmeG2_slice {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ temmeG2 (x₀, t)) (temmeF2 (x₀, s)) s :=
  hasDerivAt_temmeDs_slice contDiffOn_temmeG2 hx₀ s

/-- Slice derivative `∂_s temmeG3 (x₀, s) = temmeF3 (x₀, s)`. -/
theorem hasDerivAt_temmeG3_slice {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ temmeG3 (x₀, t)) (temmeF3 (x₀, s)) s :=
  hasDerivAt_temmeDs_slice contDiffOn_temmeG3 hx₀ s

/-- Normalization `temmeF0 (x₀, 0) = 1` at the saddle point `s = 0`. -/
theorem temmeF0_zero {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : temmeF0 (x₀, 0) = 1 := by
  have hne : x₀ * (1 - x₀) ≠ 0 := mul_ne_zero hx₀.1.ne' (sub_pos.mpr hx₀.2).ne'
  rw [temmeF0, temmeBetaT_zero hx₀, temmeJ_self x₀, mul_one_div_cancel hne, Real.sqrt_one]

/-- Off-diagonal formula `temmeF0 (x₀, s) = s * √(x₀ * (1 - x₀)) / (t(x₀, s) - x₀)`. -/
theorem temmeF0_of_ne {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ≠ 0) :
    temmeF0 (x₀, s) = s * Real.sqrt (x₀ * (1 - x₀)) / (temmeBetaT x₀ s - x₀) := by
  set t := temmeBetaT x₀ s
  have ht := temmeBetaT_mem_Ioo hx₀ s
  have hs_eq : s = (t - x₀) * Real.sqrt (temmeJ t x₀) := by
    rw [← temmeBetaEta_temmeBetaT hx₀ s, temmeBetaEta_eq_sub_mul_sqrt_temmeJ ht hx₀]
  have hs₂ : 0 ≤ x₀ * (1 - x₀) := (mul_pos hx₀.1 (sub_pos.mpr hx₀.2)).le
  have hne : t - x₀ ≠ 0 := sub_ne_zero.mpr (temmeBetaT_ne_self hx₀ hs)
  rw [temmeF0, Real.sqrt_mul hs₂]
  calc Real.sqrt (x₀ * (1 - x₀)) * Real.sqrt (temmeJ t x₀)
      = ((t - x₀) * Real.sqrt (temmeJ t x₀)) * Real.sqrt (x₀ * (1 - x₀)) / (t - x₀) := by
        field_simp
    _ = s * Real.sqrt (x₀ * (1 - x₀)) / (t - x₀) := by rw [← hs_eq]

private lemma contDiff_slice {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo 0 1 ×ˢ univ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (fun s : ℝ ↦ h (x₀, s)) :=
  hh.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨hx₀, mem_univ _⟩

private lemma hasDerivAt_iter_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (k : ℕ) (s : ℝ) :
    HasDerivAt (deriv^[k] h) (deriv^[k + 1] h s) s := by
  rw [Function.iterate_succ_apply']
  exact ((hh.iterate_deriv k).differentiable (by simp) s).hasDerivAt

/-- Saddle-point values of `temmeG1`, `temmeF1`, and `temmeG2` at `s = 0`. -/
theorem temmeG1_F1_G2_at_zero {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeG1 (x₀, 0) = -temmeBetaC0 x₀ x₀ ∧ temmeF1 (x₀, 0) = temmeGamma1 x₀ ∧
      temmeG2 (x₀, 0) = -temmeBetaC1 x₀ x₀ + temmeGamma1 x₀ * temmeG1 (x₀, 0) := by
  let s₂ := x₀ * (1 - x₀)
  let σ := Real.sqrt s₂
  let d := 1 - 2 * x₀
  have hs₂ : 0 < s₂ := mul_pos hx₀.1 (sub_pos.mpr hx₀.2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs₂
  have hσ2 : σ ^ 2 = s₂ := Real.sq_sqrt hs₂.le
  let u : ℝ → ℝ := fun s ↦ temmeBetaT x₀ s - x₀
  let f : ℝ → ℝ := fun s ↦ temmeF0 (x₀, s)
  let g1 : ℝ → ℝ := fun s ↦ temmeG1 (x₀, s)
  let f1 : ℝ → ℝ := fun s ↦ temmeF1 (x₀, s)
  let g2 : ℝ → ℝ := fun s ↦ temmeG2 (x₀, s)
  have hu_cd : ContDiff ℝ ∞ u := (contDiff_slice contDiffOn_temmeBetaT hx₀).sub contDiff_const
  have hf_cd : ContDiff ℝ ∞ f := contDiff_slice contDiffOn_temmeF0 hx₀
  have hg1_cd : ContDiff ℝ ∞ g1 := contDiff_slice contDiffOn_temmeG1 hx₀
  have hf1_cd : ContDiff ℝ ∞ f1 := contDiff_slice contDiffOn_temmeF1 hx₀
  have hg2_cd : ContDiff ℝ ∞ g2 := contDiff_slice contDiffOn_temmeG2 hx₀
  let u1 := deriv^[1] u; let u2 := deriv^[2] u; let u3 := deriv^[3] u; let u4 := deriv^[4] u
  let f'1 := deriv^[1] f; let f'2 := deriv^[2] f; let f'3 := deriv^[3] f
  have hu0 : u 0 = 0 := by dsimp only [u]; rw [temmeBetaT_zero hx₀, sub_self]
  have hf0 : f 0 = 1 := temmeF0_zero hx₀
  have hu1_0 : u1 0 = σ := by
    have hd := (hasDerivAt_temmeBetaT hx₀ 0).sub_const x₀
    have hval := hd.unique (hasDerivAt_iter_deriv hu_cd 0 0)
    change temmeBetaT x₀ 0 * (1 - temmeBetaT x₀ 0) * Real.sqrt (temmeJ (temmeBetaT x₀ 0) x₀) =
      u1 0 at hval
    rw [temmeBetaT_zero hx₀, temmeJ_self x₀] at hval
    have hsq : s₂ * Real.sqrt (1 / s₂) = σ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have : Real.sqrt s₂ ≠ 0 := hσ.ne'
      field_simp
      dsimp only [σ]; rw [← sq, Real.sq_sqrt hs₂.le]
    exact hval.symm.trans hsq
  -- Relation `u s * u1 s = s * (s₂ + d * u s - u s ^ 2)` for all `s`
  have hode : ∀ s : ℝ, u s * u1 s = s * (s₂ + d * u s - u s ^ 2) := fun s ↦ by
    by_cases hs : s = 0
    · subst hs; simp [hu0]
    · have hval := (hasDerivAt_temmeBetaT_of_ne hx₀ hs).sub_const x₀ |>.unique
        (hasDerivAt_iter_deriv hu_cd 0 s)
      change s * temmeBetaT x₀ s * (1 - temmeBetaT x₀ s) / (temmeBetaT x₀ s - x₀) = u1 s at hval
      have hu_ne : u s ≠ 0 := sub_ne_zero.mpr (temmeBetaT_ne_self hx₀ hs)
      have hqt : temmeBetaT x₀ s * (1 - temmeBetaT x₀ s) = s₂ + d * u s - u s ^ 2 := by
        dsimp only [s₂, d, u]; ring
      rw [← hval]; change u s * (s * temmeBetaT x₀ s * (1 - temmeBetaT x₀ s) / u s) = _
      rw [mul_div_cancel₀ _ hu_ne, ← hqt]; ring
  -- 1st derivative of `hode`
  let K1 : ℝ → ℝ := fun s ↦ d * u1 s - 2 * u s * u1 s
  have hode1 : ∀ s : ℝ, u1 s ^ 2 + u s * u2 s - (s₂ + d * u s - u s ^ 2) = s * K1 s := fun s ↦ by
    have hL : HasDerivAt (fun y ↦ u y * u1 y) (u1 s ^ 2 + u s * u2 s) s :=
      ((hasDerivAt_iter_deriv hu_cd 0 s).mul (hasDerivAt_iter_deriv hu_cd 1 s)).congr_deriv
        (by simp only [Function.iterate_zero_apply, u1, u2]; ring)
    have hR : HasDerivAt (fun y ↦ y * (s₂ + d * u y - u y ^ 2))
        ((s₂ + d * u s - u s ^ 2) + s * K1 s) s := by
      have hq : HasDerivAt (fun y ↦ s₂ + d * u y - u y ^ 2) (K1 s) s :=
        (((hasDerivAt_const s s₂).add ((hasDerivAt_iter_deriv hu_cd 0 s).const_mul d)).sub
          ((hasDerivAt_iter_deriv hu_cd 0 s).pow 2)).congr_deriv
          (by simp only [Function.iterate_zero_apply, K1, u1]; ring)
      exact ((hasDerivAt_id' s).mul hq).congr_deriv (by ring)
    have heq := hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hode))
    linarith
  -- 2nd derivative of `hode`
  let K2 : ℝ → ℝ := fun s ↦ d * u2 s - 2 * (u1 s ^ 2 + u s * u2 s)
  have hK1_der : ∀ s : ℝ, HasDerivAt K1 (K2 s) s := fun s ↦ by
    have hd1 := (hasDerivAt_iter_deriv hu_cd 1 s).const_mul d
    have hd2 :=
      ((hasDerivAt_iter_deriv hu_cd 0 s).mul (hasDerivAt_iter_deriv hu_cd 1 s)).const_mul 2
    refine ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp only [K1, u1, Pi.sub_apply, Pi.mul_apply, Function.iterate_zero_apply]
      ring)).congr_deriv ?_
    simp only [Function.iterate_zero_apply, K2, u1, u2]; ring
  have hode2 : ∀ s : ℝ, 3 * u1 s * u2 s + u s * u3 s - 2 * K1 s = s * K2 s := fun s ↦ by
    have hL : HasDerivAt (fun y ↦ u1 y ^ 2 + u y * u2 y - (s₂ + d * u y - u y ^ 2))
        (3 * u1 s * u2 s + u s * u3 s - K1 s) s := by
      have h1 := ((hasDerivAt_iter_deriv hu_cd 1 s).pow 2).add
        ((hasDerivAt_iter_deriv hu_cd 0 s).mul (hasDerivAt_iter_deriv hu_cd 2 s))
      have h2 := ((hasDerivAt_const s s₂).add ((hasDerivAt_iter_deriv hu_cd 0 s).const_mul d)).sub
        ((hasDerivAt_iter_deriv hu_cd 0 s).pow 2)
      refine (h1.sub h2).congr_deriv ?_
      simp only [Function.iterate_zero_apply, K1, u1, u2, u3]; ring
    have hR := (hasDerivAt_id s).mul (hK1_der s)
    have heq := hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hode1))
    simp only [id_eq, one_mul] at heq; linarith
  have hu2_0 : u2 0 = 2 * d / 3 := by
    have h := hode2 0
    rw [hu0, hu1_0, zero_mul, add_zero, zero_mul] at h
    dsimp only [K1] at h; rw [hu0, hu1_0] at h
    have : 3 * σ * u2 0 = 2 * d * σ := by linarith
    field_simp [hσ.ne'] at *; linarith
  -- 3rd derivative of `hode`
  let K3 : ℝ → ℝ := fun s ↦ d * u3 s - 6 * u1 s * u2 s - 2 * u s * u3 s
  have hK2_der : ∀ s : ℝ, HasDerivAt K2 (K3 s) s := fun s ↦ by
    have hd1 := (hasDerivAt_iter_deriv hu_cd 2 s).const_mul d
    have hd2 := (((hasDerivAt_iter_deriv hu_cd 1 s).pow 2).add
      ((hasDerivAt_iter_deriv hu_cd 0 s).mul (hasDerivAt_iter_deriv hu_cd 2 s))).const_mul 2
    refine ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp only [K2, u1, u2, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
        Function.iterate_zero_apply])).congr_deriv ?_
    simp only [Function.iterate_zero_apply, K3, u1, u2, u3]; ring
  have hode3 : ∀ s : ℝ, 3 * u2 s ^ 2 + 4 * u1 s * u3 s + u s * u4 s - 3 * K2 s = s * K3 s :=
    fun s ↦ by
      have hL : HasDerivAt (fun y ↦ 3 * u1 y * u2 y + u y * u3 y - 2 * K1 y)
          (3 * u2 s ^ 2 + 4 * u1 s * u3 s + u s * u4 s - 2 * K2 s) s := by
        have h1 := ((hasDerivAt_iter_deriv hu_cd 1 s).const_mul 3).mul
          (hasDerivAt_iter_deriv hu_cd 2 s)
        have h2 := (hasDerivAt_iter_deriv hu_cd 0 s).mul (hasDerivAt_iter_deriv hu_cd 3 s)
        refine ((h1.add h2).sub ((hK1_der s).const_mul 2)).congr_deriv ?_
        simp only [Function.iterate_zero_apply, u1, u2, u3, u4]; ring
      have hR := (hasDerivAt_id s).mul (hK2_der s)
      have heq := hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hode2))
      simp only [id_eq, one_mul] at heq; linarith
  have hu3_0 : u3 0 = (1 - 13 * s₂) / (6 * σ) := by
    have h := hode3 0
    rw [hu0, hu1_0, hu2_0, zero_mul, add_zero, zero_mul] at h
    dsimp only [K2] at h; rw [hu0, hu1_0, hu2_0, zero_mul, add_zero] at h
    have hd2 : d ^ 2 = 1 - 4 * s₂ := by dsimp only [d, s₂]; ring
    have hlin : 6 * σ * u3 0 = 1 - 13 * s₂ := by nlinarith [h, hσ2, hd2]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp; linarith
  -- 4th derivative of `hode` at `0`
  have hu4_0 : u4 0 = -4 * d * (1 + 23 * s₂) / (45 * s₂) := by
    have hL : HasDerivAt (fun y ↦ 3 * u2 y ^ 2 + 4 * u1 y * u3 y + u y * u4 y - 3 * K2 y)
        (10 * u2 0 * u3 0 + 5 * u1 0 * u4 0 - 3 * K3 0) 0 := by
      have h1 := ((hasDerivAt_iter_deriv hu_cd 2 0).pow 2).const_mul 3
      have h2 :=
        ((hasDerivAt_iter_deriv hu_cd 1 0).const_mul 4).mul (hasDerivAt_iter_deriv hu_cd 3 0)
      have h3 := (hasDerivAt_iter_deriv hu_cd 0 0).mul (hasDerivAt_iter_deriv hu_cd 4 0)
      refine (((h1.add h2).add h3).sub ((hK2_der 0).const_mul 3)).congr_deriv ?_
      simp only [Function.iterate_zero_apply, u1, u2, u3, u4, hu0, zero_mul, add_zero]; ring
    have hK3_diff : DifferentiableAt ℝ K3 0 := by
      have h1 := ((hu_cd.iterate_deriv 3).differentiable (by simp) 0).const_mul d
      have h2 := (((hu_cd.iterate_deriv 1).differentiable (by simp) 0).const_mul 6).mul
        ((hu_cd.iterate_deriv 2).differentiable (by simp) 0)
      have h3 := ((hu_cd.differentiable (by simp) 0).const_mul 2).mul
        ((hu_cd.iterate_deriv 3).differentiable (by simp) 0)
      exact (h1.sub h2).sub h3
    have hR := (hasDerivAt_id 0).mul hK3_diff.hasDerivAt
    have heq := hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hode3))
    simp only [id_eq, one_mul, zero_mul, add_zero] at heq
    dsimp only [K3] at heq; rw [hu0, hu1_0, hu2_0, hu3_0, mul_zero, zero_mul, sub_zero] at heq
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hs₂_ne : s₂ ≠ 0 := hs₂.ne'
    have hlin : 45 * s₂ * u4 0 = -4 * d * (1 + 23 * s₂) := by
      field_simp at heq; rw [← hσ2] at heq ⊢; linear_combination (1 / 2) * heq
    field_simp; linarith
  -- Relation `f s * u s = σ * s` and its 1st..4th derivatives at `0`
  have hfu : ∀ s : ℝ, f s * u s = σ * s := fun s ↦ by
    by_cases hs : s = 0
    · subst hs; simp [hu0]
    · have h1 := temmeF0_of_ne hx₀ hs
      change f s = s * σ / u s at h1
      rw [h1, div_mul_cancel₀ _ (sub_ne_zero.mpr (temmeBetaT_ne_self hx₀ hs)), mul_comm]
  have hf_diff : ∀ s : ℝ, f'1 s * u s + f s * u1 s = σ := fun s ↦ by
    have hL : HasDerivAt (fun y ↦ f y * u y) (f'1 s * u s + f s * u1 s) s :=
      ((hasDerivAt_iter_deriv hf_cd 0 s).mul (hasDerivAt_iter_deriv hu_cd 0 s)).congr_deriv
        (by simp only [Function.iterate_zero_apply, f'1, u1])
    have hR : HasDerivAt (fun y ↦ f y * u y) σ s :=
      (((hasDerivAt_id' s).const_mul σ).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall hfu)
    exact hL.unique hR
  have hf_diff2 : ∀ s : ℝ, f'2 s * u s + 2 * f'1 s * u1 s + f s * u2 s = 0 := fun s ↦ by
    have hL : HasDerivAt (fun y ↦ f'1 y * u y + f y * u1 y)
        (f'2 s * u s + 2 * f'1 s * u1 s + f s * u2 s) s := by
      have h1 := (hasDerivAt_iter_deriv hf_cd 1 s).mul (hasDerivAt_iter_deriv hu_cd 0 s)
      have h2 := (hasDerivAt_iter_deriv hf_cd 0 s).mul (hasDerivAt_iter_deriv hu_cd 1 s)
      refine (h1.add h2).congr_deriv ?_
      simp only [Function.iterate_zero_apply, f'1, f'2, u1, u2]; ring
    exact hL.unique ((hasDerivAt_const s σ).congr_of_eventuallyEq (Eventually.of_forall hf_diff))
  have hf1_0 : f'1 0 = -d / (3 * σ) := by
    have h := hf_diff2 0; rw [hu0, hf0, hu1_0, hu2_0, mul_zero, zero_add, one_mul] at h
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp; linarith
  have hf_diff3 : ∀ s : ℝ, f'3 s * u s + 3 * f'2 s * u1 s + 3 * f'1 s * u2 s + f s * u3 s = 0 :=
    fun s ↦ by
      have hL : HasDerivAt (fun y ↦ f'2 y * u y + 2 * f'1 y * u1 y + f y * u2 y)
          (f'3 s * u s + 3 * f'2 s * u1 s + 3 * f'1 s * u2 s + f s * u3 s) s := by
        have h1 := (hasDerivAt_iter_deriv hf_cd 2 s).mul (hasDerivAt_iter_deriv hu_cd 0 s)
        have h2 :=
          ((hasDerivAt_iter_deriv hf_cd 1 s).const_mul 2).mul (hasDerivAt_iter_deriv hu_cd 1 s)
        have h3 := (hasDerivAt_iter_deriv hf_cd 0 s).mul (hasDerivAt_iter_deriv hu_cd 2 s)
        refine ((h1.add h2).add h3).congr_deriv ?_
        simp only [Function.iterate_zero_apply, f'1, f'2, f'3, u1, u2, u3]; ring
      exact hL.unique ((hasDerivAt_const s 0).congr_of_eventuallyEq (Eventually.of_forall hf_diff2))
  have hf2_0 : f'2 0 = 2 * temmeGamma1 x₀ := by
    have h := hf_diff3 0
    rw [hu0, hf0, hu1_0, hu2_0, hu3_0, hf1_0, mul_zero, zero_add, one_mul] at h
    have hd2 : d ^ 2 = 1 - 4 * s₂ := by dsimp only [d, s₂]; ring
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hs₂_ne : s₂ ≠ 0 := hs₂.ne'
    have hlin : 6 * s₂ * f'2 0 = 1 - s₂ := by
      field_simp at h; rw [← hσ2] at h ⊢; nlinarith [h, hσ2, hd2]
    dsimp only [temmeGamma1]
    rw [show 1 - x₀ + x₀ ^ 2 = 1 - s₂ by dsimp only [s₂]; ring,
      show 12 * x₀ * (1 - x₀) = 12 * s₂ by dsimp only [s₂]; ring]
    field_simp; linarith
  have hf3_0 : f'3 0 = 3 * (-temmeBetaC1 x₀ x₀ + temmeGamma1 x₀ * (-d / (3 * σ))) := by
    have hL : HasDerivAt (fun y ↦ f'3 y * u y + 3 * f'2 y * u1 y + 3 * f'1 y * u2 y + f y * u3 y)
        (4 * f'3 0 * u1 0 + 6 * f'2 0 * u2 0 + 4 * f'1 0 * u3 0 + f 0 * u4 0) 0 := by
      have h1 := (hasDerivAt_iter_deriv hf_cd 3 0).mul (hasDerivAt_iter_deriv hu_cd 0 0)
      have h2 :=
        ((hasDerivAt_iter_deriv hf_cd 2 0).const_mul 3).mul (hasDerivAt_iter_deriv hu_cd 1 0)
      have h3 :=
        ((hasDerivAt_iter_deriv hf_cd 1 0).const_mul 3).mul (hasDerivAt_iter_deriv hu_cd 2 0)
      have h4 := (hasDerivAt_iter_deriv hf_cd 0 0).mul (hasDerivAt_iter_deriv hu_cd 3 0)
      refine (((h1.add h2).add h3).add h4).congr_deriv ?_
      simp only [Function.iterate_zero_apply, f'1, f'2, f'3, u1, u2, u3, u4, hu0]; ring
    have heq :=
      hL.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (Eventually.of_forall hf_diff3))
    rw [hf0, hu1_0, hu2_0, hu3_0, hu4_0, hf1_0, hf2_0, one_mul] at heq
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hs₂_ne : s₂ ≠ 0 := hs₂.ne'
    have heq' : 180 * s₂ * σ * f'3 0 = -d * (16 + 8 * s₂) := by
      dsimp only [temmeGamma1] at heq
      rw [show 1 - x₀ + x₀ ^ 2 = 1 - s₂ by dsimp only [s₂]; ring,
        show 12 * x₀ * (1 - x₀) = 12 * s₂ by dsimp only [s₂]; ring] at heq
      rw [← hσ2] at heq ⊢
      have hcomb : 4 * f'3 0 * σ + 6 * (2 * ((1 - σ ^ 2) / (12 * σ ^ 2))) * (2 * d / 3) +
          4 * (-d / (3 * σ)) * ((1 - 13 * σ ^ 2) / (6 * σ)) +
          -4 * d * (1 + 23 * σ ^ 2) / (45 * σ ^ 2) =
          (180 * σ ^ 2 * σ * f'3 0 + d * (16 + 8 * σ ^ 2)) / (45 * σ ^ 2) := by
        field_simp; ring
      rw [hcomb, div_eq_zero_iff] at heq
      rcases heq with h0 | h0
      · linarith
      · exact absurd h0 (by positivity)
    rw [temmeBetaC1_self hx₀]
    dsimp only [temmeGamma1]
    rw [show 1 - x₀ + x₀ ^ 2 = 1 - s₂ by dsimp only [s₂]; ring,
      show 12 * x₀ * (1 - x₀) = 12 * s₂ by dsimp only [s₂]; ring,
      show 1 + 23 * x₀ - 23 * x₀ ^ 2 = 1 + 23 * s₂ by dsimp only [s₂]; ring,
      show x₀ * (1 - x₀) = s₂ by rfl, show Real.sqrt s₂ = σ by rfl, show 1 - 2 * x₀ = d by rfl]
    field_simp; linarith
  -- Connect `g1`, `f1`, `g2` at `0` to `f'1 0`, `f'2 0 / 2`, `f'3 0 / 3`
  have hmul1 : ∀ s : ℝ, s * g1 s = f s - 1 := fun s ↦ by
    simpa [g1, f, temmeG1, hf0] using mul_temmeDivDiff_eq contDiffOn_temmeF0 hx₀ s
  have hg1_d : ∀ s : ℝ, g1 s + s * f1 s = f'1 s := fun s ↦ by
    have hL : HasDerivAt (fun y ↦ y * g1 y) (g1 s + s * f1 s) s :=
      ((hasDerivAt_id' s).mul (hasDerivAt_temmeDs_slice contDiffOn_temmeG1 hx₀ s)).congr_deriv
        (by simp only [one_mul]; rfl)
    have hR : HasDerivAt (fun y ↦ f y - 1) (f'1 s) s :=
      ((hasDerivAt_iter_deriv hf_cd 0 s).sub_const 1).congr_deriv (by simp only [f'1])
    exact hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hmul1))
  have hg1_0 : g1 0 = -temmeBetaC0 x₀ x₀ := by
    have h := hg1_d 0; rw [zero_mul, add_zero, hf1_0] at h
    rw [h, temmeBetaC0_self hx₀]; dsimp only [d, σ, s₂]; ring
  let f1' := deriv f1
  have hf1_d : ∀ s : ℝ, 2 * f1 s + s * f1' s = f'2 s := fun s ↦ by
    have hL : HasDerivAt (fun y ↦ g1 y + y * f1 y) (2 * f1 s + s * f1' s) s := by
      have h1 := hasDerivAt_temmeDs_slice contDiffOn_temmeG1 hx₀ s
      have h2 := (hasDerivAt_id' s).mul ((hf1_cd.differentiable (by simp) s).hasDerivAt)
      refine (h1.add h2).congr_deriv ?_
      change temmeF1 (x₀, s) + (1 * f1 s + s * f1' s) = _; ring
    have hR : HasDerivAt f'1 (f'2 s) s := hasDerivAt_iter_deriv hf_cd 1 s
    exact hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hg1_d))
  have hf1_0' : f1 0 = temmeGamma1 x₀ := by
    have h := hf1_d 0; rw [zero_mul, add_zero, hf2_0] at h; linarith
  have hf1'_0 : 3 * f1' 0 = f'3 0 := by
    have hL : HasDerivAt (fun y ↦ 2 * f1 y + y * f1' y) (3 * f1' 0) 0 := by
      have h1 := (hf1_cd.differentiable (by simp) 0).hasDerivAt.const_mul 2
      have h2 := (hasDerivAt_id' 0).mul
        (((hf1_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiable_deriv_two 0).hasDerivAt)
      refine (h1.add h2).congr_deriv ?_
      simp only [one_mul, zero_mul, add_zero, f1']; ring
    have hR := hasDerivAt_iter_deriv hf_cd 2 0
    exact hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hf1_d))
  have hg2_0 : g2 0 = f1' 0 := by
    have hmul2 : ∀ s : ℝ, s * g2 s = f1 s - f1 0 := fun s ↦
      mul_temmeDivDiff_eq contDiffOn_temmeF1 hx₀ s
    have hL : HasDerivAt (fun y ↦ y * g2 y) (g2 0) 0 :=
      ((hasDerivAt_id' 0).mul (hg2_cd.differentiable (by simp) 0).hasDerivAt).congr_deriv
        (by simp)
    have hR := ((hf1_cd.differentiable (by simp) 0).hasDerivAt).sub_const (f1 0)
    exact hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hmul2))
  refine ⟨hg1_0, hf1_0', ?_⟩
  change g2 0 = -temmeBetaC1 x₀ x₀ + temmeGamma1 x₀ * g1 0
  rw [hg1_0, temmeBetaC0_self hx₀]
  have : -((1 - 2 * x₀) / (3 * Real.sqrt (x₀ * (1 - x₀)))) = -d / (3 * σ) := by
    dsimp only [d, σ, s₂]; ring
  rw [this]; linarith [hg2_0, hf1'_0, hf3_0]

/-- Identification `temmeBetaC0 x x₀ = -temmeG1 (x₀, η(x, x₀))` on `(0, 1) × (0, 1)`. -/
theorem temmeBetaC0_eq_neg_temmeG1 {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : temmeBetaC0 x x₀ = -temmeG1 (x₀, temmeBetaEta x x₀) := by
  suffices h : ∀ s : ℝ, temmeG1 (x₀, s) = -temmeBetaC0 (temmeBetaT x₀ s) x₀ by
    simpa [temmeBetaT_temmeBetaEta hx hx₀] using (congrArg Neg.neg (h (temmeBetaEta x x₀))).symm
  intro s
  by_cases hs : s = 0
  · subst hs; rw [temmeBetaT_zero hx₀, (temmeG1_F1_G2_at_zero hx₀).1]
  · set t := temmeBetaT x₀ s
    have ht := temmeBetaT_mem_Ioo hx₀ s
    have hmul := mul_temmeG1_eq hx₀ s
    rw [temmeF0_of_ne hx₀ hs, temmeF0_zero hx₀] at hmul
    rw [temmeBetaC0_of_ne ht hx₀ (temmeBetaT_ne_self hx₀ hs), temmeBetaEta_temmeBetaT hx₀ s]
    field_simp at hmul ⊢; linarith

/-- Joint `C^∞` smoothness of `TauCeti.temmeBetaC0` on `(0, 1) × (0, 1)`. -/
theorem contDiffOn_temmeBetaC0 :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ temmeBetaC0 p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  have hcomp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ -temmeG1 (p.2, temmeBetaEta p.1 p.2))
      (Ioo 0 1 ×ˢ Ioo 0 1) :=
    (contDiffOn_temmeG1.comp (contDiffOn_snd.prodMk contDiffOn_temmeBetaEta)
      fun _ hp ↦ ⟨hp.2, mem_univ _⟩).neg
  exact hcomp.congr fun _ hp ↦ temmeBetaC0_eq_neg_temmeG1 hp.1 hp.2

/-- Joint continuity of `TauCeti.temmeBetaC0` on `(0, 1) × (0, 1)`. -/
theorem continuousOn_temmeBetaC0 :
    ContinuousOn (fun p : ℝ × ℝ ↦ temmeBetaC0 p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
  contDiffOn_temmeBetaC0.continuousOn

/-- Off-diagonal formula for `temmeG1 (x₀, s)` for `s ≠ 0`. -/
theorem temmeG1_of_ne {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ≠ 0) :
    temmeG1 (x₀, s) = Real.sqrt (x₀ * (1 - x₀)) / (temmeBetaT x₀ s - x₀) - 1 / s := by
  have h := temmeBetaC0_eq_neg_temmeG1 (temmeBetaT_mem_Ioo hx₀ s) hx₀
  rw [temmeBetaEta_temmeBetaT hx₀ s,
    temmeBetaC0_of_ne (temmeBetaT_mem_Ioo hx₀ s) hx₀ (temmeBetaT_ne_self hx₀ hs),
    temmeBetaEta_temmeBetaT hx₀ s] at h
  linarith

/-- Off-diagonal formula for `temmeF1 (x₀, s)` for `s ≠ 0`. -/
theorem temmeF1_of_ne {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ≠ 0) :
    temmeF1 (x₀, s) =
      1 / s ^ 2 - s * Real.sqrt (x₀ * (1 - x₀)) *
        (temmeBetaT x₀ s * (1 - temmeBetaT x₀ s)) / (temmeBetaT x₀ s - x₀) ^ 3 := by
  set t := temmeBetaT x₀ s
  have hne : t - x₀ ≠ 0 := sub_ne_zero.mpr (temmeBetaT_ne_self hx₀ hs)
  have hder : HasDerivAt (fun s' : ℝ ↦ Real.sqrt (x₀ * (1 - x₀)) / (temmeBetaT x₀ s' - x₀) - 1 / s')
      (1 / s ^ 2 - s * Real.sqrt (x₀ * (1 - x₀)) * (t * (1 - t)) / (t - x₀) ^ 3) s := by
    have hd_inv := (hasDerivAt_const s (Real.sqrt (x₀ * (1 - x₀)))).div
      ((hasDerivAt_temmeBetaT_of_ne hx₀ hs).sub_const x₀) hne
    have hd_s := (hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_id' s) hs
    refine (hd_inv.sub hd_s).congr_deriv ?_
    change (0 * (t - x₀) - Real.sqrt (x₀ * (1 - x₀)) * (s * t * (1 - t) / (t - x₀))) /
      (t - x₀) ^ 2 - (0 * s - 1 * 1) / s ^ 2 = _
    field_simp; ring
  have heq : (fun s' : ℝ ↦ temmeG1 (x₀, s')) =ᶠ[𝓝 s]
      fun s' : ℝ ↦ Real.sqrt (x₀ * (1 - x₀)) / (temmeBetaT x₀ s' - x₀) - 1 / s' :=
    (eventually_ne_nhds hs).mono fun _ hs' ↦ temmeG1_of_ne hx₀ hs'
  exact (hasDerivAt_temmeG1_slice hx₀ s).unique (hder.congr_of_eventuallyEq heq)

/-- Identification `temmeBetaC1 x x₀ = -temmeG2 (x₀, η) + γ₁(x₀) * temmeG1 (x₀, η)` on
`(0, 1) × (0, 1)`. -/
theorem temmeBetaC1_eq_temmeG2_G1 {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeBetaC1 x x₀ =
      -temmeG2 (x₀, temmeBetaEta x x₀) + temmeGamma1 x₀ * temmeG1 (x₀, temmeBetaEta x x₀) := by
  suffices h : ∀ s : ℝ, temmeBetaC1 (temmeBetaT x₀ s) x₀ =
      -temmeG2 (x₀, s) + temmeGamma1 x₀ * temmeG1 (x₀, s) by
    simpa [temmeBetaT_temmeBetaEta hx hx₀] using h (temmeBetaEta x x₀)
  intro s
  by_cases hs : s = 0
  · subst hs; rw [temmeBetaT_zero hx₀, (temmeG1_F1_G2_at_zero hx₀).2.2]; ring
  · set t := temmeBetaT x₀ s
    have ht : t ∈ Ioo (0 : ℝ) 1 := temmeBetaT_mem_Ioo hx₀ s
    have hne : t ≠ x₀ := temmeBetaT_ne_self hx₀ hs
    have hu : t - x₀ ≠ 0 := sub_ne_zero.mpr hne
    have hs₂ : 0 < x₀ * (1 - x₀) := mul_pos hx₀.1 (sub_pos.mpr hx₀.2)
    have hσ : Real.sqrt (x₀ * (1 - x₀)) ≠ 0 := (Real.sqrt_pos.mpr hs₂).ne'
    have hmul := mul_temmeG2_eq hx₀ s
    rw [temmeF1_of_ne hx₀ hs, (temmeG1_F1_G2_at_zero hx₀).2.1] at hmul
    have hg2 : temmeG2 (x₀, s) = (1 / s ^ 2 - s * Real.sqrt (x₀ * (1 - x₀)) * (t * (1 - t)) /
        (t - x₀) ^ 3 - temmeGamma1 x₀) / s := by
      have h1 := congrArg (· / s) hmul
      simpa [hs] using h1
    have hg1 : temmeG1 (x₀, s) = Real.sqrt (x₀ * (1 - x₀)) / (t - x₀) - 1 / s :=
      temmeG1_of_ne hx₀ hs
    rw [hg2, hg1, temmeBetaC1_of_ne ht hx₀ hne,
      show temmeBetaEta t x₀ = s from temmeBetaEta_temmeBetaT hx₀ s, rpow_three_halves hs₂.le]
    dsimp only [temmeGamma1]
    set σ := Real.sqrt (x₀ * (1 - x₀))
    have hσ2 : σ ^ 2 = x₀ * (1 - x₀) := Real.sq_sqrt hs₂.le
    have hqt : t * (1 - t) = σ ^ 2 + (1 - 2 * x₀) * (t - x₀) - (t - x₀) ^ 2 := by
      rw [hσ2]; ring
    rw [hqt, show 1 - x₀ + x₀ ^ 2 = 1 - σ ^ 2 by rw [hσ2]; ring,
      show 12 * x₀ * (1 - x₀) = 12 * σ ^ 2 by rw [hσ2]; ring,
      show 1 - 13 * x₀ + 13 * x₀ ^ 2 = 1 - 13 * σ ^ 2 by rw [hσ2]; ring,
      show x₀ * (1 - x₀) = σ ^ 2 from hσ2.symm]
    field_simp; ring

/-- Joint `C^∞` smoothness of `TauCeti.temmeBetaC1` on `(0, 1) × (0, 1)`. -/
theorem contDiffOn_temmeBetaC1 :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ temmeBetaC1 p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  have hγ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ temmeGamma1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 1 - p.2 + p.2 ^ 2) _).div
      (by fun_prop : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 12 * p.2 * (1 - p.2)) _)
      fun _ hp ↦ mul_ne_zero (mul_ne_zero (by norm_num) hp.2.1.ne') (sub_pos.mpr hp.2.2).ne'
  have hg2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ temmeG2 (p.2, temmeBetaEta p.1 p.2))
      (Ioo 0 1 ×ˢ Ioo 0 1) := contDiffOn_temmeG2.comp
    (contDiffOn_snd.prodMk contDiffOn_temmeBetaEta) fun _ hp ↦ ⟨hp.2, mem_univ _⟩
  have hg1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ temmeG1 (p.2, temmeBetaEta p.1 p.2))
      (Ioo 0 1 ×ˢ Ioo 0 1) := contDiffOn_temmeG1.comp
    (contDiffOn_snd.prodMk contDiffOn_temmeBetaEta) fun _ hp ↦ ⟨hp.2, mem_univ _⟩
  exact (hg2.neg.add (hγ.mul hg1)).congr fun _ hp ↦ temmeBetaC1_eq_temmeG2_G1 hp.1 hp.2

/-- Joint continuity of `TauCeti.temmeBetaC1` on `(0, 1) × (0, 1)`. -/
theorem continuousOn_temmeBetaC1 :
    ContinuousOn (fun p : ℝ × ℝ ↦ temmeBetaC1 p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
  contDiffOn_temmeBetaC1.continuousOn

end TauCeti
