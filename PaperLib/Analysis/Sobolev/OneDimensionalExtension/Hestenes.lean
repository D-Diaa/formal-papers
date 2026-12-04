/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.OneDimensionalExtension.Basic
public import PaperLib.Analysis.Sobolev.OneDimensionalExtension.Reflection

import PaperLib.Analysis.Sobolev.OneDimensionalExtension.Gluing
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hestenes--Rogers Sobolev Extension Operator from Intervals to the Real Line

This module establishes Sobolev `W^{m,r}` boundedness of the Hestenes--Rogers extension operator
`OneDimensionalSobolev.hestenesExtend` from `(a, b)` to `ℝ` over `TauCeti.Wkp`, building on
`PaperLib.Analysis.Sobolev.OneDimensionalExtension.Reflection`:

1. **Sobolev `W^{m,r}` boundedness**: boundedness of `OneDimensionalSobolev.hestenesExtend`
   from `W^{m,r}(a, b)` to `W^{m,r}(ℝ)` for all `a < b`, `m : ℕ`, and `1 ≤ r ≤ ∞` in both the
   canonical graph norm and `OneDimensionalSobolev.sumNorm`
   (`OneDimensionalSobolev.exists_wkp_hestenesExtend`).
2. **Active witnesses**: extending `x ↦ x ^ 2` from `(0, 1)` to `ℝ` in `W^{2,2}(ℝ)`
   (`OneDimensionalSobolev.hestenesExtend_sq_witness`), and sharpness showing that naive
   zero-extension of `x ↦ 1` on `(0, 1)` fails `W^{1,2}(ℝ)` while
   `OneDimensionalSobolev.hestenesExtend` succeeds
   (`OneDimensionalSobolev.not_exists_wkp_indicator_one_top`,
   `OneDimensionalSobolev.hestenesExtend_one_vs_indicator_witness`).

## Main declarations

* `OneDimensionalSobolev.exists_wkp_hestenesExtend`
* `OneDimensionalSobolev.hestenesExtend_sq_witness`
* `OneDimensionalSobolev.not_exists_wkp_indicator_one_top`
* `OneDimensionalSobolev.hestenesExtend_one_vs_indicator_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace OneDimensionalSobolev

/-! ### Section 4: `W^{m, r}` boundedness of `hestenesExtend` -/

section WkpBoundedness

private theorem ae_eq_of_restrict_top {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] g) : f =ᵐ[volume] g := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private theorem iteratedDeriv_comp_affine {j k : ℕ} (hjk : j ≤ k) {g : ℝ → ℝ}
    (hg : ContDiff ℝ k g) (s c t : ℝ) :
    iteratedDeriv j (fun y ↦ g (s * y + c)) t = s ^ j * iteratedDeriv j g (s * t + c) := by
  have h1 : ContDiff ℝ j (fun z ↦ g (z + c)) :=
    (hg.of_le (by exact_mod_cast hjk)).comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_comp_const_mul h1 s, iteratedDeriv_comp_add_const]

private theorem iteratedDeriv_eq_zero_of_eqOn_Ici {R : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, R ≤ t → f t = 0) {t : ℝ} (ht : R < t) (i : ℕ) :
    iteratedDeriv i f t = 0 := by
  have hev : f =ᶠ[𝓝 t] 0 :=
    eventually_of_mem (Ioi_mem_nhds ht) fun y hy ↦ hf y (le_of_lt hy)
  rw [hev.iteratedDeriv_eq i, iteratedDeriv_const_zero]

private theorem exists_bound_iteratedDeriv_Icc {a b : ℝ} (k : ℕ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) :
    ∃ M > 0, ∀ i : Fin (k + 2), ∀ t ∈ Icc 0 (b - a), |iteratedDeriv i.1 η t| ≤ M := by
  have hbd : ∀ i : Fin (k + 2), ∃ C : ℝ, ∀ t ∈ Icc 0 (b - a), ‖iteratedDeriv i.1 η t‖ ≤ C :=
    fun i ↦ isCompact_Icc.exists_bound_of_continuousOn
      ((hη.continuous_iteratedDeriv i.1 (by simp)).continuousOn)
  choose C hC using hbd
  refine ⟨1 + ∑ i : Fin (k + 2), max (C i) 0, by
    have hs : 0 ≤ ∑ i : Fin (k + 2), max (C i) 0 :=
      Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith, fun i t ht ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC i t ht).trans ((le_max_left _ _).trans
    ((Finset.single_le_sum (fun j _ ↦ le_max_right (C j) 0) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)))

private theorem hasWeakLineDerivOn_of_contDiff_Ioi {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    HasWeakLineDerivOn volume ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ u (deriv u) 1 := by
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    (hu.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    ((hu.continuous_deriv le_rfl).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    fun t _ ↦ ?_
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hu.differentiable one_ne_zero t).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)

private theorem hasWeakLineDerivOn_Ioo_to_Ioi_of_vanish {u u' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hIoo : HasWeakLineDerivOn volume ⟨Ioo 0 (b - a), isOpen_Ioo⟩ u u' 1)
    (hu0 : ∀ t, 2 * (b - a) / 3 < t → u t = 0)
    (hu'0 : ∀ t, 2 * (b - a) / 3 < t → u' t = 0) :
    HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u u' 1 := by
  let V₁ : Opens ℝ := ⟨Ioo 0 (b - a), isOpen_Ioo⟩
  let V₂ : Opens ℝ := ⟨Ioi (2 * (b - a) / 3), isOpen_Ioi⟩
  have hcov : V₁ ⊔ V₂ = ⟨Ioi 0, isOpen_Ioi⟩ := by
    apply SetLike.coe_injective; ext t
    simp only [Opens.coe_sup, Opens.coe_mk, mem_union, mem_Ioo, mem_Ioi, V₁, V₂]
    constructor
    · rintro (⟨ht0, _⟩ | ht)
      · exact ht0
      · exact (by linarith : (0 : ℝ) < 2 * (b - a) / 3).trans ht
    · intro ht0; by_cases h : t < b - a
      · exact Or.inl ⟨ht0, h⟩
      · exact Or.inr (by linarith [not_lt.mp h])
  have hV₂ : HasWeakLineDerivOn volume V₂ u u' 1 :=
    ((hasWeakLineDerivOn_zero (μ := volume) (Ω := V₂) (v := (1 : ℝ))).congr_ae
      ((ae_restrict_iff' V₂.isOpen.measurableSet).mpr
        (Eventually.of_forall fun t ht ↦ (hu0 t ht).symm))).congr_ae_deriv
      ((ae_restrict_iff' V₂.isOpen.measurableSet).mpr
        (Eventually.of_forall fun t ht ↦ (hu'0 t ht).symm))
  rw [← hcov]
  exact hIoo.sup hV₂

private theorem eLpNorm_comp_unit_affine_le {a b s c : ℝ} (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    (p : ℕ) {r : ℝ≥0∞} (F : ℝ → ℝ) :
    eLpNorm (fun t : ℝ ↦ s ^ p * F (s * t + c)) r (volume.restrict (Ioo 0 (b - a))) ≤
      eLpNorm F r (volume.restrict (Ioo a b)) := by
  have hpow1 : |s ^ p| = 1 := by rw [abs_pow, hsabs, one_pow]
  have hs1 : |s⁻¹| = 1 := by rw [abs_inv, hsabs, inv_one]
  have hsm : eLpNorm (fun t : ℝ ↦ s ^ p * F (s * t + c)) r (volume.restrict (Ioo 0 (b - a))) =
      eLpNorm (fun t : ℝ ↦ F (s * t + c)) r (volume.restrict (Ioo 0 (b - a))) := by
    simpa only [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs, hpow1, ENNReal.ofReal_one,
      one_mul] using eLpNorm_const_smul (s ^ p) (fun t : ℝ ↦ F (s * t + c)) r
        (volume.restrict (Ioo 0 (b - a)))
  have haff := eLpNorm_comp_affine_le (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    (Omega' := ⟨Ioo 0 (b - a), isOpen_Ioo⟩) hs c hmaps F r
  rw [hs1, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, Opens.coe_mk, Opens.coe_mk] at haff
  exact hsm.trans_le haff

private theorem eLpNorm_const_mul_iteratedDeriv_eta_mul_le {a b : ℝ} (hab : a < b)
    {r : ℝ≥0∞} {η h : ℝ → ℝ} {c0 M : ℝ} (hc0 : 0 ≤ c0)
    (hηCD : ContDiff ℝ ∞ η) (hη0 : ∀ t, 2 * (b - a) / 3 ≤ t → η t = 0)
    (i : ℕ) (hiM : ∀ t ∈ Icc 0 (b - a), |iteratedDeriv i η t| ≤ M)
    (hhm : AEStronglyMeasurable h (volume.restrict (Ioo 0 (b - a)))) :
    eLpNorm (fun t ↦ (c0 * iteratedDeriv i η t) * h t) r (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (c0 * M) * eLpNorm h r (volume.restrict (Ioo 0 (b - a))) := by
  have hind : (fun t ↦ (c0 * iteratedDeriv i η t) * h t) =ᵐ[volume.restrict (Ioi 0)]
      (Ioo 0 (b - a)).indicator (fun t ↦ (c0 * iteratedDeriv i η t) * h t) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht ↦ ?_
    by_cases htb : t < b - a
    · rw [Set.indicator_of_mem (show t ∈ Ioo 0 (b - a) from ⟨ht, htb⟩)]
    · rw [Set.indicator_of_notMem (fun (hc : t ∈ Ioo 0 (b - a)) ↦ htb hc.2),
        iteratedDeriv_eq_zero_of_eqOn_Ici hη0 (by linarith [not_lt.mp htb]) i, mul_zero, zero_mul]
  have hmeas : AEStronglyMeasurable (fun t ↦ (c0 * iteratedDeriv i η t) * h t)
      (volume.restrict (Ioo 0 (b - a))) :=
    (continuous_const.mul (hηCD.continuous_iteratedDeriv i (by simp))).aestronglyMeasurable.mul hhm
  rw [eLpNorm_congr_ae hind,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas ?_ r
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc0]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hiM t (Ioo_subset_Icc_self ht)) hc0) (abs_nonneg _)

private theorem eLpNorm_iteratedDeriv_gφ_le {a b s c : ℝ} (hab : a < b) (k : ℕ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (k + 1)) {p : ℕ} (hp : p ≤ k) :
    let g := contDiffRepresentative hab (Nat.succ_pos k) u
    eLpNorm (iteratedDeriv p (fun t ↦ g (s * t + c))) r (volume.restrict (Ioo 0 (b - a))) ≤
      ENNReal.ofReal (sumNorm (k + 1) u) := by
  intro g
  have hgCD := contDiff_contDiffRepresentative hab (Nat.succ_pos k) u
  have hqmp := (quasiMeasurePreserving_affine_volume hs c).restrict hmaps
  have hae : iteratedDeriv p (fun t ↦ g (s * t + c)) =ᵐ[volume.restrict (Ioo 0 (b - a))]
      fun t ↦ s ^ p * partialIter (k + 1) p (by omega) u (s * t + c) := by
    filter_upwards [hqmp.ae (iteratedDeriv_contDiffRepresentative_ae hab (Nat.succ_pos k)
      u p (by omega))] with t ht
    rw [iteratedDeriv_comp_affine hp hgCD s c t]
    exact congrArg (s ^ p * ·) ht
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_comp_unit_affine_le hs hsabs hmaps p
    (partialIter (k + 1) p (by omega) u : ℝ → ℝ)).trans ?_
  change eLpNorm (partialIter (k + 1) p (by omega) u : ℝ → ℝ) r
    (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) ≤ ENNReal.ofReal (sumNorm (k + 1) u)
  rw [← MeasureTheory.Lp.eNorm_def, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sumNorm_def]
  exact Finset.single_le_sum
    (fun j _ ↦ norm_nonneg (partialIter (k + 1) j.1 (Nat.lt_succ_iff.mp j.2) u))
    (Finset.mem_univ (⟨p, by omega⟩ : Fin (k + 2)))

private theorem eLpNorm_eta_deriv_mul_gφ_deriv_le {a b : ℝ} (hab : a < b) (k : ℕ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {s c c0 M : ℝ} (hc0 : 0 ≤ c0) (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    {η : ℝ → ℝ} (hηCD : ContDiff ℝ ∞ η) (hη0 : ∀ t, 2 * (b - a) / 3 ≤ t → η t = 0)
    (hM : ∀ i : Fin (k + 2), ∀ t ∈ Icc 0 (b - a), |iteratedDeriv i.1 η t| ≤ M)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (k + 1)) {i j : ℕ} (hi : i < k + 2) (hj : j ≤ k) :
    let gφ : ℝ → ℝ := fun t ↦ contDiffRepresentative hab (Nat.succ_pos k) u (s * t + c)
    eLpNorm (fun t ↦ (c0 * iteratedDeriv i η t) * iteratedDeriv j gφ t) r
        (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (c0 * M) * ENNReal.ofReal (sumNorm (k + 1) u) := by
  intro gφ
  have hgφCD : ContDiff ℝ k gφ :=
    (contDiff_contDiffRepresentative hab (Nat.succ_pos k) u).comp (by fun_prop)
  have h0 := eLpNorm_const_mul_iteratedDeriv_eta_mul_le (r := r) hab hc0 hηCD hη0 i
    (fun t ht ↦ hM ⟨i, hi⟩ t ht)
    (hgφCD.continuous_iteratedDeriv j (by exact_mod_cast hj)).aestronglyMeasurable
  have hbd := eLpNorm_iteratedDeriv_gφ_le hab k hs hsabs hmaps u hj
  exact h0.trans (by gcongr)

private def hestenesSideDerivSum (k : ℕ) (s c : ℝ) (η g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range k, (k.choose (l + 1) : ℝ) *
    (iteratedDeriv (l + 2) η t * iteratedDeriv (k - (l + 1)) (fun y ↦ g (s * y + c)) t +
     iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1) + 1) (fun y ↦ g (s * y + c)) t)

private def hestenesSideDerivTop (k : ℕ) (s c : ℝ) (η g D : ℝ → ℝ) (t : ℝ) : ℝ :=
  η t * (s ^ (k + 1) * D (s * t + c)) +
    deriv η t * iteratedDeriv k (fun y ↦ g (s * y + c)) t +
    hestenesSideDerivSum k s c η g t

private theorem eLpNorm_hestenesSideDerivSum_term_le {a b : ℝ} (hab : a < b) (k l : ℕ)
    (hlk : l < k) {r : ℝ≥0∞} [Fact (1 ≤ r)] {s c M : ℝ} (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    {η : ℝ → ℝ} (hηCD : ContDiff ℝ ∞ η) (hη0 : ∀ t, 2 * (b - a) / 3 ≤ t → η t = 0)
    (hM : ∀ i : Fin (k + 2), ∀ t ∈ Icc 0 (b - a), |iteratedDeriv i.1 η t| ≤ M)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (k + 1)) :
    let gφ : ℝ → ℝ := fun t ↦ contDiffRepresentative hab (Nat.succ_pos k) u (s * t + c)
    eLpNorm (fun t ↦ (k.choose (l + 1) : ℝ) *
        (iteratedDeriv (l + 2) η t * iteratedDeriv (k - (l + 1)) gφ t +
         iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1) + 1) gφ t)) r
        (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal ((k.choose (l + 1) : ℝ) * (2 * M)) *
        ENNReal.ofReal (sumNorm (k + 1) u) := by
  intro gφ
  let c_l : ℝ := k.choose (l + 1)
  have hA := eLpNorm_eta_deriv_mul_gφ_deriv_le hab k (Nat.cast_nonneg (k.choose (l + 1))) hs
    hsabs hmaps hηCD hη0 hM u (i := l + 2) (j := k - (l + 1)) (by omega) (by omega)
  have hB := eLpNorm_eta_deriv_mul_gφ_deriv_le hab k (Nat.cast_nonneg (k.choose (l + 1))) hs
    hsabs hmaps hηCD hη0 hM u (i := l + 1) (j := k - (l + 1) + 1) (by omega) (by omega)
  rw [show (fun t ↦ (k.choose (l + 1) : ℝ) *
        (iteratedDeriv (l + 2) η t * iteratedDeriv (k - (l + 1)) gφ t +
         iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1) + 1) gφ t)) =
      (fun t ↦ (c_l * iteratedDeriv (l + 2) η t) * iteratedDeriv (k - (l + 1)) gφ t) +
        fun t ↦ (c_l * iteratedDeriv (l + 1) η t) * iteratedDeriv (k - (l + 1) + 1) gφ t from
    funext fun t ↦ by simp only [Pi.add_apply, c_l]; ring]
  refine (eLpNorm_add_le Fact.out).trans ((add_le_add hA hB).trans_eq ?_)
  rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2; ring

private theorem eLpNorm_hestenesSideDerivSum_le {a b : ℝ} (hab : a < b) (k : ℕ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {s c M : ℝ} (hMpos : 0 < M) (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    {η : ℝ → ℝ} (hηCD : ContDiff ℝ ∞ η) (hη0 : ∀ t, 2 * (b - a) / 3 ≤ t → η t = 0)
    (hM : ∀ i : Fin (k + 2), ∀ t ∈ Icc 0 (b - a), |iteratedDeriv i.1 η t| ≤ M)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (k + 1)) :
    let g : ℝ → ℝ := contDiffRepresentative hab (Nat.succ_pos k) u
    eLpNorm (hestenesSideDerivSum k s c η g) r (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (2 * 2 ^ k * M) * ENNReal.ofReal (sumNorm (k + 1) u) := by
  intro g
  let gφ : ℝ → ℝ := fun t ↦ g (s * t + c)
  have hsum_fn : hestenesSideDerivSum k s c η g = ∑ l ∈ Finset.range k, fun t ↦
      (k.choose (l + 1) : ℝ) *
        (iteratedDeriv (l + 2) η t * iteratedDeriv (k - (l + 1)) gφ t +
         iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1) + 1) gφ t) := by
    ext t; simp only [hestenesSideDerivSum, Finset.sum_apply, gφ]
  rw [hsum_fn]
  refine (eLpNorm_sum_le Fact.out).trans ((Finset.sum_le_sum fun l hl ↦
    eLpNorm_hestenesSideDerivSum_term_le hab k l (Finset.mem_range.mp hl) hs hsabs hmaps
      hηCD hη0 hM u).trans ?_)
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
    fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hMpos.le)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  have hle_nat : ∑ l ∈ Finset.range k, k.choose (l + 1) ≤ 2 ^ k := by
    cases k with
    | zero => simp
    | succ k' => have h := Nat.sum_range_choose (k' + 1); rw [Finset.sum_range_succ'] at h; omega
  have hsum_le : ∑ l ∈ Finset.range k, (k.choose (l + 1) : ℝ) ≤ 2 ^ k := by exact_mod_cast hle_nat
  rw [← Finset.sum_mul]; nlinarith [hMpos]

private theorem eLpNorm_hestenesSideDerivTop_le {a b : ℝ} (hab : a < b) (k : ℕ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {s c M : ℝ} (hMpos : 0 < M) (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    {η : ℝ → ℝ} (hηCD : ContDiff ℝ ∞ η)
    (hη0 : ∀ t, 2 * (b - a) / 3 ≤ t → η t = 0)
    (hM : ∀ i : Fin (k + 2), ∀ t ∈ Icc 0 (b - a), |iteratedDeriv i.1 η t| ≤ M)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (k + 1)) :
    let g : ℝ → ℝ := contDiffRepresentative hab (Nat.succ_pos k) u
    let D : ℝ → ℝ := partialIter (k + 1) (k + 1) le_rfl u
    eLpNorm (hestenesSideDerivTop k s c η g D) r (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (M * (2 ^ (k + 1) + 2 * 2 ^ k) * sumNorm (k + 1) u) := by
  intro g D
  let gφ : ℝ → ℝ := fun t ↦ g (s * t + c)
  have hDφ_mem : MemLp (fun t ↦ s ^ (k + 1) * D (s * t + c)) r (volume.restrict (Ioo 0 (b - a))) :=
    (memLp_comp_affine (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (Omega' := ⟨Ioo 0 (b - a), isOpen_Ioo⟩)
      hs c hmaps (Lp.memLp _)).const_mul (s ^ (k + 1))
  have hD_norm : eLpNorm (fun t : ℝ ↦ s ^ (k + 1) * D (s * t + c)) r
      (volume.restrict (Ioo 0 (b - a))) ≤ ENNReal.ofReal (sumNorm (k + 1) u) := by
    refine (eLpNorm_comp_unit_affine_le hs hsabs hmaps (k + 1) D).trans ?_
    change eLpNorm (partialIter (k + 1) (k + 1) le_rfl u : ℝ → ℝ) r
      (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) ≤ ENNReal.ofReal (sumNorm (k + 1) u)
    rw [← MeasureTheory.Lp.eNorm_def, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sumNorm_def]
    exact Finset.single_le_sum
      (fun j _ ↦ norm_nonneg (partialIter (k + 1) j.1 (Nat.lt_succ_iff.mp j.2) u))
      (Finset.mem_univ (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 2)))
  have h1 : eLpNorm (fun t ↦ η t * (s ^ (k + 1) * D (s * t + c))) r (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal M * ENNReal.ofReal (sumNorm (k + 1) u) := by
    have h0 := eLpNorm_const_mul_iteratedDeriv_eta_mul_le (r := r) hab zero_le_one hηCD hη0 0
      (fun t ht ↦ hM ⟨0, by omega⟩ t ht) hDφ_mem.aestronglyMeasurable
    simp only [one_mul, iteratedDeriv_zero] at h0; exact h0.trans (by gcongr)
  have h2 : eLpNorm (fun t ↦ deriv η t * iteratedDeriv k gφ t) r (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal M * ENNReal.ofReal (sumNorm (k + 1) u) := by
    have h0 := eLpNorm_eta_deriv_mul_gφ_deriv_le hab k zero_le_one hs hsabs hmaps hηCD hη0 hM u
      (i := 1) (j := k) (by omega) le_rfl
    simpa only [one_mul, iteratedDeriv_one] using h0
  have h3 := eLpNorm_hestenesSideDerivSum_le hab k hMpos hs hsabs hmaps hηCD hη0 hM u
  rw [show hestenesSideDerivTop k s c η g D =
      (fun t ↦ η t * (s ^ (k + 1) * D (s * t + c))) +
        (fun t ↦ deriv η t * iteratedDeriv k gφ t) + hestenesSideDerivSum k s c η g from
    funext fun t ↦ by simp only [hestenesSideDerivTop, Pi.add_apply, gφ]]
  refine ((eLpNorm_add_le Fact.out).trans
    (add_le_add ((eLpNorm_add_le Fact.out).trans (add_le_add h1 h2)) h3)).trans ?_
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hMpos.le hMpos.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sumNorm_nonneg (k + 1) u))
  have h2p : (2 : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero k) 2
  nlinarith

private theorem hasWeakLineDerivOn_hestenesSideDerivTop {a b : ℝ} (hab : a < b) (k : ℕ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {s c : ℝ} (hs : s ≠ 0)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    {η : ℝ → ℝ} (hηCD : ContDiff ℝ ∞ η)
    (hη0 : ∀ t, 2 * (b - a) / 3 ≤ t → η t = 0)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (k + 1)) :
    let g : ℝ → ℝ := contDiffRepresentative hab (Nat.succ_pos k) u
    let D : ℝ → ℝ := partialIter (k + 1) (k + 1) le_rfl u
    HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (iteratedDeriv k (fun t ↦ η t * g (s * t + c))) (hestenesSideDerivTop k s c η g D) 1 := by
  intro g D
  have hgCD := contDiff_contDiffRepresentative hab (Nat.succ_pos k) u
  let gφ : ℝ → ℝ := fun t ↦ g (s * t + c)
  have hgφCD : ContDiff ℝ k gφ := hgCD.comp (by fun_prop)
  let v : ℝ → ℝ := fun t ↦ η t * gφ t
  have hη_deriv_0 : ∀ (i : ℕ) {t : ℝ}, 2 * (b - a) / 3 < t → iteratedDeriv i η t = 0 :=
    fun i _ ht ↦ iteratedDeriv_eq_zero_of_eqOn_Ici hη0 ht i
  have hv_deriv_0 : ∀ (i : ℕ) {t : ℝ}, 2 * (b - a) / 3 < t → iteratedDeriv i v t = 0 :=
    fun i _ ht ↦ iteratedDeriv_eq_zero_of_eqOn_Ici (fun y hy ↦ by simp [v, hη0 y hy]) ht i
  have hmaps_opens : MapsTo (fun t : ℝ ↦ s * t + c)
      (⟨Ioo 0 (b - a), isOpen_Ioo⟩ : Opens ℝ) (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) := hmaps
  have hIoo : HasWeakLineDerivOn volume ⟨Ioo 0 (b - a), isOpen_Ioo⟩
      (iteratedDeriv k v) (hestenesSideDerivTop k s c η g D) 1 := by
    have hk_decomp : iteratedDeriv k v = (fun t ↦ η t * iteratedDeriv k gφ t) +
        fun t ↦ ∑ l ∈ Finset.range k, (k.choose (l + 1) : ℝ) *
          iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1)) gφ t := by
      ext t
      rw [show v = η * gφ from rfl,
        iteratedDeriv_mul ((hηCD.of_le (by simp)).contDiffAt) hgφCD.contDiffAt,
        Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
        Nat.sub_zero, Pi.add_apply]
      rw [add_comm]
    have h0 : HasWeakLineDerivOn volume ⟨Ioo 0 (b - a), isOpen_Ioo⟩
        (fun t ↦ η t * iteratedDeriv k gφ t)
        (fun t ↦ η t * (s ^ (k + 1) * D (s * t + c)) + deriv η t * iteratedDeriv k gφ t) 1 := by
      have hw_g :=
        hasWeakLineDerivOn_iteratedDeriv_contDiffRepresentative hab (Nat.succ_pos k) u
      have hw_gφ : HasWeakLineDerivOn volume ⟨Ioo 0 (b - a), isOpen_Ioo⟩
          (iteratedDeriv k gφ) (fun t ↦ s ^ (k + 1) * D (s * t + c)) 1 := by
        have hc := (hasWeakLineDerivOn_comp_affine hs c hmaps_opens hw_g).const_smul (s ^ k)
        refine (hc.congr_ae (Eventually.of_forall fun t ↦ ?_)).congr_ae_deriv
          (Eventually.of_forall fun t ↦ ?_)
        · simp only [Pi.smul_apply, smul_eq_mul, gφ]
          exact (iteratedDeriv_comp_affine le_rfl hgCD s c t).symm
        · simp only [Pi.smul_apply, smul_eq_mul, pow_succ']; ring
      refine ((hw_gφ.contDiff_smul hηCD).congr_ae (Eventually.of_forall fun t ↦ by
        simp)).congr_ae_deriv (Eventually.of_forall fun t ↦ ?_)
      have hfd : fderiv ℝ η t 1 = deriv η t := by
        rw [((hηCD.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]; simp
      simp only [smul_eq_mul, hfd]
    have hsummand : ∀ l ∈ Finset.range k,
        HasWeakLineDerivOn volume ⟨Ioo 0 (b - a), isOpen_Ioo⟩
          (fun t ↦ (k.choose (l + 1) : ℝ) *
            iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1)) gφ t)
          (fun t ↦ (k.choose (l + 1) : ℝ) *
            (iteratedDeriv (l + 2) η t * iteratedDeriv (k - (l + 1)) gφ t +
             iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1) + 1) gφ t)) 1 := by
      intro l hl
      have hlk : l < k := Finset.mem_range.mp hl
      have hcA := hηCD.continuous_iteratedDeriv (l + 1) (by simp)
      have hcB := hgφCD.continuous_iteratedDeriv (k - (l + 1))
        (by exact_mod_cast (by omega : k - (l + 1) ≤ k))
      have hcA' := hηCD.continuous_iteratedDeriv (l + 2) (by simp)
      have hcB' := hgφCD.continuous_iteratedDeriv (k - (l + 1) + 1)
        (by exact_mod_cast (by omega : k - (l + 1) + 1 ≤ k))
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (((continuous_const.mul hcA).mul hcB).continuousOn.locallyIntegrableOn measurableSet_Ioo)
        ((continuous_const.mul ((hcA'.mul hcB).add (hcA.mul hcB'))).continuousOn.locallyIntegrableOn
          measurableSet_Ioo) fun t _ ↦ ?_
      have hdA : HasDerivAt (iteratedDeriv (l + 1) η) (iteratedDeriv (l + 2) η t) t := by
        rw [iteratedDeriv_succ (n := l + 1)]
        exact ((hηCD.of_le (by simp)).differentiable_iteratedDeriv' (l + 1) t).hasDerivAt
      have hdB : HasDerivAt (iteratedDeriv (k - (l + 1)) gφ)
          (iteratedDeriv (k - (l + 1) + 1) gφ t) t := by
        rw [iteratedDeriv_succ]
        exact (hgφCD.differentiable_iteratedDeriv (k - (l + 1))
          (by exact_mod_cast (by omega : k - (l + 1) < k)) t).hasDerivAt
      have hd' : HasDerivAt (fun y ↦ (k.choose (l + 1) : ℝ) *
          iteratedDeriv (l + 1) η y * iteratedDeriv (k - (l + 1)) gφ y)
          ((k.choose (l + 1) : ℝ) *
            (iteratedDeriv (l + 2) η t * iteratedDeriv (k - (l + 1)) gφ t +
             iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1) + 1) gφ t)) t := by
        convert ((hdA.const_mul (k.choose (l + 1) : ℝ)).mul hdB) using 1; ring
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hd'.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    have hrem : HasWeakLineDerivOn volume ⟨Ioo 0 (b - a), isOpen_Ioo⟩
        (fun t ↦ ∑ l ∈ Finset.range k, (k.choose (l + 1) : ℝ) *
          iteratedDeriv (l + 1) η t * iteratedDeriv (k - (l + 1)) gφ t)
        (hestenesSideDerivSum k s c η g) 1 :=
      (HasWeakLineDerivOn.sum (Finset.range k) hsummand).congr_ae_deriv
        (Eventually.of_forall fun t ↦ by simp only [hestenesSideDerivSum, gφ])
    rw [hk_decomp]
    exact (h0.add hrem).congr_ae_deriv
      (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, hestenesSideDerivTop, gφ])
  refine hasWeakLineDerivOn_Ioo_to_Ioi_of_vanish hab hIoo (fun t ht ↦ hv_deriv_0 k ht)
    fun t ht ↦ ?_
  have hηt : η t = 0 := hη0 t ht.le
  have hηd1 : deriv η t = 0 := by simpa only [iteratedDeriv_one] using hη_deriv_0 1 ht
  simp only [hestenesSideDerivTop, hestenesSideDerivSum, hηt, zero_mul, hηd1, zero_add]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [hη_deriv_0 (l + 2) ht, hη_deriv_0 (l + 1) ht]; ring

private theorem hasWeakLineDerivOn_reflect_side {k : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (f : Fin (k + 2) → ℝ → ℝ)
    (hfMem : ∀ j : Fin (k + 2), MemLp (f j) r (volume.restrict (Ioi 0)))
    (hfWeak : ∀ j : Fin (k + 1),
      HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ (f j.castSucc) (f j.succ) 1)
    (hfCont : ∀ j : Fin (k + 1), Continuous (f j.castSucc)) :
    let F : Fin (k + 2) → ℝ → ℝ := fun j t ↦
      if 0 ≤ t then f j t else ∑ l : Fin (k + 2),
        hestenesWeights (k + 1) l * (-((l.1 : ℝ) + 1)⁻¹) ^ j.1 *
          f j (-((l.1 : ℝ) + 1)⁻¹ * t)
    (∀ j : Fin (k + 2), MemLp (F j) r volume ∧
      eLpNorm (F j) r volume ≤
        ENNReal.ofReal (1 + ∑ l : Fin (k + 2),
            |hestenesWeights (k + 1) l| * ((l.1 : ℝ) + 1)) *
          eLpNorm (f j) r (volume.restrict (Ioi 0))) ∧
    (∀ j : Fin (k + 1), HasWeakLineDerivOn volume ⊤ (F j.castSucc) (F j.succ) 1) := by
  intro F
  let C_refl : ℝ := 1 + ∑ l : Fin (k + 2), |hestenesWeights (k + 1) l| * ((l.1 : ℝ) + 1)
  have hF_mem : ∀ j : Fin (k + 2), MemLp (F j) r volume ∧
      eLpNorm (F j) r volume ≤
        ENNReal.ofReal C_refl * eLpNorm (f j) r (volume.restrict (Ioi 0)) := by
    intro j
    let w : Fin (k + 2) → ℝ := fun l ↦
      hestenesWeights (k + 1) l * (-((l.1 : ℝ) + 1)⁻¹) ^ j.1
    have hw_bound : 1 + ∑ l : Fin (k + 2), |w l| * ((l.1 : ℝ) + 1) ≤ C_refl := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦ ?_)
      have hpow : |(-((l.1 : ℝ) + 1)⁻¹) ^ j.1| ≤ 1 := by
        rw [abs_pow, abs_neg, abs_inv, abs_of_pos (by positivity)]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by
          linarith [show (0 : ℝ) ≤ l.1 from Nat.cast_nonneg _]))
      rw [show w l = _ from rfl, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hpow)
        (by positivity)
    have hbd : eLpNorm (F j) r volume ≤
        ENNReal.ofReal C_refl * eLpNorm (f j) r (volume.restrict (Ioi 0)) :=
      (eLpNorm_reflectSum_le (k + 1) w (f j) (Fact.out : 1 ≤ r)).trans (by gcongr)
    exact ⟨hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfMem j).eLpNorm_lt_top), hbd⟩
  have hF_top : ∀ i : Fin (k + 2), MemLp (F i) r (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    fun i ↦ by rw [Opens.coe_top, Measure.restrict_univ]; exact (hF_mem i).1
  refine ⟨hF_mem, fun j ↦ ?_⟩
  have hloc1 : LocallyIntegrableOn (F j.castSucc) (⊤ : Opens ℝ) volume :=
    (MeasureTheory.Lp.locallyIntegrableOn ((hF_top j.castSucc).toLp _) Fact.out).congr
      (hF_top j.castSucc).coeFn_toLp
  have hloc2 : LocallyIntegrableOn (F j.succ) (⊤ : Opens ℝ) volume :=
    (MeasureTheory.Lp.locallyIntegrableOn ((hF_top j.succ).toLp _) Fact.out).congr
      (hF_top j.succ).coeFn_toLp
  have hpos_weak : HasWeakLineDerivOn volume ((⊤ : Opens ℝ) ⊓ ⟨Ioi 0, isOpen_Ioi⟩)
      (F j.castSucc) (F j.succ) 1 := by
    rw [show ((⊤ : Opens ℝ) ⊓ ⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ) = ⟨Ioi 0, isOpen_Ioi⟩ from
      SetLike.coe_injective (by simp)]
    refine ((hfWeak j).congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht ↦ (ite_eq_left ht.le).symm))).congr_ae_deriv
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t ht ↦ (ite_eq_left ht.le).symm))
  have hneg_weak : HasWeakLineDerivOn volume ((⊤ : Opens ℝ) ⊓ ⟨Iio 0, isOpen_Iio⟩)
      (F j.castSucc) (F j.succ) 1 := by
    rw [show ((⊤ : Opens ℝ) ⊓ ⟨Iio 0, isOpen_Iio⟩ : Opens ℝ) = ⟨Iio 0, isOpen_Iio⟩ from
      SetLike.coe_injective (by simp)]
    have hsum : HasWeakLineDerivOn volume ⟨Iio 0, isOpen_Iio⟩
        (fun t ↦ ∑ l : Fin (k + 2),
          (hestenesWeights (k + 1) l * (-((l.1 : ℝ) + 1)⁻¹) ^ j.1) *
            f j.castSucc (-((l.1 : ℝ) + 1)⁻¹ * t))
        (fun t ↦ ∑ l : Fin (k + 2),
          (hestenesWeights (k + 1) l * (-((l.1 : ℝ) + 1)⁻¹) ^ j.succ.1) *
            f j.succ (-((l.1 : ℝ) + 1)⁻¹ * t)) 1 := by
      refine HasWeakLineDerivOn.sum Finset.univ fun l _ ↦ ?_
      have hs : -((l.1 : ℝ) + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
      have hmaps : MapsTo (fun t : ℝ ↦ -((l.1 : ℝ) + 1)⁻¹ * t + 0)
          (⟨Iio 0, isOpen_Iio⟩ : Opens ℝ) (⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ) := fun t ht ↦ by
        simpa only [Opens.coe_mk, add_zero, mem_Ioi] using
          mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr (by positivity))) ht
      have hsm := (hasWeakLineDerivOn_comp_affine hs 0 hmaps (hfWeak j)).const_smul
        (hestenesWeights (k + 1) l * (-((l.1 : ℝ) + 1)⁻¹) ^ j.1)
      refine (hsm.congr_ae (Eventually.of_forall fun t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, add_zero])).congr_ae_deriv
        (Eventually.of_forall fun t ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, add_zero, Fin.val_succ, pow_succ]; ring)
    refine (hsum.congr_ae ((ae_restrict_iff' measurableSet_Iio).mpr
      (Eventually.of_forall fun t ht ↦ ?_))).congr_ae_deriv
      ((ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall fun t ht ↦ ?_))
    · dsimp only [F]; rw [ite_eq_right (not_le.mpr ht)]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [Fin.val_castSucc]
    · dsimp only [F]; rw [ite_eq_right (not_le.mpr ht)]
  have hcontAt0 : ContinuousAt (F j.castSucc) 0 := by
    let gL : ℝ → ℝ := fun t ↦ ∑ l : Fin (k + 2),
      hestenesWeights (k + 1) l * (-((l.1 : ℝ) + 1)⁻¹) ^ j.castSucc.1 *
        f j.castSucc (-((l.1 : ℝ) + 1)⁻¹ * t)
    have hgL_cont : Continuous gL := continuous_finsetSum Finset.univ fun l _ ↦
      continuous_const.mul ((hfCont j).comp (continuous_const.mul continuous_id))
    have hg0 : gL 0 = f j.castSucc 0 := by
      simp only [gL, mul_zero, ← Finset.sum_mul]
      rw [hestenesWeights_spec_nat (k + 1) (Nat.le_of_lt_succ j.castSucc.isLt), one_mul]
    have hcontF : Continuous (F j.castSucc) := by
      refine continuous_if (fun t ht ↦ ?_) (hfCont j).continuousOn hgL_cont.continuousOn
      have ht0 : t = 0 := by
        change t ∈ frontier (Ici (0 : ℝ)) at ht
        rwa [frontier_Ici (a := (0 : ℝ)), mem_singleton_iff] at ht
      subst ht0; exact hg0.symm
    exact hcontF.continuousAt
  exact hasWeakLineDerivOn_split_at (mem_univ (0 : ℝ)) hloc1 hloc2 hneg_weak hpos_weak hcontAt0

private theorem eLpNorm_hestenesSideDeriv_le {a b : ℝ} (hab : a < b) (k : ℕ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {s c M : ℝ} (hMpos : 0 < M) (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    {η : ℝ → ℝ} (hηCD : ContDiff ℝ ∞ η) (hη0 : ∀ t, 2 * (b - a) / 3 ≤ t → η t = 0)
    (hM : ∀ i : Fin (k + 2), ∀ t ∈ Icc 0 (b - a), |iteratedDeriv i.1 η t| ≤ M)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (k + 1)) {j : ℕ} (hj : j ≤ k) :
    let g := contDiffRepresentative hab (Nat.succ_pos k) u
    eLpNorm (iteratedDeriv j (fun t ↦ η t * g (s * t + c))) r (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (M * (2 ^ (k + 1) + 2 * 2 ^ k) * sumNorm (k + 1) u) := by
  intro g
  have hgCD := contDiff_contDiffRepresentative hab (Nat.succ_pos k) u
  let gφ : ℝ → ℝ := fun t ↦ g (s * t + c)
  have hgφCD : ContDiff ℝ k gφ := hgCD.comp (by fun_prop)
  have hfj : iteratedDeriv j (fun t ↦ η t * gφ t) = ∑ i ∈ Finset.range (j + 1),
      fun t ↦ ((j.choose i : ℝ) * iteratedDeriv i η t) * iteratedDeriv (j - i) gφ t := by
    ext t
    rw [show (fun t ↦ η t * gφ t) = η * gφ from rfl,
      iteratedDeriv_mul ((hηCD.of_le (by simp)).contDiffAt)
        ((hgφCD.of_le (by exact_mod_cast hj)).contDiffAt), Finset.sum_apply]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      eLpNorm (fun t ↦ ((j.choose i : ℝ) * iteratedDeriv i η t) * iteratedDeriv (j - i) gφ t) r
          (volume.restrict (Ioi 0)) ≤
        ENNReal.ofReal ((j.choose i : ℝ) * M) * ENNReal.ofReal (sumNorm (k + 1) u) :=
    fun i hi ↦ eLpNorm_eta_deriv_mul_gφ_deriv_le hab k (Nat.cast_nonneg (j.choose i)) hs hsabs
      hmaps hηCD hη0 hM u (i := i) (j := j - i) ((Finset.mem_range.mp hi).trans_le (by omega))
      (by omega)
  rw [hfj]
  refine (eLpNorm_sum_le Fact.out).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
    fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) hMpos.le,
    ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sumNorm_nonneg (k + 1) u))
  have hpow : ((2 ^ j : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ k + 1)
  nlinarith [hMpos.le, show (0 : ℝ) ≤ 2 ^ k from by positivity]

private theorem exists_wkp_reflect_side {a b : ℝ} (hab : a < b) (k : ℕ) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {s c : ℝ} (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    {η : ℝ → ℝ} (hηCD : ContDiff ℝ ∞ η) (hη0 : ∀ t, 2 * (b - a) / 3 ≤ t → η t = 0) :
    ∃ C_side > 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (k + 1),
      let g := contDiffRepresentative hab (Nat.succ_pos k) u
      ∃ w0 : Wkp volume ⊤ r (k + 1),
        (Wkp.value (k + 1) w0 : ℝ → ℝ) =ᵐ[volume]
          hestenesReflect (k + 1)
            ((Ico (0 : ℝ) (b - a)).indicator (fun t ↦ η t * g (s * t + c))) ∧
        sumNorm (k + 1) w0 ≤ C_side * sumNorm (k + 1) u := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_iteratedDeriv_Icc (a := a) (b := b) k hηCD
  let C_refl : ℝ := 1 + ∑ l : Fin (k + 2), |hestenesWeights (k + 1) l| * ((l.1 : ℝ) + 1)
  have hC_refl_pos : 0 < C_refl := by
    have hs0 : 0 ≤ ∑ l : Fin (k + 2), |hestenesWeights (k + 1) l| * ((l.1 : ℝ) + 1) :=
      Finset.sum_nonneg fun l _ ↦ by positivity
    linarith
  let C_half : ℝ := M * (2 ^ (k + 1) + 2 * 2 ^ k)
  let C_side : ℝ := (k + 2 : ℝ) * C_refl * C_half
  have hC_half_pos : 0 < C_half := by positivity
  refine ⟨C_side, by positivity, fun u ↦ ?_⟩
  let g := contDiffRepresentative hab (Nat.succ_pos k) u
  have hgCD := contDiff_contDiffRepresentative hab (Nat.succ_pos k) u
  let v : ℝ → ℝ := fun t ↦ η t * g (s * t + c)
  have hvCD : ContDiff ℝ k v := (hηCD.of_le (by simp)).mul (hgCD.comp (by fun_prop))
  let D : ℝ → ℝ := partialIter (k + 1) (k + 1) le_rfl u
  let f : Fin (k + 2) → ℝ → ℝ := fun j ↦
    if _h : j.1 ≤ k then iteratedDeriv j.1 v else hestenesSideDerivTop k s c η g D
  have hf_val_le : ∀ (j : Fin (k + 2)), j.1 ≤ k → f j = iteratedDeriv j.1 v := fun j hj ↦
    dite_eq_left hj
  have hf_top_eq : f ⟨k + 1, Nat.lt_succ_self _⟩ = hestenesSideDerivTop k s c η g D :=
    dite_eq_right (by simp)
  have hle_sum : ∀ j : Fin (k + 2),
      eLpNorm (f j) r (volume.restrict (Ioi 0)) ≤
        ENNReal.ofReal (C_half * sumNorm (k + 1) u) := fun j ↦ by
    by_cases hj : j.1 ≤ k
    · rw [hf_val_le j hj]
      exact eLpNorm_hestenesSideDeriv_le hab k hMpos hs hsabs hmaps hηCD hη0 hM u hj
    · have hj_eq : j = ⟨k + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; have := j.2; omega)
      rw [hj_eq, hf_top_eq]
      exact eLpNorm_hestenesSideDerivTop_le hab k hMpos hs hsabs hmaps hηCD hη0 hM u
  have hfMem : ∀ j : Fin (k + 2), MemLp (f j) r (volume.restrict (Ioi 0)) := fun j ↦
    (hle_sum j).trans_lt ENNReal.ofReal_lt_top
  have hfWeak : ∀ j : Fin (k + 1),
      HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ (f j.castSucc) (f j.succ) 1 := fun j ↦ by
    by_cases hj : j.1 < k
    · rw [hf_val_le j.castSucc (by simp; omega), hf_val_le j.succ (by simp; omega),
        Fin.val_castSucc, Fin.val_succ, iteratedDeriv_succ]
      exact hasWeakLineDerivOn_of_contDiff_Ioi (contDiff_one_iff_deriv.mpr
        ⟨hvCD.differentiable_iteratedDeriv j.1 (by exact_mod_cast (by omega : j.1 < k)), by
          rw [← iteratedDeriv_succ]
          exact hvCD.continuous_iteratedDeriv (j.1 + 1)
            (by exact_mod_cast (by omega : j.1 + 1 ≤ k))⟩)
    · have hj_eq : j.1 = k := by omega
      rw [show j.castSucc = ⟨k, by omega⟩ from Fin.ext (by simp [hj_eq]),
        show j.succ = ⟨k + 1, Nat.lt_succ_self _⟩ from Fin.ext (by simp [hj_eq]),
        hf_val_le ⟨k, by omega⟩ le_rfl, hf_top_eq]
      exact hasWeakLineDerivOn_hestenesSideDerivTop hab k hs hmaps hηCD hη0 u
  have hfCont : ∀ j : Fin (k + 1), Continuous (f j.castSucc) := fun j ↦ by
    have hj : j.castSucc.1 ≤ k := Nat.lt_succ_iff.mp j.2
    rw [hf_val_le j.castSucc hj]
    exact hvCD.continuous_iteratedDeriv j.castSucc.1 (by exact_mod_cast hj)
  obtain ⟨hF_mem, hF_weak⟩ := hasWeakLineDerivOn_reflect_side f hfMem hfWeak hfCont
  let F : Fin (k + 2) → ℝ → ℝ := fun j t ↦
    if 0 ≤ t then f j t else ∑ l : Fin (k + 2),
      hestenesWeights (k + 1) l * (-((l.1 : ℝ) + 1)⁻¹) ^ j.1 * f j (-((l.1 : ℝ) + 1)⁻¹ * t)
  have hF_top_mem : ∀ j : Fin (k + 2), MemLp (F j) r (volume.restrict (⊤ : Opens ℝ)) := fun j ↦ by
    rw [Opens.coe_top, Measure.restrict_univ]; exact (hF_mem j).1
  obtain ⟨w0, hw0, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin (mu := volume) (Omega := ⊤)
    (p := r) (k + 1) F hF_top_mem hF_weak
  refine ⟨w0, ?_, ?_⟩
  · have h0 : (Wkp.value (k + 1) w0 : ℝ → ℝ) =ᵐ[volume] F 0 := by
      have hw := ae_eq_of_restrict_top (hw0 0)
      rwa [partialIter_congr (Fin.val_zero (n := k + 2))
        (Nat.lt_succ_iff.mp (0 : Fin (k + 2)).2) (Nat.zero_le _) w0, partialIter_zero] at hw
    refine h0.trans (EventuallyEq.of_eq (funext fun t ↦ ?_))
    have hF0 : F 0 t = hestenesReflect (k + 1) v t := by
      by_cases ht : 0 ≤ t <;> simp [F, ht, not_le.mp, hf_val_le 0 (Nat.zero_le k)]
    have hv_ind : ∀ y, 0 ≤ y →
        v y = (Ico (0 : ℝ) (b - a)).indicator (fun z ↦ η z * g (s * z + c)) y := fun y hy ↦ by
      by_cases hyb : y < b - a
      · rw [Set.indicator_of_mem (show y ∈ Ico (0 : ℝ) (b - a) from ⟨hy, hyb⟩)]
      · rw [Set.indicator_of_notMem (fun (hc : y ∈ Ico (0 : ℝ) (b - a)) ↦ hyb hc.2),
          show v y = η y * g (s * y + c) from rfl, hη0 y (by linarith [not_lt.mp hyb]), zero_mul]
    rw [hF0]
    by_cases ht : 0 ≤ t
    · rw [hestenesReflect_of_nonneg ht, hestenesReflect_of_nonneg ht, hv_ind t ht]
    · rw [hestenesReflect_of_neg (not_le.mp ht), hestenesReflect_of_neg (not_le.mp ht)]
      exact Finset.sum_congr rfl fun l _ ↦ congrArg _ (hv_ind _ (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (inv_nonneg.mpr (by positivity))) (le_of_not_ge ht)))
  · have hterm : ∀ j : Fin (k + 2),
        ‖partialIter (k + 1) j.1 (Nat.lt_succ_iff.mp j.2) w0‖ ≤
          C_refl * C_half * sumNorm (k + 1) u := fun j ↦ by
      rw [Lp.norm_def, eLpNorm_congr_ae (hw0 j), Opens.coe_top, Measure.restrict_univ]
      have hbd : eLpNorm (F j) r volume ≤
          ENNReal.ofReal C_refl * ENNReal.ofReal (C_half * sumNorm (k + 1) u) :=
        ((hF_mem j).2).trans (by have := hle_sum j; gcongr)
      rw [← ENNReal.ofReal_mul hC_refl_pos.le] at hbd
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg hC_refl_pos.le hC_half_pos.le) (sumNorm_nonneg (k + 1) u))
        (by simpa only [mul_assoc] using hbd)
    rw [sumNorm_def]
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; dsimp only [C_side]; ring


private theorem exists_wkp_shift_unit_affine {k : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {s c : ℝ} (hs : s ≠ 0) (hsabs : |s| = 1) (w0 : Wkp volume ⊤ r (k + 1)) {v : ℝ → ℝ}
    (hv : (Wkp.value (k + 1) w0 : ℝ → ℝ) =ᵐ[volume] v) :
    ∃ w : Wkp volume ⊤ r (k + 1),
      (Wkp.value (k + 1) w : ℝ → ℝ) =ᵐ[volume] (fun x ↦ v (s * x + c)) ∧
      sumNorm (k + 1) w ≤ sumNorm (k + 1) w0 := by
  obtain ⟨w, hw⟩ := exists_comp_affine_of_wkp (k + 1) hs c (mapsTo_univ _ _) w0
  refine ⟨w, ?_, ?_⟩
  · have h0 := ae_eq_of_restrict_top (hw 0 (Nat.zero_le _))
    rw [partialIter_zero, partialIter_zero] at h0
    filter_upwards [h0, (quasiMeasurePreserving_affine_volume hs c).ae hv] with x hx1 hx2
    rw [hx1, pow_zero, one_mul, hx2]
  · have h := sumNorm_le_of_comp_affine hs c (mapsTo_univ _ _) hw
    simpa only [abs_inv, hsabs, inv_one, Real.one_rpow, max_self, one_pow, one_mul] using h

/-- **Sobolev boundedness of `hestenesExtend` (Part (iii)).** For `a < b`, `m : ℕ`, and
`1 ≤ r ≤ ∞`, there exists `C₂ > 0` depending on `(a, b, m, r)` such that every
`u ∈ W^{m, r}(a, b)` extends to `w ∈ W^{m, r}(ℝ)` with
`value m w =ᵐ hestenesExtend a b m (value m u)`, `‖w‖ ≤ C₂ * ‖u‖`, and
`sumNorm m w ≤ C₂ * sumNorm m u`. -/
theorem exists_wkp_hestenesExtend {a b : ℝ} (hab : a < b) (m : ℕ) {r : ℝ≥0∞} [Fact (1 ≤ r)] :
    ∃ C₂ > 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m,
      ∃ w : Wkp volume ⊤ r m,
        (Wkp.value m w : ℝ → ℝ) =ᵐ[volume] hestenesExtend a b m (Wkp.value m u) ∧
        ‖w‖ ≤ C₂ * ‖u‖ ∧
        sumNorm m w ≤ C₂ * sumNorm m u := by
  cases m with
  | zero =>
      obtain ⟨C₁, hC₁, hLp⟩ := eLpNorm_hestenesExtend_le 0
      refine ⟨C₁, hC₁, fun u ↦ ?_⟩
      have hu : MemLp (Wkp.value 0 u : ℝ → ℝ) r (volume.restrict (Ioo a b)) := by
        rw [Wkp.value_zero]; exact Lp.memLp u
      obtain ⟨hmem, hbound⟩ := hLp hab Fact.out hu
      have hmem' : MemLp (hestenesExtend a b 0 (Wkp.value 0 u)) r
          (volume.restrict (⊤ : Opens ℝ)) := by
        rwa [Opens.coe_top, Measure.restrict_univ]
      let w : Wkp volume ⊤ r 0 := hmem'.toLp (hestenesExtend a b 0 (Wkp.value 0 u))
      have hw_ae_top : (Wkp.value 0 w : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          hestenesExtend a b 0 (Wkp.value 0 u) := by
        rw [Wkp.value_zero]; exact hmem'.coeFn_toLp
      have hw_ae : (Wkp.value 0 w : ℝ → ℝ) =ᵐ[volume] hestenesExtend a b 0 (Wkp.value 0 u) :=
        ae_eq_of_restrict_top hw_ae_top
      have hwnorm : ‖w‖ ≤ C₁ * ‖u‖ := by
        have hw_ae_top' : (w : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
            hestenesExtend a b 0 (Wkp.value 0 u) := by
          simpa only [Wkp.value_zero w] using hw_ae_top
        rw [Lp.norm_def, eLpNorm_congr_ae hw_ae_top', Opens.coe_top, Measure.restrict_univ]
        have hbd : eLpNorm (hestenesExtend a b 0 (Wkp.value 0 u)) r volume ≤
            ENNReal.ofReal (C₁ * ‖u‖) := by
          rw [ENNReal.ofReal_mul hC₁.le]
          refine hbound.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
          change eLpNorm
              ((Wkp.value 0 u :
                Lp ℝ r (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ))) : ℝ → ℝ)
              r (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) ≤ ENNReal.ofReal ‖u‖
          rw [← MeasureTheory.Lp.eNorm_def, Wkp.value_zero, eNorm_eq_nnNorm,
            ← ENNReal.ofReal_coe_nnreal,
            coe_nnNorm]
        exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₁.le (norm_nonneg _)) hbd
      exact ⟨w, hw_ae, hwnorm, by simpa only [sumNorm_zero_order] using hwnorm⟩
  | succ k =>
      let ηL : ℝ → ℝ := fun t ↦ hestenesCutoff a b (a + t)
      let ηR : ℝ → ℝ := fun t ↦ 1 - hestenesCutoff a b (b - t)
      have hηL_CD : ContDiff ℝ ∞ ηL :=
        (contDiff_hestenesCutoff a b).comp (contDiff_const.add contDiff_id)
      have hηR_CD : ContDiff ℝ ∞ ηR :=
        contDiff_const.sub ((contDiff_hestenesCutoff a b).comp (contDiff_const.sub contDiff_id))
      have hηL_0 : ∀ t, 2 * (b - a) / 3 ≤ t → ηL t = 0 := fun t ht ↦
        hestenesCutoff_eq_zero_of_ge hab (by linarith)
      have hηR_0 : ∀ t, 2 * (b - a) / 3 ≤ t → ηR t = 0 := fun t ht ↦ by
        simp only [ηR, hestenesCutoff_eq_one_of_le hab (by linarith : b - t ≤ (2 * a + b) / 3),
          sub_self]
      obtain ⟨C_L, hCL_pos, hsideL⟩ := exists_wkp_reflect_side hab k (r := r)
        one_ne_zero abs_one (mapsTo_Ioo_left a b) hηL_CD hηL_0
      obtain ⟨C_R, hCR_pos, hsideR⟩ := exists_wkp_reflect_side hab k (r := r)
        (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) (mapsTo_Ioo_right a b) hηR_CD hηR_0
      let C_sum : ℝ := C_L + C_R
      let C₂ : ℝ := C_sum * ((k + 1 : ℝ) + 1)
      have hC_sum_pos : 0 < C_sum := add_pos hCL_pos hCR_pos
      refine ⟨C₂, by positivity, fun u ↦ ?_⟩
      let g : ℝ → ℝ := contDiffRepresentative hab (Nat.succ_pos k) u
      obtain ⟨wL0, hwL0_val, hwL0_sum⟩ := hsideL u
      obtain ⟨wR0, hwR0_val, hwR0_sum⟩ := hsideR u
      obtain ⟨wL, hwL_ae, hwL_sum⟩ :=
        exists_wkp_shift_unit_affine one_ne_zero abs_one (c := -a) wL0 hwL0_val
      obtain ⟨wR, hwR_ae, hwR_sum⟩ :=
        exists_wkp_shift_unit_affine (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) (c := b)
          wR0 hwR0_val
      let w : Wkp volume ⊤ r (k + 1) := wL + wR
      have hg_ae : g =ᵐ[volume.restrict (Ioo a b)] (Wkp.value (k + 1) u : ℝ → ℝ) := by
        have h0 := iteratedDeriv_contDiffRepresentative_ae hab (Nat.succ_pos k) u 0 (Nat.succ_pos k)
        rwa [iteratedDeriv_zero, partialIter_zero] at h0
      have hL_eq : (Ico (0 : ℝ) (b - a)).indicator (fun s ↦ ηL s * g (1 * s + a)) =
          hestenesLeft a b g := by
        rw [show (fun s ↦ ηL s * g (1 * s + a)) = fun s ↦ hestenesCutoff a b (a + s) * g (a + s)
          from funext fun s ↦ by dsimp only [ηL]; rw [one_mul, add_comm s a]]
        exact funext fun s ↦ (hestenesLeft_def a b g s).symm
      have hR_eq : (Ico (0 : ℝ) (b - a)).indicator (fun s ↦ ηR s * g (-1 * s + b)) =
          hestenesRight a b g := by
        rw [show (fun s ↦ ηR s * g (-1 * s + b)) =
            fun s ↦ (1 - hestenesCutoff a b (b - s)) * g (b - s) from
          funext fun s ↦ by dsimp only [ηR]; rw [neg_one_mul, neg_add_eq_sub]]
        exact funext fun s ↦ (hestenesRight_def a b g s).symm
      have hw_ae : (Wkp.value (k + 1) w : ℝ → ℝ) =ᵐ[volume]
          hestenesExtend a b (k + 1) (Wkp.value (k + 1) u) := by
        have hcoe :=
          ae_eq_of_restrict_top (Lp.coeFn_add (Wkp.value (k + 1) wL) (Wkp.value (k + 1) wR))
        have hsum_ae : (Wkp.value (k + 1) w : ℝ → ℝ) =ᵐ[volume] hestenesExtend a b (k + 1) g := by
          filter_upwards [hcoe, hwL_ae, hwR_ae] with x hadd hxL hxR
          dsimp only [w]
          rw [Wkp.value_add, hadd, Pi.add_apply, hxL, hxR, hestenesExtend_def, hL_eq, hR_eq,
            show 1 * x + -a = x - a from by ring, show -1 * x + b = b - x from by ring]
        exact hsum_ae.trans (hestenesExtend_congr_ae hab (k + 1) hg_ae)
      have hw_sum : sumNorm (k + 1) w ≤ C_sum * sumNorm (k + 1) u :=
        ((sumNorm_add_le (k + 1) wL wR).trans (add_le_add hwL_sum hwR_sum)).trans
          ((add_le_add hwL0_sum hwR0_sum).trans_eq (by dsimp only [C_sum]; ring))
      have hw_sum2 : sumNorm (k + 1) w ≤ C₂ * sumNorm (k + 1) u :=
        hw_sum.trans (mul_le_mul_of_nonneg_right
          (by dsimp only [C₂]; nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
          (sumNorm_nonneg (k + 1) u))
      have hw_norm : ‖w‖ ≤ C₂ * ‖u‖ :=
        (norm_le_sumNorm (k + 1) w).trans (hw_sum.trans ((mul_le_mul_of_nonneg_left
          (sumNorm_le_mul_norm (k + 1) u) hC_sum_pos.le).trans_eq (by
            dsimp only [C₂]; push_cast; ring)))
      exact ⟨w, hw_ae, hw_norm, hw_sum2⟩

end WkpBoundedness

/-! ### Section 5: Active positive and negative witnesses -/

section Witnesses

private theorem ne_zero_of_value_ae_eq_Ioo {k : ℕ} (w : Wkp volume ⊤ 2 k) {f : ℝ → ℝ}
    (hw : (Wkp.value k w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f)
    (hf : ∃ x ∈ Ioo (0 : ℝ) 1, 0 < f x) (hfCont : ContinuousOn f (Ioo (0 : ℝ) 1)) :
    w ≠ 0 := by
  intro hzero
  have h0 : (Wkp.value k w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ) := by
    rw [hzero, ← Wkp.valueL_apply, map_zero]
    exact ae_restrict_of_ae (ae_eq_of_restrict_top (Lp.coeFn_zero ℝ 2 _))
  have heq : EqOn f (0 : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq (hw.symm.trans h0) isOpen_Ioo hfCont continuousOn_const
  obtain ⟨x, hxI, hpos⟩ := hf
  rw [heq hxI, Pi.zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- **Positive Hestenes `W^{2,2}` witness:** extending `x ↦ x ^ 2` from `(0, 1)` to `ℝ` yields
a nontrivial `w ∈ W^{2,2}(ℝ)` agreeing almost everywhere with `hestenesExtend 0 1 2 (x ^ 2)` on
`ℝ` and with `x ^ 2` on `(0, 1)`. -/
theorem hestenesExtend_sq_witness :
    ∃ w : Wkp volume ⊤ 2 2,
      w ≠ 0 ∧
      (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume] hestenesExtend 0 1 2 (fun x : ℝ ↦ x ^ 2) ∧
      (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x : ℝ ↦ x ^ 2) := by
  obtain ⟨u, -, hu0, -, -, -⟩ := exists_wkp_sq_Ioo_two
  obtain ⟨C₂, -, hExt⟩ := exists_wkp_hestenesExtend (by norm_num : (0 : ℝ) < 1) 2 (r := 2)
  obtain ⟨w, hw_ae, -, -⟩ := hExt u
  have hu0' : (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x : ℝ ↦ x ^ 2) := by
    simpa only [partialIter_zero] using hu0
  have hw_eq : (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume] hestenesExtend 0 1 2 (fun x : ℝ ↦ x ^ 2) :=
    hw_ae.trans (hestenesExtend_congr_ae (by norm_num : (0 : ℝ) < 1) 2 hu0')
  have hw_Ioo :
      (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x : ℝ ↦ x ^ 2) := by
    filter_upwards [ae_restrict_of_ae hw_eq, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hestenesExtend_of_mem_Ioo (by norm_num : (0 : ℝ) < 1) 2 _ hxI]
  exact ⟨w, ne_zero_of_value_ae_eq_Ioo w hw_Ioo ⟨1 / 2, by norm_num, by norm_num⟩
    (continuous_id.pow 2).continuousOn, hw_eq, hw_Ioo⟩

/-- **Negative zero-extension witness:** the naive zero-extension `1_{(0, 1)}` of `x ↦ 1` lies in
`L²(ℝ)` yet admits no element `w ∈ W^{1,2}(ℝ)` with `value 1 w =ᵐ 1_{(0, 1)}`. -/
theorem not_exists_wkp_indicator_one_top :
    MemLp ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 2 volume ∧
    ¬ ∃ w : Wkp volume ⊤ 2 1,
      (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  refine ⟨(memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (memLp_const 1),
    ?_⟩
  rintro ⟨w, hw⟩
  let I : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
  let wI : Wkp volume I 2 1 := Wkp.restrictL (le_top : I ≤ ⊤) 1 w
  obtain ⟨g, hgCD, hgIter, -, -⟩ := exists_contDiff_representative_of_wkp_interval
    (by norm_num : (-1 : ℝ) < 1) le_rfl wI
  have hg0 : g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (Wkp.value 1 wI : ℝ → ℝ) := by
    have h := hgIter 0 one_pos
    rwa [iteratedDeriv_zero, partialIter_zero] at h
  have hgae : g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) :=
    hg0.trans ((Wkp.value_restrictL_ae (le_top : I ≤ ⊤) 1 w).trans (ae_restrict_of_ae hw))
  have hEqL : EqOn g (fun _ ↦ (0 : ℝ)) (Ioo (-1 : ℝ) 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      hgCD.continuous.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)) hgae,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, Set.indicator_of_notMem (fun h ↦ by linarith [hxI.2, h.1])]
  have hEqR : EqOn g (fun _ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      hgCD.continuous.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) hgae,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, Set.indicator_of_mem hxI]
  have hgc : ContinuousAt g 0 := hgCD.continuous.continuousAt
  have hL : Tendsto g (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with x hx; exact (hEqL hx).symm
  have hR : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx; exact (hEqR hx).symm
  have h0 := tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds) hL
  have h1 := tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds) hR
  linarith

/-- **Sharpness witness comparing naive zero-extension with `hestenesExtend`:**
`1_{(0, 1)}` lies in `L²(ℝ)` yet fails `W^{1,2}(ℝ)`, whereas `hestenesExtend 0 1 1 (fun _ ↦ 1)`
produces a nontrivial `w ∈ W^{1,2}(ℝ)` agreeing with `1` almost everywhere on `(0, 1)`. -/
theorem hestenesExtend_one_vs_indicator_witness :
    (¬ ∃ w : Wkp volume ⊤ 2 1,
      (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) ∧
    ∃ w : Wkp volume ⊤ 2 1,
      w ≠ 0 ∧
      (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] hestenesExtend 0 1 1 (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨not_exists_wkp_indicator_one_top.2, ?_⟩
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  let f : Fin 2 → ℝ → ℝ := ![fun _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)]
  have hf : ∀ j : Fin 2, MemLp (f j) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := fun j ↦ by
    fin_cases j <;> exact memLp_const _
  have hd : ∀ j : Fin 1,
      HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (f j.castSucc) (f j.succ) 1 := by
    intro j; fin_cases j; exact hasWeakLineDerivOn_const (1 : ℝ)
  obtain ⟨u, hu, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin 1 f hf hd
  have hu0 : (Wkp.value 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h0 := hu 0
    rw [partialIter_congr (Fin.val_zero (n := 2)) (Nat.lt_succ_iff.mp (0 : Fin 2).2)
      (Nat.zero_le 1) u, partialIter_zero] at h0
    simpa only [Opens.coe_mk, f, Matrix.cons_val_zero] using h0
  obtain ⟨C₂, -, hExt⟩ := exists_wkp_hestenesExtend (by norm_num : (0 : ℝ) < 1) 1 (r := 2)
  obtain ⟨w, hw_ae, -, -⟩ := hExt u
  have hw_eq : (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] hestenesExtend 0 1 1 (fun _ : ℝ ↦ (1 : ℝ)) :=
    hw_ae.trans (hestenesExtend_congr_ae (by norm_num : (0 : ℝ) < 1) 1 hu0)
  have hw_Ioo :
      (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hw_eq, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hestenesExtend_of_mem_Ioo (by norm_num : (0 : ℝ) < 1) 1 _ hxI]
  exact ⟨w, ne_zero_of_value_ae_eq_Ioo w hw_Ioo ⟨1 / 2, by norm_num, by norm_num⟩
    continuousOn_const, hw_eq, hw_Ioo⟩

end Witnesses


end OneDimensionalSobolev

end
