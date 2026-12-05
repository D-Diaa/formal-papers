/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Module.Dual.Adjoint

/-!
# Bounded Weighted Shifts, Circular Symmetry, and Banach Duals on `ℓ^p`

Bounded forward (`lpForwardWeightedShiftCLM`), backward (`lpBackwardWeightedShiftCLM`), and
bilateral (`lpBilateralWeightedShiftCLM`) weighted shifts on `ℓ^p(ℕ, 𝕜)` and `ℓ^p(ℤ, 𝕜)` (`1 ≤ p`,
`[RCLike 𝕜]`), diagonal isometric equivalences (`lpDiagonalLinearIsometryEquiv`), complex circular
symmetry of resolvents, and Banach dual conjugation via `lp.dualEquiv`.

## Main declarations

* `SequenceSpace.lpForwardWeightedShiftCLM`,
  `SequenceSpace.norm_lpForwardWeightedShiftCLM_pow_eq_iSup`,
  `SequenceSpace.injective_lpForwardWeightedShiftCLM_iff`,
  `SequenceSpace.isQuasinilpotent_lpForwardWeightedShiftCLM_of_tendsto_zero`.
* `SequenceSpace.lpBackwardWeightedShiftCLM`,
  `SequenceSpace.norm_lpBackwardWeightedShiftCLM_pow_eq_iSup`,
  `SequenceSpace.isQuasinilpotent_lpBackwardWeightedShiftCLM_of_tendsto_zero`.
* `SequenceSpace.lpBilateralWeightedShiftCLM`,
  `SequenceSpace.norm_lpBilateralWeightedShiftCLM_pow_eq_iSup`,
  `SequenceSpace.isQuasinilpotent_lpBilateralWeightedShiftCLM_of_tendsto_zero`.
* `SequenceSpace.lpDiagonalLinearIsometryEquiv`,
  `SequenceSpace.lpForwardWeightedShiftCLM_conj_norm`,
  `SequenceSpace.lpForwardWeightedShiftCLM_conj_unit`,
  `SequenceSpace.norm_resolvent_lpForwardWeightedShiftCLM_eq_norm` (and backward/bilateral peers).
* `SequenceSpace.dualEquiv_single_eq_evalCLM`,
  `SequenceSpace.dualEquiv_precomp_lpBackwardWeightedShiftCLM`,
  `SequenceSpace.norm_resolvent_precomp_eq`.
-/

public section
open Filter Set Topology
open scoped BigOperators ENNReal

namespace SequenceSpace

private lemma norm_lp_le_of_indicator_bound {𝕜 ι ι' : Type*} [NormedAddCommGroup 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : Set ι'} {g : ι' → ι} (hg : s.InjOn g) {C : ℝ} (hC : 0 ≤ C)
    {x : lp (fun _ : ι ↦ 𝕜) p} {y : lp (fun _ : ι' ↦ 𝕜) p}
    (hy0 : ∀ j, j ∉ s → y j = 0) (hyb : ∀ j ∈ s, ‖y j‖ ≤ C * ‖x (g j)‖) : ‖y‖ ≤ C * ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let u : lp (fun _ : ι' ↦ ℝ) p :=
    ⟨s.indicator ((C • lp.toNorm x) ∘ g), ((lp.toNorm x).2.const_smul C).indicator_comp hg⟩
  refine (lp.norm_mono (y := u) hp0 fun j ↦ ?_).trans <|
    (lp.norm_le_of_forall_eq_indicator_comp (f := C • lp.toNorm x) (f' := u) hg
      fun _ ↦ rfl).trans <|
      (norm_smul_le C (lp.toNorm x)).trans_eq (by rw [Real.norm_of_nonneg hC, lp.norm_toNorm])
  by_cases hj : j ∈ s
  · have hu : u j = C * ‖x (g j)‖ := by dsimp only [u]; rw [Set.indicator_of_mem hj]; rfl
    rw [Real.norm_of_nonneg (hu ▸ mul_nonneg hC (norm_nonneg _)), hu]; exact hyb j hj
  · simp [u, hj, hy0 j hj]

private noncomputable def mkShiftCLM {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : lp (fun _ : ι ↦ 𝕜) p → ι → 𝕜) (hadd : ∀ x y i, f (x + y) i = f x i + f y i)
    (hsmul : ∀ (c : 𝕜) x i, f (c • x) i = c * f x i) {s : Set ι} {g : ι → ι} (hg : s.InjOn g)
    {C : ℝ} (hC : 0 ≤ C) (hf0 : ∀ x j, j ∉ s → f x j = 0)
    (hfb : ∀ x j, j ∈ s → ‖f x j‖ ≤ C * ‖x (g j)‖) :
    lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨f x, (((lp.toNorm x).2.const_smul C).indicator_comp hg).mono fun j ↦ by
        by_cases hj : j ∈ s
        · rw [Set.indicator_of_mem hj]; exact hfb x j hj
        · simp [hj, hf0 x j hj]⟩
      map_add' := fun x y ↦ lp.ext (funext (hadd x y))
      map_smul' := fun c x ↦ lp.ext (funext (hsmul c x)) }
    C fun x ↦ norm_lp_le_of_indicator_bound hg hC (hf0 x) (hfb x)

private lemma bddAbove_prod_range {ι α : Type*} {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf : BddAbove (Set.range f)) (φ : ι → ℕ → α) (k : ℕ) :
    BddAbove (Set.range fun i ↦ ∏ r ∈ Finset.range k, f (φ i r)) := by
  obtain ⟨M, hM⟩ := hf; refine ⟨(max M 0) ^ k, ?_⟩; rintro _ ⟨i, rfl⟩
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ hf0 _) fun _ _ ↦
    (hM ⟨_, rfl⟩).trans (le_max_left M 0)).trans (by simp)

private lemma opNorm_pow_le_iSup_prod {𝕜 ι ι' α : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) (k : ℕ) {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf : BddAbove (Set.range f)) (ψ : ι' → ℕ → α) {s : Set ι} {g : ι → ι}
    (hg : s.InjOn g) (h0 : ∀ x m, m ∉ s → ((T ^ k) x) m = 0)
    (hb : ∀ x m, m ∈ s → ∃ i : ι',
      ‖((T ^ k) x) m‖ ≤ (∏ r ∈ Finset.range k, f (ψ i r)) * ‖x (g m)‖) :
    ‖T ^ k‖ ≤ ⨆ i : ι', ∏ r ∈ Finset.range k, f (ψ i r) := by
  have hC0 : 0 ≤ ⨆ i : ι', ∏ r ∈ Finset.range k, f (ψ i r) :=
    Real.iSup_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x ↦
    norm_lp_le_of_indicator_bound hg hC0 (h0 x) fun m hm ↦ ?_
  obtain ⟨i, hi⟩ := hb x m hm
  exact hi.trans (mul_le_mul_of_nonneg_right (le_ciSup (bddAbove_prod_range hf0 hf ψ k) i)
    (norm_nonneg _))

private lemma opNorm_pow_eq_iSup_of_single {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] [Nonempty ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) (k : ℕ)
    {g : ι → ℝ} (hle : ‖T ^ k‖ ≤ ⨆ i : ι, g i)
    (hge : ∀ i : ι, ∃ j : ι, g i ≤ ‖(T ^ k) (lp.single p j 1)‖) : ‖T ^ k‖ = ⨆ i : ι, g i := by
  refine le_antisymm hle (ciSup_le fun i ↦ ?_); obtain ⟨j, hj⟩ := hge i
  have h := (T ^ k).le_opNorm (lp.single p j 1)
  rw [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one, mul_one] at h
  exact hj.trans h

private lemma iSup_prod_antitone_eq {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf : BddAbove (Set.range f)) (hanti : Antitone f) (k : ℕ) :
    (⨆ n : ℕ, ∏ r ∈ Finset.range k, f (n + r)) = ∏ r ∈ Finset.range k, f r :=
  le_antisymm (ciSup_le fun n ↦ Finset.prod_le_prod₀ (fun _ _ ↦ hf0 _)
    fun r _ ↦ hanti (Nat.le_add_left r n)) <| by
      simpa using le_ciSup (bddAbove_prod_range hf0 hf (fun n r ↦ n + r) k) 0

private lemma isQuasinilpotent_of_prod_tendsto_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E} {ι α : Type*} [Nonempty ι]
    {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a) (hf_bdd : BddAbove (Set.range f))
    (hf_lim : Tendsto f cofinite (𝓝 0)) (φ : ℕ → ι → ℕ → α) (hφ : ∀ k i, Function.Injective (φ k i))
    (hT : ∀ k : ℕ, ‖T ^ k‖ ≤ ⨆ i : ι, ∏ r ∈ Finset.range k, f (φ k i r)) :
    IsQuasinilpotent T := by
  classical
  refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr <| Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) 1; have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hfin : {a : α | ¬ f a < δ}.Finite :=
    eventually_cofinite.mp (hf_lim.eventually (gt_mem_nhds hδ0))
  let S : Finset α := hfin.toFinset; let N : ℕ := S.card
  obtain ⟨M₀, hM₀⟩ := hf_bdd; let M : ℝ := max 1 M₀; let C : ℝ := (M / δ) ^ N
  have hC0 : 0 < C := by positivity
  have h1 : Tendsto (fun k : ℕ ↦ C ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((Real.continuous_const_rpow hC0.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
        tendsto_inv_atTop_nhds_zero_nat
  have hδ_lt : 1 * δ < ε := by rw [one_mul]; exact (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((h1.mul tendsto_const_nhds).eventually (gt_mem_nhds hδ_lt))
  refine ⟨max K (max N 1), fun k hk ↦ ?_⟩
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hkN : N ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk1 : 1 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hpow : ‖T ^ k‖ ≤ C * δ ^ k := (hT k).trans <| ciSup_le fun i ↦ by
    let B := (Finset.range k).filter (fun r ↦ φ k i r ∈ S)
    let G := (Finset.range k).filter (fun r ↦ φ k i r ∉ S)
    have hB_card : B.card ≤ N := by
      rw [← Finset.card_image_of_injective B (hφ k i)]; exact Finset.card_le_card fun a ha ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha; exact (Finset.mem_filter.mp hr).2
    have hBG : B.card + G.card = k := by
      simpa [B, G, Finset.card_range] using
        Finset.card_filter_add_card_filter_not (s := Finset.range k) (p := fun r ↦ φ k i r ∈ S)
    have hB_prod : ∏ r ∈ B, f (φ k i r) ≤ M ^ N :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ hf0 _) fun _ _ ↦
        (hM₀ ⟨_, rfl⟩).trans (le_max_right 1 M₀)).trans
        (by simpa [Finset.prod_const] using pow_le_pow_right₀ (le_max_left 1 M₀) hB_card)
    have hG_prod : ∏ r ∈ G, f (φ k i r) ≤ δ ^ (k - N) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ hf0 _) fun r hr ↦ by
        by_contra! hnot
        exact (Finset.mem_filter.mp hr).2 (hfin.mem_toFinset.mpr (not_lt_of_gt hnot))).trans <|
        (Finset.prod_const δ).trans_le (pow_le_pow_of_le_one hδ0.le (min_le_right _ _) (by omega))
    refine ((Finset.prod_filter_mul_prod_filter_not (Finset.range k) (fun r ↦ φ k i r ∈ S)
      (fun r ↦ f (φ k i r))).symm.trans_le (mul_le_mul hB_prod hG_prod
      (Finset.prod_nonneg fun _ _ ↦ hf0 _) (by positivity))).trans_eq ?_
    dsimp [C]; rw [show δ ^ k = δ ^ N * δ ^ (k - N) by rw [← pow_add, Nat.add_sub_of_le hkN],
      div_pow]; field_simp [hδ0.ne']
  have hroot : ‖T ^ k‖ ^ (k : ℝ)⁻¹ ≤ C ^ (k : ℝ)⁻¹ * δ :=
    (Real.rpow_le_rpow (norm_nonneg _) hpow (by positivity)).trans_eq <| by
      rw [Real.mul_rpow hC0.le (pow_nonneg hδ0.le _), ← Real.rpow_natCast δ k,
        ← Real.rpow_mul hδ0.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
    hroot.trans_lt (hK k hkK)

private noncomputable def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  by_cases hz : z = 0 <;> simp [unitPhase, hz]

private lemma unitPhase_ne_zero (z : ℂ) : unitPhase z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitPhase]; exact one_ne_zero)

private lemma inv_unitPhase_mul (z : ℂ) : (unitPhase z)⁻¹ * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0 <;> simp [unitPhase, hz]

private lemma ring_inverse_conj {A : Type*} [Ring A] (U : Aˣ) (x : A) :
    Ring.inverse ((U : A) * x * (↑U⁻¹ : A)) = (U : A) * Ring.inverse x * (↑U⁻¹ : A) := by
  by_cases hx : IsUnit x
  · obtain ⟨v, rfl⟩ := hx
    simpa [mul_assoc, Ring.inverse_unit v] using Ring.inverse_unit (U * v * U⁻¹)
  · have hnot : ¬ IsUnit ((U : A) * x * (↑U⁻¹ : A)) := fun h ↦
      hx (by simpa [mul_assoc] using U⁻¹.isUnit.mul (h.mul U.isUnit))
    simp [Ring.inverse_non_unit x hx, Ring.inverse_non_unit _ hnot]

private lemma resolvent_conj_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (D : E ≃ₗᵢ[ℂ] E) {α : ℂ} (hα : ‖α‖ = 1)
    (hD : D.symm.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp D.toLinearIsometry.toContinuousLinearMap) = α • T)
    {z : ℂ} (hz : z ≠ 0) (hαz : α = z / (‖z‖ : ℂ)) :
    resolvent T z = α⁻¹ • ((D : E →L[ℂ] E) ∘L resolvent T (‖z‖ : ℂ) ∘L (D.symm : E →L[ℂ] E)) := by
  let U : (E →L[ℂ] E)ˣ := D.toContinuousLinearEquiv.toUnit
  have h' : (↑U⁻¹ : E →L[ℂ] E) * T * (U : E →L[ℂ] E) = α • T := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    exact hD
  have hT_eq : T = (U : E →L[ℂ] E) * (α • T) * (↑U⁻¹ : E →L[ℂ] E) := by rw [← h']; simp [mul_assoc]
  have hconj_res : resolvent T z = (U : E →L[ℂ] E) * resolvent (α • T) z * (↑U⁻¹ : E →L[ℂ] E) := by
    conv_lhs => rw [hT_eq]
    simp only [resolvent]
    rw [show algebraMap ℂ (E →L[ℂ] E) z - (U : E →L[ℂ] E) * (α • T) * (↑U⁻¹ : E →L[ℂ] E) =
      (U : E →L[ℂ] E) * (algebraMap ℂ (E →L[ℂ] E) z - α • T) * (↑U⁻¹ : E →L[ℂ] E) by
      rw [mul_sub, sub_mul, ← Algebra.commutes z (U : E →L[ℂ] E), mul_assoc (algebraMap _ _ z),
        Units.mul_inv, mul_one]]
    exact ring_inverse_conj U _
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; exact one_ne_zero)
  let αu : ℂˣ := Units.mk0 α hα_ne
  have hsmul := spectrum.units_smul_resolvent (r := αu) (s := z) (a := α • T)
  rw [show (αu⁻¹ : ℂˣ) • (α • T) = T by simp [αu, Units.smul_def, smul_smul, hα_ne],
    show ((αu⁻¹ : ℂˣ) • z) = (‖z‖ : ℂ) by
      simp [αu, Units.smul_def, hαz, inv_div, div_mul_cancel₀ _ hz]] at hsmul
  rw [hconj_res, show resolvent (α • T) z = α⁻¹ • resolvent T (‖z‖ : ℂ) by
    rw [← inv_smul_smul αu (resolvent (α • T) z), hsmul]; rfl, mul_smul_comm, smul_mul_assoc]; rfl

section Shifts
variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Bounded unilateral forward weighted shift `T_w` on `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
noncomputable def lpForwardWeightedShiftCLM (w : ℕ → 𝕜) (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  mkShiftCLM (fun x n ↦ if n = 0 then 0 else w (n - 1) * x (n - 1))
    (fun _ _ _ ↦ by split_ifs <;> simp [mul_add])
    (fun _ _ _ ↦ by split_ifs <;> simp [mul_left_comm])
    (s := {k : ℕ | 1 ≤ k}) (g := fun k ↦ k - 1) (fun _ ha _ hb h ↦ tsub_inj_left ha hb h)
    (Real.iSup_nonneg fun n ↦ norm_nonneg (w n))
    (fun _ j hj ↦ by simp [show j = 0 by have : ¬ 1 ≤ j := hj; omega])
    fun x j hj ↦ by
      simp only [show j ≠ 0 by have : 1 ≤ j := hj; omega, ↓reduceIte, norm_mul]
      exact mul_le_mul_of_nonneg_right (le_ciSup hw (j - 1)) (norm_nonneg _)

theorem lpForwardWeightedShiftCLM_def (w : ℕ → 𝕜) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (x : lp (fun _ : ℕ ↦ 𝕜) p) : ⇑(lpForwardWeightedShiftCLM p w hw x) =
      fun n ↦ if n = 0 then 0 else w (n - 1) * x (n - 1) := by rfl

@[simp] theorem lpForwardWeightedShiftCLM_apply_zero (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    lpForwardWeightedShiftCLM p w hw x 0 = 0 := by rfl

@[simp] theorem lpForwardWeightedShiftCLM_apply_succ (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    lpForwardWeightedShiftCLM p w hw x (n + 1) = w n * x n := by rfl

@[simp] theorem lpForwardWeightedShiftCLM_single (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (n : ℕ) :
    lpForwardWeightedShiftCLM p w hw (lp.single p n 1) = w n • lp.single p (n + 1) 1 := by
  ext m; cases m with
  | zero => simp [lp.single_apply]
  | succ k => by_cases h : k = n <;> simp [h, lp.single_apply]

/-- Exact coordinate formula for iterates `(T_w ^ k) x` of the forward weighted shift. -/
theorem lpForwardWeightedShiftCLM_pow_apply (w : ℕ → 𝕜) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (k : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    ((lpForwardWeightedShiftCLM p w hw ^ k) x) n =
      if n < k then 0 else (∏ r ∈ Finset.range k, w (n - k + r)) * x (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]; cases n with
    | zero => simp
    | succ m =>
      rw [lpForwardWeightedShiftCLM_apply_succ, ih m]; by_cases hm : m < k
      · simp [hm, Nat.succ_lt_succ hm]
      · have hkm : k ≤ m := Nat.le_of_not_lt hm
        simp only [hm, ↓reduceIte, Nat.not_lt.mpr (Nat.succ_le_succ hkm), Nat.succ_sub_succ]
        rw [Finset.prod_range_succ, Nat.sub_add_cancel hkm]; ring

theorem lpForwardWeightedShiftCLM_pow_single (w : ℕ → 𝕜) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (k n : ℕ) : (lpForwardWeightedShiftCLM p w hw ^ k) (lp.single p n 1) =
      (∏ r ∈ Finset.range k, w (n + r)) • lp.single p (n + k) 1 := by
  ext m; rw [lpForwardWeightedShiftCLM_pow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply, lp.single_apply, Pi.single_apply]
  by_cases hm : m < k
  · simp [hm, show m ≠ n + k by omega]
  · by_cases hmnk : m = n + k
    · subst hmnk; simp [Nat.not_lt.mpr (Nat.le_add_left k n)]
    · simp [hm, hmnk, show m - k ≠ n by omega]

/-- Exact norm of `(T_w ^ k) e_0` for a forward weighted shift. -/
theorem norm_lpForwardWeightedShiftCLM_pow_single_zero (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (k : ℕ) :
    ‖(lpForwardWeightedShiftCLM p w hw ^ k) (lp.single p 0 1)‖ = ∏ r ∈ Finset.range k, ‖w r‖ := by
  simp [lpForwardWeightedShiftCLM_pow_single, norm_smul, norm_prod,
    lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]

/-- Upper operator norm bound for iterates of `lpForwardWeightedShiftCLM`. -/
theorem norm_lpForwardWeightedShiftCLM_pow_le (w : ℕ → 𝕜) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (k : ℕ) : ‖lpForwardWeightedShiftCLM p w hw ^ k‖ ≤ ⨆ n : ℕ, ∏ r ∈ Finset.range k, ‖w (n + r)‖ :=
  opNorm_pow_le_iSup_prod _ k (fun _ ↦ norm_nonneg _) hw (fun n r ↦ n + r)
    (s := {m : ℕ | k ≤ m}) (g := fun m ↦ m - k) (fun _ ha _ hb h ↦ tsub_inj_left ha hb h)
    (fun _ _ hm ↦ by simp [lpForwardWeightedShiftCLM_pow_apply, Nat.lt_of_not_le hm])
    fun _ m hm ↦ ⟨m - k, by
      simp [lpForwardWeightedShiftCLM_pow_apply, Nat.not_lt.mpr (show k ≤ m from hm),
        norm_mul, norm_prod]⟩

/-- Exact operator norm formula for iterates of `lpForwardWeightedShiftCLM`. -/
theorem norm_lpForwardWeightedShiftCLM_pow_eq_iSup (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (k : ℕ) :
    ‖lpForwardWeightedShiftCLM p w hw ^ k‖ = ⨆ n : ℕ, ∏ r ∈ Finset.range k, ‖w (n + r)‖ :=
  opNorm_pow_eq_iSup_of_single _ k (norm_lpForwardWeightedShiftCLM_pow_le p w hw k) fun n ↦
    ⟨n, by simp [lpForwardWeightedShiftCLM_pow_single, norm_smul, norm_prod,
      lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]⟩

/-- When `n ↦ ‖w n‖` is antitone, `‖T_w ^ k‖ = ∏_{r < k} ‖w r‖`. -/
theorem norm_lpForwardWeightedShiftCLM_pow_eq_prod_of_antitone (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (hanti : Antitone fun n ↦ ‖w n‖) (k : ℕ) :
    ‖lpForwardWeightedShiftCLM p w hw ^ k‖ = ∏ r ∈ Finset.range k, ‖w r‖ :=
  (norm_lpForwardWeightedShiftCLM_pow_eq_iSup p w hw k).trans
    (iSup_prod_antitone_eq (fun _ ↦ norm_nonneg _) hw hanti k)

/-- `lpForwardWeightedShiftCLM` is injective iff all weights are nonzero. -/
theorem injective_lpForwardWeightedShiftCLM_iff (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    Function.Injective (lpForwardWeightedShiftCLM p w hw) ↔ ∀ n, w n ≠ 0 := by
  refine ⟨fun hinj n hn ↦ ?_, fun hne x y hxy ↦ ?_⟩
  · have h1 := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) p ↦ f n)
      (hinj (by simp [hn] : lpForwardWeightedShiftCLM p w hw (lp.single p n 1) =
        lpForwardWeightedShiftCLM p w hw 0))
    simp at h1
  · ext n; have h := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) p ↦ f (n + 1)) hxy
    simp only [lpForwardWeightedShiftCLM_apply_succ] at h; exact mul_left_cancel₀ (hne n) h

/-- If `‖w n‖ → 0` as `n → ∞`, then `lpForwardWeightedShiftCLM` is quasinilpotent. -/
theorem isQuasinilpotent_lpForwardWeightedShiftCLM_of_tendsto_zero (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (hw0 : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0)) :
    IsQuasinilpotent (lpForwardWeightedShiftCLM p w hw) :=
  isQuasinilpotent_of_prod_tendsto_zero (fun _ ↦ norm_nonneg _) hw
    (Nat.cofinite_eq_atTop ▸ hw0) (fun _ n r ↦ n + r) (fun _ _ ↦ add_right_injective _)
    (norm_lpForwardWeightedShiftCLM_pow_le p w hw)

/-- Bounded unilateral backward weighted shift `B_w` on `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
noncomputable def lpBackwardWeightedShiftCLM (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  mkShiftCLM (fun x n ↦ w (n + 1) * x (n + 1)) (fun _ _ _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ by simp [mul_left_comm]) (s := Set.univ) (g := Nat.succ)
    (fun _ _ _ _ h ↦ Nat.succ_injective h) (Real.iSup_nonneg fun n ↦ norm_nonneg (w (n + 1)))
    (fun _ j hj ↦ absurd (Set.mem_univ j) hj) fun x j _ ↦ by
      change ‖w (j + 1) * x (j + 1)‖ ≤ (⨆ n : ℕ, ‖w (n + 1)‖) * ‖x (j + 1)‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (le_ciSup hw j) (norm_nonneg _)

theorem lpBackwardWeightedShiftCLM_def (w : ℕ → 𝕜) (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖))
    (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    ⇑(lpBackwardWeightedShiftCLM p w hw x) = fun n ↦ w (n + 1) * x (n + 1) := by rfl

@[simp] theorem lpBackwardWeightedShiftCLM_apply (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    lpBackwardWeightedShiftCLM p w hw x n = w (n + 1) * x (n + 1) := by rfl

@[simp] theorem lpBackwardWeightedShiftCLM_single_zero (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) :
    lpBackwardWeightedShiftCLM p w hw (lp.single p 0 1) = 0 := by ext n; simp [lp.single_apply]

@[simp] theorem lpBackwardWeightedShiftCLM_single_succ (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (n : ℕ) :
    lpBackwardWeightedShiftCLM p w hw (lp.single p (n + 1) 1) = w (n + 1) • lp.single p n 1 := by
  ext m; by_cases h : m = n <;> simp [h, lp.single_apply]

/-- Exact coordinate formula for iterates `(B_w ^ k) x` of the backward weighted shift. -/
theorem lpBackwardWeightedShiftCLM_pow_apply (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (k : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    ((lpBackwardWeightedShiftCLM p w hw ^ k) x) n =
      (∏ r ∈ Finset.range k, w (n + r + 1)) * x (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lpBackwardWeightedShiftCLM_apply, ih (n + 1), ← mul_assoc,
      Finset.prod_range_succ', add_zero, mul_comm (w (n + 1))]
    exact congrArg₂ (· * ·) (congrArg (· * w (n + 1))
      (Finset.prod_congr rfl fun _ _ ↦ congrArg w (by omega))) (congrArg x (by omega))

theorem lpBackwardWeightedShiftCLM_pow_single (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (k n : ℕ) :
    (lpBackwardWeightedShiftCLM p w hw ^ k) (lp.single p n 1) =
      if k ≤ n then (∏ r ∈ Finset.range k, w (n - k + r + 1)) • lp.single p (n - k) 1 else 0 := by
  ext m; rw [lpBackwardWeightedShiftCLM_pow_apply, lp.single_apply, Pi.single_apply]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply]
    by_cases hmk : m = n - k
    · subst hmk; simp [Nat.sub_add_cancel hkn]
    · simp [hmk, show m + k ≠ n by omega]
  · simp [hkn, show m + k ≠ n by omega]

/-- Upper operator norm bound for iterates of `lpBackwardWeightedShiftCLM`. -/
theorem norm_lpBackwardWeightedShiftCLM_pow_le (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (k : ℕ) :
    ‖lpBackwardWeightedShiftCLM p w hw ^ k‖ ≤ ⨆ n : ℕ, ∏ r ∈ Finset.range k, ‖w (n + r + 1)‖ :=
  opNorm_pow_le_iSup_prod _ k (fun _ ↦ norm_nonneg _) hw (fun n r ↦ n + r) (s := Set.univ)
    (g := fun n ↦ n + k) (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun _ n hn ↦ absurd (Set.mem_univ n) hn) fun _ n _ ↦
      ⟨n, by rw [lpBackwardWeightedShiftCLM_pow_apply, norm_mul, norm_prod]⟩

/-- Exact operator norm formula for iterates of `lpBackwardWeightedShiftCLM`. -/
theorem norm_lpBackwardWeightedShiftCLM_pow_eq_iSup (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (k : ℕ) :
    ‖lpBackwardWeightedShiftCLM p w hw ^ k‖ = ⨆ n : ℕ, ∏ r ∈ Finset.range k, ‖w (n + r + 1)‖ :=
  opNorm_pow_eq_iSup_of_single _ k (norm_lpBackwardWeightedShiftCLM_pow_le p w hw k) fun n ↦
    ⟨n + k, by simp [lpBackwardWeightedShiftCLM_pow_single, norm_smul, norm_prod,
      lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]⟩

/-- When `n ↦ ‖w (n + 1)‖` is antitone, `‖B_w ^ k‖ = ∏_{r < k} ‖w (r + 1)‖`. -/
theorem norm_lpBackwardWeightedShiftCLM_pow_eq_prod_of_antitone (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (hanti : Antitone fun n ↦ ‖w (n + 1)‖)
    (k : ℕ) : ‖lpBackwardWeightedShiftCLM p w hw ^ k‖ = ∏ r ∈ Finset.range k, ‖w (r + 1)‖ :=
  (norm_lpBackwardWeightedShiftCLM_pow_eq_iSup p w hw k).trans
    (iSup_prod_antitone_eq (fun _ ↦ norm_nonneg _) hw hanti k)

/-- If `‖w (n + 1)‖ → 0` as `n → ∞`, then `lpBackwardWeightedShiftCLM` is quasinilpotent. -/
theorem isQuasinilpotent_lpBackwardWeightedShiftCLM_of_tendsto_zero (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖))
    (hw0 : Tendsto (fun n ↦ ‖w (n + 1)‖) atTop (𝓝 0)) :
    IsQuasinilpotent (lpBackwardWeightedShiftCLM p w hw) :=
  isQuasinilpotent_of_prod_tendsto_zero (fun _ ↦ norm_nonneg _) hw
    (Nat.cofinite_eq_atTop ▸ hw0) (fun _ n r ↦ n + r) (fun _ _ ↦ add_right_injective _)
    (norm_lpBackwardWeightedShiftCLM_pow_le p w hw)

/-- Bounded bilateral weighted shift `S_w` on `lp (fun _ : ℤ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
noncomputable def lpBilateralWeightedShiftCLM (w : ℤ → 𝕜)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
  mkShiftCLM (fun x n ↦ w (n - 1) * x (n - 1)) (fun _ _ _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ by simp [mul_left_comm]) (s := Set.univ) (g := fun n ↦ n - 1)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h) (Real.iSup_nonneg fun n ↦ norm_nonneg (w n))
    (fun _ j hj ↦ absurd (Set.mem_univ j) hj) fun x j _ ↦ by
      change ‖w (j - 1) * x (j - 1)‖ ≤ (⨆ n : ℤ, ‖w n‖) * ‖x (j - 1)‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (le_ciSup hw (j - 1)) (norm_nonneg _)

theorem lpBilateralWeightedShiftCLM_def (w : ℤ → 𝕜) (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖))
    (x : lp (fun _ : ℤ ↦ 𝕜) p) :
    ⇑(lpBilateralWeightedShiftCLM p w hw x) = fun n ↦ w (n - 1) * x (n - 1) := by rfl

@[simp] theorem lpBilateralWeightedShiftCLM_apply (w : ℤ → 𝕜)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (x : lp (fun _ : ℤ ↦ 𝕜) p) (n : ℤ) :
    lpBilateralWeightedShiftCLM p w hw x n = w (n - 1) * x (n - 1) := by rfl

@[simp] theorem lpBilateralWeightedShiftCLM_single (w : ℤ → 𝕜)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (n : ℤ) :
    lpBilateralWeightedShiftCLM p w hw (lp.single p n 1) = w n • lp.single p (n + 1) 1 := by
  ext m; by_cases h : m = n + 1 <;> simp [h, lp.single_apply, sub_eq_iff_eq_add]

/-- Exact coordinate formula for iterates `(S_w ^ k) x` of the bilateral weighted shift. -/
theorem lpBilateralWeightedShiftCLM_pow_apply (w : ℤ → 𝕜)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (k : ℕ) (x : lp (fun _ : ℤ ↦ 𝕜) p) (n : ℤ) :
    ((lpBilateralWeightedShiftCLM p w hw ^ k) x) n =
      (∏ r ∈ Finset.range k, w (n - k + r)) * x (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lpBilateralWeightedShiftCLM_apply, ih (n - 1), ← mul_assoc,
      mul_comm (w (n - 1)), Finset.prod_range_succ]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦
      congrArg w (by push_cast; omega)) (congrArg w (by push_cast; omega)))
      (congrArg x (by push_cast; omega))

theorem lpBilateralWeightedShiftCLM_pow_single (w : ℤ → 𝕜)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (k : ℕ) (n : ℤ) :
    (lpBilateralWeightedShiftCLM p w hw ^ k) (lp.single p n 1) =
      (∏ r ∈ Finset.range k, w (n + r)) • lp.single p (n + k) 1 := by
  ext m; rw [lpBilateralWeightedShiftCLM_pow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply, lp.single_apply, Pi.single_apply]
  by_cases hmk : m - (k : ℤ) = n
  · obtain rfl : m = n + k := by omega
    simp
  · simp [hmk, show m ≠ n + k by omega]

private lemma norm_bilateral_pow_le (w : ℤ → 𝕜) (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖))
    (k : ℕ) : ‖lpBilateralWeightedShiftCLM p w hw ^ k‖ ≤
      ⨆ n : ℤ, ∏ r ∈ Finset.range k, ‖w (n + r)‖ :=
  opNorm_pow_le_iSup_prod _ k (fun _ ↦ norm_nonneg _) hw (fun n r ↦ n + r) (s := Set.univ)
    (g := fun n : ℤ ↦ n - k) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun _ n hn ↦ absurd (Set.mem_univ n) hn) fun _ n _ ↦
      ⟨n - k, by rw [lpBilateralWeightedShiftCLM_pow_apply, norm_mul, norm_prod]⟩

/-- Exact operator norm formula for iterates of `lpBilateralWeightedShiftCLM`. -/
theorem norm_lpBilateralWeightedShiftCLM_pow_eq_iSup (w : ℤ → 𝕜)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (k : ℕ) :
    ‖lpBilateralWeightedShiftCLM p w hw ^ k‖ = ⨆ n : ℤ, ∏ r ∈ Finset.range k, ‖w (n + r)‖ :=
  opNorm_pow_eq_iSup_of_single _ k (norm_bilateral_pow_le p w hw k) fun n ↦
    ⟨n, by rw [lpBilateralWeightedShiftCLM_pow_single, norm_smul,
      lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one, mul_one, norm_prod]⟩

/-- If `‖w n‖ → 0` along `cofinite` on `ℤ`, then `lpBilateralWeightedShiftCLM` is quasinilpotent. -/
theorem isQuasinilpotent_lpBilateralWeightedShiftCLM_of_tendsto_zero (w : ℤ → 𝕜)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖))
    (hw0 : Tendsto (fun n : ℤ ↦ ‖w n‖) cofinite (𝓝 0)) :
    IsQuasinilpotent (lpBilateralWeightedShiftCLM p w hw) :=
  isQuasinilpotent_of_prod_tendsto_zero (fun _ ↦ norm_nonneg _) hw hw0 (fun _ n r ↦ n + r)
    (fun _ _ _ _ h ↦ Nat.cast_injective (add_left_cancel h)) (norm_bilateral_pow_le p w hw)
end Shifts

section DiagonalEquiv
variable {𝕜 ι : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Diagonal linear isometric equivalence on `lp (fun _ : ι ↦ 𝕜) p` for unimodular `u`. -/
def lpDiagonalLinearIsometryEquiv (u : ι → 𝕜) (hu : ∀ i, ‖u i‖ = 1) :
    lp (fun _ : ι ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p where
  toFun x := ⟨fun i ↦ u i * x i, memℓp_norm_iff.mp <|
    (show (fun i ↦ ‖u i * x i‖) = fun i ↦ ‖x i‖ from
      funext fun i ↦ by rw [norm_mul, hu i, one_mul]) ▸ x.2.norm⟩
  invFun x := ⟨fun i ↦ (u i)⁻¹ * x i, memℓp_norm_iff.mp <|
    (show (fun i ↦ ‖(u i)⁻¹ * x i‖) = fun i ↦ ‖x i‖ from
      funext fun i ↦ by rw [norm_mul, norm_inv, hu i, inv_one, one_mul]) ▸ x.2.norm⟩
  map_add' _ _ := lp.ext (funext fun _ ↦ mul_add _ _ _)
  map_smul' _ _ := lp.ext (funext fun _ ↦ by simp [mul_left_comm])
  left_inv x := lp.ext (funext fun i ↦ by
    simp [norm_ne_zero_iff.mp (by rw [hu i]; exact one_ne_zero : ‖u i‖ ≠ 0)])
  right_inv x := lp.ext (funext fun i ↦ by
    simp [norm_ne_zero_iff.mp (by rw [hu i]; exact one_ne_zero : ‖u i‖ ≠ 0)])
  norm_map' x := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    exact le_antisymm
      (lp.norm_mono hp0 fun i ↦ by change ‖u i * x i‖ ≤ ‖x i‖; rw [norm_mul, hu i, one_mul])
      (lp.norm_mono hp0 fun i ↦ by change ‖x i‖ ≤ ‖u i * x i‖; rw [norm_mul, hu i, one_mul])

theorem lpDiagonalLinearIsometryEquiv_def (u : ι → 𝕜) (hu : ∀ i, ‖u i‖ = 1)
    (x : lp (fun _ : ι ↦ 𝕜) p) :
    ⇑(lpDiagonalLinearIsometryEquiv p u hu x) = fun i ↦ u i * x i := by rfl

@[simp] theorem lpDiagonalLinearIsometryEquiv_apply (u : ι → 𝕜) (hu : ∀ i, ‖u i‖ = 1)
    (x : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    lpDiagonalLinearIsometryEquiv p u hu x i = u i * x i := by rfl

@[simp] theorem lpDiagonalLinearIsometryEquiv_symm_apply (u : ι → 𝕜) (hu : ∀ i, ‖u i‖ = 1)
    (x : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    (lpDiagonalLinearIsometryEquiv p u hu).symm x i = (u i)⁻¹ * x i := by rfl

theorem lpDiagonalLinearIsometryEquiv_single [DecidableEq ι] (u : ι → 𝕜) (hu : ∀ i, ‖u i‖ = 1)
    (i : ι) (a : 𝕜) :
    lpDiagonalLinearIsometryEquiv p u hu (lp.single p i a) = u i • lp.single p i a := by
  ext j; by_cases h : j = i <;> simp [h, lp.single_apply]
end DiagonalEquiv

section ComplexCircular
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

private noncomputable def forwardPhase (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range n, unitPhase (w r)

private lemma norm_forwardPhase (w : ℕ → ℂ) (n : ℕ) : ‖forwardPhase w n‖ = 1 := by
  simp [forwardPhase, norm_prod, norm_unitPhase]

private noncomputable def backwardPhase (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∏ r ∈ Finset.range n, unitPhase (w (r + 1)))⁻¹

private lemma norm_backwardPhase (w : ℕ → ℂ) (n : ℕ) : ‖backwardPhase w n‖ = 1 := by
  simp [backwardPhase, norm_prod, norm_unitPhase]

private noncomputable def bilateralPhase (w : ℤ → ℂ) : ℤ → ℂ
  | Int.ofNat k => ∏ r ∈ Finset.range k, unitPhase (w r)
  | Int.negSucc k => (∏ r ∈ Finset.range (k + 1), unitPhase (w (-(r + 1 : ℤ))))⁻¹

private lemma norm_bilateralPhase (w : ℤ → ℂ) (n : ℤ) : ‖bilateralPhase w n‖ = 1 := by
  cases n <;> simp [bilateralPhase, norm_prod, norm_unitPhase]

private lemma bilateralPhase_succ (w : ℤ → ℂ) (n : ℤ) :
    bilateralPhase w (n + 1) = unitPhase (w n) * bilateralPhase w n := by
  cases n with
  | ofNat k =>
    change (∏ r ∈ Finset.range (k + 1), unitPhase (w r)) = _
    rw [Finset.prod_range_succ, mul_comm]; rfl
  | negSucc k =>
    cases k with
    | zero =>
      rw [show (Int.negSucc 0 + 1 : ℤ) = Int.ofNat 0 from rfl]
      change 1 = unitPhase (w (-1)) * (∏ r ∈ Finset.range 1, unitPhase (w (-(r + 1 : ℤ))))⁻¹
      simp [unitPhase_ne_zero]
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k from rfl]
      change (∏ r ∈ Finset.range (k + 1), unitPhase (w (-(r + 1 : ℤ))))⁻¹ =
        unitPhase (w (Int.negSucc (k + 1))) *
          (∏ r ∈ Finset.range (k + 2), unitPhase (w (-(r + 1 : ℤ))))⁻¹
      nth_rw 2 [Finset.prod_range_succ]
      rw [mul_inv_rev, show (-(↑(k + 1) + 1 : ℤ)) = Int.negSucc (k + 1) from by omega,
        ← mul_assoc, mul_inv_cancel₀ (unitPhase_ne_zero _), one_mul]

private lemma diag_conj_eq {ι : Type*}
    (A B : lp (fun _ : ι ↦ ℂ) p →L[ℂ] lp (fun _ : ι ↦ ℂ) p) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (heq : ∀ x i, (u i)⁻¹ * A (lpDiagonalLinearIsometryEquiv p u hu x) i = B x i) :
    (lpDiagonalLinearIsometryEquiv p u hu).symm.toLinearIsometry.toContinuousLinearMap.comp
      (A.comp (lpDiagonalLinearIsometryEquiv p u hu).toLinearIsometry.toContinuousLinearMap) = B :=
  by ext x i; exact heq x i

private lemma conj_norm_exists {ι : Type*} [DecidableEq ι]
    (A B : lp (fun _ : ι ↦ ℂ) p →L[ℂ] lp (fun _ : ι ↦ ℂ) p) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (heq : ∀ x i, (u i)⁻¹ * A (lpDiagonalLinearIsometryEquiv p u hu x) i = B x i) :
    ∃ U : lp (fun _ : ι ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) p,
      (∀ i : ι, ∃ c : ℂ, ‖c‖ = 1 ∧ U (lp.single p i 1) = c • lp.single p i 1) ∧
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        (A.comp U.toLinearIsometry.toContinuousLinearMap) = B :=
  ⟨lpDiagonalLinearIsometryEquiv p u hu,
    fun i ↦ ⟨u i, hu i, lpDiagonalLinearIsometryEquiv_single p u hu i 1⟩,
    diag_conj_eq p A B u hu heq⟩

private lemma resolvent_norms_of_diag_unit {ι : Type*} [DecidableEq ι]
    (T : lp (fun _ : ι ↦ ℂ) p →L[ℂ] lp (fun _ : ι ↦ ℂ) p)
    (u : ℂ → ι → ℂ) (hu : ∀ α, ‖α‖ = 1 → ∀ i, ‖u α i‖ = 1)
    (heq : ∀ α (hα : ‖α‖ = 1) x i,
      (u α i)⁻¹ * T (lpDiagonalLinearIsometryEquiv p (u α) (hu α hα) x) i = α * T x i)
    (z : ℂ) : ‖resolvent T z‖ = ‖resolvent T (‖z‖ : ℂ)‖ ∧
      ∀ i : ι, ‖resolvent T z (lp.single p i 1)‖ = ‖resolvent T (‖z‖ : ℂ) (lp.single p i 1)‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hα : ‖z / (‖z‖ : ℂ)‖ = 1 := by simp [hz]
    let D := lpDiagonalLinearIsometryEquiv p (u (z / (‖z‖ : ℂ))) (hu _ hα)
    have hres := resolvent_conj_unit T D hα (diag_conj_eq p T _ _ (hu _ hα) (heq _ hα)) hz rfl
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hres, norm_smul, norm_inv, hα, inv_one, one_mul,
        ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
        ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    · have hDs : D.symm (lp.single p i 1) = (u (z / (‖z‖ : ℂ)) i)⁻¹ • lp.single p i 1 := by
        ext j; by_cases h : j = i <;> simp [D, h, lp.single_apply]
      rw [hres, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_coe'', hDs, map_smul, norm_smul,
        norm_inv, hα, inv_one, one_mul, D.norm_map, norm_smul, norm_inv, hu _ hα i, inv_one,
        one_mul]

private lemma cancel_phase_left {z u y : ℂ} (hu : ‖u‖ = 1) :
    (unitPhase z * u)⁻¹ * (z * (u * y)) = (‖z‖ : ℂ) * y := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  calc (unitPhase z * u)⁻¹ * (z * (u * y)) = ((unitPhase z)⁻¹ * z) * (u⁻¹ * u) * y := by
        rw [mul_inv]; ring
    _ = (‖z‖ : ℂ) * y := by rw [inv_unitPhase_mul, inv_mul_cancel₀ hu0, mul_one]

private lemma forward_unit_eq (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (α : ℂ) (hα : ‖α‖ = 1) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    ((α⁻¹) ^ n)⁻¹ * lpForwardWeightedShiftCLM p w hw
      (lpDiagonalLinearIsometryEquiv p (fun k ↦ (α⁻¹) ^ k) (fun _ ↦ by simp [hα]) x) n =
      α * lpForwardWeightedShiftCLM p w hw x n := by
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; exact one_ne_zero)
  cases n with
  | zero => simp
  | succ m =>
    simp only [lpForwardWeightedShiftCLM_apply_succ, lpDiagonalLinearIsometryEquiv_apply, pow_succ,
      inv_pow]; field_simp [hα0]

private lemma backward_unit_eq (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖))
    (α : ℂ) (hα : ‖α‖ = 1) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    (α ^ n)⁻¹ * lpBackwardWeightedShiftCLM p w hw
      (lpDiagonalLinearIsometryEquiv p (fun k ↦ α ^ k) (fun _ ↦ by simp [hα]) x) n =
      α * lpBackwardWeightedShiftCLM p w hw x n := by
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; exact one_ne_zero)
  simp only [lpBackwardWeightedShiftCLM_apply, lpDiagonalLinearIsometryEquiv_apply, pow_succ]
  field_simp [hα0]

private lemma bilateral_unit_eq (w : ℤ → ℂ) (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖))
    (α : ℂ) (hα : ‖α‖ = 1) (x : lp (fun _ : ℤ ↦ ℂ) p) (n : ℤ) :
    ((α⁻¹) ^ n)⁻¹ * lpBilateralWeightedShiftCLM p w hw
      (lpDiagonalLinearIsometryEquiv p (fun k : ℤ ↦ (α⁻¹) ^ k) (fun _ ↦ by simp [hα]) x) n =
      α * lpBilateralWeightedShiftCLM p w hw x n := by
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; exact one_ne_zero)
  simp only [lpBilateralWeightedShiftCLM_apply, lpDiagonalLinearIsometryEquiv_apply, inv_zpow,
    inv_inv, zpow_sub₀ hα0, zpow_one]; field_simp [hα0]

/-- `lpForwardWeightedShiftCLM` is diagonally unitarily equivalent to the `‖w‖`-weighted shift. -/
theorem lpForwardWeightedShiftCLM_conj_norm (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    ∃ U : lp (fun _ : ℕ ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) p,
      (∀ n : ℕ, ∃ u : ℂ, ‖u‖ = 1 ∧ U (lp.single p n 1) = u • lp.single p n 1) ∧
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((lpForwardWeightedShiftCLM p w hw).comp U.toLinearIsometry.toContinuousLinearMap) =
        lpForwardWeightedShiftCLM p (fun n ↦ (‖w n‖ : ℂ)) (by simpa using hw) :=
  conj_norm_exists p (lpForwardWeightedShiftCLM p w hw)
    (lpForwardWeightedShiftCLM p (fun n ↦ (‖w n‖ : ℂ)) (by simpa using hw))
    (forwardPhase w) (norm_forwardPhase w) fun x n ↦ by
      cases n with
      | zero => simp
      | succ m =>
        have hp : forwardPhase w (m + 1) = unitPhase (w m) * forwardPhase w m := by
          simp [forwardPhase, Finset.prod_range_succ, mul_comm]
        simp only [lpForwardWeightedShiftCLM_apply_succ, lpDiagonalLinearIsometryEquiv_apply, hp]
        exact cancel_phase_left (norm_forwardPhase w m)

/-- Unimodular circular symmetry: `T_w` is diagonally unitarily equivalent to `α • T_w` via a
diagonal isometry `D` scaling each coordinate vector unimodularly. -/
theorem lpForwardWeightedShiftCLM_conj_unit (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    {α : ℂ} (hα : ‖α‖ = 1) :
    ∃ D : lp (fun _ : ℕ ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) p,
      (∀ n : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ D.symm (lp.single p n 1) = c • lp.single p n 1) ∧
      D.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((lpForwardWeightedShiftCLM p w hw).comp D.toLinearIsometry.toContinuousLinearMap) =
        α • lpForwardWeightedShiftCLM p w hw :=
  ⟨lpDiagonalLinearIsometryEquiv p (fun n ↦ (α⁻¹) ^ n) (fun _ ↦ by simp [hα]),
    fun n ↦ ⟨((α⁻¹) ^ n)⁻¹, by simp [hα], by
      ext m; by_cases h : m = n <;> simp [h, lp.single_apply]⟩,
    diag_conj_eq p _ _ _ _ (forward_unit_eq p w hw α hα)⟩

/-- Circular symmetry of the operator norm of the resolvent of `lpForwardWeightedShiftCLM`. -/
theorem norm_resolvent_lpForwardWeightedShiftCLM_eq_norm (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (z : ℂ) :
    ‖resolvent (lpForwardWeightedShiftCLM p w hw) z‖ =
      ‖resolvent (lpForwardWeightedShiftCLM p w hw) (‖z‖ : ℂ)‖ :=
  (resolvent_norms_of_diag_unit p _ (fun α n ↦ (α⁻¹) ^ n)
    (fun _ hα _ ↦ by simp [hα]) (forward_unit_eq p w hw) z).1

/-- Circular symmetry of the resolvent norm on `lp.single p n 1` for forward weighted shifts. -/
theorem norm_resolvent_lpForwardWeightedShiftCLM_single_eq_norm (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (z : ℂ) (n : ℕ) :
    ‖resolvent (lpForwardWeightedShiftCLM p w hw) z (lp.single p n 1)‖ =
      ‖resolvent (lpForwardWeightedShiftCLM p w hw) (‖z‖ : ℂ) (lp.single p n 1)‖ :=
  (resolvent_norms_of_diag_unit p _ (fun α k ↦ (α⁻¹) ^ k)
    (fun _ hα _ ↦ by simp [hα]) (forward_unit_eq p w hw) z).2 n

/-- `lpBackwardWeightedShiftCLM` is diagonally unitarily equivalent to the `‖w‖`-weighted shift. -/
theorem lpBackwardWeightedShiftCLM_conj_norm (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) :
    ∃ U : lp (fun _ : ℕ ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) p,
      (∀ n : ℕ, ∃ u : ℂ, ‖u‖ = 1 ∧ U (lp.single p n 1) = u • lp.single p n 1) ∧
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((lpBackwardWeightedShiftCLM p w hw).comp U.toLinearIsometry.toContinuousLinearMap) =
        lpBackwardWeightedShiftCLM p (fun n ↦ (‖w n‖ : ℂ)) (by simpa using hw) :=
  conj_norm_exists p (lpBackwardWeightedShiftCLM p w hw)
    (lpBackwardWeightedShiftCLM p (fun n ↦ (‖w n‖ : ℂ)) (by simpa using hw))
    (backwardPhase w) (norm_backwardPhase w) fun x n ↦ by
      have hp : backwardPhase w (n + 1) = (unitPhase (w (n + 1)))⁻¹ * backwardPhase w n := by
        simp [backwardPhase, Finset.prod_range_succ, mul_comm]
      have hu0 : backwardPhase w n ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_backwardPhase]; exact one_ne_zero)
      simp only [lpBackwardWeightedShiftCLM_apply, lpDiagonalLinearIsometryEquiv_apply, hp]
      calc (backwardPhase w n)⁻¹ * (w (n + 1) * ((unitPhase (w (n + 1)))⁻¹ * backwardPhase w n *
            x (n + 1))) = ((unitPhase (w (n + 1)))⁻¹ * w (n + 1)) *
              ((backwardPhase w n)⁻¹ * backwardPhase w n) * x (n + 1) := by ring
        _ = (‖w (n + 1)‖ : ℂ) * x (n + 1) := by
            rw [inv_unitPhase_mul, inv_mul_cancel₀ hu0, mul_one]

/-- Unimodular circular symmetry: `B_w` is diagonally unitarily equivalent to `α • B_w` via a
diagonal isometry `D` scaling each coordinate vector unimodularly. -/
theorem lpBackwardWeightedShiftCLM_conj_unit (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) {α : ℂ} (hα : ‖α‖ = 1) :
    ∃ D : lp (fun _ : ℕ ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) p,
      (∀ n : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ D.symm (lp.single p n 1) = c • lp.single p n 1) ∧
      D.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((lpBackwardWeightedShiftCLM p w hw).comp D.toLinearIsometry.toContinuousLinearMap) =
        α • lpBackwardWeightedShiftCLM p w hw :=
  ⟨lpDiagonalLinearIsometryEquiv p (fun n ↦ α ^ n) (fun _ ↦ by simp [hα]),
    fun n ↦ ⟨(α ^ n)⁻¹, by simp [hα], by
      ext m; by_cases h : m = n <;> simp [h, lp.single_apply]⟩,
    diag_conj_eq p _ _ _ _ (backward_unit_eq p w hw α hα)⟩

/-- Circular symmetry of the operator norm of the resolvent of `lpBackwardWeightedShiftCLM`. -/
theorem norm_resolvent_lpBackwardWeightedShiftCLM_eq_norm (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (z : ℂ) :
    ‖resolvent (lpBackwardWeightedShiftCLM p w hw) z‖ =
      ‖resolvent (lpBackwardWeightedShiftCLM p w hw) (‖z‖ : ℂ)‖ :=
  (resolvent_norms_of_diag_unit p _ (fun α n ↦ α ^ n)
    (fun _ hα _ ↦ by simp [hα]) (backward_unit_eq p w hw) z).1

/-- Circular symmetry of the resolvent norm on `lp.single p n 1` for backward weighted shifts. -/
theorem norm_resolvent_lpBackwardWeightedShiftCLM_single_eq_norm (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) (z : ℂ) (n : ℕ) :
    ‖resolvent (lpBackwardWeightedShiftCLM p w hw) z (lp.single p n 1)‖ =
      ‖resolvent (lpBackwardWeightedShiftCLM p w hw) (‖z‖ : ℂ) (lp.single p n 1)‖ :=
  (resolvent_norms_of_diag_unit p _ (fun α k ↦ α ^ k)
    (fun _ hα _ ↦ by simp [hα]) (backward_unit_eq p w hw) z).2 n

/-- `lpBilateralWeightedShiftCLM` is diagonally unitarily equivalent to the `‖w‖`-weighted shift. -/
theorem lpBilateralWeightedShiftCLM_conj_norm (w : ℤ → ℂ)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    ∃ U : lp (fun _ : ℤ ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) p,
      (∀ n : ℤ, ∃ u : ℂ, ‖u‖ = 1 ∧ U (lp.single p n 1) = u • lp.single p n 1) ∧
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((lpBilateralWeightedShiftCLM p w hw).comp U.toLinearIsometry.toContinuousLinearMap) =
        lpBilateralWeightedShiftCLM p (fun n ↦ (‖w n‖ : ℂ)) (by simpa using hw) :=
  conj_norm_exists p (lpBilateralWeightedShiftCLM p w hw)
    (lpBilateralWeightedShiftCLM p (fun n ↦ (‖w n‖ : ℂ)) (by simpa using hw))
    (bilateralPhase w) (norm_bilateralPhase w) fun x n ↦ by
      have hrec := bilateralPhase_succ w (n - 1); rw [sub_add_cancel] at hrec
      simp only [lpBilateralWeightedShiftCLM_apply, lpDiagonalLinearIsometryEquiv_apply, hrec]
      exact cancel_phase_left (norm_bilateralPhase w (n - 1))

/-- Unimodular circular symmetry: `S_w` is diagonally unitarily equivalent to `α • S_w` via a
diagonal isometry `D` scaling each coordinate vector unimodularly. -/
theorem lpBilateralWeightedShiftCLM_conj_unit (w : ℤ → ℂ)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) {α : ℂ} (hα : ‖α‖ = 1) :
    ∃ D : lp (fun _ : ℤ ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) p,
      (∀ n : ℤ, ∃ c : ℂ, ‖c‖ = 1 ∧ D.symm (lp.single p n 1) = c • lp.single p n 1) ∧
      D.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((lpBilateralWeightedShiftCLM p w hw).comp D.toLinearIsometry.toContinuousLinearMap) =
        α • lpBilateralWeightedShiftCLM p w hw :=
  ⟨lpDiagonalLinearIsometryEquiv p (fun n : ℤ ↦ (α⁻¹) ^ n) (fun _ ↦ by simp [hα]),
    fun n ↦ ⟨((α⁻¹) ^ n)⁻¹, by simp [hα], by
      ext m; by_cases h : m = n <;> simp [h, lp.single_apply]⟩,
    diag_conj_eq p _ _ _ _ (bilateral_unit_eq p w hw α hα)⟩

/-- Circular symmetry of the operator norm of the resolvent of `lpBilateralWeightedShiftCLM`. -/
theorem norm_resolvent_lpBilateralWeightedShiftCLM_eq_norm (w : ℤ → ℂ)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (z : ℂ) :
    ‖resolvent (lpBilateralWeightedShiftCLM p w hw) z‖ =
      ‖resolvent (lpBilateralWeightedShiftCLM p w hw) (‖z‖ : ℂ)‖ :=
  (resolvent_norms_of_diag_unit p _ (fun α (n : ℤ) ↦ (α⁻¹) ^ n)
    (fun _ hα _ ↦ by simp [hα]) (bilateral_unit_eq p w hw) z).1

/-- Circular symmetry of the resolvent norm on `lp.single p n 1` for bilateral weighted shifts. -/
theorem norm_resolvent_lpBilateralWeightedShiftCLM_single_eq_norm (w : ℤ → ℂ)
    (hw : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (z : ℂ) (n : ℤ) :
    ‖resolvent (lpBilateralWeightedShiftCLM p w hw) z (lp.single p n 1)‖ =
      ‖resolvent (lpBilateralWeightedShiftCLM p w hw) (‖z‖ : ℂ) (lp.single p n 1)‖ :=
  (resolvent_norms_of_diag_unit p _ (fun α (k : ℤ) ↦ (α⁻¹) ^ k)
    (fun _ hα _ ↦ by simp [hα]) (bilateral_unit_eq p w hw) z).2 n
end ComplexCircular

/-- Under `lp.dualEquiv`, `lp.single q i 1` corresponds to `lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i`. -/
theorem dualEquiv_single_eq_evalCLM {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ⊤) (i : ι) :
    lp.dualEquiv 𝕜 ι q p hp (lp.single q i 1) = lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i := by
  ext x; rw [lp.dualEquiv_apply, lp.evalCLM_apply]
  rw [tsum_eq_single i (fun j hji ↦ by simp [lp.single_apply, hji]), lp.single_apply_self, one_mul]

/-- Under `lp.dualEquiv`, `lp.single q 0 1` corresponds to `lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p 0`. -/
theorem dualEquiv_single_zero_eq_evalCLM {𝕜 : Type*} [RCLike 𝕜] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ⊤) :
    lp.dualEquiv 𝕜 ℕ q p hp (lp.single q 0 1) = lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p 0 :=
  dualEquiv_single_eq_evalCLM p q hp 0

/-- The Banach transpose of `lpBackwardWeightedShiftCLM` conjugates via `lp.dualEquiv` to the
forward shift on `ℓ^q` with shifted weights `n ↦ w (n + 1)`. -/
theorem dualEquiv_precomp_lpBackwardWeightedShiftCLM {𝕜 : Type*} [RCLike 𝕜] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ⊤) (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w (n + 1)‖)) :
    (lp.dualEquiv 𝕜 ℕ q p hp).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.precomp 𝕜 (lpBackwardWeightedShiftCLM p w hw)).comp
        (lp.dualEquiv 𝕜 ℕ q p hp).toLinearIsometry.toContinuousLinearMap) =
      lpForwardWeightedShiftCLM q (fun n ↦ w (n + 1)) hw := by
  ext x n; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, lp.dualEquiv_symm_apply,
    ContinuousLinearMap.precomp_apply]; cases n <;> simp

/-- Precomposition (`ContinuousLinearMap.precomp`) preserves the operator norm of the resolvent. -/
theorem norm_resolvent_precomp_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (T : E →L[𝕜] E) (z : 𝕜) :
    ‖resolvent (ContinuousLinearMap.precomp 𝕜 T :
      StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) z‖ = ‖resolvent T z‖ := by
  let A : E →L[𝕜] E := algebraMap 𝕜 (E →L[𝕜] E) z - T
  let preA : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 A
  have hpre : preA = algebraMap 𝕜 (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) z -
      ContinuousLinearMap.precomp 𝕜 T := by
    ext f x; simp [preA, A, ContinuousLinearMap.algebraMap_apply]
  change ‖Ring.inverse _‖ = ‖Ring.inverse A‖; rw [← hpre]; by_cases hz : IsUnit A
  · let u : (E →L[𝕜] E)ˣ := hz.unit; have hu : (u : E →L[𝕜] E) = A := hz.unit_spec
    have hmul : ∀ X Y : E →L[𝕜] E, X * Y = 1 →
        (ContinuousLinearMap.precomp 𝕜 Y : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) *
          ContinuousLinearMap.precomp 𝕜 X = 1 := fun X Y hXY ↦ by
      rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.precomp_comp,
        ← ContinuousLinearMap.mul_def, hXY, ContinuousLinearMap.one_def,
        ContinuousLinearMap.precomp_id]; rfl
    let u' : (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)ˣ :=
      ⟨preA, ContinuousLinearMap.precomp 𝕜 (↑u⁻¹ : E →L[𝕜] E),
        by dsimp [preA]; rw [← hu]; exact hmul _ _ u.inv_mul,
        by dsimp [preA]; rw [← hu]; exact hmul _ _ u.mul_inv⟩
    rw [show Ring.inverse preA = ContinuousLinearMap.precomp 𝕜 (Ring.inverse A) by
      rw [Ring.inverse_unit u', ← hu, Ring.inverse_unit u]; rfl, ContinuousLinearMap.norm_precomp]
  · have hz' : ¬ IsUnit preA := fun h ↦ hz <| ContinuousLinearMap.isUnit_iff_bijective.mpr <|
      (ContinuousLinearMap.bijective_precomp_iff A).mp <|
        ContinuousLinearMap.isUnit_iff_bijective.mp h
    rw [Ring.inverse_non_unit _ hz', Ring.inverse_non_unit _ hz]; simp

end SequenceSpace
