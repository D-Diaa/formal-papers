module

public import PaperLib.Analysis.UnconditionalBasisRigidity.SymmetrizedTsirelson
public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonTightness

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Closed Subspace Embedding of `S(T^{(p)})` into `T^{(p)}` and Non-Minimality of `S(T^{(2)})`

This module establishes the standard Lean axioms Figiel–Johnson–Tzafriri subspace embedding from the
dyadic
symmetrization `SymmetrizedTsirelson 𝕜 p` into `TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`) and the
resulting absence of minimal infinite-dimensional subspaces in `SymmetrizedTsirelson 𝕜 2`:

1. Extracting a normalized block sequence `(w s)` with `‖w s‖_∞ → 0` (directly when
   `liminf ‖y r‖_∞ = 0`, or by grouping flat blocks of length `4 ^ (s + 1)` and normalizing via the
   Ky Fan lower bound when bounded away from zero).
2. Gliding-hump truncation of the dyadic vectors `realToK (dyadicVec (w (s_seq k)))` onto disjoint
   coordinate intervals `[a_cut k, a_cut (k + 1))` in `TsirelsonConvexified 𝕜 p`, giving sequence
   equivalence and a closed subspace isomorphism `N ≃L[𝕜] W`.
3. Specializing to `p = 2` via `TsirelsonConvexified.not_isMinimal_submodule_two` to prove that
   `SymmetrizedTsirelson 𝕜 2` is not minimal and contains no closed infinite-dimensional minimal
   subspace.

## Main declarations

- `SymmetrizedTsirelson.exists_closed_equiv_tsirelsonConvexified_submodule`,
  `SymmetrizedTsirelson.not_isMinimal_submodule_two`,
  `SymmetrizedTsirelson.not_isMinimal_two`
-/

@[expose] public section

noncomputable section

open Finset Filter Function Set Topology
open scoped BigOperators ENNReal NNReal

namespace SymmetrizedTsirelson

section SymmetrizedSubspaceEmbedding

open scoped Tsirelson

private lemma convexENorm_eq_of_norm_eq {𝕜₁ 𝕜₂ : Type*} [SeminormedAddCommGroup 𝕜₁]
    [SeminormedAddCommGroup 𝕜₂] {p : ℝ} [Fact (1 ≤ p)] {x : ℕ → 𝕜₁} {y : ℕ → 𝕜₂}
    (h : ∀ n, ‖x n‖ = ‖y n‖) :
    Tsirelson.convexENorm p x = Tsirelson.convexENorm p y := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hpow : Tsirelson.convexENorm p x ^ p = Tsirelson.convexENorm p y ^ p := by
    rw [Tsirelson.convexENorm_rpow_eq_one, Tsirelson.convexENorm_rpow_eq_one]
    simp_rw [h]
  calc Tsirelson.convexENorm p x
      = (Tsirelson.convexENorm p x ^ p) ^ p⁻¹ := (ENNReal.rpow_rpow_inv hp0.ne' _).symm
    _ = (Tsirelson.convexENorm p y ^ p) ^ p⁻¹ := congrArg (· ^ p⁻¹) hpow
    _ = Tsirelson.convexENorm p y := ENNReal.rpow_rpow_inv hp0.ne' _

private noncomputable def realToK {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (x : TsirelsonConvexified ℝ p) : TsirelsonConvexified 𝕜 p :=
  ⟨fun n ↦ (x n : 𝕜), by
    rw [convexENorm_eq_of_norm_eq (y := ⇑x) fun n ↦ by simp]
    exact x.mem_convex⟩

private lemma realToK_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (x : TsirelsonConvexified ℝ p) (n : ℕ) : realToK (𝕜 := 𝕜) x n = (x n : 𝕜) := rfl

private lemma norm_realToK {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (x : TsirelsonConvexified ℝ p) : ‖realToK (𝕜 := 𝕜) x‖ = ‖x‖ := by
  rw [TsirelsonConvexified.norm_def, TsirelsonConvexified.norm_def]
  exact congrArg ENNReal.toReal (convexENorm_eq_of_norm_eq fun n ↦ by simp [realToK_apply])

private lemma vanishing_block_of_liminf_zero {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → SymmetrizedTsirelson 𝕜 p} (hy_norm : ∀ r, ‖y r‖ = 1)
    (hy_supp : ∀ r j, j ∉ Finset.Icc (pMin r) (qMax r) → y r j = 0)
    (hlim : ∀ (N₀ : ℕ) (ε : ℝ), 0 < ε → ∃ r ≥ N₀, ∀ j, ‖y r j‖ ≤ ε) :
    ∃ (pMin' qMax' : ℕ → ℕ) (w : ℕ → SymmetrizedTsirelson 𝕜 p) (bound : ℕ → ℝ),
      (∀ s, pMin' s ≤ qMax' s ∧ qMax' s < pMin' (s + 1)) ∧
      (∀ s, ‖w s‖ = 1) ∧
      (∀ s j, j ∉ Finset.Icc (pMin' s) (qMax' s) → w s j = 0) ∧
      (∀ s, w s ∈ Submodule.span 𝕜 (Set.range y)) ∧
      (∀ s j, ‖w s j‖ ≤ bound s) ∧
      Tendsto bound atTop (𝓝 0) := by
  classical
  have hp_mono : StrictMono pMin :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  let pick : ∀ s n : ℕ, { r : ℕ // n ≤ r ∧ ∀ j, ‖y r j‖ ≤ (1 / 2 : ℝ) ^ s } := fun s n ↦ by
    have hex := hlim n ((1 / 2 : ℝ) ^ s) (by positivity)
    exact ⟨hex.choose, hex.choose_spec⟩
  let idx : ℕ → ℕ := Nat.rec (pick 0 0).1 fun s prev ↦ (pick (s + 1) (prev + 1)).1
  have hidx_lt : ∀ s, idx s < idx (s + 1) := fun s ↦ by
    have h1 := (pick (s + 1) (idx s + 1)).2.1
    change idx s + 1 ≤ idx (s + 1) at h1
    omega
  refine ⟨fun s ↦ pMin (idx s), fun s ↦ qMax (idx s), fun s ↦ y (idx s),
    fun s ↦ (1 / 2 : ℝ) ^ s, fun s ↦ ⟨(hpq (idx s)).1,
      lt_of_lt_of_le (hpq (idx s)).2 (hp_mono.monotone (Nat.succ_le_of_lt (hidx_lt s)))⟩,
    fun s ↦ hy_norm (idx s), fun s j hj ↦ hy_supp (idx s) j hj,
    fun s ↦ Submodule.subset_span ⟨idx s, rfl⟩,
    fun s j ↦ ?_, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩
  cases s with
  | zero => exact (pick 0 0).2.2 j
  | succ s => exact (pick (s + 1) (idx s + 1)).2.2 j

private lemma symm_norm_flat_block_ge {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → SymmetrizedTsirelson 𝕜 p}
    (hy_supp : ∀ r j, j ∉ Finset.Icc (pMin r) (qMax r) → y r j = 0)
    (F : Finset ℕ) (s : ℕ) (hcard : F.card = 4 ^ (s + 1)) {δ : ℝ} (hδ : 0 < δ)
    (hy_gt : ∀ r ∈ F, ∃ j, δ < ‖y r j‖) :
    (2 : ℝ) ^ (s + 1) * δ ≤ ‖∑ r ∈ F, y r‖ := by
  classical
  have hp_mono : StrictMono pMin :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  have hdisj_Icc {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
      Disjoint (Finset.Icc (pMin r₁) (qMax r₁)) (Finset.Icc (pMin r₂) (qMax r₂)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Icc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hpq r₁).2.trans_le (hp_mono.monotone hlt); omega
    · have := (hpq r₂).2.trans_le (hp_mono.monotone hgt); omega
  let coord (r : ℕ) : ℕ := if h : r ∈ F then (hy_gt r h).choose else 0
  have hcoord_mem {r : ℕ} (hr : r ∈ F) : coord r ∈ Finset.Icc (pMin r) (qMax r) := by
    by_contra hnot
    have hlt := (hy_gt r hr).choose_spec
    have hz : y r (coord r) = 0 := hy_supp r _ hnot
    simp only [coord, hr, ↓reduceDIte] at hz
    rw [hz, norm_zero] at hlt
    linarith
  have hinj : Set.InjOn coord F := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj_Icc hne) (hcoord_mem hr₁) (heq ▸ hcoord_mem hr₂)
  let g : SymmetrizedTsirelson 𝕜 p := ∑ r ∈ F, y r
  have hg_at {r : ℕ} (hr : r ∈ F) : g (coord r) = y r (coord r) := by
    simp only [g, finset_sum_apply]
    rw [Finset.sum_eq_single r (fun r' _ hne ↦ hy_supp r' _ (Finset.disjoint_left.1
      (hdisj_Icc hne.symm) (hcoord_mem hr))) (fun h ↦ absurd hr h)]
  let A : Finset ℕ := F.image coord
  have hAcard : A.card = 4 ^ (s + 1) := (Finset.card_image_of_injOn hinj).trans hcard
  have hky_le : (4 ^ (s + 1) : ℝ≥0∞) * ENNReal.ofReal δ ≤
      Tsirelson.kyFanENorm (4 ^ (s + 1)) ⇑g := by
    have h1 : (4 ^ (s + 1) : ℝ≥0∞) * ENNReal.ofReal δ ≤ ∑ j ∈ A, ‖g j‖ₑ := by
      calc (4 ^ (s + 1) : ℝ≥0∞) * ENNReal.ofReal δ
          = ∑ _ ∈ A, ENNReal.ofReal δ := by simp [hAcard]
        _ ≤ ∑ j ∈ A, ‖g j‖ₑ := Finset.sum_le_sum fun j hj ↦ by
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hj
            rw [← ofReal_norm, hg_at hr]
            have hgt := (hy_gt r hr).choose_spec
            simp only [coord, hr, ↓reduceDIte] at hgt ⊢
            exact ENNReal.ofReal_le_ofReal hgt.le
    rw [Tsirelson.kyFanENorm_def]
    exact h1.trans (le_iSup₂_of_le A hAcard.le le_rfl)
  have hky_lt : Tsirelson.kyFanENorm (4 ^ (s + 1)) ⇑g < ⊤ :=
    Tsirelson.forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top g.mem_symmetrized s
  have hky_real : (4 ^ (s + 1) : ℝ) * δ ≤
      (Tsirelson.kyFanENorm (4 ^ (s + 1)) ⇑g).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono hky_lt.ne hky_le
  have hpow : (2 : ℝ) ^ (s + 1) = (2⁻¹ : ℝ) ^ (s + 1) * (4 ^ (s + 1) : ℝ) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc, ← mul_pow]; norm_num
  have hsymm_ge : (2 : ℝ) ^ (s + 1) * δ ≤ Tsirelson.symmDyadicSeq ⇑g s := by
    rw [Tsirelson.symmDyadicSeq_def, hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hky_real (pow_nonneg (by norm_num) _)
  have hconst_ge1 : 1 ≤ (Tsirelson.symmNormConst p).toReal⁻¹ := by
    have hpos : 0 < (Tsirelson.symmNormConst p).toReal :=
      ENNReal.toReal_pos (Tsirelson.symmNormConst_ne_zero p) (Tsirelson.symmNormConst_ne_top p)
    have hle1 : (Tsirelson.symmNormConst p).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (Tsirelson.symmNormConst_le_one p)
    exact (one_le_inv₀ hpos).2 hle1
  have hdy_ge : (2 : ℝ) ^ (s + 1) * δ ≤ dyadicVec g s := by
    rw [dyadicVec_apply]
    calc (2 : ℝ) ^ (s + 1) * δ = 1 * ((2 : ℝ) ^ (s + 1) * δ) := (one_mul _).symm
      _ ≤ (Tsirelson.symmNormConst p).toReal⁻¹ * Tsirelson.symmDyadicSeq ⇑g s :=
          mul_le_mul hconst_ge1 hsymm_ge (by positivity) (by positivity)
  calc (2 : ℝ) ^ (s + 1) * δ ≤ |dyadicVec g s| := hdy_ge.trans (le_abs_self _)
    _ ≤ ‖dyadicVec g‖ := by
        simpa only [Real.norm_eq_abs] using TsirelsonConvexified.coord_norm_le_norm (dyadicVec g) s
    _ = ‖g‖ := norm_dyadicVec g

private lemma vanishing_block_of_pos_inf {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → SymmetrizedTsirelson 𝕜 p} (hy_norm : ∀ r, ‖y r‖ = 1)
    (hy_supp : ∀ r j, j ∉ Finset.Icc (pMin r) (qMax r) → y r j = 0)
    (N₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) (hy_gt : ∀ r ≥ N₀, ∃ j, δ < ‖y r j‖) :
    ∃ (pMin' qMax' : ℕ → ℕ) (w : ℕ → SymmetrizedTsirelson 𝕜 p) (bound : ℕ → ℝ),
      (∀ s, pMin' s ≤ qMax' s ∧ qMax' s < pMin' (s + 1)) ∧
      (∀ s, ‖w s‖ = 1) ∧
      (∀ s j, j ∉ Finset.Icc (pMin' s) (qMax' s) → w s j = 0) ∧
      (∀ s, w s ∈ Submodule.span 𝕜 (Set.range y)) ∧
      (∀ s j, ‖w s j‖ ≤ bound s) ∧
      Tendsto bound atTop (𝓝 0) := by
  classical
  have hp_mono : StrictMono pMin :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  have hq_mono : StrictMono qMax :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_lt_of_le (hpq r).2 (hpq (r + 1)).1
  let start : ℕ → ℕ := fun s ↦ N₀ + ∑ t ∈ Finset.range s, 4 ^ (t + 1)
  have hstart_succ (s : ℕ) : start (s + 1) = start s + 4 ^ (s + 1) := by
    simp [start, Finset.sum_range_succ, add_assoc]
  have hstart_lt (s : ℕ) : start s < start (s + 1) := by
    rw [hstart_succ]; exact Nat.lt_add_of_pos_right (pow_pos (by decide) _)
  let F : ℕ → Finset ℕ := fun s ↦ Finset.Ico (start s) (start (s + 1))
  let g : ℕ → SymmetrizedTsirelson 𝕜 p := fun s ↦ ∑ r ∈ F s, y r
  have hg_ge (s : ℕ) : (2 : ℝ) ^ (s + 1) * δ ≤ ‖g s‖ :=
    symm_norm_flat_block_ge hpq hy_supp (F s) s
      (by simp [F, Nat.card_Ico, hstart_succ]) hδ fun r hr ↦
      hy_gt r ((Nat.le_add_right N₀ _).trans (Finset.mem_Ico.1 hr).1)
  have hg_pos (s : ℕ) : 0 < ‖g s‖ := lt_of_lt_of_le (by positivity) (hg_ge s)
  let pMin' : ℕ → ℕ := fun s ↦ pMin (start s)
  let qMax' : ℕ → ℕ := fun s ↦ qMax (start (s + 1) - 1)
  let w : ℕ → SymmetrizedTsirelson 𝕜 p := fun s ↦ ((‖g s‖ : ℝ) : 𝕜)⁻¹ • g s
  let bound : ℕ → ℝ := fun s ↦ 2 / ((2 : ℝ) ^ (s + 1) * δ)
  have hpq' (s : ℕ) : pMin' s ≤ qMax' s ∧ qMax' s < pMin' (s + 1) := by
    have hlt := hstart_lt s
    exact ⟨(hpq (start s)).1.trans (hq_mono.monotone (by omega)),
      by simpa [qMax', pMin', show start (s + 1) - 1 + 1 = start (s + 1) by omega] using
        (hpq (start (s + 1) - 1)).2⟩
  have hw_supp (s j : ℕ) (hj : j ∉ Finset.Icc (pMin' s) (qMax' s)) : w s j = 0 := by
    have hg0 : g s j = 0 := by
      simp only [g, finset_sum_apply]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      refine hy_supp r j fun hmem ↦ hj (Finset.mem_Icc.2 ⟨?_, ?_⟩)
      · exact (hp_mono.monotone hr.1).trans (Finset.mem_Icc.1 hmem).1
      · exact (Finset.mem_Icc.1 hmem).2.trans (hq_mono.monotone (by omega))
    simp [w, hg0]
  have hw_norm (s : ℕ) : ‖w s‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hg_pos s),
      inv_mul_cancel₀ (hg_pos s).ne']
  have hw_span (s : ℕ) : w s ∈ Submodule.span 𝕜 (Set.range y) :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ Submodule.subset_span ⟨r, rfl⟩)
  have hdisj_Icc {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
      Disjoint (Finset.Icc (pMin r₁) (qMax r₁)) (Finset.Icc (pMin r₂) (qMax r₂)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Icc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hpq r₁).2.trans_le (hp_mono.monotone hlt); omega
    · have := (hpq r₂).2.trans_le (hp_mono.monotone hgt); omega
  have hg_coord_le (s j : ℕ) : ‖g s j‖ ≤ 2 := by
    by_cases hex : ∃ r₀ ∈ F s, j ∈ Finset.Icc (pMin r₀) (qMax r₀)
    · obtain ⟨r₀, hr₀, hj₀⟩ := hex
      have hval : g s j = y r₀ j := by
        simp only [g, finset_sum_apply]
        exact Finset.sum_eq_single r₀
          (fun r' _ hne ↦ hy_supp r' j (Finset.disjoint_left.1 (hdisj_Icc hne.symm) hj₀))
          fun h ↦ absurd hr₀ h
      rw [hval]
      simpa [hy_norm r₀] using coord_norm_le_two_mul_norm (y r₀) j
    · push Not at hex
      have h0 : g s j = 0 := by
        simp only [g, finset_sum_apply]
        exact Finset.sum_eq_zero fun r hr ↦ hy_supp r j (hex r hr)
      rw [h0, norm_zero]; norm_num
  have hw_bound (s j : ℕ) : ‖w s j‖ ≤ bound s := by
    calc ‖w s j‖ = ‖g s‖⁻¹ * ‖g s j‖ := by
          rw [smul_apply, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hg_pos s)]
      _ ≤ ((2 : ℝ) ^ (s + 1) * δ)⁻¹ * 2 :=
          mul_le_mul (inv_anti₀ (by positivity) (hg_ge s)) (hg_coord_le s j)
            (norm_nonneg _) (by positivity)
      _ = bound s := by ring
  have htend : Tendsto bound atTop (𝓝 0) := by
    have heq : bound = fun s ↦ (2 / δ) * (1 / 2 : ℝ) ^ (s + 1) := by
      ext s; dsimp [bound]; rw [one_div, inv_pow, pow_succ]; field_simp [hδ.ne']
    rw [heq]
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1))
  exact ⟨pMin', qMax', w, bound, hpq', hw_norm, hw_supp, hw_span, hw_bound, htend⟩

private lemma exists_vanishing_block_of_normalized {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → SymmetrizedTsirelson 𝕜 p} (hy_norm : ∀ r, ‖y r‖ = 1)
    (hy_supp : ∀ r j, j ∉ Finset.Icc (pMin r) (qMax r) → y r j = 0) :
    ∃ (pMin' qMax' : ℕ → ℕ) (w : ℕ → SymmetrizedTsirelson 𝕜 p) (bound : ℕ → ℝ),
      (∀ s, pMin' s ≤ qMax' s ∧ qMax' s < pMin' (s + 1)) ∧
      (∀ s, ‖w s‖ = 1) ∧
      (∀ s j, j ∉ Finset.Icc (pMin' s) (qMax' s) → w s j = 0) ∧
      (∀ s, w s ∈ Submodule.span 𝕜 (Set.range y)) ∧
      (∀ s j, ‖w s j‖ ≤ bound s) ∧
      Tendsto bound atTop (𝓝 0) := by
  by_cases hlim : ∀ (N₀ : ℕ) (ε : ℝ), 0 < ε → ∃ r ≥ N₀, ∀ j, ‖y r j‖ ≤ ε
  · exact vanishing_block_of_liminf_zero hpq hy_norm hy_supp hlim
  · push Not at hlim
    obtain ⟨N₀, δ, hδ, hy_gt⟩ := hlim
    exact vanishing_block_of_pos_inf hpq hy_norm hy_supp N₀ hδ hy_gt

private lemma gliding_hump_step {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    {w : ℕ → SymmetrizedTsirelson 𝕜 p} {bound : ℕ → ℝ}
    (hw_bound : ∀ s j, ‖w s j‖ ≤ bound s) (hbound : Tendsto bound atTop (𝓝 0))
    (k sMin a_k : ℕ) :
    ∃ s_next a_next : ℕ, sMin ≤ s_next ∧ a_k < a_next ∧
      ‖realToK (𝕜 := 𝕜) (dyadicVec (w s_next)) -
        (TsirelsonConvexified.unconditionalBasis 𝕜 p).proj (Finset.Ico a_k a_next)
          (realToK (𝕜 := 𝕜) (dyadicVec (w s_next)))‖ < (1 / 2 : ℝ) ^ (k + 3) := by
  let b := TsirelsonConvexified.unconditionalBasis 𝕜 p
  let v : ℕ → TsirelsonConvexified 𝕜 p := fun s ↦ realToK (𝕜 := 𝕜) (dyadicVec (w s))
  let C₀ : ℝ :=
    (Tsirelson.symmNormConst p).toReal⁻¹ * ∑ n ∈ Finset.range a_k, (2 : ℝ) ^ (n + 1)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by norm_num) _)
  have htend : Tendsto (fun s ↦ (C₀ + 1) * bound s) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hbound
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 htend ((1 / 2 : ℝ) ^ (k + 4)) (by positivity)
  let s_next := max sMin S₀
  have hhead : ‖b.proj (Finset.range a_k) (v s_next)‖ < (1 / 2 : ℝ) ^ (k + 4) := by
    have hnorm_sum : ‖b.proj (Finset.range a_k) (v s_next)‖ ≤
        ∑ n ∈ Finset.range a_k, ‖v s_next n‖ := by
      rw [GeneralSchauderBasis.proj_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      simp only [norm_smul, b, TsirelsonConvexified.unconditionalBasis_coord,
        TsirelsonConvexified.coordCLM_apply, TsirelsonConvexified.unconditionalBasis_apply,
        TsirelsonConvexified.norm_basisVec, mul_one, le_rfl]
    have hle_bound : ∑ n ∈ Finset.range a_k, ‖v s_next n‖ ≤ C₀ * bound s_next := by
      calc ∑ n ∈ Finset.range a_k, ‖v s_next n‖
          = ∑ n ∈ Finset.range a_k, dyadicVec (w s_next) n :=
            Finset.sum_congr rfl fun n _ ↦ by
              rw [realToK_apply, RCLike.norm_ofReal, abs_of_nonneg (dyadicVec_nonneg _ _)]
        _ ≤ ∑ n ∈ Finset.range a_k,
              (Tsirelson.symmNormConst p).toReal⁻¹ * (2 : ℝ) ^ (n + 1) * bound s_next :=
            Finset.sum_le_sum fun n _ ↦ dyadicVec_le_of_norm_le _ (hw_bound s_next) n
        _ = C₀ * bound s_next := by simp [C₀, ← Finset.sum_mul, ← Finset.mul_sum]
    have hbound_nn : 0 ≤ bound s_next := (norm_nonneg (w s_next 0)).trans (hw_bound s_next 0)
    have hlt := hS₀ s_next (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith) hbound_nn)] at hlt
    exact (hnorm_sum.trans hle_bound).trans_lt (lt_of_le_of_lt (by nlinarith) hlt)
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.1
    (b.toSchauderBasis.tendsto_proj (v s_next)) ((1 / 2 : ℝ) ^ (k + 4)) (by positivity)
  let a_next := max (a_k + 1) M₁
  have hlt_a : a_k < a_next := lt_of_lt_of_le (Nat.lt_succ_self a_k) (le_max_left _ _)
  have hsplit : b.proj (Finset.range a_next) (v s_next) =
      b.proj (Finset.range a_k) (v s_next) + b.proj (Finset.Ico a_k a_next) (v s_next) := by
    simp only [GeneralSchauderBasis.proj_apply]
    have hunion : Finset.range a_next = Finset.range a_k ∪ Finset.Ico a_k a_next := by
      ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a_k) (Finset.Ico a_k a_next) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hunion, Finset.sum_union hdisj]
  have htail : ‖v s_next - b.proj (Finset.range a_next) (v s_next)‖ < (1 / 2 : ℝ) ^ (k + 4) := by
    have hdist := hM₁ a_next (le_max_right _ _)
    simpa only [dist_eq_norm, norm_sub_rev, UnconditionalSchauderBasis.toSchauderBasis_proj]
      using hdist
  have hpow_eq : (1 / 2 : ℝ) ^ (k + 4) + (1 / 2 : ℝ) ^ (k + 4) = (1 / 2 : ℝ) ^ (k + 3) := by ring
  refine ⟨s_next, a_next, le_max_left _ _, hlt_a, ?_⟩
  rw [show v s_next - b.proj (Finset.Ico a_k a_next) (v s_next) =
      (v s_next - b.proj (Finset.range a_next) (v s_next)) +
        b.proj (Finset.range a_k) (v s_next) by rw [hsplit]; abel]
  exact ((norm_add_le _ _).trans_lt (add_lt_add htail hhead)).trans_eq hpow_eq

private lemma exists_gliding_hump_seq {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    {w : ℕ → SymmetrizedTsirelson 𝕜 p} {bound : ℕ → ℝ}
    (hw_bound : ∀ s j, ‖w s j‖ ≤ bound s) (hbound : Tendsto bound atTop (𝓝 0)) :
    ∃ (s_seq a_cut : ℕ → ℕ) (u : ℕ → TsirelsonConvexified 𝕜 p),
      StrictMono s_seq ∧ StrictMono a_cut ∧
      (∀ k, u k = (TsirelsonConvexified.unconditionalBasis 𝕜 p).proj
        (Finset.Ico (a_cut k) (a_cut (k + 1))) (realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k))))) ∧
      (∀ k, ‖realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k))) - u k‖ < (1 / 2 : ℝ) ^ (k + 3)) := by
  classical
  let pick : ∀ k sMin a_k : ℕ, { q : ℕ × ℕ // sMin ≤ q.1 ∧ a_k < q.2 ∧
      ‖realToK (𝕜 := 𝕜) (dyadicVec (w q.1)) -
        (TsirelsonConvexified.unconditionalBasis 𝕜 p).proj (Finset.Ico a_k q.2)
          (realToK (𝕜 := 𝕜) (dyadicVec (w q.1)))‖ < (1 / 2 : ℝ) ^ (k + 3) } :=
    fun k sMin a_k ↦ by
      have hex := gliding_hump_step (𝕜 := 𝕜) hw_bound hbound k sMin a_k
      exact ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec⟩
  let state : ℕ → ℕ × ℕ :=
    Nat.rec ((pick 0 0 0).1) fun k prev ↦ (pick (k + 1) (prev.1 + 1) prev.2).1
  let s_seq : ℕ → ℕ := fun k ↦ (state k).1
  let a_cut : ℕ → ℕ := Nat.rec 0 fun k _ ↦ (state k).2
  have hs_mono : StrictMono s_seq := strictMono_nat_of_lt_succ fun k ↦ by
    have hge := (pick (k + 1) ((state k).1 + 1) (state k).2).2.1
    change (state k).1 + 1 ≤ (state (k + 1)).1 at hge
    dsimp [s_seq]; omega
  have ha_mono : StrictMono a_cut := strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero => exact (pick 0 0 0).2.2.1
    | succ r => exact (pick (r + 1) ((state r).1 + 1) (state r).2).2.2.1
  refine ⟨s_seq, a_cut, fun k ↦ (TsirelsonConvexified.unconditionalBasis 𝕜 p).proj
      (Finset.Ico (a_cut k) (a_cut (k + 1))) (realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k)))),
    hs_mono, ha_mono, fun _ ↦ rfl, fun k ↦ ?_⟩
  cases k with
  | zero => exact (pick 0 0 0).2.2.2
  | succ r => exact (pick (r + 1) ((state r).1 + 1) (state r).2).2.2.2

private lemma sum_half_pow_add_three_le_quarter (K : Finset ℕ) :
    ∑ k ∈ K, (1 / 2 : ℝ) ^ (k + 3) ≤ 1 / 4 := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) (1 / 4 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
      ((1 / 2 : ℝ) ^ 3) using 1
    · ext k; ring
    · norm_num
  exact sum_le_hasSum K (fun _ _ ↦ by positivity) hgeom

private lemma dyadicVec_finset_sum_smul_le {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    (K : Finset ℕ) (c : ℕ → 𝕜) (f : ℕ → SymmetrizedTsirelson 𝕜 p) (n : ℕ) :
    dyadicVec (∑ k ∈ K, c k • f k) n ≤ (∑ k ∈ K, ‖c k‖ • dyadicVec (f k)) n := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, TsirelsonConvexified.zero_apply, dyadicVec_apply,
      show ⇑(0 : SymmetrizedTsirelson 𝕜 p) = 0 from rfl, Tsirelson.symmDyadicSeq_zero,
      Pi.zero_apply, mul_zero]
  | insert k K hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, TsirelsonConvexified.add_apply,
      TsirelsonConvexified.smul_apply, ← dyadicVec_smul (c k) (f k) n]
    exact (dyadicVec_add_le _ _ n).trans (add_le_add le_rfl ih)

private lemma areEquivalentSeq_of_gliding_hump {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    {pMin' qMax' : ℕ → ℕ} (hpq' : ∀ s, pMin' s ≤ qMax' s ∧ qMax' s < pMin' (s + 1))
    {w : ℕ → SymmetrizedTsirelson 𝕜 p} (hw_norm : ∀ s, ‖w s‖ = 1)
    (hw_supp : ∀ s j, j ∉ Finset.Icc (pMin' s) (qMax' s) → w s j = 0)
    {s_seq a_cut : ℕ → ℕ} {u : ℕ → TsirelsonConvexified 𝕜 p}
    (hs_mono : StrictMono s_seq) (ha_mono : StrictMono a_cut)
    (hu_eq : ∀ k, u k = (TsirelsonConvexified.unconditionalBasis 𝕜 p).proj
      (Finset.Ico (a_cut k) (a_cut (k + 1))) (realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k)))))
    (hu_close :
      ∀ k, ‖realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k))) - u k‖ < (1 / 2 : ℝ) ^ (k + 3)) :
    NormedSpace.AreEquivalentSeq 𝕜 (fun k ↦ w (s_seq k)) u := by
  classical
  have hp_mono' : StrictMono pMin' :=
    strictMono_nat_of_lt_succ fun s ↦ lt_of_le_of_lt (hpq' s).1 (hpq' s).2
  have hdisj_w {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
      Disjoint (Finset.Icc (pMin' (s_seq k₁)) (qMax' (s_seq k₁)))
        (Finset.Icc (pMin' (s_seq k₂)) (qMax' (s_seq k₂))) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Icc] at h1 h2
    have hsne : s_seq k₁ ≠ s_seq k₂ := hs_mono.injective.ne hne
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · have := (hpq' (s_seq k₁)).2.trans_le (hp_mono'.monotone hlt); omega
    · have := (hpq' (s_seq k₂)).2.trans_le (hp_mono'.monotone hgt); omega
  have hdisj_u {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
      Disjoint (Finset.Ico (a_cut k₁) (a_cut (k₁ + 1)))
        (Finset.Ico (a_cut k₂) (a_cut (k₂ + 1))) := by
    rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := ha_mono.monotone (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one] at hle; omega
    · have hle := ha_mono.monotone (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_eq_add_one] at hle; omega
  have hu_coord (k n : ℕ) :
      u k n = if n ∈ Finset.Ico (a_cut k) (a_cut (k + 1)) then
        ((dyadicVec (w (s_seq k)) n : ℝ) : 𝕜) else 0 := by
    rw [hu_eq k, TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
    rfl
  rw [NormedSpace.areEquivalentSeq_iff_exists_norm_sum_bounds]
  refine ⟨3 / 4, by norm_num, 1, zero_lt_one, fun K c ↦ ?_⟩
  let x : SymmetrizedTsirelson 𝕜 p := ∑ k ∈ K, c k • w (s_seq k)
  let U : TsirelsonConvexified 𝕜 p := ∑ k ∈ K, c k • u k
  have hupp : ‖U‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← norm_dyadicVec x, ← norm_realToK (𝕜 := 𝕜) (dyadicVec x)]
    refine TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ ?_
    rw [realToK_apply, RCLike.norm_ofReal, abs_of_nonneg (dyadicVec_nonneg x n)]
    by_cases hex : ∃ k₀ ∈ K, n ∈ Finset.Ico (a_cut k₀) (a_cut (k₀ + 1))
    · obtain ⟨k₀, hk₀, hn₀⟩ := hex
      have hU_at : U n = c k₀ * (dyadicVec (w (s_seq k₀)) n : 𝕜) := by
        simp only [U, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
        rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
          have hnot := Finset.disjoint_left.1 (hdisj_u hne.symm) hn₀
          simp only [hu_coord, hnot, ↓reduceIte, mul_zero])
          (fun h ↦ absurd hk₀ h)]
        simp only [hu_coord, hn₀, ↓reduceIte]
      rw [hU_at, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (dyadicVec_nonneg _ n),
        ← dyadicVec_smul (c k₀) (w (s_seq k₀)) n]
      refine dyadicVec_mono (fun j ↦ ?_) n
      by_cases hj : j ∈ Finset.Icc (pMin' (s_seq k₀)) (qMax' (s_seq k₀))
      · have hx_at : x j = c k₀ * w (s_seq k₀) j := by
          simp only [x, finset_sum_apply, smul_apply]
          exact Finset.sum_eq_single k₀ (fun k _ hne ↦ by
            rw [hw_supp _ j (Finset.disjoint_left.1 (hdisj_w hne.symm) hj), mul_zero])
            (fun h ↦ absurd hk₀ h)
        rw [smul_apply, hx_at]
      · simp [smul_apply, hw_supp _ j hj]
    · push Not at hex
      have hU0 : U n = 0 := by
        simp only [U, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
        exact Finset.sum_eq_zero fun k hk ↦ by
          simp only [hu_coord, hex k hk, ↓reduceIte, mul_zero]
      rw [hU0, norm_zero]; exact dyadicVec_nonneg x n
  have hlow : (3 / 4 : ℝ) * ‖x‖ ≤ ‖U‖ := by
    let uR : ℕ → TsirelsonConvexified ℝ p := fun k ↦
      (TsirelsonConvexified.unconditionalBasis ℝ p).proj (Finset.Ico (a_cut k) (a_cut (k + 1)))
        (dyadicVec (w (s_seq k)))
    have huR_eq (k n : ℕ) : uR k n = if n ∈ Finset.Ico (a_cut k) (a_cut (k + 1)) then
        dyadicVec (w (s_seq k)) n else 0 := by
      dsimp only [uR]
      rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
    have hreal_U : ‖∑ k ∈ K, ‖c k‖ • uR k‖ = ‖U‖ := by
      rw [TsirelsonConvexified.norm_def, TsirelsonConvexified.norm_def]
      refine congrArg ENNReal.toReal (convexENorm_eq_of_norm_eq fun n ↦ ?_)
      by_cases hex : ∃ k₀ ∈ K, n ∈ Finset.Ico (a_cut k₀) (a_cut (k₀ + 1))
      · obtain ⟨k₀, hk₀, hn₀⟩ := hex
        have hL : (∑ k ∈ K, ‖c k‖ • uR k) n = ‖c k₀‖ * dyadicVec (w (s_seq k₀)) n := by
          simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
          rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
            have hnot := Finset.disjoint_left.1 (hdisj_u hne.symm) hn₀
            simp only [huR_eq, hnot, ↓reduceIte, mul_zero])
            (fun h ↦ absurd hk₀ h)]
          simp only [huR_eq, hn₀, ↓reduceIte]
        have hR : U n = c k₀ * (dyadicVec (w (s_seq k₀)) n : 𝕜) := by
          simp only [U, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
          rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
            have hnot := Finset.disjoint_left.1 (hdisj_u hne.symm) hn₀
            simp only [hu_coord, hnot, ↓reduceIte, mul_zero])
            (fun h ↦ absurd hk₀ h)]
          simp only [hu_coord, hn₀, ↓reduceIte]
        rw [hL, hR, norm_mul, norm_mul, norm_norm, RCLike.norm_ofReal,
          Real.norm_of_nonneg (dyadicVec_nonneg _ n), abs_of_nonneg (dyadicVec_nonneg _ n)]
      · push Not at hex
        have hL : (∑ k ∈ K, ‖c k‖ • uR k) n = 0 := by
          simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
          exact Finset.sum_eq_zero fun k hk ↦ by
            simp only [huR_eq, hex k hk, ↓reduceIte, mul_zero]
        have hR : U n = 0 := by
          simp only [U, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
          exact Finset.sum_eq_zero fun k hk ↦ by
            simp only [hu_coord, hex k hk, ↓reduceIte, mul_zero]
        rw [hL, hR, norm_zero, norm_zero]
    have hcoeff_le (k : ℕ) (hk : k ∈ K) : ‖c k‖ ≤ (4 / 3 : ℝ) * ‖U‖ := by
      have huk_ge : (3 / 4 : ℝ) ≤ ‖u k‖ := by
        have hv1 : ‖realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k)))‖ = 1 := by
          rw [norm_realToK, norm_dyadicVec, hw_norm]
        have hlt : ‖realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k))) - u k‖ ≤ (1 / 4 : ℝ) :=
          ((hu_close k).le.trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ k + 3))).trans_eq
            (by norm_num : (1 / 2 : ℝ) ^ 2 = 1 / 4)
        linarith [norm_le_norm_sub_add (realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k)))) (u k)]
      have hcuk : ‖c k • u k‖ ≤ ‖U‖ := by
        refine TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ ?_
        by_cases hn : n ∈ Finset.Ico (a_cut k) (a_cut (k + 1))
        · have hU_at : U n = (c k • u k) n := by
            simp only [U, TsirelsonConvexified.finset_sum_apply]
            exact Finset.sum_eq_single k (fun r _ hne ↦ by
              simp [TsirelsonConvexified.smul_apply, hu_coord,
                Finset.disjoint_left.1 (hdisj_u hne.symm) hn]) (fun h ↦ absurd hk h)
          rw [hU_at]
        · simp [TsirelsonConvexified.smul_apply, hu_coord, hn]
      rw [norm_smul] at hcuk
      linarith [mul_le_mul_of_nonneg_left huk_ge (norm_nonneg (c k))]
    have huR_close (k : ℕ) : ‖dyadicVec (w (s_seq k)) - uR k‖ < (1 / 2 : ℝ) ^ (k + 3) := by
      have heq : realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k)) - uR k) =
          realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k))) - u k := by
        ext n; simp [realToK_apply, hu_coord, huR_eq]; split_ifs <;> simp
      rw [← norm_realToK (𝕜 := 𝕜), heq]; exact hu_close k
    have hx_le : ‖x‖ ≤ (4 / 3 : ℝ) * ‖U‖ := by
      calc ‖x‖ = ‖dyadicVec x‖ := (norm_dyadicVec x).symm
        _ ≤ ‖∑ k ∈ K, ‖c k‖ • dyadicVec (w (s_seq k))‖ :=
            TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ by
              have hnn1 : 0 ≤ dyadicVec x n := dyadicVec_nonneg x n
              have hnn2 : 0 ≤ (∑ k ∈ K, ‖c k‖ • dyadicVec (w (s_seq k))) n := by
                simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
                exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (dyadicVec_nonneg _ n)
              rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
              exact dyadicVec_finset_sum_smul_le K c (fun k ↦ w (s_seq k)) n
        _ = ‖(∑ k ∈ K, ‖c k‖ • uR k) +
              ∑ k ∈ K, ‖c k‖ • (dyadicVec (w (s_seq k)) - uR k)‖ := by
            congr 1; simp only [smul_sub, Finset.sum_sub_distrib]; abel
        _ ≤ ‖∑ k ∈ K, ‖c k‖ • uR k‖ +
              ∑ k ∈ K, ‖‖c k‖ • (dyadicVec (w (s_seq k)) - uR k)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ ‖U‖ + ∑ k ∈ K, ((4 / 3 : ℝ) * ‖U‖) * (1 / 2 : ℝ) ^ (k + 3) := by
            rw [hreal_U]; refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
            exact mul_le_mul (hcoeff_le k hk) (huR_close k).le (norm_nonneg _) (by positivity)
        _ = ‖U‖ + ((4 / 3 : ℝ) * ‖U‖) * ∑ k ∈ K, (1 / 2 : ℝ) ^ (k + 3) := by
            rw [Finset.mul_sum]
        _ ≤ ‖U‖ + ((4 / 3 : ℝ) * ‖U‖) * (1 / 4 : ℝ) := by
            gcongr; exact sum_half_pow_add_three_le_quarter K
        _ = (4 / 3 : ℝ) * ‖U‖ := by ring
    linarith
  exact ⟨hlow, hupp⟩

private lemma ico_proj_idempotent {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) (s : Finset ℕ) (x : X) :
    b.proj s (b.proj s x) = b.proj s x := by
  simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [b.ortho, hri]) (fun h ↦ absurd hi h)]
  simp [b.ortho]

private def symmComapEquiv {𝕜 Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {U V : Submodule 𝕜 Z} (h : U ≤ V) :
    U ≃L[𝕜] U.comap V.subtype where
  toLinearEquiv :=
    { toFun := fun y ↦ ⟨⟨y.1, h y.2⟩, y.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  continuous_toFun := (continuous_subtype_val.subtype_mk fun y ↦ h y.2).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def symmMapEquiv {𝕜 Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (U : Submodule 𝕜 Z) (V : Submodule 𝕜 U) :
    V ≃L[𝕜] V.map U.subtype :=
  have hmemU (x : V.map U.subtype) : x.1 ∈ U := by
    obtain ⟨u, _, hu⟩ := x.2
    exact hu ▸ u.2
  have hmemV (x : V.map U.subtype) : (⟨x.1, hmemU x⟩ : U) ∈ V := by
    obtain ⟨u, hu, hux⟩ := x.2
    exact (Subtype.ext hux.symm : (⟨x.1, hmemU x⟩ : U) = u) ▸ hu
  { toLinearEquiv :=
      { toFun := fun v ↦ ⟨v.1.1, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, hmemU x⟩, hmemV x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk hmemU).subtype_mk hmemV }

/-- Every closed infinite-dimensional subspace `Y` of `SymmetrizedTsirelson 𝕜 p` (`1 ≤ p < ∞`)
contains a closed infinite-dimensional subspace `N ≤ Y` topologically `𝕜`-linearly isomorphic
to a closed infinite-dimensional subspace `W` of `TsirelsonConvexified 𝕜 p`. -/
theorem exists_closed_equiv_tsirelsonConvexified_submodule {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    [Fact (1 ≤ p)] {Y : Submodule 𝕜 (SymmetrizedTsirelson 𝕜 p)}
    (hY_closed : IsClosed (Y : Set (SymmetrizedTsirelson 𝕜 p))) (hY_inf : ¬ Module.Finite 𝕜 Y) :
    ∃ (N : Submodule 𝕜 (SymmetrizedTsirelson 𝕜 p)) (W : Submodule 𝕜 (TsirelsonConvexified 𝕜 p)),
      N ≤ Y ∧ IsClosed (N : Set (SymmetrizedTsirelson 𝕜 p)) ∧ ¬ Module.Finite 𝕜 N ∧
      IsClosed (W : Set (TsirelsonConvexified 𝕜 p)) ∧ ¬ Module.Finite 𝕜 W ∧
      Nonempty (N ≃L[𝕜] W) := by
  classical
  obtain ⟨pMin, qMax, y, N₁, hpq, hy_norm, _, hy_supp_coord, hN₁Y, _, _, ⟨eYN₁⟩⟩ :=
    (unconditionalBasis 𝕜 p).exists_normalized_block_equiv_submodule hY_closed hY_inf
  have hy_supp : ∀ r j, j ∉ Finset.Icc (pMin r) (qMax r) → y r j = 0 := fun r j hj ↦ by
    simpa [coordCLM_apply] using hy_supp_coord r j hj
  obtain ⟨pMin', qMax', w, bound, hpq', hw_norm, hw_supp, hw_span, hw_bound, hbound⟩ :=
    exists_vanishing_block_of_normalized hpq hy_norm hy_supp
  obtain ⟨s_seq, a_cut, u, hs_mono, ha_mono, hu_eq, hu_close⟩ :=
    exists_gliding_hump_seq (𝕜 := 𝕜) hw_bound hbound
  have heq := areEquivalentSeq_of_gliding_hump hpq' hw_norm hw_supp hs_mono ha_mono hu_eq hu_close
  let N₀ : Submodule 𝕜 (SymmetrizedTsirelson 𝕜 p) :=
    (Submodule.span 𝕜 (Set.range fun k ↦ w (s_seq k))).topologicalClosure
  let W : Submodule 𝕜 (TsirelsonConvexified 𝕜 p) :=
    (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  let Sy : Submodule 𝕜 (SymmetrizedTsirelson 𝕜 p) :=
    (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  have hN₀_le : N₀ ≤ Sy := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.le_topologicalClosure _ (hw_span _)))
    (Submodule.isClosed_topologicalClosure _)
  let U : Submodule 𝕜 Sy := N₀.comap Sy.subtype
  let V : Submodule 𝕜 N₁ := U.map (eYN₁ : Sy →ₗ[𝕜] N₁)
  let N : Submodule 𝕜 (SymmetrizedTsirelson 𝕜 p) := V.map N₁.subtype
  have hN_le : N ≤ Y := fun _ ⟨z, _, hz⟩ ↦ hN₁Y (hz ▸ z.2)
  let eUV : U ≃L[𝕜] V :=
    { toLinearEquiv := eYN₁.toLinearEquiv.submoduleMap U
      continuous_toFun := (eYN₁.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eYN₁.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let eWN : W ≃L[𝕜] N :=
    heq.symm.continuousLinearEquiv.trans
      ((symmComapEquiv hN₀_le).trans (eUV.trans (symmMapEquiv N₁ V)))
  have hW_closed : IsClosed (W : Set (TsirelsonConvexified 𝕜 p)) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let uEquiv : W ≃ᵤ N :=
    { toEquiv := eWN.toLinearEquiv.toEquiv
      uniformContinuous_toFun := eWN.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := eWN.symm.toContinuousLinearMap.uniformContinuous }
  have : CompleteSpace N := uEquiv.completeSpace_iff.mp inferInstance
  have hN_closed : IsClosed (N : Set (SymmetrizedTsirelson 𝕜 p)) :=
    (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  have hIco_disj : Pairwise fun r k ↦
      Disjoint (Finset.Ico (a_cut r) (a_cut (r + 1))) (Finset.Ico (a_cut k) (a_cut (k + 1))) :=
    fun r k hrk ↦ by
      dsimp only
      rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Ico] at h1 h2
      rcases lt_or_gt_of_ne hrk with hlt | hgt
      · have hle := ha_mono.monotone (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_eq_add_one] at hle; omega
      · have hle := ha_mono.monotone (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_eq_add_one] at hle; omega
  have hu_ne (k : ℕ) : u k ≠ 0 := fun h0 ↦ by
    have hv1 : ‖realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k)))‖ = 1 := by
      rw [norm_realToK, norm_dyadicVec, hw_norm]
    have hlt : ‖realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k))) - u k‖ ≤ (1 / 4 : ℝ) :=
      ((hu_close k).le.trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ k + 3))).trans_eq
        (by norm_num : (1 / 2 : ℝ) ^ 2 = 1 / 4)
    have hge : (3 / 4 : ℝ) ≤ ‖u k‖ := by
      linarith [norm_le_norm_sub_add (realToK (𝕜 := 𝕜) (dyadicVec (w (s_seq k)))) (u k)]
    rw [h0, norm_zero] at hge
    norm_num at hge
  have hW_inf : ¬ Module.Finite 𝕜 W :=
    UnconditionalSchauderBasis.not_moduleFinite_span_of_disjoint_proj
      (TsirelsonConvexified.unconditionalBasis 𝕜 p) hIco_disj
      (fun k ↦ by rw [hu_eq k]; exact ico_proj_idempotent _ _ _) hu_ne
  have hN_inf : ¬ Module.Finite 𝕜 N := fun _ ↦ hW_inf eWN.symm.toLinearEquiv.finiteDimensional
  exact ⟨N, W, hN_le, hN_closed, hN_inf, hW_closed, hW_inf, ⟨eWN.symm⟩⟩

/-- No closed infinite-dimensional subspace of `SymmetrizedTsirelson 𝕜 2` is minimal. -/
theorem not_isMinimal_submodule_two (𝕜 : Type*) [RCLike 𝕜]
    {M : Submodule 𝕜 (SymmetrizedTsirelson 𝕜 2)}
    (hM_closed : IsClosed (M : Set (SymmetrizedTsirelson 𝕜 2)))
    (hM_inf : ¬ Module.Finite 𝕜 M) : ¬ NormedSpace.IsMinimal 𝕜 M := by
  intro hM_min
  obtain ⟨N, W, hNM, hN_closed, _, hW_closed, hW_inf, ⟨eNW⟩⟩ :=
    exists_closed_equiv_tsirelsonConvexified_submodule (p := 2) hM_closed hM_inf
  let N' : Submodule 𝕜 M := N.comap M.subtype
  have hN'_closed : IsClosed (N' : Set M) := hN_closed.preimage continuous_subtype_val
  have hmin_N' : NormedSpace.IsMinimal 𝕜 N' := hM_min.submodule N' hN'_closed
  have hmin_W : NormedSpace.IsMinimal 𝕜 W :=
    hmin_N'.of_continuousLinearEquiv ((symmComapEquiv hNM).symm.trans eNW)
  exact TsirelsonConvexified.not_isMinimal_submodule_two 𝕜 hW_closed hW_inf hmin_W

/-- `SymmetrizedTsirelson 𝕜 2` is not a minimal Banach space. -/
theorem not_isMinimal_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ NormedSpace.IsMinimal 𝕜 (SymmetrizedTsirelson 𝕜 2) := fun hmin ↦ by
  let topEquiv : (⊤ : Submodule 𝕜 (SymmetrizedTsirelson 𝕜 2)) ≃L[𝕜]
      SymmetrizedTsirelson 𝕜 2 :=
    { toLinearEquiv := Submodule.topEquiv
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have htop_inf : ¬ Module.Finite 𝕜 (⊤ : Submodule 𝕜 (SymmetrizedTsirelson 𝕜 2)) := fun _ ↦
    (unconditionalBasis 𝕜 2).not_moduleFinite topEquiv.toLinearEquiv.finiteDimensional
  exact not_isMinimal_submodule_two 𝕜 isClosed_univ htop_inf
    (hmin.of_continuousLinearEquiv topEquiv.symm)

end SymmetrizedSubspaceEmbedding

end SymmetrizedTsirelson
