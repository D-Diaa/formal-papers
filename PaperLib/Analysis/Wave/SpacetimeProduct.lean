/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.LinearForwardMap
public import PaperLib.Analysis.Wave.WkpProductAlgebra

/-!
# Spacetime Sobolev Bilinear Product Algebra

This module constructs the continuous bilinear pointwise product on whole-space Bochner–Sobolev
spacetime fields `TauCeti.SpacetimeSobolev ⊤ s T` for integer Sobolev order `3 ≤ s`, together with
its restriction to the active compactly supported source submodule
`TauCeti.obsSourceSubmodule R s T`:

1. **Bilinear Spacetime Product (`spacetimeMul`)**:
   packages the Leibniz-rule time-derivative slices
   `∂_t^k (u₀ u₁)(t) = ∑_{i ≤ k} binom(k, i) ∂_t^i u₀(t) · ∂_t^{k - i} u₁(t)` using the spatial
   bilinear product `HyperbolicWave.wkpMul` (whose order condition
   `(s - (k + 1)) + 3 ≤ (s - i) + (s - (k - i + 1))` holds whenever `3 ≤ s`, including the
   critical `H¹ * H² → L²` pairing at `s = 3`), yielding a continuous bilinear map
   `spacetimeMul : SpacetimeSobolev ⊤ s T →L[ℝ] SpacetimeSobolev ⊤ s T →L[ℝ] SpacetimeSobolev ⊤ s T`
   with norm bound `‖spacetimeMul hs‖ ≤ spacetimeMulBound s` independent of `T`.
2. **Active-Source Closure and Pointwise Representative (`spacetimeMulSub`,
   `continuousRep_spacetimeMul`)**:
   proves that exterior vanishing on `closedBall 0 Rᶜ` transfers across `spacetimeMul` on either
   factor, packages `spacetimeMulSub : obsSourceSubmodule R s T →L[ℝ] ... →L[ℝ] ...`, and
   identifies
   `(spacetimeMul hs u₀ u₁).continuousRep hs2 p = u₀.continuousRep hs2 p * u₁.continuousRep hs2 p`.

## Main declarations

* `HyperbolicWave.spacetimeMulBound`, `HyperbolicWave.spacetimeMulBound_pos`
* `HyperbolicWave.spacetimeMul`, `HyperbolicWave.norm_spacetimeMul_le`
* `HyperbolicWave.evalTime_spacetimeMul`, `HyperbolicWave.continuousRep_spacetimeMul`
* `HyperbolicWave.spacetimeMul_mem_obsSourceSubmodule`
* `HyperbolicWave.spacetimeMulSub`, `HyperbolicWave.norm_spacetimeMulSub_le`

## Source correspondence

* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), §6.3.
* M. E. Taylor, *Partial Differential Equations III* (Springer, 2011), Ch. 13, Prop. 3.7.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma wkp_value_slice_congr {s j j' : ℕ} {T : ℝ} (hjj : j = j') (hj : j ≤ s)
    (hj' : j' ≤ s) (u : TauCeti.SpacetimeSobolev ⊤ s T) (t : ℝ) :
    (TauCeti.Wkp.value (s - j) (u.slice j hj t) : E3 → ℝ) =ᵐ[volume]
      (TauCeti.Wkp.value (s - j') (u.slice j' hj' t) : E3 → ℝ) := by
  subst hjj
  rfl

private lemma wkpMul_congr {m₀ m₀' m₁ m₁' k : ℕ}
    (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁) (hsum : k + 3 ≤ m₀ + m₁)
    (hk₀' : k ≤ m₀') (hk₁' : k ≤ m₁') (hsum' : k + 3 ≤ m₀' + m₁')
    {u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀}
    {u₀' : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀'}
    {u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁}
    {u₁' : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁'}
    (hu₀ : (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) =ᵐ[volume]
      (TauCeti.Wkp.value m₀' u₀' : E3 → ℝ))
    (hu₁ : (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) =ᵐ[volume]
      (TauCeti.Wkp.value m₁' u₁' : E3 → ℝ)) :
    wkpMul hk₀ hk₁ hsum u₀ u₁ = wkpMul hk₀' hk₁' hsum' u₀' u₁' := by
  apply TauCeti.Wkp.ext k
  apply Lp.ext
  have ha := value_wkpMul_ae hk₀ hk₁ hsum u₀ u₁
  have hb := value_wkpMul_ae hk₀' hk₁' hsum' u₀' u₁'
  have hprod : (fun x : E3 ↦ (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) x *
        (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) x) =ᵐ[volume]
      fun x : E3 ↦ (TauCeti.Wkp.value m₀' u₀' : E3 → ℝ) x *
        (TauCeti.Wkp.value m₁' u₁' : E3 → ℝ) x := by
    filter_upwards [hu₀, hu₁] with x hx0 hx1
    rw [hx0, hx1]
  simpa only [Opens.coe_top, Measure.restrict_univ] using (ha.trans hprod).trans hb.symm

private lemma slice_left_le {s k i : ℕ} (hk : k ≤ s) (hi : i ≤ k) : i ≤ s := hi.trans hk

private lemma slice_right_le {s k i : ℕ} (hk : k ≤ s) : k - i ≤ s := (Nat.sub_le k i).trans hk

private lemma mul_left_le (s : ℕ) {k i : ℕ} (hi : i ≤ k) : s - k ≤ s - i :=
  Nat.sub_le_sub_left hi s

private lemma mul_right_le (s k i : ℕ) : s - k ≤ s - (k - i) :=
  Nat.sub_le_sub_left (Nat.sub_le k i) s

private lemma mul_sum_le {s k i : ℕ} (hs : 3 ≤ s) (hk : k ≤ s) (hi : i ≤ k) :
    s - k + 3 ≤ (s - i) + (s - (k - i)) := by omega

private def mulTerm {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) (i : ℕ) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - k) :=
  if hi : i ≤ k then
    (k.choose i : ℝ) •
      wkpMul (mul_left_le s hi) (mul_right_le s k i) (mul_sum_le hs hk hi)
        (u₀.slice i (slice_left_le hk hi) t) (u₁.slice (k - i) (slice_right_le hk) t)
  else 0

private lemma mulTerm_of_le {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) {k i : ℕ} (hk : k ≤ s) (hi : i ≤ k) (t : ℝ) :
    mulTerm hs u₀ u₁ k hk t i =
      (k.choose i : ℝ) •
        wkpMul (mul_left_le s hi) (mul_right_le s k i) (mul_sum_le hs hk hi)
          (u₀.slice i (slice_left_le hk hi) t) (u₁.slice (k - i) (slice_right_le hk) t) :=
  dite_eq_left hi

private lemma mulTerm_add_left {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₀' u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) (i : ℕ) :
    mulTerm hs (u₀ + u₀') u₁ k hk t i =
      mulTerm hs u₀ u₁ k hk t i + mulTerm hs u₀' u₁ k hk t i := by
  by_cases hi : i ≤ k
  · simp only [mulTerm_of_le hs _ _ hk hi, TauCeti.SpacetimeSobolev.add_slice, map_add,
      add_apply, smul_add]
  · simp [mulTerm, hi]

private lemma mulTerm_add_right {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ u₁' : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) (i : ℕ) :
    mulTerm hs u₀ (u₁ + u₁') k hk t i =
      mulTerm hs u₀ u₁ k hk t i + mulTerm hs u₀ u₁' k hk t i := by
  by_cases hi : i ≤ k
  · simp only [mulTerm_of_le hs _ _ hk hi, TauCeti.SpacetimeSobolev.add_slice, map_add, smul_add]
  · simp [mulTerm, hi]

private lemma mulTerm_smul_left {s : ℕ} (hs : 3 ≤ s) {T : ℝ} (c : ℝ)
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) (i : ℕ) :
    mulTerm hs (c • u₀) u₁ k hk t i = c • mulTerm hs u₀ u₁ k hk t i := by
  by_cases hi : i ≤ k
  · simp only [mulTerm_of_le hs _ _ hk hi, TauCeti.SpacetimeSobolev.smul_slice, map_smul,
      smul_apply, smul_comm c]
  · simp [mulTerm, hi]

private lemma mulTerm_smul_right {s : ℕ} (hs : 3 ≤ s) {T : ℝ} (c : ℝ)
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) (i : ℕ) :
    mulTerm hs u₀ (c • u₁) k hk t i = c • mulTerm hs u₀ u₁ k hk t i := by
  by_cases hi : i ≤ k
  · simp only [mulTerm_of_le hs _ _ hk hi, TauCeti.SpacetimeSobolev.smul_slice, map_smul,
      smul_comm c]
  · simp [mulTerm, hi]

private lemma mulTerm_of_lt_zero {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) {t : ℝ} (ht : t < 0)
    (i : ℕ) :
    mulTerm hs u₀ u₁ k hk t i = mulTerm hs u₀ u₁ k hk 0 i := by
  by_cases hi : i ≤ k
  · simp only [mulTerm_of_le hs _ _ hk hi, u₀.slice_of_lt_zero _ _ t ht,
      u₁.slice_of_lt_zero _ _ t ht]
  · simp [mulTerm, hi]

private lemma mulTerm_of_gt_top {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) {t : ℝ} (ht : max 0 T < t)
    (i : ℕ) :
    mulTerm hs u₀ u₁ k hk t i = mulTerm hs u₀ u₁ k hk (max 0 T) i := by
  by_cases hi : i ≤ k
  · simp only [mulTerm_of_le hs _ _ hk hi, u₀.slice_of_gt_top _ _ t ht,
      u₁.slice_of_gt_top _ _ t ht]
  · simp [mulTerm, hi]

private lemma continuousOn_mulTerm {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) (i : ℕ) :
    ContinuousOn (fun t ↦ mulTerm hs u₀ u₁ k hk t i) (Set.Icc 0 (max 0 T)) := by
  by_cases hi : i ≤ k
  · have hfn : (fun t ↦ mulTerm hs u₀ u₁ k hk t i) =
        fun t ↦ (k.choose i : ℝ) •
          (wkpMul (mul_left_le s hi) (mul_right_le s k i) (mul_sum_le hs hk hi)
            (u₀.slice i (slice_left_le hk hi) t) (u₁.slice (k - i) (slice_right_le hk) t)) :=
      funext fun t ↦ mulTerm_of_le hs u₀ u₁ hk hi t
    rw [hfn]
    let P := wkpMul (mul_left_le s hi) (mul_right_le s k i) (mul_sum_le hs hk hi)
    have hL : ContinuousOn (fun t ↦ P (u₀.slice i (slice_left_le hk hi) t))
        (Set.Icc 0 (max 0 T)) :=
      P.continuous.comp_continuousOn (u₀.continuousOn_slice i (slice_left_le hk hi))
    exact continuousOn_const.smul (hL.clm_apply (u₁.continuousOn_slice (k - i) (slice_right_le hk)))
  · have hfn : (fun t ↦ mulTerm hs u₀ u₁ k hk t i) = 0 := funext fun t ↦ dite_eq_right hi
    rw [hfn]
    exact continuousOn_const

private lemma hasDerivWithinAt_bilinear_paired
    {A A' B B' C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A']
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup B'] [NormedSpace ℝ B']
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ιA : A →L[ℝ] A') (ιB : B →L[ℝ] B')
    (P_L : A →L[ℝ] B' →L[ℝ] C) (P_R : A' →L[ℝ] B →L[ℝ] C)
    (F : A → B → C)
    (hF_L : ∀ x y, F x y = P_L x (ιB y))
    (hF_R : ∀ x y, F x y = P_R (ιA x) y)
    {a : ℝ → A} {b : ℝ → B} {a' : A'} {b' : B'} {S : Set ℝ} {t : ℝ}
    (hca : ContinuousWithinAt a S t)
    (hda : HasDerivWithinAt (fun τ ↦ ιA (a τ)) a' S t)
    (hdb : HasDerivWithinAt (fun τ ↦ ιB (b τ)) b' S t) :
    HasDerivWithinAt (fun τ ↦ F (a τ) (b τ)) (P_L (a t) b' + P_R a' (b t)) S t := by
  have h_compat : ∀ τ, P_L (a τ - a t) (ιB (b t)) = P_R (ιA (a τ) - ιA (a t)) (b t) := fun τ ↦ by
    rw [← ιA.map_sub, ← hF_L (a τ - a t) (b t), hF_R (a τ - a t) (b t)]
  let G : ℝ → C := fun τ ↦ P_L (a t) (ιB (b τ)) + P_R (ιA (a τ)) (b t) - F (a t) (b t)
  have hd_G : HasDerivWithinAt G (P_L (a t) b' + P_R a' (b t)) S t := by
    have hd1 : HasDerivWithinAt (fun τ ↦ P_L (a t) (ιB (b τ))) (P_L (a t) b') S t :=
      (P_L (a t)).hasFDerivAt.comp_hasDerivWithinAt t hdb
    have hd2 : HasDerivWithinAt (fun τ ↦ P_R (ιA (a τ)) (b t)) (P_R a' (b t)) S t :=
      (P_R.flip (b t)).hasFDerivAt.comp_hasDerivWithinAt t hda
    exact (hd1.add hd2).sub_const (F (a t) (b t))
  let R : ℝ → C := fun τ ↦ F (a τ) (b τ) - G τ
  have hR_eq : ∀ τ, R τ = P_L (a τ - a t) (ιB (b τ) - ιB (b t)) := fun τ ↦ by
    dsimp only [R, G]
    have h1 : P_L (a τ) (ιB (b τ)) - P_L (a t) (ιB (b τ)) = P_L (a τ - a t) (ιB (b τ)) := by
      rw [map_sub P_L, sub_apply]
    have h2 : P_R (ιA (a τ)) (b t) - P_R (ιA (a t)) (b t) =
        P_R (ιA (a τ) - ιA (a t)) (b t) := by
      rw [← ContinuousLinearMap.flip_apply P_R (ιA (a τ)) (b t),
        ← ContinuousLinearMap.flip_apply P_R (ιA (a t)) (b t),
        ← ContinuousLinearMap.flip_apply P_R (ιA (a τ) - ιA (a t)) (b t), map_sub]
    have h3 : P_L (a τ - a t) (ιB (b τ)) - P_L (a τ - a t) (ιB (b t)) =
        P_L (a τ - a t) (ιB (b τ) - ιB (b t)) :=
      ((P_L (a τ - a t)).map_sub (ιB (b τ)) (ιB (b t))).symm
    rw [hF_L (a τ) (b τ), ← h3, h_compat τ, ← h1, ← h2, ← hF_R (a t) (b t)]
    abel
  have hR0 : R t = 0 := by rw [hR_eq, sub_self, map_zero, zero_apply]
  have hd_R : HasDerivWithinAt R 0 S t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hdb_lo := (Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hdb))
      zero_lt_one
    have hda_cont : Tendsto (fun τ ↦ a τ - a t) (𝓝[S] t) (𝓝 0) := by
      simpa only [sub_self] using hca.tendsto.sub (tendsto_const_nhds (x := a t))
    let M : ℝ := (‖P_L‖ + 1) * (‖b'‖ + 1)
    have hM : 0 < M := by positivity
    have hsmall : ∀ᶠ τ in 𝓝[S] t, ‖a τ - a t‖ ≤ c / M := by
      filter_upwards [(Metric.tendsto_nhds.mp hda_cont) (c / M) (by positivity)] with τ hτ
      rw [dist_zero_right] at hτ
      exact hτ.le
    filter_upwards [hdb_lo, hsmall] with τ hτb hτa
    rw [hR0, sub_zero, smul_zero, sub_zero, hR_eq]
    rw [one_mul] at hτb
    have hιb_le : ‖ιB (b τ) - ιB (b t)‖ ≤ (‖b'‖ + 1) * ‖τ - t‖ := by
      have htri : ‖ιB (b τ) - ιB (b t)‖ ≤
          ‖ιB (b τ) - ιB (b t) - (τ - t) • b'‖ + ‖(τ - t) • b'‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (ιB (b τ) - ιB (b t) - (τ - t) • b') ((τ - t) • b')
      have hsm : ‖(τ - t) • b'‖ = ‖b'‖ * ‖τ - t‖ := by rw [norm_smul, mul_comm]
      linarith
    have hPL_norm : ‖P_L (a τ - a t) (ιB (b τ) - ιB (b t))‖ ≤
        ‖P_L‖ * ‖a τ - a t‖ * ‖ιB (b τ) - ιB (b t)‖ :=
      ((P_L (a τ - a t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (P_L.le_opNorm _) (norm_nonneg _))
    calc ‖P_L (a τ - a t) (ιB (b τ) - ιB (b t))‖
        ≤ ‖P_L‖ * ‖a τ - a t‖ * ((‖b'‖ + 1) * ‖τ - t‖) :=
          hPL_norm.trans (mul_le_mul_of_nonneg_left hιb_le (by positivity))
      _ ≤ (‖P_L‖ + 1) * (c / M) * ((‖b'‖ + 1) * ‖τ - t‖) := by
          gcongr; linarith
      _ = c * ‖τ - t‖ := by
          dsimp only [M]; field_simp [hM.ne']
  have hd_sum : HasDerivWithinAt (fun τ ↦ F (a τ) (b τ)) (P_L (a t) b' + P_R a' (b t) + 0) S t :=
    (hd_G.add hd_R).congr (fun τ _ ↦ by dsimp only [Pi.add_apply, R]; abel)
      (by dsimp only [Pi.add_apply, R]; abel)
  rwa [add_zero] at hd_sum

private lemma lowerOrderIter_smul {j m : ℕ} (h : j ≤ m) (c : ℝ)
    (u : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m) :
    TauCeti.Wkp.lowerOrderIter h (c • u) = c • TauCeti.Wkp.lowerOrderIter h u := by
  rw [← TauCeti.Wkp.lowerOrderIterL_apply, map_smul, TauCeti.Wkp.lowerOrderIterL_apply]

private lemma lowerOrderIter_sum {j m : ℕ} (h : j ≤ m) {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.Wkp (volume : Measure E3) ⊤ 2 m) :
    TauCeti.Wkp.lowerOrderIter h (∑ i ∈ s, f i) = ∑ i ∈ s, TauCeti.Wkp.lowerOrderIter h (f i) := by
  rw [← TauCeti.Wkp.lowerOrderIterL_apply, map_sum]
  simp only [TauCeti.Wkp.lowerOrderIterL_apply]

private lemma hasDerivWithinAt_mulTerm_unscaled {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) {k i : ℕ} (hk : k + 1 ≤ s) (hi : i ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    HasDerivWithinAt
      (fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
        (wkpMul (mul_left_le s hi) (mul_right_le s k i)
          (mul_sum_le hs (Nat.le_of_succ_le hk) hi)
          (u₀.slice i (slice_left_le (Nat.le_of_succ_le hk) hi) τ)
          (u₁.slice (k - i) (slice_right_le (Nat.le_of_succ_le hk)) τ)))
      (wkpMul (mul_left_le s (Nat.le_succ_of_le hi)) (mul_right_le s (k + 1) i)
          (mul_sum_le hs hk (Nat.le_succ_of_le hi))
          (u₀.slice i (slice_left_le hk (Nat.le_succ_of_le hi)) t)
          (u₁.slice (k + 1 - i) (slice_right_le hk) t) +
        wkpMul (mul_left_le s (Nat.succ_le_succ hi)) (mul_right_le s (k + 1) (i + 1))
          (mul_sum_le hs hk (Nat.succ_le_succ hi))
          (u₀.slice (i + 1) (slice_left_le hk (Nat.succ_le_succ hi)) t)
          (u₁.slice (k + 1 - (i + 1)) (slice_right_le hk) t))
      (Set.Icc 0 (max 0 T)) t := by
  let hk0 : k ≤ s := Nat.le_of_succ_le hk
  let hsub : s - (k + 1) ≤ s - k := Nat.sub_le_sub_left (Nat.le_succ k) s
  let hsub_a : s - (i + 1) ≤ s - i := Nat.sub_le_sub_left (Nat.le_succ i) s
  let hsub_b : s - ((k - i) + 1) ≤ s - (k - i) :=
    Nat.sub_le_sub_left (Nat.le_succ (k - i)) s
  let P_orig := wkpMul (mul_left_le s hi) (mul_right_le s k i) (mul_sum_le hs hk0 hi)
  let P_L := wkpMul (by omega : s - (k + 1) ≤ s - i)
    (by omega : s - (k + 1) ≤ s - ((k - i) + 1))
    (by omega : s - (k + 1) + 3 ≤ (s - i) + (s - ((k - i) + 1)))
  let P_R := wkpMul (by omega : s - (k + 1) ≤ s - (i + 1))
    (by omega : s - (k + 1) ≤ s - (k - i))
    (by omega : s - (k + 1) + 3 ≤ (s - (i + 1)) + (s - (k - i)))
  have hd := hasDerivWithinAt_bilinear_paired
    (TauCeti.Wkp.lowerOrderIterL (s - (i + 1)) hsub_a)
    (TauCeti.Wkp.lowerOrderIterL (s - ((k - i) + 1)) hsub_b)
    P_L P_R
    (fun x y ↦ TauCeti.Wkp.lowerOrderIter hsub (P_orig x y))
    (fun x y ↦ by
      rw [TauCeti.Wkp.lowerOrderIterL_apply]
      exact lowerOrderIter_wkpMul_right hsub hsub_b _ _ _ _ _ _ x y)
    (fun x y ↦ by
      rw [TauCeti.Wkp.lowerOrderIterL_apply]
      exact lowerOrderIter_wkpMul_left hsub hsub_a _ _ _ _ _ _ x y)
    (u₀.continuousOn_slice i (slice_left_le hk0 hi) t ht)
    (by simpa only [TauCeti.Wkp.lowerOrderIterL_apply] using
      u₀.hasDerivWithinAt_slice i (by omega) t ht)
    (by simpa only [TauCeti.Wkp.lowerOrderIterL_apply] using
      u₁.hasDerivWithinAt_slice (k - i) (by omega) t ht)
  have hPL : P_L (u₀.slice i (slice_left_le hk0 hi) t) (u₁.slice ((k - i) + 1) (by omega) t) =
      wkpMul (mul_left_le s (Nat.le_succ_of_le hi)) (mul_right_le s (k + 1) i)
        (mul_sum_le hs hk (Nat.le_succ_of_le hi))
        (u₀.slice i (slice_left_le hk (Nat.le_succ_of_le hi)) t)
        (u₁.slice (k + 1 - i) (slice_right_le hk) t) :=
    wkpMul_congr _ _ _ _ _ _ EventuallyEq.rfl
      (wkp_value_slice_congr (by omega) _ _ u₁ t)
  have hPR : P_R (u₀.slice (i + 1) (by omega) t) (u₁.slice (k - i) (slice_right_le hk0) t) =
      wkpMul (mul_left_le s (Nat.succ_le_succ hi)) (mul_right_le s (k + 1) (i + 1))
        (mul_sum_le hs hk (Nat.succ_le_succ hi))
        (u₀.slice (i + 1) (slice_left_le hk (Nat.succ_le_succ hi)) t)
        (u₁.slice (k + 1 - (i + 1)) (slice_right_le hk) t) :=
    wkpMul_congr _ _ _ _ _ _ EventuallyEq.rfl
      (wkp_value_slice_congr (by omega) _ _ u₁ t)
  rwa [hPL, hPR] at hd

private lemma sum_mulTerm_hasDerivWithinAt {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) {k : ℕ} (hk : k + 1 ≤ s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    HasDerivWithinAt
      (fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
        (∑ i ∈ Finset.range (k + 1), mulTerm hs u₀ u₁ k (Nat.le_of_succ_le hk) τ i))
      (∑ j ∈ Finset.range (k + 2), mulTerm hs u₀ u₁ (k + 1) hk t j)
      (Set.Icc 0 (max 0 T)) t := by
  let hk0 : k ≤ s := Nat.le_of_succ_le hk
  let hsub : s - (k + 1) ≤ s - k := Nat.sub_le_sub_left (Nat.le_succ k) s
  let L : ℕ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - (k + 1)) := fun i ↦
    if hi : i ≤ k then
      (k.choose i : ℝ) •
        wkpMul (mul_left_le s (Nat.le_succ_of_le hi)) (mul_right_le s (k + 1) i)
          (mul_sum_le hs hk (Nat.le_succ_of_le hi))
          (u₀.slice i (slice_left_le hk (Nat.le_succ_of_le hi)) t)
          (u₁.slice (k + 1 - i) (slice_right_le hk) t)
    else 0
  let R : ℕ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - (k + 1)) := fun i ↦
    if hi : i ≤ k then
      (k.choose i : ℝ) •
        wkpMul (mul_left_le s (Nat.succ_le_succ hi)) (mul_right_le s (k + 1) (i + 1))
          (mul_sum_le hs hk (Nat.succ_le_succ hi))
          (u₀.slice (i + 1) (slice_left_le hk (Nat.succ_le_succ hi)) t)
          (u₁.slice (k + 1 - (i + 1)) (slice_right_le hk) t)
    else 0
  have hd_each : ∀ i ∈ Finset.range (k + 1),
      HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub (mulTerm hs u₀ u₁ k hk0 τ i))
        (L i + R i) (Set.Icc 0 (max 0 T)) t := by
    intro i hi_mem
    have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    have hd_u := (hasDerivWithinAt_mulTerm_unscaled hs u₀ u₁ hk hi ht).const_smul (k.choose i : ℝ)
    have hfun : ∀ τ, TauCeti.Wkp.lowerOrderIter hsub (mulTerm hs u₀ u₁ k hk0 τ i) =
        ((k.choose i : ℝ) • fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub
          (wkpMul (mul_left_le s hi) (mul_right_le s k i) (mul_sum_le hs hk0 hi)
            (u₀.slice i (slice_left_le hk0 hi) τ) (u₁.slice (k - i) (slice_right_le hk0) τ)))
          τ := fun τ ↦ by
      rw [Pi.smul_apply, mulTerm_of_le hs u₀ u₁ hk0 hi τ, lowerOrderIter_smul]
    have hder : (k.choose i : ℝ) •
        (wkpMul (mul_left_le s (Nat.le_succ_of_le hi)) (mul_right_le s (k + 1) i)
            (mul_sum_le hs hk (Nat.le_succ_of_le hi))
            (u₀.slice i (slice_left_le hk (Nat.le_succ_of_le hi)) t)
            (u₁.slice (k + 1 - i) (slice_right_le hk) t) +
          wkpMul (mul_left_le s (Nat.succ_le_succ hi)) (mul_right_le s (k + 1) (i + 1))
            (mul_sum_le hs hk (Nat.succ_le_succ hi))
            (u₀.slice (i + 1) (slice_left_le hk (Nat.succ_le_succ hi)) t)
            (u₁.slice (k + 1 - (i + 1)) (slice_right_le hk) t)) =
        L i + R i := by
      simp only [L, R, dite_eq_left hi, smul_add]
    rw [hder] at hd_u
    exact hd_u.congr (fun τ _ ↦ hfun τ) (hfun t)
  have hd_sum := HasDerivWithinAt.fun_sum hd_each
  have hfun_sum : ∀ τ,
      TauCeti.Wkp.lowerOrderIter hsub (∑ i ∈ Finset.range (k + 1), mulTerm hs u₀ u₁ k hk0 τ i) =
        ∑ i ∈ Finset.range (k + 1), TauCeti.Wkp.lowerOrderIter hsub (mulTerm hs u₀ u₁ k hk0 τ i) :=
    fun τ ↦ lowerOrderIter_sum hsub _ _
  have hsum_pascal : ∑ i ∈ Finset.range (k + 1), (L i + R i) =
      ∑ j ∈ Finset.range (k + 2), mulTerm hs u₀ u₁ (k + 1) hk t j := by
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' L k, Finset.sum_range_succ R k]
    have hL0 : L 0 = mulTerm hs u₀ u₁ (k + 1) hk t 0 := by
      simp only [L, dite_eq_left (Nat.zero_le k), Nat.choose_zero_right, Nat.cast_one, one_smul,
        mulTerm_of_le hs u₀ u₁ hk (Nat.zero_le (k + 1))]
    have hRk : R k = mulTerm hs u₀ u₁ (k + 1) hk t (k + 1) := by
      simp only [R, dite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, one_smul,
        mulTerm_of_le hs u₀ u₁ hk le_rfl]
    have hmid : (∑ i ∈ Finset.range k, L (i + 1)) + ∑ i ∈ Finset.range k, R i =
        ∑ i ∈ Finset.range k, mulTerm hs u₀ u₁ (k + 1) hk t (i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
      have hi : i < k := Finset.mem_range.mp hi_mem
      simp only [L, R, dite_eq_left hi.le, dite_eq_left (by omega : i + 1 ≤ k)]
      rw [← add_smul, mulTerm_of_le hs u₀ u₁ hk (by omega : i + 1 ≤ k + 1)]
      have hch : (k.choose (i + 1) : ℝ) + (k.choose i : ℝ) = ((k + 1).choose (i + 1) : ℝ) := by
        exact_mod_cast (add_comm (k.choose (i + 1)) (k.choose i)).trans
          (Nat.choose_succ_succ k i).symm
      rw [hch]
    rw [Finset.sum_range_succ (fun j ↦ mulTerm hs u₀ u₁ (k + 1) hk t j) (k + 1),
      Finset.sum_range_succ' (fun j ↦ mulTerm hs u₀ u₁ (k + 1) hk t j) k,
      ← hL0, ← hmid, ← hRk]
    abel
  rw [hsum_pascal] at hd_sum
  exact hd_sum.congr (fun τ _ ↦ hfun_sum τ) (hfun_sum t)

/-- Constant bounding `‖spacetimeMul hs‖` for integer Sobolev order `s`, independent of `T`. -/
def spacetimeMulBound (s : ℕ) : ℝ :=
  ∑ k : Fin (s + 1), (2 : ℝ) ^ k.1 * wkpMulBound (s - k.1)

/-- Definitional unfolding of `HyperbolicWave.spacetimeMulBound`. -/
theorem spacetimeMulBound_def (s : ℕ) :
    spacetimeMulBound s = ∑ k : Fin (s + 1), (2 : ℝ) ^ k.1 * wkpMulBound (s - k.1) := (rfl)

/-- `spacetimeMulBound s` is strictly positive for every `s : ℕ`. -/
theorem spacetimeMulBound_pos (s : ℕ) : 0 < spacetimeMulBound s := by
  rw [spacetimeMulBound_def]
  refine Finset.sum_pos (fun k _ ↦ mul_pos (by positivity) (wkpMulBound_pos _))
    ⟨0, Finset.mem_univ _⟩

private def spacetimeMulFun {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) : TauCeti.SpacetimeSobolev ⊤ s T where
  slice k hk t := ∑ i ∈ Finset.range (k + 1), mulTerm hs u₀ u₁ k hk t i
  continuousOn_slice k hk := continuousOn_finsetSum _ fun i _ ↦ continuousOn_mulTerm hs u₀ u₁ k hk i
  slice_of_lt_zero k hk _t ht :=
    Finset.sum_congr rfl fun i _ ↦ mulTerm_of_lt_zero hs u₀ u₁ k hk ht i
  slice_of_gt_top k hk _t ht :=
    Finset.sum_congr rfl fun i _ ↦ mulTerm_of_gt_top hs u₀ u₁ k hk ht i
  hasDerivWithinAt_slice _k hk _t ht := sum_mulTerm_hasDerivWithinAt hs u₀ u₁ hk ht

private lemma spacetimeMulFun_slice {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (spacetimeMulFun hs u₀ u₁).slice k hk t =
      ∑ i ∈ Finset.range (k + 1), mulTerm hs u₀ u₁ k hk t i := (rfl)

private lemma norm_spacetimeMulFun_le {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) :
    ‖spacetimeMulFun hs u₀ u₁‖ ≤ spacetimeMulBound s * ‖u₀‖ * ‖u₁‖ := by
  rw [TauCeti.SpacetimeSobolev.norm_def, spacetimeMulBound_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let hk : k.1 ≤ s := Nat.lt_succ_iff.mp k.isLt
  have hne : ((fun t ↦ ‖(spacetimeMulFun hs u₀ u₁).slice k.1 hk t‖) ''
      Set.Icc 0 (max 0 T)).Nonempty :=
    ⟨‖(spacetimeMulFun hs u₀ u₁).slice k.1 hk 0‖, 0, ⟨le_rfl, le_max_left 0 T⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, _, rfl⟩
  dsimp only
  rw [spacetimeMulFun_slice]
  calc ‖∑ i ∈ Finset.range (k.1 + 1), mulTerm hs u₀ u₁ k.1 hk t i‖
      ≤ ∑ i ∈ Finset.range (k.1 + 1), ‖mulTerm hs u₀ u₁ k.1 hk t i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k.1 + 1),
          (k.1.choose i : ℝ) * wkpMulBound (s - k.1) * ‖u₀‖ * ‖u₁‖ := by
        refine Finset.sum_le_sum fun i hi_mem ↦ ?_
        have hi : i ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
        rw [mulTerm_of_le hs u₀ u₁ hk hi t, norm_smul, Real.norm_natCast]
        let P := wkpMul (mul_left_le s hi) (mul_right_le s k.1 i) (mul_sum_le hs hk hi)
        have hP : ‖P‖ ≤ wkpMulBound (s - k.1) :=
          norm_wkpMul_le (mul_left_le s hi) (mul_right_le s k.1 i) (mul_sum_le hs hk hi)
        have hw : ‖P (u₀.slice i (slice_left_le hk hi) t)
              (u₁.slice (k.1 - i) (slice_right_le hk) t)‖ ≤
            wkpMulBound (s - k.1) * ‖u₀‖ * ‖u₁‖ := by
          have h0 := (P (u₀.slice i (slice_left_le hk hi) t)).le_opNorm
            (u₁.slice (k.1 - i) (slice_right_le hk) t)
          have h1 := (P.le_opNorm (u₀.slice i (slice_left_le hk hi) t)).trans
            (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
          have h2 := h0.trans (mul_le_mul h1 (u₁.norm_slice_le (k.1 - i) (slice_right_le hk) t)
            (norm_nonneg _) (mul_nonneg (wkpMulBound_pos _).le (norm_nonneg _)))
          exact h2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (u₀.norm_slice_le i (slice_left_le hk hi) t)
              (wkpMulBound_pos _).le) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = (∑ i ∈ Finset.range (k.1 + 1), (k.1.choose i : ℝ)) *
          (wkpMulBound (s - k.1) * ‖u₀‖ * ‖u₁‖) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (2 : ℝ) ^ k.1 * wkpMulBound (s - k.1) * ‖u₀‖ * ‖u₁‖ := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring

private def spacetimeMulRightMap {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ : TauCeti.SpacetimeSobolev ⊤ s T) :
    TauCeti.SpacetimeSobolev ⊤ s T →ₗ[ℝ] TauCeti.SpacetimeSobolev ⊤ s T where
  toFun := spacetimeMulFun hs u₀
  map_add' u₁ u₁' := TauCeti.SpacetimeSobolev.ext fun k hk t ↦ by
    simp only [spacetimeMulFun_slice, TauCeti.SpacetimeSobolev.add_slice, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mulTerm_add_right hs u₀ u₁ u₁' k hk t i
  map_smul' c u₁ := TauCeti.SpacetimeSobolev.ext fun k hk t ↦ by
    simp only [spacetimeMulFun_slice, TauCeti.SpacetimeSobolev.smul_slice, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mulTerm_smul_right hs c u₀ u₁ k hk t i

private def spacetimeMulLinearMap {s : ℕ} (hs : 3 ≤ s) {T : ℝ} :
    TauCeti.SpacetimeSobolev ⊤ s T →ₗ[ℝ]
      TauCeti.SpacetimeSobolev ⊤ s T →ₗ[ℝ] TauCeti.SpacetimeSobolev ⊤ s T where
  toFun := spacetimeMulRightMap hs
  map_add' u₀ u₀' := LinearMap.ext fun u₁ ↦ TauCeti.SpacetimeSobolev.ext fun k hk t ↦ by
    change (spacetimeMulFun hs (u₀ + u₀') u₁).slice k hk t =
      (spacetimeMulFun hs u₀ u₁).slice k hk t + (spacetimeMulFun hs u₀' u₁).slice k hk t
    simp only [spacetimeMulFun_slice, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mulTerm_add_left hs u₀ u₀' u₁ k hk t i
  map_smul' c u₀ := LinearMap.ext fun u₁ ↦ TauCeti.SpacetimeSobolev.ext fun k hk t ↦ by
    change (spacetimeMulFun hs (c • u₀) u₁).slice k hk t =
      c • (spacetimeMulFun hs u₀ u₁).slice k hk t
    simp only [spacetimeMulFun_slice, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mulTerm_smul_left hs c u₀ u₁ k hk t i

/-- Continuous bilinear multiplication on whole-space Bochner–Sobolev spacetime fields
`TauCeti.SpacetimeSobolev ⊤ s T` for integer Sobolev order `3 ≤ s`. -/
def spacetimeMul {s : ℕ} (hs : 3 ≤ s) {T : ℝ} :
    TauCeti.SpacetimeSobolev ⊤ s T →L[ℝ]
      TauCeti.SpacetimeSobolev ⊤ s T →L[ℝ] TauCeti.SpacetimeSobolev ⊤ s T :=
  LinearMap.mkContinuous₂ (spacetimeMulLinearMap hs) (spacetimeMulBound s)
    (norm_spacetimeMulFun_le hs)

/-- Operator-norm bound `‖spacetimeMul hs‖ ≤ spacetimeMulBound s`. -/
theorem norm_spacetimeMul_le {s : ℕ} (hs : 3 ≤ s) {T : ℝ} :
    ‖spacetimeMul (T := T) hs‖ ≤ spacetimeMulBound s :=
  LinearMap.mkContinuous₂_norm_le _ (spacetimeMulBound_pos s).le _

private lemma spacetimeMul_apply {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) :
    spacetimeMul hs u₀ u₁ = spacetimeMulFun hs u₀ u₁ := rfl

/-- Order-zero time evaluation of `spacetimeMul` equals `wkpMul` of order-zero time slices. -/
theorem evalTime_spacetimeMul {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (t : ℝ) :
    (spacetimeMul hs u₀ u₁).evalTime t =
      wkpMul le_rfl le_rfl (by omega : s + 3 ≤ s + s) (u₀.evalTime t) (u₁.evalTime t) := by
  rw [TauCeti.SpacetimeSobolev.evalTime_def, TauCeti.SpacetimeSobolev.evalTime_def,
    TauCeti.SpacetimeSobolev.evalTime_def, spacetimeMul_apply, spacetimeMulFun_slice, zero_add,
    Finset.range_one, Finset.sum_singleton, mulTerm_of_le hs _ _ (Nat.zero_le s) le_rfl,
    Nat.choose_zero_right, Nat.cast_one, one_smul]

/-- Pointwise continuous representative of `spacetimeMul hs u₀ u₁` everywhere on `Spacetime3`. -/
theorem continuousRep_spacetimeMul {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    (u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) (p : TauCeti.Spacetime3) :
    (spacetimeMul hs u₀ u₁).continuousRep (by omega : 2 ≤ s) p =
      u₀.continuousRep (by omega : 2 ≤ s) p * u₁.continuousRep (by omega : 2 ≤ s) p := by
  let hs2 : 2 ≤ s := by omega
  let t : ℝ := p.snd
  have hae : (fun x : E3 ↦ (spacetimeMul hs u₀ u₁).continuousRep hs2 (TauCeti.mkSpacetime t x))
      =ᵐ[volume]
      fun x : E3 ↦ u₀.continuousRep hs2 (TauCeti.mkSpacetime t x) *
        u₁.continuousRep hs2 (TauCeti.mkSpacetime t x) := by
    have hval := value_wkpMul_ae le_rfl le_rfl (by omega : s + 3 ≤ s + s)
      (u₀.evalTime t) (u₁.evalTime t)
    rw [← evalTime_spacetimeMul hs u₀ u₁ t] at hval
    filter_upwards [(spacetimeMul hs u₀ u₁).evalTime_ae_eq_continuousRep hs2 t, hval,
      u₀.evalTime_ae_eq_continuousRep hs2 t, u₁.evalTime_ae_eq_continuousRep hs2 t]
      with x h0 h1 h2 h3
    rw [← h0, h1, h2, h3]
  have hmk : Continuous (fun x : E3 ↦ TauCeti.mkSpacetime t x) := by
    have hdef : (fun x : E3 ↦ TauCeti.mkSpacetime t x) =
        fun x : E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (x, t) :=
      funext fun x ↦ TauCeti.mkSpacetime_def t x
    rw [hdef]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hcl : Continuous (fun x : E3 ↦
      (spacetimeMul hs u₀ u₁).continuousRep hs2 (TauCeti.mkSpacetime t x)) :=
    ((spacetimeMul hs u₀ u₁).continuous_continuousRep hs2).comp hmk
  have hcr : Continuous (fun x : E3 ↦ u₀.continuousRep hs2 (TauCeti.mkSpacetime t x) *
      u₁.continuousRep hs2 (TauCeti.mkSpacetime t x)) :=
    ((u₀.continuous_continuousRep hs2).comp hmk).mul
      ((u₁.continuous_continuousRep hs2).comp hmk)
  have heq := congrFun ((hcl.ae_eq_iff_eq volume hcr).mp hae) p.fst
  simpa only [t, TauCeti.mkSpacetime_snd_fst] using heq

/-- Exterior vanishing on `closedBall 0 Rᶜ` transfers from the left factor to `spacetimeMul`. -/
theorem spacetimeMul_mem_obsSourceSubmodule {R : ℝ} {s : ℕ} (hs : 3 ≤ s) {T : ℝ}
    {u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T} (hu₀ : u₀ ∈ TauCeti.obsSourceSubmodule R s T) :
    spacetimeMul hs u₀ u₁ ∈ TauCeti.obsSourceSubmodule R s T := by
  rw [TauCeti.mem_obsSourceSubmodule_iff] at hu₀ ⊢
  refine TauCeti.SpacetimeSobolev.ext fun k hk t ↦ ?_
  rw [TauCeti.SpacetimeSobolev.restrictSpatial_slice, TauCeti.SpacetimeSobolev.zero_slice,
    spacetimeMul_apply, spacetimeMulFun_slice, map_sum]
  refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  rw [mulTerm_of_le hs u₀ u₁ hk hi t, map_smul]
  have hu₀_slice : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) (s - i)
      (u₀.slice i (slice_left_le hk hi) t) = 0 := by
    have h := congrArg (fun f : TauCeti.SpacetimeSobolev _ s T ↦
      f.slice i (slice_left_le hk hi) t) hu₀
    simpa only [TauCeti.SpacetimeSobolev.restrictSpatial_slice,
      TauCeti.SpacetimeSobolev.zero_slice] using h
  rw [restrictL_extCompl_wkpMul_left _ _ _ _ _ hu₀_slice, smul_zero]

/-- Continuous bilinear product restricted to `TauCeti.obsSourceSubmodule R s T` (`3 ≤ s`). -/
def spacetimeMulSub (R : ℝ) {s : ℕ} (hs : 3 ≤ s) (T : ℝ) :
    TauCeti.obsSourceSubmodule R s T →L[ℝ]
      TauCeti.obsSourceSubmodule R s T →L[ℝ] TauCeti.obsSourceSubmodule R s T :=
  LinearMap.mkContinuous₂
    { toFun := fun u₀ ↦
        { toFun := fun u₁ ↦ ⟨spacetimeMul hs u₀.1 u₁.1, spacetimeMul_mem_obsSourceSubmodule hs u₀.2⟩
          map_add' := fun u₁ u₁' ↦ Subtype.ext (map_add (spacetimeMul hs u₀.1) u₁.1 u₁'.1)
          map_smul' := fun c u₁ ↦ Subtype.ext (map_smul (spacetimeMul hs u₀.1) c u₁.1) }
      map_add' := fun u₀ u₀' ↦ LinearMap.ext fun u₁ ↦ Subtype.ext <| by
        change spacetimeMul hs (u₀.1 + u₀'.1) u₁.1 =
          spacetimeMul hs u₀.1 u₁.1 + spacetimeMul hs u₀'.1 u₁.1
        rw [map_add, add_apply]
      map_smul' := fun c u₀ ↦ LinearMap.ext fun u₁ ↦ Subtype.ext <| by
        change spacetimeMul hs (c • u₀.1) u₁.1 = c • spacetimeMul hs u₀.1 u₁.1
        rw [map_smul, smul_apply] }
    (spacetimeMulBound s)
    fun u₀ u₁ ↦ by
      change ‖spacetimeMul hs u₀.1 u₁.1‖ ≤ spacetimeMulBound s * ‖u₀.1‖ * ‖u₁.1‖
      exact ((spacetimeMul hs u₀.1).le_opNorm u₁.1).trans
        (mul_le_mul_of_nonneg_right
          (((spacetimeMul hs).le_opNorm u₀.1).trans
            (mul_le_mul_of_nonneg_right (norm_spacetimeMul_le hs) (norm_nonneg _)))
          (norm_nonneg _))

/-- Subtype coercion identity for `spacetimeMulSub`. -/
@[simp]
theorem coe_spacetimeMulSub (R : ℝ) {s : ℕ} (hs : 3 ≤ s) (T : ℝ)
    (u₀ u₁ : TauCeti.obsSourceSubmodule R s T) :
    (spacetimeMulSub R hs T u₀ u₁ : TauCeti.SpacetimeSobolev ⊤ s T) =
      spacetimeMul hs u₀.1 u₁.1 := (rfl)

/-- Operator-norm bound `‖spacetimeMulSub R hs T‖ ≤ spacetimeMulBound s`. -/
theorem norm_spacetimeMulSub_le (R : ℝ) {s : ℕ} (hs : 3 ≤ s) (T : ℝ) :
    ‖spacetimeMulSub R hs T‖ ≤ spacetimeMulBound s :=
  LinearMap.mkContinuous₂_norm_le _ (spacetimeMulBound_pos s).le _

end HyperbolicWave

end
