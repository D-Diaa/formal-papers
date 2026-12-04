/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlinearGoursat.LocalVolterra

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.Normed

/-!
# Local Existence and `C^m` Regularity Bootstrap for the Planar Nonlinear Goursat Problem

This module proves the inductive `C^k → C^{k+1}` regularity bootstrap for fixed points of the
planar nonlinear Goursat Volterra system and derives both the quantitative box-size local
existence theorem and the clean local existence theorem for `C^m` (`2 ≤ m ≤ ∞`) nonlinearities.

## Main declarations

* `TauCeti.PDE.exists_isNonlinearGoursatSolOn_box_of_contDiffOn`: explicit quantitative local
  existence theorem on `(r₀ - δ, r₀ + δ) ×ˢ (l₀ - δ, l₀ + δ)` for any `C^m` (`2 ≤ m`)
  nonlinearity `H` and `C^m` traces `φ, ψ` (`m : ℕ∞`), with box radius `δ > 0` controlled
  explicitly by an enclosure radius `η > 0`, compact norm bound `M_H`, and compact Lipschitz
  constant `L_H` on `R₀ ×ˢ (closedBall u₀ η ×ˢ closedBall v₀ η ×ˢ closedBall w₀ η)`.
* `TauCeti.PDE.exists_isNonlinearGoursatSolOn_of_contDiffOn`: clean local existence of a `C^m`
  (`2 ≤ m`, `m : ℕ∞`) nonlinear Goursat solution on `(r₀ - δ, r₀ + δ) ×ˢ (l₀ - δ, l₀ + δ)`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

section NonlinearExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffOn_nonlinear_volterra_bootstrap [CompleteSpace E] {m : ℕ∞} (hm : 2 ≤ m)
    {r₀ l₀ : ℝ} {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hr₀ : r₀ ∈ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hl₀ : l₀ ∈ J)
    {D : Set (E × E × E)} (hD : IsOpen D)
    {H : ℝ × ℝ → E → E → E → E}
    (hH : ContDiffOn ℝ m (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2)
      ((I ×ˢ J) ×ˢ D))
    {φ ψ : ℝ → E} (hφ : ContDiffOn ℝ m φ I) (hψ : ContDiffOn ℝ m ψ J)
    (hcompat : φ r₀ = ψ l₀)
    {u v w : ℝ × ℝ → E}
    (hu_cont : ContinuousOn u (I ×ˢ J)) (hv_cont : ContinuousOn v (I ×ˢ J))
    (hw_cont : ContinuousOn w (I ×ˢ J))
    (hmem : ∀ p ∈ I ×ˢ J, (u p, v p, w p) ∈ D)
    (hv_eq : ∀ p ∈ I ×ˢ J,
      v p = deriv φ p.1 + ∫ s in l₀..p.2, H (p.1, s) (u (p.1, s)) (v (p.1, s)) (w (p.1, s)))
    (hw_eq : ∀ p ∈ I ×ˢ J,
      w p = deriv ψ p.2 + ∫ t in r₀..p.1, H (t, p.2) (u (t, p.2)) (v (t, p.2)) (w (t, p.2)))
    (hu_eq : ∀ p ∈ I ×ˢ J, u p = φ p.1 + ∫ s in l₀..p.2, w (p.1, s)) :
    ContDiffOn ℝ m u (I ×ˢ J) ∧ IsNonlinearGoursatSolOn H u (I ×ˢ J) ∧
      EqOn (partialFst u) v (I ×ˢ J) ∧ EqOn (partialSnd u) w (I ×ˢ J) := by
  let U : Set (ℝ × ℝ) := I ×ˢ J
  have hU : IsOpen U := hI.prod hJ
  let G : ℝ × ℝ → E := fun p ↦ H p (u p) (v p) (w p)
  have hG_cont : ContinuousOn G U := by
    have hmap : ContinuousOn (fun p ↦ (p, u p, v p, w p)) U :=
      continuous_id.continuousOn.prodMk (hu_cont.prodMk (hv_cont.prodMk hw_cont))
    exact hH.continuousOn.comp hmap fun p hp ↦ ⟨hp, hmem p hp⟩
  have hderiv_pred : ∀ {n : ℕ∞} {K : Set ℝ} {f : ℝ → E}, IsOpen K → 1 ≤ n →
      ContDiffOn ℝ n f K → ContDiffOn ℝ ((n - 1 : ℕ∞) : WithTop ℕ∞) (deriv f) K := by
    intro n K f hK hn hf
    cases n with
    | top => exact ((contDiffOn_infty_iff_deriv_of_isOpen hK).mp hf).2
    | coe k =>
      rcases k with _ | k
      · simp at hn
      · have hcast : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f K := by
          simpa [Nat.cast_add, Nat.cast_one] using hf
        have hdrv := (contDiffOn_succ_iff_deriv_of_isOpen hK).mp hcast
        simpa [Nat.cast_add, Nat.cast_one] using hdrv.2.2
  have hφ'_cd : ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (deriv φ) I :=
    hderiv_pred hI (le_trans (by norm_num) hm) hφ
  have hψ'_cd : ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (deriv ψ) J :=
    hderiv_pred hJ (le_trans (by norm_num) hm) hψ
  have hftc_snd : ∀ {F W : ℝ × ℝ → E} {c₀ : ℝ → E}, ContinuousOn W U →
      (∀ p ∈ U, F p = c₀ p.1 + ∫ s in l₀..p.2, W (p.1, s)) →
      ∀ p ∈ U, HasDerivAt (fun y ↦ F (p.1, y)) (W p) p.2 := fun {F W c₀} hW hF p hp ↦ by
    have hd := hasDerivAt_verticalIntegral_snd_banach hJ hJc hl₀ hW hp
    refine ((hasDerivAt_const p.2 (c₀ p.1)).add hd).congr_of_eventuallyEq ?_ |>.congr_deriv
      (zero_add _)
    filter_upwards [hJ.mem_nhds hp.2] with y hy
    exact hF (p.1, y) ⟨hp.1, hy⟩
  have hftc_fst : ∀ {F W : ℝ × ℝ → E} {c₀ : ℝ → E}, ContinuousOn W U →
      (∀ p ∈ U, F p = c₀ p.2 + ∫ t in r₀..p.1, W (t, p.2)) →
      ∀ p ∈ U, HasDerivAt (fun x ↦ F (x, p.2)) (W p) p.1 := fun {F W c₀} hW hF p hp ↦ by
    have hd := hasDerivAt_horizontalIntegral_fst_banach hI hIc hr₀ hW hp
    refine ((hasDerivAt_const p.1 (c₀ p.2)).add hd).congr_of_eventuallyEq ?_ |>.congr_deriv
      (zero_add _)
    filter_upwards [hI.mem_nhds hp.1] with x hx
    exact hF (x, p.2) ⟨hx, hp.2⟩
  have hu_vert : ∀ l ∈ J, u (r₀, l) = ψ l := fun l hl ↦ by
    have hweq : ∀ s ∈ Set.uIcc l₀ l, w (r₀, s) = deriv ψ s := fun s hs ↦ by
      simpa using hw_eq (r₀, s) ⟨hr₀, hJc.ordConnected.uIcc_subset hl₀ hl hs⟩
    have hψ_1 : ContDiffOn ℝ 1 ψ (Set.uIcc l₀ l) :=
      (hψ.of_le (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hm)).mono
        (hJc.ordConnected.uIcc_subset hl₀ hl)
    rw [hu_eq (r₀, l) ⟨hr₀, hl⟩, intervalIntegral.integral_congr hweq,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc hψ_1, hcompat]
    abel
  have hu_fst_eq : ∀ p ∈ U, u p = u (r₀, p.2) + ∫ t in r₀..p.1, v (t, p.2) := by
    intro p hp
    have huJ : Set.uIcc l₀ p.2 ⊆ J := hJc.ordConnected.uIcc_subset hl₀ hp.2
    have huI : Set.uIcc r₀ p.1 ⊆ I := hIc.ordConnected.uIcc_subset hr₀ hp.1
    have hK_prod : Set.uIcc r₀ p.1 ×ˢ Set.uIcc l₀ p.2 ⊆ U := Set.prod_mono huI huJ
    have hint_Gt : IntervalIntegrable (fun s ↦ ∫ t in r₀..p.1, G (t, s)) volume l₀ p.2 := by
      have hG_rect : ContinuousOn G (Icc (min r₀ p.1) (max r₀ p.1) ×ˢ
          Icc (min l₀ p.2) (max l₀ p.2)) := hG_cont.mono hK_prod
      have hhor := continuousOn_horizontalIntegral_rect_banach
        (hr₀ := ⟨min_le_left _ _, le_max_left _ _⟩) hG_rect
      exact (hhor.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨⟨min_le_right _ _, le_max_right _ _⟩, hs⟩).intervalIntegrable (μ := volume)
    have hint_Gs : IntervalIntegrable (fun t ↦ ∫ s in l₀..p.2, G (t, s)) volume r₀ p.1 := by
      have hG_rect : ContinuousOn G (Icc (min r₀ p.1) (max r₀ p.1) ×ˢ
          Icc (min l₀ p.2) (max l₀ p.2)) := hG_cont.mono hK_prod
      have hver := continuousOn_verticalIntegral_rect_banach
        (hl₀ := ⟨min_le_left _ _, le_max_left _ _⟩) hG_rect
      exact (hver.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, ⟨min_le_right _ _, le_max_right _ _⟩⟩).intervalIntegrable (μ := volume)
    have hswap : (∫ s in l₀..p.2, ∫ t in r₀..p.1, G (t, s)) =
        ∫ t in r₀..p.1, ∫ s in l₀..p.2, G (t, s) :=
      (intervalIntegral_swap_of_continuousOn_banach
        (hr₀ := ⟨min_le_left _ _, le_max_left _ _⟩) (hr := ⟨min_le_right _ _, le_max_right _ _⟩)
        (hl₀ := ⟨min_le_left _ _, le_max_left _ _⟩) (hl := ⟨min_le_right _ _, le_max_right _ _⟩)
        (hG_cont.mono hK_prod)).symm
    have hφ_1 : ContDiffOn ℝ 1 φ (Set.uIcc r₀ p.1) :=
      (hφ.of_le (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hm)).mono huI
    have hψ_1 : ContDiffOn ℝ 1 ψ (Set.uIcc l₀ p.2) :=
      (hψ.of_le (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hm)).mono huJ
    rw [hu_eq p hp, hu_vert p.2 hp.2,
      intervalIntegral.integral_congr (fun s hs ↦ hw_eq (p.1, s) ⟨hp.1, huJ hs⟩),
      intervalIntegral.integral_add
        ((hψ'_cd.continuousOn.mono huJ).intervalIntegrable (μ := volume)) hint_Gt,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc hψ_1,
      intervalIntegral.integral_congr (fun t ht ↦ hv_eq (t, p.2) ⟨huI ht, hp.2⟩),
      intervalIntegral.integral_add
        ((hφ'_cd.continuousOn.mono huI).intervalIntegrable (μ := volume)) hint_Gs,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc hφ_1, hswap, hcompat]
    abel
  have hu_snd_deriv := hftc_snd (F := u) (c₀ := φ) hw_cont hu_eq
  have hu_fst_deriv := hftc_fst (F := u) (c₀ := fun y ↦ u (r₀, y)) hv_cont hu_fst_eq
  have hv_snd_deriv := hftc_snd (F := v) (c₀ := deriv φ) hG_cont hv_eq
  have hw_fst_deriv := hftc_fst (F := w) (c₀ := deriv ψ) hG_cont hw_eq
  have hstep_v : ∀ {k : ℕ} {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀)
      (hJ₀c : Convex ℝ J₀) {l₁ : ℝ} (hl₁ : l₁ ∈ J₀)
      {D₀ : Set (E × E × E)} (hD₀ : IsOpen D₀)
      {H₀ : ℝ × ℝ → E → E → E → E}
      (hH₀ : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (fun z : (ℝ × ℝ) × E × E × E ↦ H₀ z.1 z.2.1 z.2.2.1 z.2.2.2) ((I₀ ×ˢ J₀) ×ˢ D₀))
      {φ₀ : ℝ → E} (hφ₀' : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv φ₀) I₀)
      {u₀ v₀ w₀ : ℝ × ℝ → E}
      (hu₀k : ContDiffOn ℝ k u₀ (I₀ ×ˢ J₀)) (hv₀k : ContDiffOn ℝ k v₀ (I₀ ×ˢ J₀))
      (hw₀k : ContDiffOn ℝ k w₀ (I₀ ×ˢ J₀))
      (hmem₀ : ∀ p ∈ I₀ ×ˢ J₀, (u₀ p, v₀ p, w₀ p) ∈ D₀)
      (hu₀_fst : ∀ p ∈ I₀ ×ˢ J₀, HasDerivAt (fun x ↦ u₀ (x, p.2)) (v₀ p) p.1)
      (hw₀_fst : ∀ p ∈ I₀ ×ˢ J₀,
        HasDerivAt (fun x ↦ w₀ (x, p.2)) (H₀ p (u₀ p) (v₀ p) (w₀ p)) p.1)
      (hv₀_eq : ∀ p ∈ I₀ ×ˢ J₀,
        v₀ p = deriv φ₀ p.1 +
          ∫ s in l₁..p.2, H₀ (p.1, s) (u₀ (p.1, s)) (v₀ (p.1, s)) (w₀ (p.1, s))),
      ContDiffOn ℝ (k + 1 : ℕ) v₀ (I₀ ×ˢ J₀) := by
    intro k I₀ J₀ hI₀ hJ₀ hJ₀c l₁ hl₁ D₀ hD₀ H₀ hH₀ φ₀ hφ₀' u₀ v₀ w₀
      hu₀k hv₀k hw₀k hmem₀ hu₀_fst hw₀_fst hv₀_eq
    let U₀ := I₀ ×ˢ J₀
    have hU₀ : IsOpen U₀ := hI₀.prod hJ₀
    have hU₀_prod : IsOpen (U₀ ×ˢ D₀) := hU₀.prod hD₀
    let H₀_pack : (ℝ × ℝ) × E × E × E → E := fun z ↦ H₀ z.1 z.2.1 z.2.2.1 z.2.2.2
    let G₀ : ℝ × ℝ → E := fun p ↦ H₀ p (u₀ p) (v₀ p) (w₀ p)
    have hH₀_k : ContDiffOn ℝ k H₀_pack (U₀ ×ˢ D₀) :=
      hH₀.of_le (by exact_mod_cast Nat.le_succ k)
    have hH₀_1 : ContDiffOn ℝ 1 H₀_pack (U₀ ×ˢ D₀) :=
      hH₀.of_le (by exact_mod_cast Nat.succ_pos k)
    have hG₀_k : ContDiffOn ℝ k G₀ U₀ :=
      hH₀_k.comp (contDiffOn_id.prodMk (hu₀k.prodMk (hv₀k.prodMk hw₀k)))
        fun p hp ↦ ⟨hp, hmem₀ p hp⟩
    have hH₀_fderiv : ContDiffOn ℝ k (fderiv ℝ H₀_pack) (U₀ ×ˢ D₀) := by
      have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = ((k : WithTop ℕ∞) + 1) := by push_cast; rfl
      exact hH₀.fderiv_of_isOpen hU₀_prod (hcast ▸ le_rfl)
    have hDF₀_k : ContDiffOn ℝ k (fun p ↦ fderiv ℝ H₀_pack (p, u₀ p, v₀ p, w₀ p)) U₀ :=
      hH₀_fderiv.comp (contDiffOn_id.prodMk (hu₀k.prodMk (hv₀k.prodMk hw₀k)))
        fun p hp ↦ ⟨hp, hmem₀ p hp⟩
    let embX : (ℝ × ℝ) × E × E × E := ((1, 0), 0, 0, 0)
    let embU : E →L[ℝ] ((ℝ × ℝ) × E × E × E) :=
      (0 : E →L[ℝ] (ℝ × ℝ)).prod
        ((ContinuousLinearMap.id ℝ E).prod ((0 : E →L[ℝ] E).prod (0 : E →L[ℝ] E)))
    let embV : E →L[ℝ] ((ℝ × ℝ) × E × E × E) :=
      (0 : E →L[ℝ] (ℝ × ℝ)).prod
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)))
    let embW : E →L[ℝ] ((ℝ × ℝ) × E × E × E) :=
      (0 : E →L[ℝ] (ℝ × ℝ)).prod
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))
    let A₀ : ℝ × ℝ → E →L[ℝ] E := fun p ↦
      (fderiv ℝ H₀_pack (p, u₀ p, v₀ p, w₀ p)).comp embV
    let B₀ : ℝ × ℝ → E := fun p ↦
      fderiv ℝ H₀_pack (p, u₀ p, v₀ p, w₀ p) (embX + embU (v₀ p) + embW (G₀ p))
    have hA₀_k : ContDiffOn ℝ k A₀ U₀ :=
      (((ContinuousLinearMap.compL ℝ E ((ℝ × ℝ) × E × E × E) E).flip embV).contDiff).comp_contDiffOn
        hDF₀_k
    have hB₀_k : ContDiffOn ℝ k B₀ U₀ :=
      hDF₀_k.clm_apply
        ((contDiffOn_const.add ((embU.contDiff).comp_contDiffOn hv₀k)).add
          ((embW.contDiff).comp_contDiffOn hG₀_k))
    have hφ₀''_k : ContDiffOn ℝ k (deriv (deriv φ₀)) I₀ := by
      have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = ((k : WithTop ℕ∞) + 1) := by push_cast; rfl
      exact (contDiffOn_succ_iff_deriv_of_isOpen hI₀).mp (hcast ▸ hφ₀') |>.2.2
    have hφ₀'_diff : ∀ r ∈ I₀, HasDerivAt (deriv φ₀) (deriv (deriv φ₀) r) r := fun r hr ↦
      ((hφ₀'.contDiffAt (hI₀.mem_nhds hr)).differentiableAt
        (by exact_mod_cast (Nat.succ_pos k).ne')).hasDerivAt
    obtain ⟨Vx₀, hVx₀_cont, hVx₀_eq⟩ := linear_volterra_global_extension hI₀ hJ₀ hJ₀c hl₁
      hA₀_k.continuousOn hB₀_k.continuousOn hφ₀''_k.continuousOn
    have hVx₀_eq' : ∀ p ∈ U₀,
        Vx₀ p = deriv (deriv φ₀) p.1 + ∫ s in l₁..p.2,
          fderiv ℝ H₀_pack ((p.1, s), u₀ (p.1, s), v₀ (p.1, s), w₀ (p.1, s))
            (((1 : ℝ), (0 : ℝ)), v₀ (p.1, s), Vx₀ (p.1, s), G₀ (p.1, s)) := by
      intro p hp
      rw [hVx₀_eq p hp]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hsplit : (((1 : ℝ), (0 : ℝ)), v₀ (p.1, s), Vx₀ (p.1, s), G₀ (p.1, s)) =
          embV (Vx₀ (p.1, s)) + (embX + embU (v₀ (p.1, s)) + embW (G₀ (p.1, s))) := by
        ext <;> simp [embX, embU, embV, embW]
      rw [hsplit, map_add]; rfl
    have hv₀_fst : ∀ p ∈ U₀, HasDerivAt (fun x ↦ v₀ (x, p.2)) (Vx₀ p) p.1 :=
      hasDerivAt_nonlinear_volterra_fst hI₀ hJ₀ hJ₀c hl₁ hD₀ hH₀_1
        hφ₀''_k.continuousOn hφ₀'_diff
        hu₀k.continuousOn hv₀k.continuousOn hw₀k.continuousOn hVx₀_cont
        hmem₀ hu₀_fst hw₀_fst hv₀_eq hVx₀_eq'
    have hv₀_snd : ∀ p ∈ U₀, HasDerivAt (fun y ↦ v₀ (p.1, y)) (G₀ p) p.2 := by
      intro p hp
      have hd := hasDerivAt_verticalIntegral_snd_banach hJ₀ hJ₀c hl₁ hG₀_k.continuousOn hp
      refine ((hasDerivAt_const p.2 (deriv φ₀ p.1)).add hd).congr_of_eventuallyEq
        ?_ |>.congr_deriv (zero_add _)
      filter_upwards [hJ₀.mem_nhds hp.2] with y hy
      exact hv₀_eq (p.1, y) ⟨hp.1, hy⟩
    have hVx₀_k : ContDiffOn ℝ k Vx₀ U₀ :=
      contDiffOn_linear_volterra hI₀ hJ₀ hJ₀c hl₁ hA₀_k hB₀_k hφ₀''_k hVx₀_cont hVx₀_eq
    exact_mod_cast contDiffOn_succ_of_hasDerivAt_slices_banach hU₀ hVx₀_k hG₀_k hv₀_fst hv₀_snd
  have hboot_vw : ∀ k : ℕ, ((k : ℕ∞) ≤ m - 1) →
      ContDiffOn ℝ k v U ∧ ContDiffOn ℝ k w U ∧ ContDiffOn ℝ (k + 1 : ℕ) u U := by
    intro k hk_sub
    induction k with
    | zero =>
      simp only [Nat.cast_zero, contDiffOn_zero, zero_add]
      have hu_c1 : ContDiffOn ℝ (1 : ℕ) u U := by
        exact_mod_cast contDiffOn_succ_of_hasDerivAt_slices_banach hU
          (by simpa [contDiffOn_zero] using hv_cont)
          (by simpa [contDiffOn_zero] using hw_cont) hu_fst_deriv hu_snd_deriv
      exact ⟨hv_cont, hw_cont, hu_c1⟩
    | succ k ih =>
      have hk_le : (k : ℕ∞) ≤ m - 1 := (Nat.cast_le.mpr (Nat.le_succ k)).trans hk_sub
      rcases ih hk_le with ⟨hvk, hwk, huk1⟩
      have huk : ContDiffOn ℝ k u U := huk1.of_le (by exact_mod_cast Nat.le_succ k)
      have hk1_m : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
        have h1 : (k + 1 : ℕ∞) ≤ m := le_trans hk_sub tsub_le_self
        exact_mod_cast h1
      have hk1_m1 : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((m - 1 : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast hk_sub
      have hv_succ : ContDiffOn ℝ (k + 1 : ℕ) v U :=
        hstep_v hI hJ hJc hl₀ hD (hH.of_le hk1_m) (hφ'_cd.of_le hk1_m1)
          huk hvk hwk hmem hu_fst_deriv hw_fst_deriv hv_eq
      let swapP : (ℝ × ℝ) × E × E × E → (ℝ × ℝ) × E × E × E := fun z ↦
        ((z.1.2, z.1.1), z.2.1, z.2.2.2, z.2.2.1)
      let D_sw : Set (E × E × E) := {x : E × E × E | (x.1, x.2.2, x.2.1) ∈ D}
      let H_sw : ℝ × ℝ → E → E → E → E := fun q u0 w0 v0 ↦ H (q.2, q.1) u0 v0 w0
      have hswapP_cd : ContDiff ℝ ∞ swapP :=
        (contDiff_snd.comp contDiff_fst |>.prodMk (contDiff_fst.comp contDiff_fst)).prodMk
          ((contDiff_fst.comp contDiff_snd).prodMk
            ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).prodMk
              (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))
      have hD_sw_open : IsOpen D_sw := hD.preimage
        (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_snd)))
      have hH_sw_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
          (fun z : (ℝ × ℝ) × E × E × E ↦ H_sw z.1 z.2.1 z.2.2.1 z.2.2.2) ((J ×ˢ I) ×ˢ D_sw) :=
        (hH.of_le hk1_m).comp (hswapP_cd.contDiffOn.of_le (by simp))
          fun z (hz : z ∈ (J ×ˢ I) ×ˢ D_sw) ↦ ⟨⟨hz.1.2, hz.1.1⟩, hz.2⟩
      have hsw_cd : ∀ {n : WithTop ℕ∞} {f : ℝ × ℝ → E}, ContDiffOn ℝ n f U →
          ContDiffOn ℝ n (f ∘ Prod.swap) (J ×ˢ I) := fun hf ↦
        hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ ⟨hq.2, hq.1⟩
      have hw_sw_succ : ContDiffOn ℝ (k + 1 : ℕ) (w ∘ Prod.swap) (J ×ˢ I) :=
        hstep_v hJ hI hIc hr₀ hD_sw_open hH_sw_cd (hψ'_cd.of_le hk1_m1)
          (hsw_cd huk) (hsw_cd hwk) (hsw_cd hvk)
          (fun q hq ↦ hmem (q.2, q.1) ⟨hq.2, hq.1⟩)
          (fun q hq ↦ hu_snd_deriv (q.2, q.1) ⟨hq.2, hq.1⟩)
          (fun q hq ↦ hv_snd_deriv (q.2, q.1) ⟨hq.2, hq.1⟩)
          (fun q hq ↦ hw_eq (q.2, q.1) ⟨hq.2, hq.1⟩)
      have hw_succ : ContDiffOn ℝ (k + 1 : ℕ) w U :=
        (hw_sw_succ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
          fun _ (hp : _ ∈ U) ↦ ⟨hp.2, hp.1⟩).congr fun _ _ ↦ rfl
      have hu_succ : ContDiffOn ℝ (k + 1 + 1 : ℕ) u U := by
        have h1 : ContDiffOn ℝ ((k + 1 : WithTop ℕ∞) + 1) u U :=
          contDiffOn_succ_of_hasDerivAt_slices_banach hU hv_succ hw_succ hu_fst_deriv hu_snd_deriv
        simpa [Nat.cast_add, Nat.cast_one] using h1
      exact ⟨hv_succ, hw_succ, hu_succ⟩
  have hu_cm : ContDiffOn ℝ m u U := by
    cases m with
    | top =>
      rw [contDiffOn_infty]
      intro n
      rcases n with _ | n
      · simpa only [Nat.cast_zero, contDiffOn_zero] using hu_cont
      · exact (hboot_vw n (by simp)).2.2
    | coe n =>
      rcases n with _ | n
      · simp at hm
      · have hn_sub : (n : ℕ∞) ≤ (↑(n + 1) - 1 : ℕ∞) := by simp
        exact (hboot_vw n hn_sub).2.2
  have hpfst : EqOn (partialFst u) v U := fun p hp ↦ by
    rw [partialFst_def]; exact (hu_fst_deriv p hp).deriv
  have hpsnd : EqOn (partialSnd u) w U := fun p hp ↦ by
    rw [partialSnd_def]; exact (hu_snd_deriv p hp).deriv
  have hm2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
  refine ⟨hu_cm, ⟨hu_cm.of_le hm2, fun p hp ↦ ?_⟩, hpfst, hpsnd⟩
  rw [partialSnd_congrOn hU hp hpfst, partialSnd_def, (hv_snd_deriv p hp).deriv,
    hpfst hp, hpsnd hp]

/-- **Quantitative local existence and `C^m` (`2 ≤ m ≤ ∞`) regularity for the planar nonlinear
hyperbolic Goursat problem**:
Given `C^m` nonlinearity `H` on open `Ω ×ˢ D` (with `p₀ = (r₀, l₀) ∈ Ω` and
`(u₀, v₀, w₀) = (φ r₀, deriv φ r₀, deriv ψ l₀)`), an enclosure radius `η > 0` with closed ball
inside `D`, a uniform bound `M_H ≥ 0` and Lipschitz constant `L_H ≥ 0` for `H` on
`R₀ ×ˢ B₀`, and a square radius `δ > 0` satisfying the explicit size conditions:
1. `[r₀ - δ, r₀ + δ] ×ˢ [l₀ - δ, l₀ + δ] ⊆ Ω`, `[r₀ - δ, r₀ + δ] ⊆ I₀`, `[l₀ - δ, l₀ + δ] ⊆ J₀`;
2. `‖φ r - φ r₀‖ ≤ η / 4`, `‖deriv φ r - deriv φ r₀‖ ≤ η / 4`, `‖deriv ψ l - deriv ψ l₀‖ ≤ η / 4`;
3. `(‖deriv ψ l₀‖ + η / 4 + M_H * δ) * δ ≤ η / 2`, `M_H * δ ≤ η / 2`, and
   `3 * L_H * δ * (1 + δ) ≤ 1 / 2`;
there exists a `C^m` nonlinear Goursat solution `u` on the open rectangle
`(r₀ - δ, r₀ + δ) ×ˢ (l₀ - δ, l₀ + δ)` matching `φ, ψ` along `l = l₀` and `r = r₀`, and staying
inside the closed `η`-ball around `(u₀, v₀, w₀)`. -/
theorem exists_isNonlinearGoursatSolOn_box_of_contDiffOn [CompleteSpace E] {m : ℕ∞} (hm : 2 ≤ m)
    {r₀ l₀ δ η M_H L_H : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    {Ω : Set (ℝ × ℝ)} {D : Set (E × E × E)} (hD : IsOpen D)
    {H : ℝ × ℝ → E → E → E → E}
    (hH : ContDiffOn ℝ m (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) (Ω ×ˢ D))
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀)
    {φ ψ : ℝ → E} (hφ : ContDiffOn ℝ m φ I₀) (hψ : ContDiffOn ℝ m ψ J₀)
    (hcompat : φ r₀ = ψ l₀)
    (hR_sub_Ω : Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ) ⊆ Ω)
    (hI_sub : Icc (r₀ - δ) (r₀ + δ) ⊆ I₀) (hJ_sub : Icc (l₀ - δ) (l₀ + δ) ⊆ J₀)
    (hB_sub_D : (Metric.closedBall (φ r₀) η ×ˢ
      (Metric.closedBall (deriv φ r₀) η ×ˢ Metric.closedBall (deriv ψ l₀) η)) ⊆ D)
    (hφ_bd : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), ‖φ r - φ r₀‖ ≤ η / 4)
    (hφ'_bd : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), ‖deriv φ r - deriv φ r₀‖ ≤ η / 4)
    (hψ'_bd : ∀ l ∈ Icc (l₀ - δ) (l₀ + δ), ‖deriv ψ l - deriv ψ l₀‖ ≤ η / 4)
    (hH_bd : ∀ p ∈ Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ),
      ∀ u ∈ Metric.closedBall (φ r₀) η, ∀ v ∈ Metric.closedBall (deriv φ r₀) η,
      ∀ w ∈ Metric.closedBall (deriv ψ l₀) η, ‖H p u v w‖ ≤ M_H)
    (hH_lip : ∀ p ∈ Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ),
      ∀ u₁ ∈ Metric.closedBall (φ r₀) η, ∀ u₂ ∈ Metric.closedBall (φ r₀) η,
      ∀ v₁ ∈ Metric.closedBall (deriv φ r₀) η, ∀ v₂ ∈ Metric.closedBall (deriv φ r₀) η,
      ∀ w₁ ∈ Metric.closedBall (deriv ψ l₀) η, ∀ w₂ ∈ Metric.closedBall (deriv ψ l₀) η,
        ‖H p u₁ v₁ w₁ - H p u₂ v₂ w₂‖ ≤ L_H * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖))
    (hstep_u : (‖deriv ψ l₀‖ + η / 4 + M_H * δ) * δ ≤ η / 2)
    (hstep_H : M_H * δ ≤ η / 2)
    (hcontr_bd : 3 * L_H * δ * (1 + δ) ≤ 1 / 2) :
    ∃ u : ℝ × ℝ → E,
      ContDiffOn ℝ m u (Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (l₀ - δ) (l₀ + δ)) ∧
      IsNonlinearGoursatSolOn H u (Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (l₀ - δ) (l₀ + δ)) ∧
      (∀ p ∈ Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (l₀ - δ) (l₀ + δ),
        u p ∈ Metric.closedBall (φ r₀) η ∧
        partialFst u p ∈ Metric.closedBall (deriv φ r₀) η ∧
        partialSnd u p ∈ Metric.closedBall (deriv ψ l₀) η) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), u (r, l₀) = φ r) ∧
      (∀ l ∈ Ioo (l₀ - δ) (l₀ + δ), u (r₀, l) = ψ l) := by
  let I := Ioo (r₀ - δ) (r₀ + δ)
  let J := Ioo (l₀ - δ) (l₀ + δ)
  let R := Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ)
  let U := I ×ˢ J
  have hU_sub_R : U ⊆ R := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hU_sub_Ω : U ⊆ Ω := hU_sub_R.trans hR_sub_Ω
  have hI_sub₀ : I ⊆ I₀ := Ioo_subset_Icc_self.trans hI_sub
  have hJ_sub₀ : J ⊆ J₀ := Ioo_subset_Icc_self.trans hJ_sub
  have h12 : ((1 : WithTop ℕ∞) + 1) ≤ (m : WithTop ℕ∞) := by
    have h2m : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
    simpa [one_add_one_eq_two] using h2m
  have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) I₀ :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI₀).mp (hφ.of_le h12) |>.2.2
  have hψ'_cd : ContDiffOn ℝ 1 (deriv ψ) J₀ :=
    (contDiffOn_succ_iff_deriv_of_isOpen hJ₀).mp (hψ.of_le h12) |>.2.2
  obtain ⟨u, v, w, hu_c, hv_c, hw_c, hmem_B, hvol⟩ :=
    exists_nonlinear_volterra_fixedPoint_on_rect hδ hη hM hL rfl rfl
      (hφ.continuousOn.mono hI_sub) (hφ'_cd.continuousOn.mono hI_sub)
      (hψ'_cd.continuousOn.mono hJ_sub) hφ_bd hφ'_bd hψ'_bd
      (hH.continuousOn.mono (Set.prod_mono hR_sub_Ω hB_sub_D))
      hH_bd hH_lip hstep_u hstep_H hcontr_bd
  have hr₀I : r₀ ∈ I := ⟨by linarith, by linarith⟩
  have hl₀J : l₀ ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨hucm, husol, hpfst, hpsnd⟩ :=
    contDiffOn_nonlinear_volterra_bootstrap hm isOpen_Ioo (convex_Ioo _ _) hr₀I
      isOpen_Ioo (convex_Ioo _ _) hl₀J hD (hH.mono (Set.prod_mono hU_sub_Ω Subset.rfl))
      (hφ.mono hI_sub₀) (hψ.mono hJ_sub₀) hcompat
      (hu_c.mono hU_sub_R) (hv_c.mono hU_sub_R) (hw_c.mono hU_sub_R)
      (fun p hp ↦ hB_sub_D (hmem_B p (hU_sub_R hp)))
      (fun p hp ↦ (hvol p (hU_sub_R hp)).1)
      (fun p hp ↦ (hvol p (hU_sub_R hp)).2.1)
      (fun p hp ↦ (hvol p (hU_sub_R hp)).2.2)
  refine ⟨u, hucm, husol, fun p hp ↦ ?_,
    fun r hr ↦ by simpa using (hvol (r, l₀) (hU_sub_R ⟨hr, hl₀J⟩)).2.2,
    fun l hl ↦ ?_⟩
  · have hB := hmem_B p (hU_sub_R hp)
    rw [hpfst hp, hpsnd hp]; exact hB
  · have hweq : ∀ s ∈ Set.uIcc l₀ l, w (r₀, s) = deriv ψ s := fun s hs ↦ by
      have hsJ : s ∈ J := (convex_Ioo _ _).ordConnected.uIcc_subset hl₀J hl hs
      simpa using (hvol (r₀, s) (hU_sub_R ⟨hr₀I, hsJ⟩)).2.1
    have hψ_1 : ContDiffOn ℝ 1 ψ (Set.uIcc l₀ l) :=
      (hψ.of_le (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hm)).mono
        (((convex_Ioo _ _).ordConnected.uIcc_subset hl₀J hl).trans hJ_sub₀)
    rw [(hvol (r₀, l) (hU_sub_R ⟨hr₀I, hl⟩)).2.2, intervalIntegral.integral_congr hweq,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc hψ_1, hcompat]
    abel

/-- **Local existence and `C^m` (`2 ≤ m ≤ ∞`) regularity for the planar nonlinear hyperbolic
Goursat problem**:
Given `C^m` nonlinearity `H` on open `Ω ×ˢ D`, point `(r₀, l₀) ∈ Ω`, `C^m` characteristic data
`φ` on open `I₀ ∋ r₀` and `ψ` on open `J₀ ∋ l₀` with `φ r₀ = ψ l₀` and
`(φ r₀, deriv φ r₀, deriv ψ l₀) ∈ D`, there exists `δ > 0` and a `C^m` nonlinear Goursat
solution `u` on `(r₀ - δ, r₀ + δ) ×ˢ (l₀ - δ, l₀ + δ)` matching `φ, ψ` along `l = l₀` and `r = r₀`.
-/
theorem exists_isNonlinearGoursatSolOn_of_contDiffOn [CompleteSpace E] {m : ℕ∞} (hm : 2 ≤ m)
    {r₀ l₀ : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {D : Set (E × E × E)} (hD : IsOpen D)
    {H : ℝ × ℝ → E → E → E → E}
    (hH : ContDiffOn ℝ m (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) (Ω ×ˢ D))
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hr₀ : r₀ ∈ I₀) (hJ₀ : IsOpen J₀) (hl₀ : l₀ ∈ J₀)
    (hp₀ : (r₀, l₀) ∈ Ω) {φ ψ : ℝ → E} (hφ : ContDiffOn ℝ m φ I₀) (hψ : ContDiffOn ℝ m ψ J₀)
    (hcompat : φ r₀ = ψ l₀)
    (hinit_mem : (φ r₀, deriv φ r₀, deriv ψ l₀) ∈ D) :
    ∃ δ > 0, ∃ u : ℝ × ℝ → E,
      ContDiffOn ℝ m u (Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (l₀ - δ) (l₀ + δ)) ∧
      IsNonlinearGoursatSolOn H u (Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (l₀ - δ) (l₀ + δ)) ∧
      (Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (l₀ - δ) (l₀ + δ) ⊆ Ω) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), u (r, l₀) = φ r) ∧
      (∀ l ∈ Ioo (l₀ - δ) (l₀ + δ), u (r₀, l) = ψ l) := by
  let H_pack : (ℝ × ℝ) × E × E × E → E := fun z ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2
  have hU_prod : IsOpen (Ω ×ˢ D) := hΩ.prod hD
  have h1m : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hm
  have h12 : ((1 : WithTop ℕ∞) + 1) ≤ (m : WithTop ℕ∞) := by
    have h2m : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
    simpa [one_add_one_eq_two] using h2m
  have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) I₀ :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI₀).mp (hφ.of_le h12) |>.2.2
  have hψ'_cd : ContDiffOn ℝ 1 (deriv ψ) J₀ :=
    (contDiffOn_succ_iff_deriv_of_isOpen hJ₀).mp (hψ.of_le h12) |>.2.2
  obtain ⟨δ_Ω, hδ_Ω, hball_Ω⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hp₀)
  obtain ⟨δ_I, hδ_I, hball_I⟩ := Metric.mem_nhds_iff.mp (hI₀.mem_nhds hr₀)
  obtain ⟨δ_J, hδ_J, hball_J⟩ := Metric.mem_nhds_iff.mp (hJ₀.mem_nhds hl₀)
  obtain ⟨η, hη, hball_D⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hinit_mem)
  let η₁ := η / 2
  have hη₁ : 0 < η₁ := half_pos hη
  let B₀ : Set (E × E × E) :=
    Metric.closedBall (φ r₀) η₁ ×ˢ
      (Metric.closedBall (deriv φ r₀) η₁ ×ˢ Metric.closedBall (deriv ψ l₀) η₁)
  have hB₀_sub : B₀ ⊆ D := by
    rintro ⟨u0, v0, w0⟩ ⟨hu0, hv0, hw0⟩
    refine hball_D ?_
    rw [Metric.mem_ball]
    refine max_lt (hu0.trans_lt (half_lt_self hη))
      (max_lt (hv0.trans_lt (half_lt_self hη)) (hw0.trans_lt (half_lt_self hη)))
  let δ₀ : ℝ := min (δ_Ω / 2) (min (δ_I / 2) (δ_J / 2))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ_Ω) (lt_min (half_pos hδ_I) (half_pos hδ_J))
  let hH_fderiv : ContDiffOn ℝ 0 (fderiv ℝ H_pack) (Ω ×ˢ D) :=
    (hH.of_le h1m).fderiv_of_isOpen hU_prod le_rfl
  let z₀ : (ℝ × ℝ) × E × E × E := ((r₀, l₀), φ r₀, deriv φ r₀, deriv ψ l₀)
  have hz₀_mem : z₀ ∈ Ω ×ˢ D := ⟨hp₀, hinit_mem⟩
  have hDF_at : ContinuousAt (fderiv ℝ H_pack) z₀ :=
    hH_fderiv.continuousOn.continuousAt (hU_prod.mem_nhds hz₀_mem)
  obtain ⟨ρ_b, hρ_b, hball_DF⟩ :=
    Metric.mem_nhds_iff.mp (hDF_at.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one))
  obtain ⟨ρ_u, hρ_u, hball_u⟩ :=
    Metric.mem_nhds_iff.mp (hU_prod.mem_nhds hz₀_mem)
  let ρ := min ρ_b ρ_u
  have hρ : 0 < ρ := lt_min hρ_b hρ_u
  let η₂ : ℝ := min η₁ (ρ / 2)
  have hη₂ : 0 < η₂ := lt_min hη₁ (half_pos hρ)
  let M_DF : ℝ := ‖fderiv ℝ H_pack z₀‖ + 1
  have hM_DF : 0 ≤ M_DF := by dsimp [M_DF]; positivity
  let M_H : ℝ := ‖H_pack z₀‖ + M_DF * ρ
  have hM_H : 0 ≤ M_H := by dsimp [M_H]; positivity
  let L_H : ℝ := 3 * M_DF
  have hL_H : 0 ≤ L_H := by dsimp [L_H]; positivity
  have hball_M_DF : ∀ z ∈ Metric.ball z₀ ρ, z ∈ Ω ×ˢ D ∧ ‖fderiv ℝ H_pack z‖ ≤ M_DF := by
    intro z hz
    rw [Metric.mem_ball] at hz
    refine ⟨hball_u (hz.trans_le (min_le_right _ _)), ?_⟩
    have hd : dist (fderiv ℝ H_pack z) (fderiv ℝ H_pack z₀) < 1 :=
      hball_DF (hz.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hd
    have h1 : ‖fderiv ℝ H_pack z‖ ≤ ‖fderiv ℝ H_pack z - fderiv ℝ H_pack z₀‖ +
        ‖fderiv ℝ H_pack z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (fderiv ℝ H_pack z - fderiv ℝ H_pack z₀)
        (fderiv ℝ H_pack z₀)
    dsimp [M_DF]; linarith
  have hball_lip : ∀ z₁ ∈ Metric.ball z₀ ρ, ∀ z₂ ∈ Metric.ball z₀ ρ,
      ‖H_pack z₁ - H_pack z₂‖ ≤ M_DF * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦
    (convex_ball z₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ ((hH.of_le h1m).contDiffAt (hU_prod.mem_nhds (hball_M_DF y hy).1)
        |>.differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ (hball_M_DF y hy).2) hz₂ hz₁
  have hφ_cont : ContinuousAt φ r₀ := (hφ.continuousOn.continuousAt (hI₀.mem_nhds hr₀))
  have hφ'_cont : ContinuousAt (deriv φ) r₀ := (hφ'_cd.continuousOn.continuousAt (hI₀.mem_nhds hr₀))
  have hψ'_cont : ContinuousAt (deriv ψ) l₀ := (hψ'_cd.continuousOn.continuousAt (hJ₀.mem_nhds hl₀))
  obtain ⟨δ_φ, hδ_φ, hball_φ⟩ :=
    Metric.mem_nhds_iff.mp (hφ_cont.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (by positivity : 0 < η₂ / 4)))
  obtain ⟨δ_φ', hδ_φ', hball_φ'⟩ :=
    Metric.mem_nhds_iff.mp (hφ'_cont.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (by positivity : 0 < η₂ / 4)))
  obtain ⟨δ_ψ', hδ_ψ', hball_ψ'⟩ :=
    Metric.mem_nhds_iff.mp (hψ'_cont.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (by positivity : 0 < η₂ / 4)))
  let c_u : ℝ := ‖deriv ψ l₀‖ + η₂ / 4 + M_H + 1
  have hc_u : 0 < c_u := by dsimp [c_u]; positivity
  let c_c : ℝ := 3 * L_H + 1
  have hc_c : 0 < c_c := by dsimp [c_c]; positivity
  let δ : ℝ := min (min δ₀ (ρ / 2)) (min (min (δ_φ / 2) (min (δ_φ' / 2) (δ_ψ' / 2)))
    (min 1 (min (η₂ / (2 * c_u)) (min (η₂ / (2 * (M_H + 1))) (1 / (4 * c_c))))))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (half_pos hρ))
    (lt_min (lt_min (half_pos hδ_φ) (lt_min (half_pos hδ_φ') (half_pos hδ_ψ')))
      (lt_min zero_lt_one (lt_min (div_pos hη₂ (by positivity))
        (lt_min (div_pos hη₂ (by positivity)) (div_pos zero_lt_one (by positivity))))))
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_ρ : δ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_1 : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hI_sub : Icc (r₀ - δ) (r₀ + δ) ⊆ I₀ := fun r hr ↦ hball_I (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ ≤ δ_I / 2 := hδ_le_δ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    constructor <;> linarith [hr.1, hr.2, hδ_I])
  have hJ_sub : Icc (l₀ - δ) (l₀ + δ) ⊆ J₀ := fun l hl ↦ hball_J (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ ≤ δ_J / 2 := hδ_le_δ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    constructor <;> linarith [hl.1, hl.2, hδ_J])
  have hR_sub_Ω : Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ) ⊆ Ω := fun q hq ↦ hball_Ω (by
    rw [Metric.mem_ball, Prod.dist_eq]
    have hle : δ ≤ δ_Ω / 2 := hδ_le_δ₀.trans (min_le_left _ _)
    refine max_lt ?_ ?_ <;> rw [Real.dist_eq, abs_lt]
    · constructor <;> linarith [hq.1.1, hq.1.2, hδ_Ω]
    · constructor <;> linarith [hq.2.1, hq.2.2, hδ_Ω])
  have hB₂_sub_D : (Metric.closedBall (φ r₀) η₂ ×ˢ
      (Metric.closedBall (deriv φ r₀) η₂ ×ˢ Metric.closedBall (deriv ψ l₀) η₂)) ⊆ D := by
    rintro ⟨u0, v0, w0⟩ ⟨hu0, hv0, hw0⟩
    rw [Metric.mem_closedBall] at hu0 hv0 hw0
    exact hB₀_sub ⟨hu0.trans (min_le_left _ _), hv0.trans (min_le_left _ _),
      hw0.trans (min_le_left _ _)⟩
  have hmem_ball : ∀ p ∈ Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ),
      ∀ u ∈ Metric.closedBall (φ r₀) η₂, ∀ v ∈ Metric.closedBall (deriv φ r₀) η₂,
      ∀ w ∈ Metric.closedBall (deriv ψ l₀) η₂, (p, u, v, w) ∈ Metric.ball z₀ ρ := by
    intro p hp u hu v hv w hw
    rw [Metric.mem_ball]
    refine max_lt ?_ (max_lt (hu.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ)))
      (max_lt (hv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ)))
        (hw.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ)))))
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_ <;> rw [Real.dist_eq, abs_lt]
    · constructor <;> linarith [hp.1.1, hp.1.2, hδ_le_ρ, hρ]
    · constructor <;> linarith [hp.2.1, hp.2.2, hδ_le_ρ, hρ]
  have hφ_bd : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), ‖φ r - φ r₀‖ ≤ η₂ / 4 := fun r hr ↦ by
    have hr' : dist r r₀ < δ_φ := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ_φ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      constructor <;> linarith [hr.1, hr.2, hδ_φ]
    have hm : φ r ∈ Metric.ball (φ r₀) (η₂ / 4) := hball_φ hr'
    rw [Metric.mem_ball, dist_eq_norm] at hm; exact hm.le
  have hφ'_bd : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), ‖deriv φ r - deriv φ r₀‖ ≤ η₂ / 4 := fun r hr ↦ by
    have hr' : dist r r₀ < δ_φ' := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ_φ' / 2 :=
        (min_le_right _ _).trans
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      constructor <;> linarith [hr.1, hr.2, hδ_φ']
    have hm : deriv φ r ∈ Metric.ball (deriv φ r₀) (η₂ / 4) := hball_φ' hr'
    rw [Metric.mem_ball, dist_eq_norm] at hm; exact hm.le
  have hψ'_bd : ∀ l ∈ Icc (l₀ - δ) (l₀ + δ), ‖deriv ψ l - deriv ψ l₀‖ ≤ η₂ / 4 := fun l hl ↦ by
    have hl' : dist l l₀ < δ_ψ' := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ_ψ' / 2 :=
        (min_le_right _ _).trans
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      constructor <;> linarith [hl.1, hl.2, hδ_ψ']
    have hm : deriv ψ l ∈ Metric.ball (deriv ψ l₀) (η₂ / 4) := hball_ψ' hl'
    rw [Metric.mem_ball, dist_eq_norm] at hm; exact hm.le
  have hH_bd : ∀ p ∈ Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ),
      ∀ u ∈ Metric.closedBall (φ r₀) η₂, ∀ v ∈ Metric.closedBall (deriv φ r₀) η₂,
      ∀ w ∈ Metric.closedBall (deriv ψ l₀) η₂, ‖H p u v w‖ ≤ M_H := by
    intro p hp u hu v hv w hw
    have hzm : (p, u, v, w) ∈ Metric.ball z₀ ρ := hmem_ball p hp u hu v hv w hw
    have hlip := hball_lip (p, u, v, w) hzm z₀ (Metric.mem_ball_self hρ)
    have h1 : ‖H_pack (p, u, v, w)‖ ≤ ‖H_pack (p, u, v, w) - H_pack z₀‖ + ‖H_pack z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (H_pack (p, u, v, w) - H_pack z₀) (H_pack z₀)
    have hdist : ‖(p, u, v, w) - z₀‖ ≤ ρ := by rw [← dist_eq_norm]; exact hzm.le
    have h2 : M_DF * ‖(p, u, v, w) - z₀‖ ≤ M_DF * ρ := mul_le_mul_of_nonneg_left hdist hM_DF
    dsimp [M_H]
    change ‖H_pack (p, u, v, w)‖ ≤ ‖H_pack z₀‖ + M_DF * ρ
    linarith
  have hH_lip : ∀ p ∈ Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ),
      ∀ u₁ ∈ Metric.closedBall (φ r₀) η₂, ∀ u₂ ∈ Metric.closedBall (φ r₀) η₂,
      ∀ v₁ ∈ Metric.closedBall (deriv φ r₀) η₂, ∀ v₂ ∈ Metric.closedBall (deriv φ r₀) η₂,
      ∀ w₁ ∈ Metric.closedBall (deriv ψ l₀) η₂, ∀ w₂ ∈ Metric.closedBall (deriv ψ l₀) η₂,
        ‖H p u₁ v₁ w₁ - H p u₂ v₂ w₂‖ ≤ L_H * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖) := by
    intro p hp u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ w₁ hw₁ w₂ hw₂
    have hlip := hball_lip (p, u₁, v₁, w₁) (hmem_ball p hp u₁ hu₁ v₁ hv₁ w₁ hw₁)
      (p, u₂, v₂, w₂) (hmem_ball p hp u₂ hu₂ v₂ hv₂ w₂ hw₂)
    have hnorm : ‖((p, u₁, v₁, w₁) : (ℝ × ℝ) × E × E × E) - (p, u₂, v₂, w₂)‖ ≤
        ‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖ := by
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · rw [show (((p, u₁, v₁, w₁) : (ℝ × ℝ) × E × E × E) - (p, u₂, v₂, w₂)).1 = 0 from sub_self p,
          norm_zero]
        positivity
      · change ‖u₁ - u₂‖ ≤ _; linarith [norm_nonneg (v₁ - v₂), norm_nonneg (w₁ - w₂)]
      · change ‖v₁ - v₂‖ ≤ _; linarith [norm_nonneg (u₁ - u₂), norm_nonneg (w₁ - w₂)]
      · change ‖w₁ - w₂‖ ≤ _; linarith [norm_nonneg (u₁ - u₂), norm_nonneg (v₁ - v₂)]
    calc ‖H p u₁ v₁ w₁ - H p u₂ v₂ w₂‖
        ≤ M_DF * ‖((p, u₁, v₁, w₁) : (ℝ × ℝ) × E × E × E) - (p, u₂, v₂, w₂)‖ := hlip
      _ ≤ M_DF * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hnorm hM_DF
      _ ≤ L_H * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [L_H]; linarith
  have hstep_u : (‖deriv ψ l₀‖ + η₂ / 4 + M_H * δ) * δ ≤ η₂ / 2 := by
    have hle1 : ‖deriv ψ l₀‖ + η₂ / 4 + M_H * δ ≤ c_u := by
      have : M_H * δ ≤ M_H * 1 := mul_le_mul_of_nonneg_left hδ_le_1 hM_H
      dsimp [c_u]; linarith
    have hle2 : δ ≤ η₂ / (2 * c_u) :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc (‖deriv ψ l₀‖ + η₂ / 4 + M_H * δ) * δ
        ≤ c_u * (η₂ / (2 * c_u)) := mul_le_mul hle1 hle2 hδ.le hc_u.le
      _ = η₂ / 2 := by field_simp [hc_u.ne']
  have hstep_H : M_H * δ ≤ η₂ / 2 := by
    have hle2 : δ ≤ η₂ / (2 * (M_H + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    calc M_H * δ ≤ (M_H + 1) * (η₂ / (2 * (M_H + 1))) :=
          mul_le_mul (by linarith) hle2 hδ.le (by positivity)
      _ = η₂ / 2 := by field_simp
  have hcontr_bd : 3 * L_H * δ * (1 + δ) ≤ 1 / 2 := by
    have hle2 : δ ≤ 1 / (4 * c_c) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    calc 3 * L_H * δ * (1 + δ)
        ≤ c_c * δ * 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [c_c]; linarith) hδ.le)
            (by linarith) (by positivity) (by positivity)
      _ ≤ c_c * (1 / (4 * c_c)) * 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 hc_c.le)
            (by norm_num : (0 : ℝ) ≤ 2)
      _ = 1 / 2 := by field_simp [hc_c.ne']; ring
  obtain ⟨u, hucm, husol, _, hu_h, hu_v⟩ := exists_isNonlinearGoursatSolOn_box_of_contDiffOn hm
    hδ hη₂ hM_H hL_H hD hH hI₀ hJ₀ hφ hψ hcompat
    hR_sub_Ω hI_sub hJ_sub hB₂_sub_D hφ_bd hφ'_bd hψ'_bd hH_bd hH_lip
    hstep_u hstep_H hcontr_bd
  exact ⟨δ, hδ, u, hucm, husol,
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hR_sub_Ω, hu_h, hu_v⟩


end NonlinearExistence

end TauCeti.PDE

end
