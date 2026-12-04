/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.CRHypersurface.AffineLinearGraphing
public import PaperLib.Geometry.Complex.CRHypersurface.SegreJetSystem

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-!
# Necessity of Segre Sphericity and Segre–Hachtroudi Flatness

This module proves the forward direction (`→`) of both Cartan–Tresse–Hachtroudi–Chern–Moser
megatheorems: at a complex-analytic, intrinsically real, Segre–Levi nondegenerate point `0` of
`Γ_{n, Θ}(U₀)`, local pseudosphericity (`IsSomePseudoSphericalAt`) implies that the Segre 2-jet
functions `Φ a b (z, (w, p)) = ∂_{z_a} ∂_{z_b} Θ (eJ.symm (z, (w, p)))` are cubic projective
polynomials in `p`:
`Φ a b (z, (w, p)) = A⁰_{a,b}(z, w) + ∑ e, A¹_{a,b,e}(z, w) p_e +
  ∑ e, (p_a B_{b,e}(z, w) + p_b B_{a,e}(z, w)) p_e + p_a p_b ∑ e, C_e(z, w) p_e`.

Consequently:
* for every `n`, `∂_{p_c} ∂_{p_d} (Φ a b)` is a
  `PaperLib.Geometry.CRHypersurface.projectiveTraceTensor`, so
  `PaperLib.Geometry.CRHypersurface.hachtroudiOperator` annihilates it identically near `eJ 0`,
  giving `PaperLib.Geometry.CRHypersurface.IsSegreHachtroudiFlatAt n Θ 0`;
* for `n = 1`, `Φ 0 0` is a cubic polynomial in `p 0`, so `∂_{p_0}^4 (Φ 0 0) = 0` near `eJ 0`,
  giving `PaperLib.Geometry.CRHypersurface.IsSegreSphericalAt Θ₂ 0`.

## Main results

* `exists_cubicProjective_segreJet_of_isSomePseudoSphericalAt`:
  cubic-projective polynomial structure of `Φ a b` in `p` near `eJ 0` whenever
  `IsSomePseudoSphericalAt n (graphedHypersurfaceTBar n Θ U₀) 0` holds.
* `isSegreHachtroudiFlatAt_zero_of_isSomePseudoSphericalAt`:
  necessity of `IsSegreHachtroudiFlatAt n Θ 0`.
* `PaperLib.Geometry.Complex.CRHypersurface.isSegreSphericalAt_zero_of_isSphericalAt`:
  necessity of `IsSegreSphericalAt Θ₂ 0` in dimension `n = 1`.

## References

* É. Cartan, *Sur la géométrie pseudo-conforme des hypersurfaces de l'espace de deux variables
  complexes*, Ann. Mat. Pura Appl. (4) 11 (1932), 17–90.
* M. Hachtroudi, *Les espaces d'éléments à connexion projective normale*, Hermann, Paris (1937).
* S. S. Chern and J. K. Moser, *Real hypersurfaces in complex manifolds*, Acta Math. 133 (1974),
  219–271.
-/

public section

open Complex Filter Function Matrix Metric Set Topology
open scoped ContDiff

namespace PaperLib.Geometry.Complex.CRHypersurface

section CubicProjectiveJet

private lemma single_apply_eq_kroneckerDelta {n : ℕ} (e m : Fin n) :
    (Pi.single e (1 : ℂ) : Fin n → ℂ) m = PaperLib.Geometry.CRHypersurface.kroneckerDelta e m := by
  simp [Pi.single_apply, PaperLib.Geometry.CRHypersurface.kroneckerDelta_def, eq_comm]

private lemma jetPartialP_const_zw {n : ℕ} (l : Fin n) (f : (Fin n → ℂ) × ℂ → ℂ)
    (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) (hf : DifferentiableAt ℂ f (y.1, y.2.1)) :
    jetPartialP l (fun q ↦ f (q.1, q.2.1)) y = 0 := by
  let πzw : ((Fin n → ℂ) × ℂ × (Fin n → ℂ)) →L[ℂ] ((Fin n → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod
      ((ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))
  have hd : HasFDerivAt (fun q ↦ f (q.1, q.2.1)) ((fderiv ℂ f (y.1, y.2.1)).comp πzw) y :=
    (hf.hasFDerivAt.comp y πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have h0 : πzw (0, (0, Pi.single l 1)) = 0 := rfl
  rw [jetPartialP_def, hd.fderiv, ContinuousLinearMap.comp_apply, h0, map_zero]

private lemma hasFDerivAt_coordP {n : ℕ} (a : Fin n) (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) :
    HasFDerivAt (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ q.2.2 a)
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) a).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).comp (ContinuousLinearMap.snd ℂ _ _)) y := by
  let L := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) a).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).comp
      (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (ℂ × (Fin n → ℂ))))
  exact (L.hasFDerivAt (x := y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- **Cubic-projective representation of `Φ a b` in 1-jet coordinates under local
pseudosphericity.** -/
theorem exists_cubicProjective_segreJet_of_isSomePseudoSphericalAt {n : ℕ}
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {eJ : OpenPartialHomeomorph ((Fin n → ℂ) × (Fin (n + 1) → ℂ))
      ((Fin n → ℂ) × ℂ × (Fin n → ℂ))}
    (hU₀ : IsOpen U₀) (h0 : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ 0) (hreal : TauCeti.IsRealGraphingFunCn1At n Θ 0)
    (heJ_coe : (eJ : _ → _) = segreJetMap n Θ)
    (h0_src : (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) ∈ eJ.source)
    (heJ_symm_an : AnalyticOnNhd ℂ eJ.symm eJ.target)
    (hps : TauCeti.IsSomePseudoSphericalAt n (TauCeti.graphedHypersurfaceTBar n Θ U₀) 0) :
    let Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ :=
      fun a b y ↦ TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) (eJ.symm y)
    ∃ (A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
      (A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
      (B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
      (C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ),
      (∀ a b, AnalyticAt ℂ (A₀ a b) 0) ∧
      (∀ a b e, AnalyticAt ℂ (A₁ a b e) 0) ∧
      (∀ b e, AnalyticAt ℂ (B₂ b e) 0) ∧
      (∀ e, AnalyticAt ℂ (C₃ e) 0) ∧
      ∀ a b : Fin n, ∀ᶠ y : (Fin n → ℂ) × ℂ × (Fin n → ℂ) in 𝓝 (eJ 0),
        Φ a b y = A₀ a b (y.1, y.2.1) +
          (∑ e : Fin n, A₁ a b e (y.1, y.2.1) * y.2.2 e) +
          (∑ e : Fin n, (y.2.2 a * B₂ b e (y.1, y.2.1) + y.2.2 b * B₂ a e (y.1, y.2.1)) *
            y.2.2 e) +
          y.2.2 a * y.2.2 b * ∑ e : Fin n, C₃ e (y.1, y.2.1) * y.2.2 e := by
  intro Φ
  have hΘ0 : Θ 0 = 0 := by
    have hp := (TauCeti.mem_graphedHypersurfaceTBar_iff.mp h0).2
    rwa [TauCeti.conjTBar_zero, eq_comm] at hp
  obtain ⟨k, _, _, ⟨bihol⟩⟩ := TauCeti.isSomePseudoSphericalAt_iff_exists_le.mp hps
  let φ := bihol.toOpenPartialHomeomorph
  have h0_φ_src : (0 : (Fin n → ℂ) × ℂ) ∈ φ.source := bihol.mem_source
  have hφ_0 : φ 0 = 0 := bihol.map_pt
  have h0_φ_tgt : (0 : (Fin n → ℂ) × ℂ) ∈ φ.target := hφ_0 ▸ φ.map_source h0_φ_src
  have hφ_an : AnalyticAt ℂ φ 0 := bihol.analyticOnNhd_toFun 0 h0_φ_src
  have hφ_symm_an : AnalyticAt ℂ φ.symm 0 := bihol.analyticOnNhd_invFun 0 h0_φ_tgt
  let F : (Fin n → ℂ) × ℂ → Fin n → ℂ := fun q ↦ (φ q).1
  let G : (Fin n → ℂ) × ℂ → ℂ := fun q ↦ (φ q).2
  have hF_an : ∀ m : Fin n, AnalyticAt ℂ (fun q ↦ F q m) 0 := fun m ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) m).analyticAt 0).comp_of_eq
      (analyticAt_fst.comp hφ_an) (by simp [hφ_0])
  have hG_an : AnalyticAt ℂ G 0 := analyticAt_snd.comp hφ_an
  have hF_0 : ∀ m : Fin n, F 0 m = 0 := fun m ↦ by simp [F, hφ_0]
  have hG_0 : G 0 = 0 := by simp [G, hφ_0]
  -- Step 1: Complexify the Heisenberg target equation along `conjTBar n '' Γ_{n, Θ}(U₀)`.
  let snocE := snocLinearEquivComplex n
  let F_bar : (Fin (n + 1) → ℂ) → Fin n → ℂ := fun ut m ↦ star (F (star (snocE.symm ut)) m)
  let G_bar : (Fin (n + 1) → ℂ) → ℂ := fun ut ↦ star (G (star (snocE.symm ut)))
  have hFbar_an : ∀ m : Fin n, AnalyticAt ℂ (fun ut ↦ F_bar ut m) 0 := fun m ↦ by
    have hst : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ star (F (star p) m)) 0 :=
      analyticAt_star_comp_star_cn (hF_an m)
    exact hst.comp_of_eq (snocE.symm.analyticAt 0) (map_zero _)
  have hGbar_an : AnalyticAt ℂ G_bar 0 := by
    have hst : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ star (G (star p))) 0 :=
      analyticAt_star_comp_star_cn hG_an
    exact hst.comp_of_eq (snocE.symm.analyticAt 0) (map_zero _)
  have hFbar_0 : ∀ m : Fin n, F_bar 0 m = 0 := fun m ↦ by simp [F_bar, map_zero, hF_0]
  have hGbar_0 : G_bar 0 = 0 := by simp [G_bar, map_zero, hG_0]
  let v_bar : Fin n → (Fin (n + 1) → ℂ) → ℂ := fun m ut ↦
    2 * Complex.I * TauCeti.heisenbergSign k m * F_bar ut m
  have hvbar_an : ∀ m : Fin n, AnalyticAt ℂ (v_bar m) 0 := fun m ↦
    analyticAt_const.mul (hFbar_an m)
  have hvbar_0 : ∀ m : Fin n, v_bar m 0 = 0 := fun m ↦ by simp [v_bar, hFbar_0]
  let H_eq : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ := fun x ↦
    G (x.1, Θ x) - G_bar x.2 - ∑ m : Fin n, F (x.1, Θ x) m * v_bar m x.2
  have hgr_emb_an : AnalyticAt ℂ (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (x.1, Θ x)) 0 :=
    analyticAt_fst.prod hΘ
  have hgr_emb_0 : ((0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)).1, Θ 0) = 0 := Prod.ext rfl hΘ0
  have hHeq_an : AnalyticAt ℂ H_eq 0 := by
    refine ((hG_an.comp_of_eq hgr_emb_an hgr_emb_0).sub
      (hGbar_an.comp_of_eq analyticAt_snd rfl)).sub ?_
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
      ((hF_an m).comp_of_eq hgr_emb_an hgr_emb_0).mul
        ((hvbar_an m).comp_of_eq analyticAt_snd rfl)
  have hHeq_ev0 : H_eq =ᶠ[𝓝 0] 0 := by
    refine eventuallyEq_zero_of_graphedHypersurfaceTBar hU₀ h0 hΘ hreal hHeq_an ?_
    filter_upwards [φ.open_source.mem_nhds h0_φ_src] with q hq_src hq_gr
    have hq_eq : (q.1, Θ (TauCeti.conjTBar n q)) = q := Prod.ext rfl hq_gr.2.symm
    have hsnoc_q : star (snocE.symm (TauCeti.conjTBar n q).2) = q := by
      have h1 : TauCeti.conjTBar n q = (q.1, snocE (star q)) :=
        Prod.ext rfl (funext fun μ ↦ Fin.lastCases (by simp [snocE]) (fun _ ↦ by simp [snocE]) μ)
      rw [h1, snocE.symm_apply_apply, star_star]
    have hGbar_q : G_bar (TauCeti.conjTBar n q).2 = star (G q) := by
      dsimp [G_bar]; rw [hsnoc_q]
    have hFbar_q : ∀ m : Fin n, F_bar (TauCeti.conjTBar n q).2 m = star (F q m) := fun m ↦ by
      dsimp [F_bar]; rw [hsnoc_q]
    have hφ_mem : φ q ∈ TauCeti.heisenbergPseudosphere n k :=
      (bihol.maps_hypersurface q hq_src).mp hq_gr
    rw [TauCeti.mem_heisenbergPseudosphere_iff] at hφ_mem
    dsimp [H_eq, v_bar]
    rw [hq_eq, hGbar_q]
    simp_rw [hFbar_q]
    change G q - star (G q) -
      ∑ m : Fin n, F q m * (2 * Complex.I * TauCeti.heisenbergSign k m * star (F q m)) = 0
    have hsum_eq : (∑ m : Fin n,
        F q m * (2 * Complex.I * TauCeti.heisenbergSign k m * star (F q m))) =
        2 * Complex.I * ∑ m : Fin n, TauCeti.heisenbergSign k m * F q m * star (F q m) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum_eq]
    linear_combination hφ_mem
  -- Step 2: Differentiate `H_eq = 0` once and twice wrt `z` and pull back via `eJ.symm`.
  let Fz : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun b m zw ↦
    fderiv ℂ (fun q ↦ F q m) zw (Pi.single b 1, 0)
  let Fw : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun m zw ↦ fderiv ℂ (fun q ↦ F q m) zw (0, 1)
  let Gz : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun b zw ↦ fderiv ℂ G zw (Pi.single b 1, 0)
  let Gw : (Fin n → ℂ) × ℂ → ℂ := fun zw ↦ fderiv ℂ G zw (0, 1)
  let Fzz : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun a b m zw ↦
    fderiv ℂ (Fz b m) zw (Pi.single a 1, 0)
  let Fzw : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun b m zw ↦
    fderiv ℂ (Fw m) zw (Pi.single b 1, 0)
  let Fww : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun m zw ↦ fderiv ℂ (Fw m) zw (0, 1)
  let Gzz : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun a b zw ↦
    fderiv ℂ (Gz b) zw (Pi.single a 1, 0)
  let Gzw : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun b zw ↦ fderiv ℂ Gw zw (Pi.single b 1, 0)
  let Gww : (Fin n → ℂ) × ℂ → ℂ := fun zw ↦ fderiv ℂ Gw zw (0, 1)
  have hclm_eval_an : ∀ {H_f : (Fin n → ℂ) × ℂ → ℂ} {zw : (Fin n → ℂ) × ℂ}
      (v : (Fin n → ℂ) × ℂ), AnalyticAt ℂ H_f zw →
      AnalyticAt ℂ (fun q ↦ fderiv ℂ H_f q v) zw := fun v hHf ↦
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hHf.fderiv
  have hFz_an : ∀ b m, AnalyticAt ℂ (Fz b m) 0 := fun b m ↦ hclm_eval_an _ (hF_an m)
  have hFw_an : ∀ m, AnalyticAt ℂ (Fw m) 0 := fun m ↦ hclm_eval_an _ (hF_an m)
  have hGz_an : ∀ b, AnalyticAt ℂ (Gz b) 0 := fun b ↦ hclm_eval_an _ hG_an
  have hGw_an : AnalyticAt ℂ Gw 0 := hclm_eval_an _ hG_an
  have hFzz_an : ∀ a b m, AnalyticAt ℂ (Fzz a b m) 0 := fun a b m ↦ hclm_eval_an _ (hFz_an b m)
  have hFzw_an : ∀ b m, AnalyticAt ℂ (Fzw b m) 0 := fun b m ↦ hclm_eval_an _ (hFw_an m)
  have hFww_an : ∀ m, AnalyticAt ℂ (Fww m) 0 := fun m ↦ hclm_eval_an _ (hFw_an m)
  have hGzz_an : ∀ a b, AnalyticAt ℂ (Gzz a b) 0 := fun a b ↦ hclm_eval_an _ (hGz_an b)
  have hGzw_an : ∀ b, AnalyticAt ℂ (Gzw b) 0 := fun b ↦ hclm_eval_an _ hGw_an
  have hGww_an : AnalyticAt ℂ Gww 0 := hclm_eval_an _ hGw_an
  -- Helper for `fderiv ℂ (fun x' ↦ K (x'.1, Θ x')) x (dirZCn1 b)`.
  have hfd_gr_dirZ : ∀ {K : (Fin n → ℂ) × ℂ → ℂ} {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)},
      AnalyticAt ℂ Θ x → AnalyticAt ℂ K (x.1, Θ x) →
      ∃ LK : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) →L[ℂ] ℂ,
        HasFDerivAt (fun x' : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ K (x'.1, Θ x')) LK x ∧
        ∀ b : Fin n, LK (TauCeti.dirZCn1 b) =
          fderiv ℂ K (x.1, Θ x) (Pi.single b 1, 0) +
            TauCeti.partialDerivZCn1 b Θ x * fderiv ℂ K (x.1, Θ x) (0, 1) := by
    intro K x hΘx hKx
    let L_emb := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ)).prod (fderiv ℂ Θ x)
    have hd_emb : HasFDerivAt (fun x' : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (x'.1, Θ x')) L_emb x :=
      (hasFDerivAt_fst (𝕜 := ℂ)).prodMk hΘx.differentiableAt.hasFDerivAt
    refine ⟨(fderiv ℂ K (x.1, Θ x)).comp L_emb,
      (hKx.differentiableAt.hasFDerivAt.comp x hd_emb).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl), fun b ↦ ?_⟩
    have hΘ_zb : fderiv ℂ Θ x (TauCeti.dirZCn1 b) = TauCeti.partialDerivZCn1 b Θ x := by
      rw [TauCeti.partialDerivZCn1_def,
        TauCeti.dirDeriv_of_hasFDerivAt hΘx.differentiableAt.hasFDerivAt]
    have hv_eq : L_emb (TauCeti.dirZCn1 b) =
        (Pi.single b 1, (0 : ℂ)) +
          TauCeti.partialDerivZCn1 b Θ x • ((0 : Fin n → ℂ), (1 : ℂ)) := by
      change ((TauCeti.dirZCn1 b).1, fderiv ℂ Θ x (TauCeti.dirZCn1 b)) = _
      rw [hΘ_zb]
      refine Prod.ext (funext fun j ↦ ?_) (by simp)
      simp [TauCeti.dirZCn1_fst]
    rw [ContinuousLinearMap.comp_apply, hv_eq, map_add, map_smul, smul_eq_mul]
  have hzero_fn : (0 : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) → ℂ) = fun _ ↦ 0 := funext fun _ ↦ rfl
  have h1st_ev : ∀ b : Fin n, ∀ᶠ x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 0,
      Gz b (x.1, Θ x) + TauCeti.partialDerivZCn1 b Θ x * Gw (x.1, Θ x) =
        ∑ m : Fin n, (Fz b m (x.1, Θ x) + TauCeti.partialDerivZCn1 b Θ x * Fw m (x.1, Θ x)) *
          v_bar m x.2 := by
    intro b
    have hd_Heq0 : ∀ᶠ x in 𝓝 0, TauCeti.partialDerivZCn1 b H_eq x = 0 := by
      filter_upwards [TauCeti.dirDeriv_eventuallyEq (𝕜 := ℂ) hHeq_ev0 (TauCeti.dirZCn1 b)]
        with x hx
      rw [TauCeti.partialDerivZCn1_def, hx, hzero_fn, TauCeti.dirDeriv_const]
    have hlim_emb0 : Tendsto (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (x.1, Θ x))
        (𝓝 0) (𝓝 0) := by
      have h := hgr_emb_an.continuousAt.tendsto; rwa [hgr_emb_0] at h
    filter_upwards [hd_Heq0, hΘ.eventually_analyticAt,
      hlim_emb0.eventually hG_an.eventually_analyticAt,
      hlim_emb0.eventually
        (Filter.eventually_all.mpr fun m ↦ (hF_an m).eventually_analyticAt),
      (continuousAt_snd (X := Fin n → ℂ)).tendsto.eventually hGbar_an.eventually_analyticAt,
      (continuousAt_snd (X := Fin n → ℂ)).tendsto.eventually
        (Filter.eventually_all.mpr fun m ↦ (hvbar_an m).eventually_analyticAt)]
      with x hx0 hΘx hGx hFx hGbx hvbx
    obtain ⟨LG, hdG, hLG_b⟩ := hfd_gr_dirZ hΘx hGx
    have hF_all := fun m ↦ hfd_gr_dirZ hΘx (hFx m)
    choose LF hdF hLF_b using hF_all
    have hdGb : HasFDerivAt (fun x' : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ G_bar x'.2)
        ((fderiv ℂ G_bar x.2).comp (ContinuousLinearMap.snd ℂ _ _)) x :=
      (hGbx.differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdvb : ∀ m, HasFDerivAt (fun x' : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ v_bar m x'.2)
        ((fderiv ℂ (v_bar m) x.2).comp (ContinuousLinearMap.snd ℂ _ _)) x := fun m ↦
      ((hvbx m).differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd_all := ((hdG.sub hdGb).sub (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
      (hdF m).mul (hdvb m))).congr_of_eventuallyEq
      (show H_eq =ᶠ[𝓝 x] _ from Eventually.of_forall fun _ ↦ by simp [H_eq])
    rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_of_hasFDerivAt hd_all] at hx0
    have hdir_snd : (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ))
        (TauCeti.dirZCn1 b) = 0 := funext (TauCeti.dirZCn1_snd b)
    simp only [sub_apply, add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, hdir_snd, map_zero, smul_eq_mul, mul_zero, zero_add, sub_zero,
      hLG_b b, hLF_b _ b] at hx0
    dsimp only [Gz, Gw, Fz, Fw]
    rw [Finset.sum_congr rfl fun m _ ↦ mul_comm _ (v_bar m x.2)]
    exact sub_eq_zero.mp hx0
  let QG : Fin n → Fin n → (Fin n → ℂ) × ℂ → (Fin n → ℂ) → ℂ := fun a b zw p ↦
    Gzz a b zw + p a * fderiv ℂ (Gz b) zw (0, 1) + p b * Gzw a zw + p a * p b * Gww zw
  let QF : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → (Fin n → ℂ) → ℂ := fun a b m zw p ↦
    Fzz a b m zw + p a * fderiv ℂ (Fz b m) zw (0, 1) + p b * Fzw a m zw + p a * p b * Fww m zw
  have hGz_w_eq : ∀ b, ∀ᶠ zw in 𝓝 (0 : (Fin n → ℂ) × ℂ),
      fderiv ℂ (Gz b) zw (0, 1) = Gzw b zw := by
    intro b
    filter_upwards [hG_an.eventually_analyticAt] with zw hGzw
    have hs := hGzw.contDiffAt.isSymmSndFDerivAt (n := ω) (by simp)
    have h1 := (hGzw.contDiffAt.hasFDerivAt_fderiv_apply (n := ω) (by simp)
      (Pi.single b (1 : ℂ), (0 : ℂ))).fderiv
    have h2 := (hGzw.contDiffAt.hasFDerivAt_fderiv_apply (n := ω) (by simp)
      ((0 : Fin n → ℂ), (1 : ℂ))).fderiv
    change fderiv ℂ (fun q ↦ fderiv ℂ G q (Pi.single b 1, 0)) zw (0, 1) =
      fderiv ℂ (fun q ↦ fderiv ℂ G q (0, 1)) zw (Pi.single b 1, 0)
    rw [h1, h2]
    exact hs.eq (0, 1) (Pi.single b 1, 0)
  have hFz_w_eq : ∀ b m, ∀ᶠ zw in 𝓝 (0 : (Fin n → ℂ) × ℂ),
      fderiv ℂ (Fz b m) zw (0, 1) = Fzw b m zw := by
    intro b m
    filter_upwards [(hF_an m).eventually_analyticAt] with zw hFzw
    have hs := hFzw.contDiffAt.isSymmSndFDerivAt (n := ω) (by simp)
    have h1 := (hFzw.contDiffAt.hasFDerivAt_fderiv_apply (n := ω) (by simp)
      (Pi.single b (1 : ℂ), (0 : ℂ))).fderiv
    have h2 := (hFzw.contDiffAt.hasFDerivAt_fderiv_apply (n := ω) (by simp)
      ((0 : Fin n → ℂ), (1 : ℂ))).fderiv
    change fderiv ℂ (fun q ↦ fderiv ℂ (fun r ↦ F r m) q (Pi.single b 1, 0)) zw (0, 1) =
      fderiv ℂ (fun q ↦ fderiv ℂ (fun r ↦ F r m) q (0, 1)) zw (Pi.single b 1, 0)
    rw [h1, h2]
    exact hs.eq (0, 1) (Pi.single b 1, 0)
  have h2nd_ev : ∀ a b : Fin n, ∀ᶠ x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 0,
      let zw := (x.1, Θ x)
      let p := fun d ↦ TauCeti.partialDerivZCn1 d Θ x
      QG a b zw p + TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x * Gw zw =
        ∑ m : Fin n,
          (QF a b m zw p + TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x * Fw m zw) *
            v_bar m x.2 := by
    intro a b
    let R1_fn : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ := fun x' ↦
      (Gz b (x'.1, Θ x') + TauCeti.partialDerivZCn1 b Θ x' * Gw (x'.1, Θ x')) -
        ∑ m : Fin n,
          (Fz b m (x'.1, Θ x') + TauCeti.partialDerivZCn1 b Θ x' * Fw m (x'.1, Θ x')) *
            v_bar m x'.2
    have hd1_zero : ∀ᶠ x in 𝓝 0, TauCeti.partialDerivZCn1 a R1_fn x = 0 := by
      have hsub0 : R1_fn =ᶠ[𝓝 0] 0 := (h1st_ev b).mono fun _ hx ↦ sub_eq_zero.mpr hx
      filter_upwards [TauCeti.dirDeriv_eventuallyEq (𝕜 := ℂ) hsub0 (TauCeti.dirZCn1 a)] with x hx
      rw [TauCeti.partialDerivZCn1_def, hx, hzero_fn, TauCeti.dirDeriv_const]
    have hlim_emb0 : Tendsto (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (x.1, Θ x))
        (𝓝 0) (𝓝 0) := by
      have h := hgr_emb_an.continuousAt.tendsto; rwa [hgr_emb_0] at h
    filter_upwards [hd1_zero, hΘ.eventually_analyticAt,
      hlim_emb0.eventually (hGz_an b).eventually_analyticAt,
      hlim_emb0.eventually hGw_an.eventually_analyticAt,
      hlim_emb0.eventually
        (Filter.eventually_all.mpr fun m ↦ (hFz_an b m).eventually_analyticAt),
      hlim_emb0.eventually
        (Filter.eventually_all.mpr fun m ↦ (hFw_an m).eventually_analyticAt),
      (continuousAt_snd (X := Fin n → ℂ)).tendsto.eventually
        (Filter.eventually_all.mpr fun m ↦ (hvbar_an m).eventually_analyticAt)]
      with x hx0 hΘx hGzx hGwx hFzx hFwx hvbx
    obtain ⟨LGz, hdGz, hLGz_a⟩ := hfd_gr_dirZ hΘx hGzx
    obtain ⟨LGw, hdGw, hLGw_a⟩ := hfd_gr_dirZ hΘx hGwx
    have hFz_all := fun m ↦ hfd_gr_dirZ hΘx (hFzx m)
    choose LFz hdFz hLFz_a using hFz_all
    have hFw_all := fun m ↦ hfd_gr_dirZ hΘx (hFwx m)
    choose LFw hdFw hLFw_a using hFw_all
    have hpz_fd : HasFDerivAt (TauCeti.partialDerivZCn1 b Θ)
        (fderiv ℂ (TauCeti.partialDerivZCn1 b Θ) x) x :=
      (TauCeti.analyticAt_partialDerivZCn1 hΘx b).differentiableAt.hasFDerivAt
    have hpz_dir : fderiv ℂ (TauCeti.partialDerivZCn1 b Θ) x (TauCeti.dirZCn1 a) =
        TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x := by
      conv_rhs => rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_of_hasFDerivAt hpz_fd]
    have hdvb : ∀ m, HasFDerivAt (fun x' : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ v_bar m x'.2)
        ((fderiv ℂ (v_bar m) x.2).comp (ContinuousLinearMap.snd ℂ _ _)) x := fun m ↦
      ((hvbx m).differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd_all := ((hdGz.add (hpz_fd.mul hdGw)).sub
      (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
        ((hdFz m).add (hpz_fd.mul (hdFw m))).mul (hdvb m))).congr_of_eventuallyEq
      (show R1_fn =ᶠ[𝓝 x] _ from Eventually.of_forall fun _ ↦ by simp [R1_fn])
    rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_of_hasFDerivAt hd_all] at hx0
    have hdir_snd : (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ))
        (TauCeti.dirZCn1 a) = 0 := funext (TauCeti.dirZCn1_snd a)
    simp only [sub_apply, add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, hdir_snd, map_zero, smul_eq_mul, mul_zero, zero_add,
      hpz_dir, hLGz_a a, hLGw_a a, hLFz_a _ a, hLFw_a _ a] at hx0
    have hlhs_eq : fderiv ℂ (Gz b) (x.1, Θ x) (Pi.single a 1, 0) +
        TauCeti.partialDerivZCn1 a Θ x * fderiv ℂ (Gz b) (x.1, Θ x) (0, 1) +
        (TauCeti.partialDerivZCn1 b Θ x *
            (fderiv ℂ Gw (x.1, Θ x) (Pi.single a 1, 0) +
              TauCeti.partialDerivZCn1 a Θ x * fderiv ℂ Gw (x.1, Θ x) (0, 1)) +
          Gw (x.1, Θ x) * TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x) =
        QG a b (x.1, Θ x) (fun d ↦ TauCeti.partialDerivZCn1 d Θ x) +
          TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x * Gw (x.1, Θ x) := by
      dsimp [QG, Gzz, Gzw]; ring
    have hrhs_eq : ∀ m : Fin n, v_bar m x.2 *
        (fderiv ℂ (Fz b m) (x.1, Θ x) (Pi.single a 1, 0) +
          TauCeti.partialDerivZCn1 a Θ x * fderiv ℂ (Fz b m) (x.1, Θ x) (0, 1) +
          (TauCeti.partialDerivZCn1 b Θ x *
              (fderiv ℂ (Fw m) (x.1, Θ x) (Pi.single a 1, 0) +
                TauCeti.partialDerivZCn1 a Θ x * fderiv ℂ (Fw m) (x.1, Θ x) (0, 1)) +
            Fw m (x.1, Θ x) * TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x)) =
        (QF a b m (x.1, Θ x) (fun d ↦ TauCeti.partialDerivZCn1 d Θ x) +
          TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x * Fw m (x.1, Θ x)) *
            v_bar m x.2 := fun m ↦ by dsimp [QF, Fzz, Fzw]; ring
    rw [hlhs_eq] at hx0
    simp_rw [hrhs_eq] at hx0
    exact sub_eq_zero.mp hx0
  -- Step 3: Invertibility of `M_z 0` and nonvanishing of `Gw 0`.
  let p₀ : Fin n → ℂ := fun d ↦ TauCeti.partialDerivZCn1 d Θ 0
  have hg₀_zero : ∀ b : Fin n, Gz b 0 + p₀ b * Gw 0 = 0 := fun b ↦ by
    have h := (h1st_ev b).self_of_nhds
    have h00 : ((0 : Fin n → ℂ), (0 : ℂ)) = 0 := rfl
    simpa [hΘ0, hvbar_0, p₀, h00] using h
  let M_z : (Fin n → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun zw ↦ Matrix.of fun b m ↦ Fz b m zw + p₀ b * Fw m zw
  have hφ_left : (φ.symm ∘ φ) =ᶠ[𝓝 0] id := by
    filter_upwards [φ.open_source.mem_nhds h0_φ_src] with q hq
    exact φ.left_inv hq
  have hfd_φ_inv : (fderiv ℂ φ.symm 0).comp (fderiv ℂ φ 0) = ContinuousLinearMap.id ℂ _ := by
    have hsymm_d : HasFDerivAt φ.symm (fderiv ℂ φ.symm 0) (φ 0) := by
      rw [hφ_0]; exact hφ_symm_an.differentiableAt.hasFDerivAt
    exact (hsymm_d.comp 0 hφ_an.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_id 0).congr_of_eventuallyEq hφ_left)
  have hfd_F_eq : ∀ q : (Fin n → ℂ) × ℂ, ∀ m : Fin n,
      (fderiv ℂ φ 0 q).1 m = (∑ b : Fin n, q.1 b * Fz b m 0) + q.2 * Fw m 0 := by
    intro q m
    have hd_all := (hasFDerivAt_pi.mpr fun j ↦ (hF_an j).differentiableAt.hasFDerivAt).prodMk
      hG_an.differentiableAt.hasFDerivAt
    have hφ_eq : (φ : _ → _) = fun r ↦ (F r, G r) := rfl
    rw [hφ_eq, hd_all.fderiv]
    change fderiv ℂ (fun r ↦ F r m) 0 q = _
    have hq_dec : q = (∑ b : Fin n, q.1 b • (Pi.single b (1 : ℂ), (0 : ℂ))) + q.2 • (0, 1) := by
      refine Prod.ext (funext fun d ↦ ?_) (by simp [Prod.snd_sum])
      rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]; simp [Pi.single_apply]
    conv_lhs => rw [hq_dec]
    rw [map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, smul_eq_mul]
  have hfd_G_eq : ∀ q : (Fin n → ℂ) × ℂ,
      (fderiv ℂ φ 0 q).2 = (∑ b : Fin n, q.1 b * Gz b 0) + q.2 * Gw 0 := by
    intro q
    have hd_all := (hasFDerivAt_pi.mpr fun j ↦ (hF_an j).differentiableAt.hasFDerivAt).prodMk
      hG_an.differentiableAt.hasFDerivAt
    have hφ_eq : (φ : _ → _) = fun r ↦ (F r, G r) := rfl
    rw [hφ_eq, hd_all.fderiv]
    change fderiv ℂ G 0 q = _
    have hq_dec : q = (∑ b : Fin n, q.1 b • (Pi.single b (1 : ℂ), (0 : ℂ))) + q.2 • (0, 1) := by
      refine Prod.ext (funext fun d ↦ ?_) (by simp [Prod.snd_sum])
      rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]; simp [Pi.single_apply]
    conv_lhs => rw [hq_dec]
    rw [map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, smul_eq_mul]
  have hMz0_unit : IsUnit (M_z 0) := by
    suffices hT : IsUnit (M_z 0)ᵀ by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det] at hT
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u₁ u₂ hu
    have hdiff0 : (M_z 0)ᵀ.mulVec (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
    set u := u₁ - u₂
    let q_u : (Fin n → ℂ) × ℂ := (u, ∑ b : Fin n, p₀ b * u b)
    have hφq_0 : fderiv ℂ φ 0 q_u = 0 := by
      refine Prod.ext (funext fun m ↦ ?_) ?_
      · rw [hfd_F_eq]
        have hm := congr_fun hdiff0 m
        simp only [M_z, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Pi.zero_apply] at hm
        dsimp [q_u]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← hm]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      · rw [hfd_G_eq]
        dsimp [q_u]; rw [Finset.sum_mul]
        calc (∑ b : Fin n, u b * Gz b 0) + ∑ b : Fin n, p₀ b * u b * Gw 0
            = ∑ b : Fin n, u b * (Gz b 0 + p₀ b * Gw 0) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ = 0 := Finset.sum_eq_zero fun b _ ↦ by rw [hg₀_zero b, mul_zero]
    have hqu0 : q_u = 0 := by
      have h1 := ContinuousLinearMap.ext_iff.mp hfd_φ_inv q_u
      simpa [hφq_0] using h1.symm
    exact sub_eq_zero.mp (congr_arg Prod.fst hqu0)
  have hGw0_ne : Gw 0 ≠ 0 := fun h0Gw ↦ by
    have hGz0 : ∀ b, Gz b 0 = 0 := fun b ↦ by
      have hb := hg₀_zero b; rw [h0Gw, mul_zero, add_zero] at hb; exact hb
    have hφ_right : (φ ∘ φ.symm) =ᶠ[𝓝 0] id := by
      filter_upwards [φ.open_target.mem_nhds h0_φ_tgt] with r hr
      exact φ.right_inv hr
    have hfd_r : (fderiv ℂ φ 0).comp (fderiv ℂ φ.symm 0) = ContinuousLinearMap.id ℂ _ := by
      have hsymm0 : φ.symm 0 = 0 := by
        calc φ.symm 0 = φ.symm (φ 0) := by rw [hφ_0]
          _ = 0 := φ.left_inv h0_φ_src
      have hφ_d : HasFDerivAt φ (fderiv ℂ φ 0) (φ.symm 0) := by
        rw [hsymm0]; exact hφ_an.differentiableAt.hasFDerivAt
      exact (hφ_d.comp 0 hφ_symm_an.differentiableAt.hasFDerivAt).unique
        ((hasFDerivAt_id 0).congr_of_eventuallyEq hφ_right)
    have h01 := congr_arg Prod.snd (ContinuousLinearMap.ext_iff.mp hfd_r (0, 1))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfd_G_eq, hGz0,
      h0Gw, mul_zero, Finset.sum_const_zero, add_zero] at h01
    exact zero_ne_one h01
  -- Step 4: Analyticity of `(M_z zw)⁻¹` and explicit cubic-projective coefficients at `zw = 0`.
  have hdet_an : ∀ {A : (Fin n → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, AnalyticAt ℂ (fun zw ↦ A zw i j) 0) → AnalyticAt ℂ (fun zw ↦ (A zw).det) 0 := by
    intro A hA
    have hdet : (fun zw ↦ (A zw).det) =
        fun zw ↦ ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, A zw (σ i) i :=
      funext fun zw ↦ by
        rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet]
    exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
      analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hA (σ i) i)
  have hMz_entry_an : ∀ b m, AnalyticAt ℂ (fun zw ↦ M_z zw b m) 0 := fun b m ↦
    (hFz_an b m).add (analyticAt_const.mul (hFw_an m))
  have hMz_det_an : AnalyticAt ℂ (fun zw ↦ (M_z zw).det) 0 := hdet_an hMz_entry_an
  have hMz0_det_ne : (M_z 0).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hMz0_unit)
  let E_inv : (Fin n → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ := fun zw ↦ (M_z zw)⁻¹
  have hEinv_an : ∀ m d : Fin n, AnalyticAt ℂ (fun zw ↦ E_inv zw m d) 0 := by
    intro m d
    have hfn : (fun zw ↦ E_inv zw m d) =
        fun zw ↦ ((M_z zw).updateRow d (Pi.single m 1)).det / (M_z zw).det := by
      ext zw
      dsimp only [E_inv]
      rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
        smul_eq_mul, div_eq_inv_mul]
    rw [hfn]
    refine (hdet_an fun r c ↦ ?_).div hMz_det_an hMz0_det_ne
    by_cases hr : r = d
    · subst hr; simpa [Matrix.updateRow_self] using (analyticAt_const (𝕜 := ℂ) (x := 0))
    · simpa [Matrix.updateRow_ne hr] using hMz_entry_an r c
  let r_vec : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun d zw ↦ ∑ m : Fin n, Fw m zw * E_inv zw m d
  let g₀_vec : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun b zw ↦ Gz b zw + p₀ b * Gw zw
  let c_den : (Fin n → ℂ) × ℂ → ℂ := fun zw ↦ Gw zw - ∑ d : Fin n, r_vec d zw * g₀_vec d zw
  have hr_an : ∀ d, AnalyticAt ℂ (r_vec d) 0 := fun d ↦
    Finset.analyticAt_fun_sum Finset.univ fun m _ ↦ (hFw_an m).mul (hEinv_an m d)
  have hg₀_an : ∀ b, AnalyticAt ℂ (g₀_vec b) 0 := fun b ↦
    (hGz_an b).add (analyticAt_const.mul hGw_an)
  have hcden_an : AnalyticAt ℂ c_den 0 :=
    hGw_an.sub (Finset.analyticAt_fun_sum Finset.univ fun d _ ↦ (hr_an d).mul (hg₀_an d))
  have hcden_0_ne : c_den 0 ≠ 0 := by
    have hsum0 : (∑ d : Fin n, r_vec d 0 * g₀_vec d 0) = 0 :=
      Finset.sum_eq_zero fun d _ ↦ by simp [g₀_vec, hg₀_zero d]
    simpa [c_den, hsum0] using hGw0_ne
  -- Define the affine-in-`p` numerators `S(zw, p) = s₀ zw + ∑ e, r_vec e zw * p e` and
  -- `(S * V) m (zw, p) = α₀ m zw + ∑ e, α₁ m e zw * p e`.
  let s₀ : (Fin n → ℂ) × ℂ → ℂ := fun zw ↦ 1 - ∑ d : Fin n, r_vec d zw * p₀ d
  let w₀ : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun m zw ↦ ∑ b : Fin n, E_inv zw m b * g₀_vec b zw
  let α₀ : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun m zw ↦
    s₀ zw * w₀ m zw - c_den zw * ∑ e : Fin n, E_inv zw m e * p₀ e
  let α₁ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun m e zw ↦
    r_vec e zw * w₀ m zw + c_den zw * E_inv zw m e
  have hs₀_an : AnalyticAt ℂ s₀ 0 :=
    analyticAt_const.sub (Finset.analyticAt_fun_sum Finset.univ fun d _ ↦
      (hr_an d).mul analyticAt_const)
  have hw₀_an : ∀ m, AnalyticAt ℂ (w₀ m) 0 := fun m ↦
    Finset.analyticAt_fun_sum Finset.univ fun b _ ↦ (hEinv_an m b).mul (hg₀_an b)
  have hα₀_an : ∀ m, AnalyticAt ℂ (α₀ m) 0 := fun m ↦
    (hs₀_an.mul (hw₀_an m)).sub (hcden_an.mul
      (Finset.analyticAt_fun_sum Finset.univ fun e _ ↦ (hEinv_an m e).mul analyticAt_const))
  have hα₁_an : ∀ m e, AnalyticAt ℂ (α₁ m e) 0 := fun m e ↦
    ((hr_an e).mul (hw₀_an m)).add (hcden_an.mul (hEinv_an m e))
  -- Assemble the cubic projective coefficient functions `(A₀, A₁, B₂, C₃)`.
  let A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun a b zw ↦
    ((∑ m : Fin n, Fzz a b m zw * α₀ m zw) - s₀ zw * Gzz a b zw) / c_den zw
  let A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun a b e zw ↦
    ((∑ m : Fin n, Fzz a b m zw * α₁ m e zw) - r_vec e zw * Gzz a b zw +
      PaperLib.Geometry.CRHypersurface.kroneckerDelta a e *
        ((∑ m : Fin n, Fzw b m zw * α₀ m zw) - s₀ zw * Gzw b zw) +
      PaperLib.Geometry.CRHypersurface.kroneckerDelta b e *
        ((∑ m : Fin n, Fzw a m zw * α₀ m zw) - s₀ zw * Gzw a zw)) /
      c_den zw
  let B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun b e zw ↦
    ((∑ m : Fin n, Fzw b m zw * α₁ m e zw) - r_vec e zw * Gzw b zw +
      PaperLib.Geometry.CRHypersurface.kroneckerDelta b e *
        (((∑ m : Fin n, Fww m zw * α₀ m zw) - s₀ zw * Gww zw) / 2)) /
      c_den zw
  let C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun e zw ↦
    ((∑ m : Fin n, Fww m zw * α₁ m e zw) - r_vec e zw * Gww zw) / c_den zw
  have hA₀_an : ∀ a b, AnalyticAt ℂ (A₀ a b) 0 := fun a b ↦
    ((Finset.analyticAt_fun_sum Finset.univ fun m _ ↦ (hFzz_an a b m).mul (hα₀_an m)).sub
      (hs₀_an.mul (hGzz_an a b))).div hcden_an hcden_0_ne
  have hA₁_an : ∀ a b e, AnalyticAt ℂ (A₁ a b e) 0 := fun a b e ↦
    ((((Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
          (hFzz_an a b m).mul (hα₁_an m e)).sub ((hr_an e).mul (hGzz_an a b))).add
        (analyticAt_const.mul ((Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
          (hFzw_an b m).mul (hα₀_an m)).sub (hs₀_an.mul (hGzw_an b))))).add
      (analyticAt_const.mul ((Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
        (hFzw_an a m).mul (hα₀_an m)).sub (hs₀_an.mul (hGzw_an a))))).div hcden_an hcden_0_ne
  have hB₂_an : ∀ b e, AnalyticAt ℂ (B₂ b e) 0 := fun b e ↦
    (((Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
        (hFzw_an b m).mul (hα₁_an m e)).sub ((hr_an e).mul (hGzw_an b))).add
      (analyticAt_const.mul (((Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
        (hFww_an m).mul (hα₀_an m)).sub (hs₀_an.mul hGww_an)).div
          analyticAt_const two_ne_zero))).div hcden_an hcden_0_ne
  have hC₃_an : ∀ e, AnalyticAt ℂ (C₃ e) 0 := fun e ↦
    ((Finset.analyticAt_fun_sum Finset.univ fun m _ ↦ (hFww_an m).mul (hα₁_an m e)).sub
      ((hr_an e).mul hGww_an)).div hcden_an hcden_0_ne
  refine ⟨A₀, A₁, B₂, C₃, hA₀_an, hA₁_an, hB₂_an, hC₃_an, fun a b ↦ ?_⟩
  -- Step 5: Verify the polynomial identity near `eJ 0`.
  have hy₀_tgt : eJ 0 ∈ eJ.target := eJ.map_source h0_src
  have hsymm_y₀ : eJ.symm (eJ 0) = 0 := eJ.left_inv h0_src
  have heJ0_zw : ((eJ 0).1, (eJ 0).2.1) = 0 := by
    rw [heJ_coe, segreJetMap_def, hΘ0]; rfl
  have hc_symm : ContinuousAt eJ.symm (eJ 0) := (heJ_symm_an (eJ 0) hy₀_tgt).continuousAt
  have hc_zw : ContinuousAt (fun y : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ (y.1, y.2.1)) (eJ 0) :=
    continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  have hzw_good : ∀ᶠ zw : (Fin n → ℂ) × ℂ in 𝓝 0,
      (M_z zw).det ≠ 0 ∧ c_den zw ≠ 0 ∧
      fderiv ℂ (Gz b) zw (0, 1) = Gzw b zw ∧
      ∀ m : Fin n, fderiv ℂ (Fz b m) zw (0, 1) = Fzw b m zw := by
    exact (hMz_det_an.continuousAt.eventually_ne hMz0_det_ne).and
      ((hcden_an.continuousAt.eventually_ne hcden_0_ne).and
        ((hGz_w_eq b).and (Filter.eventually_all.mpr fun m ↦ hFz_w_eq b m)))
  have hlim_symm : Tendsto eJ.symm (𝓝 (eJ 0)) (𝓝 0) := by
    have h := hc_symm.tendsto; rwa [hsymm_y₀] at h
  have hlim_zw : Tendsto (fun y : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ (y.1, y.2.1))
      (𝓝 (eJ 0)) (𝓝 0) := by
    have h := hc_zw.tendsto; rwa [heJ0_zw] at h
  filter_upwards [eJ.open_target.mem_nhds hy₀_tgt,
    hlim_symm.eventually (Filter.eventually_all.mpr h1st_ev),
    hlim_symm.eventually (h2nd_ev a b),
    hlim_zw.eventually hzw_good]
    with y hy h1_y h2_y ⟨hMz_det, hcden_ne, hGzb_w, hFzb_w⟩
  have hJ_right : segreJetMap n Θ (eJ.symm y) = y := by rw [← heJ_coe, eJ.right_inv hy]
  rw [segreJetMap_def] at hJ_right
  set zw : (Fin n → ℂ) × ℂ := (y.1, y.2.1)
  set p : Fin n → ℂ := y.2.2
  have hx_zw : ((eJ.symm y).1, Θ (eJ.symm y)) = zw :=
    Prod.ext (congr_arg (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ q.1) hJ_right)
      (congr_arg (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ q.2.1) hJ_right)
  have hx_p : (fun d ↦ TauCeti.partialDerivZCn1 d Θ (eJ.symm y)) = p :=
    congr_arg (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ q.2.2) hJ_right
  let V : Fin n → ℂ := fun m ↦ v_bar m (eJ.symm y).2
  have heq1 : ∀ d : Fin n,
      ∑ m : Fin n, (Fz d m zw + p d * Fw m zw) * V m = Gz d zw + p d * Gw zw := fun d ↦ by
    have hd := h1_y d
    rw [hx_zw, congr_fun hx_p d] at hd
    exact hd.symm
  have heq2 : Φ a b y * (Gw zw - ∑ m : Fin n, Fw m zw * V m) =
      (∑ m : Fin n, QF a b m zw p * V m) - QG a b zw p := by
    dsimp only at h2_y
    rw [hx_zw, hx_p] at h2_y
    change QG a b zw p + Φ a b y * Gw zw =
      ∑ m : Fin n, (QF a b m zw p + Φ a b y * Fw m zw) * V m at h2_y
    have hsplit : (∑ m : Fin n, (QF a b m zw p + Φ a b y * Fw m zw) * V m) =
        (∑ m : Fin n, QF a b m zw p * V m) + Φ a b y * ∑ m : Fin n, Fw m zw * V m := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsplit] at h2_y
    linear_combination h2_y
  -- Solve `heq1` via `E_inv zw = (M_z zw)⁻¹`.
  have hE_mul : E_inv zw * M_z zw = 1 :=
    Matrix.nonsing_inv_mul (M_z zw) (isUnit_iff_ne_zero.mpr hMz_det)
  have hV_rel : ∀ m : Fin n,
      V m = w₀ m zw + (∑ d : Fin n, E_inv zw m d * (p d - p₀ d)) *
        (Gw zw - ∑ r : Fin n, Fw r zw * V r) := by
    intro m
    have hsum_d : (∑ d : Fin n, E_inv zw m d *
        (∑ r : Fin n, (Fz d r zw + p d * Fw r zw) * V r)) =
        ∑ d : Fin n, E_inv zw m d * (Gz d zw + p d * Gw zw) :=
      Finset.sum_congr rfl fun d _ ↦ by rw [heq1 d]
    have hlhs : (∑ d : Fin n, E_inv zw m d *
        (∑ r : Fin n, (Fz d r zw + p d * Fw r zw) * V r)) =
        V m + (∑ d : Fin n, E_inv zw m d * (p d - p₀ d)) * ∑ r : Fin n, Fw r zw * V r := by
      have hd_step : ∀ d : Fin n, E_inv zw m d *
          (∑ r : Fin n, (Fz d r zw + p d * Fw r zw) * V r) =
          (∑ r : Fin n, E_inv zw m d * (M_z zw d r * V r)) +
            (E_inv zw m d * (p d - p₀ d)) * ∑ r : Fin n, Fw r zw * V r := fun d ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [M_z]; simp only [Matrix.of_apply]; ring
      rw [Finset.sum_congr rfl fun d _ ↦ hd_step d, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_comm]
      have hterm1 : (∑ r : Fin n, ∑ d : Fin n, E_inv zw m d * (M_z zw d r * V r)) = V m := by
        have hmr : ∀ r : Fin n, (∑ d : Fin n, E_inv zw m d * (M_z zw d r * V r)) =
            (E_inv zw * M_z zw) m r * V r := fun r ↦ by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ ↦ by ring
        rw [Finset.sum_congr rfl fun r _ ↦ hmr r]
        simp_rw [hE_mul, Matrix.one_apply]
        simp
      rw [hterm1]
    have hrhs : (∑ d : Fin n, E_inv zw m d * (Gz d zw + p d * Gw zw)) =
        w₀ m zw + (∑ d : Fin n, E_inv zw m d * (p d - p₀ d)) * Gw zw := by
      dsimp only [w₀, g₀_vec]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hlhs, hrhs] at hsum_d
    linear_combination hsum_d
  set S_val : ℂ := s₀ zw + ∑ e : Fin n, r_vec e zw * p e
  have hS_alt : S_val = 1 + ∑ d : Fin n, r_vec d zw * (p d - p₀ d) := by
    dsimp [S_val, s₀]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have hS_dot : S_val * (Gw zw - ∑ r : Fin n, Fw r zw * V r) = c_den zw := by
    have hfw_sum : (∑ m : Fin n, Fw m zw * V m) =
        (∑ m : Fin n, Fw m zw * w₀ m zw) +
          (∑ d : Fin n, r_vec d zw * (p d - p₀ d)) * (Gw zw - ∑ r : Fin n, Fw r zw * V r) := by
      have hstep : ∀ m : Fin n, Fw m zw * V m = Fw m zw * w₀ m zw +
          (Fw m zw * ∑ d : Fin n, E_inv zw m d * (p d - p₀ d)) *
            (Gw zw - ∑ r : Fin n, Fw r zw * V r) := fun m ↦ by
        rw [hV_rel m]; ring
      conv_lhs => rw [Finset.sum_congr rfl fun m _ ↦ hstep m]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hcomm1 : (∑ m : Fin n, Fw m zw * ∑ d : Fin n, E_inv zw m d * (p d - p₀ d)) =
          ∑ d : Fin n, r_vec d zw * (p d - p₀ d) := by
        dsimp only [r_vec]
        have hm1 : ∀ m : Fin n, Fw m zw * ∑ d : Fin n, E_inv zw m d * (p d - p₀ d) =
            ∑ d : Fin n, Fw m zw * E_inv zw m d * (p d - p₀ d) := fun m ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl fun m _ ↦ hm1 m, Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hcomm1]
    have hrg : (∑ m : Fin n, Fw m zw * w₀ m zw) = ∑ d : Fin n, r_vec d zw * g₀_vec d zw := by
      dsimp only [w₀, r_vec]
      have hm1 : ∀ m : Fin n, Fw m zw * ∑ b : Fin n, E_inv zw m b * g₀_vec b zw =
          ∑ b : Fin n, Fw m zw * E_inv zw m b * g₀_vec b zw := fun m ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl fun m _ ↦ hm1 m, Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hrg] at hfw_sum
    rw [hS_alt]
    dsimp [c_den]
    linear_combination -hfw_sum
  have hSV_eq : ∀ m : Fin n, S_val * V m = α₀ m zw + ∑ e : Fin n, α₁ m e zw * p e := fun m ↦ by
    have hm := congr_arg (S_val * ·) (hV_rel m)
    have hrhs_m : S_val * (w₀ m zw + (∑ d : Fin n, E_inv zw m d * (p d - p₀ d)) *
        (Gw zw - ∑ r : Fin n, Fw r zw * V r)) =
        S_val * w₀ m zw +
          (∑ d : Fin n, E_inv zw m d * (p d - p₀ d)) *
            (S_val * (Gw zw - ∑ r : Fin n, Fw r zw * V r)) := by ring
    rw [hrhs_m, hS_dot] at hm
    rw [hm]
    have hs1 : (∑ e : Fin n, r_vec e zw * p e) * w₀ m zw =
        ∑ e : Fin n, r_vec e zw * w₀ m zw * p e := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ d : Fin n, E_inv zw m d * (p d - p₀ d)) * c_den zw =
        (∑ e : Fin n, c_den zw * E_inv zw m e * p e) -
          c_den zw * ∑ e : Fin n, E_inv zw m e * p₀ e := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs3 : (∑ e : Fin n, (r_vec e zw * w₀ m zw + c_den zw * E_inv zw m e) * p e) =
        (∑ e : Fin n, r_vec e zw * w₀ m zw * p e) +
          ∑ e : Fin n, c_den zw * E_inv zw m e * p e := by
      simp only [add_mul, Finset.sum_add_distrib]
    dsimp [S_val, α₀, α₁]
    rw [add_mul, hs1, hs2, hs3]; ring
  have hmain_eq : Φ a b y * c_den zw =
      (∑ m : Fin n, QF a b m zw p * (α₀ m zw + ∑ e : Fin n, α₁ m e zw * p e)) -
        S_val * QG a b zw p := by
    calc Φ a b y * c_den zw
        = Φ a b y * (S_val * (Gw zw - ∑ m : Fin n, Fw m zw * V m)) := by rw [hS_dot]
      _ = S_val * (Φ a b y * (Gw zw - ∑ m : Fin n, Fw m zw * V m)) := by ring
      _ = S_val * ((∑ m : Fin n, QF a b m zw p * V m) - QG a b zw p) := by rw [heq2]
      _ = (∑ m : Fin n, QF a b m zw p * (S_val * V m)) - S_val * QG a b zw p := by
          rw [mul_sub, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = _ := by simp_rw [hSV_eq]
  -- Expand `QF` and `QG` (using `hGzb_w` and `hFzb_w`) and match `(A₀, A₁, B₂, C₃)`.
  have hQF_simp : ∀ m : Fin n, QF a b m zw p =
      Fzz a b m zw + p a * Fzw b m zw + p b * Fzw a m zw + p a * p b * Fww m zw := fun m ↦ by
    dsimp [QF]; rw [hFzb_w m]
  have hQG_simp : QG a b zw p =
      Gzz a b zw + p a * Gzw b zw + p b * Gzw a zw + p a * p b * Gww zw := by
    dsimp [QG]; rw [hGzb_w]
  simp_rw [hQF_simp, hQG_simp] at hmain_eq
  rw [eq_comm, ← sub_eq_zero]
  suffices hclear : (A₀ a b zw + (∑ e : Fin n, A₁ a b e zw * p e) +
      (∑ e : Fin n, (p a * B₂ b e zw + p b * B₂ a e zw) * p e) +
      p a * p b * ∑ e : Fin n, C₃ e zw * p e - Φ a b y) * c_den zw = 0 from
    (mul_eq_zero.mp hclear).resolve_right hcden_ne
  rw [sub_mul, hmain_eq]
  dsimp only [A₀, A₁, B₂, C₃, S_val]
  have hdiv_sum1 : (∑ e : Fin n,
      ((∑ m : Fin n, Fzz a b m zw * α₁ m e zw) - r_vec e zw * Gzz a b zw +
        PaperLib.Geometry.CRHypersurface.kroneckerDelta a e *
          ((∑ m : Fin n, Fzw b m zw * α₀ m zw) - s₀ zw * Gzw b zw) +
        PaperLib.Geometry.CRHypersurface.kroneckerDelta b e *
          ((∑ m : Fin n, Fzw a m zw * α₀ m zw) - s₀ zw * Gzw a zw)) /
        c_den zw * p e) * c_den zw =
      (∑ e : Fin n, ((∑ m : Fin n, Fzz a b m zw * α₁ m e zw) - r_vec e zw * Gzz a b zw) * p e) +
        p a * ((∑ m : Fin n, Fzw b m zw * α₀ m zw) - s₀ zw * Gzw b zw) +
        p b * ((∑ m : Fin n, Fzw a m zw * α₀ m zw) - s₀ zw * Gzw a zw) := by
    rw [Finset.sum_mul]
    have hcancel_e : ∀ e : Fin n, ∀ X : ℂ, X / c_den zw * p e * c_den zw = X * p e :=
      fun e X ↦ by field_simp [hcden_ne]
    simp_rw [hcancel_e, add_mul, Finset.sum_add_distrib]
    have hkd_a : (∑ e : Fin n, PaperLib.Geometry.CRHypersurface.kroneckerDelta a e *
        ((∑ m : Fin n, Fzw b m zw * α₀ m zw) - s₀ zw * Gzw b zw) * p e) =
        p a * ((∑ m : Fin n, Fzw b m zw * α₀ m zw) - s₀ zw * Gzw b zw) := by
      have h1 : ∀ e, PaperLib.Geometry.CRHypersurface.kroneckerDelta a e *
          ((∑ m : Fin n, Fzw b m zw * α₀ m zw) - s₀ zw * Gzw b zw) * p e =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta a e *
            (p e * ((∑ m : Fin n, Fzw b m zw * α₀ m zw) - s₀ zw * Gzw b zw)) := fun _ ↦ by ring
      simp_rw [h1, PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul]
    have hkd_b : (∑ e : Fin n, PaperLib.Geometry.CRHypersurface.kroneckerDelta b e *
        ((∑ m : Fin n, Fzw a m zw * α₀ m zw) - s₀ zw * Gzw a zw) * p e) =
        p b * ((∑ m : Fin n, Fzw a m zw * α₀ m zw) - s₀ zw * Gzw a zw) := by
      have h1 : ∀ e, PaperLib.Geometry.CRHypersurface.kroneckerDelta b e *
          ((∑ m : Fin n, Fzw a m zw * α₀ m zw) - s₀ zw * Gzw a zw) * p e =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta b e *
            (p e * ((∑ m : Fin n, Fzw a m zw * α₀ m zw) - s₀ zw * Gzw a zw)) := fun _ ↦ by ring
      simp_rw [h1, PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul]
    rw [hkd_a, hkd_b]
  have hdiv_sum2 : (∑ e : Fin n,
      (p a * (((∑ m : Fin n, Fzw b m zw * α₁ m e zw) - r_vec e zw * Gzw b zw +
          PaperLib.Geometry.CRHypersurface.kroneckerDelta b e *
            (((∑ m : Fin n, Fww m zw * α₀ m zw) - s₀ zw * Gww zw) / 2)) / c_den zw) +
        p b * (((∑ m : Fin n, Fzw a m zw * α₁ m e zw) - r_vec e zw * Gzw a zw +
          PaperLib.Geometry.CRHypersurface.kroneckerDelta a e *
            (((∑ m : Fin n, Fww m zw * α₀ m zw) - s₀ zw * Gww zw) / 2)) / c_den zw)) * p e) *
        c_den zw =
      p a * (∑ e : Fin n, ((∑ m : Fin n, Fzw b m zw * α₁ m e zw) - r_vec e zw * Gzw b zw) * p e) +
        p b * (∑ e : Fin n,
          ((∑ m : Fin n, Fzw a m zw * α₁ m e zw) - r_vec e zw * Gzw a zw) * p e) +
        p a * p b * ((∑ m : Fin n, Fww m zw * α₀ m zw) - s₀ zw * Gww zw) := by
    rw [Finset.sum_mul]
    have hcancel_e : ∀ e : Fin n, ∀ X Y : ℂ,
        (p a * (X / c_den zw) + p b * (Y / c_den zw)) * p e * c_den zw =
          p a * (X * p e) + p b * (Y * p e) := fun e X Y ↦ by field_simp [hcden_ne]
    simp_rw [hcancel_e, Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    set W₀ := (∑ m : Fin n, Fww m zw * α₀ m zw) - s₀ zw * Gww zw
    have hkd_b : (∑ e : Fin n,
        PaperLib.Geometry.CRHypersurface.kroneckerDelta b e * (W₀ / 2) * p e) =
        p b * (W₀ / 2) := by
      have h1 : ∀ e, PaperLib.Geometry.CRHypersurface.kroneckerDelta b e * (W₀ / 2) * p e =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta b e * (p e * (W₀ / 2)) := fun _ ↦ by ring
      simp_rw [h1, PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul]
    have hkd_a : (∑ e : Fin n,
        PaperLib.Geometry.CRHypersurface.kroneckerDelta a e * (W₀ / 2) * p e) =
        p a * (W₀ / 2) := by
      have h1 : ∀ e, PaperLib.Geometry.CRHypersurface.kroneckerDelta a e * (W₀ / 2) * p e =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta a e * (p e * (W₀ / 2)) := fun _ ↦ by ring
      simp_rw [h1, PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul]
    rw [hkd_b, hkd_a]; ring
  have hdiv_sum3 : (p a * p b * ∑ e : Fin n,
      ((∑ m : Fin n, Fww m zw * α₁ m e zw) - r_vec e zw * Gww zw) / c_den zw * p e) * c_den zw =
      p a * p b * ∑ e : Fin n,
        ((∑ m : Fin n, Fww m zw * α₁ m e zw) - r_vec e zw * Gww zw) * p e := by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by field_simp [hcden_ne]
  have hdiv_0 : ((∑ m : Fin n, Fzz a b m zw * α₀ m zw) - s₀ zw * Gzz a b zw) / c_den zw *
      c_den zw = (∑ m : Fin n, Fzz a b m zw * α₀ m zw) - s₀ zw * Gzz a b zw :=
    div_mul_cancel₀ _ hcden_ne
  rw [add_mul, add_mul, add_mul, hdiv_0, hdiv_sum1, hdiv_sum2, hdiv_sum3]
  -- Pure bilinear sum interchange in `(m, e)`.
  have hexp_m : (∑ m : Fin n,
      (Fzz a b m zw + p a * Fzw b m zw + p b * Fzw a m zw + p a * p b * Fww m zw) *
        (α₀ m zw + ∑ e : Fin n, α₁ m e zw * p e)) =
      (∑ m : Fin n, Fzz a b m zw * α₀ m zw) +
        (∑ e : Fin n, (∑ m : Fin n, Fzz a b m zw * α₁ m e zw) * p e) +
        p a * (∑ m : Fin n, Fzw b m zw * α₀ m zw) +
        p a * (∑ e : Fin n, (∑ m : Fin n, Fzw b m zw * α₁ m e zw) * p e) +
        p b * (∑ m : Fin n, Fzw a m zw * α₀ m zw) +
        p b * (∑ e : Fin n, (∑ m : Fin n, Fzw a m zw * α₁ m e zw) * p e) +
        p a * p b * (∑ m : Fin n, Fww m zw * α₀ m zw) +
        p a * p b * (∑ e : Fin n, (∑ m : Fin n, Fww m zw * α₁ m e zw) * p e) := by
    have hcomm_sum : ∀ K_m : Fin n → ℂ,
        (∑ m : Fin n, K_m m * ∑ e : Fin n, α₁ m e zw * p e) =
          ∑ e : Fin n, (∑ m : Fin n, K_m m * α₁ m e zw) * p e := fun K_m ↦ by
      simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    have hp1 : ∀ K_m : Fin n → ℂ, ∀ q_s : ℂ,
        (∑ m : Fin n, q_s * K_m m * α₀ m zw) = q_s * ∑ m : Fin n, K_m m * α₀ m zw :=
      fun K_m q_s ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hp2 : ∀ K_m : Fin n → ℂ, ∀ q_s : ℂ,
        (∑ m : Fin n, q_s * K_m m * ∑ e : Fin n, α₁ m e zw * p e) =
          q_s * ∑ e : Fin n, (∑ m : Fin n, K_m m * α₁ m e zw) * p e := fun K_m q_s ↦ by
      rw [← hcomm_sum K_m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcomm_sum, hp1 (fun m ↦ Fzw b m zw) (p a), hp2 (fun m ↦ Fzw b m zw) (p a),
      hp1 (fun m ↦ Fzw a m zw) (p b), hp2 (fun m ↦ Fzw a m zw) (p b),
      hp1 (fun m ↦ Fww m zw) (p a * p b), hp2 (fun m ↦ Fww m zw) (p a * p b)]
    ring
  rw [hexp_m]
  have hpull_r : ∀ C : ℂ, (∑ e : Fin n, r_vec e zw * C * p e) =
      C * ∑ e : Fin n, r_vec e zw * p e := fun C ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [sub_mul, Finset.sum_sub_distrib, hpull_r]
  ring

/-- **Necessity of `IsSegreHachtroudiFlatAt` for local pseudosphericity.** -/
theorem isSegreHachtroudiFlatAt_zero_of_isSomePseudoSphericalAt {n : ℕ}
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hU₀ : IsOpen U₀) (h0 : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ 0) (hreal : TauCeti.IsRealGraphingFunCn1At n Θ 0)
    (hlevi : TauCeti.IsLeviNondegenerateCn1At n Θ 0)
    (hps : TauCeti.IsSomePseudoSphericalAt n (TauCeti.graphedHypersurfaceTBar n Θ U₀) 0) :
    PaperLib.Geometry.CRHypersurface.IsSegreHachtroudiFlatAt n Θ 0 := by
  have hΘ0 : Θ 0 = 0 := by
    have hp := (TauCeti.mem_graphedHypersurfaceTBar_iff.mp h0).2
    rwa [TauCeti.conjTBar_zero, eq_comm] at hp
  obtain ⟨eJ, heJ_coe, h0_src, _, hsrc, heJ_an, heJ_symm_an⟩ :=
    exists_segreJetOpenPartialHomeomorph hΘ0 hΘ hlevi
  obtain ⟨A₀, A₁, B₂, C₃, hA₀_an, hA₁_an, hB₂_an, hC₃_an, hΦ_cub⟩ :=
    exists_cubicProjective_segreJet_of_isSomePseudoSphericalAt hU₀ h0 hΘ hreal heJ_coe h0_src
      heJ_symm_an hps
  refine (isSegreHachtroudiFlatAt_iff_jetPartialP heJ_coe h0_src hsrc heJ_an heJ_symm_an).mpr ?_
  let P_cub : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun a b q ↦
    A₀ a b (q.1, q.2.1) +
      (∑ e : Fin n, A₁ a b e (q.1, q.2.1) * q.2.2 e) +
      (∑ e : Fin n, (q.2.2 a * B₂ b e (q.1, q.2.1) + q.2.2 b * B₂ a e (q.1, q.2.1)) * q.2.2 e) +
      q.2.2 a * q.2.2 b * ∑ e : Fin n, C₃ e (q.1, q.2.1) * q.2.2 e
  let πzw : ((Fin n → ℂ) × ℂ × (Fin n → ℂ)) →L[ℂ] ((Fin n → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod
      ((ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))
  have hπzw_0 : πzw (eJ 0) = 0 := by rw [heJ_coe, segreJetMap_def, hΘ0]; rfl
  -- Compute `jetPartialP d (P_cub a b)` where `(A₀, A₁, B₂, C₃)` are differentiable.
  let P_d1 : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun a b d q ↦
    A₁ a b d (q.1, q.2.1) +
      PaperLib.Geometry.CRHypersurface.kroneckerDelta a d *
        (∑ e : Fin n, B₂ b e (q.1, q.2.1) * q.2.2 e) +
      PaperLib.Geometry.CRHypersurface.kroneckerDelta b d *
        (∑ e : Fin n, B₂ a e (q.1, q.2.1) * q.2.2 e) +
      (q.2.2 a * B₂ b d (q.1, q.2.1) + q.2.2 b * B₂ a d (q.1, q.2.1)) +
      (PaperLib.Geometry.CRHypersurface.kroneckerDelta a d * q.2.2 b +
          q.2.2 a * PaperLib.Geometry.CRHypersurface.kroneckerDelta b d) *
        (∑ e : Fin n, C₃ e (q.1, q.2.1) * q.2.2 e) +
      q.2.2 a * q.2.2 b * C₃ d (q.1, q.2.1)
  have hzw_an_ev : ∀ᶠ q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) in 𝓝 (eJ 0),
      (∀ a b, AnalyticAt ℂ (A₀ a b) (πzw q)) ∧
      (∀ a b e, AnalyticAt ℂ (A₁ a b e) (πzw q)) ∧
      (∀ b e, AnalyticAt ℂ (B₂ b e) (πzw q)) ∧
      (∀ e, AnalyticAt ℂ (C₃ e) (πzw q)) := by
    have ht : Tendsto πzw (𝓝 (eJ 0)) (𝓝 0) := by
      have h := πzw.continuous.tendsto (eJ 0); rwa [hπzw_0] at h
    exact (ht.eventually (Filter.eventually_all.mpr fun a ↦
        Filter.eventually_all.mpr fun b ↦ (hA₀_an a b).eventually_analyticAt)).and
      ((ht.eventually (Filter.eventually_all.mpr fun a ↦
        Filter.eventually_all.mpr fun b ↦
          Filter.eventually_all.mpr fun e ↦ (hA₁_an a b e).eventually_analyticAt)).and
        ((ht.eventually (Filter.eventually_all.mpr fun b ↦
          Filter.eventually_all.mpr fun e ↦ (hB₂_an b e).eventually_analyticAt)).and
          (ht.eventually (Filter.eventually_all.mpr fun e ↦ (hC₃_an e).eventually_analyticAt))))
  have hd1_eq : ∀ a b d : Fin n, jetPartialP d (P_cub a b) =ᶠ[𝓝 (eJ 0)] P_d1 a b d := by
    intro a b d
    filter_upwards [hzw_an_ev] with q ⟨hA0q, hA1q, hB2q, hC3q⟩
    have hc_zw : ∀ {K : (Fin n → ℂ) × ℂ → ℂ}, AnalyticAt ℂ K (πzw q) →
        HasFDerivAt (fun r ↦ K (r.1, r.2.1)) ((fderiv ℂ K (πzw q)).comp πzw) q :=
      fun hK ↦ hK.differentiableAt.hasFDerivAt.comp q πzw.hasFDerivAt
    have hd_t0 := hc_zw (hA0q a b)
    have hd_t1 := (HasFDerivAt.sum fun e (_ : e ∈ Finset.univ) ↦
      (hc_zw (hA1q a b e)).mul (hasFDerivAt_coordP e q)).congr_of_eventuallyEq
      (show (fun r : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        ∑ e : Fin n, A₁ a b e (r.1, r.2.1) * r.2.2 e) =ᶠ[𝓝 q] _ from
        Eventually.of_forall fun _ ↦ by simp)
    have hd_t2 := (HasFDerivAt.sum fun e (_ : e ∈ Finset.univ) ↦
      (((hasFDerivAt_coordP a q).mul (hc_zw (hB2q b e))).add
        ((hasFDerivAt_coordP b q).mul (hc_zw (hB2q a e)))).mul
        (hasFDerivAt_coordP e q)).congr_of_eventuallyEq
      (show (fun r : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        ∑ e : Fin n, (r.2.2 a * B₂ b e (r.1, r.2.1) + r.2.2 b * B₂ a e (r.1, r.2.1)) *
          r.2.2 e) =ᶠ[𝓝 q] _ from
        Eventually.of_forall fun _ ↦ by simp)
    have hd_sumC0 := (HasFDerivAt.sum fun e (_ : e ∈ Finset.univ) ↦
      (hc_zw (hC3q e)).mul (hasFDerivAt_coordP e q)).congr_of_eventuallyEq
      (show (fun r : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        ∑ e : Fin n, C₃ e (r.1, r.2.1) * r.2.2 e) =ᶠ[𝓝 q] _ from
        Eventually.of_forall fun _ ↦ by simp)
    have hd_t3 := ((hasFDerivAt_coordP a q).mul (hasFDerivAt_coordP b q)).mul hd_sumC0
    have hd_all := (((hd_t0.add hd_t1).add hd_t2).add hd_t3).congr_of_eventuallyEq
      (show P_cub a b =ᶠ[𝓝 q] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd_all.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single d 1)) = 0 := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_apply, sum_apply, Pi.add_apply, Pi.mul_apply,
      hπ_dir, map_zero, single_apply_eq_kroneckerDelta, smul_eq_mul]
    have hs1 : (∑ e : Fin n,
        (A₁ a b e (q.1, q.2.1) * PaperLib.Geometry.CRHypersurface.kroneckerDelta d e +
          q.2.2 e * 0)) = A₁ a b d (q.1, q.2.1) := by
      rw [Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ (by ring : _ =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta d e * A₁ a b e (q.1, q.2.1))]
      exact PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul d _
    have hs2 : (∑ e : Fin n,
        ((q.2.2 a * B₂ b e (q.1, q.2.1) + q.2.2 b * B₂ a e (q.1, q.2.1)) *
            PaperLib.Geometry.CRHypersurface.kroneckerDelta d e +
          q.2.2 e * ((q.2.2 a * 0 +
              B₂ b e (q.1, q.2.1) * PaperLib.Geometry.CRHypersurface.kroneckerDelta d a) +
            (q.2.2 b * 0 +
              B₂ a e (q.1, q.2.1) * PaperLib.Geometry.CRHypersurface.kroneckerDelta d b)))) =
        (q.2.2 a * B₂ b d (q.1, q.2.1) + q.2.2 b * B₂ a d (q.1, q.2.1)) +
          (PaperLib.Geometry.CRHypersurface.kroneckerDelta d a *
              (∑ e : Fin n, B₂ b e (q.1, q.2.1) * q.2.2 e) +
            PaperLib.Geometry.CRHypersurface.kroneckerDelta d b *
              (∑ e : Fin n, B₂ a e (q.1, q.2.1) * q.2.2 e)) := by
      rw [Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ (by ring : _ =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta d e *
              (q.2.2 a * B₂ b e (q.1, q.2.1) + q.2.2 b * B₂ a e (q.1, q.2.1)) +
            (PaperLib.Geometry.CRHypersurface.kroneckerDelta d a *
                (B₂ b e (q.1, q.2.1) * q.2.2 e) +
              PaperLib.Geometry.CRHypersurface.kroneckerDelta d b *
                (B₂ a e (q.1, q.2.1) * q.2.2 e))),
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hs3 : (∑ e : Fin n,
        (C₃ e (q.1, q.2.1) * PaperLib.Geometry.CRHypersurface.kroneckerDelta d e + q.2.2 e * 0)) =
        C₃ d (q.1, q.2.1) := by
      rw [Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ (by ring : _ =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta d e * C₃ e (q.1, q.2.1))]
      exact PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul d _
    rw [hs1, hs2, hs3, PaperLib.Geometry.CRHypersurface.kroneckerDelta_comm d a,
      PaperLib.Geometry.CRHypersurface.kroneckerDelta_comm d b]
    dsimp [P_d1]; ring
  -- Compute `jetPartialP c (P_d1 a b d)` and identify it with `projectiveTraceTensor A_tr`.
  let A_tr : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → Fin n → Fin n → ℂ := fun q b d ↦
    B₂ b d (q.1, q.2.1) + q.2.2 b * C₃ d (q.1, q.2.1) +
      PaperLib.Geometry.CRHypersurface.kroneckerDelta b d *
        ((∑ e : Fin n, C₃ e (q.1, q.2.1) * q.2.2 e) / 2)
  have hd2_eq : ∀ a b c d : Fin n,
      jetPartialP c (P_d1 a b d) =ᶠ[𝓝 (eJ 0)]
        fun q ↦ PaperLib.Geometry.CRHypersurface.projectiveTraceTensor (A_tr q) a b c d := by
    intro a b c d
    filter_upwards [hzw_an_ev] with q ⟨_, hA1q, hB2q, hC3q⟩
    have hc_zw : ∀ {K : (Fin n → ℂ) × ℂ → ℂ}, AnalyticAt ℂ K (πzw q) →
        HasFDerivAt (fun r ↦ K (r.1, r.2.1)) ((fderiv ℂ K (πzw q)).comp πzw) q :=
      fun hK ↦ hK.differentiableAt.hasFDerivAt.comp q πzw.hasFDerivAt
    have hd_sumB := fun r_idx : Fin n ↦
      (HasFDerivAt.sum fun e (_ : e ∈ Finset.univ) ↦
        (hc_zw (hB2q r_idx e)).mul (hasFDerivAt_coordP e q)).congr_of_eventuallyEq
        (show (fun r : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
          ∑ e : Fin n, B₂ r_idx e (r.1, r.2.1) * r.2.2 e) =ᶠ[𝓝 q] _ from
          Eventually.of_forall fun _ ↦ by simp)
    have hd_sumC := (HasFDerivAt.sum fun e (_ : e ∈ Finset.univ) ↦
      (hc_zw (hC3q e)).mul (hasFDerivAt_coordP e q)).congr_of_eventuallyEq
      (show (fun r : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        ∑ e : Fin n, C₃ e (r.1, r.2.1) * r.2.2 e) =ᶠ[𝓝 q] _ from
        Eventually.of_forall fun _ ↦ by simp)
    have hd_linB := ((hasFDerivAt_coordP a q).mul (hc_zw (hB2q b d))).add
      ((hasFDerivAt_coordP b q).mul (hc_zw (hB2q a d)))
    have hd_linC :=
      (((hasFDerivAt_coordP b q).const_mul
          (PaperLib.Geometry.CRHypersurface.kroneckerDelta a d)).add
        ((hasFDerivAt_coordP a q).const_mul
          (PaperLib.Geometry.CRHypersurface.kroneckerDelta b d))).mul hd_sumC
    have hd_quadC := ((hasFDerivAt_coordP a q).mul (hasFDerivAt_coordP b q)).mul (hc_zw (hC3q d))
    have hd_all := ((((((hc_zw (hA1q a b d)).add
      ((hd_sumB b).const_mul (PaperLib.Geometry.CRHypersurface.kroneckerDelta a d))).add
      ((hd_sumB a).const_mul (PaperLib.Geometry.CRHypersurface.kroneckerDelta b d))).add
        hd_linB).add hd_linC).add
      hd_quadC).congr_of_eventuallyEq
      (show P_d1 a b d =ᶠ[𝓝 q] _ from Eventually.of_forall fun _ ↦ by dsimp [P_d1]; ring)
    rw [jetPartialP_def, hd_all.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single c 1)) = 0 := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_apply, sum_apply, hπ_dir, map_zero,
      single_apply_eq_kroneckerDelta, smul_eq_mul]
    have hsB : ∀ r_idx : Fin n,
        (∑ e : Fin n,
          (B₂ r_idx e (q.1, q.2.1) * PaperLib.Geometry.CRHypersurface.kroneckerDelta c e +
            q.2.2 e * 0)) = B₂ r_idx c (q.1, q.2.1) := fun r_idx ↦ by
      rw [Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ (by ring : _ =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta c e * B₂ r_idx e (q.1, q.2.1))]
      exact PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul c _
    have hsC : (∑ e : Fin n,
        (C₃ e (q.1, q.2.1) * PaperLib.Geometry.CRHypersurface.kroneckerDelta c e + q.2.2 e * 0)) =
        C₃ c (q.1, q.2.1) := by
      rw [Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ (by ring : _ =
          PaperLib.Geometry.CRHypersurface.kroneckerDelta c e * C₃ e (q.1, q.2.1))]
      exact PaperLib.Geometry.CRHypersurface.sum_kroneckerDelta_right_mul c _
    rw [hsB b, hsB a, hsC, PaperLib.Geometry.CRHypersurface.kroneckerDelta_comm c a,
      PaperLib.Geometry.CRHypersurface.kroneckerDelta_comm c b,
      PaperLib.Geometry.CRHypersurface.projectiveTraceTensor_def]
    dsimp [A_tr]; ring
  let Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ :=
    fun a b y ↦ TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) (eJ.symm y)
  have hΦ_d2_ev : ∀ a b c d : Fin n,
      jetPartialP c (jetPartialP d (Φ a b)) =ᶠ[𝓝 (eJ 0)]
        fun q ↦ PaperLib.Geometry.CRHypersurface.projectiveTraceTensor (A_tr q) a b c d := by
    intro a b c d
    have h1 : jetPartialP d (Φ a b) =ᶠ[𝓝 (eJ 0)] P_d1 a b d :=
      (jetPartialP_eventuallyEq d (hΦ_cub a b)).trans (hd1_eq a b d)
    exact (jetPartialP_eventuallyEq c h1).trans (hd2_eq a b c d)
  intro k₁ k₂ l₁ l₂
  filter_upwards [Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
    Filter.eventually_all.mpr fun c ↦ Filter.eventually_all.mpr fun d ↦ hΦ_d2_ev a b c d]
    with q hq
  have hfun : (fun a b c d : Fin n ↦ jetPartialP c (jetPartialP d (Φ a b)) q) =
      PaperLib.Geometry.CRHypersurface.projectiveTraceTensor (A_tr q) := by
    ext a b c d; exact hq a b c d
  rw [hfun, PaperLib.Geometry.CRHypersurface.hachtroudiOperator_projectiveTraceTensor]
  rfl

/-- **Necessity of `IsSegreSphericalAt` at `0` for local sphericity in `ℂ²`.** -/
theorem isSegreSphericalAt_zero_of_isSphericalAt
    {U : Set (ℂ × ℂ)} {Θ₂ : ℂ × ℂ × ℂ → ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ × ℂ) ∈ TauCeti.graphedHypersurface Θ₂ U)
    (hΘ₂ : AnalyticAt ℂ Θ₂ 0) (hreal₂ : TauCeti.IsRealGraphingFunC2At Θ₂ 0)
    (hlevi₂ : TauCeti.IsLeviNondegenerateC2At Θ₂ 0)
    (hsph : TauCeti.IsSphericalAt (TauCeti.graphedHypersurface Θ₂ U) 0) :
    PaperLib.Geometry.CRHypersurface.IsSegreSphericalAt Θ₂ 0 := by
  let U₀ : Set ((Fin 1 → ℂ) × ℂ) := TauCeti.equivFinOneCn1 ⁻¹' U
  let Θ : (Fin 1 → ℂ) × (Fin 2 → ℂ) → ℂ := Θ₂ ∘ TauCeti.equivFinOneGraphArg
  have hU₀ : IsOpen U₀ := hU.preimage TauCeti.equivFinOneCn1.continuous
  have himg : TauCeti.equivFinOneCn1 '' TauCeti.graphedHypersurfaceTBar 1 Θ U₀ =
      TauCeti.graphedHypersurface Θ₂ U :=
    TauCeti.equivFinOneCn1_image_graphedHypersurfaceTBar Θ₂ U
  have hpt : TauCeti.equivFinOneGraphArg 0 = 0 := map_zero _
  have h0_gr : (0 : (Fin 1 → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar 1 Θ U₀ :=
    TauCeti.equivFinOneCn1_mem_graphedHypersurface_iff.mp (by rwa [map_zero])
  have hΘ_an : AnalyticAt ℂ Θ 0 :=
    hΘ₂.comp_of_eq (TauCeti.equivFinOneGraphArg.analyticAt 0) hpt
  have hreal : TauCeti.IsRealGraphingFunCn1At 1 Θ 0 :=
    TauCeti.isRealGraphingFunCn1At_one_comp_equivFinOneGraphArg_iff.mpr (hpt.symm ▸ hreal₂)
  have hlevi : TauCeti.IsLeviNondegenerateCn1At 1 Θ 0 :=
    (TauCeti.isLeviNondegenerateCn1At_one_comp_equivFinOneGraphArg_iff Θ₂ 0).mpr
      (hpt.symm ▸ hlevi₂)
  have hps : TauCeti.IsSomePseudoSphericalAt 1 (TauCeti.graphedHypersurfaceTBar 1 Θ U₀) 0 := by
    rw [TauCeti.isSomePseudoSphericalAt_one_iff_isSphericalAt, himg, map_zero]
    exact hsph
  have hΘ0 : Θ 0 = 0 := by
    have hp := (TauCeti.mem_graphedHypersurfaceTBar_iff.mp h0_gr).2
    rwa [TauCeti.conjTBar_zero, eq_comm] at hp
  obtain ⟨eJ, heJ_coe, h0_src, _, hsrc, heJ_an, heJ_symm_an⟩ :=
    exists_segreJetOpenPartialHomeomorph hΘ0 hΘ_an hlevi
  obtain ⟨A₀, A₁, B₂, C₃, hA₀_an, hA₁_an, hB₂_an, hC₃_an, hΦ_cub⟩ :=
    exists_cubicProjective_segreJet_of_isSomePseudoSphericalAt hU₀ h0_gr hΘ_an hreal heJ_coe h0_src
      heJ_symm_an hps
  refine (isSegreSphericalAt_iff_jetPartialP_four heJ_coe h0_src hsrc heJ_an heJ_symm_an).mpr ?_
  -- For `n = 1`, `Φ 0 0` is a cubic polynomial in `p 0`, whose 4th `p`-derivative is `0`.
  let c₀ : ((Fin 1 → ℂ) × ℂ) → ℂ := A₀ 0 0
  let c₁ : ((Fin 1 → ℂ) × ℂ) → ℂ := A₁ 0 0 0
  let c₂ : ((Fin 1 → ℂ) × ℂ) → ℂ := fun zw ↦ 2 * B₂ 0 0 zw
  let c₃ : ((Fin 1 → ℂ) × ℂ) → ℂ := C₃ 0
  let P₃ : ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) → ℂ := fun q ↦
    c₀ (q.1, q.2.1) + c₁ (q.1, q.2.1) * q.2.2 0 + c₂ (q.1, q.2.1) * (q.2.2 0) ^ 2 +
      c₃ (q.1, q.2.1) * (q.2.2 0) ^ 3
  let P₂ : ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) → ℂ := fun q ↦
    c₁ (q.1, q.2.1) + 2 * c₂ (q.1, q.2.1) * q.2.2 0 + 3 * c₃ (q.1, q.2.1) * (q.2.2 0) ^ 2
  let P₁ : ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) → ℂ := fun q ↦
    2 * c₂ (q.1, q.2.1) + 6 * c₃ (q.1, q.2.1) * q.2.2 0
  let P₀ : ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) → ℂ := fun q ↦ 6 * c₃ (q.1, q.2.1)
  have hΦ_eq_P₃ : (fun y ↦ TauCeti.partialDerivZCn1 0 (TauCeti.partialDerivZCn1 0 Θ) (eJ.symm y))
      =ᶠ[𝓝 (eJ 0)] P₃ := by
    filter_upwards [hΦ_cub 0 0] with q hq
    rw [hq]
    simp only [Fin.sum_univ_one, P₃, c₀, c₁, c₂, c₃]; ring
  let πzw : ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) →L[ℂ] ((Fin 1 → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod
      ((ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))
  have hπzw_0 : πzw (eJ 0) = 0 := by rw [heJ_coe, segreJetMap_def, hΘ0]; rfl
  have hc_an_ev : ∀ᶠ q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) in 𝓝 (eJ 0),
      AnalyticAt ℂ c₀ (πzw q) ∧ AnalyticAt ℂ c₁ (πzw q) ∧
      AnalyticAt ℂ c₂ (πzw q) ∧ AnalyticAt ℂ c₃ (πzw q) := by
    have ht : Tendsto πzw (𝓝 (eJ 0)) (𝓝 0) := by
      have h := πzw.continuous.tendsto (eJ 0); rwa [hπzw_0] at h
    exact (ht.eventually (hA₀_an 0 0).eventually_analyticAt).and
      ((ht.eventually (hA₁_an 0 0 0).eventually_analyticAt).and
        ((ht.eventually (analyticAt_const.mul (hB₂_an 0 0)).eventually_analyticAt).and
          (ht.eventually (hC₃_an 0).eventually_analyticAt)))
  have hd32 : jetPartialP 0 P₃ =ᶠ[𝓝 (eJ 0)] P₂ := by
    filter_upwards [hc_an_ev] with q ⟨hc0, hc1, hc2, hc3⟩
    have hc_zw : ∀ {K : (Fin 1 → ℂ) × ℂ → ℂ}, AnalyticAt ℂ K (πzw q) →
        HasFDerivAt (fun r ↦ K (r.1, r.2.1)) ((fderiv ℂ K (πzw q)).comp πzw) q :=
      fun hK ↦ hK.differentiableAt.hasFDerivAt.comp q πzw.hasFDerivAt
    have hp := hasFDerivAt_coordP (0 : Fin 1) q
    have hd_all := ((((hc_zw hc0).add ((hc_zw hc1).mul hp)).add ((hc_zw hc2).mul (hp.pow 2))).add
      ((hc_zw hc3).mul (hp.pow 3))).congr_of_eventuallyEq
      (show P₃ =ᶠ[𝓝 q] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd_all.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single 0 1)) = 0 := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_apply, hπ_dir, map_zero, Pi.single_eq_same,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, P₂]
    dsimp; ring
  have hd21 : jetPartialP 0 P₂ =ᶠ[𝓝 (eJ 0)] P₁ := by
    filter_upwards [hc_an_ev] with q ⟨_, hc1, hc2, hc3⟩
    have hc_zw : ∀ {K : (Fin 1 → ℂ) × ℂ → ℂ}, AnalyticAt ℂ K (πzw q) →
        HasFDerivAt (fun r ↦ K (r.1, r.2.1)) ((fderiv ℂ K (πzw q)).comp πzw) q :=
      fun hK ↦ hK.differentiableAt.hasFDerivAt.comp q πzw.hasFDerivAt
    have hp := hasFDerivAt_coordP (0 : Fin 1) q
    have hd_all := (((hc_zw hc1).add (((hc_zw hc2).const_mul (2 : ℂ)).mul hp)).add
      (((hc_zw hc3).const_mul (3 : ℂ)).mul (hp.pow 2))).congr_of_eventuallyEq
      (show P₂ =ᶠ[𝓝 q] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd_all.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single 0 1)) = 0 := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_apply, hπ_dir, map_zero, Pi.single_eq_same,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, P₁]
    dsimp; ring
  have hd10 : jetPartialP 0 P₁ =ᶠ[𝓝 (eJ 0)] P₀ := by
    filter_upwards [hc_an_ev] with q ⟨_, _, hc2, hc3⟩
    have hc_zw : ∀ {K : (Fin 1 → ℂ) × ℂ → ℂ}, AnalyticAt ℂ K (πzw q) →
        HasFDerivAt (fun r ↦ K (r.1, r.2.1)) ((fderiv ℂ K (πzw q)).comp πzw) q :=
      fun hK ↦ hK.differentiableAt.hasFDerivAt.comp q πzw.hasFDerivAt
    have hp := hasFDerivAt_coordP (0 : Fin 1) q
    have hd_all := (((hc_zw hc2).const_mul (2 : ℂ)).add
      (((hc_zw hc3).const_mul (6 : ℂ)).mul hp)).congr_of_eventuallyEq
      (show P₁ =ᶠ[𝓝 q] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd_all.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single 0 1)) = 0 := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_apply, hπ_dir, map_zero, Pi.single_eq_same,
      smul_eq_mul, P₀]
    ring
  have hd00 : jetPartialP 0 P₀ =ᶠ[𝓝 (eJ 0)] 0 := by
    filter_upwards [hc_an_ev] with q ⟨_, _, _, hc3⟩
    exact jetPartialP_const_zw 0 (fun zw ↦ 6 * c₃ zw) q
      ((differentiableAt_const 6).mul hc3.differentiableAt)
  exact (jetPartialP_eventuallyEq 0 (jetPartialP_eventuallyEq 0
    (jetPartialP_eventuallyEq 0 ((jetPartialP_eventuallyEq 0 hΦ_eq_P₃).trans hd32)
      |>.trans hd21) |>.trans hd10)).trans hd00

end CubicProjectiveJet

end PaperLib.Geometry.Complex.CRHypersurface
