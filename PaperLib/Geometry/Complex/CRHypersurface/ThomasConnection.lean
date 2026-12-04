/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.CRHypersurface.SegreJetSystem

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp

/-!
# Normal Thomas Projective Connection and Cubic-Projective Integration of Segre 2-Jets

This module integrates scalar Segre sphericity (`∂_p^4 (Φ 0 0) = 0`, `n = 1`) and Hachtroudi
flatness (`hachtroudiOperator (∂_p^2 Φ) = 0`, `2 ≤ n`) into cubic-projective polynomiality in the
fiber slopes `p`, constructs the unique trace-free symmetric normal Thomas projective connection
`thomasConnection` (`Π^γ_{α, β}(z, w)`), and defines its projective Riemann, Schouten, Weyl, and
Cotton curvature tensors (`projRiemann`, `projSchouten`, `projWeyl`, `projCotton`) together with
their Bianchi and trace identities.

## Main definitions

* `PaperLib.Geometry.Complex.CRHypersurface.basePartial`: coordinate partial derivative `∂_{x_α}` on
  base space `(Fin n → ℂ) × ℂ` (`α : Fin (n + 1)`).
* `PaperLib.Geometry.Complex.CRHypersurface.projNormalCovec`: normal covector `ξ(p)` with components
  `-p_d` (`Fin.castSucc d`) and `1` (`Fin.last n`).
* `PaperLib.Geometry.Complex.CRHypersurface.projTangentVec`: lifted tangent frame `e_a(p)` with
  components `δ_{a, d}` (`Fin.castSucc d`) and `p_a` (`Fin.last n`).
* `PaperLib.Geometry.Complex.CRHypersurface.thomasConnection`: closed-form trace-free symmetric
  normal Thomas projective connection `Π^γ_{α, β}(z, w)` built from `(A₀, A₁, B₂, C₃)`.
* `PaperLib.Geometry.Complex.CRHypersurface.thomasJetPoly`: cubic-projective 2-jet polynomial
  `- ∑_{ε, α, β} ξ(p)_ε Π^ε_{α, β}(z, w) e_a(p)^α e_b(p)^β`.
* `PaperLib.Geometry.Complex.CRHypersurface.projRiemann`, `projSchouten`, `projWeyl`, `projCotton`:
  projective Riemann, Schouten, Weyl, and Cotton curvature tensors of `Π`.

## Main results

* `PaperLib.Geometry.Complex.CRHypersurface.exists_cubicProjective_of_jetPartialP_four_zero`:
  integration of `∂_p^4 (Φ 0 0) =ᶠ[𝓝 (0, (0, p₀))] 0` (`n = 1`) into cubic-projective form.
* `PaperLib.Geometry.Complex.CRHypersurface.exists_cubicProjective_of_hachtroudi_zero`:
  integration of Hachtroudi flatness `hachtroudiOperator (∂_p^2 Φ) =ᶠ[𝓝 (0, (0, p₀))] 0` (`2 ≤ n`)
  into cubic-projective form via trace-tensor differential contractions.
* `PaperLib.Geometry.Complex.CRHypersurface.thomasConnection_symm`,
  `PaperLib.Geometry.Complex.CRHypersurface.sum_thomasConnection_trace`,
  `PaperLib.Geometry.Complex.CRHypersurface.thomasJetPoly_thomasConnection`: symmetry,
  trace-freeness, and exact 2-jet reproduction of `thomasConnection`.
* `PaperLib.Geometry.Complex.CRHypersurface.projWeyl_bianchi_and_traces`,
  `PaperLib.Geometry.Complex.CRHypersurface.projWeyl_one_eq_zero`: first Bianchi identity,
  contraction trace vanishing, and identical vanishing of `projWeyl` for `n = 1`.

## References

* T. Y. Thomas, *On the projective and equi-projective geometries of paths*, Proc. Natl. Acad. Sci.
  USA 11 (1925), 199–203.
* M. Hachtroudi, *Les espaces d'éléments à connexion projective normale*, Hermann, Paris (1937).
* S. S. Chern and J. K. Moser, *Real hypersurfaces in complex manifolds*, Acta Math. 133 (1974),
  219–271.
-/

public section

open Complex Filter Function Matrix Metric Set Topology
open scoped ContDiff

namespace PaperLib.Geometry.Complex.CRHypersurface

open PaperLib.Geometry.CRHypersurface (IsBiSymmetricTensor hachtroudiDoubleTrace
  hachtroudiDoubleTrace_def hachtroudiOperator hachtroudiOperator_def
  hachtroudiSingleTrace hachtroudiSingleTrace_def kroneckerDelta kroneckerDelta_comm
  kroneckerDelta_def kroneckerDelta_of_ne kroneckerDelta_self projectiveTraceTensor
  projectiveTraceTensor_def sum_kroneckerDelta_mul sum_kroneckerDelta_right_mul)

private lemma single_apply_eq_kroneckerDelta {n : ℕ} (e m : Fin n) :
    (Pi.single e (1 : ℂ) : Fin n → ℂ) m = kroneckerDelta e m := by
  simp [Pi.single_apply, kroneckerDelta_def, eq_comm]

/-! ### Part 1: Fiberwise `p`-Integration on Open Balls and Cubic-Projective Polynomiality -/

section FiberIntegration

private lemma natCast_add_one_ne_zero (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private lemma natCast_add_two_ne_zero (n : ℕ) : (n : ℂ) + 2 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero (n + 1)

private lemma hasFDerivAt_coordP {n : ℕ} (e : Fin n) (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) :
    HasFDerivAt (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ q.2.2 e)
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) e).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).comp (ContinuousLinearMap.snd ℂ _ _)) y := by
  let L := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) e).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).comp
      (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (ℂ × (Fin n → ℂ))))
  exact (L.hasFDerivAt (x := y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma jetPartialP_comm {n : ℕ} {G : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ}
    {y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)} (hG : AnalyticAt ℂ G y) (c d : Fin n) :
    jetPartialP c (jetPartialP d G) y = jetPartialP d (jetPartialP c G) y := by
  let vc : (Fin n → ℂ) × ℂ × (Fin n → ℂ) := (0, (0, Pi.single c 1))
  let vd : (Fin n → ℂ) × ℂ × (Fin n → ℂ) := (0, (0, Pi.single d 1))
  let eval_c : (((Fin n → ℂ) × ℂ × (Fin n → ℂ)) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ vc
  let eval_d : (((Fin n → ℂ) × ℂ × (Fin n → ℂ)) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ vd
  have hd_d : HasFDerivAt (jetPartialP d G) (eval_d.comp (fderiv ℂ (fderiv ℂ G) y)) y := by
    refine (eval_d.hasFDerivAt.comp y hG.fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    exact jetPartialP_def d G q
  have hd_c : HasFDerivAt (jetPartialP c G) (eval_c.comp (fderiv ℂ (fderiv ℂ G) y)) y := by
    refine (eval_c.hasFDerivAt.comp y hG.fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    exact jetPartialP_def c G q
  rw [jetPartialP_def, hd_d.fderiv, jetPartialP_def, hd_c.fderiv]
  exact hG.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp) vc vd

private lemma mem_jetBall_iff {n : ℕ} {p₀ : Fin n → ℂ} {r : ℝ}
    {y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)} :
    y ∈ ball ((0 : Fin n → ℂ), ((0 : ℂ), p₀)) r ↔
      (y.1, y.2.1) ∈ ball (0 : (Fin n → ℂ) × ℂ) r ∧ y.2.2 ∈ ball p₀ r := by
  simp only [mem_ball, Prod.dist_eq, dist_zero_right, Prod.norm_def, max_lt_iff]
  tauto

private lemma eq_at_p0_of_jetPartialP_eq_zero {n : ℕ} {p₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    {G : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ}
    (hG : AnalyticOnNhd ℂ G (ball (0, (0, p₀)) r))
    (hzero : ∀ y ∈ ball (0, (0, p₀)) r, ∀ l : Fin n, jetPartialP l G y = 0) :
    AnalyticOnNhd ℂ (fun zw : (Fin n → ℂ) × ℂ ↦ G (zw.1, (zw.2, p₀))) (ball 0 r) ∧
      ∀ y ∈ ball (0, (0, p₀)) r, G y = G (y.1, (y.2.1, p₀)) := by
  have hslice_mem : ∀ zw ∈ ball (0 : (Fin n → ℂ) × ℂ) r,
      (zw.1, (zw.2, p₀)) ∈ ball (0, (0, p₀)) r := fun zw hzw ↦
    mem_jetBall_iff.mpr ⟨hzw, mem_ball_self hr⟩
  have hK_an : AnalyticOnNhd ℂ (fun zw : (Fin n → ℂ) × ℂ ↦ G (zw.1, (zw.2, p₀))) (ball 0 r) :=
    fun zw hzw ↦ (hG _ (hslice_mem zw hzw)).comp_of_eq
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
  refine ⟨hK_an, fun y hy ↦ ?_⟩
  obtain ⟨hzw, hp⟩ := mem_jetBall_iff.mp hy
  let g : (Fin n → ℂ) → ℂ := fun p ↦ G (y.1, (y.2.1, p))
  have hg_mem : ∀ p ∈ ball p₀ r, (y.1, (y.2.1, p)) ∈ ball (0, (0, p₀)) r := fun p hp' ↦
    mem_jetBall_iff.mpr ⟨hzw, hp'⟩
  have hg_fd : ∀ p ∈ ball p₀ r, HasFDerivAt g (0 : (Fin n → ℂ) →L[ℂ] ℂ) p := fun p hp' ↦ by
    have hd_emb : HasFDerivAt (fun q : Fin n → ℂ ↦ (y.1, (y.2.1, q)))
        ((0 : (Fin n → ℂ) →L[ℂ] Fin n → ℂ).prod
          ((0 : (Fin n → ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ (Fin n → ℂ)))) p :=
      (hasFDerivAt_const y.1 p).prodMk ((hasFDerivAt_const y.2.1 p).prodMk (hasFDerivAt_id p))
    have hd := (hG _ (hg_mem p hp')).differentiableAt.hasFDerivAt.comp p hd_emb
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv : v = ∑ l : Fin n, v l • Pi.single l 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    change fderiv ℂ G (y.1, (y.2.1, p)) (0, (0, v)) = 0
    have hv_tup : ((0 : Fin n → ℂ), ((0 : ℂ), v)) =
        ∑ l : Fin n, v l • ((0 : Fin n → ℂ), ((0 : ℂ), Pi.single l (1 : ℂ))) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.snd_sum, Prod.fst_sum]) ?_)
      ext m
      rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_apply]
      conv_lhs => rw [hv]
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_tup, map_sum]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [map_smul, ← jetPartialP_def, hzero _ (hg_mem p hp') l, smul_zero]
  let _ : NormedSpace ℝ (Fin n → ℂ) := NormedSpace.restrictScalars ℝ ℂ (Fin n → ℂ)
  have hbound : ∀ q ∈ ball p₀ r, ‖(0 : (Fin n → ℂ) →L[ℂ] ℂ)‖ ≤ (0 : ℝ) := fun _ _ ↦ by simp
  have hdist := (convex_ball p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun q hq ↦ (hg_fd q hq).hasFDerivWithinAt) hbound (mem_ball_self hr) hp
  simpa [sub_eq_zero] using hdist

/-- **Scalar `n = 1` integration of `∂_p^4 (Φ 0 0) =ᶠ 0` into cubic-projective form.** -/
theorem exists_cubicProjective_of_jetPartialP_four_zero {p₀ : Fin 1 → ℂ}
    {Φ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ}
    (hΦ_an : ∀ a b : Fin 1, AnalyticAt ℂ (Φ a b) (0, (0, p₀)))
    (h4 : jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (Φ 0 0)))) =ᶠ[𝓝 (0, (0, p₀))]
      0) :
    ∃ (A₀ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ → ℂ)
      (A₁ : Fin 1 → Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ → ℂ)
      (B₂ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ → ℂ)
      (C₃ : Fin 1 → (Fin 1 → ℂ) × ℂ → ℂ),
      (∀ a b, AnalyticAt ℂ (A₀ a b) 0) ∧
      (∀ a b e, AnalyticAt ℂ (A₁ a b e) 0) ∧
      (∀ b e, AnalyticAt ℂ (B₂ b e) 0) ∧
      (∀ e, AnalyticAt ℂ (C₃ e) 0) ∧
      (∀ a b zw, A₀ a b zw = A₀ b a zw) ∧
      (∀ a b e zw, A₁ a b e zw = A₁ b a e zw) ∧
      ∀ a b : Fin 1,
        (fun y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦
          A₀ a b (y.1, y.2.1) +
            (∑ e : Fin 1, A₁ a b e (y.1, y.2.1) * y.2.2 e) +
            (∑ e : Fin 1, (y.2.2 a * B₂ b e (y.1, y.2.1) + y.2.2 b * B₂ a e (y.1, y.2.1)) *
              y.2.2 e) +
            y.2.2 a * y.2.2 b * ∑ e : Fin 1, C₃ e (y.1, y.2.1) * y.2.2 e)
          =ᶠ[𝓝 (0, (0, p₀))] Φ a b := by
  set y₀ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) := (0, (0, p₀))
  obtain ⟨U, hU_nhds, hΦU⟩ := (hΦ_an 0 0).exists_mem_nhds_analyticOnNhd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_nhds h4)
  have hG0 : AnalyticOnNhd ℂ (Φ 0 0) (ball y₀ r) := fun y hy ↦ hΦU y (hball hy).1
  let G₁ := jetPartialP 0 (Φ 0 0)
  let G₂ := jetPartialP 0 G₁
  let G₃ := jetPartialP 0 G₂
  have hG1 : AnalyticOnNhd ℂ G₁ (ball y₀ r) := fun y hy ↦ analyticAt_jetPartialP 0 (hG0 y hy)
  have hG2 : AnalyticOnNhd ℂ G₂ (ball y₀ r) := fun y hy ↦ analyticAt_jetPartialP 0 (hG1 y hy)
  have hG3 : AnalyticOnNhd ℂ G₃ (ball y₀ r) := fun y hy ↦ analyticAt_jetPartialP 0 (hG2 y hy)
  have hG3_const := eq_at_p0_of_jetPartialP_eq_zero hr hG3 fun y hy l ↦ by
    rw [Fin.eq_zero l]; exact (hball hy).2
  let K₃ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ G₃ (zw.1, (zw.2, p₀))
  let πzw : ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) →L[ℂ] ((Fin 1 → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod
      ((ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))
  have hlift_an : ∀ {K : (Fin 1 → ℂ) × ℂ → ℂ}, AnalyticOnNhd ℂ K (ball 0 r) →
      AnalyticOnNhd ℂ (fun y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ K (y.1, y.2.1)) (ball y₀ r) :=
    fun hK y hy ↦ (hK _ (mem_jetBall_iff.mp hy).1).comp_of_eq (πzw.analyticAt y) rfl
  let c₃ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ K₃ zw / 6
  have hc₃_an : AnalyticOnNhd ℂ c₃ (ball 0 r) :=
    fun zw hzw ↦ (hG3_const.1 zw hzw).div analyticAt_const (by norm_num)
  let R₂ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦ G₂ y - 6 * c₃ (y.1, y.2.1) * y.2.2 0
  have hR2_an : AnalyticOnNhd ℂ R₂ (ball y₀ r) := fun y hy ↦
    (hG2 y hy).sub ((analyticAt_const.mul (hlift_an hc₃_an y hy)).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt
        y))
  have hR2_const := eq_at_p0_of_jetPartialP_eq_zero hr hR2_an fun y hy l ↦ by
    rw [Fin.eq_zero l]
    have hc_fd : HasFDerivAt (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ c₃ (q.1, q.2.1))
        ((fderiv ℂ c₃ (y.1, y.2.1)).comp πzw) y :=
      ((hc₃_an _ (mem_jetBall_iff.mp hy).1).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd := ((hG2 y hy).differentiableAt.hasFDerivAt.sub
      ((hc_fd.const_mul (6 : ℂ)).mul (hasFDerivAt_coordP (0 : Fin 1) y))).congr_of_eventuallyEq
      (show R₂ =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single 0 1)) = 0 := rfl
    have h1 := hG3_const.2 y hy
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hπ_dir, map_zero,
      Pi.single_eq_same, smul_eq_mul, ← jetPartialP_def]
    change G₃ y - _ = 0
    rw [h1]; dsimp [c₃, K₃]; ring
  let c₂ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ R₂ (zw.1, (zw.2, p₀)) / 2
  have hc₂_an : AnalyticOnNhd ℂ c₂ (ball 0 r) :=
    fun zw hzw ↦ (hR2_const.1 zw hzw).div analyticAt_const two_ne_zero
  let R₁ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
    fun y ↦ G₁ y - 2 * c₂ (y.1, y.2.1) * y.2.2 0 - 3 * c₃ (y.1, y.2.1) * (y.2.2 0) ^ 2
  have hp_an : ∀ y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ),
      AnalyticAt ℂ (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ q.2.2 0) y := fun y ↦
    (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt
      y)
  have hR1_an : AnalyticOnNhd ℂ R₁ (ball y₀ r) := fun y hy ↦
    ((hG1 y hy).sub ((analyticAt_const.mul (hlift_an hc₂_an y hy)).mul (hp_an y))).sub
      ((analyticAt_const.mul (hlift_an hc₃_an y hy)).mul ((hp_an y).pow 2))
  have hR1_const := eq_at_p0_of_jetPartialP_eq_zero hr hR1_an fun y hy l ↦ by
    rw [Fin.eq_zero l]
    have hc2_fd : HasFDerivAt (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ c₂ (q.1, q.2.1))
        ((fderiv ℂ c₂ (y.1, y.2.1)).comp πzw) y :=
      ((hc₂_an _ (mem_jetBall_iff.mp hy).1).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hc3_fd' : HasFDerivAt (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ c₃ (q.1, q.2.1))
        ((fderiv ℂ c₃ (y.1, y.2.1)).comp πzw) y :=
      ((hc₃_an _ (mem_jetBall_iff.mp hy).1).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hp := hasFDerivAt_coordP (0 : Fin 1) y
    have hd := (((hG1 y hy).differentiableAt.hasFDerivAt.sub
      ((hc2_fd.const_mul (2 : ℂ)).mul hp)).sub
      ((hc3_fd'.const_mul (3 : ℂ)).mul (hp.pow 2))).congr_of_eventuallyEq
      (show R₁ =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single 0 1)) = 0 := rfl
    have h2 := hR2_const.2 y hy
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hπ_dir, map_zero,
      Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ← jetPartialP_def]
    change G₂ y - _ - _ = 0
    have hG2_eq : G₂ y = 2 * c₂ (y.1, y.2.1) + 6 * c₃ (y.1, y.2.1) * y.2.2 0 := by
      dsimp [c₂]; dsimp [R₂] at h2; linear_combination h2
    rw [hG2_eq]; dsimp; ring
  let c₁ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ R₁ (zw.1, (zw.2, p₀))
  have hc₁_an : AnalyticOnNhd ℂ c₁ (ball 0 r) := hR1_const.1
  let R₀ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦
    Φ 0 0 y - c₁ (y.1, y.2.1) * y.2.2 0 - c₂ (y.1, y.2.1) * (y.2.2 0) ^ 2 -
      c₃ (y.1, y.2.1) * (y.2.2 0) ^ 3
  have hR0_an : AnalyticOnNhd ℂ R₀ (ball y₀ r) := fun y hy ↦
    (((hG0 y hy).sub ((hlift_an hc₁_an y hy).mul (hp_an y))).sub
      ((hlift_an hc₂_an y hy).mul ((hp_an y).pow 2))).sub
      ((hlift_an hc₃_an y hy).mul ((hp_an y).pow 3))
  have hR0_const := eq_at_p0_of_jetPartialP_eq_zero hr hR0_an fun y hy l ↦ by
    rw [Fin.eq_zero l]
    have hc1_fd : HasFDerivAt (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ c₁ (q.1, q.2.1))
        ((fderiv ℂ c₁ (y.1, y.2.1)).comp πzw) y :=
      ((hc₁_an _ (mem_jetBall_iff.mp hy).1).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hc2_fd : HasFDerivAt (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ c₂ (q.1, q.2.1))
        ((fderiv ℂ c₂ (y.1, y.2.1)).comp πzw) y :=
      ((hc₂_an _ (mem_jetBall_iff.mp hy).1).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hc3_fd : HasFDerivAt (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ c₃ (q.1, q.2.1))
        ((fderiv ℂ c₃ (y.1, y.2.1)).comp πzw) y :=
      ((hc₃_an _ (mem_jetBall_iff.mp hy).1).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hp := hasFDerivAt_coordP (0 : Fin 1) y
    have hd := ((((hG0 y hy).differentiableAt.hasFDerivAt.sub (hc1_fd.mul hp)).sub
      (hc2_fd.mul (hp.pow 2))).sub (hc3_fd.mul (hp.pow 3))).congr_of_eventuallyEq
      (show R₀ =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single 0 1)) = 0 := rfl
    have h1 := hR1_const.2 y hy
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hπ_dir, map_zero,
      Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ← jetPartialP_def]
    change G₁ y - _ - _ - _ = 0
    have hG1_eq : G₁ y = c₁ (y.1, y.2.1) + 2 * c₂ (y.1, y.2.1) * y.2.2 0 +
        3 * c₃ (y.1, y.2.1) * (y.2.2 0) ^ 2 := by
      dsimp [c₁]; dsimp [R₁] at h1; linear_combination h1
    rw [hG1_eq]; dsimp; ring
  let c₀ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ R₀ (zw.1, (zw.2, p₀))
  have hc₀_an : AnalyticOnNhd ℂ c₀ (ball 0 r) := hR0_const.1
  have h0_mem : (0 : (Fin 1 → ℂ) × ℂ) ∈ ball 0 r := mem_ball_self hr
  refine ⟨fun _ _ ↦ c₀, fun _ _ _ ↦ c₁, fun _ _ zw ↦ c₂ zw / 2, fun _ ↦ c₃,
    fun _ _ ↦ hc₀_an 0 h0_mem, fun _ _ _ ↦ hc₁_an 0 h0_mem,
    fun _ _ ↦ (hc₂_an 0 h0_mem).div analyticAt_const two_ne_zero,
    fun _ ↦ hc₃_an 0 h0_mem, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun a b ↦ ?_⟩
  rw [Fin.eq_zero a, Fin.eq_zero b]
  filter_upwards [Metric.ball_mem_nhds y₀ hr] with y hy
  have h0_eq := hR0_const.2 y hy
  simp only [Fin.sum_univ_one]
  dsimp [c₀, R₀] at h0_eq ⊢
  linear_combination -h0_eq

/-- **Higher-dimensional (`2 ≤ n`) integration of Hachtroudi flatness into cubic-projective
form.** -/
theorem exists_cubicProjective_of_hachtroudi_zero {n : ℕ} (hn : 2 ≤ n) {p₀ : Fin n → ℂ}
    {Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ}
    (hΦ_an : ∀ a b : Fin n, AnalyticAt ℂ (Φ a b) (0, (0, p₀)))
    (hΦ_symm : ∀ a b : Fin n, Φ a b =ᶠ[𝓝 (0, (0, p₀))] Φ b a)
    (hH : ∀ k₁ k₂ l₁ l₂ : Fin n,
      (fun y ↦ hachtroudiOperator
        (fun a b c d ↦ jetPartialP c (jetPartialP d (Φ a b)) y) k₁ k₂ l₁ l₂) =ᶠ[𝓝 (0, (0, p₀))]
        0) :
    ∃ (A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
      (A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
      (B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
      (C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ),
      (∀ a b, AnalyticAt ℂ (A₀ a b) 0) ∧
      (∀ a b e, AnalyticAt ℂ (A₁ a b e) 0) ∧
      (∀ b e, AnalyticAt ℂ (B₂ b e) 0) ∧
      (∀ e, AnalyticAt ℂ (C₃ e) 0) ∧
      (∀ a b zw, A₀ a b zw = A₀ b a zw) ∧
      (∀ a b e zw, A₁ a b e zw = A₁ b a e zw) ∧
      ∀ a b : Fin n,
        (fun y : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
          A₀ a b (y.1, y.2.1) +
            (∑ e : Fin n, A₁ a b e (y.1, y.2.1) * y.2.2 e) +
            (∑ e : Fin n, (y.2.2 a * B₂ b e (y.1, y.2.1) + y.2.2 b * B₂ a e (y.1, y.2.1)) *
              y.2.2 e) +
            y.2.2 a * y.2.2 b * ∑ e : Fin n, C₃ e (y.1, y.2.1) * y.2.2 e)
          =ᶠ[𝓝 (0, (0, p₀))] Φ a b := by
  set y₀ : (Fin n → ℂ) × ℂ × (Fin n → ℂ) := (0, (0, p₀))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℂ) + 1 ≠ 0 := natCast_add_one_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := natCast_add_two_ne_zero n
  have han_ev : ∀ᶠ y in 𝓝 y₀,
      (∀ a b, AnalyticAt ℂ (Φ a b) y) ∧
      (∀ a b, Φ a b y = Φ b a y) ∧
      ∀ k₁ k₂ l₁ l₂, hachtroudiOperator
        (fun a b c d ↦ jetPartialP c (jetPartialP d (Φ a b)) y) k₁ k₂ l₁ l₂ = 0 :=
    (Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all.mpr fun b ↦ (hΦ_an a b).eventually_analyticAt).and
      ((Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ hΦ_symm a b).and
        (Filter.eventually_all.mpr fun k₁ ↦ Filter.eventually_all.mpr fun k₂ ↦
          Filter.eventually_all.mpr fun l₁ ↦ Filter.eventually_all.mpr fun l₂ ↦ hH k₁ k₂ l₁ l₂))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp han_ev
  have hΦ_ball : ∀ a b, AnalyticOnNhd ℂ (Φ a b) (ball y₀ r) := fun a b y hy ↦ (hball hy).1 a b
  let T : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → Fin n → Fin n → Fin n → Fin n → ℂ :=
    fun y a b c d ↦ jetPartialP c (jetPartialP d (Φ a b)) y
  have hT_an : ∀ a b c d, AnalyticOnNhd ℂ (fun y ↦ T y a b c d) (ball y₀ r) :=
    fun a b c d y hy ↦ analyticAt_jetPartialP c (analyticAt_jetPartialP d (hΦ_ball a b y hy))
  have hT_bisymm : ∀ y ∈ ball y₀ r, IsBiSymmetricTensor (T y) := fun y hy ↦ by
    refine ⟨fun a b c d ↦ ?_, fun a b c d ↦ jetPartialP_comm (hΦ_ball a b y hy) c d⟩
    have hev : Φ a b =ᶠ[𝓝 y] Φ b a :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ (hball hq).2.1 a b
    exact (jetPartialP_eventuallyEq c (jetPartialP_eventuallyEq d hev)).self_of_nhds
  let A : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun b d y ↦
    (∑ m : Fin n, T y m b m d) / ((n : ℂ) + 2) -
      hachtroudiDoubleTrace (T y) * kroneckerDelta b d /
        (2 * ((n : ℂ) + 1) * ((n : ℂ) + 2))
  have hA_an : ∀ b d, AnalyticOnNhd ℂ (A b d) (ball y₀ r) := fun b d y hy ↦ by
    have hs1 := (Finset.analyticAt_fun_sum Finset.univ fun m _ ↦ hT_an m b m d y hy).div
      analyticAt_const hn2
    have hdtr : AnalyticAt ℂ (fun q ↦ hachtroudiDoubleTrace (T q)) y := by
      have hfn : (fun q ↦ hachtroudiDoubleTrace (T q)) =
          fun q ↦ ∑ l₃ : Fin n, ∑ l₄ : Fin n, T q l₃ l₄ l₃ l₄ :=
        funext fun _ ↦ hachtroudiDoubleTrace_def _
      rw [hfn]
      exact Finset.analyticAt_fun_sum Finset.univ fun l₃ _ ↦
        Finset.analyticAt_fun_sum Finset.univ fun l₄ _ ↦ hT_an l₃ l₄ l₃ l₄ y hy
    exact hs1.sub ((hdtr.mul analyticAt_const).div analyticAt_const
      (mul_ne_zero (mul_ne_zero two_ne_zero hn1) hn2))
  have hT_eq_proj : ∀ y ∈ ball y₀ r, ∀ a b c d : Fin n,
      T y a b c d = projectiveTraceTensor (fun i j ↦ A i j y) a b c d := by
    intro y hy a b c d
    have hbis := hT_bisymm y hy
    have hH0 : hachtroudiOperator (T y) a b c d = 0 := (hball hy).2.2 a b c d
    have h12 : (∑ l₃ : Fin n, T y l₃ b c l₃) = ∑ l₃ : Fin n, T y l₃ b l₃ c :=
      Finset.sum_congr rfl fun l₃ _ ↦ hbis.2 l₃ b c l₃
    have h21 : (∑ l₃ : Fin n, T y a l₃ l₃ d) = ∑ l₃ : Fin n, T y l₃ a l₃ d :=
      Finset.sum_congr rfl fun l₃ _ ↦ hbis.1 a l₃ l₃ d
    have h22 : (∑ l₃ : Fin n, T y a l₃ c l₃) = ∑ l₃ : Fin n, T y l₃ a l₃ c :=
      Finset.sum_congr rfl fun l₃ _ ↦ by rw [hbis.1 a l₃ c l₃, hbis.2 l₃ a c l₃]
    have hT_solve : T y a b c d =
        hachtroudiSingleTrace (T y) a b c d / ((n : ℂ) + 2) -
          (kroneckerDelta a c * kroneckerDelta b d +
              kroneckerDelta b c * kroneckerDelta a d) *
            hachtroudiDoubleTrace (T y) / (((n : ℂ) + 1) * ((n : ℂ) + 2)) := by
      rw [hachtroudiOperator_def] at hH0
      linear_combination hH0
    rw [hT_solve, hachtroudiSingleTrace_def, projectiveTraceTensor_def]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h12, h21, h22]
    dsimp only [A]
    field_simp [hn1, hn2]
    ring
  have hE_rel : ∀ y ∈ ball y₀ r, ∀ a b c d e : Fin n,
      kroneckerDelta a c * jetPartialP e (A b d) y +
        kroneckerDelta a d * jetPartialP e (A b c) y +
        kroneckerDelta b c * jetPartialP e (A a d) y +
        kroneckerDelta b d * jetPartialP e (A a c) y =
      kroneckerDelta a e * jetPartialP c (A b d) y +
        kroneckerDelta a d * jetPartialP c (A b e) y +
        kroneckerDelta b e * jetPartialP c (A a d) y +
        kroneckerDelta b d * jetPartialP c (A a e) y := by
    intro y hy a b c d e
    have hdp_proj : ∀ c' d' e' : Fin n,
        jetPartialP e' (fun q ↦ T q a b c' d') y =
          kroneckerDelta a c' * jetPartialP e' (A b d') y +
            kroneckerDelta a d' * jetPartialP e' (A b c') y +
            kroneckerDelta b c' * jetPartialP e' (A a d') y +
            kroneckerDelta b d' * jetPartialP e' (A a c') y := by
      intro c' d' e'
      have hev : (fun q ↦ T q a b c' d') =ᶠ[𝓝 y]
          fun q ↦ projectiveTraceTensor (fun i j ↦ A i j q) a b c' d' :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ hT_eq_proj q hq a b c' d'
      rw [(jetPartialP_eventuallyEq e' hev).self_of_nhds]
      have hd1 := ((hA_an b d' y hy).differentiableAt.hasFDerivAt.const_mul
        (kroneckerDelta a c')).add
        ((hA_an b c' y hy).differentiableAt.hasFDerivAt.const_mul (kroneckerDelta a d'))
      have hd2 := ((hA_an a d' y hy).differentiableAt.hasFDerivAt.const_mul
        (kroneckerDelta b c')).add
        ((hA_an a c' y hy).differentiableAt.hasFDerivAt.const_mul (kroneckerDelta b d'))
      have hd_all := (hd1.add hd2).congr_of_eventuallyEq
        (show (fun q ↦ projectiveTraceTensor (fun i j ↦ A i j q) a b c' d') =ᶠ[𝓝 y] _ from
          Eventually.of_forall fun q ↦ by
            dsimp; rw [projectiveTraceTensor_def]; ring)
      rw [jetPartialP_def, hd_all.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ← jetPartialP_def]; ring
    rw [← hdp_proj c d e, ← hdp_proj e d c]
    exact jetPartialP_comm (analyticAt_jetPartialP d (hΦ_ball a b y hy)) e c
  let tr₁ : Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ :=
    fun d y ↦ ∑ m : Fin n, jetPartialP m (A m d) y
  let tr₂ : Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ :=
    fun e y ↦ ∑ m : Fin n, jetPartialP e (A m m) y
  let P_vec : Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun d y ↦
    (((n : ℂ) + 2) * tr₁ d y - tr₂ d y) / ((n : ℂ) * ((n : ℂ) + 2))
  let Q_vec : Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun e y ↦
    (((n : ℂ) + 2) * tr₁ e y - ((n : ℂ) + 1) * tr₂ e y) / ((n : ℂ) * ((n : ℂ) + 2))
  have htr1_an : ∀ d, AnalyticOnNhd ℂ (tr₁ d) (ball y₀ r) := fun d y hy ↦
    Finset.analyticAt_fun_sum Finset.univ fun m _ ↦ analyticAt_jetPartialP m (hA_an m d y hy)
  have htr2_an : ∀ e, AnalyticOnNhd ℂ (tr₂ e) (ball y₀ r) := fun e y hy ↦
    Finset.analyticAt_fun_sum Finset.univ fun m _ ↦ analyticAt_jetPartialP e (hA_an m m y hy)
  have hP_an : ∀ d, AnalyticOnNhd ℂ (P_vec d) (ball y₀ r) := fun d y hy ↦
    ((analyticAt_const.mul (htr1_an d y hy)).sub (htr2_an d y hy)).div analyticAt_const
      (mul_ne_zero hn0 hn2)
  have hdA_PQ : ∀ y ∈ ball y₀ r, ∀ b d e : Fin n,
      jetPartialP e (A b d) y =
        kroneckerDelta b e * P_vec d y + kroneckerDelta b d * Q_vec e y := by
    intro y hy b d e
    have hsys : ∀ d' e' : Fin n,
        ((n : ℂ) + 1) * jetPartialP e' (A b d') y - jetPartialP d' (A b e') y =
          kroneckerDelta b e' * tr₁ d' y +
            kroneckerDelta b d' * (tr₁ e' y - tr₂ e' y) := by
      intro d' e'
      have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ ↦ hE_rel y hy a b a d' e'
      simp only [Finset.sum_add_distrib, kroneckerDelta_self, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_kroneckerDelta_mul,
        ← Finset.mul_sum] at hsum
      have hs_be : (∑ x : Fin n, kroneckerDelta b x * jetPartialP e' (A x d') y) =
          jetPartialP e' (A b d') y := sum_kroneckerDelta_right_mul b _
      rw [hs_be] at hsum
      dsimp [tr₁, tr₂]
      linear_combination hsum
    have h1 := hsys d e
    have h2 := hsys e d
    have hnn2 : (n : ℂ) * ((n : ℂ) + 2) ≠ 0 := mul_ne_zero hn0 hn2
    dsimp [P_vec, Q_vec]
    field_simp [hnn2]
    linear_combination ((n : ℂ) + 1) * h1 + h2
  have hex_ne : ∀ e : Fin n, ∃ c : Fin n, c ≠ e := fun e ↦ by
    by_cases h0 : e.val = 0
    · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
      have hv : 1 = e.val := congr_arg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, fun heq ↦ h0 (congr_arg Fin.val heq).symm⟩
  have hQ_eq : ∀ y ∈ ball y₀ r, ∀ e : Fin n, Q_vec e y = P_vec e y / 2 := fun y hy e ↦ by
    obtain ⟨c, hce⟩ := hex_ne e
    have hcc := hE_rel y hy c c c c e
    rw [hdA_PQ y hy c c e, hdA_PQ y hy c e c, kroneckerDelta_self,
      kroneckerDelta_of_ne hce] at hcc
    linear_combination hcc / 4
  have hdA_P : ∀ y ∈ ball y₀ r, ∀ b d e : Fin n,
      jetPartialP e (A b d) y =
        kroneckerDelta b e * P_vec d y +
          kroneckerDelta b d * (P_vec e y / 2) := fun y hy b d e ↦ by
    rw [hdA_PQ y hy b d e, hQ_eq y hy e]
  have hdP_zero : ∀ y ∈ ball y₀ r, ∀ d f : Fin n, jetPartialP f (P_vec d) y = 0 := by
    intro y hy
    have hrel_P : ∀ b d e f : Fin n,
        kroneckerDelta b e * jetPartialP f (P_vec d) y +
          kroneckerDelta b d * (jetPartialP f (P_vec e) y / 2) =
        kroneckerDelta b f * jetPartialP e (P_vec d) y +
          kroneckerDelta b d * (jetPartialP e (P_vec f) y / 2) := by
      intro b d e f
      have hdp_dA : ∀ e' f' : Fin n,
          jetPartialP f' (jetPartialP e' (A b d)) y =
            kroneckerDelta b e' * jetPartialP f' (P_vec d) y +
              kroneckerDelta b d * (jetPartialP f' (P_vec e') y / 2) := by
        intro e' f'
        have hev : jetPartialP e' (A b d) =ᶠ[𝓝 y]
            fun q ↦ kroneckerDelta b e' * P_vec d q +
              kroneckerDelta b d * (P_vec e' q / 2) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ hdA_P q hq b d e'
        rw [(jetPartialP_eventuallyEq f' hev).self_of_nhds]
        have hd1 := (hP_an d y hy).differentiableAt.hasFDerivAt.const_mul
          (kroneckerDelta b e')
        have hd2 := ((hP_an e' y hy).differentiableAt.hasFDerivAt.mul_const (2 : ℂ)⁻¹).const_mul
          (kroneckerDelta b d)
        have hd_all := (hd1.add hd2).congr_of_eventuallyEq
          (show (fun q ↦ kroneckerDelta b e' * P_vec d q +
            kroneckerDelta b d * (P_vec e' q / 2)) =ᶠ[𝓝 y] _ from
            Eventually.of_forall fun q ↦ by dsimp; simp [div_eq_mul_inv])
        rw [jetPartialP_def, hd_all.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, ← jetPartialP_def]; ring
      rw [← hdp_dA e f, ← hdp_dA f e]
      exact jetPartialP_comm (hA_an b d y hy) f e
    intro d f
    by_cases hdf : d = f
    · subst hdf
      obtain ⟨e, hef⟩ := hex_ne d
      have h := hrel_P e d e d
      rw [kroneckerDelta_self, kroneckerDelta_of_ne hef] at h
      linear_combination h
    · have h1 := hrel_P d d d f
      have h2 := hrel_P f f f d
      rw [kroneckerDelta_self, kroneckerDelta_of_ne hdf] at h1
      rw [kroneckerDelta_self, kroneckerDelta_of_ne (Ne.symm hdf)] at h2
      linear_combination (3 * h1 + h2) / 4
  let C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun d zw ↦ P_vec d (zw.1, (zw.2, p₀))
  have hC₃_int : ∀ d, AnalyticOnNhd ℂ (C₃ d) (ball 0 r) ∧
      ∀ y ∈ ball y₀ r, P_vec d y = C₃ d (y.1, y.2.1) :=
    fun d ↦ eq_at_p0_of_jetPartialP_eq_zero hr (hP_an d) fun y hy f ↦ hdP_zero y hy d f
  let πzw : ((Fin n → ℂ) × ℂ × (Fin n → ℂ)) →L[ℂ] ((Fin n → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod
      ((ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))
  have hlift_an : ∀ {K : (Fin n → ℂ) × ℂ → ℂ}, AnalyticOnNhd ℂ K (ball 0 r) →
      AnalyticOnNhd ℂ (fun y : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ K (y.1, y.2.1)) (ball y₀ r) :=
    fun hK y hy ↦ (hK _ (mem_jetBall_iff.mp hy).1).comp_of_eq (πzw.analyticAt y) rfl
  have hcoordP_an : ∀ m : Fin n, ∀ y : (Fin n → ℂ) × ℂ × (Fin n → ℂ),
      AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ q.2.2 m) y := fun m y ↦
    (((ContinuousLinearMap.proj (R := ℂ) m).comp
      ((ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt
      y)
  let A_rem : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun b d y ↦
    A b d y - y.2.2 b * C₃ d (y.1, y.2.1) -
      kroneckerDelta b d * ((∑ m : Fin n, C₃ m (y.1, y.2.1) * y.2.2 m) / 2)
  have hArem_an : ∀ b d, AnalyticOnNhd ℂ (A_rem b d) (ball y₀ r) := fun b d y hy ↦
    ((hA_an b d y hy).sub ((hcoordP_an b y).mul (hlift_an (hC₃_int d).1 y hy))).sub
      (analyticAt_const.mul ((Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
        (hlift_an (hC₃_int m).1 y hy).mul (hcoordP_an m y)).div analyticAt_const two_ne_zero))
  have hArem_int : ∀ b d,
      AnalyticOnNhd ℂ (fun zw : (Fin n → ℂ) × ℂ ↦ A_rem b d (zw.1, (zw.2, p₀))) (ball 0 r) ∧
      ∀ y ∈ ball y₀ r, A_rem b d y = A_rem b d (y.1, (y.2.1, p₀)) := fun b d ↦
    eq_at_p0_of_jetPartialP_eq_zero hr (hArem_an b d) fun y hy e ↦ by
      have hzw := (mem_jetBall_iff.mp hy).1
      have hc_zw : ∀ m, HasFDerivAt (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ C₃ m (q.1, q.2.1))
          ((fderiv ℂ (C₃ m) (y.1, y.2.1)).comp πzw) y := fun m ↦
        (((hC₃_int m).1 _ hzw).differentiableAt.hasFDerivAt.comp y
          πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hd_sum := (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
        (hc_zw m).mul (hasFDerivAt_coordP m y)).congr_of_eventuallyEq
        (show (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
          ∑ m : Fin n, C₃ m (q.1, q.2.1) * q.2.2 m) =ᶠ[𝓝 y] _ from
          Eventually.of_forall fun _ ↦ by simp)
      have hd := (((hA_an b d y hy).differentiableAt.hasFDerivAt.sub
        ((hasFDerivAt_coordP b y).mul (hc_zw d))).sub
        ((hd_sum.mul_const (2 : ℂ)⁻¹).const_mul (kroneckerDelta b d)))
        |>.congr_of_eventuallyEq
        (show A_rem b d =ᶠ[𝓝 y] _ from
          Eventually.of_forall fun _ ↦ by simp [A_rem, div_eq_mul_inv])
      rw [jetPartialP_def, hd.fderiv]
      have hπ_dir : πzw (0, (0, Pi.single e 1)) = 0 := rfl
      have hdA := hdA_P y hy b d e
      rw [(hC₃_int d).2 y hy, (hC₃_int e).2 y hy] at hdA
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
        smul_apply, sum_apply, hπ_dir, map_zero, single_apply_eq_kroneckerDelta,
        smul_eq_mul, ← jetPartialP_def]
      rw [hdA]
      have hsC : (∑ m : Fin n,
          (C₃ m (y.1, y.2.1) * kroneckerDelta e m + y.2.2 m * 0)) =
          C₃ e (y.1, y.2.1) := by
        rw [show (∑ m : Fin n, (C₃ m (y.1, y.2.1) * kroneckerDelta e m + y.2.2 m * 0)) =
            ∑ m : Fin n, kroneckerDelta e m * C₃ m (y.1, y.2.1)
          from Finset.sum_congr rfl fun _ _ ↦ by ring]
        exact sum_kroneckerDelta_right_mul e _
      rw [hsC, kroneckerDelta_comm e b]
      ring
  let B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun b d zw ↦ A_rem b d (zw.1, (zw.2, p₀))
  have hA_formula : ∀ y ∈ ball y₀ r, ∀ b d : Fin n,
      A b d y = B₂ b d (y.1, y.2.1) + y.2.2 b * C₃ d (y.1, y.2.1) +
        kroneckerDelta b d * ((∑ m : Fin n, C₃ m (y.1, y.2.1) * y.2.2 m) / 2) := by
    intro y hy b d
    have h := (hArem_int b d).2 y hy
    dsimp [B₂]; dsimp [A_rem] at h; linear_combination h
  let P_hom : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun a b y ↦
    (∑ m : Fin n, (y.2.2 a * B₂ b m (y.1, y.2.1) + y.2.2 b * B₂ a m (y.1, y.2.1)) * y.2.2 m) +
      y.2.2 a * y.2.2 b * ∑ m : Fin n, C₃ m (y.1, y.2.1) * y.2.2 m
  let P_hom_d1 : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun a b d y ↦
    kroneckerDelta a d * (∑ m : Fin n, B₂ b m (y.1, y.2.1) * y.2.2 m) +
      kroneckerDelta b d * (∑ m : Fin n, B₂ a m (y.1, y.2.1) * y.2.2 m) +
      (y.2.2 a * B₂ b d (y.1, y.2.1) + y.2.2 b * B₂ a d (y.1, y.2.1)) +
      (kroneckerDelta a d * y.2.2 b + y.2.2 a * kroneckerDelta b d) *
        (∑ m : Fin n, C₃ m (y.1, y.2.1) * y.2.2 m) +
      y.2.2 a * y.2.2 b * C₃ d (y.1, y.2.1)
  have hPhom_an : ∀ a b, AnalyticOnNhd ℂ (P_hom a b) (ball y₀ r) := fun a b y hy ↦
    (Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
      (((hcoordP_an a y).mul (hlift_an (hArem_int b m).1 y hy)).add
        ((hcoordP_an b y).mul (hlift_an (hArem_int a m).1 y hy))).mul (hcoordP_an m y)).add
      (((hcoordP_an a y).mul (hcoordP_an b y)).mul
        (Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
          (hlift_an (hC₃_int m).1 y hy).mul (hcoordP_an m y)))
  have hPhom_d1 : ∀ y ∈ ball y₀ r, ∀ a b d : Fin n,
      jetPartialP d (P_hom a b) y = P_hom_d1 a b d y := by
    intro y hy a b d
    have hzw := (mem_jetBall_iff.mp hy).1
    have hc_B : ∀ i m, HasFDerivAt (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ B₂ i m (q.1, q.2.1))
        ((fderiv ℂ (B₂ i m) (y.1, y.2.1)).comp πzw) y := fun i m ↦
      (((hArem_int i m).1 _ hzw).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hc_C : ∀ m, HasFDerivAt (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ C₃ m (q.1, q.2.1))
        ((fderiv ℂ (C₃ m) (y.1, y.2.1)).comp πzw) y := fun m ↦
      (((hC₃_int m).1 _ hzw).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_t2 := (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
      (((hasFDerivAt_coordP a y).mul (hc_B b m)).add
        ((hasFDerivAt_coordP b y).mul (hc_B a m))).mul
        (hasFDerivAt_coordP m y)).congr_of_eventuallyEq
      (show (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        ∑ m : Fin n, (q.2.2 a * B₂ b m (q.1, q.2.1) + q.2.2 b * B₂ a m (q.1, q.2.1)) *
          q.2.2 m) =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ by simp)
    have hd_sumC0 := (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
      (hc_C m).mul (hasFDerivAt_coordP m y)).congr_of_eventuallyEq
      (show (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        ∑ m : Fin n, C₃ m (q.1, q.2.1) * q.2.2 m) =ᶠ[𝓝 y] _ from
        Eventually.of_forall fun _ ↦ by simp)
    have hd_t3 := ((hasFDerivAt_coordP a y).mul (hasFDerivAt_coordP b y)).mul hd_sumC0
    have hd_all := (hd_t2.add hd_t3).congr_of_eventuallyEq
      (show P_hom a b =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd_all.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single d 1)) = 0 := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_apply, sum_apply, Pi.add_apply, Pi.mul_apply,
      hπ_dir, map_zero, single_apply_eq_kroneckerDelta, smul_eq_mul]
    have hs2 : (∑ m : Fin n,
        ((y.2.2 a * B₂ b m (y.1, y.2.1) + y.2.2 b * B₂ a m (y.1, y.2.1)) *
            kroneckerDelta d m +
          y.2.2 m * ((y.2.2 a * 0 + B₂ b m (y.1, y.2.1) * kroneckerDelta d a) +
            (y.2.2 b * 0 + B₂ a m (y.1, y.2.1) * kroneckerDelta d b)))) =
        (y.2.2 a * B₂ b d (y.1, y.2.1) + y.2.2 b * B₂ a d (y.1, y.2.1)) +
          (kroneckerDelta d a * (∑ m : Fin n, B₂ b m (y.1, y.2.1) * y.2.2 m) +
            kroneckerDelta d b * (∑ m : Fin n, B₂ a m (y.1, y.2.1) * y.2.2 m)) := by
      rw [Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ (by ring : _ =
          kroneckerDelta d m *
              (y.2.2 a * B₂ b m (y.1, y.2.1) + y.2.2 b * B₂ a m (y.1, y.2.1)) +
            (kroneckerDelta d a * (B₂ b m (y.1, y.2.1) * y.2.2 m) +
              kroneckerDelta d b * (B₂ a m (y.1, y.2.1) * y.2.2 m))),
        Finset.sum_add_distrib, Finset.sum_add_distrib, sum_kroneckerDelta_right_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hs3 : (∑ m : Fin n,
        (C₃ m (y.1, y.2.1) * kroneckerDelta d m + y.2.2 m * 0)) =
        C₃ d (y.1, y.2.1) := by
      rw [Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ (by ring : _ =
          kroneckerDelta d m * C₃ m (y.1, y.2.1))]
      exact sum_kroneckerDelta_right_mul d _
    rw [hs2, hs3, kroneckerDelta_comm d a, kroneckerDelta_comm d b]
    dsimp [P_hom_d1]; ring
  have hPhom_d2 : ∀ y ∈ ball y₀ r, ∀ a b c d : Fin n,
      jetPartialP c (jetPartialP d (P_hom a b)) y = T y a b c d := by
    intro y hy a b c d
    have hev : jetPartialP d (P_hom a b) =ᶠ[𝓝 y] P_hom_d1 a b d :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ hPhom_d1 q hq a b d
    rw [(jetPartialP_eventuallyEq c hev).self_of_nhds, hT_eq_proj y hy a b c d]
    have hzw := (mem_jetBall_iff.mp hy).1
    have hc_B : ∀ i m, HasFDerivAt (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ B₂ i m (q.1, q.2.1))
        ((fderiv ℂ (B₂ i m) (y.1, y.2.1)).comp πzw) y := fun i m ↦
      (((hArem_int i m).1 _ hzw).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hc_C : ∀ m, HasFDerivAt (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ C₃ m (q.1, q.2.1))
        ((fderiv ℂ (C₃ m) (y.1, y.2.1)).comp πzw) y := fun m ↦
      (((hC₃_int m).1 _ hzw).differentiableAt.hasFDerivAt.comp y
        πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_sumB := fun i : Fin n ↦
      (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
        (hc_B i m).mul (hasFDerivAt_coordP m y)).congr_of_eventuallyEq
        (show (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
          ∑ m : Fin n, B₂ i m (q.1, q.2.1) * q.2.2 m) =ᶠ[𝓝 y] _ from
          Eventually.of_forall fun _ ↦ by simp)
    have hd_sumC := (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
      (hc_C m).mul (hasFDerivAt_coordP m y)).congr_of_eventuallyEq
      (show (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        ∑ m : Fin n, C₃ m (q.1, q.2.1) * q.2.2 m) =ᶠ[𝓝 y] _ from
        Eventually.of_forall fun _ ↦ by simp)
    have hd_linB := ((hasFDerivAt_coordP a y).mul (hc_B b d)).add
      ((hasFDerivAt_coordP b y).mul (hc_B a d))
    have hd_linC := (((hasFDerivAt_coordP b y).const_mul (kroneckerDelta a d)).add
      ((hasFDerivAt_coordP a y).const_mul (kroneckerDelta b d))).mul hd_sumC
    have hd_quadC := ((hasFDerivAt_coordP a y).mul (hasFDerivAt_coordP b y)).mul (hc_C d)
    have hd_all := ((((((hd_sumB b).const_mul (kroneckerDelta a d)).add
      ((hd_sumB a).const_mul (kroneckerDelta b d))).add hd_linB).add hd_linC).add
      hd_quadC).congr_of_eventuallyEq
      (show P_hom_d1 a b d =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ by dsimp [P_hom_d1]; ring)
    rw [jetPartialP_def, hd_all.fderiv]
    have hπ_dir : πzw (0, (0, Pi.single c 1)) = 0 := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_apply, sum_apply, hπ_dir, map_zero,
      single_apply_eq_kroneckerDelta, smul_eq_mul]
    have hsB : ∀ i, (∑ m : Fin n,
        (B₂ i m (y.1, y.2.1) * kroneckerDelta c m + y.2.2 m * 0)) =
        B₂ i c (y.1, y.2.1) := fun i ↦ by
      rw [Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ (by ring : _ =
          kroneckerDelta c m * B₂ i m (y.1, y.2.1))]
      exact sum_kroneckerDelta_right_mul c _
    have hsC : (∑ m : Fin n,
        (C₃ m (y.1, y.2.1) * kroneckerDelta c m + y.2.2 m * 0)) =
        C₃ c (y.1, y.2.1) := by
      rw [Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ (by ring : _ =
          kroneckerDelta c m * C₃ m (y.1, y.2.1))]
      exact sum_kroneckerDelta_right_mul c _
    rw [hsB b, hsB a, hsC, kroneckerDelta_comm c a, kroneckerDelta_comm c b,
      projectiveTraceTensor_def, hA_formula y hy b d, hA_formula y hy b c,
      hA_formula y hy a d, hA_formula y hy a c]
    dsimp; ring
  let R₁ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun a b y ↦ Φ a b y - P_hom a b y
  have hR1_an : ∀ a b, AnalyticOnNhd ℂ (R₁ a b) (ball y₀ r) :=
    fun a b y hy ↦ (hΦ_ball a b y hy).sub (hPhom_an a b y hy)
  have hR1_symm : ∀ y ∈ ball y₀ r, ∀ a b, R₁ a b y = R₁ b a y := fun y hy a b ↦ by
    dsimp [R₁, P_hom]
    rw [(hball hy).2.1 a b]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  have hdR1_int : ∀ a b e : Fin n,
      AnalyticOnNhd ℂ (fun zw : (Fin n → ℂ) × ℂ ↦ jetPartialP e (R₁ a b) (zw.1, (zw.2, p₀)))
        (ball 0 r) ∧
      ∀ y ∈ ball y₀ r, jetPartialP e (R₁ a b) y = jetPartialP e (R₁ a b) (y.1, (y.2.1, p₀)) := by
    intro a b e
    refine eq_at_p0_of_jetPartialP_eq_zero hr
      (fun y hy ↦ analyticAt_jetPartialP e (hR1_an a b y hy)) fun y hy c ↦ ?_
    have hev : jetPartialP e (R₁ a b) =ᶠ[𝓝 y]
        fun q ↦ jetPartialP e (Φ a b) q - jetPartialP e (P_hom a b) q :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ by
        have hd := ((hΦ_ball a b q hq).differentiableAt.hasFDerivAt.sub
          (hPhom_an a b q hq).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          (show R₁ a b =ᶠ[𝓝 q] _ from Eventually.of_forall fun _ ↦ rfl)
        dsimp
        rw [jetPartialP_def, hd.fderiv, sub_apply, ← jetPartialP_def, ← jetPartialP_def]
    rw [(jetPartialP_eventuallyEq c hev).self_of_nhds]
    have hd := ((analyticAt_jetPartialP e (hΦ_ball a b y hy)).differentiableAt.hasFDerivAt.sub
      (analyticAt_jetPartialP e (hPhom_an a b y hy)).differentiableAt.hasFDerivAt)
      |>.congr_of_eventuallyEq
      (show (fun q ↦ jetPartialP e (Φ a b) q - jetPartialP e (P_hom a b) q) =ᶠ[𝓝 y] _ from
        Eventually.of_forall fun _ ↦ rfl)
    rw [jetPartialP_def, hd.fderiv, sub_apply, ← jetPartialP_def, ← jetPartialP_def,
      hPhom_d2 y hy a b c e]
    exact sub_self _
  let A₁_raw : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ :=
    fun a b e zw ↦ jetPartialP e (R₁ a b) (zw.1, (zw.2, p₀))
  let R₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ := fun a b y ↦
    R₁ a b y - ∑ m : Fin n, A₁_raw a b m (y.1, y.2.1) * y.2.2 m
  have hR0_an : ∀ a b, AnalyticOnNhd ℂ (R₀ a b) (ball y₀ r) := fun a b y hy ↦
    (hR1_an a b y hy).sub (Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
      (hlift_an (hdR1_int a b m).1 y hy).mul (hcoordP_an m y))
  have hR0_int : ∀ a b : Fin n,
      AnalyticOnNhd ℂ (fun zw : (Fin n → ℂ) × ℂ ↦ R₀ a b (zw.1, (zw.2, p₀))) (ball 0 r) ∧
      ∀ y ∈ ball y₀ r, R₀ a b y = R₀ a b (y.1, (y.2.1, p₀)) := fun a b ↦
    eq_at_p0_of_jetPartialP_eq_zero hr (hR0_an a b) fun y hy e ↦ by
      have hzw := (mem_jetBall_iff.mp hy).1
      have hc_A1 : ∀ m, HasFDerivAt
          (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ A₁_raw a b m (q.1, q.2.1))
          ((fderiv ℂ (A₁_raw a b m) (y.1, y.2.1)).comp πzw) y := fun m ↦
        (((hdR1_int a b m).1 _ hzw).differentiableAt.hasFDerivAt.comp y
          πzw.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hd_sum := (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
        (hc_A1 m).mul (hasFDerivAt_coordP m y)).congr_of_eventuallyEq
        (show (fun q : (Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
          ∑ m : Fin n, A₁_raw a b m (q.1, q.2.1) * q.2.2 m) =ᶠ[𝓝 y] _ from
          Eventually.of_forall fun _ ↦ by simp)
      have hd := ((hR1_an a b y hy).differentiableAt.hasFDerivAt.sub hd_sum).congr_of_eventuallyEq
        (show R₀ a b =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      rw [jetPartialP_def, hd.fderiv]
      have hπ_dir : πzw (0, (0, Pi.single e 1)) = 0 := rfl
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
        smul_apply, sum_apply, hπ_dir, map_zero, single_apply_eq_kroneckerDelta,
        smul_eq_mul, ← jetPartialP_def]
      rw [(hdR1_int a b e).2 y hy]
      have hs : (∑ m : Fin n,
          (A₁_raw a b m (y.1, y.2.1) * kroneckerDelta e m + y.2.2 m * 0)) =
          A₁_raw a b e (y.1, y.2.1) := by
        rw [Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ (by ring : _ =
            kroneckerDelta e m * A₁_raw a b m (y.1, y.2.1))]
        exact sum_kroneckerDelta_right_mul e _
      rw [hs]; dsimp [A₁_raw]; ring
  let A₀_raw : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ := fun a b zw ↦ R₀ a b (zw.1, (zw.2, p₀))
  let A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ :=
    fun a b zw ↦ (A₀_raw a b zw + A₀_raw b a zw) / 2
  let A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ :=
    fun a b e zw ↦ (A₁_raw a b e zw + A₁_raw b a e zw) / 2
  have h0_mem : (0 : (Fin n → ℂ) × ℂ) ∈ ball 0 r := mem_ball_self hr
  refine ⟨A₀, A₁, B₂, C₃,
    fun a b ↦ (((hR0_int a b).1 0 h0_mem).add ((hR0_int b a).1 0 h0_mem)).div
      analyticAt_const two_ne_zero,
    fun a b e ↦ (((hdR1_int a b e).1 0 h0_mem).add ((hdR1_int b a e).1 0 h0_mem)).div
      analyticAt_const two_ne_zero,
    fun b e ↦ (hArem_int b e).1 0 h0_mem,
    fun e ↦ (hC₃_int e).1 0 h0_mem,
    fun a b zw ↦ by dsimp [A₀]; ring,
    fun a b e zw ↦ by dsimp [A₁]; ring,
    fun a b ↦ ?_⟩
  filter_upwards [Metric.ball_mem_nhds y₀ hr] with y hy
  have hzw := (mem_jetBall_iff.mp hy).1
  have hslice : (y.1, (y.2.1, p₀)) ∈ ball y₀ r :=
    mem_jetBall_iff.mpr ⟨hzw, mem_ball_self hr⟩
  have hA1_symm_zw : ∀ m, A₁_raw a b m (y.1, y.2.1) = A₁_raw b a m (y.1, y.2.1) := fun m ↦ by
    have hev : R₁ a b =ᶠ[𝓝 (y.1, (y.2.1, p₀))] R₁ b a :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hslice) fun q hq ↦ hR1_symm q hq a b
    exact (jetPartialP_eventuallyEq m hev).self_of_nhds
  have hA1_eq : ∀ m, A₁ a b m (y.1, y.2.1) = A₁_raw a b m (y.1, y.2.1) := fun m ↦ by
    dsimp [A₁]; rw [hA1_symm_zw m]; ring
  have hA0_symm_zw : A₀_raw a b (y.1, y.2.1) = A₀_raw b a (y.1, y.2.1) := by
    dsimp [A₀_raw, R₀]
    rw [hR1_symm _ hslice a b]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [hA1_symm_zw m]
  have hA0_eq : A₀ a b (y.1, y.2.1) = A₀_raw a b (y.1, y.2.1) := by
    dsimp [A₀]; rw [hA0_symm_zw]; ring
  have h0_eq := (hR0_int a b).2 y hy
  rw [hA0_eq]
  simp_rw [hA1_eq]
  dsimp [A₀_raw, R₀, R₁, P_hom] at h0_eq ⊢
  linear_combination -h0_eq

end FiberIntegration

/-! ### Part 2: Base Partial Derivatives, Normal Thomas Connection, and Curvature Tensors -/

section ThomasCurvature

/-- Coordinate partial derivative `∂_{x_α} K` on base space `(Fin n → ℂ) × ℂ`, where
`Fin.castSucc j` differentiates along `z_j` and `Fin.last n` differentiates along `w`. -/
noncomputable def basePartial {n : ℕ} (α : Fin (n + 1)) (K : (Fin n → ℂ) × ℂ → ℂ)
    (zw : (Fin n → ℂ) × ℂ) : ℂ :=
  fderiv ℂ K zw (Fin.lastCases (0, 1) (fun j ↦ (Pi.single j 1, 0)) α)

/-- Explicit Fréchet-derivative formula for `basePartial`. -/
theorem basePartial_def {n : ℕ} (α : Fin (n + 1)) (K : (Fin n → ℂ) × ℂ → ℂ)
    (zw : (Fin n → ℂ) × ℂ) :
    basePartial α K zw = fderiv ℂ K zw (Fin.lastCases (0, 1) (fun j ↦ (Pi.single j 1, 0)) α) := by
  rfl

/-- Vanishing of `basePartial` on constant functions. -/
@[simp]
theorem basePartial_const {n : ℕ} (α : Fin (n + 1)) (c : ℂ) (zw : (Fin n → ℂ) × ℂ) :
    basePartial α (fun _ ↦ c) zw = 0 := by
  simp [basePartial]

/-- Analyticity of `basePartial α K` wherever `K` is complex-analytic. -/
@[fun_prop]
theorem analyticAt_basePartial {n : ℕ} (α : Fin (n + 1)) {K : (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ} (hK : AnalyticAt ℂ K zw) :
    AnalyticAt ℂ (basePartial α K) zw := by
  let eval_α : (((Fin n → ℂ) × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Fin.lastCases (0, 1) (fun j ↦ (Pi.single j 1, 0)) α)
  exact (eval_α.analyticAt _).comp hK.fderiv

/-- Local germ congruence of `basePartial`. -/
theorem basePartial_eventuallyEq {n : ℕ} (α : Fin (n + 1)) {K₁ K₂ : (Fin n → ℂ) × ℂ → ℂ}
    {zw₀ : (Fin n → ℂ) × ℂ} (h : K₁ =ᶠ[𝓝 zw₀] K₂) :
    basePartial α K₁ =ᶠ[𝓝 zw₀] basePartial α K₂ := by
  filter_upwards [h.fderiv (𝕜 := ℂ)] with zw hzw
  rw [basePartial_def, basePartial_def, hzw]

/-- Commutativity of mixed base partial derivatives `∂_α ∂_β K = ∂_β ∂_α K` at analytic points. -/
theorem basePartial_comm {n : ℕ} {K : (Fin n → ℂ) × ℂ → ℂ} {zw : (Fin n → ℂ) × ℂ}
    (hK : AnalyticAt ℂ K zw) (α β : Fin (n + 1)) :
    basePartial α (basePartial β K) zw = basePartial β (basePartial α K) zw := by
  let vα : (Fin n → ℂ) × ℂ := Fin.lastCases (0, 1) (fun j ↦ (Pi.single j 1, 0)) α
  let vβ : (Fin n → ℂ) × ℂ := Fin.lastCases (0, 1) (fun j ↦ (Pi.single j 1, 0)) β
  let eval_α : (((Fin n → ℂ) × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ vα
  let eval_β : (((Fin n → ℂ) × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ vβ
  have hd_β : HasFDerivAt (basePartial β K) (eval_β.comp (fderiv ℂ (fderiv ℂ K) zw)) zw := by
    refine (eval_β.hasFDerivAt.comp zw
      hK.fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    exact basePartial_def β K q
  have hd_α : HasFDerivAt (basePartial α K) (eval_α.comp (fderiv ℂ (fderiv ℂ K) zw)) zw := by
    refine (eval_α.hasFDerivAt.comp zw
      hK.fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    exact basePartial_def α K q
  rw [basePartial_def, hd_β.fderiv, basePartial_def, hd_α.fderiv]
  exact hK.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp) vα vβ

/-- Normal covector `ξ(p) : Fin (n + 1) → ℂ` with components `-p_d` (`Fin.castSucc d`) and `1`
(`Fin.last n`). -/
def projNormalCovec {n : ℕ} (p : Fin n → ℂ) (ε : Fin (n + 1)) : ℂ :=
  Fin.lastCases 1 (fun d ↦ -p d) ε

/-- Explicit formula for `projNormalCovec`. -/
theorem projNormalCovec_def {n : ℕ} (p : Fin n → ℂ) (ε : Fin (n + 1)) :
    projNormalCovec p ε = Fin.lastCases 1 (fun d ↦ -p d) ε := by rfl

/-- Evaluation of `projNormalCovec` at `Fin.last n`. -/
@[simp]
theorem projNormalCovec_last {n : ℕ} (p : Fin n → ℂ) :
    projNormalCovec p (Fin.last n) = 1 := Fin.lastCases_last

/-- Evaluation of `projNormalCovec` at `Fin.castSucc d`. -/
@[simp]
theorem projNormalCovec_castSucc {n : ℕ} (p : Fin n → ℂ) (d : Fin n) :
    projNormalCovec p (Fin.castSucc d) = -p d := Fin.lastCases_castSucc d

/-- Lifted tangent frame vector `e_a(p) : Fin (n + 1) → ℂ` with components `δ_{a, d}`
(`Fin.castSucc d`) and `p_a` (`Fin.last n`). -/
noncomputable def projTangentVec {n : ℕ} (p : Fin n → ℂ) (a : Fin n) (α : Fin (n + 1)) : ℂ :=
  Fin.lastCases (p a) (fun d ↦ kroneckerDelta a d) α

/-- Explicit formula for `projTangentVec`. -/
theorem projTangentVec_def {n : ℕ} (p : Fin n → ℂ) (a : Fin n) (α : Fin (n + 1)) :
    projTangentVec p a α = Fin.lastCases (p a) (fun d ↦ kroneckerDelta a d) α := by rfl

/-- Evaluation of `projTangentVec` at `Fin.last n`. -/
@[simp]
theorem projTangentVec_last {n : ℕ} (p : Fin n → ℂ) (a : Fin n) :
    projTangentVec p a (Fin.last n) = p a := Fin.lastCases_last

/-- Evaluation of `projTangentVec` at `Fin.castSucc d`. -/
@[simp]
theorem projTangentVec_castSucc {n : ℕ} (p : Fin n → ℂ) (a d : Fin n) :
    projTangentVec p a (Fin.castSucc d) = kroneckerDelta a d :=
  Fin.lastCases_castSucc d

/-- Annihilation `∑_ε ξ(p)_ε e_a(p)^ε = 0`. -/
@[simp]
theorem sum_projNormalCovec_mul_projTangentVec {n : ℕ} (p : Fin n → ℂ) (a : Fin n) :
    ∑ ε : Fin (n + 1), projNormalCovec p ε * projTangentVec p a ε = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [projNormalCovec_castSucc, projTangentVec_castSucc, projNormalCovec_last,
    projTangentVec_last, one_mul]
  have hs : (∑ i : Fin n, -p i * kroneckerDelta a i) = -p a := by
    have h1 : ∀ i, -p i * kroneckerDelta a i = kroneckerDelta a i * (-p i) :=
      fun _ ↦ by ring
    simp_rw [h1, sum_kroneckerDelta_right_mul]
  rw [hs]; ring

/-- Decomposition of any vector `V : Fin (n + 1) → ℂ` along `{e_m(p)}` and `δ_{·, last n}`. -/
theorem vec_eq_sum_projTangentVec_add_normal {n : ℕ} (p : Fin n → ℂ) (V : Fin (n + 1) → ℂ)
    (γ : Fin (n + 1)) :
    V γ = (∑ m : Fin n, V (Fin.castSucc m) * projTangentVec p m γ) +
      (∑ ε : Fin (n + 1), projNormalCovec p ε * V ε) * kroneckerDelta γ (Fin.last n) := by
  rw [Fin.sum_univ_castSucc (n := n)]
  simp only [projNormalCovec_castSucc, projNormalCovec_last, one_mul]
  refine Fin.lastCases ?_ (fun d ↦ ?_) γ
  · simp only [projTangentVec_last, kroneckerDelta_self, mul_one]
    have hneg : (∑ i : Fin n, -p i * V (Fin.castSucc i)) =
        -(∑ m : Fin n, V (Fin.castSucc m) * p m) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg]; ring
  · simp only [projTangentVec_castSucc, kroneckerDelta_of_ne (Fin.castSucc_ne_last d),
      mul_zero, add_zero]
    have hs : (∑ m : Fin n, V (Fin.castSucc m) * kroneckerDelta m d) =
        V (Fin.castSucc d) := by
      simp_rw [mul_comm (V _) (kroneckerDelta _ d), sum_kroneckerDelta_mul]
    exact hs.symm

/-- Normal trace-free symmetric **Thomas projective connection** `Π^γ_{α, β}(z, w)` associated to
cubic-projective coefficient functions `(A₀, A₁, B₂, C₃)`. -/
noncomputable def thomasConnection {n : ℕ}
    (A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (γ α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) : ℂ :=
  Fin.lastCases
    (Fin.lastCases
      (Fin.lastCases (-2 * (∑ r : Fin n, B₂ r r zw) / ((n : ℂ) + 2))
        (fun b ↦ -(∑ r : Fin n, A₁ b r r zw) / ((n : ℂ) + 2)) β)
      (fun a ↦ Fin.lastCases (-(∑ r : Fin n, A₁ a r r zw) / ((n : ℂ) + 2))
        (fun b ↦ -A₀ a b zw) β) α)
    (fun e ↦ Fin.lastCases
      (Fin.lastCases (C₃ e zw)
        (fun b ↦ B₂ b e zw - kroneckerDelta b e * (∑ r : Fin n, B₂ r r zw) / ((n : ℂ) + 2))
        β)
      (fun a ↦ Fin.lastCases
        (B₂ a e zw - kroneckerDelta a e * (∑ r : Fin n, B₂ r r zw) / ((n : ℂ) + 2))
        (fun b ↦ A₁ a b e zw -
          (kroneckerDelta b e * (∑ r : Fin n, A₁ a r r zw) +
            kroneckerDelta a e * (∑ r : Fin n, A₁ b r r zw)) / ((n : ℂ) + 2)) β) α) γ

/-- Analyticity of `thomasConnection` wherever `(A₀, A₁, B₂, C₃)` are complex-analytic. -/
theorem analyticAt_thomasConnection {n : ℕ}
    {A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ}
    {A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ}
    {B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ}
    {C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ} {zw : (Fin n → ℂ) × ℂ}
    (hA₀ : ∀ a b, AnalyticAt ℂ (A₀ a b) zw)
    (hA₁ : ∀ a b e, AnalyticAt ℂ (A₁ a b e) zw)
    (hB₂ : ∀ b e, AnalyticAt ℂ (B₂ b e) zw)
    (hC₃ : ∀ e, AnalyticAt ℂ (C₃ e) zw) (γ α β : Fin (n + 1)) :
    AnalyticAt ℂ (thomasConnection A₀ A₁ B₂ C₃ γ α β) zw := by
  have hn2 : (n : ℂ) + 2 ≠ 0 := natCast_add_two_ne_zero n
  have htrB : AnalyticAt ℂ (fun q ↦ ∑ r : Fin n, B₂ r r q) zw :=
    Finset.analyticAt_fun_sum Finset.univ fun r _ ↦ hB₂ r r
  have htrA : ∀ c : Fin n, AnalyticAt ℂ (fun q ↦ ∑ r : Fin n, A₁ c r r q) zw := fun c ↦
    Finset.analyticAt_fun_sum Finset.univ fun r _ ↦ hA₁ c r r
  change AnalyticAt ℂ (fun q ↦ thomasConnection A₀ A₁ B₂ C₃ γ α β q) zw
  refine Fin.lastCases ?_ (fun e ↦ ?_) γ <;>
    refine Fin.lastCases ?_ (fun a ↦ ?_) α <;>
    refine Fin.lastCases ?_ (fun b ↦ ?_) β <;>
    simp only [thomasConnection, Fin.lastCases_last, Fin.lastCases_castSucc]
  · exact (analyticAt_const.mul htrB).div analyticAt_const hn2
  · exact (htrA b).neg.div analyticAt_const hn2
  · exact (htrA a).neg.div analyticAt_const hn2
  · exact (hA₀ a b).neg
  · exact hC₃ e
  · exact (hB₂ b e).sub ((analyticAt_const.mul htrB).div analyticAt_const hn2)
  · exact (hB₂ a e).sub ((analyticAt_const.mul htrB).div analyticAt_const hn2)
  · exact (hA₁ a b e).sub (((analyticAt_const.mul (htrA a)).add
      (analyticAt_const.mul (htrA b))).div analyticAt_const hn2)

/-- Lower-index symmetry `Π^γ_{α, β} = Π^γ_{β, α}` of `thomasConnection`. -/
theorem thomasConnection_symm {n : ℕ}
    {A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ}
    {A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ}
    (B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (hA₀ : ∀ a b zw, A₀ a b zw = A₀ b a zw)
    (hA₁ : ∀ a b e zw, A₁ a b e zw = A₁ b a e zw)
    (γ α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    thomasConnection A₀ A₁ B₂ C₃ γ α β zw = thomasConnection A₀ A₁ B₂ C₃ γ β α zw := by
  refine Fin.lastCases ?_ (fun e ↦ ?_) γ <;>
    refine Fin.lastCases ?_ (fun a ↦ ?_) α <;>
    refine Fin.lastCases ?_ (fun b ↦ ?_) β <;>
    simp only [thomasConnection, Fin.lastCases_last, Fin.lastCases_castSucc]
  · rw [hA₀ a b zw]
  · rw [hA₁ a b e zw]; ring

/-- Trace-freeness `∑_γ Π^γ_{α, γ} = 0` of `thomasConnection`. -/
theorem sum_thomasConnection_trace {n : ℕ}
    (A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    ∑ γ : Fin (n + 1), thomasConnection A₀ A₁ B₂ C₃ γ α γ zw = 0 := by
  have hn2 : (n : ℂ) + 2 ≠ 0 := natCast_add_two_ne_zero n
  rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun a ↦ ?_) α
  · simp only [thomasConnection, Fin.lastCases_last, Fin.lastCases_castSucc,
      kroneckerDelta_self, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn2]; ring
  · simp only [thomasConnection, Fin.lastCases_last, Fin.lastCases_castSucc,
      kroneckerDelta_self, one_mul, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_kroneckerDelta_right_mul]
    field_simp [hn2]; ring

/-- Cubic-projective 2-jet polynomial `- ∑_{ε, α, β} ξ(p)_ε Π^ε_{α, β}(z, w) e_a(p)^α e_b(p)^β`
induced by a connection `Π`. -/
noncomputable def thomasJetPoly {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (a b : Fin n) (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) : ℂ :=
  -(∑ ε : Fin (n + 1), ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
    projNormalCovec y.2.2 ε * P_conn ε α β (y.1, y.2.1) *
      projTangentVec y.2.2 a α * projTangentVec y.2.2 b β)

/-- Explicit tensorial formula for `thomasJetPoly`. -/
theorem thomasJetPoly_def {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (a b : Fin n) (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) :
    thomasJetPoly P_conn a b y =
      -(∑ ε : Fin (n + 1), ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
        projNormalCovec y.2.2 ε * P_conn ε α β (y.1, y.2.1) *
          projTangentVec y.2.2 a α * projTangentVec y.2.2 b β) := by rfl

/-- `thomasJetPoly (thomasConnection A₀ A₁ B₂ C₃)` reproduces the exact cubic-projective jet
polynomial built from `(A₀, A₁, B₂, C₃)`. -/
theorem thomasJetPoly_thomasConnection {n : ℕ}
    (A₀ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (A₁ : Fin n → Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (B₂ : Fin n → Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (C₃ : Fin n → (Fin n → ℂ) × ℂ → ℂ)
    (a b : Fin n) (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) :
    thomasJetPoly (thomasConnection A₀ A₁ B₂ C₃) a b y =
      A₀ a b (y.1, y.2.1) +
        (∑ e : Fin n, A₁ a b e (y.1, y.2.1) * y.2.2 e) +
        (∑ e : Fin n, (y.2.2 a * B₂ b e (y.1, y.2.1) + y.2.2 b * B₂ a e (y.1, y.2.1)) * y.2.2 e) +
        y.2.2 a * y.2.2 b * ∑ e : Fin n, C₃ e (y.1, y.2.1) * y.2.2 e := by
  rw [thomasJetPoly_def]
  set zw := (y.1, y.2.1)
  set p := y.2.2
  set P_c := thomasConnection A₀ A₁ B₂ C₃
  have hinner : ∀ ε : Fin (n + 1),
      (∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
        projNormalCovec p ε * P_c ε α β zw * projTangentVec p a α * projTangentVec p b β) =
      projNormalCovec p ε * (P_c ε (Fin.castSucc a) (Fin.castSucc b) zw +
        P_c ε (Fin.castSucc a) (Fin.last n) zw * p b +
        P_c ε (Fin.last n) (Fin.castSucc b) zw * p a +
        P_c ε (Fin.last n) (Fin.last n) zw * p a * p b) := by
    intro ε
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc (n := n)]
    simp only [projTangentVec_castSucc, projTangentVec_last]
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, projNormalCovec p ε * P_c ε (Fin.castSucc i) (Fin.castSucc j) zw *
          kroneckerDelta a i * kroneckerDelta b j) =
        kroneckerDelta a i *
          (projNormalCovec p ε * P_c ε (Fin.castSucc i) (Fin.castSucc b) zw) := fun i ↦ by
      have hm : ∀ j, projNormalCovec p ε * P_c ε (Fin.castSucc i) (Fin.castSucc j) zw *
          kroneckerDelta a i * kroneckerDelta b j =
          kroneckerDelta b j * (kroneckerDelta a i *
            (projNormalCovec p ε * P_c ε (Fin.castSucc i) (Fin.castSucc j) zw)) := fun _ ↦ by ring
      simp_rw [hm, sum_kroneckerDelta_right_mul]
    simp_rw [h1, Finset.sum_add_distrib, sum_kroneckerDelta_right_mul]
    have h2 : (∑ i : Fin n, projNormalCovec p ε * P_c ε (Fin.castSucc i) (Fin.last n) zw *
        kroneckerDelta a i * p b) =
        projNormalCovec p ε * P_c ε (Fin.castSucc a) (Fin.last n) zw * p b := by
      have hm : ∀ i, projNormalCovec p ε * P_c ε (Fin.castSucc i) (Fin.last n) zw *
          kroneckerDelta a i * p b =
          kroneckerDelta a i *
            (projNormalCovec p ε * P_c ε (Fin.castSucc i) (Fin.last n) zw * p b) := fun _ ↦ by ring
      simp_rw [hm, sum_kroneckerDelta_right_mul]
    have h3 : (∑ j : Fin n, projNormalCovec p ε * P_c ε (Fin.last n) (Fin.castSucc j) zw *
        p a * kroneckerDelta b j) =
        projNormalCovec p ε * P_c ε (Fin.last n) (Fin.castSucc b) zw * p a := by
      have hm : ∀ j, projNormalCovec p ε * P_c ε (Fin.last n) (Fin.castSucc j) zw *
          p a * kroneckerDelta b j =
          kroneckerDelta b j *
            (projNormalCovec p ε * P_c ε (Fin.last n) (Fin.castSucc j) zw * p a) := fun _ ↦ by ring
      simp_rw [hm, sum_kroneckerDelta_right_mul]
    rw [h2, h3]; ring
  simp_rw [hinner]
  rw [Fin.sum_univ_castSucc]
  simp only [projNormalCovec_castSucc, projNormalCovec_last, one_mul, P_c, thomasConnection,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  set trB := ∑ r : Fin n, B₂ r r zw
  set trAa := ∑ r : Fin n, A₁ a r r zw
  set trAb := ∑ r : Fin n, A₁ b r r zw
  have hexp_sum : (∑ e : Fin n, -p e * (A₁ a b e zw -
        (kroneckerDelta b e * trAa + kroneckerDelta a e * trAb) / ((n : ℂ) + 2) +
      (B₂ a e zw - kroneckerDelta a e * trB / ((n : ℂ) + 2)) * p b +
      (B₂ b e zw - kroneckerDelta b e * trB / ((n : ℂ) + 2)) * p a +
      C₃ e zw * p a * p b)) =
      -(∑ e : Fin n, A₁ a b e zw * p e) + (p b * trAa + p a * trAb) / ((n : ℂ) + 2) -
        (∑ e : Fin n, (p a * B₂ b e zw + p b * B₂ a e zw) * p e) +
        2 * p a * p b * trB / ((n : ℂ) + 2) -
        p a * p b * ∑ e : Fin n, C₃ e zw * p e := by
    have hsplit : ∀ e : Fin n,
        -p e * (A₁ a b e zw -
            (kroneckerDelta b e * trAa + kroneckerDelta a e * trAb) /
              ((n : ℂ) + 2) +
          (B₂ a e zw - kroneckerDelta a e * trB / ((n : ℂ) + 2)) * p b +
          (B₂ b e zw - kroneckerDelta b e * trB / ((n : ℂ) + 2)) * p a +
          C₃ e zw * p a * p b) =
        -(A₁ a b e zw * p e) +
          kroneckerDelta b e * (p e * (trAa / ((n : ℂ) + 2))) +
          kroneckerDelta a e * (p e * (trAb / ((n : ℂ) + 2))) -
          (p a * B₂ b e zw + p b * B₂ a e zw) * p e +
          kroneckerDelta a e * (p e * (p b * trB / ((n : ℂ) + 2))) +
          kroneckerDelta b e * (p e * (p a * trB / ((n : ℂ) + 2))) -
          p a * p b * (C₃ e zw * p e) := fun _ ↦ by ring
    simp_rw [hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sum_kroneckerDelta_right_mul, ← Finset.mul_sum]
    ring
  rw [hexp_sum]
  ring

/-- Projective Riemann curvature tensor
`R^ε_{β, δ, α} = ∂_δ Π^ε_{α, β} - ∂_α Π^ε_{δ, β} + ∑_γ (Π^ε_{δ, γ} Π^γ_{α, β} -
Π^ε_{α, γ} Π^γ_{δ, β})`. -/
noncomputable def projRiemann {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (ε β δ α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) : ℂ :=
  basePartial δ (P_conn ε α β) zw - basePartial α (P_conn ε δ β) zw +
    ∑ γ : Fin (n + 1),
      (P_conn ε δ γ zw * P_conn γ α β zw - P_conn ε α γ zw * P_conn γ δ β zw)

/-- Explicit formula for `projRiemann`. -/
theorem projRiemann_def {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (ε β δ α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projRiemann P_conn ε β δ α zw =
      basePartial δ (P_conn ε α β) zw - basePartial α (P_conn ε δ β) zw +
        ∑ γ : Fin (n + 1),
          (P_conn ε δ γ zw * P_conn γ α β zw - P_conn ε α γ zw * P_conn γ δ β zw) := by rfl

/-- Projective Schouten tensor `Υ_{α, β} = -(1 / n) ∑_ε R^ε_{β, ε, α}`. -/
noncomputable def projSchouten {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) : ℂ :=
  -(∑ ε : Fin (n + 1), projRiemann P_conn ε β ε α zw) / (n : ℂ)

/-- Explicit formula for `projSchouten`. -/
theorem projSchouten_def {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projSchouten P_conn α β zw =
      -(∑ ε : Fin (n + 1), projRiemann P_conn ε β ε α zw) / (n : ℂ) := by rfl

/-- Projective Weyl curvature tensor
`W^ε_{β, δ, α} = R^ε_{β, δ, α} + δ_{δ, ε} Υ_{α, β} - δ_{α, ε} Υ_{δ, β}`. -/
noncomputable def projWeyl {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (ε β δ α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) : ℂ :=
  projRiemann P_conn ε β δ α zw + kroneckerDelta δ ε * projSchouten P_conn α β zw -
    kroneckerDelta α ε * projSchouten P_conn δ β zw

/-- Explicit formula for `projWeyl`. -/
theorem projWeyl_def {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (ε β δ α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projWeyl P_conn ε β δ α zw =
      projRiemann P_conn ε β δ α zw + kroneckerDelta δ ε * projSchouten P_conn α β zw -
        kroneckerDelta α ε * projSchouten P_conn δ β zw := by rfl

/-- Projective Cotton curvature tensor
`C_{δ, α, β} = ∂_δ Υ_{α, β} - ∂_α Υ_{δ, β} + ∑_γ (Π^γ_{α, β} Υ_{δ, γ} - Π^γ_{δ, β} Υ_{α, γ})`. -/
noncomputable def projCotton {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (δ α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) : ℂ :=
  basePartial δ (projSchouten P_conn α β) zw - basePartial α (projSchouten P_conn δ β) zw +
    ∑ γ : Fin (n + 1),
      (P_conn γ α β zw * projSchouten P_conn δ γ zw -
        P_conn γ δ β zw * projSchouten P_conn α γ zw)

/-- Explicit formula for `projCotton`. -/
theorem projCotton_def {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (δ α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projCotton P_conn δ α β zw =
      basePartial δ (projSchouten P_conn α β) zw - basePartial α (projSchouten P_conn δ β) zw +
        ∑ γ : Fin (n + 1),
          (P_conn γ α β zw * projSchouten P_conn δ γ zw -
            P_conn γ δ β zw * projSchouten P_conn α γ zw) := by rfl

/-- Analyticity of `projRiemann` wherever `P_conn` is complex-analytic. -/
theorem analyticAt_projRiemann {n : ℕ}
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ} (hP : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (ε β δ α : Fin (n + 1)) :
    AnalyticAt ℂ (projRiemann P_conn ε β δ α) zw :=
  ((analyticAt_basePartial δ (hP ε α β)).sub (analyticAt_basePartial α (hP ε δ β))).add
    (Finset.analyticAt_fun_sum Finset.univ fun γ _ ↦
      ((hP ε δ γ).mul (hP γ α β)).sub ((hP ε α γ).mul (hP γ δ β)))

/-- Analyticity of `projSchouten` (`1 ≤ n`) wherever `P_conn` is complex-analytic. -/
theorem analyticAt_projSchouten {n : ℕ} (hn : 1 ≤ n)
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ} (hP : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (α β : Fin (n + 1)) :
    AnalyticAt ℂ (projSchouten P_conn α β) zw :=
  (Finset.analyticAt_fun_sum Finset.univ fun ε _ ↦
    analyticAt_projRiemann hP ε β ε α).neg.div analyticAt_const (Nat.cast_ne_zero.mpr (by omega))

/-- Analyticity of `projWeyl` (`1 ≤ n`) wherever `P_conn` is complex-analytic. -/
theorem analyticAt_projWeyl {n : ℕ} (hn : 1 ≤ n)
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ} (hP : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (ε β δ α : Fin (n + 1)) :
    AnalyticAt ℂ (projWeyl P_conn ε β δ α) zw :=
  ((analyticAt_projRiemann hP ε β δ α).add
    (analyticAt_const.mul (analyticAt_projSchouten hn hP α β))).sub
    (analyticAt_const.mul (analyticAt_projSchouten hn hP δ β))

/-- Analyticity of `projCotton` (`1 ≤ n`) wherever `P_conn` is complex-analytic. -/
theorem analyticAt_projCotton {n : ℕ} (hn : 1 ≤ n)
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ} (hP : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (δ α β : Fin (n + 1)) :
    AnalyticAt ℂ (projCotton P_conn δ α β) zw :=
  ((analyticAt_basePartial δ (analyticAt_projSchouten hn hP α β)).sub
    (analyticAt_basePartial α (analyticAt_projSchouten hn hP δ β))).add
    (Finset.analyticAt_fun_sum Finset.univ fun γ _ ↦
      ((hP γ α β).mul (analyticAt_projSchouten hn hP δ γ)).sub
        ((hP γ δ β).mul (analyticAt_projSchouten hn hP α γ)))

/-- Skew-symmetry `W^ε_{β, δ, α} = -W^ε_{β, α, δ}` in the last two indices. -/
theorem projWeyl_skew {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (ε β δ α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projWeyl P_conn ε β δ α zw = -projWeyl P_conn ε β α δ zw := by
  dsimp [projWeyl, projRiemann]
  have hs : (∑ γ : Fin (n + 1),
      (P_conn ε δ γ zw * P_conn γ α β zw - P_conn ε α γ zw * P_conn γ δ β zw)) =
      -(∑ γ : Fin (n + 1),
        (P_conn ε α γ zw * P_conn γ δ β zw - P_conn ε δ γ zw * P_conn γ α β zw)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]; ring

/-- Vanishing `W^ε_{β, α, α} = 0` on repeated last two indices. -/
@[simp]
theorem projWeyl_self {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (ε β α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projWeyl P_conn ε β α α zw = 0 := by
  have h := projWeyl_skew P_conn ε β α α zw
  linear_combination h / 2

/-- Skew-symmetry `C_{δ, α, β} = -C_{α, δ, β}` of `projCotton` in its first two indices. -/
theorem projCotton_skew {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (δ α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projCotton P_conn δ α β zw = -projCotton P_conn α δ β zw := by
  dsimp [projCotton]
  have hs : (∑ γ : Fin (n + 1),
      (P_conn γ α β zw * projSchouten P_conn δ γ zw -
        P_conn γ δ β zw * projSchouten P_conn α γ zw)) =
      -(∑ γ : Fin (n + 1),
        (P_conn γ δ β zw * projSchouten P_conn α γ zw -
          P_conn γ α β zw * projSchouten P_conn δ γ zw)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]; ring

/-- Vanishing `C_{α, α, β} = 0` of `projCotton` on repeated first two indices. -/
@[simp]
theorem projCotton_self {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projCotton P_conn α α β zw = 0 := by
  have h := projCotton_skew P_conn α α β zw
  linear_combination h / 2

/-- First Bianchi identity `R^ε_{β, δ, α} + R^ε_{δ, α, β} + R^ε_{α, β, δ} = 0` for any symmetric
connection `P_conn`. -/
theorem projRiemann_bianchi_first {n : ℕ}
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    (hP_symm : ∀ γ α β, P_conn γ α β = P_conn γ β α)
    (ε β δ α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    projRiemann P_conn ε β δ α zw + projRiemann P_conn ε δ α β zw +
      projRiemann P_conn ε α β δ zw = 0 := by
  dsimp [projRiemann]
  rw [hP_symm ε α β, hP_symm ε δ α, hP_symm ε β δ]
  have hs : (∑ γ : Fin (n + 1),
      (P_conn ε δ γ zw * P_conn γ α β zw - P_conn ε α γ zw * P_conn γ δ β zw +
        (P_conn ε α γ zw * P_conn γ β δ zw - P_conn ε β γ zw * P_conn γ α δ zw) +
        (P_conn ε β γ zw * P_conn γ δ α zw - P_conn ε δ γ zw * P_conn γ β α zw))) = 0 :=
    Finset.sum_eq_zero fun γ _ ↦ by
      rw [hP_symm γ β α, hP_symm γ α δ, hP_symm γ δ β]; ring
  simp only [Finset.sum_add_distrib] at hs
  linear_combination hs

/-- Symmetry `Υ_{α, β} = Υ_{β, α}` of `projSchouten` for any locally analytic trace-free symmetric
connection `P_conn`. -/
theorem projSchouten_symm {n : ℕ}
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ}
    (hP_an : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (hP_symm : ∀ γ α β, P_conn γ α β = P_conn γ β α)
    (hP_tr : ∀ α, ∀ᶠ q in 𝓝 zw, ∑ γ : Fin (n + 1), P_conn γ α γ q = 0)
    (α β : Fin (n + 1)) :
    projSchouten P_conn α β zw = projSchouten P_conn β α zw := by
  have hd_tr : ∀ μ : Fin (n + 1), ∀ ν : Fin (n + 1),
      (∑ ε : Fin (n + 1), basePartial ν (P_conn ε μ ε) zw) = 0 := fun μ ν ↦ by
    have hd_sum : HasFDerivAt (fun q ↦ ∑ ε : Fin (n + 1), P_conn ε μ ε q)
        (∑ ε : Fin (n + 1), fderiv ℂ (P_conn ε μ ε) zw) zw := by
      refine (HasFDerivAt.sum fun ε (_ : ε ∈ Finset.univ) ↦
        (hP_an ε μ ε).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ ?_)
      simp
    have hzero_fd : fderiv ℂ (fun q ↦ ∑ ε : Fin (n + 1), P_conn ε μ ε q) zw = 0 := by
      have htr_eq : (fun q ↦ ∑ ε : Fin (n + 1), P_conn ε μ ε q) =ᶠ[𝓝 zw] fun _ ↦ 0 := hP_tr μ
      rw [htr_eq.fderiv_eq]; simp
    have heq := hd_sum.fderiv.symm.trans hzero_fd
    simpa [basePartial_def, sum_apply] using
      ContinuousLinearMap.ext_iff.mp heq
        (Fin.lastCases (0, 1) (fun j ↦ (Pi.single j 1, 0)) ν)
  have htr_first : (∑ ε : Fin (n + 1), projRiemann P_conn ε ε α β zw) = 0 := by
    dsimp [projRiemann]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hd_tr β α, hd_tr α β, sub_zero,
      zero_add]
    have hswap : (∑ ε : Fin (n + 1), ∑ γ : Fin (n + 1), P_conn ε α γ zw * P_conn γ β ε zw) =
        ∑ ε : Fin (n + 1), ∑ γ : Fin (n + 1), P_conn ε β γ zw * P_conn γ α ε zw := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun γ _ ↦ by
        rw [hP_symm γ α ε, hP_symm ε β γ, mul_comm]
    rw [hswap, sub_self]
  have hbianchi_sum : (∑ ε : Fin (n + 1),
      (projRiemann P_conn ε β ε α zw + projRiemann P_conn ε ε α β zw +
        projRiemann P_conn ε α β ε zw)) = 0 :=
    Finset.sum_eq_zero fun ε _ ↦ projRiemann_bianchi_first hP_symm ε β ε α zw
  have hskew_R : ∀ ε, projRiemann P_conn ε α β ε zw = -projRiemann P_conn ε α ε β zw := fun ε ↦ by
    dsimp [projRiemann]
    have hs : (∑ γ : Fin (n + 1),
        (P_conn ε β γ zw * P_conn γ ε α zw - P_conn ε ε γ zw * P_conn γ β α zw)) =
        -(∑ γ : Fin (n + 1),
          (P_conn ε ε γ zw * P_conn γ β α zw - P_conn ε β γ zw * P_conn γ ε α zw)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  simp only [Finset.sum_add_distrib, htr_first, add_zero, hskew_R,
    Finset.sum_neg_distrib] at hbianchi_sum
  have hR_eq : (∑ ε : Fin (n + 1), projRiemann P_conn ε β ε α zw) =
      ∑ ε : Fin (n + 1), projRiemann P_conn ε α ε β zw := by
    linear_combination hbianchi_sum
  dsimp [projSchouten]; rw [hR_eq]

/-- First Bianchi identity `W^ε_{β, δ, α} + W^ε_{δ, α, β} + W^ε_{α, β, δ} = 0` and contraction
traces `∑_ε W^ε_{β, ε, α} = 0`, `∑_ε W^ε_{ε, δ, α} = 0` (`1 ≤ n`). -/
theorem projWeyl_bianchi_and_traces {n : ℕ} (hn : 1 ≤ n)
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ}
    (hP_an : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (hP_symm : ∀ γ α β, P_conn γ α β = P_conn γ β α)
    (hP_tr : ∀ α, ∀ᶠ q in 𝓝 zw, ∑ γ : Fin (n + 1), P_conn γ α γ q = 0) :
    (∀ ε β δ α, projWeyl P_conn ε β δ α zw + projWeyl P_conn ε δ α β zw +
        projWeyl P_conn ε α β δ zw = 0) ∧
      (∀ β α, ∑ ε : Fin (n + 1), projWeyl P_conn ε β ε α zw = 0) ∧
      (∀ δ α, ∑ ε : Fin (n + 1), projWeyl P_conn ε ε δ α zw = 0) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΥ_symm : ∀ α β, projSchouten P_conn α β zw = projSchouten P_conn β α zw :=
    projSchouten_symm hP_an hP_symm hP_tr
  have hwb : ∀ ε β δ α, projWeyl P_conn ε β δ α zw + projWeyl P_conn ε δ α β zw +
      projWeyl P_conn ε α β δ zw = 0 := fun ε β δ α ↦ by
    dsimp [projWeyl]
    have hrb := projRiemann_bianchi_first hP_symm ε β δ α zw
    rw [hΥ_symm α β, hΥ_symm β δ, hΥ_symm δ α]
    linear_combination hrb
  have htr1 : ∀ β α, ∑ ε : Fin (n + 1), projWeyl P_conn ε β ε α zw = 0 := fun β α ↦ by
    dsimp [projWeyl]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, kroneckerDelta_self,
      one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_kroneckerDelta_right_mul, Nat.cast_add, Nat.cast_one]
    dsimp [projSchouten]
    field_simp [hn0]; ring
  have htr2 : ∀ δ α, ∑ ε : Fin (n + 1), projWeyl P_conn ε ε δ α zw = 0 := fun δ α ↦ by
    have hb_sum : (∑ ε : Fin (n + 1),
        (projWeyl P_conn ε α ε δ zw + projWeyl P_conn ε ε δ α zw +
          projWeyl P_conn ε δ α ε zw)) = 0 :=
      Finset.sum_eq_zero fun ε _ ↦ hwb ε α ε δ
    have hsk : ∀ ε, projWeyl P_conn ε δ α ε zw = -projWeyl P_conn ε δ ε α zw :=
      fun ε ↦ projWeyl_skew P_conn ε δ α ε zw
    simp only [Finset.sum_add_distrib, htr1 α δ, zero_add, hsk, Finset.sum_neg_distrib,
      htr1 δ α, neg_zero, add_zero] at hb_sum
    exact hb_sum
  exact ⟨hwb, htr1, htr2⟩

/-- Identical vanishing `projWeyl P_conn = 0` in dimension `n = 1` for any locally analytic
trace-free symmetric connection `P_conn`. -/
theorem projWeyl_one_eq_zero
    {P_conn : Fin 2 → Fin 2 → Fin 2 → (Fin 1 → ℂ) × ℂ → ℂ}
    {zw : (Fin 1 → ℂ) × ℂ}
    (hP_an : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (hP_symm : ∀ γ α β, P_conn γ α β = P_conn γ β α)
    (hP_tr : ∀ α, ∀ᶠ q in 𝓝 zw, ∑ γ : Fin 2, P_conn γ α γ q = 0)
    (ε β δ α : Fin 2) :
    projWeyl P_conn ε β δ α zw = 0 := by
  obtain ⟨_, htr1, _⟩ := projWeyl_bianchi_and_traces (le_refl 1) hP_an hP_symm hP_tr
  fin_cases δ <;> fin_cases α <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact projWeyl_self P_conn ε β 0 zw
  · fin_cases ε <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have ht := htr1 β 1
      rw [Fin.sum_univ_two, projWeyl_self] at ht; linear_combination ht
    · rw [projWeyl_skew]
      have ht := htr1 β 0
      rw [Fin.sum_univ_two, projWeyl_self] at ht; linear_combination -ht
  · fin_cases ε <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [projWeyl_skew]
      have ht := htr1 β 1
      rw [Fin.sum_univ_two, projWeyl_self] at ht; linear_combination -ht
    · have ht := htr1 β 0
      rw [Fin.sum_univ_two, projWeyl_self] at ht; linear_combination ht
  · exact projWeyl_self P_conn ε β 1 zw

end ThomasCurvature

end PaperLib.Geometry.Complex.CRHypersurface
