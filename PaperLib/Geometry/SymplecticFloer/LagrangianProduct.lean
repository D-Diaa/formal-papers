module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.SymplecticFloer.ClarkeDualAction

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Capacity of Lagrangian Products and Polar Symplectic Operator-Norm Bounds

This module proves the **Artstein-Avidan–Karasev–Ostrover Lagrangian Product Theorem** (`[AAKO14]`)
for Clarke's dual-action Ekeland–Hofer–Zehnder capacity $c_{\mathrm{EHZ}}$ on
$\mathbb{R}^n \times \mathbb{R}^n$, together with the universal polar symplectic operator-norm
lower bound and the Lagrangian-product polar norm base case, building on
`PaperLib.Geometry.SymplecticFloer.ClarkeDualAction` and `PaperLib.Geometry.Convex.Polar`:

- For every $n \ge 1$ and every origin-symmetric bounded convex set $K \subseteq \mathbb{R}^n$
  containing $0$ in its interior, both $K \times K^\circ$ and $K \times \mathrm{int}(K^\circ)$
  have exact capacity $c_{\mathrm{EHZ}}(K \times K^\circ) = c_{\mathrm{EHZ}}(K \times
  \mathrm{int}(K^\circ)) = 4$ (`ehzCapacity_prod_polar_eq_four`,
  `ehzCapacity_prod_interior_polar_eq_four`), proved via a smooth four-arc trajectory upper bound
  and a $1/4$ shorter-arc gauge-averaging lower bound on $\mathbb{R}/\mathbb{Z}$.
- Every origin-symmetric bounded convex domain $T \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with
  $0 \in \mathrm{int}(T)$ satisfies $c_{\mathrm{EHZ}}(T) \ge 2 / \|J_0\|_{T^\circ \to T}$
  (`ofReal_two_div_polarSymplecticOpNorm_le_ehzCapacity`).
- Every origin-symmetric bounded convex Lagrangian product $K \times K^\circ$ ($0 \in
  \mathrm{int}(K)$) satisfies $1 \le \|J_0\|_{(K \times K^\circ)^\circ \to (K \times K^\circ)}$
  (`one_le_polarSymplecticOpNorm_prod_polar`).

## Main declarations

* `TauCeti.ehzCapacity_prod_polar_eq_four`, `TauCeti.ehzCapacity_prod_interior_polar_eq_four`
* `TauCeti.ofReal_two_div_polarSymplecticOpNorm_le_ehzCapacity`
* `TauCeti.one_le_polarSymplecticOpNorm_prod_polar`
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace TauCeti

section LagrangianProductsAndPolarBound

private lemma integral_min_abs_le {L a : ℝ} (hL : 0 ≤ L) (ha0 : 0 ≤ a) (haL : a ≤ L) :
    ∫ u in (0 : ℝ)..L, min |a - u| (L - |a - u|) = L ^ 2 / 4 := by
  let f (v : ℝ) : ℝ := min v (L - v); let g (u : ℝ) : ℝ := f |a - u|
  have hf : Continuous f := continuous_id.min (continuous_const.fun_sub continuous_id)
  have hg : Continuous g := hf.comp (continuous_const.fun_sub continuous_id).abs
  have h1 : ∫ u in (0 : ℝ)..a, g u = ∫ v in (0 : ℝ)..a, f v := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ f (a - u)) fun u hu ↦ by
      rw [Set.uIcc_of_le ha0] at hu; dsimp only [g]; rw [abs_of_nonneg (sub_nonneg.mpr hu.2)],
      intervalIntegral.integral_comp_sub_left f a, sub_self, sub_zero]
  have h2 : ∫ u in a..L, g u = ∫ v in a..L, f v := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ f ((L + a) - u)) fun u hu ↦ by
      rw [Set.uIcc_of_le haL] at hu; dsimp only [g, f]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1), min_comm]; congr 1 <;> ring,
      intervalIntegral.integral_comp_sub_left f (L + a)]; ring_nf
  have hhalf : ∫ v in (0 : ℝ)..(L / 2), v = L ^ 2 / 8 := by
    have hd : ∀ v ∈ uIcc 0 (L / 2), HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) v v := fun v _ ↦ by
      convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable 0 (L / 2))]; ring
  have hf1 : ∫ v in (0 : ℝ)..(L / 2), f v = L ^ 2 / 8 := by
    rw [intervalIntegral.integral_congr (g := fun v ↦ v) fun v hv ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hv; exact min_eq_left (by linarith [hv.2])]; exact hhalf
  have hf2 : ∫ v in (L / 2)..L, f v = L ^ 2 / 8 := by
    rw [intervalIntegral.integral_congr (g := fun v ↦ f (L - v)) fun v _ ↦ by
      dsimp only [f]; rw [min_comm]; congr 1; ring,
      intervalIntegral.integral_comp_sub_left f L, sub_self, show L - L / 2 = L / 2 by ring, hf1]
  change ∫ u in (0 : ℝ)..L, g u = L ^ 2 / 4
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 a)
    (hg.intervalIntegrable a L), h1, h2,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
      (hf.intervalIntegrable a L),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (L / 2))
      (hf.intervalIntegrable (L / 2) L), hf1, hf2]; ring

private lemma exists_center_symplecticSupportFun_le_quarter_integral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {Z : Set (E × E)}
    (hZ0 : (0 : E × E) ∈ Z) (hZbdd : Bornology.IsBounded Z) (hZsymm : ∀ z ∈ Z, -z ∈ Z)
    {α : ℝ → E × E} (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α 1) :
    ∃ c : E × E, ∀ t : ℝ, symplecticSupportFun Z (α t - c) ≤
      (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..1, symplecticSupportFun Z (deriv α s) := by
  have hZne : Z.Nonempty := ⟨0, hZ0⟩; let N : E × E → ℝ := symplecticSupportFun Z
  have hN_cont : Continuous N := continuous_symplecticSupportFun hZne hZbdd
  have hN_nn (v : E × E) : 0 ≤ N v := by
    simpa [N] using symplecticInner_le_symplecticSupportFun hZbdd hZ0 v
  have hN_neg_le (v : E × E) : N (-v) ≤ N v :=
    (symplecticSupportFun_le_iff hZne hZbdd).mpr fun z hz ↦ by
      rw [symplecticInner_neg_right, ← symplecticInner_neg_left]
      exact symplecticInner_le_symplecticSupportFun hZbdd (hZsymm z hz) v
  have hN_neg (v : E × E) : N (-v) = N v :=
    le_antisymm (hN_neg_le v) (by simpa using hN_neg_le (-v))
  have hN_int (g : ℝ → E × E) (hg : Continuous g) :
      N (∫ s in (0 : ℝ)..1, g s) ≤ ∫ s in (0 : ℝ)..1, N (g s) :=
    (symplecticSupportFun_le_iff hZne hZbdd).mpr fun z hz ↦ by
      let ℓ : E × E →L[ℝ] ℝ := (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ E E) +
        (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ E E)
      have hℓ (v : E × E) : symplecticInner z v = ℓ v := by simp [ℓ]
      rw [hℓ, ← ℓ.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume) 0 1)]
      exact intervalIntegral.integral_mono_on zero_le_one ((ℓ.continuous.comp hg).intervalIntegrable
        0 1) ((hN_cont.comp hg).intervalIntegrable 0 1) fun s _ ↦ by
          rw [← hℓ]; exact symplecticInner_le_symplecticSupportFun hZbdd hz (g s)
  have hN_ftc {a b : ℝ} (hab : a ≤ b) : N (α b - α a) ≤ ∫ τ in a..b, N (deriv α τ) :=
    (symplecticSupportFun_le_iff hZne hZbdd).mpr fun z hz ↦ by
      let ℓ : E × E →L[ℝ] ℝ := (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ E E) +
        (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ E E)
      have hℓ (v : E × E) : symplecticInner z v = ℓ v := by simp [ℓ]
      have hd (τ : ℝ) : HasDerivAt (fun s ↦ ℓ (α s)) (ℓ (deriv α τ)) τ :=
        ℓ.hasFDerivAt.comp_hasDerivAt τ
          ((hα.contDiffAt (x := τ)).differentiableAt one_ne_zero).hasDerivAt
      rw [hℓ, map_sub ℓ (α b) (α a),
        ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
          ((ℓ.continuous.comp hα.continuous_deriv_one).intervalIntegrable a b)]
      exact intervalIntegral.integral_mono_on hab
        ((ℓ.continuous.comp hα.continuous_deriv_one).intervalIntegrable a b)
        ((hN_cont.comp hα.continuous_deriv_one).intervalIntegrable a b) fun τ _ ↦ by
          rw [← hℓ]; exact symplecticInner_le_symplecticSupportFun hZbdd hz (deriv α τ)
  let w (s : ℝ) : ℝ := N (deriv α s)
  have hw_cont : Continuous w := hN_cont.comp hα.continuous_deriv_one
  have hw_nn (s : ℝ) : 0 ≤ w s := hN_nn (deriv α s)
  let L : ℝ := ∫ s in (0 : ℝ)..1, w s
  have hL_nn : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ hw_nn s
  rcases hL_nn.eq_or_lt with hL0 | hL_pos
  · refine ⟨α 0, fun t ↦ ?_⟩
    obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ zero_lt_one t
    change N (α t - α 0) ≤ (1 / 4 : ℝ) * L; rw [hty, ← hL0, mul_zero]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 y) (hw_cont.intervalIntegrable (μ := volume) y 1)
    have hrem : 0 ≤ ∫ τ in y..1, w τ := intervalIntegral.integral_nonneg hy.2.le fun s _ ↦ hw_nn s
    exact (hN_ftc hy.1).trans (by dsimp only [L] at hL0; linarith)
  · let c : E × E := L⁻¹ • ∫ s in (0 : ℝ)..1, w s • α s
    refine ⟨c, fun t ↦ ?_⟩
    obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ zero_lt_one t; rw [hty]
    have hdiff : α y - c = L⁻¹ • ∫ s in (0 : ℝ)..1, w s • (α y - α s) := by
      have hi1 : IntervalIntegrable (fun s ↦ w s • α y) volume 0 1 :=
        (hw_cont.smul continuous_const).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun s ↦ w s • α s) volume 0 1 :=
        (hw_cont.smul hα.continuous).intervalIntegrable 0 1
      rw [show (fun s ↦ w s • (α y - α s)) = fun s ↦ w s • α y - w s • α s from
        funext fun s ↦ smul_sub (w s) (α y) (α s), intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_smul_const, smul_sub, smul_smul, inv_mul_cancel₀ hL_pos.ne',
        one_smul]
    have hstep1 : N (α y - c) ≤ L⁻¹ * ∫ s in (0 : ℝ)..1, w s * N (α y - α s) := by
      dsimp only [N]
      rw [hdiff, symplecticSupportFun_smul_right hZne hZbdd (inv_nonneg.mpr hL_pos.le)]
      refine mul_le_mul_of_nonneg_left ((hN_int _ (hw_cont.smul
        (continuous_const.sub hα.continuous))).trans_eq ?_) (inv_nonneg.mpr hL_pos.le)
      exact intervalIntegral.integral_congr fun s _ ↦
        symplecticSupportFun_smul_right hZne hZbdd (hw_nn s) (α y - α s)
    let σ (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, w τ
    have hσ0 : σ 0 = 0 := by simp [σ]
    have hσ1 : σ 1 = L := rfl
    have hσ_deriv (s : ℝ) : HasDerivAt σ (w s) s :=
      (hw_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
    have hσ_cont : Continuous σ := continuous_iff_continuousAt.mpr fun s ↦ (hσ_deriv s).continuousAt
    have hσ_sub (a b : ℝ) : σ b - σ a = ∫ τ in a..b, w τ := by
      dsimp only [σ]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hw_cont.intervalIntegrable 0 a)
        (hw_cont.intervalIntegrable a b), add_sub_cancel_left]
    have hσy0 : 0 ≤ σ y := intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ hw_nn _
    have hσyL : σ y ≤ L := by
      have : 0 ≤ L - σ y := by
        rw [← hσ1, hσ_sub]; exact intervalIntegral.integral_nonneg hy.2.le fun _ _ ↦ hw_nn _
      linarith
    have harc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
        N (α b - α a) ≤ min (σ b - σ a) (L - (σ b - σ a)) := by
      refine le_min ((hN_ftc hab).trans_eq (hσ_sub a b).symm) ?_
      have h10 : α 1 = α 0 := by simpa using hper 0
      rw [show α b - α a = -((α 1 - α b) + (α a - α 0)) by rw [h10]; abel, hN_neg]
      calc N ((α 1 - α b) + (α a - α 0))
          ≤ N (α 1 - α b) + N (α a - α 0) := symplecticSupportFun_add_le hZne hZbdd _ _
        _ ≤ (∫ τ in b..1, w τ) + (∫ τ in (0 : ℝ)..a, w τ) := add_le_add (hN_ftc hb) (hN_ftc ha)
        _ = L - (σ b - σ a) := by rw [← hσ_sub, ← hσ_sub, hσ1, hσ0]; ring
    have hpt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        N (α y - α s) ≤ min |σ y - σ s| (L - |σ y - σ s|) := by
      rcases le_total s y with hsy | hys
      · have hσ_le : 0 ≤ σ y - σ s := by
          rw [hσ_sub]; exact intervalIntegral.integral_nonneg hsy fun _ _ ↦ hw_nn _
        rw [abs_of_nonneg hσ_le]; exact harc hs.1 hsy hy.2.le
      · have hσ_le : 0 ≤ σ s - σ y := by
          rw [hσ_sub]; exact intervalIntegral.integral_nonneg hys fun _ _ ↦ hw_nn _
        rw [show α y - α s = -(α s - α y) by abel, hN_neg, abs_sub_comm, abs_of_nonneg hσ_le]
        exact harc hy.1 hys hs.2
    let tent (u : ℝ) : ℝ := min |σ y - u| (L - |σ y - u|)
    have htent_cont : Continuous tent := ((continuous_const.fun_sub continuous_id).abs).min
      (continuous_const.fun_sub (continuous_const.fun_sub continuous_id).abs)
    have hint_le : ∫ s in (0 : ℝ)..1, w s * N (α y - α s) ≤
        ∫ s in (0 : ℝ)..1, (tent ∘ σ) s * w s :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hw_cont.fun_mul (hN_cont.comp (continuous_const.sub hα.continuous))).intervalIntegrable
          0 1) (((htent_cont.comp hσ_cont).fun_mul hw_cont).intervalIntegrable 0 1)
        fun s hs ↦ by
          dsimp only [Function.comp_apply]; rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hpt s hs) (hw_nn s)
    have hcov : ∫ s in (0 : ℝ)..1, (tent ∘ σ) s * w s = L ^ 2 / 4 := by
      rw [intervalIntegral.integral_comp_mul_deriv (fun s _ ↦ hσ_deriv s) hw_cont.continuousOn
        htent_cont, hσ0, hσ1]; exact integral_min_abs_le hL_pos.le hσy0 hσyL
    calc N (α y - c) ≤ L⁻¹ * (L ^ 2 / 4) := hstep1.trans
          (mul_le_mul_of_nonneg_left (hint_le.trans_eq hcov) (inv_nonneg.mpr hL_pos.le))
      _ = (1 / 4 : ℝ) * L := by field_simp [hL_pos.ne']

private noncomputable def oddStep (u : ℝ) : ℝ := Real.smoothTransition (u + 1 / 2) - 1 / 2

private lemma oddStep_neg (u : ℝ) : oddStep (-u) = -oddStep u := by
  dsimp only [oddStep, Real.smoothTransition]; set x := u + 1 / 2
  rw [show -u + 1 / 2 = 1 - x by dsimp only [x]; ring, sub_sub_cancel]
  have hpos := (Real.smoothTransition.pos_denom x).ne'
  have hsum : expNegInvGlue (1 - x) / (expNegInvGlue (1 - x) + expNegInvGlue x) +
      expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x)) = 1 := by
    rw [show expNegInvGlue (1 - x) + expNegInvGlue x =
      expNegInvGlue x + expNegInvGlue (1 - x) from add_comm _ _, ← add_div,
      show expNegInvGlue (1 - x) + expNegInvGlue x =
        expNegInvGlue x + expNegInvGlue (1 - x) from add_comm _ _, div_self hpos]
  linarith

private lemma oddStep_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : oddStep u = 1 / 2 := by
  dsimp only [oddStep]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma deriv_oddStep_nonneg (u : ℝ) : 0 ≤ deriv oddStep u :=
  Monotone.deriv_nonneg fun x₁ x₂ hxy ↦ by
    dsimp only [oddStep]
    linarith [Real.smoothTransition.monotone (by linarith : x₁ + 1 / 2 ≤ x₂ + 1 / 2)]

private noncomputable def fourArcLoop {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ y₀ : E)
    (t : ℝ) : E × E :=
  (oddStep (2 * Real.sin (2 * Real.pi * t)) • x₀,
    (-oddStep (2 * Real.cos (2 * Real.pi * t))) • y₀)

private lemma integral_zero_one_of_periodic_quarter {F : ℝ → ℝ} (hF : Continuous F)
    (hper : Function.Periodic F (1 / 4)) :
    ∫ s in (0 : ℝ)..1, F s = 4 * ∫ s in (-1 / 8 : ℝ)..(1 / 8), F s := by
  have hp1 : Function.Periodic F 1 := by simpa [nsmul_eq_mul] using hper.nsmul 4
  have h1 := (hp1.intervalIntegral_add_eq 0 (-1 / 8)).symm
  have h4 := hper.intervalIntegral_add_zsmul_eq 4 (-1 / 8) (fun a b ↦ hF.intervalIntegrable a b)
  norm_num [zsmul_eq_mul] at h1 h4; linarith

private lemma isClarkeLoop_fourArcLoop_and_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set (E × E)} (hXne : X.Nonempty) (hXbdd : Bornology.IsBounded X)
    {x₀ y₀ : E} (hxy : ⟪x₀, y₀⟫_ℝ = 1)
    (hx_sup : ∀ z ∈ X, |⟪z.1, y₀⟫_ℝ| ≤ 1) (hy_sup : ∀ z ∈ X, |⟪z.2, x₀⟫_ℝ| ≤ 1) :
    IsClarkeLoop (fourArcLoop x₀ y₀) ∧ ∫ t in (0 : ℝ)..1,
      symplecticSupportFun X ((deriv (fourArcLoop x₀ y₀) t).2, -(deriv (fourArcLoop x₀ y₀) t).1) ≤
      4 := by
  have hΦ : ContDiff ℝ 1 oddStep :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  let a (t : ℝ) : ℝ := oddStep (2 * Real.sin (2 * Real.pi * t))
  let b (t : ℝ) : ℝ := -oddStep (2 * Real.cos (2 * Real.pi * t))
  have ha_c1 : ContDiff ℝ 1 a :=
    hΦ.comp (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hb_c1 : ContDiff ℝ 1 b :=
    (hΦ.comp (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).neg
  have hγ_c1 : ContDiff ℝ 1 (fourArcLoop x₀ y₀) :=
    (ha_c1.smul contDiff_const).prodMk (hb_c1.smul contDiff_const)
  have hγ_per : Function.Periodic (fourArcLoop x₀ y₀) 1 := fun t ↦ by
    dsimp only [fourArcLoop]; rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by
      ring, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hγ_deriv (t : ℝ) : deriv (fourArcLoop x₀ y₀) t = (deriv a t • x₀, deriv b t • y₀) := by
    have hd : HasDerivAt (fourArcLoop x₀ y₀) (deriv a t • x₀, deriv b t • y₀) t :=
      ((((ha_c1.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt).smul_const
        x₀).prodMk
        ((((hb_c1.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt).smul_const y₀)
    exact hd.deriv
  have ha_rot (t : ℝ) : a (t + 1 / 4) = -b t := by
    dsimp only [a, b]; rw [show 2 * Real.pi * (t + 1 / 4) = 2 * Real.pi * t + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, neg_neg]
  have hb_rot (t : ℝ) : b (t + 1 / 4) = a t := by
    dsimp only [a, b]; rw [show 2 * Real.pi * (t + 1 / 4) = 2 * Real.pi * t + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, mul_neg, oddStep_neg, neg_neg]
  have hda_rot (t : ℝ) : deriv a (t + 1 / 4) = -deriv b t := by
    have h1 := (((ha_c1.contDiffAt (x := t + 1 / 4)).differentiableAt
      one_ne_zero).hasDerivAt).comp_add_const t (1 / 4)
    rw [funext ha_rot] at h1
    exact h1.deriv.symm.trans (((hb_c1.contDiffAt (x := t)).differentiableAt
      one_ne_zero).hasDerivAt.neg).deriv
  have hdb_rot (t : ℝ) : deriv b (t + 1 / 4) = deriv a t := by
    have h1 := (((hb_c1.contDiffAt (x := t + 1 / 4)).differentiableAt
      one_ne_zero).hasDerivAt).comp_add_const t (1 / 4)
    rw [funext hb_rot] at h1; exact h1.deriv.symm
  have hb_flat (s : ℝ) (hs : s ∈ Icc (-1 / 8 : ℝ) (1 / 8)) : b s = -1 / 2 ∧ deriv b s = 0 := by
    have hev : b =ᶠ[𝓝 s] fun _ ↦ (-1 / 2 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by linarith [hs.1] : -1 / 6 < s)
        (by linarith [hs.2] : s < 1 / 6)] with u hu
      dsimp only [b]
      have habs : |2 * Real.pi * u| < Real.pi / 3 :=
        abs_lt.mpr ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
      have hcos : 1 / 2 < Real.cos (2 * Real.pi * u) := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
      rw [oddStep_of_ge (by linarith)]; ring
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
  have hda_nn (s : ℝ) (hs : s ∈ Icc (-1 / 8 : ℝ) (1 / 8)) : 0 ≤ deriv a s := by
    have hlin : HasDerivAt (fun u ↦ 2 * Real.sin (2 * Real.pi * u))
        (4 * Real.pi * Real.cos (2 * Real.pi * s)) s := by
      have h1 : HasDerivAt (fun u ↦ 2 * Real.pi * u) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      convert h1.sin.const_mul 2 using 1; ring
    have hd := (((hΦ.contDiffAt (x := 2 * Real.sin (2 * Real.pi * s))).differentiableAt
      one_ne_zero).hasDerivAt).comp s hlin
    change 0 ≤ deriv (oddStep ∘ fun u ↦ 2 * Real.sin (2 * Real.pi * u)) s; rw [hd.deriv]
    have hcos_nn := Real.cos_nonneg_of_mem_Icc (x := 2 * Real.pi * s)
      ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
    exact mul_nonneg (deriv_oddStep_nonneg _) (by positivity)
  have ha_pos8 : a (1 / 8) = 1 / 2 := by
    dsimp only [a]; rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have : 1 ≤ √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact oddStep_of_ge (by linarith)
  have ha_neg8 : a (-1 / 8) = -1 / 2 := by
    dsimp only [a]; rw [show 2 * Real.pi * (-1 / 8 : ℝ) = -(Real.pi / 4) by ring, Real.sin_neg,
      mul_neg, oddStep_neg, ← show a (1 / 8) = oddStep (2 * Real.sin (Real.pi / 4)) by
        dsimp only [a]; rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring], ha_pos8]; ring
  have hint_da : ∫ s in (-1 / 8 : ℝ)..(1 / 8), deriv a s = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((ha_c1.contDiffAt (x := s)).differentiableAt one_ne_zero).hasDerivAt)
      (ha_c1.continuous_deriv_one.intervalIntegrable (-1 / 8) (1 / 8)), ha_pos8, ha_neg8]; ring
  have hact : symplecticLoopAction (fourArcLoop x₀ y₀) = 1 := by
    rw [symplecticLoopAction_def]
    let ωf (s : ℝ) : ℝ := a s * deriv b s - b s * deriv a s
    have hω_eq : (fun s ↦ stdSymplecticForm (fourArcLoop x₀ y₀ s)
        (deriv (fourArcLoop x₀ y₀) s)) = ωf := funext fun s ↦ by
      rw [hγ_deriv s, stdSymplecticForm_apply]; dsimp only [fourArcLoop, ωf]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hxy, real_inner_comm x₀ y₀, hxy]; ring
    have hω_cont : Continuous ωf := (ha_c1.continuous.fun_mul hb_c1.continuous_deriv_one).fun_sub
      (hb_c1.continuous.fun_mul ha_c1.continuous_deriv_one)
    have hω_q : ∫ s in (-1 / 8 : ℝ)..(1 / 8), ωf s = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ (1 / 2 : ℝ) * deriv a s) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hs; obtain ⟨hb0, hdb0⟩ := hb_flat s hs
        dsimp only [ωf]; rw [hb0, hdb0]; ring, intervalIntegral.integral_const_mul, hint_da]; ring
    rw [hω_eq, integral_zero_one_of_periodic_quarter hω_cont (fun s ↦ by
      dsimp only [ωf]; rw [ha_rot, hb_rot, hda_rot, hdb_rot]; ring), hω_q]; ring
  refine ⟨⟨hγ_c1, hγ_per, hact⟩, ?_⟩
  let lf (s : ℝ) : ℝ := |deriv b s| + |deriv a s|
  have hlf_cont : Continuous lf :=
    hb_c1.continuous_deriv_one.abs.fun_add ha_c1.continuous_deriv_one.abs
  have hpt_sup (s : ℝ) : symplecticSupportFun X
      ((deriv (fourArcLoop x₀ y₀) s).2, -(deriv (fourArcLoop x₀ y₀) s).1) ≤ lf s := by
    rw [hγ_deriv s]; refine (symplecticSupportFun_le_iff hXne hXbdd).mpr fun z hz ↦ ?_
    dsimp only [lf]; rw [symplecticInner_apply]; dsimp only
    rw [inner_neg_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : deriv b s * ⟪z.1, y₀⟫_ℝ ≤ |deriv b s| := (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left (hx_sup z hz) (abs_nonneg _)).trans_eq (mul_one _)))
    have h2 : -(deriv a s * ⟪z.2, x₀⟫_ℝ) ≤ |deriv a s| := (le_abs_self _).trans
      ((by rw [abs_neg, abs_mul] : _ = |deriv a s| * |⟪z.2, x₀⟫_ℝ|).trans_le
        ((mul_le_mul_of_nonneg_left (hy_sup z hz) (abs_nonneg _)).trans_eq (mul_one _)))
    linarith
  have hlf_q : ∫ s in (-1 / 8 : ℝ)..(1 / 8), lf s = 1 := by
    rw [intervalIntegral.integral_congr (g := deriv a) fun s hs ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hs; dsimp only [lf]
      rw [(hb_flat s hs).2, abs_zero, zero_add, abs_of_nonneg (hda_nn s hs)], hint_da]
  exact (intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_symplecticSupportFun_rot hXne hXbdd hγ_c1) (hlf_cont.intervalIntegrable 0 1)
    fun s _ ↦ hpt_sup s).trans_eq (by rw [integral_zero_one_of_periodic_quarter hlf_cont
      (fun s ↦ by dsimp only [lf]; rw [hda_rot, hdb_rot, abs_neg, add_comm]), hlf_q, mul_one])

private lemma polar_prod_props_and_dual_pair {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K) (hKbdd : Bornology.IsBounded K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (hKsymm : ∀ x ∈ K, -x ∈ K) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (InnerProductSpace.oneSidedPolar K) ∧
      Bornology.IsBounded (InnerProductSpace.oneSidedPolar K) ∧
      ∃ x₀ y₀ : EuclideanSpace ℝ (Fin n), ⟪x₀, y₀⟫_ℝ = 1 ∧
        (∀ z ∈ K ×ˢ InnerProductSpace.oneSidedPolar K, |⟪z.1, y₀⟫_ℝ| ≤ 1) ∧
        (∀ z ∈ K ×ˢ InnerProductSpace.oneSidedPolar K, |⟪z.2, x₀⟫_ℝ| ≤ 1) := by
  let E := EuclideanSpace ℝ (Fin n); let Kpol := InnerProductSpace.oneSidedPolar K
  have h0K : (0 : E) ∈ K := interior_subset hK0
  let Kbar : ConvexBody E :=
    ⟨closure K, hKconv.closure, hKbdd.isCompact_closure, ⟨0, subset_closure h0K⟩⟩
  have hKbar0 : (0 : E) ∈ interior (Kbar : Set E) := interior_mono subset_closure hK0
  have hpol_cl : InnerProductSpace.oneSidedPolar (Kbar : Set E) = Kpol := by
    change InnerProductSpace.oneSidedPolar (closure K) = Kpol
    rw [← hKconv.convexHull_eq, ← insert_eq_of_mem h0K]
    exact InnerProductSpace.oneSidedPolar_closure_convexHull_insert_zero K
  have h0_int_pol : (0 : E) ∈ interior Kpol := by
    have h0P := Kbar.zero_mem_interior_polarBody hKbar0
    rwa [ConvexBody.coe_polarBody, hpol_cl] at h0P
  have hKpol_bdd : Bornology.IsBounded Kpol := by
    rw [← hpol_cl]; exact (Kbar.isCompact_oneSidedPolar hKbar0).isBounded
  have hKpol_symm : ∀ y ∈ Kpol, -y ∈ Kpol := fun y hy ↦
    InnerProductSpace.mem_oneSidedPolar.mpr fun x hx ↦ by
      rw [inner_neg_right, ← inner_neg_left]
      exact InnerProductSpace.mem_oneSidedPolar.mp hy (-x) (hKsymm x hx)
  let P := Kbar.polarBody hKbar0; let e : E := EuclideanSpace.single 0 1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (Kbar.zero_mem_interior_polarBody hKbar0))
  have hsup_pos : 0 < P.innerSupportFun e := by
    have hmem : (δ / 2) • e ∈ P := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_one, mul_one, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hle := P.inner_le_innerSupportFun e hmem
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, PiLp.norm_single, Real.norm_eq_abs,
      abs_one, one_pow, mul_one] at hle; exact (half_pos hδ).trans_le hle
  let x₀ : E := (P.innerSupportFun e)⁻¹ • e
  have hx₀_sup : P.innerSupportFun x₀ = 1 := by
    rw [P.innerSupportFun_smul_of_nonneg e (inv_nonneg.mpr hsup_pos.le),
      inv_mul_cancel₀ hsup_pos.ne']
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := P.isCompact.exists_isMaxOn P.nonempty
    ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const :
      Continuous fun y : E ↦ ⟪y, x₀⟫_ℝ)).continuousOn
  have hxy : ⟪x₀, y₀⟫_ℝ = 1 := by
    rw [real_inner_comm]; exact le_antisymm ((P.inner_le_innerSupportFun x₀ hy₀_mem).trans_eq
      hx₀_sup) (by rw [← hx₀_sup, P.innerSupportFun_le_iff]; exact fun y hy ↦
        isMaxOn_iff.mp hy₀_max y hy)
  have hy₀_Kpol : y₀ ∈ Kpol := by
    have hy' : y₀ ∈ (Kbar.polarBody hKbar0 : Set E) := hy₀_mem
    rwa [ConvexBody.coe_polarBody, hpol_cl] at hy'
  have hx_sup (z : E × E) (hz : z ∈ K ×ˢ Kpol) : |⟪z.1, y₀⟫_ℝ| ≤ 1 := abs_le.mpr
    ⟨by have h := InnerProductSpace.mem_oneSidedPolar.mp hy₀_Kpol (-z.1) (hKsymm z.1 hz.1)
        rw [inner_neg_left] at h; linarith,
      InnerProductSpace.mem_oneSidedPolar.mp hy₀_Kpol z.1 hz.1⟩
  have hy_sup (z : E × E) (hz : z ∈ K ×ˢ Kpol) : |⟪z.2, x₀⟫_ℝ| ≤ 1 := by
    have hx₀_mem (y : E) (hy : y ∈ Kpol) : ⟪y, x₀⟫_ℝ ≤ 1 := by
      have hy' : y ∈ (P : Set E) := by
        change y ∈ (Kbar.polarBody hKbar0 : Set E); rwa [ConvexBody.coe_polarBody, hpol_cl]
      exact (P.inner_le_innerSupportFun x₀ hy').trans_eq hx₀_sup
    exact abs_le.mpr
      ⟨by have h := hx₀_mem (-z.2) (hKpol_symm z.2 hz.2); rw [inner_neg_left] at h; linarith,
        hx₀_mem z.2 hz.2⟩
  exact ⟨h0_int_pol, hKpol_bdd, x₀, y₀, hxy, hx_sup, hy_sup⟩

/-- **Artstein-Avidan–Karasev–Ostrover Lagrangian Product Theorem** (Artstein-Avidan, Karasev, and
Ostrover, 2014): for every $n \ge 1$ and every origin-symmetric bounded convex set
$K \subseteq \mathbb{R}^n$ containing $0$ in its interior, $c_{\mathrm{EHZ}}(K \times K^\circ) = 4$.
-/
theorem ehzCapacity_prod_polar_eq_four {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K) (hKbdd : Bornology.IsBounded K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (hKsymm : ∀ x ∈ K, -x ∈ K) :
    ehzCapacity (K ×ˢ InnerProductSpace.oneSidedPolar K) = 4 := by
  let E := EuclideanSpace ℝ (Fin n); let Kpol := InnerProductSpace.oneSidedPolar K
  have h0K : (0 : E) ∈ K := interior_subset hK0
  obtain ⟨h0_int_pol, hKpol_bdd, x₀, y₀, hxy, hx_sup, hy_sup⟩ :=
    polar_prod_props_and_dual_pair hKconv hKbdd hK0 hKsymm
  have h0Kpol : (0 : E) ∈ Kpol := interior_subset h0_int_pol
  let X : Set (E × E) := K ×ˢ Kpol
  have hXne : X.Nonempty := ⟨(0, 0), h0K, h0Kpol⟩
  have hXbdd : Bornology.IsBounded X := hKbdd.prod hKpol_bdd
  rw [ehzCapacity_eq_iInf hXne hXbdd]
  refine le_antisymm ?_ (le_iInf₂ fun γ hγ ↦ ?_)
  · obtain ⟨hcl, hbd⟩ := isClarkeLoop_fourArcLoop_and_bound hXne hXbdd hxy hx_sup hy_sup
    have hnn := integral_symplecticSupportFun_deriv_nonneg hXne hXbdd hcl.contDiff hcl.periodic
    refine iInf₂_le_of_le (fourArcLoop x₀ y₀) hcl ?_
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]; refine ENNReal.ofReal_le_ofReal ?_
    have := sq_le_sq' (by linarith) hbd; linarith
  · let Z₁ : Set (E × E) := K ×ˢ {(0 : E)}; let Z₂ : Set (E × E) := {(0 : E)} ×ˢ Kpol
    have hZ₁0 : (0 : E × E) ∈ Z₁ := ⟨h0K, rfl⟩; have hZ₂0 : (0 : E × E) ∈ Z₂ := ⟨rfl, h0Kpol⟩
    have hZ₁ne : Z₁.Nonempty := ⟨0, hZ₁0⟩; have hZ₂ne : Z₂.Nonempty := ⟨0, hZ₂0⟩
    have hZ₁bdd : Bornology.IsBounded Z₁ := hKbdd.prod Bornology.isBounded_singleton
    have hZ₂bdd : Bornology.IsBounded Z₂ := Bornology.isBounded_singleton.prod hKpol_bdd
    have hZ₁symm : ∀ z ∈ Z₁, -z ∈ Z₁ := fun z ⟨hz1, hz2⟩ ↦
      ⟨hKsymm z.1 hz1, by rw [mem_singleton_iff] at hz2 ⊢; simp [hz2]⟩
    let α (t : ℝ) : E × E := ((γ t).2, 0)
    have hα_c1 : ContDiff ℝ 1 α := (contDiff_snd.comp hγ.contDiff).prodMk contDiff_const
    have hα_deriv (t : ℝ) : deriv α t = ((deriv γ t).2, 0) := by
      have hd : HasDerivAt α ((deriv γ t).2, 0) t :=
        (((hγ.contDiff.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt.snd).prodMk
          (hasDerivAt_const t (0 : E))
      exact hd.deriv
    obtain ⟨c, hc⟩ := exists_center_symplecticSupportFun_le_quarter_integral hZ₁0 hZ₁bdd hZ₁symm
      hα_c1 (fun t ↦ by dsimp only [α]; rw [hγ.periodic t])
    let p₀ : E := c.1
    let I₁ : ℝ := ∫ s in (0 : ℝ)..1, symplecticSupportFun Z₁ ((deriv γ s).2, 0)
    let I₂ : ℝ := ∫ s in (0 : ℝ)..1, symplecticSupportFun Z₂ (0, -(deriv γ s).1)
    have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ by
      simpa using symplecticInner_le_symplecticSupportFun hZ₁bdd hZ₁0 ((deriv γ s).2, 0)
    have hI₂_nn : 0 ≤ I₂ := intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ by
      simpa using symplecticInner_le_symplecticSupportFun hZ₂bdd hZ₂0 (0, -(deriv γ s).1)
    have hc' (t : ℝ) : symplecticSupportFun Z₁ ((γ t).2 - p₀, 0) ≤ (1 / 4 : ℝ) * I₁ := by
      have ht := hc t; simp_rw [hα_deriv] at ht; refine (le_of_eq ?_).trans ht
      rw [symplecticSupportFun_def, symplecticSupportFun_def]; congr 1; ext r; constructor
      · rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩; exact ⟨(x, 0), ⟨hx, rfl⟩, by simp [α, p₀]⟩
      · rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩; exact ⟨(x, 0), ⟨hx, rfl⟩, by simp [α, p₀]⟩
    have hact1 : ∫ t in (0 : ℝ)..1, ⟪(γ t).2 - p₀, -(deriv γ t).1⟫_ℝ = 1 := by
      let F (t : ℝ) : ℝ := (1 / 2 : ℝ) * ⟪(γ t).1, (γ t).2⟫_ℝ - ⟪p₀, (γ t).1⟫_ℝ
      let f' (t : ℝ) : ℝ := (1 / 2 : ℝ) * (⟪(γ t).1, (deriv γ t).2⟫_ℝ +
        ⟪(deriv γ t).1, (γ t).2⟫_ℝ) - ⟪p₀, (deriv γ t).1⟫_ℝ
      have hFd (t : ℝ) : HasDerivAt F (f' t) t := by
        have hdγ := ((hγ.contDiff.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt
        have hd1 : HasDerivAt (fun s ↦ (γ s).1) (deriv γ t).1 t := hdγ.fst
        have hd2 : HasDerivAt (fun s ↦ (γ s).2) (deriv γ t).2 t := hdγ.snd
        have hp : HasDerivAt (fun s ↦ ⟪p₀, (γ s).1⟫_ℝ) ⟪p₀, (deriv γ t).1⟫_ℝ t := by
          simpa using (hasDerivAt_const t p₀).inner ℝ hd1
        exact ((hd1.inner ℝ hd2).const_mul (1 / 2 : ℝ)).fun_sub hp
      have hf'_cont : Continuous f' :=
        (continuous_const.fun_mul (((continuous_fst.comp hγ.contDiff.continuous).inner
          (continuous_snd.comp hγ.contDiff.continuous_deriv_one)).fun_add
            ((continuous_fst.comp hγ.contDiff.continuous_deriv_one).inner
              (continuous_snd.comp hγ.contDiff.continuous)))).fun_sub
          (continuous_const.inner (continuous_fst.comp hγ.contDiff.continuous_deriv_one))
      have hf'0 : ∫ t in (0 : ℝ)..1, f' t = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hFd t)
          (hf'_cont.intervalIntegrable 0 1)]
        have h10 : γ 1 = γ 0 := by simpa using hγ.periodic 0
        simp [F, h10]
      have hpt : (fun t ↦ ⟪(γ t).2 - p₀, -(deriv γ t).1⟫_ℝ) =
          fun t ↦ (1 / 2 : ℝ) * stdSymplecticForm (γ t) (deriv γ t) - f' t := funext fun t ↦ by
        rw [stdSymplecticForm_apply]; dsimp only [f']
        rw [inner_neg_right, inner_sub_left, real_inner_comm (deriv γ t).1 (γ t).2]; ring
      rw [hpt, intervalIntegral.integral_sub ((continuous_const.fun_mul
        (continuous_stdSymplecticForm_deriv hγ.contDiff)).intervalIntegrable 0 1)
        (hf'_cont.intervalIntegrable 0 1), intervalIntegral.integral_const_mul, hf'0, sub_zero,
        ← symplecticLoopAction_def, hγ.action_eq_one]
    have hprod_ge : 1 ≤ (1 / 4 : ℝ) * I₁ * I₂ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ := ε / (I₂ + 1); have hδ : 0 < δ := div_pos hε (by linarith)
      set r₁ := (1 / 4 : ℝ) * I₁ + δ; have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith
      have hpt (t : ℝ) : ⟪(γ t).2 - p₀, -(deriv γ t).1⟫_ℝ ≤
          r₁ * symplecticSupportFun Z₂ (0, -(deriv γ t).1) := by
        have hmem : r₁⁻¹ • ((γ t).2 - p₀) ∈ Kpol :=
          InnerProductSpace.mem_oneSidedPolar.mpr fun x hx ↦ by
            rw [real_inner_smul_right]
            have hle0 : ⟪x, (γ t).2 - p₀⟫_ℝ ≤ symplecticSupportFun Z₁ ((γ t).2 - p₀, 0) := by
              simpa using symplecticInner_le_symplecticSupportFun hZ₁bdd
                (⟨hx, rfl⟩ : (x, 0) ∈ Z₁) ((γ t).2 - p₀, 0)
            have hle := hle0.trans (hc' t)
            exact (mul_le_mul_of_nonneg_left (by dsimp only [r₁]; linarith)
              (inv_nonneg.mpr hr₁.le)).trans_eq (inv_mul_cancel₀ hr₁.ne')
        have hle := symplecticInner_le_symplecticSupportFun hZ₂bdd
          (⟨rfl, hmem⟩ : (0, r₁⁻¹ • ((γ t).2 - p₀)) ∈ Z₂) (0, -(deriv γ t).1)
        simp only [symplecticInner_apply, inner_zero_left, zero_add, real_inner_smul_left] at hle
        rwa [inv_mul_le_iff₀ hr₁] at hle
      have hint := intervalIntegral.integral_mono_on zero_le_one
        ((((continuous_snd.comp hγ.contDiff.continuous).fun_sub continuous_const).inner
          (continuous_neg.comp (continuous_fst.comp
            hγ.contDiff.continuous_deriv_one))).intervalIntegrable (μ := volume) 0 1)
        ((continuous_const.fun_mul ((continuous_symplecticSupportFun hZ₂ne hZ₂bdd).comp
          (continuous_const.prodMk (continuous_neg.comp (continuous_fst.comp
            hγ.contDiff.continuous_deriv_one))))).intervalIntegrable (μ := volume) 0 1)
        fun t _ ↦ hpt t
      rw [hact1, intervalIntegral.integral_const_mul] at hint
      have hδI₂ : δ * I₂ ≤ ε := by
        dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      dsimp only [Function.comp_apply] at hint
      dsimp only [r₁] at hint; dsimp only [I₂] at hδI₂ ⊢; nlinarith
    have hsup_add (w : E × E) : symplecticSupportFun X w =
        symplecticSupportFun Z₁ (w.1, 0) + symplecticSupportFun Z₂ (0, w.2) := by
      refine le_antisymm ((symplecticSupportFun_le_iff hXne hXbdd).mpr fun z ⟨hz1, hz2⟩ ↦ ?_) ?_
      · have heq : symplecticInner z w =
            symplecticInner (z.1, 0) (w.1, 0) + symplecticInner (0, z.2) (0, w.2) := by simp
        exact heq.trans_le (add_le_add
          (symplecticInner_le_symplecticSupportFun hZ₁bdd (⟨hz1, rfl⟩ : (z.1, 0) ∈ Z₁) _)
          (symplecticInner_le_symplecticSupportFun hZ₂bdd (⟨rfl, hz2⟩ : (0, z.2) ∈ Z₂) _))
      · rw [← le_sub_iff_add_le]; refine (symplecticSupportFun_le_iff hZ₁ne hZ₁bdd).mpr
          fun z1 ⟨hz1, hz10⟩ ↦ ?_
        rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
        refine (symplecticSupportFun_le_iff hZ₂ne hZ₂bdd).mpr fun z2 ⟨hz20, hz2⟩ ↦ ?_
        rw [le_sub_iff_add_le]; rw [mem_singleton_iff] at hz10 hz20
        exact (by simp [hz10, hz20, add_comm] :
            symplecticInner z2 (0, w.2) + symplecticInner z1 (w.1, 0) =
              symplecticInner (z1.1, z2.2) w).trans_le
          (symplecticInner_le_symplecticSupportFun hXbdd (⟨hz1, hz2⟩ : (z1.1, z2.2) ∈ X) w)
    have hI_sum : ∫ s in (0 : ℝ)..1, symplecticSupportFun X ((deriv γ s).2, -(deriv γ s).1) =
        I₁ + I₂ := by
      simp_rw [hsup_add]; exact intervalIntegral.integral_add
        (((continuous_symplecticSupportFun hZ₁ne hZ₁bdd).comp
          ((continuous_snd.comp hγ.contDiff.continuous_deriv_one).prodMk
            continuous_const)).intervalIntegrable 0 1)
        (((continuous_symplecticSupportFun hZ₂ne hZ₂bdd).comp
          (continuous_const.prodMk (continuous_neg.comp (continuous_fst.comp
            hγ.contDiff.continuous_deriv_one)))).intervalIntegrable 0 1)
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, hI_sum]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (I₁ - I₂)])

/-- **Open-Interior Polar Variant** of the Artstein-Avidan–Karasev–Ostrover theorem: for every
$n \ge 1$ and every origin-symmetric bounded convex set $K \subseteq \mathbb{R}^n$ containing $0$
in its interior, $c_{\mathrm{EHZ}}(K \times \mathrm{int}(K^\circ)) = 4$. -/
theorem ehzCapacity_prod_interior_polar_eq_four {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K) (hKbdd : Bornology.IsBounded K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (hKsymm : ∀ x ∈ K, -x ∈ K) :
    ehzCapacity (K ×ˢ interior (InnerProductSpace.oneSidedPolar K)) = 4 := by
  let E := EuclideanSpace ℝ (Fin n); let Kpol := InnerProductSpace.oneSidedPolar K
  have h0K : (0 : E) ∈ K := interior_subset hK0
  obtain ⟨h0_int_pol, hKpol_bdd, _⟩ := polar_prod_props_and_dual_pair hKconv hKbdd hK0 hKsymm
  have hcl_prod : closure (K ×ˢ interior Kpol) = closure (K ×ˢ Kpol) := by
    rw [closure_prod_eq, closure_prod_eq,
      (InnerProductSpace.convex_oneSidedPolar K).closure_interior_eq_closure_of_nonempty_interior
        ⟨0, h0_int_pol⟩]
  have hne1 : (K ×ˢ interior Kpol).Nonempty := ⟨(0, 0), ⟨h0K, h0_int_pol⟩⟩
  have hne2 : (K ×ˢ Kpol).Nonempty := ⟨(0, 0), ⟨h0K, interior_subset h0_int_pol⟩⟩
  rw [← ehzCapacity_closure hne1 (hKbdd.prod (hKpol_bdd.subset interior_subset)), hcl_prod,
    ehzCapacity_closure hne2 (hKbdd.prod hKpol_bdd),
    ehzCapacity_prod_polar_eq_four hKconv hKbdd hK0 hKsymm]

/-- **Polar Symplectic Operator-Norm Lower Bound**: for every $n \ge 1$ and every origin-symmetric
bounded convex set $T \subseteq \mathbb{R}^n \times \mathbb{R}^n$ containing $0$ in its interior,
$c_{\mathrm{EHZ}}(T) \ge \frac{2}{\sup_{u, v \in T^\circ} \langle J_0 u, v \rangle}$. -/
theorem ofReal_two_div_polarSymplecticOpNorm_le_ehzCapacity {n : ℕ} [NeZero n]
    {T : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hTconv : Convex ℝ T) (hTbdd : Bornology.IsBounded T)
    (hT0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ interior T)
    (hTsymm : ∀ z ∈ T, -z ∈ T) :
    ENNReal.ofReal (2 / polarSymplecticOpNorm T) ≤ ehzCapacity T := by
  let E := EuclideanSpace ℝ (Fin n)
  have h0T : (0 : E × E) ∈ T := interior_subset hT0; have hTne : T.Nonempty := ⟨0, h0T⟩
  let eL : (E × E) ≃L[ℝ] WithLp 2 (E × E) := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  let KT : ConvexBody (WithLp 2 (E × E)) := ⟨eL '' closure T, hTconv.closure.linear_image
    eL.toLinearMap, hTbdd.isCompact_closure.image eL.continuous,
    ⟨0, 0, subset_closure h0T, map_zero eL⟩⟩
  have hsup_eq (w : E × E) : symplecticSupportFun T w = KT.innerSupportFun (WithLp.toLp 2 w) := by
    have himg : WithLp.ofLp '' (KT : Set (WithLp 2 (E × E))) = closure T := by
      change WithLp.ofLp '' (eL '' closure T) = closure T; ext ⟨x1, x2⟩; simp [eL]
    rw [← symplecticSupportFun_closure hTne hTbdd w, ← himg,
      symplecticSupportFun_eq_innerSupportFun KT w]
  have hmem_polar {w : E × E} {r : ℝ} (hr : symplecticSupportFun T w < r) :
      r⁻¹ • w ∈ symplecticPolar T := by
    have h0_le : 0 ≤ symplecticSupportFun T w := by
      simpa using symplecticInner_le_symplecticSupportFun hTbdd h0T w
    have hr_pos : 0 < r := h0_le.trans_lt hr
    rw [mem_symplecticPolar_iff]; intro z hz
    have hz' : WithLp.toLp 2 z ∈ KT := ⟨z, subset_closure hz, rfl⟩
    have h1 := KT.inner_le_innerSupportFun (WithLp.toLp 2 w) hz'
    rw [← hsup_eq w] at h1
    have h1' : symplecticInner z w ≤ symplecticSupportFun T w := by simpa using h1
    have hle : symplecticInner z w ≤ r := h1'.trans hr.le
    rw [symplecticInner_smul_left, symplecticInner_comm]
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr_pos.le)).trans_eq
      (inv_mul_cancel₀ hr_pos.ne')
  have hM_pos : 0 < polarSymplecticOpNorm T := polarSymplecticOpNorm_pos hTbdd hT0
  have hM_bdd := bddAbove_polarSymplecticOpNorm_set hT0
  rw [ehzCapacity_eq_iInf hTne hTbdd]; refine le_iInf₂ fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
  let α (t : ℝ) : E × E := ((γ t).2, -(γ t).1)
  have hα_c1 : ContDiff ℝ 1 α :=
    (contDiff_snd.comp hγ.contDiff).prodMk (contDiff_fst.comp hγ.contDiff).neg
  have hα_deriv (t : ℝ) : deriv α t = ((deriv γ t).2, -(deriv γ t).1) := by
    have hd := ((hγ.contDiff.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt
    have hd1 : HasDerivAt (fun s ↦ (γ s).2) (deriv γ t).2 t := hd.snd
    have hd2 : HasDerivAt (fun s ↦ (γ s).1) (deriv γ t).1 t := hd.fst
    have hdα : HasDerivAt α ((deriv γ t).2, -(deriv γ t).1) t := hd1.prodMk (HasDerivAt.neg hd2)
    exact hdα.deriv
  obtain ⟨c, hc⟩ := exists_center_symplecticSupportFun_le_quarter_integral h0T hTbdd hTsymm hα_c1
    (fun t ↦ by dsimp only [α]; rw [hγ.periodic t])
  simp_rw [hα_deriv] at hc
  let I : ℝ := ∫ s in (0 : ℝ)..1, symplecticSupportFun T ((deriv γ s).2, -(deriv γ s).1)
  have hI_nn : 0 ≤ I :=
    integral_symplecticSupportFun_deriv_nonneg hTne hTbdd hγ.contDiff hγ.periodic
  have hact2 : ∫ t in (0 : ℝ)..1, symplecticInner (AlmostComplexStructure.product E (α t - c))
      ((deriv γ t).2, -(deriv γ t).1) = 2 := by
    have hpt : (fun t ↦ symplecticInner (AlmostComplexStructure.product E (α t - c))
        ((deriv γ t).2, -(deriv γ t).1)) = fun t ↦ stdSymplecticForm (γ t) (deriv γ t) +
          symplecticInner (c.2, -c.1) ((deriv γ t).2, -(deriv γ t).1) := funext fun t ↦ by
      rw [AlmostComplexStructure.product_apply]
      simp only [α, symplecticInner_apply, stdSymplecticForm_apply, Prod.fst_sub, Prod.snd_sub,
        inner_sub_left, inner_neg_left, inner_neg_right]; ring
    rw [hpt, intervalIntegral.integral_add
      ((continuous_stdSymplecticForm_deriv hγ.contDiff).intervalIntegrable 0 1)
      (intervalIntegrable_symplecticInner_rot hγ.contDiff (c.2, -c.1)),
      integral_symplecticInner_const_deriv_eq_zero hγ.contDiff hγ.periodic (c.2, -c.1), add_zero]
    have hact := hγ.action_eq_one; rw [symplecticLoopAction_def] at hact; linarith
  have h2_le : 2 ≤ polarSymplecticOpNorm T * ((1 / 4 : ℝ) * I ^ 2) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := min 1 (ε / (polarSymplecticOpNorm T * (2 * I + 1) + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    set r₁ := (1 / 4 : ℝ) * I + δ; have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
    have hpt (t : ℝ) : symplecticInner (AlmostComplexStructure.product E (α t - c))
        ((deriv γ t).2, -(deriv γ t).1) ≤ polarSymplecticOpNorm T * r₁ *
          (symplecticSupportFun T ((deriv γ t).2, -(deriv γ t).1) + δ) := by
      set s₂ := symplecticSupportFun T ((deriv γ t).2, -(deriv γ t).1) + δ
      have hs₂_pos : 0 < s₂ := by
        have : 0 ≤ symplecticSupportFun T ((deriv γ t).2, -(deriv γ t).1) := by
          simpa using symplecticInner_le_symplecticSupportFun hTbdd h0T _
        dsimp only [s₂]; linarith
      have hpair_le : symplecticInner (AlmostComplexStructure.product E (r₁⁻¹ • (α t - c)))
          (s₂⁻¹ • ((deriv γ t).2, -(deriv γ t).1)) ≤ polarSymplecticOpNorm T := by
        rw [polarSymplecticOpNorm_def]
        exact le_csSup hM_bdd ⟨_, hmem_polar ((hc t).trans_lt (lt_add_of_pos_right _ hδ_pos)),
          _, hmem_polar (lt_add_of_pos_right _ hδ_pos), rfl⟩
      rw [(AlmostComplexStructure.product E).toLinearMap.map_smul, symplecticInner_smul_left,
        symplecticInner_smul_right, ← mul_assoc] at hpair_le
      have hmul := mul_le_mul_of_nonneg_left hpair_le (mul_nonneg hr₁_pos.le hs₂_pos.le)
      rw [show r₁ * s₂ * (r₁⁻¹ * s₂⁻¹ *
          symplecticInner (AlmostComplexStructure.product E (α t - c))
            ((deriv γ t).2, -(deriv γ t).1)) =
          symplecticInner (AlmostComplexStructure.product E (α t - c))
            ((deriv γ t).2, -(deriv γ t).1) by field_simp [hr₁_pos.ne', hs₂_pos.ne']] at hmul
      linarith
    have hlhs_cont : Continuous (fun t ↦ symplecticInner
        (AlmostComplexStructure.product E (α t - c)) ((deriv γ t).2, -(deriv γ t).1)) := by
      simp_rw [AlmostComplexStructure.product_apply, symplecticInner_apply]
      exact (((continuous_snd.comp (hα_c1.continuous.sub continuous_const)).neg).inner
        (continuous_snd.comp hγ.contDiff.continuous_deriv_one)).fun_add
        ((continuous_fst.comp (hα_c1.continuous.sub continuous_const)).inner
          (continuous_neg.comp (continuous_fst.comp hγ.contDiff.continuous_deriv_one)))
    have hsup_cont : Continuous (fun t ↦
        symplecticSupportFun T ((deriv γ t).2, -(deriv γ t).1)) :=
      (continuous_symplecticSupportFun hTne hTbdd).comp
        ((continuous_snd.comp hγ.contDiff.continuous_deriv_one).prodMk
          (continuous_neg.comp (continuous_fst.comp hγ.contDiff.continuous_deriv_one)))
    have hint := intervalIntegral.integral_mono_on zero_le_one
      (hlhs_cont.intervalIntegrable (μ := volume) 0 1)
      ((continuous_const.fun_mul (hsup_cont.fun_add continuous_const)).intervalIntegrable
        (μ := volume) 0 1) fun t _ ↦ hpt t
    rw [hact2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hsup_cont.intervalIntegrable (μ := volume) 0 1)
        (intervalIntegrable_const (μ := volume))] at hint
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint
    have herr : polarSymplecticOpNorm T * r₁ * (I + δ) -
        polarSymplecticOpNorm T * ((1 / 4 : ℝ) * I ^ 2) ≤ ε := by
      rw [show polarSymplecticOpNorm T * r₁ * (I + δ) -
          polarSymplecticOpNorm T * ((1 / 4 : ℝ) * I ^ 2) =
          δ * (polarSymplecticOpNorm T * ((5 / 4 : ℝ) * I + δ)) by dsimp only [r₁]; ring]
      have h1 : (5 / 4 : ℝ) * I + δ ≤ 2 * I + 1 := by linarith
      have h2 : polarSymplecticOpNorm T * ((5 / 4 : ℝ) * I + δ) ≤
          polarSymplecticOpNorm T * (2 * I + 1) + 1 := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hM_pos.le]
      calc δ * (polarSymplecticOpNorm T * ((5 / 4 : ℝ) * I + δ))
          ≤ δ * (polarSymplecticOpNorm T * (2 * I + 1) + 1) :=
            mul_le_mul_of_nonneg_left h2 hδ_pos.le
        _ ≤ (ε / (polarSymplecticOpNorm T * (2 * I + 1) + 1)) *
            (polarSymplecticOpNorm T * (2 * I + 1) + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    dsimp only [I] at herr; linarith
  exact (div_le_iff₀' hM_pos).mpr h2_le

/-- **Lagrangian Product Polar Operator-Norm Lower Bound**: for every $n \ge 1$ and every
origin-symmetric bounded convex set $K \subseteq \mathbb{R}^n$ containing $0$ in its interior,
$1 \le \|J_0\|_{(K \times K^\circ)^\circ \to (K \times K^\circ)}$. -/
theorem one_le_polarSymplecticOpNorm_prod_polar {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K)
    (hKbdd : Bornology.IsBounded K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    (hKsymm : ∀ x ∈ K, -x ∈ K) :
    1 ≤ polarSymplecticOpNorm (K ×ˢ InnerProductSpace.oneSidedPolar K) := by
  let E := EuclideanSpace ℝ (Fin n)
  let X : Set (E × E) := K ×ˢ InnerProductSpace.oneSidedPolar K
  obtain ⟨h0_int_pol, _, x₀, y₀, hxy, hx_sup, hy_sup⟩ :=
    polar_prod_props_and_dual_pair hKconv hKbdd hK0 hKsymm
  have h0_int : (0 : E × E) ∈ interior X := by
    rw [show X = K ×ˢ InnerProductSpace.oneSidedPolar K from rfl, interior_prod_eq]
    exact ⟨hK0, h0_int_pol⟩
  let u : E × E := (y₀, 0); let v : E × E := (0, x₀)
  have hu : u ∈ symplecticPolar X := mem_symplecticPolar_iff.mpr fun z hz ↦ by
    rw [symplecticInner_apply]; dsimp only [u]
    rw [inner_zero_left, add_zero, real_inner_comm]
    exact (le_abs_self _).trans (hx_sup z hz)
  have hv : v ∈ symplecticPolar X := mem_symplecticPolar_iff.mpr fun z hz ↦ by
    rw [symplecticInner_apply]; dsimp only [v]
    rw [inner_zero_left, zero_add, real_inner_comm]
    exact (le_abs_self _).trans (hy_sup z hz)
  have hval : symplecticInner (AlmostComplexStructure.product E u) v = 1 := by
    rw [AlmostComplexStructure.product_apply, symplecticInner_apply]; dsimp only [u, v]
    rw [neg_zero, inner_zero_left, zero_add, real_inner_comm, hxy]
  rw [polarSymplecticOpNorm_def]
  exact le_csSup (bddAbove_polarSymplecticOpNorm_set h0_int) ⟨u, hu, v, hv, hval.symm⟩

end LagrangianProductsAndPolarBound

end TauCeti
